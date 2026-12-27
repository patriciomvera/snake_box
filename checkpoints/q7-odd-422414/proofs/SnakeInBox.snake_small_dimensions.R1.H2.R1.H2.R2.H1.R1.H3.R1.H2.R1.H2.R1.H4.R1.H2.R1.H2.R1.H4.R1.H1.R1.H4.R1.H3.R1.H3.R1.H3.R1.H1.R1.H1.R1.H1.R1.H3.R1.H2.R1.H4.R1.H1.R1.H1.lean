import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s2514688 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3473789) (lf 90119) (lf 90119)) (lf 1482921) (lf 14564270279) (lf 139104127639757)) (node (node (lf 9887797121270329483274) (lf 10940039198) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 7315267629) (lf 62127843434573) (lf 14020102025498824900668)) (node (node (lf 29139004497941) (lf 113262180548666) (lf 29139004497941) (lf 29139004497941)) (lf 9002857885867424759956) (lf 66526426882073) (lf 3326245)) (node (lf 10404224881745549475850) (lf 68723570810909) (lf 1876069) (lf 3473751))) (node (node (node (lf 4764917767) (lf 100065222246416) (lf 4764917767) (lf 4764917767)) (lf 100616656707719) (lf 15772262603) (lf 62129454063665)) (node (node (lf 43432789794827) (lf 1335342) (lf 43432789794827) (lf 43432789794827)) (lf 25841409253391) (lf 114912656949392) (lf 8658067553)) (node (node (lf 47832447000599) (lf 917571) (lf 47832447000599) (lf 47832447000599)) (lf 100617260679318) (lf 977398781112287384) (lf 3277107)) (node (lf 33537051025421) (lf 16980091037) (lf 1612345848116068390) (lf 3342691))) (node (node (node (lf 9740205152083657170950) (lf 10200924184) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12416524455) (lf 7315496973) (lf 8389566517)) (node (node (lf 44531361898505) (lf 917539) (lf 44531361898505) (lf 44531361898505)) (lf 32439284441139) (lf 7852433429) (lf 3547567)) (node (node (lf 118208171532435) (lf 14362214486) (lf 118208171532435) (lf 118208171532435)) (lf 136901614297257) (lf 53332555702301) (lf 3506491)) (node (lf 1288081172555055118) (lf 1876173) (lf 108807751456828358694338600) (lf 3244397))) (node (node (node (lf 2885902347) (lf 10940022812) (lf 2885902347) (lf 2885902347)) (lf 58827831861259) (lf 12322848423588720623686) (lf 13872528070709319761976)) (node (node (lf 5570453523) (lf 917550) (lf 5570453523) (lf 5570453523)) (lf 1482805) (lf 12617996333166656798742) (lf 3244315)) (node (node (lf 10330573028832560988168) (lf 16643981413) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 1414162721943142426) (lf 6376054815) (lf 3162443)) (node (lf 1253521) (lf 127008023109831) (lf 1630361895557480490) (lf 3539315)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (lf 1876149) (lf 15638077641) (lf 1067481769849749676)) (node (node (lf 918828891648401546) (lf 10603749406) (lf 918828891648401546) (lf 918828891648401546)) (lf 12684992683) (lf 53331750412305) (lf 139104664527037)) (node (node (lf 86321931657363) (lf 15369453626) (lf 86321931657363) (lf 86321931657363)) (lf 1396146674501828646) (lf 66526963769417) (lf 3162411)) (node (lf 10537361547) (lf 12685107381) (lf 958565) (lf 3342685))) (node (node (node (lf 13355786375) (lf 117657408552976) (lf 13355786375) (lf 13355786375)) (lf 1035927981128999074) (lf 13893197963) (lf 13577380161131920359472)) (node (node (lf 81605370651179753903570950) (lf 12483584058) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1360112928808026126) (lf 5839151123) (lf 3162371)) (node (node (lf 47830836371463) (lf 13825253454) (lf 47830836371463) (lf 47830836371463)) (lf 31339772715033) (lf 14832722075) (lf 3424567)) (node (lf 10478164980977407000588) (lf 1548465) (lf 128108608413863) (lf 3457383))) (node (node (node (lf 756688309946753158) (lf 113259898847256) (lf 756688309946753158) (lf 756688309946753158)) (lf 15637815465) (lf 14832771277) (lf 139104933028053)) (node (node (lf 11879456909) (lf 16912449571) (lf 11879456909) (lf 11879456909)) (lf 32439284424723) (lf 14295916693) (lf 3244301)) (node (node (lf 118209782210711) (lf 1876064) (lf 118209782210711) (lf 118209782210711)) (lf 12416524441) (lf 16980353237) (lf 3350935)) (node (lf 10671579279) (lf 56630151028807) (lf 128108608430249) (lf 3375473))) (node (node (node (lf 11476770955) (lf 10469531676) (lf 11476770955) (lf 11476770955)) (lf 102815948431499) (lf 114912858300615) (lf 136904835801273)) (node (node (lf 12013707411) (lf 12214362166) (lf 12013707411) (lf 12013707411)) (lf 4094107701) (lf 119311441649815) (lf 3522845)) (node (node (lf 14563877013) (lf 128658296356966) (lf 14563877013) (lf 14563877013)) (lf 102816351084699) (lf 53332555800657) (lf 3359055)) (node (lf 352291) (lf 1035941177416278150) (lf 15772246187) (lf 3252619)))) (node (node (node (node (lf 89070240874630) (lf 3506559) (lf 89070240874630) (lf 89070240874630)) (lf 56628003282983) (lf 15638012041) (lf 1892559)) (node (node (lf 25839664226315) (lf 10604027934) (lf 25839664226315) (lf 25839664226315)) (lf 11879686285) (lf 62127843418129) (lf 139104597409980)) (node (node (lf 954862087519273109) (lf 136351925076026) (lf 954862087519273109) (lf 954862087519273109)) (lf 101717107957927) (lf 103972048106303450790821912) (lf 3359023)) (node (lf 102815008776331) (lf 139100906021045) (lf 2007269) (lf 3408225))) (node (node (node (lf 11208417415) (lf 128652524994576) (lf 11208417415) (lf 11208417415)) (lf 3288670247) (lf 5436448843) (lf 203417436569650)) (node (node (lf 113809185431687) (lf 14362632278) (lf 113809185431687) (lf 113809185431687)) (lf 62125695688745) (lf 117661972979858) (lf 3260675)) (node (node (lf 100615582834835) (lf 13825343566) (lf 100615582834835) (lf 100615582834835)) (lf 66524279021593) (lf 14765670554) (lf 3178809)) (node (lf 14832345243) (lf 614467) (lf 66528037642343) (lf 3309929))) (node (node (node (lf 1138699) (lf 15369175064) (lf 1138699) (lf 1138699)) (lf 8560118009301034123400) (lf 8707854109071898132620) (lf 1117027413064843444)) (node (node (lf 1204243) (lf 548910) (lf 1204243) (lf 1204243)) (lf 92484965266054652776169490) (lf 16443482325) (lf 3522833)) (node (node (lf 7896026205551489900690) (lf 16643981408) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 9150418326558640242840) (lf 16980353181) (lf 3227973)) (node (lf 10671595673) (lf 56630151012359) (lf 1117020815994978472) (lf 3482023))) (node (node (node (lf 13624270987) (lf 10469810204) (lf 13624270987) (lf 13624270987)) (lf 1053944578930204834) (lf 14027448463) (lf 1121530463204868280)) (node (node (lf 14161207443) (lf 12214640694) (lf 14161207443) (lf 14161207443)) (lf 12416622771) (lf 118761685926038) (lf 3473695)) (node (node (lf 1269787) (lf 15704391786) (lf 1269787) (lf 1269787)) (lf 846779546229620890) (lf 12987084341976450695248) (lf 3490127)) (node (lf 1400995) (lf 5973286983) (lf 62129722712141) (lf 3449251)))) (node (node (node (node (lf 1543626759) (lf 86871082516496) (lf 1543626759) (lf 1543626759)) (lf 56628003266567) (lf 58829174300683) (lf 62129722695729)) (node (node (lf 25840603766799) (lf 10604118046) (lf 25840603766799) (lf 25840603766799)) (lf 15906218125) (lf 62128917192721) (lf 1056863)) (node (node (lf 17044108140551) (lf 786499) (lf 17044108140551) (lf 17044108140551)) (lf 828762948696850582) (lf 119311441666201) (lf 3506479)) (node (lf 12550627467) (lf 12685058205) (lf 57731273252903) (lf 3514795))) (node (node (node (lf 1122313) (lf 85772107743256) (lf 1122313) (lf 1122313)) (lf 7046832169) (lf 6241787981) (lf 8389599349)) (node (node (lf 711647915559436422) (lf 15435874339) (lf 711647915559436422) (lf 711647915559436422)) (lf 11879686289) (lf 7852433491) (lf 3416479)) (node (node (lf 100615582834823) (lf 14362124374) (lf 100615582834823) (lf 100615582834823)) (lf 136901614297269) (lf 1810525) (lf 3359035)) (node (lf 1302559) (lf 1679561) (lf 66527500754985) (lf 3441003))) (node (node (node (lf 5033271307) (lf 136349643374616) (lf 5033271307) (lf 5033271307)) (lf 58827831877675) (lf 52232104534087) (lf 66527500640313)) (node (node (lf 3422740499) (lf 827438) (lf 3422740499) (lf 3422740499)) (lf 102816619585683) (lf 48934106587207) (lf 3293463)) (node (node (lf 1253401) (lf 15704342629) (lf 1253401) (lf 1253401)) (lf 32439015923739) (lf 6510338135) (lf 3162439)) (node (lf 1302681) (lf 118211393167559) (lf 58830516477995) (lf 3391859))) (node (node (node (lf 7453250302387237781643) (lf 10469900316) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288703019) (lf 13893165199) (lf 68727329366109)) (node (node (lf 7748434236364146507923) (lf 12214730806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685090997) (lf 53332287348821) (lf 3195173)) (node (node (lf 32437539397651) (lf 16912449648) (lf 32437539397651) (lf 32437539397651)) (lf 68723570860085) (lf 7181492323) (lf 3293523)) (node (lf 1384611) (lf 7047159881) (lf 68727060930605) (lf 3219847))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3506557) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1876137) (lf 15638012103) (lf 139104127639725)) (node (node (lf 9887797121271134789642) (lf 10603577374) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 7315365933) (lf 53331750412361) (lf 14020102025498824769596)) (node (node (lf 46731190542357) (lf 117660227125306) (lf 46731190542357) (lf 46731190542357)) (lf 1499191) (lf 66526963769429) (lf 3211559)) (node (lf 10671595675) (lf 68723570745373) (lf 827491) (lf 3490135))) (node (node (node (lf 4765048839) (lf 102264245534736) (lf 4765048839) (lf 4765048839)) (lf 127005875314855) (lf 13758980235) (lf 13577380161132188991568)) (node (node (lf 25840603750407) (lf 12214255651) (lf 25840603750407) (lf 25840603750407)) (lf 1360113478899417126) (lf 1728595) (lf 8658034801)) (node (node (lf 30238650327059) (lf 16643981379) (lf 30238650327059) (lf 30238650327059)) (lf 1515577) (lf 1117012018828214424) (lf 3424565)) (node (lf 51129237069837) (lf 139100905906333) (lf 1612345298024710182) (lf 3359079))) (node (node (node (lf 92918464454791) (lf 100065759117336) (lf 92918464454791) (lf 92918464454791)) (lf 11342766217) (lf 14832738507) (lf 7852433461)) (node (node (lf 10035389090457605750796) (lf 1335408) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 3691421747) (lf 14564368595) (lf 3383707)) (node (node (lf 118209782145171) (lf 136353804124246) (lf 118209782145171) (lf 118209782145171)) (lf 136901614297241) (lf 68725987057693) (lf 3522875)) (node (lf 1288081172555022350) (lf 1876181) (lf 108807751488355205353373736) (lf 3309933))) (node (node (node (lf 5033385995) (lf 10469359644) (lf 5033385995) (lf 5033385995)) (lf 90067113590792198824411146) (lf 12322848423588720623630) (lf 136905641238745)) (node (node (lf 82814444134824463330082835) (lf 16643981358) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3825639475) (lf 12617996332616565440534) (lf 3391773)) (node (node (lf 10330573028832560971784) (lf 16644874360) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 103916399648939) (lf 6375989279) (lf 3195211)) (node (lf 86871888822416) (lf 118211393151111) (lf 15906726091) (lf 3277173)))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (lf 1026919682631073954) (lf 14027399305) (lf 1135037413527748780)) (node (node (lf 918828892453707914) (lf 113260301500446) (lf 918828892453707914) (lf 918828892453707914)) (lf 11611234445) (lf 62127843434513) (lf 139104664395965)) (node (node (lf 954848893111279762) (lf 126456320278586) (lf 954848893111279762) (lf 954848893111279762)) (lf 1396146674501828630) (lf 53332287234073) (lf 3195179)) (node (lf 12550643867) (lf 12685107373) (lf 1876195) (lf 3318163))) (node (node (node (lf 10134610055) (lf 9664462864) (lf 10134610055) (lf 10134610055)) (lf 1035920284480454790) (lf 15772246155) (lf 7852548147)) (node (node (lf 87420906365067) (lf 13825064995) (lf 87420906365067) (lf 87420906365067)) (lf 1450033) (lf 12470386349580669698066) (lf 3187075)) (node (node (lf 47832447049751) (lf 15369617486) (lf 47832447049751) (lf 47832447049751)) (lf 66524279136297) (lf 14161633435) (lf 3473719)) (node (lf 10478164998020038606868) (lf 1515697) (lf 15503777959) (lf 3539303))) (node (node (node (lf 900812294115631238) (lf 117657945423896) (lf 900812294115631238) (lf 900812294115631238)) (lf 12416524425) (lf 15906513101) (lf 139104933028021)) (node (node (lf 14026940553) (lf 16912769148) (lf 14026940553) (lf 14026940553)) (lf 3959873587) (lf 14832836821) (lf 3326223)) (node (node (lf 118209782145159) (lf 15435874400) (lf 118209782145159) (lf 118209782145159)) (lf 16711622825) (lf 14832803997) (lf 3547567)) (node (lf 10671546511) (lf 56630687899719) (lf 136904835670185) (lf 3408241))) (node (node (node (lf 13624254603) (lf 113260167282716) (lf 13624254603) (lf 13624254603)) (lf 129205167038635) (lf 14027448523) (lf 136905574121688)) (node (node (lf 14161191059) (lf 113261912113206) (lf 14161191059) (lf 14161191059)) (lf 7852204085) (lf 118211661586583) (lf 3359007)) (node (node (lf 14564139161) (lf 15435956326) (lf 14564139161) (lf 14564139161)) (lf 103366643826858) (lf 106390194929471084095537232) (lf 3408207)) (node (lf 417827) (lf 1035945575462789254) (lf 1062978719843958954) (lf 3375481)))) (node (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (lf 56628540153895) (lf 8560262142083443769480) (lf 15705358542)) (node (node (lf 17043571204103) (lf 15369224222) (lf 17043571204103) (lf 17043571204103)) (lf 15906250925) (lf 62128917192777) (lf 139104597278908)) (node (node (lf 1237015) (lf 138550948364346) (lf 1237015) (lf 1237015)) (lf 101717107957911) (lf 136903762043093) (lf 3408175)) (node (lf 10671579275) (lf 103916399599773) (lf 1892455) (lf 3440993))) (node (node (node (lf 13355901063) (lf 9664593936) (lf 13355901063) (lf 13355901063)) (lf 3825541159) (lf 6241755211) (lf 203417436438578)) (node (node (lf 113810124972175) (lf 786467) (lf 113810124972175) (lf 113810124972175)) (lf 62125695688721) (lf 1744981) (lf 3293443)) (node (node (lf 118207768879251) (lf 136353267253326) (lf 118207768879251) (lf 118207768879251)) (lf 11511025036863824265240) (lf 14765605018) (lf 3211577)) (node (lf 14832607389) (lf 680003) (lf 62129454243913) (lf 3342697))) (node (node (node (lf 1006739467) (lf 126454038577176) (lf 1006739467) (lf 1006739467)) (lf 1400875) (lf 1695823) (lf 1135041811574325428)) (node (node (lf 1543675923) (lf 13825065006) (lf 1543675923) (lf 1543675923)) (lf 102816619602099) (lf 14832803989) (lf 3490067)) (node (node (lf 7896026202252887867526) (lf 16912449632) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1531963) (lf 139103053717661) (lf 3260741)) (node (lf 10671595665) (lf 98530627489893313900199942) (lf 1925227) (lf 3506545))) (node (node (node (lf 11476885643) (lf 15369207836) (lf 11476885643) (lf 11476885643)) (lf 1053936882281627786) (lf 13893198023) (lf 136904768684216)) (node (node (lf 12013756563) (lf 15369420854) (lf 12013756563) (lf 12013756563)) (lf 12685058227) (lf 118761685827734) (lf 3490079)) (node (node (lf 17044376608787) (lf 136355146301546) (lf 17044376608787) (lf 17044376608787)) (lf 102816283967642) (lf 12987084341976450662480) (lf 3539279)) (node (lf 1466531) (lf 7047028807) (lf 62129722712109) (lf 3473785)))) (node (node (node (node (lf 2617368583) (lf 9663963152) (lf 2617368583) (lf 2617368583)) (lf 56628540137479) (lf 12175202411205714526218) (lf 70926084186161)) (node (node (lf 43432789811215) (lf 136350046027806) (lf 43432789811215) (lf 43432789811215)) (lf 26941189349415) (lf 114912858316945) (lf 25636634718)) (node (node (lf 30238650343447) (lf 1876035) (lf 30238650343447) (lf 30238650343447)) (lf 101167352135846) (lf 136903762043033) (lf 3522863)) (node (lf 6862900449933387776138) (lf 16980091061) (lf 56631493189671) (lf 3539297))) (node (node (node (lf 13745036271623) (lf 86871619387416) (lf 13745036271623) (lf 13745036271623)) (lf 7046897705) (lf 7315529805) (lf 8121131093)) (node (node (lf 927820697673220230) (lf 15436374118) (lf 927820697673220230) (lf 927820697673220230)) (lf 11879653521) (lf 6241853525) (lf 3449251)) (node (node (lf 118207768879239) (lf 15369683030) (lf 118207768879239) (lf 118207768879239)) (lf 12416639145) (lf 68725987057749) (lf 3391803)) (node (lf 17044242358287) (lf 1745097) (lf 66528037642313) (lf 3457387))) (node (node (node (lf 1812062219) (lf 138548666662936) (lf 1812062219) (lf 1812062219)) (lf 32438747488267) (lf 43435743043599) (lf 13872528070710125199448)) (node (node (lf 5570224147) (lf 1876014) (lf 5570224147) (lf 5570224147)) (lf 837769598330101922) (lf 48934106488855) (lf 3424537)) (node (node (lf 48929945346057) (lf 15705350250) (lf 48929945346057) (lf 48929945346057)) (lf 1414163272303001642) (lf 6510338127) (lf 3211591)) (node (lf 1302673) (lf 127008023060679) (lf 1630362445917470794) (lf 3424627))) (node (node (node (lf 1155085) (lf 136349911810076) (lf 1155085) (lf 1155085)) (lf 4094009387) (lf 936862535504150670) (lf 68727329366077)) (node (node (lf 1220629) (lf 136351656640566) (lf 1220629) (lf 1220629)) (lf 16443187381) (lf 53332287348809) (lf 3227941)) (node (node (lf 32437539397643) (lf 138555109113976) (lf 32437539397643) (lf 32437539397643)) (lf 33539064438813) (lf 106993846205060452603936802) (lf 3342675)) (node (lf 1417379) (lf 5973286921) (lf 110016382146554406048989228) (lf 3375485))))) (node (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (lf 1482925) (lf 13490512009) (lf 139104127393965)) (node (node (lf 95117487743115) (lf 100066161770526) (lf 95117487743115) (lf 95117487743115)) (lf 7315234829) (lf 62127843434569) (lf 14020102025498287898684)) (node (node (lf 46732801187861) (lf 12483035194) (lf 46732801187861) (lf 46732801187861)) (lf 31339772698647) (lf 53332287332377) (lf 3309863)) (node (lf 10537361555) (lf 11658617006051033448476) (lf 860261) (lf 3211609))) (node (node (node (lf 10134560903) (lf 9664225296) (lf 10134560903) (lf 10134560903)) (lf 127005875298439) (lf 129206375243915) (lf 13577380161132188991536)) (node (node (lf 43432789794823) (lf 12215148598) (lf 43432789794823) (lf 43432789794823)) (lf 1360113478899417102) (lf 5839167571) (lf 8658034785)) (node (node (lf 47830836371475) (lf 117661569302606) (lf 47830836371475) (lf 47830836371475)) (lf 31339772813337) (lf 14832787659) (lf 3359031)) (node (lf 51131384569883) (lf 9298010295745849426076) (lf 15638257863) (lf 3408231))) (node (node (node (lf 110510650499207) (lf 102264782405656) (lf 110510650499207) (lf 110510650499207)) (lf 15637749927) (lf 15906480331) (lf 68727597867061)) (node (node (lf 10035389090457605750792) (lf 16643981347) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 3959857203) (lf 14832804051) (lf 3178761)) (node (node (lf 100615985488007) (lf 138552827412566) (lf 100615985488007) (lf 100615985488007)) (lf 12416622745) (lf 68725718491165) (lf 3277117)) (node (lf 10551960965571011592206) (lf 125358554317000) (lf 136904835915977) (lf 3342701))) (node (node (node (lf 5033517067) (lf 100066027552796) (lf 5033517067) (lf 5033517067)) (lf 90068884478223274941366282) (lf 12322848423588720590862) (lf 136905641238713)) (node (node (lf 10134659219) (lf 16912449582) (lf 10134659219) (lf 10134659219)) (lf 4094074931) (lf 119311441748167) (lf 3440925)) (node (node (lf 12416393367) (lf 16912449637) (lf 12416393367) (lf 12416393367)) (lf 103916399648923) (lf 12913153249393488019486) (lf 3244363)) (node (lf 1335331) (lf 127008023044231) (lf 15906726059) (lf 3309941)))) (node (node (node (node (lf 1335435) (lf 3441023) (lf 1335435) (lf 1335435)) (lf 1368103) (lf 15638143177) (lf 1925351)) (node (node (lf 918828892453732493) (lf 117658348077086) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906218155) (lf 62128917192781) (lf 139104127525053)) (node (node (lf 954862087250813074) (lf 128655343566906) (lf 954862087250813074) (lf 954862087250813074)) (lf 1396146674501730326) (lf 66526963769369) (lf 3309867)) (node (lf 102815008776339) (lf 12685107357) (lf 1908965) (lf 3342687))) (node (node (node (lf 11208351879) (lf 9664503824) (lf 11208351879) (lf 11208351879)) (lf 1035927981061849222) (lf 1053955576194228362) (lf 7852417075)) (node (node (lf 113809185431691) (lf 13825761358) (lf 113809185431691) (lf 113809185431691)) (lf 62125695688749) (lf 14430150867) (lf 3195139)) (node (node (lf 84023517438318590189256710) (lf 126457662455886) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 66524279136281) (lf 14765670602) (lf 3506487)) (node (lf 10478164998020038606860) (lf 12617973936) (lf 1044962122311188646) (lf 3178857))) (node (node (node (lf 900812294652502150) (lf 10201333784) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637881001) (lf 15906611405) (lf 136905641074869)) (node (node (lf 14027202705) (lf 12214255662) (lf 14027202705) (lf 14027202705)) (lf 3691405331) (lf 16443449557) (lf 3457297)) (node (node (lf 6715326495144419672198) (lf 15704342624) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16711622809) (lf 16980353229) (lf 3178821)) (node (lf 87421577519247) (lf 56630687948871) (lf 1117020816129425576) (lf 3441009))) (node (node (node (lf 10403045515) (lf 117658213859356) (lf 10403045515) (lf 10403045515)) (lf 129205167022219) (lf 114912858300559) (lf 136905574121656)) (node (node (lf 10403111059) (lf 117659958689846) (lf 10403111059) (lf 10403111059)) (lf 7852236853) (lf 118761685926086) (lf 3408159)) (node (node (lf 119309428007049) (lf 136354877866086) (lf 119309428007049) (lf 119309428007049)) (lf 103366643826842) (lf 12986944728738600517712) (lf 3440975)) (node (lf 811043) (lf 1646665) (lf 1941613) (lf 3408249)))) (node (node (node (node (lf 1543577607) (lf 83572547584016) (lf 1543577607) (lf 1543577607)) (lf 30239724199943) (lf 1663051) (lf 70926084186217)) (node (node (lf 25839664226311) (lf 126454441230366) (lf 25839664226311) (lf 25839664226311)) (lf 12684992653) (lf 53331750363153) (lf 139104060407996)) (node (node (lf 17044108140563) (lf 13825065027) (lf 17044108140563) (lf 17044108140563)) (lf 101717107859607) (lf 119311441764505) (lf 3440943)) (node (lf 12550660251) (lf 139100906021037) (lf 57731273482311) (lf 3473761))) (node (node (node (lf 13356032135) (lf 136349106503696) (lf 13356032135) (lf 13356032135)) (lf 2751782921) (lf 7315497035) (lf 203416228479026)) (node (node (lf 113810124955787) (lf 1335392) (lf 113810124955787) (lf 113810124955787)) (lf 62125695672337) (lf 5973385299) (lf 3326211)) (node (node (lf 87421443301511) (lf 138552290541646) (lf 87421443301511) (lf 87421443301511)) (lf 11511308765289616048152) (lf 120960373571738) (lf 3277113)) (node (lf 121508719730837) (lf 811075) (lf 62129454243881) (lf 3359083))) (node (node (node (lf 1812045835) (lf 128653061865496) (lf 1812045835) (lf 1812045835)) (lf 32438747504683) (lf 44535523139655) (lf 2039929)) (node (node (lf 3422724115) (lf 14362001454) (lf 3422724115) (lf 3422724115)) (lf 100617462112403) (lf 16443416725) (lf 3178773)) (node (node (lf 7896026205551489900678) (lf 15435874405) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 33539064487963) (lf 139103053652125) (lf 3293509)) (node (lf 1302685) (lf 98531217785703672605851654) (lf 59930565173323) (lf 3539313))) (node (node (node (lf 13624369291) (lf 126454307012636) (lf 13624369291) (lf 13624369291)) (lf 1053944578863022218) (lf 113813078204559) (lf 1121530463204868280)) (node (node (lf 14161240211) (lf 126456051843126) (lf 14161240211) (lf 14161240211)) (lf 12148170901) (lf 118211594469526) (lf 3522847)) (node (node (lf 17044376608779) (lf 138554169589866) (lf 17044376608779) (lf 17044376608779)) (lf 1548349) (lf 12987084341976316444752) (lf 3162451)) (node (lf 1859747) (lf 5973352521) (lf 68726792478765) (lf 3539321)))) (node (node (node (node (lf 4764852231) (lf 10939924496) (lf 4764852231) (lf 4764852231)) (lf 88859811084653856798556166) (lf 12175328511995280900106) (lf 62129722499121)) (node (node (lf 43433863553039) (lf 138549069316126) (lf 43433863553039) (lf 43433863553039)) (lf 26941189349391) (lf 114912858284177) (lf 8658067577)) (node (node (lf 47830836387863) (lf 15435874371) (lf 47830836387863) (lf 47830836387863)) (lf 101167352135830) (lf 136903762026649) (lf 3178801)) (node (lf 1286173) (lf 12684992669) (lf 1612345848116297798) (lf 3162467))) (node (node (node (lf 22541666230281) (lf 10200834072) (lf 22541666230281) (lf 22541666230281)) (lf 7046766601) (lf 5436448781) (lf 8121131061)) (node (node (lf 927828394254614662) (lf 15704342563) (lf 927828394254614662) (lf 927828394254614662)) (lf 97318323159184) (lf 7852466261) (lf 3482023)) (node (node (lf 118209782161559) (lf 126458199326806) (lf 118209782161559) (lf 118209782161559)) (lf 12416639129) (lf 53332555767837) (lf 3440955)) (node (lf 1288046537603203086) (lf 1876169) (lf 66528037642281) (lf 3539307))) (node (node (node (lf 2885804043) (lf 86871887822876) (lf 2885804043) (lf 2885804043)) (lf 58827831894059) (lf 52232104534031) (lf 13872528070710125199416)) (node (node (lf 3422773267) (lf 15435874350) (lf 3422773267) (lf 3422773267)) (lf 819754100241744018) (lf 12617996333166656897094) (lf 3490073)) (node (node (lf 48932092846103) (lf 917605) (lf 48932092846103) (lf 48932092846103)) (lf 1414163272303001626) (lf 6510338079) (lf 3293511)) (node (lf 1286297) (lf 118210990497927) (lf 1630362445917470762) (lf 3473779))) (node (node (node (lf 15944059559947) (lf 138548935098396) (lf 15944059559947) (lf 15944059559947)) (lf 7315234859) (lf 1712209) (lf 68726792364093)) (node (node (lf 15944596496403) (lf 138550679928886) (lf 15944596496403) (lf 15944596496403)) (lf 12685058197) (lf 66526963769431) (lf 3260709)) (node (lf 32437673615379) (lf 68723570860077) (lf 126459139874978) (lf 3359063)) (node (lf 1482915) (lf 7047028745) (lf 110016824868412175078228012) (lf 3391869))))) (node (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (lf 1876141) (lf 14564335817) (lf 1135037413930598604)) (node (node (lf 112709673787531) (lf 102265185058846) (lf 112709673787531) (lf 112709673787531)) (lf 11879686315) (lf 62128917192783) (lf 139104664527069)) (node (node (lf 10182981059645284720658) (lf 12483076154) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 30239992635415) (lf 66526426865689) (lf 3326247)) (node (lf 102814874558603) (lf 11658900734476825231388) (lf 893029) (lf 3244381))) (node (node (node (lf 11208302727) (lf 113259361976336) (lf 11208302727) (lf 11208302727)) (lf 819747502366670982) (lf 15772278987) (lf 13577380161132188794928)) (node (node (lf 43433863667727) (lf 12482723875) (lf 43433863667727) (lf 43433863667727)) (lf 1360113478899384334) (lf 5704933395) (lf 8657969249)) (node (node (lf 30238650327047) (lf 13825212494) (lf 30238650327047) (lf 30238650327047)) (lf 66524279136309) (lf 14832787611) (lf 3408183)) (node (lf 51131384569877) (lf 1548473) (lf 15638257831) (lf 3424615))) (node (node (node (lf 110512261177481) (lf 10201096216) (lf 110512261177481) (lf 110512261177481)) (lf 11879653513) (lf 13758980237) (lf 112434676557187076642734132)) (node (node (lf 11879456911) (lf 16644333688) (lf 11879456911) (lf 11879456911)) (lf 3557187603) (lf 16443416787) (lf 3326217)) (node (node (lf 118208171532423) (lf 827488) (lf 118208171532423) (lf 118208171532423)) (lf 16711622837) (lf 12839492372788570325020) (lf 3326269)) (node (lf 10671579287) (lf 1630279) (lf 136904835915945) (lf 3285391))) (node (node (node (lf 10403029131) (lf 102265050841116) (lf 10403029131) (lf 10403029131)) (lf 90068884532266470469812234) (lf 12322848423038629232654) (lf 136905641107641)) (node (node (lf 10403094675) (lf 102266795671606) (lf 10403094675) (lf 10403094675)) (lf 7852171315) (lf 119311441748119) (lf 3490077)) (node (node (lf 14563877015) (lf 16913309820) (lf 14563877015) (lf 14563877015)) (lf 103916399583387) (lf 53332690018385) (lf 3342667)) (node (lf 319523) (lf 963883583378350214) (lf 130307900137643) (lf 3342709)))) (node (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (lf 30239724216359) (lf 14564270217) (lf 1925327)) (node (node (lf 1171471) (lf 10603986974) (lf 1171471) (lf 1171471)) (lf 12685025453) (lf 53331750395921) (lf 139104597410012)) (node (node (lf 954862087519248530) (lf 12483166266) (lf 954862087519248530) (lf 954862087519248530)) (lf 1396146124410372118) (lf 66526426767385) (lf 3326251)) (node (lf 10671579283) (lf 16980091067) (lf 1941733) (lf 3375457))) (node (node (node (lf 13355835527) (lf 126453501706256) (lf 13355835527) (lf 13355835527)) (lf 1384489) (lf 1679437) (lf 203417436569682)) (node (node (lf 87420906365063) (lf 14362001443) (lf 87420906365063) (lf 87420906365063)) (lf 26941189333009) (lf 14430134419) (lf 3227907)) (node (node (lf 87421443301523) (lf 128656685744206) (lf 87421443301523) (lf 87421443301523)) (lf 66524279119897) (lf 120960373571738) (lf 3522871)) (node (lf 10478164998020038557708) (lf 581699) (lf 1908841) (lf 3211625))) (node (node (node (lf 900812294652559497) (lf 10201374744) (lf 900812294652559497) (lf 900812294652559497)) (lf 15637749897) (lf 14832738445) (lf 1135043461982748852)) (node (node (lf 7674638247921714299016) (lf 12482723886) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3959840787) (lf 14564368533) (lf 3490065)) (node (node (lf 7895918115861830975622) (lf 917600) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136901614182553) (lf 14832738461) (lf 3195205)) (node (lf 87421510402190) (lf 47834057990151) (lf 1049465172316979368) (lf 3457393))) (node (node (node (lf 11476787339) (lf 10469769244) (lf 11476787339) (lf 11476787339)) (lf 837764100167843978) (lf 14027448519) (lf 136905573990584)) (node (node (lf 12013723795) (lf 12214599734) (lf 12013723795) (lf 12013723795)) (lf 93091568025198314593337364) (lf 972895731106496662) (lf 3440927)) (node (node (lf 7969822186296669536392) (lf 138553901154406) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366643761306) (lf 12987084341976450695256) (lf 3457359)) (node (lf 1368227) (lf 5436416071) (lf 68727060930667) (lf 3424633)))) (node (node (node (node (lf 2617319431) (lf 85771570872336) (lf 2617319431) (lf 2617319431)) (lf 56628540203047) (lf 58829174317131) (lf 62129722695761)) (node (node (lf 43431850270727) (lf 128653464518686) (lf 43431850270727) (lf 43431850270727)) (lf 15906349229) (lf 62127843385361) (lf 1139544861982818492)) (node (node (lf 30238247673875) (lf 14362001475) (lf 30238247673875) (lf 30238247673875)) (lf 100617327796375) (lf 136903762043081) (lf 3457327)) (node (lf 12550627475) (lf 139100906021021) (lf 57731273482279) (lf 3490145))) (node (node (node (lf 7305658333200028598407) (lf 138548129792016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3825606697) (lf 5167996941) (lf 2007157)) (node (node (lf 113810124955783) (lf 1876003) (lf 113810124955783) (lf 113810124955783)) (lf 11216124826914660876304) (lf 6241820755) (lf 3350935)) (node (node (lf 118208171548823) (lf 14362083414) (lf 118208171548823) (lf 118208171548823)) (lf 12416639157) (lf 14094516378) (lf 3326265)) (node (lf 8117414155484147122316) (lf 11953940565911115726914) (lf 66527500755017) (lf 3391851))) (node (node (node (lf 2885787659) (lf 10201464856) (lf 2885787659) (lf 2885787659)) (lf 58827026571307) (lf 44535523106831) (lf 66528306077785)) (node (node (lf 1812127763) (lf 786478) (lf 1812127763) (lf 1812127763)) (lf 102816485367955) (lf 1761367) (lf 3326229)) (node (node (lf 7896026205551422750854) (lf 15436914790) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 33539064422427) (lf 1135028616360984732) (lf 3342661)) (node (lf 10671562897) (lf 98531217821732469624815622) (lf 59930565173291) (lf 3359091))) (node (node (node (lf 13624500363) (lf 128653330300956) (lf 13624500363) (lf 13624500363)) (lf 1417261) (lf 13893197967) (lf 2072701)) (node (node (lf 14161436819) (lf 128655075131446) (lf 14161436819) (lf 14161436819)) (lf 16443154611) (lf 1777753) (lf 3178789)) (node (node (lf 32437673631771) (lf 16643981424) (lf 32437673631771) (lf 32437673631771)) (lf 33539064504349) (lf 1859683) (lf 3277139)) (node (lf 10773348927599370633250) (lf 7047094345) (lf 68727060930637) (lf 3187075)))) (node (node (node (node (lf 2617434119) (lf 9664053264) (lf 2617434119) (lf 2617434119)) (lf 88859811120682653817520134) (lf 13893214411) (lf 70926084153393)) (node (node (lf 25840603750411) (lf 376867) (lf 25840603750411) (lf 25840603750411)) (lf 26941189316623) (lf 114912791199944) (lf 8658067569)) (node (node (lf 30238247673863) (lf 15704342595) (lf 30238247673863) (lf 30238247673863)) (lf 101167352037526) (lf 136903761928345) (lf 3244337)) (node (lf 51129237069845) (lf 16980091053) (lf 1612345848116297766) (lf 3309923))) (node (node (node (lf 40133852274697) (lf 10939990040) (lf 40133852274697) (lf 40133852274697)) (lf 11879653543) (lf 7315628109) (lf 8389566549)) (node (node (lf 1187857) (lf 15704809578) (lf 1187857) (lf 1187857)) (lf 1466419) (lf 7852499029) (lf 3514795)) (node (node (lf 100615985488019) (lf 128657222615126) (lf 100615985488019) (lf 100615985488019)) (lf 16711622839) (lf 68725987057741) (lf 3473723)) (node (lf 1288081172555055126) (lf 1745101) (lf 108807456308923179341512744) (lf 3178861))) (node (node (node (lf 5033287691) (lf 10469269532) (lf 5033287691) (lf 5033287691)) (lf 58827026554891) (lf 52232104501263) (lf 13872528070710125068344)) (node (node (lf 5570256915) (lf 15704342574) (lf 5570256915) (lf 5570256915)) (lf 837768498751226002) (lf 12617996333166656897046) (lf 3522841)) (node (node (lf 10330573028832560988180) (lf 1876080) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1414163272302936090) (lf 6376054863) (lf 3342663)) (node (lf 1286289) (lf 127007083520135) (lf 1630362445917274154) (lf 3506547))) (node (node (node (lf 24740957921293) (lf 10603487262) (lf 24740957921293) (lf 24740957921293)) (lf 4094042157) (lf 53331750412365) (lf 14020102025498824900700)) (node (node (lf 46731190509587) (lf 12482797626) (lf 46731190509587) (lf 46731190509587)) (lf 16443220149) (lf 53332287348761) (lf 3309861)) (node (lf 32437673615371) (lf 68723570860061) (lf 128658163130530) (lf 3424599)) (node (lf 1417385) (lf 14027399367) (lf 110016824881924623227781164) (lf 3416479))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25f641582b311ad 0x17f24bfc5870bf9 0x260631186290502 0x260e243855b08c1) (w 0xf124c0c5871301 0x2641524985880e 0x262640487a2930f 0x1c52375c8090dd5)) (q (w 0x26363d3898b8fe2 0x263e4a585b112a1 0x16c44c8c50d10a5 0x253c28688569327) (w 0x1bc05c499592ee 0x25b44c8894a932f 0x26663f887ee9323 0x1f363f787f10f99))) (q (q (w 0xf124cdc4070a45 0x2024388499d8a32 0x1fbc3f887928e23 0x197c4cfc5730fdf) (w 0x268e2d8865a9343 0x70c4d2c6eb0f1d 0x1b0c403869a934f 0x26ae40487ea9353)) (q (w 0x201a4d6c8090f1d 0x1a6c3c789af9012 0x1faa4d9c5731363 0x268c2ce89b59312) (w 0x202439c49b78b62 0x20ba4ddc78f1373 0x20624dec96b0932 0x1ea24dfc8990932)))) (q (q (q (w 0x270e2d189c18d7a 0x1a6c4d7c9af0fd5 0x271e3f5865c938b 0x14b24d5c9ab0e49) (w 0xc8c18e49c9884e 0x273640487c89397 0x1a6c31489cf900e 0x126c24e83c493a3)) (q (w 0x275636086f493a7 0x17f43a887e90f81 0x1e6436745fd876e 0x275e10b82a28d9f) (w 0x1a6a4ecc7110f91 0x1b0440949db9022 0x1bc237ac6f50d36 0xc724eec7170fa2))) (q (q (w 0x12642b949df8226 0x278e09d84f293c3 0x27964b5822311f1 0xa924f3c06d0a65) (w 0x220c44389e984ba 0x27b60a481ce93d7 0x1a7432283790d01 0xac42de86248c8b)) (q (w 0xffc20384f293df 0xd41ed822a93e3 0x1e8e4e687a293e7 0x7024fac5ab09e5) (w 0x46c0e149f793ba 0xa24146869093f3 0x27f628d867293f7 0x1e424ffc3450415))))) (q (q (q (q (w 0x42500c7fd0ffe 0x1b0c3fd4a039162 0x281e3cc8796940b 0x1dc2504c7d10edd) (w 0x282e38c87718f32 0x15c2506c6bb0e51 0x6240084a0f934a 0x1ffc39d4a11830a)) (q (w 0x284250ac6ed1427 0x42508c18b1152 0x22d40084a179196 0x22a645480109433) (w 0x1c041db86b70ead 0x2036406869a9437 0x14ca4ffc34913fd 0x267250ec54d083e))) (q (q (w 0x1af438b45158a2a 0x286405a8926933b 0x249405a8010943f 0x288650f85591162) (w 0x288e2ad855f126d 0x1c443fd4a219442 0x289e191830c944b 0x249c50c842900f1)) (q (w 0x23542ac88d69453 0x28b640487249457 0x1cb2517c9ab0619 0x28c6379830d0d7e) (w 0x28ce2c785910d1d 0x1bbc3bfc7f10efd 0x20243be4a3589c2 0x28de50686ee8efb)))) (q (q (q (w 0x28e631486c10fa9 0x203a452c8a50021 0x1a6c38b8a3b8fa2 0x1c6a51ec2a70e2f) (w 0x15341e24a3f8d82 0x23b427e88fa9483 0x1ffc3fe4a4391de 0x291e35f86f2948b)) (q (w 0x15c2524c51b0cdd 0x27fa525c6bf0f2e 0xe2c1c789671196 0xa9c35f8718949b) (w 0x22c410546bf8de6 0x1d341db48b19276 0x7c40f9836a949f 0x163c2c8869094a3))) (q (q (w 0x27fe52889ff14a7 0x232e4b388cb0415 0xd261a2834913fe 0x1ade0fb86b70e01) (w 0x1c0635c87d90c65 0x14c2528c4290a65 0x15644474a5581e2 0x6641b74a578ac2)) (q (w 0xdaa52dc26914b3 0x29761c583ad050e 0xdba52fc38f06d9 0x1c443c74a61871e) (w 0x6540e74a63854e 0x24142ac890294cb 0x7bc0f9832094cf 0x29ae509872694d3)))))) (q (q (q (q (q (w 0x15d2536c30f06ba 0xb2c1ae4a6f9402 0x29ce404876894e3 0x28243784a758f1e) (w 0x1a744a84a7788ca 0x1a9c4a84a798d42 0x1a9447d4a7b8d46 0x1afc0de4a7d91de)) (q (w 0x262e4c587288d7f 0x70a53fc3230cdd 0x10a42964a81946a 0x2a162d885a09507) (w 0x42543c7a30c51 0x29a400848a19142 0x22b6456801094d3 0x295c49b855d1119))) (q (q (w 0x252c2ae88949513 0x2a362bc88969517 0x1574547c5791299 0xbd40874a91951a) (w 0x224c2ae8948821f 0x22d42ae88809527 0xa9c4ee81c2916b 0x2a5e0f7822a952b)) (q (w 0x204254cc2f705bd 0x70a379c6f30f32 0x1a944bb48118dea 0xdaa53dca7b129e) (w 0x19b254dc38905a6 0xc7254ec58d0b22 0x1f3a098c13105b2 0x13f447147cf8d7a)))) (q (q (q (w 0xefc2504a9f91aa 0x18e432f4aa18776 0x1ed640487b49547 0x1f343304aa58fd6) (w 0x9741af4aa78c46 0xdb2555c37f1553 0x8141a84aad874e 0xdb44824aaf83fe)) (q (w 0x105425185369563 0x2ad64ec86249567 0x1cf455bc7f10fb5 0x2aee0c581e29573) (w 0x10b2404c8090fad 0x2af629885370886 0x1f8255fc6390d05 0x9041144ac18d82))) (q (q (w 0x2b161f180369587 0xf12563c8090f91 0x2b2e2098ac9895a 0x2b363ec87ff0e4d) (w 0x1f5a567c4490aad 0xdfc3188683140a 0x1982502c6990596 0x16c45534ad18fd6)) (q (w 0x15d2553c6990bde 0xbe41b649bb9376 0x29143f64ad385e2 0xaa44c583088fdb) (w 0x9ca56ac2cb04ba 0x2b5e1b683730512 0x1aa256cc195016a 0xc37b8adb8fee))))) (q (q (q (q (w 0x95c12f8add83ee 0x2b86286865e95bf 0x1f62571c6391135 0x26ac1844ae58ffe) (w 0x2ba640487ea95cf 0xaa2575c1d91095 0xb6456c4aed84ba 0x764196884c95b3)) (q (w 0x7644244aef92a2 0x2b8e571889c95e3 0x1aa635586a90005 0x9cc1c582870759) (w 0x14342ba46ab84ea 0x2bd650987a495e7 0x1a1457bca450f95 0x2bee258853095f3))) (q (q (w 0xd6a57ec6390c65 0x1ae439d8aff8596 0x26741514b018e26 0xc344d586609607) (w 0x2c163ff87129357 0x6cc2ab4b078e76 0x2c2626285568367 0x8a2585c2cb0615)) (q (w 0x102c027422983de 0xeb2205c229158a 0x9744714b0d874a 0x156c4754b0f9222) (w 0x156c4994b1191de 0x156c4a94b1392a2 0x6542984b15926a 0x2c6603b8536962f)))) (q (q (q (w 0x20ea58dc2170619 0xb2c1b04b1d865a 0x2c8610b82a8963f 0x1a0a360c6c10e85) (w 0x1d0e34c854306fe 0x21b2570c32d15c1 0x2c961bf8b2383aa 0x2882593c113039d)) (q (w 0x85c2d14b29816e 0x7d42c5857c9657 0x2cb64dc87fa8afb 0x1caa597c5430cfd) (w 0xdcc4824b318d7a 0x2cd615f82cb1667 0x2cde1848acd0c65 0x2ce649385591249))) (q (q (w 0x198259dc50d15e1 0x18a259ec5750fde 0x1a6459fc4990566 0x2d0e2d886609683) (w 0x222a3b4c9cd0ed1 0x223a4e6c55b0aba 0x27364e689270ac6 0x18dc3474b45884e)) (q (w 0x2d2639d8b1e968f 0x2d2e11f82471589 0x1a4a5a6c98f0c49 0x21325a7c63706ea) (w 0x22125a8c83b0aba 0x29025a9c8ef0aba 0x2d562968a418a92 0xa9259cca231671))))))) (q (q (q (q (q (q (w 0x1a6446b897d156a 0x65c2578536956b 0x22d645a801096af 0x2b525acc4cd0ca1) (w 0xbdc3494ad5842e 0x1f6658287d896b7 0x2d7631785ed168d 0x2d7e46b855d1105)) (q (w 0x14e45b0c6370d25 0x2d960cb853096c7 0x29025b3c4290a6d 0x225a5b4c52d07b2) (w 0x1eea5b5c94d0aba 0x2dbe39f8b6d8fa2 0x2dc634a82ff0d1d 0x1ea25b9c2f70ca1))) (q (q (w 0xbfc3284b319662 0x2c7a5bac6950d1e 0x1a3a5bbc5a315ea 0x1ffc3db4b798bda) (w 0x22b25bec72716f7 0x2baa5bfca190ab6 0x2dbc2ee4aeb865a 0xe3c3494b6f86be)) (q (w 0x2e0e26384b09703 0xd7a5c2c38f0d21 0x2e1e35c83750e76 0x1ee25c4c5ed0d29) (w 0x18bc2f087db0fe2 0x2e2e360835a8fb7 0xa925c6c7cf1681 0x2c143db49d993b2)))) (q (q (q (w 0x2e3e2f082a5160b 0x2e46480855b1209 0x2d2638986b91691 0x24b25c9c4d10d29) (w 0x2bc25cac94b0ab6 0x2c4c577832d0ab6 0x1dd63fb877495e3 0x2cf624c85b11679)) (q (w 0x1d343b0c7f70ec1 0x24d25cbc3b70836 0x2dc4504b998c72 0x2e7621385369737) (w 0x2b5e1b981f115ad 0x14045cfc6991685 0x2e8e2f786849743 0x2e9605b8031039d))) (q (q (w 0x13c45d3c40107d1 0x11642d14ba989ea 0x1aec3db87a70bc2 0xaa438987150d72) (w 0x189a22cc57904ba 0x1fc43d347b78bde 0xc401a84f48f4f 0x2eb626583c49757)) (q (w 0x2ebe22489f109e2 0x2ec6016803508f5 0x15e43978ac10c69 0x63c0e74ac1861e) (w 0x2ed622185309767 0xa8c2cf85d70c49 0x133420783c4976f 0x2eee1f184f49773))))) (q (q (q (q (w 0xc345dec98b0545 0x2f0615f8320977f 0x18e432f8ae90c65 0x1b0c3eb862e9787) (w 0x18342be47d78af2 0x167a5e3c5eb178b 0x194a4dacb9f136a 0x2f26335867305f6)) (q (w 0x189415185970bb9 0x1af43e487130f76 0x1cec39f86c30d72 0xdfc2f7835f0e72) (w 0xdca35cc25d0d32 0x29ac1854739857e 0x1eee5ae85da8e77 0x16bc535c6370cd5))) (q (q (w 0x1c543d48bb696bb 0x1b0c35d86bd0f92 0xc3439287290e56 0x85c34c832d0b62) (w 0x19bc12685ce8d77 0x1e8c2d046bd8cd6 0x1aea361c6990c52 0x10ac29b47298566)) (q (w 0xa945128684976f 0x289634c825d0bde 0x2a5a38dca390e35 0x28e6190831d0482) (w 0x13b241fc83f0021 0xb2c39d4bcb88de 0x2b6c3a6473b963e 0xec3a6c3b70006)))) (q (q (q (w 0x58408180fd007e 0xb2456e40fd82be 0x2a1c2cf42c98582 0x2a1e34c85b1042e) (w 0x2f220fcc1f90021 0x2dba56dc66b0b22 0x8ac18d4bcd84ba 0xdba115c201066e)) (q (w 0x286c0fb4bcf8716 0x2f4e258853697a3 0x1a525eac32111d9 0x13343474bd786ea) (w 0x2ef65de830e97b3 0x11c1e24bdb842e 0x156c4a640478406 0x156c46b4bdd925e))) (q (q (w 0x10041f34bdf91a6 0x1f4e3cc87d287cf 0x2f862a684210a65 0x19ba4f1c51513c5) (w 0x13c25f1c66b049a 0x20825f2c4f50802 0x33a5f3c8cd0132 0x2f425f4c449089e)) (q (w 0x26942b74beb850a 0x14b40b88539037e 0x2ed65da853697db 0x2fbe2b0811d037d) (w 0x197a16ac2d50639 0x18e44d7c69b135e 0x2fce4d8856e97e3 0x10b25fac2970d1d)))))) (q (q (q (q (q (w 0x2fde298852d00ea 0x28de1858a370385 0x18d25fcc19506d9 0x176a1acc5e106b2) (w 0x10140264bfb8bde 0x5dc0df44058052 0x14344cf866097fb 0xb0c5e8499f8b62)) (q (w 0xf8427a4bff894a 0x1a6c37981c09803 0x1f4c3cb46f3814e 0x16cc24986228f2f) (w 0x7dc25e8a1a8fa7 0x15cc53a84609437 0x301624386229807 0x28d60958a35037d))) (q (q (w 0x15ba603c4830ae5 0x8fc54b4c098a1a 0x3036405869a9817 0x202a607c54317e5) (w 0x1ff634d87fd0ffe 0x1d5c1db480b8cfe 0x30463fd86808eaf 0x167434d8a3b0f51)) (q (w 0x1c923d4c8e10b62 0x26b42b54725935a 0x1e8c2ce4807900e 0x1e643c149ad8c46) (w 0x28ee36088128f07 0x1a12609c69b06c2 0x30561bf835d165a 0x1cba60bc9a5037d)))) (q (q (q (w 0xc2c409872f8e96 0x4841968c198d36 0x13b401984f09837 0x30741f484ec983b) (w 0x26964d281c087d3 0x2a5a60fc9c51345 0x308618d831d0062 0x2102611c7a70b39)) (q (w 0x4ac0df43438686 0x273e4e7869a984b 0x137a613c5b10b39 0xc72614c7930efe) (w 0xd0c4664c2b81e2 0x1d463a883b68687 0x30b63118af70cfd 0x173a617c33f063d))) (q (q (w 0x18dc3414c31848a 0x30d6618831e9867 0x14b23aac755076d 0xa042fe4c378842) (w 0x13c409988408bfb 0x1a6a61cc4f70a1a 0x66429b4807900e 0x28ee51d869a9877)) (q (w 0x238261ec12b0615 0x1ea446e4c3f983e 0x30fe61f88dc8f53 0xdb251dca3b06b9) (w 0xf344c14c41871a 0x31161f084ec9887 0x1192623c09b0381 0x13cc3b78c49878e))))) (q (q (q (q (w 0x204440781130fa2 0x29dc0e0476f8d36 0xcfc3374a778136 0x43e074810e9897) (w 0x89a16fc1f305bd 0x7bc116422783de 0x19462c88650845b 0x15fa329c5910ca5)) (q (w 0x7cc16e41f583ea 0x9be0f8826e85bb 0x9ca138c1f104e1 0x1644327427383e2) (w 0xb6e0f982da8aff 0x182213ac1f104e9 0x16342e646098b1e 0x173e2c685ce8b9b))) (q (q (w 0x182a2e8c58d0ba1 0x163c303460b8b1e 0x193e0f98a988c0f 0x2b0a54cc0b51735) (w 0x16445dc4ac383de 0x2d662c88b589737 0x9925b9c59116e5 0x7bc4f9426583d2)) (q (w 0x268e35189a293e7 0xf5a2dfc5850b7d 0xec420e43d7875e 0x106e1d8841a883b) (w 0x1702133c1e904cd 0x16142e145c18b0a 0x191e2c486468b87 0x17fa168c1eb05a1)))) (q (q (q (w 0x161c2fd45ff8b0e 0x12ae1d984aa8bf7 0x87a131c1e904c5 0x79c10e421f83ce) (w 0xf561d783d4843b 0x15ea1e9c3af07a5 0x15744fc457b83da 0x28865108a8893f3)) (q (w 0x2782570c6a515c1 0x1a8c4f749e18d4e 0x26de35189b693df 0x250a1a4ca4d0691) (w 0x7c43554a4d95d6 0x2bae57889cc8d57 0x2b7a115c1fd0455 0x156c6014adf83d2))) (q (q (w 0x29de2b18a7695e3 0x267a56cc00f15b1 0xecc5ff499f8d4a 0x2cf63538b3c9773) (w 0xa359c6b30005 0x1ab400146b58d6a 0x1abe35780028d5b 0x38a001c6b10005)) (q (w 0x1bdc0fb40e38da6 0x1b4e37c81f68d63 0x7da37bc6fb03ed 0x1bfc0fb46f98dfa) (w 0xbbe39182ee83ef 0xeda37dc74f076d 0x1e342b243b78ea6 0x1bf6409869a8acb)))))))) (q (q (q (q (q (q (q (w 0x1b8a34dc80f0d35 0x1fc436d46e38ffe 0xbbe3f882ee8db7 0x1b72366c7d10d99) (w 0x1e6437346dd8f32 0x38e3cc80e28dcf 0x1b7a368c74b0da1 0x1d2c37446df8e96)) (q (w 0x1bfe3fb879c8dd3 0x1c22391c7f70eb1 0x1fe438547098fee 0x1d2e3fc87628e17) (w 0x1b4a356c7f90d59 0x1fe437d46d38ff2 0x1abe3f486ae8df7 0x1d4237bc7e90ded))) (q (q (w 0x1f1c001474f8fd2 0x1be63e386f88007 0x1b621dbc7c7076d 0x1e2c3ae46d98f16) (w 0x1d4e3c587788ea3 0x1d52359c78b0d65 0x1d2436347558f16 0x1b2e3a486ca8d8f)) (q (w 0x1c1a36bc7490dad 0x1d2438747078e92 0x1cde3a487368e1f 0x1ad23a3c7490e8d) (w 0x7bc00846b58e92 0x7f60fe801083df 0x420f2c1e50021 0x7cc00841f183e2)))) (q (q (q (w 0x7ee0fd801083e7 0x423a4c8810021 0x230c00847599176 0x1d8e43080108ebb) (w 0x423bcc8c70021 0x2074008478b917e 0x26004820a8023 0x82a006c00d0415)) (q (w 0xed42bd400f801e 0x162c0fa420b8b06 0x15ee2638b7283eb 0x27fa3c6c44b0c11) (w 0x15846124799871e 0x1f1e0f58bb88f3b 0x1f46006800903e5 0x2f423f4c3f517a1))) (q (q (w 0x9ca2dbc5b70b72 0x3c451c47f180e6 0x3d456b47f7800e 0xf1c23d47f98016) (w 0x203e4e786268fff 0x220a409c72f0615 0x2db434d481d8382 0x218646f88e117f6)) (q (w 0x1a4c440c2970c11 0x4a409286b49177 0x1bc13941298386 0xdb41b9838b117f) (w 0x231e57b86809187 0x22824ffc6b50ef5 0x2bde006800f0012 0x2ee63428b2d06bd))))) (q (q (q (q (w 0x203a5ffc38f0d29 0x1b405c480f8bde 0x30960c588ce9807 0x14c2626c23f0635) (w 0x137c627c1710946 0x276c52381be98a3 0x31563fe868298a7 0x220a62bc4c70d25)) (q (w 0x44c2794c59837e 0x277e15f89de98b7 0x1ec262ec6370c5d 0x1d543e147b18eaa) (w 0x1f0e14185fb8bf6 0x15e44d18aa517f5 0x184446e4aa58c72 0x31860ca853298bf))) (q (q (w 0x13c460e80ed1141 0x14b4298807518c7 0x7456e4c65895a 0x17e42fb8bd098cf) (w 0x64c0c788a098d3 0x31b64e7862298d7 0xf52637c5ef0c45 0x1a3a1eac6b50ebe)) (q (w 0x31c632488bb9176 0xd0a639c1710a65 0x105429643438f3a 0xc8c31b866e98eb) (w 0x31e607b87f698ef 0x1a3c34a82ff0ca1 0x31f63ad83d698f7 0xf5a57bc8db15ed)))) (q (q (q (w 0x118c4c18c7f803a 0x2943a64c81890e 0x201e24388069907 0x154e2a985550789) (w 0x2f623e2c6b70f89 0x31fa5eccc7b0996 0x1bec23184610eb6 0x1972642c5090ad2)) (q (w 0x321e2de8629046e 0x7da644c5ef0cfd 0x82c3184c8b8462 0x323e09b84f2991b) (w 0x31fe2318c7f08c1 0xf3c270801908cd 0x10e42198460879f 0x17c00c86b49923))) (q (q (w 0x31ea649c46508c2 0x1a0264ac68f098e 0x26ca64bc62704fe 0x326e4708c99890e) (w 0x1e1c2a34c9d953e 0x38425547878e9e 0x318a64fc6310c5e 0x14c421584210a2a)) (q (w 0x2282650c8db0a5a 0x14b429984af0312 0x118402f841c9947 0xf6c4f14ca588ca) (w 0x108421583c51142 0x12bc4504ca791b6 0x108446d8ca113c6 0x7744204ca98856)))))) (q (q (q (q (q (w 0x32ae2a188630a1a 0x1074652800107ad 0x1d3c642875b0eca 0x15a428185090df6) (w 0xf1c4f18ca28003 0x10bc2a08c9110c6 0x32842578ca70002 0x234446c88db0ba6)) (q (w 0x3194286884109ae 0x629c84f711ba 0x3166089813718b1 0xb3c31a85d91825) (w 0x220c4678c531926 0xf944508c6b0332 0x5c462c84f3078e 0x14b429984a3095e))) (q (q (w 0x23643ab8c85082a 0x135c29c889f11a2 0x15a4281850909ee 0x1bf44ea850d1082) (w 0x276c3b8880d156e 0xb141314c5991ba 0x9e4319870b03ee 0x16f43ad875100ba)) (q (w 0x31fc2ef84a30cae 0x2fdc311862708c6 0x3164217843f0866 0x2364470800111be) (w 0x142426b8453113e 0x2dec4068ab70ad2 0x1f3c4ed8771181a 0x32744718c9b0d36)))) (q (q (q (w 0x10fc2fe40018a72 0x16c42fec6230c52 0x23642e988e10e17 0x13ca3a8c8e311a2) (w 0x10cc2ed4c59878e 0x17cc6454c85887e 0x167c47086230c52 0x1dd464f863d0cae)) (q (w 0x15e46428755149e 0x1f3c000875111be 0x1a6c3d38ab716f6 0x2364655880d181a) (w 0x327426b889f11a2 0x326c2b485030a12 0x6242ab400191c6 0x1a0c500856e8ea3))) (q (q (w 0x322e144826e9403 0x18c464f80e113fd 0x14432b821b0c5e 0x2284466859d0b46) (w 0x13b460e813d078e 0x227c4688c3909e2 0x210428184fd09ee 0x18e464440e18a1a)) (q (w 0x260c5208c7493ff 0x30e627683c707b6 0x4525ca4b13b5 0x14ca000c8e1090e) (w 0x32260cc8c758856 0xdb264dc41508c5 0xe541394c9d8a52 0x30a42b74ca186e6))))) (q (q (q (q (w 0x329e2a1856e9853 0x13ca655c0a10e99 0xbcc16e4cad87ca 0xdcc658c36f195f) (w 0x2842a0874c9967 0x61c1b74cb58382 0x3d42584cb784da 0x3cc18e4cb98a66)) (q (w 0x1fe607b87f89977 0xa1c3f84cbd8962 0x9ac1b74cbf86da 0x17dc3114cc18716) (w 0x128c3194cc38902 0x331e20a8532998b 0x235a664c42d0a65 0x150c2b840018002))) (q (q (w 0x21040e888629997 0x15cc2b884ff0a86 0x238424389db140e 0x3336472888311ae) (w 0x152e2a7854b0789 0x13ca2a7c1471959 0x22841ee8ccf828e 0x1084564c42b1592)) (q (w 0x60c2988533095e 0x15cc2a184f710c6 0x121c4ed8a070ae2 0x239444188db11c2) (w 0x334e2438a4a99a3 0x335e29c8cd591c2 0x235c66688d519a2 0x32943b08a4e999b)))) (q (q (q (w 0x13ec1e6843319a3 0x336625d84871886 0x14cc5f084af1591 0x18ca564c8db0a62) (w 0x1d9431b86af059e 0x119465286bd00be 0x128c1e383dd1306 0x30742a088cf09e6)) (q (w 0x4c4318195028e 0x23545648c6b0306 0x15c42b984f719b2 0x282450388e1090e) (w 0x203434d89db156e 0x236446d860d11ba 0x174c441889f11a2 0x235c6668cd70002))) (q (q (w 0x14fc3d885c09593 0x15cc11c83f90a76 0x281c31186270ae2 0x333634d89db0f9e) (w 0x333266dc33f0759 0x164c47084870bde 0x432a88d111b2 0x176a666c8e511be)) (q (w 0x76c40f4cdd8cf2 0x18ba670c48919bf 0x14cc251841519ba 0x150c43181830a62) (w 0x338e670857099bb 0x2adc5bd8a0719ba 0x15e44068c0d13b6 0x237c4418ccd11ba))))))) (q (q (q (q (q (q (w 0x337656488d711ca 0x14cc25184150f75 0x59433747bb8a62 0x135c27f8b831082) (w 0x150452787231902 0x73c07881d510c6 0x260c23183f1011e 0x23642988533082a)) (q (w 0x12ec27b859311a2 0xbc416f4c8191c2 0x894672c321063e 0xfe45e84ce7828a) (w 0x17b431186270472 0xdd41bd83770d2a 0x339c46682cb06ba 0x60c46788630a82))) (q (q (w 0x5c40ca8c6b031e 0x15cc25d88e11902 0x28243e78a070ae2 0x303434d89db1426) (w 0x444f88d111b2 0x33a627b85729903 0x168c27983cd11a9 0x514190820d006a)) (q (w 0x33ae15f82cb119a 0x33ac1ae8b4f0c61 0x65463584f7119e 0x281c3dd857302e2) (w 0x1e9c55b8a1316f6 0x15e44068c0d13b6 0x237c6708c8111ba 0x2b2444188d719ba)))) (q (q (q (w 0x276c5038ce29593 0x2102640c5391106 0x13dc3374cdd869a 0x235c6408ac899c3) (w 0x13cc0478c489593 0x4942714c81839e 0x11fc6554ce38952 0x118423384a50906)) (q (w 0xf341e78ce309ba 0x145c28983c4879f 0x15cc66c85709957 0x281c34d8a090ba6) (w 0x1aa266cc48713b6 0x23345278633059a 0x15c40a585050cf2 0x128c25788a10ae6))) (q (q (w 0x32a427684f31082 0xf1c1e883c90142 0x33ae039826e8cf3 0xf12676c14b1959) (w 0x2382677c51f0a3a 0x33c646888d919b2 0x10ac231867908c1 0x227c46888d9082a)) (q (w 0x218c1af8c248cf3 0x15c40b885430cfa 0x19e429985eb04a6 0x16bc3118cc30bda) (w 0x2adc47288db1792 0x28246068a13101a 0x276c503869b0f9e 0x463288e1090e))))) (q (q (q (q (w 0x2354470848719d2 0x15f456488d719e2 0x183446e89db140e 0x13e40508c828cf3) (w 0xf3467183cf08ce 0x2f221e7c47f0906 0x11244c2467d89a2 0x13dc2b749858996)) (q (w 0x320e0bb835e984b 0x235a661c6530cdd 0x19e633c853919aa 0x326265cccb90a59) (w 0x31743354cd589ee 0x14142fe85af0b2a 0x210425185730ae2 0xf1c1e48ca909da))) (q (q (w 0x234446c841508c2 0x1f4a2cac4870ba6 0x1d3c3df83f91302 0x324465287650ec2) (w 0x44c25d84f3078e 0x121c2b981bf0ae2 0x23542ca853302e2 0x174c46888d919b2)) (q (w 0x28244068ab70cee 0x281c523869b0f9e 0x165600088e113b6 0x16bc2fec34d0ce5) (w 0x238466a85949303 0x2b2446b860d11ba 0x165646b8cd70cf2 0x19e6062815b0385)))) (q (q (q (w 0x19cc27985a9063d 0x61429845a9827a 0x328c21188a1095e 0x190416286309947) (w 0x236438786b704c6 0x18fc33f4263913e 0x16d413187570a76 0x1774311862704f2)) (q (w 0x17bc20c84170fa6 0x23644708861090e 0x1fec3e4857911a2 0x2dec4068ab71352) (w 0x333446e88df181a 0x98e2ca88d711ca 0x1e0c3b883cf08c1 0x2fbc1a143cf879a))) (q (q (w 0xf3c20a853502e2 0x19ac31b862f0946 0xf342ce85af0ce6 0x291c44f88d111b2) (w 0x18bc5ae859c8687 0x13c427984a3078e 0x1eec0b88c530226 0x276c000834311aa)) (q (w 0x2dec4068ab70f4e 0xd0e46e8579181a 0x260c46784db17f9 0x32e457b8415072a) (w 0x1a543c386490c96 0x188c2f685f10d1e 0x234446c85af0b8e 0x13ec25d84870cee)))))) (q (q (q (q (q (w 0x237c56485fd11aa 0x235427f88410002 0x1dc452387c911ae 0x121c2b9857113b6) (w 0x26a43c7826311c2 0x233a1e7c8d70b2a 0xe8c1ca88631906 0xdd43178af70bae)) (q (w 0x1a3c34a86370c96 0x16bc2e386230bda 0x90418a82268747 0xc5627985ad0062) (w 0xb340b883f91969 0x2334299862310c6 0xc8420a85d51946 0x16ac2758983078a))) (q (q (w 0xc541e383e507b6 0x18dc3178633057e 0x128c1d186730cd6 0x31943b78c39014a) (w 0x15cc2b884bb079e 0x227c46888d911b6 0x291c4d487c90f1e 0x203455b89db0ee2)) (q (w 0x23842438c0d1426 0x165446f81f504c6 0xd0c00088d71592 0x165446f8ac911ae) (w 0xe8434a400184c6 0x192c19c866c84c7 0x466a88e08687 0xc54339400191ae)))) (q (q (q (w 0x21d1c3db062b 0x1a52000c8d719ae 0x1a4a1e7c603072a 0x17aa2cac64b0722) (w 0x2f84300869506ce 0x3cc16e45d58842 0x2382387c36b06de 0x17523b7c5af0c46)) (q (w 0x10245e44ac9978a 0x2adc3174b5d8776 0x16bc2d04bc5901a 0x319617f86529873) (w 0x171c641c3410ce5 0x173c10086529947 0xbe41cf8af69953 0x32d608d81be95ef))) (q (q (w 0x333622684450a59 0x31ba66ac4490789 0x15dc2f54c6f890e 0x335e1c583ac8aef) (w 0x3366000860f11a5 0x338e27b8bf311ad 0x2e5a674c6370cd9 0x177431f806580ca)) (q (w 0x130c4e44cf18cfe 0x23c54c881c9393 0x33ce20f8cb8903b 0x1af2326c64d0cdd) (w 0x191a67ac3bb0c92 0x33de317863505ce 0x234a67cc6030d21 0xf1267dc0010c22))))) (q (q (q (q (w 0xefc6794c7198e2 0x21842f78cf099fb 0x1fec00088d111b2 0x237c6068b7b1352) (w 0x12f45f94cf191c2 0x128c3ad862f0df6 0xf1c01184ed07a6 0x234446c859d0b3e)) (q (w 0x2adc3d388d50002 0x2da427644bd901a 0x18dc20a862f0946 0x16bc30b866b0bb6) (w 0x124c67888e5097a 0x2dec2b888e1091a 0x2034606878f156e 0x183c46f85791352))) (q (q (w 0x446988db11aa 0x19ac218876e897b 0x19fc3e9863719e2 0x1f242bc88610bde) (w 0x237c46e89a90ff6 0x136c408476f91c2 0x12642b84b6997e6 0x2da444180b3103e)) (q (w 0x4469847b011e 0x2ce1e389a90f1e 0x17b43378af70d21 0x233410987c695ef) (w 0x18bc31882bf0636 0x172c57b86370cca 0x176c1e285f10be6 0x8340598415083e)))) (q (q (q (w 0x16bc2ce859f0796 0x446988d911b6 0x203455b87a70af2 0x3372059cc0d16f6) (w 0x2cc3398bf309fe 0x23843b788e519ea 0x12f430788df11b6 0x2ce00088d311ba)) (q (w 0xf2e26c89810b39 0x1e3c059847d0ae1 0x338c46b8cfb1352 0x7040ba81288167) (w 0x1dbe3cb8626897b 0x18c23e3c54b0a65 0x27224c0c6410586 0xafc18e49c98996))) (q (q (w 0x2da6234852c95ef 0x1bea3f7c7ef0add 0xf4c470875b091a 0x16742cf80230ae2) (w 0x384251862f0cae 0x23645f985090a06 0x1e3c2bc800111a2 0x203455b87a71352)) (q (w 0x38626b88e311ba 0x17cc31282790bb9 0x167c3aa823303ee 0x123431d863d0cc2) (w 0x238461f85b10926 0x15e444f88d111b2 0x1e9c4d487eb0f92 0x23746068b7b101a))))))))) (q (q (q (q (q (q (q (q (w 0x38454f856b187f 0x237c47189a90f1e 0x337637d875a81c3 0x235c66c8cfb01c1) (w 0x84c2cf40b38166 0xe3c1b540e18b72 0x338e316830a8b73 0x1892678c12b0385)) (q (w 0x19b41d685af0556 0x3406079853099ff 0x1f92168c72105a1 0x1e5c2b947218eaa) (w 0x1f4c0324d038c46 0x21845bd87cf0bba 0x23642bc8c0d0d36 0x23842f7800111a2))) (q (q (w 0x13f42b9406591be 0x33640328c5e8fa7 0x14fc29d800111a6 0x19647288d70166) (w 0x3002430c2610bc1 0x196a472c0f501da 0xd3c3394c5f8fd6 0x63c441434f8b8e)) (q (w 0x23c0b8881d0382 0x1ad413088ce903b 0x8c64f84a9071e 0x1a3c2ce859f0c6e) (w 0x176c2f686170d2a 0x293c20a87750bc2 0x128c25b852d0eae 0x14e444f88d111b2)))) (q (q (q (w 0x33da441c579190a 0x220c31784bf0e42 0x15cc6428c3f0926 0x1e3c5bd8ae50f4e) (w 0x15e44d48c0d101a 0x236430788df11c2 0x19dc05988d711a2 0x237400088d300ca)) (q (w 0x2a0c63144bf99f6 0x220e22583c48e43 0xf643d486bd11c5 0x18bc23d8637078e) (w 0x236c39084a30a56 0x33da3d4c00111a6 0x1d5442087e50796 0x2a7c27e84fb09fe))) (q (q (w 0x19dc46888d911aa 0xf2e46e857909ee 0x1a4c347844b1101 0x1ea4251862f0c6e) (w 0x1eec40e83cb0e42 0x2dec57287a7190a 0x276c606880d148e 0x12ec30788df0af2)) (q (w 0x33ec46e84bf09ee 0x14e446b800111a6 0x19b2000c0650166 0x2f8c1a084e7186a) (w 0x2ce1df860880cb 0x27841e5c7970c51 0x145464744bf8932 0x1ea615f831a8e43))))) (q (q (q (q (w 0x19aa40ec64b0cdd 0x28da440c68f130a 0x1a9c4704a378236 0x3dc25840018002) (w 0x600088d6986b 0x204a61fc34b0ce5 0x18bc46787e10596 0x71c25182dd06da)) (q (w 0x27c427681130282 0x1a421ffc8cd07fe 0xaac1d648138526 0x323e266865298c7) (w 0x1dbc4f04cd98cda 0x1054621476f8932 0x28062a18a009887 0x33ee31485af0ce5))) (q (q (w 0x7ba682c5af0c51 0x14da683c03101e2 0x342625784f508ea 0x13ca685c1371085) (w 0x14346854c499892 0x1a12521c8fb1486 0x16f46344d0b86fe 0x9b41b94d0d8b76)) (q (w 0x344631c88fa9a1f 0x344e0be817f0d69 0xdca68ac1950a6d 0x229268bc36f05e6) (w 0x24479800f001a 0x63c09781ce9a33 0x347617986929a37 0x347e29980f50a59)))) (q (q (q (w 0x14c2540c11d1501 0x118a690c4cb0986 0x23cc68c4d2394ea 0xdbc079836a9a33) (w 0x23e415982a49a4b 0x11b42094d2784ba 0x153429b842d08ea 0x22d2216c5311482)) (q (w 0x2a9444c446d80da 0x2262694c89b113a 0x176c3dc8999173e 0x15e46948bd90bda) (w 0x2dac294841509ee 0x32ac44d832d168a 0x273420f851516a2 0x34a62ae8a931512))) (q (q (w 0x34a4695c6111129 0x2732694c55d139a 0x2f045a94d2d8c22 0x97458f83611783) (w 0x27343078b6b16be 0x5b4125804e9a5f 0x226c28d81e282db 0x5b418f8b53150e)) (q (w 0x2b1469788870316 0x183c54883e309e6 0x11f43088a8b1512 0x2064159817108e2) (w 0x1b044e6889916be 0xdac1c7865282db 0x80444d82dd0cda 0x2d4c5618229150e)))))) (q (q (q (q (q (w 0x183c5488b5f1132 0x92e4e686111516 0x1f7444e87cf0f6d 0xafc1b286350d2a) (w 0xe2c00444718d32 0x11c41b5831d05f2 0x974443824b0442 0x83461882a304a6)) (q (w 0x128c0038a3f02da 0x183c5488b6b095a 0x11f43088a8b1776 0x2a241f184f3130a) (w 0x2d7c40c82b31526 0x22720b6c9cd1132 0x1f843db862f168e 0xacc0b6824b8faa))) (q (q (w 0x126c22585331032 0x2a4c34c847d130a 0x226425183e309e6 0x183c5488b6b16be) (w 0x18445458a891776 0x92a0b6c3b9139a 0x1b44061424b8d32 0x1264228807b0496)) (q (w 0x11c61908b5280f7 0xa9c31a82171781 0x1f543e48a3f1012 0x17b4520807a968f) (w 0x2d1c3db8627113a 0x2c440c84990566 0x5b423d8bb1011e 0x223c54986990772)))) (q (q (q (w 0x2d7c44c84a307c6 0x2eec3078a9116d6 0x27343088a8b1512 0xacc5a38b4080f7) (w 0x2ec404780b11032 0x226c4cd85b108f6 0x2a4403d8cab0a2a 0x183c44c8a8b16be)) (q (w 0x13cc4478a930c22 0x2eec25684a307c6 0xd7a03dca89139a 0x92c34a86c106ea) (w 0x13d45d78b6882db 0x14b42658bca8497 0x2a244e683c5095a 0x52c5a9499b9526))) (q (q (w 0x14c40768d29116a 0x10a423484ed130a 0x223c4e6824b1336 0x2a2454983c5095a) (w 0x92e4e6849b093a 0x26b2234c0ed1169 0x15e457189b70ace 0x159e44d85b10d32)) (q (w 0x2f324cdc60f16d5 0xac23d49b786fe 0x26da5b4c3e31776 0x5c40cb88871522) (w 0x2cb45d14baf8ba6 0x221c596c37f1556 0x17bc5d788b50332 0x2ebe0b88a8b0d32))))) (q (q (q (q (w 0x152c42e85371336 0x22745af852d0a72 0x22643088a9316aa 0x2a244e6824b16d2) (w 0x2b423485369337 0x266c1ec84f508f6 0x92c4e68a8916d2 0x1a4c55b8c5c9337)) (q (w 0x22745e0c3750f72 0x9744db8b6f0bba 0x1144443885d0bda 0x5c429381990312) (w 0x16bc6114bcb8946 0x159c2ee8adb0f72 0x2874129889d0bde 0x2a440438bcb00f2))) (q (q (w 0x183c1e28b5f16d6 0x11ec1e383d909ca 0x2a2c4478a93015a 0x226412589cd0c22) (w 0x21e544899b095a 0x159e1f180b108f5 0x266e54484af1335 0x159c4cd80871169)) (q (w 0x21e12589cd1512 0xa9a4cdca410a61 0x28bc5cf4bcd841a 0x18445458b5f042e) (w 0x2264517c32d139a 0x226c27a811309ee 0x107c54484ed1956 0x308e54989cd010e)))) (q (q (q (w 0x2a240a1814b1169 0x34bc6118b529a5f 0x13b427a851916a2 0x27341ec80870852) (w 0x2b943dd45199512 0x32ac44d47bb96f6 0x308e2d785b10826 0x2b14698cd2f16a5)) (q (w 0x308c2cf820d042e 0x2d7c54887bb0f4a 0x2c402286111516 0x12bc2958525116a) (w 0x2a2454983d90a32 0x2734214841f0496 0x22640438b4516d6 0x13d46948d30808b))) (q (q (w 0x27342148a8909da 0x1fac4e58b9e8a33 0x2a442d8859d1312 0x2a2425684f109ee) (w 0x272c1f088949397 0x144c694889b16a6 0x22d407680f309e2 0x14c428c83c707c6)) (q (w 0x1141e28a41095a 0x2d144478a891526 0x27340438429083e 0x11cc4e640459132) (w 0x2a9444d4513810e 0x12bc27684f71956 0x226c2868aa49a63 0x1e9c2cf4aa5913a))))))) (q (q (q (q (q (q (w 0x2fec10b8d338f72 0x2a441e28b531846 0x13cc2568d2f004a 0x2d7c5528cab09da) (w 0x34c445a89e316a2 0x92c4478a891526 0x2734214841f082a 0x22640438b4516d6)) (q (w 0x2a2c2898045113a 0x126455340459a5a 0x34bc5a9832d1132 0x22740228819111e) (w 0x226c27a84f716d6 0x13b428a8b511956 0x1d42043ca931512 0x10a429685370996))) (q (q (w 0x2a2427689cd010e 0x11ec5b48c02810f 0x13b42968537130a 0x2a4c043841f0497) (w 0x21e02289cd1512 0x144e24c8a6f1745 0x217233ec67d0cd5 0x2d7c29c854b175e)) (q (w 0x2a4c29685371132 0xf8c5b5889d0b26 0x2a244e6808707b2 0x21e4e6808708e6) (w 0x1d465e48ca90d79 0x16c43178ac70c45 0x278e34c889b15c6 0x2d72338c6370ce1)))) (q (q (q (w 0x144a537c3c51956 0x221c42e837f0a86 0x1ec45a81990312 0x14cc3a884f709ce) (w 0x29bc1dc841f0892 0x223c4e68a930d32 0x12bc44e80451032 0x29be44c8a89095a)) (q (w 0x2d1c552ca3f1799 0x139c15987b70faa 0x11ec047875116be 0x2a4c34c83b9083e) (w 0x12b42518593139a 0x95c35b4aa79512 0xf4c3af8b5f0422 0x177431780230c82))) (q (q (w 0x26243da88090b3e 0x1a644d686230f92 0x21fc4e6845314ae 0x11440c84991122) (w 0x2b6a011c5ef111e 0x32ac1f680230b5e 0x2a4c5378aa7078a 0x12644f184ad0b26)) (q (w 0x17bc44780451032 0x2a4444c8b6b113a 0x8e04384a31512 0x8c1ec84e50ea1) (w 0x226424c85ef13c6 0x21c25184ad1522 0x27345448a9316d6 0x164c0228819111e))))) (q (q (q (q (w 0x183c4e64023913a 0x27343078022810f 0x26b617b82dc8047 0x17cc173823d1435) (w 0x3142ba8b410be2 0x1f242ee862f0c6a 0x2dec57286cf140e 0x27ac38987190e22)) (q (w 0x2244444887f0d32 0x221c12e82b30932 0x5e416780e293c7 0x1d94357874f01fe) (w 0x18bc3ed87df0836 0x17c444d88810c6e 0x1a645a086270b62 0x1264448888910fe))) (q (q (w 0x1d9207fc25d0566 0x17cc20d82e70dee 0x18bc31a82110be2 0x202415185dd0bc2) (w 0x1f543e48a3f0f6a 0x3fc08989f09437 0x25423d8a1b0812 0x221c12e89e3011e)) (q (w 0xacc448887f08a6 0xc4c16e40ff87da 0x13cc345864b06da 0x226c655866b0ce6) (w 0x18d24f1c5af0b62 0x20241298a6f8e72 0x278c5a087c91436 0x278e159889110fe)))) (q (q (q (w 0x286e2f68a1b0c4d 0x278c44380ff04ba 0x29042a6855110ba 0x114c34c85390a4e) (w 0x12bc251889110fe 0x189a07fc2b30932 0x286c0b649e38bda 0x5c40cc888704ba)) (q (w 0x1a6402880ff0a66 0x128c448887f08a6 0xc3207fc2b30932 0x18dc191862f159a) (w 0x167a50dc66b0ce6 0x286c2d78b410f46 0x2d4c10b87291136 0x52c08984e716a2))) (q (q (w 0x3fc45a807b0276 0x2734549889916be 0x2dac0228819111e 0x2a2454884af0946) (w 0x5b203dc023010e 0x11f422588990566 0x19c0b884a31796 0x14cc0cc888704ba)) (q (w 0x2a445b580451032 0x12bc1f188b5010e 0xf641e280231482 0x2a2425689cd00f6) (w 0x221a03dcb5f1526 0x18dc3ed825d071e 0x189c2f6868f0d2a 0x226434c84990566)))))) (q (q (q (q (q (w 0x14945af87bb0f96 0x2a4403d84150a56 0x11440c888f0946 0x1ee011808716d6) (w 0x34a41f1846909e1 0x2a0c29685310a32 0x226a07fc9cd1512 0x31c41e280f31396)) (q (w 0xf8c1ec8d2f116a 0x107c28c8b53078e 0x2a0c296853101fe 0x223c4e68a891526) (w 0x226403d8023010e 0x308c5c6879481ff 0x13dc4c2840f0aea 0x29042a683d909da))) (q (q (w 0x226424c80ff0a72 0x27345448a930d32 0x8c0228819111e 0x13ca011cb5f00f6) (w 0x34aa022c4ed1a0e 0x14c2011c9cd0046 0x3cc278807b8996 0x2cc42d140ff81de)) (q (w 0x6640cb88b482db 0x152c4378b2d120a 0x14b44a981710a72 0xf642398b550a6e) (w 0x2a4c34c84f51776 0x8c2ae894f1512 0x27343078b6b16be 0x2da44c28c1c88d3)))) (q (q (q (w 0x14a40768199116a 0x11a44e68a891526 0x25445178b508a33 0x13dc65585150f47) (w 0x11cc69784ed16a6 0x2a4c5da85370852 0x15744e6894f1512 0x1f6e23481130046)) (q (w 0x2da44e5c0ad1169 0x13a44c2824b08f6 0x3b44e68a891526 0x92e3ed852908d2) (w 0x29044378b2d12a5 0x92c27683d90a96 0x1a6429c8519120a 0x15744a78a891526))) (q (q (w 0x183c5b58b5f0046 0x92e3ed8171139a 0x4ec27b8cab0f45 0x22d420f8b53183a) (w 0x92c541852d1a5e 0x11a408987db01da 0x27345448a93129e 0x254a125c0230aba)) (q (w 0x11a62f685ef17b2 0x14664d18ae90c5d 0x23c4be8b470c49 0x112c23d8bb10ace) (w 0x31ec34982970c12 0x146431b863912a6 0x1a644a8898f08d2 0x8c2ae84ad0946))))) (q (q (q (q (w 0x14ac27384e509ee 0x183c5488b6b16be 0x18445458a890496 0xd2c0044297939a) (w 0x18942d7866d05f2 0x159c047897d168e 0x112c302847b1762 0x1a6434786930bda)) (q (w 0x14ac27384e50946 0x92c3078a9116be 0x32ac4e686111516 0xa5c011855d1526) (w 0xb1c07145199512 0x1bdc3578103022a 0x62c3b2886f0e9e 0x97c12b89050836))) (q (q (w 0x114c2ed85dd04ba 0x128c45989471232 0x2d7c0b880230aba 0x92c3078a9116d6) (w 0x1f7c4e686111516 0x2412071c7dd16da 0x1a541ba838f1552 0x16d42d980e30bda)) (q (w 0x2a2c0b880230aba 0x183c5b58b5f0c22 0x40e3f086c1139a 0x83410b831f16a5) (w 0x1f744e081030b3e 0x146431b86670c5e 0x2a445af84e70946 0x1844545824b0c1e)))) (q (q (q (w 0x32ac2178013139a 0xa5c28d8b511526 0xa6c2ee41039512 0x27045b686250b3e) (w 0x11c214dc6990f9e 0x1844545820d042e 0x159a238c9cd16be 0x1894311897d08fa)) (q (w 0x11c42cf89890f92 0xa6c3ee8635057e 0x8c2ae84a30d32 0x183c5488b6b16be) (w 0x18445458a890496 0x2c141514519939a 0x1adc15682570bba 0xb9c31f84710eae))) (q (q (w 0x38c31a862f057e 0x17bc28c85b50b66 0x10bc5a8810312a6 0x4c14b8cab0a36) (w 0x22cc4a389191526 0x139c011855d0946 0x2a445b58b5f0a56 0x2a2c544824b0c1e)) (q (w 0x1a52071c9cd0c22 0xa944a98713170e 0x20ac4be80990d72 0x9741e2844b0936) (w 0x11ec482886f080e 0x22d403681990312 0x2a2c5af8b6b01c6 0x273454986110c1e)))))))) (q (q (q (q (q (q (q (w 0x12b425780230aba 0x14ac0b88a8909ca 0x28fc15240e38496 0xa5e5a285328207) (w 0x1a6428cc71b054d 0x273423b85328acf 0x834699471b81c6 0x263c23480370bb6)) (q (w 0xf1465588b5081e 0x14cc20a841f0852 0x34b45458a910e36 0x2a4c071829716d6) (w 0x12bc011855d139a 0x2a2427384e5095a 0x8c2ae894f0496 0x1edc12e89d881c7))) (q (q (w 0x18dc3488952852f 0x18bc3db83750bda 0x2b943e4835f0bba 0x1c4c3888a1316f6) (w 0x128c34c825d054a 0x11a6011855d0496 0x2a1c38dca1b12a1 0x6646978b53042e)) (q (w 0x25f404c8469120a 0x11f4204849d1056 0x8c2ae824b0946 0x13cc089817116be) (w 0x1e8e54489cd07b2 0x11b623d802b08d9 0x27341ec84f30f46 0x1e8e544824b095e)))) (q (q (q (w 0x12bc4e684eb08d9 0x254a236ca890496 0x26dc2ee8b6f1782 0x241443785ed04ba) (w 0x19c0cc818908a2 0x11b427983e3116a 0x5c45af84af0946 0x2dac54887a3078a)) (q (w 0x253c3088a8b0c1e 0x12b407189cd0a66 0x15745498a890496 0x85c35f446d8046) (w 0x24140cc8d2f16a6 0x25f4089809908d2 0x11bc24d84f31056 0x1e8c1e2846d08fa))) (q (q (w 0x2d7c5b581711522 0x183c299894f1516 0x15744e68a930c22 0x2a2412584ad0046) (w 0x11ac4e6446981c6 0x2fec4a9446d88d2 0x167c3d28b7b0f76 0x2a2c5af8a91042e)) (q (w 0x104c30885af129e 0x34bc0128b5308da 0xf1445a83d909e6 0x107c214852b16d6) (w 0x38c2348415168a 0x12b425789cd1526 0x8c2ae8a890496 0x974659890481c7))))) (q (q (q (q (w 0x12bc011855d16be 0x92c07185271512 0x32ac335446984a6 0x167c31b85af131e) (w 0x1c5457287a70c5e 0x11ec0478b210e26 0x2a4c50e8a4107b2 0x15744a785270946)) (q (w 0x2a2c5af82170046 0x38c29289cd0c22 0x1ffa236ca890496 0x1e9c15485a3011e) (w 0x17743de87b9147e 0x11a423689530bde 0x8c2ae894f0606 0x18445458b5f042e))) (q (q (w 0x92c0718525139a 0x11be307894c88db 0x8c2ae89cd08da 0x1afe19f867288db) (w 0x28742d7898f1956 0x38c549824b0a4e 0x15744a78a89139a 0xafc59947a38046)) (q (w 0x1ee631a825304ba 0x1e9451f8ae50552 0x149c251859f0f56 0x21c5488b6b01c6) (w 0x2a2c12580230aba 0x25f44f489048f77 0x34bc03780ad06e6 0x2b9431a82bf08e2)))) (q (q (q (w 0x128c3d587a5147e 0x2a445b580e30a4e 0x23c545824b010e 0x2d7c011855d129e) (w 0x29844824471939a 0x2dac293825304ba 0x1574071824b010e 0x2c44e547ab8046)) (q (w 0x2a2412584af139a 0x16408281a88163 0x1bec35b86e300c6 0x10d42f987130836) (w 0x25f455a82a5171e 0x1d7c3a587ab0162 0x11c42ce83d30eb6 0x1e8c3dd82110432))) (q (q (w 0x11ec047894f16be 0x15441f683d910de 0x114c52b8a931482 0x14e445989471232) (w 0x2a442368b5316d6 0x2a2c011855d010e 0x38c29289cd0c22 0x2412082ca890496)) (q (w 0x94c12e87dd14de 0x149c2518ab50536 0x21c5488b6b01c6 0x2a2c12580230aba) (w 0x2c6058808f16be 0x2a5c100865300c9 0x139c28b8c2f1762 0x2c42d7898f0cfa)))))) (q (q (q (q (q (w 0x11b45a984ad1526 0x254c2f78a8b1522 0x18440438b6b020a 0x2a240718525139a) (w 0x253c011855d0496 0x2002032c0230aba 0x263c2f789ff0536 0x13943a8894f12a2)) (q (w 0x2d7c032847b07b2 0x14e42568a930d32 0x2a2c0438a9116d6 0x38c29289cd0c22) (w 0x4144a98a890496 0x11a2032c0230aba 0x1f8451f82a5067e 0x19cc33586370c5e))) (q (q (w 0x128c34c8629131e 0x25f4204898508fa 0x20ac5af8099129e 0x183c5488b6b093a) (w 0x11241e286111516 0x92c25680e300ca 0x2a24011855d1526 0x1ee41524087939a)) (q (w 0x1f543e48a3f1012 0x2a2c5b58a91010e 0x25f404c86110c1e 0x253c29384a316be) (w 0x11241e2849d1056 0x2a2412584ad01c6 0x15744e680651526 0x1ec1e240238046)))) (q (q (q (w 0x1ee0a08bb280cb 0x2904437837f1629 0x21ba043c9490a96 0x21c29940b183aa) (w 0x14cc227807881c7 0x6a607781f2820b 0x14dc29984c519a9 0xa6e327866c8497)) (q (w 0x2ea2234c5f50d01 0x9ec56e446d895e 0x64c0c78b7e84f7 0x2ed403244718046) (w 0x2c4c5758aa280cb 0x2c4c286864f8d32 0x1eae2868b3c8f47 0x5b62bc816d061d))) (q (q (w 0xd7a3dcc2cb0611 0x9744a647bb960e 0x2eec26184f28f7b 0x1ef448247db87c6) (w 0xb2c1908b108f7b 0x18344a547e1857e 0x1c441538217116b 0x122c4f1498591ae)) (q (w 0x18342be894f0bd6 0x26143e489b78d32 0x2c1c1ad4985924e 0x9744e6c2a51397) (w 0x2cd446b898517ba 0x85c153498586ea 0x18344a78b9512fa 0x262c18749d991ae))))) (q (q (q (q (w 0x22a2517c2171642 0x173c3364a578596 0x2a0e10b875894df 0x1e2c12e857916ed) (w 0x18d2544c2170c1e 0x1cf427a8ab70946 0x15e45448b1f078e 0x18443c5875904ba)) (q (w 0x29a445282cb0c1e 0x64c0c78c6b1152 0x3052544c171032a 0xb7c18e4a8b8a86) (w 0x2a5c10082411523 0x76c4be424199ca 0xa8a551c0231527 0x84456e4aa79692))) (q (q (w 0x71c5444aa98432 0x1e5c2ba4a898046 0x175c31747978f6e 0xd7c55c862e956b) (w 0x85c2cb88e7159b 0x14f466e45978546 0x281c2d1857507a6 0x239c43387df042e)) (q (w 0x9742eb8ab511fe 0x1a644ce89c10b2e 0x15e431745978b0a 0x189c2d985970fba) (w 0x165e15986991682 0x165e2cb87d70f91 0xb2c1ae8ab90c65 0xd722ebc8f7121a)))) (q (q (q (w 0x15e4165862f1572 0x2ad646688cf0faf 0x165c41187d71041 0xb7c18e85d7156a) (w 0xdd417f86370cce 0x112c34a868f16ea 0x28cc1e2842f0936 0x11f430784f708a6)) (q (w 0x7640ed804e8937 0x165e1008229158a 0x7640ed81ff0815 0x148a2cbc597074a) (w 0x27c418e816b067e 0x175e2a18b2c82d7 0x5ac19f8c310535 0x8c0ec852319ca))) (q (q (w 0xd2c1d6416b93e2 0x5ac2cb840b1696 0x12841e081d90a46 0x27c424d861103b6) (w 0x60c293852b08f6 0x13cc5dd84a3032a 0x1c00987db07c6 0x5c401181c71512)) (q (w 0xacc411416b89ae 0x23d416586328537 0xb7c39e831d156e 0x18dc17f866706be) (w 0x1a543478b7506ea 0x97422585d712de 0x242c4b48875078a 0x1a640b588dd12ae))))))) (q (q (q (q (q (w 0x13cc3ed800702e2 0x149c0c181950946 0x11ec4f886110c1e 0x2a241f18bbb0a56) (w 0x2b320b5c023038e 0x1a5434783750c6e 0x150c4dd8aaa8817 0x15e4225840b12f2)) (q (w 0x21e448783c504ba 0x257c4b8896b11c2 0x11ec23e89f102d6 0x14ac293860f0c22) (w 0x5c434c81950306 0x13dc5dd84a30fb6 0x71c54483e309e6 0x1ae4058416b8046))) (q (q (w 0x2c646b8aa30046 0x15e44f888830815 0x254c295852708f6 0x5c4482825d0162) (w 0xf8c5dd84a30fb6 0x253c307894d11ae 0x71c4a486111296 0x6540b58a890046)) (q (w 0x94c39c40b18046 0x8a0b5c2a3061e 0x1892205c0b1039e 0x19bc2d78637118e) (w 0x139c29b444b8ce6 0x1adc1c185f90896 0x21342148329064a 0x50409b81471432)))) (q (q (q (w 0x1a641918aef0816 0x2a8c45989470162 0x8c0dc856512a6 0x155a205c4d708a6) (w 0x14dc51484ad089e 0x2efc21482530a66 0x1ec08981471432 0x8c10b840b039e)) (q (w 0x2a8c46b80b108a6 0x27b447781d510de 0x258a205c0230162 0xcb43d5444b953a) (w 0xe0438486b08937 0x18dc3a1868304ce 0x17e404884f70cd6 0x15d42c285af0b6a))) (q (q (w 0x2d043db8627054e 0x1f3c4ce8a07148a 0x7a4395872d0e4e 0x126434c8bbf061a) (w 0x33741e94565842e 0x17dc04a8597875e 0x30b42b386c30b0e 0x19bc33986370b5e)) (q (w 0x1a6427b850b0a0a 0x1d0c13345678932 0x1ac433687090c6e 0x2442c285af0bf2) (w 0xa9c5a0862703d2 0x28fc3e78a450546 0x1e5c3cd87950f22 0xca419285670aea))))) (q (w 0x1a6410b85650646 0x32cc46746b98932 0x1774342825306fe 0x1f243e587b5148a) (w 0x17bc2bc87b70d87 0x135c34c86b911be 0x1ae6307849908a6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,770094),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(17,1294431),(34,972895730300936330),(35,954875282531164297),(50,1026940026146586778),(61,118208171499662),(67,66800752493039338645856315),(88,968387729741168735),(89,130307833110700),(112,13208413748962376736809),(113,510092354318858448641131520059),(126,3122240455364105195389349438561857214248787978),(127,968391031967342739),(129,1950085030084952078),(130,7564074890814469292171),(135,116560246309013),(148,8296213658008971232580548327227402),(152,842274297670213779),(181,6288294749438710112992674367979542),(182,32342566019252728432476182),(212,98416425255046),(217,1135028616360984765),(242,80273610948643),(247,91819019944070),(248,94018043199622),(249,98416089710726),(250,1917155),(251,14905419600110310195234),(252,92918531571846),(253,95117554827398),(254,99515601338502),(261,194620672491619),(270,10847144907794660253702),(271,10847144912192706764806),(275,100066833784966),(276,126456052383911),(277,1035928531757318278),(278,126456052375686),(288,8486340044052466122886),(293,1026935627563204762),(305,139104060407965),(306,10994736874783114616842),(307,10994736881380184383498),(311,102266125508746),(312,128655344107691),(313,128654404575370),(314,128655344099466),(317,16616688737389691836617105506075492358),(331,2596457948433337526999429979430926),(333,6862837375892594237487),(356,16616688732438838669006218255830958086),(360,14757656497436332810258),(362,828762948898046099),(365,102266796671155),(366,100067639189650),(367,102266662445202),(375,127243722429311588778786836),(394,75264192600716640591208646),(417,1139547610493149365),(420,842274846687830140),(423,1121523315305160857),(428,916185040805901156987932467227),(465,75264192600716640591208649),(475,14794739153262386675778),(485,13023977838920633810992),(487,1139539913106481325),(489,12027664488512367419398),(490,2068998919981883390543564107759622),(491,12027736550504451858438),(499,977398780709625990),(500,8486475169637500305608),(511,2408773159007017926096164778615038854602096686),(514,109412682498185),(517,623986767200227564659460014175),(525,1486230763086635018),(526,1486246156249423882),(534,42041582025018313941535863790585856136),(549,15369437304),(556,264950301752163646343785791502),(564,114852675792886373519163437),(566,8486470661086043594886),(567,13892403296),(568,113260100632671),(589,299615645461932318729022152721),(597,1522263958689046546),(606,8296213658008971232580548327350286),(607,316946806048821131826755403793),(649,2596457948433337603578768271048721),(650,1026940026482163865),(652,316946806048744545341571121166),(677,125359158263965),(679,1040450275608092807),(681,1139536064882999453),(690,186335339981716115085967977987150165305438618893074449),(691,12505114667154773168872503610478364868055208072635999404105745),(699,1062978718233084003),(701,136355885244595),(702,1884387),(703,138555110105268),(714,1139547609687875765),(715,247614002861602096447494873094),(724,75264155639668449299849369),(731,20106703344301110340738612848971055138),(732,139100771729578),(735,13282160193960348811304),(736,13282196222757367775272),(737,13282196226605859799080),(742,136355080093864),(743,128108541313192),(744,136355079848104),(746,9335110971469044752571),(747,2596457948433337603560623577473050),(765,2271899778577775247328590166507564),(766,136904768684185),(767,13429788193594314162220),(771,138554371817676),(772,130307833036972),(773,138554371571884),(802,14020088512500382261301),(803,13724936103172250435636),(806,1121515068766748853),(807,113648177556645951451103287),(808,136355885252788),(809,138554908508340),(824,1121523865061097589),(828,47525417897482564647499574857294815246),(830,9298280537015480721624),(845,28455207006),(852,14351864145614343323654),(853,128655209881738),(854,14499438098204019736582),(855,14647012050793696149510),(856,14315123789751604543522),(857,14942159955973048975366),(858,15089733908562725388294),(859,15089887040847405711394),(860,839216796281015924237689082836078061217295496696248260036799657852945),(861,20106865613482366968483541731550371862),(862,9187577553475574890696),(863,136904768684215),(864,3547451),(865,4114735240282618880426938029196981733717032989),(867,3350793),(869,3350799),(870,3481873),(871,3514641),(872,3547409),(873,14499591230488700059682),(875,3350805),(876,3318039),(877,3449113),(878,3514649),(879,3547417),(881,3416349),(883,3514653),(884,3547421),(885,3383583),(889,4722789864668481708058),(890,19261292638),(891,14647165183078376472610),(892,14794739135668052885538),(893,14499591248083033849922),(894,28992077918),(895,3187043),(896,229255959691314),(899,3350823),(901,33615965075103633936962293803352315611877976113218),(903,846779546498138282),(904,3383599),(907,20335034462),(909,4706053854415549405302488928927766),(912,8412683683694915084441),(913,3187015),(914,2892087),(916,20106865613482366968483541180318138385),(919,3547447),(923,3350841),(925,2176968032516248387606),(931,3350845),(932,711649014735487006),(933,3219787),(934,2028448957264014187361744988487686),(935,14647165200672710262850),(936,76171514150223618481225928),(937,3318099),(938,14942313105852063088706),(939,15052993570294320398402),(940,1035908187906162790),(942,80273610948720),(944,3187019),(945,702641815480746012),(948,3023183),(951,316946806196395084416431816721),(952,3514703),(954,3187027),(956,1116972981198831736),(958,3383639),(959,3449175),(961,3514711),(963,307039356319737415769300418588),(965,1053922586415644778),(966,130307833077932),(971,2596457948433337603578768271212592),(972,1139513522478481561),(974,1288077325875011610),(977,931005870544043635387419516953),(979,3449191),(980,101167352037427),(981,299615645461932318729089261585),(984,13318999627365622546498),(986,3383659),(987,111225898334040836727767088),(988,1396148323836420134),(989,1364623676401860634),(990,1053944573828915243),(993,2271899778577775247328590166507581),(994,13466573562360965169186),(995,1026931779137937562),(998,3088753),(999,3481969),(1000,8412526043962317013138),(1001,106390195037559124554080336),(1004,3039535),(1008,7600806238376226676787),(1012,16617155289764583561958767352223170594),(1014,3121529),(1015,13909421545661928276056),(1016,128654404575387),(1019,1035943925054324883),(1020,128657021952147),(1022,25569525854),(1023,936862535503691847),(1027,38689795628729639025442895),(1028,3383667),(1029,4722929496601989464156),(1030,28186771550),(1031,38690238422652149052342320),(1032,576512431430483982),(1033,1139544858761240749),(1038,1139547609419415733),(1055,684627416971264024),(1072,13355924648406880313355),(1088,76473745668182069678473425),(1104,80273610948654),(1106,819735405792378934),(1108,837749804301860922),(1110,927821796849270862),(1112,963869287847886934),(1114,15771418720),(1117,1139544861848600780),(1119,128654404575375),(1121,1053945129088532623),(1125,1135006073687965820),(1138,1040449725315375251),(1214,79172421287985),(1215,13429788191944845393964),(1216,1666400588180938805),(1217,12322934001327489499206),(1218,2297251735007586093222465494805091327416606734),(1219,11142049619144025038865),(1220,3383655),(1221,2548015),(1222,2941231),(1223,1117019159009239136),(1224,1117019161626460249),(1225,69518842983037269615321177),(1226,136349643309145),(1227,770202407363797126),(1228,3449209),(1229,1139536064144801946),(1230,3481903),(1231,299615645461932319830211756057),(1232,316949224343182218854134317112),(1233,13872496542763753201752),(1234,1589822347588878350),(1235,1589822347588845582),(1236,27717009502),(1237,316949223900419807795522879510),(1238,134702389682322),(1239,4722911482202540408888),(1240,23690477662),(1241,576514084926324816),(1242,2454451367926602397904283508342822),(1243,7464508627019305060663421963730961),(1244,3383611),(1246,1035907085978312785),(1247,711647912471961630),(1248,3481959),(1249,1914086473058533414),(1250,25301090398),(1251,15200693644017212915768),(1252,129207180632271),(1253,1364623676401926186),(1254,18136064235226508149735438),(1255,24764219486),(1256,4722875446808451612720),(1257,1026937277300465809),(1258,3547423),(1259,11142297321521979711530),(1260,747786815720979175000695562254),(1261,28723642462),(1262,2482463),(1263,101167351095319),(1264,12987016787982040104977),(1265,13577871061738244931632),(1266,761200153763561526),(1267,120959836217483),(1268,11142315338119512449038),(1269,91280762281327490861613070),(1270,968374535870169230),(1271,13577348635934796931113),(1272,118211527385238),(1273,968384434159288487),(1274,1040450275608158358),(1275,1364642366220353550),(1276,10551974489564368805902),(1277,139104596893867),(1278,1121523864993988761),(1279,114852675792889122701271132),(1280,316950433269001833483308859421),(1281,963850593868234838),(1282,309520072286103623964014600221),(1283,3514721),(1284,3481935),(1285,2744623),(1286,3449143),(1287,10589007612394208985168),(1288,86322065752122),(1289,3416379),(1290,2580767),(1291,1134987379708313724),(1292,80273610948704),(1293,616564265231091863081573466134),(1294,139102114128026),(1295,5866722219609308266574),(1296,963850594203779167),(1297,14362075215),(1298,20771479611372406942638275606601916430),(1299,1396217593001721878),(1301,14362075182),(1302,3383607),(1303,31131869222130632009891854),(1304,1292563883072208918),(1305,16980418780),(1306,28413003779752412666126362),(1307,28411823044005510452027406),(1308,1035928531555762310),(1309,4722789854223926706202),(1310,4722789847626051534862),(1311,3547439),(1312,139103523545288),(1313,74960116147105199498666038),(1314,3416445),(1315,3514655),(1316,1121530462063755417),(1317,576514084926357584),(1318,9150548918297141125175),(1319,14315123807345938333762),(1320,120960171851915),(1321,16980418748),(1322,120956615057555),(1323,6862846396840844648499),(1324,103366643761291),(1325,103366643785867),(1326,102816686686381),(1327,139100771729562),(1328,139100771664026),(1329,1589797059895279630),(1330,102815008735374),(1331,117660227199034),(1332,824241204979908742),(1333,136904768684149),(1334,18136064257745605194104854),(1335,9187577553473695580328),(1336,1414163272303042586),(1337,3383631),(1338,2892111),(1339,2951834874649078087697),(1340,16644055165),(1341,2031745),(1342,136351656714294),(1343,136905573990457),(1344,28413003779752411055464462),(1345,69518621698681120282239015),(1346,13208413754460270542886),(1347,2454451367624186462040841685172271),(1349,316950432973853909059952156698),(1350,1053929181136314398),(1351,128649773473888),(1352,6863017558368784138386),(1353,87418758496305),(1354,28411527860064937010446350),(1355,126455112851590),(1356,932332543839166510),(1357,102816619602090),(1358,16711983288),(1359,1117010361842343982),(1360,14295900304),(1361,62128850198577),(1362,1950150451093954574),(1363,17833685197362511833514010),(1364,17115838850114959986196219847254360074),(1365,94905289007684416478355482),(1366,102816753795226),(1367,1116994424628682904),(1368,846774596816076858),(1369,10335445067),(1371,3449203),(1373,842260002139996304),(1374,1053957775351300234),(1375,14020102025499160313916),(1376,32342566073295923960922134),(1377,126456253825191),(1379,3039601),(1380,1139539913106628795),(1381,4706083593995028981276671116624008),(1383,1135028616361025692),(1384,15200693644016407478328),(1385,102816753819802),(1386,32342565969713682622832654),(1387,1053945129088532618),(1388,70729798241776068778418319),(1389,1135044010866049236),(1390,2028404384168011861222355525255174),(1391,2170465435547780508135207559380998),(1392,13872496542762679066649),(1393,1135043456143368222),(1394,3416435),(1395,1697887849535651878),(1397,1117005963661353015),(1398,11142315338119445266446),(1399,1116980125205209143),(1400,38689205292379186219532358),(1401,106390195037559124419805209),(1402,2941243),(1403,101167351906355),(1404,13614273655876677763132),(1405,990909579994022034),(1406,1666400589724663858),(1407,1414163272303042602),(1408,1364623676401967146),(1409,1914056233065988134),(1412,1135028616293875868),(1413,1396148323836420118),(1414,76169189653278357254930588),(1415,1116994970223206443),(1416,113261912252470),(1417,136353267253343),(1418,138552290541663),(1419,120960373448863),(1420,115460197793931),(1421,11437445227251558113302),(1422,5829855740959857762334),(1423,1414162722278686746),(1424,11142297321521912561678),(1425,117658415185948),(1426,7895922604613688598587),(1427,87421510336535),(1428,7896138796091527258207),(1429,13208332681418425950255),(1430,2596457948433337581042625440620570),(1431,114852675792886373586575389),(1435,4280013951060077330470),(1436,14362984543),(1437,7600774697236050944078),(1439,111225898279992692725637137),(1440,111225344837134236367839249),(1441,113643749955255696299327544),(1446,911198830800934786122939891760),(1447,139102985822269),(1451,118211057508499),(1452,136355885293748),(1453,1139531664621740211),(1456,139102986403957),(1457,139100838338653),(1458,120960373448851),(1459,115462613713035),(1462,3481963),(1464,139104060407989),(1465,136355885252787),(1468,139104597278829),(1469,3416427),(1470,2974007),(1471,927821796849270879),(1472,139104597278907),(1473,134704537428114),(1474,139104597409979),(1476,139102986403949),(1477,1950091627960090666),(1479,32342381569822541354450958),(1480,113262180687930),(1481,1139545411738575036),(1482,126457662455903),(1483,247613398177322352499382304778),(1484,1135020363916157006),(1485,134704738697353),(1486,129206710821018),(1487,113643491664804369251631160),(1488,930967483718077392909295353881),(1489,114852675792884724251983932),(1490,932336942758183047),(1491,1035947225132884102),(1492,8486470663288824971398),(1493,118211594215559),(1494,1026942225639637192),(1498,14094540954),(1499,129206710386827),(1500,316950432973831391612175204378),(1501,968389382498336903),(1502,16624574910307145563291670),(1503,16926990832651539952484374),(1505,38690238458670499905339442),(1506,576524530555273298),(1507,129758144315562),(1510,1360178899908419598),(1511,102815948423322),(1512,2028448957264014187371642338213922),(1513,963886882047082642),(1514,7896008195550892179510),(1515,139104060407869),(1516,1139547061006074073),(1517,31131869222131182101413910),(1518,128656685744223),(1519,13825204270),(1520,139103993176218),(1521,136905573990569),(1522,118211594494102),(1523,819734300642762767),(1524,8154384215269987958920),(1525,18112759891526742782501742838389424141),(1526,4259806191393320396110578988605462),(1527,1288077324264357913),(1528,4722929499349828960312),(1529,576514084926357592),(1530,1139544860908822701),(1531,1053963273178300620),(1532,103366643826847),(1533,13356005721448725102666),(1534,10551960980964509982742),(1535,139104060407995),(1536,1040449725517127830),(1538,111225898279994892219064399),(1539,106390194929471083827028041),(1540,106390195037559124554121241),(1541,126455716831366),(1542,27918336094),(1543,4722929486155689426973),(1544,15200693646216236204092),(1545,4722789853673566847002),(1547,1589822347588878358),(1548,4722789852024635015190),(1549,38690090763120168722120729),(1550,118761685926023),(1551,38690090862213657397018712),(1552,1035929081647349928),(1554,12987485179385918242908),(1555,13208413754460270772294),(1556,316941969976585270539126980630),(1557,950360688727310483),(1559,136901479940246),(1560,1049465172316979367),(1561,14020628948305098539068),(1562,117661972979891),(1563,129207381934285),(1564,1612416766616059942),(1565,115462278439051),(1566,11437373169657520209951),(1567,136904768684201),(1568,102816283861146),(1569,100952795824878851417890895),(1570,1040450275608510671),(1571,10551960991959626235921),(1572,827009236169668756929677746190),(1573,136905573990583),(1574,828762948696940713),(1575,14764630043),(1576,103371274567829975963230230),(1577,576512431430516758),(1578,4722929496601049923644),(1579,1139531666299707580),(1580,118761685434439),(1581,118761685827607),(1582,203426093613138),(1583,15200693644017212915800),(1584,120959836577951),(1585,12617973809),(1586,138554908508349),(1587,16616790161817110524716516138742308874),(1588,20771479616325677961960456857401491490),(1590,4722875449008146071632),(1591,911162559152462534475478999119),(1593,14765604891),(1594,129207381475467),(1595,136903694131257),(1596,126457998663827),(1597,1139547061006074068),(1598,14462706768234112671750),(1599,6775131975356348764950071230414920),(1600,6774859662702258768415708425093199),(1601,1121523865061089449),(1602,1630361895557636173),(1603,931042135440921994812029796393),(1604,129207381745803),(1605,103916332474506),(1606,13652184952591946137650),(1607,138554908549300),(1608,12322848430735546228806),(1609,67963555842068352477073370509482319890),(1610,1139547061006074067),(1611,7708226811946787237148528652976173),(1612,4722875442960160981071),(1613,12323339323644752551950),(1614,995407130697097394),(1615,13652112894997371207764),(1616,76473192018134937227182218),(1617,1121523315305275561),(1618,827043686533885356516693344326),(1619,106390195055573523063570461),(1621,1121521666105204940),(1622,1040450275608019079),(1623,103916064104594),(1624,6899902037117254189202),(1625,842273197286178962),(1626,10551960978765486702617),(1627,1058449279075721355),(1628,120960642089162),(1629,828762947153215635),(1630,1053959974777675963),(1631,8633923006042299834539),(1632,129205167038618),(1633,9298280528218313654452),(1634,203423812059186),(1635,14765211723),(1636,8634067131677480796298),(1637,106390195055573523063504925),(1638,15906521293),(1639,972895730300870791),(1640,454634856505791655805331191643960242651202),(1641,4722875442960161013839),(1643,102816686669997),(1644,9298280537014742220980),(1645,136901815623856),(1647,10670686224),(1648,136905573728345),(1649,11437508292489815449622),(1650,837770147146154130),(1651,8523233532200489205895),(1652,136904768422005),(1653,102266125508763),(1654,1040450275608289415),(1655,1121521666105114777),(1656,10551960996359283400718),(1657,990909579994456269),(1658,9335174024063388156117),(1659,112443752373287389384835154),(1660,1139544861915447469),(1661,911199132516133065542171492400),(1662,120960642048205),(1663,911199133549168778855748345964),(1664,120960373383315),(1665,316946806196426611263493832784),(1666,13577853047339735449648),(1667,116009685147786),(1668,7933032281490435760271),(1669,114852675792881974466011165),(1670,20771641885508748347590385332159676450),(1671,1058448728715903115),(1672,1116992771535577142),(1673,123615100291544634567647238),(1674,115462278439071),(1675,102816485294234),(1676,819754099772031030),(1677,87421443268750),(1678,1139544860908757171),(1679,14765605011),(1680,14564368538),(1681,13023824698389683585038),(1682,103366643761299),(1683,747770793801031125508347273230),(1685,113810057510942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2514688,get4 s2514688 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2514688 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x144c31b84f70cd5 0x144e34c837f140a 0x30ec29984e70cf9 0x188c2d78513119e) (w 0x10a42f785790d86 0xacc46d88a111be 0x44c34c860f0d72 0x126401181470282)) (q (w 0x19f60ea88628a27 0x1f542b3872f144d 0x183c43b87b70f2e 0x19f410b82b303aa) (w 0x135c34c84990a26 0x144e011811308a6 0x94c12e8cb31045 0xb8c1668c668acf))) (q (q (w 0xc342d182ad0562 0x1e9415182a9061e 0x17745bd87130e4e 0x20c42f785790ace) (w 0x206c008860f00a2 0x85c0ed8825105a 0x44c2898cdf0acf 0x144e01181470282)) (q (w 0x19cc33ec5af0b3d 0x1f2427b83231312 0x1edc3cb85650af2 0x183c24c82b310aa) (w 0x85c0ea85671072 0x44c34c85131082 0x8c0a381370282 0x10a40ea87628a27)))) (q (q (q (w 0x144c29c85430a66 0x51c0a0840b13da 0x102e01180b1039e 0x13ac2568acf08f5) (w 0x14cc0ea85138a6e 0x50450b85658852 0x8c05881cf028e 0x5042b287788acf)) (q (w 0x8c05881cf028e 0x14ca205c5670816 0x1ca400845138a26 0x10a4450883f0f16) (w 0x7540ed8513084e 0x51c09b81410226 0x102c01180b1039e 0x51c2b288a48817))) (q (q (w 0x2c44f6840b0282 0x8c05881cf0046 0x14145cb85e08817 0x189c2ba825d0be2) (w 0x1f3c5b68a0711ce 0xb743ee87df06da 0x18dc325868b0c5e 0x14e447888e90cd6)) (q (w 0x15964798a4107da 0x290c2d883cb0ae9 0x2084159856511f6 0x11ec23e8409093a) (w 0x128c27384eb0af2 0x14cc29b85391482 0x183c028842911ee 0x4dc0a388a51086))))) (q (q (q (q (w 0x23bc46681cf0282 0x27b4229869911e6 0xf2e20580230162 0x15961298cb3161d) (w 0xafc1658a5f1221 0x159635d856517b6 0xcb428685791369 0x159415988350b62)) (q (w 0x15e450d4565842e 0x159610b85650acf 0x243439382cb0e01 0xc8c16e836d061a) (w 0x19cc31b864b0d16 0x20c424d89730cd6 0x76c25084090aca 0x128610b85390046))) (q (q (w 0x205442c82b3150d 0x15e4204849d1436 0x128442888551482 0x128623e8a1d042e) (w 0x192c345832307fd 0x238c33586730c6e 0x102424e881f0936 0x210446f8a410af2)) (q (w 0x50408984a111b6 0xffe29c8023026e 0x1aec2bc84090e35 0x21344a68a41042e) (w 0xffc4a488d71546 0x139c275847b0c1e 0x10a429985370946 0xf2c20580b113da)))) (q (q (q (w 0xffe01181370226 0x2f6a205ca3f0545 0x1e2c24dc2cb04ba 0x4430788a90566) (w 0x7c40d481db06e6 0x5040a383ff1142 0xf2c01180b10226 0xf2e0588023039e)) (q (w 0x17021ffc61112ad 0x1ebc5a085750a1a 0x5e435687cf140e 0x854107872b0e5a) (w 0x1a645df830b0e76 0x25b2250c2cb0566 0x1596191832d0ce6 0x97425081d510e9))) (q (q (w 0x128646e88b9123a 0x182416e82f70d21 0x32cc1c7826906da 0x128448581d50a26) (w 0x102424e882f0aca 0x11f4224824b07da 0x25a427384eb08f6 0x14cc29c860f0a6e)) (q (w 0x23d442980510852 0x51c308894b0eb2 0x73c03d8113026e 0xffc01180b113da) (w 0x160c56e43cb8796 0x1c941864449876a 0x25dc4ca832d0aea 0x11f412584090ace)))))) (q (q (q (q (q (w 0x128c27384eb08f6 0x10a429985370a72 0x1d7442b8971042e 0x23e44af896b11c2) (w 0x4dc0898699129e 0x27b40a081470c22 0x8c05883cb0c1e 0x2c601180b1039e)) (q (w 0xf2e495855b1291 0x1276206840309e5 0x2f72250c24f009d 0x274152825d13b2) (w 0x2c45ef89271056 0xdc1f28b948a27 0x2c45ef820d042e 0x159e29589b68acb))) (q (q (w 0x32ac2d184210aed 0x159c27a84f1078e 0x2f743068b95131e 0xf2c5ef825304ba) (w 0x17b43148195120a 0x76c415848b0c4e 0x2a8c34c89270046 0x159c16483608acf)) (q (w 0x1f401c823d0aca 0x3143148627050a 0x1e9c36787c90186 0x1c5438c87111426) (w 0x27424585130e26 0x1a6455181db1056 0x11c4009817117be 0x241445989471232)))) (q (q (q (w 0x60c4378927032a 0x253c01180b1039e 0x17845bd87a480fb 0x15e422f845d0b46) (w 0x11665ef820d08b2 0x1cfc33687cf1699 0xdfc1dc835d1862 0x17ac58a85ed0c16)) (q (w 0xbcc17b826f0d26 0xafc16f8311040a 0x2a8c48283cb0d32 0xa9a22ec57d129e) (w 0x20ac51f845f813a 0x2c4c5cf81db0fea 0x2a8c4938bdf0046 0x117418e833f0646))) (q (q (w 0x13dc5ca820d129e 0x33941128035008a 0x2f7412e845888bb 0x2e54295852708ba) (w 0x2c4467282251756 0x2414493886f00fa 0x654238817117be 0x8c0e781930306)) (q (w 0x2e7c589407d8162 0xd7c39e8999067e 0x2c5418e837f0646 0xa24102869505be) (w 0x2ee222cc26f0bca 0x117634c854306fe 0xcdc18e857b1a39 0x180c30080091956))))) (q (q (q (q (w 0x17b422e89350a27 0x8841e584590bd6 0xd402284f7172a 0x2eac2be86131262) (w 0x156c4808ce5044a 0x11761e5851288b3 0x20635786c90101 0x15d421e80d50932)) (q (w 0x281c0d681ab06ba 0x201440186e90d82 0x2c542a1837f0d0a 0x96c2f585ed08ba) (w 0x184c22c825304aa 0x4c5ef86991262 0x13dc11088ab122a 0x2eac2be8035008a))) (q (q (w 0x156c4808ce5044a 0x33945d5852b0a4e 0x6540c9847102e2 0x60c03e855b10d6) (w 0x11601180b1039e 0x2c4c5758ae7173d 0x1cfc1598b0281ab 0xa1c5f48b1f104e)) (q (w 0x17ac296825304de 0x3546558ccd0842 0xf2c5ef857d0596 0x2c45ca84f71202) (w 0xf9401486130aca 0x24c40c984f509e2 0x11c40ca80451622 0x156c01181cf02e2)))) (q (q (q (w 0x17aa014c0b100fa 0x19b413786530c02 0x8a4618820103fe 0x2c52114c57d1586) (w 0x1a642f686011516 0x1144065804e88b3 0x17ac137828b03fe 0x145c114803708b2)) (q (w 0xf2c2728cab0a36 0x12b4293852b0326 0x11458886130596 0x24040c1886b08e2) (w 0x5c403e81950ab6 0xa42be8023039e 0x322c2f540378162 0xf143a884590d2a))) (q (q (w 0xf2c01b84f307ba 0x15f416584ad0a4e 0x60c43584710c26 0x2c44014852b02e2) (w 0x1f42ad8901008a 0x8c0e781950326 0x2cec06a40378162 0x164c10b80371626)) (q (w 0x2404165893117be 0x73c0ca807d0ab6 0x2c40228b110046 0x9743068bdc806f) (w 0x1cac4ce82a3009f 0x103c15985650612 0x7640ed8523104e 0x12b44988bdf15d6))))))) (q (q (q (q (q (q (w 0x156c48080290596 0x114588819500fa 0x11c401b8b95195a 0xa60588023039e) (w 0xacc5ee825d154d 0x8c0ed88270c1a 0x12842d640cb97be 0x1834106856503ea)) (q (w 0x146c28b81db0196 0x2e541f28cad0052 0x1145888931006e 0x65403e855b1202) (w 0x8c0e7817108e2 0xa6011807b0162 0xde424855b1099 0xd6c2f7837f10f1))) (q (q (w 0x1c9c5b68a130bbe 0x134453f830b0e56 0x266c1e2854b162a 0x9740e3811307b6) (w 0x52458882cb17be 0x32ac27680230052 0x5b2022c0b10796 0xf1c0228b95042e)) (q (w 0xf2c5ef8cab09da 0x52458882cb0226 0x11605880230052 0x266c04387a31629) (w 0x1a4458a407d8796 0x13dc32f864f0c6e 0x2e5403e83db09da 0xd6c2f6857906ea)))) (q (q (q (w 0x284c3f585df0bc2 0x1cac3938a2d16da 0x1145898aeb0616 0x2f7c34c825d0596) (w 0xdc0a48b110226 0x10545da8531026e 0x71c29b842b17ba 0xa40a0814716fe)) (q (w 0x2e42022c0b10046 0x14dc03b80451966 0x51c5bf8149038e 0x2c401180290282) (w 0x1c9c31c8700808b 0x2bac348830b162a 0x16b42e286091626 0x8c0a48b110226))) (q (q (w 0x7d401484eb0946 0x11425683cb078a 0x85c560407d8162 0xee433785d0810f) (w 0x21c5ca85ad00fa 0xdbc1368bdd03ea 0xbcc17882f7044e 0xafc16e8201040a)) (q (w 0x2c440e3811317be 0x5040a38b7f0292 0x13ac27384a30046 0x1f605880450052) (w 0x29141c78abf1629 0x32e1ba86990e4e 0x29041c885c90019 0x2afc3f6865c826f))))) (q (q (q (q (w 0x16bc09b8b150c72 0x32c186820d0b5a 0xf2c34c8b1315d6 0x19ba09bc53906ea) (w 0x1a2c632416d874e 0x32c58d8b948307 0x2f7c5898aeb026e 0x14cc0c1816d0a72)) (q (w 0x9b403b826903ea 0x44c03e837306da 0x2dfc0a48b11038e 0x139c0118141028e) (w 0x114256802909d6 0xe7c046407d8162 0x94c58a80790a9a 0x284c522835b157e))) (q (q (w 0x2c4c575830b0e4e 0x14e4292818302da 0x8c0ed81d50d32 0x32e58882cb06ea) (w 0x18cc575863702d9 0x1cf45068ab70616 0x10ac5ee825d06b6 0x2f7c1ba80cb0a66)) (q (w 0x32e58882cb0946 0x2c5209bc5c50629 0x18cc2f6867b18f6 0x284c57285df06b6) (w 0xc2c395872716da 0x21c5ca813715d6 0xf145ee81f504ba 0x14cc20a84230856)))) (q (q (q (w 0x71c08983cb17be 0x128c0a0814716fe 0xb2c25684eb09ce 0x2c44022807d1722) (w 0x2c401180290292 0xa3414c8078810f 0x2c542a68608826f 0x1c9c57286330c72)) (q (w 0x128c0898aeb0616 0x2c4403e8b910596 0x149409b8b130292 0x51c5bf8045010e) (w 0xa40e381410162 0x76c04642278046 0x4dc11385e500f2 0x139c25680cb0d22))) (q (q (w 0x71c0a0814716fe 0x15442a686370a4a 0x2b943198639162a 0x44c575830b0e4e) (w 0x1f45c882cb0946 0x8c01481491622 0x21c05880451626 0xc2c63b8632844f)) (q (w 0x21aa114ca0d156e 0xd6c071837f0ab6 0xee4227807904a6 0x8c58a81d50aae) (w 0x19cc2e28b9481c7 0xc2c1878323042e 0xd1c006426f97be 0x19bc5f18691026e)))))) (q (q (q (q (q (w 0x1c9c57286330c6e 0x1cf40718a4104de 0x21c29282270452 0x1f45c882cb0196) (w 0x11425184e7095a 0x2c440e381130796 0x5040a38b7f0292 0xa605880230052)) (q (w 0x1164a7855b1261 0x754435855b10dd 0x11203ec02306fe 0x2db4043c5dd0bde) (w 0x2f7c12e835b0e7e 0xb451c40b180fa 0x72c05882bf0fc2 0x2e542bc80230052))) (q (q (w 0x2c445808b208163 0x23c12e807d0162 0x2c65ca8bdf0052 0x2b942f08ab30c69) (w 0x15e4590871316f6 0x3fc5da81b28197 0xbcc16e84af16ca 0x32c129837306de)) (q (w 0xa40e4808f1622 0x2e9a071cbdf0046 0x3fe27a84f1005e 0x14cc29c8ba30089) (w 0x72434c8b7f00e2 0xdd458a80290046 0xb41d3831e8367 0xdcc1b782d90366)))) (q (q (q (w 0x2c45c880e30392 0x18d440487fb162a 0x8c0e580ff0946 0x38e5ca85790052) (w 0x21a0d9c33f1625 0x1f745b680e304a6 0x72c07f84a30c6a 0x2e542bc80290046)) (q (w 0xafc4614087962a 0x7240588b91010e 0x174c58a80230052 0x18ac33e866c810f) (w 0x14cc29c8683074e 0x1e9c3278cab0842 0x1c4c38a8a451332 0x2c4427b82171642))) (q (q (w 0xb4017832109e6 0x1bc1ba8c6516fe 0xafc1b9836d04a6 0x2f7c0e4808f0d32) (w 0x12bc2568b950796 0x3fc0438bdd162a 0x2c601480230396 0xf241f78575124d)) (q (w 0x1a1463485b30b42 0xdc29983290a72 0x32ac28d8421008a 0xed42c1863f0c82) (w 0x18cc327830903da 0x28343d38a070c6a 0x1c645728a451332 0x85c59087130e2a))))) (q (q (q (q (w 0xdb419083751622 0x2f7c0e4808f0d32 0x2c542518b950796 0x94c058808717ba) (w 0xbc27984f7005a 0x3fc257806f16fe 0x38e01180290396 0x193c113c51714dd)) (q (w 0xbc417b87151332 0x2c4416e8b210402 0x12bc5ca8bdf011e 0x8c0e580ff162a) (w 0x2c4a114c4f70052 0xc8c00483411786 0x38c114831f05a6 0xb401784f309ee))) (q (q (w 0x94c037826b16fe 0x12bc25183cb0d32 0x3fc0438bdd162a 0x2c401480230396) (w 0x13cc27b89a281c7 0x32245bf802f008a 0x1fac3fd8abf0a72 0x1a6431c86331012)) (q (w 0x2c5425784a3172a 0x38c1b783750162 0x72c07f808717ba 0x2c601180290392) (w 0x1084299844d0bd5 0x9be24e8ada8453 0x8a611483c51956 0x72407180b11626)))) (q (q (q (w 0x2f742be84ad0796 0x8c0e580ff010e 0x8a45ee40b18052 0xf2c0e4857d010e) (w 0xa40e580ff095a 0x2bac59b40878046 0x38e5ef82170596 0x8a6120802d19c9)) (q (w 0x38e589863901c5 0x94c145c9cb0551 0x85c16580e3010e 0x2e4403e82291622) (w 0x2f7c0478b150162 0x3fc25784a3172a 0x21e01480230396 0x3542d084f718b1))) (q (q (w 0x1cac4e080450b62 0x85c5898aeb0612 0x2c441658bdf172a 0x72c07f84af0452) (w 0x2c65c880290046 0x32ac319849d14d5 0x1c9c5f08ae5078a 0x23c56a830917ba)) (q (w 0x12b425183cb0392 0xb2c5ef8b95042e 0x3fc25782291622 0x2e4401480230396) (w 0x19ca06ac0870162 0x38e1e28cab093a 0x2f74065c25d0195 0x35419180e317c2)))))))) (q (q (q (q (q (q (q (w 0x8a458882cb0162 0x2f7c0e4808f1722 0x12bc2568b950796 0xa401181cb01fe) (w 0x60c1b740b1810e 0x2dfc038806f0a66 0x1274279866b005e 0xf2c0e483c51956)) (q (w 0x72c07f84af095a 0x35605880290046 0x72406a8be10c25 0x35604380290046) (w 0xdb42f2857b0d21 0x724309838f06de 0x3fc06a80b1010e 0x21e01180290396))) (q (q (w 0x2c6415855b104d 0x19206ac36f1721 0x38e27a84f107b6 0x3fe24c848b143d) (w 0x18bc17082cf0891 0x8a631b86510c66 0x261416f831d1621 0x8a434883a70736)) (q (w 0x17cc01d8a611722 0x31445985bd0bda 0x1f2457986290c4e 0x1c4457286cf140e) (w 0x2c4c15387130e32 0x1c8428b820d006e 0x12741ed84f30b5a 0x23c34c8a410a9a)))) (q (q (q (w 0xacc03780510796 0x2ac05880ff17be 0x14e402280050016 0x14dc25684a30a66) (w 0x21c30681f517ba 0xa40e581c900e2 0xdd406a40378046 0x29141528ba304ba)) (q (w 0x1edc3ea87cb147e 0x18345ee8037162a 0x23c34c85330a72 0x1bc03880870392) (w 0x2c407f8bdf0566 0x114002800b0156 0x273201bc0230052 0x23c03e87e1009e))) (q (q (w 0x2bc05882b3005a 0x21c07184af16fe 0xdc0e481cb0796 0x2f7c02280290046) (w 0x18e40d9831e809f 0xafc179863305ba 0xa94129837306de 0x1f543e48a3f1012)) (q (w 0x17bc2d685af0c4a 0x2e443068bdd03ea 0x23c34c8b15009e 0xacc017802d0946) (w 0x12bc5bf80af0162 0x72c1e5808701c6 0xa401180370392 0x1a3a022cbdf008a))))) (q (q (q (q (w 0x14cc2228c7b0cc6 0x16b424e83c51482 0x32b4017802d03ea 0x12bc5bf80450c1a) (w 0x21c01b80e3095a 0xa40e581c90796 0xb2c06540378046 0x1141b988a8808b)) (q (w 0x2a64452878b0eb2 0x342453481f303e2 0x724047860f0c22 0xdc05b80b50396) (w 0x28ac014c0230052 0x13e307893e806f 0x21b41bf8543144a 0xa459c802303aa))) (q (q (w 0x1f601b82b30ab2 0x10a434a84d117a5 0xa244fd800b0326 0x2f42043c27104ea) (w 0xd841af850505ca 0x14dc29c81710aea 0x3c40e740ab8a5a 0x130c67a40b1831e)) (q (w 0x2e3a065c0b10962 0x32c05584150af2 0xf401f85b11286 0x2d04313844100fe) (w 0x281c3e480c3018a 0x1c643888a130d9e 0x24f412e82a50e26 0x212c3078611127e)))) (q (q (q (w 0x1a640ea81d910da 0x24e448b88af1276 0x251424c82b30ab2 0x2ce40118a6700fa) (w 0xf601b85590052 0x14cc05885490961 0xa401181950a6e 0x28bc0a288ec80fb)) (q (w 0x94c15f81a9127a 0xe3c530836d0c22 0x4fc50140ab8226 0x184449e40cb828a) (w 0x1f421480aa81ab 0x6540e780371672 0x35203ec0290046 0x28fc055c2a7042e))) (q (q (w 0x109c49f87b70faa 0x11ec0ea8ace81ff 0x2c42628a030066 0x1a6407f85370a66) (w 0x6540e780371672 0x3fe01489450046 0x1400581d902a5 0x73c47680ff0367)) (q (w 0x3fe0148023032a 0x14cc114c4c50961 0x10a414ccc3b04eb 0x4fc1dac0cb062b) (w 0x73c03e80ff0793 0x2ce4011803d032a 0xdc15985590052 0x18443fb403d8932)))))) (q (q (q (q (q (w 0x11dc03ec53701ee 0x32841b640ff8392 0x14e427b85748797 0xf2c07b8531085a) (w 0x1edc01c85af128a 0x281c3e480c51682 0x1a6438c87110d9e 0x24fc24c82b31276)) (q (w 0xacc2ac80ab0ab2 0x23b405a81c90c1e 0xf405b8a2101fe 0x15640118b39006e) (w 0x183c59c40ab8052 0x11406a440f8052 0x14da022c93f11da 0x103c022445188ee))) (q (q (w 0x288407f80ab14ce 0x8c01e81c9016e 0x156401b80291672 0x1160ed8828807b) (w 0x15640148023007a 0x2ae1da88ec807b 0x54a07fc1950791 0x9ca1dac0050016)) (q (w 0xafc191837314ba 0x35410b8bdb177e 0x76407f88ed076a 0x156420780371672) (w 0xf404781cf0226 0x3560148023032a 0x20a44a284990f6d 0x1cac3e781db14c2)))) (q (q (q (w 0x2aa07fc5590d32 0xafc07780ff061e 0x35412982a106e6 0x103c49f80371672) (w 0x23c0e781130ab2 0xa40118195007a 0x11615980448157 0xc8c19f87ab1285)) (q (w 0xa4430883ad127a 0x113c2ab808d073e 0x76442581d51672 0x156401181db1052) (w 0x2be2046c5390052 0x25142f787b706fe 0x1e41388137010e 0x14cc29c84c5011a))) (q (q (w 0x1a6406584290a6e 0x1140558a671672 0x12640ea886d006e 0xa42ac81db1052) (w 0x8c01e808f039e 0xb2c5ed40878ba6 0x1564308893d011b 0x2ce404388ed04ba)) (q (w 0x156402280ab14ce 0x73c08980370052 0x13c011803d011e 0xf601485591672) (w 0x21e106821717a9 0x1d5c29e85050ae9 0x16d42d985f10d6e 0x281c3e48b410c4e))))) (q (q (q (q (w 0x21c15187190e22 0xd7c15f837706f6 0x245c457869906c2 0x97424c85591272) (w 0x250c61788ec810f 0xa8c2d8820d042e 0x1cfc3e7899d1682 0x974308893d010e)) (q (w 0x5c40e3804f0ab2 0x21b44258829007a 0x2ce40ea81d903b6 0x156402280ab14ce) (w 0xf60148023006e 0x1aca043c62b0d01 0x7dc07e816301a6 0x24410885f10182))) (q (q (w 0xa8c3128629012a 0x28fc36f87cf054a 0x1a645cf87f50fe6 0x18dc4d140ab8b62) (w 0x1c5414989990d22 0x83411f82a3057a 0x1a4409b86088197 0x7cc21485370af6)) (q (w 0x71c0a2813f143a 0x32c18f831b0396 0xc8c57783ad11de 0xdc32a85010156) (w 0x2a8c45989471232 0x21340ea886f126e 0x25340ed882b03b2 0x8c308894b0c1e)))) (q (q (q (w 0x2ae01e80291672 0x10a4065c2750a6d 0x51409f81f301ab 0x3f618f831b038e) (w 0x81400381451521 0x3f411f82bd152e 0x18440ed833f075a 0x23bc090808c81fb)) (q (w 0x974055895101fa 0x183c308894d1296 0xdfc1bb837b12a6 0x7540ec886f109a) (w 0xdc59c802306ea 0xa401e89371546 0x126c4a5408d86a6 0x2ce43078611129a))) (q (q (w 0x21340908aa3006e 0xf449b802303b2 0x14e429940ab8052 0xf405588ee81fb) (w 0x2dc03e8a208157 0x8c0148b390392 0x2ce412e846e80fb 0x3fe01e80370052)) (q (w 0xa459c847700f9 0x4fc06a8a1880fb 0x5c403e81cf028a 0xa943898a1306be) (w 0xa455180371672 0xf401180ab011a 0x4fc065407d81fe 0xa401180ab038e))))))) (q (q (q (q (q (q (w 0xcfc5d0895081ab 0xa8c106831f0646 0x1cfc39e899d1332 0x3540e7817106be) (w 0xdc59c86111296 0x23401489371546 0x8c0ec884d0156 0x1f404780ff007a)) (q (w 0xd6c10687a881ab 0x4de51f86c10546 0xc7c18d81450351 0x2e9409f8a188393) (w 0xd7c15f8171063a 0xa8c3898a1306b6 0x2a8c01b81c9041a 0x8c055808d007a))) (q (q (w 0x2ce406a842901fe 0x4040b141cb8052 0x3742f980c10892 0x17842ef86290422) (w 0x1f3c151835b06be 0x28fc36f86c10f6a 0x2e7c3fa87eb0fe6 0xcfc4a8898f0a02)) (q (w 0x18444a581cb0646 0x35420a8427129a 0x3fc03e80950122 0x76c437884d1056) (w 0x8c34c81d503b2 0x2a8c45980371672 0x234014803d126e 0x3dc18e407d8156)))) (q (q (q (w 0x7245d28d071432 0x2ce429985310852 0x299c0118195007a 0x73a046c02900fa) (w 0x94c0478373062e 0x24610682a3054e 0x4fc21482291875 0x302a04ac31f0392)) (q (w 0x2ae1c783ad0c22 0x254c5d1840f1299 0x2e9429c86990156 0x2540488713148a) (w 0x299c0ca8b39011a 0xf4551802900fa 0x73a048c023006e 0xdb416c8317143e))) (q (q (w 0x2545d2809106ea 0xf459c8a23011a 0x1f45338023032a 0x2ca40e7408d8052) (w 0x65459c82d90626 0x23455680290046 0x1f45338023032a 0x3dc228408d8052)) (q (w 0x299c0ca836d0123 0x2ce405b8a1f00fa 0xf40148a230046 0x299c0ca8090812b) (w 0x2ce405b8a1f00fa 0xf40148a230046 0xa2430782728123 0x2d404a809106e6))))) (q (q (q (q (w 0x299c01181951672 0xc52048c02900fa 0xdcc14482730016 0x3bc6574095832a) (w 0x103c0468b39012a 0x299c0ca8091039e 0x256014802300fa 0x94c5ed86111295)) (q (w 0x2541b6836f057e 0x23bc04881cf0226 0x1f45338195011a 0x2ce4011803d1546) (w 0x253a011c0370052 0x8c01489410ab2 0xa610b894a8047 0xeec2a48c571335))) (q (q (w 0x7fc11f8b0c806f 0xc6c0a28a970402 0xde41ad403d863a 0x15e42ee407d8582) (w 0xbcc16f408d84ba 0x1ab4381821e8123 0x2ae20083ea812b 0x2062060c5790c61)) (q (w 0x209a06ac09d014e 0x3fe06a888b0132 0x18a20e5c3cd08c9 0x121c68142298916) (w 0x29c40842758d4e 0xa601488ee8513 0x1a9c2438d230ae5 0xed609584de862b)))) (q (q (q (w 0x2404445817710d5 0x22640bb88788793 0x1a7c31143eb921e 0x11462438462881f) (w 0x1bf222cc6a71809 0x14e45ff445d9716 0x2445444718bda 0x126e0078909001a)) (q (w 0x1d22250c2dd06d9 0x3c4498009001a 0x134432845139126 0x159e34a85658d22) (w 0x197a2bac19506dd 0x3dc29b45778fde 0x18ae17c836a8b93 0xe543018565079d))) (q (q (w 0x18be1ca870e8acb 0xa3431fcb930ca1 0x27ec139464f93f6 0x16b430681f48cbf) (w 0x18ae178862a8cf7 0x24c22bfc63f0afd 0x286231fc4890932 0x6364828191031a)) (q (w 0x20e233ec1931151 0xb7a34cc87b0a1a 0x12644cf46b981ee 0x1b0e23c84f48d77) (w 0x208a36fc00719cd 0x2ec0e7470983b6 0x2b4c250471b8352 0x1c8631c88368943)))))) (q (q (q (q (q (w 0x23d2392c2dd06e5 0x27441047298af2 0x1cee22686088e73 0x1a4a3a1c5ef112d) (w 0x1dba39dc6910e76 0x290434a47978a1a 0x19bc2068c308f47 0x30c433947a58cda)) (q (w 0x1e9432984cd0776 0xba421c87e88f53 0x19fc311827f046e 0x1eae34f86250d02) (w 0x5e1fd80170081 0x18921fdc4870ae1 0xe3c1d647b58b62 0x1f5e2a881e28f97))) (q (q (w 0x1a423edc0750335 0x18d23eec64b0722 0xd2c3e547df956e 0x1fa631b8c548fc3) (w 0x31b23f6c18b0a61 0x17423f7c69f0bde 0x936334824d081a 0xa9a334c25d0bb9)) (q (w 0x19cc44d47f59416 0x335a3fbc4f709fa 0x1a944bd4803867e 0xc6a402ca7912a6) (w 0x18442e74809867e 0x15e44e1869a903f 0x218e54f88d69083 0x220e47d85011085)))) (q (q (q (w 0x230e27e85011099 0x230c42c84ff12a1 0x24dc286884a918f 0x2376286883a91b7) (w 0x8a24c2c2f70d71 0x64c0f749898f9e 0x236c4a149b5831e 0x13fc49249b7918e)) (q (w 0x100c1f449bb9092 0x13fc42a49c389da 0x340f749cb929a 0xc6c07782de939b) (w 0x182434b49d9863e 0x217424c8cca8d2f 0x280e0f081dd1032 0x281619382c11831))) (q (q (w 0x19ca50fc141039d 0x26da201c4ed0806 0x19aa510c4f70ce6 0x16441e1858d0a42) (w 0x14e42984a23877a 0x14e45c48626944b 0x121c4d488070f92 0x23e424388ea9453)) (q (w 0x1ae035808a9457 0x28be15c82bb1a31 0xc02521c0a711d5 0x1a0c07d82bf0c6e) (w 0x284c52281ab06ba 0x1e3207dc37f0dc6 0x13440c146e38526 0x1e3646188da8307))))) (q (q (q (q (w 0x1eda00bc235002d 0x3c3e842358d3e 0x1f4634e8abe8f6f 0xed2461c69f1745) (w 0x158c62343b58ac2 0x299e011800091b7 0x9d2535c56119e1 0x7b422442758ab6)) (q (w 0xfee35383fa8893 0x100a2b2c2050ac9 0xf0c67a44038a2e 0x29e63538c6e94df) (w 0x175a53fc69f1659 0xf0c01b45d78d4e 0x1e9654e87a4806f 0x2fc2543c6a3183d))) (q (q (w 0x1a9c4034a898d3a 0x2a2e3518c86900f 0x1dba54fc58718d1 0x1614686476f8d4e) (w 0x28063508a009547 0x16da553c1e71551 0x158454045b78b0a 0x1e5e35287969503)) (q (w 0x280a094c5610251 0x156c5144a038d4e 0x54400381549453 0x5562ad845082a3) (w 0x27fa1fdc55b07f5 0x15342ea44518d46 0xc562ad83148bab 0x2b22403c55b100d)))) (q (q (q (w 0x76450149ff8a9a 0xa5e34f82969407 0x28a2385c6a30e15 0xa343044a298d4e) (w 0x2ab60f081509553 0xf34244809d08c9 0x242424d45598ab2 0x221c37988ce8937)) (q (w 0x14003819a8de7 0x2ace0478b26919f 0x23ba55ac5790b3d 0x2ae60ed88210932) (w 0x2afe2a18a070add 0x2b0619b839b0759 0x2b0e49a8489106d 0x2b1640b848910d5))) (q (q (w 0xb52564c3370759 0x18e450042d5827e 0xb7c0038a969403 0xc6c0778090959b) (w 0xcfc4ec4091863e 0x2b5620a8536959f 0xcce36987330665 0x25ea16ac2d5001d)) (q (w 0x27b2399c96f0b62 0x50c2364ae7936a 0x2ba611189d888db 0x2bae35886ff1919) (w 0x276204bc0970189 0xaf41008aef847e 0x20ac245892695e7 0x19b417b831c95f3))))))))) (q (q (q (q (q (q (q (q (w 0x3400787789603 0x32ea581c9630012 0x18e44a24b05827e 0x2c3626384f0960f) (w 0x1afa588ca410d25 0x3b41b64b1399b2 0x2a6c3f8836c962b 0x2f4254dc389040a)) (q (w 0x4f418e4b1b8662 0x20640ef885c963f 0x7da590c4890a86 0x18e44b343838706) (w 0x18e450b496792c6 0x24006800f0ef2 0xb4c3db4b2992ce 0x2cc600781ee965b))) (q (q (w 0x131c3294b33801a 0x2cde31c8978966b 0x197259cc4d10ea1 0x17241b64b3b8b62) (w 0x5cc35a45c9832e 0x331c2ef4b3d82ea 0x2d160c585329683 0xc625a3c2bb0a25)) (q (w 0xe4c1b743198442 0x20ea1c9c373165a 0xaec5964b4983ba 0x1b43a44b4b8572) (w 0x2d463288692969b 0x2d4e2bd85270d25 0x13c427a84011759 0x2d76308888a96ab)))) (q (q (q (w 0x19425afc62b0e1d 0x2ce39d85670166 0x18225b4c73b05f6 0x19ba5b5cbff199a) (w 0x1f2a5b7c6490996 0xac18f4b758492 0x101c3394b77805a 0xb4c32944098812)) (q (w 0x60c263853096ff 0xc6c66d865306ca 0x2d360158b4c970f 0x2e3605982930acd) (w 0xacc40c4b8f8f96 0x2e4e67486309723 0x2cb25cac1430639 0x2e5e18e831f0446))) (q (q (w 0x1f4634e87fd0fa1 0x226a3fec3cd1115 0x183c44b4b9f8fa2 0x2e8e3508bf29743) (w 0x2e8c27b87e917c5 0x144c1ba8b9f0d42 0x150c011838b0712 0x21741c7889d111e)) (q (w 0x323c33947e9871a 0x2e7e1a585c70cda 0xcb428081211355 0xe461c8836c8a03) (w 0x2144006800f107d 0x1a4a4d5c8510012 0x243c54ba397ea 0x2e964ad800f001a))))) (q (q (q (q (w 0x2e9e007800903e1 0x3c00680091159 0x85c4754bad9256 0x4e40f14baf925a) (w 0xa8a5d8c1c9063e 0x27a23ecc6310fb2 0x2df41844bb3947e 0xb2c2bc82170cd2)) (q (w 0x10d425c87b096fb 0x18c41f982390b86 0x167c2d185e10c6a 0x15e412e8b7d0546) (w 0x1cac5b689c1133a 0xb2c184872715ca 0xb2c48647b1842e 0x4ac08d884a96fb))) (q (q (w 0x239c12e88f69773 0x2f063528a4a977f 0x3400780091431 0x2f2635289b29787) (w 0x2ee4421811d11d9 0x2f0e4a48bc29773 0x3400780090eb1 0x282c2314bcb92ae)) (q (w 0x102c37e4a0b854a 0x23ec10b896c8817 0xfec05389a697a7 0x221c2b186f297ab) (w 0x2f6e34f869a8de7 0x9ea5eec12b0619 0x9ee15382a300ba 0xa8a5efc1771969)))) (q (q (q (w 0x171c61f4bf184a6 0x300e053892697eb 0x3382602c0a71529 0x16343354c158c6e) (w 0x17bc334458d8b22 0x17ac2ea8cea8b23 0x1a7c245880e983f 0x30b616588ec9847)) (q (w 0x2232617c0990381 0x271432e4c318132 0x30fe29d8754938b 0x2a1a623c6390d01) (w 0x12343ab4c558c72 0x14fc29d875698af 0x301e2848c0698b3 0x311a61fc53f187d))) (q (q (w 0x7c10e4c478bde 0x123413e897e98cb 0x1ada13ec6290c4a 0x19fa633c32b064e) (w 0x44c0df4c69987e 0x31b6596831a98d7 0x31be2b881711349 0x3162638cb6d0bb9)) (q (w 0x2c1c5434c778d6a 0x321e0bf86a8960f 0x2f6a646c17710d9 0x1672647c5ef18e2) (w 0x12245254ca188aa 0x7da654c86d0a86 0x150c5254cbb987e 0x8c49b84991997)))))) (q (q (q (q (q (w 0x33665918cd58d3e 0x30ca66ec1270d51 0xfd43a64c338a72 0x14c26080d30032) (w 0x15bc2b88683087a 0x6b40d581c1037e 0x1b9c5238a070ff6 0x150c1ae87411372)) (q (w 0x1a842ae837f02ee 0x34e1aa8c1880a7 0x33120d5c4b90c8d 0x26dc4d743558c6e) (w 0xb2c51d443d8046 0x1b9e1bd86b08983 0x292a4dcc6a31675 0xfcc2e14cc58932))) (q (q (w 0xc222e1c59f0b46 0xc3a66fc32b041e 0x2492670c2a90376 0x33a60538ce78c1e) (w 0x1ac4643c17d190d 0x33841be8215041e 0x28fc609835b00fa 0x33ae37e86c10e5e)) (q (w 0x5dc678c1dd10d9 0x223437e86c114e2 0x291c67489f91096 0x33ac12e893f13b6) (w 0x22bc44686a10596 0x20a267ac9171272 0x21b40e0809903be 0x33ac67a837f06ae)))) (q (q (q (w 0x1a8416589db148e 0x24e448b8023126e 0x251446a88ed115e 0x337267ac88d1206) (w 0x9542fd4cdd8246 0x1414247868506b6 0x292c3fd8a130a16 0x26a46068cd517e6)) (q (w 0x8c49c89170ba6 0x17ee49b85430d42 0x212a22ec25d08b9 0x764414886d0bf6) (w 0x117449f81db03aa 0xb2c01189370d42 0x23544768903164a 0x18d22fdccf5128a))) (q (q (w 0x82c0d5c6310356 0x1adc37f8b258fce 0x36c25546ff8d62 0x18c431a863b19eb) (w 0x340e3a98c0d15ca 0x18c2ef85511711 0x6ec0e7888c9713 0x341e04781710226)) (q (w 0x7dc105863d0c61 0x2c8c4464d098f3e 0x343615582a69647 0x105421381551249) (w 0x14cc34683ac9a3b 0xa9c1558d1d178e 0x341c191893f04a6 0x11741ad830f02e2))))) (q (q (q (q (w 0x1cbc1658a710f72 0x1bf43b88a13147e 0x23b410b89db181a 0x24fa346c9410d4e) (w 0x24f4165845d0c1a 0x8c47689030d1a 0x17ec4a086a711aa 0x27c359468d926e)) (q (w 0x9541514d1d8146 0x341c1544d2384fe 0x34a637e8a3f1826 0x3374526ca4d1119) (w 0xc9c3588d2904b6 0x348c3dc830f19be 0x1a9437e8a3f0e5e 0x22bc49c89171286))) (q (q (w 0x1c8c1e94d2d8596 0x9f424384930f7e 0x1c8e35385a10c52 0x9ec39a81170669) (w 0x6439185b50df2 0x318c1748217054e 0xc3c1918d2904ba 0x1e9c3e48d230f72)) (q (w 0x20344d48a3f0e5e 0x19544a086a70dfa 0x245c10b82cb1a5a 0x23b448188af1272) (w 0x8c2fd867711aa 0x9ee3468375126e 0x8c49b8d2d0d19 0x1c8e48188ed11aa)))) (q (q (q (w 0x1cd60bd8b8910d9 0x2e263a28179070d 0x34b635886f90d52 0x4b435b82ed15c1) (w 0x1acc105817f0f42 0x9fc68486d91a06 0x245c68380d7054a 0x303457288af1272)) (q (w 0x20344cc86fd147e 0x4b635282cb1826 0x12aa36cc37b19e1 0x18c431a81790c76) (w 0x1e843a2820b070e 0x342463386f90ea6 0x2814196884b0db2 0x24e42e9812d01a6))) (q (q (w 0x30345728677115e 0x4b635282cb1826 0x26bc31985030955 0x9fc3bd86b105da) (w 0x35c4f486b50d52 0x24e448b8b0b1a0e 0x28fc6068ae5115e 0xb2c35286fd0e5e)) (q (w 0x212c36c8d2c870f 0x1cd41c3832d064e 0x245c609812d127e 0xdd433b88af1272) (w 0xb2c3528c0d16f6 0x1e8431e86b6825b 0x340c06d820b0c66 0xe1e6068ae51a12))))))) (q (q (q (q (q (q (w 0xe1c60c81c51499 0xd5c1508d090d66 0x4b412e825b04aa 0x1c8c10a820f0596) (w 0x276c6068a4715ca 0x24e448b89430d4a 0x23544768903115e 0x1a3449b80230bf6)) (q (w 0x1e84592412d84f6 0x6466e80a886af 0x9f424384990f7e 0x8dc11d82a70c52) (w 0x96c1ab86cb0d6e 0xc3c1748d2904ba 0x24e448b8d230612 0x28fc6068ae5115e))) (q (q (w 0x26a43e486fd0e5e 0x7845dc40a98d4e 0xacc41481db111a 0x2c8a13ecd07054a) (w 0x245c35b8d1306f6 0x17021c3c8af1272 0xa0c313862507ee 0x2e24224428384fe)) (q (w 0x6ac39a82830df2 0xe1c3d987e706ae 0x304c13e80d305d2 0x19dc47688af1272) (w 0x2b944a0865506ea 0x26a43e486fd147e 0x34e6068b7b185a 0x1ad417480db1615)))) (q (q (q (w 0x18c4319820b0f42 0x96c12a86ff05da 0x85410780d304ba 0x2b943978c2d0152) (w 0x24e448b8c0d0dfa 0x19dc4768903115e 0x9ec32a868d0046 0x4b44a086a711aa)) (q (w 0x2232054c9370bf6 0x277415240d39772 0x6ae08c8d12825b 0x9ee37d87850a21) (w 0x323a13ec25d06b5 0xbdc3d442838af2 0xbe434842ed8f4a 0x154434a435785f6))) (q (q (w 0x144629c8bf2870f 0x19ba2e0c5391495 0xd0c32585cf081a 0x1a363e285fe8bf7) (w 0x15e46068b7b0bc1 0x1f2427b8cfa8d97 0x1b6624389a91452 0xbe617982f90635)) (q (w 0x276237cc09913d1 0x131c5fb47238c96 0x834089831e8e6b 0x1d4e15487458386) (w 0x1e1632485e31971 0x1ece12e87bb13d1 0x202364c6af0d91 0x4642208057050a))))) (q (q (q (q (w 0x6b41af8685022a 0x1ba43608a4517fa 0xdfc3cd879113aa 0x18e443e405782ee) (w 0x9e013816e8103 0x24ca0d6c9a70ae5 0x15bc2b884fd0912 0x1f1604788108f77)) (q (w 0x60635786e10301 0x1b860e189dd0551 0x5ba3f3c3231511 0x172c33949a789ee) (w 0x26c40849dd878a 0x28a604c8810940b 0x20d2526c099102d 0x1eee3dd856f09fa))) (q (q (w 0x2b8643d8ac50fa5 0x150c4bd8ac30fa5 0x203a3ddc7bb15c2 0x104402547d38932) (w 0x209c24388328823 0x136c232463f8c7e 0x276c4d988110ee2 0x2c8e0b88c1695c3)) (q (w 0x24ca592ccc51131 0x13445bf4b898512 0x2fde34f894e96ff 0x19b4265840d0a41) (w 0x290c4424c178cde 0x2ee4090883a9487 0x29c0e14c2d89ae 0x2e9a67dc11d19e3)))) (q (q (q (w 0x163c3484ba7801a 0x341e59e87569a07 0x28f2691c49913a1 0x2d843194a3d842e) (w 0x34a631f89b296c3 0x11fc29e84bd0ead 0x1bf44d98bf313aa 0x34b60f7831a897b)) (q (w 0xb72697c1130511 0x13540874d31840a 0x150429e875689ab 0x9e0138a969a67) (w 0x72a552caa5063d 0x314a3fac2170fea 0x2a9269ac2890792 0x2a9640886fd0226))) (q (q (w 0x4a425e84f90ead 0x5d4241847f148e 0x229c3798ae113b6 0x221c053890711fe) (w 0x12645e441298002 0x1bce15f8b1e897b 0x19fc341843b0f85 0x23fe5968c208f87)) (q (w 0xe460068b2d0721 0x276269bc4f71365 0x7cc6964d39848a 0x34ee58789729a5b) (w 0x24c238bc7170551 0x341269ec92f0bde 0x3c3b14d058f92 0x1d7269fc00d0012)))))) (q (q (q (q (q (w 0x35060068009001e 0x1d324eeca6f13b9 0xa1c5d34d43894a 0x222c0e588949a8b) (w 0x70457083c89a8f 0x78407f863f1a8e 0x282437e89d503ba 0x85c55a4ae18d36)) (q (w 0x352e1c780b29a93 0x25126a6c1770381 0x27f2654c8291952 0x29c6a64d4f869a) (w 0x2434497889710ee 0x25c459d89729a9b 0xe6c5814d5192d2 0xe6c39d4d53873e))) (q (q (w 0x351c4464d55840a 0x1e3c4ea8a730382 0x2e4444c4d478f36 0x226c0bb8aaa9723) (w 0x355e488897b10f6 0x356635386a112f1 0x356e487825d12e1 0x2e2a654cca91249)) (q (w 0xaf25c5c79b04ba 0x221a6aec201040a 0xa2a6afc901014e 0xa6c487428b84ba) (w 0x24942a18bd48537 0x4f44a0894510da 0xacc4134d618226 0x35844464d639262)))) (q (q (q (w 0x5dc46d4d65827a 0x7740ec886f111e 0x35a62a183fa9acf 0x205a6b5ccd51051) (w 0xfac159882302ee 0x24d4029886a9adb 0x323664689029adf 0x35be48a89291add)) (q (w 0x12fa6b8c42b03f1 0x2064446889b09fa 0x26ca6b9cb911132 0x44c5fe4d758932) (w 0x35e61248b129aef 0x3502514ca291051 0xf344b54d4192be 0x212428689329af7))) (q (q (w 0x16f40f380949afb 0x2561598629054e 0x2c0a6bfc50d1221 0x1d141534d818a1a) (w 0x20d428688148e8b 0x15bc2b88d7d0912 0x275436886789b07 0x36165d385b88cf3)) (q (w 0x36265298d87965a 0x25ea6c5c0991045 0x21126c6c85b0a1a 0x3fc4084d7f9afe) (w 0x36462a1887a9b1f 0x364e43585431269 0x36564bc854310f1 0x365e42d84ff1289))))) (q (q (q (q (w 0x22326c8cd9112f5 0x215a617c829185e 0x35e26b4c8391ad2 0xc7a6bcc33b0402) (w 0x2e5c1764d9985da 0x35f424389949b37 0x214a6cec56f0ae2 0x34f449a4d9f89fe)) (q (w 0x232c5448b029a7b 0xc743768c6a9b43 0x87a07dc17701f6 0xae431f421f8462) (w 0x28c0be8c768463 0x20446298493013e 0x245445589291262 0x368e22587b698d7))) (q (q (w 0x2034629877f18a1 0x3696288811d18a3 0x369e07f863f0359 0x2a026d2c4ff1b49) (w 0xe1c0f14da9879a 0xe1e1d682b90526 0x23fa6d5cb4b1841 0x23fe1c78a53070e)) (q (w 0x1fb41b680371869 0x2ea261ac18b0aa2 0x36b618f84f5006a 0x36be18f85ab09e9) (w 0x70c0df80a70791 0x25044db8c989b63 0x351c2b84db3924a 0x14dc29681710a72)))) (q (q (q (w 0x126415982969a8f 0xaec0f142978132 0x8041d283ad1b6b 0x89c6254db783fe) (w 0xa440db4227867e 0xeb2148c39d075a 0xa5615c80cf052a 0x13b2148c29103c5)) (q (w 0x318a2d2c6bf0b4a 0x3fc0f18a95073a 0x36e64c2866c873b 0x20d26dbc1df1b6d) (w 0x14344ca8973052e 0x148a6ddcd7f1b1a 0xe645644dbd877e 0x36fe10282bd03c6))) (q (q (w 0x24d46c980fb10d5 0x336c1558c051202 0x19b46df82ff03be 0x308430885a71626) (w 0x3ee404820d067e 0x37062a1817714fd 0x285c3ae878b0ec6 0x56407d4dc39152)) (q (w 0x77c6df40fb8226 0x24e4481805310da 0x37164a288af122e 0x89e6e2860d044d) (w 0x14c43681df1451 0x22bc48b89391206 0x108c5f64dc5928a 0x77c6e18cab176a)))))))) (q (q (q (q (q (q (w 0x13dc19f8a9d1b7e 0x37140a584e71896 0xb7c17b8c4b044e 0x56407d82bf01de) (w 0x339a07dc1131b4a 0x183461042278512 0x10ac4f380ce97db 0x14e423e81fb010a)) (q (w 0x5846ce85730072 0x1bbc37586db0f1e 0xae40ef8db102b2 0xa246be49e79b42) (w 0x363c4f38ce782b2 0x2fb419183370c1e 0x369411381430296 0x25ca113c0fb0226))) (q (q (w 0x77c69a49e79aae 0x369c1ce8d8097db 0x24aa1cec1591b7e 0x2fb41ce4d578512) (w 0xe7610680fb0226 0x36060ef8c8d18a5 0xc6c61086110739 0x20d45448836873b)) (q (w 0x36ea6e2c1c30132 0x1bd46e24dbb82b2 0x33a37ac1131b76 0x26cc23e847b080a) (w 0x370c21480ad010a 0x2166d082b903be 0x26444b98b0f0505 0x2146c6850d132a)))) (q (q (q (w 0x50c0a58bed0c22 0xc8c19b86f51b02 0x36940ac8227073a 0x3652042c0fb0226) (w 0x89e6c98573090e 0x1bac3c78d9d19ce 0x77c30781591b62 0x3ec08981591b7e)) (q (w 0xe7604280ef05be 0x284c3c78c0913cd 0x6fc29c86ed0dd6 0x1e427581710a5a) (w 0x370c69a842908f6 0x33406381df0296 0x9c46df8d810192 0xbe41028ac9073a))) (q (q (w 0x214077831705be 0x36940ac811301f6 0xcfc5808b12810b 0x31c2d382ec818f) (w 0xcfc54e831d063e 0x33612e840a8193 0x25144a189b71511 0x2c0c2868da081f7)) (q (w 0x25ec029887a85f3 0x244449188c512c2 0x3ec3078ba8873b 0x1c07b83230c1a) (w 0x324672831f0642 0x1bd60ac8da5010a 0xefc3db849f0529 0x10144f985230786))))) (q (q (q (q (w 0x3dc05e84f509e2 0x2f618e82df0016 0x26dc4a08b071279 0x2a244bc42959286) (w 0x15cc2438d92880b 0x7a46b7449f8ade 0xa9c15180a71abe 0x89e113856e93e7)) (q (w 0xaac4f98719140e 0xafc17983ad03be 0x2c1e19b8dbf063a 0x15bc24f84051b21) (w 0x364402b887a893f 0x244449188c512f6 0xc56053831480af 0xc54587ca891269))) (q (q (w 0x105424f8057080a 0x77c46785570a66 0xc741918d29017e 0x183c1dc8b0705be) (w 0x13cc27b84c30a46 0x1c01a82951756 0x1bd4106860d152e 0x5646d280850192)) (q (w 0xc8407b80e280af 0x36ec694429599ca 0x1bd604280c900ae 0x2c1c28681df0739) (w 0xafc1068225017a 0x3246d9831d063e 0x233e0ac8da5010a 0x339419080f30529)))) (q (q (q (w 0x127c2868d90852b 0xc8c0ef89b11b3a 0x56404280c9119e 0x77c43646f58dea) (w 0xa5c5f988290a86 0x240c49f89b71282 0x184437a48cf928a 0xc7c6df8acc8deb)) (q (w 0xa5c4bb4b07863a 0x24444bd883512e6 0x26bc24c87209757 0xc8c5d584051366) (w 0x2140648dbb160e 0x2c1e37a805702b2 0x198404085430e65 0x19864068999135e))) (q (q (w 0x20604089a310e9 0x150c489825d12e9 0x102c4cc8d5b0102 0x26c41ce856f101a) (w 0x13dc1d681df0556 0xd416f84f305e6 0xafc1068a97000e 0x1012040c31d063e)) (q (w 0x19862b78d910cc2 0x5dc6c88a7f12e5 0x363428689950d32 0x77c4d886611afe) (w 0x1bd458380810646 0x2140648057119e 0x24c202bcda502b2 0x31ac49a40818512)))))) (q (q (q (q (w 0x15cc04084871202 0x1d5a040c9b10ade 0x21624684930a0a 0x25cc69d828312ed) (w 0x293a064c97b12da 0x24c429d86a90906 0x25e449088c112ba 0x31dc49a42838872)) (q (w 0x124c49488ab122a 0x29a2141c283090e 0x70237acce5044a 0x24ca467c2a900c2) (w 0x233a53fc9771932 0x276c37e8a47147e 0x1f9c48948cf813e 0x704106817f063e))) (q (q (w 0x291c141809f119e 0x26cc5f981150232 0x20653f808113b6 0x31e467280350481) (w 0x13dc27884f3119f 0x2ba61008ae894ff 0x204583c1131b1d 0x208c2f7808c8103)) (q (w 0x30264188833106e 0x2644f08d5b0551 0x281c51f8b7b1812 0x276c37e8c0d137a) (w 0x20430780c91792 0x80c0ac8db70f52 0x8044ec820d15d2 0x13c2040c0570676)))) (q (q (w 0x2044089824118f2 0x288435f88350132 0x8044ec8221048a 0x36dc27b833b15d2) (w 0x15c040850d0676 0x2e644d7405782b2 0x6b2040c3230512 0x250449280a7090e)) (q (w 0x2a6e1698a9a835b 0x31ae5968b4b1005 0xcfc54d85a71625 0x31ac4048c778c1a) (w 0xcfc54e81131b4e 0x35be63b831e99cf 0xd81867e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,770094),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,1188999232510689289),(17,95),(19,569517706854692632111034318996),(20,1035927976296177703),(27,139102516641946),(30,623991299897477058095354208412),(34,7895922598016618733615),(35,954875282531164297),(39,117661636575318),(41,2535548817783202240660741470543901),(43,41874454848544940878296118766751440921),(50,1026940026146586778),(53,918845935957803149),(61,118208171499662),(62,11585118260682304167978),(64,41874860501679706866931077963212644374),(66,1010193227901060130431339872281),(67,114852675792881974935781427),(70,13355929156956256165935),(72,851282596503937190),(74,2256059431077121500592624726825006475894964675693590429702),(75,82209907568657337390530567),(84,117660227911766),(85,1035947225669755014),(88,116009148244110),(89,9335169522660099391660),(94,185595273127210319055393838848646632107649843357425798),(96,1666395640982986802),(99,1135044010865778838),(100,76171477274750967069212766),(101,117661301424274),(102,38689574254270711222100006),(105,7896026205551489368087),(106,711647911263723535),(112,13208413748962376736809),(113,8523422700980447428758),(125,76171477184636087394025528),(126,13557252189),(127,927828394320977935),(129,1950085030084952078),(130,7564074890814469292171),(135,116560246309013),(148,3772919414020830198425689136775197),(150,1292559484488859662),(152,842274297670213779),(155,1072111691360620170398830813226),(168,963870386419859607),(170,12322934001327489499150),(181,6288294749438710112992674367979542),(182,136905573990589),(192,163425615864559321056148537350),(193,16443482301),(198,716157561896435770),(212,98416425255046),(213,1012654901588333646378166329367),(214,35561027380566821820851427034685235222),(217,963870386486960267),(228,828762947891486858),(229,100949106390486919353589774),(242,80273610948643),(247,91819019944070),(248,94018043199622),(249,98416089710726),(250,1917155),(251,14905419600110310195234),(252,92918531571846),(253,95117554827398),(254,99515601338502),(261,194620672491619),(270,10847144907794660253702),(271,10847144912193310744582),(275,871585957584304625452449513560),(276,111225898279992691517685777),(277,1035928531757318278),(278,126456052375686),(280,927838841628008529),(282,13577366650333239574576),(288,8486340044052466122886),(293,1026935627563204762),(294,15638143161),(305,139104060407965),(306,10994736874783114616842),(307,10994736881380184383498),(311,76171514087166076603932822),(312,128655344107691),(313,128654404575370),(314,4169450606599229603919),(317,2434136767347830231678982132613144),(318,11585037196439035723823),(321,623984043058629041548083412998),(324,4722789864668481708054),(325,32340979549720044529565710),(328,544749234256554696814877638800),(330,69823878766418633143140502),(331,309519165923789295375412879377),(332,7896116293487090090123),(333,837748699420827695),(356,16616688732438838669006218255830958086),(360,14757656497436332810258),(362,68915560944106289157628051),(365,102266796671155),(366,100067639189650),(367,102266662445202),(374,76171514150223616333471911),(375,127243722429311588778786836),(380,5111781292787714814728796258107417),(394,34155733468823776722804767),(396,6789226075724801294471),(409,247605237042488134778759692312),(417,1139547610493149365),(420,842274846687830140),(423,1121523315305160857),(426,203426094538802),(427,139104060121269),(428,916185040805901156987932467227),(449,1000293334364073782189368819741),(451,9334899279193659654296),(456,626466575550026989830371754123),(457,68915671624569631903293594),(462,623996740063539188497021026335),(465,75264192600716640591208649),(474,12617969311018801094687),(475,14794739153262386675778),(484,7600896314770914394139),(485,9335106446426121650314),(487,1139539913106481325),(489,12027664488512367419398),(490,2068998919981883390543564107759622),(491,12027736550504451858438),(499,977398780709625990),(500,8486475169637500305608),(501,837756402579406875),(509,1585329197751697487),(511,15369625702),(513,1121514518809747640),(514,9297704010283485954104),(516,136903225057464),(517,4722789847626051567654),(519,13577366650333306880080),(520,1049431081818857606),(525,1486230763086635018),(526,1486246156249423882),(534,42041582025018313941535863790585856136),(542,74961296707188076745490488),(548,29922832695026112912244742),(549,15369437304),(552,14020088512500718198876),(556,13577312604388730871887),(558,38689574254271261716135983),(559,11142189231282564939793),(564,114852675792886373519163437),(566,8486470661088258187398),(567,13892403296),(568,139100771164253),(589,837768498281513018),(590,128107534688406),(591,58491143595836943549933780194428649528),(592,6936818046562150334610),(597,1522263958689046546),(606,4464621025928227258385),(607,316946806048821131826755403793),(608,4722789854223926747162),(618,134702188167317),(640,38690090808156164995727385),(648,995365892903387224),(649,810742502202261534),(650,1026940026482163865),(652,316946806048744545341571121166),(677,125359158263965),(679,1040450275608092807),(681,1139536064882999453),(684,100949106403997718168330257),(690,1139547060938694829),(691,1139547061005811892),(698,103366643761311),(699,316949224343182218854402818104),(701,136355885244595),(702,1884387),(703,1117027413601517748),(710,16711983320),(712,109412398870107956040917039),(714,1139547609687875765),(715,247614002861602096447494873094),(722,9187518998982965215415),(724,75264155639668449299849369),(731,2454431560583041301546289728946210),(732,139100771729578),(735,13282160193960348811304),(736,995365892903387216),(737,891425031574052344718489354278),(740,111063292403859),(742,136355080093864),(743,128108541313192),(744,136355079848104),(746,1139539913509281979),(747,309519165923789295375412863002),(765,76473745605103084304244904),(766,136904768684185),(767,13429788193594314162220),(771,138554371817676),(772,130307833036972),(773,138554371571884),(789,102816753819818),(791,9334894774494990540970),(799,113259362132049),(802,14020088512500382261301),(803,13724936103172250435636),(806,1121515068766748853),(807,9335169497370795024555),(808,136355885252788),(809,138554908508340),(815,1139544861848199306),(816,58491143595844197104851467969476886584),(820,13355929156955920621615),(824,1121523865061097589),(828,8782516118010110126727959729545230),(829,127558852591782),(830,6862904952982655254586),(838,2515296122368525333366585419956258),(843,76473561155696538336854188),(844,9150287705671201398812),(845,28455207006),(852,14351864145614343323654),(853,128655209881738),(854,14499438098204019736582),(855,14647012050793696149510),(856,14315123789751604543522),(857,14942159955973048975366),(858,15089733908562725388294),(859,15089887040847405711394),(860,116010960453811),(861,299615645461932319828600889361),(862,9187577553475574890696),(863,136904768684215),(864,3547451),(865,968389382498336911),(867,3350793),(868,9924645567924050935814),(869,4722848424660931526698),(870,3481873),(871,3514641),(872,3547409),(873,14499591230488700059682),(875,3350805),(876,42041886152210343828399160411204214832),(877,3449113),(878,3514649),(879,1040433780786192519),(880,28411490944058791454490638),(881,130307833077937),(883,960671695881713977011655163933),(884,3547421),(885,3383583),(889,968375087236587571),(890,8523233532199885226122),(891,14647165183078376472610),(892,91277847249875045982658577),(893,14499591248083033849922),(894,28992077918),(895,503638508511075218679651362702857299361826),(896,229255959691314),(899,3350823),(900,102265252167696),(901,4103505916690493054526937070523963172245274690),(903,846779546498138282),(904,3383599),(907,4722789847075960176654),(909,62266284360688803328901254),(912,1134986279055695888),(913,76473745672658178293555366),(914,6899902037667010003090),(916,1035927977034801206),(919,3547447),(921,9298276032309361516649),(922,9039958559391059919052),(923,3350841),(924,6715263404610951700495),(925,1139544861848338604),(929,8633787863964255625246),(930,6125995857622615339517988326072334),(931,3350845),(932,711649014735487006),(933,3219787),(934,2028448957264014187361744988487686),(935,14647165200672710262850),(936,76171514150223618481225928),(937,6125995857622615339517438234714126),(938,14942313105852063088706),(939,15052993570294320398402),(940,1035908187906162790),(942,80273610948720),(944,3187019),(945,702641815480746012),(948,3023183),(951,34156139337734042256015377),(952,3514703),(954,3187027),(956,1116972981198831736),(958,3383639),(959,3449175),(961,3514711),(962,76473745672686219262918870),(963,307039356319737415769300418588),(965,1053922586415644778),(966,117657945710681),(971,299615645646399760565159534609),(972,1139513522478481561),(974,1288077325875011610),(977,1139540463399272636),(978,1121530463070388391),(979,3449191),(980,76171514150223616333480103),(981,34714767393885933500583382057903757640672481845282),(984,19940691831599649017217128282678812719),(985,32340979549718945017839630),(986,111225898316026438285582384),(987,1026919683100868776),(988,1396148323836420134),(989,58491143595836943550005854831098183767),(990,1053944573828915243),(993,4237315833064222388369022851401518292576829506),(994,644085121766645782),(995,1026931779137937562),(997,139100771778736),(998,3088753),(999,3481969),(1000,563016480183779388),(1001,316950433158366406686995251217),(1003,1139532212364050576),(1004,35062464555869065940647974),(1005,7490215850328657715346),(1006,1139547610761617589),(1007,231453774987314),(1008,1139547607473193129),(1011,833234658661220440),(1012,103916399476766),(1014,120960373448861),(1015,4612194984016132948048),(1016,128654404575387),(1018,2089320948200596116642836349575182),(1019,70124486651089690659840030),(1020,128657021952147),(1022,7600770183740147687454),(1023,936862535503691847),(1025,1121499123834814637),(1026,16913465473),(1027,508960090381549647),(1028,136901480038566),(1029,4722929496601989464156),(1030,28186771550),(1031,38690238422652149052342320),(1032,576512431430483982),(1033,1139544858761240749),(1038,1139547609419415733),(1039,128106997809320),(1055,684627416971264024),(1056,4722848424660931493926),(1072,13355924648406880313355),(1073,136353803870254),(1088,76473745668182069678473425),(1089,9150404799260976144438),(1104,80273610948654),(1106,819735405792378934),(1108,837749804301860922),(1110,927821796849270862),(1112,963869287847886934),(1114,15771418720),(1117,1139544861848600780),(1119,128654404575375),(1121,14020088508102268911676),(1123,136349643120727),(1125,1135006073687965820),(1127,8486452642841659629718),(1133,1288072926217846801),(1134,5829855740962542395422),(1138,1040449725315375251),(1151,626467180012941306791900463256),(1203,138555109974133),(1214,79172421287985),(1215,13429788191944845393964),(1216,1666400588180938805),(1217,12322934001327489499206),(1218,134704335896755),(1219,11142049619144025038865),(1220,128453091209501157257248785),(1221,2548015),(1222,2941231),(1223,1117019159009239136),(1224,1117019161626460249),(1225,69518842983037269615321177),(1226,136349643309145),(1227,770202407363797126),(1228,3449209),(1229,1139536064144801946),(1230,3481903),(1231,299615645461932319830211756057),(1232,316949224343182218854134317112),(1233,13872496542763753201752),(1234,1589822347588878350),(1235,6789090952341407989849),(1236,27717009502),(1237,810742502202212376),(1238,134702389682322),(1239,4722911482202540408888),(1240,23690477662),(1241,576514084926324816),(1242,91819892498566),(1243,136353804386393),(1244,13872496542763753201720),(1245,7896134288640320413774),(1246,1035907085978312785),(1247,711647912471961630),(1248,3481959),(1249,8597218685024632193230),(1250,4722911482203211546680),(1251,15200693644017212915768),(1252,129207180632271),(1253,1053925882802675799),(1254,68915413320611904489668742),(1255,24764219486),(1256,4722875446808451612720),(1257,1026937277300465809),(1258,3547423),(1259,11142297321521979711530),(1260,837770698043064486),(1261,28723642462),(1262,626472923997202643147464048809),(1263,101167351095319),(1264,12987016787982040104977),(1265,13577871061738244931632),(1266,761200153763561526),(1267,6369300612288459074867893543829551),(1268,11142315338119512449038),(1269,91280762281327490861613070),(1270,968374535870169230),(1271,13577348635934796931113),(1272,118211527385238),(1273,3367755563835374211227131578784773879110090783),(1274,1040450275608158358),(1275,1364642366220353550),(1276,10551974489564368805902),(1277,139104596893867),(1278,1121523864993988761),(1279,139103993176251),(1280,37783396411923846228574237),(1281,106391117392786004835549214),(1282,4722789864667407892497),(1283,3514721),(1284,3481935),(1285,232756908816962640674497576974),(1286,3449143),(1287,10589007612394208985168),(1288,86322065752122),(1289,3416379),(1290,2580767),(1291,1134987379708313724),(1292,80273610948704),(1293,616564265231091863081573466134),(1294,139102114128026),(1295,968361341395034254),(1296,1044952773643403353),(1297,136904567341208),(1298,14094123101),(1299,1396217593001721878),(1300,529881862866438752823886995478),(1301,927841585306673206),(1302,3383607),(1303,819754100107386934),(1304,1292563883072208918),(1305,16980418780),(1306,28413003779752412666126362),(1307,28411823044005510452027406),(1308,1035928531555762310),(1309,4722789854223926706202),(1310,38689426680315922522431502),(1311,3547439),(1312,139103523545288),(1313,7600878300365559554063),(1314,3416445),(1315,3514655),(1316,1121530462063755417),(1317,576514084926357584),(1318,5756032695184325312527),(1319,14315123807345938333762),(1320,120960171851915),(1321,16980418748),(1322,120956615057555),(1323,6862846396840844648499),(1324,103366643761291),(1325,103366643785867),(1326,102816686686381),(1327,139100771729562),(1328,139100771664026),(1329,1589797059895279630),(1330,102815008735374),(1331,46),(1332,824241204979908742),(1333,1288077325875011598),(1334,18136064257745605194104854),(1335,1139547610359202005),(1336,1414163272303042586),(1337,3383631),(1338,2892111),(1339,2951834874649078087697),(1340,111225787599529900205940815),(1341,2031745),(1342,136351656714294),(1343,8486470650093141934169),(1344,3247018808625449869326),(1345,69518621698681120282239015),(1346,13208413754460270542886),(1347,4464634545523806421080),(1348,563016480183746616),(1349,113652604392412726822567977),(1350,1053929181136314398),(1351,128649773473888),(1352,6863017558368784138386),(1353,87418758496305),(1354,28411527860064937010446350),(1355,126455112851590),(1356,932332543839166510),(1357,128655411306677),(1358,16711983288),(1359,2535581007851665260734022372622370),(1360,14295900304),(1361,2535600816102142132265419658395682),(1362,455617247536057158073671999502),(1363,2089335797133173826439968242941962),(1364,130307833036971),(1365,94905289007684416478355482),(1366,963870386419851409),(1367,1116994424628682904),(1368,846774596816076858),(1369,87421509361679),(1370,1612347497450889254),(1371,3449203),(1372,819742550939803702),(1373,842260002139996304),(1374,1053957775351300234),(1375,129662017083155134676664349),(1376,139100503318704),(1377,9298086833846011830353),(1378,7600761199081552486428),(1379,3039601),(1380,103366375415984),(1381,4706083593995028981276671116624008),(1382,8486340042405145018535),(1383,1121498574079033510),(1384,15200693644016407478328),(1385,102816753819802),(1386,14094123083),(1387,1053945129088532618),(1388,70729798241776068778418319),(1389,1135044010866049236),(1390,2028404384168011861222355525255174),(1391,2170465435547780508135207559380998),(1392,38219483515756136419408226871749042223),(1393,1135043456143368222),(1394,3416435),(1395,7932924202246808387718),(1396,1040433780853498025),(1397,61479147827040502342054075154961858594),(1398,11142315338119445266446),(1399,6863017558368784359593),(1400,38689205292379186219532358),(1401,6863017558368582992016),(1402,2941243),(1403,101167351906355),(1404,927820695659610193),(1405,990909579994022034),(1406,1666400589724663858),(1407,1414163272303042602),(1408,9187523484988258820246),(1409,1116991675178483832),(1410,828762947421692051),(1411,510079054327016750092518809631),(1412,1135028616293875868),(1413,1396148323836420118),(1414,1103500670391722134),(1415,76169927239267244206309432),(1416,1139544861445783740),(1417,9298280537012527620276),(1418,846779546229465235),(1419,120960373448863),(1420,115460197793931),(1421,164713282643592123120496281013406914592793),(1422,5829855740959857762334),(1423,968375087236792473),(1424,47757181997696576370892830),(1425,1589855886921424918),(1426,47757292678161569121812497),(1427,87421510336535),(1428,9298276004824792498293),(1429,13208332681418425950255),(1430,8412557571359201657000),(1431,114852675792886373586575389),(1432,68915413320611904489603206),(1433,8412526040113757872262),(1434,138554908500148),(1435,138546586230896),(1436,623997044472043218606417969352),(1437,113643749955257346237980728),(1438,123615100178952994481725446),(1439,111225898279992692725637137),(1440,13356433585953380851754),(1441,113643749955255696299327544),(1442,120959836577949),(1443,6641625098238087536670),(1444,86871954931736),(1445,8412557571359201697937),(1446,5829869268257387700254),(1447,139102985822269),(1448,9335169514965128675508),(1449,9335169510015715664027),(1450,8412710711340798935190),(1451,118211057508499),(1452,136355885293748),(1453,1139531664621740211),(1454,127004196847646),(1455,846779546699481258),(1456,13651730146209689124914),(1457,139100838338653),(1458,120960373448851),(1459,115462613713035),(1460,9335169522660099432620),(1461,9335106464570211262636),(1462,3481963),(1463,1139547609755197624),(1464,139104060407989),(1465,136355885252787),(1466,1139538811380236457),(1467,101167351849095),(1468,139104597278829),(1469,3416427),(1470,1053944574500069427),(1471,9298262516566905512115),(1472,139104597278907),(1473,134704537428114),(1474,139104597409979),(1475,5111783788313391428654160242147494),(1476,614080523888165736257593532438),(1477,13023883234188380749871),(1478,9335169522660099391665),(1479,76473708729631534686339252),(1480,711647909250457630),(1481,13651712138407981105202),(1482,968375087236792467),(1483,69823878640316744065187990),(1484,1135020363916157006),(1485,134704738697353),(1486,129206710821018),(1487,1135044010798645417),(1488,113810057543710),(1489,139104597278893),(1490,1053941280395296874),(1491,1026919682631098536),(1492,8486470663288824971398),(1493,5111781309108729780286607512166431),(1494,927840490828922958),(1495,8486430115490425069607),(1496,55617339958287229447651463),(1497,15975362285431414972430),(1498,14094540954),(1499,129206710386827),(1500,963870386016215063),(1501,968389382498336903),(1502,16624574910307145563291670),(1503,8633913996085943459883),(1504,544988887534764112),(1505,98967590600800),(1506,576524530555273298),(1507,129758144315562),(1508,544988887534731344),(1509,1035926881885814886),(1510,1360178899908419598),(1511,102815948423322),(1512,2028448957264014187371642338213922),(1513,9150620988537844391975),(1514,279803768798023857341666156566),(1515,139104060407869),(1516,1139547061006074073),(1517,233104854622302),(1518,11437373169657520111647),(1519,86441664356074460052430873),(1520,139103993176218),(1521,136905573990569),(1522,118211594494102),(1523,819734300642762767),(1524,8154384215269987958920),(1525,18112759891526742782501742838389424141),(1526,4178636939804778275867056914292758),(1527,1288077324264357913),(1528,1360181098931675174),(1529,576514084926357592),(1530,136904701575337),(1531,8658067552),(1532,103366643826847),(1533,13356005721448725102666),(1534,10551960980964509982742),(1535,139104060407995),(1536,1040449725517127830),(1537,927794302950825999),(1538,28412671562706054902177814),(1539,106390195037559124554014793),(1540,896344759403165015863483293712),(1541,126455716831366),(1542,27918336094),(1543,4722929486155689426973),(1544,15200693646216236204092),(1545,4722789853673566847002),(1546,136901546647641),(1547,9187577548526832779416),(1548,4722789852024635015190),(1549,38690090763120168722120729),(1550,118761685926023),(1551,626468995172747323093038760091),(1552,1035929081647349928),(1553,37783101309054662545375249),(1554,12987485179385918242908),(1555,13208413754460270772294),(1556,316941969976585270539126980630),(1557,950360688727310483),(1558,6715326495140123959319),(1559,708166385832406597224523751450),(1560,7895918079570966880271),(1561,14020628999432590827580),(1562,1139528366086906013),(1563,129207381934285),(1564,1612416766616059942),(1565,115462278439051),(1566,11437373169657520209951),(1567,122408351372412926619615298),(1568,102816283861146),(1569,100952795824878851417890895),(1570,1040450275608510671),(1571,114852675792889122701271100),(1572,827009236169668756929677746190),(1573,136905573990583),(1574,828762948696940713),(1575,14764630043),(1576,66495642868674223577227286),(1577,576512431430516758),(1578,4612231016111619686488),(1579,1010193227901060127682560852034),(1580,123315045737123898500644930),(1581,118761685827607),(1582,203426093613138),(1583,15200693644017212915800),(1584,120959836577951),(1585,12617973809),(1586,10847144907794660253719),(1587,123617129618052973334986786),(1588,67299874919211186969567708760530026562),(1589,75264044828582025327083665),(1590,68915671629080378624770214),(1591,383800101383787292599848787982),(1592,1914089222441812010),(1593,14765604891),(1594,129207381475467),(1595,9298280536462973132967),(1596,126457998663827),(1597,1139547061006074068),(1598,14462706768234112671750),(1599,6775131975356348764950071230414920),(1600,6774859662702258768415708425093199),(1601,1121523865061089449),(1602,1630361895557636173),(1603,117570471193471488694116358),(1604,129207381745803),(1605,103916332474506),(1606,7896044218846057586715),(1607,4612194984015730294826),(1608,12322848430735546228806),(1609,67963555842068352477073370509482319890),(1610,1139547061006074067),(1611,7708226811946787237148528652976173),(1612,4722875442960160981071),(1613,12323339323644752551950),(1614,995407130697097394),(1615,13652112894997371207764),(1616,108202698242201285848326219),(1617,1121523315305275561),(1618,827043686533885356516693344326),(1619,106390195055573523063570461),(1620,5111697120722470832485485622575190),(1621,1121521666105204940),(1622,1040450275608019079),(1623,103916064104594),(1624,6899902037117254189202),(1625,842273197286178962),(1626,10551960978765486702617),(1627,1058449279075721355),(1628,120960642089162),(1629,20771215915288153484462606280588328994),(1630,1053959974777675963),(1631,8633923006042299834539),(1632,129205167038618),(1633,9298280528218313654452),(1634,4722875442960161013777),(1635,14765211723),(1636,8634067131677480796298),(1637,4722929486155689361437),(1638,15906521293),(1639,972895730300870791),(1640,454634856505791655805331191643960242651202),(1641,4722875442960161013839),(1642,7895769475629287972881),(1643,102816686669997),(1644,7895922604615500742673),(1645,136901815623856),(1646,117570471175457090184601610),(1647,11437526291494759424041),(1648,6288294709540321106910483858055195),(1649,11437508292489815449622),(1650,837770147146154130),(1651,1544941850216283131658429245590341670664903979647424127007),(1652,8670933532245900910607),(1653,1427417850506677007530128195947216313386287135),(1654,1040450275608289415),(1655,1121521666105114777),(1656,10551960991960700018710),(1657,990909579994456269),(1658,1522263958689046551),(1659,112443752373287389384835154),(1660,1139544861915447469),(1661,86441664482188444832096281),(1662,120960642048205),(1663,911199133549168778855748345964),(1664,120960373383315),(1665,139104597352636),(1666,15201166525826175991856),(1667,16617053857906804222867422093791944710),(1668,67133518578305132504567109716080394274),(1669,114852675792881974466011165),(1670,1360184397399375886),(1671,1058448728715903115),(1672,1116992771535577142),(1673,123615100291544634567647238),(1674,115462278439071),(1675,102816485294234),(1676,819754099772031030),(1677,87421443268750),(1678,122406174417886809864421391),(1679,14765605011),(1680,14564368538),(1681,38689795660256485818368017),(1682,103366643761299),(1683,747770793801031125508347273230),(1684,7600707147089931124824),(1685,113810057510942),(1686,828762946549137542),(1687,5571493222694936502303),(1688,100067572031634),(1689,123314123386407213708361757),(1690,4178636939805184104236678524428310),(1691,977351494393905232),(1692,8597020509046694117545),(1693,1117021362931564587),(1694,1135035762783133774),(1695,8412526040113757782044),(1696,98967590600816),(1697,16617114722467984875198678134427828230),(1698,1026919682966642856),(1699,313095338675966742005524819558420930232334),(1700,13208350699117684908079),(1701,9335169522660032282796),(1702,5801348564849305909820899254321199),(1703,136904768675993),(1704,931005871577534198519868244024),(1705,1139547057851531384),(1706,139104597393589),(1707,69218603808008321091493910),(1708,16912490593),(1709,1053944574902657067),(1710,12148154512),(1711,7600896314764337471503),(1712,343038857189264673762305557421812978409503),(1713,927820693310414895),(1714,343038857189269626429231093826208976781359),(1715,10552226713686711427089),(1716,106391228194854234101506072),(1717,7895855050621090185245),(1718,460561452940068936399785811995),(1719,76171514154704675972505750),(1720,1058457524204880006),(1721,41210408696220151984009947662392877086),(1722,4722875442960160981009),(1723,10552217705386602651677),(1724,1135044007577395369),(1725,1035889492785487943),(1726,9150512885652569923662),(1727,9150422813660022513722),(1728,9298280536462973132950),(1729,7140022261010161706786314215211100),(1730,76472970648195005167272104),(1731,76472970648196654568931496),(1732,76471494908670757804802216),(1733,6862837345655286128655),(1734,9298275989428407902297),(1736,9298275991627162722397),(1737,9298086840441269624910),(1738,1134992875521319005),(1739,9298122867041077305433),(1740,623997043918631865004070428822),(1741,41875732751773341247831950807077806230),(1742,871584748658466996424765325404),(1743,8486186877131357364311),(1745,6789212565475876470904),(1746,4722803383716385382425),(1747,34230825868744381210708939818752270358),(1748,31133086873890274500878350),(1749,569521333742904006832557457553),(1750,69521167673662056447795350),(1751,8523364151434767949974),(1752,5801279234161443803742943219802134),(1754,797230053381603480),(1755,76169189653272308732854417),(1756,9187523499831867146419),(1758,1117012018358452376),(1759,6752323574879831130256),(1760,309519165923789295375412879389)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2514688 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x339e6c0861119cd 0x36065968b4b19ad 0x360418d8a5d1399 0x363e6ab8a9b139b) (w 0x77c1b68b23093d 0xcdc18982f90716 0x52c0a18d8f0646 0x339c0898da7035a)) (q (w 0x2c8e02b860d1b4a 0x28fc686cd0d0759 0x15cc0f1879b071a 0x257a6c7c0ff0c7e) (w 0x363c6c0892b1932 0xc746d0c31f041a 0x32b412685ac9b67 0xc441348a6907ca))) (q (q (w 0x9361b6836f05b2 0x1e6c4ea81c102e2 0x7d407f863f0ae6 0x3ee1c5832301f6) (w 0x127a1f2cb0f1265 0xbe407d81df1362 0x2c8c6d98323066e 0x369402b8ce70c1a)) (q (w 0x32645d640fb82b2 0x10144bb42f99a82 0x3ee30880fa893f 0xcfc54e8c6b1011) (w 0x30846ab8d809363 0x44c4d88b890102 0x369c0d6814b152e 0x3ec02b8da50226)))) (q (q (q (w 0x2a746cc8c208103 0x36846104b0f867e 0xf9464c849e9647 0x5645878b230646) (w 0x20604080fb00ae 0x173c1dd840d1985 0x30841f2c2d31626 0x268c4ab449f867e)) (q (w 0x35045818b2d1652 0x1c844d14b2385a6 0x31ae41a89bd1066 0x308459182071b01) (w 0x77c3304cc3893e 0x276c5038cc30646 0x198624f89a90fd6 0x9dc197833103ed))) (q (q (w 0x25746a08405187e 0x25e44bb89211182 0x31ac4f084951536 0x26a450387eb0cc2) (w 0x127c4d98bf313b6 0x2a1c4ab44058c1e 0x35045818b2d1652 0x1014040449585a6)) (q (w 0x2fca040c05701f6 0xe3407dc2891b26 0x10166d382bb075a 0x7fc5cb81130c22) (w 0x3ea330c33b0406 0x10a404540fb8226 0x14e40678533088e 0x26cc5f9808f08fa))))) (q (q (q (q (w 0x44c0f180fb1022 0xc7c404838d06ca 0x2c4c3d48cdb049e 0x80c0ff82011af2) (w 0x101207dc6610676 0xa0a661c33b0226 0x26cc5f981150232 0xb645348051080a)) (q (w 0x330c18f831d0442 0xa0e02b80810676 0x7e40458025019d 0x14cc63c8429083e) (w 0xaec1d6838d0a62 0x5c4047809918d6 0x7fc0898c531022 0x14e44d9847d0676))) (q (q (w 0x22e4d487eb17e6 0x29a41d6836514a1 0xc74110823f05b2 0x2fcc29c808b063e) (w 0xcec33080fb0506 0x2060ac80570102 0x119421880630e99 0x70427983c708ce)) (q (w 0x29c08981150232 0x141427b8d7d1712 0x248c0ac89b70a16 0x3ee2868961118a) (w 0x26ec4a089891051 0x200c2d286f10556 0x3fc59684c70386 0x2a6c4d888090ca6)))) (q (q (q (w 0xcfc3378a9d18ee 0x13dc35f85af0c1a 0xa0e19f8d6f0226 0x28445048c9b0a65) (w 0x70c29c8d910de2 0x121c053835317aa 0x1442578a68880b 0x7046ce85430302)) (q (w 0x1dcc53989d50f1e 0x13c427983c708ca 0x101408981150232 0x35f467680a7090e) (w 0x26dc49188c512ee 0xd4c0ac82831b1a 0x20428684f700ae 0xf8427942839b4a))) (q (q (w 0xa0e30882828b4b 0x168c313848d0b2d 0x17bc2ee82a1053a 0x183c4b946618af2) (w 0x204405186611313 0x1f244bb89610226 0x1e9c6068b7b1352 0x2622330c453101a)) (q (w 0x28e415f86350af2 0x13c427984a307c6 0x1dc457280fb0cc2 0x26444ed8c0d148e) (w 0xa0c24f8d8d136e 0x141427b805702b2 0x3694040850d0a16 0x101430889328507)))))) (q (q (q (q (q (w 0x26dc4bb81130296 0x7fc27b8bf5172e 0x2e1a202c33b0406 0x13dc6bc866f0f52) (w 0x284619d82030402 0xf1c10688411311 0x3ec33084f3063e 0x26444ed8a470ee2)) (q (w 0x10145088d8d136e 0x142c28682830676 0x15c04084f70a0a 0x28e202bcda502b2) (w 0x2cc2040c7b70012 0x2b4207dc00d0012 0xe6c5ad42839352 0x3402330c2df080b))) (q (q (w 0xc7420282df18f2 0xaa410f82a49313 0x1e6c3598a3f0e0a 0x121c18a85730832) (w 0x45408c825d014e 0x6b4481893f124a 0x87e45789171282 0x1cea18ac39f070d)) (q (w 0xe7c67c48139026 0x13d420085229423 0x16c41414ad189e2 0x308411f83ac9663) (w 0x169c3914b5b8636 0x369a391c6bf0cde 0x2e1e308811317da 0x87c6d785a71b71)))) (q (q (q (w 0x164c6d283030c1a 0x2e265c3831f063a 0x2fb64a08c991249 0x1a5e102839b0d2d) (w 0x1edc05e80f30521 0x133c265869705be 0x2b441e183bf099a 0xc74574860d09e2)) (q (w 0x2b2205ec31f044a 0x261416f839b1026 0xc745c480bd01ee 0x183410f8b8702b2) (w 0xc0c6d2859300ae 0xe7c2888692817b 0x27d429183bd001a 0x12b467286f50ca2))) (q (q (w 0xf0c14a4291895e 0xa4427a8ad10b56 0x2f419b833f0676 0x36940ac8303043e) (w 0x2e1c02b860d0b26 0x13dc39140bd8c22 0x70c0d581c0843f 0x1c6420b8a470eae)) (q (w 0xeb415589e91416 0x34ec4b980a7090e 0x354c49188c512c2 0x87c4ca8d7f1afa) (w 0x1414306815915d2 0x1cd20d5c50d0a16 0x1a4c34a86510c0a 0x2f541ed8c5a8523))))) (q (q (q (q (w 0x258c14885391482 0x26544db8d7d1aa6 0xcdc19f833b1606 0x13dc30681590356) (w 0x15c05e86110a1a 0x1b403380ce817b 0x8fc0f78d710a66 0x198418d8c210486)) (q (w 0x15bc2b9853908fa 0x77c6d886eb0f1e 0x44c0a581431b4e 0x31e4288866080cf) (w 0x19e033831d1b5a 0x15fc50841ab8c26 0x184c148c39f0c06 0xcdc19f833b05f2))) (q (q (w 0xb7a0d5cbed0356 0x91454b8c21000e 0x1afc337864b13b2 0x44c3b88c488997) (w 0x29c144848713b6 0x13dc4ca89b71afa 0x148c19f84ca8a47 0x36940ac81ab09ee)) (q (w 0x165a0d5c0bd00ae 0x167443682190a7a 0x20a430b81df0b3e 0x1e9c24c848d0cd2) (w 0x2fcc2bc849316f6 0x24fc606880d1366 0x24e449e89411206 0x14cc21481ee8433)))) (q (q (q (w 0x314c33081710636 0x2624089814b0286 0x8645f985390a47 0x344a2bfc4530c1e) (w 0x44c62988110146 0x1f9467b84a309e2 0x178421a87550eae 0x15e45bd8ae50cd2)) (q (w 0x258469d8973181a 0x35fc4c88923118a 0x132c2cbc60f136e 0x13dc282850b0a1a) (w 0x15fe33b81590afe 0x14c427584e71595 0x5840b88039143a 0x276c36e811318a6))) (q (q (w 0x2d6458686508b3b 0x2041cf86930b57 0x11f429c8a330b3a 0x183c10c89b317e6) (w 0x173419b832308a6 0x8662bf833f0676 0x1414285850d0b2d 0x15fc19f821909ee)) (q (w 0x36940ac80bd0356 0x2e5a05ec0570cee 0x294c0d68113062a 0xaec4e641ab871e) (w 0x44c0a581431b4e 0x2e5a10cc60d1536 0x336c0d58219070e 0x6ae1c78a53067e))))))) (q (q (q (q (q (q (w 0x8662d58b550d25 0x29841898b5317da 0x1f2c302828d06d6 0x6ac5c680b30ace) (w 0x183454d838f14a6 0xe4c0d88bfe8357 0x2cb40f182870526 0x169c40489b1062b)) (q (w 0x294c66d8bf50d7e 0x2d4c2784393871e 0xa341b58a610626 0x2cc2b389b70f96) (w 0x13dc1c9857f971a 0xe3c3068a9b0356 0x2d2c1068d8e8357 0x27321c9c31d063e))) (q (q (w 0x50c15d8b4b0456 0x44c0d68da70296 0x294c19f8cdb0726 0xaec6d541ad871e) (w 0xe4c0898da70457 0xe4e1c78a530f96 0xe4c19b833b1b0d 0xe3c52986130aca)) (q (w 0x33020d6c1ab035a 0x2cb40f183cf0362 0x1afc1248c211696 0xe3c529833f19b6) (w 0xc7c11f8b2c8727 0xe3c52987cb063a 0x167619d80808b2f 0x15946978597066e)))) (q (q (q (w 0x13dc30983931afa 0x36940ac81ab035a 0x15c05e838f14a6 0xafc15d8c208357) (w 0x2b9424c86311052 0x24fc60689b30af2 0xc520d6c93d1282 0xcfc5298c21139a)) (q (w 0x154a18ac38f19b6 0x11ea2a9c38f14a6 0x182437184450f8a 0x145c274855317fe) (w 0xaec12481e30d7e 0x52c0a1831503fe 0x183c54d86110226 0x165a18ac38f19b6))) (q (q (w 0x18dc0d68315070e 0xe3c19f8cdb1026 0x250a0d6c60f0c22 0x86449e89411662) (w 0xdac530831316a6 0x1f2c302828d0646 0x6b45c680b30ace 0xe3c529860f1536)) (q (w 0x92447f41ad8c22 0xe3c19f8cdb0d7e 0x5640d684f70c22 0x15c0d580bd1b4a) (w 0x13dc3078a9b0afe 0x2f41c781ab035a 0x15e0ac8da500ae 0x2fca05ecabf0e81))))) (q (q (q (q (w 0x222c44e89b31642 0x16bc58941ab80ae 0x222c6698898835b 0x2e444e8431580ae) (w 0xc542a1885d03be 0x226424385af113a 0x13dc286889b0d7e 0x6ae02b888b0356)) (q (w 0x20646df81ad097d 0x226419f81591722 0x230c5d041ad80ae 0xdfc2b78791148a) (w 0x6b40ef885d0a86 0x6ac44e888715d2 0x6b602b8899067e 0x22645c8876f1031))) (q (q (w 0xdfc5c5856e862b 0x308442e82bf0a86 0x17bc18a8db703be 0xcfc443889d02b2) (w 0x2e840d680571132 0x20620d6c1ab00ae 0x1afc2d78b911a46 0x15c0d684f71132)) (q (w 0x173c4c28402870f 0x18441c38db71842 0x13fc35f866f111a 0x56419f81ad09ee) (w 0x7da0d5c1ab00ae 0x30fc54f868106fa 0xcbc249853b0ff6 0x2f245f989a90662)))) (q (q (q (w 0x21fc4448ae31512 0x226c286889d1122 0x15c44381ab1132 0x2e4407f89ea8357) (w 0x226464c888a835b 0x87c3088057070f 0x4da10fc33f0356 0x19a42f6861d17ae)) (q (w 0x183c44b8a8d04ba 0x121c29c8b7b1116 0x26cc5f986fd181a 0x87c44a84cb09ee) (w 0x15c443833f1132 0x121c5ae41378356 0x14342b98899043f 0x4dc44d89db140e))) (q (q (w 0x2de43da444580ae 0xcc43aa81f7055a 0xa0c31b863b0c7a 0x22642d88a870926) (w 0x2f245f985390872 0x6ac448887f1112 0x22544d487c90a1a 0x15c09b889b088a)) (q (w 0xa0c2d88898826f 0x18dc1ba8cfe8357 0x1f3c522867f1186 0x150c2b787950f22) (w 0x11162f781df10ba 0x111444d821f1791 0x227444c85ef062a 0x87e02b860d112e)))))) (q (q (q (q (q (w 0x1fb454d84ad0ca5 0x19fc597853910ba 0x2d7218ac637113a 0xc5440087cf14f2) (w 0x19bc2d788990bde 0x1434446889b0d7e 0x225c10f84f709fe 0x15c09b889d0c1a)) (q (w 0x21740ef89be843f 0x281c5f985730a86 0x1fa466d431593b6 0x226c35f849f0492) (w 0x87c18a84f70a1a 0x87e02b889d026e 0x227419f87e71135 0x87c19f889b0a1a))) (q (q (w 0x1b645c6421f80ae 0x184454d83159116 0xe3c3e582ab0c1a 0x15c09b821f1132) (w 0x20641498b46888b 0x14e424c8bff0b2a 0x22643e58bf31366 0x12fc11588188aa7)) (q (w 0x224c2a9889b0b62 0x87c44c87cb0556 0x15c2228895026e 0x207c25184028aa7) (w 0x184c1248637178a 0xe4c35f866f151a 0x13fc286888d1136 0x111444a855309ee)))) (q (q (q (w 0x4dc02b81590f96 0x18441c34137843e 0x87c0d58894843f 0xc8c19f889b0a1a) (w 0x1eca02bc057026e 0x21e4419837f0132 0x25e4487897107d6 0x2644d289e0826f)) (q (w 0x243443b883102ee 0x208c6e088168357 0x2aaa10fc5ef0ede 0x7741f58879017a) (w 0x2f64bc890f12e2 0x1e6c18e89d51aed 0x150c029856f057e 0x22f44ac81dd10ee))) (q (q (w 0xe1e4868975123e 0x35b441185d7102d 0x1eca10fc21f0566 0x20dc0bb80990566) (w 0x87e10f891310fa 0xe4e01984e907cd 0x2644f082b314c5 0x13a614982bc888b)) (q (w 0x3322a9cc8d185d 0x1be4433457f841a 0x28fc2a1881710ee 0x20e22e6c6fd17e6) (w 0x370440a85d783be 0x216c42b8855052e 0x834222461d908a 0x4dc2e689d9106e))))) (q (q (q (q (w 0x2f209bc2ab1aba 0xeb41ba8387043e 0x15c30e81dd026e 0x183402b861d03c2) (w 0x4de1628d08817b 0x2aaa10fc0990ea5 0x2521c3c6ed1426 0x96c06b801f803e)) (q (w 0x87c0e08811054e 0xc0c04c84990566 0x291c4d487c90b26 0x25637e8a3f13b6) (w 0xbfe6ae82ff19b5 0x25dc6c88cc51069 0x12c17a816e8b9b 0xa5c481404b85be))) (q (q (w 0x169c4ec467f928a 0x1afc34bc66f05fe 0x18740f080bd09ee 0x2052371c60d00ae) (w 0x216c42b8855052e 0x19fc4a046f5908a 0x12a33fc93f1052 0x13cc27883db01ee)) (q (w 0x19fc09e8b1f19da 0x13dc5d586f509fa 0x78430e404b95d2 0x2f430686e30096) (w 0x273c114404b80ae 0x16bc4e840bd8566 0xacc6ba84f70d7e 0x15c40a88570932)))) (q (q (q (w 0x8346b689f28c3b 0xc7418f81c1057e 0x1e6c0898a3f13aa 0x276233fc5731b4e) (w 0x312a371ca9d0f52 0x80417f8b0f02ce 0x1876025861d0dc6 0x308415f80530bad)) (q (w 0x211c422885b1b6e 0x18740f0884f107a 0x2cfa2ebc04b00ae 0x1f2442b861d8b62) (w 0x205442986f59352 0x90237cc05710b2 0x13c418f803501ee 0x1c8e09e8b1f09e6))) (q (q (w 0x19fe07f863f0cfd 0x19fa01ac035152d 0x175c37c81dd0c1e 0x13f42e6467f8096) (w 0x13dc39181dd0aa6 0x1be44ed8a470cfe 0x2ff22ebc04b0bae 0x213c41c805313be)) (q (w 0x77c029c847107a 0x211442d89db148e 0x276233fc5d700ae 0x19fa37ccc21159a) (w 0xe1a2ebc5d703c2 0x14e41c805302ee 0x28fc10f81df1029 0x14c4ed86fd148e)))))))) (q (q (q (q (q (q (q (w 0x211442d885504ba 0x20ba029c5d700ae 0x242c4b78969052e 0x17bc3da421f92d6) (w 0xa5e41b88311066 0xe1e411845d1061 0x20443e48099052d 0xafc35f839d1352)) (q (w 0xc7c18d811302ce 0xaac124823f043e 0x8040ff83a5075a 0x25c459b80c0843f) (w 0x25bc6238968873b 0x774029467f92d6 0xbcc15e8ac88e6b 0x87c61086f9040a))) (q (q (w 0x1cd402985d70096 0x2d22025c05303c2 0x16a2029c04b00ae 0x3094625421f8a36) (w 0x1f44341889b0c6e 0x14c42e854306fe 0x22744d4878f0ff6 0x7a025c04b110e)) (q (w 0x704153817f02fa 0x26415984991022 0x2a7a00fc9db148e 0x1f443408c3f026e) (w 0x2b944d487fb0c72 0x2a7c6344053981a 0x17bc029413783ee 0x16f409b83790c8a)))) (q (q (q (w 0x1fac3fd865d0b62 0x2a244d485030a12 0x213c191863910ae 0xcfc42c8847107a) (w 0xcec19b89ab04ee 0x12c19e884510b6 0x1f2430e404b80ae 0x211c04a89a910a6)) (q (w 0x1c4468286be80a7 0x83422282a709ee 0x25624c809913b2 0x357404a805310b1) (w 0xeb40ef82ab102a 0x77442b88451076 0x14e02b804b0742 0x1f2451f861d003d))) (q (q (w 0x77c40a89a90dfa 0x215c029833f10b2 0x774423883b108a 0x215200fc0570606) (w 0xd84424825d0c1e 0xc740e082bf014e 0x1bf40898a470d82 0x20e40bb8c5313b6)) (q (w 0x15c422883b003e 0x214c553840a80a7 0x21240fb86110562 0xb14053809f1a3a) (w 0x291c60981c101b2 0x215462989db04ba 0xcec4d582770522 0x215c0298337067e))))) (q (q (q (q (w 0x20ec422883902ee 0x15c427883d108e 0x304a029c01f0096 0x83412e82a90376) (w 0xc7418f8d4d057e 0x1bf40898a47147e 0x314204acd3513b6 0x12fa09bcbf30a72)) (q (w 0x184404a43798566 0x1834029833d003e 0x4a43088900812b 0x219c488821f1206) (w 0x7c029833d012a 0x7845708552843f 0x111600f89db148e 0x19a2d4c053043e))) (q (q (w 0x16a4033c72309ee 0x87c029833d0c1e 0x87c30985a98096 0x287467784ca8baf) (w 0x314c5fe817110f6 0xcf422589db148e 0x6ac27b84ca8e6b 0xaa20d5c97112e6)) (q (w 0x6ac12e83610376 0xc7c15f820d03c2 0x28fc39a8113063a 0x6ae19e86fd0d82) (w 0x147c6778a4119e5 0x2444265851d0a36 0xcf422585d70356 0x12c029821f003e)))) (q (q (q (w 0x13dc4fa41ab8b52 0x121c18f89031792 0x34d448081130252 0x25448788670c22) (w 0x6ac029833d003e 0x14c19e8066812b 0x19e025860f012a 0x183c04a844500a5)) (q (w 0x7842a9406780ce 0x14e408989888253 0x4de27e8bf3026e 0x1c8c29184f70a21) (w 0x12c30981370252 0x291c029833d003e 0x6ac04a806713b6 0x18440f081ac803f))) (q (q (w 0x183444b86fd147e 0x222a033c01f00a6 0x26cc29c848719e6 0x147428d8cef17e6) (w 0xcf4265889909ee 0x187444d40959126 0x22644d480950f92 0x78440c8067112a)) (q (w 0x7e0258053003e 0x77c15587d31029 0x215c19f838d075a 0x216c00f860d10aa) (w 0x3054405404b80ae 0x12c41c854317e6 0x183442a88570bde 0x12e19f805710b6)))))) (q (q (q (q (q (w 0x150c30788c310a9 0xe346b488391092 0x336c3c787fb06ea 0x127c42b8d791352) (w 0x15c42d88590096 0x1e3c113404b803e 0x2c1c18f40539352 0x7c19e8c771362)) (q (w 0x77402984f717ea 0x2562f7880a80cf 0x1732033c61100cd 0x19c094c1dd03c2) (w 0x2dfc29840678096 0x59c09e866f1706 0xeb4404831f06ca 0x127c1008d790f52))) (q (q (w 0x7c19e8a9d0262 0x12e033804b0252 0xaac40a80991549 0x19e1c683ad03be) (w 0x150c31c809510ad 0x215403381299072 0x216c025801f0c1a 0x1bd440a406780ae)) (q (w 0x4de02b885303be 0x215c307809510a9 0x18e44d4878f1b3a 0x195409b88390a86) (w 0x12c02b806710b6 0x2124244846480cf 0x44c27983c707c2 0x276c40884f70ee2)))) (q (q (q (w 0x26431c8a89087a 0xc8c0258655102a 0x4de02b885b00ce 0x215409b81df0251) (w 0x15c42d804b0c1a 0x19744c988568253 0x18e454489a90fd6 0xc8c42d804b0252)) (q (w 0x32a2033c05700ce 0x359418f89f503c2 0x184402984f709fa 0x12c033833d03ba) (w 0x4de2a188728253 0x2eb443984871995 0x6ae4658d410f6e 0x1bc45d8899d1799))) (q (q (w 0x3fc03a81c11a5a 0xaac1498bc702e2 0x335c1358cc11b02 0x77430781ab040e) (w 0x4a461082d30262 0x4c600f8067067a 0x2e943db813708a1 0x20ba09bc8cb1a82)) (q (w 0x5c40e08099052e 0x36041558287179e 0x291c09b820719ae 0x26a44ed87c90ff6) (w 0x77461082d30262 0x4a400f8067067a 0x132451241318096 0x18fc08783651496))))) (q (q (q (q (w 0x8fc0f0816f075a 0x358418e831f0486 0x77402984f709fa 0x12c00f8067067a) (w 0x28a2029c60f0262 0x44c09e808b09fa 0x19c0258655003e 0x4a402986130262)) (q (w 0x16c455a88308117 0xdd433f839d0c3a 0xafc106823f075a 0xcf4045831d063e) (w 0x1fec3e4813100ce 0x1e9c6068ae51352 0x12c0948053101a 0x32a2025c06703c2))) (q (q (w 0x14e4d4878f0f76 0x34fa033c9f70549 0x12646ca408b90e6 0x1fac5f989b318d6) (w 0x2c2429b410f9352 0x6c453041298a66 0xaf4274828717fe 0x2122098c1e30f96)) (q (w 0x183430880b30db2 0x12c1c787cb0556 0x4de02b8857003e 0x18720d5cd370d7d) (w 0x214c0d58859139e 0x92442b8499026e 0x2054098820103fe 0x7c02587cb00ae)))) (q (q (q (w 0x298429c8c6e8263 0x18fc07f828717fe 0x1f2c30882bd09d2 0xc7a09bc01f0096) (w 0x314c27b8113004e 0x10243d1402797e6 0x14e40b880268357 0x2ffc5c284d514c2)) (q (w 0xaf42748a5d050e 0x4c40ee87cb026e 0x2fd2013c01f0096 0x18345cb8b8d02ce) (w 0x7fc100838f14a6 0x2d4c6a341378f96 0x183c530863f01fe 0x159c5c685e50bc6))) (q (q (w 0xc6c09e81670d7e 0x7fc100838f0b2e 0x4c409b823f0492 0x12c00f87cb004e) (w 0x29c3078848804f 0x2a6c129817100ce 0x2d2c4d585b906da 0x9c0f082b90576)) (q (w 0x294c02b87cb0556 0x9e025801f071e 0x2eec42989b71661 0x70405388490c22) (w 0x5c45a98199107e 0x29846928a470626 0x215c14689db06d6 0xcec4d588590ace))))))) (q (q (q (q (q (q (w 0xc8c19b833d067e 0x15c025838f004e 0x150c5924027803e 0x20ec44e81dd10ba) (w 0x4c6013881900ae 0xe3c30686110629 0x22643e58d5d0556 0x20ec19e81e10262)) (q (w 0x4de013801f00ae 0x126427485c117fd 0x165a0d6c8191132 0x87e19e86bf02ce) (w 0x16c46b9813d0b2d 0x7fc124821f1136 0x226409b8895035a 0xcf40f081310f96))) (q (q (w 0x15c00f80271076 0x2c582871a803f 0x10a4696402785be 0x28fc1798d0c80af) (w 0x360c005879b05be 0x2b12098c08f0176 0x26cc09bcac30a86 0x150c34c41ad97e6)) (q (w 0x1e3c0d68d831b1a 0x13fc4a041ad9352 0x126443c422790ae 0x272c49f4243902e) (w 0x211427f8902852f 0x20e427f886c862b 0x10f60ea801e8813 0xf46ae82f30759)))) (q (q (q (w 0x187440a403d8dc6 0x26444ca87cf0a1a 0x1116087869b0b9a 0x10f400f860d007a) (w 0x2c4c17f866c8993 0x205c1bc887889ab 0x20dc1bc89788a23 0x1a5a1bcc511181e)) (q (w 0x13542d7837909ee 0x150c1214379887a 0x25e2288cbf31366 0x144441b897b097a) (w 0xf840988ae6897b 0xc7418f84f3041a 0x1a644db85430292 0xde425e84f71b1a))) (q (q (w 0x4c621e801f0dbe 0x1f3c5b6861d1811 0x32434d8991132a 0x1324098803d021e) (w 0x72201ec01f087a 0xf2064cd2d044a 0x7c0ec801f03b6 0x75430881ac807b)) (q (w 0x7c01e833d067e 0xcf400f81d5088a 0x7c0ed803d067e 0x20d404e8932807b) (w 0x4c605a81ce821f 0x30b20e6c1cd1699 0x157c0e543798606 0xf862ae8bfc8397))))) (q (q (q (q (w 0x2c02148c2050521 0x3bc58a443d8672 0x12f61008b9e888b 0x301a264c5631809) (w 0x1a8459745118ab6 0x147e35187b48a3b 0x33ea291c6a30c39 0x158451a45538abe)) (q (w 0x15762c3868c8ab7 0x12fa2afc6a51341 0x7ac16444bf8d4e 0xa262b182888593) (w 0x30d22b0c33f1625 0x14a41b74397872e 0x16a654e87a88ac7 0x732176ca9d05d9))) (q (q (w 0x1a9428841cd81da 0x170634f880e8a23 0x285a2e6c601183d 0x175e3b187791402) (w 0x15ba30ec48908c5 0xa6233fc573026e 0xa1c5e7468d80e2 0x31dc636469799ae)) (q (w 0xa6469646d9897a 0x1bd239acd710deb 0x1cd430986f580ae 0x91418f8145027e) (w 0x135434b86d9093e 0xf40ec81db1446 0x17bc28e449f803e 0x35044658b290116)))) (q (q (q (w 0x127c029408b974a 0x14e00f81d503b6 0x1cd415e46d98c22 0x51466081db075a) (w 0x1cd45914753827e 0xdd42eb826d06e6 0x33040a2813f0ea6 0x26dc33f87931332)) (q (w 0xf430781d503b2 0x127c36c801f03b6 0x2c8c5bb87348baf 0x175c18e81cf05b2) (w 0x183c33f87931332 0x127c4db81db03aa 0x330436c801f03b2 0xe744b5449f807a))) (q (q (w 0x1bd4029439d92ee 0x7c09f8145007a 0xb6405a81f280a7 0x175e18e8b770c26) (w 0x12c426283bf1991 0xdcc0f980b7157a 0x2ea1dfc68d0d56 0xefc003800b15b2)) (q (w 0x76c24f8053039e 0xf40ca801f007a 0xeec2e84053803e 0x184c55e85ad0962) (w 0x1bc0fd80b7005e 0xc4418981cf117e 0xcec1b6836f05b2 0xf40fa833f074e)))))) (q (q (q (q (q (w 0xf40ca8053003e 0x330424a43bf803e 0xefc306819506da 0x7644db83a70676) (w 0x7c01e8053067e 0x32600680c880a7 0x2f3c04582230bad 0x1e44522831f03aa)) (q (w 0x2ddc0f7806f05a6 0x52418f831d05b2 0x3f46ce408b93da 0x7bc05a80710116) (w 0xc7c0ec89ed16ee 0x22e0a4831d05b2 0x2f1c305844d0a65 0x1bc038808b1982))) (q (q (w 0x6544f68b7703de 0x52418f831d05b2 0x1c463b85a880e3 0x52418e831f05a6) (w 0x29a405b861280e3 0x22fc03782d9049a 0x27b40a4836f06da 0xe9c0ca81f50117)) (q (w 0x3f430781ac81fb 0x76c0ec8071067e 0x14c01e801f03aa 0x1de43cb875c807b) (w 0x159a029c83f0022 0xa1c1698d4b0bca 0xf41c78a6106da 0xf43e5801f032a)))) (q (q (q (w 0x2e0c58c81c880e3 0xb6411f82490cda 0x29841b68697174e 0x6543e5838f14a6) (w 0x1f2c0388d5d01fb 0x1c600f81db007a 0x15d40d6c28d174d 0xcdc19f8567049b)) (q (w 0x294c00f80710676 0x3612038c03d071e 0x35745c643bf8f6e 0xeb400f81db092b) (w 0x14e45a8449f807a 0x2bca2e8cbf3006e 0xf41d6849f0522 0x127e00f81db00e2))) (q (q (w 0x208c15985b1097d 0x12fe487890b1222 0x18fc50e86091929 0x2fcc29c85311366) (w 0x7c0ec89b703b6 0x127e01e849f073e 0x14e429984271a51 0xe9c2e845d797e6)) (q (w 0xf42eb849f066e 0x7c0ec89b703b6 0xb7c18c81f8893f 0xc661008193031e) (w 0x18fc33086111841 0x2fcc4d9818f0a72 0x76c038803d0632 0x127c0e381d9136e))))) (q (q (q (q (w 0x183c17c4319803e 0x17b40468d50893f 0x1a5425f89bd0c6e 0x2dec31f86110d26) (w 0x30344d985391332 0x1c401e8bf3101a 0x7c0ec89b703b6 0x23618c83a70646)) (q (w 0xcdc0468291093d 0x26dc01e83190676 0x15a046c01f03b2 0x26d4299853118f2) (w 0x88466d868b0c26 0x2ba44ec87a5047e 0x32218cc33f0402 0x184431f40c985aa))) (q (q (w 0x1be40ed82d59366 0xcfc00f80710632 0xa5a24fc03d011a 0xaac24f8315019a) (w 0x834064839f075a 0xcfc54e89d90df2 0x1c4046831903b2 0x2b22064c01f007a)) (q (w 0x34da066c39b1aba 0x183430784cb0c7e 0x7c0ed80cd0192 0xf4046833f00e2) (w 0xe1c4f0897080e3 0xa1c139408d88ba 0xc662938b548193 0x1a4c1d6844d0116)))) (q (q (q (w 0x16ac24a856703ea 0xe3c52980cd0292 0x2bdc046408b83b6 0x1e3c3498375074e) (w 0x2fcc25f85391352 0x76c06681490b56 0x7c01e80710116 0x3dc600871a811b)) (q (w 0xe1e16f800b01e6 0x7c0ed82d50119 0xe1c4fa8320811b 0x13cc27888cf0dbe) (w 0x3340a4808d09ee 0xf4038808b03b6 0x16742cb408b803e 0x2361c78a530aca))) (q (q (w 0x175c19d8b051521 0x334046860f05f2 0xa4400f814903b6 0xf4038808b0c1a) (w 0x22c306808d14fe 0x7c0a481db019a 0x36b2045c03d00e2 0x202046c31d0d72)) (q (w 0x23419d83a71a06 0x65434b40818b56 0xbe60a4859705ab 0x3dc4f686c30e35) (w 0xb7c003800b01e6 0x52419f831d05f2 0xf404581db019a 0x253200fc01f00e2))))))))) (q (q (q (q (q (q (q (q (w 0x11bc493403d8bde 0x1f3c28f82290bde 0x263c4a5865b0fe6 0x308c493407192a2) (w 0x1844045c97d1056 0x20ac038860d129a 0x25444a9863912fa 0x76449b88c703b6)) (q (w 0x1c600f894f003e 0x17942cb81c706dd 0x159c3e584950526 0xc860ed80cd071e) (w 0x159c190833b0499 0x76c0668949071e 0x25342f981f6849b 0xcc431d860f0eaa))) (q (q (w 0x249c2488497065e 0x8a431482830cb6 0x251c45989190c4a 0x1a6c3e7880d1332) (w 0x27430889268643 0x263c306894d13d2 0x241437e8a3f0642 0x20ac4a7897d049a)) (q (w 0x231c426895103b6 0x1c449b801f03b2 0x1da40e54071803e 0x1d12126c09d0c52) (w 0xc86415897d0132 0xf52198c33d03c2 0x1384051809f0952 0x154c2dd81c309be)))) (q (q (q (w 0x2134543865b023a 0x22cc4a88919118e 0x1bf44ea89a90fd6 0x2754198880d0efe) (w 0x18e434d86fd133a 0x254c4a7801f12a2 0x7c0388937111e 0x21340ee886e8663)) (q (w 0x22521c3c11d02ee 0x1ff444a43d58c1a 0x1c400f888e889b 0xe3c54d8b8e8923) (w 0x7744378177120a 0x70408e884d067a 0x12564ed8a471022 0x2a6c5308aa90acd))) (q (q (w 0x5c44828a1d071e 0x21344378bef02ee 0x249c41581e103be 0x291c24a80a70132) (w 0x125600f893713b6 0x159c530828d1a95 0x12541984497871e 0xe5c0f144958922)) (q (w 0x94c0b88a60893f 0x28fc4ea82a50382 0x263c2f686250faa 0xaac6ae894f0ace) (w 0x26424f833d0f96 0xe3c038801f1056 0x183c49340718662 0xcc6426811d0512))))) (q (q (q (q (w 0x1834038849f83c2 0x7c49b84950922 0x20441c381c080e3 0x20aa1c3c9db148e) (w 0x24141c38099093e 0x124400f893700e2 0x22d44a64071892a 0x16bc4e78624870f)) (q (w 0x253c26a85ef12fa 0x7c4a68953067e 0x12564be894e8923 0x124603881db0921) (w 0x267419f8321129d 0x7c4ed8a470d36 0x189414e85dc893f 0x15842f785790b5e))) (q (q (w 0x184454d894f1296 0x20445fe8927120a 0x2134437811d0aa6 0x291c24f81e103be) (w 0x1a6c4ed87cf16da 0x1c44a68491111e 0x124600f8953126e 0x252c4be85af0499)) (q (w 0x253c26a892715f2 0x20ac19f860f0c1a 0xcc4447424d803e 0x124412681db03c2) (w 0x93600f893700e2 0xc8207ec33f01f9 0x1a6c4ed899d148e 0x15fc4ec4321911e)))) (q (q (q (w 0x253419080fd120a 0x253c4be80cd067e 0x3f600f8071049a 0x13dc3a784a509b9) (w 0x16bc4bf86730f82 0x189c1fe82850882 0x1f2406280c30452 0x1db453986d10efe)) (q (w 0x2741e681cb0ee6 0x183c1c3892715f2 0x20ac4be80fd0ba6 0x24dc4a38919067e) (w 0x1c4126894f0cee 0x2d2c1b640fd803e 0x5dc482838f0f96 0x21bc19f8a9d02e2))) (q (q (w 0x223c426811d18a6 0x3f40ed81e103be 0x7c49b8071049a 0x356c159883080e3) (w 0x273c28f40fd84ba 0x7bc404411d8bde 0x368c004800d001e 0x2a7432a83891af2)) (q (w 0x72a004c28f067e 0x43c499800d8916 0x2007c83512da 0x1f344d141ef80e2) (w 0xb640f9424d8a3e 0x253c62a894a850b 0xc168428f92a6 0xb466b5886c8007)))))) (q (q (q (q (q (w 0x25444a9811d1299 0x400f894f1296 0x76c24a411d8556 0x254c623894c8643) (w 0x1fec00f8331929e 0xeb41ba89511352 0x263c4e24491803e 0x253c24fc9530c72)) (q (w 0x12444a88323003e 0x1296000801f023a 0xc7411f82d50f6d 0x5246ae8949063e) (w 0x29c55244bf83b6 0x12fc265c927111e 0x7c0f784a50c1e 0x7c26544bf8556))) (q (q (w 0x8a4563863289bb 0x18e44c782bf0946 0x254c493831d1b5a 0xc84415894f12a2) (w 0x271a28fc1db0292 0xa2454389a902ba 0x1fa44938639131e 0x252c4a88953109a)) (q (w 0x12fc1d6851f129e 0x7c0f784a50c1e 0x253c24f8950897f 0xc8c2a9c01f093f) (w 0x20ba25fc001097e 0x316a2b0c96b0566 0x12440004565878e 0x47625f833d023a)))) (q (q (q (w 0xaac0ec84dd14cd 0x25f42654491867a 0x1fa4533804b129e 0x12441d681e103b2) (w 0x12fc19e811d0c1e 0x276411f86f88097 0x12463af83d2823b 0x8462f8821117a1)) (q (w 0x223a25fc69910dd 0x249c0ae84dd8512 0x1c8c307884d0a3e 0x7c147849f09ee) (w 0x12c25281ef0002 0xa3e6ae811c8097 0x127e000801f12a5 0x12c19185530001))) (q (q (w 0x400f89508097 0x132a025c04b094b 0x22c1d681db0556 0x1fec198861106ea) (w 0x7c306894d1352 0x22e24f80010096 0x27bc19883810d6d 0x15143e487fb0eae)) (q (w 0x2544d4850f0a0e 0x17bc31c8a8904ee 0x2464459884d1786 0x7c4a6886f128e) (w 0xcec19e83370646 0x22c000801f12a6 0x253a045c04b0c1a 0x22e04588e1003e))))) (q (q (q (q (w 0xd72198c33b15d1 0x308a24fc37f02ee 0x249c4a7882b12fa 0x299c00f8953129a) (w 0x12c306861103be 0x862025c4a50116 0x6b42dc831316a6 0x2e340ff8cd70c0a)) (q (w 0x2a6c24b80b30ace 0x2862045c38f14a6 0x17b40f18cb700a6 0x50c11580cd0ace) (w 0xbe42cb813d0296 0xe3c52982ab0756 0x12c0f7808b0522 0x2b2419d8d8880a7))) (q (q (w 0x22c14880530f96 0x14e025838f03de 0xafc0bb825d1825 0x21bc482894d111e) (w 0x8040ef81db1842 0x7c1d5811d051e 0x84208ec0530002 0x143c334859f0c7a)) (q (w 0x2cc42bc865d0a0e 0x21344a68277131e 0x25444a389191166 0x24145e1894f1296) (w 0x1e9c4cc8c0d16f6 0xc8c19e833b101a 0x400f83ad1592 0x2ad208ec11d00a6)))) (q (q (q (w 0x253c4a5894d131e 0x244406820d0f4e 0x400f811d074e 0x76c265411d80a6) (w 0x7c15583ab051e 0xcec5e141ef8002 0x7c0f783ad1592 0x408e860f0522)) (q (w 0x223a0f7c04b00a6 0x20408981491a6a 0x4743078291003e 0xe84029800100e2) (w 0x14e02581ef0736 0x2bc2040cc4d1841 0x1adc3ab83c7082e 0x16ec31e863b0b5a))) (q (q (w 0x157c18885af0b7a 0xc8c2dc848704ea 0x237c43188d711a6 0x236444f88d111c2) (w 0x1f2c13b828d11c6 0x2e3405980710bda 0xe3c0fa808b0ace 0x12c308860d1536)) (q (w 0x2744f4404b80a6 0x22e0ed83211056 0xaa4089820d0529 0x22c44780a70512) (w 0x184449386fd147e 0x7c482825d1292 0x7c03883870002 0x14c2c9804b0002))))))) (q (q (q (q (q (q (w 0x12e24381ca8003 0x2a7a029c47d0ffd 0x1f1a038c8bd123e 0xe541c8408b8312) (w 0x9a41c8411d86de 0x28741e2411d823a 0xb640f841ef87b2 0x30a2108c36f06da)) (q (w 0x14dc29984a30a72 0x8ae2a885308433 0x84403b800b0531 0x10ac14c42118aea) (w 0x3dc61542758016 0xa4663c8240851f 0x8442ba806f13d9 0xa562548d428423))) (q (q (w 0xa6217cc1930261 0x14ca14cc00b0332 0x6f2188c4230332 0x12bc5b241bd942a) (w 0xcf621482988643 0x1af2069c37901a5 0x17bc03843799672 0xe1e0c98c7480e3)) (q (w 0x333a1c8c52908f5 0x2aac473439587c6 0x43224bc8f710ca 0x2dc0e740eb81d6) (w 0x8c4d440b7828e 0xbc01584f2894b 0x23cc08d8850805f 0x147e0a381a88997)))) (q (q (q (w 0x151601182170e2d 0x8c2448a0f11b5 0x25432b87ee8aa7 0x15fe0118487100e) (w 0x22622cec58d0d79 0xf44a745ab8e86 0x8c51881be807b 0x222c24388988ba3)) (q (w 0x226c35188988baf 0x198605385448c17 0x19fe41782171041 0x23e2346c2ab17e1) (w 0x2262355c96b042e 0x19864b588f90cc2 0x1ae66ac8bf712a5 0x1af60118a3119e1))) (q (q (w 0x24ca361c25314c1 0x8c2bb46d19732 0x6fe01181be8aef 0x15ca0e1c0230385) (w 0x8c2b745738046 0x70601181c08adf 0x27820e2c0230389 0x8c2b846d98046)) (q (w 0x15b6011856c8ae3 0x13822b5c0230ad5 0x8c27144e18046 0x137e01184de89c7) (w 0x1192231c02308c5 0x8c23044658046 0x119e011846688c3 0x2a5237ac0231021))))) (q (q (q (q (w 0x8c5f947178046 0x1cd60118a888e47 0x267a3a1c02317f9 0x8c60c47458046) (w 0x1d7e0118c1a8ea7 0x1bf23b4c023135d 0x8c40646fd8046 0x1e560118c0c8edf)) (q (w 0x1a6a3d1c02313b5 0x8c652469b8046 0x1ece0118c7e8f53 0x304a3dac0231925) (w 0x8c62947bb8046 0x1f1e0118c908f8b 0x33423e6c0231901 0x8c4d947cf8046))) (q (q (w 0x1f9601187ee8fa7 0x2f123f3c0231081 0x8c2af47ef8046 0x1aee01186ba8abf) (w 0x292a3cbc0230f2d 0x8c54347f38046 0x1ffe0118cb48ffb 0x282a400c0231405)) (q (w 0x8c405480d8046 0x1f4601187d09017 0x2f7a407c0231475 0x8c5e448118046) (w 0x20fe0118bc0903f 0x323a420c02317b5 0x8c22e48478046 0x170601185c088bb)))) (q (q (q (w 0x1b2a431c02319d5 0x8c20546cb8046 0x22260118a3c8817 0x28123fac0230fe9) (w 0x8c6c148938046 0x19e60118678913f 0x130245ac023146d 0x8c03344c18046)) (q (w 0x7e011801e80cf 0x2f204ac0230129 0x8c37040bd8046 0x1876011861c8dc3) (w 0xa0a45fc023194d 0x8c69a42838046 0x231e0118c0e918b 0x3262000c0230001))) (q (q (w 0x8c67848cf8046 0x8e011821891a7 0x138210cc3470c99 0x34c442464d8f06) (w 0x30c441440d39772 0xe3c1a3870e91b3 0x26c0e148df8f96 0x23fe04c81c291c7)) (q (w 0x1d5a2b2c56508c9 0x22481c5050a16 0xf9c2d64009871e 0x189a1f3c5c71946) (w 0x1e3c3e48571087e 0x29c232443f891a 0x31624c80c48b5b 0x173a491c5391185)))))) (q (q (q (q (q (w 0x5dc0e0449d893a 0x316403186b492c3 0x70a4bfc57108c6 0x262604c812d825a) (w 0x121c375878f0ae5 0x37c3a6498f91a6 0x29d42b8474d896e 0x267e0b881c49327)) (q (w 0x7144d0c9d50df9 0x268e0c88d0e838b 0x133c17a81690219 0xdbc1b68069036e) (w 0x1eea034c1870016 0xacc4c3410d84ba 0x61e13f86b682d3 0xf9a17ac3751245))) (q (q (w 0xa9c53343e78446 0x1dcc4ea81c09247 0x5b60b68692930f 0x269613980770531) (w 0x1f6610b82cb0fb1 0x1c924d4c9c30cd5 0x118a392c00b00ee 0x26941384987930e)) (q (w 0x28e407981ce934b 0x4fc00580070176 0x26ae04c81c081e7 0x14c44d7c1710f89) (w 0x18c455b876e9363 0x271629c85709367 0x271e31484a50f91 0x1e524e5c78309c5)))) (q (q (q (w 0xf1c33d47018e02 0x273e504869a939b 0xeb24e8cd450e1d 0x2db434d49db868e) (w 0x1a7c2528c1093bf 0x184449249e18bde 0x27ae2e08937090e 0x5aa016c02d0459)) (q (w 0x25120b5ca3f0e5e 0x14e42a185ed17fe 0x1e6c3ea85710c4e 0x20a4159849902d6) (w 0x73c436811303b6 0x2a4353819503aa 0x23c46a88ed042e 0x2834166830e82d7))) (q (q (w 0x48c0b987ff0dde 0x24e456f804e845b 0x7dc156840b122e 0xc94194822d1a3a) (w 0x85c48b88af1272 0x21b405389250146 0x13e0f0884b03be 0x8b63e5868d14c1)) (q (w 0x150c45f80850ae1 0x2674503822d128a 0x5c459e872b0e5a 0x34c02785d1061a) (w 0x77c0f0886d1096 0x5ac44688d90146 0x22bc49c80a90d4e 0x23544768217122e))))) (q (q (q (q (w 0x34c37a404f926e 0x7843538085911a 0x5ae027893703b6 0x146411e83fd0081) (w 0x1c643678499018a 0x10635382b3054e 0x12ec02086c70ead 0x15c400a83fd02b6)) (q (w 0x10fc06286d90a32 0x24e449b86a70932 0x1c6450386cf122e 0x20a415982a70e22) (w 0x2faa00ac8d5042e 0x30c11e83fd0976 0x1b6428c86270ae2 0x1a9c24c843f018a))) (q (q (w 0x1f2438c8a070d9e 0x24dc15982a70e22 0x54186830f05c6 0xacc1538715141a) (w 0x85c027816b1052 0x23b448b88af1272 0x17b43cb401591aa 0x1482020c9430ace)) (q (w 0x19b433d84cd0802 0x8fc124804117ea 0xaac6ae870f1a8a 0x1f2c1c788291096) (w 0x24f449d81db03b2 0x560548937002a 0x25140ed8cd91051 0x33544364015802a)))) (q (q (q (w 0x1a7c37a80d303ba 0x5446c8829111a 0x269c36c404f91aa 0x281c16e893701d2) (w 0x44c069871906da 0x4b40b4824702e2 0x1c3c1298d4500ce 0x25143e5838f1aba)) (q (w 0x20a446c82b3009e 0x5444688d51276 0x33a46aa404f8152 0xdb412982f7025a) (w 0x22c44d7838f14c2 0x1f2c15582bb0572 0x315a0adc9370d4e 0xfd428280a3167a))) (q (q (w 0x1bd43e287f302d7 0x56c4a28543118e 0x212c06986a710da 0x13c0f0893703be) (w 0x245c45789390152 0x5600a888d11aa 0x15c2027c0f705b9 0x94c5af415b8932)) (q (w 0x2a41c78015025a 0x20a415981b911b2 0x193c5af422d91aa 0x8f61a683450692) (w 0x29c492860f1349 0x2abc35186f511aa 0xe3c00a8b5f1286 0x91e0dc80d30152)))))))) (q (q (q (q (q (q (w 0x1f143f9816b0e45 0x21b449b86a70dea 0x6b45ff81df0a72 0x8b4123834b068e) (w 0x22bc49c884b01a6 0x6e446a893b122e 0x2a41c7801516be 0xe3c33b8015047a)) (q (w 0x8f400a416b8152 0x8b6054838f0cee 0x1043cb85ed06ad 0xe3c0ed8829126e) (w 0x8b442580151286 0x2a40b5888d008a 0xa1c5af404191aa 0x2ffc29c87f2845b))) (q (q (w 0xa3446f423d8152 0x24dc3538499047a 0x22c40ed8829045a 0x2234020834b068e) (w 0x54054838f02d6 0x20a40f080d28083 0x1cbc1598045061a 0x235447686fd0816)) (q (w 0x251434f80150646 0x2d7c054416b8082 0x784168422d802a 0x8f6020894503ba) (w 0x54191878d0e69 0x91e0208945047a 0x1a7c022829f0109 0x10446a823d128a)))) (q (q (q (w 0x9ac4f5893e808b 0x250c1a58347174e 0x24f40228b5f048e 0x235449d88ed042e) (w 0x2a40208945002a 0x94c116404182d6 0x5600a83a70082 0x2fe2020c4870ae5)) (q (w 0x11c43134045871e 0x302042c49902b6 0x192c39d40a98c6e 0xcb43b440c1840a) (w 0x5600a894082d7 0x8b61b687f106d5 0xa9c15480fd0535 0x8f6218841a81fb))) (q (q (w 0x91e27c84fb0ead 0x23ec3518b4311e9 0x12142408756853f 0xd264d081c085a3) (w 0xff635085430fe5 0xf34200c64d0f45 0x11c61bf87d08863 0x25aa240c6391015)) (q (w 0x1f6c29844858af2 0x356c47045218a5a 0x193e6ae83ac8c9b 0x1a360a1814b0eb9) (w 0x1bf2363c9df0bc1 0x32c23b4c2a7147e 0x1eea3c6c9a304da 0xcb441a47978596))))) (q (q (q (q (w 0x285424f47bb902a 0x127c0bb81bc8fab 0x11c20380ce837b 0x1fe455e4047878a) (w 0xb72067c00b032e 0xdb406482731006 0x121c3a247db86de 0x1fc605384668e8b)) (q (w 0x1fa2405c0990e2d 0xdba414c6b90dea 0xa1c5a580b900da 0xb4c3db8cd70716) (w 0x212e1898a9d0056 0x265c05c806d14c1 0xeb205cc7e11696 0x44c05c8d791052))) (q (q (w 0x212c1898a9d011e 0x2adc5c940b98056 0x212e24385c09053 0x223c49b8da91099) (w 0x1a9c447486d9296 0x2d2c55d48af9132 0xb641c787cb0fb6 0x2a3c4a547db85a6)) (q (w 0x23665bf8c1691ab 0x23864478289124d 0x222c44c8a791139 0x130c33748ed912e) (w 0x231a48bcb350962 0x223444e885d09fe 0x44c35c87c51076 0x14c40b887ed028a)))) (q (q (q (w 0x236416c82d3122e 0xc4c14281390296 0x249627f88148fdb 0x14cc5c185e30d1d) (w 0x17a429b49398a62 0x305c34584b106de 0x2f1a49cc93916de 0x305c34385298a52)) (q (w 0x1a543c286928d0f 0x24e41b283690d0e 0x2a743f686878fb6 0x52c09c831305b2) (w 0x1a1a3c2c285028a 0x1ae44d8468785b2 0x223c34388d9122e 0xb4c16c87851292))) (q (q (w 0x4e40a283130226 0x1aa09cc2850296 0x33bc0a7406b888e 0x89c4a741459956) (w 0xb4c34b87b68297 0xa1609c81910626 0x1414283e70c25 0x2a740a481f50272)) (q (w 0xcf40c882750626 0x298213ac1390292 0x66408e42858332 0x1a62aa8068867b) (w 0x198c300867b0c25 0xe4c2a686930d2a 0x4e21c9c005028a 0x2dd408e43e794b2)))))) (q (q (q (w 0xe4c33983e706d2 0x2a7409c831705b2 0x30ea18bc2750626 0x171c309439389ce) (w 0xc5c16983131626 0xc5c52d87b6862f 0xc4c54e813905a6 0xc5c1368a58862f)) (q (w 0xe4c14c43178272 0x60c33781450886 0x2cd214cca9d000a 0x514651866f023a) (w 0xc4464485310c26 0x2f1a08eca9d000a 0xb4c08e4311884a 0x9d418b83650532))) (w 0x47616c83130272 0xa6631f8af9129d 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644497536),(1,1338782651207984607975840436797446),(4,1121500223614935217),(6,100949475365900790123339790),(7,6774938895399978805198602399047727),(8,657604719695413264),(10,14362787926),(11,1188999232510689289),(15,100613904670767),(17,61056436064227560388222998),(19,4178636947664198290145665860370566),(20,1035927976296177703),(22,126456052375695),(23,118761685377159),(26,126457193234599),(27,139102516641946),(30,128651249950816),(32,12987084350772745011279),(34,139100771729567),(35,4624926719690226215583152151314572),(37,100949475365906288218857486),(39,116010692018355),(41,932356183070220359),(43,7637866378407462453382),(50,1026940026146586778),(51,1771099123350428139534),(52,76472564900894575500173451),(53,111611974221965),(56,579393721486876025016562384936),(61,118208171499662),(62,11585118260682304167978),(64,1035929081647349937),(66,7464798320402929373157861349523473),(67,114852675792881974935781427),(69,1026931779137937547),(70,569517405434975541838115930262),(72,851282596503937190),(74,4722929496602325114972),(75,82209907568657337390530567),(84,1666466559482978354),(85,1035947225669755014),(88,116009148244110),(89,9335169522660099391660),(91,968387730009702535),(92,75262532177551382201688207),(94,4722875446807444709393),(96,1139547610627408053),(98,82211125134830995513655304),(99,1135044010865778838),(100,128654740119690),(101,117661301424274),(102,139100503318672),(103,128656686407827),(105,963870386419859479),(106,711647911263723535),(112,13208413748962376736809),(113,8523422700980447428758),(117,954879131560116373),(121,8486430116045617520784),(125,1026919682631073959),(126,91282533294879697443012622),(127,927828394320977935),(129,1950085030084952078),(130,7564074890814469292171),(134,4722848400468722704410),(135,9150512881256066572303),(142,9187406393047214612631),(148,1135019269840666778),(150,1771099123350428106766),(152,932332544376094859),(155,76169927396920719559073873),(156,9187320822455002652810),(162,616563056342643159948204327046),(165,117657945636953),(168,963870386419859607),(170,12322934001327489499150),(173,12987084350772745043985),(180,11142342353119804121105),(181,4722911482202137485337),(182,1139547611298758872),(192,163425615864559321056148537350),(193,16443482301),(195,123616354679158742884614178),(198,716157561896435770),(212,98416425255046),(213,76473745632148873069166776),(214,1067478468093370536),(217,963870386486960267),(222,37781108803954885181751310),(223,157232243359766),(224,157232243359758),(225,157232243326990),(226,576477796478664718),(228,828762947891486858),(229,12322888959833724805134),(230,85222285762590),(242,80273610948643),(247,76472970774313388866068634),(248,94018043199622),(249,98416089710726),(250,1917155),(251,14905419600110310195234),(252,92918531571846),(253,95117554827398),(254,99515601338502),(261,194620672491619),(264,56826413428417291902607494),(268,136903694917813),(270,10847144907794660253702),(271,76473745614111932826353817),(275,963853890657984601),(276,111225898279992691517685777),(277,139102315061402),(278,1053945679448522924),(280,927838841628008529),(282,13577366650333239574576),(286,1486232412488294410),(288,8486340044052466122886),(289,702640713217220636),(291,123314123386405015691821122),(293,1026935627563204762),(294,36574286196933771584536624),(305,139104060407965),(306,10994736874783114616842),(307,10994736881380184383498),(311,76171514087166076603932822),(312,128655344107691),(313,128654404575370),(314,9187320822455002718359),(317,2434136767347830231678982132613144),(318,11585037196439035723823),(321,576527279736946744),(322,139100771664011),(324,576504186167091222),(325,32340979549720044529565710),(327,116010826260627),(328,8486452635694632452230),(330,2028456387020017684960776139390982),(331,1053959970750283865),(332,13825605713),(333,837748699420827695),(335,931005871429744064899861381174),(356,2028404386284037923462673126735878),(360,123314603015258981840576578),(362,102816686645407),(365,102266796671155),(366,100067639189650),(367,102266662445202),(374,9298280535913015959719),(375,127243722429311588778786836),(378,14020520895449146466411),(380,113810125013131),(383,1121531009672061072),(392,1062978718434410635),(394,7896044216647773003834),(396,8412710711340395880598),(400,120960708993171),(408,127006076756137),(409,247605237042488134778759692312),(414,9335079424828693086347),(417,1139547610493149365),(420,70370824765454),(423,1121523315305160857),(426,203426094538802),(427,139104060121269),(428,916185040805901156987932467227),(444,76171514150223618816803016),(449,1000293334364073782189368819741),(451,129207381516427),(456,8154397743114857177230),(458,972895730904850567),(459,139102583742621),(462,111834936590387714158624818),(465,75264192600716640591208649),(474,12617969311018801094687),(475,14794739153262386675778),(479,9335079424828491792552),(484,7600896314770914394139),(485,9335106446426121650314),(487,1139539913106481325),(489,12027664488512367419398),(490,129203220299806),(491,12027736550504451858438),(496,10551974491763392094230),(498,623997043918447217419348238504),(500,8486475169637500305608),(501,837756402579406875),(509,1585329197751697487),(510,68725986951197),(511,15369625702),(512,576509136654090262),(513,1121514518809747640),(514,139102986346675),(516,7895909108658951888924),(517,576487143736950822),(519,13577366650333306880080),(520,1049431081818857606),(525,1486230763086635018),(526,1486246156249423882),(534,42041582025018313941535863790585856136),(536,4722830402015615115286),(542,1121523862846480534),(543,15200693639617891115056),(546,103366643605651),(548,29922832695026112912244742),(549,15369437304),(550,8486430102296889712670),(552,14020088512500718198876),(556,13577312604388730871887),(558,4722848401019082522671),(559,11142189231282564939793),(560,1504246261309063238),(561,1504246261309063182),(562,1504246261309030414),(563,1504245711217672206),(564,114852675792886373519163437),(566,8486470661088258187398),(567,13892403296),(568,563016480049291293),(576,576529479901216860),(578,126451354263651),(584,15052930516600733884422),(586,9664462897),(587,6369256027706776000641441565368346),(589,837768498281513018),(590,1049465171444301974),(591,11585118260681968443421),(592,6936818046562150334610),(594,3383424),(597,1522263958689046546),(606,138555177099433),(607,1116978479696125980),(608,576493741612130330),(612,2914801762269296582678),(613,1031424380426772503),(618,9298280537012527620240),(622,5829747640826381852694),(623,1540279456911474710),(624,1540279456911376406),(625,1540278906820018198),(628,130304007536784),(640,38690090808156164995727385),(648,1585333595798102089),(649,810742502202261534),(650,1026940026482163865),(652,316946806048744545341571121166),(654,14020088509751603503133),(655,968372336846889098),(656,8117513250619136376978),(657,111225640025575111036100625),(660,1062978719508152475),(674,4722830383870988599310),(677,125359158263965),(679,1040450275608092807),(681,38689205310393031751581713),(684,100949106403997718168330257),(685,3247018808627060531226),(686,307042983687456028022492430370),(687,4464634536726706651192),(688,1035907085977919535),(689,995407130697097386),(690,100953275899579284265820174),(691,1139547061005811892),(693,12987084341976316444752),(694,1585320401323098192),(695,1585337444088905816),(696,1585337444088905808),(697,1585337444088873040),(698,103366643761311),(699,38690090862204860565749816),(701,136355885244595),(702,1884387),(703,316950433453541338961872126031),(710,16711983320),(712,109412398870107956040917039),(714,1139547609687875765),(715,9334894775594703487126),(718,1121530463070650568),(722,1040450275608486038),(724,9298280535913015967911),(725,1053929182612791326),(726,12322785372643577421855),(731,2454431560583041301546289728946210),(732,139100771729578),(735,13282160193960348811304),(736,563012083009585200),(737,891425031574052344718489354278),(740,111063292403859),(742,76473229078266168074403995),(743,128108541313192),(744,2066283055127776673814),(746,1139539913509281979),(747,927828391167139870),(765,76473745605103084304244904),(766,136904768684185),(767,13429788193594314162220),(771,138554371817676),(772,130307833036972),(773,136350046101534),(782,12322861933837510909966),(789,102816753819818),(791,9334894774494990540970),(799,113259362132049),(802,14020088512500382261301),(803,13724936103172250435636),(806,128655343616043),(807,103366442524816),(808,136355885252788),(809,138554908508340),(815,1139544861848199306),(816,569507430025815041703521148970),(820,13355929156955920621615),(824,1121523865061097589),(828,1072082975572320985181528924174),(829,127558852591782),(830,6862904952982655254586),(831,8486322008206566809616),(838,968374535333167216),(843,102816686645402),(844,9150287705671201398812),(845,3473536),(852,14351864145614343323654),(853,1035927977369919527),(854,14499438098204019736582),(855,14647012050793696149510),(856,14315123789751604543522),(857,14942159955973048975366),(858,15089733908562725388294),(859,15089887040847405711394),(860,2064513),(861,36574175471427282584936465),(862,23878351220449002249248790),(863,136904768684215),(864,3547451),(865,139100771532843),(867,576519582752784426),(868,9924645567924050935814),(869,576519583088328746),(870,3481873),(871,3514641),(872,1135043459364593742),(873,14499591230488700059682),(875,3350805),(876,1585329197751664657),(877,3449113),(878,3514649),(879,1040433780786192519),(880,1734183115005848895502),(881,76171514150200526589321396),(883,960671695881713977011655163933),(884,3547421),(885,3383583),(889,968375087236587571),(890,70370824732686),(891,14647165183078376472610),(892,8486340044604436807848),(893,14499591248083033849922),(894,3539072),(895,503638508511075218679651362702857299361826),(896,70376529477682),(899,3350823),(900,102265252167696),(901,4103505916690493054526937070523963172245274690),(903,846779546498138282),(904,3383599),(907,1771099121151404851214),(909,62266284360688803328901254),(912,1134986279055695888),(913,70375254491224),(914,7490220367124035223691),(916,1035927977034801206),(919,3547447),(921,9298276032309361516649),(922,68727597629496),(923,3350841),(924,6715263404610951700495),(925,1139544861848338604),(929,1288061931101593622),(930,36574175471427284128694297),(931,3350845),(932,711649014735487006),(933,3219787),(934,16617236416925606785221221818539524102),(935,14647165200672710262850),(936,76171514150223618481225928),(937,576491542320398358),(938,14942313105852063088706),(939,15052993570294320398402),(940,1035908187906162790),(942,80273610948720),(943,4722911466257004249113),(944,3187019),(945,702641815480746012),(948,576487143736918030),(951,3440768),(952,3514703),(954,3187027),(956,1116972981198831736),(958,3383639),(959,3449175),(961,3514711),(963,307039356319737415769300418588),(965,1053922586415644778),(966,71031291804385585078091915),(970,3408000),(971,576493191587774490),(972,1139513522478481561),(974,1288077325875011610),(977,3506304),(978,1121530463070388391),(979,3449191),(980,100957481266335730660638790),(981,34714767393885933500583382057903757640672481845282),(984,19940691831599649017217128282678812719),(985,827042477460455760500823244872),(986,8296332496021207130562548075782162),(987,1026919683100868776),(988,1396148323836420134),(989,9150269686871960772624),(990,1053944573828915243),(993,4237315833064222388369022851401518292576829506),(994,70370824765462),(995,1504253408134668358),(997,139100771778736),(998,827009236169709322316370542671),(999,55497419007051623021921723318199173186),(1000,68727597662268),(1001,70375254458448),(1002,10588994080701652656157),(1003,1139532212364050576),(1004,287233222569890881542723854378),(1006,1139547610761617589),(1007,231453774987314),(1008,1139547607473193129),(1010,563012083009781840),(1011,576519583088295974),(1012,103916399476766),(1015,70376529608786),(1016,12322780866295170981919),(1017,70375254491216),(1018,255041945181199821217651351566),(1019,70124486651089690659840030),(1020,128657021952147),(1022,544999334170386520),(1023,1288059732078313497),(1024,12987196947361572855838),(1025,1121499123834814637),(1026,16913465473),(1027,508960090381549647),(1028,136901480038566),(1029,1771099121151404851217),(1030,24181431311148993462222862),(1031,576493741612089370),(1032,10551803352778528759833),(1033,1139544861848338609),(1038,1139547609419415733),(1039,66526963761232),(1044,15533280033926355370034),(1055,66526963794000),(1056,28455182449),(1059,563012083009732650),(1061,4612194984015663063088),(1072,13355924648406880313355),(1073,174245343079359018887799839951105105870879),(1078,569517101432480036332486909966),(1088,76473745668182069678473425),(1089,9150404799260976144438),(1092,4722830383871055749134),(1097,576504185093275665),(1103,871584748658467005222938746972),(1104,80273610948654),(1106,819735405792378934),(1108,837749804301860922),(1110,927821796849270862),(1111,10604257310),(1112,963869287847886934),(1114,2066283061724846432270),(1117,1139544861848600780),(1119,12987084357369814777885),(1121,14020088508102268911676),(1122,510087517066062512721049673750),(1123,576529478290440221),(1125,1135006073687965820),(1127,576522881220673615),(1129,1288072927291629590),(1130,128658296299616),(1133,1288072926217846801),(1134,5829855740962542395422),(1135,9335174000420800823466),(1136,7600770197484646817814),(1137,1288072926217814033),(1138,1040449725315375251),(1142,911200039874679658851469107230),(1151,1288055334031769617),(1153,123314123386405014953541657),(1169,166029477330958),(1170,5608458770086332391440),(1200,1288061931101593614),(1203,138555109974133),(1214,79172421287985),(1215,2158003661704575226965985580151995192533516736402504663046),(1216,1666400588180938805),(1217,12322934001327489499206),(1218,134704335896755),(1219,2951834876848101343246),(1220,1771099123350428106769),(1221,2548015),(1222,2941231),(1223,316946805790526174149086535702),(1224,1117019161626460249),(1225,1508776250423607376),(1226,136349643309145),(1228,3449209),(1229,1139536064144801946),(1230,3481903),(1231,1288114707659669518),(1232,2351232),(1234,128657223155883),(1236,75264635318065312367788238),(1237,1288055334031802385),(1238,134702389682322),(1239,85220741341206),(1241,70376529608754),(1242,91819892498566),(1243,136353804386393),(1244,13872496542763753201720),(1245,7896134288640320413774),(1246,1035907085978312785),(1247,711647912471961630),(1248,3481959),(1249,8597218685024632193230),(1250,1585388573460013136),(1251,576522881690370096),(1252,129207180632271),(1253,1932092074401251350),(1254,127558852329543),(1255,2744448),(1256,68915708536078775707115688),(1257,1026937277300465809),(1258,3547423),(1259,11142297321521979711530),(1260,837770698043064486),(1261,136901815607472),(1262,626472923997202643147464048809),(1264,563013732679901244),(1265,13577871061738244931632),(1266,761200153763561526),(1267,6369300612288459074867893543829551),(1268,11142315338119512449038),(1272,118211527385238),(1274,1040450275608158358),(1276,10551974489564368805902),(1277,139104596893867),(1278,1121523864993988761),(1279,139103993176251),(1283,3514721),(1284,3481935),(1286,3449143),(1288,139104597401773),(1289,3416379),(1291,1134987379708313724),(1292,80273610948704),(1293,616564265231091863081573466134),(1294,139102114128026),(1295,968361341395034254),(1296,1044952773643403353),(1298,14094123101),(1299,1396217593001721878),(1301,927841585306673206),(1302,3383607),(1303,819754100107386934),(1305,16980418780),(1311,3547439),(1312,139103523545288),(1313,7600878300365559554063),(1314,3416445),(1315,3514655),(1316,1121530462063755417),(1318,5756032695184325312527),(1319,14315123807345938333762),(1320,120960171851915),(1321,16980418748),(1322,120956615057555),(1323,6862846396840844648499),(1326,102816686686381),(1327,139100771729562),(1328,139100771664026),(1330,102815008735374),(1331,46),(1333,1288077325875011598),(1334,18136064257745605194104854),(1335,1139547610359202005),(1336,1414163272303042586),(1337,3383631),(1339,2951834874649078087697),(1341,2031745),(1342,136351656714294),(1344,3247018808625449869326),(1345,69518621698681120282239015),(1346,13208413754460270542886),(1349,113652604392412726822567977),(1350,1053929181136314398),(1353,87418758496305),(1355,126455112851590),(1356,932332543839166510),(1357,128655411306677),(1358,16711983288),(1359,2535581007851665260734022372622370),(1360,14295900304),(1361,2535600816102142132265419658395682),(1364,130307833036971),(1366,963870386419851409),(1368,846774596816076858),(1369,87421509361679),(1370,1612347497450889254),(1371,3449203),(1372,819742550939803702),(1374,1053957775351300234),(1376,139100503318704),(1383,1121498574079033510),(1385,102816753819802),(1386,14094123083),(1387,1053945129088532618),(1389,1135044010866049236),(1390,2028404384168011861222355525255174),(1391,2170465435547780508135207559380998),(1393,1135043456143368222),(1394,3416435),(1397,61479147827040502342054075154961858594),(1398,11142315338119445266446),(1399,6863017558368784359593),(1402,2941243),(1404,927820695659610193),(1405,990909579994022034),(1406,1666400589724663858),(1407,1414163272303042602),(1413,1396148323836420118),(1416,1139544861445783740),(1417,9298280537012527620276),(1419,120960373448863),(1421,164713282643592123120496281013406914592793),(1422,5829855740959857762334),(1427,87421510336535),(1429,13208332681418425950255),(1433,8412526040113757872262),(1434,138554908500148),(1435,138546586230896),(1437,113643749955257346237980728),(1438,123615100178952994481725446),(1440,13356433585953380851754),(1442,120959836577949),(1445,8412557571359201697937),(1447,139102985822269),(1450,8412710711340798935190),(1451,118211057508499),(1452,136355885293748),(1453,1035931280737755314),(1455,846779546699481258),(1456,13651730146209689124914),(1457,139100838338653),(1458,120960373448851),(1459,115462613713035),(1460,9335169522660099432620),(1461,9335106464570211262636),(1462,3481963),(1464,139104060407989),(1465,136355885252787),(1467,101167351849095),(1469,3416427),(1470,1053944574500069427),(1472,139104597278907),(1473,134704537428114),(1474,139104597409979),(1480,711647909250457630),(1482,968375087236792467),(1485,134704738697353),(1486,129206710821018),(1489,139104597278893),(1490,1053941280395296874),(1491,1026919682631098536),(1492,8486470663288824971398),(1495,8486430115490425069607),(1497,15975362285431414972430),(1498,14094540954),(1499,129206710386827),(1500,963870386016215063),(1501,968389382498336903),(1502,16624574910307145563291670),(1503,8633913996085943459883),(1505,98967590600800),(1507,129758144315562),(1509,1035926881885814886),(1511,102815948423322),(1513,9150620988537844391975),(1516,1139547061006074073),(1518,11437373169657520111647),(1520,139103993176218),(1521,136905573990569),(1522,118211594494102),(1523,819734300642762767),(1524,8154384215269987958920),(1530,136904701575337),(1532,103366643826847),(1533,13356005721448725102666),(1535,139104060407995),(1537,927794302950825999),(1541,126455716831366),(1547,9187577548526832779416),(1550,118761685926023),(1552,1035929081647349928),(1555,13208413754460270772294),(1561,14020628999432590827580),(1563,129207381934285),(1564,1612416766616059942),(1566,11437373169657520209951),(1567,122408351372412926619615298),(1568,102816283861146),(1569,100952795824878851417890895),(1570,1040450275608510671),(1573,136905573990583),(1575,14764630043),(1580,123315045737123898500644930),(1582,203426093613138),(1583,15200693644017212915800),(1584,120959836577951),(1585,12617973809),(1586,10847144907794660253719),(1587,123617129618052973334986786),(1592,1914089222441812010),(1593,14765604891),(1597,1139547061006074068),(1598,14462706768234112671750),(1601,1121523865061089449),(1602,1630361895557636173),(1603,117570471193471488694116358),(1605,103916332474506),(1611,7708226811946787237148528652976173),(1614,995407130697097394),(1615,13652112894997371207764),(1616,108202698242201285848326219),(1621,1121521666105204940),(1622,1040450275608019079),(1623,103916064104594),(1625,842273197286178962),(1628,120960642089162),(1629,20771215915288153484462606280588328994),(1630,1053959974777675963),(1631,8633923006042299834539),(1632,129205167038618),(1635,14765211723),(1638,15906521293),(1639,972895730300870791),(1645,136901815623856),(1646,117570471175457090184601610),(1647,11437526291494759424041),(1648,6288294709540321106910483858055195),(1649,11437508292489815449622),(1655,1121521666105114777),(1658,1522263958689046551),(1659,112443752373287389384835154),(1662,120960642048205),(1664,120960373383315),(1667,16617053857906804222867422093791944710),(1668,67133518578305132504567109716080394274),(1669,114852675792881974466011165),(1672,1116992771535577142),(1673,123615100291544634567647238),(1674,115462278439071),(1675,102816485294234),(1676,819754099772031030),(1677,87421443268750),(1678,122406174417886809864421391),(1679,14765605011),(1680,14564368538),(1682,103366643761299),(1683,747770793801031125508347273230),(1685,113810057510942),(1686,828762946549137542),(1688,100067572031634),(1689,123314123386407213708361757),(1692,8597020509046694117545),(1694,1135035762783133774),(1696,98967590600816),(1698,1026919682966642856),(1700,13208350699117684908079),(1703,136904768675993),(1706,139104597393589),(1709,1053944574902657067),(1710,12148154512),(1711,7600896314764337471503),(1713,927820693310414895),(1715,10552226713686711427089),(1724,1135044007577395369),(1725,1035889492785487943),(1726,9150512885652569923662),(1727,9150422813660022513722),(1733,6862837345655286128655),(1734,9298275989428407902297),(1737,9298086840441269624910),(1738,1134992875521319005),(1739,9298122867041077305433),(1741,41875732751773341247831950807077806230),(1743,8486186877131357364311),(1745,6789212565475876470904),(1754,797230053381603480),(1758,1117012018358452376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2514688 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe3402b81050251 0x474002836306ca 0xb6409c82750172 0x18441f240578626) (w 0x2c4c02b83ad0492 0x15e1698313023a 0x78a05cca9d0679 0x1afc10f814500d2)) (q (w 0x1405c81ff0492 0x2d2c1c787cb153a 0x4e416c80570f96 0x15e1898a9d04ea) (w 0x1edc1a08d9b063d 0x1c8a034c05705a6 0x26844b040b989fe 0x47622e894c820b))) (q (q (w 0x4e6415897d1015 0x47600f811d1209 0x13820a2c48b08c9 0x101210fc4ff0242) (w 0x9d61c785b90ac6 0x241443781770f89 0xc4e0ef81db111e 0x253418bc25d0815)) (q (w 0x299c482894f12fa 0xd060768a54867b 0x7c30783130679 0xcf6106811314ce) (w 0x253c4be8717111d 0x44c00f831286cb 0xe4e3ea87428627 0x336c1f3cd5d13b1)))) (q (q (q (w 0xcf41898001067e 0x419f809114ce 0x83418b4313867a 0xc7c4be846f062f) (w 0x2414000833f0626 0x76c533801f129e 0x8fc15c8da2867b 0xdd4307811c884b)) (q (w 0xc7c32a8425075a 0xcfc189831d057e 0x1e9208eca670002 0xc7c08e82f70c22) (w 0x419f8313063a 0x25f404c8768823b 0xcf4447811d1056 0xc4c18f820d129e))) (q (q (w 0x299c00f8001067e 0x476533801f124e 0xc0426780e50215 0x396325839b103a) (w 0xc4e15d82b91665 0xd040a784e70a41 0x9143d28c830306 0xeb41cf8b330446)) (q (w 0x7840ed80e50626 0xc7401886b903be 0x47419f8a9d1012 0x173c30680c081cb) (w 0xbcc1a1881d081a 0x29ec07286b9067e 0xae466d414f823a 0x53c3db4313873e))))) (q (q (q (q (w 0x1ae4189833f153a 0x53e08e8a7b01ca 0x18444f280a90f49 0x2adc3a18113063e) (w 0x25c43a0873d148e 0xfac44c860f06ba 0xc0c498890f10f2 0x3940ed81df057e)) (q (w 0x53c15d83ad06ea 0x2a608e8a7b067e 0x1e9431b88d50c61 0x1d0c089831f0c22) (w 0x1d0439e8a47156e 0x223c307817706ba 0x1a9c493890510de 0xaec1d683750152))) (q (q (w 0xafc0ef81db029e 0x47453d833f01ca 0x1a2c68082de8153 0x88c1d687a5130a) (w 0x80418f831d047e 0x71c57d40e58676 0x59c0f1813f0292 0x320c1d0868b0c92)) (q (w 0x88c12283ad0f4a 0x39419d80a9047e 0x39619d820113b2 0x29ec07286b90239) (w 0x29ec08e40e5823a 0x1ae406686f8829f 0x2a408e89310c22 0xb7e0a7833f01ca)))) (q (q (q (w 0xcfc06686110df1 0x53c07280a9124e 0x2a608e82df0d4e 0x1ae2072c64b1aa9) (w 0x2054c11d0152 0x77c327411d900a 0x2020a7c3370732 0xb4c19b8a9b0c1a)) (q (w 0x23544d942d39582 0x20440982bf0c6e 0x336c49386110c1e 0xe3c000801f067e) (w 0xe4216fca670152 0x1a5c5bb8bff0356 0x8fc01a8a970526 0x20402b831f0b2e))) (q (q (w 0x294c49380358c22 0x2a41c78cdb067e 0x1a9c01a89308103 0x29ec19f8cdb0102) (w 0x2a41c78a5305be 0x2d6c6bc83e4806b 0xc6a040c33f19b6 0x2041c580690b52)) (q (w 0xcfc54e86111536 0x7c493860f023a 0x2a401a86b914ce 0x202402b831e806b) (w 0x31a040c33f00d3 0x2a619f82ed0b4e 0x18ba063c54d19f9 0x2aa4304811d840a)))))) (q (q (q (q (q (w 0xb7e69882728357 0xc0e1dd86491621 0xcde1dd84ad1335 0x73a18cc54d0631) (w 0x163c0d6433b888a 0xcf635088be835b 0x56a1a0c00708d9 0xf0c181415b8d4e)) (q (w 0x10635380408607 0xcda1ccc6a7087d 0x10842e643378786 0x1096352857687cb) (w 0x181a03ac0750e49 0x1a7c04a41ab8356 0x10fe35088c6812b 0x263a0c8c1910421))) (q (q (w 0xecc3a642118d4e 0x11e10180468887 0x1e3214ac3b30529 0x16343a843b38016) (w 0xde62c68378888f 0x9ba236c6a50afd 0x1a844bf426f8a2e 0x120634e848088df)) (q (w 0x233a19cc3390bf5 0x16c428044cf8d4e 0x11a22b1c2170aab 0x29ec000446986fa) (w 0x1bdc38f82b68003 0x15fe12986e08aef 0xefe1c78a53077d 0xa9c37c820d00d1)))) (q (q (q (w 0xe7c1d68a670556 0x7fc1028001067e 0x1a7c35389528b2f 0x1dc457c81ca8b4f) (w 0x169c18985970e32 0x1a9c000803508a6 0x8fc15e45cd8b26 0x419f80690f96)) (q (w 0x419f8aee8b9f 0x2b3c00045fb8402 0x18be19c8bc28c0f 0x834533897d054d) (w 0x1dcc51f85cf0c0e 0xd42298af90396 0x1a9c2c9862f0402 0x34e4510464f8002))) (q (q (w 0x76c0f087cb10da 0x18bc100864f0576 0x1a9c000833f006a 0x17342d3859309ae) (w 0x193e10689228b9b 0x173c198466393b2 0x1a1e3538bc31296 0x112c6d180fb0635)) (q (w 0x3ee000833f0caa 0xaec4a587cb0661 0x419f80fb0d0e 0x171458846878d4e) (w 0xd0c1cd83390d27 0x112c34382010c96 0x169c000833f0caa 0x63444745a78b9a))))) (q (q (q (q (w 0xa9c38c8a470382 0x2984106822502e2 0x419f835300d2 0xa3c258418d8d4e) (w 0x78c4da83030a6e 0x24142318d67082a 0xd42298af91056 0x8943538001067e)) (q (w 0xa9c38c8a470ee2 0x252c0c689d9041a 0xeb453382ab050e 0x1a9c0ce8313073e) (w 0x169c10285cd09ae 0x1a9c4a98001067e 0x2fc0f1418d8d3e 0xaec1698bc2851f))) (q (q (w 0x1ae441587cb0626 0x1a9c000833f051e 0x8fc4fa849c851f 0x1f2c09e89fd0a36) (w 0xcfc03486b9126e 0xb542e7413d8002 0x4f414781db0d72 0x4f63538001067e)) (q (w 0x81404686df004d 0x52418e803508a6 0xaf4013c001067e 0x52418f81db047e) (w 0x902046c001067e 0x368c198822101e6 0x23466d8ac1073e 0x76c0a4831d063e)))) (q (q (q (w 0xcfc32a803508a6 0xf44224408d8002 0xb3c02885a10b3e 0x34b430f8279058a) (w 0x252c018820d0c9e 0xcc45ca831d0636 0xd7c5e182bf045e 0x2b041ba839f06ba)) (q (w 0x419f803519b6 0xc635389050d72 0x3ce00085fb0c5d 0x18344a689e911ad) (w 0xaac48280f3051f 0x3cc147859681e7 0x1e9c4ce80310556 0x1bb437786f11426))) (q (q (w 0x234447896102ee 0x1a9c35c8905126e 0xc60ce818d027a 0x419f82050cc5) (w 0xaac491408d8556 0xd405388d681e7 0x20ac04e88d6827b 0xd409e888f03b6)) (q (w 0x299a018c0310d4e 0x299a09ec035013a 0x20cc0ed8899014e 0xc4209ec035027a) (w 0x52434688990afe 0xcfc32a844b1956 0x20ca0c6c1130002 0x1e040ed8a090ab2))))))) (q (q (q (q (q (q (w 0xf3454084e11132 0xd4089818d1282 0xa44680418d89ee 0x184c0c6831d0482) (w 0x914344868b1906 0x181c10687a50442 0xcfc01a845310ae 0x25ac533894f027a)) (q (w 0x3ec2fd8cdb0662 0x1bcc1ae418d8002 0x1bb41e68a131282 0x20cc31f896114ee) (w 0x7640f0889907d6 0x25ac66d8375031a 0x114c07d83310bf6 0x674000833f006a))) (q (q (w 0xc44a7890f027a 0xc0c29c8cb8831b 0x76401382270ada 0x25842318899082a) (w 0x1c645238771140e 0xc4c1d6808d0c7e 0xd4229818d073e 0x243c09e8001067e)) (q (w 0x2c42013c031129e 0xd0c40e839b081a 0x195422580270c96 0x253a013c001067e) (w 0x7640a5408d8062 0xf1c44c856d09ea 0x15c0e085390a4e 0x29740b88bff08ca)))) (q (q (q (w 0xefc34b82930462 0x1dc4503808d05a6 0x8fc1538719148e 0x1f2c1068a670556) (w 0x114c09e802700d2 0xc4000833f006a 0x44c054831c804f 0x9e01386b88063)) (q (w 0x10dc02c86c90105 0x1b3c3b880c308c6 0x1c6402bc119022a 0x9dc0798a6706ca) (w 0x26c155823f01f6 0x2be4426888f075a 0x7740ea83a11056 0x22cc43781df019a))) (q (q (w 0x114c35386b91232 0x9c000833f006a 0x15c2644059841a 0x9dc0798a670e32) (w 0xeb4155823f01f6 0x122404d80cd0742 0x2264419894f0d72 0x7740ea81df10ae)) (q (w 0x16443c89211182 0x419f8035041a 0x2045674057804e 0x133c43c40598002) (w 0x20740a784f710de 0x9c19f803500b2 0x9e00080570d72 0x135202bc3a519b5))))) (q (q (q (q (w 0xe2407d40838b5e 0x236000880319b6 0xcfc2fd83390df1 0x25f422f40a98002) (w 0x29c4b040cd9056 0x291c06681db111e 0x241434d87a3133a 0x7c106894f10de)) (q (w 0xe840138a6700b2 0xcfc3e58ac119b6 0x1a4a079c0350002 0x112c32583430736) (w 0x2a4000833f0caa 0xc5c4a6411581e6 0x241408a860d00b2 0x9c0548a67003e))) (q (q (w 0xa1202cc0f30556 0x195422582d31a8a 0x3cc19f8069047e 0x2282054c0590002) (w 0x8940548a19003e 0xb4c6a28d25004e 0x1a411f86550896 0xe3c0798001067e)) (q (w 0x14a430940a980b2 0x29841498bff0152 0x8fc1698d4501f6 0x114c079805900d2) (w 0xcfc32a844b006a 0xbb461040598002 0x2a602c8001067e 0x2a4079c2010b51)))) (q (q (q (w 0x2a602c8001067e 0xc7c0e4811309b9 0x419f80350152 0x2a60138a67003e) (w 0x6f4437814f13b1 0x2414089888f014e 0x20418f81c9057e 0x419f80351012)) (q (w 0x9c533801f12a6 0x127c44740fb80b2 0x3340ef886f03b6 0x21043ca899d1426) (w 0xd415f82d9120a 0x299c00f8953129e 0x4561068059004e 0xc74089813f11c1))) (q (q (w 0x3ec1128a19022a 0x114c533801f0152 0x9c000833f006a 0x2ea44c287a48153) (w 0x114c0a4831d063e 0x14000833f006a 0xff420440fb8152 0x76408ac7d31b2e)) (q (w 0x114c02c80270c7e 0x14ba08cc0fb006a 0x13dc2518c4b1866 0x73c089843109c6) (w 0x72c230808f082a 0x1dbc50487fb0efe 0xdfc1e6869b094a 0x252c57c886f126e)))))) (q (q (q (q (q (w 0x4644a78953120a 0x114c02c80270002 0x3ec0548193006a 0x273c00640fb83aa) (w 0x44c24e843c801b 0xcfc37182010dea 0x24dc02c80270002 0x252c447809b001a)) (q (w 0xd4013894f1056 0x7c53340fb81f6 0x16a207dc02701f6 0x1a43d2805905fe) (w 0x3ee000833f01f6 0x1402c80f3152d 0x419f80690152 0x223c1c9886e80d3))) (q (q (w 0x76c15f811303be 0x419f8809063e 0x77c02b40f3920a 0x2a5c605820103fe) (w 0x299c00f895301e6 0x9c00080fb00d2 0x15e054800500b2 0x1a6000808101e5)) (q (w 0x4040833f07cd 0x299c00f895300d2 0x336a034c02700b2 0x20419f80690122) (w 0x20c28c40698002 0x25f44158af9013a 0x834000833f08a6 0x299c00f894f006a)))) (q (q (q (w 0x206013805900d2 0x1642041c60d00ad 0x2dec522827d010e 0x223a043c37f1426) (w 0xa8c1548a93014e 0x253412e80870e26 0x77c4378083007a 0xd410689050102)) (q (w 0x299c00f8953129e 0xf602c802700d2 0xcfc01a80310991 0xaac02c8a67041a) (w 0x15c0348223011a 0x642018c03d0002 0x88c0468009000a 0x2a4000805700d2))) (q (q (w 0xc44474001807a 0x9c533801f0002 0x22740ed88368003 0x1c8a004c0a7013a) (w 0x1d4a00fc7d3026e 0x21344a8832d0236 0x1f12013c8ef111e 0xc6477884d0236)) (q (w 0xd644a8b3b1135 0x226440c832d0d75 0x2254442889b1076 0x55457c403d911e) (w 0x46c35e405788c6 0x1a6601888e80b3 0x20644c80a71261 0x3e2041c32d0e89))))) (q (q (q (q (w 0xba41c140878266 0x143c1978b1a811b 0x10a404540918a0e 0x11ec1e385a08117) (w 0x275c10b808f0c42 0x137a054c47d0a8a 0x24c2079c783136e 0x180465540fb9af6)) (q (w 0x130c0398cb9178e 0x466215852d0a66 0x180434a8c8b178d 0x4662a681190842) (w 0x5209bccef0bf9 0x146c278413d8002 0x526243890e827f 0x118421983b10f9d))) (q (q (w 0x63631c89e0829f 0x64604e82b30fe9 0x19ea0dec5ef081d 0x443241c9841a) (w 0x137a0e5c839065a 0x8863be8a2d19c6 0x219402a8cdd0d89 0x30c15380170382)) (q (w 0x19e45238001018a 0x1e8c37e86cd133a 0x21043e980990dea 0x21f4434885f0566) (w 0x2fc43c824310ba 0x15604c8104802f 0x2264062c49907f9 0x5e00b8055113a)))) (q (q (q (w 0x5c4378055111d 0x68c06140178d72 0x12643678a0702b6 0x24342bc890a80ab) (w 0x68e39488f6820b 0x275a111c4fd0fa5 0x1c34133422584ba 0x8fe4de87f28463)) (q (w 0x1f4a120c24f0821 0x2b8c01a42458912 0x20cc04c8898806b 0x14ec2818806849f) (w 0x2a8c64b8c6684cf 0x121c403826718b2 0x16ec3fd87c9064e 0x9f625287eb0cb6))) (q (q (w 0x1e3c2b586170901 0x7841214285894a 0x189c1748186851f 0xb8c68441878d02) (w 0x61c2f785f91546 0x16ec62c8c3f051e 0x21c43fe865b0476 0x14ec31c886910be)) (q (w 0x1fec3f587c90396 0x1a8c3b78ab7094a 0x463388648397 0x2a2c0c385f90477) (w 0x72c284856918b2 0x12943e487eb0ff6 0x1a8c434885f10e2 0xdf411d41878c72)))))))) (q (q (q (q (q (q (q (w 0x72e42f887110ce 0xc2a11dc73510f5 0xb944328afd19ea 0x170413f86b70002) (w 0x2adc64f820b13c2 0x16f437e876f0e5e 0x12943f5865d1676 0x30fc527879f0eea)) (q (w 0x13f4284856918b2 0x14ec29f81870476 0x1a8c434885f10e2 0x61e437887b0c72) (w 0x16f455182e51a11 0x18e4351865d1676 0xd4c1c2423b8bf2 0x1d1c11d82e90396))) (q (q (w 0x17e42fb87570eaa 0x1dbc3e88481156e 0x1a8c434885f10e2 0x12943f58639012a) (w 0x21ec35185030a12 0x317a0e5c18710de 0x61c0e584a5050a 0x21ec31c86a310de)) (q (w 0x22743f28898830f 0x51c0a087788397 0xa166cf894a8477 0x19d2147c9cd08c9) (w 0xec04b42418482 0x213428089508077 0x1a74463409791de 0xa4e0c58c408523)))) (q (q (q (w 0x234a0e4c3c70391 0x331c0aa42cf8236 0x264c23142d38a72 0x14dc29884150a72) (w 0x1e3c4e2852c85ab 0x7044c386eb082a 0xff2171c2d502e2 0xbd41b742e5890e)) (q (w 0x177420a82530a66 0x18d2176c5ef17f6 0x1aa43a782c7094e 0x17fc2ae87bf0f82) (w 0x7414082390c32 0xaa420583f300be 0x270437e8a3f156a 0x10d43ca8ae50d36))) (q (q (w 0x238a140c5790d8e 0x218a163c09b0aca 0xbfe16582f584ba 0x1c02181c6a710ad) (w 0xc461658797189e 0x2163e4878f0109 0x2640b886c30549 0x26c47543139356)) (q (w 0x207c447409b9042 0x1a9c47743179136 0x68c318431b91f2 0xc763b78753156e) (w 0x235418184ff02c1 0x1c9c36e8ae50c62 0xc7418d830b0e5a 0x11ac23984130072))))) (q (q (q (q (w 0x294c30885371482 0xafc65e8015071e 0x33c00080d314be 0x2ffc268863704d6) (w 0xd344fd86670cca 0xc8c102828d0ace 0x47414383ad0942 0x213201cc001071e)) (q (w 0x10b40e741618606 0x111401c81db0092 0x9a40ff84a1000e 0xd34333866514a6) (w 0xa1c1d682050ace 0x2ffc2688cbd071e 0x47413589fb051a 0x1260ca80398002))) (q (q (w 0x24c42ad81c900b1 0xc0c35384ff1132 0x19ec1ef81f080b3 0x1b8410681971482) (w 0x299c1298069111e 0x402c831a8393 0x1f142eb87f280b3 0x34c53381c900b2)) (q (w 0x9a400a86130092 0x2ffc29c8a5304d6 0x159c1a689fb0cca 0xeb41918205051a) (w 0xe40b8838f050e 0x223a024c001023a 0x1663e2883b0172 0xf1c106867b0d55)))) (q (q (q (w 0x13fc44c855b0ba2 0x2e600083030d4e 0x223c2e886110051 0x34c02c831b0172) (w 0x299c0ca8001002a 0x14e401c81710092 0xd344fd866517fe 0xc8c102828d0ace)) (q (w 0x408e8287075a 0x1d7c4264039871e 0x2542024c72311de 0x1f5a024c0490e46) (w 0xe41df87e10576 0x179c2e440598c96 0x2e14000870f05ba 0xe3c01c80590e76))) (q (q (w 0x2e41788c168173 0x39c08540b980b2 0xd1c18040e789a6 0xefc6da87e08217) (w 0xdb40d880e70216 0xe41c780590172 0x13c2f38d1480b3 0x1cec5c280010e1e)) (q (w 0x76c27440b9871e 0x2e410082f10f96 0x1c6a022cb85008a 0x2c13980b9973a) (w 0x26b40278369000e 0x192c38781db17f2 0xe3c0008059008a 0x179c65c40458072)))))) (q (q (q (q (q (w 0x2e043248bff045a 0x16541c780010e1e 0x249a02cc039008a 0x23bc415894f0322) (w 0x39e14c88d71296 0x2c13985e70a69 0x1644d6804f06d2 0x2e045ff85950e1e)) (q (w 0xe41c78001008a 0x2d7c6ae87ca808b 0x1661c780010e1e 0x226c30585631129) (w 0x42e41d88851132 0xd5c31585e50e75 0x64601c838f05f6 0x15520d8c9af06d9))) (q (q (w 0x24b44998849175e 0x9a0e4c93111d6 0x101429c82018e46 0x29ec1c781b1057e) (w 0x34c53380010216 0x6443e58d5d03b6 0x1144db8001002a 0xc06129870e8323)) (q (w 0x34c0c8838f025a 0x540228a670216 0x16c404b43038002 0x2544014894b129e) (w 0x183c0e4409794f6 0x299c0858303014e 0x400a804514f6 0x12600080488393)))) (q (q (q (w 0x15ec024853916d5 0xe3c0e480498e76 0x11401c8a7b136e 0x72615f8001002a) (w 0x11453d89b70091 0xe3c15f8001002a 0x178c29640498072 0x1145c08bff0af6)) (q (w 0xa7c47c40498092 0x1e4c3978999187a 0x12429c856f0f36 0x72415583ad0646) (w 0x25c53d89b7071e 0x540228a670216 0x42c0d882bf0002 0x299c53d838f01a6))) (q (q (w 0x1260008015008a 0xe41c7860f0165 0x23e2085c0450322 0x1f4a0c8c8570242) (w 0x1240ed810b0532 0x400a8a67012e 0x1260228a7b136e 0x1cea085c6d911f1)) (q (w 0x6c611680b305ee 0x447586110091 0x6542e480ca8393 0x29cc30e8415053f) (w 0x29f424485730f1e 0x54441838f11de 0x4466809d008a 0x1a942b943038392))))) (q (q (q (q (w 0x23e218ec45511de 0x1e3c18e84630916 0x2a0437886eb1412 0xc0c069888511c6) (w 0x11447d80151106 0x4466809d1086 0xc0e00088210392 0x34c442821111f1)) (q (w 0x72418181db11de 0x400a8883119a 0x18345b441c9808a 0x8461c782bb075a) (w 0x32a13ac5e704e9 0xe41df8a5f05ae 0xc0e0228a7b135e 0x2ffc34882f71939))) (q (q (w 0x6c4181838f04ea 0x34c10883bf071e 0xe400080450092 0x8843c7404983b6) (w 0x183c2eb855f0ae6 0x20ec44d888f065a 0xe3c53d81b10092 0x7240ed89b701a6)) (q (w 0xe40008015008a 0x179c5b986908093 0x6545fc829f006e 0x6c402c839703c6) (w 0x1240228039071e 0x3574000870e806f 0x1e643e5838f03c2 0x15b2022c039006e)))) (q (q (q (w 0x14e4033879b0fee 0xa6407f80e70206 0x18342f2860f17fe 0x11412980730192) (w 0x299c00a82bd0492 0x7843e582ab0002 0xdc01c879903b2 0x1c44042404582e2)) (q (w 0x2ef2024c6a702d2 0x4b407f86110cfe 0x23ba02cc8210256 0x262409588f90092) (w 0x3fa024c00100b2 0x1c4415289d71a56 0x226444786a7010a 0x402488851032))) (q (q (w 0x298412982ab14ce 0x7640228a5f057e 0xdc3cc87cb03c2 0xde00080150072) (w 0x1f1437a81771b15 0x1ef201cc6f5149a 0x1165338d5b0d4e 0x262441586a71065)) (q (w 0x25c2024ca67008a 0x30438740598d4e 0x1644a64067871e 0x1ae40338a7a80b3) (w 0x15e42e140678002 0x114129806680e7 0x275c4c68d48808b 0x6c600580c880cf))))))) (q (q (q (q (q (q (w 0x204c060870f135a 0x30416d41c98002 0x1ae40008a7b0392 0x84617b82da8393) (w 0x11144fd866709e1 0x13c01b88df077e 0x29ec1a582db05ba 0x7241d682f10002)) (q (w 0xe3c16d41c98d72 0x88617980010d72 0x72213acab3061d 0x46c38b41c98442) (w 0x2bd41ad422182c2 0x8b214fc2cb156a 0xd2c53d42bd871e 0x5c452f4303875a))) (q (q (w 0x25c40b48830863b 0x9dc1608576863f 0x7ac4ae8d41121e 0x184420c892683d7) (w 0x241401485df0592 0x186c15689471232 0x1bb45bd81eb0d4e 0x4b410782150386)) (q (w 0x22bc08d88b50dc2 0x16402281e3017e 0x2fe0b080010636 0xb241b081a106b5) (w 0x15c061c4190186 0xa430889270532 0xc6c02c820f042a 0x20ac48c89470002)))) (q (q (q (w 0x1dc436787131426 0x1a9c4be82a50e32 0x1c5450687b9008a 0x21bc4be8277054a) (w 0x1143538bc3120a 0x2fc0ed80010636 0xc0c53d80c1069a 0xc6a02bc3ad0646)) (q (w 0x20320d0c0010f72 0x184414c89310186 0x68410782150d56 0x1c645098a0d0d9e) (w 0x11415287130e2a 0x418d80590646 0x21e4490895d075a 0xc0c6a082771066))) (q (q (w 0x293a061ca7b0182 0x58c177803f0c86 0x7dc48183770202 0x105c35986a90d6a) (w 0x112201fc6db0832 0xd6c2f0817b06ee 0x1dac3608b7b06c2 0x45c01f861d0ee6)) (q (w 0x584000831b0616 0x253c490895d1182 0x4061bb8adc807f 0x1cf4231835b0832) (w 0xc2c01f81170eda 0x23040b080010636 0x40201fc92112ba 0xd841ad841902f2))))) (q (q (q (q (w 0x1c9c5048a1308c6 0x358c165803f0e56 0x85435586110532 0xc6c02c8323008a) (w 0x23041d6834d0002 0x350413b892112ba 0xabc53d80c10606 0x68201fc1db1066)) (q (w 0x30c01f80fd1316 0x76c02b8879121e 0x3041818323017e 0xfe1d68a7b069a) (w 0x22d402482cb0535 0x7540ef88af0236 0x418d8323007e 0xeb453d834d02c2))) (q (q (w 0x71c222814c807f 0x199c29384f1183a 0x8b414689fb0d2a 0xfc01b85b914be) (w 0x41d68a7b069a 0x32fc2dc403f8392 0x243c35389048093 0x542018a4080af)) (q (w 0x418d8a7b0242 0x21e4353886e817f 0x5ec1bd84488183 0x4b445781d50182) (w 0xc2c107821505d2 0xc6c38a8a0d061e 0x284c1ad83610002 0x30e02282a50e26)))) (q (q (q (w 0xeac0b080bf0a61 0x30205fc17103b2 0x2fc45781770456 0x5c425180df0186) (w 0xb2c1b086310c66 0x294c000831b00ae 0x2b9450988130c6e 0x11415582a50e26)) (q (w 0x1ae40e4803f0092 0x7644b088ae807f 0x30457f8741148e 0x114000831b00ae) (w 0x1ae41d0838f06ea 0x1a9c5e140bf807e 0xa3c6b140c39a82 0x158430885c70532))) (q (q (w 0xa9440888af03b6 0x85c4ce8a09148e 0xa2c39f8741041a 0x58406182cb06b6) (w 0x16418d80570182 0xe3c1ba80450002 0x1ae41cd839f0742 0xfe53d80bf007e)) (q (w 0x26441586a7049d 0xaec06140bf915e 0x5dc55840df8572 0x30408d85d102e2) (w 0x7840ef832302c2 0x406000831b075a 0xb2c0b0811b14d9 0x3040f08177025b)))))) (q (q (q (q (q (w 0xdd41c783a100ae 0x1a430880290202 0x22bc000831b0392 0x39401f80bf01be) (w 0x4b2080ca7b0d72 0xe8402b83eb03c2 0x418d8375071e 0x1742096c8af0d72)) (q (w 0x1ec408d890f063a 0xeb40f0832302c2 0x1844355896b025a 0x1a9c4ae89211262) (w 0x29c05f80df0202 0x195401f81c9115e 0x394000831b00b2 0x243a080ca7b0d72))) (q (q (w 0x18444b587b117f2 0x2484419809d1262 0x1772096c65512ba 0x23540338b7b0c2a) (w 0x18444a589d70e26 0x25f4415809d124e 0x16401f80450d4e 0x4040ed80010636)) (q (w 0xeb4191812c82c7 0xc6c02c803f0392 0x58c08081db0002 0x20a439e412d94f6) (w 0xb2c14f835b0b5e 0xdd41c783a700ae 0x1aac18d8045025a 0x25ac02c85790002)))) (q (q (q (w 0x20cc04e89310c22 0x29ec35c810103b6 0x122096c163007e 0x18dc3ec890f071e) (w 0x17b41e3847b1102 0x17842ee85a3082a 0x1c542d78b7b0f4e 0xaac15180670e26)) (q (w 0x1aac4b58579025a 0x20cc04e89310c22 0x4040ed816312be 0x29ec02c831b0d72) (w 0x114000803f011e 0x1a9c4b5403f8392 0x77c05f40459296 0xb141ae40598182))) (q (q (w 0xd1c061406786ee 0x40607f8220817f 0x30a05fc34b017d 0x4b640e86730492) (w 0x180c30080bf1956 0x58e35c803f0b1e 0x4b605f812d0d71 0x686000826b11bd)) (q (w 0x5040e38bb703f5 0x22bc2518c1d09e2 0x291c57288110c66 0xb2c3dc872d0e4e) (w 0x154406081a100ae 0x180c31b86670d2a 0xd3405f81611422 0x85c35c83ad0646))))) (q (q (q (q (w 0xc6c01f860d008a 0xf945f040c18002 0x2a7465589dc8343 0x71c2be81a0838f) (w 0xe7c1cd80bf0186 0x2fe01f860d0d72 0x4dc03d8101115d 0x30744e180bb03f6)) (q (w 0xa1c5e385250856 0x153406f8517025a 0x1a4434a864b1482 0x294c06082ab02c6) (w 0x183c0228217017e 0x1ae4000831b0c1a 0x1d0c02c407b807e 0x1ae401b805714d6))) (q (q (w 0x5418d88af0256 0x1cb4523800100f6 0x54457812b061e 0x1ec01b80570596) (w 0x166000831b0d72 0x1a9c10f860f01f5 0xc3c3968783007e 0x1640ec81610242)) (q (w 0xdc02b82cb002a 0x11410b86b900f6 0x39a02bc0010636 0x1640ed80570c1e) (w 0xc6c01f8045042e 0x183403d8001002a 0x207201fca7b007e 0xfc53340459956)))) (q (q (q (w 0x23ac5178738807f 0x29c1a440578002 0xfc3d14059807e 0x2fe01f89c680f7) (w 0x3064878c271215 0x126c04e82bb1045 0x30e1c7839f1202 0x12438781b105b9)) (q (w 0xefa024c0010186 0x37e07f82b90576 0x24046af809d0e11 0x40600089d081f7) (w 0x43c33984f7099d 0x20bc41588330106 0x924306809d102a 0x1c4418082a28107))) (q (q (w 0x2ebc4138931010a 0x18340808083124e 0xaac00081db03b2 0x37c01f83ab00ae) (w 0x30c52980fb0092 0x19fc04e8bae8093 0x1a442eb89e280af 0x22641cd864b00d2)) (q (w 0x1f241728009007e 0x222c44c8069094a 0x2601f81df10ba 0x1f7401b86010089) (w 0x1161a3820901ca 0x141428583991a0d 0xfc21f84a50f8a 0x24d402288c48107))))))))) (q (q (q (q (q (q (q (q (w 0x21ac424811b0106 0x245449488ab1262 0x1a400480a70146 0x76c52181df03c2) (w 0x2601f82ab0002 0x3572041cc390ce5 0x2d8c39140098012 0x21601f850d02d6)) (q (w 0x20542868735106e 0x274410882b0f76 0x364c21240c38002 0x212419680850da2) (w 0x23ac49380df9afa 0xea40ea81d90186 0x2400080ff021e 0x37e06f89328187))) (q (q (w 0x20ec2eb850d062d 0x290c06f80a71136 0x226a06fc0690002 0x78406f410191ba) (w 0x241d481db03be 0xfc2b940c38186 0x43e01f856e81bf 0x189a090c03f0cb9)) (q (w 0xfc311412d807e 0x58601f8684826f 0x1a020b1c03f0c49 0xfc2b841a1807e) (w 0x71e01f86828363 0x1bd20e4c03f0c51 0xfc39141e3807e 0x87e01f875283d7)))) (q (q (q (w 0x1292110c03f0ebd 0xfc37e4277807e 0xa3e01f876e8517 0x1a6a14fc03f0f29) (w 0xfc3e242af807e 0xb0601f87d28573 0x1fba162c03f0fcd 0xfc11442c9807e)) (q (w 0xba601f87f28453 0x1172177c03f101d 0xfc3654301807e 0xc5e01f840a8607) (w 0x1f0a18dc03f1111 0xfc144431d807e 0xcbe01f88928513 0x1302198c03f113d))) (q (q (w 0xfc05e4339807e 0xa0e01f8282817b 0x8a19fc03f1a15 0xfc2a94023807e) (w 0xd1e01f85448687 0x1e5a1a4c03f0cc1 0xfc2184357807e 0xd8601f86c686bb)) (q (w 0x10020e2c03f0389 0xfc08a4365807e 0x7e01f801e822b 0x321b4c03f0e01) (w 0xfc234400d807e 0x2a601f80a886fb 0x5aa086c03f0219 0xfc013416b807e))))) (q (q (q (q (w 0xc601f8030804f 0xd211fc03f047d 0xfc13e4035807e 0xb5601f82d484fb) (w 0xb8a122c03f0489 0xfc11142e3807e 0xa0601f82808447 0xbfa17ac03f05e9)) (q (w 0xfc18842ff807e 0x80601f82008623 0x3f201cc03f0071 0x93447c403f81fe) (w 0xdfe1748952849b 0x87a1c1c17106ad 0x15e463843858596 0xb144854393855e))) (q (q (w 0x26fc0964397921a 0x19a21cdc899111e 0xe7e44a8897151a 0x2ad21d2c2770f91) (w 0x352447343a78b62 0x7aa1d4c90d1216 0x133c48043ab8a72 0x23aa1e8c90f120a)) (q (w 0x4321efc8f9099e 0x10fc47e410d8596 0x23bc27b83aa87cb 0x2ffc302822c8757) (w 0xc844ff82dd071e 0xeac4798cab0b2a 0x219427b88ef07ca 0x133c30888ea845b)))) (q (q (q (w 0x13dc1f3c8f907cb 0x13dc148440191de 0x932148c8fb10ca 0x17b417d87cb0556) (w 0x2e045ff863716b2 0x23ec27b829111fa 0x8b420088f511de 0x94c1b0422d8756)) (q (w 0xa461dc8dbc849b 0x18f411e85b71941 0x327c2ed826104b2 0x228c47a81a30726) (w 0x2db41478ab70f4e 0x1d841db8777055e 0x174c47488f1149e 0xb0426b83e7047b))) (q (q (w 0xf7a12cc3ed09ee 0x13dc12c88f70c1e 0x13dc4e483de84b3 0x9641e284cd1176) (w 0x14f45ec85ed0522 0x7ac47e85390a82 0x13dc47988fb087e 0x23bc0ac822d11ce)) (q (w 0x128c67b425990ca 0x184429681190346 0x23ac1db841f0fc6 0x14f447c84cf0926) (w 0xb0455b88fd0a72 0x23c4147843f03d6 0x23bc11684f711d2 0x32ac217865510ca)))))) (q (q (q (q (q (w 0x11c208cc8f304b2 0x124c11e42598a86 0x180447b82c107ca 0x14f447c8bd90bda) (w 0x96447e83ab021e 0x10bc47d82770f1e 0x46442185150a36 0x135c11688e711de)) (q (w 0x46643284f711e6 0x28bc128802d008d 0x2dc430886671a32 0x2e6c304806b18f6) (w 0x22ec26683c5081a 0x2ee415c402d91e6 0x19444428cef02ee 0x32e4016820503b6))) (q (q (w 0x33f430788bb099a 0x133c36c88eb1042 0x13dc432853911e6 0x23e408c803711ce) (w 0xb413b878e805b 0xb427b81ea805b 0x13dc21f402d91de 0x23bc01688fd10ca)) (q (w 0x11e3bf828e805b 0xc22035c0990635 0x23aa08cc30b18ca 0x126447c422d8c1e) (w 0xb0401681df1042 0x2d6211ec4f711de 0xbcc16d42518cce 0x2404172890e84b3)))) (q (q (q (w 0xf42130c91310ce 0x249a179c905062a 0x249441543ab9376 0xf964e5807a87bf) (w 0x32ca1f3c2f10759 0x63c33e44018002 0x230c522829e880b 0x102e2f783928813)) (q (w 0x1dc04480eb036d 0x74c58b8c6103a2 0xf0410382090aea 0x299a044c18b0786) (w 0xb2c307895b0602 0x3ae484800111e6 0x17ac4af8c431795 0x299c180895b0c1a))) (q (q (w 0xd6c12980eb1256 0xa2c15786c11412 0x162c52982cb06ea 0xefc48488f30b1e) (w 0x82410388b10002 0x13dc1f441b78406 0x17ac4af8525100e 0x299c180895b0c1a)) (q (w 0xd6c12980eb1256 0xef42c5828b0d82 0x447982cb0b1e 0x82410383bf1212) (w 0x294c29c83750406 0x256a075c1b71466 0x16344b1860f08a2 0x7ac1fd84f71256))))) (q (q (q (q (w 0x81c10180eb1196 0x9dc3fd878f0412 0xc8c196844a836f 0x77442884cb043e) (w 0xa4c04482bf0a26 0x14e42a18873071a 0x232c00088f3036e 0x824103820301d6)) (q (w 0x1644533408992be 0x21045b683ff0af2 0x257c07589091196 0x80c10482070112) (w 0x16ec1be8cba836f 0x258c4b3846d0c8a 0x1fec48d88b70b02 0x24ac22c884b0472))) (q (q (w 0x242413b87c9036e 0x3ac46585ef0112 0x257c10482070406 0x163427b80408113) (w 0x281c0db892b0112 0x257a044c95f00f6 0x6de2c684f7099e 0x256c0db860f1255)) (q (w 0x183c4ad41b78112 0x9f439a41d18112 0x23cc48d88b70b02 0x80c10482071196) (w 0x3ac0db896712c6 0x257c0e8892b0002 0x196454f845883a7 0x23cc48d88b7064e)))) (q (q (q (w 0x82410388cb04ce 0x1f243f58a8b0406 0x4075896704ee 0x257c0e8892b090e) (w 0x6dc4b181d30a12 0x26e4306895683a3 0x259c13b87eb03a2 0x2244ad81b712c6)) (q (w 0xc6a044c0eb12be 0xacc03540eb8556 0x226044894880d7 0x23c089899f0399) (w 0xd1c00088a4836f 0x2a6405a802b011e 0x7343088bca839b 0x126c307878b04ba))) (q (q (w 0x7ec0fe81f906e6 0x2d454c81a903e2 0x137a05ac0f10056 0x223444d84fd008e) (w 0x2b44e9847a808f 0x26604c81e2839b 0xae20e6c0890399 0x352441841d198e6)) (q (w 0x2b5a0e9c821105e 0x20c20fcccb305be 0x12c20fdc89711fe 0x455641fd9542) (w 0xe4023888e8407 0x128c5c181f90cde 0x14ac0ee8a67000a 0x59c0b281fd08f6))))))) (q (q (q (q (q (q (w 0xcc30781510226 0x407881570056 0xa409c40398406 0x32cc52b4047929e) (w 0x22943ac85790c6a 0xac0db878b03e2 0x42015c0f10946 0x22943ae875900d6)) (q (w 0x14e417440118e92 0x11e533804703a2 0x85c09cc5af1435 0x2e4444a80bf0af2) (w 0x11c442803d1132 0x299c008813b03f6 0xac23d847d13a6 0x1ec1478a47156e))) (q (q (w 0x3c425181130c22 0x12b430784e70002 0x46044803909d6 0x15e410b81391135) (w 0x2e4444a8523017e 0x20644478899137e 0x20d2015c885112e 0xe9c2d782c90ce2)) (q (w 0x1ac41881d30af2 0xf610b828f0f4e 0xf2023c24f0385 0xa2c3978217144e) (w 0x26604c882e807b 0x26401e8be703c5 0x291c015803d808e 0x184413b807b0f92)))) (q (q (q (w 0x44c00881cd14ce 0x13ac27380010946 0x463078039095a 0x128c089803d14cd) (w 0xae03d8a4709ce 0x16c17380dd0005 0xae4164863506b2 0x23dc0d1801303c6)) (q (w 0x2adc45188e9114a 0xe14f8b7b051e 0x430786110055 0xd64086402b8072) (w 0x1e2c3ac88a90af2 0x19bc1968bd2807b 0xc8c10b863710a6 0xb2c585830f0c66))) (q (q (w 0x4ec20985af0752 0x7e4533803d004a 0x1cbc3d38ab716f6 0xa2c147829f0006) (w 0x128c089802b13a6 0x105427584e701e2 0x12b420f83c50a56 0x183c00884290c22)) (q (w 0xe04480390002 0xb2c1298cb3110d 0x2adc5bd86350bc2 0x2254147829f151a) (w 0x18440018885112e 0x128c00884150a56 0xe307800101e2 0x15e414782cb0fbd))))) (q (q (q (q (w 0x463c587591152 0xbfc41b4025914a 0x2094416881b1062 0x131c2ce402b9046) (w 0x3ca01cc4b10776 0x131c308807b0b3a 0x128c08983bb0986 0x3c42588001002a)) (q (w 0x229456b8010807b 0x10a429586110a3e 0x51c00080f10946 0x764213803d0006) (w 0x128c012403d8006 0x96308800101e2 0x24144a782b30449 0x23bc4a6882b1296))) (q (q (w 0x11e14582e9147e 0xcc23d847d13a6 0x131429c8001004a 0xf453386110a66) (w 0x3c40fc80890c1e 0x32a012c0010c1e 0x1772019c03d01e2 0x253c17685a30502)) (q (w 0x253446a894b0052 0x2dec4598919128e 0x94c17487a70ff6 0x11f41478277053e) (w 0xcc275847b1966 0x183c299853901e2 0x401e861114ce 0x73423e80468067)))) (q (q (q (w 0x14e401e84eb08f6 0x11a04cc001098a 0x54c0eb83e500a6 0x140198099002a) (w 0x183c3088a67004a 0x407884a30226 0xc01e85330a72 0x1e2a012c003016a)) (q (w 0x3c44528405021a 0x6540c98a6702e2 0x400180250c1e 0x13dc01c89b6804b) (w 0x5403d878309be 0x18440128147026a 0x407884a30226 0x85c16240038006))) (q (q (w 0x22943ac878b004b 0x140ee814c8067 0x15c08140398002 0xf1201ec3170516) (w 0x22428a40578112 0x2d60448a408133 0x152a06ec0891955 0x22467740f18112)) (q (w 0x40e044824a81e7 0x19209ac0890f6d 0x2244cd40658112 0x38e04480e28273) (w 0x2e9a09dc08916a9 0x2240f741518112 0x55e0448d4482a7 0x22a0b2c0890631)))))) (q (q (q (q (q (w 0xddc37340898112 0x5ec0bc83010d52 0x83c10a810d0596 0x21bc0bb80308117) (w 0xc600081df03c2 0x2aa0b3c3fd1139 0xc2d240ab89ca 0x260c48c4179988a)) (q (w 0xec41d782af1412 0x9448f41b79242 0x2454308860f123a 0x9646883af036e) (w 0x96012800111d1 0xd04257814301c5 0x51c05781ce8287 0x14cc68f819a815f))) (q (q (w 0x6de28681ea8337 0xf7a0e8c2851279 0x74e08a801f0912 0x31f20f7c4ff01bd) (w 0x118c23386ad0906 0x1ec0f18771024e 0x15e412641f9804a 0x447c41fd9a4a)) (q (w 0xcac09f89768407 0x1aa435882130f72 0x1e74093805d1282 0x1ffc42b82b912c2) (w 0x291c506837b06ee 0x1ec14782ef06ae 0x257446080d10596 0x226407a80ed02e2)))) (q (q (q (w 0x21e40cb890f031e 0x447c896b030a 0x239449840ed804a 0x299c09580591282) (w 0x5c400088f90572 0x3b60c780ed1132 0xb0207ac22b12f1 0x24c209fc36508ae)) (q (w 0x253c14c808f05aa 0x14e41a14185839e 0x22641f58531129e 0x7744198931030a) (w 0x2c0d481e101da 0x1920c2c0f7000e 0x25dc336866f081a 0x3dc15f80ed0442))) (q (q (w 0x25040c288f910ae 0x61600082db05e2 0x2c0d480e30681 0x63e07680f7000e) (w 0x25ac1d680c301d5 0xb6c1788a6701c6 0x6140c788f904b2 0x1c00581a901da)) (q (w 0x193418140c381ee 0x10545ce897112d6 0x184407680f70a6e 0x1ebc03940c38186) (w 0x12f4369896b0d56 0x71c4bb85f50c82 0x1c3c1ba87d102c2 0x23046a08273045e))))) (q (q (q (q (w 0x299c13b87fb12ba 0xabc4e0897112f2 0x7f4308896a80e7 0x25c400580730716) (w 0x6ac5c280ed173a 0xb645b28539176a 0x30c16b8537082a 0x1ce07b80ed173a)) (q (w 0x2d9400381a90275 0x3b407b800b176a 0x76c05c40eb8186 0x2e607b80070016) (w 0x2e444c808114d5 0x3b4533807b148e 0x2c55e82d911f2 0x30c03980ed01ee))) (q (q (w 0x1fe2039c0eb1282 0x121431a40b98c1e 0x447c82cb0c22 0x128c4b8829f15ca) (w 0x2e630780b9121e 0x22641f582f501e9 0x94487895d1182 0x22c13a8aec81d7)) (q (w 0x43407581d510f2 0x283400088f90596 0x299c157828f133a 0x2e744b8895d1182) (w 0x9448780ed0172 0x30e10880c281d7 0x2c0c1807315ad 0x3b40758b9d16ca)))) (q (q (q (w 0xd84129836f0172 0x1054308896b0af2 0x2e744b880eb0a6e 0x194a05cc0ed0172) (w 0x3dc5b284d1006e 0x2ea2075c2d700e6 0x1c00581a901c6 0x3b405c80eb01ee)) (q (w 0xd22075c0ed06da 0x38c0a1837304a6 0x38e05c893101da 0x38c4a0812b0405) (w 0x24c444c82890226 0x75c08840e38172 0xbf426981b50176 0x2c00380f914ca))) (q (q (w 0x297c2ab40f5962e 0x4460a5843e81f3 0x3e42a48979129e 0x4bc1c6814110f2) (w 0x38c58b8bb501ea 0x299c07680b901d6 0x453588f881c7 0x250453380811132)) (q (w 0x1ec52380e3095e 0x1c05d40f58172 0x38c05880b90016 0x2c607a81db01ea) (w 0x3dc03981830a61 0x1ce07680eb0162 0x2c603980010185 0xba2061c57912e1)))))))) (q (q (q (q (q (w 0x87423f83cd0f8e 0x1acc35a8705048e 0x78c0bf80a5027e 0x1ec3b882890572) (w 0x28341878233004a 0x2304068828f043e 0x2e44a7893112ba 0x4ac039890f0596)) (q (w 0x34610188991282 0x238c43c81df1065 0x226442b811b1022 0x38e47c807b148e) (w 0x236c075c1e11065 0x38c043810907d6 0x3b403d8a470002 0x1cc48780b91262))) (q (q (w 0x34425780b11132 0x21a058c1d9010f 0x100c09c40d183aa 0xff40a58979095e) (w 0x25dc4a78299048a 0x24c40768323065a 0x23e405888570172 0xb52071c8330002)) (q (w 0x23c4a78299095e 0x2c2c0c88b271282 0x2e449880ed01c6 0x1cc1478a0d121e) (w 0x21c00088f90162 0x21c0ed80d110f2 0x2c609984f080e7 0x1aba05cc02515bd)))) (q (q (q (w 0x9435940d1804a 0x3b601286b481c7 0x1e1a07ac0250e15 0x941db40f7804a) (w 0x426012875481f3 0x1d5a097c025149d 0x9437d4143804a 0x61601286a88297)) (q (w 0x1ed20c7c0250d59 0x943e74191804a 0x6d60128a9e8357 0x344a0fec0251545) (w 0x943d54203804a 0x8260128b3c840f 0x3472108c025187d 0x9466e4213804a))) (q (q (w 0x8860128c86842b 0x602125c0251a65 0x9418e4181804a 0x93e0128902849b) (w 0x9ea12cc02508dd 0x941234267804a 0x9d601282d0848f 0xbfa048c0250121)) (q (w 0x94140427b804a 0xa0601282f484fb 0x942012c0250115 0x2c01c408b85f6) (w 0x9460008ab88073 0x14da168c0a301d9 0x170216ac2f90006 0x2b407e42d988fa))))) (q (q (q (q (w 0x101c27640ad811e 0x149c05a83d90722 0x23bc0ad882081fb 0x27c423d42db91f2) (w 0x14dc262800302a6 0xac40c42e78a66 0x5c08280c08057 0x2241bc89e70056)) (q (w 0xf1c1ec80ab02a6 0x14023847d08f6 0xc17c84c514ce 0xa2c360800b0196) (w 0x281c16d828f0f4e 0x14dc308860f00f6 0x421485330a72 0x2b8c0b48b36802f))) (q (q (w 0x15e418f8a8c8057 0x11e53388d5047e 0x2b8c015816912ed 0xac39088348057) (w 0x40c272847a8057 0x299c015826f088e 0xc17c8533098a 0xa2c51f800b0196)) (q (w 0x297c21485370c22 0x11c1648635057e 0x2adc00b8cb304a6 0x2c145828f147e) (w 0x14cc29c84a30c1e 0xc17c80010c22 0xb5200bc4290a6e 0x784026402b8852)))) (q (q (q (w 0x9c40ff828717d2 0x2d4094844f00f2 0x10a40028a5101e2 0xdfa023c60f002e) (w 0x13647e896f0152 0x13420487d112e5 0xa3c3d3828b147e 0x25e43e88976809b)) (q (w 0x2a44c8404d809a 0xe7410081a305d2 0xdb415f8635004e 0x94c0f0804d06ea) (w 0x28fc29c800b1966 0xa3c55b87a70516 0x2d423d80ab06f2 0x11c29981030c22))) (q (q (w 0x140158b670946 0x5c53380010852 0xf64065402b8c1e 0x2c01583bb039a) (w 0xa200bc0170852 0x32cc27b80ad03d6 0x1bc005847909e6 0x1844307828b147e)) (w 0x299c00085330a72 0x14dc0018429002e 0x10a400580cb0852 0x2f)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,183),(1,14161666199),(4,9187406389748275994639),(6,4169428079254035374094),(7,6774938895399978805198602399047727),(8,579425458483032206671180611639),(10,14362787926),(11,13892796555),(15,9298086840444423774296),(17,7453178213453494149142),(18,264949393729525269076153483293),(19,9150404802563738959922),(20,1035927976296177703),(22,119309226704950),(23,118761685377159),(24,79721035948063),(25,579425458335458254081504100399),(26,931007081019862663705383075870),(27,16980295867),(28,86871955923083),(29,82209907568657337927475207),(30,69520835506133846121111594),(31,747786513489713456615900176422),(32,1585329197751664719),(34,139104932552885),(36,76472158959928907233878031),(37,100949475365906288218857486),(39,116010692018355),(41,932356183070220359),(42,1062186709440144928164131512334),(43,14228750536),(44,43433863667738),(50,119311106113690),(51,1414162722144362522),(52,927828391099752463),(53,4169428061659701960721),(56,579393721486876025016562384936),(57,1204336),(58,914333540908695691),(61,428),(62,11585118260682304167978),(64,927828392173494287),(65,108208048306936699987476518),(66,9334899244553942261785),(67,10604404848),(69,16443449529),(70,1000293334364073784938147889181),(72,299611715936415142285970522137),(74,563013732679901276),(75,74961887138119616733831215),(76,119311441690777),(77,7600878292668978028559),(87,968361341395017863),(88,972895731106128019),(89,9335169522660099391660),(90,16980353224),(91,968387730009702535),(92,264949393471234821048244518918),(94,508963937799495697),(95,62129386946608),(97,128650377486435),(98,563012082338078737),(99,139102583906509),(100,128654740119690),(101,117661301424274),(102,91279212552157270794166310),(103,128656686407827),(104,1787947744971800582),(105,963870386419859479),(106,711647911263723535),(110,136903762043084),(111,193520556769360),(112,13208413748962376736809),(113,1823976541990764550),(114,139104932937909),(115,8486430115494854656087),(117,10268573712),(118,1841990940500246534),(120,14832697501),(121,136903761952921),(122,500916249596007452945182747866694723174472),(123,37480390175749196260900892),(124,1805998431794724936),(125,927843781712404495),(126,9335047915026074787982),(127,927828394320977935),(128,9150296712870456139806),(130,1053968769124950074),(132,1824012830304206920),(133,12987327536355925737489),(134,481917599413035034),(135,193520556802136),(136,7895891079418042130461),(138,9298122869241979609168),(140,767611684168065468537604784168),(142,1139513522277163178),(144,1693419988130267192),(148,1135019269840666778),(150,1657386792527724592),(151,1747451636638908488),(152,932332544376094859),(154,98968060395688),(155,1657386792527921232),(156,139102315413658),(157,995413729243398294),(158,1753174),(159,3579064714900919205903),(161,1837523629186318408),(162,12322933991431280402446),(164,837722862441324602),(165,1769969634775760968),(167,6774587281134563385326454354542662),(168,98967590625448),(169,9335020891779043483802),(170,12322934001327489499150),(171,98967926169768),(173,1585329197751697425),(176,1711436585126035516),(177,1657386792527921200),(178,1139532216189280406),(179,9297870635222421454877),(180,11142342353119804121105),(181,544999332492271641),(182,1139547611298758872),(188,127008090284239),(192,17530678889124769464139782),(193,16443482301),(194,1751918947952836614),(195,1116978477884383260),(198,563016481458970684),(199,1769933346462318598),(200,1012735900393213761052850970642),(205,8117477221822117413002),(208,1711436585663037500),(209,1053968768856514614),(212,98416425255046),(213,6774587281134231325918179115991110),(214,130304208887976),(216,193520556802128),(217,963870386486960267),(218,309519165997517732022256468002),(219,66526963793945),(222,13577366650333239771216),(223,157232243359766),(224,157232243359758),(225,157232243326990),(226,17044175241230),(227,1711436585662906428),(228,1657386792259289136),(229,9297870640721590616094),(232,1035945572240769113),(233,5111697120722470868523078734504015),(241,2080555022),(242,80273610948643),(245,6510313560),(247,1585320400987488281),(248,94018043199622),(249,98416089710726),(250,1917155),(251,14905419600110310195234),(252,138851324337674628005423502893843753320458),(253,86446829890320395137310742),(254,309521583996843522005055995938),(257,15089702383366206349318),(259,4237642504136466491770432380115204790121078818),(260,15089589791726120427526),(261,194620672491619),(264,14942425704640249831496),(265,14942074387581001416719),(266,14351814606019314769930),(268,136903694917813),(270,10847144907794660253702),(271,30790016974870),(272,14351832620417824284678),(273,66526963753040),(274,91277847448039477437923375),(275,963853890657984601),(276,13577312602188029493265),(277,139102315061402),(278,129204830715958),(280,14905446625006609326090),(282,13577366650333239574576),(285,9150553421901131235448),(286,14564114486),(288,75264635254997320633229446),(289,702640713217220636),(290,53332220174353),(291,15052993577442018517068),(293,15052993577442286829597),(294,63140865388219903370051416335550390344),(295,15052993577442018426905),(296,87418758373430),(300,32156760415885819592554071804247473652579180855302),(304,9298086856937903497274),(305,139104060407965),(306,10994736874783114616842),(307,297135835857889432578000748568),(313,128654404575370),(314,15053052125886106181711),(315,413),(317,309517352276634317414853787679),(318,20605244982263295998680271371192549410),(320,2535566149850188328264132368547871),(321,66527433523256),(322,1035911484024758359),(324,43433863667734),(325,432),(327,420),(328,136354006147224),(329,12550815901),(330,247614305056154502556540813318),(331,1053959970750283865),(332,13825605713),(333,837748699420827695),(335,416),(343,424),(348,2080587798),(350,1139539361136001196),(352,6510280784),(354,58830784872486),(355,827030392408698227366784393233),(359,10551893424772149927961),(360,123614399202678192780468234),(361,100950988043956329078448142),(364,941321049181347888),(366,100067639189650),(367,8633895980046019084426),(369,7748069404107633582094),(370,563012082338488349),(371,76472491122933177437601934),(372,6510313552),(377,963883582438441018),(384,481918149437308975),(392,990855693655793706),(393,747802231259366832843847360529),(394,7896044216647773003834),(395,26391433527334),(397,463901001410535438),(400,120960708993171),(407,43432789852177),(408,106394622638973023098249308),(409,247605237042488134778759692312),(411,139102651064474),(412,32989308706842),(413,6936818032266620067982),(414,1585335794821431325),(415,14020088505352482938909),(419,463901001343385614),(423,1121523315305160857),(426,203426094538802),(427,32439284351002),(430,463919145969901590),(432,58830449360938),(434,48384350666774),(436,7785300018),(446,14020088509751536082989),(449,85216111026218),(450,32439351566358),(451,129207381516427),(457,59380809392170),(458,972895730904850567),(459,8634112156669644849190),(460,1855545175393804336),(461,13577515286163439878174),(462,111834936590387714158624818),(463,896339319089276676858792239134),(465,75264192600716640591208649),(466,369),(467,13208413754460539248678),(468,886435798775119776134115835951),(469,963883580156223566),(473,8670811987840037240971),(474,12617969311018801094687),(484,7600896314770914394139),(485,9335106446426121650314),(487,1139539913106481325),(488,113262180630586),(489,12027664488512367419398),(490,129203220299806),(491,12027736550504451858438),(496,10551974491763392094230),(499,103366241181872),(500,8486475169637500305608),(509,1585329197751697487),(510,68725986951197),(512,102815746965650),(517,563012083009773610),(525,1486230763086635018),(526,1486246156249423882),(543,68725987016733),(545,2028471242300489109506482273075206),(547,9298280535915163713736),(548,29922832695026112912244742),(550,8486430102296889712670),(552,14020088512500718198876),(556,13577312604388730871887),(561,1504246261309063182),(576,68727597793372),(584,15052930516600733884422),(586,9664462897),(587,6369256027706776000641441565368346),(591,11585118260681968443421),(592,6936818046562150334610),(597,1522263958689046546),(606,138555177099433),(607,1116978479696125980),(615,62128917250127),(623,1540279456911474710),(624,1540279456911376406),(648,1585333595798102089),(649,810742502202261534),(654,14020088509751603503133),(656,8117513250619136376978),(679,1040450275608092807),(688,1035907085977919535),(690,100953275899579284265820174),(691,1139547061005811892),(702,1884387),(718,1121530463070650568),(725,1053929182612791326),(726,12322785372643577421855),(732,139100771729578),(735,13282160193960348811304),(746,1139539913509281979),(747,927828391167139870),(766,136904768684185),(802,14020088512500382261301),(803,13724936103172250435636),(809,138554908508340),(815,1139544861848199306),(820,13355929156955920621615),(831,8486322008206566809616),(843,102816686645402),(844,9150287705671201398812),(853,1035927977369919527),(856,14315123789751604543522),(859,15089887040847405711394),(864,3547451),(871,3514641),(872,1135043459364593742),(875,3350805),(876,1585329197751664657),(878,3514649),(884,3547421),(885,3383583),(895,503638508511075218679651362702857299361826),(899,3350823),(903,846779546498138282),(919,3547447),(921,9298276032309361516649),(922,68727597629496),(923,3350841),(925,1139544861848338604),(929,1288061931101593622),(933,3219787),(942,80273610948720),(945,702641815480746012),(952,3514703),(954,3187027),(958,3383639),(961,3514711),(965,1053922586415644778),(974,1288077325875011610),(979,3449191),(980,100957481266335730660638790),(985,827042477460455760500823244872),(988,1396148323836420134),(995,1504253408134668358),(997,139100771778736),(998,827009236169709322316370542671),(1000,68727597662268),(1008,1139547607473193129),(1010,563012083009781840),(1012,103916399476766),(1016,12322780866295170981919),(1020,128657021952147),(1022,544999334170386520),(1023,1288059732078313497),(1024,12987196947361572855838),(1038,1139547609419415733),(1039,66526963761232),(1055,66526963794000),(1059,563012083009732650),(1061,4612194984015663063088),(1072,13355924648406880313355),(1106,819735405792378934),(1108,837749804301860922),(1110,927821796849270862),(1117,1139544861848600780),(1121,14020088508102268911676),(1129,1288072927291629590),(1142,911200039874679658851469107230),(1200,1288061931101593614),(1216,1666400588180938805),(1224,1117019161626460249),(1226,136349643309145),(1230,3481903),(1234,128657223155883),(1236,75264635318065312367788238),(1237,1288055334031802385),(1238,134702389682322),(1243,136353804386393),(1244,13872496542763753201720),(1245,7896134288640320413774),(1246,1035907085978312785),(1248,3481959),(1254,127558852329543),(1258,3547423),(1259,11142297321521979711530),(1261,136901815607472),(1268,11142315338119512449038),(1276,10551974489564368805902),(1283,3514721),(1284,3481935),(1286,3449143),(1289,3416379),(1291,1134987379708313724),(1294,139102114128026),(1295,968361341395034254),(1298,14094123101),(1301,927841585306673206),(1302,3383607),(1311,3547439),(1313,7600878300365559554063),(1314,3416445),(1315,3514655),(1316,1121530462063755417),(1326,102816686686381),(1327,139100771729562),(1328,139100771664026),(1331,46),(1333,1288077325875011598),(1335,1139547610359202005),(1336,1414163272303042586),(1337,3383631),(1345,69518621698681120282239015),(1346,13208413754460270542886),(1350,1053929181136314398),(1370,1612347497450889254),(1371,3449203),(1385,102816753819802),(1386,14094123083),(1387,1053945129088532618),(1389,1135044010866049236),(1393,1135043456143368222),(1394,3416435),(1397,61479147827040502342054075154961858594),(1398,11142315338119445266446),(1406,1666400589724663858),(1413,1396148323836420118),(1422,5829855740959857762334),(1429,13208332681418425950255),(1434,138554908500148),(1435,138546586230896),(1440,13356433585953380851754),(1442,120959836577949),(1447,139102985822269),(1451,118211057508499),(1456,13651730146209689124914),(1458,120960373448851),(1462,3481963),(1469,3416427),(1470,1053944574500069427),(1472,139104597278907),(1474,139104597409979),(1480,711647909250457630),(1489,139104597278893),(1490,1053941280395296874),(1492,8486470663288824971398),(1495,8486430115490425069607),(1497,15975362285431414972430),(1498,14094540954),(1501,968389382498336903),(1503,8633913996085943459883),(1511,102815948423322),(1518,11437373169657520111647),(1521,136905573990569),(1522,118211594494102),(1523,819734300642762767),(1524,8154384215269987958920),(1530,136904701575337),(1533,13356005721448725102666),(1535,139104060407995),(1550,118761685926023),(1563,129207381934285),(1566,11437373169657520209951),(1568,102816283861146),(1582,203426093613138),(1584,120959836577951),(1585,12617973809),(1593,14765604891),(1602,1630361895557636173),(1615,13652112894997371207764),(1622,1040450275608019079),(1623,103916064104594),(1625,842273197286178962),(1632,129205167038618),(1635,14765211723),(1638,15906521293),(1639,972895730300870791),(1647,11437526291494759424041),(1648,6288294709540321106910483858055195),(1659,112443752373287389384835154),(1668,67133518578305132504567109716080394274),(1672,1116992771535577142),(1674,115462278439071),(1675,102816485294234),(1677,87421443268750),(1680,14564368538),(1682,103366643761299),(1683,747770793801031125508347273230),(1694,1135035762783133774),(1700,13208350699117684908079),(1703,136904768675993),(1706,139104597393589),(1710,12148154512),(1711,7600896314764337471503),(1726,9150512885652569923662),(1727,9150422813660022513722),(1734,9298275989428407902297),(1737,9298086840441269624910),(1738,1134992875521319005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2514688 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae447816710b9 0x2f9c418810d1045 0x1ec52381c11356 0x6640b8800114ce) (w 0x106a023c60f002e 0x19a41b087670be2 0x23e45df88e701da 0x49445181a311ee)) (q (w 0x13614f8b7b0256 0x17b41ba80fd0d29 0x239c334835f11fa 0x68c47b8bbf092e) (w 0x1b04036818902e2 0x66414f8b7b0516 0x299c3078001002e 0x16cc24882c480db))) (q (q (w 0x229c1d4821701da 0x1be086890f1216 0x46c03781e110a9 0x13400a806d0246) (w 0x291c3d381c10032 0x11c03d828f0572 0x299c0b8805108a6 0x400b81990c1e)) (q (w 0x225c0868886808f 0x43078047110a 0x64c0cc817114ce 0x4ac15c4017802e) (w 0x5e3088016808f 0x1361f784390885 0x2182028c13f03c5 0xcb4424406d8832)))) (q (q (q (w 0x614358406f9266 0x22624382e280f3 0xba2054c27d0725 0x1dc423f84630866) (w 0x46c14440ab80f6 0x3061968384815b 0x21e207ec18f0eb5 0x1f42081c87d030e)) (q (w 0x337c575413f8702 0x15e1ed805682cf 0x25344828bb30515 0x33601480cc830f) (w 0x87a0c4c6b70285 0x7846ae41cd857e 0xdd425983ad0ca6 0xfd421d81c704ce))) (q (q (w 0x10fc1fe851d0a86 0x18dc0ac895912ea 0x55a100c2770ff6 0xe3c3e5870f0492) (w 0x77443b8201103a 0x292432a84d70002 0x55e28d85fd069a 0x1d0c3c5803910ed)) (q (w 0x13c460e81130266 0x243416583690946 0x18dc03d8a4702ae 0x23dc28d834d1492) (w 0xe60ec88970002 0x1ac43868cdf04c9 0x1741bd821501c6 0x48c1ab833900ce))))) (q (q (q (q (w 0xf844b08177024e 0x77443b405d8596 0x7f419581208267 0x1424281824d00e2) (w 0x10fc1fe851d0a86 0x1fac4ac88bd0c72 0xda2038c2770ff6 0x4fc03841578946)) (q (w 0x23dc4ba81330a86 0x2ca038c9730002 0x159c38780b3851a 0x299a09fc38f0002) (w 0x78415588310626 0xe3c09f8345075a 0x77443b805d121a 0x447b8959117a))) (q (q (w 0x275451f81d9112e 0x25cc14586c10e5e 0x20c201cc03900e2 0x11c49f405d83c2) (w 0x23dc0ec88970072 0x5dc09940478002 0x24340ec8897008e 0x4fe17581c680e3)) (q (w 0x1b920e3c48f00b9 0x86c0d78bdd141a 0x1adc4b4883100fe 0x8bc1a781e1066a) (w 0x41c1ba8389174a 0xafc1618a5d06da 0x447b8959117a 0x21dc39b86d702b2)))) (q (q (q (w 0xc3a03fc97303ba 0x1bac5168a6b0036 0x23409f41fd8256 0x30f41878233066a) (w 0x24c02e408d8256 0x2834084808c80bb 0x29ac0d886ef038e 0x7f43fd805d0f1e)) (q (w 0x21dc0b9820900fe 0x13e427e84fb03ba 0x23dc4ac88bd09ee 0x76444b81590002) (w 0x1c401b8975127e 0x1cdc02381710072 0x12a400e80ec80ff 0x29ac1da84e100b6))) (q (q (w 0x1e6c3c789d50efa 0x25ca049c12b021e 0x24c27e807f069a 0x225c00088f7117a) (w 0x11c01c893f03b2 0x24fc27e81ea80ff 0x11040b040938072 0xdb40838375035e)) (q (w 0x1cc404682bf0586 0x1740c280e30daa 0x1ba43978a4514d6 0x6c43cd879113aa) (w 0x7ac27c8247038e 0x77443b817502e6 0x256445e807f0126 0x225c0ac800111ee)))))) (q (q (q (q (q (w 0xdc4ba893f03b2 0x11c0b8803900e2 0x11c2a18132808f 0xe4038803712ea) (w 0x12bc0a084f08073 0x1760528202808f 0x13b419183c70105 0xe0898003061a)) (q (w 0x13cc25783e30f15 0xa5c001801709e2 0xf2c5be400389ee 0xae41878171057e) (w 0x21540ed88970236 0xc36c8831002e 0xa2c397828f0f4e 0xe44b48a67042e))) (q (q (w 0x9dc3c7897111ee 0x21da038c0010c22 0x1c44ba843f03be 0x1e9c00186d91062) (w 0xa2c147878f0e5e 0x85c4b8803904ee 0x23dc533861112d2 0x133c4b840038002)) (q (w 0x24bc01c829700e3 0x1c4497407f8006 0x39403a40838006 0xb9429c89750a66) (w 0x153c4b8878b07f6 0x21dc0ca82770f1e 0x291c167889703aa 0x33c04184f700f6)))) (q (q (q (w 0xc497800111ee 0x1fc533803910aa 0x1c203ac0030c26 0xb2c3dc830f02ba) (w 0x447b8969042e 0x2434497803910aa 0xc145872f00ea 0xab437f407194ce)) (q (w 0x16bc22c80bf036a 0xc8c19483250ce6 0x1f3408982cb1616 0x11c2a7878b0326) (w 0x121c27b85050a16 0x1c42c989710082 0x2b9439782cf112e 0x1e3c3e48a470ee2))) (q (q (w 0x9dc03d829f0516 0x447b8959117a 0x24bc32a803910aa 0x243403f8a670006) (w 0x30447b400380ea 0x215400189730002 0x73414940418072 0x25cc1968041121a)) (q (w 0x23dc01c88550006 0x225a020c8770002 0x21dc020811b03aa 0xe442a800111ee) (w 0x5ec12d835e8083 0x2e04042890d06ea 0x92c4ba8a1301da 0xa7c1fb86370a72))))) (q (q (q (q (w 0x5ac14181eb087e 0x299c4ac88bd103e 0xc4b9850d065a 0x23dc08b811f0082) (w 0x1c601c88550002 0x215400181b712e5 0x69c53840758072 0x1b74509815f033e)) (q (w 0x1fe585872d0e4e 0x1fc486838f0109 0x1c403a854312ea 0x25cc196850d0082) (w 0x23dc01c88550006 0x7416240398002 0x8cc15140418036 0x136c0c84071846e))) (q (q (w 0x15444374075824a 0x24a4455804c80ff 0x7402881eb0582 0x137c15c81e300b6) (w 0x249c270807b0f06 0x7603d835d0f06 0x7449680511295 0x742268364803b)) (q (w 0x13622d8bfa803b 0x1c12001c0031299 0x712041c21d01c6 0x1c0c0c780a102fe) (w 0x2c2c187832b043a 0x236145872f0596 0x24e49684cf12d5 0xaa2060c4930581)))) (q (q (q (w 0xb1a083c1e903ce 0xb044ea877109ee 0x43e244828b00f6 0x45e2c2858708b1) (w 0x70a08fc28114cd 0x17415c4125824e 0x48c076405d83c6 0xc4202ec05d024e)) (q (w 0x142407a40ed8c6e 0x3d2099c7c90a06 0x133c1fd85110a06 0x254207ac117090e) (w 0x20fa044c9770112 0x4ce13b84cf0266 0x4de2f88439026d 0x4fe3c480ab0a8d))) (q (q (w 0x24020a0c3a5022d 0x6f43d441498292 0x1d2c0a583f107f2 0x296052812482bb) (w 0x1e6c4ea85650385 0xe8a092c78f14e6 0x128c62e415f8a2e 0x4fa0b0c3e90b3a)) (q (w 0x3334347413f8976 0x18d431b84a31176 0x211c464416b8c62 0x5d60f481ed117a) (w 0x20e11981e70105 0x28aa0bdc1e11085 0x47c4a641858002 0x2f940788099186e))))))) (q (q (q (q (q (q (w 0x127c251886f09e2 0xb2c4a388b315fa 0xe842518b6081e3 0x5c4437807f0456) (w 0x299c053805912c2 0x4ac09e80f112a6 0x1fe48282cb0226 0xae4469817d0119)) (q (w 0x2adc36080a500fe 0xa3c1458027148e 0x241445982cb00f6 0x164c0dc800112a2) (w 0xfec25d854680ff 0xadc0a0827b099e 0x2bb44f4820f04fe 0x1c740fc841d0602))) (q (q (w 0x8840bf87670f12 0x16405589610406 0x23653380a7020e 0x43c3c78a47147e) (w 0xb2c13b807b0516 0x49c091812b0b26 0x241c0a4825881e3 0x331a08fc511114e)) (q (w 0xf1c1ed87f1016a 0x13cc27b83d0831f 0x5c408f8913031e 0x1dc45338d5f00b2) (w 0x6e413b807b0f1e 0x244408981270246 0x1fc095813d01e2 0x13cc256805680ff)))) (q (q (q (w 0xa24533405789e2 0x342203fc07f01e3 0x70408682550426 0x2adc03d8a4706ae) (w 0xb2c1478a0d19be 0x47c0ee83c8823f 0x48c08d884914ce 0x24a449985930372)) (q (w 0x47e03f88ab1202 0x87c1e481dd00dd 0x2404165811f0572 0x13c2037c1b900fe) (w 0xd3428d8a4906aa 0x241442682cb00ff 0x164c165808c823f 0xa2c51f82770f1e))) (q (q (w 0x43c03d8a47014a 0x784411408d827a 0x47c087808d108a 0x4ac091811b027a) (w 0x1bc1478ab70226 0x5f4041830e811b 0x3c2041c2cb1616 0x1fc424408d811a)) (q (w 0x44c095811b027a 0x3fa03fc9010596 0xf2400d808303be 0x78c15c830f00b6) (w 0x23448082cb00fe 0x6e41478a0d156e 0x219200dc06f0b26 0x290c4b0806f83be))))) (q (q (q (q (w 0x6e4087882114ce 0x403d8a4711d6 0x12240f088208107 0x20c09e80d30446) (w 0x23ac47788e70372 0x20e00d800111f6 0x78c3a1806f0135 0x239c03d8a470106)) (q (w 0x702037c0010036 0x6c44ea853918e6 0x290c2d681250ee6 0x12bc452842314ce) (w 0x15c27984f1078e 0x447581b9195a 0x1f1c0a14083830a 0x13e427d84db00ea))) (q (q (w 0x1ec17482c10ee2 0x23ac0898083027a 0x61411e88a311e2 0x1d600d800111de) (w 0x5641eb80130299 0x52c13384af0eb6 0xf1c1f8843309da 0x282425d85ad08c6)) (q (w 0x49437881b101be 0x20c5338a4311a6 0x23ac2c981b909ae 0x61432a823d11e2) (w 0x6c00088ef00de 0x5ec410406f80ea 0x4f4028832f09fe 0x23ac477807500de)))) (q (q (q (w 0x6e30880010036 0xda2028c09900ad 0x16bc4e640578c6e 0xa9c1148145041a) (w 0x1be487829b1046 0x23e45df884711f9 0x253203ac1a311ee 0xa044b740398072)) (q (w 0x33840f3821712aa 0x97403a82cb021a 0xa2c51f828f141a 0x20e2a8826280eb) (w 0x34c047816505cd 0xf844b080b50226 0x20c0f088650336 0x5a42f684151042))) (q (q (w 0x23bc47c83930bc2 0x291c12e88f50346 0x2dec1458a3f00f6 0x400d8075053e) (w 0x23601c80170372 0x21d40b481df105d 0x33840bb86ab042e 0x97404682cb021a)) (q (w 0x28fc1478a0d0072 0x23600d80010516 0x25842f6808310c9 0x447a8a430726) (w 0x4fa041c25d0372 0x17404983fb014e 0xa43558217175e 0x33840bb817f03ce)))))) (q (q (q (q (q (w 0x23404182cb021a 0x291c13b878f04ba 0x28fc1478a0d00f6 0xe403a86770516) (w 0xa653380010036 0x18d431884b90955 0x1d621a841a80bb 0x13ca02bc4a300ad)) (q (w 0x5541e388570a36 0x80c3b3841d0fe2 0x46c03f81070156 0x1dc408981bb024e) (w 0x28fc1478ab700f6 0xc3a03fc17f0516 0x222041c289175e 0xc9c175893302ae))) (q (q (w 0x1ee412a82370892 0x82c10b83470636 0x1fc3d0877b00ba 0x5f40dd81070406) (w 0x28fc55b85d302fe 0x4ac09e81270516 0xb2c014860f0106 0x6c533828f141a)) (q (w 0x784413405d8002 0x1644d5807f9092 0x183c041811b00ba 0x291c53380290002) (w 0x6c1478a0d00f6 0xc4415405d8596 0x299c4a5894f00d6 0xfea018c05d0036)))) (q (q (q (w 0x183c4758a4305a6 0x17653381b902e2 0x13c45378b350b39 0x302041c3bb0432) (w 0x16411640898a12 0x1e3c3b8805d011b 0x23e4533827700f6 0x401888ef0002)) (q (w 0x1d41b040298052 0xfcc1e940318726 0x24344858397156a 0x48c07e83d280bb) (w 0x2a203ac12b024e 0xb0c05c40938816 0x78c18780a3059a 0x211204cc28f141a))) (q (q (w 0x4ac08d813d1a9e 0x16d448880930132 0xea41cb83a70b5e 0x1e9c48688a7120e) (w 0x44738217051e 0x243c533801b1216 0x38c11840938052 0xd1c18d806104f2)) (q (w 0x18609181270376 0x1840e0860f1abd 0x174c48588a70372 0x6c03d8a470126) (w 0x6e014800111ce 0x2840e0806302a9 0x6e00d8a6680c7 0x299a049c60f0125))))) (q (q (q (q (w 0x6c0f180931abe 0x2caa00dc0290372 0xe7c2bc821704fa 0x2dec14787a7112a) (w 0x97443f8891053e 0xf3408b814e8053 0x13ec27c848707f6 0x2666bf83d08127)) (q (w 0x1d8a04dc0cd14cd 0x285c3ae88ad05ca 0x29625780b08143 0x50c31e85f30d6d) (w 0x321431884bb08b2 0xfec2d8808901c2 0x226c1658a8d099e 0x221c44588951132))) (q (q (w 0x1ec503889110fe 0x2adc3d382770f92 0x22614f8b7b051e 0x12c27d80410529) (w 0x18dc25189a9027a 0x1b464286310c6a 0x133c1fd8a8d09ee 0x222c44a88990596)) (q (w 0x1dc4448887f110e 0xa3c55b807b140e 0x33da025c29f16f6 0x19ac25185af0fca) (w 0x327a036c6551352 0x1dd43f1806d0c6e 0x5841f6812f01f2 0xfec27b84bb190a)))) (q (q (q (w 0x243c08283d10292 0x2adc03d8a07120e 0x135c14f8b7b051e 0x22602580888163) (w 0x1254415809d030d 0xdf40fb40c194ce 0x16f432b82110c8a 0x133c28883fb0bde)) (q (w 0x226444d889d11da 0x224443f88871116 0x1fec3e4807b140e 0x1f40c440cd84ee) (w 0x12ec1fc82b1055a 0x72c42586c10a7e 0x224414584cf05d2 0x227444c825d10fe))) (q (q (w 0x13dc0bc899080fb 0x299c308802881bf 0x19dc00d88870072 0x150c19f40298c1e) (w 0xe6c5c88a6681e3 0x16ac078885d03be 0x1f243fd8029113a 0x6c443888f04ee)) (q (w 0x35fc36c40298c1e 0x89207ec90f1046 0x299c3348d490c32 0x1e9c1458a3f0af2) (w 0x43e14f8b7b051e 0x37c08fc9bd0581 0x128c0a38bba81bf 0x43c31a80730eba)))))))) (q (q (q (q (q (q (q (w 0xe430880df0af2 0xb2c00b828f156e 0x183c03d8a0701fa 0x37e01481d903b6) (w 0x18c42bc86111379 0x7ac29c88bb0c6e 0x37c06389b70582 0x76401c80fd0596)) (q (w 0x1ec503802903b6 0x37e307828f156e 0x1743168021061d 0x33dc64f82171656) (w 0x299c3bb87e30eb6 0x3e40a5890b020a 0x13dc18a850b02f2 0x1b640f784bb0a82))) (q (q (w 0x208c433849902b6 0x114c483890f108a 0x1cbc03d8a070cee 0xa3c55b87a70516) (w 0x128c008405d8caa 0x3740a9804709da 0x5c450e8337016e 0x5c5338611021a)) (q (w 0x4160e8811e8023 0x18dc0f585391175 0x15e40878631044e 0x440638611020a) (w 0xe406f805d0596 0xa40ea81db03b2 0x46307828f156e 0x219a02ec5ef01e1)))) (q (q (q (w 0x243c4898823018a 0x285c02e8762818b 0x31e00b8047072a 0x1b641218543106d) (w 0x31c27b82c103d6 0x9dc3fd807b140e 0x10fc27b8394818f 0x1cc43c89790eba)) (q (w 0x20da039c017018e 0x25e202ec49900ba 0x454121805d0222 0x443fd80c500e6) (w 0x764307803904ee 0x4601481d503b6 0x125412e8025062d 0x2414459886f14ce))) (q (q (w 0x76c0ea8011128e 0x4630780390052 0x224444d813307a9 0x174c2eb888b1132) (w 0x15c29040298cee 0x18d202bc0a51492 0x6ac3cf84d90416 0x4f404984fb0212)) (q (w 0x1504014834d00ae 0x13dc44881dd10ba 0x1f2403d8a070ee2 0x14e41478ab704ee) (w 0x133c2eb82e90976 0x174c00d888b1132 0x3dc5c883988053 0x2264448819d03be))))) (q (q (q (q (w 0x2c2c175864680af 0x13cc251811306d2 0x6ac3f183c709da 0x15c42e854101f2) (w 0x13dc13b82cb1122 0xa2c397807b0ee2 0x226426782e90976 0x142c286813d14ce)) (q (w 0x19dc014883b09fe 0x133c44382cb0bae 0x174c00d888b1132 0xec18d83d68053) (w 0x6ac5338b9101aa 0x206427f850b0eb6 0x14fc0ef883b02ba 0xa444e802b1002))) (q (q (w 0x1dc436788910ba6 0x9dc3e4807b140e 0x133c2eb82e90976 0x6c445888f1132) (w 0x9401f40298022 0x7840ee885d14ce 0x28fc443887f1122 0x4401480390516)) (q (w 0x97407640258036 0x2fd42898a671746 0x224012810101ca 0x226426784f7110e) (w 0x175c17485391116 0xe400d8011111e 0xc8c08c40258052 0x93c33985930e0e)))) (q (q (q (w 0x16bc11c804b1076 0x1f442588010a7e 0x9444e88ed019a 0x1cbc3e480290072) (w 0x9dc17484f7140e 0xb2c267807b0516 0x223c44588990bae 0x4400d8891110e)) (q (w 0x166c19287b8804b 0x128c1b486350c8e 0x3e41e387e309de 0x216411d850b0356) (w 0x5044c8838701ea 0x265416585410c1a 0x35f407e8699136e 0x281c3b886770ba6))) (q (q (w 0x1f24145872f00f6 0x14e41478ab704ee 0xb0427b82e90976 0x333c45440298532) (w 0x15040d58047078e 0x219c17983870a16 0x174c4838901108a 0xee27b84bb0a72)) (q (w 0x44c0a38a83061d 0xda431b816c807f 0x299c01f84f10946 0x1834145872f008e) (w 0x24c082404b870e 0x12c09e89bb044e 0x9dc3e48a070ba6 0xb2c30684f70a72)))))) (q (q (q (q (q (w 0x1ec3b880290076 0x76c14c82e90582 0x4401281d903aa 0x40c1728d8c8053) (w 0x13cc1ee84468077 0x299c01f80a10106 0xe1c01d860d008e 0x1cbc29c8d931b2a)) (q (w 0x45414582e909ee 0xa413082cb003e 0x76c14c81d503b2 0x26a014c011004a) (w 0x28fc0ed80010c1a 0xa44a789270516 0xc02014c011004a 0xb2c533810d034a))) (q (q (w 0x76404c8699007f 0xba4160803903aa 0x940ed82990052 0xfc435404b8022) (w 0xba401c81d51202 0x940ed82990052 0x2c4179403f8022 0x17641c1853280af)) (q (w 0x52c3ad87b3082a 0x21d442985410a16 0x1dc40b58579050a 0x14e41478ab700f6) (w 0xba402b82cb0976 0x9dc3e481170582 0x299c07d806e80af 0xa2c51f807b0ee2)))) (q (q (q (w 0xc4202ec2770f92 0x299c12e8301169e 0x15c02e806f8596 0x14e401c81d503b2) (w 0x76c14c802905d2 0xfc0258011004a 0xfc037890e807f 0xa417485390072)) (q (w 0x4401281db0532 0x5841dd8ada807f 0x21d43f285790b5e 0x18dc036404b90fa) (w 0x15e407c86310fc6 0x150442d896f0a16 0xa3c55b804b07fa 0xec08a84f70976))) (q (q (w 0xba46c982c11b2a 0x93c19286b68097 0x4dc42d8837056a 0x19cc2d787e5017e) (w 0x2c2c18783230466 0x2840c987cd0226 0xec023804b0a9e 0x3654165814102ea)) (q (w 0xfc13081151b26 0x76417482c109ee 0x940ed829903aa 0x1cbc03d87710072) (w 0x4413b87c90516 0x304493403b8052 0x940ed80290076 0x13dc19e40118022))))) (q (q (q (q (w 0x7c0e983aa804b 0x128c56a83608053 0xee1478ab70c6a 0x205c25f824510d5) (w 0x36342a18330807f 0x1ada01fc01f007e 0x15412a86c100ce 0x1ec01e828b049e)) (q (w 0x16d415982c10156 0x183447a88f9017a 0x183c4758489013a 0x23c445188e714ce) (w 0x20840ea886511de 0x22140ec884303b6 0x4400088f70036 0x11c1ca80328097))) (q (q (w 0x72418b80150b32 0x1b6415981ef09ee 0x299c47c8bbf04a2 0x5c13b878f0f92) (w 0x210c0ed882111de 0x23d400d888503b2 0x12c2e980010022 0x5427f810a808f)) (q (w 0xb413b81790f1e 0x20840ea88ef008e 0x22140ec884303b6 0xb600080110036) (w 0x28fc533809d1a4d 0x12c47380010516 0x76c410802d11d6 0x4008801b110a)))) (q (q (q (w 0x16242c186308023 0xb610b830e8037 0x20da023c0c312d5 0x364b78935001a) (w 0x24d2025c5c502bd 0x156493886b087e 0x1cea02bc3530021 0x3ac42b405d935a)) (q (w 0x1b6205889c80cf 0x42037c2d70021 0x9ac00840738712 0x20e136801080fb) (w 0x42044c1990021 0x62c0084093832e 0x26e0ca80108133 0x4204ec36b0021))) (q (q (w 0xdc400840a186de 0x2ae1b68010814b 0x42058c3730021 0xe2c00840bd871e) (w 0x3061b18010817f 0x42061c2690021 0x1fe400840c586ce 0x3362ea8010818f)) (q (w 0x4206accc10021 0x2d9400840df879e 0x3ae692801081cb 0x42076cbff0021) (w 0x298400840f18802 0x3de3e5801081eb 0x4207cc4a10021 0x1f8400840fb979e))))))) (q (q (q (q (q (q (w 0x406569801081fb 0x42081cb850021 0x16e400841058fd2 0x43602b81808217) (w 0x42087c6970021 0x2d14008411195ae 0x4663878010822f 0x4208fcc610021)) (q (w 0x33c00841259882 0x4be1d98010819f 0x42099c3210021 0xcec00841379a2a) (w 0x4fe6598010827b 0x4208ec11d0021 0xdc008414194be 0x12602b8048806f))) (q (q (w 0x420a1cd170021 0xaf40084045808a 0x465ab8010828b 0x18d202bc05700c1) (w 0x48c06c80db0346 0x23d420588fc80c3 0x3ac02e809c81b3 0x276120816e80bb)) (q (w 0x1b644a806d112d 0x36e65783e705b9 0x36647b80d911f1 0x23e2036c06d1131) (w 0x23ec47b88fd031a 0x70400c82b88293 0x19fa00cc07b148e 0xaa45c886ab02d2)))) (q (q (q (w 0xabc4ce80ff007a 0x197c04580f6807b 0x13c45d4860f0192 0x13c07780070016) (w 0x22e0a0803705ba 0x81a07bc0170221 0xbc5f4414b836a 0x32c09485330522)) (q (w 0xb740f881250086 0x78415d85e90106 0x94c045860f007a 0x10e03e815114ce) (w 0x26dc0698023012d 0x7840218011002a 0x299c30785e9007a 0x78433f402384a6))) (q (q (w 0x7fc19183510612 0x5a40648273075a 0x30416e839d0016 0x283455b80f7057e) (w 0x1b4157828f133a 0x299c011861301b2 0x2132011c08b04a6 0x8f40f58055015a)) (q (w 0xee429c859d09ee 0x14dc0948533166a 0xaec1d681050bd2 0x183c01e81df03c2) (w 0x299c03e81510696 0x8e011808b04a6 0x3945da813b0029 0x13c0778323187a))))) (q (q (q (q (w 0x44408782bf05ba 0x1b406c801704e6 0xa3c506808b04a6 0x8e01186130046) (w 0x78406989b70039 0x2c40778ba9002a 0x76307813f000e 0x3c29c87d10019)) (q (w 0x1dc407f808701ca 0x2ea400a801d00f6 0xdd4003804f01de 0x46409f80b10c1e) (w 0x3601180f514ce 0x9c4618d8d03d5 0x78413b87fb0072 0xdd406380e50a72))) (q (q (w 0x4641478ab7073a 0x4fc00680f5057e 0x20d2007c0230162 0x7644d896d00d6) (w 0x25bc4ba87331a91 0x1f4429c80e4804f 0xe74007801d004e 0xdd406382bf0292)) (q (w 0x3d408c813f0162 0x2adc15789c10046 0x36533800d051e 0x192007c02711f9) (w 0x60c3368be30b96 0x4d4027834b01ca 0x35408c813f0162 0x25bc069802c803b)))) (q (q (q (w 0x2ed4461813b11fa 0x2894013c08701ca 0x9dc3fd81e10006 0x31c1ba828f141a) (w 0xb6079809c8007 0xb401380d303f5 0x2ed429c81830276 0x1fec03d8a4701ca)) (q (w 0x299c1478a0d04ee 0xd2c001800706ea 0x31c15f80e901de 0x46409f80b1026a) (w 0x3400e80f501f6 0xeb2001ca670046 0x159a006c34b0576 0x15c0e0401d8166))) (q (q (w 0x1ec523810703c6 0xc22011c2af133a 0x7da013c2c3064e 0x352407180e10b0a) (w 0x49c12f82570af2 0x41c1a3802300c2 0xabc4e0899d03c6 0x283410b8027156e)) (q (w 0x1dd42554023851e 0x12d41fc85bf0f5a 0xc1c39a812106d2 0x9dc3f5820f060a) (w 0x8e4090402d8c72 0xa9c15480b90656 0x1e2013c02d004e 0xd8402085f500be)))))) (q (q (q (q (q (w 0xb605c83470726 0x40a01ec0bf0155 0x318c4eb40418bca 0x15e157899d0087) (w 0x16ec25b84390211 0x4b40b184810f3e 0x18c415685f90416 0x1f2431c8afd02ce)) (q (w 0x2adc00d8a0d04ee 0x824127405f851e 0x21d43ff843f0732 0x77c15588531296) (w 0x17c4b689db03c2 0x25ac4b78169105e 0x9dc17080571172 0xabc4ce807b148e))) (q (q (w 0xa3c55b801b00e6 0x10c44a40138026 0xbdc0f980410026 0x94c04182bf00de) (w 0x1cc0a181010156 0x299c157899d0006 0x94c0a140138ba6 0x17e404883328037)) (q (w 0x1c425a82070bee 0x16c457e89b90ffa 0x23c445188fb1a22 0xbdc02088fd0cde) (w 0x4040558253057e 0x1f2417080730286 0x267413b87fb0fd6 0x8f41478ab7055e)))) (q (q (q (w 0xc00988f511f2 0xbdc6aa401394ce 0xe2020c205028a 0xe9c42c40438816) (w 0x46c6ae803903c2 0xafc037830f01b6 0x3c0218253014a 0xa3c50682af1382)) (q (w 0x3e10b804100e6 0x38416680a30059 0x11c4b8839d0046 0x23044ae897712f2) (w 0xabc4e082e1001e 0x3e020828f156e 0x17bc1578b6d1681 0x25bc4b484510a72))) (q (q (w 0x6c13b87fb12d6 0x3e020800f12da 0x276c155801b13ad 0xb44127401b80e6) (w 0xe644fc805b02e6 0x252c43a87ff087e 0x25544b5896f10a6 0x7840ef801b1172)) (q (w 0x3c4ed82ab1aba 0x291c13b80730082 0x3e157899d00f6 0x226a011c3f300e9) (w 0x225c10b83a70036 0x267400788951132 0x282007c2af1382 0x1cc02080d904a6))))) (q (q (q (q (w 0xc5338013001e 0x3e10b83168007 0x4e157899d0549 0x214a00dc07313b5) (w 0x22016c82f03c2 0x1cc4ed80098c1e 0x2a141f880748087 0x1b4449988ab0ffa)) (q (w 0x85c021860f0102 0xabc4e0811b005a 0x27c15c89ab00b2 0x5c403d8a470382) (w 0x1641168a670006 0x10e533800302e2 0x276c15580090635 0x140c0a5400980e6))) (q (q (w 0xcac3fe83f1111e 0x2b8c01a85b1150a 0x226410b80091136 0x224444a8885113a) (w 0x1fec4e0804310fe 0x9dc15787c90fd6 0x2122004c2e114ce 0x183c03f404383c2)) (q (w 0x26ac15c80590236 0xc0b8807b148e 0x164116805794ce 0x16e533800302e2) (w 0x78444d8b1d0069 0x3c0a88b91001a 0x225412980c500fa 0x3e13b87eb1132)))) (q (q (q (w 0x221400781050231 0xc533800900b6 0x3e04780128013 0xaac12980db0215) (w 0x3aa01ac2a70552 0x85c1a3803504a6 0x37c2894035817a 0x226c29c8045001a)) (q (w 0x2264447808507f6 0x3fc44581e11076 0x281c4ce80350c1e 0x15c44a807b055e) (w 0x2600480bd14ce 0x299c44281710119 0xb2004c0090006 0x291c15c811b1356))) (q (q (w 0x360b88a6700f6 0x352416285b300e9 0xd610b88311036 0x216c42680251071) (w 0x961f181e109e6 0x35241f981e500e9 0xabc4e0878b0066 0x2240338035004a)) (q (w 0x270450380990126 0x44c4d58059055e 0x70404f82b90236 0x1ec523879d002a) (w 0x8c2cf402582e2 0x270446080471656 0x32019c217055e 0x299c0018009004a))))))))) (q (q (q (q (q (q (w 0x352401182c4804b 0x85c012892f1156 0x16415789c1001a 0x291c0e0809f0572) (w 0xc0b8800900f6 0x8440d8400d94ce 0x281c18d8621111e 0x85c16283f300f6)) (q (w 0x2244036825703ee 0x2adc44e8a8d1302 0x22642da887f051e 0xabc4e088971a92) (w 0x299c00688950012 0xa7416c847a8047 0x2fec20a8023011e 0xabc5b6889900da))) (q (q (w 0xb141e3889d151a 0x225410b8009112e 0x8a012ca67001a 0x944458899009a) (w 0x227454682af16da 0x85c0048897058a 0x36533800d112a 0x20f4011c0a90589)) (q (w 0x7841298855109e 0xcc02080350232 0x19dc15789c1017a 0xb410b809f0236) (w 0x26ac02c81c10236 0xa2c4ea81710572 0x47402e402594ce 0x85c0118253017a)))) (q (q (q (w 0x225443f8891112e 0xc0068677004a 0xc2006c00914ce 0x2f4020811904a6) (w 0x16447b88f50346 0xae403080d10eca 0x70404f828f156e 0x64451828b13aa)) (q (w 0x5c4533800d110a 0x168a00cc0090006 0xa74096841500a6 0x3642f78bfb0542) (w 0x1e9c13b87c911f2 0x68c14f8b7b051e 0x23f404788f711ea 0x1640e088eb0032))) (q (q (w 0xa2c4ea800d110a 0x299c001800902e2 0xafc0b881408007 0xc8c08d830b037e) (w 0x1240f083ad1092 0x10407f89d50e5e 0x29c05e86110516 0x4e2004c00314ce)) (q (w 0x50400e804f0096 0x5c405e804101ea 0x275409581c1002a 0x240fa828b03c6) (w 0x2d407640098006 0x12c15580fd035a 0x464129801d0026 0xc01b80bd0082))))) (q (q (q (q (w 0x3b2006ca6703ea 0xfec07e8539035a 0x4644478049003a 0x1e3c44580bd0082) (w 0x22640068a6704ee 0x2600186110012 0x2400686111485 0xc306800314ce)) (q (w 0x3630680028013 0x6c06d803d02a1 0x3c412980130556 0x5c425e8019819e) (w 0x3403d8a470382 0x6e53380030012 0x8241fe848d049d 0x21ac03480550ffe))) (q (q (w 0x24d40f081df1092 0x29c04089291156 0x2400d80ff0146 0x6e533807b148e) (w 0x112413a841908c5 0xda431e863b0d6e 0xac415683070076 0x94c25180130552)) (q (w 0x33c02880f1176a 0x28fc083807b0ee2 0x216c0898a670516 0x25d44b2897912f6) (w 0x76093811b0246 0x291c17280630219 0x2542011c07b0ee2 0x128c154830715fa)))) (q (q (q (w 0x1440788bb504a6 0x2adc1458a3f019e 0x21340898a67051e 0x28fc08380230236) (w 0x78c09381230516 0x1ec52381c102e2 0x2cdc013402594ce 0x944ae897112ee)) (q (w 0x9dc3f5872f003a 0x48c1458a3f0b26 0x29ac00a81e3024e 0x1ec52381c102e2) (w 0x774435401d94ce 0x212424081a1034a 0x24d469e86d11266 0x78c0e0811b003a))) (q (q (w 0x9dc3fd807b148e 0x6940ef886a803b 0x10a012ca6701fe 0x3fc01282b90236) (w 0x9dc3fd86d10342 0x24d44998d3d0902 0xc00d801d014e 0x6e533800d0012)) (q (w 0x26442e82e5111d 0x226400184bd0032 0x299c004889d1116 0xac20a81168033) (w 0x1dc444785d702aa 0x14e4445889900f6 0x226400c8ae3012a 0x2444e800d112e)))))) (q (q (q (q (q (w 0x77c015400d8036 0x3fc004888f0bae 0x1844533801b001a 0x45c432400d8006) (w 0xfec2a184150a72 0x663cd877302aa 0x8c3b880210b59 0x234c0e080d700f6)) (q (w 0x228c515801913aa 0x23bc47c8a6711d6 0x22145338a4311fa 0xc3088009001a) (w 0x30c4d240038002 0x360f8813e8013 0x28409e8253001d 0x44416f813e801f))) (q (q (w 0x3200dc0070033 0xc09780bb143e 0x75c05d8d1a803b 0x4bc006400b8016) (w 0x6a408840218006 0x76c00e4023802e 0x39a00ec0010006 0xc0ea81db0052)) (q (w 0x18340008015006e 0xc010800b003a 0xb740a0400b8002 0x8d200ec0010082) (w 0x1f244a78953092a 0x76c14c827705d2 0x3403b811f0a72 0xe4000800301e2)))) (q (q (q (w 0x3200ec00b003a 0x2600080f10012 0x2e00580cf0039 0x33400f84950025) (w 0x23c01784f701ba 0x357416e400d94ce 0x2f40a080f9075a 0x3401f401d8002)) (q (w 0x4c03d8495140e 0x94c0ea80af003a 0x18342be808f027e 0x1400c8147039e) (w 0x2c0ec8a67000e 0x39a006c0010006 0xdc14c860d022a 0x340ea8001002a))) (q (q (w 0x6400181db03b2 0x40058005000e 0x42002c0030136 0x2dc0008021084e) (w 0x1582003c003000a 0x7c401d800f0af2 0x3d41298a67002e 0x2f40ed8141057e)) (q (w 0x2e01c80050006 0x155c23a8d2109dd 0x31c0998011176a 0x75408881f3039e) (w 0x2c05b80170046 0xc05b80070c22 0x1e001809b000a 0x4c2005c60f0009))))) (q (q (w 0x22006c0010366 0x4da004c0070016 0x8c06381cf08ee 0xc00480050016) (w 0xc005800d0036 0x26c00380050002 0x6 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h31 h55 h57 h59 h61 h80 h87 h95 h96 h97 h109 h111 h112 h119 h120 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2514688 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3877,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z907 82),(R u98 Z1827 98),Z2787⟩,⟨⟨(R Z270 u2 2),Z3962,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1089 18),Z2014,(R Z3199 u61 61)⟩,⟨⟨Z471,Z4053,Z471,Z471⟩,Z1337,Z2233,Z3496⟩,⟨(R Z643 u45 45),Z1519,Z2541,Z3721⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3901,(R u1 Z103 1),(R u1 Z103 1)⟩,Z951,(R u109 Z1886 109),Z2878⟩,⟨⟨Z315,(R Z3982 u87 87),Z315,Z315⟩,Z1141,(R (R Z2063 u112 112) u120 120),(R u63 Z3267 63)⟩,⟨⟨Z522,(R Z4095 u120 120),Z522,Z522⟩,(R (R Z1393 u95 95) u123 123),(R Z2271 u112 112),Z3559⟩,⟨Z679,(R u96 Z1542 96),(R (R Z2619 u55 55) u59 59),Z3774⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z3922 u87 87),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z998 82),(R u34 Z1924 34),(R u57 Z2972 57)⟩,⟨⟨Z360,(R Z4009 u120 120),Z360,Z360⟩,Z1236,(R u34 Z2137 34),Z3339⟩,⟨⟨Z551,(R Z4120 u120 120),Z551,Z551⟩,Z1429,Z2344,Z3595⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z1740 98),Z2671,Z3813⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3942,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1043,(R Z1979 u55 55),(R Z3096 u59 59)⟩,⟨⟨(R u1 Z426 1),(R (R Z4030 u87 87) u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1288,(R Z2195 u59 59),Z3445⟩,⟨⟨(R Z590 u16 16),Z4149,(R Z590 u16 16),(R Z590 u16 16)⟩,(R (R Z1473 u31 31) u61 61),(R u63 Z2401 63),Z3661⟩,⟨(R u96 (R u80 Z820 80) 96),Z1789,(R (R Z2726 u55 55) u61 61),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z914 82),(R u98 Z1837 98),(R Z2802 u120 120)⟩,⟨⟨(R Z296 u66 66),Z3967,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1107 82),Z2020,Z3221⟩,⟨⟨Z486,Z4058,Z486,Z486⟩,(R (R Z1363 u31 31) u59 59),Z2240,Z3517⟩,⟨(R u109 Z653 109),(R u96 Z1527 96),(R u34 (R u18 Z2561 18) 34),Z3749⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3907,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z965 u87 87),(R u109 Z1893 109),(R Z2884 u55 55)⟩,⟨⟨Z322,Z3986,Z322,Z322⟩,(R (R Z1155 u31 31) u55 55),(R u57 Z2080 57),Z3317⟩,⟨⟨Z530,Z4106,Z530,Z530⟩,Z1402,(R u109 Z2311 109),Z3575⟩,⟨(R Z693 u16 16),(R u96 (R u80 Z1646 80) 96),Z2630,Z3789⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3928,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1009 82),(R u98 Z1942 98),Z3003⟩,⟨⟨(R u80 Z393 80),Z4015,(R u80 Z393 80),(R u80 Z393 80)⟩,Z1247,(R u98 Z2152 98),Z3375⟩,⟨⟨Z557,(R Z4134 u112 112),Z557,Z557⟩,(R u96 Z1437 96),(R u109 Z2361 109),Z3613⟩,⟨(R u80 Z752 80),Z1752,Z2683,Z3826⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3947,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1057,Z1985,Z3117⟩,⟨⟨(R u65 Z440 65),Z4036,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1299 18),Z2205,Z3458⟩,⟨⟨(R u80 Z604 80),Z4153,(R u80 Z604 80),(R u80 Z604 80)⟩,Z1490,Z2446,Z3680⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1795 u97 97),(R u119 Z2742 119),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3885,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z924,(R u98 Z1841 98),(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨Z303,Z3973,Z303,Z303⟩,(R u82 Z1114 82),Z2027,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R Z511 u66 66),Z4063,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1369,Z2247,Z3536⟩,⟨Z658,Z1533,(R u98 (R u82 Z2587 82) 98),Z3759⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3913,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z971 18),(R u34 Z1906 34),(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨Z333,Z3996,Z333,Z333⟩,Z1189,(R (R Z2114 u97 97) u121 121),Z3323⟩,⟨⟨Z541,(R Z4110 u120 120),Z541,Z541⟩,Z1414,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3581⟩,⟨(R u80 Z701 80),(R u34 (R u1 Z1666 1) 34),Z2652,Z3799⟩⟩,⟨⟨⟨Z194,Z3933,Z194,Z194⟩,Z1021,Z1955,(R Z3015 u121 121)⟩,⟨⟨Z406,(R Z4020 u87 87),Z406,Z406⟩,Z1256,(R u98 Z2160 98),Z3399⟩,⟨⟨Z561,(R Z4139 u112 112),Z561,Z561⟩,Z1444,(R u109 Z2365 109),Z3635⟩,⟨(R u80 Z804 80),Z1765,(R Z2699 u120 120),Z3830⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3953,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1071 u87 87),(R u119 Z1994 119),(R Z3121 u123 123)⟩,⟨⟨(R u65 Z447 65),Z4042,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1316 82),(R (R Z2219 u111 111) u123 123),Z3464⟩,⟨⟨Z618,(R Z4158 u120 120),Z618,Z618⟩,(R Z1498 u125 125),(R Z2459 u16 16),Z3686⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1801 34),Z2756,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3897,(R u1 Z99 1),(R u1 Z99 1)⟩,Z936,Z1868,Z2872⟩,⟨⟨Z308,(R Z3977 u120 120),Z308,Z308⟩,(R u82 Z1121 82),Z2031,(R u63 Z3235 63)⟩,⟨⟨Z517,(R Z4085 u112 112),Z517,Z517⟩,(R Z1388 u95 95),Z2258,Z3542⟩,⟨(R u109 Z664 109),(R u96 Z1538 96),Z2604,Z3763⟩⟩,⟨⟨⟨Z141,Z3918,Z141,Z141⟩,(R u18 Z983 18),(R u34 Z1916 34),(R u57 Z2966 57)⟩,⟨⟨(R Z347 u87 87),Z4005,(R Z347 u87 87),(R Z347 u87 87)⟩,(R u96 Z1222 96),(R u34 Z2125 34),Z3331⟩,⟨⟨Z546,Z4116,Z546,Z546⟩,Z1424,Z2329,Z3589⟩,⟨Z724,(R u98 Z1735 98),Z2656,Z3805⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3938,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1032,Z1969,Z3091⟩,⟨⟨(R u1 Z420 1),(R Z4026 u87 87),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1273,Z2172,Z3428⟩,⟨⟨Z565,Z4143,Z565,Z565⟩,Z1464,(R u63 Z2388 63),Z3642⟩,⟨(R u96 (R u80 Z809 80) 96),Z1777,Z2719,Z3835⟩⟩,⟨⟨⟨Z244,(R Z3957 u120 120),Z244,Z244⟩,(R u18 Z1077 18),(R u119 Z2003 119),Z3194⟩,⟨⟨Z455,(R Z4046 u120 120),Z455,Z455⟩,(R u82 Z1325 82),Z2224,Z3489⟩,⟨⟨Z624,(R Z4164 u120 120),Z624,Z624⟩,Z1507,(R u57 Z2499 57),Z3704⟩,⟨(R u82 Z901 82),(R u34 Z1813 34),Z2768,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3878,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z909 82),(R u98 Z1828 98),Z2788⟩,⟨⟨(R Z272 u2 2),(R Z3963 u87 87),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1094 18),Z2016,(R Z3200 u61 61)⟩,⟨⟨Z472,Z4054,Z472,Z472⟩,Z1341,Z2235,Z3500⟩,⟨(R u109 Z648 109),Z1520,(R u34 (R u18 Z2551 18) 34),Z3722⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3902,(R u1 Z104 1),(R u1 Z104 1)⟩,Z952,(R u109 Z1887 109),(R Z2880 u55 55)⟩,⟨⟨Z317,Z3983,Z317,Z317⟩,(R (R Z1151 u31 31) u55 55),Z2064,(R u63 Z3269 63)⟩,⟨⟨Z524,Z4099,Z524,Z524⟩,Z1394,(R Z2275 u112 112),Z3566⟩,⟨Z680,Z1546,(R (R Z2620 u55 55) u59 59),Z3784⟩⟩,⟨⟨⟨Z173,Z3923,Z173,Z173⟩,(R u82 Z999 82),(R u98 Z1936 98),(R u57 Z2975 57)⟩,⟨⟨(R Z377 u16 16),(R Z4010 u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u57 Z1239 57),(R u98 Z2145 98),Z3341⟩,⟨⟨Z554,Z4122,Z554,Z554⟩,Z1430,Z2345,Z3596⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 Z1742 98),Z2673,Z3816⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3943 u87 87),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1044,(R Z1982 u55 55),Z3111⟩,⟨⟨Z429,(R Z4032 u87 87),Z429,Z429⟩,(R u18 Z1290 18),(R Z2196 u59 59),Z3452⟩,⟨⟨(R Z591 u16 16),Z4150,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1478,(R u63 Z2402 63),Z3663⟩,⟨(R (R u80 Z825 80) u112 112),Z1790,(R u119 Z2729 119),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1838 98),(R Z2805 u120 120)⟩,⟨⟨(R Z298 u66 66),Z3969,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1108 82),Z2021,Z3222⟩,⟨⟨(R Z507 u66 66),Z4059,(R Z507 u66 66),(R Z507 u66 66)⟩,(R (R Z1364 u31 31) u59 59),Z2241,Z3519⟩,⟨(R u109 Z654 109),(R u96 Z1528 96),(R u98 (R u82 Z2577 82) 98),Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3909 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z966 u87 87),(R u109 Z1898 109),(R u57 Z2921 57)⟩,⟨⟨Z328,Z3993,Z328,Z328⟩,Z1182,(R Z2086 u45 45),Z3318⟩,⟨⟨Z531,Z4107,Z531,Z531⟩,Z1403,(R u109 Z2320 109),Z3577⟩,⟨(R Z694 u16 16),(R u96 (R u80 Z1649 80) 96),(R u119 Z2639 119),Z3792⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3929,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1010 82),(R u98 Z1943 98),Z3004⟩,⟨⟨(R u80 Z397 80),Z4016,(R u80 Z397 80),(R u80 Z397 80)⟩,(R u57 Z1248 57),(R u98 Z2154 98),Z3390⟩,⟨⟨Z558,(R Z4135 u112 112),Z558,Z558⟩,(R u96 Z1438 96),(R u109 Z2362 109),Z3620⟩,⟨(R u80 Z755 80),Z1754,Z2693,Z3827⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3949,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1058,(R u119 Z1987 119),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4038,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1303 18),Z2211,Z3460⟩,⟨⟨(R u80 Z610 80),(R Z4154 u120 120),(R u80 Z610 80),(R u80 Z610 80)⟩,(R (R Z1495 u95 95) u125 125),Z2456,Z3682⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1796 u97 97),(R Z2751 u125 125),Z3858⟩⟩⟩,⟨⟨⟨⟨Z88,Z3886,Z88,Z88⟩,Z926,Z1850,(R (R u119 (R Z2855 u87 87) 119) u120 120)⟩,⟨⟨Z305,Z3974,Z305,Z305⟩,(R u82 Z1115 82),Z2028,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z512,Z4064,Z512,Z512⟩,Z1370,Z2252,Z3538⟩,⟨(R u109 Z659 109),Z1534,Z2594,Z3760⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3914 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z972 18),(R u34 Z1910 34),(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨Z335,(R Z3999 u112 112),Z335,Z335⟩,Z1192,Z2117,Z3325⟩,⟨⟨Z542,Z4112,Z542,Z542⟩,(R Z1415 u32 32),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3582⟩,⟨(R u80 Z713 80),(R u34 (R u1 Z1668 1) 34),Z2653,Z3800⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3934,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1023,Z1958,(R Z3016 u121 121)⟩,⟨⟨(R u1 Z408 1),(R Z4022 u87 87),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1262,(R u98 Z2161 98),Z3408⟩,⟨⟨Z562,(R Z4140 u112 112),Z562,Z562⟩,Z1447,Z2374,Z3637⟩,⟨(R u80 Z805 80),Z1768,Z2700,Z3831⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3954,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1072 u87 87),(R u119 Z1996 119),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4043,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1319 82),(R (R Z2221 u111 111) u123 123),Z3465⟩,⟨⟨Z619,Z4160,Z619,Z619⟩,(R (R Z1499 u95 95) u125 125),(R Z2460 u16 16),Z3688⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1802 34),Z2757,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3898,(R u1 Z100 1),(R u1 Z100 1)⟩,Z937,(R Z1874 u45 45),Z2874⟩,⟨⟨Z309,Z3979,Z309,Z309⟩,Z1130,Z2041,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z518,Z4088,Z518,Z518⟩,(R (R Z1389 u95 95) u123 123),Z2259,Z3543⟩,⟨Z665,(R u96 Z1539 96),Z2610,Z3764⟩⟩,⟨⟨⟨Z146,Z3919,Z146,Z146⟩,(R u18 Z985 18),(R u34 Z1917 34),(R u57 Z2968 57)⟩,⟨⟨(R Z349 u87 87),Z4006,(R Z349 u87 87),(R Z349 u87 87)⟩,(R u96 Z1225 96),(R u34 Z2128 34),Z3333⟩,⟨⟨Z547,Z4117,Z547,Z547⟩,(R u96 Z1425 96),Z2341,Z3591⟩,⟨Z735,(R u98 Z1736 98),Z2664,Z3806⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3939,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1037,Z1971,(R Z3092 u59 59)⟩,⟨⟨(R u1 Z421 1),(R Z4027 u87 87),(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1283 u121 121),Z2179,Z3434⟩,⟨⟨Z574,Z4144,Z574,Z574⟩,(R (R Z1469 u31 31) u61 61),(R u63 Z2390 63),Z3644⟩,⟨(R u96 (R u80 Z811 80) 96),Z1780,(R (R Z2721 u55 55) u61 61),Z3837⟩⟩,⟨⟨⟨Z247,Z3959,Z247,Z247⟩,(R u18 Z1081 18),(R Z2006 u111 111),Z3195⟩,⟨⟨Z459,Z4048,Z459,Z459⟩,(R u82 Z1329 82),Z2228,Z3491⟩,⟨⟨Z626,Z4167,Z626,Z626⟩,Z1508,Z2511,Z3706⟩,⟨(R u82 Z902 82),(R u34 Z1814 34),Z2776,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z910 82),(R u98 Z1829 98),Z2799⟩,⟨⟨Z276,Z3964,Z276,Z276⟩,(R u18 Z1095 18),Z2017,(R Z3201 u61 61)⟩,⟨⟨Z478,(R Z4056 u112 112),Z478,Z478⟩,Z1349,Z2236,Z3505⟩,⟨(R u109 Z651 109),(R Z1521 u32 32),(R u34 (R u18 Z2557 18) 34),Z3726⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3904,(R u65 Z116 65),(R u65 Z116 65)⟩,Z963,Z1888,(R Z2881 u55 55)⟩,⟨⟨Z318,Z3984,Z318,Z318⟩,(R (R Z1153 u31 31) u55 55),(R u57 Z2067 57),(R u63 Z3270 63)⟩,⟨⟨Z525,Z4103,Z525,Z525⟩,Z1397,(R u109 Z2307 109),Z3572⟩,⟨Z681,Z1551,(R u119 Z2626 119),Z3786⟩⟩,⟨⟨⟨Z174,Z3924,Z174,Z174⟩,(R u82 Z1000 82),(R u98 Z1937 98),Z2978⟩,⟨⟨(R Z378 u16 16),Z4013,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u57 Z1242 57),(R u98 Z2148 98),Z3351⟩,⟨⟨Z555,Z4123,Z555,Z555⟩,(R u96 Z1432 96),Z2349,Z3602⟩,⟨(R Z750 u31 31),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2681,Z3817⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3944,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1046,(R Z1983 u55 55),Z3112⟩,⟨⟨(R u65 Z434 65),(R Z4033 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1293 18),Z2198,Z3454⟩,⟨⟨(R u80 Z597 80),Z4151,(R u80 Z597 80),(R u80 Z597 80)⟩,Z1479,(R Z2404 u45 45),Z3665⟩,⟨Z830,Z1792,(R u119 Z2730 119),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3883,(R u65 Z29 65),(R u65 Z29 65)⟩,Z917,(R u98 Z1839 98),(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨(R Z299 u66 66),Z3970,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z1109 82),Z2025,Z3223⟩,⟨⟨(R Z509 u66 66),Z4060,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1366 u31 31) u59 59),Z2242,Z3524⟩,⟨Z656,(R u96 Z1529 96),(R u98 (R u82 Z2583 82) 98),Z3757⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3910,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z969 u87 87),(R Z1901 u97 97),(R u57 Z2922 57)⟩,⟨⟨Z330,Z3994,Z330,Z330⟩,Z1186,(R u109 Z2091 109),Z3319⟩,⟨⟨Z534,Z4108,Z534,Z534⟩,Z1404,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3578⟩,⟨(R Z695 u16 16),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z2644 u123 123),Z3793⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3931 u112 112),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1011 82),(R u98 Z1948 98),Z3007⟩,⟨⟨(R u80 Z399 80),(R Z4017 u87 87),(R u80 Z399 80),(R u80 Z399 80)⟩,(R u57 Z1251 57),(R u98 Z2157 98),Z3395⟩,⟨⟨Z559,(R Z4136 u112 112),Z559,Z559⟩,(R u96 Z1439 96),(R u109 Z2363 109),Z3632⟩,⟨Z761,Z1763,(R Z2695 u120 120),Z3828⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3950,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1069,Z1988,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4039,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1306 18),(R (R Z2217 u111 111) u123 123),Z3462⟩,⟨⟨Z611,Z4156,Z611,Z611⟩,(R (R Z1496 u95 95) u125 125),(R Z2457 u16 16),Z3683⟩,⟨(R u18 (R u1 Z840 1) 18),Z1799,Z2753,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3895,(R u1 Z90 1),(R u1 Z90 1)⟩,Z934,Z1852,Z2870⟩,⟨⟨Z306,Z3975,Z306,Z306⟩,(R u82 Z1119 82),Z2029,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z513,Z4079,Z513,Z513⟩,Z1375,Z2253,Z3539⟩,⟨(R u109 Z660 109),Z1535,Z2597,Z3761⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3916,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z973 18),(R u34 Z1911 34),(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z341,(R Z4000 u112 112),Z341,Z341⟩,Z1198,(R u34 Z2119 34),Z3327⟩,⟨⟨Z543,Z4113,Z543,Z543⟩,(R Z1420 u32 32),(R (R u109 Z2327 109) u125 125),Z3585⟩,⟨Z716,(R u34 (R u1 Z1669 1) 34),Z2654,Z3801⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3935,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1025,Z1959,Z3071⟩,⟨⟨(R u1 Z414 1),(R Z4023 u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1264,(R u98 Z2163 98),Z3412⟩,⟨⟨Z563,Z4141,Z563,Z563⟩,Z1453,Z2375,Z3639⟩,⟨(R u96 (R u80 Z806 80) 96),Z1769,Z2706,Z3832⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3955,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1075 u87 87),Z1997,(R Z3123 u128 128)⟩,⟨⟨(R u65 Z450 65),Z4044,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1322 82),(R (R Z2222 u111 111) u123 123),Z3467⟩,⟨⟨Z620,Z4161,Z620,Z620⟩,Z1500,(R Z2461 u16 16),Z3697⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1810 34),Z2762,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3899,(R u1 Z101 1),(R u1 Z101 1)⟩,Z940,(R Z1877 u45 45),Z2875⟩,⟨⟨Z310,Z3980,Z310,Z310⟩,Z1132,Z2044,(R u63 Z3265 63)⟩,⟨⟨Z519,Z4091,Z519,Z519⟩,(R (R Z1390 u95 95) u123 123),Z2265,Z3545⟩,⟨Z671,(R u96 Z1540 96),(R (R Z2615 u55 55) u59 59),Z3765⟩⟩,⟨⟨⟨Z158,Z3920,Z158,Z158⟩,(R u18 Z986 18),(R u34 Z1918 34),(R u57 Z2969 57)⟩,⟨⟨(R Z352 u87 87),Z4007,(R Z352 u87 87),(R Z352 u87 87)⟩,(R (R Z1231 u87 87) u120 120),(R u34 Z2131 34),Z3335⟩,⟨⟨Z548,Z4118,Z548,Z548⟩,(R u96 Z1426 96),Z2342,Z3593⟩,⟨(R (R Z745 u16 16) u31 31),(R u98 Z1737 98),Z2665,Z3809⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3940,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1038,Z1973,(R Z3093 u59 59)⟩,⟨⟨(R u1 Z423 1),(R Z4028 u87 87),(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1285 u121 121),(R Z2191 u59 59),Z3437⟩,⟨⟨Z575,(R Z4145 u120 120),Z575,Z575⟩,(R (R Z1470 u31 31) u61 61),(R u63 Z2392 63),Z3649⟩,⟨(R u96 (R u80 Z815 80) 96),Z1781,(R (R Z2722 u55 55) u61 61),Z3839⟩⟩,⟨⟨⟨Z249,Z3960,Z249,Z249⟩,(R u18 Z1083 18),Z2011,Z3197⟩,⟨⟨Z460,Z4049,Z460,Z460⟩,(R u82 Z1331 82),Z2229,Z3493⟩,⟨Z630,Z1509,(R (R Z2538 u97 97) u121 121),Z3716⟩,⟨(R u82 Z903 82),(R u34 Z1815 34),Z2778,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z912 82),(R u98 Z1836 98),(R Z2800 u120 120)⟩,⟨⟨Z277,Z3965,Z277,Z277⟩,(R u82 Z1103 82),Z2019,Z3220⟩,⟨⟨(R Z483 u2 2),Z4057,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1355,Z2239,Z3506⟩,⟨Z652,(R Z1526 u32 32),(R u34 (R u18 Z2560 18) 34),Z3745⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3906,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z964 u87 87),(R u109 Z1892 109),(R Z2883 u55 55)⟩,⟨⟨Z320,Z3985,Z320,Z320⟩,(R (R Z1154 u31 31) u55 55),(R u57 Z2074 57),(R u63 Z3272 63)⟩,⟨⟨Z529,(R Z4105 u112 112),Z529,Z529⟩,Z1398,(R u109 Z2309 109),Z3574⟩,⟨Z690,(R u96 (R u80 Z1644 80) 96),(R u119 Z2627 119),Z3787⟩⟩,⟨⟨⟨Z186,Z3926,Z186,Z186⟩,(R u82 Z1008 82),(R u98 Z1938 98),Z2991⟩,⟨⟨(R u80 Z387 80),Z4014,(R u80 Z387 80),(R u80 Z387 80)⟩,(R u57 Z1245 57),(R u98 Z2151 98),Z3359⟩,⟨⟨Z556,(R Z4133 u112 112),Z556,Z556⟩,(R u96 Z1433 96),(R Z2354 u45 45),Z3604⟩,⟨(R u80 Z751 80),Z1746,Z2682,Z3823⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3945,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1048,(R Z1984 u55 55),Z3113⟩,⟨⟨(R u65 Z437 65),Z4034,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1297 18),Z2200,Z3456⟩,⟨⟨(R u80 Z598 80),Z4152,(R u80 Z598 80),(R u80 Z598 80)⟩,Z1481,Z2440,Z3670⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1794 u97 97),Z2736,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,Z922,(R u98 Z1840 98),(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨Z300,(R Z3972 u112 112),Z300,Z300⟩,(R u82 Z1113 82),Z2026,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R Z510 u66 66),(R Z4061 u120 120),(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1367 u31 31) u59 59),Z2243,Z3525⟩,⟨(R u109 Z657 109),(R u96 Z1530 96),(R u98 (R u82 Z2586 82) 98),Z3758⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3912,(R u65 Z127 65),(R u65 Z127 65)⟩,Z970,Z1905,(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨Z331,Z3995,Z331,Z331⟩,Z1188,(R u109 Z2103 109),Z3321⟩,⟨⟨Z539,Z4109,Z539,Z539⟩,Z1410,(R (R u109 Z2324 109) u111 111),Z3579⟩,⟨(R Z697 u16 16),(R u34 (R u1 Z1663 1) 34),Z2647,Z3794⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3932,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1012 82),(R u98 Z1949 98),(R Z3013 u121 121)⟩,⟨⟨Z402,(R Z4018 u87 87),Z402,Z402⟩,(R u57 Z1254 57),(R u98 Z2158 98),Z3397⟩,⟨⟨Z560,(R (R Z4137 u112 112) u120 120),Z560,Z560⟩,Z1440,(R u109 Z2364 109),Z3633⟩,⟨(R (R Z776 u95 95) u111 111),Z1764,(R Z2696 u120 120),Z3829⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3952 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1070 u87 87),(R u119 Z1990 119),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u65 Z446 65),(R Z4041 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1311,(R Z2218 u111 111),Z3463⟩,⟨⟨Z615,Z4157,Z615,Z615⟩,(R (R Z1497 u95 95) u125 125),(R Z2458 u16 16),Z3684⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1800 34),Z2755,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3896,(R u1 Z91 1),(R u1 Z91 1)⟩,Z935,Z1855,Z2871⟩,⟨⟨Z307,Z3976,Z307,Z307⟩,(R u82 Z1120 82),Z2030,(R Z3229 u128 128)⟩,⟨⟨Z515,Z4081,Z515,Z515⟩,Z1381,Z2257,Z3540⟩,⟨(R u109 Z663 109),Z1536,Z2598,Z3762⟩⟩,⟨⟨⟨Z139,Z3917,Z139,Z139⟩,(R u18 Z981 18),(R u34 Z1912 34),Z2965⟩,⟨⟨Z344,Z4002,Z344,Z344⟩,(R Z1208 u32 32),(R u34 Z2122 34),Z3328⟩,⟨⟨Z545,(R Z4115 u112 112),Z545,Z545⟩,(R u96 Z1421 96),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3587⟩,⟨Z722,(R u34 (R Z1729 u2 2) 34),Z2655,Z3803⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3936 u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1027,Z1965,Z3085⟩,⟨⟨(R u1 Z417 1),(R (R Z4025 u87 87) u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1267,Z2170,Z3420⟩,⟨⟨Z564,Z4142,Z564,Z564⟩,Z1455,(R Z2381 u112 112),Z3641⟩,⟨(R u80 Z808 80),Z1770,Z2707,Z3833⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3956,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1076,(R u119 Z2000 119),Z3177⟩,⟨⟨(R u65 Z452 65),Z4045,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1323 82),Z2223,Z3488⟩,⟨⟨Z621,(R Z4163 u120 120),Z621,Z621⟩,Z1506,Z2488,Z3703⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1811 34),Z2767,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z3900 u87 87),(R u1 Z102 1),(R u1 Z102 1)⟩,Z941,(R u109 Z1880 109),Z2877⟩,⟨⟨Z314,(R Z3981 u87 87),Z314,Z314⟩,Z1135,(R (R Z2058 u112 112) u120 120),(R u63 Z3266 63)⟩,⟨⟨Z520,Z4093,Z520,Z520⟩,(R (R Z1392 u95 95) u123 123),Z2269,Z3547⟩,⟨Z678,(R u96 Z1541 96),(R (R Z2616 u55 55) u59 59),Z3773⟩⟩,⟨⟨⟨Z159,Z3921,Z159,Z159⟩,(R u82 Z997 82),(R u34 Z1922 34),(R u57 Z2971 57)⟩,⟨⟨Z353,Z4008,Z353,Z353⟩,Z1235,(R u34 Z2134 34),Z3337⟩,⟨⟨Z550,Z4119,Z550,Z550⟩,(R u96 Z1427 96),Z2343,Z3594⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1739 98),Z2670,Z3810⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3941,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1039,Z1976,(R Z3094 u59 59)⟩,⟨⟨(R u1 Z424 1),(R Z4029 u87 87),(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1286 u121 121),(R Z2193 u59 59),Z3439⟩,⟨⟨(R Z588 u16 16),(R Z4146 u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,(R (R Z1471 u31 31) u61 61),(R u63 Z2399 63),Z3651⟩,⟨(R u96 (R u80 Z817 80) 96),Z1782,(R (R Z2724 u55 55) u61 61),Z3840⟩⟩,⟨⟨⟨Z261,Z3961,Z261,Z261⟩,(R u18 Z1087 18),Z2013,(R Z3198 u61 61)⟩,⟨⟨Z466,Z4051,Z466,Z466⟩,(R u82 Z1332 82),Z2230,Z3495⟩,⟨Z632,Z1510,(R (R Z2539 u97 97) u121 121),Z3719⟩,⟨(R u82 Z906 82),(R u98 Z1826 98),Z2779,Z3875⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
