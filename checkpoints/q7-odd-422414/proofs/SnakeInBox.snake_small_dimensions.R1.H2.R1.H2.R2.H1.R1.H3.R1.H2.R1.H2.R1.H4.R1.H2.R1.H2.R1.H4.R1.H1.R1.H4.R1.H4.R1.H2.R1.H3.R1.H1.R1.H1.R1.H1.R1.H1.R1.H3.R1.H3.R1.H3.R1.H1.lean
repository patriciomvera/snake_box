import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2541437 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 7315365933) (lf 68725987057749) (lf 3506545)) (node (lf 113809185431687) (lf 1499191) (lf 136905372803273) (lf 128653330300956)) (node (lf 10671546503) (lf 1540280) (lf 1117027414004367540) (lf 128658296356966)) (node (lf 18144022437905) (lf 114363102445710) (lf 3211559) (lf 18144022437905))) (node (node (lf 11208417415) (lf 96218677297294) (lf 6510338079) (lf 3219847)) (node (lf 10035389081661512728584) (lf 66524279136309) (lf 62129722712109) (lf 100067235512366)) (node (lf 1269787) (lf 1035941177416278150) (lf 1990891) (lf 1269787)) (node (lf 30239724199943) (lf 114912858284177) (lf 3359035) (lf 30239724199943))) (node (node (lf 9597722763) (lf 63225878454323) (lf 194621209362531) (lf 102264245534736)) (node (lf 10403111059) (lf 33539064487979) (lf 1657395039200706640) (lf 136351656640566)) (node (lf 837756402579759242) (lf 1486230763086635018) (lf 8658067569) (lf 837756402579759242)) (node (lf 3825541159) (lf 16309199059) (lf 3359055) (lf 3825541159))) (node (node (lf 918828891648401546) (lf 4094074931) (lf 127558852591782) (lf 1245208)) (node (lf 30238247673875) (lf 68723570860077) (lf 16309313715) (lf 133054732320846)) (node (lf 18144022454295) (lf 14832771277) (lf 3547567) (lf 18144022454295)) (node (lf 32438747488267) (lf 16443416725) (lf 3408231) (lf 32438747488267)))) (node (node (node (lf 9799024774) (lf 1548461) (lf 123709890928797) (lf 3424627)) (node (lf 96217938911371) (lf 1396146674501828630) (lf 1117024664621220008) (lf 95668115193886)) (node (lf 1253401) (lf 1745101) (lf 66528306077785) (lf 138553901154406)) (node (lf 53328528777241) (lf 53331750412361) (lf 3359023) (lf 53328528777241))) (node (node (lf 92919001325703) (lf 1974447) (lf 53332287299617) (lf 3539325)) (node (lf 936828446616682632) (lf 101717107974297) (lf 68727060930605) (lf 128654538260526)) (node (lf 32437539397651) (lf 5973352521) (lf 2072701) (lf 32437539397651)) (node (lf 10847144912192706764806) (lf 132506252353741) (lf 3522875) (lf 10847144912192706764806))) (node (node (lf 10403045515) (lf 11289668611578937106450) (lf 16242262243) (lf 126453501706256)) (node (lf 14161240211) (lf 1414163272303001626) (lf 16175145169) (lf 123157785346106)) (node (lf 85837127663781805736280084) (lf 129206509461643) (lf 8657969249) (lf 85837127663781805736280084)) (node (lf 12416524455) (lf 1744981) (lf 3162451) (lf 12416524455))) (node (node (lf 43432789811215) (lf 7852236853) (lf 62129454243913) (lf 131951596797976)) (node (lf 30238650327059) (lf 12685107381) (lf 68727597867123) (lf 1884262)) (node (lf 10551960966121102983190) (lf 15906480269) (lf 3244315) (lf 10551960966121102983190)) (node (lf 10994520702001000833034) (lf 1720470) (lf 3178857) (lf 10994520702001000833034)))) (node (node (node (lf 4764852231) (lf 25841409253391) (lf 139103053717661) (lf 3277173)) (node (lf 113810124955783) (lf 101717107957911) (lf 1630362445917470762) (lf 1294366)) (node (lf 84122774184073) (lf 1468229558448218118) (lf 13872528070709319761976) (lf 138554169589866)) (node (lf 1417385) (lf 62128917192781) (lf 3506479) (lf 1417385))) (node (node (lf 900812294115631238) (lf 1384593) (lf 106390194929471083827036192) (lf 3441023)) (node (lf 5570224147) (lf 12416622745) (lf 1135039063399415980) (lf 138550143057966)) (node (lf 87421711769747) (lf 15638012103) (lf 14020102025498287898684) (lf 87421711769747)) (node (lf 127005875314855) (lf 132506252353681) (lf 3178821) (lf 127005875314855))) (node (node (lf 13624369291) (lf 102816485367955) (lf 1612345848116068390) (lf 136349106503696)) (node (lf 86321931657363) (lf 12685107371) (lf 1666395641519816754) (lf 133053390143546)) (node (lf 121508719730837) (lf 7315497035) (lf 3227907) (lf 121508719730837)) (node (lf 1908905) (lf 6241853525) (lf 3408225) (lf 1908905))) (node (node (lf 25840603750407) (lf 16443154611) (lf 66528037642281) (lf 86871887822876)) (node (lf 100615985504407) (lf 12685058205) (lf 13724936103172250435636) (lf 2031736)) (node (lf 87421577519247) (lf 12322848423588720623630) (lf 3440927) (lf 87421577519247)) (node (lf 102816082649227) (lf 66526963769429) (lf 3457387) (lf 102816082649227)))) (node (node (node (lf 13355786375) (lf 1360112928808026126) (lf 1135030266232471708) (lf 3375481)) (node (lf 7600842263877932630150) (lf 101167352135830) (lf 15772442827) (lf 131951999451166)) (node (lf 84122707067016) (lf 13490512007) (lf 16712007864) (lf 136355683172466)) (node (lf 1368103) (lf 132505178595533) (lf 3408183) (lf 1368103))) (node (node (lf 5033287691) (lf 1080959579624636560) (lf 1843408) (lf 83572547584016)) (node (lf 10134659219) (lf 16711622825) (lf 1974385) (lf 123157516910646)) (node (lf 102814874558603) (lf 15638012041) (lf 1139544861982818492) (lf 102814874558603)) (node (lf 819750800968704134) (lf 8855446076609906933904) (lf 3342661) (lf 819750800968704134))) (node (node (lf 24740957921293) (lf 1089971177462849682) (lf 127008828350631) (lf 95667712540696)) (node (lf 954862087250813074) (lf 1548349) (lf 16443662547) (lf 123159127523406)) (node (lf 990895282651873420) (lf 7315628109) (lf 3350935) (lf 990895282651873420)) (node (lf 1400875) (lf 16443416787) (lf 3539297) (lf 1400875))) (node (node (lf 81605370723237347941498886) (lf 12685058197) (lf 136905372803303) (lf 113260167282716)) (node (lf 100615985488019) (lf 16980091037) (lf 134706483601589) (lf 131956428636256)) (node (lf 87421510402190) (lf 114912858267791) (lf 3178789) (lf 87421510402190)) (node (lf 1053937981860438154) (lf 53332287234073) (lf 3408241) (lf 1053937981860438154))))) (node (node (node (node (lf 1138823) (lf 11068532865973856059404) (lf 68725987057741) (lf 3539313)) (node (lf 96217938927759) (lf 31339772698647) (lf 136905372803241) (lf 131951865233436)) (node (lf 12282224791) (lf 178126521466952) (lf 1135041812513849524) (lf 131956831289446)) (node (lf 53328528793625) (lf 113813011087502) (lf 3162411) (lf 53328528793625))) (node (node (lf 13355901063) (lf 1433773) (lf 6375989279) (lf 3375485)) (node (lf 114908697059465) (lf 66524279136297) (lf 68726792478797) (lf 1425454)) (node (lf 17044376608787) (lf 1646665) (lf 1990843) (lf 17044376608787)) (node (lf 56628540203047) (lf 132506252353743) (lf 3391803) (lf 56628540203047))) (node (node (lf 10403029131) (lf 32439284424723) (lf 194621209395299) (lf 113259361976336)) (node (lf 12013723795) (lf 33539064422427) (lf 1657395039200673872) (lf 138550679928886)) (node (lf 837755303000948874) (lf 129206509478091) (lf 8658067553) (lf 837755303000948874)) (node (lf 7046766631) (lf 14295916691) (lf 3457359) (lf 7046766631))) (node (node (lf 1171471) (lf 7852171315) (lf 127008761233574) (lf 123155503644696)) (node (lf 17044108140551) (lf 68723570860061) (lf 16309182643) (lf 136353267253326)) (node (lf 18144022454287) (lf 15906513101) (lf 3383707) (lf 18144022454287)) (node (lf 58827831894059) (lf 14161600663) (lf 3424615) (lf 58827831894059)))) (node (node (node (lf 1105927) (lf 1417357) (lf 139103322218701) (lf 3473779)) (node (lf 113810124955787) (lf 1396146674501730326) (lf 1925227) (lf 100066161770526)) (node (lf 31338296188951) (lf 14228750536) (lf 13872528070710125199448) (lf 131957099724906)) (node (lf 53328528777233) (lf 62128917192783) (lf 3408175) (lf 53328528777233))) (node (node (lf 110511187370119) (lf 1417361) (lf 106390194929471084095537232) (lf 3359103)) (node (lf 1543675923) (lf 12416639145) (lf 13429734148749316948012) (lf 131953073193006)) (node (lf 32437673615379) (lf 7047094345) (lf 14020102025498824900700) (lf 32437673615379)) (node (lf 100617059377319) (lf 123709085556881) (lf 3326269) (lf 100617059377319))) (node (node (lf 11476787339) (lf 102816619602099) (lf 1892455) (lf 128652524994576)) (node (lf 14161436819) (lf 1414163272302936090) (lf 132506990739664) (lf 126456320278586)) (node (lf 85837127663781805736280076) (lf 128656552321162) (lf 3162371) (lf 85837127663781805736280076)) (node (lf 15637749927) (lf 5973385299) (lf 3342675) (lf 15637749927))) (node (node (lf 43433863553039) (lf 12416622771) (lf 66527500755017) (lf 133051108442136)) (node (lf 30238650327047) (lf 12685107373) (lf 66528306159701) (lf 1917034)) (node (lf 10551960966121102983182) (lf 8707854109071898132620) (lf 3490077) (lf 10551960966121102983182)) (node (lf 10994736874783114616842) (lf 14094483606) (lf 3342697) (lf 10994736874783114616842)))) (node (node (node (lf 2617434119) (lf 166029410254886) (lf 139103053652125) (lf 3309941)) (node (lf 113811198697607) (lf 101717107859607) (lf 1630362445917274154) (lf 123155906297886)) (node (lf 101715094462613) (lf 13893181639) (lf 16712106216) (lf 133057014022256)) (node (lf 1482921) (lf 62128917192777) (lf 3522863) (lf 1482921))) (node (node (lf 1138699) (lf 1974441) (lf 15101296848) (lf 3473791)) (node (lf 3422773267) (lf 16711622837) (lf 1080994218401956012) (lf 102266795671606)) (node (lf 87421711769739) (lf 13490512009) (lf 16980549853) (lf 87421711769739)) (node (lf 100617059360903) (lf 8265082710607389065360) (lf 3195205) (lf 100617059360903))) (node (node (lf 13624500363) (lf 102816619585683) (lf 1612345298024710182) (lf 138548129792016)) (node (lf 99516339658901) (lf 12550824091) (lf 1666395641519685682) (lf 136351925076026)) (node (lf 846763051944411276) (lf 6241787981) (lf 3260675) (lf 846763051944411276)) (node (lf 12416524425) (lf 7852499029) (lf 3473761) (lf 12416524425))) (node (node (lf 43432789794823) (lf 12685090997) (lf 13282160193960348811304) (lf 95667980976156)) (node (lf 10671562903) (lf 16980091061) (lf 139104933028083) (lf 2064508)) (node (lf 10671571094) (lf 12322848423588720590862) (lf 3473695) (lf 10671571094)) (node (lf 129205167055019) (lf 53332287332377) (lf 3309933) (lf 129205167055019)))) (node (node (node (lf 10134610055) (lf 11745452199) (lf 1135030266232406172) (lf 3424633)) (node (lf 7600842271574581174410) (lf 101167352037526) (lf 1062978719843958954) (lf 133051511095326)) (node (lf 101165338640532) (lf 15503843527) (lf 2072819) (lf 138554706460786)) (node (lf 30239724216359) (lf 114912858316945) (lf 3424567) (lf 30239724216359))) (node (node (lf 2885902347) (lf 1466419) (lf 1859683) (lf 85771570872336)) (node (lf 10403094675) (lf 16711622809) (lf 62129722695761) (lf 126456051843126)) (node (lf 102815008776339) (lf 1044949476249747592) (lf 1056863) (lf 102815008776339)) (node (lf 1035923583082487942) (lf 8855446076609772716176) (lf 3211591) (lf 1035923583082487942))) (node (node (lf 86321394720907) (lf 1089973376486105234) (lf 127558852821190) (lf 100065759117336)) (node (lf 954862087519248530) (lf 33539064504349) (lf 16443662515) (lf 126457662455886)) (node (lf 8117414155484147122316) (lf 14027432139) (lf 3449251) (lf 8117414155484147122316)) (node (lf 32438747504683) (lf 14295916693) (lf 3309923) (lf 32438747504683))) (node (node (lf 87420906365067) (lf 16443220149) (lf 136904835915977) (lf 1277980)) (node (lf 10671546515) (lf 139100905971869) (lf 139104933028053) (lf 133055940280416)) (node (lf 18144022470681) (lf 114363102478534) (lf 3309861) (lf 18144022470681)) (node (lf 1053944578930204810) (lf 66526963769369) (lf 3441009) (lf 1053944578930204810))))) (node (node (node (node (lf 1204359) (lf 1417387) (lf 68725987057693) (lf 3359091)) (node (lf 113810124972175) (lf 30239992635415) (lf 1080992019110232232) (lf 136349911810076)) (node (lf 12282159239) (lf 1679561) (lf 1135043461982617780) (lf 133056342933606)) (node (lf 53328528793617) (lf 1712209) (lf 3309867) (lf 53328528793617))) (node (node (lf 13356032135) (lf 1433769) (lf 1843297) (lf 3391869)) (node (lf 14026940559) (lf 66524279136281) (lf 68726792478765) (lf 123156980039726)) (node (lf 17044376608779) (lf 5973286983) (lf 1925307) (lf 17044376608779)) (node (lf 56628003266567) (lf 123709085573265) (lf 3473723) (lf 56628003266567))) (node (node (lf 11476770955) (lf 63225878470707) (lf 15705358563) (lf 1179664)) (node (lf 14161207443) (lf 32439015923739) (lf 16175177961) (lf 113262180548666)) (node (lf 837756402512576650) (lf 113813212455051) (lf 8658034801) (lf 837756402512576650)) (node (lf 7046897705) (lf 16309182611) (lf 3490127) (lf 7046897705))) (node (node (lf 17043571204103) (lf 4094107701) (lf 1908841) (lf 126454038577176)) (node (lf 30238650343447) (lf 68723570810909) (lf 1099011914909499570) (lf 138552290541646)) (node (lf 18144022421519) (lf 14027432077) (lf 3244303) (lf 18144022421519)) (node (lf 58827026554891) (lf 1720518) (lf 3457383) (lf 58827026554891)))) (node (node (node (lf 1543626759) (lf 1941677) (lf 123709890863261) (lf 3539315)) (node (lf 113811198697611) (lf 1396146124410372118) (lf 59930565173291) (lf 102265185058846)) (node (lf 48930482233367) (lf 1630279) (lf 13872528070710125199416) (lf 133056611369066)) (node (lf 53328528744465) (lf 53331750412305) (lf 3440943) (lf 53328528744465))) (node (node (lf 92919001391241) (lf 1974445) (lf 106390194929471084095537184) (lf 3383707)) (node (lf 1812127763) (lf 12416639129) (lf 139104396091565) (lf 133052584837166)) (node (lf 32437673615371) (lf 7047159881) (lf 14020102025498824900668) (lf 32437673615371)) (node (lf 127005338443943) (lf 132506252353737) (lf 3350935) (lf 127005338443943))) (node (node (lf 13624270987) (lf 100617462112403) (lf 1612345848116297798) (lf 131951059927056)) (node (lf 15944596496403) (lf 1414162721943142426) (lf 1990771) (lf 128655343566906)) (node (lf 103914386186389) (lf 5436448843) (lf 3187075) (lf 103914386186389)) (node (lf 1515689) (lf 6241820755) (lf 3318163) (lf 1515689))) (node (node (lf 25840603750411) (lf 12685058227) (lf 66527500754985) (lf 136349643374616)) (node (lf 87421443301523) (lf 12685107357) (lf 66528306159669) (lf 1966192)) (node (lf 10551960966121102950414) (lf 1695823) (lf 3359007) (lf 10551960966121102950414)) (node (lf 96218878664843) (lf 1622166) (lf 3359083) (lf 96218878664843)))) (node (node (node (lf 4764917767) (lf 166029410254862) (lf 1135030266232471756) (lf 3342709)) (node (lf 113811198828687) (lf 100617327796375) (lf 1630361895557480490) (lf 126454441230366)) (node (lf 101715094462601) (lf 127007486189767) (lf 136905574121656) (lf 136355548954736)) (node (lf 1482925) (lf 62128917192721) (lf 3277107) (lf 1482925))) (node (node (lf 1006739467) (lf 16174620817) (lf 1843420) (lf 3506559)) (node (lf 5570256915) (lf 136901614280857) (lf 1135037413930401964) (lf 113261912113206)) (node (lf 102815008792731) (lf 15638077641) (lf 16980484317) (lf 102815008792731)) (node (lf 127005875364007) (lf 8855378520966094717072) (lf 3260741) (lf 127005875364007))) (node (node (lf 7453250302387237781643) (lf 133603213631667) (lf 128108608643271) (lf 85772107743256)) (node (lf 117108525703317) (lf 12550758555) (lf 1666395090623021106) (lf 138550948364346)) (node (lf 990878240020267148) (lf 7315529805) (lf 3293443) (lf 990878240020267148)) (node (lf 15637881001) (lf 7852433429) (lf 3490145) (lf 15637881001))) (node (node (lf 43433863536647) (lf 12416622741) (lf 13282196222757367775272) (lf 100066027552796)) (node (lf 10268893319) (lf 12684992669) (lf 136905641320661) (lf 126458870415456)) (node (lf 10671571086) (lf 12322848423038629232654) (lf 3490079) (lf 10671571086)) (node (lf 129204361715851) (lf 66526426865689) (lf 3285391) (lf 129204361715851)))) (node (node (node (lf 11208351879) (lf 11745452175) (lf 1135028616360984732) (lf 3449251)) (node (lf 7600842271574581174406) (lf 100617260679318) (lf 1941613) (lf 136350046027806)) (node (lf 101165338640520) (lf 13893165191) (lf 2072811) (lf 138555109113976)) (node (lf 56628003282983) (lf 123709085573321) (lf 3473719) (lf 56628003282983))) (node (node (lf 5033385995) (lf 32439284441139) (lf 63229100089443) (lf 86871082516496)) (node (lf 12013707411) (lf 9150418326558640242840) (lf 13577380161132188991568) (lf 128655075131446)) (node (lf 102815008776331) (lf 1663051) (lf 25636634718) (lf 102815008776331)) (node (lf 1035927981128999046) (lf 1728595) (lf 3342663) (lf 1035927981128999046))) (node (node (lf 95118293049483) (lf 1482805) (lf 127558852821158) (lf 102264782405656)) (node (lf 1237015) (lf 68723570860085) (lf 134706483585203) (lf 128656685744206)) (node (lf 990895282651824268) (lf 14832738507) (lf 3482023) (lf 990895282651824268)) (node (lf 58827026571307) (lf 16443482325) (lf 3342691) (lf 58827026571307))) (node (node (lf 113809185431691) (lf 16443154581) (lf 136904835915945) (lf 123155772080156)) (node (lf 12282159251) (lf 9298010295745849426076) (lf 139104933028021) (lf 136354475212896)) (node (lf 18144022470673) (lf 936862535504150670) (lf 3326245) (lf 18144022470673)) (node (lf 1417261) (lf 66526426767385) (lf 3457393) (lf 1417261))))) (node (node (node (node (lf 1204363) (lf 15906218155) (lf 139103322218709) (lf 3391859)) (node (lf 113811198713999) (lf 1396146674501828646) (lf 1117020816129196200) (lf 138548935098396)) (node (lf 6715326495144419672198) (lf 1745097) (lf 2039929) (lf 136354877866086)) (node (lf 18143888220177) (lf 53331750412365) (lf 3375405) (lf 18143888220177))) (node (node (lf 84122371432583) (lf 1433745) (lf 53332555800657) (lf 3416479)) (node (lf 14026940557) (lf 12416639157) (lf 68727060930637) (lf 126455514972206)) (node (lf 32437673631771) (lf 7047028807) (lf 138554707361978) (lf 32437673631771)) (node (lf 10847144907794660253702) (lf 132505178595473) (lf 3506491) (lf 10847144907794660253702))) (node (node (lf 13624254603) (lf 63225610002451) (lf 16242229475) (lf 123154966773776)) (node (lf 12013756563) (lf 1414163272303001642) (lf 16175177937) (lf 1523770)) (node (lf 51131384569883) (lf 129206375243915) (lf 8658034785) (lf 51131384569883)) (node (lf 1384615) (lf 133055135768722) (lf 3539279) (lf 1384615))) (node (node (lf 25840603766799) (lf 7852204085) (lf 66528037642343) (lf 128653061865496)) (node (lf 30238247673863) (lf 11658617006051033448476) (lf 2007157) (lf 1835104)) (node (lf 17044242358287) (lf 15906611405) (lf 3522833) (lf 17044242358287)) (node (lf 58827831861259) (lf 14094483606) (lf 3539303) (lf 58827831861259)))) (node (node (node (lf 2617368583) (lf 1433647) (lf 139103322218653) (lf 3178869)) (node (lf 96217938911367) (lf 101717107957927) (lf 1630362445917470794) (lf 113260301500446)) (node (lf 48929945346057) (lf 1468216364308684806) (lf 13872528070710125068344) (lf 136355146301546)) (node (lf 160532187676712) (lf 62127843434513) (lf 3457327) (lf 160532187676712))) (node (node (lf 110511187435657) (lf 16174653585) (lf 106390194929471084095471648) (lf 3408255)) (node (lf 3422740499) (lf 16711622839) (lf 139104127393965) (lf 136351119769646)) (node (lf 10404224881745549475850) (lf 14027399367) (lf 14020102025498824769596) (lf 10404224881745549475850)) (node (lf 100616656707719) (lf 123709085524113) (lf 3547567) (lf 100616656707719))) (node (node (lf 11476885643) (lf 133602945179827) (lf 1612345848116297766) (lf 133050571571216)) (node (lf 29139004497941) (lf 12685107379) (lf 1666395641519816786) (lf 131953878499386)) (node (lf 103914386137229) (lf 6241755211) (lf 3195139) (lf 103914386137229)) (node (lf 1384585) (lf 7852433491) (lf 3375457) (lf 1384585))) (node (node (lf 43432789794827) (lf 12148170901) (lf 66528037642313) (lf 138548666662936)) (node (lf 10268893331) (lf 16980091067) (lf 68727597867061) (lf 1982578)) (node (lf 10551960965571011592206) (lf 43435743043599) (lf 3408159) (lf 10551960965571011592206)) (node (lf 102815948431499) (lf 14094483606) (lf 3391851) (lf 102815948431499)))) (node (node (node (lf 9597689991) (lf 166029410222094) (lf 1008927826794610844) (lf 3252619)) (node (lf 6420178585566483398790) (lf 101167352135846) (lf 15906726059) (lf 128653464518686)) (node (lf 828746454143238280) (lf 15503794375) (lf 16712106168) (lf 138554572243056)) (node (lf 12081004712) (lf 123709085573325) (lf 3359031) (lf 12081004712))) (node (node (lf 2885804043) (lf 1974417) (lf 15101296848) (lf 3539327)) (node (lf 5570453523) (lf 12416524441) (lf 1135039063399170220) (lf 1490998)) (node (lf 102814874558611) (lf 14027399305) (lf 16980484285) (lf 102814874558611)) (node (lf 127005875298439) (lf 8855446076609906966672) (lf 3293509) (lf 127005875298439))) (node (node (lf 15944059559947) (lf 837769598330101906) (lf 128108608413863) (lf 86871619387416)) (node (lf 117110136348821) (lf 846779546229620890) (lf 16443662563) (lf 1687630)) (node (lf 990895282651873428) (lf 5436448781) (lf 3326211) (lf 990895282651873428)) (node (lf 15637749897) (lf 14832804051) (lf 3514795) (lf 15637749897))) (node (node (lf 43433863667727) (lf 16443187381) (lf 13282196226605859799080) (lf 102265050841116)) (node (lf 12282175639) (lf 16980091053) (lf 136905641320629) (lf 128657893703776)) (node (lf 10671538318) (lf 114912858300615) (lf 3522847) (lf 10671538318)) (node (lf 1053944579064430763) (lf 66526963769417) (lf 3375473) (lf 1053944579064430763)))) (node (node (node (lf 13355835527) (lf 11745419407) (lf 6510338127) (lf 3187075)) (node (lf 44532435656719) (lf 1515577) (lf 68727060930667) (lf 138549069316126)) (node (lf 101165338624136) (lf 15503777927) (lf 2072763) (lf 101165338624136)) (node (lf 56628540153895) (lf 132505178595529) (lf 3522871) (lf 56628540153895))) (node (node (lf 5033517067) (lf 63225610018867) (lf 194620672491619) (lf 100065222246416)) (node (lf 14161191059) (lf 1531963) (lf 1657395039200706664) (lf 131953610063926)) (node (lf 837756402579759250) (lf 58829174317131) (lf 8658067577) (lf 837756402579759250)) (node (lf 1035927981531652230) (lf 185823102918674) (lf 3342667) (lf 1035927981531652230))) (node (node (lf 112710479093899) (lf 3825639475) (lf 1044962122311188646) (lf 113259898847256)) (node (lf 17044108140563) (lf 33539064438813) (lf 16309313747) (lf 131955220676686)) (node (lf 1302559) (lf 15906480331) (lf 3514795) (lf 1302559)) (node (lf 58827831877675) (lf 14832803989) (lf 3359079) (lf 58827831877675))) (node (node (lf 87420906365063) (lf 9002857885867424759956) (lf 128108608430249) (lf 126454307012636)) (node (lf 100615985488007) (lf 1548473) (lf 136905641074869) (lf 138553498501216)) (node (lf 53328528793629) (lf 114363102478478) (lf 3162407) (lf 53328528793629)) (node (lf 4094009387) (lf 1810525) (lf 3482023) (lf 4094009387))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x177a38fc0670429 0x18b42b647218c5a 0x1c8e30e858c8adb 0x1c9637a84670df9) (w 0x119c393c3fb0cc9 0x1be41fd86688e53 0xe6c1bf472b8e2a 0x1c1c39386f48e5b)) (q (w 0x186e30e861a8e4f 0x142a2c4c62d0b11 0x15b42e7472f88ce 0x14f2399c16d0e63) (w 0x186239ac5630c56 0x18b42e747378c5a 0x1cee316862a8e73 0x10c439ec53d0b9e))) (q (q (w 0x168631685a08e7f 0x1d0638183950c91 0x63c2db85cd0af5 0x15742f247438606) (w 0xa623a3c4530e8b 0x1cec30c47498392 0x165a3a5c53d0e77 0x72c24447378e6e)) (q (w 0x1d3e00d83808e9b 0x18ac3a8c62d0bed 0xe6c1d0830a8ea7 0x1d5e1a2830a8eab) (w 0x84a2bbc5610aed 0x16242fb47598346 0x18d631a853c8eb7 0x15ca3aec5750abe)))) (q (q (q (w 0xfb23afc58f0bfe 0x1084348476181ea 0x78c10a47638dce 0x1a26344868d0ecb) (w 0x1ba23b3c31b0c91 0x40c0bc47698636 0x1db613b85048ed7 0x14fc27782dd0a59)) (q (w 0x1dbe19783ec89df 0xc2a2efc7510bbd 0x9ac12b47718732 0x1dd61d184388ee7) (w 0x5da3bbc0f302e5 0x2540ba477981e6 0x1df62eb85d48ef7 0x18cc2e1c5ff0b85))) (q (q (w 0x1e061d684388eff 0x16442e2c5d70b89 0x1e162ad859a8f07 0x15bc3c3c6270b45) (w 0x4dc09c80088f13 0x4c409980088f17 0xc0410482fc8f1b 0x101c1ce830a8f1f)) (q (w 0x1e4621a84390816 0x14f23c9c31b06f5 0x1e562ad86318c62 0x102e20584070615) (w 0x1e5e35180950dad 0x1e66004808b0dad 0x1b623cdc55d0b1d 0x4fa3cec0090116))))) (q (q (q (q (w 0xc2a09fc141000e 0x17fc3194141872e 0x85c2c7c53d0b1e 0x164e2b085928f3f) (w 0x189c31247a1842e 0x1e962af85748f47 0x4f43d3c08b02e9 0x1eae11181968f53)) (q (w 0x15d410b855f0b21 0x15d62d883028abf 0x1eb615882b7032d 0x15660c785590af9) (w 0x5ca2bec08902e9 0x8943d540ed81da 0x4f409d80088f5f 0xb243c385988f63))) (q (q (w 0x18b42e047b3851a 0xeb420547b58b9e 0x1ee618d83808f6f 0x1afa3ddc3130701) (w 0x144a3dec6c30f6e 0x14fc37e44f389e6 0x1c8c2cd47bf8a86 0x1f0614f85168e47)) (q (w 0x9e41ef815101b5 0xdec02680968f87 0x9b414b40978702 0x2e605c87c28f8b) (w 0x1f0e0da87c50f5d 0x1a5a3e2c46708a1 0x1f2634d87c7887a 0x36a3e5c43d0ded)))) (q (q (q (w 0x1d7c0b640db84de 0xf0c1f4426f842e 0x1f363ae816c8ebf 0x12da2fec55d0bf9) (w 0xc241dd436386c6 0x18b42f644b7860e 0xb8c0f182ca8bdb 0x6440ca82bc8f9f)) (q (w 0x182630e86088fa3 0x1ba2302c62d0c09 0x1442316c6b70346 0x3ec00445118c32) (w 0x152a3eac1010fa7 0x42bc87d78c3e 0x7740f287d9831e 0x1f761fd850e8fb7))) (q (q (w 0x181a3efc4e90d39 0x78c10c47e18c4e 0x181c31385e08fc7 0x181e3ef869e8bc3) (w 0x152e2a6854b0001 0x162a2a6c20503f5 0x1aba2c5c5a30c4e 0x1b5a2d1c6d303c6)) (q (w 0xf9a3efc6e7083e 0xe7c18547e5861a 0x15862b085a88fcf 0x5e22d4c2a50fb9) (w 0x68c22947dd81ba 0x1fae2d086228fd3 0x223f6c09102ed 0xe5426147ef8202)))))) (q (q (q (q (q (w 0x17063a885c08fe3 0x191a3a8c0ef07cd 0x17fc2f847f380ce 0x17fe12282c88be3) (w 0x16642f7c6270bdd 0x1fde2b082c68feb 0x1e623adc75b0429 0x1e663ef836d0122)) (q (w 0x1b922e4c61f0b91 0xe8c21947f989d2 0x1ff624f85308ff7 0x13023ffc31307d9) (w 0x18742f14801893e 0x18763a481ba8bc7 0xfba3a4c31b0705 0xdea401c021004a))) (q (q (w 0x941f648058626 0x12fa404c021100f 0x202e109844f091a 0x121e26581d1090d) (w 0x84a406c31d07dd 0xc2a391c28b0e46 0x9dc281480f87ae 0x5ca408c5130a32)) (q (w 0x20561f488138192 0x205e23284e70a25 0x17dc2c685e51015 0x16742b1855b0aba) (w 0x119c14585970b36 0x156e0d1853b054a 0x144c28b81d50909 0x158e0e885188abb)))) (q (q (q (w 0x5022c6c1f50441 0x8341b14141873a 0x165e04a838286c7 0xa722f2c1c90375) (w 0x65411c461d8c3a 0x1f5c2d8480b8326 0xc022d8c3030002 0x1dcc12b87d784da)) (q (w 0x8f412187d89033 0x17417a81529037 0xfa41eb8434903b 0xc040e682bc903f) (w 0x20861d6830a857b 0x10d2411c07b02e9 0x5da412c43906c2 0x20a60ba88278182))) (q (q (w 0x106a415c2090601 0x10c220cc4190612 0x1441c1441b872a 0x20be0458176905b) (w 0x145a300c5d70c01 0x18fa418c51303aa 0x1a86350883380ce 0x143a126c24d0531)) (q (w 0x13a439dc53d0e76 0x20de39e842c906b 0x20e619a832f08c1 0x123a41dc3670969) (w 0xea4410483d893e 0x132c106883a8753 0x20ee29083c69043 0x5a2398c7310861))))) (q (q (q (q (w 0x5f432a483f824e 0xc6c1f748418c72 0x21160e382209087 0x211e1c0801d012d) (w 0x2126028804906fd 0x1752425c1d30061 0xe4c25e45d58c02 0x1e542cd460188d2)) (q (w 0x1d740b4459b8512 0x21361c584bc8f2b 0x10b2427c3890861 0x71c0dd485187f6) (w 0x215617c830090a7 0xc0242bc62f0a79 0x189c317485985da 0x14ac312c53d0c4a))) (q (q (w 0x16e62dc83028c4f 0x14b2317c027022d 0x1ce4215485b8c46 0x177c226462b8c56) (w 0x158431b45df897a 0xb3629e82cd0e73 0xfa22cfc5af0b3d 0xe0a011c3e50046)) (q (w 0x167c146485d8036 0x218619083e490bf 0x1d2c39748638046 0xa6401081ba90cb) (w 0x1d4c29e4867852e 0x21a6233844c8ea7 0x118a435c2ab052d 0x144a3a6c45b0e9a)))) (q (q (q (w 0x72c242486d88f2 0x16de2db830290df 0x113422981c308ed 0x18ae315853c88ef) (w 0x1ce616487390a79 0xf92438c73d085d 0x1240bb48738636 0x1a43e6487582e6)) (q (w 0x1dfe3bf853c90ef 0xdca43cc06902d5 0xabc28b487b861a 0x2f605e80da90fb) (w 0x1cba06dc7990ec5 0x3bc3af472f8a8a 0x16a62a385a88f33 0x106a2c6c0890b19))) (q (q (w 0xbfc3e1441b8a92 0x21fe20484348f87 0x22aac5550001 0x153c00045578aae) (w 0x15462a880008a9f 0x63a000c5530001 0x15ec0c745538af2 0x80e2c38202831f)) (q (w 0xc0a2bcc5b30605 0x18dc29e43038b6a 0x14f6319853c8af7 0x159a2b5c5d70ad5) (w 0x187c2bf45678b5e 0x160e30f85828aff 0x15e22a7c6210a9d 0x185c2a845798c42))))))) (q (q (q (q (q (q (w 0x62fa80008aa3 0x1552181c5f50605 0x17342db45558b9a 0x16ae2d685aa8b0f) (w 0x12d22abc5ad0aad 0x16b624384b5841a 0x16be235846d0e85 0x18722d9c27b0601)) (q (w 0xdf22dac005018a 0x1d4c26045b7861a 0x175e06e83e88b9b 0xd2a2fac59f0511) (w 0xe041bd8617809a 0x188625a84ca8c3f 0x10e2319c3c110e5 0x13d44364637870a))) (q (q (w 0x220e02081549103 0x65a442c13302ea 0x22261588887845a 0x2082445c0050285) (w 0x127c2e6488d88f2 0x223e07b83e88b9b 0xc02448c31f07dd 0xae40cb4893853e)) (q (w 0x17f426148958566 0x22663d68300912f 0x133a44dc0dd07d9 0x161c2f9489d89ce) (w 0x22100c2010956 0x1fc0bb44ab809a 0x12a425387428be7 0xc0410482388e87)))) (q (q (q (w 0x228616c8300913f 0x12f23a9c7530979 0xabc28c48a3893e 0x16d606585b4914b) (w 0x362453c2ad0601 0x2ee0ae81590176 0x22a618683bd07c9 0x18aa455c2f3032d)) (q (w 0x714239462b8716 0x22be07983e8915b 0x104e20884130615 0x14aa458c1c708b9) (w 0x119c26148b3893e 0xf9406283c6916b 0x22e618b88b787da 0x143a45dc0f307d9))) (q (q (w 0xefa287c50b115a 0x22b626884cf016e 0x224245ec2f1032d 0xc341f64891820a) (w 0xd641a7848e917f 0x230e2ac85ea9183 0x22ca462c31707c9 0xcc422e48b389d2)) (q (w 0xc7c1f648c788c6 0x232e18c830a9193 0x10da466c0c70531 0x2e408f48cf8752) (w 0x22da05cc301023a 0x234e18388d1865e 0x10e245cc3071171 0x225c29e48d591a6))))) (q (q (q (q (w 0x95414b489788ce 0x2366273851491af 0x21c246dc1011191 0x940dc48dd8716) (w 0x96a46fc45d08b6 0x238614e829b04d6 0x116a471c0ff036e 0x414464447b88f6)) (q (w 0x239e1ee881091cb 0x2042474c47910da 0x145a475c3070902 0xaec18048ed8a06) (w 0x23c615d851891df 0x286050810f02d9 0x14641f684570535 0x2042479c0f7021f))) (q (q (w 0x7a247ac307066a 0x133a0f4c5530b06 0x11422c1c6310c12 0x23e628988f788ca) (w 0x17f429588170979 0x17462e887a30ba6 0x14622e9c27b0a05 0x140a40bc483039a)) (q (w 0x10d247dc4850326 0x4840b948fd8816 0x228e1c588a291ff 0x5d212ac25510cd) (w 0xc6c22d4901810a 0x3ec09881729207 0x241e27f8516920b 0x1d3e18e874f07d9)))) (q (q (q (w 0x242618384fb0ab9 0x6ea485c07d0705 0x13c2486c48308f2 0x98e26784d504c6) (w 0x1e4c3a784ab0701 0x175426044ab8636 0x12ac06283ec8bab 0x224a255c8730636)) (q (w 0xc4c45b490f85b2 0x12c1bf4911860e 0x2456274852e9227 0x22aa2bcc5790b75) (w 0x67c22748ab85ee 0xc34226419f88da 0x245e157830088db 0x119c39a85f7097d))) (q (q (w 0xc0411587ac9233 0xfa2177c2ef1237 0x1cb248ec3c501fa 0xd7c26543438686) (w 0xe661cc87e68e5b 0x65a3f3c39f1009 0xbc417a88058466 0x24861e283e8923f)) (q (w 0xc6c3c986170701 0x248e02881748c2f 0xf041cc49258706 0x24a6189861e924f) (w 0x95a25ac35f0969 0x1cb4310425784da 0x12d625a84868e5b 0x922407c35d101d)))))) (q (q (q (q (q (w 0x31443942498b2a 0x210a2cac31b07da 0x142a495c0c90182 0xc5423d492d8c32) (w 0x11ee0e381b8862b 0xc02497c20d0a71 0x3bc08c4931856e 0x24d607c81729267)) (q (w 0x10da49bc1410871 0x8ec14b49398816 0x24f644a83009277 0x218a49fc3dd0615) (w 0x1584165494187ae 0x25162aa86129287 0x145c18083dd0ba5 0xe542ea841a8ba7))) (q (q (w 0x251e13d85148bab 0x46a4a4c08502ed 0x314004427984f2 0x21ec1f6494b8042) (w 0x253618e83ec90f7 0x253e23784710e85 0xdfa4a8c10102ed 0x4b42ab4953811a)) (q (w 0x102418549558256 0x87c23d4957881a 0x2341c1421f803a 0x21140de822092b3) (w 0x256e0128220908b 0x11722a6c54d0441 0x4d40ba495d835a 0x25861ad834a92bf)))) (q (q (q (w 0xc024b1c2b10601 0xbd445e496585e2 0x25a600f83ec92cf 0xf64280496b82ee) (w 0x25b60c586708a03 0xb8c3e787eb0ff9 0xc7404083808fd7 0x25be0cc82168103)) (q (w 0x144a4b8c5e3089d 0x23ec2ae48e791ce 0x164c4b748119022 0xf944a583ec91f7) (w 0xdec3f387709297 0x20040f1875a8ee3 0x1d8c04a87de8eb7 0x25ce080876292df))) (q (q (w 0x21140de819103f5 0x6f6422804f0a9a 0x15324b0c9610701 0x1d8a2a6c221009e) (w 0x14b24bac96f02ee 0x4cc0ba4977894a 0x165c18d884492f3 0x240ba8051009e)) (q (w 0x25d44b9810301f6 0x165e3b1896f0fbe 0x24924b7c1011299 0x24ac06d49258116) (w 0x24943ea817702e6 0x25ce3ef831b0ec6 0x116c23181cb0371 0x244063861c92eb))))) (q (q (q (q (w 0x40c0bb817301b6 0x25cc3ef85970ec6 0x25f606483e892f7 0x22c06d87d51029) (w 0xd8a06dc7df0ec6 0x1bac24d851d098e 0x10ec363821303c6 0x2124492830d08a6)) (q (w 0xa2c2ce879b0e8a 0x37435181a3053e 0x5d4028804f02ee 0x25fe2c582ca898f) (w 0x148437581e30426 0xb643d982450dde 0x1ec436384c70602 0x37408087d50242))) (q (q (w 0x68c06d817702ea 0x25cc374897b0d6e 0x1f7c2cb87630d46 0x131e0f1821281b7) (w 0x1be22cbc1e30ded 0x165c36447638e4a 0x8542c582c68b2f 0x1f7e07d81728b17)) (q (w 0x114a4b9c31b08c5 0xc5c185497b861a 0x20e60cc88389303 0xa624bac31b12e9) (w 0x6ec0c981c904b6 0x6743ec498391c2 0x10f4267419d834a 0x15e62bc830e930b)))) (q (q (q (w 0xdfc18983610775 0x1f8426943bb8706 0x26262c98212930f 0x21ca4c5c245050d) (w 0xc6c1f6498d89be 0x264618d8460931f 0x10fa4c9c33107d9 0x1ac10b49958346)) (q (w 0x260c00e88e0932f 0x7400f84629333 0xc143b789289337 0xb1c0cc893a9253) (w 0x24ee2c985610426 0xe024cec1a30de9 0xe7e1cf86210662 0x267e11e82dd058d))) (q (q (w 0x268621c84090281 0x6a24d1c49f0a59 0x1f624d2c54f0b02 0x134202bc05700b2) (w 0x12042654059887a 0x1ac03b863c934f 0x1a3c03386429353 0xe3c26149ab9352)) (q (w 0x163e2c78218935b 0x1e7a4d7c0770f99 0x267435c49b18346 0x1a3c0938678933b) (w 0x49c34149b38d8a 0xdc24dac6cf0d32 0x152442649b78716 0x1fde3fb857a909b)))))))) (q (q (q (q (q (q (q (w 0x26e616b852304b1 0x224ddc3d7078d 0x24d24dec089011e 0x462063c29d018e) (w 0xe5436f402b8056 0x40c0bb49bf871a 0x19cc0c486589383 0x1a141fd86548ce7)) (q (w 0x1bc41fd86609387 0x271e0108176938b 0x5724e4c8b90615 0x272e206843706ca) (w 0x1f7a4e6c2270c81 0x6cc14e47df8276 0x273e1e1830a8367 0x1fe03d807f0011))) (q (q (w 0x274609e89690011 0x274e18483c707d1 0x275633d84050de5 0x193a370c7f90dc1) (w 0x1bba327c65309d2 0x209420e49d789d2 0x9ac16b49d9886a 0xb5c06189b893b7)) (q (w 0x277e21e86ba93bb 0xc02047c08f12a1 0x73c08b495185d2 0x278e09e817493c3) (w 0x65c174825105ad 0x87610e8223044a 0x10e44ec83070769 0xc14183841c93cb)))) (q (q (q (w 0x27a64ea86e693cf 0x1a5a4f5c9e70869 0x112422e49ed893e 0xc2a4f7c5250a46) (w 0x111a1d5c3ab075e 0x14624f8c49b0a42 0x145c281830710de 0xedc18283b890df)) (q (w 0xece18483b2876f 0x12fa1dcc38b085d 0xbc08c49f388ce 0x27de159851693eb) (w 0x27e621a83dd13b1 0xf1c45b80050641 0x150424f875293f7 0x27f60f184908ea7))) (q (q (w 0x5124ffc47d08b9 0x151c38e4a0180a2 0xa5a3dfc7bf0dfe 0x1d1c29e4a03855e) (w 0xcd42444747887a 0x281e1fd8656940b 0x31a504c1030535 0xcd449f40c781f2)) (q (w 0x24fe21c8825086a 0x9c426e80cb04b5 0xc1c18483b489bb 0xf9419888629417) (w 0xa5c061825a941b 0xcdc0184a0f8536 0x284e19983ec9423 0x71c50ac0f70535))))) (q (q (q (q (w 0x28661198886942f 0x286e1d183b11355 0x287650782cf052d 0x14621cfc305073d) (w 0x216250fc3e50662 0xccc0184a218576 0xfb408e80250667 0x289611881969447)) (q (w 0x34c08f4a278456 0x28ae03b86b49453 0x20024ddc0c91375 0x14fc48a48018a82) (w 0x1ff62a087fc922b 0x21e20d9c1050365 0x15241dc48798846 0x238e00288e28773))) (q (q (w 0x1faa451c5491145 0x6c1f447eb8a82 0x21962a28864945b 0x18aa41ac53f1069) (w 0x15242ea462b8a92 0x17462a085d08bab 0x26e04d80030139 0x26da04ec5490c01)) (q (w 0x107c1dc4601883e 0x22ce2a288b28773 0x1d6a315c41f0c55 0x1441a5475b8a82) (w 0x1bfc0bf8686936f 0xacc4a38300945f 0x28ce21e844e9463 0x194a51ac0031115)))) (q (q (q (w 0x19e251bc6e5071a 0x93251cc63b071a 0x9b414c424d81f2 0x28f615381969477) (w 0x140dd4a3f8556 0x9b450e8a4184b6 0x290e19083ec943b 0x24d2522c01b0535)) (q (w 0x231c2444a478262 0x119c38e48c788ba 0x233449a4a498e12 0xed421940f981f2) (w 0x2336183830907ae 0x283a23ac8c308e9 0x1b62461c193038e 0xc0249ac647071e))) (q (q (w 0xbcc1804a4b92ce 0x1c142338718949b 0x29461128196949f 0x11122eac49f0ba9) (w 0x1f5c14c4a538a42 0x2240bb47d7854e 0x132c1b4862094ab 0x13e627c84e48c43)) (q (w 0xa6252bc2a70601 0xbac1804a5981ee 0x71c46b4a5b855e 0x6d4463425584aa) (w 0x235e1258196836b 0x1c4a52ec3d90a05 0x7a252fc71709d2 0x13a436041e983fe)))))) (q (q (q (q (q (w 0x298e233850c94c3 0x52406680cf00ad 0x48c2ab40cd8296 0x22843fe40cf824a) (w 0xbac1748a248247 0xef444741258602 0x8ac11888d694cb 0xbb409b82d694cf)) (q (w 0x29a607e8298826f 0x2912535c0490011 0x744452401d803a 0x29b600d8a6a948b) (w 0xa6414d81b111ad 0x14fc312891494df 0x120e24188a48c4b 0x29c634d85210d2d))) (q (q (w 0x29ce15c847d0a31 0x29d621a81cf0171 0x85253bc2450511 0x1654004497f92fe) (w 0x29ee21c80da94f3 0x29f636d81a30d69 0x5ac53fc1270cf5 0x237a2afc55f1503)) (q (w 0x164c3b24a8388f2 0x236623288d8950b 0x1ba2455c8ab0601 0x8cc4554a87887a) (w 0x27f43fa82869157 0x1fd6122843d0346 0xa1c2ce879b098d 0x22aa263c1a3048a)))) (q (q (q (w 0xf5c011459d912a 0x8b42ce4a898616 0x1acc0f186bc8b3b 0x8b413b81969517) (w 0x1c1a546c2330a72 0xa9c46f86c1098e 0x1c64369870f032e 0x1ada547c29f0892)) (q (w 0x1bbc36386e90fea 0x65c15388df0dd6 0x1fd6351829f0892 0x2a460c581890c71) (w 0x5740ab804300c1 0x2a5613a81969527 0x12740e682290fe9 0x147c28e8a8d095a))) (q (q (w 0x60c32344ad8a36 0x151c21547f58302 0x8b451f4a8d87f6 0x19940d1898a947f) (w 0x2a3432e866b0cb6 0x15ec31a859f0efa 0x36c3518a8f0a8e 0x1bd2546c29f084a)) (q (w 0x1ae436486f7098e 0x2a343db86a50df6 0x28fc46f81970562 0x132c114822d070a) (w 0x12b41ff85350466 0x147c2ce829f05fe 0xbfe28d851d0892 0x12b610a878306e1))))) (q (q (q (q (w 0x65a263c1030531 0x8cc17f84cb949a 0x26242bd42ff845a 0x1e0e542857a8a6b) (w 0x5ca3dbc5410a79 0x2a160ba89898036 0x99e0e08267031d 0xc2137c07704dd)) (q (w 0x1c02051c3370146 0x85c3b286bd0346 0x10d429989f8951b 0x27e624f89fc8a67) (w 0x2a3e2a0838f0b99 0x161a54bc74b0a19 0x10042dc4a998802 0xfdc4274a9b8806))) (q (q (w 0x2a662018a98909f 0x6a2220c5db0881 0x6a61098215001e 0x84e22e81d1118d) (w 0x2a7615182a10ab1 0x6a254fca990a55 0x12420d4c5530afe 0x4cc411457f8be2)) (q (w 0x2a8e096854a9543 0x15ea4ffc1ad13fd 0xe9421c49439286 0x10d420483aa954b) (w 0xbc44b14aa78872 0xb2c3c4816e9553 0x27de27b89f68f13 0x152a555c3ab0871)))) (q (q (q (w 0xca42d8454b81d6 0xd41ea80ab001a 0x10b4217852f06ae 0x52c0a4816b02d2) (w 0x15ac3d2877d0c46 0x101416485a70b42 0x150c21082e3024e 0x2ae1058152806b)) (q (w 0x13c20a4c27304f1 0x1d7443c414b879e 0xa8c0cd828684f3 0x8640b3828c86af) (w 0x10860958aa287ab 0xb840d0819b0aa6 0xb34163899f07aa 0x15ec2b0859f0b26))) (q (q (w 0x152e074854a8b43 0x7840d0819b1035 0xacc180487983b6 0x1fde0f187f6933f) (w 0x52e268814b09a9 0x63c21f84ed09a1 0x1b42aa4aa38bb6 0x1dc3c44aad80e2)) (q (w 0x2abe15d85168f13 0xb1a558c0e312a9 0x9c44374ab383c6 0xffc41b4ab58a2e) (w 0x9b41398296956f 0x6ae0d58a0e9573 0x5b40cc80dd0535 0xebc2054abb8432))))))) (q (q (q (q (q (q (w 0x25fa55ec439086a 0x1ccc218497f83c6 0x15442b4812e957f 0x15a61ca8716825f) (w 0xc2560c0930441 0xe2c3264ac38672 0x21c24dfc9bf0c86 0x150437c4ac5872a)) (q (w 0x2b261c686d6958f 0x28ac3454acb8862 0x2b3623c85189457 0xa6a15ac2b50a2d) (w 0x1f342bd80dd11f6 0x2b3e0d88a0e91f7 0x14ac29783550401 0xd5646b88668403))) (q (q (w 0x2b4600180050289 0x552569c4fb0a2d 0x34c08b4ad581aa 0x168e2d1870e95af) (w 0xaa6154824f14b1 0x1ce256cc94f0985 0xf7c08c4adb848a 0x1b7424f86de95bb)) (q (w 0x2b86102819695bf 0x28ca571c17f0ced 0x1dc36e4ae58346 0x1c2c2ce870e95cf) (w 0x5fc5404ae98e22 0x1b5c348867b00ee 0x298c3874aeb8d8e 0x1b4a576c7010e16)))) (q (q (q (w 0x2bbe36586cf14c6 0x18ea3cfc9ab0f3d 0x1902578c17f030a 0x150c38b4af3830a) (w 0x28bc34f4af58a92 0x1b3c0f1870a945f 0x2be6179896295ef 0x191c49a806b0eb5)) (q (w 0x2a3c3234afb8db2 0x2bc44b6863c95fb 0x1b1403b868c92db 0x2bfe3ae8a8095e3) (w 0xee2580c17f107d 0x5f433e4b03880a 0x11940cc8460960b 0x8ac1188a3c960f))) (q (q (w 0x2c261158196947b 0x2c2e0c1817f0ca9 0x2c2c32b81890ce1 0x197c1fd86e2961b) (w 0x2c461c5873e961f 0x130c10b84711349 0x2c4e1fd86d2934b 0xe3432883fb0c71)) (q (w 0x2c56216842f161e 0x2862bb85670141 0x2a4432a818d0c75 0x19bc1fd871c8acf) (w 0x2c5e39e8b149523 0x197258cc9e9106d 0x10143424b139626 0x2c0c3344b1b8e3a))))) (q (q (q (q (w 0xe2c3954b038caa 0x1094216842f161e 0x6140c68656963b 0x18f40c18638963f) (w 0x1ac3224b1f963e 0x2b7c3724b218dae 0x197c0c486789647 0x19a40c48682964b)) (q (w 0x2ca655c8a0e964f 0x14c63728adf0a61 0x54c0ac83df01b1 0x26ac4df8abe95bf) (w 0x1bac2ea86ec957f 0x26cc3ca45d58c8a 0x1dc4d94b2b935e 0x1d6a0b4c16d02d2))) (q (q (w 0x5724d9c067072a 0x2b2a596c2f500ba 0x56a565c645138a 0x21443784b2f882a) (w 0x10944f4856d0b9e 0x2cc60c18aeb10a3 0x2aa599c35d00a9 0x1ccc56540ab85ea)) (q (w 0x9bc36b47339356 0xa5c06e8199166b 0x26ac10b4b378532 0x2cee26c887c9673) (w 0x229259ec20f113d 0x2cec50183e508ae 0x136e26d887c967f 0x60c59b4b3f967e)))) (q (q (q (w 0x1ccc11b88c6966f 0x60c08480dd052a 0x2cdc27084e307d2 0xf8c2314b37967e) (w 0x8ac59c4b418526 0xffc58e85d90b26 0x6dc004822d165a 0x3645a0829d0332)) (q (w 0xf0426f8b31032e 0xa9c0c18109078a 0x1cca596cb37055e 0x2ce60c181091612) (w 0x2ce406e8b2d07d1 0x2cb659b82a7055e 0x13841478887118d 0x2cdc15382af165a))) (q (q (w 0x136e26d8866851f 0x2cb6147820f055e 0x93c27185d71671 0x2cb4147820f10ce) (w 0x65c06c80aa8baf 0x2b4440183c11662 0x83c14e861d000a 0x2ce406e828f0212)) (q (w 0x2ae59685d7054e 0x2ac147c4e307d1 0x175c1538b3901ba 0x8c439940ab965a) (w 0xa6c06e8b3f0baf 0x1452401c2ab0362 0xa6c1f481cb09ba 0x287c43045158532)))))) (q (q (q (q (q (w 0xaac28a81051676 0x3742eb45159006 0x1e842ec45158a2a 0xa6a2ebc9ab1596) (w 0xaac28a87a1838e 0x2ae0c181090156 0x10c432285d50ad1 0x5b403386448a2b)) (q (w 0x17562ec85770ad3 0x2cfc26d48038a2a 0x26cc32844db841e 0x2a441fd872b0e1e) (w 0x42421288031626 0x2c044e148618306 0x214441b8a1f9626 0x35c13f4b0193d2))) (q (q (w 0x132448184d70732 0x15a206bc88705e2 0x240a13fc18310a2 0x9fc06b8a05131a) (w 0x219c14b831b108e 0x218206bc0ab041e 0x35c1278197045a 0x35e06e84db0a42)) (q (w 0x135e11588bd0601 0x20f424a81e30da9 0x17b43a6843b0dd6 0xe042e7833d0742) (w 0x18c376842d0706 0x27a4428816d143e 0x219c18d823709ae 0x60c0848425041e)))) (q (q (q (w 0x93c58443a181ba 0x148426d80d70742 0x4244e240d78156 0x136e27188428743) (w 0x136c0dd84e31019 0x83c06b82990536 0x26344b940d78156 0x214605580d70526)) (q (w 0x2cba430c2a7110d 0x10524c6ca0106b6 0xe0c024815b06c2 0xbd4004805d131a) (w 0x9fc25b819701b2 0x424212820f012e 0x4242128b0084ff 0x1740ad498d8306))) (q (q (w 0x65c004884905ea 0x1db41f083dd096e 0x109413f83e309ca 0x21844c68b0901ba) (w 0x41407e8851088a 0xabc15380dd0522 0x176055852101ae 0x8dc49388470539)) (q (w 0x56e42184db0636 0x203418e8927108d 0x8dc147829d0c3a 0x174055820f02b6) (w 0x24a426f874c82b7 0x9fe29088430636 0x18721d0c3a10a29 0x9fc147829d1012))))) (q (q (q (q (w 0x2ac107805d02b6 0xe8202ec0d7055e 0x37452282330baa 0x17411885210306) (w 0x17602e82ab0f42 0x2ae07e81050011 0x229202ec52300b9 0x60c59540d788f2)) (q (w 0x56c26b889e82b7 0x56e157820f01ae 0xd243a4807d113d 0x29a40ad80d70012) (w 0x56e157820f10ce 0xe8620281270fd5 0x149a1f0c07d0e91 0x174501802102b6))) (q (q (w 0x9b448b415b81ba 0x56c06185d584b6 0x2714398415b80ba 0x1e4c031838502da) (w 0x2cd400483490e92 0x83c14b88670332 0x3740ad810501fa 0x1f320adc1090306)) (q (w 0x1d742b442979356 0x56c1538b090306 0x132404b415b81ba 0x1124107831b1206) (w 0x149a04bc02100ba 0x25ca0adc05d02b6 0x2ae418047318892 0x30c148829504b6)))) (q (q (q (w 0x1e7a0adc05d02b6 0x9411b84c9108e 0x1db60cc820f121a 0xa641f780cb0ba9) (w 0x1db455a8457055e 0xabc14c829b114a 0x175606583e887df 0x1740ad88e1053a)) (q (w 0x1c7401a86848edb 0xe54376479f8da6 0x210e39e84310c8a 0x6642eb87d71611) (w 0x60c02e815b07de 0x1db40ad898f0212 0x1c5c41a871287df 0xfbc40381ba8faf))) (q (q (w 0x56e0ad820f0eda 0x1c421f7c2a71611 0x1b7a3b6c6d503c6 0xd244854807935e) (w 0xc6c45c874c908f 0x23840db80088e9b 0x21460c98ace9093 0x210a470c23302b5)) (q (w 0x56c47081830462 0x260c2da83e89087 0x194403387cd01ba 0x283c0d781cb114a) (w 0xaac4288193041e 0x56c42183fb0462 0x1cca0adc05d0306 0x42406b80dd046e))))))))) (q (q (q (q (q (q (q (q (w 0x6642eb41af8306 0x16d606b829b046e 0x65c115873d1595 0x6bc2da85d7854e) (w 0x6be08480d70306 0x17429280970e61 0x6bc11b898f02b6 0x6be1168354812f)) (q (w 0x26bc3714355855e 0x25c43081ae8b6b 0x1b5a04bc15b041e 0x1cc60b681af80ee) (w 0x27a421685d90aee 0x109406e8abf09ae 0xabc0874733855e 0x21cc1ec8516821f))) (q (q (w 0x18c1c0839b0616 0x10b42ec857702da 0xc6c44f84d713d2 0x43c06e8733062a) (w 0x83c15785250892 0x135c58c410f884a 0xa4c4634315884a 0x37455f83150737)) (q (w 0x112404b8183021e 0xc5602e815b0a4a 0x175c14c8a671679 0x1740ad810f062a) (w 0xc5604b81090306 0x1d322ebc7d70e29 0x43c18a85250892 0x25c0ad805d0306)))) (q (q (q (w 0x121418388ec821f 0xabc433824b114a 0x1934327872e8497 0x219a18ac6510e82) (w 0x1df428a83ef14ce 0x43c10785250c6a 0x43e0ad8183012e 0x11244b98231157d)) (q (w 0x6c4537852501ba 0xc520c8c2ab0322 0x3743e680670462 0x1e8439a86190e7e) (w 0x8cc1558191148a 0x60c02e815b021e 0xd3401e85b0821f 0xfb4186837506e6))) (q (q (w 0x37406f80e302d6 0x60c58785b500ee 0xfec08483f907e6 0xc5622b88b68323) (w 0x235c0cb8a0309fe 0x296c1578517114a 0x56c02e8109138a 0xf6445b4375821e)) (q (w 0x145c1f7c31b10e6 0x13041c8857888af 0x127c248821108a6 0x14943874391887a) (w 0x1f3403883910a2b 0x1cd42fb871501ba 0x18c42f188570bde 0x10f428a439186da))))) (q (q (q (q (w 0xc7430e823b09aa 0xe441f483ed077a 0x1e942e287e10322 0x1c9c38c863510ae) (w 0x25c1ba824b1522 0x60c0848425041e 0xfe41f9815b00ba 0x8cc04bc10f07f6)) (q (w 0x15e653989c486eb 0xc340cc87470a29 0x6441c883ed0536 0x1c6431a87a50b8a) (w 0x15e45228a910e4e 0xfec04b82ab06ea 0x56c08783f307f2 0x60c084842500ba))) (q (q (w 0x25e39a851080bb 0x43e11988611155 0x1d74398415b80ba 0xdd623380968323) (w 0x6421c8c51b00b9 0xf1a288c0dd0306 0x1d3407e887315a6 0xe6a28ac51d0892)) (q (w 0x112428a82af0556 0x174288839b8a3a 0x14e2288c39102b6 0x65417984b307ae) (w 0x137412d89d3078e 0xa641f485158196 0x147428883910af3 0x24ba2dac15b00ba)))) (q (q (q (w 0xf1c1eb819705ee 0x12bc55b85388e5f 0xbdc39783c30616 0xa9c45c8501032e) (w 0x16d41f482ab055e 0x144402e83910306 0x13ec18a8a0e8787 0xc56452851709fa)) (q (w 0x16e40b68ab102d5 0x12b42c8833f0f4a 0x1c3c03b838b0eca 0x1cac5898b0f0b46) (w 0x60c0848425062a 0xfe41f9820f0a3a 0xabc4e2431587f6 0x1d3218ac109062a))) (q (q (w 0xcfe28e844908ae 0xc5419f82af0e99 0x17428e84490786 0x15e218ac39102b6) (w 0x64628e819101ba 0x65c39f822b137d 0x6460c882a70556 0x6ec433800504b5)) (q (w 0x145c27e8a0f0396 0x171443d41cb914a 0x26bc1c5863501ba 0x10943958b0f00ee) (w 0xcfc15781ca867f 0x60c084820f0322 0xc541c8815b00ba 0x21f427e825a8323)))))) (q (q (q (q (q (w 0xcfe07e88c310ce 0x13741e1c80d10a5 0xcfc14c829b0a2e 0x33c33b433f841e) (w 0x21941e985b912aa 0x1bc437686e90726 0x1e543e6885500e2 0x33e39f883706a6)) (q (w 0xa6414d85150785 0x83c28e80cf01ba 0x2552067c183067e 0x3743ca87cd00e2) (w 0x184c13183bd07d2 0x12541a885870b72 0x10f42f787e113fa 0x1c642d1870f10ae))) (q (q (w 0xcfe28e8b130e4e 0xfcc1fc83fb0396 0x60c0848425019e 0x1ba2067c20f0a52) (w 0x72e37886ed06ea 0x72a1a8ca810d8d 0x72e06782af053e 0xfcc1fc83fb067d)) (q (w 0x64406782af0396 0x10941078391062a 0x17429481830212 0x1a4402e851f02b6) (w 0xc04118896680bb 0x2cf2084ca3d019f 0x120c1aa415b855e 0x6440e8824a8323)))) (q (q (q (w 0x19c4bf41cb914a 0x26d4341864d05c6 0xc5638b86cf0e16 0xcfe55482f5032d) (w 0xd4e0cb82f11619 0x19821aac2a905f9 0x136c575439180ba 0x17642bb80f714b2)) (q (w 0x10944b389e9085a 0x200a1e1c3910602 0xa6c06e82330462 0xf0e29083c30362) (w 0x82431c823106a5 0x2aa40cb43538602 0xcfe19f830087a7 0xd5419f81b11429))) (q (q (w 0x614180820906a6 0x1a0a1a9c05d0786 0xd5638b86cf006a 0x18ea1e1c27b122d) (w 0x9b452c4483806a 0x12be4c78aea895b 0x8241e984ad05f9 0x214402e86610602)) (q (w 0x78c29a435386a6 0x18e426b8654895b 0x19a433389b30742 0x13021d0c65d0cde) (w 0x90455144d795b2 0x3dc1478a5889b7 0x288a27dc05d0cc2 0x2aa4507850181ee))))) (q (q (q (q (w 0x1e9407b84ae8a23 0x8dc42885110c6a 0x12be27d805d0cc2 0x13ee0c280671575) (w 0x65a288c7870f9d 0x145c0ad822b0b66 0x4c4d2415b90a2 0x1f3410b81e1015a)) (q (w 0x19c1ca84fb02d6 0x17dc2258281030a 0x164c31a87a50e6a 0xd2400442818af6) (w 0x14562ca879309f7 0x109c28a84291639 0x65c12e84d7070a 0x17dc14086390456))) (q (q (w 0xfc447287350b9e 0x1484428815b0cda 0x19a432e866f06a6 0x292a0adc05d095e) (w 0x2f2140c52110a2 0x29641f4811b07b6 0x56c14080bd81ee 0x199c4d9863882b7)) (q (w 0xa0632e866f0cd2 0x3dc14d81b10a01 0x8c41d043538502 0x174257815b06a6) (w 0x8ac5548a248743 0x1741a983a1017a 0x283a0adc15b095e 0x119c3f8435390de)))) (q (q (q (w 0x9406589828743 0x29641f683e90536 0x2904507442981ee 0x285c19f44af90ce) (w 0x135e24f8918867f 0x83c433824f032d 0x145623387528a03 0x19fa19fc33f0721)) (q (w 0xd63658709006a 0x219c44784dd0a2d 0x13760ad820f0722 0x83c433824f110d) (w 0x120c320457982b6 0x15e41aa83a10ca6 0x13743cf87350bee 0x83c433823b006a))) (q (q (w 0x285c0ad833f12da 0x82428040358722 0x56c01a82310602 0x1c2c52f8058806b) (w 0x13a44d143558e26 0x1c0c38487050e02 0x56c10784288907 0xd634880350722)) (q (w 0xd20adcaa91431 0x8ac1404429947e 0xa9c0cb86570a42 0xd415684290556) (w 0x136c3a1428180ba 0x13a4312852d1532 0x215c3f087350c46 0x63c3a18a9e89b7))))))) (q (q (q (q (q (q (w 0x13bc24f84da89bb 0x119c23884dd05ba 0xfdc30c86230a1a 0x19a441a873507e2) (w 0xa0433584e90852 0x7f4157866d053e 0x19bc15582a7032e 0x17401a82ad0cba)) (q (w 0xbe44538390806b 0x20fc33d4035806a 0xb7615688f28503 0xe44214c2ad0179) (w 0xbcc5124035806a 0x21621c8c30105ee 0x137601a84db855e 0x197c581838b0ba1))) (q (q (w 0x199c06b8669093e 0x195420280350a4a 0x115c02e866f09ba 0x115e01a8523055e) (w 0x19b422b85230395 0x72e01a805d041e 0x8b411988d714b1 0x127c3134457855a)) (q (w 0x216458d812289bb 0x1c5438787350c46 0x149422b82dd0e3a 0x48e01a81cb055a) (w 0xab4091820f04a9 0x285212ac0350396 0x644125819310de 0x1bc401a82ad041e)))) (q (q (q (w 0x48e09181cb04aa 0x72e58584db0cd9 0xba41758a45032d 0x2164342424b922e) (w 0x5fc0e582ad0496 0x48e01a805d0246 0x18920e5c06711f5 0x1014291866b1142)) (q (w 0x19bc01a833f0caa 0xdca125c12300ba 0xc3418d865f071a 0x1f342e280dd07da) (w 0x17431c80670c6a 0xa9c15581970456 0x8b433442558496 0x1cd430c850d0e52))) (q (q (w 0x148c33584e9106a 0x19bc091803504aa 0xa9c1558197053e 0xcfa091c05d0496) (w 0x6145858639147a 0x2f2091c05d0246 0x48c05ec2ad10b2 0x74422e4123806a)) (q (w 0x3dc537424b8362 0xd428f812284ab 0xab411682548247 0x181c532858284ab) (w 0x95434a81910f92 0x148c34d820f0a4a 0x48c01a805d0cae 0x64456286988323))))) (q (q (q (q (w 0x21644b68671080a 0x17432b82ad0d3e 0x646091863d006a 0x64212ac2ad0249) (w 0x48c32b82550a3e 0xa6201ac05d006a 0x17601a8103051e 0xc00e81430ed5)) (q (w 0x259412d84c68247 0x263c58b4191948e 0x6444f485670206 0x109401a805d01ae) (w 0x646081817281af 0x9564b28233095d 0x12bc0dd824d0245 0x95411981030536))) (q (q (w 0x35c02e8035041e 0x28dc2028a3880bb 0x270a06bc8370e7e 0x35c58a8a91080a) (w 0x35e39a85cf0ace 0x1a0a091c4e10495 0x1bb2125c63b072a 0x956171824d8ffa)) (q (w 0x2822147c1330f4d 0x17401a889f038e 0x1ec491405d841e 0xb7603f89c08537) (w 0x20dc593862b1649 0xd407c82dc867f 0x74004405d80ba 0x5cc0bb804901f2)))) (q (q (q (w 0xd402e80f1003b 0xd4523800880bb 0x646099819081e3 0x3c407fc0ff12d5) (w 0x22078c0350322 0x64602480991256 0x5cc0bb80491116 0x3c401a820f0206)) (q (w 0x140dd80c688af 0x6ee0248142800b 0x14081817302ee 0x83c0788457098f) (w 0x17602e82ab006a 0x40c424813302e5 0x6440bb40f1948e 0x238c22bc10302e6))) (q (q (w 0x144cc817689b7 0x205416e40058206 0x17601a805d0206 0x1406328806b0dc5) (w 0x266c14e82d302f1 0x5c05142d3836e 0x28e211826e802f 0x213a137c2b714e9)) (q (w 0x15144f9441f883e 0xe862a283a08af3 0x28722c1c2731475 0x108c4d74591859e) (w 0x9e621182788b2b 0x332050c1810141 0x30453640cd830e 0x107e2a3841e8183)))))) (q (q (q (q (q (w 0x222d9c5410b99 0x5cc16985b5827a 0xeca169c1030fbe 0x27440bb43b3860e) (w 0x1c0a2e8c7df02e6 0x1721aac71506aa 0x17601a81030ba2 0x1746320818d0cb9)) (q (w 0x29322ecc20503f1 0xaac07c4613854e 0x40c0bb80051332 0x144be8848800b) (w 0x5cc0bb80490a3e 0x40c00e462b8206 0x18ae28d862a803b 0xd6107803500ba))) (q (q (w 0x254202ec49f0ded 0x8cc1168197054e 0x1c6640086cc8cd7 0x23fa394c851113d) (w 0x12404c472f81ba 0x4de12981368e67 0x94e04b88351491 0x1cf633381810c95)) (q (w 0x18923aec1810c75 0x1bf437d86ff13d2 0x1e7e42086568ed7 0x1e8634f817b0d0d) (w 0x1f2634c817b0d05 0x1f5e17582e9032d 0x1d723f8c17b107d 0x5ca3aec79f02f6)))) (q (q (q (w 0x15e2399c1770e66 0xe3c3ad4579893e 0x20363fb86ea9007 0x293a000c0010491) (w 0x14b2124c09704a6 0x1f0c52b483f93ae 0x1f0e1118225032e 0x25b43238b050d25)) (q (w 0x10e4508811e9083 0x92612485d69087 0x22f22ebc2290d45 0x1bda424c2250446) (w 0x1bd437e86ff09ae 0x72c34e44d78df2 0x72c326484f8ca2 0x130a0e5ca270d32))) (q (q (w 0x21be23388538c6e 0x1f2643787c90cd1 0x120c3e4886f0395 0x17dc18082e905b2) (w 0x213a0e5c7350c46 0x1a1434e823102f6 0xc040e5866d0fae 0x72e01a84d7003a)) (q (w 0xd5438182610b5d 0x2bb429585b30946 0x7f427486250a1a 0x2a9411c86f30dde) (w 0x27641e483d710c6 0x10d41c283ff13d6 0x186431187e10872 0xd426b873510ae))))) (q (q (q (q (w 0x72c37882ab053e 0xfc13281e88397 0x1244296850d0382 0x1e8c30d844f091e) (w 0x17e42fd87210bda 0x10f427484bf0bee 0x1ab43548467093e 0x1aac35786b10d4e)) (q (w 0x1024469830a83d3 0xd564128439086a 0x7a401a81cb09ae 0x5ec33e41cb857e) (w 0x13a43928a9683d3 0x1bec37c86fd0dfe 0x148c29281ca8793 0x72c4a887ae8397))) (q (q (w 0x123e186889a8907 0xaac15387ab0395 0x12ba05ec0bd0906 0x11420e5ca0f038e) (w 0x66414a80cb0fca 0x96e1368a0f04b6 0x17dc37985790dd5 0x24ea14ac6e90e6a)) (q (w 0xa54376448383c6 0x128e11d84e4852b 0x10e214ac2950de1 0x279437344af876a) (w 0x13ec00480d7068e 0x188c41f849d0936 0x6cc113821b0e6a 0x9b452c8a6910ce)))) (q (q (q (w 0x2ca410481c705fa 0x111c14a830105b2 0x35e14a8521017a 0xa6433780dd0fe1) (w 0xc0434f825b14b2 0x18c42bb85e3003a 0x1b5438486870af6 0x35c38b8a490a42)) (q (w 0x2bba06bc295017a 0xa7c36884e90e96 0x19fc17186248367 0xe141ff88b50e0a) (w 0xd41e48439086a 0x6cc3db85fd053e 0x1a8a0e3c0bd01ae 0x65c0e3825b8446))) (q (q (w 0x71e06b82ab054e 0x10d417183ff0c49 0x1cac3898683088f 0xa7c0d98249038e) (w 0x6ce05e80d7055a 0x17dc54888530dfd 0x292438d873504a6 0xab414f81b30e2e)) (q (w 0x35e14a852101ae 0x72a0c9c1930355 0xc0417a82f114a2 0x1a8a05ec0bd01ae) (w 0x6ce01a81ab8f56 0x35c0d983550791 0x2f415582a7053e 0x2f637882950a42)))))))) (q (q (q (q (q (q (q (w 0x1a5c31e8a8f0d1d 0x85c0cc88c681af 0x26ac224857b0b26 0x1b24171876a8367) (w 0x9e20e3c6ff0cfa 0xe3c0504249824e 0x198441a86910c8a 0x26ac2bd86ef0dae)) (q (w 0x94e15588508143 0x49c14ac9e90fd5 0x19f436486930dee 0xf2601a876a86ab) (w 0xc5c24dc825095d 0x227c0d881d108be 0x1d3435183c9144a 0x2f429282e90892))) (q (q (w 0xf26180820905b2 0x117e34684ad0d2d 0x1974578817b11f5 0x2b9c10b44ad8cee) (w 0x12b42bd85930906 0x1a8c224874d08be 0x13ec1f080aa88bf 0x164c0d782168157)) (q (w 0x117c05586910af6 0x9b42c18a5914d2 0x2ca417e8199036e 0x8241e487290d46) (w 0x2f400e830105b2 0xb7446481908157 0x40c3ef817302ee 0x1a6406b869e8323)))) (q (q (q (w 0x10e43b783b481af 0x201c06e81b7904a 0xaac0d9426d8df2 0x1d340c880ab0d46) (w 0x2c2405e85250892 0x6ce05582ab054e 0xeaa16ec07712fd 0x25f403f43c9903e)) (q (w 0x40c0b9817708ae 0xf8605e81b311c6 0xc6c230829307d9 0x28457f86d488af) (w 0x26ac348875d04da 0x71c4f5848908ae 0xd41f08a3d053e 0xab415581b30d46))) (q (q (w 0x1be2050c0bd0156 0x28a055c6ff06aa 0x6ce32e86c502f6 0x28c2b785110db9) (w 0x197a051c12702d2 0x28c0bd866705ba 0x1a4433d81b3024e 0x1b9409387888147)) (q (w 0x1b54343876d0d3e 0x3740558aa50146 0x2ae440582990332 0x82417e824f0552) (w 0x148400e830105b2 0x222a051c6a3006a 0x247400441698092 0x5cc0bb804902d2))))) (q (q (q (q (w 0xa4c13f41698206 0x1a420d9c31b08c2 0x2a3c320427f852e 0x231a14bc6cd0d8a) (w 0x9fc06e829d09c2 0xa5c0cc855e84ff 0x1a443ae831504fe 0x14c213fc6f31356)) (q (w 0x15cc3d185c306e6 0x2c2413f42998ade 0x2ac4f584890366 0xa9c15682ab02d2) (w 0x148c35180350146 0x1f0c05e80a10a42 0x2bf437c40a1817a 0x22051c6f70db2))) (q (q (w 0x28c43f83c71122 0x194c0c082788147 0x4e405186e50cde 0x81409b8adf0242) (w 0x229c11c80d70416 0xd40c882ab054e 0xbb429283010d46 0xc0415382ab1612)) (q (w 0x148c17684490e9a 0x28e05080bd0a4a 0xb1423885551545 0x5ac28681e103b6) (w 0x38c06f8765042a 0x15dc30c87e1053e 0x215c47d87cd0b26 0x2ae274857b0e6a)))) (q (q (q (w 0x37e3c1870d0cce 0xa5c06f87830e79 0x60413640df9356 0x1a8a071c6690c9a) (w 0x1e0c36a40df81be 0x35c07180df0e22 0x112c224874d1356 0x1a8c05080f1006a)) (q (w 0x2f40518729055a 0xdec502845681af 0x37e18d874d0932 0x4de43f88251391) (w 0x1fd405541698d26 0x1a8c36486630df6 0x5a4156844b026e 0x1a8c01a80f10e52))) (q (q (w 0xab401a816901c6 0x1ca406b80df1356 0x28c07886a304a6 0x2ae37980bd0142) (w 0x35e4b38a57032d 0x2f412980ab0456 0x1bda055c0a30142 0x21aa06fc6c915f6)) (q (w 0x38e44f81b10246 0x122450283050c2d 0xc2a078c5210366 0x36426f89cb118a) (w 0x36614980fd118e 0x3641f688251301 0xa9c06f896710fe 0x38c15580f1055a)))))) (q (q (q (q (q (w 0x1a8c05e8521006a 0x2ac08486ed0de6 0x2f2050c0a10146 0x28637880a10f86) (w 0x35a051c2a712c9 0x111c34f40ab845a 0x2f634686710d36 0xa9c180859110cd)) (q (w 0x284119822d032e 0x286c3dc89aa81af 0xd40e340d980c6 0x112416940df8d46) (w 0x8dc26d40e38a4a 0x218447d40e381c6 0x10a411980d90eba 0x37c11b866b017a))) (q (q (w 0x28406b80e30cd6 0x1bc405082330156 0x1f3c31d40bd8d46 0x1b1c540806702ce) (w 0x158437986eb0ad2 0x1d7431a857b0f4a 0x1a8c21482370d22 0x148c2908233098e)) (q (w 0x8cc05580bd0142 0x1f3c33d40d78142 0x1e1c53f86f30dd6 0x37e3638a810ade) (w 0x7611988610039 0x38e35180350dcd 0x364348875d01bd 0x14840718429046e)))) (q (q (q (w 0x8cc00e80ab0d46 0x28405e80d70a46 0x2ae1558192803b 0x7605082290039) (w 0x8ac3f940a18a3e 0x65c37b86930eca 0x1a2434b40bd8d92 0x35c3ae835081af)) (q (w 0x65c11587911356 0x164c05e8435081e 0xaac31a857b0f4a 0x184c00281cb055a) (w 0x2843518035003a 0x7428d801d0a3a 0x19c40c3863c800b 0x1eba050c75d0f3e))) (q (q (w 0x1600e80050c26 0x7206bca7f0d21 0x164c05e40d9821e 0xd430982530af6) (w 0x147c351862b0a36 0xd600e80050a3a 0x2f635189ab0f05 0x1a5c34082490c95)) (q (w 0x2c2426d40df8dba 0x14129801d0c26 0x3c6207843481c7 0x8ac05080bd01bd) (w 0x1b1c0788429032e 0x1124129874d01c6 0x147428f8613006a 0x7428d801d000a))))) (q (q (q (q (w 0x112405581b4806b 0x147401a851b0a3e 0x1606c801d000a 0x31a00ec3850b6d) (w 0xdfa01ac0f90bca 0xd2404689f106c6 0xbc05440ab83ea 0xf1c1838a42805f)) (q (w 0x2f602989128153 0x121a054c0a907d1 0x187c1bd830506be 0x1a4421186d6818f) (w 0xfb41e088ca81b3 0x4144a640238046 0xdea06fc0ff01b2 0x1341c040e38282))) (q (q (w 0xf041f180e2809b 0xf8c02680e381b6 0x3c606d83c10282 0x157207cc24f09f1) (w 0xa443c740ff89ea 0x10d420483dd09ca 0x3c453d814101f2 0x148c28d8521088a)) (q (w 0x3f408180d90012 0x36a078c0df01b6 0xf041f440f99272 0x254a082c14101fb) (w 0x138c185861d068a 0x247400483e90782 0x3c43ff80df020a 0x295430e410981b6)))) (q (q (q (w 0xfa41e2800909c6 0x37c078810901b2 0x1ffc4e783e881e3 0x21a445489848213) (w 0x10f431187210c0a 0x36a087c4e91166 0x50407c4123886a 0xd4a07cc0db1212)) (q (w 0x19ea09bc4ff055e 0x1b1c48a816985c6 0x102426185f90f46 0x149453d83850282) (w 0x102c379810f0dd6 0x14ec233812307fe 0x244437786ed0dd2 0x64606d80f101b2))) (q (q (w 0x157407c81371021 0x1bc407880d91222 0x119445241378322 0x1bac21e849f0bbe) (w 0xe1418681370a4a 0xf741ec843307ca 0x157407c86f31022 0x1bbc48881910de2)) (q (w 0x14ec37480d90dda 0xed207cc0f101b6 0x25401a413791ea 0x37c00480df02ee) (w 0x40c41780f90206 0x204c054403581f2 0x3e401a810307d2 0x16b201ac0df01e2))))))) (q (q (q (q (q (q (w 0x31c189848706ce 0xd43ba80da8153 0xfb2078c0d9018f 0xeb419080f10206) (w 0x36c01a80c714f6 0x324535403581be 0x3c60b98177018f 0x29ec06d83a301b1)) (q (w 0x1d345a0851681f3 0x2c1c261419190e6 0x182c2c985fd042e 0xe1401a853b0c1a) (w 0x21f4378419394f6 0x1a8c0c984cf09d2 0x12643a4895900c6 0xef40c8843b0892))) (q (q (w 0x21cc1f78a7907da 0xc6c37686ef0de6 0x36401a80f901be 0xc6c1cd83ec8323) (w 0x64406c80f9006a 0xd431981408323 0x64406d8a7b01b2 0xd406f80f0806b)) (q (w 0xd601a810307d2 0x37e06e829f14ed 0x185a078c0350d6d 0xe8c054879306ba) (w 0x2a606c812301b6 0x1bb43a6810f0dd1 0xffc37584490152 0x102c37986ef0de2)))) (q (q (q (w 0x36c09180d91222 0x198413788428153 0x3c406d829f054a 0x64639b8a76821f) (w 0x119c363810f0a1a 0x21cc06e86e90a4a 0x2a241eb83df07d2 0x29ec1cb83a50282)) (q (w 0x13a405480f90dda 0x14ec488840b0de6 0x3c406c812301b6 0x17d2054c6ef0de2) (w 0x12f411d8603021e 0x1ba4222846709ca 0x3743798873093e 0x1bb41e083df07ba))) (q (q (w 0x5040828a890f22 0xe5c1d183a5073a 0x14ec3758a7b070a 0x3c406c812301b6) (w 0x2a2078c0a90de2 0x1572054c0f10a42 0x5041eb83dd10e6 0x3e61d180f1873a)) (q (w 0x48c06c80a914f6 0x1ac40140a981b6 0x194435786d30e2a 0x366371871d0e1e) (w 0x1baa082c1010be5 0x2482087c6ed093e 0x6c6054819381f6 0x42605480fb0211))))) (q (q (q (q (w 0xc1405481010045 0x145c3b984e48047 0x2a20d9c4f50782 0x1f3c35941b592de) (w 0x22c20e3c6bd0cea 0x1eca0e5ca8308f2 0xb8c0cc84590946 0x13c29386c70442)) (q (w 0x15f40448121027a 0x102c37980350d6e 0x218c1ee89570cf6 0x3ec00480dd07ca) (w 0x2a418583d707d2 0x29ec1b080db1512 0x169c2b580cc840b 0x80a066c2e30f9e))) (q (q (w 0x8f440d8057094a 0x1ac3b2858b0b12 0x66c06686d70252 0xd435b87230342) (w 0x1bac0f1867b05c6 0x1adc15286f307fe 0xec432286f1006a 0x15e3308a7b01b6)) (q (w 0x112411984c911bd 0x102c02b86c70a46 0x22bc06e886312ae 0x3ec0048033006a) (w 0x2a418583d707d2 0x29ec1b080db1512 0x1b1a02bc2050d46 0x208c090813d0fd6)))) (q (q (q (w 0x1bac02b83b50dda 0x19ec20586f307fe 0xfa407d800912ae 0x2a24054830b07ae) (w 0x1a8c53d836101b6 0x20e43914057840a 0x1bb42ad81e30dd2 0x1dbc06e80db075a)) (q (w 0xd435b82a514f6 0x146c4bc89ea819b 0x198406686a30112 0x6c445d86c70012) (w 0x234c19780230a46 0x36c37580a900ae 0x1b1a011c6f114f6 0x17e43d1825513c6))) (q (q (w 0x1bb4087807b097a 0x21b42328009076a 0xfa4431851301f6 0x1bcc33d83d707ba) (w 0x102c4ab830b1512 0x1bac1c280a90a76 0x29ec1b080db07fe 0x13641f240578046)) (q (w 0x33619a832f0a26 0x29ec011805711a6 0x25a406340238246 0x3cc457877902e6) (w 0x31e3ea80a880af 0x43e44083c110c5 0x29e4417880f01c5 0x6d41ce80a910e6)))))) (q (q (q (q (q (w 0x1392071ca7b01b6 0xc2c094c3d707ba 0x38c22285231032 0xe741cb80350362) (w 0x38e0118a7b01b6 0xde40ba85b50a4d 0x50408483d707ca 0x6d41cb80a901c6)) (q (w 0x1e440118a7b01b6 0x8e091802301b6 0x2112071c9570869 0x4044b541b183e2) (w 0x80e19783e4836b 0x8a102c0630eb5 0x1cbc2ff423d8a42 0x18a42cf856114ee))) (q (q (w 0x8f417186ef122a 0x1bcc1ff80a90cf6 0x234a124c0350d6e 0xa941248957047a) (w 0xd435b86f10d8e 0x9263308a7b01b6 0x5d43c381210591 0xed4144807b0b32)) (q (w 0xfa443680dd018e 0x19ec1eb82e310c6 0x24fc4ab830b0f82 0x1bbc47388d3048a) (w 0x1bcc35b86c7047a 0xd8406d80a9006a 0x1494091824914f6 0xd8c4f840358046)))) (q (q (q (w 0xddc0ba8143009e 0xf5c43983e506f2 0x2a40a089570212 0xe741d183970046) (w 0x10d453d80db006a 0x2440bc403581b6 0x149401140918202 0x15c0544035806a)) (q (w 0x14740114035806a 0x3ec3af4023806a 0x5da01ac9d90286 0x1dbc18540578fde) (w 0x102409880570182 0x1cd2054c361006a 0x14044bf40c18046 0x21e414540c78e1e))) (q (q (w 0x18c44a1880d0f0a 0x1ac4bf40db8046 0x1ad435e863f0213 0x194c08486e48247) (w 0x48c06d853f0e22 0x2c8410a4109818e 0x14f42cd879b0582 0x71c3de41318046)) (q (w 0x12e442b81310f0e 0x1a12098c0230762 0x424098853f05c6 0x8a435183b10de6) (w 0x199a084c1330242 0x14fc152894303c6 0x1a8c06381230de6 0xa7c180822905b2))))) (q (q (q (q (w 0x8c09083b10212 0x1c543f58684818f 0x1afa084c70f0e3a 0x1b0c35e86750fd6) (w 0x151429f87168247 0x66c170881a8263 0x1e1406d859b0516 0x195206dc0230c62)) (q (w 0xa9433386690fd6 0x1b5c1b9807501b6 0x4c429e85c30de6 0x89c35181090246) (w 0xc3436380c7076a 0xf5c06e810307ca 0x279c4ec81770ef2 0x2a401981330092))) (q (q (w 0x148c290851b07fe 0x10e41b083850242 0x40c0d940338046 0x1c1f483e508aa) (w 0xf5c08780ff0a26 0x255c1858533006a 0x10e41b08033019a 0x5ca019c5230a36)) (q (w 0x1baa01ac0330faa 0x1d943754075849a 0x1b5c1b985c70b26 0x1dfa054c3850046) (w 0x1b1436983730a7e 0xf9418686f30152 0x18c1eb86a3021e 0x27642be8385076a)))) (q (q (w 0x279c21c882502ea 0x208c29185210a36 0x2a60118033006a 0x854546871915ed) (w 0x14f42fe879b0de6 0x8c35180d90262 0xf9426f845b019a 0xea41da8335065e)) (q (w 0x15f403183850206 0x25e4206843902e6 0xd441180a90812 0x148c290851b0066) (w 0x7c00d83ec8067 0x1e1c0b482ca803f 0x8c53f82810ade 0x6b)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(2,136351723815006),(11,114910240563337),(14,932356183070220359),(15,1171591),(17,95),(21,905307647808536711),(23,7674750842310646415500),(25,1094498419341901983),(26,47152718916724435108225046),(38,936862535571259531),(43,87420973465738),(44,13651113095330943262770),(46,8634085101539662078048),(58,14020606488581077958716),(63,87420973490319),(64,114363102011527),(71,11745353863),(72,113810125045895),(75,4722911475605470642232),(77,927837191354318991),(78,13577312604388663763017),(80,711654513233231905),(81,12282405021),(85,76171182131349388753494155),(92,121508384153736),(93,66498742345067553988214924),(94,114363102224523),(96,3383424),(102,136905506824393),(103,12349317265),(107,86871888060443),(111,11437814574651831443511),(113,15101132957),(118,87421510426771),(120,9187559536327816519887),(124,1121520017106149583),(126,16309198998),(130,10671497351),(135,9187573055922254758088),(146,12550865041),(148,1094498969097773234),(151,2139948428184489377798),(152,138554572284025),(155,623997044361407779714067169424),(159,102265185861787),(160,123709286916303),(164,103915996782742),(165,921139219441970303187357696050),(173,16174522521),(199,222104838832168),(200,13909362977973501091862),(201,16308756627),(206,31131758528153741401669642),(207,13208413748962376736809),(212,747746613329252432065757265960),(213,12080971822),(215,113252852031503),(216,69520134529876093897367686),(217,75264598406561115225374866),(218,1302663),(219,1080987619452698768),(221,837755303000948879),(222,579425458483194356600140841094),(229,9187564043226314096814),(244,8264843959342521901081),(256,63140926257732844179407098236942032968),(257,14094573769),(258,43223710246207007517794351),(265,1117024664487215270),(270,842269347921682575),(271,12215181455),(293,8855139796093801996316),(299,851282596369686674),(301,1417262),(305,921139219441970303187357958226),(307,1819518574713471015),(311,15100879001),(320,86443951909967786085179414),(327,113810125070475),(330,41875225513251143328992567770589929498),(332,3200499980496587194246262611929348963983392782),(333,111611101716619),(346,136905573703833),(350,1116996073896181912),(358,4722789853673566847002),(375,139100771524753),(383,16980517096),(385,220457719136328),(409,896308694488260742),(415,4868288383326301830103629191413848),(417,1058459725644046478),(427,11437526291494759424041),(442,38690090848697360352739384),(456,16980050065),(460,132505379938511),(463,9298244509316563935374),(464,13577348635934461796369),(468,132506252378321),(469,123709286916241),(473,1008923428546789520),(475,1080987069898670224),(476,12987016787981905813536),(477,72543814313632103021019278),(481,136905640829109),(484,123709085106321),(489,94569275564185),(490,6288294709540321106910483858055195),(517,139103322218696),(521,139103053611165),(524,138553499295900),(525,106389641527148872540094481),(527,12987052816778052313120),(528,1751932692720738310),(544,222109000056931),(566,1612398074985767010),(570,36271648864101102147436584),(571,891425031574052344718489616454),(573,100067236438150),(583,581655),(589,1080987619453108368),(597,15503851727),(602,623996742093032377856596467912),(603,1080987070167130256),(613,139100570353832),(622,38690238436166247341867100),(631,14020088512500382261301),(633,139104933011688),(647,7627077366491404415415201427030088),(650,37783396483988588098994256),(665,16443515036),(666,576512432504389670),(670,28455207006),(677,1751930493697449994),(678,8633913992245169840270),(679,216055242899462),(680,218254266155014),(681,213308745809960),(682,222652312666118),(683,224851335921670),(684,224853617901608),(686,1121530463741853896),(688,3547451),(689,16711614633),(691,702645114417979425),(692,86443509188103419986173974),(694,3383583),(698,213310893555784),(699,3547423),(701,28992077918),(702,96217939001483),(703,1914089222441812010),(707,222656742391880),(710,1058442130840871051),(711,4722789847075960176654),(713,3547439),(714,4722722293080878473238),(715,8634085135073625366571),(717,4722789852024635015190),(718,16980582641),(719,3547447),(720,2596457942689168883803926728884255),(721,9150639005139001606187),(724,13872496542762679066649),(725,3350845),(726,623996742093032377856596476104),(728,3099395317538511470598),(729,563012083009699920),(730,842260551895761030),(732,224306009833544),(736,3023183),(737,3481935),(738,3514703),(740,3187027),(742,4722929494952654913616),(744,6862873421734660751393),(745,1135044011537178808),(746,12013715603),(747,1974318),(748,128654538793098),(752,3039591),(753,3449191),(759,3416427),(760,3481963),(766,3481969),(768,12322934001327489499150),(771,9298275992726473170974),(772,3449203),(777,16980041909),(781,3449209),(783,1053956675907190982),(784,9298244509318241714317),(786,4612231017210527318076),(787,4722929496601989464156),(790,126456051392551),(791,6789090952341408063623),(792,28186771550),(794,28723642462),(795,1843281),(807,9298248963432396005392),(825,6420169582762187407393),(848,6715398548333900587023),(880,9298248997517256466510),(911,1360112928807968785),(915,9150621011629736509529),(917,9150666047626010296409),(918,9298244509318241714379),(920,86445796584368559970574358),(921,7600842272124739649670),(924,4722789854223926706202),(925,4722911482202540408888),(927,4722803383716452892704),(928,8855473062466563088465),(929,37783101318056363772248104),(930,3481959),(931,38689869460746878073749542),(932,127007486197902),(934,9150675063626660593871),(935,13960339591),(936,115462009725075),(937,4612194984016132948048),(938,116562259992721),(939,954876934080757899),(940,1360143716006092842),(941,37783101309046964621795342),(944,13288808583),(945,9150666050929376960608),(946,1360145915297783822),(947,932354533937168400),(948,13893165158),(950,9298212957725321977899),(951,14027399318),(952,1085484072322023622),(954,16175079631),(955,10671571097),(956,10671562894),(957,113811198828698),(958,3514721),(960,16175079625),(961,4722848419710780170254),(962,3449143),(965,102814874558598),(966,87421711769734),(968,16980385999),(970,4722789838828884672534),(971,87420771614766),(972,14295441555),(973,3481903),(974,67705712620638843091812430),(976,9297870667660967288857),(978,3514655),(979,113810125045899),(980,113812004135051),(981,12081029288),(982,12416549017),(983,1474735),(984,102815008776326),(986,2892111),(989,114363102470286),(991,138555109933185),(994,13208413754460270542886),(995,8633787858466026315806),(997,8634085096041432768608),(998,4722789838828884639758),(1000,1116994424628682904),(1001,87421308977286),(1002,10671546506),(1003,12685107368),(1004,1918659564040838266886),(1005,32340684347767820887670790),(1006,87421510336535),(1007,12550660243),(1008,3416435),(1009,11142315338119445266446),(1011,132505044336841),(1012,13208332681418425950255),(1014,113810125013127),(1018,1008885483583037465),(1019,38689574254271261716135983),(1020,9298086821201158496334),(1021,132506252443855),(1022,14020088508102268911676),(1024,1657393389933256784),(1025,309519165923708230582120095758),(1026,16174710956),(1028,1368199),(1029,131953543463056),(1031,121510196502728),(1032,76171514204273412018962632),(1034,10671538323),(1035,16712081577),(1036,102266796662930),(1038,779209057533853835),(1040,9298244509318241820880),(1041,87421510361227),(1042,1843405),(1043,87421577486478),(1044,10671513742),(1045,1507501),(1046,932353984919879819),(1048,16712106153),(1049,6715263390866586460175),(1050,4612231017210527285304),(1051,4722803383716721393696),(1053,129206845071506),(1054,13356005721448725102666),(1056,1008893188419747873),(1057,68008866511830876163276934),(1058,8486322025257252274310),(1059,1058459725174284427),(1060,12685009053),(1061,900821639964467334),(1062,13577312604388730871887),(1066,16980050077),(1067,27918336094),(1068,12550865053),(1069,15200693646216236204092),(1070,932356186828890247),(1071,1950088878576943126),(1073,126457931743432),(1074,4464634545523806421080),(1076,13208413754460270772294),(1080,4722803383716721328160),(1081,15503868111),(1082,10671538315),(1083,38689094571355955815170065),(1084,2176963526717933445159),(1089,8117274542246028501131),(1090,990879339733221515),(1091,16174710952),(1092,132503567663257),(1094,76171514199766513923891408),(1097,1540153),(1098,16711622828),(1099,4722911480553876996176),(1100,12617875609),(1102,1666466560019808338),(1103,1080965077316993168),(1104,1507389),(1105,111225787599529900205940815),(1110,13652112894998512156756),(1111,14094164121),(1115,16242081990),(1116,16242237641),(1119,1228871),(1120,1630361895557636173),(1123,9150666051479267508390),(1124,15503376519),(1126,8855450582408893153424),(1127,132506252443860),(1128,133055135752393),(1129,16242057417),(1130,16242188489),(1132,136901546647657),(1133,15503450247),(1134,38689795628729639025369120),(1135,8560329705972183711912),(1139,1135044011537268957),(1140,9298280542513911357661),(1141,1135044011537342665),(1143,16711647385),(1144,16712007833),(1146,1135044011537080521),(1147,1612416766616059942),(1148,13208990287230585585702),(1150,16980385992),(1151,10671538203),(1152,113810125045905),(1153,127558852821199),(1154,10671595667),(1155,136903493353653),(1156,1139547611030405333),(1159,499769),(1160,16242041033),(1163,16711647415),(1165,12617719953),(1167,16174784669),(1170,113812742332555),(1174,15200693644017212915800),(1176,12617851033),(1177,84122572841096),(1178,8265069165717538734161),(1179,15101231311),(1180,139103322112200),(1182,16711647404),(1184,1035949424625959112),(1185,4722789854223926640666),(1186,205060126621702),(1187,1121523863249158325),(1188,113810125013137),(1189,13288923274),(1190,13892763783),(1191,37783396483989687744757812),(1192,12550865077),(1194,1842004685268148230),(1195,123709890822301),(1196,932356186829086859),(1197,896312544523829383),(1198,1044962122311000233),(1199,102815008792718),(1200,8634008583232654786698),(1201,12617949337),(1203,12684951709),(1207,13892837511),(1208,1896072624640639014),(1209,127008761307302),(1210,8523413689381267292294),(1211,114852675792886373519163437),(1212,87421711663243),(1213,1612398074918617126),(1214,10403102867),(1219,1878064824006098994),(1220,87421510344839),(1221,11437499272096421175334),(1223,15503843478),(1224,127558852665510),(1225,15638012054),(1226,13060772240176380764199),(1227,1360130521329614865),(1230,8486511180284925698087),(1231,16711647413),(1232,123709890879645),(1235,1121528814205796553),(1236,711647911263723535),(1237,927828394320977935),(1238,13577380161131920351249),(1240,4722830405312002252814),(1243,128656552321179),(1244,56826413423925238221193362),(1245,133055739748507),(1246,96217938935951),(1247,1080977169931051089),(1249,9150287705671201398812),(1250,136349643186265),(1251,91819892392071),(1253,1013422628717961364),(1254,102266325909520),(1258,138548934877277),(1260,138553566331036),(1261,6936818046562083356826),(1262,56826413423925238221193367),(1263,8486321992267675230262),(1264,828755250437603476),(1267,138553297805468),(1268,138553498763357),(1269,138553566240924),(1270,8633787863964255625246),(1271,127558852501670),(1274,905307647808536721),(1275,16712097973),(1276,109412398870107956040917039),(1277,8929260076152112398536),(1279,1121523315976298665),(1283,5829855740962542395422),(1285,1080981022584717456),(1286,128108541395150),(1289,13490110601),(1292,1974452),(1293,8892344068353730928655),(1296,136901748301977),(1297,6789158515682003042448),(1298,12081004689),(1299,1474705),(1300,828761847775830152),(1301,7600878300365559554063),(1302,14094033031),(1303,9298167906338033598497),(1304,16712007861),(1305,13208386729564038815782),(1306,102265051635847),(1316,9298276032309361516649),(1317,12349407389),(1320,12081029292),(1321,16309338339),(1326,1135041812513841332),(1327,9298249016208954138736),(1328,9150404784419448447030),(1329,113643749955257346237980728),(1336,86869069873182),(1337,16711999657),(1339,11437499272096421175318),(1342,8486430115490425069607),(1343,85765866643483),(1346,10671571079),(1347,126451555590243),(1348,121509726716039),(1349,8633913996085943459883),(1353,66498447197157976588845200),(1354,101716369670293),(1356,1824026575072108616),(1357,1837537373954220104),(1358,1842038771873669164),(1360,87421711687819),(1361,8195009592078595304595239553302568),(1362,15101190289),(1363,15100780689),(1364,12147990681),(1365,15101231249),(1366,1823983689688825871),(1367,16712106137),(1369,11585037196439035723823),(1374,16980385937),(1376,932341341542989959),(1377,1049431081818857606),(1379,1080987064529297504),(1380,113256207884305),(1381,7140022261010161706786314215211040),(1382,136905372786872),(1384,102265185853575),(1386,8117526745474831425676),(1387,6789217056979600720008),(1389,38689869402176441069002778),(1390,995412625906122888),(1391,56826155056903920744022156),(1392,12080996520),(1393,6862891410292029530143),(1394,108203104088588605979025455),(1396,1053910490579599466),(1400,7600896314764337471503),(1401,6862837367096501084191),(1402,138554572284001),(1403,8855491099955487432747),(1404,16980025497),(1412,12080971921),(1414,711654513232846881),(1415,9150512885652569923662),(1416,38689795628729638756933664),(1423,711652313672720417),(1424,113259361722383),(1425,9298240005716868702286),(1426,7600761203479598972961),(1427,8855139800492855271457),(1433,66800715464475091397607563)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2541437,get4 s2541437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2541437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a629f85410e29 0x78c2e183730db9 0x1a442b480350ae6 0xec41c285211436) (w 0x37401ac5d70046 0xf5c1f2830d07d2 0xcc21c851b13b2 0x9bc4448842818f)) (q (w 0xf7c01980c70142 0x10e41d888251512 0x1bcc28d89d913ce 0x89c35140c78a36) (w 0xdcc06dc07701b3 0x15cc2e186d70046 0x3fe01186910502 0x40e348817b0cc1))) (q (q (w 0x1b5c06d829902dd 0x374054867b05c6 0x29fc1ff851b061a 0x36e01185210d22) (w 0x11540d980c30251 0xfa41f285230a26 0x36c379410987ae 0x209401980c7076a)) (q (w 0xf941f48439070a 0x279c1eb88630212 0x31e28d89d90a66 0x1bcc29180350d8d) (w 0xd628d83b10142 0xed407f81030cf5 0x1b1c06380f7006a 0xf941f4830d01ba)))) (q (q (q (w 0x20944ec838507ae 0x148c28d89e70872 0xea421c40338066 0x31e01980358812) (w 0x8c3e680690c89 0x145437440db8dae 0x116c37586ed0de2 0xcbc06683e509be)) (q (w 0x8c1c28521066a 0x31c019843912ae 0x20da019c51b0de6 0x190c32f8b0f031a) (w 0x21c2063c0230db2 0x192c333838d031a 0x1e0a066c0230dee 0x8c06380cd1642))) (q (q (w 0x14841ff87bf07a6 0x31e28d80330832 0x1364066c8950a2d 0x1a8c063888d141a) (w 0x208411682330452 0x31e11b85210a36 0xf5c55087d307d1 0x31c1b084150766)) (q (w 0x146c0198419036a 0x3de0118634818f 0x191433080e510ed 0x1efc01186910d6e) (w 0xbc455483010566 0x1a4a07fc6d71432 0x40e58f86630fea 0x28c07f410982b6))))) (q (q (q (q (w 0x31c20c81091432 0x28e11b851b0066 0x1a8a063c8dd0dd9 0x15f44bc89bf040a) (w 0x1b7c00481331542 0x200a07fc6d90dba 0x191c084c6a300c6 0x4cc550857d12f2)) (q (w 0x48e37c86f70012 0x31a0b4c2f1133d 0x1b9c011854307fe 0x6d407f40c78dae) (w 0x2e207fc5210326 0x8ac0cb802d056e 0x197c321802d9552 0x3fc3478183030a))) (q (q (w 0x63433440b98db2 0x2a840b9864d01e6 0x191207fc0090266 0x2a844bc857d0212) (w 0x4260da80090266 0x192c079818d0ccd 0x240998aa102e6 0x6d409180ff0212)) (q (w 0x173207fc5210326 0x8c2a186ed0716 0x199c016864a8213 0x42434b8183030a) (w 0x31c05c80ff0dce 0x1bcc28d84190a42 0x1b1c28d80330146 0x8c002402d8a46)))) (q (q (q (w 0xc141838414800b 0x8c0d1858e8067 0x2e61d784388147 0x158a063c9ed0d31) (w 0x4c438e40ff8572 0x48e01188708213 0x1bb202ec05d0df1 0x289a098c6d70716)) (q (w 0x9ac18041b382d2 0x81618c8760838f 0x1bb211ec0d11265 0x1bda124c6f10a8a) (w 0x1a8c0f185a30a8e 0x151c373424d857e 0x88c512424f8de2 0x8dc081425395f2))) (q (q (w 0x2a6054810884ab 0x42632481a30c7d 0x1bfa136c1350eed 0x2b1c37f405d80ba) (w 0x8c318427995ea 0xa4640582bc84ff 0x27ea149c29f10a9 0xa5e01688631282)) (q (w 0x255a14cc6e10dc5 0x8c0b6429d9172 0xa9e011843082db 0x5aa154c0230859) (w 0x8c0b7416b8046 0xaae011842e82df 0xdc2156c0230855 0x8c1b942b98046)))))) (q (q (q (q (q (w 0xb2601187cc8583 0x106a165c023106d 0x8c41a42d38046 0xbf6011859a85bb) (w 0x15ea182c0230e75 0x8c42b43158046 0xd46011853c8643 0x1e52166c0230599)) (q (w 0x8c39f43538046 0xd76011875286ab 0x21921afc0230e8d 0x8c31343638046) (w 0xdc6011862486cf 0x1fda1b9c0230e71 0x8c2d943778046 0xdee01185a086f3))) (q (q (w 0x26c21cbc0230a69 0x8c4a1439b8046 0xeb60118ada874b 0x13721bac02306e9) (w 0x8c14043af8046 0xece01185688503 0x25a1f0c0231595 0x8c39840978046)) (q (w 0xcfe011833e87df 0x225a206c0231621 0x7340cb40238046 0x834289851909fa) (w 0x83649c89a70902 0x10cc47588e9052d 0x241a106c775041a 0x205c44384198566)))) (q (q (q (w 0x179a106c20d0752 0x1fec087441b90be 0x43e10688cf060e 0x83408787750059) (w 0x836034816c821f 0xb02211c06702d9 0x16c0aa4429891e 0xfcc1fc85b88857)) (q (w 0xfe618682c087e7 0x5da1f9c95507e5 0x1182216c9790faa 0x264c242442f87f2) (w 0xf3405a85b08863 0xf360e28474816b 0x57203fc07f0859 0x15dc18a40a7814e))) (q (q (w 0xb320b7c16f0877 0xfe41f3444783c6 0xa9c3da82c087f3 0x25841c144558716) (w 0x1166310815c88af 0x23f222dc2450519 0x19c0b5445f8f02 0x120609186e688eb)) (q (w 0xd42140c2810d8d 0x261c19044838bfa 0x4d44c4895e890b 0x38e3c080e2890f) (w 0x2162247caa91371 0x9cc4a34499856e 0x12b62f883508947 0x127c2a080c110b5))))) (q (q (q (q (w 0x32e0658258895f 0x237a25ec3950555 0x14944f784490392 0x87e10f83808393) (w 0x2b821a0c34d0681 0x48a1a6c301039a 0xd9a263c543080a 0x148c0e444d789d2)) (q (w 0x136613d85168393 0x12521e1c3c30a2d 0x217c18a4495895a 0xb3612282cc895b) (w 0x136e31c82a50ca1 0xcea21bc40f086d 0x641f6447f88fe 0x13864b8827e89bb))) (q (q (w 0x1992271c38b06f1 0x13d634a86f50306 0x1a7a27cc7cb0de9 0x1a5c34786991146) (w 0x13f602c86ea89f7 0x145c27fc3d9078d 0x26fc49a86f88a03 0x145633986a48a23)) (q (w 0x168c12685470d91 0xe3e1c782c0849b 0x1dea195c32b0799 0xe021e6c095104e) (w 0x245a1adc38306b6 0x8240cb452b8412 0x14ce4f487fc8a63 0x65a29ac0ff113d)))) (q (q (q (w 0xabe157852b0786 0x12f21e1c613032d 0x15041d744bd8a92 0x8e2a28022875f) (w 0xdd2295c8950151 0x152422a43758a8a 0x135e29f84d688ab 0xd32206c5490819)) (q (w 0xb844bb453b9552 0x1bc429f86f28a7b 0x157e3d786a28ab7 0x158e369853f0da9) (w 0x8cc1e1855b0009 0x10456f43c3845a 0x1b3c2a286d28ad3 0xf0c12480048ad7))) (q (q (w 0x1407f82af000b 0xabe4cb8646800b 0x13821e1c2970865 0x138637a86fb09f2) (w 0x7a658681e90cc5 0x13e633080e50d6d 0x51409f804302b9 0x5161528304827f)) (q (w 0x5aa2b7c1d112b9 0x298c34e443b8876 0x4fc0ab45738d2a 0x12fc1c58b22827f) (w 0x2aa442045798986 0x160e1c586ce8af7 0xaa415383891535 0xe6402687e68713))))))) (q (q (q (q (q (q (w 0x139c2ae404d8626 0x162e3ba82968b13 0x8942c7caf9032d 0xb446a45918446) (w 0x115a2ccc7910816 0x166421a459b8006 0x169e53f86c68b43 0xaf22d7c1e30749)) (q (w 0x25422d8c00505f2 0x70422745b38566 0x10f436545b7838a 0x277c35e45c38d9a) (w 0x2114012859a8b8f 0x1d622cdc0950442 0x23bc32d45cd83c6 0x21e41d245df800a))) (q (q (w 0x75c561437386e6 0x11b6232846c874b 0x15ca241c4830985 0x19c34c45738c0e) (w 0x150c57445e58c9a 0x2340d845e78a8e 0x75446341b18006 0x75c24445ed88ba)) (q (w 0x12ec26b41d78672 0xab606085cf055a 0x156409282e10ced 0x92c25d852d04ca) (w 0x92e0e2829f0972 0x12a44a7825f1545 0x2a6412584c1093e 0x142c0e2846f1536)))) (q (q (q (w 0x17dc20084e906c6 0x182406086230c32 0x19d20e2c54504fe 0x12a4125c005153a) (w 0xfdc2138a9b0982 0x151406085f7038a 0x19dc170824a838b 0xb8616e86848497)) (q (w 0x18244568379087d 0x30430c8a6304fe 0x2a642ba85db0b92 0x71417083f7084e) (w 0x13a42a284010806 0x2a8a0e2c67d0d0a 0x298c238894f04c2 0x12a427485450a1a))) (q (q (w 0x92c15f82e685c3 0x161c2d582e104ca 0x182425484a70b72 0x151413f837109ae) (w 0x30430c84e9075e 0x1a142a283f107ee 0x24b2125c1c50cfa 0x71412580c1055a)) (q (w 0x1a1427485450cfa 0x1d645568440838b 0x92e4fc81e30eca 0x87a156c02d11a1) (w 0xc6c48189730992 0x25d4010894c843f 0xd6c18542e192e6 0x80e101886285cf))))) (q (q (q (q (w 0x26b2173c31b05cd 0x73c018431b8b82 0xd8e4cf834c8673 0xbf21d7c27502a5) (w 0x21e41b98401921e 0xc542c98215042e 0x109e1c584c686e7 0x14e1c1805308ad)) (q (w 0x10a2220ca31032d 0xe3a034c20d00d2 0x15a40ba431b8636 0x10a629086ee871f) (w 0x12ba237c2e306e1 0xb421a44a789d2 0x13225dc6ef0953 0x1e0414b404d860e))) (q (q (w 0x294c0944545886a 0x15163ba85448253 0x1bba2b4c8e90869 0x234c1da45238a46) (w 0xbec019458786c2 0xbee48280088067 0xdea2d5caa1020a 0x90c125437b83c6)) (q (w 0xdec2c985f1048a 0x19a2121c31506a2 0x151c2a4866d0b3a 0x1962125c5430cde) (w 0x19bc17182270b5e 0xdee290851b0cce 0x1bbc12284010759 0x1974002865b06f6)))) (q (q (q (w 0x5dc090813d01ba 0x92c004807b02ea 0xfe21bdc1050cc6 0x19a41c580f70b8a) (w 0x214064865f046e 0x3ec0bb817300c6 0x92c32a8b0d06f6 0x61437e424b8cc6)) (q (w 0x1b9a1bdc69d0ca2 0xa421fcc6ed0a92 0xb4c3224291800a 0x2bdc2a4859685a7) (w 0x936351824d0b3a 0x162a200c5490bcd 0xd621a803513d6 0x1c2c200810f0ded))) (q (q (w 0x100422f86f68a8f 0x168c29f876d0a93 0x151e385820f0a8e 0x25422a4c5490e15) (w 0x8cc1168197112a 0x1c4429f870f0b17 0x14fe38585470a92 0x14fc2a085a10e21)) (q (w 0x1db2200c4010dee 0x83c12686c90a86 0x15aa126c40103c6 0x14fe20081e308be) (w 0xcd419784f3116d 0x10e421a84070816 0x23a2279c51f0a7e 0x80a29fc297005a)))))) (q (q (q (q (q (w 0x1f5c18084c90392 0xea41eb8233000a 0x83c3ba8439086a 0x174c115852a8a8f) (w 0x10d4078802d026e 0x151c0548439104a 0x133429340a989e6 0x150408786ce826f)) (q (w 0x13cc054876d0ac6 0x1efa054c40103c6 0x9e2200c58b0a3e 0x2a412684010a3e) (w 0x1bd42a187088153 0x1ae42a186c2849b 0x3943304401800a 0x95c06185d489e7))) (q (q (w 0x1b52061c005059e 0x14c212bc6c90a86 0x1e6c3ac42cf8466 0x149e12282c70b4a) (w 0x1bbc10489f7032d 0x10043df80a90a4e 0x8cc3eb825705b2 0x11e425182ce8153)) (q (w 0x2a63df80a9049a 0x2864054899f0f7d 0xb3e1d1837e8153 0x1ada054c10f0151) (w 0x2a42ad4527800a 0x150e28d86ee8153 0x93a170c20f05c1 0xbfa127c0a90b3a)))) (q (q (q (w 0x93a054c0a90992 0x1bb2054c0a90872 0xfe2127c6f30a82 0x10d217fc5a10152) (w 0x8521fcc51b0b0e 0xbfc12744c98f36 0x136418040a98152 0x5d2127c52b032e)) (q (w 0x15a217fc8290286 0x151405485210a3a 0x14ac115858689b3 0x10d421c85d301e2) (w 0x2a428e852109b2 0x136628e80a881e3 0x3c626c80f10ab5 0x27dc20c88eb0615))) (q (q (w 0x205c443851b8b3a 0x150644a85188a57 0xc34122841b08a1 0x68c29288b704ae) (w 0x15042328479049a 0x14ac18484010152 0x3c40cb84f70dde 0x1784269441b8b3a)) (q (w 0xfa418683bd08a2 0x95a2a0c6ef116e 0x68c2928541048a 0x2a42328479049a) (w 0x139c078859d0802 0x1464377852b0612 0x65c27b841b01ba 0x1484281424d912a))))) (q (q (q (q (w 0x95e184859d032a 0x14ac12b82330499 0x33611680cd0152 0x3c4066851d04f1) (w 0x13643df40a98152 0x922054c0f10152 0x33605486a30452 0x33449e80a904b5)) (q (w 0x2a452886a281e3 0x3c607882f305ee 0x93a124c0a90bad 0x89412480f10446) (w 0x2a606680a90d46 0x12a2012c02508ad 0x47a066c6ef154a 0x3c60eb848903aa))) (q (q (w 0x75605480770875 0x2ea0ebc0a90905 0x2a4a05dc20b0412 0x9d4139815d06ca) (w 0x91410884ac8413 0x1462124c0a9059a 0x281c34e424d91ee 0x95e27286ee849f)) (q (w 0x1bba139c4cd0891 0x133412c427989be 0xbde26683c684b3 0xaa2153c0a9054d) (w 0x2a428542a98152 0xf1e054850c86cb 0x1bba1e0c3c10ddd 0x2a426043c5878a)))) (q (q (q (w 0x106e05484be8803 0xaaa21dc0a90a59 0x2a429742ab8152 0x120e05484c28893) (w 0xb2a164c0a90591 0x2a417e42cb8152 0x12a626688b685fb 0xc12060c0a90181)) (q (w 0x2a428743058152 0xc560548314895b 0xc8213fc0a904fd 0x2a407b43218152) (w 0xd46054835081ef 0x22e21a9c0a906a5 0x133447a44bf899a 0x130e26688d28983))) (q (q (w 0xd5226cc4cd1221 0x133440843558152 0x139626688e689bf 0xd7a27bc4cd1375) (w 0x1334327435f8152 0x48e05481228a07 0xd9a285c4cd14bd 0x2a41bb43678152)) (q (w 0xe5e054839686ef 0x8021cdc0a90735 0x2a42ca42018152 0xeb605483ac8a1b) (w 0xf82287c4cd0e99 0x2a404b43e18152 0xcfe054833e812f 0x28a016c02d0ddd)))))))) (q (q (q (q (q (q (q (w 0x64c37740a38152 0x36e05480da8327 0x27ea14cc4cd0531 0x27dc3774519899a) (w 0x120605484808a43 0xb32295c4cd14b9 0x2a424a42cd8152 0x5be054816e892b)) (q (w 0x1382280c4cd0a01 0x1212270c0a9099a 0x133427f44858152 0x14b6054853c89ff) (w 0x512223c0a9088d 0x2a41c441458152 0x14be05485788713 0x1bba29ec0a90ae5))) (q (q (w 0x2a41b940fd81fa 0x32e26680ca86e7 0xc6a14ec4cd0539 0x4a4377431b8152) (w 0x133626685868253 0xbda054c0a90485 0x1f7c0044243919a 0x23c0ba80890a83)) (q (w 0x152606086228a8f 0x151c09d808f0b69 0x2240fa88448277 0xe2c0eb40898006) (w 0x7d612282fc83af 0xe2e1a8843d0afd 0xd442f88a870921 0x218a248c1d9093a)))) (q (q (q (w 0x1244375449d8a32 0x8a42584491892e 0x131410d845c8a33 0x124413984b10a8f) (w 0x156e24b820703ee 0x125c103822903ed 0x1316262845c8ac7 0xd8e2ad853706c5)) (q (w 0x158c1b1821b0425 0x81c0fb849104e6 0x11ec2624363892e 0x7c4001849104e6) (w 0x125c1b1851f0962 0x7e20f8c005040e 0x12c424882730a8e 0x125c0f881fb0a3e))) (q (q (w 0x150c28c41f1840e 0x148c24b820703ee 0x84c31641f183e2 0x6642a1851d04e6) (w 0x7e42c886a283f3 0xbf414682a50cc2 0xc542cf86b7048a 0x147c36385430de2)) (q (w 0x21a20fcc0dd000a 0x1ba40fdc43d117e 0x1bb437582730bda 0x150c37883510e8a) (w 0x28ca103c1f90a3a 0x262c293436388ce 0x167c14f82070332 0x147c3638543062a))))) (q (q (q (q (w 0x4840b98690840f 0x11ee0f1844707aa 0x1a8c11181ad0995 0x1435b824508f6) (w 0x1bac0cc83630dd2 0xc542cf85930dda 0x150c37883510e8a 0x7e428f86c70a3a)) (q (w 0x84c37441ad840e 0x81c0fd8542840f 0xd443a281f9035a 0x1bac2a182730de2) (w 0x1a420d6c51d0dda 0x374031816702f2 0x111c3b281f98242 0x19120fdc3150b26))) (q (q (w 0x5e43cb80830636 0x1da409886e6840f 0x7e410380d7086e 0x1a8c18680dd0242) (w 0xd442fe8483070a 0x35e376851f0d8e 0x9a4058894509e1 0x79c26884d5079e)) (q (w 0x35c16683ad091a 0x118c23281fb0836 0xa240cc801308ba 0x1bac13985291316) (w 0x9140d685070dda 0xd442fe83150b3e 0x14742a183210fc2 0x4e225851f0d8e)))) (q (q (q (w 0x35e200832b0835 0x183c0f3c5c9077d 0x52c1e780b103f7 0x35c24684d109aa) (w 0xb341d681df04ca 0x1f841a885fd048a 0xf3c0fd42078642 0x123426884d50296)) (q (w 0x9743d540d781ae 0x9140ef80d683f7 0xc843f083510bfa 0xb1a06bc207015a) (w 0x14a406b81df9142 0x158412285070dd6 0x112c28f86c7062a 0x9cc4ff81fb053e))) (q (q (w 0x111a06bc51d0a86 0x35c35187e303f2 0x91428e86eb0506 0x1b1c2a183150b26) (w 0x5d434840d78a3e 0x106c25085530842 0x4841a885fd00c6 0x111c55982650eca)) (q (w 0x7042b085930342 0x7e618a859f051a 0x18540a5848d03bd 0x7ec20d84a10ab2) (w 0x119423e81f90d46 0xa340cc81c108ba 0x14a4009829f01ae 0x141c37686eb04e6)))))) (q (q (q (q (q (w 0x15842cf8245035a 0x1f841a885fd062a 0x1b1c28e85430642 0x145c0d640138a3e) (w 0x4c37484fd09ce 0x147419087e1048a 0x35e2a1851f0d8e 0x73428980dd0861)) (q (w 0x139c06b829f0512 0x1f8400986e909fa 0x91418a83210b3e 0x147c363851d0a86) (w 0x1b12009c527035a 0x35e36786c9081a 0x52e340817f0d2d 0x5d4090844701b1))) (q (q (w 0x3ec47f8446835b 0x1ec04180090d46 0x19d43408245035a 0x41412581890cee) (w 0x150c28f8b0d0ace 0x6b600284250a3a 0x50a0e0c245088d 0x3cc0b9804912fa)) (q (w 0x6b428f81438ef2 0x6b633a817f0d16 0x220d4c4710351 0x16ac31f41df820a) (w 0x7e60c1818d0d16 0x120c01182410351 0x2a2c22385930bfa 0x1a8c18a8351072a)))) (q (q (q (w 0x7f411186bf0c7e 0x1eb43608a19144e 0x150c32d85df1552 0xbe428f86b30a3a) (w 0x6b417c830103f2 0x6b6202846e8353 0x104420987550559 0x5fc0c286750c7e)) (q (w 0x7e62cc868b0d72 0x1de20fdc0f30edd 0x2b7408d81d3002e 0x3cc0fd830b07be) (w 0x1ae200bc36103f2 0x104c20586750312 0x18fc2d5867483a7 0x60c0c681890d16))) (q (q (w 0x61c05c863e83f3 0x7e435c840f0cea 0xe420e9c65b03a6 0x1ae20fcc22b0f5a) (w 0x18fc00b818b0872 0x1e3200bc1d303f2 0x1ddc35d80f31192 0x8b435f83950046)) (q (w 0x215415d87ad0d82 0x1ae40e981850d16 0x7ee00b8675081e 0x7ec31f82f91235) (w 0x5e0e980170cea 0x19d40c48abd0d71 0x12ca0e9c1f90cb6 0x14e40ae851d06d2))))) (q (q (q (q (w 0x8dc513827704ea 0x5c17c822b10aa 0x10d435c41d383a6 0x56409081a883f3) (w 0x1eb428e820b0d7a 0x10d435c818d0cb6 0x18fc00b82f910aa 0x62c0fc41a983a6)) (q (w 0x74c31f81a90cea 0x1e9c0044017802e 0x130c4ab418b8f1a 0x74e21a84390353) (w 0x10d20fcc0630591 0x15dc18a41fb9342 0xe74261802c83fb 0x81e21c843512ae))) (q (q (w 0x1272109c0630735 0x19c1cd42418986 0x46c4258adc8513 0x8dc42042ad87be) (w 0xc6c0ad82548637 0x73454a42558026 0x9240b741cd8602 0xc6e20786e68493)) (q (w 0x2840f484071555 0x60c18d432b82be 0x1b2218dc6610656 0x28b4004432b8ba2) (w 0x104448282f700ae 0x1041d7838e86c3 0x21541b0813312f2 0x103c12a82f9120a)))) (q (q (q (w 0x19ec0c3866086c3 0x130c21c439d8c8a 0x2c3434943af8816 0xc0414f82fc880f) (w 0x102e002801705e6 0xdcc0868237067d 0x48403180830a2a 0x19dc4a4817302ee)) (q (w 0x4360c487df01f6 0x19dc122840b1449 0x5d40bb813d01ba 0x414086800900f6) (w 0x6241158005002e 0xd841d7840707fe 0x92c1d786e70636 0x19f2086c361075e))) (q (q (w 0x159c3238663030e 0x4361b083af021a 0x92e33d817f0dcd 0x152c2a9819b042d) (w 0x784124816582ca 0xb342c982df05b6 0x89c3528315075a 0x5c0bf86c9024e)) (q (w 0x85216dc2ef000a 0x99c26842df8586 0xb1c1bb81db087e 0x6842aa85db05be) (w 0x4b40b1812b0346 0x91412482fd051a 0xc542b0859f0b26 0x13420b1c27f0c12))))))) (q (q (q (q (q (q (w 0x994134898b132a 0x7842aa81650bb6 0x111c1d682cd03b6 0x58c07580e902c2) (w 0x9fc2c9859f0c12 0x1a8a0b0c245062a 0xb6c33b816104a6 0x5e1778005002e)) (q (w 0x128c593846503ad 0x58e1598301046e 0xc2014c029022d 0x28a40a981550066) (w 0x1140f6819701a6 0xce31184488063 0xe2a022c5490ff9 0x243c53b4165893e))) (q (q (w 0x4ec35141a1875a 0xc542cf81a083af 0x94e45f87c48343 0x1dc2133c29f0a01) (w 0xdf2134c04d0eae 0xb22163c07d0eaa 0x1440aa42db80ce 0x18c1c142df808e)) (q (w 0x108c32542ef8592 0x99c53b431b8d2e 0xa9c35b86c7138a 0x15c42b687850b9e) (w 0xe1406e83b30dce 0x41c08186910e9e 0x1a8c29280c5000a 0x41c3a784b70452)))) (q (q (q (w 0x10a425480c5000a 0xd24177426787c6 0x7e41c042a78012 0xa9e153869083f3) (w 0xd241c180491105 0x3d415388410012 0xf6c06280dd04ce 0xf8c21484a907ae)) (q (w 0x31407a800884cf 0x19841f986c6854f 0x48c1aa86f30806 0x1b9c00580dd06a6) (w 0x99c04083850a4a 0x1415381070d22 0x1982005c51d018a 0x29a040c6910306))) (q (q (w 0xa9c04040a785da 0x99c42386e70016 0x6140b6400b87c6 0x20632686f90bca) (w 0x192437a818505b5 0x2400d845684cf 0xa9e00583e3018a 0x87a16dc0530441)) (q (w 0x14c422421f84e6 0x87c0df808d00a7 0x25d40df421f9296 0x187c10f84b7044e) (w 0x2c13980050042 0x861f184a90612 0xa020dfc08d05b5 0xe0a10fc3b30856))))) (q (q (q (q (w 0x1060aa82df0082 0x20b20aac21f0496 0x3dc3d281550092 0x1a4406e81bf0d46) (w 0xf8c25483d707b6 0x22010c00b0042 0x314010834b10ba 0x2c1f184a90612)) (q (w 0x1a4406e82ee8043 0xf8c25483090696 0x29c0f441558016 0x6c07a837d0206) (w 0x1a441a581550012 0xf5c1ed8309018a 0x8400583e30952 0x92c09c8040814f))) (q (q (w 0x12041c2861e82ab 0x484020851f13d2 0x84053815506a6 0x12a418483db07ae) (w 0x1a4400583e301ba 0x11c017830a8043 0x10603e82c7068a 0xb1c02d802f101d)) (q (w 0x1c7a017c75500fa 0x3740fc407d8eda 0xecc02986a2814f 0x3dc16487a500c6) (w 0x9e448140538006 0x14c04682e7066a 0xeca029c3c10eaa 0x1d5402986a303fa)))) (q (q (q (w 0x1a4400580dd014e 0x141f180210782 0x192c054865280a7 0x1d6c36440a78c82) (w 0x614033807d0dee 0x3dc3d28081014e 0x1eba03ec3150b26 0x5564ac82df01a6)) (q (w 0x150c0aa807d0d45 0x3741c287551082 0xf0413486910016 0xc08383e30042) (w 0x1402986b7018a 0xa2c14980a680fb 0x99c04081a30512 0x1e9442081550d46))) (q (q (w 0x10418a859f01ee 0x2c06e807d0956 0x841e082690d22 0x314001810707c6) (w 0x10600280530d6e 0xb1c0178345082d 0x54c0898300805f 0x11c028841505f2)) (q (w 0x1b2203ec841068a 0x61403386f70eca 0x1a8c18a85930c8a 0x104017807d12b2) (w 0x841e086910016 0x14001810707c6 0x842918053018a 0xf5c0a0400b854e)))))) (q (q (q (q (q (w 0x2c010c4350872 0xf8c49287d48017 0x22c004400b8016 0x10611583d2805f) (w 0x14e176853b091d 0x1eb411382250061 0x21cc422804f03da 0x7ec0058003000a)) (q (w 0x2c1f24031811a 0x91457986c880fb 0xecc35b81a3051a 0x1e1407b87a504ce) (w 0x68c22d408184fe 0x20434a868b0d1a 0x1b4a040c27f0f0a 0x91447886cf0f8a))) (q (q (w 0x68c228828d08ca 0x178c3c286e90d6e 0xeea046c00504fe 0x54c0ae822d0092) (w 0x44c3d6820b0456 0x111412b40a78602 0x1440c808d0852 0x35428282ed011b)) (q (w 0x3fc11981cf023e 0xbe417a87ad032e 0x1f41868aa9014e 0xc435181fb01ba) (w 0xc0058873020e 0xf7456a407d800a 0xc34189808d0616 0x21cc002805307ca)))) (q (q (q (w 0x11c1a2805101ba 0x1f408380310d46 0xc600280030016 0xc2c06a891f02a5) (w 0xd140238031009a 0xc083807d00a2 0x73c08f4031800a 0x4540e78a4a808f)) (q (w 0x1360028003020e 0x13408f881d0f59 0x1360028003020e 0x14625f82070101) (w 0x56203ec00513b9 0xc2a040c05f1666 0x76403e808100a2 0x1418a8593042a))) (q (q (w 0x29f410b405181ba 0xc542e285930582 0xcec186831701ee 0x17c1db85110616) (w 0x1440168159086a 0x894351809b1356 0x20ac0cb823103a2 0x34c08881130062)) (q (w 0xc083804d01aa 0xe6c3744051800a 0x1a8c4d580050d6e 0x17c18b847e80bf) (w 0x17e21a83b712ce 0x3dc2e282b90dad 0x26c0fb8055067a 0x20628886a31356))))) (q (q (q (q (w 0xd1c02a81f106d5 0xc2c1db809b0102 0xbb417a843500be 0x3540888031044a) (w 0x259c0028003020e 0x134028814f02a2 0x13602889670462 0x259c0a687ad008d)) (q (w 0x914346404785ea 0x4fc016816f05fa 0xc0406e829f0226 0x13409c80470242) (w 0x1400181070062 0x2262028c0050d6e 0x26ac02840558446 0xc402380550d46))) (q (q (w 0x140018107009a 0x13402389310082 0x56c0028003020e 0xc60028003020e) (w 0x10613a820908b1 0x2942023c1991321 0x2c4c7404d9552 0x1494139405190e6)) (q (w 0x2a9c32940558a46 0x1e840c181810dfe 0xc941b2405f8d3e 0x1c0a040c46b089a) (w 0x17941cd84650392 0x142c351861b078e 0x147c291822304fe 0x1264554829f032e)))) (q (q (q (w 0x288435f871510b2 0x22ba046c26d000a 0x205204dc0ed0192 0xf2421c40a781f6) (w 0x3b60af81e8818b 0x101a018c0070061 0x1440c40ed81da 0x44600282bc820f)) (q (w 0xe3a05dc1950175 0xe8434e4113800e 0x45634c863d0d2a 0x192c084835f0c91) (w 0x192c0e08640823f 0x1e940b584750d42 0xa3209cc6a301ee 0x1eb456b413f848e))) (q (q (w 0x9c118822b032e 0x1bfc51781850ca6 0x81418588250d3e 0x17c33780fd0012) (w 0x9c1e283e8804f 0xac409286d4804f 0x8ac0cb86a302c2 0x143618231044e)) (q (w 0x194c0c1866f004e 0x1a7c41286ff030a 0x46c13e852a824b 0x50615d83e90a2e) (w 0x2fc18583190011 0x1e64004414f81aa 0x27d408c830b0032 0x28bc1f683e9029e))))))))) (q (q (q (q (q (q (q (q (w 0x17c33780c5024a 0x8f417b83e6818b 0x255c2048337065e 0x1a1c37f84350872) (w 0x314329817d030a 0x1a7c013805f0cde 0x17e4e38008804f 0x1a62062caa91009)) (q (w 0x9fa092c64d030a 0xd3c091414f8c36 0x3dc2e283870572 0x55616c83ac82a3) (w 0x1a720accae30d19 0x1a420b0c66d0306 0x8dc2b341bf8306 0x44402083008393))) (q (q (w 0x8b4214891f046e 0x136c1fd80968083 0x10423285ab0ca2 0x1435b818d0392) (w 0xcfa020c02d037e 0x72621289c313d2 0x724482807f0c89 0x6fc0c4818d0082)) (q (w 0x8dc25940418a86 0x14e428e836900c2 0x9d413b888502ba 0x215417c85b10fa2) (w 0x512030c005021a 0x1fe328850307f6 0x1fa0a2c4e90289 0x1435b80610b56)))) (q (q (q (w 0x18602081bf031a 0x7fc03fc1e10fb1 0x48435183ad059a 0x70c0bb81730106) (w 0x262c06e80e701c2 0x13b428f867714ee 0xc1404b86870b3e 0x1a1415282dd062a)) (q (w 0x10403085671386 0x1435b8189037e 0x167c0d1828a8083 0x1a8c3a483150cfe) (w 0x3ec00482270536 0x4144a482a501ba 0x3b42b38685010a 0x1435b8189084a))) (q (q (w 0x1f543f640618082 0x20e482828f0012 0x3861ba82370d31 0x1094081898f0d2a) (w 0x5841528183049e 0x1adc02080610106 0x11c14540e7800a 0x3842cf846509ea)) (q (w 0x39c06e8315012e 0x60c12784250206 0x1840418161054a 0x10600286b70082) (w 0x11e081822b1129 0x9144c5810b0519 0x2c3402380ce80c3 0x10421280478206))))) (q (q (q (q (w 0x6842908a26812f 0x25240ba80dd0242 0x20c2b340cf810a 0x1ec43c686768107) (w 0x21408280cf02ea 0x1435b80970106 0x102041c0410312 0x58c58440858366)) (q (w 0x20c59280410462 0x5c41f44085810a 0x82c05d8adf0782 0x24140b48967032e) (w 0x18204bc02d01fe 0x259c1958a730212 0x167c024811305da 0x25c00f83150012))) (q (q (w 0x26f43518169084a 0x159c041842d120a 0x1adc0c68041010a 0x10940208047000a) (w 0x7c02b40418cc2 0x11e48281330012 0x22041c0410dcd 0x76c03f40859046)) (q (w 0x1b4c0a286d480ff 0xbfc0528438812f 0x29608280830f1a 0x2940b980fb03bd) (w 0x2ee0e38258814b 0x29605281050a81 0xb4067c1a10d8d 0x48409e80dd086a)))) (q (q (q (w 0x1ec4118aa502ee 0x20c00286b7014a 0x19040c3867680f7 0x1440948936814b) (w 0x2940d08435005a 0x4cc024817701ba 0x198400286b70242 0x20c003810700f6)) (q (w 0x22c25d8082800f 0x1912070c00702ea 0x39e03d8661030e 0x3fc33f8acd113d) (w 0xa9403086850346 0xc5417e859f053e 0x1adc10780a5048a 0x39c07081d3000a))) (q (q (w 0x5cc06e807b0cc2 0x1922003c0070106 0x18602882ff0426 0x14417f82130cfd) (w 0x1435b8061030e 0x186003807b0cc2 0x2a12070c01f0131 0x18417f8099146a)) (q (w 0x1e003807b041e 0x102401683a90999 0x1c0fd84350872 0x1a1a003c07b0106) (w 0xe72030c653030e 0x83c283829105da 0x182073c07b000e 0xb5c16c82ed06e2)))))) (q (q (q (q (q (w 0xffc02582fd0476 0x10d4016817501ba 0x1ea409e873308be 0x1adc152820f0006) (w 0x83c07040ed800a 0x3b43ba87df00ae 0x1c03d866101ce 0x61c32840578106)) (q (w 0x14fc1da40e18d0a 0x10e428f80f913ce 0x19840708435104a 0x15c041800700f6) (w 0x12c4ed811280af 0x121c0fd83010132 0x15c4af813505da 0x1c03d820f0106))) (q (q (w 0x10e40d4802c800f 0x130429f84cc80af 0x384237867a80f7 0xb4086806100f6) (w 0x1a8c09d8207014a 0xffc21c8661000e 0x22030c083086a 0x2543bd81bd0156)) (q (w 0x1e44028896f079a 0x20c00280610eea 0x89c00386a30276 0x1922003c0070d46) (w 0xe14016829d0046 0x19444e584391526 0x65c32682b304ea 0x212418082250452)))) (q (q (q (w 0x19840fd82230302 0x8e00382270142 0xa74207814f0a79 0x9d44e58a93005a) (w 0xa7c44a81970d32 0x88c18082250452 0x284011884903f6 0x1043738007044e)) (q (w 0x16c0e681528047 0x176416b405b85e2 0x16c00482510a4a 0x8c40cb82f10f16) (w 0x12fc244405b8456 0x6644ce831f08c2 0x1418a859f0516 0x1bf4152869301ca))) (q (q (w 0x16cc02d85230cc2 0x1a8c11b8aa7032e 0x1bfa02dc22b0462 0x1be437b85430152) (w 0x224c0fa84290d92 0x394178805b0d92 0x8ac5538693032e 0x1435b82370462)) (q (w 0x1a8c00380410cc2 0x2e414b40238046 0x5ec33d4041886a 0x8c33080070d22) (w 0x2840fd80568047 0x15e00380230206 0x10d202dc54f0b75 0x1c011810300ae))))) (q (q (q (q (w 0x19ec0be8644800f 0x237a011c2070d22 0x15e0028055044e 0x3641248af102dd) (w 0x1a4413780570b4e 0x3745528297019a 0xf7455780f10792 0xec421a83ab07be)) (q (w 0x8c02bc0b90872 0x2a9c00286b7000e 0xc400440238046 0x18ba03dc0f500c3) (w 0x3bc08d408381ea 0xc408d40a581a6 0x34c04180a50012 0x8c400381970562))) (q (q (w 0x37414540318456 0x1bda041c1a304a6 0x1be433e82950296 0x5fc34140a5945e) (w 0x52a055c6f90d32 0x145c0e280a90852 0x1adc179827b145e 0x1c51382b1000a)) (q (w 0x1a8c01182370156 0xc40bf8159044e 0x1c51382b10602 0x1c00b85428173) (w 0xeb421480a4802f 0x49c00b8a2f05c6 0x1adc05c867d0d92 0x8c0188237000a)))) (q (q (q (w 0x29c200bc2270d46 0xb8c34e8045035a 0x3040194045880a 0x1014022851709ce) (w 0x1a4c00382b105c6 0xe4451740338046 0x5c338868d0066 0x2ac0038a270562)) (q (w 0x25440118031046e 0x5e0038a270562 0xc600380230af6 0x65a019c1850c95) (w 0xa607a87ad0052 0x210400380ef00c1 0x259a022c023002e 0x462030c841056e))) (q (q (w 0x2782052c0f509ba 0xccc3a840ab856e 0x2406480ab047a 0x57402180a5008a) (w 0x5c420800702ae 0x73c4b340438046 0x8c00b88410086 0x2940308116814b)) (q (w 0x10c17a8029008a 0x8c00b8841000e 0x3d401540438062 0x18650983388057) (w 0x11408c8045002e 0xcc06340a5800e 0x144426b852506f2 0x2532019c3ff005a))))))) (q (q (q (q (q (q (w 0x149402e40ab81ea 0x2ac016803309ae 0x2b44510808d06f6 0xffc105822d02a6) (w 0x9c018802905ea 0x2104021802b0826 0x3d40018023002e 0x2862001c007014a)) (q (w 0x61434f40278062 0xe92014c6ff0ca6 0x1ec08e83ed0032 0xc06882bb11e2) (w 0x8c00b8841000e 0x1c07a80448057 0xb4030811c805b 0x47426e8017000e))) (q (q (w 0x452019c02d000e 0xb0436b4043830a 0x1d9a022c5111356 0x20c02280510086) (w 0x17dc2e2859f0bc6 0x30407b831504fe 0xfb4186812506f6 0xb401580050d6e)) (q (w 0x88c3518027053e 0x1c01982b7032e 0xae01180170062 0x3541bc883b0ded) (w 0x34401583e90df2 0x8c00b8841004e 0xe01680070006 0x14437a839b04b5)))) (q (q (q (w 0x1435b8511013e 0xadc0cb802b0c8e 0x8c00b80270062 0xe00180070066) (w 0x5c00182550051 0x53408d40038046 0x26c00140178602 0x1de40248009000e)) (q (w 0x7c00380030eee 0xe00380030ef2 0x552003c0870d45 0x8dc32540238242) (w 0xa60398954804f 0xf9414f830d0499 0x2e06e800b0516 0xae4b381330225))) (q (q (w 0xb6007801106bd 0xc601d803d0929 0x5ba019c36f1079 0x16042a7806f025a) (w 0x29dc14682a3034e 0xee18a859f048a 0x1772021c39306a9 0x154a022c4430aae)) (q (w 0x100c15540498a96 0x15542c24061870e 0x1714034407383d6 0xe3418a80f70aee) (w 0x16e41f8838880d3 0xd4a030c061083e 0x155a014c2c90052 0x1ee01480eb01d2))))) (q (q (q (q (w 0x802041c06f02d5 0x21e15582a90652 0xc2a046c3990701 0xd0c07e87550f76) (w 0xb3a04dc0dd0c92 0x27e1d1839f096a 0x144a052c5830d89 0xef444e40ab941a)) (q (w 0x23f205cc8630aba 0xf5c20e40c7897e 0xfa421a8825040e 0x81c14040d381ba) (w 0x31c07b87a501a6 0x89c32240c78976 0x36c1f780d881ab 0x191206dc0f70f4a))) (q (q (w 0x1b9c0cb80690456 0x31c36b852114e6 0x1842a186f281c3 0x1b5c06080290b9e) (w 0x38406386f10dce 0x255404140298d8e 0x1bc4379806100f6 0x3dc3d280c10b9e)) (q (w 0x1b5c07586e70a86 0x1b1c01480e1018e 0x13e2014c0050d6e 0x134c27385170576) (w 0x182400283e9077a 0x914030c0dd04fe 0x91403080da80f7 0x273435140618052)))) (q (q (q (w 0x1e94041c50d041a 0x2fc28040e181ee 0x197415d83e90236 0x1b1407080dd01ca) (w 0xea030c02900c2 0x1bc436b812b001e 0xb241a983ef051a 0x9fc3c280f70f4a)) (q (w 0x1154256403b848a 0x16e418883f109d6 0x5444aa85bd0bd6 0x89c351807703aa) (w 0x1b5c20f80690c8a 0xec07586f10dce 0x18642e780c70896 0x1b1c03080290182))) (q (q (w 0x16a2014c0510a4e 0x1bcc27482a50322 0x13e401dc6f10cc2 0xa6001802880c3) (w 0x9140e0862d07a9 0xc543c285930a4e 0x78c014800504fe 0x2a437940698dd6)) (q (w 0x1bac29385430dda 0x2112034c6a300d2 0xefa054c38312b6 0x2fe26a84d1079e) (w 0xee416183410925 0x16fc54d80750246 0x17bc06086230b9e 0x35203ac49f0642)))))) (q (q (q (q (q (w 0x255407582c900ca 0x1bcc24f809d00ea 0x1bac09686e90dda 0x3042fb80690dce) (w 0x1e2032c0290a4e 0x159454d83b9097a 0x124a03ac5510aae 0x27403a8039006e)) (q (w 0x3042fb85cf093e 0x1e940b583210bde 0x83c37586f301ee 0xd4c07580e90dce) (w 0x1a403286e90dda 0xc00980290a4e 0x19601486e88027 0xe5403a84690905))) (q (q (w 0xb2414680d5001e 0x17dc2e7820f00f6 0x91413f87850182 0x3c0268060801f) (w 0x4ac0968223000a 0x1bcc2d386ed00ca 0x4c21480050d6e 0x3e37380130a3a)) (q (w 0x3a401b81ff00e5 0x1adc00683ad059a 0xd4c07b87a502d6 0x4c002848b041e) (w 0x360098429001e 0xa34007c1670735 0x1a8c00286e90c5a 0x914014827f0f0a)))) (q (q (q (w 0x1861ab8552809b 0x1ec378835700fd 0x3ac108898b04ca 0x5ac1d682cd01d2) (w 0x1a8c122804d06a6 0x9fc3c280f70f4a 0xb143ac4065801a 0xa400786e880d3)) (q (w 0x1cc034828c80e7 0x1e1400286e90c5a 0xa418a859304fe 0x1ce0ea86d680d3) (w 0x26c1f681a312f5 0x18c036804500e6 0x5ac06e80e901d6 0x194034847506a6))) (q (q (w 0x1e9435180130916 0x3413f85e301ee 0x14ac2ae400d8052 0xc1c20c83e91212) (w 0x10e1fb80428027 0x36001800d0a4d 0x28c37440458452 0x1e940f183b302ce)) (q (w 0x196351802901ee 0x111c1a98285072d 0x8dc35181e300ca 0x3437580450a4e) (w 0x2fc1cd843e80cb 0x59c4aa85dd0b96 0x1824095824501d6 0x18b4146406984fe))))) (q (q (q (q (w 0x9fc3c280690d46 0x1a612286a30916 0x99411b80610ca1 0x5ac2a582111316) (w 0x1e140f081db08ea 0x9fc16683ad0f4a 0x1a8c03d824501ee 0x1940228069001a)) (q (w 0x1a41a980050052 0xa40228065000a 0x1435b80650852 0xc9c187400d8006) (w 0x3600686c6808b 0x3ac074805b061d 0x5ac01e860080b7 0x2c009403d80de))) (q (q (w 0x1a8c00781d48027 0x27ac18e82ac80c3 0x15c4ec802107d6 0x13cc3c881fb086a) (w 0x86006815f01ba 0xa02032c0050d66 0x1e94006806503f6 0x5244b1406581ee)) (q (w 0x3741128223032e 0x18400286b309e6 0x1435980290d96 0x1e9403286c50106) (w 0xa94145402981ee 0x1401086b680c3 0x340fd85a68043 0x34a010c02106a6)))) (q (q (q (w 0x13cc11282230b1e 0x1a8c026807280cb 0x84014800d00ca 0x32014c0050d6e) (w 0xa4214404d8976 0xa6001802101b6 0x32010c0030041 0x15c2794065840e)) (q (w 0x169c006815f06a6 0x15e00286b700ca 0x282c20e82230b1d 0x10d421c8825044a) (w 0xd4c02684f30272 0x84014800d000a 0x1adc02b80650b4e 0xf9a010c003000a))) (q (q (w 0xf5c56e82ad0032 0x10d43c0845f13b2 0x169c1a980dd09e6 0x15c006802100ca) (w 0x3600180050d6e 0x17c2a640198d22 0x863bd8095079a 0xb640b980df0601)) (q (w 0x9140e08ab30242 0x1360d183968053 0x4840bb80dd019d 0x5ca02bc77b012a) (w 0xa7c06e83010046 0x8e122898b051a 0x167c00286c70c5a 0x14402fc6a3062a)))))))) (q (q (q (q (q (q (q (w 0x15e214801900ae 0x1dec2cd804f0041 0x1b1c2e686e88043 0x1a8c37583150b26) (w 0x14d2027c0050042 0x5dc06e828b053e 0x196351821700c6 0x6402b8051009d)) (q (w 0xf340448008809f 0x1a6027852680af 0x16a4338815b0cad 0x186434e8607035a) (w 0x22037c69f0182 0x1d60da8073814e 0x6203cc2fb13a9 0x22402f407580ea))) (q (q (w 0x1d600c800500ea 0xee06e80f30075 0x1e403dc1310245 0x6d4363803b10ea) (w 0x34034851d0d22 0x484411889e8077 0x37417e81a1053e 0x66403988750b1a)) (q (w 0xc54122859f0046 0x6d400686910d8e 0xec539800d0d22 0x21a01dc6e700ea) (w 0x1bc437984e907e2 0x3dc3be80790596 0xf8203fc0c10c46 0x21d40798083846e)))) (q (q (q (w 0x3dc3be81b500fe 0x122c25c86c700de 0x1a401d800d0a3a 0x11e4116844080df) (w 0x1bc373407f8466 0xee03a803b00fe 0x16e427684a10ab1 0x230426883d1109a)) (q (w 0xee42338043033e 0x1a7412287c7081a 0x1a3434786950d32 0x3042fb80f70efa) (w 0x17bc13f86090bc6 0x23c03940438642 0x682037c00d0086 0x21d42be80dd0242))) (q (q (w 0xa4351806f00e7 0xc542b0859f0d8e 0x1a400686eb0086 0x1fe402c40438076) (w 0x2aa02cc6db0dc6 0x134426a84e7077a 0x1a5412287c700df 0x1d613f86090d1a)) (q (w 0x1b6c122843d00dd 0x1be13f86090d8a 0xef4232835d04c5 0x21e28380ab0a26) (w 0x184404384e71159 0xc8c2ba83030b92 0xee41e888c10172 0x1b3c2e180d7014a))))) (q (q (q (q (w 0x9fc30480f70efa 0x22043c3210bde 0x1a8c04780a700e6 0x167c03780870052) (w 0x10c03a83150ac2 0x34034803b0dd6 0x120c36f40438dce 0x18c2a6817480df)) (q (w 0xc34288806f0582 0x1174231822708ca 0xa401186a30332 0x3dc2e282730dd6) (w 0x17dc18a85610b3e 0x1a436380190182 0x175a021c0430076 0x1d92037c6c70052))) (q (q (w 0x8a435182371356 0x3434683150b26 0x158403740738dd6 0x1cc37583150b3e) (w 0xee021803b00d2 0xec2a140438852 0x13bc296818e80df 0x127c23885091532)) (q (w 0x13ec206841f0772 0x1a3c34c869d0d3e 0x17dc07b877d0d1a 0x1e2039c0c10c46) (w 0x1ddc3bc8133003e 0xee44f485ab07c2 0x1b5c37680f70efa 0x36375800d00e6)))) (q (q (q (w 0xaec3bb80f3002d 0xac0da8078802f 0x144409180ff002e 0x1ea00bc1690b56) (w 0x3400c801713aa 0x1b9c037804300d2 0x16ac06283e0801b 0x6ec3bc4017845a)) (q (w 0x5c0c980830eee 0x1b9c00c80f70efa 0x8cc2908886802f 0xec034800d002e) (w 0xb4c376400d8a4e 0xae0288726802f 0xee02b8a350ef5 0x10e21c8abd07f1))) (q (q (w 0x120a02bc0f3036d 0x17dc23380698c6e 0x1bb437886e90182 0x13dc457406f801a) (w 0x15c3bb8435019a 0x10a401d805e80af 0xee00c800503f6 0x17e21c84cd0869)) (q (w 0xec25d803b0082 0x167c2c980648077 0x18b40028021062a 0x140108aa50d46) (w 0x104010c0190076 0x8425d802100be 0x32010c00d00de 0x50a010c0210a8a)))))) (q (q (q (q (q (w 0x167401a404181c6 0x19ec1728742806b 0xffc14e83670892 0xff41e3843508e2) (w 0x25c27482a507ea 0x147436786d50da6 0x10a406086230c32 0x19602880570cc2)) (q (w 0x5cc43a897d0011 0x1bc41528a7701ba 0x15c0da866100ca 0x10a418a859f00a2) (w 0x19610781b880af 0x1a8a037c1f30d45 0x83c04c40738126 0x1e611086a280eb))) (q (q (w 0x1a8a03dc2250d45 0x83c11c40838436 0x22642286a2810f 0x1a8a047c20f12e9) (w 0x83c46f4093843a 0x26656086a2812b 0x72a04dc20f0e65 0x15bc351409d841e)) (q (w 0x2ae0d886a2814b 0x1a8a05cc20f0521 0xc00640a98152 0x860018020801b) (w 0x84006804100ad 0x19421740418032 0x1ac119820108ca 0x175c1fa83fd078e)))) (q (q (q (w 0x6d404b82a507fe 0x1b1432084e9086a 0x1436a86d30cba 0x8dc25c848b009e) (w 0x171406086230c32 0x10a402b851d01ee 0x10400c8021001a 0x29dc15286f080cb)) (q (w 0x19840da809b01ba 0x10403285d7009e 0x10a411b83150b3e 0x3400c802100ae) (w 0x3401a803a8083 0x2aac20c8b08806b 0x29cc027800d00be 0x10401a842900fe))) (q (q (w 0x8403d88c6806b 0x1baa010c03504e6 0x8c0cc80210052 0x6418a85610b3e) (w 0x662a186c7006a 0x6600c845f0019 0x3402781370975 0x10a00cc0350032)) (q (w 0xd409b800d009e 0x43c006804f0976 0x362938019001a 0xef422888d90909) (w 0x3741f683e9061a 0x178c18a859f051a 0x23dc396401984fe 0xe64046837f061a))))) (q (q (q (q (w 0x8e396837e8043 0x32014c30d0701 0x148c0064035857e 0x10628f800c8077) (w 0x1bdc37a805d0715 0x13e128800c8087 0x3202bc2e90019 0x1bc006405d8a4a)) (q (w 0x19616a800c80bf 0x32035c2ed0019 0xb44006406f85ae 0x236175800c80ff) (w 0x3204bc1ef0019 0x2774006409b8f62 0x3164dc800c817f 0x32049c0930019))) (q (q (w 0xd409740c79442 0x33e3eb800c819b 0x2055c0ab0019 0x16cc0064001806a) (w 0x14e029800c806b 0x3203ec07d0019 0x1ea400640d583ae 0x3602a800c81af)) (q (w 0x2bc05885c709a9 0x2984267405581d2 0x1b0a057c5c70d86 0x332058c6bb02ca) (w 0x2b40758395098e 0x1c0b582c90c8a 0xfc19e80a900c6 0x10f40b2883d03b2)))) (q (q (q (w 0x1bb437486eb0de6 0x17c418a85770d6e 0x11da003c05d06a2 0xfe2a5805b0bd2) (w 0xec02080070d21 0x1bb427186ea800f 0x1c02e86f30dae 0x175c37380030082)) (q (w 0x11b41c04007800a 0x16e21e80238046 0x1baa003c0d5000d 0x1bb437486f302ca) (w 0x175c02e804103b2 0x22404980088153 0x9404c40ad8156 0x9605580ad00e6))) (q (q (w 0x24c06c824307d1 0x224031816d01ba 0x1e2039c0f70f4a 0x1a44039801f1012) (w 0x1c02e80a9004a 0x1afa00fc03b0bae 0x13fa012c6bd0162 0x129c35f40738192)) (q (w 0x22636086bd0d86 0x48400380d306a5 0xc3488041003e 0x9041ec855c800f) (w 0x12a200fc4c30406 0x10cc18384e50662 0x1a00fc01f0786 0x17b2003c00501aa))))))) (q (q (w 0x143c00340938106 0xc0204cc05d04e6 0x9cc003807f0126 0x33a049c03b00ba) (w 0x24c037800d014a 0x13c0d5400d800e 0x1ec00680c30176 0x194006c5d70076)) (q (w 0xf841588a22809f 0x3642af80d30dce 0x29406e80f70efa 0xd4c0b5806300f2) (w 0x13c0068121000e 0x26407b87a504e6 0x175c348804100ba 0x36002803b0006))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1992482575180009390086),(1,33),(2,183),(3,1884206),(5,886458769066763287439075631142),(6,16644292654),(7,3800277003004276858903),(9,487335862066534817218844251585624603549734),(11,12987588770973440737312),(12,75262421190800376928288806),(14,932356183070220359),(15,76171514195260714870489203),(16,7261726632733512506316498951528486),(17,7261726632733512488302100442046562),(18,623994323983120690773282439210),(19,132506855489552),(20,114363101986887),(21,9150593980686123450457),(22,517972787932028935),(23,932332543839166598),(24,58830448975883),(25,896306371543924375888534757391),(26,2039989),(29,114),(30,827030388608137522873677111307),(31,487304290122605574296286467690242938953738),(32,253),(33,623994323983120713863026966570),(34,1468231208118312966),(35,10671595675),(36,16624648679265192862998538),(38,56628540203050),(40,1892559),(41,819741454180229266),(42,916146359717950851494646571027),(43,1548469),(44,7505115550092805134704699698167858),(45,59488064575352934304170806822050816103),(46,235),(47,15771983918),(48,11437526291493953937430),(52,202325239930984),(53,1548445),(55,103366039781530),(57,134704335642739),(58,7600707155339020124207),(62,846775697401921687),(63,1548459),(64,113652235457531251960594505),(65,11476983854),(66,716157012946329734),(67,1080958479844376623),(68,623996742056138863314656002102),(70,1548461),(71,8523413689381266964527),(72,113810125045895),(74,8560329705972183662639),(75,11611234443),(77,10671579270),(78,9187564043226314096687),(79,623996742093032377857737351310),(80,711654513233231905),(81,463901001343385614),(82,127008760995886),(83,1302675),(87,7505115550092952816780514607906870),(90,28110587807869520008265734),(92,9150666027834801258543),(94,114363102224523),(95,6936795525814429106327),(96,413),(98,6936795525814429106322),(99,16711393433),(101,950359589014364275),(102,126115634181390342),(105,16913276951),(106,1302574),(107,13892837515),(123,428),(127,2039977),(130,10671497351),(136,136352059785368),(143,579425458335449234233570484240),(145,53332488618016),(159,11437499269896189689875),(160,1135044005563908211),(181,1288047087694594062),(197,932332544577388678),(206,31131758528153741401669642),(207,13208413748962376736809),(213,12080971822),(215,113252852031503),(218,1302663),(227,12617949363),(234,355810211233259546),(243,213860649426962),(294,13208990254245236752422),(311,15100879001),(313,15705333875),(319,420),(324,463901001343295505),(332,9298276019114752237646),(343,91282164170820652770910246),(346,136905573703833),(356,17594266599438),(357,53332488683552),(366,563016481593032760),(368,1040455772629549103),(394,432),(397,708172430461504676964849680406),(400,416),(422,12617941163),(424,424),(425,17594266632214),(429,113813212414094),(431,517972787932479526),(433,108203325485551235583762470),(440,563016481593065532),(453,517973337956999210),(459,3154460710),(461,56628540203022),(463,9298244509316563935374),(483,1693419988130267192),(496,106394622638973023098249248),(512,202317723697232),(531,4612194978516896579613),(541,1711436585663037500),(570,10551749296938616569873),(578,63779392602162),(586,58830449360938),(589,1080987619453108368),(595,4612231017211802509372),(599,563013732679901244),(602,623996742093032377856596467912),(606,12987016787981905428497),(612,233649375363086),(619,563016481593196636),(620,13893181555),(623,76171514195260713998024819),(624,70730646958599258543751206),(648,1080987069696835665),(653,136905372565685),(661,1135041810433212531),(663,911200040096166714914433204321),(664,12685050024),(665,940910600448368705852150734908),(683,224851335921670),(699,3547423),(708,1121528264047263861),(713,3547439),(719,3547447),(726,623996742093032377856596476104),(731,1612345298024603689),(738,3514703),(739,8634112154473641828406),(747,1974318),(753,3449191),(759,3416427),(760,3481963),(771,9298275992726473170974),(772,3449203),(790,126456051392551),(917,9150666047626010296409),(928,8855473062466563088465),(930,3481959),(940,1360143716006092842),(945,9150666050929376960608),(955,10671571097),(958,3514721),(962,3449143),(973,3481903),(974,67705712620638843091812430),(978,3514655),(995,8633787858466026315806),(1002,10671546506),(1004,1918659564040838266886),(1005,32340684347767820887670790),(1006,87421510336535),(1012,13208332681418425950255),(1022,14020088508102268911676),(1024,1657393389933256784),(1035,16712081577),(1041,87421510361227),(1048,16712106153),(1049,6715263390866586460175),(1054,13356005721448725102666),(1119,1228871),(1133,15503450247),(1143,16711647385),(1148,13208990287230585585702),(1152,113810125045905),(1207,13892837511),(1230,8486511180284925698087),(1236,711647911263723535),(1237,927828394320977935),(1243,128656552321179),(1268,138553498763357),(1269,138553566240924),(1299,1474705),(1301,7600878300365559554063),(1316,9298276032309361516649),(1328,9150404784419448447030),(1337,16711999657),(1346,10671571079),(1357,1837537373954220104),(1367,16712106137),(1380,113256207884305),(1394,108203104088588605979025455),(1425,9298240005716868702286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2541437 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1bb2027c051000d 0x30437385f70a5e 0x17dc034405180be 0x13c02886ed0182) (w 0x104041845d08ca 0x13e003805f04e6 0x1bc05f80cb07d1 0x9cc052853100a3)) (q (w 0x17e02e804f000e 0x1bc138826b0a2d 0x13c006805f00ae 0x9cc05281aa809f) (w 0xad2003c00700ba 0x3941f4866100e6 0x1a44090835301ba 0x3402780070d6e))) (q (q (w 0x142eb803b0006 0x1fc1a6400781aa 0x13e29986ea801b 0x194202fc4a70dd5) (w 0x19634e87070512 0x1c243888a4915c9 0x224376806500be 0x1441a8874505b2)) (q (w 0x1740068041144e 0x14ac418405f800e 0x13642c484ae80cb 0x1e9406e831b003e) (w 0x28403283e901ee 0x188c0cb804f04de 0x1bcc04682d90182 0x289c02886ed00d6)))) (q (q (q (w 0x34020805f00ba 0x3c0b5400d800e 0x3e07b87a50592 0x7e11f82a1050d) (w 0xc242d683a70c89 0xd443a28021073e 0x67c3ed83968043 0x1b7402c843d048e)) (q (w 0x1c403b80670042 0x1d1400f800f00c6 0x9fc304878506a2 0x1942010c0070346) (w 0x841cd8067046e 0x79c2f44021800e 0x12141e5832d08e6 0xa0c14282dd078e))) (q (q (w 0x13a406086190336 0x15402cc21700a3 0x18241a8879b0592 0x12d41bf405f84fe) (w 0x1b6c324839f074e 0x17c031807700ce 0x1c01087070e12 0xe9c01440218972)) (q (w 0x129401c87d88053 0x28c1c58495005a 0x1f6c008839a805b 0x134400f8247005a) (w 0x1f1c0d1819f0fd2 0x181c34e86970d3e 0xd443a280210d2a 0x1c13f86090f0a))))) (q (q (q (q (w 0x10ec1ac80b48023 0x2dc000826106e2 0x69400a835e8043 0xb240b580310042) (w 0x134431180f70f4a 0x1d14040827f0c12 0x56060861906a2 0x1ae41308a9b06e1)) (q (w 0x28ac04f80010aae 0x54031807100da 0x1af42688081016e 0x1b0c2e386c114c2) (w 0x4435d868b015e 0x9fc30c87450c12 0x1c02e80c106a2 0x62000c041001a))) (q (q (w 0x1e140d18287053e 0x113a008c00704fe 0x560d187e9008a 0xfb4295830d11f1) (w 0x1c0d180dd07d2 0xd443a2824c8033 0x19c11a86488043 0x192c01480208063)) (q (w 0x155c2de8015087a 0x441458247053e 0x1e141a887450032 0x1c403181a304fe) (w 0x1c033806d00ee 0x16dc3ed802c8023 0xa2c14680b304be 0xd7c193803f06a6)))) (q (q (q (w 0x1b74372843d15ca 0x1c403b806d0022 0x141c25c81a3001e 0x9fc3c283510e8a) (w 0x14ac557400f800e 0x374072866507d2 0x65a008c00f0592 0x19c0188649045e)) (q (w 0x1a44003800f0022 0x34000804100ba 0x20cc1d3805a8003 0x1ada006c0631456) (w 0x1ba000c0030002 0x1d640ec800f838e 0x1ba402b83510f36 0x134428b8a608023))) (q (q (w 0x1bc11d827104d6 0x104361802503b2 0x171c13f860900ae 0x4003805d0022) (w 0x6626483508023 0x122010c0e9027d 0xb240ee81e50336 0xd443cd8019042e)) (q (w 0x19c11b86488053 0x412e80070052 0x17438086950022 0x5421e80268053) (w 0x1dc03385570b7a 0xdc0d1802100e2 0x8611b89aa802b 0x1341cd80150d21)))))) (q (q (q (q (q (w 0x9fc3c283510e8a 0x4402e80070052 0x77402a819c802b 0x6410b82c903ca) (w 0x9fc30483510f36 0xd443a2800c8033 0x97400c86bd0d16 0x10435e868b0d76)) (q (w 0x1c008805d002a 0x15c00740018002 0x60018000801b 0x37437588bf06bd) (w 0x1ba409083530346 0x3e003800100ba 0x18c1c1835b136d 0x1a5c1af830d0736))) (q (q (w 0xe6c34a40118346 0x200ac007001e 0x3c34a805d0022 0x8dc4d44011800e) (w 0x5200cc0070736 0x1a3c00c86990066 0x1f1c1a885f10022 0x17434b835f0d3e)) (q (w 0x1c00786950346 0x74229400f8082 0x20f41088401067a 0x17dc35f8025093e) (w 0x17bc13f85e30182 0x1af435d85c70642 0x8a008c6c300c6 0x18c0208011074e)))) (q (q (q (w 0x7540b5863f0d6a 0x171c34586bb08ea 0x9fc2bb85e3001e 0x402e8121062a) (w 0x5043374001800e 0x23bc16c804e801f 0x3043118661018e 0x39400780d30dda)) (q (w 0x10402e82c901ba 0x26ac01a8a26801f 0x332007c007001e 0x17143d28427007a) (w 0x34c373401181ee 0xb2407580e90022 0x4607b87a502d6 0x1bcc00880590e29))) (q (q (w 0x3a418a85930896 0x14a008c0070592 0xb6433c815701a2 0x135c21d83ff028e) (w 0x2c8c14c86e30cbe 0x39409080110dca 0x3dc3d282c902d6 0x3c0d780c10c46)) (q (w 0x1c02e80410002 0x7c15187da801f 0x13a402883c70432 0x25423286eb0de2) (w 0x167c22586f30466 0x27425c80c10c32 0x3a418a8593000e 0x8413982c901d6))))) (q (q (q (q (w 0x1c0208001001e 0xb82007c69100ba 0x3c003805d04e6 0xc00286b70002) (w 0x1d43ea81788003 0x1a007c001000e 0x29cc0434011813a 0x1be440086fe802b)) (q (w 0x5604b80148033 0x5cc01a853100f9 0x65404680c4803b 0x54043801f800a) (w 0xf8400c401594e6 0x3dc060877d0bee 0x214288800f002a 0x17437580070082))) (q (q (w 0x1b9a00ac0010eee 0x1df411b801987c2 0x1400a801101ee 0x43bb805d04e6) (w 0x5604280008023 0x5d402580ff0039 0x18b415786d8803b 0xc542c989e90246)) (q (w 0x7405c40218a22 0x54007802100d6 0x43bb80070082 0x22007c0050022) (w 0x8dc00c8001003a 0x1ddc07b877d001e 0x3e00080a70002 0x3e0078a850001)))) (q (q (q (w 0x47a008c0010136 0x48c1f6830d1592 0x17402089e90dce 0x1c46d8101020a) (w 0x40078047000a 0x4c26f400f8022 0xc542cf81230e82 0x4626c827f0bc6)) (q (w 0x76401a82d90189 0x1bfc02186f90ffa 0x27a406086230022 0x1437586b70c5a) (w 0x12f41b186508023 0x4e00b802b0e56 0x44009876309c1 0x3dc3be89e90c5a))) (q (q (w 0x14375827f0bc6 0x1c139808f0082 0x240402e8777000a 0x400780910316) (w 0xdfc1a2851a8023 0x2f400f808b032e 0x24409183850012 0x5e2009c8170002)) (q (w 0x1e744ce86f50016 0x167c1b680130d72 0x27a413f85e3062a 0x9cc04780410316) (w 0x24402e8005000e 0x2e0088001001e 0xac1c2802f00b5 0x9fc2f182cb0246))))))) (q (q (q (w 0x198c3ee80608027 0x1ae43ce899d0dfa 0x27a4008800b0026 0xc542cf836d0316) (w 0x9cc04780410dd6 0x1ddc0488005000e 0x29c000800f00ba 0x25bc04d40058002)) (q (w 0xc0078001000a 0x5cc41187d48007 0x8cc24d40058002 0x4440cb806b13d6) (w 0x74025801f001a 0x3ec020801b00ea 0x22005c17502e6 0x1c07d800b01ae))) (q (w 0x40b981750036 0x43bb80050006 0xc0da809a8007 0x3b0002) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h31 h45 h55 h59 h61 h80 h88 h95 h96 h107 h108 h109 h111 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have good : Claims4 f s2541437 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1094 18),Z2341,Z3831⟩,⟨Z333,Z1341,Z2690,Z3956⟩,⟨(R u107 Z556 107),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R Z3015 u114 114),Z4153⟩,⟨Z782,(R (R Z2009 u111 111) u119 119),Z3500,Z782⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1181 u95 95) u119 119),(R u63 Z2392 63),Z3868⟩,⟨(R Z378 u24 24),Z1398,Z2757,Z4017⟩,⟨Z618,(R Z1795 u97 97),(R u127 (R u125 Z3161 125) 127),Z618⟩,⟨Z934,Z2044,Z3589,Z934⟩⟩,⟨⟨(R u65 Z221 65),Z1242,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3902⟩,⟨(R u65 Z443 65),Z1452,(R (R Z2883 u24 24) u55 55),Z4048⟩,⟨(R Z668 u109 109),(R (R Z1874 u33 33) u45 45),(R u63 Z3266 63),(R Z668 u109 109)⟩,⟨(R u18 Z972 18),(R u107 Z2093 107),Z3680,(R u18 Z972 18)⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1293 18),(R (R Z2645 u119 119) u123 123),(R (R Z3930 u45 45) u109 109)⟩,⟨Z515,Z1509,(R u125 Z2956 125),Z4111⟩,⟨Z725,(R u98 Z1942 98),Z3339,Z725⟩,⟨Z1037,(R u98 Z2163 98),Z3786,Z1037⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u88 (R u82 Z1113 82) 88),Z2368,Z3837⟩,⟨Z340,(R (R Z1364 u31 31) u59 59),(R Z2699 u114 114),Z3963⟩,⟨Z565,(R u98 Z1739 98),Z3085,Z4157⟩,⟨Z790,Z2016,Z3536,Z790⟩⟩,⟨⟨Z175,(R u96 (R u88 Z1217 88) 96),Z2453,Z3879⟩,⟨(R Z401 u80 80),Z1423,Z2768,Z4029⟩,⟨Z624,(R u34 Z1810 34),Z3177,Z624⟩,⟨(R Z941 u17 17),Z2051,Z3596,(R Z941 u17 17)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1256 u17 17),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3912⟩,⟨(R u65 Z450 65),(R (R Z1470 u31 31) u61 61),(R u88 Z2904 88),Z4056⟩,⟨Z694,Z1894,(R u63 Z3272 63),Z694⟩,⟨(R u82 Z998 82),Z2117,Z3697,(R u82 Z998 82)⟩⟩,⟨⟨Z309,(R u18 Z1306 18),Z2653,Z3936⟩,⟨Z524,(R u96 Z1527 96),Z2966,(R (R Z4127 u45 45) u109 109)⟩,⟨(R Z747 u31 31),(R u98 Z1950 98),Z3445,(R Z747 u31 31)⟩,⟨(R Z1044 u17 17),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3793,(R Z1044 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1141,Z2374,Z3847⟩,⟨Z344,Z1370,(R (R Z2722 u55 55) u61 61),(R (R Z3971 u45 45) u109 109)⟩,⟨Z593,(R (R Z1770 u33 33) u43 43),(R Z3096 u59 59),Z4161⟩,⟨(R u82 Z906 82),Z2025,Z3542,(R u82 Z906 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u96 (R u88 Z1225 88) 96),Z2460,Z3883⟩,⟨(R u1 Z421 1),(R u96 Z1432 96),(R Z2801 u114 114),Z4033⟩,⟨Z645,(R u98 Z1828 98),(R Z3201 u61 61),Z645⟩,⟨Z952,Z2057,Z3632,Z952⟩⟩,⟨⟨(R u65 Z238 65),Z1267,(R (R Z2619 u55 55) u59 59),Z3916⟩,⟨Z486,(R u125 Z1482 125),(R (R Z2934 u59 59) u61 61),Z4062⟩,⟨Z716,(R u34 Z1911 34),Z3321,Z716⟩,⟨(R u88 (R u82 Z1009 82) 88),(R u34 Z2128 34),Z3759,(R u88 (R u82 Z1009 82) 88)⟩⟩,⟨⟨Z317,(R u82 Z1323 82),Z2665,Z3940⟩,⟨Z544,(R u96 Z1538 96),(R Z2991 u50 50),(R (R Z4131 u45 45) u109 109)⟩,⟨Z761,(R Z1982 u55 55),Z3463,Z761⟩,⟨Z1063,Z2235,Z3806,Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1155 u31 31) u55 55),(R Z2378 u109 109),Z3858⟩,⟨Z349,(R (R Z1390 u95 95) u123 123),(R u125 Z2743 125),Z3977⟩,⟨(R (R Z613 u80 80) u108 108),(R u107 Z1781 107),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4165⟩,⟨Z917,Z2040,Z3574,Z917⟩⟩,⟨⟨(R u1 Z207 1),(R u88 Z1231 88),(R (R (R (R Z2486 u80 80) u108 108) u111 111) u128 128),Z3895⟩,⟨(R u65 Z434 65),(R u96 Z1438 96),Z2859,Z4041⟩,⟨Z652,(R u98 Z1841 98),(R Z3229 u128 128),Z652⟩,⟨(R Z964 u81 81),Z2062,Z3641,(R Z964 u81 81)⟩⟩,⟨⟨Z261,(R Z1285 u81 81),Z2636,Z3922⟩,⟨(R Z509 u66 66),Z1500,(R u125 Z2944 125),Z4105⟩,⟨(R Z721 u80 80),(R u34 Z1922 34),Z3328,(R Z721 u80 80)⟩,⟨Z1023,(R u98 Z2151 98),Z3764,Z1023⟩⟩,⟨⟨Z323,(R u82 Z1331 82),Z2678,Z3949⟩,⟨Z550,(R u96 Z1542 96),Z3001,Z4137⟩,⟨(R (R Z776 u95 95) u111 111),Z1991,Z3488,(R (R Z776 u95 95) u111 111)⟩,⟨(R Z1072 u81 81),Z2241,Z3827,(R Z1072 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1100 u24 24),Z2343,Z3832⟩,⟨Z334,Z1349,Z2691,Z3957⟩,⟨(R u107 Z557 107),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z3016 u114 114),Z4154⟩,⟨Z784,(R (R Z2010 u111 111) u119 119),Z3517,Z784⟩⟩,⟨⟨(R u65 Z129 65),(R u96 (R u88 Z1210 88) 96),(R u63 Z2402 63),Z3873⟩,⟨Z386,Z1403,Z2761,(R (R Z4024 u45 45) u109 109)⟩,⟨Z619,Z1799,(R u127 (R u125 Z3163 125) 127),Z619⟩,⟨Z935,Z2045,Z3591,Z935⟩⟩,⟨⟨(R u65 Z225 65),Z1247,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3906⟩,⟨(R u65 Z446 65),Z1455,(R (R Z2884 u24 24) u55 55),Z4049⟩,⟨(R Z669 u109 109),Z1881,(R u63 Z3267 63),(R Z669 u109 109)⟩,⟨(R u18 Z974 18),(R u107 Z2094 107),Z3684,(R u18 Z974 18)⟩⟩,⟨⟨Z300,(R u18 Z1297 18),(R (R Z2646 u119 119) u123 123),Z3931⟩,⟨Z517,Z1510,(R u125 Z2957 125),Z4112⟩,⟨Z726,(R u98 Z1943 98),Z3341,Z726⟩,⟨Z1038,(R u107 Z2211 107),Z3787,Z1038⟩⟩⟩,⟨⟨⟨Z88,(R u88 (R u82 Z1114 82) 88),Z2369,Z3839⟩,⟨Z341,(R (R Z1366 u31 31) u59 59),Z2700,Z3964⟩,⟨Z571,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3092 u59 59),Z4158⟩,⟨Z792,Z2019,Z3538,Z792⟩⟩,⟨⟨Z176,(R u96 (R u88 Z1222 88) 96),Z2456,Z3880⟩,⟨(R u1 Z408 1),(R u96 Z1425 96),(R Z2776 u50 50),Z4030⟩,⟨Z630,(R u34 Z1811 34),(R Z3198 u61 61),Z630⟩,⟨Z948,Z2052,Z3604,Z948⟩⟩,⟨⟨(R u65 Z232 65),Z1262,Z2594,Z3913⟩,⟨(R u65 Z452 65),(R (R Z1471 u31 31) u61 61),(R (R Z2906 u119 119) u128 128),Z4059⟩,⟨Z695,(R (R Z1903 u97 97) u109 109),Z3317,Z695⟩,⟨(R u82 Z1000 82),(R u34 Z2119 34),Z3706,(R u82 Z1000 82)⟩⟩,⟨⟨Z310,(R u82 Z1316 82),Z2655,Z3937⟩,⟨Z529,(R u96 Z1528 96),Z2968,(R (R Z4128 u45 45) u109 109)⟩,⟨(R Z748 u31 31),Z1955,Z3456,(R Z748 u31 31)⟩,⟨(R Z1046 u17 17),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3800,(R Z1046 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z1151 u24 24) u31 31) u55 55),Z2375,Z3848⟩,⟨Z345,Z1375,(R (R Z2724 u55 55) u61 61),Z3972⟩,⟨Z594,(R u107 Z1777 107),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4162⟩,⟨(R u82 Z907 82),Z2028,Z3543,(R u82 Z907 82)⟩⟩,⟨⟨Z194,(R u96 (R u88 Z1226 88) 96),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3884⟩,⟨(R u1 Z423 1),(R u96 Z1433 96),(R Z2802 u114 114),Z4034⟩,⟨Z646,(R u98 Z1829 98),(R u125 Z3209 125),Z646⟩,⟨Z960,Z2059,Z3633,Z960⟩⟩,⟨⟨(R u65 Z239 65),Z1273,(R (R Z2620 u55 55) u59 59),Z3917⟩,⟨Z497,(R u125 Z1492 125),(R (R Z2935 u59 59) u61 61),Z4063⟩,⟨(R Z718 u80 80),(R u34 Z1916 34),Z3323,(R Z718 u80 80)⟩,⟨(R u82 Z1010 82),(R u34 Z2134 34),Z3761,(R u82 Z1010 82)⟩⟩,⟨⟨Z318,(R u82 Z1325 82),(R Z2670 u50 50),Z3943⟩,⟨(R u107 Z545 107),(R u96 Z1539 96),Z2992,(R (R Z4132 u45 45) u109 109)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R Z1983 u55 55),Z3464,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1064,Z2236,Z3816,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u88 Z1156 88),(R Z2379 u109 109),Z3860⟩,⟨Z350,(R (R Z1392 u95 95) u123 123),(R Z2749 u119 119),Z3978⟩,⟨(R (R Z614 u80 80) u108 108),(R u107 Z1789 107),(R u127 (R u125 Z3151 125) 127),Z4166⟩,⟨Z922,Z2041,Z3575,Z922⟩⟩,⟨⟨(R u1 Z211 1),Z1235,Z2488,Z3896⟩,⟨(R u65 Z437 65),(R u96 Z1439 96),Z2871,Z4044⟩,⟨Z656,(R Z1850 u108 108),(R u63 Z3235 63),Z656⟩,⟨(R Z966 u81 81),Z2063,Z3644,(R Z966 u81 81)⟩⟩,⟨⟨Z275,(R Z1286 u81 81),(R (R Z2641 u119 119) u123 123),Z3923⟩,⟨(R Z510 u66 66),Z1506,(R u125 Z2945 125),Z4108⟩,⟨Z722,(R u98 Z1932 98),Z3333,Z722⟩,⟨Z1025,(R u98 Z2152 98),Z3773,Z1025⟩⟩,⟨⟨Z328,(R u82 Z1332 82),Z2681,(R (R Z3951 u45 45) u109 109)⟩,⟨(R u107 Z551 107),Z1545,Z3003,Z4138⟩,⟨Z778,(R (R Z2005 u111 111) u119 119),Z3495,Z778⟩,⟨(R Z1074 u81 81),Z2242,Z3828,(R Z1074 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u88 (R u82 Z1103 82) 88),Z2345,Z3833⟩,⟨Z335,Z1355,(R Z2696 u114 114),Z3959⟩,⟨(R u107 Z558 107),(R u98 Z1735 98),(R Z3017 u114 114),Z4155⟩,⟨Z786,Z2011,Z3524,Z786⟩⟩,⟨⟨(R u65 Z130 65),(R u96 (R u88 Z1213 88) 96),Z2435,Z3874⟩,⟨(R u88 Z389 88),Z1404,Z2762,Z4025⟩,⟨Z620,(R u34 Z1801 34),(R u127 (R u125 Z3165 125) 127),Z620⟩,⟨Z936,Z2046,Z3594,Z936⟩⟩,⟨⟨(R u65 Z226 65),Z1248,(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z3908 u45 45) u109 109)⟩,⟨(R u65 Z447 65),Z1464,(R u88 Z2898 88),Z4053⟩,⟨(R Z670 u109 109),Z1882,(R u63 Z3269 63),(R Z670 u109 109)⟩,⟨(R u18 Z985 18),(R u107 Z2106 107),Z3686,(R u18 Z985 18)⟩⟩,⟨⟨Z305,(R u18 Z1299 18),Z2647,Z3934⟩,⟨Z518,Z1519,(R Z2962 u123 123),Z4113⟩,⟨Z729,(R u98 Z1944 98),Z3385,Z729⟩,⟨Z1039,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3789,Z1039⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u88 (R u82 Z1115 82) 88),Z2370,Z3841⟩,⟨Z342,(R (R Z1367 u31 31) u59 59),Z2707,Z3965⟩,⟨Z572,Z1746,(R Z3093 u59 59),Z4159⟩,⟨Z795,Z2020,Z3539,Z795⟩⟩,⟨⟨Z184,(R u96 (R u88 Z1223 88) 96),Z2458,Z3881⟩,⟨(R u1 Z417 1),(R u96 Z1426 96),Z2794,Z4031⟩,⟨Z632,(R u34 Z1813 34),(R Z3199 u61 61),Z632⟩,⟨Z950,Z2054,Z3613,Z950⟩⟩,⟨⟨(R u65 Z233 65),Z1264,(R (R Z2615 u55 55) u59 59),Z3914⟩,⟨Z460,(R (R Z1473 u31 31) u61 61),Z2912,Z4060⟩,⟨Z703,(R u34 Z1906 34),Z3318,Z703⟩,⟨(R u88 (R u82 Z1007 82) 88),(R u34 Z2122 34),Z3756,(R u88 (R u82 Z1007 82) 88)⟩⟩,⟨⟨Z314,(R u82 Z1319 82),Z2656,Z3938⟩,⟨Z539,(R u96 Z1529 96),Z2969,(R (R Z4129 u45 45) u109 109)⟩,⟨(R Z749 u31 31),Z1958,Z3460,(R Z749 u31 31)⟩,⟨Z1052,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3801,Z1052⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z1153 u24 24) u31 31) u55 55),(R Z2376 u109 109),Z3849⟩,⟨Z346,Z1381,(R (R Z2726 u55 55) u61 61),Z3975⟩,⟨Z599,Z1778,(R (R Z3119 u123 123) u128 128),Z4163⟩,⟨(R u82 Z910 82),Z2031,Z3559,(R u82 Z910 82)⟩⟩,⟨⟨(R u1 Z195 1),(R u88 Z1227 88),(R (R (R (R Z2484 u80 80) u108 108) u111 111) u128 128),Z3885⟩,⟨(R u1 Z424 1),Z1436,(R Z2804 u114 114),Z4038⟩,⟨Z647,(R u98 Z1837 98),(R u125 Z3211 125),Z647⟩,⟨Z961,Z2060,Z3637,Z961⟩⟩,⟨⟨Z244,Z1274,Z2623,Z3918⟩,⟨Z498,(R u125 Z1493 125),(R (R Z2938 u59 59) u61 61),Z4064⟩,⟨(R Z719 u80 80),(R u34 Z1917 34),Z3325,(R Z719 u80 80)⟩,⟨(R u82 Z1011 82),(R u34 Z2137 34),Z3762,(R u82 Z1011 82)⟩⟩,⟨⟨Z319,(R u82 Z1328 82),(R Z2671 u50 50),Z3944⟩,⟨(R u107 Z547 107),(R u96 Z1540 96),Z2994,Z4135⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R Z1984 u55 55),Z3465,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨Z1065,Z2239,Z3823,Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u88 Z1158 88),(R Z2380 u109 109),Z3861⟩,⟨Z351,(R (R Z1393 u95 95) u123 123),Z2753,Z3979⟩,⟨(R (R Z616 u80 80) u108 108),(R u107 Z1790 107),(R u127 (R u125 Z3152 125) 127),Z4167⟩,⟨Z924,Z2042,Z3577,Z924⟩⟩,⟨⟨(R u1 Z212 1),Z1236,Z2499,Z3897⟩,⟨(R u65 Z440 65),Z1444,(R Z2880 u55 55),Z4045⟩,⟨Z658,Z1852,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z658⟩,⟨(R Z967 u81 81),Z2064,Z3651,(R Z967 u81 81)⟩⟩,⟨⟨Z281,Z1288,(R (R Z2642 u119 119) u123 123),Z3924⟩,⟨Z512,Z1507,Z2948,Z4109⟩,⟨(R Z723 u80 80),(R u98 Z1936 98),Z3335,(R Z723 u80 80)⟩,⟨Z1027,(R u98 Z2160 98),Z3774,Z1027⟩⟩,⟨⟨Z330,(R u82 Z1334 82),Z2682,Z3952⟩,⟨(R u107 Z554 107),Z1551,Z3004,Z4139⟩,⟨Z779,(R Z2006 u111 111),Z3496,Z779⟩,⟨Z1076,Z2243,Z3829,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1109 82),Z2367,Z3835⟩,⟨Z336,(R (R Z1363 u31 31) u59 59),(R Z2697 u114 114),Z3960⟩,⟨Z559,(R u98 Z1736 98),Z3071,Z4156⟩,⟨Z788,Z2013,Z3527,Z788⟩⟩,⟨⟨Z172,(R u96 (R u88 Z1216 88) 96),Z2446,Z3875⟩,⟨(R u88 Z395 88),(R u96 Z1421 96),Z2767,Z4028⟩,⟨Z621,(R u34 Z1802 34),(R u125 (R Z3175 u109 109) 125),Z621⟩,⟨(R Z940 u17 17),Z2047,Z3595,(R Z940 u17 17)⟩⟩,⟨⟨(R u65 Z227 65),Z1251,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3909⟩,⟨(R u65 Z449 65),(R (R Z1469 u31 31) u61 61),(R u88 Z2901 88),(R (R Z4055 u45 45) u109 109)⟩,⟨Z681,Z1888,(R u63 Z3270 63),Z681⟩,⟨(R u88 (R u82 Z997 82) 88),(R (R Z2115 u97 97) u109 109),Z3688,(R u88 (R u82 Z997 82) 88)⟩⟩,⟨⟨Z308,(R u18 Z1303 18),Z2652,Z3935⟩,⟨Z520,(R Z1521 u32 32),Z2965,(R (R Z4124 u45 45) u109 109)⟩,⟨Z735,(R u98 Z1948 98),Z3399,Z735⟩,⟨Z1043,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3792,Z1043⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1129,Z2371,Z3842⟩,⟨Z343,Z1369,(R (R Z2721 u55 55) u61 61),Z3969⟩,⟨Z574,(R (R Z1768 u33 33) u43 43),(R Z3094 u59 59),Z4160⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2021,Z3540,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z185,(R u88 Z1224 88),Z2459,Z3882⟩,⟨(R u1 Z420 1),(R u96 Z1427 96),Z2799,Z4032⟩,⟨(R Z643 u45 45),(R u98 Z1826 98),(R Z3200 u61 61),(R Z643 u45 45)⟩,⟨Z951,Z2055,Z3620,Z951⟩⟩,⟨⟨(R u65 Z237 65),Z1265,(R (R Z2616 u55 55) u59 59),Z3915⟩,⟨Z471,(R u125 Z1480 125),(R (R Z2933 u59 59) u61 61),Z4061⟩,⟨Z714,(R u34 Z1910 34),Z3319,Z714⟩,⟨(R u88 (R u82 Z1008 82) 88),(R u34 Z2125 34),Z3758,(R u88 (R u82 Z1008 82) 88)⟩⟩,⟨⟨Z315,(R u82 Z1322 82),Z2664,Z3939⟩,⟨(R u107 Z542 107),(R u96 Z1530 96),Z2978,(R (R Z4130 u45 45) u109 109)⟩,⟨(R Z750 u31 31),Z1971,Z3462,(R Z750 u31 31)⟩,⟨Z1057,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3803,Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z1154 u24 24) u31 31) u55 55),(R Z2377 u109 109),Z3854⟩,⟨Z347,(R (R Z1389 u95 95) u123 123),(R u125 Z2735 125),Z3976⟩,⟨(R Z612 u80 80),(R u107 Z1780 107),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4164⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2039,Z3572,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u1 Z206 1),(R u96 (R u88 Z1228 88) 96),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3886⟩,⟨(R u1 Z426 1),(R u96 Z1437 96),(R Z2805 u114 114),(R (R Z4040 u45 45) u109 109)⟩,⟨Z650,(R u98 Z1838 98),(R u125 Z3212 125),Z650⟩,⟨Z963,Z2061,Z3639,Z963⟩⟩,⟨⟨Z249,(R Z1282 u81 81),Z2630,Z3919⟩,⟨Z504,(R Z1494 u95 95),(R u125 Z2943 125),(R (R Z4104 u45 45) u109 109)⟩,⟨(R Z720 u80 80),(R u34 Z1918 34),Z3327,(R Z720 u80 80)⟩,⟨(R u82 Z1012 82),(R u98 Z2148 98),Z3763,(R u82 Z1012 82)⟩⟩,⟨⟨Z320,(R u82 Z1329 82),(R Z2673 u50 50),Z3945⟩,⟨(R u107 Z548 107),(R u96 Z1541 96),Z2995,Z4136⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1985,Z3467,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R Z1071 u81 81),Z2240,Z3826,(R Z1071 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u88 Z1161 88),(R u63 Z2390 63),Z3866⟩,⟨Z362,Z1394,Z2755,Z3980⟩,⟨(R (R Z617 u80 80) u108 108),(R u107 Z1792 107),(R u127 (R u125 Z3154 125) 127),(R (R Z617 u80 80) u108 108)⟩,⟨Z926,Z2043,Z3579,Z926⟩⟩,⟨⟨(R u1 Z213 1),Z1239,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3901⟩,⟨(R u65 Z441 65),Z1447,(R (R Z2881 u24 24) u55 55),Z4046⟩,⟨(R Z667 u109 109),Z1855,(R u63 Z3265 63),(R Z667 u109 109)⟩,⟨(R Z969 u81 81),(R (R (R Z2086 u33 33) u43 43) u45 45),Z3670,(R Z969 u81 81)⟩⟩,⟨⟨Z282,(R u18 Z1290 18),(R Z2644 u123 123),Z3928⟩,⟨Z513,Z1508,(R u125 Z2955 125),Z4110⟩,⟨Z724,(R u98 Z1937 98),Z3337,Z724⟩,⟨Z1032,(R u98 Z2161 98),Z3784,Z1032⟩⟩,⟨⟨Z331,Z1337,Z2683,Z3955⟩,⟨Z555,(R u96 (R u88 Z1643 88) 96),Z3007,Z4140⟩,⟨Z781,(R (R Z2008 u111 111) u119 119),Z3498,Z781⟩,⟨(R u18 Z1081 18),Z2329,Z3830,(R u18 Z1081 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
