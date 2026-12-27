import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s2394387 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 35737416622097) (lf 1728715) (lf 136349643374616)) (node (lf 7600770206283894702214) (lf 31339772715033) (lf 13577380161132188991568) (lf 7600770206283894702214)) (node (lf 10330573028832560988168) (lf 14228750536) (lf 3522833) (lf 10330573028832560988168)) (node (lf 127005338443943) (lf 132505178595533) (lf 3318163) (lf 127005338443943))) (node (node (lf 13356032135) (lf 132503030849681) (lf 1892455) (lf 105564793733166)) (node (lf 10134659219) (lf 136901614297241) (lf 203416228479026) (lf 10134659219)) (node (lf 10537361555) (lf 5973352521) (lf 3211559) (lf 10537361555)) (node (lf 11879653543) (lf 6241820755) (lf 3539307) (lf 11879653543))) (node (node (lf 13624500363) (lf 3825639475) (lf 66528037642281) (lf 136352327729216)) (node (lf 17044108140563) (lf 4362575917) (lf 136905573990584) (lf 17044108140563)) (node (lf 10671546511) (lf 13893197963) (lf 3391803) (lf 10671546511)) (node (lf 4094009387) (lf 48934106587159) (lf 3539321) (lf 4094009387))) (node (node (lf 81605370651179753903570950) (lf 1396146674501828630) (lf 199018853187626) (lf 81605370651179753903570950)) (node (lf 118208171548823) (lf 70922862534705) (lf 8658034753) (lf 118208171548823)) (node (lf 160532187676712) (lf 12322785372643846045710) (lf 3162443) (lf 160532187676712)) (node (lf 1360113478899417102) (lf 1777753) (lf 95667175669776) (lf 1360113478899417102)))) (node (node (node (lf 9799024774) (lf 62125695672337) (lf 120960373571738) (lf 126454307012636)) (node (lf 114908697059465) (lf 66524279119897) (lf 132507057660081) (lf 114908697059465)) (node (lf 14563877015) (lf 118211393167559) (lf 3359007) (lf 14563877015)) (node (lf 127005875364007) (lf 132505178595473) (lf 3408231) (lf 127005875364007))) (node (node (lf 900812294115631238) (lf 132504104607889) (lf 1612345298024710182) (lf 136351119769646)) (node (lf 14161207443) (lf 136902151184537) (lf 958517) (lf 14161207443)) (node (lf 1286173) (lf 14564270279) (lf 3440943) (lf 1286173)) (node (lf 15637815465) (lf 14564368595) (lf 3457393) (lf 15637815465))) (node (node (lf 17043571204107) (lf 12685058227) (lf 136905372803303) (lf 1753174)) (node (lf 30238247673863) (lf 499765) (lf 8657936445) (lf 30238247673863)) (node (lf 12953313437) (lf 7315497035) (lf 3522875) (lf 12953313437)) (node (lf 11611234445) (lf 12617996333166656897094) (lf 3391869) (lf 11611234445))) (node (node (lf 113809185431687) (lf 100617327796375) (lf 925805) (lf 113809185431687)) (node (lf 118208171532435) (lf 1441222253865304112) (lf 3195139) (lf 118208171532435)) (node (lf 12081004712) (lf 114912858300559) (lf 3408207) (lf 12081004712)) (node (lf 97318524510351) (lf 66526426865689) (lf 126453501706256) (lf 97318524510351)))) (node (node (node (lf 2617434119) (lf 91882494582086001678942224) (lf 14832803997) (lf 100066161770526)) (node (lf 14026940553) (lf 94300641405253634983526424) (lf 132506990543024) (lf 14026940553)) (node (lf 2080612379) (lf 118211393151111) (lf 3490079) (lf 2080612379)) (node (lf 1035923583082487942) (lf 5839167571) (lf 3539303) (lf 1035923583082487942))) (node (node (lf 2885902347) (lf 3691421747) (lf 15503769766) (lf 126456051843126)) (node (lf 29139004497941) (lf 4094058539) (lf 13872528070710125199448) (lf 29139004497941)) (node (lf 1302559) (lf 14027399305) (lf 3359031) (lf 1302559)) (node (lf 368683) (lf 16443449557) (lf 3391859) (lf 368683))) (node (node (lf 25840603766799) (lf 12416622741) (lf 136904835915945) (lf 2031736)) (node (lf 47830836371475) (lf 4362575925) (lf 1711438234930348092) (lf 47830836371475)) (node (lf 10537345169) (lf 15906480331) (lf 3473729) (lf 10537345169)) (node (lf 15906250925) (lf 119311441748167) (lf 3359103) (lf 15906250925))) (node (node (lf 96217938911371) (lf 101167352037526) (lf 892973) (lf 96217938911371)) (node (lf 118209782210711) (lf 12953526449) (lf 3350935) (lf 118209782210711)) (node (lf 56628540153895) (lf 936862535504150670) (lf 3162451) (lf 56628540153895)) (node (lf 96768768688270) (lf 119311441666201) (lf 86871619387416) (lf 96768768688270)))) (node (node (node (lf 11208351879) (lf 106114751783081) (lf 6376054815) (lf 126454441230366)) (node (lf 3422740499) (lf 106115288719529) (lf 7852548147) (lf 3422740499)) (node (lf 2080595979) (lf 1035941177416278150) (lf 3227941) (lf 2080595979)) (node (lf 3825541159) (lf 118211795902611) (lf 3359083) (lf 3825541159))) (node (node (lf 11476787339) (lf 417811) (lf 62129454243881) (lf 117660629778496)) (node (lf 117110136348821) (lf 172627352436762) (lf 136905641238713) (lf 117110136348821)) (node (lf 1288081172555055118) (lf 5302231115) (lf 3506487) (lf 1288081172555055118)) (node (lf 11678351531) (lf 9003002018649834406036) (lf 3375481) (lf 11678351531))) (node (node (lf 43432789794827) (lf 1499191) (lf 1117020816129196200) (lf 43432789794827)) (node (lf 47832446984199) (lf 106115557073053) (lf 1056889) (lf 47832446984199)) (node (lf 86871888822416) (lf 15906611405) (lf 3227973) (lf 86871888822416)) (node (lf 1433647) (lf 118761685926086) (lf 3473791) (lf 1433647))) (node (node (lf 113810124955783) (lf 31339772813337) (lf 15906472108) (lf 113810124955783)) (node (lf 7896026205551422750854) (lf 178126521466952) (lf 3514795) (lf 7896026205551422750854)) (node (lf 56628540137479) (lf 1712209) (lf 3539287) (lf 56628540137479)) (node (lf 35737416622125) (lf 977398781112287384) (lf 117657945423896) (lf 35737416622125))))) (node (node (node (node (lf 1138823) (lf 62126769446959) (lf 14161633435) (lf 100066027552796)) (node (lf 7600842263877932630150) (lf 66524279136281) (lf 13577380161132188991536) (lf 7600842263877932630150)) (node (lf 10330573028832560971784) (lf 1630279) (lf 3490073) (lf 10330573028832560971784)) (node (lf 100616656707719) (lf 114912858316945) (lf 3342687) (lf 100616656707719))) (node (node (lf 13745036271623) (lf 106114751766673) (lf 1612345848116297798) (lf 1425454)) (node (lf 12013707411) (lf 106115288703129) (lf 2007157) (lf 12013707411)) (node (lf 10537361547) (lf 7047094345) (lf 3309863) (lf 10537361547)) (node (lf 12416524455) (lf 7852433491) (lf 3285391) (lf 12416524455))) (node (node (lf 7453250302387237781643) (lf 7852171315) (lf 13282160193960348811304) (lf 1687630)) (node (lf 17044108140551) (lf 4362575901) (lf 1121530463204868280) (lf 17044108140551)) (node (lf 87421510402190) (lf 113263389532298) (lf 3440955) (lf 87421510402190)) (node (lf 4094042157) (lf 52232775720983) (lf 3187075) (lf 4094042157))) (node (node (lf 87420906365067) (lf 1396146674501730326) (lf 199018852991018) (lf 87420906365067)) (node (lf 100615582834823) (lf 1441187618913452080) (lf 8657969217) (lf 100615582834823)) (node (lf 1417385) (lf 12322848423588720590862) (lf 3244363) (lf 1417385)) (node (lf 1360113478899384334) (lf 66526426882133) (lf 100065222246416) (lf 1360113478899384334)))) (node (node (node (lf 1105927) (lf 62126769446953) (lf 1810525) (lf 131951865233436)) (node (lf 11879456911) (lf 35737953443865) (lf 132506789224625) (lf 11879456911)) (node (lf 14564139161) (lf 127007486189767) (lf 3408159) (lf 14564139161)) (node (lf 127005338427527) (lf 941365585509941392) (lf 3424615) (lf 127005338427527))) (node (node (lf 1138699) (lf 8855234388183685070992) (lf 128108608413863) (lf 105565330604086)) (node (lf 12013756563) (lf 7084382990303170461848) (lf 136905641074869) (lf 12013756563)) (node (lf 51129237069845) (lf 15638012103) (lf 3457327) (lf 51129237069845)) (node (lf 15637881001) (lf 16443416787) (lf 3482023) (lf 15637881001))) (node (node (lf 25839664226315) (lf 12148170901) (lf 132506789404873) (lf 136353804124246)) (node (lf 47830433718279) (lf 4094009373) (lf 7852630077) (lf 47830433718279)) (node (lf 10671562897) (lf 6241787981) (lf 3350935) (lf 10671562897)) (node (lf 15906218155) (lf 12617996333166656897046) (lf 3416479) (lf 15906218155))) (node (node (lf 96217938927759) (lf 101167352135846) (lf 7584194637) (lf 96217938927759)) (node (lf 118209782145171) (lf 1441222253865271344) (lf 3260675) (lf 118209782145171)) (node (lf 1368103) (lf 114912858267791) (lf 3457359) (lf 1368103)) (node (lf 97318524477583) (lf 136903762043093) (lf 131951059927056) (lf 97318524477583)))) (node (node (node (lf 9597689991) (lf 106114751783085) (lf 14832738461) (lf 105563719991326)) (node (lf 14027202705) (lf 106115288719541) (lf 132506722107568) (lf 14027202705)) (node (lf 1946378259) (lf 127007486173319) (lf 3522847) (lf 1946378259)) (node (lf 1035927981128999046) (lf 5839151123) (lf 3211625) (lf 1035927981128999046))) (node (node (lf 9597722763) (lf 434227) (lf 1908841) (lf 131953610063926)) (node (lf 46731190542357) (lf 4094058523) (lf 13872528070710125199416) (lf 46731190542357)) (node (lf 17044242358287) (lf 15638143177) (lf 3408183) (lf 17044242358287)) (node (lf 385067) (lf 16443482325) (lf 3424627) (lf 385067))) (node (node (lf 43432789811215) (lf 16443187381) (lf 136905372803273) (lf 131956831289446)) (node (lf 30238650327047) (lf 4362575901) (lf 1711438234393477180) (lf 30238650327047)) (node (lf 12953297049) (lf 14832771277) (lf 3522881) (lf 12953297049)) (node (lf 15906349229) (lf 119311441748119) (lf 3383707) (lf 15906349229))) (node (node (lf 113810124955787) (lf 100617260679318) (lf 7584194637) (lf 113810124955787)) (node (lf 118209782145159) (lf 106115490054320) (lf 3416479) (lf 118209782145159)) (node (lf 30239724199943) (lf 114363102478478) (lf 3342675) (lf 30239724199943)) (node (lf 96768768655502) (lf 136903762043033) (lf 95667712540696) (lf 96768768655502)))) (node (node (node (lf 13355835527) (lf 132503030849705) (lf 6375989279) (lf 131951999451166)) (node (lf 3422773267) (lf 106115288719513) (lf 203417436569682) (lf 3422773267)) (node (lf 10404098780955983101962) (lf 1035945575462789254) (lf 3309861) (lf 10404098780955983101962)) (node (lf 3825606697) (lf 14430134419) (lf 3391851) (lf 3825606697))) (node (node (lf 13624270987) (lf 100617462112403) (lf 66527500755017) (lf 1572928)) (node (lf 810733705035423890) (lf 172626681348122) (lf 136904835801273) (lf 810733705035423890)) (node (lf 1288081172555022350) (lf 5302214667) (lf 3522871) (lf 1288081172555022350)) (node (lf 11544125578) (lf 1761367) (lf 3408249) (lf 11544125578))) (node (node (lf 25840603750407) (lf 31339772796951) (lf 1117024664621220008) (lf 25840603750407)) (node (lf 100615582834835) (lf 105565801250972) (lf 1056881) (lf 100615582834835)) (node (lf 105563720745112) (lf 8707854109071898132620) (lf 3293509) (lf 105563720745112)) (node (lf 26941189349415) (lf 118761685926038) (lf 3506559) (lf 26941189349415))) (node (node (lf 113811198697607) (lf 35737953558569) (lf 1974385) (lf 113811198697607)) (node (lf 1253401) (lf 1679561) (lf 3547567) (lf 1253401)) (node (lf 10847144907794660253702) (lf 62127843434573) (lf 3244381) (lf 10847144907794660253702)) (node (lf 26941189365777) (lf 1117012018828214424) (lf 1245208) (lf 26941189365777))))) (node (node (node (node (lf 1204359) (lf 62125695688721) (lf 1728667) (lf 105563585773596)) (node (lf 1187857) (lf 35737953542169) (lf 13577380161132188794928) (lf 1187857)) (node (lf 101715094462613) (lf 56630687948871) (lf 3522841) (lf 101715094462613)) (node (lf 127005875314855) (lf 132505178595529) (lf 3514795) (lf 127005875314855))) (node (node (lf 22541666230281) (lf 132504104607917) (lf 1612345848116297766) (lf 126455514972206)) (node (lf 10403111059) (lf 136902151184565) (lf 991349) (lf 10403111059)) (node (lf 10671579283) (lf 7047159881) (lf 3359023) (lf 10671579283)) (node (lf 15637749927) (lf 5704933397) (lf 3375473) (lf 15637749927))) (node (node (lf 918828892453732493) (lf 4094107701) (lf 13282196222757367775272) (lf 131955220676686)) (node (lf 30238650343447) (lf 532541) (lf 136904768684216) (lf 30238650343447)) (node (lf 10671595673) (lf 1679437) (lf 3473723) (lf 10671595673)) (node (lf 11879686315) (lf 52232641470535) (lf 3219847) (lf 11879686315))) (node (node (lf 96216999387275) (lf 1396146124410372118) (lf 199018181902378) (lf 96216999387275)) (node (lf 118209782161559) (lf 11806492703664571351088) (lf 3162371) (lf 118209782161559)) (node (lf 1482921) (lf 12322848423038629232654) (lf 3342667) (lf 1482921)) (node (lf 1360112928808026126) (lf 66526426882121) (lf 105562780467216) (lf 1360112928808026126)))) (node (node (node (lf 1543626759) (lf 62125695639569) (lf 6241820701) (lf 136349911810076)) (node (lf 14026940559) (lf 66524816023593) (lf 132506990739664) (lf 14026940559)) (node (lf 7969822186296669536392) (lf 127008023060679) (lf 3440927) (lf 7969822186296669536392)) (node (lf 127005875298439) (lf 1080978823225868432) (lf 3457383) (lf 127005875298439))) (node (node (lf 1812062219) (lf 8855301943827363070096) (lf 15571148998) (lf 117659958689846)) (node (lf 14161436819) (lf 9150418326558640242840) (lf 16443408564) (lf 14161436819)) (node (lf 51129237069837) (lf 14564335817) (lf 3522863) (lf 51129237069837)) (node (lf 15637749897) (lf 14295916693) (lf 3539313) (lf 15637749897))) (node (node (lf 17043571204103) (lf 16443154611) (lf 132506789404841) (lf 1884262)) (node (lf 47832447000599) (lf 499757) (lf 1711438234930479196) (lf 47832447000599)) (node (lf 12953313433) (lf 7315628109) (lf 3375425) (lf 12953313433)) (node (lf 12685025453) (lf 12617996333166656798742) (lf 3473789) (lf 12685025453))) (node (node (lf 113810124972175) (lf 101167352135830) (lf 7584194605) (lf 113810124972175)) (node (lf 100615985488007) (lf 12953559225) (lf 3293443) (lf 100615985488007)) (node (lf 30239724216359) (lf 113813078204559) (lf 3490127) (lf 30239724216359)) (node (lf 792729753094504590) (lf 119311441764505) (lf 136349106503696) (lf 792729753094504590)))) (node (node (node (lf 11208302727) (lf 97318524526737) (lf 121510263619740) (lf 117658348077086)) (node (lf 1204243) (lf 101717107974297) (lf 1085497268139327664) (lf 1204243)) (node (lf 1946378251) (lf 127008023044231) (lf 3178789) (lf 1946378251)) (node (lf 1035927981531652230) (lf 1522263958689046546) (lf 3309929) (lf 1035927981531652230))) (node (node (lf 11476770955) (lf 3691405331) (lf 66528037642343) (lf 136351656640566)) (node (lf 117108257235091) (lf 172627352502314) (lf 13872528070710125068344) (lf 117108257235091)) (node (lf 1288046537603203086) (lf 15638012041) (lf 3424567) (lf 1288046537603203086)) (node (lf 352267) (lf 14832803989) (lf 3539315) (lf 352267))) (node (node (lf 43433863553039) (lf 16443220149) (lf 136905372803241) (lf 136354877866086)) (node (lf 47830836371463) (lf 4094009373) (lf 1056863) (lf 47830836371463)) (node (lf 12953297041) (lf 15906513101) (lf 3547567) (lf 12953297041)) (node (lf 15906218125) (lf 119311441649815) (lf 3408255) (lf 15906218125))) (node (node (lf 113811198697611) (lf 1515577) (lf 7584194605) (lf 113811198697611)) (node (lf 7895918115861830975622) (lf 630857) (lf 3449251) (lf 7895918115861830975622)) (node (lf 56628540203047) (lf 114363102445710) (lf 3424599) (lf 56628540203047)) (node (lf 96218677297294) (lf 136903762026649) (lf 100065759117336) (lf 96218677297294)))) (node (node (node (lf 11208417415) (lf 106114751783057) (lf 1576312102153994270) (lf 136350046027806)) (node (lf 5570256915) (lf 136902151184567) (lf 203417436569650) (lf 5570256915)) (node (lf 87421711769747) (lf 5973286983) (lf 3326245) (lf 87421711769747)) (node (lf 7046832169) (lf 117661972979858) (lf 3441003) (lf 7046832169))) (node (node (lf 11476885643) (lf 12081062034) (lf 66527500754985) (lf 126456722931776)) (node (lf 954862087519248530) (lf 1548349) (lf 136905574121688) (lf 954862087519248530)) (node (lf 10671579287) (lf 1486230763086635018) (lf 3211577) (lf 10671579287)) (node (lf 11678343306) (lf 52232775721043) (lf 3424633) (lf 11678343306))) (node (node (lf 43432789794823) (lf 31339772698647) (lf 6644391979) (lf 43432789794823)) (node (lf 118207768879251) (lf 103915929829532) (lf 1056833) (lf 118207768879251)) (node (lf 105563720712336) (lf 1695823) (lf 3342661) (lf 105563720712336)) (node (lf 26941189316623) (lf 118761685827734) (lf 3539327) (lf 26941189316623))) (node (node (lf 113811198828687) (lf 35737953558553) (lf 62129722695729) (lf 113811198828687)) (node (lf 31337759301641) (lf 1745097) (lf 3383707) (lf 31337759301641)) (node (lf 10847144912192706764806) (lf 62127843434569) (lf 3293533) (lf 10847144912192706764806)) (node (lf 35737416622121) (lf 1810643) (lf 126454038577176) (lf 35737416622121))))) (node (node (node (node (lf 1204363) (lf 62126769446957) (lf 1663131) (lf 1277980)) (node (lf 10035389073414974177288) (lf 66524816023605) (lf 13577380161131920359472) (lf 10035389073414974177288)) (node (lf 12416393367) (lf 12027736546106405347334) (lf 3277083) (lf 12416393367)) (node (lf 100617059360903) (lf 114912858284177) (lf 3359079) (lf 100617059360903))) (node (node (lf 40133852274697) (lf 132504104607913) (lf 1612345848116068390) (lf 131953073193006)) (node (lf 12013723795) (lf 136902151184553) (lf 958549) (lf 12013723795)) (node (lf 10671579275) (lf 14027399367) (lf 3408175) (lf 10671579275)) (node (lf 12416589993) (lf 7852499029) (lf 3408241) (lf 12416589993))) (node (node (lf 1171471) (lf 12416622771) (lf 13282196226605859799080) (lf 136353267253326)) (node (lf 47830836387863) (lf 4094074909) (lf 1121530463204868280) (lf 47830836387863)) (node (lf 10671595665) (lf 6241755211) (lf 3506491) (lf 10671595665)) (node (lf 12684992683) (lf 52232641470487) (lf 3375485) (lf 12684992683))) (node (node (lf 113809185431691) (lf 101717107859607) (lf 1941613) (lf 113809185431691)) (node (lf 100615985488019) (lf 1441222253865304120) (lf 3187075) (lf 100615985488019)) (node (lf 1482925) (lf 114912858300615) (lf 3359055) (lf 1482925)) (node (lf 97318524510375) (lf 66526426882073) (lf 1179664) (lf 97318524510375)))) (node (node (node (lf 2617368583) (lf 62126769446929) (lf 1567303803253391388) (lf 95668115193886)) (node (lf 114910844559501) (lf 66524816023577) (lf 132506990739632) (lf 114910844559501)) (node (lf 1269787) (lf 127008023109831) (lf 3473695) (lf 1269787)) (node (lf 819750800968704134) (lf 1728595) (lf 3506535) (lf 819750800968704134))) (node (node (lf 2885804043) (lf 1466419) (lf 15571148966) (lf 1490998)) (node (lf 15944596496403) (lf 9150449853405299277976) (lf 2039929) (lf 15944596496403)) (node (lf 8117414155484147122316) (lf 15638077641) (lf 3211569) (lf 8117414155484147122316)) (node (lf 1400875) (lf 14832836821) (lf 3359091) (lf 1400875))) (node (node (lf 25839664226311) (lf 12685090997) (lf 136904835915977) (lf 1966192)) (node (lf 30238650327059) (lf 499741) (lf 1711438234930479164) (lf 30238650327059)) (node (lf 12953313425) (lf 14027432139) (lf 3440961) (lf 12953313425)) (node (lf 11879686285) (lf 12617996332616565440534) (lf 3539325) (lf 11879686285))) (node (node (lf 113811198713999) (lf 828762948696850582) (lf 893005) (lf 113811198713999)) (node (lf 118208171532423) (lf 12953559217) (lf 3326211) (lf 118208171532423)) (node (lf 56628003282983) (lf 114363102478534) (lf 3539279) (lf 56628003282983)) (node (lf 96768768688294) (lf 136903762043081) (lf 85772107743256) (lf 96768768688294)))) (node (node (node (lf 10134610055) (lf 132503030849709) (lf 6376054863) (lf 1294366)) (node (lf 1812127763) (lf 136901614297269) (lf 7852548179) (lf 1812127763)) (node (lf 2080595987) (lf 963883583378350214) (lf 3195173) (lf 2080595987)) (node (lf 3288670247) (lf 14430150867) (lf 3342697) (lf 3288670247))) (node (node (lf 10403045515) (lf 450611) (lf 62129454243913) (lf 113262583201856)) (node (lf 117110136316053) (lf 172627352502298) (lf 13872528070709319761976) (lf 117110136316053)) (node (lf 1288081172555055126) (lf 1663051) (lf 3473719) (lf 1288081172555055126)) (node (lf 96218878664843) (lf 16443416725) (lf 3252619) (lf 96218878664843))) (node (node (lf 25840603750411) (lf 9002857885867424759956) (lf 1080992019110232232) (lf 136355548954736)) (node (lf 47832447049751) (lf 106115557138589) (lf 25636634718) (lf 47832447049751)) (node (lf 12953264273) (lf 14027432077) (lf 3178821) (lf 12953264273)) (node (lf 8707709976289488486540) (lf 118211661586583) (lf 3441023) (lf 8707709976289488486540))) (node (node (lf 96217938911367) (lf 35737953558581) (lf 132507057627309) (lf 96217938911367)) (node (lf 7896026202252887867526) (lf 696393) (lf 3482023) (lf 7896026202252887867526)) (node (lf 56628003266567) (lf 113813011087502) (lf 3490135) (lf 56628003266567)) (node (lf 1450033) (lf 136903761928345) (lf 105563317338136) (lf 1450033)))) (node (node (node (lf 13355901063) (lf 132504104607919) (lf 843875) (lf 100067235512366)) (node (lf 5570453523) (lf 136901614297257) (lf 203417436438578) (lf 5570453523)) (node (lf 10671595675) (lf 7047028807) (lf 3162407) (lf 10671595675)) (node (lf 7046897705) (lf 1744981) (lf 3457387) (lf 7046897705))) (node (node (lf 13624369291) (lf 12215279762) (lf 66528037642313) (lf 131954281152576)) (node (lf 1237015) (lf 4362575925) (lf 136905574121656) (lf 1237015)) (node (lf 10671579279) (lf 13893214411) (lf 3359035) (lf 10671579279)) (node (lf 1417261) (lf 48934106587207) (lf 3449251) (lf 1417261))) (node (node (lf 43433863667727) (lf 1396146674501828646) (lf 199018853187658) (lf 43433863667727)) (node (lf 100615985504407) (lf 1581121) (lf 8658034801) (lf 100615985504407)) (node (lf 105563586494608) (lf 12322848423588720623686) (lf 3342663) (lf 105563586494608)) (node (lf 1360113478899417126) (lf 118211594469526) (lf 86871082516496) (lf 1360113478899417126))) (node (node (lf 6420178585566483398790) (lf 66524816023607) (lf 62129454063665) (lf 6420178585566483398790)) (node (lf 10330573028832560988180) (lf 1745101) (lf 3211535) (lf 10330573028832560988180)) (node (lf 100617059377319) (lf 62127843434513) (lf 3342685) (lf 100617059377319)) (node (lf 26941189333009) (lf 1810635) (lf 131951596797976) (lf 26941189333009))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19662f382050c45 0x196e102820f0c41 0x196c2f082030bc9 0x196e19683008bc3) (w 0x19761bb832706e5 0x161a32fc05103c1 0x174c28446618ba6 0x16fc29445098a9a)) (q (w 0x1942332c58b0cc7 0x1532333c64d086a 0xe0c1b946698ba6 0x13ec2a9466b80de) (w 0x16f62df85bc8aa7 0x83c175454f8a9e 0xfc61f883008cdb 0x12c2337c5d30a49))) (q (q (w 0x174426b4671886a 0x174c2dc467389fa 0x19de2e985d08ceb 0x19c421186610b71) (w 0x174c29f4679886a 0x19ee27b858c8a7f 0x19dc2dc467d8852 0x149233fc4d70cef)) (q (w 0x19d429845258cd2 0x1a060d2845a8ceb 0x196a341c01706e9 0x1a1e1ba8685869e) (w 0x1744344c5d30b49 0xe0c1c383008d17 0x1a3e27d85128d1b 0x1692348c17503bd)))) (q (q (q (w 0x176c26b46938cde 0x135c27d85dc8bb7 0x16ac28745138a26 0xb0c30546958a56) (w 0x1a1e34383768d2f 0x183c34cc1b303c1 0x1a6e07881428c1f 0x1a76195842b08b1)) (q (w 0x123a172c2c505c9 0xf7234fc49306aa 0x161a350c327065a 0xe0418045878d12) (w 0x1a9619383190d47 0x18ea353c53f0a99 0x112424746a982a6 0x1a161d486848d57))) (q (q (w 0xbe42bd85b70ab1 0x6242174559881e 0x18ac31e84490af7 0x1ab6320863f0c42) (w 0x15aa357c4fd0b8d 0x16142b6456b8b56 0x1ac627a85348adb 0x142c359c5cb0a81)) (q (w 0xbe4278855c8a17 0xc3c1b746b58a3a 0x175e2eb84d68d6f 0x14aa1f8c3ed07e1) (w 0x1cc32146b989ee 0x105c32446bb8012 0x1afe03e86228d7b 0x9d413146c18c86))))) (q (q (q (q (w 0x241a080428d87 0x49c00446c58c86 0x174c29846c7824a 0x1b2633a82628a63) (w 0x1532365c54f0969 0x1b3e13186cd8a62 0x144413184f90a71 0x15d62df85748da3)) (q (w 0x1432369c3cd0a1a 0x13ec2d646d58d62 0x16ac2ec46d7890e 0x14ae0f184d70a56) (w 0x9ca36cc4fb0a59 0x8dc13246db8312 0x1b7e2e585c88dbb 0x130227cc4f90a21))) (q (q (w 0x9fc328451187e6 0x145a370c62f0c76 0x14f60b0853d0b8a 0x5a2371c07d0285) (w 0x1f40f846e58426 0x1ba62ab82f88dcf 0x13c60b084f10a39 0x147627985b1093d)) (q (w 0x1b92375c4190c2d 0xf5c1bb46e58432 0x1bbe1cd83da8ddb 0x50a378c0730011) (w 0x87c17946f380e2 0x1bde35985328deb 0x7ca37cc237056d 0x159a37dc21f0312)))) (q (q (q (w 0x15ac28746fd8ba6 0x1364328450f86c6 0x18bc36782e28dff 0x198c29a42e38c76) (w 0xdbc01d807e8a6b 0x1b4c09d466386ea 0x1c060c481f48da7 0xdd41b9831b0082)) (q (w 0x19a42e8470380ea 0xa422e8c4d705d2 0x1bac32442918a7a 0x2f612580bc8a7b) (w 0x92e0f186950275 0xf6a334c6a50925 0x1c1e1f687058732 0x1244247832f08b1))) (q (q (w 0x1c2e126823c8e13 0x124a289c5130275 0xe32386c32d0666 0xdd41bb832d069e) (w 0x1c4627b85a88e1f 0x1c4e17e82ff0719 0x166238ac4a50969 0x6cc15c45998ba6)) (q (w 0x47c3038717859e 0x59c1564719821e 0x80417542ad82c6 0x1c7634984828e37) (w 0x16ba2d9c5bf0b65 0xd5423c45d38ba6 0x6ac38fc493091e 0x1c8e25284d08e43)))))) (q (q (q (q (q (w 0xc02392c4fb0b69 0x172c2994727872e 0x1abc2d747298b62 0x8dc167849d09a2) (w 0x1b7c2dd46af89aa 0x12841e284288e57 0x1cbe2e184e48e5b 0x1cc60b080010a2a)) (q (w 0x16c2399c4a50c39 0x1ca413047358b96 0xf0c1304737893a 0x13cc2dc8533096a) (w 0x13542d785b109fa 0x98433a84b48787 0xf0c24f83c7077a 0x7dc24843bd89aa))) (q (q (w 0xf1e0d981e48787 0x13f60a682830bf5 0x16be24e872904c9 0x1ca62d885cb0b11) (w 0x96432884fd0dc1 0x78429282e889fb 0x135410082c50a4b 0x139c27280008e73)) (q (w 0x139e193831a89cb 0x169a39dc6b30b11 0x7c1ba45a78dbe 0x1cfe25184ce8e7b) (w 0xad23a0c4a5093d 0x13cc2a08743846e 0x12da3a3c5270e8b 0xdca3a4c2630cea)))) (q (q (q (w 0x6ea273c37709ce 0x172c293474b838a 0x9822a0c5410e9b 0x9fc300474f846e) (w 0x1a9c15c475184fa 0x135416282e70d4f 0x1d5616e82f28ea7 0x58c0b28757844e)) (q (w 0x1d6e0d986288eb3 0xc023aec33f06ed 0x8dc15d475f870a 0x1d8e0ba81e48ec3) (w 0x50a27dc4fb0a91 0x13dc29b4549817e 0x1d9e23384ce8ecb 0xef23b4c4a50ca1))) (q (q (w 0x10d425b43bd894a 0x159e34485668ed7 0x185a27bc4f70aa1 0x16a22a8c6430836) (w 0x9fc30944f789ee 0x1a2635e86428b53 0x188c32c871d03c1 0x1b34130471d89aa)) (q (w 0x170c28a476d85ce 0x16c22b8c1610ae2 0x1bdc15a476f8e9a 0x167e2d5859e8def) (w 0x7340f845ab8a8a 0x6840f84771838e 0x16363b2858c8ee7 0x6cc214873b0ec1))))) (q (q (q (q (w 0x166a3b0c41f02ea 0x1dd629987658b96 0x11823bbc41f0851 0xe722d5c2b90b56) (w 0xa6417947798756 0x1d0e0d987428ef7 0x7823bec4fb0569 0x1d342cd46938d26)) (q (w 0x1cb22cdc46503c2 0x13cc27a85b10b16 0x13ce0f285270a52 0x158227ac4330845) (w 0x1e400445618b86 0x19b626a866c8b63 0x189e31382010bd5 0x189a396c1d90406))) (q (q (w 0x13543b546278bc2 0x1dae0b582628e9b 0x9b23bfc46909a5 0xa0c3204781845e) (w 0x1e1619483188f07 0x12123c3c3df07b6 0x16fc2c5478988d2 0x16fe18783768b17)) (q (w 0x12ca3c5c2cf0c09 0x841ef46c98d92 0xebc180478d803a 0xd4c35083db0f1f) (w 0x1e4e03e83728f23 0x107c29d87250941 0xc241b7472584ca 0x1e5e09281428f2b)))) (q (q (q (w 0x1162342c68507b9 0x1e6624684910352 0x9d414182710c55 0x1e7618883de8f37) (w 0x14d6131853503bd 0x12b23cfc22f04e5 0x1e8625e84c504a6 0x1022357c4a50d5d)) (q (w 0x107c31e46ed8dda 0x13040d584568f47 0x1f41bb47a5897a 0x14b636b852c8f4f) (w 0x9cc13681a30321 0x439785568daf 0x2bc013802305f2 0x8e07f81010166))) (q (q (w 0x2be11882350e61 0x582059c1b30b55 0xca418b42358d6a 0x98436682ea8aaf) (w 0x187c02885e28d6b 0x106406381368d9b 0x1ea614986e48e5f 0x1ea43d5c23b04d9)) (q (w 0x19dc25a47a98dca 0x1eb6252867789ae 0x1b5613086d50275 0x1374169c2d305cd) (w 0x138436582e68f5f 0x1ec61ac84788d97 0x124a3d9c46908bd 0x7443d847b58892))))))) (q (q (q (q (q (q (w 0x5a23d8c493091a 0x62c0c08009036e 0x123c23b83008f6f 0x44409b47b98e1a) (w 0x1ef618783de8f77 0xdca3b9c77303e9 0x10ba01fc03f006e 0x6423dfc185089a)) (q (w 0x175426b47c18342 0x17242e585d48f87 0x157417c45c989ae 0x172e2e384ce8abb) (w 0x161e24085870845 0x17722bbc5850aed 0x135c15d85d589f6 0x14ee2aa853a8577))) (q (q (w 0x1f1626b82610bba 0x1f1e1b9801b06dd 0x1e74188801706ed 0xdbc3e3831a8f93) (w 0x19c633f86708f97 0x9ac136801d0321 0x1f3e06b81368f9b 0x9b2345c68b09ad)) (q (w 0x68c26247d18152 0x10ba3e9c451085e 0x1f5e22887d5830a 0x10b42178021062d) (w 0xc4e18984308fb3 0x1a0621686810861 0xdd23edc4490979 0x69422b47dd8032)))) (q (q (q (w 0x1f8625184d08fbf 0x130217cc55b05f1 0x175426b455b87ea 0x1f8e06b82608bab) (w 0xbca2eac5d5056d 0xc3c1ec47e5857a 0x1fa6224848c8fcf 0x4e23f5c28f0d95)) (q (w 0x1302287c0530a1e 0x28c05e47ed853a 0x2f616f86268147 0x14f22d8c0730b61) (w 0x37438346278d82 0x19e626f86788e0f 0x1e6a3f7c4fd0aa1 0x106c287479b851e))) (q (q (w 0x13b627680008a1f 0x2277c4ef0001 0x13ac00044e989d2 0x13ae28a81608003) (w 0x58228ac51702c1 0x146c0b045178a32 0x10762c1841c82c3 0x135a28cc5dd09ad)) (q (w 0x161428144d78bb2 0x14062aa85008a07 0x147a282c5550a09 0x1714274451b8b86) (w 0x14562e2851489d3 0x228bc5b70a2d 0x16042be40018b46 0x13b62c084ec8a3f))))) (q (q (q (q (w 0x13ba17cc58105f1 0x69434e44ef8a96 0x155635e86268a97 0x1f3a172c4dd05c9) (w 0xc381457d8832 0xf941f182f88b03 0x58c22c849287c7 0x1e641f2c47903a2)) (q (w 0x16161ac84908b07 0x8d2190c3210469 0x1b5a2d1c43b087a 0x15322dbc0050152) (w 0x1a2c24245c38ce6 0x171619f87ca890b 0x123424981d108f1 0x35406884ee83a3))) (q (q (w 0x170c17540d18276 0x169e2d384ce81ab 0x10cc175854f096d 0x1766248848d03ee) (w 0x1ec22eec1b10469 0x9d43f246278892 0x121623484848d3b 0xdca381c1a104d5)) (q (w 0x13e409b47cb867e 0x1b7c2c447cf8bb6 0x170e2e182e68fcb 0x2224fc22f093d) (w 0xbe42ca47f18032 0x11d423982348b2b 0x1fce345848088e7 0xc1a3fac0c70a25)))) (q (q (q (w 0x1f62183c4ef0abe 0x128c260455f8892 0x1fe626882750fef 0x17423fdc26707b5) (w 0xa7426247fd858a 0x16de05685b68fff 0x110a400c4330919 0x11a4266419f833e)) (q (w 0xc0c1c783d88887 0xc34225842c9007 0x1244197848e861b 0x12c40cf84b4900b) (w 0x126c04f8394833f 0xb5c0b4409f893a 0xd341a3845e900f 0x117e2788596868f))) (q (q (w 0x432221c4a50885 0xcac21740a38146 0x200421148098862 0x202e2a682ea9003) (w 0x742406c0ab04d9 0xc02407c2fb0896 0x12fa209c4130822 0xa7417948118946)) (q (w 0x10b4010818e9027 0x91c11e4815885e 0x63440bc27304e2 0x114c180481981da) (w 0xfbc1f583009037 0x207e227842c903b 0x208621683290fb1 0xfde1fb83f50601)))))) (q (q (q (q (q (w 0x208e136824d0959 0x196a412c3b30f41 0x1e8232dc3af06a6 0x1312413c2fd08a6) (w 0xe5c3fd48298552 0x1f64262842f102a 0x112441387d30f42 0x20ae16282e68ff7)) (q (w 0x1e82416c2c505d1 0x126a417c2fd065e 0x12b2418c5d70b66 0xa7c262483384aa) (w 0x115c0b284ac906b 0x20e61bc8490906f 0x203a3e9c7d31029 0xa84260483b865a))) (q (q (w 0x20fe187842c907b 0x84610885150a5d 0x14be188868307b9 0x1a0e22a84490321) (w 0x130e25182750985 0xdca420c4a3098d 0x82c27848438072 0x35c09d4845840e)) (q (w 0x212619b8372908f 0xdca425c019031d 0xcac1b7484d808e 0x21461a8848c909f) (w 0x7423afc3810ebd 0x214e180838508a6 0xf923cac3850f29 0x21440e843e586a2)))) (q (q (q (w 0xf961f2879890ab 0xcfc211843303a1 0x1e661ba83730606 0xdb61ef836d0811) (w 0xc4a42bc7cb03a1 0xccc3404859831a 0xc2c40f4681885a 0x216e25286ca903f)) (q (w 0x9aa42ec39d0811 0x31436a485f845e 0x218627d82b88dab 0x1636130858d0845) (w 0x1312431c4490859 0xecc4194865854e 0xaf40fb82f29067 0x21a61d884ac90cf))) (q (q (w 0x95425f486b897e 0x74054800890db 0x21c618883dc90df 0x134a439c28f0c69) (w 0x100c1bb4875859e 0x1a1a201c79d0622 0x1e7418883dd0752 0x10fc220847290ef)) (q (w 0x11ce27b87888883 0x13de08b811909dd 0xa1e14382d105cd 0xb460fc81fd09d5) (w 0x21e615f828505cd 0x7f60fc81fd02c1 0xdda43dc21703e1 0x64c0fa487d80ea))))) (q (q (q (q (w 0x1d2c0fa487f8ee6 0x31c369488183e6 0x220e0c0842e8da7 0x7ba442c1a50325) (w 0x7dc3c448878302 0x222e18583009113 0x9f437083f30bf5 0x13e44268134911b)) (q (w 0x21362a882b70a8e 0x5ac0fa488f846e 0x18ba449c6231123 0x1c443c4479f8f3e) (w 0x225e139862e912b 0x78c25081750f3d 0x16b42d286d90ba6 0x102405280089133))) (q (q (w 0x2ce16780b29137 0x2276188806906e1 0x1514233867b1001 0x200620f87170166) (w 0x14f407580f30011 0x22862c58424913f 0x154429e87c91135 0x196c01b84088f93)) (q (w 0x226e1a0836f06ee 0x16323e4c65b0f91 0x12f4260843304ea 0x209641284bc8b1b) (w 0x20de3d088370f49 0x225e1178237112d 0x174c21284a102d6 0x135424085a50cc2)))) (q (q (q (w 0x12a425382349147 0x1d403d8008894f 0x90c28b85628953 0x5bc235846d067a) (w 0x1184232849b0942 0x1b642cc85d303be 0x10c2121c5ad0b4a 0x5ac3a4446b861e)) (q (w 0xa0c21684310866 0xfb41f585fb0ca2 0x18bc1f080bf09aa 0xc3c3f3889b113e) (w 0x145e2a8853d0f7a 0xc0419f87c90d6d 0x226c28b842d0666 0x14f418787bd0fce))) (q (q (w 0x1f241b745178aa2 0x14f41ec889b07be 0x2fc3a745638aa2 0x18bc40e86510506) (w 0x17ec1ef889b113e 0x15442b1833f07e2 0x1c523a4c53d07b2 0xf8426a85310b72)) (q (w 0x207432882830e92 0xf7c44d889f0c5e 0x158c19f83f10bf6 0xfc629e855107b2) (w 0x20042b1c38902b1 0x154408781210c0e 0xf961b383e48e2b 0x11e424481cb03e1)))))))) (q (q (q (q (q (q (q (w 0x58c10b87088913 0x9d4365863a8e93 0x21fc0f8826d0f52 0xdac24487490376) (w 0x181c31182cf0b06 0x102405581210e2a 0x129433c864f07ca 0xf8440e83af0ca2)) (q (w 0xbfc184830307b6 0x1c1c28b864d083e 0x15441f883110012 0xa0c39b43e58a7a) (w 0x19ec27a4489894a 0x9842518537097a 0x1ca424e45838e6e 0x130421984a30846))) (q (q (w 0x19442c18275098a 0x227c31782370912 0x17ec1f280bf07aa 0xc4418180090e0e) (w 0x107c2a8853d07e2 0x181a1f2c5170c9a 0x10442688583859e 0x122c0f846798816)) (q (w 0x6943ef81910d97 0xdc01e803f04d6 0x8dc31786790812 0xc4426a849d045e) (w 0x154418483e50682 0x162436f87350a7a 0xc0c20f84330846 0x1fdc28b864d07e2)))) (q (q (q (w 0x1c1e29e83eb098a 0x6cc38ac1f10c45 0x10443034729835e 0x1cde08781110812) (w 0x13ec23084cb0571 0x1ea62c487650b22 0x1d41b9848b0e51 0x1e943d481b30c46)) (q (w 0xd0432684330846 0x7c2394c4a30aa2 0x173431187111112 0x135423484cf0166) (w 0x224c21447a5859e 0x171c27d86610e2e 0x14439c47a98b9e 0x894311863b0366))) (q (q (w 0x123c0d38169042e 0x179c3d484cf08ce 0xb3c3d2864f0712 0x48c01f860706f2) (w 0x12ac2048037007a 0x135425e88250946 0x145c326841f0606 0xd04383873707d6)) (q (w 0x185c29e855107e2 0x41405d47c987ca 0x10241dc812304a2 0x108c2c486df0cf2) (w 0x1f2421984b90e52 0xc0c26a87070e6e 0x1c28b864d083e 0xfc418483e50682))))) (q (q (q (q (w 0xfac1ed86170aa2 0x10f42b840bb8a7a 0x108c04f81b10466 0x19842e982b9056e) (w 0x173c2e382cf09f6 0x135420886790c0e 0x27e252839f0dd6 0xcf40d980510b35)) (q (w 0x7d40fb85610c46 0x10ec0b5848f0dd2 0xd7421184290866 0x18ea082c6170aa2) (w 0x7c410f81f7105a 0x154c27d87170c46 0xd3423381050b22 0x179c3d484d1099e))) (q (q (w 0xb3c3d2864f0712 0x48c01f860706f2 0x27c2048037007a 0x1cdc05d8651094a) (w 0x107c1f2802b0682 0xc0c28b864d09aa 0xe7c30b855107e2 0x18ec14e8650813f)) (q (w 0x154c2dc866d0e9a 0x9d421485910cc2 0x2ee139826d02d6 0x14fc20585c70efd) (w 0x8bc05582b70812 0x199c211410589aa 0x15142fd867b07e6 0x8dc42682b7018a)))) (q (q (q (w 0x2408280bb0c5e 0xc44181837300ea 0xf8428b864d083e 0x19ac2f382cf07b6) (w 0xc2404f8301067e 0x185c2a8853d07e2 0x10e421b84a68177 0xde41b585870f4a)) (q (w 0x16ac0d781b10176 0xd1418184d5059e 0xc04234864d083e 0x14f41f88309013e) (w 0x2205dc5510a2e 0x104c20481230242 0x27c180833f0622 0x154429e83f10612))) (q (q (w 0x108c3f284ce820b 0x20dc3288667094a 0x2cc31180bb07aa 0xc0c26a864f08d2) (w 0x44428b864d083e 0x27c0828607059e 0x14f42a883f10612 0x223c31740b38c2e)) (q (w 0x2ee30b80bf113e 0x16cc1f987690939 0xadc06285430bf6 0x185c29e8237109a) (w 0x9cc05584088243 0x10a4219816b0f62 0x12ec22c42518846 0x9b40bf81eb0d3e)))))) (q (q (q (q (q (w 0x13ec15b822f04e6 0x48431782510b22 0x1d400480bb07b6 0xe041b988010c46) (w 0x181c08882cf0166 0xc0419f841f020a 0xc0c1888309013e 0x185c2a8853d07e2)) (q (w 0x78a04fc5170c9a 0x196426a80b38a5a 0x1d431140bb83b2 0xe0c1bc80bb020b) (w 0x2074004833f06de 0x1a04219816b0032 0x1a1c023842d0862 0xf441cb839b0aa2))) (q (q (w 0x2ee23d809f0a7a 0xe6c2a884a90d0d 0x27c29e83d1072e 0x1e240d982428243) (w 0x19c1b7865906f2 0xd7426a802b0682 0x188c1e8838f0aa2 0x2ec326841f0242)) (q (w 0x1e22121c53d013e 0xf4c1c784d51132 0x2ec326841f0c46 0x48432c853d013e) (w 0xde4200836e8177 0x2400c80690176 0xf441cd85510486 0x1a1c023853d013e)))) (q (q (q (w 0x14f41e883970aa2 0x100404f4069813e 0xdbc3ca86a28177 0xf44034864f0176) (w 0x14f404f83970aa2 0x1e240d9869280d3 0x1d431186590243 0xddc02380170012)) (q (w 0x27c1cd84d507ba 0xe0c1bc80690a7a 0x90e2a883810c9e 0x20dc33384691145) (w 0x14f404f8397071e 0x193420f864d0c9e 0xe04121830f07ae 0xc04034855106f2))) (q (q (w 0x90e29e809f072e 0x1d8c250816b0f3d 0x167436c85b303ca 0x119c0d984610b42) (w 0xcc311835b083e 0xf5c326804700ea 0xdbc35b83730012 0x154418082430a5e)) (q (w 0x27c1cb839b071e 0x1c72121c0690a7a 0x20fc33384690366 0x2403a86230f42) (w 0x11c00b832f070e 0xf741bb836f0c9e 0x154412183090f2a 0x14f404f83970736))))) (q (q (q (q (w 0x27c1fe80bb00d2 0x32413c873080d3 0x17ec11b826504be 0x5ac0c4814d0c5e) (w 0x83c104842f0c76 0x1e2419d8433041a 0x1bf438883610902 0x173c2e385cd0a76)) (q (w 0x13541bf84690efe 0x1ac2f386c1008e 0x102c18c8303012a 0x10242098607059e) (w 0xf6c1ef8329024a 0x1c4004839b01d2 0x1f40ec855500ee 0x9c4370409f80d2))) (q (q (w 0xfec31d810b0bb2 0x189c215821f0ca2 0x27c327848d0922 0x1e441d7830106b2) (w 0x4941f084d50812 0xf7c1ed83290632 0x1c4004839b01d2 0x1dc0ec855500fa)) (q (w 0x1354415409f80d2 0xbfc0e584788177 0x87c1fd849103de 0xde405d863b029a) (w 0x16e42a986fd06c2 0x194427e84b70b82 0x1354219842b0892 0xf8418186c1008e)))) (q (q (q (w 0xf6c1ef83290632 0x1c4004839b01d2 0x1f40ec855500ee 0x2ee04f833700d2) (w 0x9c2064c34f0715 0x2ec1fd862f0216 0xc6442887e90856 0xd4417f806b0192)) (q (w 0xf6c1ef83290686 0x1dc004839b01d2 0x1c403e81d90aaa 0x21a05dc09f00d2) (w 0xadc26980fd025a 0x8dc167826504be 0x52431785fb0c0e 0x18ec0b58189029a))) (q (q (w 0x6bc0fb820f03de 0x1b7c2d284630f12 0x140429d84fb0eca 0xd842b785690dfa) (w 0x2ec327837f08d2 0xca418c809f066e 0xe6c1ef83db0606 0x155400485e701d2)) (q (w 0x1b04035807700fa 0x76426a804700e2 0x3a43cb408780d2 0x243c68880813f) (w 0x1a4344809f024e 0x18ea05dc405010e 0xb3c16286070292 0x1db2096c06901fb))))))) (q (q (q (q (q (q (w 0x1e22104c4d504fa 0x7dc10f864f06fe 0x1acc15a81af03e2 0x135429b85330e22) (w 0x22542a2420d810e 0x6bc32782b506fe 0x7cc0fa81f7043e 0x1354106826502d6)) (q (w 0x18bc05f8643010e 0x179c344806901e2 0x2fc104863b029e 0x18bc11b80e10bf6) (w 0x3f4344806901e2 0x21c03480bb0286 0x3f613e86b48177 0x1c4a106c0a70011))) (q (q (w 0x5340a780f70df6 0x3dc0a5838c8487 0x10ac0c48479091e 0xc6c0f881f3036e) (w 0x1b8417140f7864e 0x122c217816b0312 0x7dc04987130fb6 0x90c31d82c501ee)) (q (w 0xc6c3bc82ff0752 0x21c03483d7073a 0x90e1938009017e 0x37c083823f04ad) (w 0x85c0af816905b6 0x24c389821b043e 0x12f42448650847f 0x19344428237083e)))) (q (q (q (w 0x3c418785fb0c5e 0x8fc0f980f701c2 0x104c20a83b3076a 0x90c20483530cb6) (w 0x49c3d38793064e 0x21c03480090682 0x220207bc0bf0176 0x10b211fc003003a)) (q (w 0x24c43f87130916 0x1bda121c3750e96 0x8dc3038265059e 0x7243b883ff025e) (w 0x90c0f881af0376 0x18bc05280a1017e 0x1c440816b01ce 0x21c05d823f01ee))) (q (q (w 0x58c0dd412f80d2 0x726440887f0326 0x4bc180832f0859 0x39c0e4833f06ea) (w 0x2ec11f80f7000e 0x95a097c069010e 0x181c0b482cf0e7e 0x52417782f10426)) (q (w 0x7c40fb882d0c76 0x193c2348463035e 0x167c36f854d03a2 0x99429b85330a62) (w 0x4bc2158367046e 0x22040b581c90302 0x2fc26a8337067e 0x18bc05080a7000e))))) (q (q (q (q (w 0x2ec11f80f701ce 0xef2050c08700d2 0x8dc412865109fa 0x196c18d88810856) (w 0x1e9c3c98409064e 0x39c324862f0142 0x1c07480a50152 0x21c034823f01ee)) (q (w 0x101c3d340a18176 0x49400488810042 0x1a40508143024e 0xdd2043c0bb010e) (w 0x11c426740a18d0a 0x9f436782e68177 0x1e1a07bc4d50586 0x704398412f8736))) (q (q (w 0x3f626a80fc8383 0x20b20e4c6c700d1 0x102211fc20f08e6 0xbfc1d782438686) (w 0x61c440425187f6 0xb6e0c4827084af 0x63a07ec23701f9 0xb8e2168431034a)) (q (w 0xba219dc23704bd 0x223431743438586 0x1e741d483dc869f 0xe242f343518622) (w 0xd6e10182010c9e 0x181c16186a70685 0x1a426a810f023e 0xe0e1a0800886c3)))) (q (q (q (w 0x7841c3c5410569 0xed618782e2873f 0x9b21dcc73b0851 0x6440b281a3047a) (w 0x53c31d43bd902e 0x188c03486590406 0x5bc39843e5810e 0x100c0e4416f82ee)) (q (w 0x1a20bbc069027a 0x120a1f8c1770286 0x130421984a30b4e 0xfac34343fd898a) (w 0xb5423a83fd07aa 0x17ec140827909e2 0x9d427e83f101c2 0x4c420e83e509aa))) (q (q (w 0xb561dd835d00d2 0x50c05f81b30a69 0x5dc034817505aa 0x181c1f280870c46) (w 0xbac16ac63b0292 0x135413185310a9a 0x1a6c317817507ca 0x2fc043862302ee)) (q (w 0x9f416a43eb80d2 0x18bc07085fb07d6 0x50c03481770d36 0xe3216ac06902ee) (w 0xdcc18483eb86a6 0x1b640ef43f186ee 0x18ec10180fc87fb 0x2fc23d83f1029e)))))) (q (q (q (q (q (w 0x3842fe86250c62 0xed400483410dda 0x27c07780870d36 0x5dc03482d50286) (w 0x16fc05087bc81fb 0xf4434340a1861e 0x3dc31d42d58752 0xfc4209814f0c16)) (q (w 0x38405f80fd0bfe 0xc240bb86ed00d2 0xee415a40f786ee 0x1d6c167841f046e) (w 0x1b7c25286788773 0x135414182630a66 0xee61dc86548507 0x109c31282cf0e85))) (q (q (w 0x14dc299867b0d66 0x12f413a843304c6 0x16321dcc3b90982 0x1824306841f046e) (w 0xecc04382830772 0xa0e18186a50826 0x17bc20f86af0771 0x2fc07b82830bfa)) (q (w 0x1a6c07783b501c2 0xc0c2058069010e 0xc041d9841307aa 0xddc184837306a6) (w 0x1cc207bc1770dda 0x7fc027809b0466 0x79438b82b503f6 0x164436c84fb03be)))) (q (q (q (w 0x107c16785e30852 0x18c430183890366 0xed407b861f0c66 0xac181869b01de) (w 0x21c07e83730826 0xc240bb86ed00d2 0x163431440f786ee 0x17cc20f82370912)) (q (w 0x18bc043864d02ea 0x2fc18083b301ee 0x1a6c07783b501c2 0xc241818069010e) (w 0xdcc1a9837707aa 0x3bc00481770dda 0x3bc1c1806901d2 0x5dc0a1806901d2))) (q (q (w 0xcac1ee40f780d2 0x1e3440b40fd8666 0x1540f14177880a 0x50c0bb81c883f7) (w 0x1d84326417780d2 0x10141ef8303062a 0x72408780870c46 0x1a40a181770c5e)) (q (w 0x1c920bbc069013e 0x75402141c982ea 0xb1410441d58396 0x724171864c8413) (w 0x21c311838f07ae 0x18bc11b80ef017e 0x726034817701e2 0x1ac42e387f904c1))))) (q (q (q (q (w 0x4b415a85430a7e 0xa0e26a84090816 0xad4241827510cd 0x14ec27d85a504c2) (w 0x11a423185a10b32 0x10cc14183370c9e 0x6cc26a87fb0fa6 0x82431d80870c46)) (q (w 0xad2141c62f046e 0x98429986b30b06 0x82431d81490fde 0xa0a104c069046e) (w 0x4f407782e307aa 0x188c0d982090392 0x18bc07085fb010e 0x5dc05f806901e2))) (q (q (w 0x132c15a40f781ee 0x14cc2cf86b308c2 0x107c13285af0a6e 0x6cc07b864d02ea) (w 0x2fc078862f046e 0x21c034862302ee 0x4f60a4860681ef 0x194425d87910929)) (q (w 0x9c4204864f07b6 0x119c234838f094a 0x12740fb816b066e 0x79423284610942) (w 0x1ae42cf85b303c2 0x11c15a85450a86 0x1a407b8141027e 0x4b404386230366)))) (q (q (q (w 0x225c00c86d682ef 0x5040438177045e 0x193420f806901ee 0x18bc3a3876282ef) (w 0x11c0d9812d02ee 0x1934043862301ee 0xf6c00d878482ef 0x6440b41c987be)) (q (w 0xe1c0f24209877a 0x6f601c81bc8507 0xb8e00c801b0861 0x19442de84a50965) (w 0x10cc22487ef0a86 0x225c217862f056a 0x1a40a084d5102e 0x1d9c0eb4315825a))) (q (q (w 0xbb43288169094a 0x9b414e82f10526 0x8bc11b862f030a 0x149c35986df056a) (w 0xcc18a816b03ca 0x6f41718083000e 0x13540a7812d0366 0x1a407b8141008e)) (q (w 0xce0bb80870c46 0x179c10084d51059 0x21c311806900c6 0x15343378698837b) (w 0x18c2f38201037a 0x18ec0438623008e 0x6f603480f70066 0x4b4328879b10b5))))))))) (q (q (q (q (q (q (q (q (w 0xf8424984490856 0x241cd83df07b6 0x2340a5808b0bf6 0x21c0de82e30106) (w 0x5dc019863b0282 0x1aea019c06901ee 0x179c102812106fe 0x1354001800700c6)) (q (w 0x188c07b804700d2 0x22e019864f010e 0x53c31d82030a49 0xb8c09681b30106) (w 0x1a407b804709aa 0x193c0bb80870c46 0xad2019c08b0066 0x16c4019408b859e))) (q (q (w 0x1dda090c06901ee 0x6cc3b185290b16 0x188c0ba80f7008e 0xf7c181864d010e) (w 0x3dc0a081210736 0x57a0bbc62f00d2 0x42c1fd829d0826 0xebc184817704e2)) (q (w 0xe6c1b683df07b6 0xcc0368141027e 0x486090806901ee 0x5de1cc83af07b5) (w 0x4820dec2011059 0x20b2090c03308d6 0x2f426a866f0a9a 0x104c16e82f30c76)))) (q (q (q (w 0x1b5c11d81630612 0x5dc33481a3032a 0x6941ef81a106da 0x241cd87bd0322) (w 0x4fc03c80730242 0x1a4019806d0282 0x188a0ebc08701ee 0x18ec05e81d703c6)) (q (w 0x19a420982dd05e6 0x58c0d181a50342 0x5dc18486d70476 0xdb41ef81950322) (w 0x5ac004839b0f7a 0x1cc03680790242 0x11c09f81410066 0xce043806901ee))) (q (q (w 0x133a07bc0870c45 0x4a40af41218932 0x141c030811b010a 0x13a400080df09fe) (w 0x118c1bc884880c3 0x1514388859f0f12 0x13541cf82b5008e 0x4b41f280330d12)) (q (w 0x8dc23480f70366 0x1840a140858c5e 0xb4007810f0136 0xad40ef82b9008e) (w 0xcc35e813103c2 0xb7c034808501ee 0xba42a6853f0cde 0xb626a812d07ca))))) (q (q (q (q (w 0x21c0dc80450d89 0x217a030c0330d7a 0x13ec0ef82b502d6 0x3b4106409b8db2) (w 0x133a0bbc27104d6 0xf9c25284b50e56 0x135413a829d0ca2 0x5342fd80330c92)) (q (w 0x12fc32841d780d2 0x133c21984a3094a 0x26c2d685cf0906 0xb4234863b03ae) (w 0x135409680850366 0xb632783e501ee 0xe140e8832b06e9 0x746224842e810b))) (q (q (w 0x5ac0ba84fd0c9a 0x1a4066826504c2 0x150c3588649005a 0x3dc0d9812d056a) (w 0xec41fc43158066 0x112440f84bf098a 0xdb601680330d12 0x10bc0fb816b03bd)) (q (w 0x12c42338433091e 0x1ae425283e7099e 0x171c2a185bd0a8a 0xa741b643878a7e) (w 0x13541c386510733 0x4b415a8649005a 0x18bc01980f70366 0x1a40a685fb062a)))) (q (q (q (w 0x10cc14e84be873f 0x128c25284230ca2 0x107c250849d078a 0xc54317839f0c9a) (w 0x15142a1867b0b66 0x3dc0d98649056a 0x5342fd812d0066 0x6843aa439f80d2)) (q (w 0x3b40c8816502c6 0x1c221dcc26d04d6 0xbc40eb829d08ce 0xb404383b90532) (w 0x8bc0348149025a 0x21e1cf82370c5e 0x4ac08180250e61 0x1b7c01187230196))) (q (q (w 0x11c42e085bb0a0a 0x9d40eb84b508de 0x8cc11c814f0bce 0x12941cf82370c5e) (w 0xe1c15c811507ce 0x19240a685fb010e 0x3dc0d984d5005a 0x5243038033025a)) (q (w 0x754247402380d2 0xe042a58061044a 0x241a0837306ee 0x9ac0a080ed01ce) (w 0xe1c38c802304da 0x1a2401684d50ca2 0x4b407b81b30c92 0x5342fd814f0292)))))) (q (q (q (q (q (w 0x8dc317822f00d2 0xe640438033073e 0xe7c11b862f010e 0x208a011c069029a) (w 0x12fc26280df07ea 0xb4034844906da 0xd84023814280c3 0x37c2f382010e72)) (q (w 0x3dc0d980690296 0x1e62043c0230c76 0x1ae433d81df06b6 0xad42798545008e) (w 0x9b4138822f02d6 0x6cc3248689005a 0x8c31d812d01ee 0xc6a065c033083e))) (q (q (w 0xd041b98377070a 0x50407680e70012 0x1a4030864d0196 0x1860198689005a) (w 0x15340a581bd0bcd 0xad418a853f0bf6 0x6cc03484d5046e 0x8c31d812d01ee)) (q (w 0x4283811a8197 0x1ce4025804f0252 0x1a409885e702be 0x1d4c065862f010e) (w 0x153429f82b50472 0x8c31d84d505ce 0x607b81b3025a 0xdcc07680e70705)))) (q (q (q (w 0x403683890286 0xb40348753021e 0xcc07b81b30d12 0x32c31780230c76) (w 0xa3c03086508003 0x21c2fd800104ea 0x8c31d80cb0c5e 0x8c416482b48003)) (q (w 0xb6195831a8047 0xc6a019c2490479 0xc141b1404b8652 0x1861bf8486809f) (w 0x181a034c05f0a25 0x1df428c40878222 0x1fc206fc2c50197 0x3de0f881ef006e))) (q (q (w 0x40e00c807d0321 0x46e2188809062d 0x205a094c0770285 0x624041412b830e) (w 0x3f422c412d8392 0xf7c19482508393 0x2b411e41d58736 0x8c61cd87bc83af)) (q (w 0x2062128c36b07bd 0x68c0c942f1800a 0xc560f881ef00ee 0x18c2077c0ef0251) (w 0x740f94129883e 0xccc3ef432b802e 0x13121b0c4bf0982 0x12b41d882fd0fbe))))) (q (q (q (q (w 0xd2c190436d86c2 0x12040e1819b048a 0x136c24184cf099a 0xc8617f838a8387) (w 0xe160f980390375 0x1fca1c3c4350905 0x11821ccc4db08d2 0x9411a439f8366)) (q (w 0x137431d4025804e 0xf1614e826a804f 0xf9620f867d09ad 0x17ea1f8c32f08b5) (w 0xffe32883f587ce 0x115a0ebc24d03ad 0x1922201c32f0d96 0x934135440787fe))) (q (q (w 0x9b4055870a8823 0x107601c81ee882b 0x9ac213c0a70479 0xdac18c443984e2) (w 0x10f616c88068633 0x7ca20ec41d03e5 0xdd2239c1a9034a 0x212016c02d0806)) (q (w 0x115438f408585f6 0xfd61fa864888eb 0x1e22243c4dd1059 0x1364391448989b6) (w 0x125626d877e891b 0x211a143c4d9050d 0xb7c1a744a78832 0x8fe271823e869f)))) (q (q (q (w 0x19c223ac16308e9 0x13643d644b589be 0x133617d85c48973 0x34226ac4190da5) (w 0x6409640d18832 0x106626f8442825b 0x1ff20dec4dd0379 0x137406f444389ba)) (q (w 0xb63b9802c81bf 0x1092278c4bb091d 0x10ac44244f3883e 0x72c0dd44ff8042) (w 0x14160f7841d0a03 0x642283c2fb08f1 0x145e21c823d000a 0xe140f745258492))) (q (q (w 0x11662838458870b 0x50a283c18906c1 0x1042734415882a 0x9ac05380328a5b) (w 0x141c138403384e2 0x14c601e80f68a5f 0x116e217880908b5 0x4ba29ac3050c91)) (q (w 0x1bc1ba453d81d6 0x15060c284388a7f 0x12fa222c45f0889 0x61c004445f8892) (w 0x3b4004454382ee 0xdfc321454b81ce 0x1d400445518bce 0x158611d826a8aab))))))) (q (q (q (q (q (q (w 0x15a625f824d04d9 0x205a2b7c18908b5 0x39c406457181da 0x150c2a586e30b07) (w 0x161e3eb822c8a87 0xfe22c4c0e70285 0x21ac3ff458d8e26 0x166e113877a8b33)) (q (w 0x12b22cec0e504d9 0x86417943ab8756 0xcbc42745a1854e 0x841ba45a788ae) (w 0x16b600f82708b57 0x1e3a2d7c3d501e9 0x16c61ed83df0652 0x16ee00c801704e1))) (q (q (w 0xcbe197832d0989 0x1c7a2e0c2050bbd 0x3ac136445988b2 0x17360c4826a8b8b) (w 0x172626c85c90919 0x173e20f84350849 0x174e25f88690989 0x20522ecc0f105b5)) (q (w 0x1dbc0ef45ef8892 0x10cc40845f3893a 0xe7c3ba825e8bfb 0x187e11b841f02ea) (w 0x111c1a483a30b29 0x128424e831f033a 0x77c212842908ca 0x1ae420f81b30c3e)))) (q (q (q (w 0x1cd429b859f0cf6 0x5d411b825f0a66 0x5ac0d781ee833b 0x35c06285f88747) (w 0x17d4063862c8b2b 0xff428c45958b2a 0x17e61c4849287fb 0x98a30fc4db09ad)) (q (w 0x80c174462581ae 0x18a602f86428c4f 0xa2316c23701bd 0x18fa044c3310112) (w 0x3522f0c72d0bc2 0x11a41cf466189ba 0x35613f80d48cd3 0x19b626d837f0909))) (q (q (w 0x133a337c67f0965 0x38c1384671894a 0x19c623486708cf3 0xcea0c5c18b0625) (w 0x440bd431382d6 0x10bc239845a8cfb 0x15862b084388cff 0x7c2342c59f08c1)) (q (w 0xd04437468980ea 0x19c1a083728d27 0x1a9608c84e48d47 0x1abe35581cb0e3d) (w 0x1e4a35ac8610a31 0x18235dc33706f2 0x433046bd841e 0x1b160b581ee8cc3))))) (q (q (q (q (w 0x1f82365c0d309c9 0x91c37a46cf8816 0xcc424946d38492 0x644424331866a) (w 0x1bae28d84ea8dd3 0x19ca362c6c50675 0x8dc2ea46ed8002 0xb2e16584ea8def)) (q (w 0xfae32e83eb06e5 0x1c7c26283b10f71 0x80c22146fb88be 0x18b60d9862c8dfb) (w 0x1094214831f088d 0x18b6000862c888f 0x124438683590601 0x1c1e11485f886b3))) (q (q (w 0x1c660f2813304c9 0x13ac352c1170d49 0xb340b9816d0e3b 0xaec15a80230e32) (w 0x146427d853b0db2 0x33e06786ca8047 0x32a365c1f703c1 0x7dc0f140cb8366)) (q (w 0x16c02b84ec8e33 0x18562ca86148e47 0x7821acc3af06b1 0x42e146958d2a) (w 0x124c23b881a8b87 0x6cc15a47258922 0x1074195820c8e53 0x1cae0c482db04d6)))) (q (q (q (w 0xdb2221c0010885 0x1cde1b0872d849a 0x1f5239cc0db0011 0x1d94232473b8356) (w 0x10e239fc41f0f86 0x93c135474382fe 0x1c8c0fe47478492 0x5ac05f82708e97)) (q (w 0x87c3e6474d8276 0x180a3a9c29d0892 0xc141f2475584fe 0x1d860f986228eb7) (w 0x7dc023816b03ba 0x1d8e13b84ea83bb 0x7360e981cd0d55 0xa23b3c0530a25))) (q (q (w 0x153438d4335866a 0x136c327471b8ce6 0x1d4443985f48ed3 0x1d443c185f68edb) (w 0x165406685f08edf 0x17c09d47758776 0x80c2e84777818e 0x14ae0ba852a8ef7)) (q (w 0x1df62f6827f0bc5 0x1dfe17482e70402 0x13123adc75b0ca9 0x69421c47838892) (w 0x138410180d48f0b 0x1dee271877a8f13 0x13123c7c3050851 0x1d5430644f589ea)))))) (q (q (q (q (q (w 0x123c0e9871e8eab 0x1e4e0e9848e8f23 0x191a3cbc1c502d1 0x5d4279475b8eb6) (w 0x17062e0861a8f37 0x183430e81110e2d 0x394051859c8f3b 0x5940b3822a8147)) (q (w 0xa0e0d982828457 0x78a24fc49f04d9 0x158c248474d8e9a 0x8943c982f28f3f) (w 0xf74215869e8f27 0xc3411283fb0602 0x1e9634083dc8f43 0x10223d4c3370811))) (q (q (w 0x15a42cc47ad8246 0x11ac12147b1853a 0x124c1b384088487 0x89412187870392) (w 0xfec1d782ff02d2 0x2b41ef83db0652 0x9cc00280070156 0xc3c3d240ab902e)) (q (w 0x1f9c34986b68487 0xc3c41f868107e2 0x16ac1de432988b6 0x15021b3c8170412) (w 0xf7e14c83af82ca 0x1a1a1fdc30f07b9 0x113438f4541861e 0x1a060b182270b57)))) (q (q (q (w 0x155e00f83d50aad 0x1ffa349c0db0f55 0x95440947a58892 0xdb421c47ab8456) (w 0x1f2601081908f73 0x194a28bc5170f99 0x129433747d38ce2 0x1d5e0b187568cdf)) (q (w 0x1ec41d883d507f1 0x112422f88631076 0x1eac25f47b18f4a 0xec04147d58b32) (w 0xe5c2d887bd0812 0x1e840b4403b85fe 0x2ac36381430076 0x50a01dc0f105e2))) (q (q (w 0x4c044408380e6 0x2260ec85e08027 0x13a2f0c2590ee9 0x138c35e404f882e) (w 0x15a614b85688d7b 0xe1a3a9c4550ea5 0x105c3bb438789be 0x1a620d8068882f)) (q (w 0x20ba20dc29d0b31 0x138406a44df865a 0x121626d848481ab 0x5a217ec2fd0641) (w 0xa643c243218396 0x133a0e4c1c902ca 0x1b7c20684b10882 0x1f0c2e482890b7a))))) (q (q (q (q (w 0x129416784b90bae 0x5342fd864907fe 0x193c0a486070ca2 0x7dc3c9871e8513) (w 0x9d4258809b0866 0x19cc25c85190b72 0x181c16784a50366 0x5341ff86510292)) (q (w 0x1d32144c2890c92 0x7642f3865900a2 0xc1a220c29b02ae 0xf3402d80570726) (w 0x105c21f813b0796 0x17ec25a84b1018e 0x19cc2dc865107fe 0x175c2ba85190d1e))) (q (q (w 0x146435c868f0882 0x15e32884a509ae 0x11c41c882330b45 0xe7c418849d08de) (w 0x135c2cf84a5083e 0xff2183c5d70b66 0x1e4c0b5871f03ee 0x6cc183864d085e)) (q (w 0x16e413a84b10866 0x129432486730cee 0x2fc1e0849e860f 0x1442eb85130b66) (w 0x101c14d81570bce 0x193c32884a5060e 0xa24324861700ae 0x190c38385e680af)))) (q (q (q (w 0x181a144c05f00a2 0x31c08885fb0d52 0x176c27c85130272 0xee43d8864e860f) (w 0x32c04d822f0cb2 0x181c16781b30a32 0xa740a4814f029a 0xc1a02bc1d900ae)) (q (w 0x26e16f85e700a2 0x17ec30380c70f75 0x13e404d815702aa 0x192402b86170bb6) (w 0x11a4345838680af 0xc1e1d484088137 0xe1a1c9c6710c9d 0xdfc027438788d2))) (q (q (w 0x5943a186228773 0xe1a1e0c29900ae 0x19cc327864d0b4a 0xe1e32882f303ee) (w 0xa6c20382750971 0xf042b783870ca2 0x12ca1c3c0570c46 0x11a420684b50386)) (q (w 0x181c33385c9094a 0x16e42e387d30c9e 0xaf421e86730b4a 0x62401941c38ca2) (w 0x15c31181c3081b 0x70e1c382ed0782 0xe1e14d86f50c45 0x40c25c875b0c95)))))))) (q (q (q (q (q (q (q (w 0x1872081c16b080e 0x12e432586010fea 0x7bc0f880470206 0xa4c38481690396) (w 0x188c37a821f04ea 0x70c1c384070b36 0xdac08d410380ae 0x72c17184910862)) (q (w 0xa4c0f781f302d2 0x188c37a8189043e 0x70c02b859b0206 0xe1e22c87088207) (w 0xbbc1e0c70903a6 0x70c08182ed0eb2 0xb643a181688387 0x188c20681c305ae))) (q (q (w 0x15e08182ed00ae 0xf02081c3310051 0x70e10f86f50eb2 0x1c7c1c381a50709) (w 0x193404d86508663 0x193a04dc1f70c9e 0x171c1c943c18cb2 0xaf432883938ce6)) (q (w 0x19ba04dc09b05e6 0x193c04d8275086a 0x1d0a04dc6510c9a 0x84c179440d82ca) (w 0x694194421385b2 0x90e41f846b0486 0xca630382cf0725 0xe4e1678111056d)))) (q (q (q (w 0x14428c86d90d31 0x185c32785e70cb2 0x188c19481550292 0xa6410c872a8653) (w 0xca404d856f082f 0xa2409d409b8ca2 0x1f3413580bf034a 0xe3c3d4426b84da)) (q (w 0x1c5c4188465021e 0x146427d841f0366 0x172420587c30eca 0x193430384a5059e) (w 0x168a144c6230292 0x12e425985fb07d2 0x8cc13582750536 0x12742328349045e))) (q (q (w 0x107c0d9839f08e2 0x16e43268617094a 0x1d942ed84f90ce6 0xa2431187c30e6a) (w 0x32a135c6510136 0xf7c01d82930f02 0x15c078809b04d6 0x53430382cf0c46)) (q (w 0x6cc35a403b829e 0x185c30382cf0222 0x5f201dc03b0c46 0x7840f2852303fe) (w 0x4e408c81b309da 0x13e436c80c10186 0x1442ed85190a26 0x54c30b85e70bf6))))) (q (q (q (q (w 0x188c01d81550292 0xee135842104b2 0x5f60b282990ead 0x1f40f8803d0a01) (w 0x1a7c350838b0dc6 0x3c40a781c90926 0x23424941ff843e 0x99c0f881590392)) (q (w 0x70c28281cb0536 0x5f438481ff0662 0x26c02b803b043e 0xe2c1cb825082fb) (w 0x72424986a10602 0x11dc28281f104ce 0xcc43a482130396 0xa6420641c3843e))) (q (q (w 0x5f40aa81c28393 0x5f604d803b00ae 0xb8c04080f10155 0xc84248808d08d6) (w 0x105c39582930536 0x6240f781f3083a 0x26c01d821f02fa 0x1c0c3e6403b80ae)) (q (w 0x2060b5888080af 0x205a04dc0eb0ddd 0x50a055c273015a 0xe04022406380c6) (w 0x5f60208842808b 0x1f420e1c3e50c79 0x16dc1de40ad815a 0x9460fb848683ff)))) (q (q (q (w 0x1a8a133c75f06dd 0x14095426b8712 0x101434d412b81e6 0x49c04142738f1a) (w 0x28e15080a28107 0xeba09ac50b0269 0x1c5c30142898e76 0xa6e2f086148533)) (q (w 0x3fc08080b10049 0x2c62248820804b 0x112421781a108e9 0x8fc2f141018bde) (w 0xca603c8142847f 0x8b2198c76f0c55 0x136c32b43af839e 0x94424843df89b2))) (q (q (w 0xfa61a9858484a3 0x1672202c4551069 0x11a432744178542 0x10f634b863e886b) (w 0x10fe2f481750bc5 0x18ca220c1630b55 0x4da22cc65302ea 0x409d41378002)) (q (w 0xf2600083c88277 0xf3209cc0010271 0x41e743cd8002 0xf2e00083ca879f) (w 0xd7a1b1c00106c5 0x41b2435f8002 0x11be000851286cb 0x1eea125c0010495)))))) (q (q (q (q (q (w 0x43e244778002 0x12d60008518893f 0x1f0a25cc0010bad 0x42ed44d98002) (w 0x135e00084d689c3 0x1f3a15dc0010575 0x406f45018002 0xe66000839881bf)) (q (w 0x20c21f2c00107c9 0x42e445138002 0x161600085d48a33 0x19b206ac00101a9) (w 0x430f45998002 0x32e00080ca8b37 0x1bf2242c0010909 0x42e8459d8002))) (q (q (w 0x8e00080228b57 0xff22e4c0010e7d 0x429543fd8002 0x174600086b48a57) (w 0x1e222eac0010ecd 0x436a45d78002 0x1786000877a8bb7 0xea2f7c0010ded)) (q (w 0x438d403b8002 0x600081c28c03 0x21ac0e1c45510c9 0x18560b28455054e) (w 0x184230fc5770799 0x16b214dc5950536 0x14943e645958042 0x16b600c81928a4b)))) (q (q (q (w 0x1d9415a84c9073d 0x6cc34c85270d66 0xa940b444c9883e 0x1ba40f842a7854e) (w 0x5ac223464b83de 0x194e029813a888f 0x1f6c3c182530755 0x94e12982aa8cdb)) (q (w 0x9d40fb872b0c45 0xaae174862705ce 0x13020e2c1c50b0d 0x1c022c3c2970822) (w 0x7160c4841d038a 0x4441a185090271 0x142611d85c48687 0x21c2313c0eb0e09))) (q (q (w 0x23c116466f81e6 0x19c61ea84c4811f 0x4e207ec0fd08ad 0x69c20646738222) (w 0x14434a813a8cef 0xa5c208845e8d17 0x440cc81c08823 0x78c0f080970062)) (q (w 0x1a3c36c813b0272 0x16dc3c341c1848a 0x70417441e1800a 0x12d20e0c55305d6) (w 0x1ffc01d42458d1e 0x1a56038887a8b6f 0x14c234bc6df09b1 0x15fc2074531800e))))) (q (q (q (q (w 0x1a860d982ba8d3f 0x7b232fc2050cbd 0x11402146a38a0e 0x624218404586e6) (w 0xc03a852c8d6b 0x10a0dcc1b90376 0xd0401f817d00ea 0x5d411b85f28a5b)) (q (w 0xcc63b683308be7 0x181a36ac6ed1015 0xb4e013863b05a6 0x12e22b8c0050ae1) (w 0x10b224ec49d0b66 0xf3a193c7d9064e 0x147426c46e98aee 0x1bbe2b584d68a3b))) (q (q (w 0x21b237bc3890921 0x94c262424f849e 0x167c26b4253897a 0x136c37685ca8dfb) (w 0x16b40f745cb88d2 0xcfc44545ad83e2 0x1c0e346837306ea 0x134a151c2a30de9)) (q (w 0x6c439844d38d2e 0x4e415c802f001a 0x1acc27084f90a02 0xdec2ae402f89b2) (w 0x91409c42b986fa 0xdee30f84e0848b 0x83c221437d860a 0x134e16284d28c3f)))) (q (q (q (w 0x1c0234bc22b05e5 0xf8427a470585c6 0x107c25c837d0b16 0x9c26c44f5860a) (w 0x1bf637e84648e0f 0x78c384c6d90969 0xb4c16186a68e2f 0xaee11b82ba8d4f)) (q (w 0x4d238dc50b0725 0x100a09ac3930222 0xfe03e803f007a 0xfc34d81b90059) (w 0x1f414b85430006 0xe3201fc16702ca 0xccc22b41b9865a 0x1ee425f8165065b))) (q (q (w 0xb0438e81388807 0x1a3c069827704f6 0x12d423786d50b56 0x13aa22bc2df004e) (w 0x4cc06782b7057e 0x127c35287628267 0x13ec05781330a02 0x4ce16f8027096a)) (q (w 0x9ec398c05900ba 0xba417584570582 0xb7c01386ed0a9a 0x97c15882e685d7) (w 0xb7c01381970336 0x115e07187388563 0x12e21acc65b06b1 0x85c0b447399142))))))) (q (q (q (q (q (q (w 0x127620f849c8e77 0x190a39fc41f0c99 0x19223a1c61700d2 0x9c27044f589ea) (w 0x1d362f0861a8e93 0x185a3abc5510c9d 0xf5418d47598a02 0x1d8e063813a8eb7)) (q (w 0x1d9e2f380550505 0x2fc136822f0b09 0xdfe1bf83628edf 0x1e0c1d8870d07f1) (w 0x1c8c237477588be 0x9040cd862302c2 0x18ba120c0c705c2 0x9d40fb82410e56))) (q (q (w 0x1dd4319424184fa 0x7e4311872b0c6a 0xa3c13e8241040e 0x9d40fb80fb0776) (w 0xa240e2845a81f7 0xec434341c58312 0xfc2db84bf0096 0xa742a1800300fa)) (q (w 0x16bc38742418076 0x1cb413642e18212 0xa7429782db04e2 0x5fc1c2452f8076) (w 0x9543dc417f82d2 0xbcc01985070a87 0x16be01d829d0e56 0x1a1a120c0f10481)))) (q (q (q (w 0xb601685b70096 0xb842db83830b4d 0x12ac120802d0b8a 0x141c0f381eb0f72) (w 0xa7400e82690312 0xb610c821d0076 0xc3c004858d02f9 0x4240fa870f003e)) (q (w 0x7ac00b855483d7 0x93425f84030666 0xf1421c80a70b0e 0x87401d829d005a) (w 0xb629786430b5e 0x1fb425f842b0e1d 0xfe20f5c03b053a 0xec438785410616))) (q (q (w 0x1d741c642198212 0x16dc227842b06ea 0x5a411181eb0432 0xec14e80570342) (w 0x53c32c424184d2 0x193c21a848085c3 0xdd41bc86ed0b4a 0xc3e2db84330856)) (q (w 0x185c30381110a01 0x5a417982d90667 0xec14e8241017e 0x8640f54185830a) (w 0x6161878185029e 0x6143e681a50ba5 0x616134803b053a 0x69601d87ab03d5))))) (q (q (q (q (w 0x7ae0a781550665 0x6140b28191034a 0xff20c2c01d017e 0x92c30b41a58366) (w 0x2fc0a0864f0cb2 0x866311804702d6 0x1b40aa80bf0665 0x7aa0c2c1850432)) (q (w 0x1c6c23b41eb817e 0x8ae11584388433 0x7ac01d829d1026 0xec14e8033030a) (w 0x1acc0454185830a 0x181c0d981df0a4e 0x19640b581a48117 0xec14e818504e2))) (q (q (w 0x6960a786230c9e 0x7ae0d0822302d1 0x4e402380a10a2d 0x151c06384f90c92) (w 0x9b411783930432 0x88e30b86070222 0xbcc111816305b9 0x5540d2827103d6)) (q (w 0xa740c281570bf6 0x7dc04541eb8076 0x5540f582491026 0x9b4117827102d6) (w 0x188c01d829d030a 0x196402887168117 0x69430b808b0bce 0x614138816b0c9e)))) (q (q (q (w 0x190c311803b053a 0xdd2016c769005a 0x22e2b881410eb6 0x179c30b81b30d15) (w 0x7dc114848b0116 0x117c05f87471026 0x1c2c25f84530fda 0xa741e28271014e)) (q (w 0x1bfc14e8439005a 0x185c028846e830b 0x8a4245808b0bce 0x114c21387471026) (w 0x1c2c22f87ed097e 0xf1413880a7017e 0xb40c2803b053a 0x117c24583668117))) (q (q (w 0x9a411d824d0ad2 0xf5433140a7853a 0x2141fc418581ea 0x4240c2814101e2) (w 0x1fc42b41858ebe 0x1d7c0c2800701ce 0x743d2845f0956 0x29c13680570ea6)) (q (w 0x1f32053c29d0452 0x204c124825508be 0x5a2053c29d014e 0x7342924185839a) (w 0x69614e881302d2 0x29c0d2822502d1 0xee37f803a814f 0xb4311808b014e)))))) (q (q (q (w 0x6443e487dc8117 0x22c30a803a814f 0x1402045c643005a 0xa7401d41a58ede) (w 0x158c29f815883d7 0xfc3f681090eb6 0xb5c0c3826d08a6 0x1d1c369824f04aa)) (q (w 0x87c0f5872b0dea 0x294086403f8076 0x20cc20483b701ee 0xfdc3f683ab095a) (w 0x1e7c081838106d2 0x1b9c037807b0922 0x84c0e3877103a6 0x1bd401d803f02d2))) (q (q (w 0x5fa01fc21f03d6 0x87c01f816502c6 0xb6016808b0c86 0xa4c16b81550d2d) (w 0x9c24e863c807f 0x1ec188875c8117 0x40e14a8692814b 0x20aa084c0050a79)) (q (w 0x6dc34a417f89ba 0x28e1f980a283d7 0xba2111c4e30555 0x211dc2df004e) (w 0x13742694001804e 0x78607581e08483 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1035933472109625382),(9,114910240563337),(17,4722614208340095746079),(18,46524764912514075155380629188968103953),(19,1572993),(22,12953509966),(23,38687840071166151673200658),(25,103916198355110),(29,16644579511),(31,8855306450726129352861),(34,40047192331988312521137636160897663115),(37,1035947225669755014),(39,12322888959833724805134),(43,8486331036855090684078),(48,111225898279992691517685777),(49,716157013214765195),(52,576504186167091222),(64,96216798019623),(65,113810125013131),(66,132505044328590),(67,10469236763),(68,1080969473349263407),(69,1035933475196633138),(71,72543260780689007853240461),(77,118761685704851),(79,118208171499662),(80,1040449725315334286),(81,75263565325826098019377288),(82,968387733096882311),(83,8486439136440018600103),(85,116010759012502),(86,116010826260627),(87,2029371555880986820614),(88,9187564043225710379214),(89,316946806048744545341571121166),(93,1711438234930085933),(94,1080959577744744497),(100,941365585442832528),(101,70372771119151),(103,1751930493697449994),(104,15090724729618677481482),(106,66524816007216),(111,4362485802),(119,968370137823658119),(123,792729753094414482),(125,4685452039657519251372295583899666),(126,8855486620552029077654),(128,1121528813870039214),(129,100617461899411),(130,113809051181102),(132,1035946125621125267),(141,1040449175492542598),(144,14020102016151834820659),(148,126456051818550),(149,118209782341767),(150,4361238061868040971532107659731082),(151,8486470661086043594886),(153,160948829460612776403010666502),(154,225197025745092622),(155,157232243359766),(156,157232243359758),(157,157232243326990),(158,12953313308),(176,222104838832168),(183,31131758528153741401669642),(187,828762947891486858),(190,114363102224523),(191,21475369016),(194,9187564043223831052456),(197,127007485976711),(206,4427723037477165260847),(207,7627077366491404415415201427030088),(210,6789226048229694758938),(220,1080983221607956624),(222,175926222905361),(224,130870942632526845019676686),(225,1121528812863496361),(226,594281041407439256039627800715),(228,106115154436265),(230,1121528813870096557),(232,136905372786854),(234,5030574912670027676660826580869258),(235,16443400371),(238,3288653839),(240,8486470661088258408595),(245,1085463729074856075),(253,11142189231282564939793),(254,1819489987075645487),(255,8486452634044761030790),(260,8486326528305781686415),(262,98416425255046),(264,33851841631294956146851856),(265,869295894897729693),(268,27489871306774),(273,11806956639300933394492),(277,72542338402952925863526544),(280,1040449725315334291),(282,3099395317540793450536),(285,175926223011888),(287,6715263423304394350646),(288,7248511041),(289,1117024664487125199),(290,70370824765454),(295,136904768463029),(296,1441284387749101633),(297,75264192533143952200892568),(299,824254948606820487),(307,1085484072322023622),(309,132505043869835),(313,7932924202246808387719),(321,270243468587352078),(323,175929981149237),(324,15503646889),(328,36269877760486248263516184),(332,11585375019187311075354),(333,963870386419859479),(337,8892199941622327533721),(339,136902151184556),(342,1116994424628682904),(344,96725502843260249536028713),(348,1837530776011939919),(349,70372435509274),(357,1747430194014388253),(360,1747432393037717551),(361,175934746624056),(362,977399330801049742),(365,1040432681274695830),(368,869290396265357361),(369,15503319175),(370,175926222979120),(373,355820108381552671),(376,127005875232903),(380,222656742391880),(382,117112015798416),(387,990911229328965786),(390,132506655056073),(393,170435509944375),(394,69520060742900351029821599),(396,8486443636193032790150),(400,130304208887976),(403,1044962121505972430),(404,932332544376094855),(405,96768768532615),(406,1080992019110371496),(407,136903225057464),(408,1116998272919207993),(410,1049431081818857606),(413,170428060852262),(417,4722659243235783974926),(419,199018182058061),(423,977399328853729337),(424,968391031765778567),(428,132505983983792),(429,941366125936386095),(431,1504246261309063238),(432,9187577558973266985127),(433,1504246261309030414),(434,1504245711217672206),(438,9187559539074112323751),(445,576509136654090262),(446,4722830402015615115286),(447,12322933991431280402446),(449,113813077770374),(450,96768768704678),(451,9150670554525783654568),(457,172626681258013),(460,7584153680),(463,199018853187631),(465,96768767647783),(469,16443400372),(471,8855301943827094438029),(474,8523364149785366216838),(476,100949475365900790123339790),(478,8486326528305781686406),(480,131953073455153),(481,132506990542897),(482,1121502422369714342),(483,166029410222094),(484,1540279456911474758),(485,1540279456911474710),(486,1540279456911376406),(487,1540278906820018198),(495,16644964481),(497,1824024375511933004),(498,70375656964134),(500,132505983885488),(501,8855432564711244300430),(504,1117024664621293736),(506,117657945710681),(507,136903761952921),(509,1040450275608486038),(510,576487143736950822),(511,136349643120727),(514,1121528812863414441),(515,136353804386393),(518,101167352111273),(520,9187564043223428407462),(521,14832697501),(522,9039733359065101942926),(523,1121514516997619865),(524,208915330375772),(525,1121523863517585588),(526,96768768655499),(538,1966189),(540,101167352152230),(542,1080969474155085885),(543,8486322008206566809616),(544,132506654736553),(545,532528),(546,36271648864101102147436584),(547,891425033308082321392344514600),(555,100615582834826),(556,8855473083357954695207),(557,1117024664486740134),(559,1121530463808970936),(565,127008023109798),(567,70370824732686),(569,128104850071694),(570,136905372336297),(571,157232243384342),(578,7583957040),(579,21475369008),(580,202317723467824),(582,208915330203708),(586,208914793332796),(591,576491542320398358),(595,1288077325875011598),(596,113811198722191),(602,3539072),(604,3440768),(609,1121523865060548665),(612,4759723869269695782926),(614,1035945575999725773),(618,3247018808625449869326),(619,3473536),(620,3408000),(623,16711819465),(624,3506304),(626,213856219643910),(627,8486466158039661658246),(628,216055242899462),(629,213308745809960),(630,222652312666118),(631,224851335921670),(632,9187564045974489211056),(633,196819561537574),(634,75263528306206920906760214),(635,224852208476166),(636,3514655),(637,3547451),(638,136350112620599),(639,128106460790951),(640,70370824765462),(641,3514649),(642,130303940485286),(644,968375087236817043),(645,2580767),(647,2951834874649078087697),(648,1121530462063755417),(649,70376529608786),(650,216057524879400),(651,8486331036855224877224),(652,8120926268),(653,3186983),(654,70376529477682),(655,3318109),(661,4722830383871055749134),(662,936862533691736203),(664,96768768565387),(666,117654657032263),(669,3547447),(673,75264672256597150896947383),(676,87421510336535),(677,100615985488010),(679,3088705),(680,113259362263121),(681,3547457),(683,119310837670039),(684,418880949934686236),(685,1121530461929537689),(686,224306009833544),(687,9187564043225508987080),(688,101167352037523),(691,3023183),(692,1121523862846480534),(693,3481935),(694,3514703),(695,9150666051476381884584),(696,100616455315591),(698,3449175),(699,3514711),(701,127558852468911),(702,1288077325875011610),(704,64685206127272410331078795),(705,828762947421692051),(706,70372771119130),(707,1121515066753458342),(708,824246153319178382),(709,3449191),(714,109413756493959),(716,62127708962833),(717,3473521),(718,7583834159),(719,3481963),(720,1121502422705234089),(721,36573880323514957748928556),(724,7084261359569871495198),(725,70373106745392),(726,8486322025807343861928),(728,995413729243398294),(729,3449203),(733,101167351849095),(734,3449209),(735,1040449725315760270),(736,8855148803289835233310),(737,70373106745400),(738,968375087236792467),(740,70375656996906),(741,7785553980),(742,1040432681274720431),(743,1612355194636263462),(744,70372771053594),(745,136904768422068),(746,576504185093275665),(747,544997681681326127),(748,8523364137141049614495),(749,2066283061724846432270),(750,3099395317540793442344),(752,62126769537071),(759,70372771160090),(761,35062649239486433507794986),(764,1085495067438088337),(766,136901546647657),(768,576496490189807633),(775,11142617133720371707918),(778,136905372475561),(783,7583834129),(786,11437373169657520111647),(787,972895731307700371),(788,113252852031503),(790,4362526767),(805,8597218666330316988586),(809,1288072926217814033),(812,95667176218673),(813,14832836817),(814,113813011112078),(815,11142342353119804121105),(816,4362534960),(818,2941231),(819,136354877808745),(820,199019188731951),(821,932357836364963985),(822,1121528813870317779),(823,972895730905047175),(824,9187523502031762817175),(825,157232243384334),(826,3088695),(827,100617193644201),(828,828762947891437703),(829,3481959),(830,10847144907794660253719),(831,9150666051475844939918),(832,132506654875817),(833,9187564044322335940742),(834,233653469462570),(836,932341891634380939),(838,116562259992721),(839,3547423),(840,11142297321521979711530),(844,166029477404686),(845,968374535870169230),(846,106114683740217),(847,1837519780895621148),(848,70372100005914),(849,5050924178590775604089392517693582),(850,213857092198406),(851,58034195018417962689470490),(852,10537345088),(853,1121528814205984944),(854,58032867064539128332206126),(855,9187564043776405405867),(856,3449143),(857,3416379),(858,127006882062511),(859,1040449725382910154),(860,3481903),(861,932341340804096075),(862,13577312602188029632529),(863,113810124955694),(864,87420771614766),(865,1396217593001721878),(866,11437774055453015605303),(867,10671579270),(868,316949224343213723158590046230),(869,1360184397399408654),(870,6715398548333900587023),(871,1711502563407298620),(872,1292563883072208918),(873,1085473625216540847),(874,70373106712624),(875,8486326530506415587462),(876,3547439),(877,1040432131183337622),(878,170427993604118),(879,3416445),(880,136352328237113),(881,932341340804694166),(882,106114953126063),(883,932341891634380959),(884,1932092074401251350),(885,162181455118376),(886,3383424),(887,2744448),(888,932332543839166598),(889,788217356300238987),(890,1085473625686343855),(891,1085497266461343889),(892,172627352543258),(893,9187564043776405471408),(894,70375321452586),(895,2031745),(896,1040432130981970062),(897,1040448076047851662),(898,1040432130981970055),(899,3408064),(900,2482304),(902,132505715417264),(903,8855414550312466382990),(904,3481969),(905,131955691233424),(906,96768432914478),(908,1360184397399375886),(910,1918659564041710821382),(911,132506721845420),(912,1085469226834428073),(913,1823983689688825871),(914,9187564032779745624237),(915,118211661627592),(916,172627352502319),(917,1040432681274704047),(919,1288077324264357913),(920,23878683261840679887953935),(921,136350046003230),(922,3416435),(923,9187559539074112315559),(924,576517933821083686),(925,1085466478122492072),(926,936862532081139847),(927,1884259),(928,203417771982898),(929,927828393247236118),(930,229252201373738),(931,103916131229862),(932,3506368),(933,19646963250823612227272719),(934,8855148759859864133662),(935,170428060852246),(936,1116976274834137143),(937,75264524651099022461124785),(938,9150404801458388541468),(939,131955220938833),(940,86870008741910),(942,113813212414094),(943,132505379938511),(944,96768164479022),(945,1288077324264349710),(946,3416427),(947,5313018110587617796134),(948,1966209),(949,1396207697464320022),(950,1116992773347090489),(952,103915594293390),(953,96218677321870),(956,134704537428114),(958,9150404794861318774800),(959,792356585258722914493996171311),(961,1121528813870317752),(963,8486470663288824971398),(965,105563585773629),(967,13208332681419566997542),(968,132506721951920),(970,1085485721589465289),(971,98967926169768),(972,108207753123015370616922210),(973,1612345848115945519),(974,11585672257869074858031),(977,126456722907200),(978,9187564043225643098295),(979,932356186829086879),(982,990907380299702411),(983,175926222979101),(985,199019188731978),(986,1121528813870252208),(987,8523206506205483950226),(988,9187559539074112348340),(991,132506654793897),(992,1035925232752582790),(995,114363102478471),(997,114363102503054),(998,8486331036855090659496),(1002,616566683673454800746912792720),(1004,1044962121505947848),(1005,1121530463808970968),(1009,11437373169657520209951),(1011,1040450275608510671),(1013,4464634531777360658457),(1014,1121530462130938039),(1025,118761684885575),(1026,132506990485680),(1028,15503794342),(1031,132506654998729),(1033,1121502422705299632),(1035,100616455241874),(1038,136903762043084),(1039,136904701501641),(1042,136904768725208),(1043,136905372664009),(1044,1121523865061171353),(1051,9187559539076260069576),(1052,132506990280785),(1054,1121530462130856089),(1055,127558852731087),(1056,1121523865061097589),(1058,1842034374364004401),(1061,819750800968704143),(1065,1121528812595175628),(1066,132506722107595),(1068,127007486042247),(1070,8117531279314249793682),(1073,136905372786886),(1082,1711438234393477149),(1083,968387729405624455),(1084,1441222253865246745),(1085,1085463729074946190),(1086,932356186829086859),(1087,8486322025257252274310),(1088,96218408665226),(1089,127558852403369),(1090,1049465169229701254),(1091,1040428282691272873),(1096,96218677100583),(1102,7933036814230610911367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394387,get4 s2394387 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394387 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1842124c4490e3d 0xb3405d424b8b52 0xa4e05684088177 0x1f5214ac2dd1025) (w 0x16ec44042ab8866 0x179c32c81fa859b 0xa7439b87cc83f7 0x5941b642d98076)) (q (w 0xb6601d829d05b2 0x5dc05f80690c2d 0xa7401682d904e2 0x1a63b486230076) (w 0x4d4303803f0871 0x8bc05f861700be 0xb41e2827102ee 0xfe311803b053a))) (q (q (w 0x181c0a783930c2d 0x1ae435981fb02aa 0xb4117859b09b2 0x5ac3b486230c9e) (w 0x2fc0738742826b 0x634004813504da 0xd743118069007e 0x1da401d829d005a)) (q (w 0xb6c166820c807f 0xec14e81890b9a 0x161c19684be80d3 0xa743dc81c9049a) (w 0xec1e2803f00d2 0x171427a864c826b 0x1cdc13680bf0012 0x1a414e802d0ed2)))) (q (q (q (w 0xfc09a81870076 0x1e1c0eb8360807f 0xd74078826d04e2 0xc01d829d005a) (w 0x1b3c2044069807e 0xf3c1f0838f0fda 0xcdc0a180bf06fa 0x15d4027835f008e)) (q (w 0x1bb425c856b0b8e 0x1924167830509ae 0x193c32685510c0e 0xb41ae87690076) (w 0x524034803f024e 0x1a637783b8809f 0x11bc05f80fd0ad1 0xec14e87b902ca))) (q (q (w 0x14c03486490ed2 0x193c2f3864d0c2e 0x13e027802d0ed2 0x874409854306c1) (w 0x14e027803b053a 0x1d1c0f681b705b9 0x194409815500a6 0x13c01f803b043a)) (q (w 0x185c10c860680a7 0x53c11780bf02aa 0xec14e83c504e2 0x58c0aa829480d3) (w 0x1a40c887c102ca 0xc01d804f00a6 0xa74115403f807e 0x204a027c0690076))))) (q (q (q (q (w 0xec14e804f0066 0x161c2ab8430809f 0x9c4027872b0dca 0xec14e802d06ba) (w 0xaac059404f807e 0x19642f3855100aa 0x5ac01d829d06ba 0x624311864f005a)) (q (w 0x14e3b4803f009e 0x1b7c39481210cd1 0x2ce16786b30eca 0x794170805f0c2d) (w 0x6cc059852703be 0x14c0aa8607086a 0x188c327802d02d6 0x1da401f804f0312))) (q (q (w 0x13e0e68248807f 0x74341824f0835 0xa74409803f04da 0x17c14140538076) (w 0x8bc3b3814f0c2e 0xaf40ec802d00a6 0x14e0b5803b1026 0x1d4c3d285570859)) (q (w 0xb41ae826d00ae 0x15e01f803b053a 0x10cc326873f0849 0x9a4126856908be) (w 0x78c294858b00ae 0x76414e85e700aa 0x8a40fb816b005a 0xfc112822702d2)))) (q (q (q (w 0x1c22029c03b00a6 0x7dc32686990992 0xcc21c82f30822 0x1541e2822f053a) (w 0xec01f80690bce 0xf32019c02d00a6 0x185c0788649060a 0x163c347857708ee)) (q (w 0xf8439f84250b22 0x181c21987ed017e 0x93c12a826d02d6 0x1bd4369874705ae) (w 0x87c395864d005a 0xa740198623007e 0xa4c00440538076 0x3242dd81eb027e))) (q (q (w 0x234402838b07d2 0x5a43b881d30922 0xa7437a847500a6 0x87c016835d0076) (w 0x15e01f80330c46 0x44428780a30a69 0x179c02b861702b2 0xde4046801305fa)) (q (w 0x1dc40e986070922 0x11d402981690426 0x1bd4016835d0c9a 0xcc311821f0e56) (w 0x4e01d829d007e 0x1ce2016c2010bcd 0x1022019c64d0e7e 0x55c014403b8816)))))) (q (q (q (q (q (w 0x684220403f821a 0x6a44434053831e 0x92c30e40579106 0x18fc13f865680d3) (w 0x9fc0bf408d8c66 0x186c10785de8147 0x185a064c6130167 0x86c39d40fd8c52)) (q (w 0x4d61fb88288243 0x16aa09fc04706c9 0x2cc2d54157817a 0x5660d985d08167) (w 0x2ce01380b30c25 0x5de35583550f69 0xcd20c7c1b30d21 0x107c3d94191835a))) (q (q (w 0x4c31d41a18c7a 0x80402881c08353 0x193c39f87b2835b 0x17ac028861a8393) (w 0x2f605e86d483a7 0x77e03d800304ad 0x19e20f1c1ad0969 0xedc18041e58542)) (q (w 0xfdc086832f0982 0xa8407180a70eba 0x60c0c6801903be 0x560f280150042) (w 0x1cba00cc59d0c9d 0xb4430d80218d4a 0x17fc21e8879028e 0x1b5427c85530406)))) (q (q (q (w 0x1d2425a80bd0b86 0x188c0058013004e 0xd82071c275017b 0x1e40768571082a) (w 0xb0427580210c2e 0x193c43c828b0bc2 0x2c00980270bf6 0x5432481a9017a)) (q (w 0x77c311874909f2 0x4c01384b50aa6 0x5432481a901c6 0x9d40bf400b83be) (w 0x9c25a85530352 0x5c39e40158026 0x154c23c82508043 0x9c11e84b502ce))) (q (q (w 0x133400281a90026 0x29c010826f10b2 0x21643e3885508aa 0x2072002c01503be) (w 0x1433787c7067e 0x188c1ad8442800b 0x1600281a903be 0xd44346833f1139)) (q (w 0x56337881d01e6 0x19bc18880050e1d 0x9c25a4021802a 0x1e430b81ad0026) (w 0x9c00a85e70042 0x2c0ef86230026 0x160d48859000a 0x1072005c3f50fd5))))) (q (q (q (q (w 0x6ec38f8003110a 0x87c23a85ad038e 0x6ac22d40158dea 0x7443b4021885e) (w 0x7623583b51096 0x1e60c482f10235 0x192a030c56700c1 0x37a053c1c7039a)) (q (w 0x167c23484610932 0x2f616285cb0b36 0x154c071c27702fd 0xe4c20740f3896a) (w 0x13ec422857f046e 0x3cc120834b096a 0x2f419185dc81e7 0x1214241827b0696))) (q (q (w 0x154c2cd871105ca 0xb142e583a7096a 0x19220c1c4690482 0xd7c1e486470486) (w 0x15dc2b6845d092e 0xd8c00683cc831b 0x27419e839509da 0x19540c684a10f66)) (q (w 0x157418f8325086e 0x167c27085770ada 0xf7c26c87350b36 0xb142e583a708f6) (w 0x15940da84690482 0x107c222400d8ae6 0x11fc00682f5068e 0x2114120859b0b3e)))) (q (q (q (w 0x82c103816108d2 0x18743738646801b 0x341cc80f30572 0x188c0d782370df2) (w 0x7dc10180bd108a 0xf7c25a84fb0306 0xb142e583a708f6 0x154c07184690482)) (q (w 0x3623d83df096a 0x4ec09b804d0d49 0x941d280fe813b 0x2f643c871c804b) (w 0x19ca071c1e70e3d 0x1b6a079c3930a16 0x112435740ff848e 0x170c159849e826f))) (q (q (w 0x63616f80270a02 0x8435a836b0921 0xd8a0d5c72b0312 0x18dc26b856b1072) (w 0x62401380210356 0x1cac02386b50606 0x46a0d5c0130c42 0x4c31081890136)) (q (w 0x184c3b18638835b 0x1a3c0d6807d08d6 0xa8425d85f7096a 0x15ec0c480270356) (w 0x188439582e3008e 0xb8c28280090026 0x18840c481e90072 0x155c2c341ab8026))))))) (q (q (q (q (q (q (w 0x161a0d6c6b50312 0x11ac31c837b07c2 0x1ad41818027035a 0x2fc00986210312) (w 0x1a3c3298612835b 0x18dc08d84b50d36 0x88424585e50a5a 0x205c05f81ad08b6)) (q (w 0xc003803d006a 0x6ac0f988810f2e 0x15ec0c480270512 0x184a01ac0130c42) (w 0x1d403886370baa 0x179405f8701004e 0x7bc02b845b0442 0x4c3108189006a))) (q (q (w 0x184c1f384d48237 0x36c07386390bee 0x190408d800901d6 0x11c38286b50606) (w 0x4c31080350e02 0x39c23786128237 0x2fc0238013004e 0x186030837e8357)) (q (w 0x1d403286370bca 0x12bc35681ab0012 0x108401382590236 0x1ad4181857b0866) (w 0x7dc38080470e0a 0x18840c4803503de 0x31c23740658026 0x1f423586130c72)))) (q (q (q (w 0xa842fb80610c6e 0x85431f80210bca 0x1b6c12381690242 0x11c0fb806505b6) (w 0xd438081ef00ae 0x15ec35a84330606 0x4c3108189004e 0x11b40d884608043)) (q (w 0x136c1678584806b 0xe8c15a4057846e 0x8dc29d84fb0676 0xf8412983fe80c3) (w 0x8e0d9802280cb 0x402063c0cd0c91 0x19943cd411b8026 0x4c31741218d22))) (q (q (w 0x75c1ed41ab804e 0x9c3408184835b 0x10cc3c841858dfe 0xad42a2867b0f36) (w 0x6cc01382ef046e 0x6120dac1ab057a 0x6d43268449049e 0x128c2f941858dfe)) (q (w 0x46c326841f097e 0xa9417981f703b2 0x6ac01381850dfe 0x10cc09041b58366) (w 0x7dc08d864d036a 0x6cc0ec82a505e6 0x61401381ab0dfe 0xbcc13a819c8237))))) (q (q (q (q (w 0x4040b4864d044a 0x11ec0ec80130c2a 0x9c37f84af0356 0x46e3b4811b030a) (w 0x9a090c14d0c2d 0x1b4409d4185854e 0x4860908026833b 0x188c0dac21f0ed1)) (q (w 0xe2a0e6c0270236 0x1bfc0bb87b509be 0xe2c38684c683af 0x59417e8355095a) (w 0x16b418a8493091e 0x53c37381d70c96 0x4c0e687690c2e 0x1bfc013811b0c46))) (q (q (w 0x4c23a85ac839b 0x46c311821f0dfe 0x13c17941d7804e 0x1434358826304ea) (w 0x4d42fd80c50276 0x1bfc0eb844902ee 0x11c0f7816b039a 0x46c311821f03e2)) (q (w 0x4d63b481ab004e 0x2be0b88179015d 0x19ec023808109e5 0x1d3c11b85370bb6) (w 0x123c2198275036e 0x87c0e586ab0c9a 0x1bd415485fb018a 0x46c3118135038e)))) (q (q (q (w 0x1da437f81ab004e 0x70c12a816882e3 0x1bfc0c282f30982 0x46c3118769043e) (w 0x5c60b881c3804e 0x70e09a81c70385 0x12841df83490049 0x1cd4211846508c2)) (q (w 0x14cc33d859f0a06 0x33413085370a72 0x181c09085fb035e 0x185c0a785e70292) (w 0x10cc0df827502e2 0x107c0d58237091e 0xa9419086ab0c9a 0x1bd40c2821f0b42))) (q (q (w 0x46c31180270386 0x9637f8769026a 0x1cd421188030941 0x10cc29b85330cf6) (w 0x107c0d58237091e 0xa9419086ab0c9a 0x70c37a821f0b42 0x192409a811b0c46)) (q (w 0x1bfc3b48027004a 0x7cc00d83188243 0x97c05f816b07ba 0x9432481210e9e) (w 0x124413a81ab046e 0xa9419086ab100a 0x1bd410f81350b42 0x46c31187690386)))))) (q (q (q (q (q (w 0x1bd200dc6ff004e 0x9c0e381cb09e2 0x4d437f811b0c46 0x13c00a401b8036) (w 0x6c0c282f30026 0x1bfc013811b0c46 0x46c31181b50ed2 0x17c1224015804e)) (q (w 0xb94309401b802a 0x9e00a84e0804b 0x46e1a084130f59 0x12c2090c015096d) (w 0x542594135802a 0x61600a84ce82e3 0xb9a0d5c01509a1 0x5423741b5802a))) (q (q (w 0x72e00a849e8387 0x67a0e6c0150dd9 0x5425a419f802a 0x79600a84b883af) (w 0x135a0f4c01509b1 0x5428041ed802a 0x83600a83e483f7 0x161210ac0150a25)) (q (w 0x540654219802a 0x87600a85aa8197 0xff2110c0150b91 0x542954225802a) (w 0x8a600a85d0844f 0x21d2115c0150bdd 0x54300423d802a 0x70600a81c0848b)))) (q (q (q (w 0xaea123c0150685 0x540174249802a 0x92e00a877e805f 0x1b22127c01506f9) (w 0x5437e4251802a 0x95600a875884a7 0x69212bc01506f5 0x5401941a5802a)) (q (w 0x9a600a851c8067 0x55a05dc0150175 0x542e14157802a 0xa0e00a86a084df) (w 0x5620f1c01503c5 0x540c14159802a 0x2f600a80bc8307 0x18ea00ac0150045))) (q (q (w 0xfcc0d640238032 0xa84288841701ca 0x6b633386bc81cb 0x4b432483050419) (w 0x9c4056864d02d6 0x764360807d05b6 0x1dc038800901ce 0x4c330863a80e3)) (q (w 0x39c0a1858304ea 0x9d43538606815b 0x43c2c1811d035e 0x2b40fb814303e2) (w 0x2b6009863b01ce 0x18ec073c2c504dd 0x2b4035807104ea 0x1f405040718026))))) (q (q (q (q (w 0x87c02786f48143 0x43c02b864e809f 0x4c31780ef0c0e 0x6bc12440ad8292) (w 0x18bc056821f01ee 0x2b6077810f0026 0x9ba07bc1630e41 0x15243a7411d84fa)) (q (w 0x4b604f8009024e 0x3be07786f30011 0x1a120a1c2370395 0x1c7a124c1ed083e) (w 0x4c10f841d110a 0x1b640eb428b8006 0x38e071842e8527 0xe7a14ac20d0c11))) (q (q (w 0x4a214ec619083e 0x1e6c3154129846e 0x8dc14142a58c7a 0xae6088822a8557) (w 0x89a15dc18f0ca9 0x18f4309822780a2 0x1a22166c0d50bca 0x1b8416942d9836e)) (q (w 0x5c42a781b485c3 0x98433e825e85c7 0xe441d3821484bf 0xb9e115862e84c3) (w 0x9a174c27f0369 0x2c441342ef8dd2 0xb143c540b18abe 0xbf6234824885eb)))) (q (q (q (w 0xdc2102c205044d 0x70a113c0670d1a 0xc3e0238617017e 0xdda18ac0510385) (w 0x19bc1c18319861e 0xc6218fc0a907a6 0x101c1e543198682 0x1432481e50aea)) (q (w 0x2a41c780bf01ea 0x3d618c8457063e 0xe3c05f82ef0c91 0x3d607a83d70606) (w 0x5c00f840106ed 0x7e07a80a901f2 0xc662f1879b0bd1 0x73431d854d0495))) (q (q (w 0x5c004431f8c46 0x7c1eb83770152 0x85442085ec8643 0xc6420f85cf0866) (w 0x5d40f2858b040a 0x74e0e9813a840b 0x14ec0ba86c30409 0xc542f4417583ae)) (q (w 0x5d436681c2840b 0x13e430b81d3040a 0x21f431183b5004e 0x99c1908003044e) (w 0xf4c07a838f017e 0x100400f839707ae 0x3d62528250803f 0x19220bac6770459)))))))) (q (q (q (q (q (q (q (w 0x2fc18183d7079e 0x5c37841d3871e 0x9c2bb81d306ee 0x5e200801f0152) (w 0x7e22c81db0cbd 0x32a054c4a502e1 0x4c31782cf046e 0x87c31181490c0e)) (q (w 0x139416382ca83a7 0x8dc08a81130196 0x44e0b681730556 0x45631180130c5e) (w 0x8dc19d869d0195 0x7943588623022a 0x45609e80130c5e 0x4c317806103ad))) (q (q (w 0x9d408a813d859e 0xe42a4876a82db 0x1b140dd8531083a 0x5240b6860682e7) (w 0xaf4030416d83a6 0x1c7c22485ac80c3 0x75c03084fd08ea 0x5b417980130c5e)) (q (w 0x64a030c1d3022a 0x8160098475026e 0x13f413187450a65 0xe42a4816b040a) (w 0x6ec0018531083a 0x4c3178061035e 0x5b417982bd022a 0x13f409e403983a6)))) (q (q (q (w 0x58c0e385ad009e 0x181c0b682f30072 0x18bc0e981150292 0x1ac436240398026) (w 0x13e009862f03ca 0x18600983130c5d 0x11c1bf83030861 0x179c321806103e6)) (q (w 0x1ac4013856d029e 0x1922030c64f03ca 0x98c05f80cd0142 0x18403e81f302d6) (w 0x794358814d0bf6 0x31a030c0130c5e 0x64c131832b10ee 0x28603e81f302d6))) (q (q (w 0xee4004812f0c91 0x7cc02380770282 0x193405086430626 0x17ec02781b700c2) (w 0x15b40a785e7029a 0x18bc0f286b1004e 0x58c01c864f0026 0x1860578262809f)) (q (w 0x794358804f02e5 0x4b2027c0130c5e 0x4c317809f015a 0x1aec231409f80fa) (w 0x7d40fb81af090a 0x334131816b03e6 0x1ac43b2809f0c92 0x18bc21a81e503d2))))) (q (q (q (q (w 0x1f40a685fb0026 0x166203ec0390c9e 0xe4327804f03ee 0x1f4321814f0bce) (w 0x6bc4488264809f 0x13ec08782b50a92 0x7940eb822b0d62 0x4c31782cf046e)) (q (w 0x76436081490c0e 0x172c2fe839880fb 0xe4167864f0eae 0x13f413a807d06ba) (w 0x18bc0a781490c0e 0x182027c04f0026 0x72c0fd86b10232 0x6fc317864d03ca))) (q (q (w 0x11c0b5819c80c3 0x18409b887b03de 0xa9c15485fb018a 0x185c009862f04ea) (w 0x181a030c21f009e 0x29c0b482d70572 0x18437a82bd0f22 0x185c009862f08ea)) (q (w 0x5c2030c21f009e 0x4ec252803304ba 0x11cc27c85bd008e 0xe1c01381e50866) (w 0x13c30b862f0f22 0x1843288013043e 0xcc0e3864a8067 0x1bd4009821f0f22)))) (q (q (q (w 0x11c11b80f28067 0x84c3b8860700fb 0x13c30b80130c5e 0x1f40f8409f8dea) (w 0x1f40d7822880fb 0x5a416b86070222 0x13c30b862f0d02 0x1bd415e8013043e)) (q (w 0x3d2019c09f0066 0xa8c0b585fb018a 0x1c7c0b483850866 0x4c02786170c5e) (w 0xbb413a80610ca2 0x1f6019821f01ee 0x181c167811105cd 0x185c03e82ad02a6))) (q (q (w 0xcc0098061009e 0x13ac20f80348067 0x994140827902f6 0x13a429082370e9e) (w 0x17ec2f3809d009a 0x45c303815302aa 0x7ec0e184770232 0x9c27c80130c5e)) (q (w 0x7a43b281e50d62 0x44402b40358c9e 0x3142fd86a90c0e 0x4c31782df006a) (w 0xcc30b81d90c9e 0x32411d4033809e 0xf4402540358c26 0x1f9c00b83fa8097)))))) (q (q (q (q (q (w 0x13e10d81f2809b 0x15e026865b0d6d 0x94a027c181009d 0x83c33040618f46) (w 0x27e39385b080fb 0x18ec2f3861f0c9d 0x29e07582308143 0x18fc31980a30cad)) (q (w 0x108c18e8134815b 0xa7c20640af8876 0x31e27c8026818b 0x32631d828f05a5) (w 0xdbc1ec80670371 0xfcc12140cd86ee 0x9d413740eb809a 0x3d6149869881e7))) (q (q (w 0x1ae41e3874b0449 0x3741ed40f783da 0x14e029819481bb 0x31e30280c70ce5) (w 0xdca08ac2010885 0x1d42bd841d0916 0x6f431d412d8312 0x188c00981d70aa6)) (q (w 0x9ac2f38341025a 0x1d418783bc825b 0xc1dd84e700e6 0x183a097c341000e) (w 0x188c30985df0402 0x4ec05f8208826b 0x75c27c86d9026a 0x11c0398075004e)))) (q (q (q (w 0x4b41358013000e 0x194406485fa826b 0x952064c81d07da 0x3c4043c617010e) (w 0x154c06483db017e 0x46c009839703ae 0xdcc3af8381072e 0x4b409786490f2a)) (q (w 0x184a064c1350682 0x874000412d8e9a 0x7d418181f702d6 0xd0443e87010a62) (w 0xde01b803d0026 0xbd401b81590c45 0x4b201bc10f0026 0x1784063412d85ea))) (q (q (w 0x91c30540c78026 0x22409680c70c7e 0x19c03980750c46 0x4c17a80c9008e) (w 0xdcc1bc8484818f 0x4be009812d8112 0x5d209ac0130389 0xa5c33841378026)) (q (w 0x444114413d8ad2 0x10740b582950166 0x4c0d781b7026e 0xebc34440b38606) (w 0x1a6c05980430ee6 0xc43e813509ce 0x18fa059c0130682 0x2cc311812f02ae))))) (q (q (q (q (w 0x4c17a80c90682 0x8a059c037018e 0x4be06486230026 0x4d61a0800309cd) (w 0x16c4043c0bf010d 0x4d434d83970812 0x8720a0c3010682 0x840c4841d03ee)) (q (w 0x764335865d0282 0xdc06380b3025e 0xde009834105ea 0x4d41cb868d0141) (w 0x46c00b80ab0312 0xd0403a865d06e6 0x2ce01b80c90026 0x46c17d83090199))) (q (q (w 0x5c0ff40c78682 0x183a063c003018e 0x1b6404480bf0276 0x19c039820909f2) (w 0x4d401381d7008e 0x188c0098007018e 0xdbc1f8842c818f 0xf1a066c30b103e)) (q (w 0x4b4311412f808e 0x4b40a883fe825b 0xc0c21583c9097a 0xea40b5812f06ee) (w 0x5c1ce87790156 0x1b64066811b071e 0x193c01381d70aee 0xd0400386490512)))) (q (q (q (w 0x2cc06386230026 0x572066c0c9006e 0x16fc033807301d6 0xdc05980c7019a) (w 0xde06480130682 0x2ce10e822b0c55 0x16fc01b803d10fd 0xf603a80030682)) (q (w 0x196c41285190ca1 0x46c20482f50816 0x1d7c245828b072e 0x21fc0db83730cba) (w 0xd042df8037007a 0xfaa063c0750006 0x1d41a083730126 0xcc24480ac8193))) (q (q (w 0x10241cb804b106e 0x7342a985a50192 0x21f400180c703ae 0x16fc1b983790cba) (w 0x1d41a0803d006e 0xbcc170403d83ee 0x19741cb811b05ba 0x64c0b281a306da)) (q (w 0x13fc38f81d70aa6 0x21fc0db887d083a 0xd042df803d0006 0x1df2025c03700ea) (w 0x154c10e81b5041e 0x2b400082c503ae 0x1a3401981d70aa6 0x59438f836d0096))))))) (q (q (q (q (q (q (w 0x5ac0c984ff0346 0x21fc0db803d083a 0xdcc43e83030006 0xdc03a83410b7e) (w 0x18cc11f862a8003 0x43c17a80b2807b 0x14c40fb80370246 0xfac42e404b8066)) (q (w 0x2b61b980070e26 0x12c000834100ea 0x107427f871e8167 0x94312862a818f) (w 0x962a9853b05ca 0x35c11b87410c39 0x15e42da83cf0c5e 0x43419840c98c92))) (q (q (w 0x19b4064802504ea 0xe3c00b83a90dc6 0x1140b5811b0172 0x7dc24580e3085e) (w 0x21f41818169018e 0xdcc3af80370c92 0x4273804f0052 0x9ac01980030cba)) (q (w 0x9603a83410096 0x96012821705b1 0xa60db81cf0085 0xa40218773011d) (w 0x196c183404580ea 0x1144049822c809f 0x1140f3842f0cfe 0xc27383730052)))) (q (q (q (w 0x1d402583410002 0x95a014c0250066 0x5440a3829b00ca 0x24408640458c92) (w 0x19607c815b016e 0x1314032814b0ed9 0xbd431d826f04ea 0xc0c346804f008a)) (q (w 0xdc27f803306e6 0x10743db818110fa 0xc00084e7000e 0xd04025802903e2) (w 0x601280b300ea 0xeec012c3410159 0xb3441b82ba8053 0x1c4c204803d05aa))) (q (q (w 0x19741b983eb06f2 0x19242df81d70db2 0x22401b83410052 0x1022014c0010c46) (w 0xa4041801707d6 0x1e0c18f40298682 0x57c0708107026a 0x13c00080370106)) (q (w 0x104c17a83730ebe 0xf61a080290cba 0x27c09a87db063d 0xecc17a803d010e) (w 0x197400080370826 0xdcc3af804f0702 0x17b201ec3410052 0x18ec2dc82450152))))) (q (q (q (q (w 0x5740868275039a 0x10bc33684330322 0xeb41cb8083026a 0x14c01e8409002e) (w 0xa41b9875f009e 0x188c01b83410006 0x197c32b40298002 0x17b201ec733094a)) (q (w 0x9a201ec03d094a 0x6bc01e849b0252 0xd5c36c85b30086 0xc040eb81e5106e) (w 0x16fc1cb82d50ebe 0x19741b980010c46 0xf61c780370682 0xfc13a80a90ca1))) (q (q (w 0x73417785b90536 0x10cc1d68649071e 0x14c027842f0cda 0x941ce81350d02) (w 0x1c0018017007a 0xc0c1b980290002 0xdc1a0865d06ee 0x185c02884a6800f)) (q (w 0x9c27c862f0bce 0xd4c043809f0c92 0x188c00384090236 0xd0432e83730002) (w 0xe41f54007806e 0x1c04180170812 0x8a003c3410052 0x1c1358623029e)))) (q (q (q (w 0x8f430340258002 0x102c0e685c7086a 0x9ac1a084090236 0x35c30b4029800e) (w 0x15dc32483cf0c5e 0xc0c3468027072e 0xdc1a0837706e6 0xa41c78025000e)) (q (w 0x118a003c3410cba 0x442778565067a 0x4e404b83c703b6 0x9c27c829d0386) (w 0x1b6434c81e90eca 0x7c21f402583ae 0x1cc033812f0b82 0x119c1a28024803f))) (q (q (w 0x1d7c3ca84910602 0x1b6434c81f7003e 0xd741cb83b503ae 0x188c01b802b0006) (w 0x1c03980470002 0x119c14e40258682 0xdac05f84910276 0x7c1ac83d907b6)) (q (w 0x1b643b2869903ee 0x9c0eb81e909f2 0xd04012840900ae 0x11c0008623006e) (w 0x18ba00fc00700e6 0x9c27c8617094e 0x19240038073008e 0xa62003c037003e)))))) (q (q (q (q (q (w 0x75c27d8123021e 0x43118037000e 0x4311810f0556 0x1ec43b4001800e) (w 0xad401882b6800f 0x86412d81fa803f 0xa611b8632804b 0xae0bb881d0fb5)) (q (w 0xb6a018c4490df5 0x7040eb403781fe 0xfe4408622807b 0x7cc0fa81a70f2d) (w 0x11617a822a8087 0xf2025c06f0c45 0x35c3a7403d8406 0xe6c07483da809f))) (q (q (w 0x11c040826480a7 0x15e0eb81c30a76 0x472032c2170c45 0x13b42914067858a) (w 0xa242b7406f82f6 0x48433a833a80e7 0x35c36e40758866 0x10e02182da80f7)) (q (w 0xb42040c6eb04bd 0xb140ac4083850e 0x62401b8042810f 0x22614787ae8087) (w 0x4e405f80470085 0x23e01384f903f6 0x1be2048c0a30c5d 0x25e3208635058a)))) (q (q (q (w 0x20fc1f0816b00e9 0x13aa03ac04d08d6 0x20c221409f819e 0x188a02dc05b0d4a) (w 0x82c040408380e6 0x1cc2051c2c1057e 0xbac0e182070416 0x1b8406b8142815b)) (q (w 0x188c28c879c8167 0x13ec0fb82750e56 0x4c40eb821d04de 0x25a05bc40b05ea) (w 0x13ec3aa81110a32 0x102c17a81d704de 0x3f41e34097816e 0x5ac31181d70db2))) (q (q (w 0x4c422588090af6 0x15340488650816f 0x2de05b8091839a 0x193a05cc0190c45) (w 0x7342e386510832 0x102c04b8413016e 0x2ae1eb80aa812f 0x10638080411101)) (q (w 0x3dc008c0110385 0xb4411c805b0d4a 0x110c14380df0452 0x7342a681b3058a) (w 0xcdc09f804080b7 0xc0c05586430812 0x23c35a8189021e 0x25c328805b0c46))))) (q (q (q (q (w 0xc5a020c0270ada 0x188c13a86b50b2a 0x10cc328805b0152 0x7342dc80410fb2) (w 0x112c193880e8083 0x1060488041061a 0x188c32780fd0079 0x16e020813100e6)) (q (w 0x3631a800d0cad 0x146c352801b04bd 0xafc069819709d6 0xba40c6833b0582) (w 0x18cc046802901aa 0x1ac40e6854d0c8a 0x28c174401b83ca 0x1b842eb80d5046e))) (q (q (w 0x1ac4006801b0c5e 0x16c0e681e50a9a 0x3631d84210082 0x7e411980fb0521) (w 0x66c39586230196 0x110c0bf81f704ea 0x19240e6854d058a 0x21640048095014e)) (q (w 0x2200dc00104b2 0x9940c580bf0462 0x11ac226816b003a 0x7631a8001107e) (w 0x4cc16081b10569 0x1f8c08c800f04f6 0x192403d857d094e 0x13e435884fb003a)))) (q (q (q (w 0x9c0f281d7046e 0x2200dc01b0c6a 0x7642c8001014e 0x44420782f7033d) (w 0xbc28f83e30b26 0xa341a681610a2a 0xa1c28c80bb030a 0x25416284a502fe)) (q (w 0x216400e86490012 0x154c23d80010842 0x7342e385b903ae 0x1d200ec00d0036) (w 0x18ba014c62f04fe 0x7401486490166 0x2e200dc00d0036 0x13a00ec01b00e6))) (q (q (w 0x1ac400e862f0dc2 0x6c121864903ca 0x1584004400d801a 0x54311401b8312) (w 0x36006863a802b 0x44416180250f5d 0x4ea00ec1cd0a9a 0x17c01e402581a6)) (q (w 0x6c423884608053 0xd1c1d08234807b 0xa1c05780bb0336 0x162c3b2826f0a32) (w 0x8542a685b90b8e 0x79438382c50886 0x194432684a5039a 0x4e2020c00d0e7e))))))))) (q (q (q (q (q (q (q (w 0x30405e84ed0092 0x13ac108809d0186 0x1260cd828502c2 0x86404c8233005d) (w 0x10431d402f83f6 0x82c10381328083 0x692027c2eb00b2 0x1c311405984ea)) (q (w 0x16e0ef8622800f 0xb9202cc05904dd 0x9202fc27b0416 0xa5c284402580ba) (w 0x46408b816e80bb 0x5fc21984c280e7 0x1d616283990b96 0xac40e83ab07b5))) (q (q (w 0x9d4018402b82ee 0x1534243817f03ee 0xb141114031839a 0x23e1f78826811b) (w 0x1ce1e3823300e5 0x2fc2cb844704e1 0x9c27c81c301a2 0x9b2048c1e50b16)) (q (w 0x128411782b301e6 0x4e405f8787071e 0x16cc01384f90386 0x234327409783ca) (w 0x1040e6854d0062 0x12407285fa811b 0x1ca2024c47b03b2 0x12431180fd00e6)))) (q (q (q (w 0x66c39f802f007a 0x4c4162844302fe 0x9c27c81cd0a9a 0x19340eb84fb0db2) (w 0x6bc25186a2805f 0xbf40c281f704ea 0x10d4162844302fe 0x4ac39f8097008e)) (q (w 0xbc32780290c46 0x7342e3854d0c86 0x23432687070eca 0x77404840298082) (w 0x16439f8119041a 0x66c23d864d095e 0xb14221817f04ea 0x192418281cd0a9a))) (q (q (w 0x1562017c64d0c86 0x108c19c8261086e 0x44439f81c9092a 0xbc32782c500b2) (w 0x1d940148649060a 0x171c0f287070b16 0x104046864d039a 0x6cc06f40298c86)) (q (w 0x13c27b8138805f 0x9601384f9004a 0x52013c19900dd 0x99200ac2370066) (w 0x8dc3a78117004e 0xee1c7803a804f 0x32a024c3370441 0x18ba027c2330592))))) (q (q (q (q (w 0x37200ac013002a 0xe430b40598736 0x5430b4039802a 0x6cc0898224802b) (w 0x181c01986230782 0xe400a814f0292 0xce0c38622802b 0x1fa01cc0770c45)) (q (w 0x624311406f83b2 0x1ae035862280e7 0x188a03bc1b70c45 0x1e9c311407f8b02) (w 0x2463358622811b 0x1b5a04bc1d90779 0x764104409983b2 0x28e20e8622813b))) (q (q (w 0x188a053c4a90c45 0x1c0431140a98dc6 0x2ce2bd86228157 0x1f3205bc5d90c45) (w 0x76428b40b983b2 0x2f60ec81008177 0x188a060c1d903c1 0x16b431140c383d6)) (q (w 0x2960528622818f 0x188a03cc0790c45 0x1c431140c981de 0x3361c2862280e3) (w 0x188a067c1370c45 0xdc311405780ae 0x3160628622806f 0x188a021c0430c45)))) (q (q (q (w 0x4ac311401b8036 0x4c00a862e81a3 0x5603e85e68027 0xb0415f81970101) (w 0x14ec13786610676 0x2a203ec23703ae 0x10430b4081824a 0x20741ec40a98026)) (q (w 0x1c18880a5002e 0x5e1f98058800f 0x5c31d80670bf5 0x2a400980070012) (w 0x107c01e40078002 0x15f408c80270266 0x14ec34780d7094e 0x5e0f4876503ae))) (q (q (w 0x7342a6805f0c2e 0x37c158801680b3 0x18ec02c861b0886 0x75c29d81cd0a9a) (w 0x15c30c4017846e 0x5c06c826502f2 0x40038649046e 0x1e0eb853b0026)) (q (w 0x128419c83a10d3d 0x1cfc0e48241004a 0x7421a864f0c86 0x16cc11b81e90eca) (w 0x4c31d861703ca 0x47c0224007800e 0xea00bc013021e 0x72412084a1066e)))))) (q (q (q (q (q (w 0x5c31d84350e7e 0x1d940f285b30026 0x1e11b800703d2 0x5e00980410e65) (w 0x194200ec2c50069 0x960e6854d05d2 0xa940c7847d073d 0x96431e863f0f46)) (q (w 0x162c0eb86d90026 0x1c0f4876503ca 0x9a003c0070c5a 0x129c2be8119001e) (w 0x1832007c07b01ae 0x1d4403482c3028a 0x964009800d004a 0x36210807d04fe))) (q (q (w 0x18ea013c34f0099 0x7c04f40358026 0x60c16280ad040e 0x75c27d864f0c86) (w 0x9ec13b8617046e 0x1c0c251855a803f 0xb14234804b030a 0x3c00e85f10c36)) (q (w 0x4c00f80270c92 0x7342e3854d04b2 0x9d40eb853b0d1e 0x34210807d04fa) (w 0x179a003c007006a 0x83c0d7871500d6 0x8dc22180df03ee 0x1c009863b0c9e)))) (q (q (q (w 0x8dc0178034800f 0x12940454007800e 0xb14012400d8c82 0x4c11b800d001f) (w 0x6bc23a80c6801b 0xd422180df03ee 0x340038259046e 0x32c265839e801b)) (q (w 0x7a43b2808b0f46 0x4c006862d046e 0x760328724801b 0x7e3af84cd10a5) (w 0xd2007c00f0069 0x3c00680070062 0x232006c62f000f 0x5ac181803f0682))) (q (q (w 0x1cfc33385cf0846 0x1afc327864d0ca2 0x3e0f2858b0152 0x3c00380830c5d) (w 0xcfc04880a0801f 0x4004809b103a 0x3400780050026 0x9e02580a0804b)) (q (w 0x1c540dd81670f71 0x110c0bf81f704ea 0x193c0d081cd0a9a 0x7a43b280130002) (w 0x3400284e7066e 0x4c0138025001e 0x152c0408008804b 0x24c06740278002))))) (q (q (q (q (w 0xfc3b0807702fa 0x39a017c0730156 0xbc082801b04ea 0x9400680050042) (w 0x189c180400f801e 0x432012c08f103a 0x174c2568191016a 0xfdc41e810301b6)) (q (w 0xe24017c15d0542 0x4c012831b06ea 0x2a40008009010a 0xee006805b001e) (w 0x3c01d83810f95 0xbe009802e8077 0x7c00e805d02d1 0x29c01782ff0702))) (q (q (w 0x31402d803b0096 0x76006800f0152 0x74006805b004d 0xb1413a82e2803b) (w 0x8400080170036 0x34059843300b6 0x4c020861d003a 0x28c245807e802f)) (q (w 0xfc35f80168037 0x2cc23588090036 0x3400e8073001e 0x74039800f03a2) (w 0x1674319400f801a 0x3c00980070c56 0x43c1178282802f 0x6e078869b0132)))) (q (q (q (w 0x5142f183310489 0x1c009862b028e 0x92c0a585f4803b 0x7430182c30112) (w 0x1c31a80130c56 0x2a400781cd0a9a 0x6c02484e6803b 0x7400dc64d0366)) (q (w 0x3d200fc00f0152 0x11c0368021805a 0xd4054801f004f 0x43c043401f801e) (w 0x6a400780ed0652 0x7600f801d0152 0x16240de806d0bcd 0x154c00086c70012))) (q (q (w 0x3c009863b03ae 0x34054801d05e2 0x110c0fb86f6803b 0x92423381e30bc6) (w 0x6cc009862b0c62 0x3c05e8007001e 0x1c3088017003a 0xd400c800e802f)) (q (w 0x1bc01284e68033 0x7e00283890702 0x1e6424880470d95 0x92419b8467003e) (w 0x18f43d180610012 0x75c36c8001000a 0x17a2012c1e50b16 0x7c19b8221037a))))))) (q (q (q (q (q (w 0x6cc00283890012 0x1c8c00886a4803f 0x7f407b82d102b2 0x2540278443058a) (w 0x4c0d980250012 0x7400c8017000a 0x1792008c001001e 0x89402881f70bf2)) (q (w 0x3c00981b3078e 0x5ac01881d70db2 0x4400e844903a2 0xf0c22140118032) (w 0x7342a68001003e 0x6400b824908ce 0x18640098613003a 0x6008800f0366))) (q (q (w 0x4400080310c25 0x600c801d0026 0x1400080270035 0x4c31d801d001a) (w 0xd6c3da4001801e 0x5ac112400583ee 0x6cc000800503a2 0x3c00980190c76)) (q (w 0xa430b4001803a 0x340098001006a 0xcc01c803e800b 0x1b1c06440038006) (w 0x4007c0f10212 0x1cc007401181a2 0x406880f1102e 0x18bc0008108801f)))) (q (q (q (w 0x1ac00a4017800e 0x5c05b804304ea 0x1c31780f1001e 0x48200ac0130c76) (w 0x52c1ff85fb051e 0x19440d686670bce 0x18ec003862f0106 0x16e42d286430026)) (q (w 0x193c00a8649039a 0x1d200bc001000a 0x93c1f0844308fe 0x108c0b58817017e) (w 0x1934182873f041a 0x432180130c76 0x7942c581cd0a9a 0x1c403c80070c5e))) (q (q (w 0x193c00a8649002e 0x1400080070c5e 0x18a003c0130046 0x2cc0064015824e) (w 0x2a00bc0070892 0x19442fd82c5094a 0x108a005c0130c76 0xf41a382610b46)) (q (w 0xb141438305091a 0x190c328864d0e7e 0x4c00886490c76 0x7342e3854d001a) (w 0x40f6859f0cf6 0xe8417c4019800a 0x6ac24d80af03fa 0x13c2528443058a))))) (q (q (q (q (w 0x1cfc0d984650672 0x18ec32186510c9a 0x7342e385b90026 0x16cc0f6859f0cf6) (w 0x6600c800103ca 0xdc029810b055d 0x1e4078800f016e 0x4009800d0f7e)) (q (w 0x3e0038019000a 0x5400481d500a5 0x52c00080f10d8e 0xbc40a5800b000a) (w 0x2e00c8005001a 0x2c31d81150bcd 0x205a005c00f0026 0x3c404b809d04e6))) (q (q (w 0xc0388008801f 0x5ac0664003800a 0x110c18281f70852 0x30c321864d0e7e) (w 0x7b433d80350006 0x5c00080110c92 0x140058007001a 0x179c02a80208007)) (q (w 0x4c31d8643028e 0x2600180050002 0x130405c824d0175 0x3a008c007080a) (w 0xc002800d0182 0x1cfc3c7400f8002 0x93c32640158c9a 0x5e13a8271017e)))) (q (q (w 0x190c00b816b0029 0x9bc13a801107c2 0x4c007864905ea 0xd400081ed0cf6) (w 0x2c0048003001a 0xac02387188013 0x4f407886d90d36 0x2c40eb816b0d8e)) (q (w 0xc00081d110c6 0x2400582f10892 0x68007000a 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h29 h31 h48 h55 h57 h59 h61 h62 h80 h95 h97 h109 h111 h112 h125 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have u53 := (R (R (R Z4136 u48 48) u112 112) u117 117)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2394387 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1190,(R u125 (R u109 Z2319 109) 125),Z3938⟩,⟨Z348,Z1402,(R Z2880 u55 55),Z348⟩,⟨(R Z590 u16 16),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3399,(R Z590 u16 16)⟩,⟨Z950,Z2040,Z3756,Z950⟩⟩,⟨⟨(R u65 Z130 65),Z1218,Z2594,Z4019⟩,⟨(R u65 Z434 65),Z1430,(R (R (R u57 Z2938 57) u59 59) u61 61),(R u65 Z434 65)⟩,⟨(R u109 Z651 109),(R u34 Z1810 34),Z3500,(R u109 Z651 109)⟩,⟨(R u82 Z997 82),(R u34 Z2122 34),Z3809,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1290 18),Z2665,Z4077⟩,⟨Z513,(R u29 Z1502 29),(R (R Z3120 u123 123) u128 128),Z513⟩,⟨(R u80 Z755 80),(R u109 Z1893 109),Z3591,(R u80 Z755 80)⟩,⟨(R u18 Z1081 18),Z2174,Z3864,(R u18 Z1081 18)⟩⟩,⟨⟨Z322,(R (R Z1364 u31 31) u59 59),(R (R (R u53 Z2722 53) u55 55) u61 61),Z322⟩,⟨Z545,Z1624,(R u63 Z3271 63),Z545⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1981 u55 55),Z3661,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2223,Z3900,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1198,(R (R u109 Z2324 109) u111 111),Z3955⟩,⟨Z386,Z1410,Z2901,Z386⟩,⟨(R u80 Z598 80),Z1777,Z3460,(R u80 Z598 80)⟩,⟨Z961,Z2047,Z3786,Z961⟩⟩,⟨⟨(R Z190 u66 66),Z1228,(R (R Z2620 u55 55) u59 59),Z4032⟩,⟨(R u65 Z447 65),Z1439,(R u62 (R u57 Z2972 57) 62),(R u65 Z447 65)⟩,⟨Z671,(R u98 Z1827 98),Z3539,Z671⟩,⟨(R u82 Z1009 82),(R u98 Z2145 98),Z3829,(R u82 Z1009 82)⟩⟩,⟨⟨Z302,(R u82 Z1319 82),Z2678,(R (R Z4115 u48 48) u112 112)⟩,⟨Z520,(R u62 (R u29 Z1507 29) 62),(R u62 Z3192 62),Z520⟩,⟨(R u80 Z806 80),(R u34 Z1911 34),Z3596,(R u80 Z806 80)⟩,⟨(R u82 Z1108 82),(R Z2191 u59 59),Z3874,(R u82 Z1108 82)⟩⟩,⟨⟨Z333,Z1381,(R u62 (R u53 Z2755 53) 62),Z333⟩,⟨Z551,(R (R Z1630 u16 16) u31 31),Z3319,Z551⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1988,Z3682,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1158,Z2239,Z3912,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1205,(R u109 Z2362 109),Z3964⟩,⟨(R u80 Z397 80),Z1418,(R (R Z2909 u119 119) u128 128),(R u80 Z397 80)⟩,⟨(R u29 Z621 29),Z1790,Z3465,(R u29 Z621 29)⟩,⟨(R Z966 u81 81),(R u57 Z2067 57),Z3792,(R Z966 u81 81)⟩⟩,⟨⟨(R u1 Z211 1),(R u29 Z1236 29),(R (R (R Z2646 u113 113) u119 119) u123 123),Z4044⟩,⟨Z471,(R u29 Z1452 29),(R Z3092 u59 59),Z471⟩,⟨Z724,(R u98 Z1838 98),Z3572,Z724⟩,⟨(R u53 (R u29 Z1032 29) 53),(R u98 Z2157 98),Z3835,(R u53 (R u29 Z1032 29) 53)⟩⟩,⟨⟨Z308,(R u82 Z1328 82),Z2682,(R (R Z4139 u48 48) u112 112)⟩,⟨Z525,(R u62 Z1513 62),(R u62 (R Z3200 u61 61) 62),Z525⟩,⟨(R u80 Z814 80),(R u98 Z1937 98),Z3617,(R u80 Z814 80)⟩,⟨(R u82 Z1115 82),Z2198,Z3880,(R u82 Z1115 82)⟩⟩,⟨⟨Z340,(R (R Z1392 u95 95) u123 123),(R u62 (R u53 Z2762 53) 62),Z340⟩,⟨Z557,(R u80 Z1649 80),Z3328,Z557⟩,⟨Z926,(R Z2006 u111 111),Z3697,Z926⟩,⟨(R (R Z1179 u95 95) u119 119),Z2258,Z3919,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1213,(R u63 Z2401 63),Z3975⟩,⟨(R u1 Z420 1),Z1425,(R u57 Z2921 57),(R u1 Z420 1)⟩,⟨(R u29 Z632 29),(R Z1795 u97 97),Z3491,(R u29 Z632 29)⟩,⟨(R u18 Z972 18),Z2094,Z3801,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u57 (R u29 Z1254 29) 57),Z2654,Z4068⟩,⟨Z504,(R (R (R u29 Z1471 29) u31 31) u61 61),Z3112,Z504⟩,⟨(R (R Z748 u16 16) u31 31),(R u53 Z1855 53),Z3578,(R (R Z748 u16 16) u31 31)⟩,⟨(R (R (R Z1071 u81 81) u93 93) u117 117),Z2166,Z3858,(R (R (R Z1071 u81 81) u93 93) u117 117)⟩⟩,⟨⟨Z315,Z1341,(R Z2697 u114 114),Z315⟩,⟨Z532,Z1540,(R u63 (R u62 Z3265 62) 63),Z532⟩,⟨(R (R u80 Z825 80) u112 112),(R u98 Z1948 98),Z3635,(R (R u80 Z825 80) u112 112)⟩,⟨Z1129,(R (R Z2217 u111 111) u123 123),Z3884,Z1129⟩⟩,⟨⟨Z344,Z1397,(R (R (R Z2804 u114 114) u117 117) u126 126),Z344⟩,⟨Z564,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3337,Z564⟩,⟨Z937,Z2011,Z3724,Z937⟩,⟨Z1184,(R Z2271 u112 112),Z3929,Z1184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1191,(R u109 Z2320 109),Z3944⟩,⟨Z349,Z1404,(R Z2881 u55 55),Z349⟩,⟨(R Z591 u16 16),Z1746,Z3437,(R Z591 u16 16)⟩,⟨Z951,Z2041,Z3757,Z951⟩⟩,⟨⟨Z146,Z1222,(R (R Z2615 u55 55) u59 59),(R (R Z4025 u48 48) u112 112)⟩,⟨(R u65 Z440 65),Z1432,Z2965,(R u65 Z440 65)⟩,⟨(R u109 Z653 109),(R u34 Z1811 34),Z3505,(R u109 Z653 109)⟩,⟨(R u82 Z998 82),(R u34 Z2125 34),Z3823,(R u82 Z998 82)⟩⟩,⟨⟨Z244,(R u18 Z1297 18),(R Z2670 u50 50),(R (R Z4105 u48 48) u112 112)⟩,⟨Z517,(R u29 Z1503 29),(R Z3121 u123 123),Z517⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1901 u97 97) u117 117),Z3593,(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z1087 18),Z2177,Z3866,(R u18 Z1087 18)⟩⟩,⟨⟨Z328,(R (R Z1366 u31 31) u59 59),(R (R (R u53 Z2724 53) u55 55) u61 61),Z328⟩,⟨Z546,(R (R Z1627 u16 16) u31 31),(R u63 Z3273 63),Z546⟩,⟨(R u82 Z906 82),(R Z1983 u55 55),Z3665,(R u82 Z906 82)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2226,Z3901,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨Z88,Z1200,Z2329,Z3957⟩,⟨(R u80 Z387 80),Z1411,Z2904,(R u80 Z387 80)⟩,⟨(R u80 Z610 80),Z1778,Z3462,(R u80 Z610 80)⟩,⟨Z962,(R Z2059 u112 112),Z3787,Z962⟩⟩,⟨⟨Z194,Z1231,Z2630,Z4035⟩,⟨(R u65 Z449 65),Z1441,Z3007,(R u65 Z449 65)⟩,⟨Z678,(R u98 Z1828 98),Z3540,Z678⟩,⟨(R u82 Z1011 82),(R u98 Z2151 98),Z3830,(R u82 Z1011 82)⟩⟩,⟨⟨Z303,(R u82 Z1322 82),Z2679,Z4122⟩,⟨Z521,(R u29 Z1508 29),(R u62 Z3195 62),Z521⟩,⟨(R u80 Z808 80),(R u34 Z1916 34),Z3613,(R u80 Z808 80)⟩,⟨(R u82 Z1109 82),(R Z2193 u59 59),Z3875,(R u82 Z1109 82)⟩⟩,⟨⟨Z334,(R (R Z1389 u95 95) u123 123),(R u53 Z2756 53),Z334⟩,⟨Z554,(R (R Z1631 u16 16) u31 31),Z3323,Z554⟩,⟨Z917,Z1991,Z3684,Z917⟩,⟨Z1161,Z2252,Z3914,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1210,(R u109 Z2364 109),Z3966⟩,⟨(R u80 Z399 80),Z1421,(R (R Z2910 u119 119) u128 128),(R u80 Z399 80)⟩,⟨(R u29 Z624 29),Z1791,Z3467,(R u29 Z624 29)⟩,⟨(R Z967 u81 81),(R u57 Z2080 57),Z3794,(R Z967 u81 81)⟩⟩,⟨⟨(R u65 Z221 65),(R u57 (R u29 Z1242 29) 57),Z2647,Z4046⟩,⟨Z472,(R u29 Z1453 29),(R Z3093 u59 59),Z472⟩,⟨Z735,(R u98 Z1839 98),Z3574,Z735⟩,⟨(R u53 (R u29 Z1038 29) 53),(R u98 Z2160 98),Z3837,(R u53 (R u29 Z1038 29) 53)⟩⟩,⟨⟨Z309,(R u82 Z1329 82),Z2690,Z4154⟩,⟨Z529,(R u62 Z1516 62),(R u62 (R Z3201 u61 61) 62),Z529⟩,⟨(R u80 Z815 80),(R u98 Z1942 98),Z3619,(R u80 Z815 80)⟩,⟨(R u82 Z1120 82),Z2200,Z3881,(R u82 Z1120 82)⟩⟩,⟨⟨Z341,(R (R Z1393 u95 95) u123 123),(R u62 Z2767 62),Z341⟩,⟨Z558,(R (R Z1654 u95 95) u128 128),Z3331,Z558⟩,⟨Z934,(R (R Z2008 u111 111) u119 119),Z3706,Z934⟩,⟨(R (R Z1180 u95 95) u119 119),Z2259,Z3922,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1215,(R u63 Z2402 63),Z3977⟩,⟨(R u1 Z423 1),Z1426,(R (R (R u57 Z2933 57) u59 59) u61 61),(R u1 Z423 1)⟩,⟨(R Z640 u45 45),(R Z1796 u97 97),Z3495,(R Z640 u45 45)⟩,⟨(R u18 Z981 18),(R u109 Z2103 109),Z3803,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1264,Z2655,(R (R Z4070 u48 48) u112 112)⟩,⟨(R Z506 u66 66),(R (R (R u29 Z1473 29) u31 31) u61 61),Z3117,(R Z506 u66 66)⟩,⟨(R (R Z749 u16 16) u31 31),(R u53 Z1868 53),Z3579,(R (R Z749 u16 16) u31 31)⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),Z2170,Z3859,(R (R (R Z1074 u81 81) u93 93) u117 117)⟩⟩,⟨⟨Z317,Z1344,(R Z2699 u114 114),Z317⟩,⟨Z541,(R (R Z1550 u93 93) u126 126),(R u63 (R u62 Z3266 62) 63),Z541⟩,⟨(R (R u80 Z826 80) u112 112),Z1955,Z3639,(R (R u80 Z826 80) u112 112)⟩,⟨Z1130,(R (R Z2219 u111 111) u123 123),Z3885,Z1130⟩⟩,⟨⟨Z345,Z1399,Z2859,Z345⟩,⟨Z565,(R u98 Z1735 98),Z3339,Z565⟩,⟨(R Z940 u17 17),Z2014,Z3745,(R Z940 u17 17)⟩,⟨Z1185,(R Z2275 u112 112),(R (R Z3931 u48 48) u112 112),Z1185⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1192,(R u125 (R u109 Z2321 109) 125),Z3946⟩,⟨Z353,Z1406,(R Z2883 u55 55),Z353⟩,⟨Z594,Z1763,Z3439,Z594⟩,⟨Z952,Z2043,Z3763,Z952⟩⟩,⟨⟨Z158,Z1223,(R (R Z2616 u55 55) u59 59),Z4028⟩,⟨(R u65 Z443 65),Z1433,(R u62 (R u57 Z2966 57) 62),(R u65 Z443 65)⟩,⟨(R u109 Z657 109),(R u34 Z1813 34),Z3536,(R u109 Z657 109)⟩,⟨(R u82 Z1000 82),(R u34 Z2126 34),Z3826,(R u82 Z1000 82)⟩⟩,⟨⟨(R Z299 u66 66),(R u18 Z1299 18),(R Z2671 u50 50),Z4110⟩,⟨Z518,(R u62 (R u29 Z1504 29) 62),(R (R Z3122 u123 123) u128 128),Z518⟩,⟨(R u80 Z804 80),Z1905,Z3594,(R u80 Z804 80)⟩,⟨(R u82 Z1103 82),Z2181,Z3868,(R u82 Z1103 82)⟩⟩,⟨⟨Z329,(R (R Z1367 u31 31) u59 59),(R (R (R u53 Z2726 53) u55 55) u61 61),Z329⟩,⟨Z548,(R Z1628 u31 31),Z3317,Z548⟩,⟨(R u82 Z907 82),(R Z1984 u55 55),Z3670,(R u82 Z907 82)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2231,Z3903,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1201,(R u62 Z2348 62),Z3959⟩,⟨(R u80 Z388 80),Z1412,(R (R Z2906 u119 119) u128 128),(R u80 Z388 80)⟩,⟨Z615,Z1780,Z3463,Z615⟩,⟨Z963,(R Z2063 u112 112),Z3789,Z963⟩⟩,⟨⟨(R u1 Z205 1),Z1234,(R (R (R Z2641 u113 113) u119 119) u123 123),Z4039⟩,⟨(R u65 Z452 65),Z1444,(R (R (R Z3016 u114 114) u121 121) u126 126),(R u65 Z452 65)⟩,⟨Z680,(R u98 Z1836 98),Z3543,Z680⟩,⟨(R u82 Z1012 82),(R u98 Z2152 98),Z3832,(R u82 Z1012 82)⟩⟩,⟨⟨Z305,(R u82 Z1323 82),Z2680,(R (R Z4135 u48 48) u112 112)⟩,⟨Z522,(R u62 (R u29 Z1509 29) 62),(R u62 (R Z3198 u61 61) 62),Z522⟩,⟨(R u80 Z809 80),(R u34 Z1922 34),Z3614,(R u80 Z809 80)⟩,⟨(R u82 Z1113 82),(R Z2195 u59 59),Z3877,(R u82 Z1113 82)⟩⟩,⟨⟨Z335,(R (R Z1390 u95 95) u123 123),(R u53 Z2757 53),Z335⟩,⟨Z555,(R u80 Z1644 80),Z3325,Z555⟩,⟨Z922,Z1997,Z3686,Z922⟩,⟨(R Z1176 u95 95),Z2253,Z3916,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1211,(R (R Z2381 u112 112) u126 126),Z3970⟩,⟨Z406,Z1423,(R Z2911 u128 128),Z406⟩,⟨(R u29 Z626 29),Z1792,Z3488,(R u29 Z626 29)⟩,⟨(R Z969 u81 81),(R (R Z2086 u33 33) u45 45),Z3799,(R Z969 u81 81)⟩⟩,⟨⟨(R u65 Z226 65),(R u29 Z1247 29),Z2652,Z4048⟩,⟨Z489,(R (R (R u29 Z1469 29) u31 31) u61 61),(R Z3094 u59 59),Z489⟩,⟨(R (R Z745 u16 16) u31 31),(R u98 Z1841 98),Z3575,(R (R Z745 u16 16) u31 31)⟩,⟨(R u53 (R u29 Z1043 29) 53),(R u98 Z2161 98),Z3841,(R u53 (R u29 Z1043 29) 53)⟩⟩,⟨⟨Z310,(R u82 Z1332 82),Z2691,Z4156⟩,⟨Z530,(R u62 Z1520 62),(R u63 Z3235 63),Z530⟩,⟨(R u80 Z817 80),(R u98 Z1943 98),Z3620,(R u80 Z817 80)⟩,⟨(R u82 Z1121 82),Z2205,Z3882,(R u82 Z1121 82)⟩⟩,⟨⟨Z342,Z1394,(R u62 Z2768 62),Z342⟩,⟨Z560,(R u34 Z1719 34),Z3333,Z560⟩,⟨Z935,(R (R Z2009 u111 111) u119 119),Z3719,Z935⟩,⟨(R (R Z1181 u95 95) u119 119),Z2265,Z3923,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1216,(R (R Z2404 u45 45) u48 48),Z3979⟩,⟨(R u1 Z424 1),Z1427,(R (R (R u57 Z2934 57) u59 59) u61 61),(R u1 Z424 1)⟩,⟨Z645,(R u34 Z1801 34),Z3496,Z645⟩,⟨(R u18 Z983 18),(R (R Z2114 u97 97) u121 121),Z3805,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1286 u81 81) u93 93) u121 121),Z2656,Z4073⟩,⟨(R Z510 u66 66),Z1500,(R (R Z3118 u123 123) u128 128),(R Z510 u66 66)⟩,⟨(R u80 Z751 80),(R (R Z1874 u33 33) u45 45),Z3582,(R u80 Z751 80)⟩,⟨(R (R (R Z1075 u81 81) u93 93) u117 117),Z2171,Z3860,(R (R (R Z1075 u81 81) u93 93) u117 117)⟩⟩,⟨⟨Z318,Z1349,(R u53 Z2719 53),Z318⟩,⟨Z542,(R (R Z1551 u93 93) u126 126),(R u63 (R u62 Z3268 62) 63),Z542⟩,⟨(R (R u80 Z828 80) u112 112),Z1958,Z3641,(R (R u80 Z828 80) u112 112)⟩,⟨Z1135,(R (R Z2221 u111 111) u123 123),Z3886,Z1135⟩⟩,⟨⟨Z346,Z1400,Z2872,Z346⟩,⟨Z573,(R u98 Z1736 98),Z3341,Z573⟩,⟨(R Z941 u17 17),Z2017,Z3747,(R Z941 u17 17)⟩,⟨Z1187,(R u125 (R u109 Z2308 109) 125),Z3934,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1197,(R u125 (R u109 Z2322 109) 125),(R (R Z3952 u48 48) u112 112)⟩,⟨(R Z375 u16 16),Z1407,(R Z2884 u55 55),(R Z375 u16 16)⟩,⟨(R u80 Z597 80),(R Z1769 u33 33),Z3446,(R u80 Z597 80)⟩,⟨Z960,Z2044,Z3784,Z960⟩⟩,⟨⟨Z159,Z1226,(R (R Z2619 u55 55) u59 59),Z4030⟩,⟨(R u65 Z446 65),Z1438,(R u62 (R u57 Z2971 57) 62),(R u65 Z446 65)⟩,⟨(R u109 Z659 109),(R u98 Z1826 98),Z3538,(R u109 Z659 109)⟩,⟨(R u82 Z1007 82),(R u34 Z2134 34),Z3827,(R u82 Z1007 82)⟩⟩,⟨⟨Z300,(R u82 Z1316 82),(R Z2673 u50 50),Z4112⟩,⟨Z519,(R u29 Z1506 29),(R Z3123 u128 128),Z519⟩,⟨(R u80 Z805 80),(R u34 Z1910 34),Z3595,(R u80 Z805 80)⟩,⟨(R u82 Z1107 82),Z2183,Z3873,(R u82 Z1107 82)⟩⟩,⟨⟨Z330,Z1375,Z2753,Z330⟩,⟨Z550,(R (R Z1629 u16 16) u31 31),Z3318,Z550⟩,⟨(R u82 Z910 82),Z1985,Z3680,(R u82 Z910 82)⟩,⟨Z1156,Z2233,(R (R Z3909 u48 48) u112 112),Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1202,(R (R Z2351 u45 45) u48 48),Z3963⟩,⟨Z395,Z1413,(R (R Z2907 u119 119) u128 128),Z395⟩,⟨Z618,Z1789,Z3464,Z618⟩,⟨(R Z964 u81 81),Z2064,Z3791,(R Z964 u81 81)⟩⟩,⟨⟨(R u1 Z206 1),Z1235,(R (R (R Z2642 u113 113) u119 119) u123 123),(R (R Z4041 u48 48) u112 112)⟩,⟨Z460,Z1446,Z3071,Z460⟩,⟨Z722,(R u98 Z1837 98),Z3546,Z722⟩,⟨Z1023,(R u98 Z2154 98),Z3833,Z1023⟩⟩,⟨⟨Z306,(R u82 Z1325 82),Z2681,(R (R Z4137 u48 48) u112 112)⟩,⟨Z524,(R u62 (R u29 Z1510 29) 62),(R u62 (R Z3199 u61 61) 62),Z524⟩,⟨(R u80 Z811 80),(R u98 Z1932 98),Z3616,(R u80 Z811 80)⟩,⟨(R u82 Z1114 82),(R Z2196 u59 59),Z3879,(R u82 Z1114 82)⟩⟩,⟨⟨Z336,(R Z1391 u123 123),(R u62 (R u53 Z2761 53) 62),Z336⟩,⟨Z556,(R u80 Z1646 80),Z3327,Z556⟩,⟨Z924,(R (R Z2005 u111 111) u119 119),Z3688,Z924⟩,⟨(R (R Z1177 u95 95) u119 119),Z2257,Z3918,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1212,(R u63 Z2399 63),(R (R Z3972 u48 48) u112 112)⟩,⟨(R u1 Z417 1),Z1424,(R u57 Z2920 57),(R u1 Z417 1)⟩,⟨(R u29 Z630 29),(R Z1794 u97 97),Z3489,(R u29 Z630 29)⟩,⟨(R u18 Z971 18),(R u109 Z2091 109),Z3800,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u57 (R u29 Z1248 29) 57),Z2653,Z4067⟩,⟨Z501,(R (R (R u29 Z1470 29) u31 31) u61 61),(R Z3096 u59 59),Z501⟩,⟨(R (R Z747 u16 16) u31 31),Z1852,Z3577,(R (R Z747 u16 16) u31 31)⟩,⟨Z1052,(R u98 Z2163 98),Z3854,Z1052⟩⟩,⟨⟨Z314,Z1337,(R Z2696 u114 114),Z4163⟩,⟨Z531,Z1538,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z531⟩,⟨(R u80 Z820 80),(R u98 Z1944 98),Z3632,(R u80 Z820 80)⟩,⟨Z1126,Z2211,Z3883,Z1126⟩⟩,⟨⟨Z343,Z1395,Z2795,Z343⟩,⟨Z562,(R u34 Z1720 34),Z3335,Z562⟩,⟨Z936,(R (R Z2010 u111 111) u119 119),Z3722,Z936⟩,⟨Z1182,Z2269,Z3925,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1217,(R u57 (R u53 Z2499 53) 57),Z4017⟩,⟨(R u1 Z426 1),Z1429,(R (R (R u57 Z2935 57) u59 59) u61 61),(R u1 Z426 1)⟩,⟨(R u109 Z648 109),(R u34 Z1802 34),Z3498,(R u109 Z648 109)⟩,⟨(R u18 Z985 18),Z2117,Z3806,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1287 u81 81) u93 93) u121 121),Z2664,Z4075⟩,⟨Z512,(R u29 Z1501 29),(R (R Z3119 u123 123) u128 128),Z512⟩,⟨(R u80 Z752 80),(R u109 Z1880 109),Z3589,(R u80 Z752 80)⟩,⟨Z1076,Z2172,Z3861,Z1076⟩⟩,⟨⟨Z320,(R (R Z1363 u31 31) u59 59),(R (R (R u53 Z2721 53) u55 55) u61 61),Z320⟩,⟨Z544,Z1606,(R u63 Z3269 63),Z544⟩,⟨(R (R u80 Z829 80) u112 112),(R Z1979 u55 55),Z3651,(R (R u80 Z829 80) u112 112)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2222 u111 111) u123 123),Z3897,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z347,Z1401,Z2878,Z347⟩,⟨(R Z588 u16 16),(R u98 Z1739 98),Z3384,(R Z588 u16 16)⟩,⟨Z948,Z2021,Z3749,Z948⟩,⟨Z1188,(R u125 (R u109 Z2310 109) 125),Z3936,Z1188⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
