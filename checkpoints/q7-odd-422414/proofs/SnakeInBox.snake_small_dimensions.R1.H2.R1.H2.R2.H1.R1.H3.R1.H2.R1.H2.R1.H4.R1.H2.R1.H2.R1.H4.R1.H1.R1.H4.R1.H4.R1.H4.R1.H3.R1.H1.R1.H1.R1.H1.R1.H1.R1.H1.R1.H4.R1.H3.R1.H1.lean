import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2563551 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1071953480082866342) (lf 66526426882121) (lf 3162371)) (node (lf 10035389073414974177288) (lf 100617260679318) (lf 14967087321) (lf 3359063)) (node (lf 6107127819) (lf 126458200129735) (lf 131407546245291) (lf 1179664)) (node (lf 3825541159) (lf 50033618231379) (lf 134706483716275) (lf 128657491050586))) (node (node (lf 13355786375) (lf 63225610018867) (lf 136903762026649) (lf 3522841)) (node (lf 14161207443) (lf 833265998702641304) (lf 16242229475) (lf 3342691)) (node (lf 12684861595) (lf 1663051) (lf 68727060930637) (lf 128653061865496)) (node (lf 58827831877675) (lf 120410819158163) (lf 136905641320629) (lf 136355683172466))) (node (node (lf 2885804043) (lf 837769598330101906) (lf 121510733373595) (lf 3440943)) (node (lf 3691175955) (lf 103916399583387) (lf 8781695141208057757862) (lf 3285391)) (node (lf 10470228112) (lf 7315497035) (lf 16175194347) (lf 1425454)) (node (lf 1053937981860438154) (lf 7852466261) (lf 13872496542763149099064) (lf 1053937981860438154))) (node (node (lf 1171471) (lf 16443220149) (lf 14832853197) (lf 3350935)) (node (lf 1253401) (lf 851282596235411612) (lf 128108608430249) (lf 3506553)) (node (lf 100617059377319) (lf 183623811153990) (lf 132507192107217) (lf 136351925076026)) (node (lf 15906349229) (lf 1540279456911474710) (lf 14020102025498287898684) (lf 15906349229)))) (node (node (node (lf 9799024774) (lf 1450033) (lf 66526426767385) (lf 3326211)) (node (lf 1204243) (lf 66524279136297) (lf 1827033) (lf 3490135)) (node (lf 102814874558603) (lf 5973286983) (lf 131407411765419) (lf 128652524994576)) (node (lf 12416524455) (lf 63227623530515) (lf 134156727894194) (lf 138553095848026))) (node (node (lf 11208417415) (lf 63225610002451) (lf 136903761928345) (lf 3440927)) (node (lf 15944596496403) (lf 1116994424494424216) (lf 1612345848116297798) (lf 3506535)) (node (lf 8117414155484147122316) (lf 6107521035) (lf 132507057873101) (lf 138548666662936)) (node (lf 10994520702001000833034) (lf 133605092909203) (lf 139104933028053) (lf 10994520702001000833034))) (node (node (lf 5033517067) (lf 3825639475) (lf 999920078253867210) (lf 3277107)) (node (lf 5838921751) (lf 103366643761306) (lf 1908841) (lf 3539313)) (node (lf 1482925) (lf 14027432139) (lf 16040943791) (lf 126456051843126)) (node (lf 4094009387) (lf 14832804051) (lf 136905641107641) (lf 4094009387))) (node (node (lf 3154255887) (lf 1396146674501828646) (lf 139103053766861) (lf 3260741)) (node (lf 10330573028832560988168) (lf 1745097) (lf 136904835670185) (lf 3391869)) (node (lf 127005875314855) (lf 1712209) (lf 132507057660081) (lf 1884262)) (node (lf 26941189316623) (lf 119311441748167) (lf 139104127525053) (lf 26941189316623)))) (node (node (node (lf 2617368583) (lf 97318524493969) (lf 14564384969) (lf 3514795)) (node (lf 5570224147) (lf 11511025036863824265240) (lf 1777873) (lf 3473755)) (node (lf 120409073868939) (lf 14027399367) (lf 8781713157805590528170) (lf 138548129792016)) (node (lf 11879653513) (lf 63228026183699) (lf 68727597867123) (lf 136354877866086))) (node (node (lf 13745036271623) (lf 100617462112403) (lf 1558296054712647754) (lf 3178789)) (node (lf 954862087250813074) (lf 33539064422427) (lf 131407277777123) (lf 3391851)) (node (lf 19193348118) (lf 120410282221707) (lf 130307900154029) (lf 117658213859356)) (node (lf 129204361732267) (lf 1089988771796639890) (lf 1117027414004367540) (lf 129204361732267))) (node (node (lf 10403045515) (lf 7852171285) (lf 999919527894007962) (lf 3424567)) (node (lf 118207768879239) (lf 68723570860061) (lf 66527500754985) (lf 3506547)) (node (lf 56628003282983) (lf 14832771277) (lf 62129722695729) (lf 136351656640566)) (node (lf 11879686315) (lf 16443449557) (lf 136905573990584) (lf 11879686315))) (node (node (lf 385039) (lf 101717107957927) (lf 16980353229) (lf 3359055)) (node (lf 1269787) (lf 5839069255) (lf 1117024664621220008) (lf 3408255)) (node (lf 127005338427527) (lf 14027432081) (lf 1085498367650955440) (lf 2031736)) (node (lf 1360113478899384334) (lf 122609976533143) (lf 139104060407996) (lf 1360113478899384334)))) (node (node (node (lf 4765048839) (lf 132503030800529) (lf 119311441666201) (lf 3244301)) (node (lf 12013707411) (lf 136901614297257) (lf 194620672491619) (lf 3244381)) (node (lf 1286173) (lf 15638077641) (lf 1941613) (lf 1245208)) (node (lf 15637749897) (lf 120410953392339) (lf 13724936101522781667380) (lf 136355146301546))) (node (node (lf 92919001325703) (lf 102816619585683) (lf 1558295504352788506) (lf 3326245)) (node (lf 1677910023) (lf 1414163272302936090) (lf 131407143526567) (lf 3539307)) (node (lf 10537345169) (lf 128657491845258) (lf 139104127393965) (lf 131951865233436)) (node (lf 129205167055019) (lf 5973385299) (lf 70926621024345) (lf 129205167055019))) (node (node (lf 13624369291) (lf 12685090997) (lf 68725718605853) (lf 3391803)) (node (lf 819738705199775878) (lf 139100906021037) (lf 132506789404873) (lf 3252619)) (node (lf 56628003266567) (lf 8707854109071898132620) (lf 13577380161132188991568) (lf 119859250413626)) (node (lf 12685025453) (lf 1761367) (lf 68727329366077) (lf 12685025453))) (node (node (lf 95667176464522) (lf 101167352135846) (lf 9298154428528259072156) (lf 3490127)) (node (lf 50031738724379) (lf 6912794631) (lf 1630362445917470762) (lf 3539327)) (node (lf 1035923583082487942) (lf 132505178546321) (lf 1666395641519816754) (lf 128657222615126)) (node (lf 131403519221931) (lf 999917328870719638) (lf 1949918) (lf 131403519221931))))) (node (node (node (node (lf 1138823) (lf 1071953480082866318) (lf 48934106505241) (lf 3187075)) (node (lf 11879456911) (lf 1515577) (lf 14967087313) (lf 3408215)) (node (lf 6107389979) (lf 117661167575174) (lf 130307900334251) (lf 117657408552976)) (node (lf 7046832169) (lf 63227757764691) (lf 134706483585203) (lf 131956025983066))) (node (node (lf 10134610055) (lf 63225878454323) (lf 16711885001) (lf 3391773)) (node (lf 12013756563) (lf 1116994424628740264) (lf 16242262243) (lf 3408231)) (node (lf 14832345243) (lf 6107537483) (lf 68727060930605) (lf 131951596797976)) (node (lf 58827831894059) (lf 133604958691475) (lf 139104664576213) (lf 138555109113976))) (node (node (lf 5033287691) (lf 1089971177462849682) (lf 122610245066955) (lf 3457327)) (node (lf 5838659603) (lf 102816351084699) (lf 1044962122311188646) (lf 3375473)) (node (lf 160532187676712) (lf 6241787981) (lf 16175194343) (lf 1490998)) (node (lf 1053944578930204810) (lf 7852499029) (lf 13872528070709319761976) (lf 1053944578930204810))) (node (node (lf 25839664226311) (lf 1499191) (lf 16980353243) (lf 3547567)) (node (lf 48932092846103) (lf 1135011022027194524) (lf 136905372803273) (lf 3187075)) (node (lf 96218610196615) (lf 183623811153934) (lf 132507192074449) (lf 138550948364346)) (node (lf 15906218125) (lf 1540279456911376406) (lf 139104664527069) (lf 15906218125)))) (node (node (node (lf 1105927) (lf 62125695688721) (lf 14564384981) (lf 3350935)) (node (lf 3422724115) (lf 66524279136281) (lf 1827025) (lf 3539287)) (node (lf 120407060603019) (lf 7047028807) (lf 129207851638955) (lf 131951059927056)) (node (lf 11342766217) (lf 63228026216531) (lf 134156727763122) (lf 128658296356966))) (node (node (lf 13355901063) (lf 11289668611578937106450) (lf 9150562459341049888920) (lf 3473695)) (node (lf 46731190542357) (lf 1531963) (lf 1612345848116297766) (lf 3178857)) (node (lf 1812127759) (lf 58829979607051) (lf 132507057873069) (lf 100066027552796)) (node (lf 10994736881380184383498) (lf 133605361344659) (lf 139104933028021) (lf 10994736881380184383498))) (node (node (lf 10403029131) (lf 4094074931) (lf 8191345281055680184474) (lf 3309875)) (node (lf 100615582834835) (lf 846779546229620890) (lf 66528037642343) (lf 3391859)) (node (lf 12081004712) (lf 14832738507) (lf 16040911023) (lf 128655075131446)) (node (lf 7315234859) (lf 16443416787) (lf 136904835801273) (lf 7315234859))) (node (node (lf 122891) (lf 1396146674501828630) (lf 139103053766813) (lf 3293509)) (node (lf 12416393367) (lf 1745101) (lf 1117024664621465800) (lf 3416479)) (node (lf 127004935774343) (lf 7583965257) (lf 1085498367919587536) (lf 1917034)) (node (lf 25841409253391) (lf 119311441748119) (lf 139104597410012) (lf 25841409253391)))) (node (node (node (lf 4764852231) (lf 132503030849705) (lf 16711885015) (lf 3547567)) (node (lf 3422773267) (lf 101717107974297) (lf 122060556402896) (lf 3490139)) (node (lf 837755303000948874) (lf 14564270279) (lf 1071986469458493610) (lf 85772107743256)) (node (lf 15637815465) (lf 12470404365078758055954) (lf 66528306159669) (lf 138553901154406))) (node (node (lf 40133852274697) (lf 133602945179827) (lf 12765561280206010400794) (lf 3195173)) (node (lf 954862087519248530) (lf 32439015923739) (lf 128108608643271) (lf 3441003)) (node (lf 19193348110) (lf 129207314768011) (lf 139104396091597) (lf 119857237147676)) (node (lf 102815948431499) (lf 1089990970819895442) (lf 1135041812513849524) (lf 102815948431499))) (node (node (lf 11476787339) (lf 12416622771) (lf 1810525) (lf 3506487)) (node (lf 118209782161559) (lf 103916399665309) (lf 13282160193960348811304) (lf 3539315)) (node (lf 56628540153895) (lf 15906513101) (lf 70926084186193) (lf 138550679928886)) (node (lf 12684992683) (lf 16443482325) (lf 136904768684216) (lf 12684992683))) (node (node (lf 96216999387275) (lf 101717107957911) (lf 14832738461) (lf 3408207)) (node (lf 3959660571) (lf 6912811079) (lf 1925227) (lf 3441023)) (node (lf 127005875298439) (lf 132505178579089) (lf 1085497268139327664) (lf 2064508)) (node (lf 1360112928808026126) (lf 999917878962176198) (lf 1139544861982818492) (lf 1360112928808026126)))) (node (node (node (lf 79187223900077411688054791) (lf 1080961228892078224) (lf 136903762043033) (lf 3522833)) (node (lf 14161191059) (lf 136901614297241) (lf 194621209395299) (lf 3318163)) (node (lf 51131384569883) (lf 15638143177) (lf 68727060930667) (lf 117657945423896)) (node (lf 8560118009301034123400) (lf 133605092925651) (lf 13724936103172250435636) (lf 138554169589866))) (node (node (lf 110512261177481) (lf 133603213631667) (lf 122610379350227) (lf 3309863)) (node (lf 3691192343) (lf 1414162721943142426) (lf 127008828350631) (lf 3178861)) (node (lf 1286297) (lf 1679437) (lf 1080994218401956012) (lf 133051376877596)) (node (lf 129204361715851) (lf 6241820755) (lf 13872528070710125199448) (lf 129204361715851))) (node (node (lf 13624500363) (lf 12416622741) (lf 12839352759550854397980) (lf 3473723)) (node (lf 963853893275631750) (lf 139100906021021) (lf 132506789404841) (lf 3375481)) (node (lf 56628540137479) (lf 5436432399) (lf 13577380161132188991536) (lf 126456320278586)) (node (lf 11879686285) (lf 48934106587207) (lf 14020102025498824900700) (lf 11879686285))) (node (node (lf 95667176464518) (lf 101167352135830) (lf 1827035) (lf 3539279)) (node (lf 3959644179) (lf 127008023060679) (lf 1630362445917274154) (lf 85771570872336)) (node (lf 1035927981128999046) (lf 16174948497) (lf 1666395641519685682) (lf 131955757547606)) (node (lf 97318524477583) (lf 1777753) (lf 8658067577) (lf 97318524477583))))) (node (node (node (node (lf 1204359) (lf 1071953480082833550) (lf 66526426882073) (lf 3260675)) (node (lf 14027202705) (lf 31339772813337) (lf 1827037) (lf 3424599)) (node (lf 102814874558611) (lf 126457260597382) (lf 130307900137643) (lf 119856431841296)) (node (lf 7046897705) (lf 47834460741651) (lf 133605898215603) (lf 133055537627226))) (node (node (lf 11208351879) (lf 63225475784723) (lf 14564270233) (lf 3359007)) (node (lf 14161240211) (lf 1116994424628740248) (lf 1892455) (lf 3424615)) (node (lf 121508719730843) (lf 7181279307) (lf 13429788193594314162220) (lf 133051108442136)) (node (lf 58827026554891) (lf 133605361377491) (lf 139104664576181) (lf 58827026554891))) (node (node (lf 2885902347) (lf 1089973376486105234) (lf 122610245066907) (lf 3506479)) (node (lf 3691175943) (lf 103366643826858) (lf 1071984270166769830) (lf 3457393)) (node (lf 1417385) (lf 7315529805) (lf 16175194287) (lf 117659958689846)) (node (lf 1417261) (lf 7852433429) (lf 136905641238745) (lf 1417261))) (node (node (lf 3154255887) (lf 31339772698647) (lf 14832853149) (lf 3178821)) (node (lf 10330573011789929414664) (lf 178126521466952) (lf 136905372803241) (lf 3219847)) (node (lf 127005338443943) (lf 183623811121166) (lf 132507057856721) (lf 1753174)) (node (lf 8707709976289488486540) (lf 1540278906820018198) (lf 139104664527037) (lf 8707709976289488486540)))) (node (node (node (lf 4764803079) (lf 97318524526737) (lf 136903762043093) (lf 3449251)) (node (lf 1812127763) (lf 66524279119897) (lf 1810649) (lf 3391835)) (node (lf 120409073885339) (lf 5973352521) (lf 1071986469458690250) (lf 133050571571216)) (node (lf 15637749927) (lf 50033618214931) (lf 133605831098546) (lf 131956831289446))) (node (node (lf 13356032135) (lf 11289920815357093109778) (lf 1794139) (lf 3490079)) (node (lf 10182981059645553156114) (lf 33539064487979) (lf 1612345848116068390) (lf 3309929)) (node (lf 157231907782670) (lf 12175328519691929477130) (lf 139104127639757) (lf 102265050841116)) (node (lf 102816082665643) (lf 1089990970954121427) (lf 139104664330421) (lf 102816082665643))) (node (node (lf 11476770955) (lf 3557187605) (lf 999920078253867162) (lf 3359031)) (node (lf 118207768879251) (lf 102816283967642) (lf 62129454243881) (lf 3424627)) (node (lf 1368103) (lf 15906480331) (lf 1080995317913796782) (lf 131953610063926)) (node (lf 7315267629) (lf 14295916693) (lf 136905574121688) (lf 7315267629))) (node (node (lf 3154239495) (lf 1396146674501730326) (lf 16980353237) (lf 3342661)) (node (lf 14563877015) (lf 14228750536) (lf 1080992019110232232) (lf 3359103)) (node (lf 100617059360903) (lf 7583965201) (lf 1085498367919587504) (lf 1966192)) (node (lf 1360113478899417126) (lf 119311441649815) (lf 139104597409980) (lf 1360113478899417126)))) (node (node (node (lf 2617434119) (lf 132503030849681) (lf 14564384921) (lf 3383707)) (node (lf 5570256915) (lf 136901614297269) (lf 1859683) (lf 3539291)) (node (lf 981870491076804746) (lf 15638012103) (lf 1062978719843958954) (lf 100065759117336)) (node (lf 12416524425) (lf 12470512451469814947858) (lf 68727329415253) (lf 131957099724906))) (node (node (lf 92918464454791) (lf 133603213615283) (lf 1558296054712647706) (lf 3227941)) (node (lf 1237015) (lf 1414163272303001642) (lf 131407277777095) (lf 3457387)) (node (lf 19193315342) (lf 119860459298954) (lf 139104396091565) (lf 126454307012636)) (node (lf 129205167038635) (lf 1089990970954113170) (lf 1135043461982617780) (lf 129205167038635))) (node (node (lf 13624270987) (lf 12685058227) (lf 68725718605909) (lf 3522871)) (node (lf 118209782145171) (lf 139100906021045) (lf 13282196226605859799080) (lf 3277173)) (node (lf 30239724199943) (lf 15906611405) (lf 70926084153425) (lf 1523770)) (node (lf 11611234445) (lf 16443416725) (lf 2072701) (lf 11611234445))) (node (node (lf 96216999387271) (lf 101717107859607) (lf 16980353181) (lf 3440975)) (node (lf 6107144219) (lf 6912925767) (lf 59930564976683) (lf 3473791)) (node (lf 819750800968704134) (lf 16174948553) (lf 1990771) (lf 119861129461846)) (node (lf 97318524510375) (lf 999917878962176150) (lf 3129472) (lf 97318524510375)))) (node (node (node (lf 10134560903) (lf 1466419) (lf 16711885013) (lf 3277077)) (node (lf 10403111059) (lf 136901614280857) (lf 133606435250403) (lf 3514795)) (node (lf 10478164998020038606868) (lf 15638012041) (lf 62129722712141) (lf 119856968712216)) (node (lf 1400875) (lf 118211795902611) (lf 139104933028083) (lf 136355548954736))) (node (node (lf 1138699) (lf 133602945163411) (lf 121510733439179) (lf 3309867)) (node (lf 5838675991) (lf 103916399648939) (lf 1071984270166999238) (lf 3244397)) (node (lf 1286289) (lf 5436448843) (lf 1135037413930401964) (lf 136349911810076)) (node (lf 129205167022219) (lf 7852433491) (lf 13872528070710125199416) (lf 129205167022219))) (node (node (lf 9887797121271134789642) (lf 16443187381) (lf 12839492372788570325020) (lf 3506491)) (node (lf 963870386017198226) (lf 139100905971869) (lf 136904835915977) (lf 3424633)) (node (lf 10847144907794660253702) (lf 5436399631) (lf 13577380161132188794928) (lf 128655343566906)) (node (lf 15906250925) (lf 47834326425623) (lf 14020102025498824900668) (lf 15906250925))) (node (node (lf 44533509398543) (lf 828762948696850582) (lf 1827031) (lf 3162451)) (node (lf 6107127827) (lf 118210990497927) (lf 1630361895557480490) (lf 100065222246416)) (node (lf 1384489) (lf 1080978823225868432) (lf 1666395090623021106) (lf 138552827412566)) (node (lf 131403384971431) (lf 66526426882133) (lf 8658067569) (lf 131403384971431))))) (node (node (node (node (lf 1204363) (lf 1071952929991475342) (lf 66526426865689) (lf 3293443)) (node (lf 7674638247921714299016) (lf 66524279136309) (lf 14967054545) (lf 3473751)) (node (lf 120407060603027) (lf 1646665) (lf 131407411962027) (lf 126453501706256)) (node (lf 11879653543) (lf 63228026200147) (lf 134156727894226) (lf 136354072559706))) (node (node (lf 13355835527) (lf 63225878470707) (lf 16711884953) (lf 3408159)) (node (lf 14161436819) (lf 1116994424628641944) (lf 57731273252903) (lf 3457383)) (node (lf 14832607389) (lf 7181393995) (lf 139104396091627) (lf 136349643374616)) (node (lf 58827831861259) (lf 120410953375891) (lf 134706483601589) (lf 58827831861259))) (node (node (lf 5033385995) (lf 1482805) (lf 120410684874907) (lf 3522863)) (node (lf 5838659591) (lf 103366643826842) (lf 1071983720075411622) (lf 3482023)) (node (lf 1482921) (lf 7315628109) (lf 16040943847) (lf 119858981978166)) (node (lf 3288703019) (lf 14564368595) (lf 136905641238713) (lf 3288703019))) (node (node (lf 139279) (lf 30239992635415) (lf 139103053766869) (lf 3227973)) (node (lf 10330573028832560988180) (lf 1679561) (lf 132506789159081) (lf 3375485)) (node (lf 100616656707719) (lf 183623408467982) (lf 132507057856689) (lf 1785946)) (node (lf 1433647) (lf 122610110882003) (lf 139104664395965) (lf 1433647)))) (node (node (node (lf 1543626759) (lf 132503030849709) (lf 119311441764505) (lf 3482023)) (node (lf 3422740499) (lf 66524279021593) (lf 1810641) (lf 3440987)) (node (lf 120409073868947) (lf 7047159881) (lf 1071986469458690218) (lf 136349106503696)) (node (lf 12416589993) (lf 63227757748243) (lf 2007157) (lf 133056342933606))) (node (node (lf 7305658333200028598407) (lf 102816619602099) (lf 50033349713947) (lf 3522847)) (node (lf 810733705035423890) (lf 33539064487963) (lf 1612345298024710182) (lf 3342697)) (node (lf 157231907782670) (lf 129207314784459) (lf 139104127639725) (lf 1277980)) (node (lf 96218878664843) (lf 981902380739747986) (lf 1135043461982863540) (lf 96218878664843))) (node (node (lf 13624254603) (lf 4094107701) (lf 999920078253801626) (lf 3408183)) (node (lf 100615582834823) (lf 1548349) (lf 66527500755017) (lf 3473779)) (node (lf 30239724216359) (lf 13758980237) (lf 1974385) (lf 133053121708086)) (node (lf 7315365933) (lf 14832836821) (lf 136905574121656) (lf 7315365933))) (node (node (lf 122887) (lf 1396146124410372118) (lf 14832803997) (lf 3342667)) (node (lf 7969822186296669536392) (lf 1630279) (lf 1117020816129196200) (lf 3383707)) (node (lf 127005875364007) (lf 16174948557) (lf 1085498367919390896) (lf 1982578)) (node (lf 1360113478899417102) (lf 118211661586583) (lf 139104597278908) (lf 1360113478899417102)))) (node (node (node (lf 4764917767) (lf 132503030833297) (lf 136903762043081) (lf 3522823)) (node (lf 5570453523) (lf 101717107875993) (lf 63229100089443) (lf 3178845)) (node (lf 981886983751221386) (lf 14564335817) (lf 1071985919098699946) (lf 102264782405656)) (node (lf 15637881001) (lf 12470512453668838203410) (lf 68727329415221) (lf 133056611369066))) (node (node (lf 110510650499207) (lf 133602810945683) (lf 1558296054712582170) (lf 3309861)) (node (lf 1677910035) (lf 1414163272303001626) (lf 128108608413863) (lf 3506539)) (node (lf 157231907782670) (lf 128656552321162) (lf 132507057627309) (lf 128653330300956)) (node (lf 102816082649227) (lf 1744981) (lf 2039929) (lf 102816082649227))) (node (node (lf 11476885643) (lf 16443154611) (lf 68725718605901) (lf 3211577)) (node (lf 118209782145159) (lf 103916399599773) (lf 136905372803303) (lf 3342709)) (node (lf 56628540203047) (lf 15906480269) (lf 70926083956785) (lf 117660227125306)) (node (lf 15906218155) (lf 9003002018649834406036) (lf 70926889492573) (lf 15906218155))) (node (node (lf 79174434898054) (lf 100617327796375) (lf 139103053652125) (lf 3457359)) (node (lf 50029725442067) (lf 5839052807) (lf 1630362445917470794) (lf 3506559)) (node (lf 1035927981531660455) (lf 14027399313) (lf 1666395641519816786) (lf 126458199326806)) (node (lf 97318524510351) (lf 999917878962077846) (lf 1958111) (lf 97318524510351)))) (node (node (node (lf 11208302727) (lf 32439284441139) (lf 14564368537) (lf 3490073)) (node (lf 12013723795) (lf 136901614182553) (lf 15705358563) (lf 3309923)) (node (lf 10537361557) (lf 8560262142083443769480) (lf 68726792478797) (lf 126454038577176)) (node (lf 58827026571307) (lf 133605361361107) (lf 136905641320661) (lf 138554572243056))) (node (node (lf 1812062219) (lf 133603213598867) (lf 121510733439131) (lf 3408175)) (node (lf 47832447000599) (lf 103916399648923) (lf 1071984270166999206) (lf 3342701)) (node (lf 1253521) (lf 6241755211) (lf 1135039063399170220) (lf 138548935098396)) (node (lf 837765199746654346) (lf 6241853525) (lf 13872528070710125068344) (lf 837765199746654346))) (node (node (lf 918828892453707914) (lf 12685058197) (lf 14832853205) (lf 3522875)) (node (lf 963870386017198214) (lf 139100905906333) (lf 136904835915945) (lf 3449251)) (node (lf 10847144912192706764806) (lf 5033746447) (lf 13577380161131920359472) (lf 131953878499386)) (node (lf 12684992653) (lf 1540279456911474758) (lf 14020102025498824769596) (lf 12684992653))) (node (node (lf 10035244958226898321416) (lf 101167352037526) (lf 14967070935) (lf 3342675)) (node (lf 3959644171) (lf 127008023044231) (lf 131407546245323) (lf 102264245534736)) (node (lf 3288670247) (lf 1728595) (lf 134706483716307) (lf 126458467762266)) (node (lf 792729753094504590) (lf 48934106603545) (lf 8658034801) (lf 792729753094504590))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d023d2c3a507e5 0x18923d3c7010416 0x40c09846258dde 0x1eae04e82c68f53) (w 0x12f236ec6df0db9 0x106417647ad893a 0x1ebe26585ba8833 0x18443d8c6f70be9)) (q (w 0x4d43dac62d0f67 0x185437685f48f6f 0x18da3dcc6db0c2b 0xb940a1866b0d36) (w 0x1ef63dc85be8f77 0x12bc3dfc60f0d4d 0x1f0e0c4827a8f83 0x1ee43d747c58502))) (q (q (w 0x1f260c684f08f8f 0x1b0a3e5c3a50891 0x157c37687cd8dde 0x184c31746ed8bea) (w 0x1be408181330c5f 0x6e410347cf8bea 0x1f4e11d827a8fa3 0x1f56067816d04fd)) (q (w 0xb123ebc0f10591 0x1b1c31547d98476 0x3441fb47db8c86 0x1f7e08181328fbb) (w 0x223f0c1a303dd 0x9742da47e3847e 0xc4418b83f68fcb 0x80c02a85128fcf)))) (q (q (q (w 0x1fa60d8820f0a56 0x9023f5c7db0265 0x75c2f647ed84a6 0x19040f847ef83a6) (w 0x1d9c23187728fe3 0x1fd6293856a8fe7 0x18ac307864303e1 0x1b6433347f7826a)) (q (w 0x116e22d82e50d32 0x17e23fcc16f097d 0x149c28647fb8a82 0x1dcc16d87548ffb) (w 0x200636386768fff 0x191433cc69d0cf1 0x183630686508c8b 0x22085c10b0011))) (q (q (w 0x1972328c1050212 0x1bac32c465d8c22 0x1a4a402c6271007 0x1bcc2fa465d8cba) (w 0x11c423682ec8de7 0x103e2078418900f 0x193220cc60f0c85 0x1844329464d8dde)) (q (w 0x1a12404c62d04da 0x2036314880b8dbe 0x1bbc340480f87c6 0x183431446818db6) (w 0x16c41a985ea9023 0x184c364481385da 0x1ed409646c98abe 0x190c36386f4902b))))) (q (q (q (q (w 0x205e0f886438bea 0x19d240cc6130c8d 0x5bc140481b9016 0x207e23482ec903b) (w 0x18b2410c6eb0dd1 0x6340a546118c22 0x209633282e49047 0x182e0a1860b0c71)) (q (w 0x81a31cc47b0bf1 0x9c4004882780a2 0x6b416482c50146 0x20ae2ce85d09053) (w 0x208a416c47d0bf1 0x208e2e885d30b42 0x20be16380570589 0x144a418c3a707e9))) (q (q (w 0x16742c448338372 0x20de10e82c6906b 0x19c241cc49d0a1d 0x1bac34646ef8dde) (w 0x163241ec6831077 0x17ec3b8483f893a 0x210e2a585f89083 0x4b6345862f0259)) (q (w 0x1dc2422c59d0b99 0x200431548478bfe 0x1a1a425c3651093 0x203c09a484d8f7e) (w 0x214636f8674909f 0x214e0b7854b0989 0x1dba42ac16f040d 0x12b242bc7670716)))) (q (q (q (w 0x209c16448598996 0x15aa413c5f7036e 0xc64277485b8a6e 0x1bda42ec56f0ada) (w 0x18b631686f78d3a 0x217e18b831b0ae1 0x144a307c60f0d89 0xae2430c1d303c2)) (q (w 0xa92431c2d10346 0x1b32152c2a7028e 0xd4c29e42a78dbe 0x65c366c5710ada) (w 0x5de0c4817690cb 0x1b2c327c6eb0c9d 0x94c12c82c690cf 0xb340e981c090d3))) (q (q (w 0x1b8c300486b858e 0x50c000863110db 0x21c60cf81a510df 0x7ca439c6eb0d95) (w 0x1bac35148758346 0x180400046a38d96 0x16442bd46018c06 0x1b2e0e881c28c07)) (q (w 0x197a31fc6eb0c7d 0x16442ef46138c26 0x15c02c85168cbf 0x14c02a851690ef) (w 0x21ee293850e90f3 0x157c338c7cd0ce1 0x21f62c785ea8f9b 0x207a43fc5270bd5)))))) (q (q (q (q (q (w 0xf442d8481f88ce 0x220e12b85ee9103 0x21f62bb851910f9 0x1132442c43f0591) (w 0x1b1c35a4887821e 0x17aa32dc65b1113 0x80a445c5f104c2 0xada446c1d303b2)) (q (w 0x68c27d488f844e 0x13ec32d82b89123 0x1bac358465b8346 0x22561e583b09127) (w 0x9a231fc63f0d61 0xf4c2f846b182ae 0x19f6371867c912f 0x1dc22f0c51b0bc1))) (q (q (w 0x17c43b946e38516 0x226e1d284509133 0xfd244ec51b0ab9 0x1b7c352489f891a) (w 0x1f0e3e181789143 0xbb2451c461089d 0x118422448a588c2 0x22a6168872e914f)) (q (w 0xfda455c3cf05d9 0x227c22648ad805a 0x16442e68770913f 0xd2c22648af8b1e) (w 0x15bc0c984ee9163 0x104417648b38ad6 0xc4417648b58816 0x22de24983f70692)))) (q (q (q (w 0x22e617683cf0899 0x1a3245dc42305d9 0x514154464f8c9e 0x22fe0d18754917b) (w 0x16ca460c3c905d9 0x230e2e685d304ba 0x16fa462c45f1149 0x22843f848c7880a)) (q (w 0x1daa3f8c1570956 0x13da464c769092e 0x94c150487d90fa 0x17440cb84ec9197) (w 0x222427d48cd8b9a 0x234620c81ee919f 0xa02323c6c90c8d 0x21b433246c98f86))) (q (q (w 0x127a332c2e50002 0x16d2436c54b0a92 0x23562f388d384c2 0xa0246bc37505d9) (w 0x8ec16648d98476 0x23761e885ea91b7 0xc0a46fc3c70891 0xe941fa48e18626)) (q (w 0x103e20787dc91c7 0x17ba472c3d30b0d 0x105c2e648e788c6 0x65c2e848e989d2) (w 0x151c41c48eb8b9a 0x23b606b80089073 0x22c422848ef81aa 0x28c15f81129163))))) (q (q (q (q (w 0x23ce05e813091e3 0x9ea47ac23b0b19 0x1bac31348f78462 0x23ee2c887bc91f3) (w 0x10c447ec83b0de1 0x193c13548ff8bea 0x193e1c58227086a 0x240619183290cc9)) (q (w 0xfd2481c49d0b0d 0x16419b49058826 0x4d2483c44d0892 0x52a408c26b1022) (w 0x23ac2f5825903c2 0x160c2d849098ba2 0x4f41be490b84ae 0x243617582e90926))) (q (q (w 0x15f2487c3550a79 0x13da159c4fd0566 0x135c2b849118a36 0x23e647c868c9227) (w 0x245608184370f52 0xe061c683810cc9 0x1b1c37ac6f50be9 0x109420f82ec922f)) (q (w 0x109620e88ba883f 0x10da45dc36f11ad 0x243a46bc32701ea 0x24662b8856b03ba) (w 0x1ad635a86c70d21 0x246e12b82610589 0x4ca48ec0f30261 0x1c4316c5f50c5a)))) (q (q (q (w 0x248611d8588923f 0x4c2491c47d075d 0x212409a47b58f6a 0x19c3db492586c6) (w 0x24a6141826a924f 0x24ae1f0880d0269 0x236a407c80f0261 0x136c25f492d837a)) (q (w 0x5e2498c169125f 0x1bc42fa4933830e 0x1ba449bc6eb126b 0x1ed249cc5dd0dd3) (w 0x24f605a893b8206 0x1a2249fc0610f6d 0xf8c37bc5f50dee 0x75c0df494185ea))) (q (q (w 0x59c14b827e9287 0x251e37485da928b 0x24ba336c66d05c9 0x5ae0a5853f02d6) (w 0x1a223d9c7b30d25 0x1c0df46898d3a 0x25261b48360925f 0x17d415d86130df1)) (q (w 0x195633186548577 0x252e2fa826b0df2 0x25361f9802b07e9 0x253e1f186c70d0d) (w 0x4c24a8c035010d 0x1a1634286df0c52 0x1b7e4a6830507e5 0x2332362c9170d89))))))) (q (q (q (q (q (q (w 0x104c24949538826 0x255e014817892ab 0x1a9a4acc27904f6 0x51c4ab46a7929e) (w 0x1f942da827904f6 0x255e0648130929f 0x256e1aa83530925 0x1ee42e1495d85da)) (q (w 0x257e26584a88b87 0x9ea4b0c18f04fd 0xac14049638142 0x6242e94965898e) (w 0x25a626f84bf12cf 0x16224b5c169097d 0x17e24b6c5a10466 0x199c172496f8a8e))) (q (q (w 0x25c6064826a8ccf 0x25ce25f802d0605 0x1f242634975897a 0x40c15c47c9897a) (w 0x196649b865892ef 0x98416349378572 0x25ee15e824092f3 0x17324bec4d70b99)) (q (w 0x16742f5497f8796 0x11f420986de9303 0x229e19788a69307 0x174c4c2c18d09d9) (w 0x26260818436930f 0x161a335c66b05c9 0x95c2da498b892a 0x17424c6c5870b1a)))) (q (q (q (w 0x18ac099498f8912 0xd94363c6770d8e 0x1a74349499180ce 0x264e08884508d27) (w 0x22ca33bc9170ced 0x196415b49178a82 0x265620586de8cb3 0x143c286805b0669)) (q (w 0x1a9642886a4932f 0x168c428c46d0bd5 0x17d447e84349333 0x17aa4cdc0f911fb) (w 0x135c2b5499d900e 0x1a3407a8434933f 0x1a362fa86f10dd6 0xd92378c0670265))) (q (q (w 0xa413c49a185de 0x11fc44d49a384f6 0x23561e988d49137 0x1eba4aac47d12a9) (w 0x33c4a247af8bfe 0x1fa62a287e8928b 0x2486c46f1219 0x182400046078c0e)) (q (w 0x630280008c13 0x50a00dc6170035 0x18cc0a146058c62 0x18c631a81428c2f) (w 0xb920a1c6370285 0x1be42fa42e58cd2 0x188e37586228beb 0x186a30fc69d0c3d))))) (q (q (q (q (w 0x198c310461b8cc6 0x6e331801a8c43 0x18c230bc6e50c2d 0x1b6433346318db2) (w 0x636080008c67 0x181a172c6c105c9 0x1a6c33546078d36 0x182633086088c6b)) (q (w 0x12a231bc3cb1215 0x4ac1b34661909a 0x202c400843907ca 0x24d437986f51076) (w 0x199e2d0814a8cc7 0x1ea2334c83b0ce5 0x9cc3f6466b8c5e 0x7e00f81788d37))) (q (q (w 0x40c0bcc3270871 0x1b0619388fe8d3b 0x1b661d780a70b11 0x702372c3550add) (w 0x29443546eb80ae 0x1b142ae46f9800e 0x213647c81328abb 0x9fa325c6070c95)) (q (w 0x1a041f048ff829a 0xbd41ef46818b7e 0x269605e83e09217 0xd9a4d3c0670269) (w 0x3d44ab49a99036 0x26b629988b29357 0x1632472c3c911c9 0xd9a4d7c5890796)))) (q (q (q (w 0x150c2fc49b18d8e 0x15c40ee853c9367 0x78429d49b58ad6 0x214642889b78bde) (w 0x19924dcc59f12f9 0x235a4ddc2f705e2 0xdfc4c549bd88b2 0x26fe3d988d69317)) (q (w 0x24924e0c0a1075d 0x2ec49d492580ce 0x2716304867e9387 0xd8a4e3c37f0b15) (w 0x1b1c1b149c980ce 0x272e033836d0d8f 0x24624e6c0f511e5 0x61c13c49cf89ae))) (q (q (w 0x274e1bf844c93a3 0x25541d283490891 0xfe24eac46108f6 0x10744dc49d785fe) (w 0x15dc153867493b3 0x27761c8890093b7 0x1a024efc83d07c1 0xe2c3464681817e)) (q (w 0x10c434986a88d1b 0x278619382f50952 0x17ba4f1c8f90869 0xb6c2f749e58796) (w 0x27a60eb853e93cf 0x2d41fb49eb8a2e 0x27be012800893db 0x2402145c28b0d01)))))) (q (q (q (q (q (w 0x163c2bb468185e2 0x101405e892a93e3 0x27ce07a862c9257 0x19c31649f580ce) (w 0x13dc44486868c5b 0xc9c17a849707be 0x27400449f78716 0x27ee1fa894d13f3)) (q (w 0x241c4bfc56312fd 0x27fe12c814a93fb 0x16a44dbc9b70bd5 0x280e26b89749403) (w 0x10d2502c2f50951 0x17c2503c0f508b2 0x9842d84a0984c2 0x20de07888369417))) (q (q (w 0xfe2506c2a70d1d 0x282c2f84a0f804e 0xd2c2864a0b8bd6 0x182e30586be9423) (w 0x282c35fc3cf11b9 0x176e28d85da91bb 0xfdc1f980a10765 0x285612b82c69427)) (q (w 0x12f250bc4db0ad5 0xc442b54a1985f6 0xc642b64a1b862a 0xbfc3ee4a1d8ade) (w 0x1eb62a387ac8fbb 0x143250fc49d1319 0x288e2a38a21893a 0x28962d1839b0b0d)))) (q (q (q (w 0x9fa513c5a50b11 0xcfc1b04a2982d2 0xd3419b433f8686 0x14a4197850c8687) (w 0x1fd62a087f49457 0xfda4ebc0d713ad 0xbec1f94a2d85de 0x28c623f85f8945f)) (q (w 0x113a519c5910bb5 0x12fa51ac1110666 0xb1a51bc4c7062a 0xd2c4cb4a39821a) (w 0xfda51dc49d1442 0x9541214a3d85fe 0x290616682c9147f 0x1fd250dca1b07e5))) (q (q (w 0x286c521c3170636 0x17b250dc5410a4e 0x4241644a458afe 0x265a524c1bd148f) (w 0x2941d84a45948a 0xcbc4538a4b889e 0x293623d82eb08c2 0xec437cc0a70df1)) (q (w 0xba41888a12949f 0xba417d8a1294a3 0x150c26c89b494a7 0xc8422749b585ce) (w 0x295e05a87b694ab 0x113a52cc5331415 0x1c0528a5b866e 0x1ef252ec9070762))))) (q (q (q (q (w 0x13642504a5f8b1e 0x149c2a087f5132e 0x298e11d827894c3 0x27a2532c84906c5) (w 0x27a6286851706aa 0x5d2533c2fd07ed 0x14cc2f54a69805a 0xdfc190887c94d7)) (q (w 0x12f243ec44d089e 0x912534c4bf14d2 0x29b6140827f04a6 0xfda4e7c543139d) (w 0xf92537c2fb082e 0xbb2538c38f0186 0x10341764a7389c6 0x137450c440d882e))) (q (q (w 0x29d606b8a3c9433 0x29de25e831312e9 0x1086214842105d9 0x230a53cc3d31185) (w 0x1b7a53dc2e909c6 0x14a42b54a7d9182 0x2a060c7814a94ff 0x17c2525ca4b0891)) (q (w 0x1132541c52f10c2 0x9d40ba4107820e 0xfdc26180290312 0x16ac14a85ce950b) (w 0x2a26303863a950f 0x2a2e17d8a850ba5 0x2a3629782d90be1 0x2a3e2d582d50bdd)))) (q (q (q (w 0xb1416480a30485 0x2a4e2a384a09523 0x2a5617483191185 0x2a5e37982a70aed) (w 0xb1a54cc2950ba1 0x16ca54dc2d3045e 0x3c43da4a9d84c2 0x14bc16f85f0953f)) (q (w 0x2a8e14c85d29543 0xdac4804aa589be 0xd241a5895486d7 0x13b40a385b2954f) (w 0x2aae45d87f49553 0x15c21c3c38713b9 0xe2c48549dd86d2 0x29fe45d8a7e9217))) (q (q (w 0x15ba37bc6f71215 0x168454c4aad86d2 0x8ec0da82c4955f 0x2ace0f085ee9563) (w 0x112255ac0bb0261 0xb1a55bc355069a 0x8d42c54ab98476 0x1efc2544abb8b42)) (q (w 0x17e255ec687092a 0x14d42f64abf8a9a 0x1b6636c85869583 0x12a2561c23b12b1) (w 0x16a44664ac5892e 0x28041764ac785d2 0x2b2618c85cc9403 0x282a565c25712f1)))))))) (q (q (q (q (q (q (q (w 0x17ca566c2ed0a5a 0x54c25545f38c6e 0x32409a415389a2 0x22ae1a588aa959f) (w 0x2b461d480d507e9 0xe6c569c59f0b0d 0x290c35f82ec95ab 0x63c2b846bf8a4e)) (q (w 0x2b6606487a895af 0x1f8a56dc23f0599 0xd2c4604add9492 0x8ae324822a9183) (w 0xeca083c3ab020d 0x1a243684649878e 0x2b862c7857a95bf 0x174a52cc2eb14b1))) (q (q (w 0x14ea571c4df053e 0xe2c1f04ae585d6 0x2ba61c583de95cf 0xb1a575c4cb0abd) (w 0x20f41f24aed8fc6 0x197415c4aef8862 0x2b364038acc8cbb 0x17aa578c0f51395)) (q (w 0x21344de4af38a5a 0x213446b49bd81ea 0x17142f5484d81ea 0x17b257ac5330ad6) (w 0xf442d94af783ba 0x2bee07c843495f3 0x2257ec49d0f91 0xb2257fc0290142)))) (q (q (q (w 0x10541fb4b01836e 0x2c160dc82cc9607 0x145a583c0570011 0x3fc3044b09893a) (w 0x4043034b0b81f6 0x11bc1764b0d81fa 0x2c462498b0f88e6 0x2c4e16482550599)) (q (w 0x161a58ac10d0591 0x81258bc3d1078e 0x6e41644b1980ea 0x2c7624e8b169637) (w 0x81a452c3cf1149 0x1122365c2050d96 0x17ba58fc44f014a 0x2f44274b2185ba))) (q (q (w 0x107453f84249647 0x2c9e0b284be964b 0x242a4e0c3c71381 0xcd24d4c2f51352) (w 0x2ca628b850f069a 0x17c2595c23f058d 0x5ea596c1d903ba 0x12744f54b2f831a)) (q (w 0xc6c17649eb9442 0x8d42d085889443 0x262e4c589109663 0xb12599c1650401) (w 0x15ba59ac2c90146 0x3d40994b3783b2 0x2cee0a682069673 0x131a59ec81f0899))))) (q (q (q (q (w 0x29e42e64b3f829a 0x230c55488cc94f3 0x1a8e35185769553 0x9b25a0c2570485) (w 0x163c141857710ce 0x7c2433c5cd0ba6 0x22c445c46478c8e 0x2d0e12a82e29173)) (q (w 0x9dc1664b4583b2 0x192632483f6968f 0x9025a4c09f0011 0x2d2e2c6858704ae) (w 0xfd45a6c3130609 0xe942c64b4f87f2 0x161c12b858c96a3 0x9042c64b53874a))) (q (q (w 0x29025aac3a516a6 0x15142fc4b57836e 0x112e19b844a96b3 0x5d25adc16f04fd) (w 0x5d625e84c7031a 0x14325aec3550a7d 0x13ea4a1c5171286 0xbec176463f8c7e)) (q (w 0x5640a8886e96bf 0x2d86113857a82a3 0xfda0f6c81903d9 0x127a5b1c31b062a) (w 0x2d964d985f90a82 0x174447582590541 0x2a762f38a9c96cf 0xfe41fa80271699)))) (q (q (q (w 0x113c1aa8514969b 0x78429f4b69865e 0x28b61fd8a2c96d7 0x2db60128027098d) (w 0xfe41fa82fb1171 0x2dbe2ce85869173 0x2cf25b8c3c90761 0x119e174846713ca)) (q (w 0x4724f2c5390be1 0x15e207bc0f70152 0x16744904b73892e 0x2dde271856a96eb) (w 0x28863f68a210b9d 0xd2c12a897b0a29 0x25ee29685eb0bda 0x17b421e82bd0a29))) (q (q (w 0x17a44424b798bd6 0x145c2fb844e910b 0x13fc22185f896f7 0x17bc15f8b7a89ff) (w 0x10ec2f74885910a 0x221428082bd0bf2 0x173c3f68b7909fe 0xbb4206831b0db2)) (q (w 0x16242c380a712f6 0x17b221dcb170b3a 0x94c0a5852f05b2 0x10ec2e888eb0fda) (w 0x16742c48587014e 0x143c1a685168877 0x22161b689908a03 0xcbc2fc83e70db1)))))) (q (q (q (q (q (w 0x142658b85870a12 0x25ee1f3847b0db1 0x2de62c38b170bf2 0x1b625bdc2f506c9) (w 0xc6c17684131146 0xc040174b7d962e 0x2dfe213841301ba 0x7ca5c0c36d0abd)) (q (w 0x17dc5be46438c86 0xbb4161850916f2 0x13b40a38241162e 0x16242c380a70636) (w 0x2de603887b68a13 0x1b6240bc157102d 0x17dc5b48b7d8826 0x2c5c18d82ed0a02))) (q (q (w 0x2e0e58b8b7c96d3 0xf825c2c2f51645 0x18a440587650192 0x2e1438a4b878266) (w 0x1845c387450e92 0x242138b7f96fe 0x2e0c1d2843f146a 0x51c12083fb06fe)) (q (w 0x17dc2c48587014e 0x6644c280f10a02 0xbb428484ed16d2 0x228a284cb170636) (w 0x2dfa451c47b065e 0x1454298814b032a 0x28d407882c30012 0x1094452832f1146)))) (q (q (q (w 0x109c2fc854902ee 0xfec1bf842308f6 0x14242e787ed04a6 0x161c1d28589014e) (w 0x1426358874082ef 0x5de58b817716f9 0x2c5c2c3897b12dd 0x63c2e7417782ee)) (q (w 0xbb4274885f0a63 0x145c59881b50296 0x1b6451584431442 0x5dc3fd854107ce) (w 0x16242c380a7162e 0x1504295850e82ef 0xb2402c833487cf 0x143c0f085170887))) (q (q (w 0x6d428082ed073e 0x1fb447582530296 0x5dc2c480a70ba2 0x32440846b18b0e) (w 0x161c27f86d89023 0x13fc1d2844289ff 0x143c0f086b105d2 0x1fb40da85010a2e)) (q (w 0x23ac2e882530296 0x16242c380a702ee 0x1ac62fe855889ff 0x228e249812308f1) (w 0x25ee3f681e10592 0x79416b847912a9 0xba4173843b12f6 0x151c46683a50632))))) (q (q (q (q (w 0x52c3f681b507ce 0x29c47585d104a6 0x5dc2e685890b0e 0x14524bdc4ff0bee) (w 0x6d40ee81d90886 0x145402783348887 0xe94221897b03c6 0x13fc2a388cd05ce)) (q (w 0x52c3f681b507ce 0x29c47585d104a6 0x110e0bb85890b0e 0x25ee3c682f506cd) (w 0x124a510c43d0925 0x14540f082c9087e 0xc6422186d91442 0x17dc2a388cd05d2))) (q (q (w 0x52c0da83e709fe 0x23ac2e687ed04a6 0x161c05381770ba2 0x2dac16441778b12) (w 0x18f2221c5010a1e 0x5ea0d4c1a90c0e 0x5ee10181ff0a96 0x27ba27fc66906c5)) (q (w 0x19a6101820100a2 0x16c23f6c2c9166a 0x27be2f885ed07a6 0xa02510c1ad0295) (w 0x1f92515c16d019e 0x8025b4c589135e 0xc9c3b34b6b8a8a 0x94c13882a296fb)))) (q (q (q (w 0x28dc18142a38312 0x2e0e24e84c696ff 0x2e163b482f50ec9 0xb125c3c49d097d) (w 0x6241004b8984b2 0xf241d74b8b831e 0x225e44b85b0971b 0x7041aa85450a75)) (q (w 0x2e3e3f785ef0bda 0x1b2a559cab30bd5 0x143a5c8c2070362 0x2e4e2a481b10a5e) (w 0x2e560d6888d0591 0x2e225cbc5490bf1 0x225c2d74b8984a6 0x225e43685888b5f))) (q (q (w 0x217a5ccc8bb0ae1 0x17242c3485f8a86 0x149c2b64b9b87ea 0x2e7e1938360973b) (w 0x2e8622888b1066d 0xa025d1c8eb0541 0x15245944ba582da 0x2ea62a384c4974f)) (q (w 0x2eae4348243058d 0x2eb62a08543093d 0x1d225d7c59d0bd9 0xc8c1c04bb1892e) (w 0xd5429d4bb38652 0x2e9e0dc8ba6976b 0x271a3e8c5490fa1 0xba423c49c78b1e))))))) (q (q (q (q (q (q (w 0x2ed42f74bb785ce 0x11ec4914bb58bda 0xfd44a680d89247 0x2db40b882049773) (w 0x2ef603a81fe9777 0x2efe1b8837705d9 0x2f0601180290409 0x9fc13c8b490bee)) (q (w 0x2f160d883e69787 0x173c2e8831b1309 0xf441748986978f 0xb1a4c3cbc70b66) (w 0x95c130891b00ae 0x75c0ee82009793 0x14c0e14bcb8bee 0x5145c58bcd840a))) (q (q (w 0x156a5e7c18f0312 0x206c1b04bd18996 0xb6c58a4bd387be 0xba445d89b4962b) (w 0x2c0e23e8b02936b 0x28262938a0910fd 0x17c25eac4e30ae5 0x150c2b64bd7900e)) (q (w 0x11ec4834bd989ae 0x2186190886097b7 0x124a089c0590225 0x17dc5cc4bdd9176) (w 0x149c2f64bdf97ba 0x2f8e193843697c3 0x12a21bcc37905d9 0x1a8c25446a58d4a)))) (q (q (q (w 0x284c00283048d47 0x68c27c4be58766 0xc6c18987ac97cf 0x12fc0c9820497d3) (w 0x22e623f88b897d7 0x2fb61818005075d 0x902145c4050515 0x13641764bef84fe)) (q (w 0x114c2f84bf18a52 0x2fd626e82ec97e7 0x1f0624b87c10de9 0x1c5a577c38b15dd) (w 0x1c523b0c761080a 0x2bea5fbc751080a 0xbac1be4bf98716 0xc9c3cd4bfb85d2))) (q (q (w 0x2ffe12b827897fb 0x1b7a42ac54b10a9 0x802600c3f3062a 0x27c1224c0380a6) (w 0x812602c27f04f2 0x2b7c2be4c039806 0x81256fc38b15ce 0x174a603c193031a)) (q (w 0x2d22604c3f3062a 0x302e16382c9036e 0x2702452c4111149 0xf4c54e43eb87d6) (w 0x1e9623f87a49383 0x267a419c5491065 0x17f444e499f8a86 0x197e2fd865e913b))))) (q (q (q (q (w 0x2cca2f0c5fd0bc1 0x15045ce4a9d8a96 0x2e7606b8ba49667 0x3022528c31714a1) (w 0x15045924ba5882e 0x1f1e2ff87c6964b 0x29fa47dc5fb11f5 0xc03d4a7f8a82)) (q (w 0x1406f407980f2 0x11ec453407b81ba 0x37e2ff8a3281bb 0x2d5a453c54713d5) (w 0x151c51d49eb800e 0x28ee1738a609467 0x22da530c54715f9 0x75c29d48b788fa))) (q (q (w 0x26bc2da858895fb 0x283e0118a0e96af 0x2e62604c16d14d9 0x12744b94c0d842a) (w 0x125c25549738f5a 0xb425b8b2e981f 0x300c0eb81c2896f 0xb9c29e4b2f8402)) (q (w 0x30460a682048a7b 0x1e4a609c3490669 0xc141fb4c1585ea 0x3066011827e982f) (w 0x13ba60dc48b0bf1 0x5bc5e3453d8a7a 0x52c0d78008983b 0x13c20d7c233047a)))) (q (q (q (w 0x214a60fc4bf146e 0xa42610c4c905de 0x124a148c6170cae 0xba417583c906fa) (w 0x143402d81be8c2f 0xf5405841bf8a1e 0x143c280853e8163 0x1e3c26587a087ab)) (q (w 0x114c5fc87f28caf 0x2dfe5bf84c68f43 0xfd25fcc32709f9 0xc9c5324c238796) (w 0x11ec2274a65825e 0x309e1ab805e984b 0xb1a614c2710589 0xa3c3dd46eb8dd6))) (q (q (w 0x30ae069827a8f77 0x2da2616c5030ad9 0x11f44d94b698476 0x30c61c58576985f) (w 0x16be29a85af1581 0x22d2560c4630be1 0x61c5314c3388e6 0x30a40ff4ac39586)) (q (w 0x30d6117814a9853 0x1c3261bc3cb0b65 0x210c24f4c3986da 0x30f618c84ec9877) (w 0x2cd416480590229 0x310605e8ae6987f 0x2ee25fbcbf70e89 0x132c2de4c438b06)))))) (q (q (q (q (q (w 0x146c419874a988b 0x2942c64c478a32 0x312e1d285869893 0x12f2626c3a51299) (w 0x4342274c4f8a96 0x264e199899298a3 0x314e61a82d70591 0x31562a282150405)) (q (w 0x1452629cc530599 0xb32549c5131526 0xa413d4c57813a 0x9ea62cc23b14c6) (w 0x316e0148167186a 0x16c244ec36d1139 0x2b965da89ef15ca 0x110461f4c5d84ba))) (q (q (w 0x30660128c1898bf 0x318618c83170ba5 0x16ce11d822f0b65 0x145a631c16d040d) (w 0x152443c4c658a92 0x21cc2bc4c678fa2 0x2b940ee89ee98d3 0x31b60ee850e98d7)) (q (w 0xe2c4f04c6f87aa 0x14f629e86cc93c3 0x9ea638c32108a1 0x5bc13c4c7381aa) (w 0x9fc0b48c3498eb 0x1ba432f4c7784f6 0x271c2ef46e98bf6 0x185434986e7086a)))) (q (q (q (w 0xda41b245df8f62 0x19a60878668938f 0x31e62e78af90ba5 0x31ee5c48b8b0295) (w 0x31f614a82990295 0x248263fc2d5058d 0x19e41b3497992f2 0x16c44d4c818f62)) (q (w 0x21cc49a4c8380ae 0x1f3a643c57b190b 0x6b459a4c8980ce 0x323607987329917) (w 0x1f82647c1330fbe 0x18a231fc1a30c7e 0x173a648c579054e 0x125c3bf4c938b3a))) (q (q (w 0x32360818c8c992b 0x21ea48ac3271229 0x15143a0487b8a82 0x32405d871a992f) (w 0x326607a872c8e37 0x326e38b80bd0ead 0x1c6c38a80bd0e89 0x7bc3ed87de8e37)) (q (w 0x32760ab87f68e8b 0x327e0f7864506c5 0x17d23a2c0650e89 0x68c3a241ed83da) (w 0x11fc1d2889e8e8b 0xc5418d87a4913f 0xc4418b87a49943 0x1e942598c009947))))) (q (q (q (q (w 0x328417688ab11ca 0x11fc22688b11136 0x17f437a44b3874a 0x328603883669157) (w 0x3241364ca585ea 0x32a60798ab4994f 0x22655c3570a7d 0xa41308bc90f56)) (q (w 0x95c12e827904f6 0x1fde03887f6995b 0x4ca657c0710269 0xe2c5b04cb180e2) (w 0x32ce3d3876c96c3 0x162a65ac0070481 0x27c1fa4cb78476 0x21b428381c09973))) (q (q (w 0x22f60a488bc9977 0x81232ec65d086d 0x1940994cbd82c6 0x33060dc87ec997f) (w 0x2d5c57f81bd1235 0x8ec47a87d314c6 0x9fa3e9cb691242 0x2257fc173019e)) (q (w 0x28dc1764105820a 0x331644484f89987 0x1802663cb6d16fd 0x135c2e74cc981fe) (w 0x333621385d09997 0x22aa5f8cbf10add 0x52a455c51b198a 0x33461098ccf841e)))) (q (q (q (w 0xcbe294832f0a25 0x334e2c689af075d 0x22ea66ac14d04dd 0x5340ff4cd793b2) (w 0x336e062860099b3 0x235a599c4db1665 0x287440f4cdd91f2 0x3386299842499bf)) (q (w 0x220a2cdc3bd0b35 0x11ec226488384aa 0x33962718b9899c7 0x3112673c59d0bdd) (w 0x31409a4ce98bfe 0x12bc18584d499d7 0xd541764ced8956 0x332607d8cc899df))) (q (q (w 0x24a266dc0c119b5 0x166c2be4cf1816a 0x166e36b84990af2 0x90236bc49d0875) (w 0x1a842cd4cf3814e 0x1a862a0856e8b37 0x168c6614cf58a4e 0x130a661c547093a)) (q (w 0x7ba67bcba90946 0x12745bf47db8fb6 0x33ee10a856e99f3 0x33f60e881dd0a25) (w 0x15bc2b8853714e5 0x29cc1b9837894e7 0xde60d182b486e7 0x9e46018bc11691))))))))) (q (q (q (q (q (q (q (q (w 0x22aa67fc16f16b6 0x95c4c34d01892e 0x9642f64987978e 0x300c5e14bc784ba) (w 0x340e24b857c9787 0x224eec20913b9 0xc6c2e84d058196 0x2a1e54385ab09da)) (q (w 0x289a4b5c19712d5 0x14b46614d078466 0x182e30585249987 0xa6c26e84290ba5) (w 0x24d444984fc8853 0x33b63578cec9a13 0x342e12a825904f1 0x1f7a686c47b1365))) (q (q (w 0x139c1764d0f80e2 0x224619388909a23 0x343a689c1611809 0x15467e4d158c5e) (w 0x8b6325822c9a2f 0x1d0a325c067159d 0x5b45e14d19959e 0x291e0db8a469a37)) (q (w 0xb8a629c10918a5 0x347616382cd03a6 0xb2249fc93f0409 0x281a68fc1e103ae) (w 0x430e4d218f66 0x348e10287408c3b 0x1d02116c0930459 0xe2c47e4d2596f2)))) (q (q (q (w 0x34a65ca87409a4f 0x34ae2c1858502ed 0x1d02696c4e90ba5 0x3d437d4d2f923e) (w 0x2f265e4814a9a63 0x1d02699c4df0989 0x27042e84d3580e2 0x6b410682029a6f)) (q (w 0x34ee03881f29a73 0x1c6269ec07103dd 0xf6438d46e38dc6 0x35060da83e69a7f) (w 0x8126a1c0bd195d 0x8126a2c21102c2 0x17426a3c16112c2 0x1b626a4c5ab053a))) (q (q (w 0x23ac0a54d4b8b3a 0x20345734d4d8b3a 0x3546149814a9a9f 0xb126a9c27b052e) (w 0x14141a146eb8dd6 0x1a4380434380b6 0x355e05a8b789aab 0x1e0a6acc07106c9)) (q (w 0x1aea39cc73901ea 0xb4c50a4d5b8c02 0x1fae3f581ee85a7 0x28561648b350229) (w 0x354a6aec62f1671 0xa0c2e94d5f986a 0x271e17789c69ac3 0x30126b1c21d0cb1))))) (q (q (q (q (w 0x68c49b4d6582d2 0x35a61b483629acf 0x35ae3ba80c90e8d 0x4526b6c0fd0cc9) (w 0x143a6b7c003000a 0x35c62fb8d1f036a 0x35ce0a58c3518fd 0x52a56ecadd058d)) (q (w 0x13942e94d7584ae 0xb7c23b89e49aef 0x357c14b8c7688ef 0x35e611d8d529abf) (w 0x1742514c2971451 0x17dc66345b38b66 0x2ca62fb8b28998f 0x10d26bccab11af1))) (q (q (w 0x35da6bdc437070e 0xb740a54d77853e 0xe2c2be4d7d85be 0x7e0c5801e9aff) (w 0x17dc28781d3037d 0x161c67985888317 0x36063ff872e99e7 0x19926c1c2e714c1)) (q (w 0x14cc4cf4d858706 0x40419584389b0f 0x36260e8814a8657 0x55c6074d8b8326) (w 0x10be217857c9b1b 0x1a526c7c0f30265 0x1c459c4d5d9aba 0x2bc61938af09b23)))) (q (q (q (w 0x98612a82610b11 0x341613d89a31a09 0x1c4a6c9c0bd1239 0x32fc38147139a86) (w 0x36466c8873e997f 0x2f8a6cacd0b1809 0x36660998d9791f2 0x1f4a6cdc80d0f51)) (q (w 0x8c46c47d3893a 0xfe40168b4e9b3b 0x2c5c4c64d9f84fe 0xfe625d83f89b43) (w 0x12ee3b181030f11 0x35926d1c07103e1 0x3c46584d65828e 0x2bde57b8bb49b4b))) (q (q (w 0x2fca6d3c4cb0b85 0x95c1224bf38a5e 0x220461185b09b53 0xade08182b69847) (w 0xfb601583ed11c1 0x36ae39680f50eb1 0x2e0247bc0cb11ed 0x1ea43994dad8d8a)) (q (w 0x125c43e4daf923a 0x36ce28d89469b63 0x36d60b48193097d 0x1e0a6dbc6111b49) (w 0x78c61345e18bc2 0x78e0f18caa984f 0x32ca626c47f1899 0x150c4984cab83ce)))))) (q (q (q (q (q (w 0x2c262a38b089263 0x1fe2659c2631a7d 0x17dc6a347f98a96 0x346e2fb8d1a9a7f) (w 0x1eaa4b9c54712e5 0x8bc4bc47ab813e 0x31ee4368c7a92f3 0x2f4267fc54b19fd)) (q (w 0x17dc5e14bd18bfe 0x214623688509787 0x185a2d7c1490b5d 0xba46724617878e) (w 0x317e62f82c899cb 0x2a52428c5a310a1 0x85c1b94317862e 0xf241758a5a842f))) (q (q (w 0x19221b9cba10762 0x52a324ca0f004e 0x7440e04a0f83ae 0x1fc4ee808094b7) (w 0x20619a8a9280ff 0x266a3abc7610ead 0x19459c47618716 0x1c3638687850e76)) (q (w 0xf8c57382f50efd 0x277628d8bd09337 0xf5254ac36d16f5 0x101439043d583c2) (w 0x8e40044d478ef2 0x5bc2a58c1e9b73 0x33062a48cc09b77 0x1c7a000c0010455)))) (q (q (q (w 0x2172115c777080a 0x1524287453d8a7a 0x299607a8a649b7b 0x1e6a4f6c2ef13d9) (w 0x19c3884dbf892e 0x37060d882028e23 0xbb2689c1471a25 0x2d46574a2f945e)) (q (w 0x25664e889589b87 0x1c3a4e8cbcd0401 0x2014687470f80ce 0x371604e8c0a979b) (w 0x20c26e3c1611805 0x25e45ab483181aa 0x25e611d892d093e 0x1f0e11d87c311b1))) (q (q (w 0x372614080a714d9 0x372e16482d91ae5 0x35ce6e581b31ae5 0xb326e5cdb9058d) (w 0x1d9a6e6c1b90472 0x11ac2264dcf8716 0x1dac0bc87669ba3 0x295e0308a569ba7)) (q (w 0xecc17483c7182d 0x340e1c58d02982f 0x1da43b787c10ed5 0xf8c17a878e9bab) (w 0x24ec3aa478f95ce 0x305e60b8b4e9baf 0x371a4d6c9ad05d9 0x5841004dc78426))))) (q (q (q (q (w 0x1daa6ecc5450426 0x2c046e54ddb8ff6 0x36c66d8876a9603 0x258a66fc5e919bd) (w 0x36c43b74963814e 0x25e40044db18ed2 0x31260518c4892f3 0x36126eec49717f1)) (q (w 0x2da462c4d85871e 0x81c0c78a2096d3 0x143244c59840a 0xb9c296899c8c93) (w 0x37860db82cc9bbf 0x16326f1c59f12a5 0x11226f2c23d0752 0xd345254de78662))) (q (q (w 0x4a40a04de985d6 0x9d613a85d29bd7 0xcc61988111089d 0x241a6f6c3a7110d) (w 0x25ac6b24de79bce 0x1c04e844a9acb 0x37be05d826c8897 0xfca6f8c4970d45)) (q (w 0x23044f44df38796 0x2eda4f4c8e5131a 0x37d609d80eb1056 0x2b3445a83a501b9) (w 0xe7c4834df78816 0x2d7c3d24df985d6 0x23ac46585888f4b 0x135c53b4dfb8ba2)))) (q (q (q (w 0x26e41cd89829bfb 0xc441f949b98826 0x28fe51f82cc9bff 0x180a700c349066d) (w 0x160c0bb49d393a6 0x381629389969c07 0x1e7a703c6e30e85 0x2f8a704c5ff0bf6)) (q (w 0x17843c04e0b8f66 0x3836597856e8bc3 0x1c43b48c9d0e85 0x383e0698140993b) (w 0x38462fd85fd0f39 0x24ec3db80670e09 0x385608184349c27 0x384a70bc7a911f2))) (q (q (w 0x2d8c27180b51082 0x123c09e8919161e 0x2d41bf8e169c27 0x2d8c3c483f31c33) (w 0x24647098b0f062a 0x246623784531176 0x384e3a082150e01 0x197607c82d10cb9)) (q (w 0x177a64fc069193d 0x239423c4d639ac6 0x386e519849d06aa 0x323a07cc0f91ac5) (w 0x32340388863100a 0x1cf42fd8934900b 0x2f8c0d1883b0cba 0x358a32ec103064e))))))) (q (q (q (q (q (q (w 0x1cdc3cc82d10bf6 0x1a5232ec1030cba 0x1b7c1bf84351a2a 0x19744dc88bb139e) (w 0x1d042298bb70206 0x1cca32ec47d16b2 0x1d0432e8781100a 0x1fec3b9847d16b2)) (q (w 0x23e44c4465d88fa 0x1c43b583270fbe 0x24642a287410ece 0x11f43fd847d08a6) (w 0x16844be465d8cba 0x190e0ab8642900b 0x245a372c3510dc9 0x1b92431c35106aa))) (q (q (w 0x3e247cc34b19fa 0xbe448040f985a2 0x11cc5fa85cc922f 0x2d46eb491988de) (w 0x11f470a837f07ea 0xaac49a883b08a6 0x1a6e04f869a97eb 0x34565b18e191801)) (q (w 0x1db2615c29b1855 0x19745fa8d638bfa 0x152c50c465d8ece 0x1dca50cc5d3150a) (w 0x38243d1465d8cba 0x1976246865c950b 0x1cda488c3271221 0x24d441d86c115f6)))) (q (q (q (w 0x2fd62a28c0c95f7 0xdfc1fa80b51b5d 0x1d9c3d8861115f6 0x2bee32e847508a6) (w 0x1daa423c8470ed9 0x30363a08d0f1b2e 0x30326cbc2fd081d 0x1d9c423810316b2)) (q (w 0x1d0a57dc45315f6 0x812606ce071296 0x11f457d4dd7842a 0xdfc49e83f495f7) (w 0x40c49a883b086a 0x136468a493d88a6 0x211c2368aab100e 0x2bec32e8453127a))) (q (q (w 0x149c2a08a1c927b 0x1d9c23e893c943b 0x2bee2a089ac927b 0x37ea533c0d714cd) (w 0x127c6fa858904e6 0x20ac40384dd16c6 0x24f468ac59d0b9a 0x385c3b34e198cba)) (q (w 0x114c4038b63016a 0x30041bf859d0b9a 0x16742e68e1912de 0x24f623e865d127a) (w 0x28dc1fb802902e9 0xa62a3849d05f6 0x15045228a1b05d9 0x1c409b4a1b8a4e))))) (q (q (q (q (w 0x201a522c103026f 0x197449e8e178822 0x1d0c05d8d248cbb 0x3866360876a927b) (w 0x1c6270ec8410ee5 0x8ec4a7493d927a 0x26fc397494f9242 0x114c70fc76b137f)) (q (w 0x33746c84e219c3a 0x262a66ec73f0f36 0x36cc36088930b1e 0x29f24c5c327126a) (w 0x218e23e8863116a 0x123436f837f1a41 0x1d8c70d847d176e 0x265253ec65d0e5a))) (q (q (w 0x348623e89958792 0x29f67108e1d14f9 0x22b646c88ad0f85 0xb3249ece1d1279) (w 0x7bc0ce85150b0a 0x24f409f80711956 0x20ec40c843501e2 0x387422989350bea)) (q (w 0xd541a5883306fe 0x236c07888fc927b 0x24f42fc894f0a0e 0x1d0470e847d08a6) (w 0x11e41aa834b1066 0x11f424686df06fe 0x386c6908a7d10c6 0x20ce3b38bb71c42)))) (q (q (q (w 0x2a1249ecd5d140d 0x3d455a494f9c22 0x1cf6393873d0ea2 0x1c04193806906cd) (w 0x1c449e4a7d8ed6 0x1d9c1bf8cdd0e5e 0x11f42298b590e82 0x26e445d89cf1306)) (q (w 0x327a49ec833176e 0x1db4380832706da 0x26f24e7ccab0ed6 0x3374397876b00e2) (w 0x11f422988430e82 0x358c49a4a858ece 0x13b413a817a993f 0xb8c0ec814503fe))) (q (q (w 0x14402b83f7058a 0x34746b78115060a 0x2afc209847d0eaa 0x23342c185a108fa) (w 0x2a144c183a90826 0x24f44198bb70cba 0x24f623e87fb04eb 0x1c43b486430e85)) (q (w 0x6f408a8d1c950b 0x15fc28a865d0eaa 0x24f446685a10b06 0xea4460847906aa) (w 0x9d470d89831a42 0x9d65db88330826 0x11bc23989b505d9 0x230611a8a209067)))))) (q (q (q (q (q (w 0x2bb249eccb91771 0x20cc13a49b5948e 0xb2446082c69067 0x2bb60b88b189183) (w 0x2c660b980d711b1 0x1f6455c80570209 0x33762a2882c9973 0x2d41fb82ef14f9)) (q (w 0x1bd440087410f6e 0x30cc09e80711c3a 0x337413a847d0e82 0x357632e87549a43) (w 0x2ae45958c43058d 0x228c2e681270276 0x104c58788bb09c6 0x34846ae847d08e6))) (q (q (w 0x20cc24f88e504ea 0x30cc51748338ece 0x310e23e846f08e6 0xdfc70e84531c31) (w 0x262c3b64c439886 0x348670e87730ed6 0x2862621cc4304e9 0x15fc58784dd05f6)) (q (w 0x11cc2098919145e 0x34ca237c47d08de 0x131a48cc54b02ca 0x28662a582ff02e2) (w 0x41652381051369 0x8ec63e816904f1 0x34ce0c484c4936b 0x310a6c8c0bb195d)))) (q (q (q (w 0x11be3b3827508de 0x1d9c41984531a41 0x1d74229898a9887 0x1d8e3b1875f0bfa) (w 0x3c421a883b193d 0xdfc6fd8583058e 0x41417e894d081e 0x11cc2298127093e)) (q (w 0x103e23e8413161e 0xfd45d2821d19e1 0x1bcc1bf860d0b1a 0x103c3cd87530d82) (w 0x2c3c23e849f08a6 0x1d8c23e8abf0826 0x20cc2378c430cba 0x358c3b9440f84ea))) (q (q (w 0x2afe0db80089317 0x32e42a6812511b6 0x127c5338de50bf2 0x327c4c5840e993f) (w 0x1d8c23e8413161e 0x20cc237865d1886 0xc64451440f84ea 0x23a42e682cf1182)) (q (w 0x36cc410858f0bc2 0x11cc2098b0f126a 0x1e04472845308fa 0x1e2441987830bfa) (w 0x103c3ac846f093e 0x103e13a8c430cba 0x11bc207854d1059 0x11f45cb440f9066))))) (q (q (q (q (w 0x1fec207446f881e 0x30cc014447388fa 0x11f42a3849d13d2 0xdfc58684348bc3) (w 0xbe424d83f30d3e 0x55c42c84ab05de 0x1da43b887430996 0x1bcc41d88a10eda)) (q (w 0x13cc2ba8453126a 0x1d04619894f08fa 0x103c23784730bc2 0x19444bc446f84ea) (w 0x30cc5878ad114ce 0x9d423e846f0fa6 0x32da237cd5d081e 0x2ee21e4c3c907a6))) (q (q (w 0x2cac16385071c06 0x49c091813b0592 0x357423e85f90826 0xf4e13a840f08de) (w 0x32e4092892d0011 0xf4c5688a671aba 0x9d423e8413161e 0x23e2092c46f081e)) (q (w 0x4943b342758a82 0xa65f4802887a7 0x1d9a207c809195d 0x21343b5446f9c3e) (w 0x126e03884738e5e 0x114c66e87410ece 0x114c423846e8bc3 0xa4176446f8bc2)))) (q (q (q (w 0x289423e84711086 0x52a014c3d3093a 0xb5416c8aab09ce 0x11c423e88631436) (w 0x191a2f0c3d308da 0x1c04655836d00d2 0x2ec20746478eda 0x191c09f86e30e32)) (q (w 0x1dc43b681570996 0x2e5c3a088470ed2 0xa46ae85e108fa 0xf4c23a874308de) (w 0x11bc2098d1488df 0xb2a2f0c47d07a6 0x2ebc06c85031ade 0xea46958df516ce))) (q (q (w 0x201c2e68c0116c6 0xa42ce8d5d0826 0xf4c23785e10876 0x1504272856a8053) (w 0x11d423e80288877 0x299c583402987a6 0x201c70b8ab90fb2 0x11be6f2892111aa)) (q (w 0x1d9c19384ff0861 0xc7c1b480710ed6 0x2ed416a814b032a 0x298c3a080d3117a) (w 0x12c41fb837f0afe 0x385c17d8a2f0972 0x127c4368bad100e 0xf4c229847108de)))))))) (q (q (q (q (q (q (q (w 0x357401485f90792 0x2ae402b87d8832b 0x65623e81948793 0x10cc4af80ab122d) (w 0x20ec450811d01ee 0x32bc31386290c46 0x1cbc3b687690e32 0x1d041bf87670ee2)) (q (w 0x3c405a80d3196e 0xc1c45682cf0bce 0x201c70b87d911b6 0x25bc5cb84950a0e) (w 0x1fec229846f105a 0xa46ae819507a6 0x3de16c8ab08157 0x2ac16d81231571))) (q (q (w 0x11f41e980291aba 0xb644da814a8157 0x2c6400483c905aa 0x4762ce8cb70752) (w 0x31f441583eb04f5 0x32dc08e849f01ee 0x35742ce8b750476 0xa61e980290156)) (q (w 0xa436f899517c9 0x2e7406a80088157 0x2e2413d40f78502 0x9fa08ec14b186a) (w 0x17dc08e81611716 0x2f2454c814a8247 0x2a8c0c98c02832b 0x6562fb819502c2)))) (q (q (q (w 0x10921e9c02318c5 0x27fc2f743eb95ea 0x11be05e880e8867 0x1d02258c8c50155) (w 0x80c3a044ff98b2 0x2f7c67085728a0f 0x14cc176457f9176 0x63c46545e19302)) (q (w 0x135c665857118fa 0x2eb429b8529093e 0x2e1459187188bcf 0x188e3a0876500e2) (w 0x104c1fd814b041e 0x2fc3534647884e 0x1c643a187690952 0x191c1198765170a))) (q (q (w 0x1254213841307f6 0x267c2b584c909ca 0x10945d685e70ade 0x109c2c585871176) (w 0x1da433083de8bcf 0x2c942648765170a 0x125420983fb093e 0xc9c68687668c8f)) (q (w 0xf84343888909ee 0x1c643b58743017e 0x14dc63e87650cbb 0x267c665849d0a32) (w 0x125445d84250c8e 0xdfc213841307f6 0x150c6fe46478bce 0x18e436c46618826))))) (q (q (q (q (w 0x4d231cc4130c8e 0x18bc6a146a78c5e 0xf7c3e9c68b0ec7 0x1d043b28b850e32) (w 0x191c33086390a8a 0x104c1fd85e706fe 0xc9c31f45e7884e 0x1c43b587550ece)) (q (w 0x11ec0a582130e82 0x1b3410485a11366 0x15ac28c84230bc2 0x150c2f385c51176) (w 0x93404588708c73 0x3a4073826b0062 0x18d41c2865c849b 0xc601880330c0e))) (q (q (w 0x17413781eb00fd 0x6a019c0a90116 0xcc438806302aa 0x50c30c803101ca) (w 0x186c12682850c62 0x69434586550c42 0x1a1c44484f9033e 0x15ac28c80bf07c6)) (q (w 0xbbc3a185431176 0x1c643b58701092a 0x12fc2628a630eca 0x84c0c382190e82) (w 0x18e40a5854302fa 0x104c1fd84250676 0x1b342e485a1084e 0x108c2f085e70b8a)))) (q (q (q (w 0x22ec212885b0a86 0x6e2f385c50a86 0x2e1438080691645 0x8643a087650e32) (w 0x15ac29b814b0426 0xfec45d84251732 0x188a018c4270826 0xfec00d80310a8a)) (q (w 0x17142d084270826 0x179c2e28b250bce 0xc633386d88037 0x17342e985a11501) (w 0x33945bb84e303ba 0x63c29b814a8067 0xbb45ef85d30ad6 0x17624985f70066))) (q (q (w 0x256403887f10e85 0x29cc104820f0e82 0x17dc24a814b0b02 0x3292031c7690b42) (w 0x9fc05a8caf1092 0xb2449989231696 0xce402c8003000e 0x14043a083590642)) (q (w 0x7440ec820f03b6 0x18c018853714e6 0x139426b85c70ed2 0x1d942d0805d0992) (w 0x17dc23d803305da 0x6c45d89550926 0xbd4352836680bb 0x1c6c1bf83e480c7)))))) (q (q (q (q (q (w 0x31f4129829d0b16 0x1c4031407f8296 0x83c67e87410642 0x12a4354868900fe) (w 0x127c294856f05ea 0x1b643b484c9092a 0x25f42e688eb0ba2 0x17dc01982ed00ba)) (q (w 0x25543b2849308f6 0x34d200dc01b1176 0xcd4031807f0fd2 0x12a435486890642) (w 0x15ba02ec2f5092a 0x17403f852b19fa 0x127c25486a90d12 0x17617a85f7092a))) (q (q (w 0x2f43a1829b0e31 0x3832045c0c900c7 0x5341078b95178a 0x12b403080f10e82) (w 0x1efc09a8131195e 0xf9434586870c5e 0x94c1bf814b0116 0xbd402e85890b0e)) (q (w 0x2a62fb87650ed2 0x2a2072c2591a99 0x2764175849308f6 0x17442e684c911d6) (w 0xba420e89b90b3e 0x158c60d40a98036 0x10742cf80a90b9a 0x1bc116401b8036)))) (q (q (q (w 0x6e00d876e82ab 0x23942cf805d0ba1 0x9d403f405d88f2 0xbac2e886d9093e) (w 0x1dac46b872e80ff 0x52c2d0807e82fb 0x1fe1aa82750876 0x11e402e859f11d5)) (q (w 0x200453e874080bb 0xc43488217041e 0xbd43b3849f02fa 0x1fa018c7650ed2) (w 0x1394018850d157a 0xd541a586e50ad6 0x17dc229805d05d6 0xc63b2876905ea))) (q (q (w 0x17342b5859f19dd 0x132426b803080bb 0x12040198b0f00ba 0x17dc23e847b0906) (w 0x17e4018c01b0ede 0x1d54168837880bb 0x1fe3b9876b0e5e 0x15042a2849b0e81)) (q (w 0x2c3c3b3845300ba 0x200453e405d8036 0x1d0417a8d430c56 0x15042a185450ed2) (w 0x4f409d87190066 0x6c3b7805d176e 0x6c24687650ece 0x1dbc00d8767024a))))) (q (q (q (q (w 0x1fa02ec01b091e 0x22c65786271006 0x8742c183f50eca 0x49640683e480ff) (w 0x22c17a817d995e 0x16345a8837f0eca 0x15143b4874100fe 0x17e44d987fb175a)) (q (w 0x63c0ee814a80ff 0x76e1ba8ce516ee 0x5140c7890f0ae5 0x20441fa876483d7) (w 0x1f6410e85830e86 0x7640e88217858a 0x283c0f08216849b 0x1fc0a5824d0ae6))) (q (q (w 0x174c14185cd0b42 0x85e17a83e480ff 0x16345a8837f0eca 0xa8431482731016) (w 0x1fc05a80eb026a 0x17342d085d300e2 0x15143b4874103d6 0x76c2a08bad0a86)) (q (w 0x138c2e685d30b42 0x1194462842306ea 0x6c3b7803100ba 0x201c21280328063) (w 0x118c36c8bad1176 0xce2ce846d08e2 0x104c2e684e3100d 0x6c018859d0066)))) (q (q (q (w 0xbac4fe401b8ede 0x11ec2a08bdd0926 0x17617a884e8067 0x12841b78565132d) (w 0x1fe2b78bd90ada 0x32620edcd370925 0x2f720f5c1310f52 0x2a52055c47d0156)) (q (w 0x30fc632424d80ce 0x8c32442758372 0xb4631789a6850b 0x2e621bcc9ed06c9) (w 0x9742d482a1031e 0x10ee1b78d86870b 0x174223cc46312a9 0xc0a241c29517fe))) (q (q (w 0x24642118b5b0056 0x31ca24dcaa50532 0x2d1c0ff45378462 0x13b22f0c1b70222) (w 0x63c68945e796c6 0x186e3ed81348c33 0x188614a8bff1995 0x188e001800701b5)) (q (w 0x18c61dd80950cc9 0x2cda31ac5431225 0x77431a46398a6a 0x3c4097463f933e) (w 0x157628c855c8c8f 0xd9a324cc5f1525 0x2b9c3b3465d80ce 0x199643482a88cc3))))))) (q (q (q (q (q (q (w 0x2e12333c23918ad 0x10e2352c2ef10a6 0xdb438046a99076 0x43c0508ba08d9b) (w 0x1f6e03387008dcb 0x30d41008d17040d 0x1fc62a481b704ee 0x1b92404cb970ed5)) (q (w 0x1dca419c10f1b9a 0x206c485484d8b22 0x5bc263481b96f6 0x218e1778b8510b7) (w 0x228e6de852b0885 0x2d0c5a2814502f5 0x265c23885f0915b 0x9d2465c47b0bee))) (q (q (w 0x9d623d8ba7148e 0x204246ac65115b9 0x2eac09d898f1c0e 0x1c410e82c31682) (w 0x11f43b287430e82 0xbbc59f8b849023 0x202c20c83e503e6 0x3c409786290c56)) (q (w 0x1d0c0648811058e 0x11f43b2838b0bee 0x1c423d87670ede 0x2592408c19d0e82) (w 0x4ba474c5f702e6 0x21747044125824a 0x7443b88dd513de 0xa6c14981b503ae)))) (q (q (q (w 0x1c640a681891aa6 0x49405a80bd0502 0x268c47480f1170a 0x1d941c585f7058e) (w 0x11ec3b3876f08fa 0x1c6405e817c91d3 0x1d941c58b850276 0x1dbc23d876708fa)) (q (w 0x18d44e7417d8e82 0x4ec245813d0552 0x65c0a581b503a2 0x131c25f802b04fe) (w 0x23a4117817d02e6 0x1d9c00285f71022 0x6743a0807108f6 0x149c50e8bd682fb))) (q (q (w 0x140c24285f08c6b 0xd943b482ef098e 0x18d43b6855716f6 0xb2423e87650bee) (w 0x82458d874100e2 0x11ec2fb807e9023 0x1d0c0ab876880ff 0x140c0be8dcb16fe)) (q (w 0x3874503872f00fe 0x53440887731316 0x1c40f781f30412 0x17dc58d81bd0e82) (w 0x67434786750c82 0x11ec3b3838b0592 0x5f623e87650ede 0x146422985d71131))))) (q (q (q (q (w 0x1dac19384fb0862 0x1d943b3838b02fa 0x1acc3b7847d08f6 0x5f6164819d0d1e) (w 0x27322ebc69317c5 0x68c30d46758c5e 0x18403884fe8c37 0x14c42b844ff8bee)) (q (w 0x1dba298c5f709ca 0x13dc5738495144e 0x1a4434788891016 0xbbc25e8b848d67) (w 0x13145c248118bee 0xe142e9489985de 0xe162728aa30b9a 0xe14240848707d5))) (q (q (w 0x2be429843858bee 0x20421f5c147090e 0x15dc298c3e5092a 0x189c31488731016) (w 0xdec3808067026a 0x174c457818f0ae2 0xe2c1c2877307d6 0x17dc00d84e50aea)) (q (w 0x2f4070847b0ece 0x2e121c2c47d0eca 0x15dc1f2849512d2 0x189c31488731016) (w 0xe2c475858f0bee 0x11ec3b3847d0eca 0x269c09e870087d7 0xfac474c9cd0e5e)))) (q (q (q (w 0x1d9c475859d0ede 0x11f43b280bd08f6 0x1daa1f5c3851316 0x2ecc28c849509ee) (w 0x26042ce86d91206 0x1dbc5c282f705e2 0xf8457383e306fe 0x189c31488931016)) (q (w 0x11ec3b3847d0eca 0x324c5e7874091f3 0x40c26f83270cb6 0x1ffc16d849f0ed6) (w 0x1b6428c852d059e 0x1d9c4c0859d19ce 0x1ffc0818dd2921f 0x1d9c2f585ef0a5a))) (q (q (w 0x25dc3ff491388f6 0x1404465819d059e 0x1da424b876b0a5a 0x17142bb849514ee) (w 0x20ec43989130b1e 0x2b9c34586830c26 0x1cbc487876f0716 0x109420e88f9139a)) (q (w 0x358c1f583fb0902 0x17dc05e83851316 0x11ec3b3847d0eca 0x1c0407a8884870b) (w 0x2e1409d813f0e5e 0x109c6bb8ae30eda 0x1d9c23e83850e32 0x136c57d438588f6)))))) (q (q (q (q (q (w 0xb9c175836f14fe 0x232e6888aaa87d7 0x2004487c2ef1ab1 0x1b3c262874106d2) (w 0x15dc0c382130fea 0x12841c58b3309b6 0x125446589990ede 0x17dc29383eb132e)) (q (w 0x11ec3b3847d0eca 0x1b3e1c288471c3a 0x1b442dc868915d1 0x1da424b85770d46) (w 0xe2c2fb89751022 0x11ec3b3847d0eca 0x1da45c28df08b73 0x16e426484db0da3))) (q (q (w 0x168c3b784a30716 0x1d9c23e876505d2 0x211c70e877108f6 0x163c367876b070a) (w 0x298c3178d188b73 0xbbc32e87550cf6 0xc7c38080690e8a 0x6440c782190e82)) (q (w 0x2e6410481870426 0x11f43b285f709ce 0x163c367876b064e 0x51c2d8847b0ece) (w 0xe1442385b91176 0x26b42998a168323 0x16e445d819105da 0xe144238e1d0bee)))) (q (q (q (w 0x3d444c89b08323 0x1a43a287ff0e5e 0x84c10c87410e02 0x17dc2b88209030e) (w 0xc9c2f7884108fa 0x211c0c8887f0ed6 0x11ec3b383851c3a 0x40c07a8d808b73)) (q (w 0x16e440889488cbb 0x13dc24a880108fa 0xc9c2f585191112 0x211c0c8887f0ed6) (w 0x11ec3b383851c3a 0x2dac65287408d9f 0x136c0c9818d0ed2 0x222427d819d0d9e))) (q (q (w 0x146423e87651002 0x21fc3b583270bd6 0xe1470e88470322 0x1c02367c47b0ece) (w 0x19e41b4837b1392 0x13dc26d86b70b72 0x1dbc2c38495093e 0x1a4421c837f0716)) (q (w 0x1dac193865d0d9e 0x17ac43f85ef0a32 0x1d9c23e87650322 0x211c4208e1d08f6) (w 0x2c8a0c8c485070a 0x1c0438c80691132 0x84c10c841f0e82 0x15ac2b88533030e))))) (q (q (q (q (w 0x387423e87650bee 0x121c1fd8385108e 0x2c5c3b745b98322 0x1dac24f89f70d6f) (w 0x22cc4d68cf50a32 0x136c27381930ed2 0x6441fd84870b72 0x17dc1c28e1d108e)) (q (w 0x11ec3b3847d0eca 0xe161c584388323 0x19742c586b30ede 0xf1c05e85ef04aa) (w 0xbb40a5871907a2 0x14cc29a8327083e 0x33d42b7876b0a32 0x1d9c23e87650bee))) (q (q (w 0x12041fd819108f6 0x52a273c5d5090e 0x17c444585b98c72 0x6442fb84e70ace) (w 0x139e18d84870902 0x26a465280671c25 0x14a403f850d0642 0x1efc25484970ed6)) (q (w 0x12841ef86871002 0x2a41c58769170a 0x387401884d7084a 0x11f43b285f709ce) (w 0xfec264847b0ece 0x1cba03fc4870902 0x52c47c82dd139a 0x17bc38c8539017a)))) (q (q (q (w 0x109c212841d0bd6 0x1fc423898b0b8a 0x11f43b283fb0902 0x1fe0c8847b0ece) (w 0x16ac2e882590bdd 0x13741c586d08153 0x1dac500876f0b1e 0x14bc29c8ce70bde)) (q (w 0x1d94054814b03c2 0x64423d876708fa 0x262c423807f0992 0x2f1c2e84487890a) (w 0x218421c44e78b56 0x1d0229cc7671ba6 0x1dac1f281a310c6 0x125413d850f016a))) (q (q (w 0xae42bb8743043a 0x202c153888f056e 0x14e434a868f0c26 0x171c3b787550716) (w 0xb640e9865d0b1e 0x17c42f58981059e 0x121c273814b090a 0x17dc423898b1ac6)) (q (w 0x11ec3b3847d0eca 0x14e215bc07f0322 0x1bc41c586271076 0x22ec38085a30ede) (w 0x19740a5863906f6 0x17dc2f885eb1116 0x11ec3b3847d0eca 0x121e24285d50322)))))))))) (q (q (q (q (q (w 0x2b143b744e7856e 0x127c34886d90f7e 0x136446b8769170a 0x11b440385e30e5e) (w 0x1d9c23e845308ea 0x149c3b584c908f6 0x11ba31cc2b709ce 0x1c0409f8719080a)) (q (w 0x1d0a359c9b100ce 0x1a5467f862f15b2 0xdfc32d8dd30e82 0x97c16a83d70eaa) (w 0x16b42f782cf04b2 0x1acc5c284d905da 0x14cc28c847d0eca 0x149c3b583270ace))) (q (q (w 0x2a43b8847b0ece 0x139c29a814b0c72 0x97e03f8191056e 0x1d5439782d30bdd) (w 0x3c408180f50cba 0x14d40a5863904be 0x11ec3b385d509ce 0x1daa12fc2b70322)) (q (w 0x1a8c0a584971ae2 0x13240c8858f05a6 0x2e143b487650716 0xc42ba84a108fa) (w 0xadc12f8e1d09ae 0x1d9c081875501e2 0xb5c0be44d988f6 0x21a41f2814b1016)))) (q (q (q (w 0x1d5426c85d10116 0x1fc0c880f10206 0x1d94018838b0aea 0x135c5c2847b0ece) (w 0x11f415b825f1c3a 0x12b410a8c1080ff 0x1c43df87010e82 0x494343806100ce)) (q (w 0xe2c26485f707ca 0x11ec3b387650062 0x387426b8b850ed2 0x49623e82b704be) (w 0x2f40bec13b0e31 0x11f43b2807f024a 0x12b447f874280ff 0x1efc05a80c90116))) (q (q (w 0x281c07a8691024a 0x1da45c2807f0e5e 0x387401884d70716 0x132415b825f0ee6) (w 0x11ec3b3847d0eca 0x15dc045853080ff 0x1c6421388af0ba6 0x18bc40582a7139a)) (q (w 0xe2c21a86950d1e 0x262c70e803108b2 0x1d9c23e87650ee6 0x1c62092c07f08f6) (w 0x15dc14d86d30cea 0x1734433858f0e86 0x10942e48af284bf 0x15d4251825f0902))))) (q (q (q (w 0x125423d87670eca 0xbbc262814d1022 0x17dc23e8b8500fe 0x374c1fd89de84bf) (w 0x1dbc2ce87ad0b9a 0x1fc3b2847b04be 0x11f45c282ef024a 0x9c421382a084bf)) (q (w 0x16742c585cd04a6 0x97c1bf838b0ede 0x17dc1778b85098a 0x11ec3b3847d0eca) (w 0x97e092807f0322 0x11f43b283fb101d 0x10d429c8bf28543 0xf94341883b1ba6))) (q (q (w 0x16740a5876f0716 0x97c15085cd0b56 0x1d9c23e87650bee 0x49403f819108f6) (w 0x11f43b2808b0e5e 0x1d54064864e84bf 0x1b645c487430ede 0x1c6424a819d0526)) (q (w 0x22244e684f709f6 0x10dc34a86910c5e 0x9742f7845308da 0x1dac0a5832704b2) (w 0x121c28c85270a6a 0x1d94141825f108e 0x64423d876708fa 0x12cc72f024a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(13,16712081522),(15,126455515504777),(20,133605495619799),(24,138555177181298),(25,9187564047623958257880),(46,463919145969434638),(49,1121498017879736343),(60,11678122127),(61,117659959230615),(63,15638192257),(64,73148720008353628869181578),(69,136901613510679),(84,1139547609688113333),(85,72846267115958794622501064),(88,1103480874954039442),(110,129207314825421),(111,114852565094406983399596124),(114,76473745663667472048791724),(123,7932924208295196278922),(124,73446966471072129072193565),(130,8965964399368870273158),(131,8966117539901095518355),(133,986374640459989126),(137,914332989407846546),(142,6899906536868590977174),(145,67404514350054094482522262),(146,1135029710301143066),(150,188567989174286),(155,157233317101590),(161,222104838832168),(168,31131758528153741401669642),(169,13208413748962376736809),(170,34456525915544701768949770),(181,5111756551216299013700069774164103),(186,71939609680754869359984774),(187,9187577560622870315190),(188,1558304301049856026),(189,55012618834602977764950150),(190,1286168),(197,71335294344913888814252206),(200,14966661249),(202,616561545148398606066157715595),(212,17531121683048928624328710),(215,73448995856160252103032966),(223,71939794188743396533059756),(237,75264561495060220040683704),(241,138554573168781),(245,1288131758479073302),(246,576487143736950822),(267,1540287703248683030),(277,8486466127797655748697),(278,34456525915544701768908806),(294,1504264404861640721),(300,1004404432199229466),(304,133605830926517),(314,8670987650767439487151),(322,8929224050653896237191),(325,38690090862199362336251929),(328,2103172047373022330904),(337,136351858450599),(338,136351858475160),(339,3449203),(345,7505387856700126030729720984199195),(349,576493191252230170),(360,29058318353),(361,1103484725190959258),(370,220457719136328),(395,1135044011537080521),(405,1558304301049856011),(407,8892402629446632841386),(408,8191345281055344517259),(415,183624683593798),(417,15906463915),(437,34155512089881593277202438),(441,599233709365912283561411625098),(444,100953497265085985509793806),(448,27506272503542194532073478),(450,12765664862997775466522),(451,4243161010154053894150),(484,1094478076094898315),(489,8781474434036232544391),(490,623994324130726197704858771626),(499,1085496717980573866),(501,9335169526511544410281),(502,14564253847),(508,69823841904471627846181014),(518,136903762043084),(519,252231818856939542),(524,3481903),(527,14564294809),(528,136903761952921),(530,16711885004),(532,1121523314298642585),(535,111829881506892948152139803),(537,9335151500564807123112),(541,1139547611097522381),(545,623994324130717185555184304282),(549,579423041886100376784995541139),(557,3431499767861029175324),(563,9335052420825128337562),(567,396364600662245401),(569,1053928080886423566),(571,139101979648157),(572,1139547609620996304),(577,1121515066753458342),(579,1139543212715401345),(589,9187518997881305817257),(600,8486502194534202138824),(601,1094502817254269082),(603,128106460790951),(605,1135026965348057115),(639,8228090131721684828175),(640,1071985919098724522),(643,1071953479747092526),(644,11437765008663691845682),(667,968375087236817043),(670,5111781311226268831380319266767016),(686,1067423488014942256),(703,76473745654669070967668912),(717,8276139231400080858977336694308914),(727,9335169527061702738093),(729,623997043402050974995499638963),(732,76473450493239896512561320),(737,576527279736946744),(747,1932103070188789786),(749,114852675792886373922201692),(751,601692661014597148005957599258),(752,542274261241364605049249054859),(755,72544146395566073649102998),(761,76473708738656327737770163),(762,3539072),(768,213856219643910),(769,13651153631026661179442),(770,213308745809960),(771,222652312666118),(772,224851335921670),(773,37480832969660159670714408),(774,3449143),(775,3481969),(776,3514655),(777,3547451),(778,3383424),(779,1080985970655518864),(780,8929061901823307538601),(781,3947868970543292268558),(782,152283568488454),(783,3514649),(784,9187564043223428407462),(785,117657945956491),(786,3383583),(790,8590147601),(791,3547423),(792,28110587807869520008265734),(793,218258695880776),(794,1139543212648005808),(795,136355885244595),(799,1121528813870252205),(801,4722830383870988599310),(802,2744623),(803,157240564826126),(804,599234314308446429700265689244),(805,157236001693713),(806,3383607),(808,102814874558598),(810,3547447),(811,9150675058121249792105),(812,576493741612089370),(813,32644945066126123295170586),(814,103912171069467),(815,14020088512500852293692),(816,12618554794363924963350),(817,4722776358269995270214),(818,9150427335406357004440),(819,842273747041968275),(820,71939166783244619765596315),(821,238050374803478),(822,224306009833544),(824,3023183),(827,2744448),(828,3514703),(830,3187027),(832,27506272508045244336586758),(834,23018553366),(836,3514711),(838,4722884447410435317789),(841,3514715),(845,102266997989527),(846,1558304301049856059),(848,1085497268340654256),(850,1044952773576482887),(851,29058318350),(852,1878051077896093722),(856,13577366650333306880080),(858,2974043),(859,124259378307186),(863,1139543212648243404),(864,576519582350270546),(866,3022976),(867,43985431379982),(868,8486326530506415587462),(869,71939720181062681064751242),(870,9664602193),(875,9335174031210683621558),(876,9003105606939157643476),(878,3449209),(879,8486502191785355919560),(881,136349642858551),(882,70730351788215666627207306),(884,563016481593065532),(885,8633923006042299809964),(886,576522881690370096),(887,3383631),(888,19193348113),(889,3440768),(890,3473536),(891,4722884453457749278807),(892,1053958323832209555),(902,86447125308448151752818735),(903,136349106503695),(904,138548129792015),(905,10552240255272455888924),(909,117659959230487),(924,1080983767806246939),(926,86447346507247450219020379),(939,9150548933144977547322),(944,38689869393186286123573277),(945,238050106269721),(967,103372086837060417840930838),(976,104580237416055584785391645),(978,73450766923757856256327884),(979,95667176218673),(980,157236270161942),(981,103366643605651),(982,1094503917638443206),(983,13872496542763753201752),(984,3506304),(985,2842752),(986,8590147606),(987,8590114830),(988,3088512),(989,299606879753503323454850826265),(990,576527280542253112),(991,3481959),(992,4722884455657577693222),(993,73450729886136376067539078),(994,100617260703894),(995,544999334170386520),(996,74962256325246109491986630),(997,8966117539901095993546),(998,12359895052267089952816),(999,70374851567630),(1000,1058448728514674830),(1001,188572083019801),(1002,828762948495417479),(1003,103366643761179),(1004,1094478076094898346),(1005,1179663),(1006,8523395679932774555783),(1007,157236270161934),(1008,11142315338119512449038),(1009,1094477525801844870),(1010,1135043461982617785),(1011,999917328803635350),(1012,1085496714558021771),(1013,216198623455821838),(1014,8781496958631842013354),(1015,139104596893867),(1016,581888342498510284646044065931),(1017,14832074842),(1018,1139543212648366288),(1019,26391433494550),(1020,1044962122311065775),(1021,16175161566),(1022,9335137999664885547210),(1024,3481935),(1025,3416379),(1026,9187573055923462799541),(1027,16980353224),(1028,14899601514),(1029,3449175),(1030,2810143),(1032,1044959373330923591),(1033,626472622208433566263493066932),(1034,70370489188366),(1035,4722830383871055749134),(1036,3547439),(1037,34760417753075723381899278),(1038,1040432131183337622),(1039,139103053766856),(1040,3416445),(1041,9187573042176412975271),(1042,213310893555784),(1043,8228094636420488282251),(1044,589316285113278448538689577094),(1045,1139547611231617208),(1046,1949911),(1047,103366643826827),(1048,8191340775807120760979),(1049,549711573031239281519109496970),(1050,1139547611231699122),(1051,103366642786331),(1052,1094504467595583658),(1053,3416411),(1054,2842967),(1055,1094503917571162290),(1057,15503966383),(1058,1139547611231748312),(1059,16644964481),(1060,2744607),(1061,157785287868430),(1062,138546586230899),(1063,396364600662212622),(1064,9335147007963584700620),(1065,1044962120432017583),(1066,1040432130981970062),(1067,133055537406035),(1068,13208413754460270542886),(1069,8781690634857772146863),(1070,74962293218737005958398120),(1071,1085494518353567920),(1074,623994626362167563072124059817),(1076,102816753819802),(1077,8633918497494601515146),(1078,16040878255),(1079,1918659564040838266886),(1080,32340684347767820887670790),(1081,3416435),(1082,11142315338119445266446),(1083,1071985919098314891),(1084,1071985919098216587),(1085,1139543212648317098),(1086,61484137663793644405439341881795108962),(1087,1139544862318485724),(1088,1117027414004408500),(1089,139102986346675),(1090,62127104802833),(1091,8191345281055680061587),(1092,3481963),(1093,139104060407989),(1094,1071960626908471438),(1096,13355929156955450859567),(1097,3416427),(1098,1103514963975757970),(1099,1099011915781652655),(1101,1094495120404332698),(1102,13577366650333239312401),(1103,1094495120403939478),(1104,3449191),(1105,5111756550611651460795689235464346),(1106,121510733488343),(1107,76171292834334579537576138),(1108,85770296074299),(1109,563012083009732650),(1110,5111635216467800335646038409986182),(1112,999919527894032538),(1113,74962293218737005958660296),(1114,14564384972),(1115,8117540288163443466390),(1116,8523382168583801094294),(1117,16174973137),(1118,136351858401432),(1119,102261762416683),(1120,8965964399368870363290),(1121,9298280542513307254996),(1122,14832853192),(1123,113643749955257344492765209),(1124,128658296430691),(1125,9335137998014074421417),(1126,9187577558973267247304),(1127,1914089222441615402),(1128,1914056233065988110),(1129,1135043461982617789),(1130,8966176069101917806726),(1132,1094477526070509718),(1133,1094477526070542490),(1134,9335169527061367455961),(1135,8191345281056150036682),(1136,119311374540934),(1137,8966117539351138853014),(1138,133605831188693),(1139,139104597270716),(1140,1288079527045701654),(1141,136905573990569),(1142,968374535333232778),(1143,118209782145162),(1144,851278746333962378),(1145,157236001456153),(1146,1094498968359362743),(1147,828762948898070675),(1148,710654056295381875472164651030),(1149,563016481593032760),(1150,576511335945879578),(1152,3357685765020355543046),(1153,1099011915513651410),(1154,1121518367436062870),(1155,8634076146574324023500),(1156,9335174031759432679613),(1157,12618090917005437370455),(1158,1080985970856861853),(1159,183631797157935),(1160,13356005721448725102683),(1162,481935743770910742),(1164,1121523314097250473),(1165,134702725243050),(1166,157234122432534),(1167,8590319642),(1168,1099011914909311159),(1169,122609775304850),(1170,43985431347217),(1171,8590114833),(1172,1396217593001820182),(1173,544983389170769934),(1175,837765199746654355),(1176,1085494518957400233),(1178,3408000),(1179,576493741612023834),(1180,576529479565672508),(1181,70374851567638),(1182,67103352950441142543343768),(1183,8781442908838572326934),(1184,576517383058546710),(1185,71939757254709658328088714),(1186,100616656593031),(1187,576529479565672540),(1189,576491542320398358),(1190,999917878962176135),(1192,62870636635062723996123271),(1193,9187577558973267239112),(1194,136903963369680),(1195,157236001693722),(1196,8486331036855090684078),(1197,130307027828941),(1198,1067475171974742216),(1199,13208413754460270772294),(1200,824256049930616982),(1201,116010826260627),(1203,1121523865060974759),(1204,9187550532427432263849),(1205,8781690634856899731625),(1206,1121529913046130869),(1207,15772475614),(1208,1396163716999209010),(1209,8966176093294126874824),(1210,8781695141208057888968),(1213,100954161410866409458188302),(1215,75264524678133266622603473),(1216,1139547611231781084),(1217,1121522765482574024),(1218,1080992019110232231),(1219,623997044361407791257462661287),(1220,1558296054712582203),(1221,16913399937),(1222,9298276039463033012434),(1224,43985162944529),(1225,8670969634171383144587),(1226,8486502194534135013576),(1227,8781713157805590659276),(1228,139104530301141),(1229,103371644061172647422779414),(1230,139104597409992),(1231,1121528814205984976),(1232,183631797157902),(1233,101167352135815),(1234,1540279456911474713),(1235,19193315345),(1237,1288079527045947421),(1238,626472622171621152805172674760),(1239,133605831123122),(1241,16175128798),(1243,9335151511563212128460),(1245,3210111812980367835146),(1246,563008783400542222),(1247,702631917795377243),(1248,134706416558269),(1249,576510784042360857),(1250,186368428949510),(1251,183632469221390),(1253,62127373238289),(1254,1288079527045734425),(1256,71939720181063231424790694),(1257,7505041265227561212034497792335922),(1258,1121529912576630989),(1259,8523395679382683443335),(1260,1121529914053157077),(1261,1508769654561849426),(1262,111225787635561995961163824),(1264,284758551638698846532672381015),(1265,1292583676697788442),(1266,1139531665762648237),(1267,1139544860908806301),(1269,8929066404873044705419),(1271,9335169527061367193780),(1272,1666466560019808338),(1273,70374851321870),(1274,70374851321873),(1275,34760602292582301121052759),(1276,85222285721734),(1277,8191327264458147061898),(1280,76473745650166570851860680),(1281,75264524673637914204881096),(1282,1612345848116297815),(1283,1558314196654506013),(1284,1139543212648267957),(1285,9335169527061367455956),(1286,3039579),(1287,130304208887976),(1288,8781713157805590683853),(1289,73148203422957272563351750),(1290,8043627195683057139850),(1292,1040455773166362759),(1294,1139543212648112304),(1295,76171477315286115515269330),(1296,842272098110234792),(1297,1094504467595583690),(1299,1139544311555596466),(1300,1040432130579177622),(1301,824256600088977543),(1302,999917324843294791),(1304,15973703895),(1305,8966180598543021744346),(1306,8670969634721742938251),(1307,1071983720075436198),(1308,986391685037965469),(1309,76473487400253688167137481),(1310,8523395679932774531207),(1311,73146985798218124566413458),(1312,8929066404872709161106),(1313,1139543212648243401),(1314,1288079525166833686),(1315,846779546028187787),(1316,1058449279075721355),(1317,73148203431966121018425546),(1318,1090000317138518221),(1319,73148646126798443791212718),(1320,8929224050653896777929),(1321,73148535482366097423524041),(1322,999920078253408331),(1323,10134610048),(1324,9335169527061703000269),(1325,1053939631262097546),(1326,599233709365916789913845137612),(1327,1103452285570842680),(1328,74962367014719950362837190),(1329,1094477526137757862),(1330,3948013103322346209294),(1332,71939646596776408078729384),(1333,1139544862318362829),(1334,8929061901822569136274),(1335,9187519002281500024982),(1336,1540294300318351379),(1338,8523395679932774801543),(1339,8781695141208057913558),(1340,9298280542513307295960),(1341,9298280542513911234761),(1345,9335124487215729164461),(1346,1035927978443661354),(1347,626472924366146514227314466984),(1348,162179173138438),(1349,5050894465311299362994449282572462),(1350,1139539913106481325),(1351,1139547609687875765),(1352,8929070911221921120426),(1353,1090000867967975594),(1355,576524531696156754),(1357,842273747780214938),(1358,1040428282691272873),(1359,10402922518),(1360,1139539913106366621),(1361,1121523865061089449),(1362,1121523315305275561),(1363,136903627743435),(1364,623997044361407791259610415304),(1365,1139543212648366292),(1366,1085498367919128657),(1367,1121529912375042229),(1369,139104597278893),(1370,157233853972505),(1371,1067475172176052429),(1372,1094478076094898330),(1373,1121529911972421813),(1375,842269349062525062),(1376,139104060399804),(1377,73450729886136926427553966),(1379,9335174029561080512725),(1380,1121530462131069129),(1381,134702725243034),(1382,9335169527061300281544),(1383,157236001693710),(1385,1121529913046376658),(1386,1121529913046393045),(1387,8892402627796627038377),(1388,1288079527045980215),(1389,1094477525197996179),(1391,34760233285634986286137366),(1392,1666466560019677234),(1393,1121523315305160857),(1394,626472622208523650349258932396),(1395,12618090910408166268950),(1396,12618090910408166268998),(1397,111225898316026437949849648),(1398,8781690607368437637255),(1399,34760011924705551143452694),(1400,508965587872096273),(1402,626472924403076050965243756749),(1403,9335151511563211866289),(1405,626472622171607642006290563272),(1406,1080994218401956011),(1407,1040432681274515591),(1408,6936818045462168944774),(1409,118210788794518),(1410,1058448728716075162),(1412,1094503917571096746),(1413,224854087524358),(1414,222657211752454),(1415,14832697501),(1416,999917878492332189),(1417,102816485294234),(1418,1139531114798727325),(1419,133605831155925),(1422,1094503917571219669),(1423,999920078253801619),(1424,1139544860908757149),(1425,396364600662237198),(1426,1121528814138884313),(1427,8781695141208057569449),(1428,8670987650769452613770),(1429,1094478076094660755),(1430,139102986313901),(1431,71939831077705953421156518),(1432,1121529913046163637),(1434,103366643761299),(1436,157236269916174),(1437,1071952929991278631),(1438,9335052420824927109274),(1442,1135011021960126620),(1444,98416425255046),(1445,8966135548799832473746),(1446,8486502191235264069775),(1447,8486502191235264069766),(1448,1094498968963571890),(1449,1094498968963571893),(1450,73450582456316567458594962),(1451,9298276039463032750258),(1452,16175055023),(1453,1040432681274695830),(1454,1135039063399309484),(1455,1040449725651321031),(1456,111829918476942290041921591),(1458,16175096030),(1459,9187577545776375971992),(1460,76171477315281164759916679),(1461,1085464278964977830),(1462,1071983720074961031),(1463,1139547611231699154),(1464,1089992620221554834),(1465,13651113095330943262770),(1468,8590319638),(1469,1504258906229702670),(1470,14630608971),(1471,8781690634858845749382),(1472,13577380161131920097297),(1473,8966189605742276296870),(1474,15436791879),(1475,8966189605742343676070),(1476,102816753819818),(1477,1071958427885191337),(1478,995415378779332754),(1479,76473561178222231981219978),(1480,71937949244090909535092874),(1481,1139539913509036205),(1482,8781492448434943377550),(1483,15772401839),(1484,1085498367650988208),(1485,616567590146589204267715207318),(1486,968374537145409671),(1487,1504261105521393734),(1488,8634076146023963771018),(1489,75264635254997872939532440),(1490,9187478466036227449016),(1491,8670987648018593210506),(1492,1058473471284658342),(1495,1139547611231781052),(1496,8486321992267675230262),(1497,3357699280217485934598),(1498,9335151511563211866284),(1499,1135028616763613340),(1501,8781690634856295686279),(1502,6494042137350181625991),(1503,14228791441),(1504,1071953480082710663),(1505,8228076619823022727334),(1506,1085496717980590253),(1509,1067475718978773158),(1510,173179188764719),(1511,8781704123665549222057),(1512,13577348635934797389872),(1513,3247018815225808371782),(1514,9187564045973885362352),(1516,1121528814205984944),(1517,1053963273782313164),(1518,1085489570752692436),(1520,1139544862318485692),(1521,1558304301117038618),(1522,4908912643605202259445476209877192),(1523,13355929156955920621615),(1524,1094503917571219657),(1525,71939609680742224103784590),(1526,8043744303020015943879),(1527,56221839824645732097507474),(1528,596759038692839543301761269936),(1530,1085495067773624465),(1531,9150548930945954291766),(1532,1630361895557619754),(1533,131955691233424),(1534,1135035757280059467),(1536,8597218688323234226386),(1537,1071953480082833547),(1538,8929061902373466046630),(1539,1071984816164249742),(1540,73146875099735434166681735),(1541,6936818041062713122950),(1542,9150404799263593086998),(1543,13208386729564038815782),(1545,119860794843274),(1546,1135033558256771143),(1547,599232500440088165882096926854),(1548,101167351849095),(1549,1949905),(1550,75264635363083714307678375),(1551,74962256325246109491724454),(1552,1040432130981437511),(1553,74962440810696296556298390),(1554,120960977551514),(1555,130302598029450),(1556,465521978879489530049099808910),(1557,1121514516997619865),(1558,72846562340433964538658987),(1559,16175128791),(1560,13651113095330339184727),(1562,842273747646120104),(1563,1135041812513841332),(1564,1089950282312196177),(1565,128658095980719),(1566,1080992019110305960),(1568,12618090910408166268953),(1570,113643749955257346237980728),(1571,500184299868763656465291255862),(1572,133605830647955),(1573,1099011914909573335),(1574,1094495120471548039),(1575,1044962122311188655),(1576,8191345281055143190685),(1577,6899906535768945041547),(1578,1085463728873414798),(1581,6899911046515666509959),(1582,5132063722038993922395282962063532),(1584,136903225057464),(1586,1058470170803429546),(1587,8670987630975357599883),(1588,1878064824006230066),(1589,626472622208523650349258932401),(1590,8781708649254872260778),(1591,76171182144862937689759914),(1592,999919527893614667),(1593,968375087236792467),(1594,1040432681274720431),(1595,8523238036351483216022),(1596,9298280542513306992820),(1597,8375664084311025746090),(1598,136901614297260),(1599,1139513522210095258),(1600,70373710807054),(1601,1094495120404078731),(1602,3039360),(1603,576524531696025650),(1604,70374851567633),(1605,846779546028318867),(1606,119857236893723),(1607,1288149350664855566),(1608,1292596872448065586),(1609,1139547611231748280),(1610,8486484121854260568154),(1611,16175194158),(1613,963872585039691799),(1614,1035927973074952214),(1616,183623408468015),(1617,1094495120404390089),(1618,1504258906229653551),(1619,1396163716999208998),(1620,1288061932712206361),(1621,131951059410991),(1622,134702725259445),(1623,19193520150),(1624,19193520154),(1625,83568722632727),(1626,837769598330101899),(1627,1099011913835569335),(1629,1076485117055426698),(1630,8781442908838773768327),(1631,10552501459652729757722),(1632,1058449279075877039),(1633,76473598089726430331855014),(1634,1914089222441812010),(1635,8523413698179507732623),(1636,213858971246598),(1637,1121530463808970936),(1638,136905573728409),(1639,1085466478122492072),(1640,132503232192687),(1641,8966135553199758000274),(1642,1396207697397170198),(1643,1121529914053157073),(1644,792729753094307879),(1645,213858702778378),(1646,16174997679),(1647,76473450493247045351481520),(1649,120960977617050),(1651,1139547611231649980),(1652,13872496542763753201720),(1653,157233853874183),(1654,1010267275345448851108805279782),(1657,9003105606937009897652),(1658,1139543212648169648),(1659,1089998668676251814),(1660,73451025250240728497700998),(1661,8892402629995650211985),(1662,1071985917487882413),(1663,1040432681274704047),(1664,4612203994514123972650),(1665,111829881547431942942285874),(1666,828762948696744074),(1667,1139544311555612853),(1668,576519582752784426),(1669,103916131229862),(1671,157236270161967),(1672,1085495617529675945),(1673,8929061902373466005673),(1676,157242377297934),(1677,8228076619823022727303),(1678,9298001285247925452954),(1679,130304678666394),(1681,1071953479478657070),(1682,11677990934),(1683,4722884447410435317786),(1684,8781492447334156582958),(1685,9187573052623585460403),(1686,1121515067961442473),(1687,11677990938),(1688,702640712814125072),(1689,8781695141206178603177),(1690,1425423),(1692,8781492448434943303822),(1693,166029410254886),(1694,166029477404714),(1695,8228072111824878878862),(1696,1085496717980688557),(1697,157236001628185),(1698,8781474434036165386382),(1699,8634040080387332194393),(1700,1139547609419391129),(1701,76473745663672971553325268),(1702,9335174031209408135340),(1703,10588949062300115591190),(1704,833266547921584281),(1706,9664061455),(1707,10134487087),(1708,183623811121199),(1709,200662080110598),(1711,8523238035800989048982),(1712,136904768684089),(1714,73148793777319922036564137),(1715,4722848401019082498074),(1716,183632468197390),(1717,981902378725490711),(1718,27506161791550352840015878),(1719,119857237680263),(1720,8670987650767372263578),(1721,9334894775043940892811),(1722,134702188298408),(1724,73450914358082912417685654),(1725,104576326562183575138156550),(1726,139100905865373),(1727,13651108582384393183282),(1729,74962367014719950362878150),(1730,34759827421229969580310534),(1732,98967926169768),(1733,128105185681579),(1734,108203104088588605979025455),(1735,157234122432526),(1736,157233854144537),(1737,1288077326143430681),(1738,8929075414271926919334),(1739,8191322754810601742471),(1740,481935743770640398),(1741,188572351553558),(1742,8965959893569615552647),(1743,69521425950599285541626006),(1744,9298276039463033053394),(1745,166029477404710),(1746,19194404911),(1747,4722911480553876947000),(1748,1103514962096447634),(1749,981886983817609243),(1750,576522881690107921),(1751,1288149350664855574),(1752,61484137663799689551095826077879853210),(1754,8781690634856765464745),(1755,28790972463),(1756,842273747645841542),(1757,74962256293718160435437736),(1758,1062978719843737770),(1759,9298212923639857995875),(1760,8781708621766947348622),(1761,19194372143),(1762,6936818041062511763590),(1763,8892402600856377434251),(1764,8929174493463661822102),(1765,6936818045460759527558),(1767,119854485659731),(1768,9335052420824926757018),(1769,1558374128561045530),(1770,8929278100440655380518),(1771,8892402596457726746766),(1772,1085468127255675049),(1773,16175054954),(1774,13355960682153648021546),(1775,139104597401805),(1776,842270998598467723),(1777,75264598469620857803808968),(1779,8634076146574324023435),(1780,73148756843296081651089613),(1781,66497856748214234832306316),(1782,8191345281056015605907),(1783,1396146674501730329),(1785,9039904513996642492614),(1787,76473708734152178757460168),(1788,8966171584196203208917),(1790,75264524673637914204905686),(1791,8191327264458147504329),(1792,128656887865482),(1794,76473450493254742402875596),(1795,136351656902713),(1797,576519582350270490),(1799,968374535668818064),(1802,1558296054712647739),(1806,16913465473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563551,get4 s2563551 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563551 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1da43a08b5b0e85 0x125c03880b50192 0x20443b7836715de 0x222427b84950db2) (w 0x178c21b86911002 0x11f43b2845308da 0xc9c28c825900fe 0x49424385270ed6)) (q (w 0x97e23d87670e5e 0xa861f2883d1ba5 0x127c130876f0716 0x196c3a086a518ea) (w 0x1d9416782d50eaa 0xc9c28c807f08fa 0x11ec3b385270ed6 0x220c12c827b016a))) (q (q (w 0x121c29a814b04be 0xade39781250322 0x128c1c588110541 0x17bc2d282a18ede) (w 0x1d9413d80b5056e 0x1fc23d876708fa 0x97c441852704b2 0x64424385350296)) (q (w 0x1d9215bc72f024a 0x11ec3b3847d0542 0x1ad427b42a180fe 0x289c1bf84951ba6) (w 0x32415085a50b16 0x97c44182b70e86 0x14d43b5814b064e 0x1d9424385190a4e)))) (q (q (q (w 0x64423d876708fa 0x273212fc72f024a 0x107438c80bd11f2 0x174c1fd8481084e) (w 0x49412c825f108e 0x1d9c23e87650e5e 0x52a092c07f08f6 0x173c21285ab08ee)) (q (w 0x11dc21942598ba6 0x97e23a84250b92 0x52c550808b0541 0x97c2e680a90b3a) (w 0x64423e876504b2 0x2a6092847500fe 0x2d4064827b0e85 0x17bc2d2825d0542))) (q (q (w 0x14d40a582dd1106 0x2a442384870a4e 0x64423e876508ea 0x12242e940a9824a) (w 0x14ac245856a824b 0x2c942e6825d0296 0x15d4092808b0542 0x2a44c58e1d0062)) (q (w 0x64423e87650bee 0x7442b6408b80fe 0x52c16b8d1f0592 0x262c70e812510d2) (w 0x3c403f81910bee 0x3d439781030eaa 0x1fe23d87670116 0x17bc16482d3141d))))) (q (q (q (q (w 0x1fc23a8d7d0be2 0x40c07a87550e5e 0x1d9c0c8808b01e2 0x125c3cc407f88f6) (w 0x2a66a788f28117 0x49617780611645 0x23a20c8cd5b0a49 0x2f4573868b0c5e)) (q (w 0x104c3b283fb0062 0x262c70e84270e32 0x1c042a28cfa84b3 0x2c8c03880670e82) (w 0x1c641b7899f170a 0x10942098765084e 0x37a44c583fb1c3a 0x231401885750826))) (q (q (w 0x1fc21182590ece 0x9664c58e1d084a 0xcd212fc07f0bf1 0x7c43a042a18696) (w 0xe2c4ed8b9e856f 0x124c2c7876706d2 0x1fc53c85cd0066 0x1d9417a82590aea)) (q (w 0x1dac2a18769092e 0x262c018825f0a82 0x27843b340339c3a 0x158c2498453118a) (w 0x1dac24b80330992 0x150c2a08a7b0ed2 0x15d403f876504be 0x96470e898b0062)))) (q (q (q (w 0x2f744bf84928067 0xb4e2a186df0962 0xb76033884b134d 0x15d453d82d30bf1) (w 0x387412c80330062 0x1fca018c98b00fe 0xc42ea87650716 0xa7c14e814a8067)) (q (w 0x1dbc481885084b3 0xa76018837f0716 0xb4e0188a830865 0x1d02219c423108d) (w 0x20341f04477840e 0x52c4988a3e8903 0x17ac2f7853505aa 0x2e8a243c8470062))) (q (q (w 0x16744158abb196e 0x10d41bf80330ede 0x1d9447986271076 0x1d9c42384530062) (w 0x6840c840338e32 0x2d9458b4191834e 0x1418141a780fe 0x15c40c384870982)) (q (w 0x1da40ce854309b6 0xb544fb84fb0296 0x23742f785190a6a 0x10e407881030eaa) (w 0x1a1c34188891076 0x12441e882e907f6 0xe2c251876b064e 0x102c3b281a70ede)))))) (q (q (q (q (q (w 0xf1c35f89070ece 0x1fc01883cf05d6 0x26cc3b443d1883a 0x102c3b283d11216) (w 0x1d9c0d3876f07f6 0xf3c1e386bf120e 0x69e175807f0062 0xbb445a831b14ed)) (q (w 0xf462318a5c879f 0x20ec46e84530861 0x27dc1c586830a32 0xf443b383271216) (w 0x1fc45a87690eca 0x121e3b583fb0062 0xf3a26cc47114b1 0x1afc24384a30a86))) (q (q (w 0x1dbc0d3803109b2 0x376a243c425079f 0x21cc2bb8769092e 0x1d2226cc07f0d06) (w 0x1c7c0c380bf04fe 0x1e3c05a890b0296 0x2fe3b2838b09b2 0x266c24b8c690d05)) (q (w 0x2d445887750f02 0x365413f8a4f057e 0x256410e814b030e 0x1c6c42744d983b2) (w 0x2fc26c874100e2 0x17142bf842703b2 0x1514535858f0b92 0x222c2f8849115ea)))) (q (q (q (w 0xc421d853308e2 0x1dbc1e78413090e 0xbd403f83fb034e 0x1da41e784130eca) (w 0xf3c01884870876 0x1714403887e817f 0x124401880bf0fea 0xae205fc3cf0846)) (q (w 0x1d5408181a3179a 0x170439e43cf859e 0xfec284864d0db6 0x381c01885eb0b1e) (w 0x2fc2ba801b0e86 0x13402d83588877 0x10e4078886b059a 0x10ec10e858d06fe))) (q (q (w 0xbb426486110d26 0x65c5318327093e 0x1d041e782db031a 0x13bc0d389ad0a8a) (w 0x6c3b5831b094a 0x2fc2f884910aea 0x2ec39343598062 0x1b8432985c104da)) (q (w 0x381c3a1815706b2 0x1dac1fd83cf14c6 0x13242f885eb0b1e 0x1d04277818d032e) (w 0x124425289ad0a8a 0x15d400d831b034e 0xb821acc031017e 0x2d4425982bf0242))))) (q (q (q (q (w 0x69c21583590ece 0x127c01885f11116 0x6c25284ef028a 0xd6618d80bf0aea) (w 0x9fc3a180c900b9 0x1054076876500e2 0x65c0c6874106b2 0x12944d684ef0a8a)) (q (w 0x6c0d383fb0062 0xc6c24880bf0aea 0x150c26d85b880bb 0x222c248805d0ed2) (w 0x327202ec0310be2 0x1d9413f87430192 0x37ba076c41501da 0x55c0f886410c1a))) (q (q (w 0x35543b48e070e86 0x63c07687190432 0x17c40ec814b030e 0x15143a080311116) (w 0x15ac2a185730412 0x15d400d849100ba 0x2d430d40ed817e 0x3b4561827f0eaa)) (q (w 0x61c10485430ed6 0x52c10c8d55031e 0x2fc44585f103b2 0x15143a085730062) (w 0x176248805d0ad6 0x1312076cb851645 0x2c8c0a68b850a86 0x1d941fd80bd0fee)))) (q (q (q (w 0xbb4189831b116a 0x107c38c8741034e 0x866018805d0a66 0x864104885f01d9) (w 0xfec3a0871900e2 0x1d940d382ed083e 0xc402e8533116a 0x52a02ec07f16b2)) (q (w 0x282426d85f103b2 0x2bec29387f519ea 0x69c248805d1486 0x2fc2ba801b0062) (w 0x30ec6a5401b891a 0x211c20e841300fe 0x10b427980310036 0x2fe2a5825e80bb))) (q (q (w 0x1d941fd8b8517a5 0xc9c00d88470826 0x4404981a881db 0x2b7c27e82b30396) (w 0xbd44fb84af007e 0x20043c6897b092e 0x21cc34388890f7e 0xf84341883b0872)) (q (w 0x1da2049c3270716 0x3b4049855313ee 0xe2c0f383fb017e 0x104c3b2805d0ede) (w 0x1d9405e801b108e 0x211c21387190826 0x2f438c405d8036 0x104c3b284270127))))))) (q (q (q (q (q (q (w 0xf8205fc01b108e 0xfec1c580bf0fa6 0x109c38c84130eca 0x1743a0801b108e) (w 0x13dc3b186b8817f 0x26046a58519092a 0x104c3b280bf0ede 0xbb423884270e32)) (q (w 0x6c2198847083a 0x1d04193842d0062 0x1a141f0405d80ba 0x2adc227837f01e2) (w 0x69469d40bf869a 0x18242a5814d0e82 0x19b425e84c30832 0xbdc1788b850c56))) (q (q (w 0x2f4237813105de 0xcec213871907f6 0x17ac2e284f30946 0x1743b3807f1bd2) (w 0x10cc20e82ed08e2 0x1dbc1c1838f0062 0x6c42384130eca 0x3c405e81310902)) (q (w 0x1c643b283fb1162 0x1fc21982ed084e 0x104c02e8767083a 0x1d02076c01b108e) (w 0x21cc6a18db1189e 0x1a1c341862f1112 0xfec05e83e10d16 0x128c21387190eca)))) (q (q (q (w 0x104c6f485eb0b8a 0x1074176847100fe 0x6c42380310866 0x111c1d8800511c2) (w 0x1fc52580ed06fe 0x107417684710826 0x1d9c2798433108e 0x3b600d803100ba)) (q (w 0x3b44c080bd017d 0xfec03f805d0ece 0x109c38c84130eca 0x211c20e82ed08e2) (w 0x176018801b0866 0x1d9c05e865d0151 0x26042f8876f149a 0x11c402e876b0a5a))) (q (q (w 0x10743b2871905da 0x211c2198413084e 0xc42ea83fb0036 0x17609f87188037) (w 0x2b9c345862f139a 0x1c645c2846e8153 0xf64423813f09ba 0x256c4b789b6817f)) (q (w 0x2fc403899d119a 0x2a43b788450b3a 0x1fc09e872f01ea 0x2a6423801b0062) (w 0x20041f08bb306c5 0x18ac17b82f11016 0x19c09a82dd0c52 0x1db4054870106da))))) (q (q (q (q (w 0x1dac2a38a828153 0xd2409d872f15e2 0x201c176814b0926 0x206c3b4842915c6) (w 0x1db403f836d00ce 0x16a4415876f1a92 0x2f438c829b0ba2 0x2a406487430036)) (q (w 0x1c0205fc8470062 0x1c6405f80ed827e 0x1da2054c0a9017a 0x15544b784950952) (w 0x1dbc03783651a96 0x1e845d983db0ed6 0x20044c48e15122a 0x18ac3aa883b1142))) (q (q (w 0x273401986270c52 0xc1c09f8719017a 0x1754229880708da 0xf64216876d108e) (w 0x4f439780f50152 0xce03f80310036 0x2fe2e888eb05a5 0xc843b481a78a8e)) (q (w 0x29941b18b7b0ed6 0x124c5df85a906d2 0x18ac40080bd108e 0xcc09f8719139a) (w 0xc400d813d0e5e 0xc84169421980fe 0x17444758dd30872 0x10b400d829d0a96)))) (q (q (q (w 0x2b1c42380310b52 0x20ec10c80710e82 0x2efc38c89cd0c4e 0xcc249813f06e2) (w 0x1fc09e872f01ea 0xce423801b0062 0x2b8c5418d490295 0x1dac5c283210a8e)) (q (w 0x2bc444281411396 0x211c018811901ea 0xcc38083d90eda 0x117421a42198036) (w 0x240431980fd0d32 0x20ec40083630646 0x189c31583db05ee 0x100c1ff813505ba))) (q (q (w 0x1cbc09d8719017a 0x2a401885d50432 0x1c04033876d06da 0xf6c4f142198066) (w 0x1cbc07a88851672 0x19c10c845308ea 0xc405480330e02 0x20243a040338eda)) (q (w 0x4cc2bb8071092e 0x1a54347862f054e 0x2a607a807f086a 0x15242ab87eb0e81) (w 0x14544cb8365033a 0x35ec3b5832100de 0x20ec4008be3086e 0x2d409886270c56)))))) (q (q (q (q (q (w 0x178c054837f07ea 0xc5407a85cd0b1e 0x1dbc250876905de 0xc1c5298a130e5e) (w 0x11b423884750052 0xc403f8453100e 0x1d94216876d0036 0x69a054c8470066)) (q (w 0xd842d4876b0642 0x1c044008bbf173e 0xc1409888850c56 0x253405a82ef0622) (w 0x1db401883f507e6 0xda442380330eca 0x1fc00d80a90926 0x6c05f41a781ea))) (q (q (w 0x2b8c0a040bf908e 0x16ac2d4814b177e 0xc42a38a83017e 0x1fc00d8493108e) (w 0x2c0c075882a817f 0x50444282ef1426 0x1db40188bbf0e02 0x211c0198765085a)) (q (w 0x1fc00d80a90926 0x2fa10cc0f50232 0x10b46e984390642 0x12d4601800884bf) (w 0xfdc51e874102de 0x2ad405a80710e86 0x1a5431781310266 0x21409f871904be)))) (q (q (q (w 0x2fec563839d0b9a 0x69c1bf82190b52 0x1d94018811901ea 0x2a424988470066) (w 0x30f2042c07f0036 0x20ac422896f032e 0xc9c177876b1426 0x1db401889cb1322)) (q (w 0x211c0198765085a 0x1c04486849306d2 0x2a4042872f027a 0x17c20d3c07f0036) (w 0x19746738a5112ba 0x214397890d034e 0xcc3b280a90926 0xc42ea807f085a))) (q (q (w 0x2492019c8470036 0x2efc45b8701016a 0x6c24983690732 0x1fc2278321089a) (w 0x269c5678062810b 0x19c1b1867b0c5e 0x2efc176870118c2 0xd241908369108e)) (q (w 0x175401987f30926 0x18e00d807f0062 0x18c2d4890908cd 0x211c00d80850eca) (w 0x1d9c2ea87f3089e 0x21603f80310066 0xddc1b880bf1401 0x124c4238031027a))))) (q (q (q (q (w 0x2802054c01b00fe 0x260436b831912b6 0x2a45fd83b1108a 0x111c05283e5170a) (w 0x124c018884706fe 0x2fe3b2801b00fe 0x2fec473813f16cd 0x2fc22480630b52)) (q (w 0x1d942498767108e 0x1fcc09886291016 0x6c01885d50066 0x2fe04280f100fe) (w 0x18c19b896f158d 0x124c42380590692 0xc42ea80330fe6 0x69e042801b00fe))) (q (q (w 0x16745578ab30295 0x2a45528bfb0762 0x2c7c1bf83e5170a 0x202c05f81a70892) (w 0x1d9c42381310c52 0x175401987f30926 0x3c403f801b0062 0x292a054c765010a)) (q (w 0xa6c5fd882b00c6 0x32438c8743027e 0x211c3b280a9017a 0xcc3f984930ece) (w 0x6c03f80310baa 0x35c085814080c7 0x89c57040a981a6 0x314409087550bde)))) (q (q (q (w 0xc403f844906fe 0x15ec1138754817f 0x242c782ed0662 0x3ac06885d118c2) (w 0x2a43a180bf0282 0x189c177887307ee 0x2efc38086f11322 0x1f2c1bf83990ede)) (q (w 0x1d9c4238449163e 0xcc3f9849306d2 0x1fc00d80310baa 0x2a6031808501e2) (w 0x2a402c844713f5 0xcc3b3808500c6 0xcd2019c01b00fe 0x149c4834059800e))) (q (q (w 0x2f941d640638a66 0x15ec5068434810b 0x28ea054c21d01e2 0x2fe2318807091e) (w 0x1fcc0148a3b08e5 0x114c2318807091e 0x34601880330baa 0x42e3b58df310fd)) (q (w 0xbbc4008363064e 0x3d459c89910c56 0x2f7403380310ece 0x6c03f849306d2) (w 0x212437841a78066 0x2cf419080f106c6 0xdd40d383990892 0x3442498bdd06d2)))))))) (q (q (q (q (q (q (q (w 0x4ec380872f00ce 0xc400d8033027e 0x1c406841a780fe 0x284c18a8bf50e82) (w 0x11d440380290282 0x6c019846308da 0x3460d3807f0062 0xb6c2fc85610be1)) (q (w 0xc9c177810a8433 0x18ac400836306ca 0x1d541b48bdd0fbe 0x124c1bd81410432) (w 0xcc0d380d10036 0x17c2085c07f0062 0xe646e880630242 0x1c04033810b0ece))) (q (q (w 0x124c5ee837b0282 0x6c01981a701a2 0x1b1a031c07f0062 0x112459e832101e2) (w 0x42e4ba876881a3 0x1d94078899105ea 0x128c1bd870100c6 0x15942b0887f073e)) (q (w 0xdd406883cb0bd6 0xc424788bb06d2 0x42a0d3c03300fe 0x224c439887d092e) (w 0x113c19083630ce6 0x1dac2b08565034e 0x21fc2f5876f0946 0x18c06883cb073e)))) (q (q (q (w 0xc4247837506d2 0x34601988bb00fe 0x1c64085c13b0e5d 0x69e09a8b39017a) (w 0x163c24a8c310edd 0x149c43f8e051332 0xc9c3b4876b0a86 0x21cc400836316f6)) (q (w 0x1d9c0d386270c56 0xdbc24788bb01a2 0x1d94018803306d2 0x28143b440d180c6) (w 0x381451984c9092a 0x149c2a080bf1556 0x18a4450847108da 0x124c2318767034e))) (q (q (w 0xcc031876501a2 0x11cc03f80310036 0x114c23184750ece 0xc400d80d10926) (w 0x1343f640bf80fe 0x24540438755184e 0xc742f4876b0ece 0x114c2318807017a)) (q (w 0x1c642b8856f19ea 0x4f409f82150926 0x1d04380854506f6 0x2fc030807100ce) (w 0xc403f80630eca 0x1cc200dc0330036 0x4ec39540318e26 0x4cc6b5871b01ea))))) (q (q (q (q (w 0x124a019c135159e 0x18ac22988011ad2 0x18e19381331b32 0xf9203fc01b0f6d) (w 0x7ac3ac40bf8716 0xd244cb40d19b5e 0x32142bc41a78a1a 0x8660b08bc283d7)) (q (w 0x269212fc1b10295 0x116407c429d880a 0x9840b2814a81f3 0x9d402a8c67111a) (w 0x17dc24e8b091652 0x2faa13ac1b908f6 0xb4e2fb8c1f198e 0x279216ec68907c9))) (q (q (w 0x6c3d8431385b2 0x4bc1ee8366863b 0x6c49a43598cf2 0x17dc3f68d2e86c3) (w 0x5240a28a0f03ba 0xb642f88d1f01e2 0xdd61c58c8686df 0x35b21b7c01b06dd)) (q (w 0x115c22a84390656 0x1b0417b82f11076 0xe2c1938663126a 0x4bc1af83e48657) (w 0xbbc67b43838872 0xe7646786f4871f 0xeb626d85430ae1 0x24e21e7c0270605)))) (q (q (q (w 0x13121eec51b0bfa 0x81c0c980611342 0xfce0b2854b153a 0x26bc0528445075d) (w 0x8d413082c70b1a 0x7840ee8cc084c3 0x10a60538242883b 0x1852219c13f0e35)) (q (w 0xc441e744358036 0x5941d682050982 0xe721d6c54509b6 0x215c6e9439d864e) (w 0x1d2c1c58178879f 0x4ca0bcc74f0e8e 0x257c3b4443b80c2 0x3c0d0886e888b))) (q (q (w 0x1ed409982b90082 0x24d440187b10c22 0x6862c889468083 0x37da15cc49d1651) (w 0x44c22644478822 0x104c25841138892 0x7fa224c47d12aa 0x33c13b8b4900a2)) (q (w 0x11be20287bc88cf 0x300c10380730435 0x120600d87b488e7 0xd82243c32b0f05) (w 0x116439b448d90e6 0x35ac1f1448f8f36 0x40c3af449195d2 0x84c54e44af8f06)))))) (q (q (q (q (q (w 0x43c37c8ba08963 0xf3409444b3800e 0x12f62358c50896b 0x1f42260c1150591) (w 0x6e42a48203030e 0x17bc48d8a9089b3 0x2a742508ba689cf 0x13640dc821100e6)) (q (w 0x104c66680da89fb 0x145600d8a568a13 0x13b4174831b0b65 0x14c6117823b18f2) (w 0x8bc6ec8ccf16d5 0x7ae24b81ea8a67 0xe2c246c48d0af5 0x150e00d8d568a73))) (q (q (w 0x201c2f8836d0ab9 0x174c63c876d0846 0x35140c982130e02 0x8246c4801b057a) (w 0x8bc11d8d1b07a6 0x9cc2fb8db91832 0x154e54f82c88847 0x2d42aac01b1a49)) (q (w 0x34f2211c4230aaf 0x6c5bc455d9956 0xec41e385d08ac3 0x19743b34563986e) (w 0x36240ec85528acb 0x6c05a81930296 0x8bc139823b18f2 0x15b628d876a8aa7)))) (q (q (q (w 0x156a2b9c01b0d89 0x1dd22bbc01b0ada 0x4f43988ba101ea 0x1e022bfc0f10e06) (w 0x13ec1f287970716 0x2e840ce835b06ba 0x1f42bf8d2503fe 0x224c3da87b701e2)) (q (w 0x6c379880b06c2 0x2fa03ec01b0ab2 0x15b403e40bf85ea 0x70203ec5730aee) (w 0x1dca0eac08703aa 0x9dc05a876d00fa 0x35c2b184231832 0x31e426482391b72))) (q (q (w 0x154c11782730476 0x154e330876480fb 0xc4c50045638ede 0x137c26e814b100e) (w 0x11c4189456d99ee 0x1ed40fc87d68627 0x17c44ad85c50336 0x15ce1898471176a)) (q (w 0xafc5d085650f69 0xec4189814b0ae6 0xec62ea801b05d6 0x52c23a81ad0981) (w 0x3184274849303b6 0x174c56382ed07a2 0x15b42a683b1084a 0x8e411d807d0bf2))))) (q (q (q (q (w 0x35c13b80b5045e 0x9cc211802b003a 0x1f442aa401d9b72 0x36e460c801d04ee) (w 0x155200ec273016a 0x7405a85f90a8a 0x6dc299401d8846 0x103421080da80fb)) (q (w 0x9dc03e855683b7 0x2dcc3c0407d803a 0x2dcc39b43b18f0a 0x10361d880f50e76) (w 0x103439a80f50efd 0x6c1b087b510e6 0xcc2210c58f081b 0x174c2e781db1382))) (q (q (w 0x17840ec814b0326 0x44423f8b010a2a 0xc11782390476 0x2bda0edc273003a) (w 0xf2c1d944218842 0x108c4218c008847 0x104c23e85d10ba6 0x36c139823b03b6)) (q (w 0x1d0411c801d0006 0x119c2a5842083b7 0x87458085f90222 0x76c00180b50476) (w 0x9dc4138b97036e 0x108603e8741003a 0x21540ff81930a61 0x8bc11d8c790a2a)))) (q (q (q (w 0x6dc03e827704e6 0x291c210407d803a 0x2e5c59e840c8843 0x35cc0ca849b09d2) (w 0x87415f82d905b6 0x1d0403e801d016a 0x34c66688950b1e 0x109c2e9823b0472)) (q (w 0x1f4210827303b6 0x192200ec01d0e82 0x2d4240407d837a 0x6560d981e481a7) (w 0x17420d9c0f101a5 0x150c00e41db8a12 0x6f443b8442803b 0x103623e876483cb))) (q (q (w 0x1d92210c1b91b79 0x1d9c38c872f139a 0x108e00d87b10c22 0xd92221ccd70c7d) (w 0x21a40a5446786da 0x1684665449b8312 0x5844e84509852a 0x118c08a45318296)) (q (w 0x15ce00e827e8adb 0x170a2bbc0251b39 0x74c3d5457f880a 0x74c24d45a98cce) (w 0x1eac00445ab91b6 0x16a465d88f48b5b 0x16a600386670142 0x9ec14085ab1571))))))) (q (q (q (q (q (q (w 0x12e43e145ab8476 0xa042d58c4910da 0x12e611d80050b52 0x1d943b78d030ecd) (w 0x1dba2d4c76b0ed2 0x6c3b5876903d6 0x16ce01b808683d7 0x29622dccd111731)) (q (w 0x22d45ee446988d2 0x15cc13c45c188c6 0x17260b382990ae7 0x127a2d6c3c90b59) (w 0xfe65a883a507f2 0x371a2f0c2db1471 0x11fc41845fd8a8a 0x189e23f87ca8c37))) (q (q (w 0x37b2314c547170d 0xbac428462b88fe 0x190614988f68c73 0xcba324c54b15d9) (w 0x152c593432f8a82 0x193e1738d968c9b 0x1082329c0070dc9 0xba46f1441d883a)) (q (w 0x112e050844a8cb7 0x20ca330c2e91329 0xf642484667800e 0xeb610983ac87b3) (w 0x3032248c47d0b81 0x152445145c18036 0x1f6524807c8ce7 0x37522ffc5ff1b4d)))) (q (q (q (w 0x150470246758036 0x6862fd81a08cf7 0x111a2fdc295150d 0x6c54244478826) (w 0xf4623d83d08d07 0x3782339c1b90ce5 0x47c05946858222 0x47e06482168167)) (q (w 0x324a10bc40f0e81 0xe64248440f9a66 0x1a1e0eb885c8923 0x1840388dc10e81) (w 0x1a3e0b087408d17 0x2ca2348c1ff0a99 0x11041504695836a 0x1a8e05a807e8d33))) (q (q (w 0x1362352c6110639 0x220c0a546b390f2 0x1ace3598ba68d6b 0x2f140a584db0c99) (w 0xae465a8b568d7f 0x36ec0d8841d1726 0x107624e86bf0296 0x83c2b78c130a25)) (q (w 0x14ae29581b10fd2 0x80a35fc53f132d 0x15aa101c87918de 0x14a40d3856f1b16) (w 0x21dc16445298a02 0x412360c5f71652 0x64c54e410585b6 0x6c415c464d8c9a))))) (q (q (q (q (w 0xd5c1a7850c8573 0x36ac099434f8bee 0x21dc08b46c5991e 0x17dc1018b28822f) (w 0xea411f858c8407 0x1b3e0c389608d8f 0x1b46002800700ed 0x8b236bcbfd0f11)) (q (w 0x24ec3c3422d8492 0x14a6294867a8493 0x34ea370cd3f0e81 0x7844c046e59032) (w 0x19ac35c46f999ce 0x1c0464487548cd7 0x3112389c01b0ece 0x64c2b547318f72))) (q (q (w 0x13622b5c5f70ade 0x1cee09a874100c2 0x252c3db810102a9 0x55605d89c30f6a) (w 0x114239ec5a51641 0x145a3a2c44f16e2 0x1eea3afc50d141e 0xa362038409051a)) (q (w 0x4fc39789f50e01 0x124a203c01b0276 0x22204c8b30822 0x104614986410faa) (w 0x174a320c0c90e91 0x25b40bb4763884a 0x27e422645a18b42 0xe944a6833307ea)))) (q (q (q (w 0x1d7a3c6c47d0c4e 0xbd4320478f8b42 0x11ca3d0c3e107be 0x84c10c44738376) (w 0x116e1a3845a8433 0x33323d5c19d0739 0x2bc43a547b98536 0x1cae3a6872b0dfa)) (q (w 0x1db43b48aeb0ee1 0x6c69347bb8036 0x1f2e00d86f48f87 0x1dba3e9c8191b45) (w 0x1f560ec81dd175e 0x1f5e59684750e5d 0x1f5c3b384530ec1 0x2cb423187d50036))) (q (q (w 0x2cb423187668ec3 0x6c59684530d1a 0xb141c580a88d1b 0x1a3439687330592) (w 0x118c23a845303a2 0x77459685ed0b1e 0x1d943ea876103b2 0x1a3600d89be8153)) (q (w 0x15240038557182d 0x118c238850f0102 0x1daa238c4a108fa 0x11d422984710d1a) (w 0xbec17e84630ece 0x2a423e8a13100e 0x7440ec81dd175e 0x2a6596846308da)))))) (q (q (q (q (q (w 0x1db4380836d0f75 0xbd424b895e85fb 0x155e28d86b088e3 0x36aa316c01b0c59) (w 0x15c4572468d991a 0x65c14c82bd0372 0x9fc14082010d8a 0x17dc69f816100c2)) (q (w 0xc20b0c6cf028a 0x201a018c0711672 0x167447546b189ba 0x1cce6a1873a8e5b) (w 0x1d3c3c281550e49 0x1d9405e84808e77 0x11ec346874f88fa 0x101c3b347618e32))) (q (q (w 0x6c3d983ce880f 0x1d8423d8406879f 0xd663088358880f 0x1dfc3c382f512bd) (w 0x240420087508ec3 0x32406380c304f6 0xf7c1f283bf016a 0x184038850687bf)) (q (w 0x283c0ee85078bee 0x1bc437e47b38296 0x1ed43d880c90c22 0x6fc0b282d28f77) (w 0x1cb20dfc5f7093a 0x4f438242d3884a 0x11ec08189a70e5b 0x35143a047d5880e)))) (q (q (q (w 0x1843a180710e02 0x1a943ea81308faf 0x1fae3d4871c8fd3 0x1bdc24cc499152d) (w 0x1a7c22e83c3077e 0xca430086070d2e 0x1a7421c8e150646 0x40c1c5831d0d26)) (q (w 0x30c38e87250036 0x17543f480c7017a 0x1d9423d84070232 0x1f54479432388fa) (w 0xf0e23e8765017a 0x1a7419387b306b1 0x2a8416f87210be2 0x40c349873d0296))) (q (q (w 0x184370445d8e3a 0x2d422e87df1a1e 0xf0c38e87150fd6 0x1d9423d87b10c22) (w 0x1214203832308fa 0x231c3cc43238036 0x231c3c343c38e42 0x1d041e188910e3a)) (q (w 0x1b74136814d1796 0x1bcc28c88930caa 0x1b8c2f883610bea 0x1be455082df0b1e) (w 0x32cc242847b1566 0x6c23e87650646 0xcfc1c042df880e 0xc3c1ed806b00de))))) (q (q (q (q (w 0x16f43de812f17c6 0x1c7439381030d3a 0x1b743d886790c22 0x5543c3412f8de6) (w 0x20ec1e1812f118e 0x87c37986dd06c2 0x6c65986e31296 0x26dc19d82e4825f)) (q (w 0x13142cc84db0daa 0xf8417783090782 0x162c24f837f07ca 0x534097858f19e6) (w 0x252c136821d043e 0x98c2fb85d50dc6 0x1a242fa86550aea 0x4be659801b0f62))) (q (q (w 0xf8c26f82ef081d 0x23ac67983fb093e 0x1ec4344812f0b3a 0x6c65982630bee) (w 0x260429682d2825f 0x1ef43c84155890a 0x311439142d39282 0xb4c3b884050456)) (q (w 0x1b8c00d86f30dba 0x377c296858f037e 0x5543b28cb307d6 0x121439e847d0296) (w 0x1cc438f422b880e 0x11ec124846f0e46 0xb4e00d847d0eca 0xb9629389991195)))) (q (q (q (w 0x1da2124c01b0491 0xcee202876d0bfe 0x1bcc17a88a112bd 0x125419d87230e3e) (w 0x6c169858f19e6 0x92411582e50dc6 0x52c131812f02aa 0x101c242873d05be)) (q (w 0x11f43b283231966 0x59410b42d388f6 0x6fc6798cc3029a 0x8ac17282d3093a) (w 0x52c09781550dc6 0x121423d873d05be 0xc8c6598263080e 0x1cea097c47d0eca))) (q (q (w 0x98c4a58227043e 0x11ec37181558036 0x11f43b283231966 0xa0c0aa41bf825e) (w 0x1dba0aac7651966 0xd84439876716c2 0x11f43b2847b0b1e 0x158a10bc12f0646)) (q (w 0x17441fd87b10d12 0x6fc00d821702aa 0x11ec1918cb3025e 0x1bfa097c47d0eca) (w 0x101c3db8067027a 0x4bc23e8c9b0036 0x5e2097c4070276 0x55605a80c90f8a))))))))) (q (q (q (q (q (q (q (q (w 0x19020dfcc070e81 0x321c1f28267095a 0x1d0c5c2876f0716 0x15cc34488a10eca) (w 0x13240c687b10de6 0x23ac2e9858f0036 0x4bc23e829f15c6 0x6fa10bc47b0ece)) (q (w 0x17dc3db8caf00c2 0x1c6c0dfc7b10c22 0x11f40cb818d0ae6 0x1eda10fc01b025e) (w 0x624115c01b09fe 0x174c23e8aa30e36 0x35340a58217043e 0x1224242812f151e))) (q (q (w 0x1db42338700842f 0x1ec467b867905de 0x59454e801b0326 0x1acc26c84a100c2) (w 0x87e2fb81b909fa 0x1d9438c80bd0aa9 0x11f410f8079027e 0x31da03cc47b025e)) (q (w 0x184409781971b86 0x1c44f9429f863a 0x16c44f3872f0ece 0x4bc242830305d2) (w 0xb4e23e847b0036 0xa7e0b4829f1751 0x156c18c80871955 0x13240c9819909d6)))) (q (q (q (w 0x122418f42df8036 0x32ac17e403b8076 0xb9600d86150d86 0xf5a01dc3770075) (w 0x4fc05782fd8912 0xb7c172803b159a 0xed416482db0bca 0x14640038877009e)) (q (w 0x12842878b290a2e 0x1d042fb82d3053e 0x6c30a86c3043e 0x52c03c847d042e) (w 0x2be23d8485025e 0x1564264890f19ed 0x4f402f429f8036 0x35fc38242df810e))) (q (q (w 0x87416f8c390e06 0x8401587c50d9e 0xda4001847b08fa 0x156c16f8caa863f) (w 0x2ea426481930332 0xa7c1b4836d063e 0x17dc19a85130a32 0x19e41b088730036)) (q (w 0x128424a8167063a 0x59e23d80031652 0x59c17382eb1599 0x87c3a08079015e) (w 0x1854361812f0296 0x1e610b847b0036 0x2be0028d6f1481 0xc743088da51481))))) (q (q (q (q (w 0x52c10f874100f2 0xbf20b3c47b025e 0xbac19a85130bca 0xbf6242847b0bee) (w 0xbf456684e10075 0x1d046db831c8077 0xbf623d812f043e 0x2ca425082170075)) (q (w 0x373c2be403b88f6 0x29c04c803b0e1a 0x125417e82cd043a 0xb4c0b380071652) (w 0x1d9427382db015e 0x18441b0887300f2 0x52c10f8741063a 0x85c23d812f090a))) (q (q (w 0xb7a01dc76d08fa 0xa7c010819306d2 0x1f244ba8cc716fe 0x19e430a86c30bee) (w 0x8623e801b0f62 0x32841b2815906d5 0x1c4408876914e2 0x13ac3b2876f0ece)) (q (w 0x19e469d814d0042 0x20642ae87b10d12 0x11ec23e801b0bea 0x350c09f87228043) (w 0xba41db80210ef6 0x146429685030b62 0x18440de85f10bde 0x87c3a0855d0f62)))) (q (q (q (w 0x67409784850296 0x6c2fa88190076 0x8623d847d042e 0x1d9c038865d0265) (w 0x1ec43a086110042 0x52c10f85d50036 0x1a0a010c47b025e 0x34ec0a68c1f04f2)) (q (w 0x6c2fa87411032 0x9740ce81b90a06 0x220c16a85ef058a 0x17dc01081471116) (w 0x8610b812f090a 0xee3c1839d0f29 0xe2c17a83df0871 0x1de43cb878b1a4e))) (q (q (w 0x1a241b0883b073a 0x1e0203cc01b0f62 0x1dd43c28761192a 0x25d401d80790133) (w 0x67463f84f101e2 0x246c0a3888305ce 0x2b9428c853b04ba 0x128c2fb85f10bde)) (q (w 0xee00d86f31142 0x6c32e81550f69 0x17543b283611076 0xec16a814b0ece) (w 0x85c0108485025e 0x1d0203cc47d08f6 0x1cac0b08a2905ca 0x6c3d886110192)))))) (q (q (q (q (q (w 0xb9c4db40af816a 0x5565fd88130b62 0x2be3b380af0ec9 0x2bc09889a71a61) (w 0x184424281550282 0x11ec00d87670f62 0x84428340af88fa 0x184401887b70e82)) (q (w 0x1d020aac01b0f62 0x2d438d81230062 0x1ec4308813f02aa 0xaf4057847d0036) (w 0xb6c0a5876700f2 0x11ec097803b05aa 0x121410b802108fa 0x32403088148043))) (q (q (w 0x6243b28179040a 0x9740a58213052e 0x255c0bc403b8bee 0x3c401d8d050eca) (w 0x4bc16386eb105e 0xd8441d84850bde 0x11ec00d87b10c22 0x1e5a01dc47d0042)) (q (w 0x1e61ce877906ea 0x249c3bf89311ad5 0x128c03c87050762 0x2be1b088730036) (w 0x37640788cb10e81 0x67454882c90247 0x1ad4441813f015e 0x1464097803b043a)))) (q (q (q (w 0x12142f7858f0be2 0x11ec00d87b10c22 0x52a01dc47d0042 0x246c54882c90246) (w 0x184424285ef025e 0x2be010801b0f62 0x1e5c6a38c410e41 0x2ba091c7990ef2)) (q (w 0x48c2f885190f56 0x1a2401d84850ece 0x85c23d801b0f62 0x19741e7403b88fa) (w 0x1d9c23e876508f6 0xee23d85d50076 0x15aa057cd430e31 0x149c504814b0916))) (q (q (w 0x8624280210076 0x32459c86f10fad 0xee3d887b50c22 0x1d943b3865d0e5e) (w 0x48e00d85f70baa 0x18403884d90e81 0x1bd444484f682ab 0x6c3b3876b064e)) (q (w 0x2e1427087ac82c3 0x11f4091416785de 0x52c09782db08f6 0x23d2091c12f05aa) (w 0x1720bcc7d90a06 0x119c5d987010516 0x5e43a1867706ce 0x6c002800b1246))))) (q (q (q (q (w 0x11ec3b3847d0eca 0xea0bcc2ed060e 0x5e446a872f01ea 0x5543b682ed02ce) (w 0x17c42fb85270a5a 0x16940a585a30b1e 0x6c09781230bde 0x12143b280210ece)) (q (w 0x85c3b8847d08f6 0x18403884768077 0x3241378815029a 0xb243a1821d01e2) (w 0x67432a87d9058a 0xec3b5839d0bea 0x17dc00d87650ece 0x84097847b08fa))) (q (q (w 0x121409185f10a32 0xb142c086c08043 0xc741ac86a88077 0x48e038832706c2) (w 0x820aac01b0f75 0x86242812f06de 0x9c426180610d21 0x318418883190266)) (q (w 0x17e450084250926 0x1ec430884a30042 0x77454683130036 0xb1416480f10a6a) (w 0x4be16c85f103ae 0x18dc546831317b5 0xb642f881d7058a 0x35ba0b3cab3025e)))) (q (q (q (w 0x1d9a0bcc021121a 0x1d045fd813f0062 0xc600d87b10c22 0x1d9c1c881a900f1) (w 0x4cc32b806f190e 0x79c42a876d0ab2 0x1bd4308860f0062 0xf462980510f62)) (q (w 0x7140a281790012 0x14642c782ab0036 0x3c4162821d166a 0x14d454681d70592) (w 0xda42d882d90be2 0x2acc09788810926 0xc60b380210292 0x4bc01880d31845))) (q (q (w 0x3c455981490042 0xb642f881d70592 0x6d403e80808063 0x118c16c83130a5e) (w 0x2a40ca403d8062 0xb64189804b084a 0x322c0d682c9022a 0x844f785f90a9a)) (q (w 0x118c23a82d90292 0x1dfa025c03d0062 0x1e1c3c0877508e2 0x1e5c693877880f3) (w 0x20ec450809917c6 0x367c60e83610de6 0x1db40ff8c2904ee 0x114c00d85f90a9a))))))) (q (q (q (q (q (q (w 0xb2402880f1058a 0x11b459a83b3142a 0x12c2f181dd03ae 0xc423a8463007a) (w 0x294a025c02105b2 0x20dc643407d916a 0x114c16c838b1a4e 0x1d94018858f0036)) (q (w 0x6c70587788103 0x1fbc16480f11a4e 0xf422982d90102 0x1fcc3b780310036) (w 0x201a01ec0310baa 0x84025803d00fa 0xf601884630626 0x11b440388bb17a9))) (q (q (w 0x16bc29a84250152 0xb641898031007a 0x17c423a856c8063 0xf2455c84b903ae) (w 0xb6401885f90fb2 0xa6c57f40318042 0x1c04655889c807b 0x226c014404b8eda)) (q (w 0x2062ba8a7a80fb 0x26619e834509ed 0x2a60c281810955 0x39667380e51055) (w 0x45611e809d1039 0x1352097cbb10e95 0x2e1464041678d5e 0x151c5c141798036)))) (q (q (q (w 0x65631e81aa830b 0x3920d5c7e31609 0xc9c0bc40e58df2 0x19ea0bcc7670ed6) (w 0x85e2a085271422 0xbb210fc4cb1b19 0x1cba13ccb1d17d2 0x1c646c9828b827a)) (q (w 0x1de44798720853f 0x75652d81d485a7 0x30d216fc13b0e3d 0xb9613f8281032e) (w 0xbf625788f30e45 0x23ca189c0051811 0x16aa18fc7290976 0x23d466980a50142))) (q (q (w 0x36844a643238476 0x12fc0cb8c1e8677 0xd160678312867f 0x174a1acc3d50a1d) (w 0x1b7a1b5c4e515ae 0x2ec3d4436f9bfe 0x1a7c2ca849886eb 0xca419386071202)) (q (w 0xe462a5885a8703 0xd921d8c23319a5 0x7ee03081fb071e 0x33021c7c6711701) (w 0x6e42a4835918de 0x1ed40488438876b 0xede3d8869301fa 0x173a1e1c5451bad))))) (q (q (q (q (w 0xf260dc8b891236 0x17e21eaccdf10fd 0x30c1c143db8042 0x136c61640c3871a) (w 0x84c2fb83ad0962 0xe36129881c8707 0x31ea1efc19d03fd 0x2e240a543e183b2)) (q (w 0x14cc258820f18ea 0xfae2a5816f0402 0x80463a83e10589 0x1f321f0c54b02de) (w 0xdb467b83630992 0x20a41908701004e 0x30d40ec8cfd041a 0x1f44030801b031e))) (q (q (w 0x152c11d82010412 0x6e41f5876d02de 0x269c42483f2880f 0x1cc3f8870106da) (w 0x2d6c60c80b50012 0x5bc3e88239080e 0xfae0dc83eb0eda 0x2741e988770011)) (q (w 0xfac40e8b0507c2 0x188a1f0c54b0372 0xa4c4298b5907e2 0x33f410d814b0ace) (w 0x5bc100881d0a26 0x1cc2a58c751716 0x7ea1f5c85500aa 0xfac00441fb8992)))) (q (q (q (w 0x158c081812c87d7 0x20c03b412d8ece 0x215410083eb000e 0x1142041c54b02de) (w 0x2dfc28583eb88f6 0x2840b780f70a96 0x20c0dd8009013a 0x31f43b8409d903a)) (q (w 0x4b21f8c765080a 0x1d5404e83f1107e 0x6c405a8c7507c2 0x1c64050816f01ee) (w 0x20c0dd80090196 0x158a096c061103a 0x1c6420287671b36 0x1dc4481809d0eca))) (q (q (w 0x63c0a5829504ba 0x284065812d040a 0x6c40dd80f70012 0x1d542a5816f0106) (w 0x31d440e80b507c2 0x31f42bf87708107 0x33dc38c87650992 0x33c5ce8b91030a)) (q (w 0x20c001802b0046 0x6c40e8c750506 0x20e1f0854b02de 0x1a8a04ec01b0b85) (w 0x4b610a870100ce 0x156c15a81cf0c09 0xaec36186131992 0x4b43b686150bea)))))) (q (q (q (q (q (w 0x674264809d051e 0xac1e9820919ee 0x24123800b1782 0x5bc00d824514da) (w 0x20c10e87550a96 0x494429409d87c2 0xaa43678197040a 0x5bc118809f180a)) (q (w 0x38404183e10a96 0x29b4311809c824b 0x1d941f0816f024a 0x119a04ec5b701c2) (w 0x7ec2af40e18cee 0x185437a86c31002 0x496380820906da 0x3344096c20d0eda))) (q (q (w 0x73e0d88b910402 0x8c460282990296 0x152c0b7801b000e 0x2743b883e10106) (w 0xad42ec857883f7 0x184c439859b0ab6 0x17d449a8b0b0d86 0x132424a82bb0c2a)) (q (w 0xf4c67b84c7033a 0x824004800b0056 0x188467f876d08e6 0x51c0a48247052a) (w 0x1dc40fd824514da 0x5bc252801b013a 0x8743aa84f30a96 0x2761f0876f0106)))) (q (q (q (w 0x9140a58007039d 0x10143b88483154a 0x5bc00d809d07f6 0xf843b280830a96) (w 0x21541068124813b 0x33446c4814b0eda 0x1864041801b0462 0x1b4a092c74107c2)) (q (w 0x12542c8857905a2 0x2dfc38087710ee6 0x11cc10a862117c2 0x240a48255016a) (w 0x4946d4824514da 0x8742a5816f0c32 0x1c641a2876f0106 0x4963a083e1013a))) (q (q (w 0x804129829704bd 0x27438c812519fe 0x1d04041854b02de 0x2eec0cb81ae813b) (w 0x152c0b78cff0402 0x52c0ee8838824b 0x8cc09281931b12 0x20c0b78629093a)) (q (w 0x1542b38510839f 0x52c118800908e6 0x5bc3fc8a1918da 0x73c30c80830a96) (w 0x32420eec85507c2 0x1dc43b981350b22 0x2d24239862117c2 0x94c5368c19016a))))) (q (q (q (q (w 0x52c118825704aa 0x20c10e854b02de 0x1841f081cf0ede 0x7ec107812c83f7) (w 0x6c42a81dd092a 0x4b61f081cf0c32 0x362411888ed14d9 0x5bc30c812d0376)) (q (w 0x4b60e7808307c2 0xaec6408873085d 0x22e41778767126a 0x25ac0cb849510a6) (w 0x3724536814b0146 0x94c0ce81b100c2 0x33fc10082050d36 0x73c3b7809d025a))) (q (q (w 0xf843aa8083043a 0x1d042a5816f0036 0x200455683648107 0x5bc00d833f0dea) (w 0x152c030839105de 0x1d0467f80830946 0xd9c30d8b7c813b 0x1dac2a5816f16fe)) (q (w 0x1d041c882ef0106 0x2742e586f51002 0x2db403087f90036 0x33fc04184a30a96) (w 0x2db459780090e82 0x128c0b781f700a6 0x14e3a0854b0106 0x276003800303b5)))) (q (q (q (w 0x4b610a89270e01 0x29b405a809d183e 0x3624003825704a6 0x359402982050d96) (w 0x128c2a5816f0036 0x2f02029c7410106 0x30d41728c0b1b6a 0x14c0d682bd0586)) (q (w 0x128c3fc854b02de 0x3712029c7410106 0x6dc51080091a16 0x2406588bc813b) (w 0x4b460141cf8386 0x2d400d833f039e 0xac2a5896b013a 0xe44029881d18ea))) (q (q (w 0x1d040b780830946 0xa546c4893e813b 0x207405a816f0036 0x128c0298c7512d6) (w 0x2743a0854b0106 0x2761c7846680a7 0x1d04029851510a9 0x1db404e8700825b)) (q (w 0x94c0a58cd1041a 0x8240968b5b103a 0x2154100864d00c2 0xe4426482ef00a6) (w 0x5bc00d84a30ff2 0x14e04187410a96 0x188a04ecc2107c5 0x83c0a58293105a)))))))) (q (q (q (q (q (w 0x4b601180771806 0x10041fe83250cd9 0xaec2e18d091616 0x12540058cdd0eca) (w 0x804092819d035e 0x1d5410e825319a2 0x65c09688d9103a 0x1dac2a5801b0992)) (q (w 0x1d040b780530106 0x2f72092c2830ee2 0x11f41f7807d07ae 0xa4c40e862307da) (w 0x52c119825d04b6 0x300c02a8051041e 0x214c01380770bfa 0x5bc029854b024a))) (q (q (w 0x8cc66840278e82 0x52a028cc7519fe 0x9c28482990886 0x9e029874100a2) (w 0x74c45585ed0ee5 0x125459785310b02 0x2f045dd8577103a 0x804601819d0012)) (q (w 0x1dac3a0854b02de 0x4963b680530106 0x1db400d84c91b59 0xbbc070412d8e02) (w 0x6c104812d10a6 0x1c04013876d0e82 0x5242bb81c2825b 0x80460181250012)))) (q (q (q (w 0x1b44041854b025a 0x9c3a0816f00a6 0xbbc00d80e0804f 0x1db410d819310a6) (w 0x81442a81d10e02 0x1d042a5816f004e 0x36c03e8dea81c3 0x1c02b804d00b6)) (q (w 0xa4c12d8d0b0006 0x52c119881d00a2 0x21540e880e10426 0x152c0b78027040a) (w 0x24aa026c74100a6 0x3dc65b876506fe 0x1dc438c804d0d96 0x8cc284825d0526))) (q (q (w 0x38402882130296 0x9c42a820503a2 0x20c3a0854b02de 0x63c6a8402780a6) (w 0x9e3ed8026809b 0x320c3b3866b17f1 0x1cc3aa8855033a 0x1dac5ce88ef0b5a)) (q (w 0x207405a8d0b0106 0xa540b7833f092a 0x52c029823318ea 0x8542a5820d0422) (w 0x272028c0270e82 0x10143d885c30d12 0x1c643b880510eca 0x2d4141804d052a))))) (w 0x52c119881d18ea 0x1d0400d820d0422 0x26c02700a6 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(13,129),(14,1121499123834839191),(15,126455515504777),(16,2072799),(19,127005875109934),(20,133605495619799),(24,139100771770541),(25,10552519512540588990478),(29,606664070164352060642712576170),(30,1121523313090437255),(32,316944991036607071517747134482),(37,13577884581334025592879),(38,127005875380270),(41,133056410607662),(44,119860459298963),(46,1187864),(49,8191327205076532150286),(60,7261716727097430492021553269448794),(61,117659959230615),(63,180238),(64,9298280541962477576307),(65,129208119910446),(66,599232500440088166436014022856),(69,9150638968851158327395),(73,10201260055),(76,1630361895557537869),(84,1612345298024603689),(85,72846267115958794622501064),(87,157240364032047),(88,1103480874954039442),(89,954862087452139666),(95,12618090917005437362198),(97,104584702257691367991099411),(104,1288149352678916118),(105,1237018),(110,129207314825421),(111,114852565094406983399596124),(114,1139547611231650008),(118,1253392),(123,7932924208295196278922),(124,8965694149300729634845),(130,9335146978822566682758),(131,8966117539901095518355),(133,1253404),(137,67103500542408130997485714),(138,8966158051953823932563),(139,71939757254718454420955282),(142,6899906536868590977174),(143,1540287703248683063),(145,481935193746563098),(151,8634112154473641828406),(155,157233317101590),(161,222104838832168),(168,31131758528153741401669642),(169,13208413748962376736809),(170,100065222516762),(176,128657491066978),(179,15053083657681976754216),(181,5111756551216299013700069774164103),(186,71939609680754869359984774),(187,9187577560622870315190),(188,1053968771273375758),(189,55012618834602977764950150),(190,1286168),(194,1094503917571063974),(197,71335294344913888814252206),(200,2515296122368783587787465577086982),(202,14905446625006609326090),(208,563016481593196636),(211,8781713157805590659281),(212,17531121683048928624328710),(213,73450914353572713774268550),(217,1269911),(223,1049461320066269206),(231,5030616993865876554747850454548614),(234,579418808948415062281202778248),(241,138554573168781),(242,76171182144862937689841803),(245,1089999768120098866),(246,576487143736950822),(257,623994324019996187069093634218),(267,9335137998015014084826),(268,8892335047412259610793),(271,886401642377635721902182293551),(277,8228090131721684828182),(278,34456525938062699905761286),(292,1117012562408857622),(294,1504264404861640721),(300,136901614207129),(304,8966135555948537143477),(314,8966176092743833968815),(316,1094503917571219660),(322,8929224050653896237191),(325,1187868),(326,4464512927989814886425),(328,2103172047373022330904),(334,1540297598853333017),(335,1288113066043170875),(336,121510666264714),(337,136351858450599),(338,136351858475160),(339,3449203),(345,7505387856700126030729720984199195),(347,1360182748199043086),(348,601709892007997357694217724042),(349,576493191252230170),(361,10552591570132613808154),(366,1932092074401251350),(367,126454374121496),(370,8597025012095827361942),(382,86447051521488350125883479),(393,8929061901823173116039),(395,1135044011537080521),(398,428),(399,86447494243346119155220567),(401,8966135553199758074039),(405,4722929496052166516823),(407,1085496717511073962),(408,8191345281055344517259),(413,623996742166783320956839018631),(417,15906463915),(423,1058470172212961421),(428,76171182144862937689858218),(432,416),(437,9187564047073933918377),(439,8486502191785355919569),(441,599233709365912283561411625098),(442,1288079525166899225),(444,100953497265085985509793806),(448,21270183518516150426978300462750646278),(449,72846451641950175097118889),(450,12765664862997775466522),(451,4243161010154053894150),(454,8523229028602338467990),(462,576520133112717354),(470,8892371099301103132841),(472,73450582451812417874075794),(474,9298240006267967332527),(475,70374851690515),(481,1085463728604979342),(484,9187537022175688433839),(487,1089999767314554906),(488,76473487368719694414119116),(490,626471413245801540925246644400),(492,103371201177185291808202822),(493,2072814),(494,563013732679901244),(495,792729752825872427),(499,1085496717980573866),(501,120410617757850),(508,601709589444483044662576472214),(516,5030634340744343984654621351796944),(518,1826902),(520,824258249356419210),(524,3481903),(526,5030639291597622262496612872216744),(527,14564294809),(528,1062978719843836079),(529,119861130002584),(530,16711885004),(532,1089987120515678387),(537,117659959173143),(538,413),(541,19194306586),(546,13208904651218371756102),(547,1139539913039618263),(548,1121522765482557640),(549,70730351792736861997424787),(557,4021809092317688692764),(563,1504264402646474766),(564,9335169527061702992077),(572,1139547609620996304),(576,213014),(579,594277110037081025294103306327),(582,63779392602162),(583,9298212941231439978587),(584,9335137989218182783180),(589,842274846687944858),(601,8634076146022420430995),(602,66498779342142890883367052),(603,128106460790951),(604,1094506113641406611),(606,9335052420824390131869),(608,65893393987035604089716874),(620,1058448728514699406),(640,1071985919098724522),(643,122607359049743),(660,76473450493254742402875572),(661,8892402629446565486765),(667,968375087236817043),(668,522480784801194034),(670,5111781311226268831380319266767016),(673,1237039),(681,12618554848791562485782),(683,13577366650333239771216),(686,1360219038525284394),(688,385046),(690,119859452018715),(697,1121499123901980838),(699,1094477526070321287),(720,1121529913650462901),(724,111834567592453645356679218),(725,1094477526070411414),(729,62871559003791606865297543),(732,8892402616801242251433),(736,1116992773346967574),(740,1121499123834757255),(747,1932103070188789786),(749,114852675792886373922201692),(751,601692661014597148005957599258),(752,1139531114798792861),(755,72544146395566073649102998),(761,76473708738656327737770163),(762,3539072),(765,76473745650164369345388712),(767,544997684231733304),(768,213856219643910),(769,13651153631026661179442),(770,213308745809960),(771,222652312666118),(772,224851335921670),(773,37480832969660159670714408),(774,3449143),(776,3514655),(779,1080985970655518864),(782,152283568488454),(783,3514649),(786,3383583),(787,1094495670428688586),(789,990912328974688403),(790,213009),(791,3547423),(792,28110587807869520008265734),(793,218258695880776),(794,1139543212648005808),(795,136355885244595),(796,1139544312495554773),(799,1121528813870252205),(800,1035927976699158551),(801,4722830383870988599310),(802,2744623),(803,157240564826126),(804,1040428282691068039),(805,157236001693713),(807,999917328266371207),(808,102814874558598),(809,8634076146022420242579),(810,3547447),(812,576493741612089370),(813,9187573055373639868629),(814,103912171069467),(815,14020088512500852293692),(816,1035949974918717653),(817,4722776358269995270214),(818,9150427335406357004440),(819,67103463504789951357313171),(820,71939166783244619765596315),(825,76170997623352613364146330),(826,1089999768119722022),(828,3514703),(830,3187027),(832,27506272508045244336586758),(834,986391134678147211),(835,614091106047866501526417924264),(836,3514711),(837,1071985915743019023),(838,119859250954267),(839,100616656707630),(841,3514715),(842,71032730835103356953141386),(844,121509659238538),(848,1085497268340654256),(850,287),(851,29058318350),(856,1139547610560651485),(859,124259378307186),(863,623994324130717185557264957612),(866,1288149352678916110),(867,1094498968694907027),(868,8486326530506415587462),(870,9664602193),(871,100617193595030),(875,1135035763588563019),(876,9003105606939157643476),(879,8486502191785355919560),(882,238047421874214),(884,563016481593065532),(885,8633923006042299809964),(886,576522881690370096),(887,3383631),(888,19193348113),(889,3440768),(890,3473536),(891,4722884453457749278807),(903,136349106503695),(904,138548129792015),(905,14631256208),(909,117659959230487),(918,119857304256528),(921,86446866914426674370256918),(924,1080983767806246939),(930,73148203427459771806204050),(935,14965489689),(939,9150548933144977547322),(943,8781708649256550039720),(945,136904768585912),(966,8966176086696251818199),(967,75264598460616408066244776),(976,12618608874393092939858),(978,73450766923757856256327884),(979,95667176218673),(982,1094503917638443206),(983,13872496542763753201752),(986,8590147606),(988,136905573720217),(990,576527280542253112),(991,3481959),(992,4722884455657577693222),(993,517964540790104090),(994,100617260703894),(995,544999334170386520),(996,74962256325246109491986630),(997,424),(999,70374851567630),(1000,1058448728514674830),(1001,238047489024038),(1004,1094478076094898346),(1006,8523395679932774555783),(1008,11142315338119512449038),(1009,1094477525801844870),(1010,1135043461982617785),(1011,999917328803635350),(1017,14832074842),(1021,16175161566),(1022,9335137999664885547210),(1024,3481935),(1026,9187573055923462799541),(1027,16980353224),(1029,3449175),(1035,4722830383871055749134),(1036,3547439),(1038,1040432131183337622),(1039,139103053766856),(1040,3416445),(1041,9187573042176412975271),(1042,213310893555784),(1046,1949911),(1050,1139547611231699122),(1052,1094504467595583658),(1053,3416411),(1057,15503966383),(1058,1139547611231748312),(1062,138546586230899),(1068,13208413754460270542886),(1074,623994626362167563072124059817),(1076,102816753819802),(1077,8633918497494601515146),(1078,16040878255),(1080,32340684347767820887670790),(1081,3416435),(1082,11142315338119445266446),(1083,1071985919098314891),(1084,1071985919098216587),(1085,1139543212648317098),(1089,139102986346675),(1091,8191345281055680061587),(1092,3481963),(1093,139104060407989),(1097,3416427),(1099,1099011915781652655),(1103,1094495120403939478),(1104,3449191),(1106,121510733488343),(1107,76171292834334579537576138),(1108,85770296074299),(1110,5111635216467800335646038409986182),(1112,999919527894032538),(1114,14564384972),(1117,16174973137),(1118,136351858401432),(1119,102261762416683),(1120,8965964399368870363290),(1121,9298280542513307254996),(1122,14832853192),(1124,128658296430691),(1126,9187577558973267247304),(1128,1914056233065988110),(1129,1135043461982617789),(1132,1094477526070509718),(1133,1094477526070542490),(1134,9335169527061367455961),(1135,8191345281056150036682),(1137,8966117539351138853014),(1138,133605831188693),(1139,139104597270716),(1143,118209782145162),(1144,851278746333962378),(1145,157236001456153),(1149,563016481593032760),(1150,576511335945879578),(1152,3357685765020355543046),(1153,1099011915513651410),(1154,1121518367436062870),(1155,8634076146574324023500),(1158,1080985970856861853),(1160,13356005721448725102683),(1164,1121523314097250473),(1166,157234122432534),(1167,8590319642),(1168,1099011914909311159),(1169,122609775304850),(1171,8590114833),(1172,1396217593001820182),(1175,837765199746654355),(1178,3408000),(1179,576493741612023834),(1181,70374851567638),(1182,67103352950441142543343768),(1184,576517383058546710),(1185,71939757254709658328088714),(1186,100616656593031),(1189,576491542320398358),(1190,999917878962176135),(1192,62870636635062723996123271),(1193,9187577558973267239112),(1194,136903963369680),(1195,157236001693722),(1197,130307027828941),(1201,116010826260627),(1203,1121523865060974759),(1204,9187550532427432263849),(1207,15772475614),(1208,1396163716999209010),(1209,8966176093294126874824),(1217,1121522765482574024),(1218,1080992019110232231),(1219,623997044361407791257462661287),(1220,1558296054712582203),(1222,9298276039463033012434),(1225,8670969634171383144587),(1227,8781713157805590659276),(1233,101167352135815),(1235,19193315345),(1237,1288079527045947421),(1239,133605831123122),(1241,16175128798),(1243,9335151511563212128460),(1245,3210111812980367835146),(1246,563008783400542222),(1250,186368428949510),(1251,183632469221390),(1257,7505041265227561212034497792335922),(1258,1121529912576630989),(1259,8523395679382683443335),(1260,1121529914053157077),(1262,111225787635561995961163824),(1269,8929066404873044705419),(1272,1666466560019808338),(1273,70374851321870),(1281,75264524673637914204881096),(1283,1558314196654506013),(1284,1139543212648267957),(1285,9335169527061367455956),(1287,130304208887976),(1289,73148203422957272563351750),(1294,1139543212648112304),(1295,76171477315286115515269330),(1297,1094504467595583690),(1301,824256600088977543),(1302,999917324843294791),(1304,15973703895),(1305,8966180598543021744346),(1306,8670969634721742938251),(1307,1071983720075436198),(1312,8929066404872709161106),(1314,1288079525166833686),(1316,1058449279075721355),(1317,73148203431966121018425546),(1320,8929224050653896777929),(1322,999920078253408331),(1325,1053939631262097546),(1327,1103452285570842680),(1328,74962367014719950362837190),(1332,71939646596776408078729384),(1334,8929061901822569136274),(1335,9187519002281500024982),(1338,8523395679932774801543),(1340,9298280542513307295960),(1348,162179173138438),(1349,5050894465311299362994449282572462),(1353,1090000867967975594),(1355,576524531696156754),(1357,842273747780214938),(1361,1121523865061089449),(1363,136903627743435),(1364,623997044361407791259610415304),(1371,1067475172176052429),(1372,1094478076094898330),(1375,842269349062525062),(1376,139104060399804),(1379,9335174029561080512725),(1380,1121530462131069129),(1381,134702725243034),(1382,9335169527061300281544),(1383,157236001693710),(1385,1121529913046376658),(1386,1121529913046393045),(1388,1288079527045980215),(1389,1094477525197996179),(1393,1121523315305160857),(1394,626472622208523650349258932396),(1395,12618090910408166268950),(1400,508965587872096273),(1406,1080994218401956011),(1409,118210788794518),(1410,1058448728716075162),(1412,1094503917571096746),(1414,222657211752454),(1415,14832697501),(1416,999917878492332189),(1417,102816485294234),(1418,1139531114798727325),(1426,1121528814138884313),(1428,8670987650769452613770),(1429,1094478076094660755),(1432,1121529913046163637),(1434,103366643761299),(1437,1071952929991278631),(1438,9335052420824927109274),(1442,1135011021960126620),(1445,8966135548799832473746),(1446,8486502191235264069775),(1447,8486502191235264069766),(1448,1094498968963571890),(1449,1094498968963571893),(1450,73450582456316567458594962),(1452,16175055023),(1453,1040432681274695830),(1454,1135039063399309484),(1455,1040449725651321031),(1460,76171477315281164759916679),(1462,1071983720074961031),(1463,1139547611231699154),(1469,1504258906229702670),(1470,14630608971),(1471,8781690634858845749382),(1474,15436791879),(1478,995415378779332754),(1479,76473561178222231981219978),(1481,1139539913509036205),(1482,8781492448434943377550),(1483,15772401839),(1484,1085498367650988208),(1485,616567590146589204267715207318),(1486,968374537145409671),(1488,8634076146023963771018),(1490,9187478466036227449016),(1491,8670987648018593210506),(1495,1139547611231781052),(1498,9335151511563211866284),(1499,1135028616763613340),(1502,6494042137350181625991),(1503,14228791441),(1506,1085496717980590253),(1511,8781704123665549222057),(1512,13577348635934797389872),(1516,1121528814205984944),(1517,1053963273782313164),(1518,1085489570752692436),(1521,1558304301117038618),(1523,13355929156955920621615),(1526,8043744303020015943879),(1527,56221839824645732097507474),(1528,596759038692839543301761269936),(1531,9150548930945954291766),(1532,1630361895557619754),(1536,8597218688323234226386),(1537,1071953480082833547),(1543,13208386729564038815782),(1546,1135033558256771143),(1547,599232500440088165882096926854),(1548,101167351849095),(1549,1949905),(1551,74962256325246109491724454),(1554,120960977551514),(1557,1121514516997619865),(1559,16175128791),(1562,842273747646120104),(1571,500184299868763656465291255862),(1572,133605830647955),(1573,1099011914909573335),(1574,1094495120471548039),(1578,1085463728873414798),(1581,6899911046515666509959),(1582,5132063722038993922395282962063532),(1584,136903225057464),(1586,1058470170803429546),(1589,626472622208523650349258932401),(1592,999919527893614667),(1593,968375087236792467),(1595,8523238036351483216022),(1598,136901614297260),(1599,1139513522210095258),(1600,70373710807054),(1610,8486484121854260568154),(1611,16175194158),(1616,183623408468015),(1617,1094495120404390089),(1618,1504258906229653551),(1619,1396163716999208998),(1620,1288061932712206361),(1621,131951059410991),(1622,134702725259445),(1623,19193520150),(1627,1099011913835569335),(1630,8781442908838773768327),(1631,10552501459652729757722),(1634,1914089222441812010),(1640,132503232192687),(1641,8966135553199758000274),(1642,1396207697397170198),(1644,792729753094307879),(1645,213858702778378),(1646,16174997679),(1649,120960977617050),(1651,1139547611231649980),(1652,13872496542763753201720),(1653,157233853874183),(1654,1010267275345448851108805279782),(1659,1089998668676251814),(1660,73451025250240728497700998),(1663,1040432681274704047),(1664,4612203994514123972650),(1665,111829881547431942942285874),(1667,1139544311555612853),(1668,576519582752784426),(1669,103916131229862),(1673,8929061902373466005673),(1676,157242377297934),(1678,9298001285247925452954),(1679,130304678666394),(1681,1071953479478657070),(1684,8781492447334156582958),(1685,9187573052623585460403),(1686,1121515067961442473),(1690,1425423),(1692,8781492448434943303822),(1693,166029410254886),(1696,1085496717980688557),(1697,157236001628185),(1698,8781474434036165386382),(1708,183623811121199),(1711,8523238035800989048982),(1712,136904768684089),(1715,4722848401019082498074),(1719,119857237680263),(1720,8670987650767372263578),(1722,134702188298408),(1724,73450914358082912417685654),(1729,74962367014719950362878150),(1730,34759827421229969580310534),(1732,98967926169768),(1734,108203104088588605979025455),(1735,157234122432526),(1736,157233854144537),(1743,69521425950599285541626006),(1745,166029477404710),(1748,1103514962096447634),(1756,842273747645841542),(1759,9298212923639857995875),(1764,8929174493463661822102),(1765,6936818045460759527558),(1768,9335052420824926757018),(1769,1558374128561045530),(1774,13355960682153648021546),(1779,8634076146574324023435),(1788,8966171584196203208917),(1790,75264524673637914204905686),(1792,128656887865482),(1795,136351656902713),(1797,576519582350270490),(1799,968374535668818064),(1802,1558296054712647739)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563551 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae2028c665039d 0x1dcc28d84f90d4e 0x74c5ec8baf0eda 0x14414a8c7d141e) (w 0x1840ce8cff0ed6 0x32c05a8083022a 0x3dc5bf8495103a 0x300c0298009047a)) (q (w 0x152c0b782050402 0x1d04013804d0c92 0x32dc2028a5e80a3 0x14414c8bcf0ee2) (w 0x28406587650e32 0x2411e881d01ee 0x33fc60186490506 0x20c0298027009a))) (q (q (w 0x6c3a0816f0a96 0x1362a38cf8804f 0xaca028c91d0e5d 0xe242be40578642) (w 0x1af43008633044a 0x1544292860b0d76 0x10c00981cd0306 0x303c0f981ed0616)) (q (w 0x1bd43df85f51032 0x34241a0893510e6 0x16441ee4043892e 0x394358884480fb) (w 0x27624b89108107 0x2860338379134d 0x1dba065c1850edd 0x31745da40db96a2)))) (q (q (q (w 0x45603386fc81c3 0x338a092c0bb0e31 0x16343b7412d88c6 0x6be0f3854c830b) (w 0x1dba0e1ca330edd 0x6c2fa41cd8b12 0x74623e8b4e839f 0x52a0e9c47b1741)) (q (w 0x2c4c2a484d9172a 0x2b6c3b741db8372 0x1dac03e876c83bb 0x20140a5407d8ee6) (w 0xb3c2ef41ed8c7e 0x1d0c38c823b1af2 0x1d5405a80c9017a 0x11f43b280f90f6a))) (q (q (w 0x1d9c00d845901ea 0x3e6010877308f6 0x116407c8e0b0ed5 0x843b3877301ea) (w 0x3e6397801b08f6 0x5ea0fbc01b123d 0x21e43e489970ace 0x2417482eb0376)) (q (w 0x107412b82370db2 0x12dc0b2849d0bee 0x80a026c47d009a 0x360c35f41658362) (w 0x52a0bdc49d0bee 0x11f41308d4109b6 0x8340a541b1893a 0xb5c07c41fb8422))))) (q (q (q (q (w 0xee23d81b50076 0x6c3ca84870f3d 0x80600d86ec836b 0x6c1c58591152d) (w 0x4041948438841f 0x30e07e80c28437 0x240a112c4450ed9 0x862118ca1f0b4e)) (q (w 0x20e43b74219852e 0x94e24e85a0848b 0x1dba12ac3a50edd 0x8d43b742338466) (w 0x8de11b876e846b 0x1dba12dc5870edd 0x12743b7425d8b16 0x9862ba85b084bf))) (q (q (w 0x128a147c7e30edd 0x16143b742938aea 0x90e2ba82428553 0x1dba159c5750765) (w 0x6c2df42b58b3a 0xca600d85ba85a3 0x1dba19fc01b0b79 0xe7c3b743418736)) (q (w 0xd961d1876e868b 0x1dba1bcc3ab0edd 0x160c3b743898752 0xe4600d8558871f) (w 0x1dba1cdc01b0bb9 0x167c3b7423b8476 0x8fe11f876e873f 0x1dba11ec23d0edd)))) (q (q (q (w 0x15d425043a39046 0xea62ba88c2874b 0x252a1d5c98d0edd 0x23643b743b38036) (w 0xf5e31c876e87a7 0x1dba1eec9d50edd 0x15d450543e1943e 0xfbe2ba8a1287db)) (q (w 0x1dba1f8c9d90edd 0x6c33143f38f5a 0x100600d87bc87fb 0xaea203c01b0de5) (w 0x23943b742bb8036 0x10764d7876e881f 0x1dba217cad50edd 0x15d452544399446))) (q (q (w 0xc5e2ba83168887 0x1dba222c57514a1 0x6c37b44518db2 0x11b62ba8acc88bb) (w 0x1dba237c57511b9 0x41c3b7447194c2 0x11ce5aa876e820f 0x29b223bcb530edd)) (q (w 0x5dc3b744838aea 0x1216453876e82ef 0x1dba243c5751551 0x15d44f544999662) (w 0x12862ba8a78893b 0x1f02251cb9b0edd 0x2cac3b744af8036 0x12de00d8a968963)))))) (q (q (q (q (q (w 0x1dba25dc8350edd 0x25cc3b744bf912e 0x1316626876e8987 0x1dba263cc4b0edd) (w 0x1f643b744d59242 0x136e2ba8ae489b3 0x1dba26fc57518d5 0x6c32c44e19696)) (q (w 0x13f6651876e89cf 0x320227fc89f0edd 0x15d454945038036 0x142e673876e8a13) (w 0x1dba288cd070edd 0x15d44c3451399a6 0x1496584876e8a2b 0x24da296c01b102d))) (q (q (w 0x6c49345318036 0x14d62ba8d128a67 0x1dba2a6c5750ce9 0x6c49d45518cb6) (w 0x11a62ba84688aab 0x3722142c5750509 0x15d460b45598aea 0x157e5b4876e8ab7)) (q (w 0x1dba2b1cc490edd 0x6c32140298052 0x15b66fc876e8ad7 0x1dba2bfc6270edd) (w 0x1e943b745819182 0x161600d88fc8b07 0x33da2c3cd2b0edd 0x236c3b745898aea)))) (q (q (q (w 0xdce2ba83728b17 0x2121e8c57507a1 0x2dbc3b740858aea 0x9d613a876e8b1b) (w 0x2502020c01b0081 0x6c19545958036 0x166600d89f28657 0x1dba2cdc01b1a11)) (q (w 0x6c1ce459d9572 0x167e2ba85a8873b 0x1dba0f5c57503d5 0x15d452045a38b56) (w 0xfe61fc876e8b4b 0x1dba25cc4b90edd 0x2b4c3b745778aee 0x16a62ba87448b4f))) (q (q (w 0xf3a15cc2b90edd 0x4143b743cf8aea 0x16ae3c6876e820b 0x6fa2d0c5a10edd) (w 0x6c2ed41bf8036 0x16be00d87ce8b5b 0x1dba2d8c6c70edd 0xec43b745bb8f1e)) (q (w 0x16f600d8d668763 0xc4a13cc2790edd 0x3943b743138aea 0x6ae0d5876e81cb) (w 0xe022dfc8e30edd 0x15d46d443818036 0x10a62ba84288b87 0x1dba19dc33b0edd))))) (q (q (q (q (w 0x6c1db43238646 0x14e2ba8052876f 0x1dba00dc01b0085 0x15d407040438106) (w 0x3860f6876e8107 0x1dba07cc0f90edd 0x5ec3b7404d809a 0x6c60d8876e82f7)) (q (w 0x1dba01dc03b0edd 0x94c3b741ed8462 0x94e3d382b68463 0x66a15bc6170565) (w 0x37743b34035806a 0x51443245758ed2 0x12c455f82c88b97 0x11642eb831c8963))) (q (q (w 0x1f2c24b8cc488b3 0xe7464a84f88b9f 0x1d2a27cc7cb1112 0x51c2fd45d7873a) (w 0x1d0c11381ea8bb3 0x1dac6c68742844f 0x14641cd45db8ed2 0x110e46f84428bbb)) (q (w 0x164432f845b0735 0x177e405840688b7 0x102c2d545e595ce 0x9541a4890705da) (w 0x972205c57f09fa 0xc8461240a38146 0x189437780a084bb 0x976232825c89fb)))) (q (q (q (w 0x29a22bfc4650051 0x1efc3e545ed876a 0x1a6034852c8bdf 0x119c25385890ed1) (w 0x206433c84c904a6 0x32ac0e7831d0402 0x1c041b687410a9e 0x26e04d81848403)) (q (w 0x36c2b1809f09fd 0xbbc233425388e6 0xf261e4829288cf 0xe0e1c182930759) (w 0x1dc216ec2dd0639 0x37f4040407d80fa 0x22a43b940819406 0x10862108740875b))) (q (q (w 0x1a2189c0d70625 0x2d432340698416 0x19403f420b80c2 0xeb61d6875488e7) (w 0x2e32253c1df010d 0xacc014443d887a 0x172e2e5853c8beb 0xee404a89c5072d)) (q (w 0x1bc17a859505ba 0x25603f8481007e 0x52414a8c5b0ae5 0x17ee5248dca872f) (w 0xe5e1cb85c90295 0x95c6ba803b0481 0xcd40d889428483 0x114417482eb08e2))))))) (q (q (q (q (q (q (w 0x17e423e85130482 0xfcc0c6825f0a8e 0x14065817102e6 0x90428941718006) (w 0xd24553834b0926 0x16ec1cf85c505da 0x151c0b8817709ba 0x141f9818d04be)) (q (w 0x25ba0b8c0cb02e6 0x210c0ba41778042 0x9060b8854704be 0x161c026425788fa) (w 0x13612f84e10a26 0x8c420e8bf102f5 0x2ca40a581f5046e 0x9d402680070572))) (q (q (w 0x95c120848b0042 0x63412f854702ea 0x1360b880cb07e6 0x8f42b1809b0251) (w 0x1414004834f0316 0x250c59483350542 0x12d204dc47d0646 0x2c20bac923087a)) (q (w 0x16d2058c1290276 0x2c42078b0f09ba 0xf9c1ac817504b6 0x1d7c0a5804f00b6) (w 0x26c00388770762 0x151c23e802101f2 0x5c41f9818d04be 0x25bc065804d02de)))) (q (q (q (w 0x1d8c29783e0809b 0x9140b482711aea 0x151c28082ed146e 0x178c249404f84be) (w 0x3842f6409b8042 0x138404d83e112d2 0x1c28983af009e 0xc5417d833508a2)) (q (w 0x149412282ed0622 0x97c2a3850104f2 0x4a407c4007809a 0x13540f181170bf2) (w 0xd641b28587079a 0xfc42d3839f0086 0x151c2808279048a 0x97c003840f083a))) (q (q (w 0x51427884c28087 0xc181404f8a7e 0x14042928341066a 0x1c174804d0a8e) (w 0x30bc181409b84be 0x140412283e702d6 0x1c174804d0a8e 0x10c04d81ed04be)) (q (w 0x9dc2f684e08197 0x11f41fa8c1f09e2 0x32c29f804f028a 0x151c2808279048a) (w 0x97c003841d05d2 0x149402c809b0086 0x5dc12f85470a02 0x10e1f48bec800f))))) (q (q (q (q (w 0xf844aa85c50985 0x13412f804304b6 0x171c5f7404382ee 0x614002802d0056) (w 0x2fb418184c30076 0x2554249814b08a2 0x97c2a385a112d2 0x22015c043009a)) (q (w 0xf845f682ff0712 0x265c0e182e70056 0x13412f8547034e 0x1c21c805b02ee) (w 0xec17589968077 0x250a01dc25f0a8e 0xb42b381b1040a 0xc0c261800316da))) (q (q (w 0x1342a3849308fa 0x5dc175848505d2 0x103c003803b0a0a 0x151c60d825f0d6e) (w 0x2fb423e8492805b 0xd4c021802b07c2 0x5dc02682ed06aa 0x24ba015c02d0076)) (q (w 0x35d453485130646 0x2e64228818703ea 0x28dc18a82fb090a 0x13412f854705ce) (w 0xec0eb850502ee 0x1e015802d000e 0x4ca015c5550ecd 0x7ea016c06b0202)))) (q (q (q (w 0x255201dc5071626 0x48426c4043977e 0x13e1e78764809b 0x113202cc20d1779) (w 0x2efa02dc3990cc2 0x220c121409b8732 0x329c01f822c8197 0x19544ab8acf04de)) (q (w 0x2c941b540e18c5e 0x45e27285f70916 0x3e2090c9670409 0x9fc38d41298276) (w 0x1c6c14c83a3016a 0x1bfa0b5c14508fa 0x6242aa89a70456 0x4f40b581bf0ba6))) (q (q (w 0x51c18e86110912 0x51e3b380f90252 0x9542d580dd1169 0x5ae09f8e0681bb) (w 0xca20b8c47d07dd 0x5d626784a90612 0x21ea0bbc2171411 0xd0c1f6417b837a)) (q (w 0x2e9c43b849c830f 0xcac3c941898bee 0x1dfc3bb80210317 0x6342b941a78f16) (w 0x52a0c6c2991546 0x1c43a08d391a8a 0x14a20d8c5f700c2 0x115c412417782ee)))))) (q (q (q (q (q (w 0x18041c08431077e 0x86c16e82f105ee 0xe2c3d086410186 0x1a24349847d0eee) (w 0x1e4c3bf831d0c22 0x70e1d285f702ee 0x26ec16e80bd05bd 0x1a24061845508ae)) (q (w 0x281c39a821b0c22 0x1e420f1c31d0d26 0x52c28c81170342 0xc846b88a9b0a1a) (w 0x385421880f10eb6 0x281c39a81e30f86 0x1ddc1c5831d0d26 0x5dc3c9877f08fa))) (q (q (w 0x45e0e183a50bee 0x255c03080f103b5 0x19e418e41c3959e 0x12e42fc41e39ab2) (w 0x7d609f812483db 0x2412026c04d0b15 0x11fc2df420d88fa 0x86e2fa8b8c842f)) (q (w 0x19ca115c47d0945 0x11fc1fc42319726 0x16e23f805a846f 0x1022120c0bd0e65) (w 0x1514295424388fa 0x95e0b98482848b 0x1d5439786a51b1d 0x97e12a844c84b7)))) (q (q (q (w 0x216213ac5b104a5 0x6a213bc5ff145a 0xc9c5fc84f70396 0x127c15489d68397) (w 0x17bc607427988fa 0x1dac08181228543 0x1c4a091c7550ece 0x120c07c847b027a)) (q (w 0xaa60028023004a 0x1c643b884050bfd 0xc7430882fd0ed2 0x1db412687008573) (w 0xae409f82df8ed2 0x19e423e87650506 0x1d0215cc47b063a 0x67405a8207026e))) (q (q (w 0x40c0a682bb04fe 0x1db43b8876710b2 0x8745c287550ed2 0x18443df82b91346) (w 0x11f42fb831d0f96 0x291215cc2a908f6 0x1c3088257016a 0x9c3b38123063a)) (q (w 0x1d9423d80050eaa 0x7da091c2b908fa 0x95e23d87670206 0x1d040b683c30e25) (w 0x48c154847b04ae 0x170c09441238eaa 0x1414d87b91346 0x11ec01541238246))))) (q (q (q (q (w 0x48c3aa8719017a 0x21aa091c47d0eca 0x10c2003c23b000e 0x1a0412bc9bb08ae) (w 0xe2c2a982dd07fe 0x4dc0788101000e 0x48c0058003017a 0x1a2434980c303ce)) (q (w 0xc74308847d0eca 0x843b9847b0ece 0x87429c4007804e 0x1dc414083d30b22) (w 0x1c38c803d019e 0x843b987650ece 0x5cc091847d08f6 0x67437281ce800f))) (q (q (w 0xf4c07c804d029a 0x108a005c5430246 0x4f42ae403d827a 0x1b3c4a285710846) (w 0x17dc14082e5186a 0x20642a181230916 0x67423d847d039e 0x33c0a68d3a819f)) (q (w 0xe940018b29033a 0x11ec00581cf1032 0x8742cf40cf800e 0x70408e87c5026f) (w 0x79c0918003019e 0x11f420382a70a86 0x33e23d800b000e 0xa9c2a181370501)))) (q (q (q (w 0x11f4005811d880e 0x368a09bc00708f6 0x5ce0e788190412 0x21c09e81df0981) (w 0x7063e981ce810f 0x11ec0028003010d 0x3ba043c1230916 0xc6c15182d30166)) (q (w 0xb1407882a105d2 0x78468f84c909de 0x21c655856f0ae2 0x70403881f3033a) (w 0x53400f802502e6 0x17dc00281a7026e 0x150c0f381230916 0x11f40e7862f1032))) (q (q (w 0x524003847b0016 0x33c34a80cf028a 0xe94091847b0006 0x752059c0070016) (w 0x33e001801f004a 0x33c13f829b0079 0x296c0eb856f0aba 0x79c24585f7033a)) (q (w 0x11f40e788190a86 0xe9405983970d2a 0x11ec09180070016 0x11f408e403d8006) (w 0xe9405983970d2a 0x11ec09180070016 0xbd465f40cf8006 0x347c26480f1095a)))))))) (q (q (q (q (q (q (q (w 0x21c655856f0ae2 0x7c01281730382 0x69c01e80cf029a 0x1efc05983970d2a) (w 0xe940e787cb0c5e 0x17dc00181e70016 0x48c23e848b08f6 0x1840bc400b800e)) (q (w 0x5b42fb81ad040e 0x11f4091800b0e82 0x1daa00fc47b000e 0x2d4140821d1a06) (w 0x1de2012c16d017e 0x1e4012877d013a 0x69c00587410eda 0x22243df831d0d12))) (q (q (w 0xc8c20382a70f96 0x11ec003847d093e 0x48c00f83970042 0xf603a83c2804b) (w 0x342c14081b3058d 0x814109814b186a 0x3342043c16d0bee 0x306414085cb045e)) (q (w 0xe5c01280870046 0x48c01085f7003e 0x2c3a0816d000e 0x1f441d28576803f) (w 0x1d040b6801f174e 0x11ec09180070016 0x336c30240078006 0x7e45f876a8017)))) (q (q (q (w 0x12ba00dc01b0b9d 0xbd42814023829a 0x21e1c68b5a804b 0x1622059cb9302c9) (w 0x181a067c169032e 0xbe41b340b7816e 0x40c3aa40ef80de 0x2ec2b0411d8ece)) (q (w 0x28e1c480a28247 0x814103818f1b11 0x29605282b2826f 0x1d020a2c1ff0e81) (w 0x9c7034149842a 0x3f607e848082cb 0x5ce02280470b35 0x5e614a8cad0ba1))) (q (q (w 0x34a20c7c1ad0e81 0x1fc2b080f100c2 0x1dc20cbc5f70902 0x1c6423e8765080a) (w 0x101405e8248835b 0x11f43ab87650e32 0x6c438741b388f6 0x6c620280bd00fe)) (q (w 0xc74308811d11e5 0x6b41fd81790383 0x52a0bcc40d08f6 0x1d746a281fb0d16) (w 0x17dc2aa832b0dfe 0x1d0403f806700c2 0x1cb418e8611195e 0x2f403f80d100ce))))) (q (q (q (q (w 0xc7c23d831d0c22 0x11ec18e86110042 0x52a0eac179081a 0x63405e81d7832e) (w 0x6b41fd817903aa 0x95a0bcc719081a 0xe2c06182dd1202 0x23cc01f86930d12)) (q (w 0x1fc037831d0c22 0x1fc06880670e5a 0x1d9423d831d0c22 0x1c6c010831f08fa) (w 0x100c23d831d0c22 0x11f40bc876507fe 0x21a456585d08187 0x75c48c8740831b))) (q (q (w 0x843a98c150246 0x48e177847d0eca 0x1d0412089190f15 0x350c0eb80bf0656) (w 0xbbc18e86890c22 0xb74091838b05ba 0x63423e87650716 0x6fc0fd81208247)) (q (w 0x269c0eb87410e0a 0x18409187471b22 0xc7430885f700fe 0x1d3c078818d08f6) (w 0x1c6c0d683fb0186 0x1c82061c47d02f2 0x184078874103b6 0x1204657832b0e2e)))) (q (q (q (w 0x1ca438a8ad900fe 0xc7430880c30e3a 0x11f40bc87650e36 0x6c2061c47b0042) (w 0x1c07c86511536 0x209428f839c8243 0xec3008799033a 0x1d04387806f0386)) (q (w 0x1fc30880f10202 0xc7424080fd0ac2 0x2f40d9812117ee 0x100c1ff87870f46) (w 0x11ec23e840d080a 0x1dfa080c0c30042 0x15543aa4121812a 0x48c01587588247))) (q (q (w 0x48e0e0840c8057 0x3c40c6417988f6 0x2f40cb84810296 0x51e23d8147081a) (w 0x30c1fd810102f2 0x76c3a040c38e32 0x10342f287668203 0x103405e80c308f6)) (q (w 0x6362ca876882f3 0x5960c6856102c9 0x9441e2861d0159 0x3a407383e3001a) (w 0x3f430f8689007e 0xc74240807f0802 0x3e423d87670232 0x30c206877102ca)))))) (q (q (q (q (q (w 0x1c6420680bd02f2 0x2b61a285a6801b 0x340918489028d 0x202006c47b02f2) (w 0x11f42fb84d70792 0x3600687188103 0x3420882190295 0x1d2432587068187)) (q (w 0x3414b853481cf 0x12bc0a683c281d3 0x3f60f3805281f3 0x1db438084670401) (w 0x7c40a6831d0cf2 0x73c40c87411956 0x1cbc16b85fa8233 0x1d9c08e85991abe))) (q (q (w 0x32bc03880f1016a 0x1d04003800d03ee 0x11ec18e861101fa 0x145c0dd80c281fb) (w 0x17dc1c583fd0642 0x45c3b382f5178a 0x3f41d2840d08f6 0xc341e089008187)) (q (w 0x19bc196845d0a72 0x2dec0238609067a 0x8742068ca5018e 0x1c405a808d0d92) (w 0x1c08b81f7195e 0xc7433c861109e6 0x30c3a080fd08f6 0x3a4208814a808f)))) (q (q (q (w 0x80c1da80b30376 0x2ce010847b001a 0x1b2408e81e51b71 0x17dc0fb8caf016a) (w 0x2cc3a0831d0c22 0x8407e83a5008e 0x1c12003c00708f6 0x269c3c0806101f2)) (q (w 0x11e17a80bf00fe 0x1d943b3832b0ed5 0x11ec010847d0ee6 0xaa003c0070167) (w 0x3243a1402b88f6 0x1c3b2802b0187 0x83c3a8402b88fa 0x20424a87470ea6))) (q (q (w 0x52c01581890386 0x18440108383048a 0x11f40038765063a 0x1c468c408188f6) (w 0x1844040874101d3 0x11f40038765063a 0x1d2c19587468103 0x20604080b281f3)) (q (w 0x1e243a980c9017d 0x11ec0c4802a8167 0xae04083a5000e 0x3a623e80e90ec9) (w 0x11c05980c901f1 0x3a43a0802b034e 0xc7434486110042 0x11ec23e80070eca))))) (q (q (q (q (w 0x4ec346402b8102 0x343a189570386 0xc7430880e90e82 0x1c23d847d0eca) (w 0x2060108772808f 0x11c07c811d12ad 0x1d9423d831d0c22 0x1cda059c47d000e)) (q (w 0x344d5832b0276 0x361207ec31d0c22 0xf6416e8557061e 0x13ec1af835b064a) (w 0x1c1428d803b033a 0x3c405980fd0f02 0x255c4d3806b00de 0x1b0c07c80c9159e))) (q (q (w 0xd844498689086a 0xc7430880e90e82 0x11ec0108047036a 0x11f400387650056) (w 0x4dc5ad40078102 0xae29987008043 0x1e00381290019 0x82006c24d0df5)) (q (w 0x26ca010c16f010e 0x184010403b800e 0x18442408133016a 0x1c5cb4021863a) (w 0xc9c1db8600808f 0x1844016874b104a 0x1c5ac4081863a 0x1c3fd40878e82)))) (q (q (q (w 0x3a6003896e8167 0x82049c13f0125 0x860fb87410a96 0x18bc3a1837500b9) (w 0x1d9c0e780210e26 0x1d0207cc755023a 0xf2c59e4047808e 0x18d450e82ed07aa)) (q (w 0x17e207ec00708d2 0xeb432f4117800e 0x114c23284630fe6 0x3b438c4123885a) (w 0x54544815e8253 0x3ec3f0887502fe 0x84038856101fe 0x2064252826300a6))) (q (q (w 0x18ec0af4015839e 0x51e003884280a7 0x41e0838de70011 0x11ac083415f800e) (w 0x1d02083c00704aa 0x543b54147828e 0x9f200ac0e90eaa 0xb8406a8237117a)) (q (w 0x17c420a811311e2 0x2adc24981071116 0x97c5ed89d71bce 0x1c23182550816) (w 0x11844528582820f 0x1f9413e416588be 0x23bc11e80a3046e 0x97c6f3815f0226))))))) (q (q (q (q (q (q (w 0x9544eb81650ada 0x14a051c107000e 0x21d40f7860702fe 0x206407f80fb018e) (w 0x1d940e780210ac2 0x9c0d180710146 0x129400a87550ed6 0x5613180e901f2)) (q (w 0x4a2010c1250b81 0x3cc65480278de2 0x4f4092802a80a7 0x1d54029872f0276) (w 0xae18e86110e86 0x843a14015802a 0x28e2a0817680a7 0xedc27b806f0321))) (q (q (w 0x26241a385af17f2 0xf7c3a040c789ee 0x15e1bf805681f3 0x9da07dccd90e81) (w 0x15644b1814d0506 0x1c1898b4f0ab6 0x26428e839081ff 0x120400582908133)) (q (w 0x173c02482b10392 0x101c45080a909ee 0x113c08e4107849e 0x2da089c00701e2) (w 0x72424081430172 0x173c08380490562 0x101c45080a909ee 0x1fcc2f84049849e)))) (q (q (q (w 0x4742318112816f 0x23c11180408173 0x4b2020c48109ce 0x3c408e80b900ae) (w 0x163c473816080af 0x1da42e782ad03d6 0x2e6167876b1192 0x15d205bc0b70ee5)) (q (w 0x2dc21680c709ea 0x1d5416780b90a32 0x224c18e86930a9e 0x1dac00a88c906c2) (w 0x1d5205cc7730166 0x224c20382a700ae 0x2cec150405786c2 0x67403084d10a8a))) (q (q (w 0x14c409980410e82 0x1dac05c80570b7a 0xc7430880b31192 0x543b487710eaa) (w 0x4f412d40b98ee6 0x1db41b6835d0e02 0x152410240c78172 0x4cc03081e90e82)) (q (w 0x534104831d0c22 0x1cbc09e86cc820f 0x31c42c810701e6 0x132c3aa8bd10722) (w 0x1b0c3b487710eda 0x2e420388a1086a 0xf2c1f640c7802a 0x47409684630bd6))))) (q (q (q (q (w 0xc1c1c3410781e2 0x201c2c289890227 0x1dcc05b85f108a6 0x4a628c831d0d26) (w 0x67428785491a69 0x3c09482cf0a62 0x146408384810266 0x1dcc3aa83a5018e)) (q (w 0x31e00a831d0c22 0x2f9c2e7820901f1 0x49404040f997a2 0x1d0409f83bb01fe) (w 0x1c4c6e982f317c6 0x2643498071170a 0x10d436183611126 0x1da426584ab0032))) (q (q (w 0x184409984071142 0x15c24080b5063a 0x663b388c90ed6 0x163c02080a9067d) (w 0x118c05b85eb059e 0x3e428c8019085a 0x53402b813300c2 0x23243b582250956)) (q (w 0x18444508893018e 0xd8426586c30db6 0x1db421a831d080e 0x1dc43aa87730172) (w 0x274a00cc0150ed2 0x6841cd8453055e 0x10600380f10b22 0x1d941b183690485)))) (q (q (q (w 0xdfc38c829d00ce 0x4ec28c87010642 0x10409e8c2519c6 0x47407981230e5e) (w 0x1b9c3b8875501e2 0xc743448679086a 0x150400a8407054e 0x1a841d685dc80af)) (q (w 0x1c041bd8215027a 0x175403886f10e82 0x642c880570266 0x184421a86e70ee2) (w 0xa340be4057863a 0x1cbc02085210a46 0x1b9c3aa811d01e6 0x10620382a7086a))) (q (q (w 0x9a033c6f101d9 0x33a4020848101c6 0x1da402b876d0f8e 0x1b6c3b880190b22) (w 0x5418e8611086a 0x1ba41dd845a804f 0x10608180f3055e 0x85462a86870a79)) (q (w 0x1d0438085451a8a 0x4cc03080710de2 0x5d411380410baa 0x1da420388a10db6) (w 0x9c0f588c9096e 0x6421a86e70b22 0xc7430887550ee2 0x146c0244041802a)))))) (q (q (q (q (q (w 0x1043b6807d19d2 0x224c01388c90ed6 0x1d5421a83610db6 0x16442ea80150ed2) (w 0x25200cc7710032 0x26da012c0250256 0x8cc09b4027869a 0x15240b68b9d04fe)) (q (w 0x1c4023404181ae 0x17fa024c6a50266 0x85c6cf83fb0506 0x1d0202bc00704aa) (w 0xc84012407580ea 0x2660038d9e8103 0xe52054c11d0091 0xeec304867f0126))) (q (q (w 0x374c5f1806b0122 0x3c3b5811d0e26 0x1d543b385550b5e 0x2a4035c31d0d26) (w 0x2043b240a98032 0x1cbc23280dd089e 0x10b43aa80f101e6 0x1da400c8049000e)) (q (w 0x1cba024c0a9002a 0x3c4079844d08ca 0x15c3b64081800e 0x7dc05a874116b2) (w 0x95412980810902 0x15e00387690eaa 0x3cc012825d0e5d 0x1c64033842d01e2)))) (q (q (q (w 0x15c3b28095017a 0x184421687690eaa 0x2a4024849f063a 0x5600a80190ee2) (w 0x33aa00cc8c90449 0xa5429b402580de 0x1c20b8a8a8093 0x19e14c853480af)) (q (w 0x2334037c37f13e1 0x2952040c0070dbe 0xbbc17d8ca1103e 0xe645af4095800e) (w 0x2a600383f507ee 0x15f42bc83bd0725 0x1fc0098858816f 0x101c45080c502b6))) (q (q (w 0x8a411088708027 0x183403f826f00da 0x8b413640b9880e 0xfc0ab806d04de) (w 0x71c3038194807f 0x4ac2b5852d008a 0x4d2022c0c1018a 0x18bc32a8131007e)) (q (w 0x1b600387dc807f 0x15f41bf8c710b35 0x2f60038407054e 0x124a063c00707ed) (w 0x1c3f340d7800e 0x3ce00383f481bb 0x243207cc0071161 0x1c4a640ff800e))))) (q (q (q (q (w 0x41e0038a348207 0x29d208ec0070889 0x1c4ad4123800e 0x4c60038b108253) (w 0x2d3209bc007110d 0x1c600415b800e 0x5860038bdc82bf 0x2e920b7c0071325)) (q (w 0x1c1424177800e 0x5f6003855a82f3 0x379a0bfc0071ba1 0x1c1984189800e) (w 0x656003844a8323 0x193a0cbc0071279 0x1c1b941a1800e 0x69e00385e68347))) (q (q (w 0x212031c00700c5 0x1c3294085800e 0x6c60038666835b 0x16a20d9c0070965) (w 0x1c1b741b5800e 0x6fe003833a8377 0x13f2050c0070141 0x1c22141c1800e)) (q (w 0x726003840a8387 0x29ba0eac007056d 0x1c25e41d7800e 0x77e00381ec83b7) (w 0x1d02003c00704bd 0x15243a041e598ca 0x6e60dc874083d3 0x1d020b6c16d0e81)))) (q (q (q (w 0x6dc3a0416382c6 0x1ce0398740836f 0x1d020f6c2110e81 0x7e43a041fb83fa) (w 0x7f6436874083f3 0x1d020ffc1e70d91 0x2e9c3a04201893a 0x81651587408407)) (q (w 0x1d02103c4bf0e81 0x311c3a0420f973a 0x84e65e87408423 0x1d0210ac6690e81) (w 0x33743a042198b02 0x3de07b87408447 0x1d02112c8ad0e81 0x8c43a04227960a))) (q (q (w 0x6c60d887408453 0x6ca116c1e70dd5 0x1a143a041b383ce 0x6ae0d587408463) (w 0x1d02119c3b50e81 0x2afc3a04105820a 0x8f62588740846f 0x46202cc0590e81)) (q (w 0xf43a0411983ce 0x15e0f38056807b 0x1d02033c0670e81 0x1043a041e78626) (w 0x1c041b680a08083 0x612050c413027a 0x2743b5424186f2 0x1da43b9876d0ece))))))))) (q (q (q (q (q (q (q (q (w 0x11a42488bda8487 0x21340f5424588c6 0x137402b42498ee2 0x10413c820e80af) (w 0x2640e8815b0456 0x6bc08b404184aa 0xc4423c83a88133 0x69c0638399060a)) (q (w 0x1420adc413041a 0x1f2c40087550142 0x26da028c1cf0c5e 0x35c18b81bb00de) (w 0xa9c209808105ce 0x2d4028406f880e 0xac03381e702b6 0x11c2a64051802a))) (q (q (w 0x31c2ac82ef029a 0x540158413041a 0x7540af83a880cf 0x104c068813d01fe) (w 0x255423a80d08103 0x20456382b30376 0x18bc03380b501aa 0x54209802b039e)) (q (w 0x4fc14f405180a2 0x1d94033c75505be 0x73c31787cb1002 0x1463b680510103) (w 0x36c0af82730ec5 0x104c020825507ba 0x54040811703fa 0x10a015c0510056)))) (q (q (q (w 0x1aa020c5510052 0xae02880470056 0x1d540388d8f0e5d 0x10c05087648087) (w 0x1844015876d00ce 0x543e5831d1002 0x9540dd89548057 0x51c01540518826)) (q (w 0x1574074801e80cf 0x18440158043027a 0x19c3e58419063a 0x23141b88954803f) (w 0x652015c1d70152 0x231406c895506e2 0x7a015c13f0056 0x21c00f40438076))) (q (q (w 0x4ec038825a80cf 0x138c250406b80ce 0x11242bf84750103 0x2a6209801f12aa) (w 0x58422484630101 0x104c00f83991176 0x1b141b480a8803f 0xc74308807103c6)) (q (w 0x158405a80c705de 0x20600a841300ce 0x834040801f04a9 0x19c00a8561016a) (w 0xc7430880ae802b 0x543b2806700d6 0x7e15580158086 0x542d284410195))))) (q (q (q (q (w 0x29c2f481368087 0x10e00a8043166a 0x11ac0bf83430be5 0x43416d81db0bc2) (w 0x34043d14067802a 0x74a035c79d0f22 0x2c4c16682010852 0x125c3c94081802a)) (q (w 0x2be11780148153 0x52065c2350029 0x6f400a40d185aa 0x3660dc801481ab) (w 0x5207fc28f0029 0x43c00a41118222 0x4360868014821f 0x5209bc2c30029))) (q (q (w 0x42400a415b857e 0x57e16280148213 0x520bfc2c90029 0xb1c00a41958596) (w 0x6f616d80148373 0x520e8c2cd0029 0x63c00a41d58476 0x6de0db8014831f)) (q (w 0x520edc23f0029 0xaf400a41e38472 0x8ae16c801483cf 0x52117c2c10029) (w 0x41c00a423587a6 0x7760ee8014820f 0x5211cc4990029 0x7c0d442018402)))) (q (q (q (w 0x80e10180148353 0x5211dcb150029 0x5bc00a423f986a 0x846108801482df) (w 0x52126c4d90029 0x31fc00a424f98ee 0x85610a801484a3 0x52129c55f0029)) (q (w 0x86400a41918322 0x95e68e80148433 0x5212dc58b0029 0x8a400a4227844e) (w 0x6b60d680148453 0x520d8c1b10029 0x108400a422d845a 0x97e2ce801484bb))) (q (q (w 0x520d9c1b30029 0x8c400a426d8c56 0x9ce2b980148463 0x5200ec01d0029) (w 0x168c00a42778936 0x9f62d2801484f3 0x5213fc5770029 0x16c400a40318062)) (q (w 0x6ae0d58014850b 0x52000c01f0001 0xc8c00a42338466 0xa3e5898014851b) (w 0x52082c1050029 0x8f400a4237846e 0xa466dc8014847b 0x5214bc3970029)))))) (q (q (q (q (q (w 0x40400a404d809a 0x38600f80e08203 0x520bdc17b0029 0x7c0e5401583be) (w 0x11600f80448397 0x15f200fc01f007d 0x3040478091025e 0x8dc07f8240807f)) (q (w 0x12ec0f38bb4811f 0x6fc0044091856a 0x142a060c25504ea 0x3ea097c15b087e) (w 0x103c0c440fb80c2 0x131c12a80c10b6a 0x3ec13740c188ee 0x195431780c9159e))) (q (q (w 0x77e069828081f7 0x10ea120c4df0289 0x92213ac1cf0c5e 0x9ca120c2750482) (w 0x9ca13ac2990d1e 0x9fc0a2429d8a2a 0x9fe00481d902da 0x1e4a045c08b0f21)) (q (w 0xa7e04585911b7e 0x2417a80230079 0x12044ab86410e96 0x8e0e7862f02aa) (w 0xf63a48d010ea5 0x81e0f388d3040d 0xa8e0f488770405 0x1e0a154c3fb01e5)))) (q (q (q (w 0x30c03f407980f2 0xa8c10082028187 0x3cc56380a48407 0xa8e1db81ca814b) (w 0xa8a101c3a50405 0x1e4c3cd86d7092e 0x18bc01687cb1112 0x2d405242a3839e)) (q (w 0xa5c11b40a58902 0x3bc0e542ab831e 0xb4077c327092e 0x21c0c780908397) (w 0x8dc1d381d28123 0x7b42dc42ad81b2 0x1dc096845f16ba 0x8a41d3826d0296))) (q (q (w 0x7a4080850104ba 0xab4040827d051e 0x4a41f640778402 0x1f2080c46307a2) (w 0xfec1678101010e 0xe8434487a10372 0x74c18e837f014e 0x1d9410080d9046e)) (q (w 0x20203bc3a500ee 0x309203bc077008e 0x2a2080c463030e 0x6e410e80bd0c06) (w 0x1dac035807d059e 0x4041118407054e 0x74c0d1837f0732 0x1413e819d01b2))))) (q (q (q (q (w 0x338a035c20100ee 0x6aa03bc45f068a 0x40c1d5849f02de 0x954003812d114a) (w 0x6dc047407780ee 0x18dc64b89b6811f 0x118c09683db0322 0x381c38d83b28153)) (q (w 0x1dc11287430276 0x77400480a9043a 0x11c24f808f03a2 0x30a054c06b047a) (w 0x1dc3b280a900c2 0x380406b40a980d6 0x234c0e640bd984a 0x5be5c282dc8207))) (q (q (w 0x1d940aa80c30256 0x17ac0138c248187 0x1c62013c463010e 0x1a2409f87a1080a) (w 0x1dc43b2831d0186 0x2a400181d306fe 0x1ae0358077008e 0x1daa054c1e709b5)) (q (w 0x1f2c44480c38aea 0x80c0c8c19d030f 0x34043c041ab80d6 0x7363c1877f0f12) (w 0x1d9c3b481cb0ed5 0x18440d5827d0112 0x1f2c444831d0cf2 0x175a0d5c06b0406)))) (q (q (q (w 0x26ac39742038422 0xa143b287670e86 0xc743088237020a 0x32e0658250820b) (w 0x84c3b280611a31 0x84618e8611105a 0x1d9c1bf865d1ba5 0x1a4c2ea81e7030a)) (q (w 0xd40a04213863a 0x105427580b1054a 0x2bf409482e706ae 0xa41098b8f0be2) (w 0xb7a01ac005093e 0x2c63b2831d0cf2 0x4fc70389710e85 0x1d94289821d0162))) (q (q (w 0x19540db8211006a 0x4140b18005039e 0x52c03580d9093e 0xd60c781ab0196) (w 0x7e40f6882d0161 0x6ac065814b006a 0x940704035831e 0x107410340258192)) (q (w 0x1840a68d228197 0x1d4a012cacf004a 0x94070c7470406 0xa143b687650196) (w 0x67411e80ff046e 0x960db80d90672 0x35a065c1e70205 0x49420a8b03138e))))))) (q (q (q (q (q (q (w 0xc7433c807f016a 0xecc0958dd2820b 0xe4275819b0506 0x8418e86930342) (w 0x3840b180d9020a 0x32c10c81b9043a 0x1db40df837f0682 0x6dc19c819d0052)) (q (w 0x73c18e8611004a 0x6ac06c849f006a 0x5ac4b8402180d6 0x127c289821d0162) (w 0x1406c81cf0caa 0x843b680e10eca 0x127c0ce81ab004a 0xd418e8611039e))) (q (q (w 0x6dc06c806b0672 0x1da44ee87728043 0x10d4361876d0ee2 0xd401082090ed6) (w 0xcc3b2402181b2 0x82012c31d0c22 0x2bc40764021810e 0x1d9c3b5872f00a6)) (q (w 0x6a2019c1bd0eda 0xe745e883b7038e 0xb4009851b064e 0x1d9c3b487730ed6) (w 0xc7430884350d86 0x11c01987430eda 0x74410e877100d6 0x4e043802102fe)))) (q (q (q (w 0x863a5803d0e99 0x1c2c3848d010e0d 0x18b438040338e22 0x1d0c2408125027e) (w 0x1202009c01301e2 0xd63b281550866 0x15a406b841f0281 0x4340f2825d0882)) (q (w 0x36410a8149065e 0x3c401a403983d2 0x14e081815e807b 0x51200ccb850031) (w 0x1fc030811519aa 0x260a035c1cf0caa 0x1aa058c25502ee 0x452035c743024a))) (q (q (w 0x18442408133024a 0x4bc2c640e1863a 0x104c26240ed8976 0xd402080e08207) (w 0x974021823281c3 0x10e06c822703ca 0x39a06cc1a10559 0x8406c8765023e)) (q (w 0x4fc05e8463118a 0xc743448611084e 0x67410081d306fe 0x3661d280430102) (w 0xfec20987a10ec9 0xab40fc85b281cf 0x2e141f241059462 0xcc5df81050eca))))) (q (q (q (q (w 0x49409a89a700c2 0x117c462861101b2 0x17c0ce84630042 0x1184040818f08ca) (w 0x74c1bf80e7017a 0x10c100831d0d12 0x860438013074a 0x118c01e88c900dd)) (q (w 0xce0098021008e 0xe644aa8317090d 0x104c05a80f3087e 0xcc07880350902) (w 0x1d92019c0210026 0x325c01c8a310046 0x3c408781110066 0x6ea010c3a50042))) (q (q (w 0x642011c11d010a 0x167a019c021008e 0x87404f80a7041a 0x4c019827d03a2) (w 0x84023836110e6 0x8c1e589528067 0x8e209811d0376 0xba4250831502e1)) (q (w 0x104c011844912aa 0x2fc0c5878a8047 0x104c0524039839a 0x84009803501e2) (w 0xd201ec03301e2 0xcc078803d0046 0x8604380210026 0x7a415a80ed004d)))) (q (q (q (w 0x65a019c11703fa 0x13fc06d80b101d6 0x2b2201ec41304aa 0xd24118837d071e) (w 0x21c6718c25017a 0x8f2021c11703d2 0xc0db8055044a 0x17341c783eb03a6)) (q (w 0x119446282570632 0x8e40f48bbf0086 0xcc08b81fd015a 0x52c02f89508007) (w 0x63c0db808f03f2 0xdc253404383fa 0x5fc11282e3168a 0x3fa01bc2570086))) (q (q (w 0x95c01b807300ea 0x964696814a806f 0x3ec3a14043831e 0x5fc5a2821d039e) (w 0x95c01b81410086 0x35c2328461118a 0x1d9401982390006 0x8408b81fd007a)) (q (w 0x177c07340038026 0xc21280f906fe 0x2efc0aa40038026 0xce02880d70eca) (w 0x61407f81030069 0x2b40788033087e 0xc088811703fa 0xd2019c0130042)))))) (q (q (q (q (q (w 0xc07880330826 0x77410d40038026 0x2442c683d701ca 0x45c0fe81e9010e) (w 0x184405082568067 0x254a01bc31d0cf2 0xe3c01b403d9592 0x1db44aa81bb007a)) (q (w 0xe7c46640378052 0x5ba01ecbbf06ee 0x1ce2021c18506fe 0xbc11b400d801a) (w 0xc040c9807b00d6 0x318427681990276 0x174c31d815d001a 0x6040088283161a))) (q (q (w 0x76c137826b029a 0x35c01e8043043a 0x73c32a867900c2 0xc7430881211356) (w 0x9401a812b0e86 0xc01980370eca 0x21c08b81fd0472 0x3182006c0130042)) (q (w 0x10c1be821d1252 0x73c32a803d06a2 0x1cfc2d687368023 0x3584135402f8e72) (w 0x10c10c821d09d2 0x440178131024e 0x114c20784510b1e 0x1d0c09089ab001a)))) (q (q (q (w 0x4ac41086110caa 0xd41b0831d039e 0x21c01b8765004a 0x45c0f481fd0472) (w 0x4c01080030066 0x1d9438d818c801b 0x461fd8413084e 0x37409d8d6f0609)) (q (w 0xa405a8955018e 0x3c401a80e10902 0x21c0018011001a 0x123a001c0130042) (w 0x363e18385064e 0x742008c2710a29 0xa7c2464013847e 0x83c1bf821d0afa))) (q (q (w 0x6dc156810103a6 0x1dc20382a700b6 0x9c12440218006 0xa3c0e88261043a) (w 0x8603b805b0042 0x23c012c2050855 0x17c423782e703ce 0x2f41a18337078e)) (q (w 0x127c0018463184a 0xa60db81d30042 0x6b44b182770501 0x63c00182370522) (w 0xbe02381b703a6 0xbc00281a304a5 0x127c00181b70052 0x9a002c0470042))))) (q (q (q (q (w 0xb3c03e812d0c6e 0x1412d817f03a2 0x752002c003008e 0xa32010c0af0152) (w 0x52c34780f7030e 0xc24f802104a2 0x63c0ce8005008e 0x11c0c34021836e)) (q (w 0x32a013c19d000a 0x9c0ea825f083a 0x84023849f0006 0x9e0b680088043) (w 0xa605a85650901 0x5f436781790289 0x8fc2cf868f0052 0x5fc0e8821d03c6))) (q (q (w 0xa9c00285d50062 0xc010825b080e 0x22241214029808e 0xa412d802f8f96) (w 0xc02380050042 0x1de40e58776800b 0x1a244448039039a 0x2d40d886110cf2)) (q (w 0x12413d831d0f96 0x22400a82950bb2 0x63c155814b047e 0xc13a8047033a) (w 0x16c0d383a8802b 0x440a240218826 0x840da81a300aa 0x7411f803103b2)))) (q (q (q (w 0x9d40bf81d103c6 0xc4009401184b6 0x5412d8011005e 0x11c001800504ea) (w 0xedc0774005810e 0x1dac3b38327005a 0xc7433c86110ed2 0x4a2008c7cb1112)) (q (w 0x83c17382eb004a 0x43c56082370a76 0x4dc0c780470006 0x22009c005045e) (w 0x161200ec20f18e6 0x114c40384370226 0x1f1a012c31d0d26 0x4a43cc878b07f6))) (q (q (w 0xa628c853b09f2 0x1844099800f0901 0x17c4012800f863a 0x1efc00e80790052) (w 0x67407880830f96 0xc3b68137036e 0x63c0238bb50b1e 0x760098005045e)) (q (w 0xa341ed81fb01ed 0x127c0018013003a 0x1409b81b7008e 0x6600c87708027) (w 0x43c11b816d03bd 0xc002813701e2 0x6743e588890186 0x158c004401d808e)))))))) (q (q (q (q (q (q (q (w 0xc009801d04a6 0x140db8047093e 0x83c0044013810e 0xc3e587bf0032) (w 0x14088810f008e 0x2bc0ad84da8033 0x11c00280310032 0x4602380110006)) (q (w 0x52a00ec0d30469 0x44288801d0d1e 0x14078849f0062 0x90a008c0470006) (w 0x1f2c44480110032 0x5b41204019808e 0x3422c8778803b 0x1cbc0be80790546))) (q (q (w 0x7414881110212 0x3c4240800f016a 0x1efc18e86930026 0x56c0f180af0f96) (w 0x4400c821d000a 0x14a006c003008e 0x4400681d5083a 0x4c023849f0006)) (q (w 0x3e068814a801b 0x32008c03102be 0x4e00a800d810e 0x512008c2750021) (w 0xa04171820b03b2 0x43c08880271a16 0x440028243021a 0xc74308800d0026)))) (q (q (q (w 0x11c00187cb1112 0x932008c01302be 0x1040a0401584fe 0x54118828d1856) (w 0x12ec026856305c6 0x127c008824d0472 0xc0068005008e 0x1640a040118026)) (q (w 0x4c08681110522 0xa74138829b000a 0x75413a823f0062 0x4e0088003001a) (w 0xc40098023009d 0x11c00881d5047e 0x3413a800501e2 0xe0a380870006))) (q (q (w 0x1d0c002c0450265 0x13cc2b080710ed2 0xc006c31d0c22 0x16002807e8023) (w 0x1dc43a1821f0ed5 0x1db43e587bf0ed2 0x31a009c0030022 0x32438c87650836)) (q (w 0x6c05c80b50176 0x176c2a684cd05de 0x1d0c0ab80110ed6 0x1efc2ea80130ed2) (w 0x4e3b680030f96 0x274110867f016d 0x31406488710c12 0x13340d280b9007e))))) (q (q (q (q (w 0x176c46481571a02 0x1efc3b487730ed6 0x21cc44987430f96 0x4c3b6800d06c2) (w 0x4e059800d8006 0x21c4110859303d5 0x6c05c803f018a 0x176c0ab84d1095e)) (q (w 0x1da43b887430ed6 0x101c15387cb0f7e 0xc743088004802b 0x8841438268800b) (w 0x181c0a981428033 0x3140d2819f092e 0x1fc2b58005007e 0x6415387cb0f7e))) (q (q (w 0x1c4203860d02ae 0x1824676401b8006 0xfc0628183034a 0xa9c03f852d0ad6) (w 0x1efc0ab84ab080e 0x1e64038801d8f96 0xc2a7801b0116 0x19f458683928037)) (q (w 0xc3c26986ab0d5a 0x23ec19f848d0772 0x1b6c0a7826504ce 0x960628591086a) (w 0x21c41448183067d 0x9400c81f103e6 0x2b3c099803f018a 0x1b6c18e861100fe)))) (q (q (q (w 0x18343e58419086a 0x16443c58407054e 0x6c3c8879300e2 0x18c200cc54f0006) (w 0x92c374839b068e 0x12ba000c0970002 0x5cc0008159002e 0xc74308807f0266)) (q (w 0x101c15385790dce 0x1b6c3e587bf02ea 0x125c00e4001886a 0x16dc2a78071000a) (w 0x59a00dc003000b 0x5c18581830c12 0x5e25782a103e2 0x2a00ec8d10f95))) (q (q (w 0x1fc0cf81a5029e 0x1f2c20c801d03e2 0x3400280188017 0x1600187690026) (w 0x142ea801b0029 0xc009800d0ed2 0x1a642f840058e86 0x149c0bd87fd045e)) (q (w 0xa006c54110f6 0x7d4655401380e2 0x20640f8807f0006 0x65200ac003039e) (w 0x2b8c214814b0456 0xaa200cc41b01e6 0x164c2bd82d106fe 0x67412380190ee2)))))) (q (q (q (q (q (w 0x10d436d81ef0016 0x4cc0788819016a 0x3243b281cf0c5e 0x2ec38c8407054e) (w 0x4fc655400b80fe 0xc05d87190016 0x1fc00a826704ca 0x2df4650400b8ed6)) (q (w 0x5600182ef012a 0x14009803b0015 0x2e00280e90e86 0x4e19980d50a11) (w 0x1200cc5610005 0xac3b3401b81d2 0x31c1778ca1064e 0x1c64025841b00da))) (q (q (w 0x1b0c18e86790ed6 0x1dcc0eb8003086a 0xc743088acf0eca 0x6c03f80b50176) (w 0xc03880050016 0x46c09c872e803b 0x1c64025807d01be 0x1dcc3b8876b0eda)) (q (w 0x2ec21a86e70d86 0xc74308813300fe 0x2c00e80710006 0x1401d80030036) (w 0x19c11d40058e86 0x5fc0f08b5c8017 0x41c08880d50026 0xa640b482728027)))) (q (q (q (w 0x158404981188037 0x9cc2748984803b 0x52a012c2991546 0x104c01285d90062) (w 0x7dc0788020804f 0x8c209802511de 0xc01380230026 0x2efc70780dc8027)) (q (w 0x35c0dd839908da 0x2e005844708c6 0x1d9c08c85990515 0x4c005800300e2) (w 0x172005c0e9000a 0x4643d78ce901c6 0x1c43b885610b22 0x1b6c3b4876d0ee6))) (q (q (w 0x4c0058021886a 0x2e0748003000a 0x1d9408c8d4300b9 0xc18e861100e2) (w 0x35a005c00b0027 0x2dec19083690386 0x3c1164023994a 0x622007c031047e)) (q (w 0x231400489550136 0x1cbc4de87670366 0x1dac0018071027a 0x1b0c1b681c0804b) (w 0x48c012804b0e02 0x3c3b9841300ae 0x6e3b580030036 0xa4c00d801d0ec9))))) (q (q (q (q (w 0xc03880050016 0x6e00580030132 0x4c00a80cf049d 0x2d43b58031001e) (w 0x19e40fb80f10ac2 0x2c0018005063a 0x37c08d828a801f 0x1b9c007877300fa)) (q (w 0x1dc40fb8119086a 0x2c00180710ed6 0xf6c010400f8036 0xc00d800f035e) (w 0x425b400b8016 0x2e005876c8003 0xa64139400f8076 0x5c057814b029a))) (q (q (w 0x2d4046817303fe 0x73c2b081f71032 0x16dc3b587691192 0x153c009c071052e) (w 0x1400180310166 0x7aa00ac00f0016 0x5441408597043a 0x5cc0468017029a)) (q (w 0x15840fb8819016a 0x1dcc00981c5039e 0x16dc3b587691192 0xc2a780b300e2) (w 0x2c002800f002a 0x329432281ee8027 0x67407e87650412 0x340518a310642)))) (q (q (q (w 0xc2a087fd10f6 0x118c0118764801b 0x19740bf4015848a 0x542ba8767033a) (w 0xd8433c80f11126 0x343b5831d03ee 0x1da400183a50ee6 0x1dac4648000801b)) (q (w 0x1dc400685910166 0x1413180710ed2 0x4c00780030016 0x2d407882788003) (w 0x40018caf0266 0x16352800300e2 0x62005c01f039d 0x360028743024a))) (q (q (w 0x1e0008165000d 0x2e000800b0005 0x3e3a187690192 0x3ca008c0e90021) (w 0x40068389019a 0x5609f800c8027 0x35a008c0050021 0x3400084150392)) (q (w 0x4ec006401788c6 0x1c0406484728033 0x5c00dc7650e86 0x5e006813f0006) (w 0x19420a80f500c5 0x1c04397801b0ece 0x4fc00880030ed6 0x5c00cc019001a))))))) (q (q (w 0x7600d8002802f 0x4c00381110011 0x1e006841500da 0x1c004c0150039) (w 0x2edc05540078032 0x1db40b082170276 0x2c034842f016a 0x1d0c3b4801b0e02)) (q (w 0xc003849f002e 0x400684270022 0x3040044003802a 0x4424f80170002) (w 0xc0070006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1794230),(2,183),(3,1892534),(5,6912663574),(6,152),(7,15436529751),(11,2072758),(121,118761685926038),(133,1253404),(432,416),(1053,3416411),(1283,1558314196654506013)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563551 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (w 0x3cc1bf8a070215 0x2c3b280b5082a 0x1da43b9800f0ece 0x20ec000800d0e86) (w 0x1400b800706c2 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h32 h39 h55 h59 h61 h79 h80 h95 h96 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2563551 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1177 u95 95),Z2231,Z3317⟩,⟨(R Z375 u16 16),(R (R Z1393 u95 95) u123 123),(R u112 Z2462 112),Z3716⟩,⟨(R u15 Z633 15),(R (R Z1793 u97 97) u103 103),Z2730,(R (R Z3903 u32 32) u96 96)⟩,⟨(R u18 Z972 18),Z2065,Z2947,Z4128⟩⟩,⟨⟨(R u65 Z118 65),Z1239,Z2265,Z3439⟩,⟨(R u65 Z447 65),(R Z1441 u96 96),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3774⟩,⟨(R u80 Z700 80),Z1852,Z2767,Z3935⟩,⟨Z1032,Z2097,Z2995,Z4165⟩⟩,⟨⟨(R u1 Z206 1),(R Z1282 u81 81),Z2311,Z3539⟩,⟨(R u15 Z524 15),Z1481,Z2643,Z3823⟩,⟨(R (R u80 (R Z824 u79 79) 80) u96 96),(R u34 Z1911 34),(R u127 Z2834 127),(R (R Z4019 u32 32) u96 96)⟩,⟨(R Z1072 u81 81),(R u34 Z2131 34),(R Z3095 u59 59),(R Z1072 u81 81)⟩⟩,⟨⟨Z300,(R u82 Z1332 82),(R u112 Z2357 112),Z3613⟩,⟨Z565,(R Z1547 u96 96),Z2683,Z3863⟩,⟨Z948,(R (R (R u39 Z1979 39) u47 47) u55 55),Z2888,Z4063⟩,⟨(R u82 Z1120 82),(R (R Z2193 u47 47) u59 59),(R Z3201 u61 61),(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1182,Z2243,Z3327⟩,⟨Z406,Z1403,(R u112 (R u80 Z2468 80) 112),Z3722⟩,⟨Z652,(R u34 Z1801 34),Z2742,Z3913⟩,⟨(R u82 Z998 82),Z2074,(R (R Z2960 u123 123) u125 125),Z4132⟩⟩,⟨⟨(R u65 Z128 65),Z1251,Z2269,Z3463⟩,⟨Z460,(R Z1446 u96 96),(R (R Z2615 u55 55) u59 59),Z3791⟩,⟨Z722,(R u39 Z1867 39),Z2782,Z3939⟩,⟨(R Z1044 u17 17),Z2106,Z3003,(R Z1044 u17 17)⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1290 18),(R Z2323 u125 125),Z3559⟩,⟨(R u15 Z531 15),(R (R Z1497 u95 95) u125 125),Z2647,Z3832⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),(R u127 Z2847 127),Z4044⟩,⟨(R u18 Z1081 18),(R u98 Z2148 98),Z3113,(R u18 Z1081 18)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z1363 u31 31) u59 59),Z2363,Z3637⟩,⟨(R Z590 u16 16),(R u98 Z1736 98),Z2693,Z3874⟩,⟨Z952,Z2011,Z2901,(R (R Z4073 u32 32) u96 96)⟩,⟨Z1135,Z2198,Z3223,Z1135⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1214,(R u112 Z2254 112),Z3337⟩,⟨(R u1 Z421 1),(R Z1415 u32 32),(R u112 (R u80 Z2479 80) 112),Z3738⟩,⟨Z664,(R u98 Z1826 98),Z2749,Z3917⟩,⟨(R u82 Z1008 82),Z2083,Z2966,Z4156⟩⟩,⟨⟨Z146,Z1264,(R (R Z2297 u47 47) u61 61),Z3488⟩,⟨(R Z509 u66 66),Z1455,Z2621,Z3803⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z1887,Z2789,Z3950⟩,⟨Z1053,(R Z2114 u97 97),(R Z3015 u114 114),Z1053⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1308 18),(R Z2328 u125 125),Z3575⟩,⟨Z547,Z1510,Z2656,Z3840⟩,⟨Z924,(R u98 Z1942 98),Z2872,Z4048⟩,⟨(R u82 Z1103 82),(R u98 Z2157 98),(R (R Z3120 u123 123) u128 128),(R u82 Z1103 82)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1369,(R u112 Z2369 112),Z3680⟩,⟨Z618,(R u39 Z1751 39),(R Z2699 u114 114),Z3882⟩,⟨Z962,(R u112 Z2052 112),(R Z2910 u128 128),(R (R Z4077 u32 32) u96 96)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2214,(R (R Z3227 u125 125) u128 128),(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1227,Z2258,Z3375⟩,⟨(R u65 Z440 65),Z1429,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3745⟩,⟨Z671,(R u98 Z1837 98),Z2753,(R (R Z3925 u32 32) u96 96)⟩,⟨(R u82 Z1012 82),Z2091,(R Z2990 u50 50),Z4160⟩⟩,⟨⟨Z175,Z1273,(R (R Z2302 u47 47) u61 61),Z3496⟩,⟨(R u15 Z517 15),(R (R Z1471 u31 31) u61 61),Z2633,Z3809⟩,⟨(R u80 Z814 80),(R (R Z1904 u97 97) u103 103),Z2799,Z3957⟩,⟨Z1064,(R u34 Z2119 34),Z3088,Z1064⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1325 82),Z2339,Z3591⟩,⟨(R Z559 u79 79),Z1535,Z2679,Z3854⟩,⟨Z936,Z1955,(R Z2880 u55 55),Z4055⟩,⟨(R u82 Z1113 82),Z2170,Z3195,(R u82 Z1113 82)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z1389 u95 95) u123 123),Z2380,Z3686⟩,⟨Z628,(R u39 Z1765 39),(R (R Z2722 u55 55) u61 61),Z3886⟩,⟨(R Z966 u81 81),Z2056,(R (R Z2934 u59 59) u61 61),Z4119⟩,⟨Z1159,(R Z2222 u123 123),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1159⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1179 u95 95),Z2232,Z3318⟩,⟨(R u80 Z387 80),Z1394,(R u112 Z2463 112),Z3718⟩,⟨(R u15 Z634 15),(R (R Z1794 u97 97) u103 103),Z2733,Z3907⟩,⟨(R u18 Z983 18),Z2067,Z2948,Z4129⟩⟩,⟨⟨(R u65 Z125 65),Z1242,(R u112 Z2266 112),Z3452⟩,⟨(R u65 Z449 65),(R Z1442 u96 96),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3786⟩,⟨(R u80 Z701 80),(R u39 Z1854 39),Z2768,Z3936⟩,⟨Z1038,Z2100,Z2997,Z4167⟩⟩,⟨⟨(R u1 Z207 1),(R Z1285 u81 81),Z2313,Z3540⟩,⟨(R u15 Z525 15),Z1490,(R Z2644 u123 123),Z3826⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1916 34),(R u127 Z2837 127),(R (R Z4035 u32 32) u96 96)⟩,⟨(R Z1074 u81 81),(R u34 Z2134 34),(R Z3096 u59 59),(R Z1074 u81 81)⟩⟩,⟨⟨Z306,Z1341,(R u112 Z2358 112),Z3620⟩,⟨Z575,(R Z1552 u96 96),Z2690,Z3866⟩,⟨Z949,(R (R (R u39 Z1982 39) u47 47) u55 55),Z2891,Z4064⟩,⟨(R u82 Z1121 82),(R (R Z2195 u47 47) u59 59),Z3220,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨Z88,Z1192,(R u112 Z2250 112),Z3328⟩,⟨(R u1 Z414 1),Z1404,(R u112 (R u80 Z2470 80) 112),Z3724⟩,⟨Z653,(R u34 Z1802 34),Z2745,Z3914⟩,⟨(R u82 Z999 82),Z2076,(R (R Z2961 u123 123) u125 125),Z4153⟩⟩,⟨⟨(R u65 Z129 65),(R Z1256 u17 17),Z2273,Z3464⟩,⟨Z472,Z1447,(R (R Z2616 u55 55) u59 59),Z3793⟩,⟨(R u15 Z735 15),Z1872,Z2783,Z3944⟩,⟨(R Z1048 u17 17),Z2109,Z3004,(R Z1048 u17 17)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1293 18),Z2324,Z3560⟩,⟨Z541,(R Z1498 u125 125),Z2652,Z3835⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1936 98),(R u127 Z2850 127),Z4045⟩,⟨(R u18 Z1083 18),(R u98 Z2151 98),Z3117,(R u18 Z1083 18)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R Z1364 u31 31) u59 59),Z2365,Z3639⟩,⟨(R u80 Z597 80),(R u98 Z1739 98),(R Z2694 u114 114),Z3875⟩,⟨Z953,(R u39 Z2017 39),(R Z2906 u128 128),(R (R Z4074 u32 32) u96 96)⟩,⟨Z1141,Z2200,(R (R Z3224 u125 125) u128 128),Z1141⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1215,(R u112 Z2255 112),Z3339⟩,⟨(R u1 Z423 1),Z1423,(R (R u112 Z2482 112) u128 128),Z3739⟩,⟨(R Z665 u79 79),(R u98 Z1827 98),(R Z2750 u125 125),Z3918⟩,⟨(R u82 Z1009 82),(R Z2086 u33 33),Z2969,Z4157⟩⟩,⟨⟨Z159,Z1265,(R Z2298 u47 47),Z3489⟩,⟨(R Z510 u66 66),Z1464,Z2623,Z3805⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z1898,Z2793,Z3951⟩,⟨Z1057,(R Z2115 u97 97),(R Z3016 u114 114),Z1057⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1316 82),Z2329,Z3578⟩,⟨Z548,Z1532,(R Z2670 u50 50),Z3841⟩,⟨Z926,(R u98 Z1943 98),Z2873,Z4049⟩,⟨(R u82 Z1107 82),(R u98 Z2160 98),(R (R Z3122 u123 123) u128 128),(R u82 Z1107 82)⟩⟩,⟨⟨Z329,Z1370,(R u112 Z2370 112),Z3682⟩,⟨(R u15 Z621 15),(R u39 Z1752 39),Z2700,Z3883⟩,⟨Z963,Z2053,(R Z2911 u128 128),(R (R Z4078 u32 32) u96 96)⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2217 u123 123),(R Z3228 u125 125),(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨Z113,(R Z1234 u96 96),Z2259,Z3399⟩,⟨(R u65 Z441 65),Z1430,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3756⟩,⟨Z681,(R u98 Z1839 98),Z2755,Z3929⟩,⟨Z1021,Z2093,(R Z2991 u50 50),Z4161⟩⟩,⟨⟨Z186,Z1274,Z2303,Z3505⟩,⟨(R u15 Z518 15),(R (R Z1473 u31 31) u61 61),Z2636,Z3810⟩,⟨(R u112 (R u80 Z816 80) 112),Z1905,(R Z2802 u114 114),Z3958⟩,⟨Z1065,(R u34 Z2122 34),(R Z3092 u59 59),Z1065⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1328 82),(R Z2351 u48 48),Z3594⟩,⟨(R Z560 u79 79),Z1536,Z2680,Z3858⟩,⟨Z937,(R u39 Z1962 39),(R Z2881 u55 55),Z4059⟩,⟨(R u82 Z1114 82),Z2172,(R Z3198 u61 61),(R u82 Z1114 82)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z1390 u95 95) u123 123),(R u127 (R u112 Z2411 112) 127),Z3688⟩,⟨(R u15 Z630 15),Z1780,(R (R Z2724 u55 55) u61 61),Z3896⟩,⟨(R Z967 u81 81),(R u112 Z2057 112),(R (R Z2935 u59 59) u61 61),Z4120⟩,⟨Z1161,Z2223,(R u63 Z3265 63),Z1161⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1180 u95 95),Z2233,Z3323⟩,⟨(R u80 Z399 80),Z1397,(R u112 (R u80 Z2465 80) 112),Z3719⟩,⟨Z650,(R (R Z1795 u97 97) u103 103),Z2736,Z3908⟩,⟨(R u18 Z985 18),Z2068,Z2958,Z4130⟩⟩,⟨⟨(R u65 Z126 65),Z1245,(R u112 Z2267 112),Z3460⟩,⟨(R u65 Z450 65),(R Z1443 u96 96),Z2594,Z3787⟩,⟨Z707,(R u39 Z1855 39),(R Z2779 u50 50),Z3937⟩,⟨Z1039,Z2102,Z2998,Z1039⟩⟩,⟨⟨(R u1 Z211 1),(R Z1286 u81 81),Z2315,Z3542⟩,⟨(R u15 Z529 15),(R (R Z1495 u95 95) u125 125),(R Z2645 u123 123),Z3829⟩,⟨(R u82 Z906 82),(R u34 Z1917 34),(R u127 Z2841 127),Z4039⟩,⟨Z1076,(R u34 Z2137 34),Z3111,Z1076⟩⟩,⟨⟨(R u15 Z308 15),Z1349,(R u112 Z2359 112),Z3632⟩,⟨(R Z587 u16 16),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2691,Z3868⟩,⟨Z950,(R (R (R u39 Z1983 39) u47 47) u55 55),Z2897,(R (R Z4068 u32 32) u96 96)⟩,⟨Z1126,(R (R Z2196 u47 47) u59 59),Z3221,Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1211,Z2252,Z3333⟩,⟨(R u1 Z417 1),Z1410,(R u112 (R u80 Z2474 80) 112),Z3735⟩,⟨Z654,(R u34 Z1810 34),(R Z2747 u125 125),Z3915⟩,⟨(R u82 Z1000 82),Z2077,(R (R Z2964 u123 123) u125 125),Z4154⟩⟩,⟨⟨(R u65 Z130 65),(R Z1260 u17 17),Z2276,Z3465⟩,⟨(R Z484 u2 2),Z1452,(R (R Z2619 u55 55) u59 59),Z3799⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R Z1877 u33 33),Z2787,Z3945⟩,⟨Z1051,(R Z2111 u97 97),Z3010,Z1051⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1296 18),(R Z2325 u125 125),Z3572⟩,⟨Z542,(R (R Z1499 u95 95) u125 125),Z2654,Z3837⟩,⟨Z917,(R u98 Z1937 98),(R Z2855 u103 103),Z4046⟩,⟨(R u18 Z1089 18),(R u98 Z2152 98),(R (R Z3118 u123 123) u128 128),(R u18 Z1089 18)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1366 u31 31) u59 59),(R u112 Z2367 112),Z3641⟩,⟨(R u80 Z598 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2696 u114 114),Z3880⟩,⟨Z960,(R u39 Z2021 39),(R Z2907 u128 128),(R (R Z4075 u32 32) u96 96)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2205,(R (R Z3225 u125 125) u128 128),(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1218,(R u112 Z2256 112),Z3341⟩,⟨(R u1 Z424 1),Z1424,Z2488,Z3741⟩,⟨(R Z666 u79 79),(R u98 Z1828 98),(R Z2751 u125 125),Z3923⟩,⟨(R u82 Z1010 82),(R Z2088 u33 33),Z2971,Z4158⟩⟩,⟨⟨Z173,Z1268,(R (R Z2299 u47 47) u61 61),Z3491⟩,⟨Z512,(R (R Z1469 u31 31) u61 61),Z2626,Z3806⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R Z1900 u97 97) u103 103),Z2794,Z3955⟩,⟨Z1058,(R Z2116 u97 97),(R Z3017 u114 114),Z1058⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1319 82),Z2335,Z3579⟩,⟨Z554,Z1533,(R Z2673 u50 50),Z3847⟩,⟨Z934,(R u98 Z1948 98),Z2876,(R (R Z4050 u32 32) u96 96)⟩,⟨(R u82 Z1108 82),(R u98 Z2163 98),Z3177,(R u82 Z1108 82)⟩⟩,⟨⟨Z332,Z1375,(R u112 Z2371 112),Z3683⟩,⟨(R u15 Z622 15),(R u39 Z1763 39),Z2710,Z3884⟩,⟨(R Z964 u81 81),(R u112 Z2054 112),Z2912,Z4114⟩,⟨Z1156,(R Z2219 u123 123),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1235,(R u112 Z2261 112),Z3417⟩,⟨(R u65 Z443 65),Z1436,Z2525,Z3763⟩,⟨(R Z694 u16 16),(R u98 Z1841 98),Z2756,Z3930⟩,⟨Z1023,Z2094,Z2992,Z4163⟩⟩,⟨⟨Z194,Z1277,Z2307,Z3524⟩,⟨(R u15 Z519 15),Z1478,(R Z2641 u123 123),Z3813⟩,⟨(R u112 (R u80 Z818 80) 112),(R u34 Z1906 34),(R Z2804 u114 114),Z3959⟩,⟨Z1069,(R u34 Z2125 34),(R Z3093 u59 59),Z1069⟩⟩,⟨⟨(R Z272 u2 2),(R u82 Z1329 82),(R Z2355 u48 48),Z3595⟩,⟨(R Z561 u79 79),Z1545,Z2681,Z3860⟩,⟨(R Z940 u17 17),(R u39 Z1965 39),(R Z2883 u55 55),Z4060⟩,⟨(R u82 Z1115 82),Z2185,(R Z3199 u61 61),(R u82 Z1115 82)⟩⟩,⟨⟨Z363,(R Z1391 u123 123),(R u127 (R u112 Z2414 112) 127),Z3697⟩,⟨(R u15 Z631 15),Z1781,(R (R Z2726 u55 55) u61 61),Z3901⟩,⟨Z970,(R Z2060 u103 103),(R (R Z2938 u59 59) u61 61),Z4123⟩,⟨Z1168,Z2226,(R u63 Z3266 63),Z1168⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1181 u95 95),Z2239,Z3325⟩,⟨Z402,Z1398,(R u112 Z2466 112),Z3721⟩,⟨Z651,Z1799,Z2739,Z3912⟩,⟨(R u82 Z997 82),Z2070,(R (R Z2959 u123 123) u125 125),Z4131⟩⟩,⟨⟨(R u65 Z127 65),Z1248,(R u112 Z2268 112),Z3462⟩,⟨(R u65 Z452 65),(R Z1445 u96 96),Z2604,Z3789⟩,⟨(R u80 Z713 80),(R u39 Z1866 39),Z2781,Z3938⟩,⟨Z1043,Z2103,Z3001,Z1043⟩⟩,⟨⟨(R u1 Z212 1),Z1288,Z2320,Z3543⟩,⟨(R u15 Z530 15),(R (R Z1496 u95 95) u125 125),(R Z2646 u123 123),Z3830⟩,⟨(R u82 Z907 82),(R u34 Z1922 34),(R u127 Z2843 127),Z4040⟩,⟨(R u18 Z1077 18),(R u98 Z2145 98),Z3112,(R u18 Z1077 18)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1355,Z2361,Z3635⟩,⟨(R Z588 u16 16),(R u98 Z1735 98),Z2692,Z3873⟩,⟨Z951,(R (R (R u39 Z1984 39) u47 47) u55 55),Z2898,(R (R Z4069 u32 32) u96 96)⟩,⟨Z1129,Z2197,Z3222,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1212,Z2253,Z3335⟩,⟨(R u1 Z420 1),Z1414,(R u112 (R u80 Z2476 80) 112),Z3737⟩,⟨Z663,(R u34 Z1813 34),(R Z2748 u125 125),Z3916⟩,⟨(R u82 Z1007 82),Z2080,Z2965,Z4155⟩⟩,⟨⟨Z139,Z1262,Z2294,Z3467⟩,⟨(R Z506 u66 66),Z1453,(R (R Z2620 u55 55) u59 59),Z3800⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z1886,Z2788,(R (R Z3946 u32 32) u96 96)⟩,⟨Z1052,(R Z2112 u97 97),(R Z3013 u114 114),Z1052⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1299 18),(R Z2326 u125 125),Z3574⟩,⟨Z546,Z1500,Z2655,Z3839⟩,⟨Z922,(R u98 Z1938 98),Z2859,Z4047⟩,⟨(R u18 Z1094 18),(R u98 Z2154 98),(R (R Z3119 u123 123) u128 128),(R u18 Z1094 18)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R Z1367 u31 31) u59 59),(R u112 Z2368 112),Z3670⟩,⟨Z615,Z1746,(R Z2697 u114 114),Z3881⟩,⟨Z961,(R u112 Z2051 112),(R Z2909 u128 128),(R (R Z4076 u32 32) u96 96)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2211,(R (R Z3226 u125 125) u128 128),(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1224,Z2257,Z3349⟩,⟨(R u1 Z426 1),Z1428,Z2499,Z3742⟩,⟨(R Z670 u79 79),(R u98 Z1836 98),(R Z2752 u125 125),Z3924⟩,⟨(R u82 Z1011 82),(R Z2089 u33 33),Z2972,Z4159⟩⟩,⟨⟨Z174,Z1271,(R (R Z2300 u47 47) u61 61),Z3495⟩,⟨(R u15 Z513 15),(R (R Z1470 u31 31) u61 61),Z2630,Z3808⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R Z1901 u97 97) u103 103),Z2795,Z3956⟩,⟨Z1063,Z2117,Z3071,Z1063⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1323 82),Z2337,Z3582⟩,⟨Z558,Z1534,Z2678,Z3849⟩,⟨Z935,(R u98 Z1950 98),Z2879,Z4054⟩,⟨(R u82 Z1109 82),Z2166,Z3191,(R u82 Z1109 82)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1381,Z2375,Z3684⟩,⟨Z625,(R u39 Z1764 39),(R (R Z2721 u55 55) u61 61),Z3885⟩,⟨(R Z965 u81 81),(R u112 Z2055 112),(R (R Z2933 u59 59) u61 61),Z4118⟩,⟨Z1158,(R Z2221 u123 123),(R u127 Z3260 127),Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1236,(R u112 Z2262 112),Z3437⟩,⟨(R u65 Z446 65),Z1440,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3773⟩,⟨(R u80 Z698 80),Z1850,Z2761,Z3934⟩,⟨Z1027,Z2096,Z2994,Z4164⟩⟩,⟨⟨(R u1 Z205 1),Z1280,Z2309,Z3538⟩,⟨Z522,Z1479,(R Z2642 u123 123),Z3817⟩,⟨(R u112 (R u80 Z821 80) 112),(R u34 Z1910 34),(R Z2805 u114 114),Z3960⟩,⟨(R Z1070 u81 81),(R u34 Z2128 34),(R Z3094 u59 59),(R Z1070 u81 81)⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1331 82),(R u112 Z2356 112),Z3596⟩,⟨(R Z563 u79 79),Z1546,Z2682,Z3861⟩,⟨(R Z941 u17 17),(R u39 Z1971 39),(R Z2884 u55 55),Z4061⟩,⟨(R u82 Z1119 82),(R (R Z2191 u47 47) u59 59),(R Z3200 u61 61),(R u82 Z1119 82)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z1392 u95 95) u123 123),(R u127 Z2420 127),Z3706⟩,⟨(R u15 Z632 15),Z1792,Z2729,Z3902⟩,⟨(R u18 Z971 18),Z2064,Z2946,Z4127⟩,⟨(R Z1176 u95 95),Z2227,(R u63 Z3269 63),(R Z1176 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
