import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2539380 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 62125695672337) (lf 122610110881943) (lf 3440927)) (node (lf 79174434898054) (lf 1396146674501730326) (lf 1612345848116297798) (lf 3490135)) (node (lf 102814874558611) (lf 175930450911280) (lf 139104396091597) (lf 128652524994576)) (node (lf 11879653513) (lf 14832771277) (lf 139104933028053) (lf 131957099724906))) (node (node (lf 13355901063) (lf 106114751766673) (lf 8120901705) (lf 3457327)) (node (lf 3422773267) (lf 4362543145) (lf 1908841) (lf 3506535)) (node (lf 8117288054694580748428) (lf 6912925767) (lf 70926084186161) (lf 1425454)) (node (lf 102816082665643) (lf 7583965201) (lf 136905641238745) (lf 102816082665643))) (node (node (lf 13624254603) (lf 63225610002451) (lf 990912328639266970) (lf 3440955)) (node (lf 188435) (lf 32439015923739) (lf 1080992019110232232) (lf 3457393)) (node (lf 12081004712) (lf 13490512009) (lf 1085498367650955440) (lf 1523770)) (node (lf 1417387) (lf 120410953392339) (lf 16980484317) (lf 1417387))) (node (node (lf 918828892453707914) (lf 1089973376486105234) (lf 995415378645057692) (lf 3342661)) (node (lf 3825377289) (lf 16980074669) (lf 1071986469458493610) (lf 3391869)) (node (lf 127005338427527) (lf 129206375243915) (lf 134156727763122) (lf 1785946)) (node (lf 131403384971431) (lf 14564368595) (lf 3293443) (lf 131403384971431)))) (node (node (node (lf 9799024774) (lf 62126769446929) (lf 118211661586583) (lf 3178789)) (node (lf 1187857) (lf 100617327796375) (lf 128108608643271) (lf 3440987)) (node (lf 120409073868947) (lf 12953460897) (lf 1135039063399415980) (lf 95667980976156)) (node (lf 15637749897) (lf 14832738445) (lf 1135041812513849524) (lf 136355548954736))) (node (node (lf 4899086345) (lf 132504104607913) (lf 136354006204616) (lf 3244337)) (node (lf 10403111059) (lf 136901614297269) (lf 66528037642313) (lf 3342697)) (node (lf 19193348110) (lf 127007083520135) (lf 13577380161132188794928) (lf 138550143057966)) (node (lf 129204227498123) (lf 114912656949392) (lf 136905574121656) (lf 129204227498123))) (node (node (lf 11476885643) (lf 11289920815357093109778) (lf 68725718605901) (lf 3350935)) (node (lf 5838921751) (lf 1414162721943142426) (lf 58830516477995) (lf 3424627)) (node (lf 56628540203047) (lf 15638143177) (lf 64329148424243) (lf 136351925076026)) (node (lf 1417357) (lf 120410953375891) (lf 1949918) (lf 1417357))) (node (node (lf 3154255887) (lf 7852204085) (lf 14967070935) (lf 3408207)) (node (lf 1269787) (lf 12953428125) (lf 68727060930667) (lf 3383707)) (node (lf 1035923583082487942) (lf 128656552321162) (lf 2007157) (lf 136354072559706)) (node (lf 1071953480082833550) (lf 16443449557) (lf 3482023) (lf 1071953480082833550)))) (node (node (node (lf 4764852231) (lf 97318524526737) (lf 972895731106496662) (lf 3326245)) (node (lf 6493974569610265067656) (lf 100617260679318) (lf 131407143526567) (lf 3244381)) (node (lf 981886983818403986) (lf 178126521466952) (lf 16175194347) (lf 119857237147676)) (node (lf 58827026571307) (lf 183623811153990) (lf 70926621122649) (lf 58827026571307))) (node (node (lf 109960827576454) (lf 8855301943827497320616) (lf 1558296054712647706) (lf 3359031)) (node (lf 14161240211) (lf 136902151184565) (lf 132506789404873) (lf 3457387)) (node (lf 10805805200) (lf 1646665) (lf 132507192074417) (lf 1490998)) (node (lf 129205167022219) (lf 63228026200147) (lf 2072701) (lf 129205167022219))) (node (node (lf 1155085) (lf 133603213615283) (lf 139103053766869) (lf 3473729)) (node (lf 5838659591) (lf 102816283967642) (lf 1630361895557480490) (lf 3342709)) (node (lf 100617059377319) (lf 1663051) (lf 1666395641519685682) (lf 128655746220096)) (node (lf 26941189316623) (lf 981902380739747986) (lf 8658034801) (lf 26941189316623))) (node (node (lf 122891) (lf 1515701) (lf 194621209362531) (lf 3539279)) (node (lf 32437539397643) (lf 16979959965) (lf 13429734148749316948012) (lf 3506559)) (node (lf 7046766631) (lf 6241755211) (lf 68727597867061) (lf 1966192)) (node (lf 62125695688749) (lf 47834326425623) (lf 3211529) (lf 62125695688749)))) (node (node (node (lf 10134610055) (lf 132503030849705) (lf 5973401685) (lf 3309867)) (node (lf 7674638256168252833928) (lf 8120639543) (lf 8781695141208057757862) (lf 3309923)) (node (lf 14832345243) (lf 14228750536) (lf 16040943791) (lf 131951865233436)) (node (lf 58827831861259) (lf 1712209) (lf 13872528070710125199448) (lf 58827831861259))) (node (node (lf 2885804043) (lf 32439150206995) (lf 122610245066955) (lf 3506487)) (node (lf 5704491029) (lf 1116994424628740264) (lf 136905372803273) (lf 3244397)) (node (lf 160532187676712) (lf 99135754527527676485877768) (lf 132506789224625) (lf 136351656640566)) (node (lf 1417261) (lf 63228026183699) (lf 1711438235534458972) (lf 1417261))) (node (node (lf 95118293082253) (lf 133603213598867) (lf 139103053766813) (lf 3178821)) (node (lf 100065692762246) (lf 16980123835) (lf 131407411962059) (lf 3449251)) (node (lf 127005875314855) (lf 6107521035) (lf 134706483585203) (lf 1753174)) (node (lf 1360112928808026126) (lf 5973385299) (lf 3187075) (lf 1360112928808026126))) (node (node (lf 3154239495) (lf 31339772796951) (lf 16242229475) (lf 3342675)) (node (lf 3959644171) (lf 1135012671294636188) (lf 132507057873069) (lf 105562780467216)) (node (lf 12416524455) (lf 7315628109) (lf 136905641320661) (lf 128658296356966)) (node (lf 62126769446959) (lf 1540278906820018198) (lf 3490073) (lf 62126769446959))))) (node (node (node (node (lf 1138823) (lf 35737416572945) (lf 119311441649815) (lf 3473695)) (node (lf 95667176464522) (lf 1396146124410372118) (lf 1612345848116297766) (lf 3539287)) (node (lf 102814874558603) (lf 1441222253865271344) (lf 139104396091565) (lf 131951059927056)) (node (lf 15637815465) (lf 15906513101) (lf 139104933028021) (lf 136355146301546))) (node (node (lf 13356032135) (lf 132504104607917) (lf 136903762043093) (lf 3506479)) (node (lf 5570256915) (lf 8120705081) (lf 66528037642343) (lf 3539303)) (node (lf 1812127759) (lf 6912794631) (lf 70926084153393) (lf 126455514972206)) (node (lf 96218878664843) (lf 62127843385361) (lf 136905641238713) (lf 96218878664843))) (node (node (lf 10403045515) (lf 63225878437907) (lf 999919527894007962) (lf 3473723)) (node (lf 188423) (lf 172627285393450) (lf 1117020816129196200) (lf 3482023)) (node (lf 1368103) (lf 14564335817) (lf 1085497268139327664) (lf 126456320278586)) (node (lf 15906218155) (lf 133605092925651) (lf 139104597410012) (lf 15906218155))) (node (node (lf 1171471) (lf 1482805) (lf 1135028616763703452) (lf 3375433)) (node (lf 1261056275651919880) (lf 16980074653) (lf 1062978719843958954) (lf 3416479)) (node (lf 127005875298439) (lf 129207314768011) (lf 1099011914909499570) (lf 126458467762266)) (node (lf 792729753094504590) (lf 14832804051) (lf 3326211) (lf 792729753094504590)))) (node (node (node (lf 1105927) (lf 91882494582086001678942224) (lf 122609976533143) (lf 3195173)) (node (lf 44533509398543) (lf 101167352135846) (lf 128108608643239) (lf 3473755)) (node (lf 120409073868939) (lf 106115288670369) (lf 1080994218401956012) (lf 100066027552796)) (node (lf 8560118009301034123400) (lf 8707854109071898132620) (lf 1135043461982617780) (lf 138554572243056))) (node (node (lf 9740205152083120300038) (lf 132503030800529) (lf 1794139) (lf 3162419)) (node (lf 12013723795) (lf 106115288719529) (lf 66528037642281) (lf 3359083)) (node (lf 19193315342) (lf 127008023044231) (lf 13577380161131920359472) (lf 102266795671606)) (node (lf 102816082649227) (lf 1728595) (lf 136905573990584) (lf 102816082649227))) (node (node (lf 13624369291) (lf 102816619602099) (lf 68725718605853) (lf 3375425)) (node (lf 3691175955) (lf 12550824107) (lf 1630362445917470794) (lf 3473779)) (node (lf 56628003266567) (lf 14564270217) (lf 63228563054643) (lf 138550948364346)) (node (lf 1941677) (lf 133605092909203) (lf 8658067577) (lf 1941677))) (node (node (lf 139279) (lf 12416622771) (lf 14967062742) (lf 3440975)) (node (lf 3959660571) (lf 16980123821) (lf 68726792478765) (lf 3408255)) (node (lf 1035927981128999046) (lf 128657491845258) (lf 68727597867123) (lf 138553095848026)) (node (lf 1071952929991475342) (lf 16443482325) (lf 3514795) (lf 1071952929991475342)))) (node (node (node (lf 2617434119) (lf 132503030849709) (lf 999917878962077846) (lf 3162407)) (node (lf 7674638247921714299016) (lf 1515577) (lf 127008828350631) (lf 3318163)) (node (lf 981886983818403978) (lf 1679561) (lf 16175194343) (lf 1277980)) (node (lf 58827831877675) (lf 183623811153934) (lf 70926621122617) (lf 58827831877675))) (node (node (lf 109962438189190) (lf 1466419) (lf 1558296054712582170) (lf 3408183)) (node (lf 14161436819) (lf 136902151184553) (lf 132506789404841) (lf 3506539)) (node (lf 12886220956) (lf 5973286983) (lf 132507191877809) (lf 126456051843126)) (node (lf 837765199746654346) (lf 63228026216531) (lf 14020102025498824900700) (lf 837765199746654346))) (node (node (lf 86321394720907) (lf 102816619585683) (lf 121510733455517) (lf 3506497)) (node (lf 5838921751) (lf 12953542837) (lf 131407546245323) (lf 3252619)) (node (lf 96218610196615) (lf 6107537483) (lf 1666395090623021106) (lf 131954281152576)) (node (lf 1360113478899417126) (lf 1089988771796639890) (lf 8658034753) (lf 1360113478899417126))) (node (node (lf 3154239499) (lf 16443187381) (lf 194621209395299) (lf 3162451)) (node (lf 50031738724379) (lf 864793395117523100) (lf 13429788193594314162220) (lf 3539327)) (node (lf 3825606697) (lf 7315497035) (lf 13724918087124272185396) (lf 1982578)) (node (lf 35737416622121) (lf 1540279456911474758) (lf 3457297) (lf 35737416622121)))) (node (node (node (lf 11208351879) (lf 106114751783057) (lf 5973401673) (lf 3359023)) (node (lf 1812127763) (lf 4362543157) (lf 1044962122311188646) (lf 3408231)) (node (lf 10805813389) (lf 1630279) (lf 16040911023) (lf 136349911810076)) (node (lf 10994520702001000833034) (lf 7583965261) (lf 13872528070710125199416) (lf 10994520702001000833034))) (node (node (lf 2885902347) (lf 63225878454323) (lf 999920078253867210) (lf 3522871)) (node (lf 10182981059645553156114) (lf 1116998273120780456) (lf 136905372803241) (lf 3342701)) (node (lf 1417385) (lf 14027399367) (lf 1085498367919587536) (lf 138550679928886)) (node (lf 3288703019) (lf 12470404365078758055954) (lf 139104664527069) (lf 3288703019))) (node (node (lf 112711552868493) (lf 837769598330101906) (lf 139103053717661) (lf 3195205)) (node (lf 117657878806662) (lf 12550840477) (lf 131407411962027) (lf 3187075)) (node (lf 127004935774343) (lf 12175328519691929477130) (lf 133605898215603) (lf 128657222615126)) (node (lf 97318524510351) (lf 6241820755) (lf 3195139) (lf 97318524510351))) (node (node (lf 385039) (lf 11437233557518980268054) (lf 16242262243) (lf 3408215)) (node (lf 6107127819) (lf 1581121) (lf 139104127639757) (lf 119856431841296)) (node (lf 11342766217) (lf 14027432139) (lf 136905641320629) (lf 131956831289446)) (node (lf 62125695688721) (lf 122610110882003) (lf 3375389) (lf 62125695688721))))) (node (node (node (node (lf 1204359) (lf 62126769446953) (lf 122609976631495) (lf 3490079)) (node (lf 95667176464518) (lf 101717107957927) (lf 1612345848116068390) (lf 3359067)) (node (lf 120407060603019) (lf 12953526449) (lf 132507057627309) (lf 133050571571216)) (node (lf 12416524425) (lf 14027432077) (lf 136905641074869) (lf 138554169589866))) (node (node (lf 7305658333200028598407) (lf 132503030833297) (lf 136903762043081) (lf 3522863)) (node (lf 5570453523) (lf 8120639529) (lf 62129454243913) (lf 3211625)) (node (lf 157231907782670) (lf 56630687883271) (lf 13577380161132188991568) (lf 131953073193006)) (node (lf 129204361732267) (lf 132505178579089) (lf 136905641107641) (lf 129204361732267))) (node (node (lf 11476787339) (lf 11289668611578937106450) (lf 1810525) (lf 3506491)) (node (lf 450583) (lf 172627285393434) (lf 1117024664621220008) (lf 3539313)) (node (lf 56628003282983) (lf 15638077641) (lf 1990771) (lf 128655343566906)) (node (lf 1450157) (lf 133605361361107) (lf 3129472) (lf 1450157))) (node (node (lf 1140973579) (lf 3825639475) (lf 1135028616763637916) (lf 3244363)) (node (lf 1261056277933637652) (lf 12953493661) (lf 1071985919098699946) (lf 3539325)) (node (lf 819750800968704134) (lf 128657491853515) (lf 1099011914909499570) (lf 128657491050586)) (node (lf 1071953480082866342) (lf 16443416787) (lf 3350935) (lf 1071953480082866342)))) (node (node (node (lf 1543626759) (lf 91882494649641645356941328) (lf 999917878962176198) (lf 3227941)) (node (lf 10035389090457605750796) (lf 101167352135830) (lf 128108608413863) (lf 3490139)) (node (lf 837755303000948874) (lf 106115221553312) (lf 1135037413930401964) (lf 102265050841116)) (node (lf 1400875) (lf 5436399631) (lf 2039929) (lf 138555109113976))) (node (node (lf 110512261177481) (lf 132504104607889) (lf 50033349713947) (lf 3309875)) (node (lf 14161207443) (lf 136902151184567) (lf 13282196226605859799080) (lf 3391851)) (node (lf 157231907782670) (lf 117661167575174) (lf 132507192107241) (lf 117659958689846)) (node (lf 129205167055019) (lf 50033618231379) (lf 136904768684216) (lf 129205167055019))) (node (node (lf 13624500363) (lf 100617462112403) (lf 68725718556701) (lf 3408193)) (node (lf 5838659603) (lf 12550824091) (lf 1630362445917470762) (lf 3506547)) (node (lf 56628540137479) (lf 15638012041) (lf 1666395641519816786) (lf 119859653066816)) (node (lf 1433647) (lf 133605361344659) (lf 8658067569) (lf 1433647))) (node (node (lf 3154255887) (lf 1482931) (lf 1859683) (lf 3457359)) (node (lf 6107144219) (lf 16980123805) (lf 68727060930637) (lf 3441023)) (node (lf 1035927981531652230) (lf 1679437) (lf 68727329415221) (lf 1884262)) (node (lf 1450033) (lf 1761367) (lf 3547567) (lf 1450033)))) (node (node (node (lf 4764917767) (lf 106114751783081) (lf 999917328870719638) (lf 3162411)) (node (lf 7674638256168252850316) (lf 4362543159) (lf 1071984270166999238) (lf 3514795)) (node (lf 981886983751221386) (lf 1745097) (lf 16175194287) (lf 126454307012636)) (node (lf 58827831894059) (lf 183623811121166) (lf 70926621024345) (lf 58827831894059))) (node (node (lf 1138699) (lf 32439284441139) (lf 1558295504352788506) (lf 3424567)) (node (lf 1946329107) (lf 864792845495992488) (lf 136904835915977) (lf 3539307)) (node (lf 12886220944) (lf 7047028807) (lf 132507057856721) (lf 128655075131446)) (node (lf 1053937981860438154) (lf 50033618214931) (lf 1711438235534524524) (lf 1053937981860438154))) (node (node (lf 95117487743115) (lf 133603213631667) (lf 139103053766861) (lf 3522881)) (node (lf 118209782145171) (lf 12953542829) (lf 130307900334283) (lf 3375481)) (node (lf 127005338443943) (lf 7181279307) (lf 134706483716307) (lf 136352327729216)) (node (lf 1360113478899417102) (lf 1089990970819895442) (lf 8657969217) (lf 1360113478899417102))) (node (node (lf 3154239495) (lf 2007221) (lf 133606435250403) (lf 3277139)) (node (lf 3959644179) (lf 1135012671697354924) (lf 139104396091627) (lf 95667175669776)) (node (lf 7046832169) (lf 6241787981) (lf 13724936103172250435636) (lf 2031736)) (node (lf 62125695688745) (lf 1540279456911474710) (lf 3277077) (lf 62125695688745)))) (node (node (node (lf 13355835527) (lf 132504104607919) (lf 8120901719) (lf 3408175)) (node (lf 3422740499) (lf 66524816023605) (lf 1071984270166769830) (lf 3424615)) (node (lf 14832378013) (lf 5839069255) (lf 1080995317913796782) (lf 105564793733166)) (node (lf 10994736874783114616842) (lf 7583965257) (lf 13872528070710125068344) (lf 10994736874783114616842))) (node (node (lf 5033385995) (lf 32439284424723) (lf 999920078253867162) (lf 3359035)) (node (lf 116560313360530) (lf 1116998273120764072) (lf 132506789159081) (lf 3285391)) (node (lf 1482921) (lf 14564270279) (lf 1085498367919587504) (lf 105565599039546)) (node (lf 7315234859) (lf 12470512451469814947858) (lf 16980549869) (lf 7315234859))) (node (node (lf 112711552966797) (lf 1089973376620331187) (lf 139103053652125) (lf 3227973)) (node (lf 117659959222418) (lf 16980074677) (lf 1071986469458690250) (lf 3219847)) (node (lf 100617059360903) (lf 129207314784459) (lf 134156727894226) (lf 131955757547606)) (node (lf 131403519221927) (lf 7852433491) (lf 3227907) (lf 131403519221927))) (node (node (lf 96216999387275) (lf 1396146674501828646) (lf 1892455) (lf 3424599)) (node (lf 6107389979) (lf 175926222979120) (lf 139104127639725) (lf 1179664)) (node (lf 15637749927) (lf 14832738507) (lf 139104664576213) (lf 136354877866086)) (node (lf 35737416605713) (lf 119311441748119) (lf 3359007) (lf 35737416605713))))) (node (node (node (node (lf 1204363) (lf 62125695639569) (lf 122609976631447) (lf 3522847)) (node (lf 95667109314694) (lf 101717107957911) (lf 1612345298024710182) (lf 3391835)) (node (lf 120409073885339) (lf 12953526433) (lf 139104127393965) (lf 136349106503696)) (node (lf 15637881001) (lf 15906611405) (lf 1117027414004367540) (lf 133057014022256))) (node (node (lf 1140924423) (lf 106114751733905) (lf 119311374647496) (lf 3211569)) (node (lf 12013707411) (lf 106115288719541) (lf 66527500755017) (lf 3309929)) (node (lf 19193348118) (lf 127008023060679) (lf 13577380161132188991536) (lf 136351119769646)) (node (lf 129205167038635) (lf 132505178546321) (lf 136905574121688) (lf 129205167038635))) (node (node (lf 13624270987) (lf 11289920813158069854226) (lf 68725718605909) (lf 3522875)) (node (lf 712727) (lf 172627285327898) (lf 1925227) (lf 3391859)) (node (lf 56628540153895) (lf 14027399305) (lf 64329148555315) (lf 131953878499386)) (node (lf 15906250925) (lf 133605361377491) (lf 1958111) (lf 15906250925))) (node (node (lf 1140973575) (lf 7852171315) (lf 1135028616360984732) (lf 3359055)) (node (lf 1261056277933637640) (lf 16980123829) (lf 1941613) (lf 3359103)) (node (lf 1035927981531660455) (lf 119860459298954) (lf 133605831098546) (lf 131956025983066)) (node (lf 1071953480082866318) (lf 14832836821) (lf 3449251) (lf 1071953480082866318)))) (node (node (node (lf 2617368583) (lf 106114751783085) (lf 999917878962176150) (lf 3309861)) (node (lf 114909770817679) (lf 101167352037526) (lf 131407143526599) (lf 3539291)) (node (lf 981870491076804746) (lf 696397) (lf 1135039063399170220) (lf 105563585773596)) (node (lf 32438747504683) (lf 5033746447) (lf 70926621122665) (lf 32438747504683))) (node (node (lf 92368641532038) (lf 7084346957107568115856) (lf 1558296054712647754) (lf 3326259)) (node (lf 12013756563) (lf 136901614297257) (lf 136905372803303) (lf 3441003)) (node (lf 106113677893777) (lf 126457260597382) (lf 132507192107217) (lf 119858981978166)) (node (lf 129204361715851) (lf 63227757764691) (lf 1121530463204868280) (lf 129204361715851))) (node (node (lf 7453250302387237781643) (lf 133602945179827) (lf 12839352759550854397980) (lf 3440961)) (node (lf 3691175943) (lf 12550758555) (lf 1630362445917274154) (lf 3539315)) (node (lf 10847144912192706764806) (lf 8560262142083443769480) (lf 1666395641519816754) (lf 1572928)) (node (lf 26941189349415) (lf 1089990970954121427) (lf 8658067521) (lf 26941189349415))) (node (node (lf 3154239499) (lf 16443154611) (lf 63229100089443) (lf 3490127)) (node (lf 32437539397651) (lf 16980025501) (lf 68727060930605) (lf 3473791)) (node (lf 1384489) (lf 5436448843) (lf 68727597867093) (lf 1917034)) (node (lf 35737416622125) (lf 48934106587159) (lf 3383707) (lf 35737416622125)))) (node (node (node (lf 9597689991) (lf 97318524493969) (lf 1777753) (lf 3244331)) (node (lf 7674638256168252850312) (lf 66524816023607) (lf 1071984270166999206) (lf 3162467)) (node (lf 1279072873654468628) (lf 1745101) (lf 16040943847) (lf 128653330300956)) (node (lf 58827026554891) (lf 183623408467982) (lf 70926621024313) (lf 58827026554891))) (node (node (lf 1812062219) (lf 63225610018867) (lf 121510733439179) (lf 3473719)) (node (lf 3557007381) (lf 1116998273120780468) (lf 136904835915945) (lf 3178861)) (node (lf 434221) (lf 7047159881) (lf 132507057660081) (lf 131953610063926)) (node (lf 1053944578930204810) (lf 63227757748243) (lf 1711438235534524508) (lf 1053944578930204810))) (node (node (lf 95118293049483) (lf 133602945163411) (lf 121510733389981) (lf 3547567)) (node (lf 118209782145159) (lf 12953542813) (lf 130307900334251) (lf 3424633)) (node (lf 100616656707719) (lf 7181393995) (lf 134706483716275) (lf 138551351017536)) (node (lf 1360113478899384334) (lf 1744981) (lf 3162371) (lf 1360113478899384334))) (node (node (lf 122887) (lf 1499191) (lf 15705358563) (lf 3293523)) (node (lf 6107127827) (lf 1135009372759752860) (lf 132507057873101) (lf 102264245534736)) (node (lf 11879653543) (lf 7315529805) (lf 139104933028083) (lf 2064508)) (node (lf 35737416622097) (lf 1540279456911376406) (lf 3424537) (lf 35737416622097)))) (node (node (node (lf 11208417415) (lf 132503030849681) (lf 8120901717) (lf 3440943)) (node (lf 5570224147) (lf 8120639541) (lf 1071983720075411622) (lf 3457383)) (node (lf 14832345229) (lf 6912811079) (lf 1974385) (lf 119858445107246)) (node (lf 10994736881380184383498) (lf 5436416017) (lf 13872528070709319761976) (lf 10994736881380184383498))) (node (node (lf 5033517067) (lf 63225878470707) (lf 999920078253801626) (lf 3391803)) (node (lf 1237015) (lf 1531963) (lf 136904835670185) (lf 3375473)) (node (lf 1482925) (lf 15638012103) (lf 1085498367919390896) (lf 119859250413626)) (node (lf 11879686315) (lf 12470512453668838203410) (lf 16980549853) (lf 11879686315))) (node (node (lf 918828891648401546) (lf 1089971177462849682) (lf 1135028616763703500) (lf 3293509)) (node (lf 5973155863) (lf 12550774941) (lf 1071986469458690218) (lf 3375485)) (node (lf 127005875364007) (lf 120410282221707) (lf 134156727894194) (lf 138552827412566)) (node (lf 96218744414351) (lf 7852499029) (lf 3260675) (lf 96218744414351))) (node (node (lf 96216999387271) (lf 1396146674501828630) (lf 57731273482279) (lf 3473751)) (node (lf 50031738707987) (lf 175930450911288) (lf 130307900154029) (lf 126453501706256)) (node (lf 12416589993) (lf 15906480331) (lf 139104664576181) (lf 138553901154406)) (node (lf 62126769446957) (lf 122610110881991) (lf 3408159) (lf 62126769446957))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c823c7c3c70819 0x1c723c8c6fd03f6 0x1be238ec1fb0412 0x1bd638e86f503f2) (w 0x17f238ec3430631 0x1e4e32585fd8dd2 0x1b6430f4795824e 0x1db425187748f2f)) (q (w 0x1e6e374864a8f33 0x49a3cec7930601 0x17b432a479f81fa 0xc0c2f586528cab) (w 0x1b6436b47a18c0a 0x1e8e07e87408daf 0x186a3d2c4750929 0x128c2cc47a78dd2))) (q (q (w 0x1d8c07e87428f53 0x17bc37385c48f57 0x1ebe37486e68f5b 0x1a7a31ec6e90c79) (w 0x1ece24387b18bd2 0xa443dac1790519 0x1ebe3d786d48f6f 0x1ea63d487b98b8a)) (q (w 0x186a3ddc6d50b35 0xa4c146461b8f36 0x1efe0be84c48f7b 0x181a3e0c37b0e39) (w 0x1f0e09486078bda 0x1f162e286f301fa 0x74a3e3c1ad03d5 0x1e9c35f47c98292)))) (q (q (q (w 0x1f360fc83028f97 0x17ac3e7c6f10b89 0x1b0c30147d18c0a 0x2fc14647d38c42) (w 0x1f5e07e81288fab 0x223ecc19503a9 0x1b6c31547db84b2 0x4e412386090c57)) (q (w 0x1f7e14b827c8fbb 0xcba3f0c2730b15 0x11c27047e38676 0x69410984f903ce) (w 0x1f9e3e981288fcb 0x96a3f4c0c50255 0x18f432547eb84d6 0x1fbe27a853a8fdb))) (q (q (w 0xc4434886d30cb9 0x15dc2b0444f889e 0xc043c9812a8cbb 0x1fc625c85a68d23) (w 0xc323f9c6c30cd9 0x1a5433747f58452 0x18d23fbc6230cdf 0x1b8c32645e78bce)) (q (w 0x1ba434247f98dc2 0x1ff62f586448ff7 0x17fc3ffc6e30c7d 0x1ff63fe868c9003) (w 0x200e3a082e30eed 0x1b7a402c5cf0eed 0x179433048078ff6 0x1712404c6110622))))) (q (q (q (q (w 0x57c0f246ed8dda 0x20362f486209017 0x442407c65103ae 0x18c2088c113000e) (w 0x8cc16241138dd2 0xa042f586388c63 0x1b6433e48118c0a 0x204e1fb86010cfb)) (q (w 0x1b1240ac5e70c01 0x1bba40bc52b0bda 0x20662e286210d86 0x17b4312481b83ae) (w 0x207e33e866a903b 0xa42410c1a303cd 0x115418c482382be 0x209e37186e0904b))) (q (q (w 0x1dd22f5c5eb0c09 0x20a6398874f052e 0x502415c2150281 0x1794308482d841e) (w 0x15dc2d545e58272 0x20b610a882c8c23 0x1c84417c1ab0011 0x20ce0d681e49063)) (q (w 0x18ca41ac1ad09c1 0xa0c16288378ffe 0x20ee2bb855e9073 0xc0241ec47509bd) (w 0x1ba4333480f901e 0x20fe37186868ccf 0x21062e785cb0ea9 0x1d52421c5770b4d)))) (q (q (q (w 0x180a3aac5d10baa 0x211e1ca88458fe6 0x1dd2424c5cb0ee9 0x174c3ba484b8ba2) (w 0x12cc24e484d8e9e 0xbac0a0484f82aa 0x214e3d8867e90a3 0x4aa31ac7970c69)) (q (w 0x180c0954797908e 0xa2a310c6210bd2 0x204c095485584da 0x2166088804e90af) (w 0x20b2335c6d90cd5 0x127242ac15f10aa 0x1b9a42dc15f0a36 0x1b9e2e283010f36))) (q (q (w 0x1dba3cdc7a10255 0x3b43b047a188de 0x18840eb485d8e26 0x217e3f185408c43) (w 0x14fc29e83450985 0x54410a81e890c3 0x219634a86f090c7 0x1f4409546058c0a)) (q (w 0x212e425877090cf 0x21a61a183490a81 0x1d82435c5e90d81 0x21b638987770896) (w 0x21be0e081cb09c1 0xb1a355c6e90d55 0x4f415b46e9832a 0x1b6436442b78576)))))) (q (q (q (q (q (w 0x14f41c1850c8577 0xdf41b448718a82 0x59a439c43d0886 0x5243b1487582f2) (w 0xf0418c47638e5e 0x21e636a859e90ef 0xb1243dc64b05fd 0x21fe17f887d8fda)) (q (w 0x220616881c10369 0x1824441c6db0bad 0x65c442c1390002 0x1b8c36348878322) (w 0x222e0ca81d89113 0x223636386e30d35 0x186e0ea861b0601 0x175e2ec85d70001))) (q (q (w 0x6da2ecc56b0aa1 0x1b8c30e488f837e 0xbfa449c63f1123 0x1fb41634895852a) (w 0x4ec09e82f68fdb 0x22660a481d8912f 0x16da2f6c5ed0c8d 0x52424346478ad6)) (q (w 0x227631e86de9137 0x227e024804b09c9 0x2286022804709c9 0x137a43cc4a310f1) (w 0x17a432848a389ea 0x20dc13e45e98d82 0x20de27a85c28ca3 0x10ec412c4511049)))) (q (q (q (w 0x1b1e44886c6914b 0x10f2453c0690df9 0x1b0c35848a98212 0x22b613a85c29157) (w 0x22be0e081c503cd 0xb12458c17703cd 0x1b8c35648b3847e 0xf4a45bc633116b)) (q (w 0x1b6435748b987ca 0x153426586c98d92 0x22f61a5818a9177 0x75245fc5ed0585) (w 0x50c24c47cb8f96 0x1ab644886ac8933 0x19ca448c14904f9 0x62a339c6590db6))) (q (q (w 0x1c0a1a0c341067e 0x7340fc872503ee 0x230e27485b89183 0x1054207833d065d) (w 0x231e1e38442918b 0x1a72464c4e90a51 0xf9c18c48cb8db2 0x233e1be843c919b)) (q (w 0x14ec29f81830985 0xfa41a5831891a3 0x235619e831891a7 0x11e246bc13b0579) (w 0xc6246cc4e30a2e 0x9cc2c448db87c6 0x167246ec5a70b5a 0x12842d648df883a))))) (q (q (q (q (w 0x16ac0c384c091c3 0x60c2d648e38b4e 0x239e45584ce91cb 0x5a2312c8170c49) (w 0xa4440bc28d02f2 0x23ae138830c91d3 0x17be2f786df0b71 0xc4400088830cb1)) (q (w 0x2d401480271107 0x9e07280e70172 0xa628d851908ed 0x2d611a823d1109) (w 0x16fc072c2750b15 0x23b6236855e81cf 0xa2a477c25505a1 0x23c609e82a702d2))) (q (q (w 0xc32404c8090271 0xfa42e148f3838a 0x23de2bb85c291eb 0xc6247cc4bf0b4d) (w 0xcf4196402d805a 0x118c18b846491f7 0x119612a829088c7 0x23f622a835d087d)) (q (w 0xc0247fc3eb0ab9 0x10942d3487d90fa 0x61c2d54901897e 0x145c41e49038b4e) (w 0x35406b8008907b 0x233e4678442920b 0x241e05782cd0219 0x159a484c0c7024d)))) (q (q (q (w 0x1b8c2ff490b84aa 0x17143d7859c921b 0x1baa3d7c56b0b3b 0x1714217890f907e) (w 0xd4c1ac88829223 0xd1419d849c86a7 0x244e23a855c86b3 0x242448ac801058d)) (q (w 0x12c1b4490981d6 0x4aa48bc43d0876 0x50240ac27f102a 0x246e13889198396) (w 0x143248ec5cf05fd 0xb042a9491f870e 0x17bc342492189a2 0x8a429e45ef885e))) (q (q (w 0x248e27484ca8d0b 0x1a1a492c4af0a81 0x10cc3cf8687921a 0xeb4441490d81fa) (w 0x1bbc2e243ad876a 0x1a7c377c6c3076b 0x249e25085408d3f 0x24a61ab80ed0865)) (q (w 0x150429d81c7123d 0x1ac4361868a9257 0x24b607581268d63 0x26404a80170065) (w 0x25645881ea802f 0x18162e286050251 0x13ec26e48b180f6 0x24c612a855e925f))))))) (q (q (q (q (q (q (w 0x314499c7d1024d 0x204e4098126926b 0x125a49bc1b111dd 0x171249cc1590966) (w 0x24f6371893b8dd6 0x25062da893f8dc2 0x219a4a1c0fd1265 0x2194340494580c6)) (q (w 0xc84432c3f70b8a 0x25261978410928f 0x1b8637086e30dd5 0xc42371c93f0b65) (w 0x1a7c24046618cc2 0x1fe63fc85b88dd7 0x1a024a5c5350b4d 0x34c43246818d2a))) (q (q (w 0x171437085b8929b 0x253e1cc83908dc3 0x171416485ed0de5 0x18ee32b863a92a3) (w 0x195e2e2827f0de6 0x254e2068021081d 0x1494360c6ef0d81 0x254c197840c92ab)) (q (w 0x256615785ac92af 0xa344adc01f02d1 0x4f44ad495d8516 0x17224adc28b051a) (w 0x34c093495f8a22 0x1bc42e685c492c3 0x258e3dc859e8de3 0x1b6c32c49658532)))) (q (q (q (w 0x120232cc3110d2e 0x5fc14749678946 0x25ae155828a92d3 0x16b24b6c0ad0519) (w 0x25be25b849702f2 0x25c62bd824f0abd 0xcb24b9c5170b91 0x25d624a84970046)) (q (w 0x1efe24a87bf093d 0xb1c31fc93d0c7d 0x25de25785a6927b 0x13824bcc2ad051d) (w 0xa324bdc18d06a2 0x3f4164497d8b4a 0x25fe0be84c08593 0x26062bd824f0ac1))) (q (q (w 0xc424c1c0fd0865 0x11b42ae465f8cbe 0x159c137858a930b 0xc8437549878aba) (w 0x121c0b884ac8dd7 0x180c09441718902 0xe544c4c66d0d86 0x19cc188498b80d6)) (q (w 0x263621189568ce7 0x2342346c6950d19 0x1341b3498f8a22 0xb124c8c4df09ba) (w 0x19ac34e463f8c7e 0x19b6377866c8cd7 0x1a7618d80bf0821 0x1bbe2e2890f0861))))) (q (q (q (q (w 0xc841c8490f81e6 0x2656257853a9327 0x4a24cbc06b10cd 0x7c145499980d6) (w 0xab42d5499b851a 0x231e23488c6933b 0x1dc2073c3eb01cd 0x14543f2499f8baa)) (q (w 0xc1618288548fcb 0x22f0c5e10001 0x176c00045e38bc6 0x17762ee80008bb7) (w 0x4e2000c5df0001 0x182c09c45df8c12 0x182e30681388c13 0xc4209cc60f0271))) (q (q (w 0x198c19c43118cb6 0x171637985c48673 0x17ca2fbc6d90bed 0x1a542fc45f38d86) (w 0x183636d86968bf3 0x1852307c6db0c25 0x1b742ed46138db6 0x182636e86088bb7)) (q (w 0x1772188c6dd0621 0x1b4c30545dd8da6 0x635e80008c17 0x178230ac6930ced) (w 0x1a4c32f45e18d26 0x18be324862e8cb7 0x12022f1c6490bc5 0x48c1cb464990a6)))) (q (q (q (w 0x19f43f9843507f2 0x24ec37683b5107e 0x1fcc1ab89928cbf 0xa1c3f54663876a) (w 0x1a4e00e832e8cef 0x15741e880b30abd 0xa6406286568d2b 0x3f41ab84348d2f)) (q (w 0x1b0e41f893a8d7b 0x14fa369c3571221 0x1eb432546d9870e 0x14a636085288db7) (w 0x18b236ec6870251 0xd7c21f46f38bc2 0x2156035812a90a7 0x2342488c0ed12c1))) (q (q (w 0xf8c47f48d18a02 0x157c1f2856691ff 0x268e4c483969343 0x26963e7868d1251) (w 0x14324d3c5130b91 0x26a629d8541038e 0x26ae49188ab0769 0x142a4d6c6870869)) (q (w 0x3342f1450b8396 0x10ca4d7c12b01a2 0x112c07985b9100e 0x26ce2bc89769363) (w 0x26124dac44b1251 0x1b6c18149858756 0x26e605683d0936f 0x6d24ddc46d0acd)))))) (q (q (q (q (q (w 0x178c33c49bd808a 0x26fe1d585608cf3 0x181c09549c18466 0x26264c483929387) (w 0xa642ce49c580d6 0x1ac1d08988938f 0x8cc1d589ba9393 0x23b611988ec9377)) (q (w 0x1ef2495c4af1255 0x13a429447bd8466 0x272e0bb828a8a53 0x17be27483570bdd) (w 0x5024e6c6db1239 0xbfa4e7c2b10566 0x70c28746db8db6 0x10d24e9c4e513a3))) (q (q (w 0x6c00449d5907e 0x1f5611987d493af 0x1aa2353c65b0d4d 0x22242a649d98bc6) (w 0x277627a899093b7 0x19fa4efc06b0c09 0x11bc1f984cb1156 0x27861d983570642)) (q (w 0x13be27784ed1011 0x170a404c0c710cd 0x278e2c0850b8a16 0x10ea4f2c5810b85) (w 0x103a4f3c3ab06a2 0x13e429e49e98756 0xa4c2b485aa93d7 0x17a429549ed8b6e)))) (q (q (q (w 0x112c21845e98606 0x9d42c349ef81da 0x1a2615d86888b0f 0x170a4f8c01d0829) (w 0x19cc1de45878b0e 0x116c22e83188ce7 0x1aee2f286ba88b7 0xf5247ac3e711e9)) (q (w 0x27ce209840d015a 0x1252278c6b909e1 0x1ae619385130962 0x12524fac47b0929) (w 0xd1429e49f7864e 0x145c3d249f98a7e 0x27ee23a84dc8f4b 0xf0c2ae49fd8a2e))) (q (q (w 0x15fc2af49ff8afa 0xdd41b883909403 0x9e613c824486eb 0xe4627b835d09b9) (w 0xc32501c4690b91 0x1fba502c12f045a 0xdc426547ef8a22 0x414463437186f2)) (q (w 0xca6194849e820b 0xca2503c5690abd 0xcfc24b432982c6 0x1f844ad4a09893e) (w 0xdf44c8495b8b16 0x104a505c47513f6 0x9b412f4a0d8656 0xd243f74a0f85a2))))) (q (q (q (q (w 0xc841f94a118686 0x13740d3850e9427 0x13b42924a1589ca 0x12c44d444ed8736) (w 0x27a250bc3130a26 0x20fc4f749e9817e 0x14042c349ef8bfe 0xda61b4843e9433)) (q (w 0x245c1e980070162 0x287612a828a9437 0xc62503c46d140d 0x2742229c45708a6) (w 0x115e26e84e5070e 0x6724e8c5690b51 0x59250fc60b0c2e 0x14042e14a218046))) (q (q (w 0x125c51084949447 0xa3c13582609443 0x144c4954a258522 0xedc06683f89257) (w 0x28a625c8318944f 0x28ae21284230631 0x27da516c0490365 0x35c50649f7896a)) (q (w 0x125419e8974941b 0xf9c1c0871c92eb 0xc5425c88dc8e3b 0x28be138814091bb) (w 0x16a2518c4fb0631 0x24ba519c5830552 0xb3c271492f86ba 0x171c1ae88fd09f6)))) (q (q (q (w 0xaec2a64a35925e 0xaa42d54a378dda 0x28ee1d584109473 0x256251ec2750b11) (w 0x5fc2d64a3f896e 0x13d428884bb0a7a 0x290e01088fa9483 0x284a522c3ff0929)) (q (w 0xaec3764a478766 0x25f64be855e9493 0x159a51cc57b1471 0x209447b4a4b879a) (w 0x14141128542949b 0x285e1a18a16949f 0x49a528c51d0b91 0xdfc21d4a53818a))) (q (q (w 0x115447b4a55870e 0x196632c847094af 0x109a52cc313084d 0x28aa52dc313062e) (w 0x29561e3846914aa 0x158252ec3810631 0x295a52fc57b04a2 0x23da52aca2b14aa)) (q (w 0x209452bc3190a02 0x9544ae4a61878a 0x11d428b89f694c7 0x299e00180d894cb) (w 0xc62534c1830981 0x3a40944a6b89ee 0x16162c285aa94db 0x82e10586090c4d)))))))) (q (q (q (q (q (q (q (w 0x182618a858111c5 0x189e25d84af02d1 0xc624f1c9e30631 0xc324f2c82513ca) (w 0xb9c0a04a6f8262 0x1182539c2eb14e3 0x8142f24a75862a 0x34c0954a7783fe)) (q (w 0x29ee13287dc94f3 0x103a466c37d1199 0x157253ec3cb01aa 0x2a061e18a7f8af2) (w 0x13d450888f50631 0x2a0e136825a9423 0xb42542c4b30d09 0xdf446d4a8784b2))) (q (q (w 0x2a26119855e91b7 0x2a2e24a83490f7d 0x21e250cc3171431 0x1ff416348798f5a) (w 0x2a3e0648280951b 0x16aa548c2330515 0x3144864a938b06 0x170c38e85a6952b)) (q (w 0x2a6607689c8952f 0x1aca54dc0c51029 0x276c33d46b38cde 0x3b436e89288cf7) (w 0x24a62d085c28dbb 0x1e5a54ec3e1122d 0x16b23cbc0c70642 0x1ac3cb4a9f8566)))) (q (q (q (w 0x2a861f485888f2f 0x3cc2184aa38b52 0x2a9e414859a954b 0x2aa600f80ad0011) (w 0x1ce2555c1af09c1 0x11d427247398546 0x2abe10d81e8955b 0x12a625484ab09dd)) (q (w 0xbfa255c7f90601 0x9a42db47f9853a 0x7cc2ef4ab185fe 0x1fb41804ab383de) (w 0x3dc07d85e08fdb 0x2ade14d82fe956b 0x2ae60f781f30271 0x157255dc26d05a1))) (q (q (w 0x7a255ec3e907c2 0x87c0f34abf80fe 0x2b0e23a8abc9583 0x1f72562c21303cd) (w 0x223c0f547dd814a 0x2c421d488f83d2 0x31c42b4ac7887e 0x2b260aa849690af)) (q (w 0xd9a4dcc3e11371 0x2b2e27284df06fe 0xba4566c2e50281 0x6241a68016959f) (w 0x5f40b540178132 0x27ec23a89d295a3 0x27ee1a4831893a7 0x2b4e128857b0abd))))) (q (q (q (q (w 0x7924c2c9851245 0x71429f4ad582aa 0x4840e4805e95af 0x2b66076812880bf) (w 0x75a56dc8250879 0x232c2414add8286 0x2b86054844295bf 0x2b72446c88d0a99)) (q (w 0xf9c21e4add903a 0x4ec109886095c7 0x189631281d695cb 0x1f2e46481950f95) (w 0xea2464c9230eed 0x2b8c18c4ae786f6 0x103c19e8ae3919e 0xa241684ae9882a))) (q (q (w 0x2bb6055800895d7 0x110c21f83e314b9 0x1574137825a94bb 0xf244624aef8ace) (w 0x2bc61e385668793 0xf1c2ae826f0acd 0x2bcc12d856695e7 0x6ac5074af3878e)) (q (w 0x2bd628a85c8941f 0xa3a57bc51503cd 0x70c29e4af982be 0x2bf60ca876e95f7) (w 0x1d0257fc2950e61 0x19441624b0195fa 0x2c0e1c3850e8ca3 0xa0a449c8930585)))) (q (q (q (w 0x18d60a488990c6a 0x4f40bc82610519 0x221244cca2502d2 0x1532582c14b028a) (w 0x22242a84b0788de 0x2c2e11f827c9613 0x2c361a4833f0825 0x28f2587c06d03ad)) (q (w 0xe1c2714b118b7e 0x2c560e5850e9627 0x2b8a449c89303b1 0x2b8e20a840f064e) (w 0x2a4258bc021093d 0x74c1618a918286 0x1db258cc81d0bda 0xf1456d4b1b8292))) (q (q (w 0x12bc24b4b1d8632 0x249e1cc8926963f 0x16d2535c86914d5 0x11bc2a74b2189d2) (w 0x2c962bb89309647 0x16a2593c4b90a75 0x96a594c7eb13f6 0x9b42718b2b8596)) (q (w 0x2cb627d85c306fa 0x170c21b82cb09c5 0x13942e3843e886f 0x134c21c85c8965f) (w 0x17041668b2e9663 0x1fac21b8b310596 0x28ac1a486950b52 0x15740598b2d0632)))))) (q (q (q (q (q (w 0x10de55e85770abe 0x9ac596c2e10281 0x10dc2d589030fd6 0x15dc2af855d0166) (w 0x137c1bf84e4886f 0x2cbe1fd842686ff 0x1ddc2e680c510cd 0xc841ca4b318e62)) (q (w 0x2cc603d8b309667 0x76259ac3a10a55 0x4f459548199032 0x157405983490982) (w 0x1ec4334b2b8abe 0x1dc259cc0c5166f 0x52440d4b319662 0x2cc659887209037))) (q (q (w 0x2cc258dcb1b0e61 0xc641bf8519086e 0x215a598cabd0692 0x2cac59848578642) (w 0x18c06e80249657 0xfcc33f87f3072e 0x1db43ac84170642 0x1724004851910ea)) (q (w 0xeac1a8843906c6 0x224439040258166 0x1a0c31d873101bb 0x105c190887587e6) (w 0x285428c876d0eb2 0x109c19e834b004a 0x8cc21b83c714b2 0x1fac1498abd0756)))) (q (q (q (w 0x15740598b2b0b52 0x173437640258abe 0x3742f387710eee 0x172428c87310eda) (w 0xa4c012869507f6 0x8cc21b8b2b0b52 0x9655e855f0aba 0x22463a380eb0e31)) (q (w 0x274a50ac0eb0e25 0xfec34a843914b2 0x157421b89730a2e 0x1e6a012c025157a) (w 0x5fc2d4479b818a 0xc6425f886913a7 0x139456981a70282 0x1a541c884391652))) (q (q (w 0x944af851107f6 0x157c2ae80b3157a 0x144427c84de804b 0x2ca6069881494b3) (w 0x137a595c5d50f15 0x1fac0d38b318396 0x240c2d5826b0282 0x157c2ae80b3004a)) (q (w 0x1ec40a87309677 0x8cc05f82930e42 0x145c4718b0d0a32 0x5043f581a714b2) (w 0x2cc48185ab04d6 0x942d3855f0aba 0x1d6259ecb3b0b8e 0x1ec14987311652))))) (q (q (q (q (w 0x2cec28c8b3d0e42 0x157c11980250b56 0xdfc58a84de804b 0x22fe45f85c4962b) (w 0x66e0cd85e10c31 0x794594c1c1036d 0x79402189d69677 0x6840a049d783ce)) (q (w 0x157c4d087e0967b 0x2cfe28a81e48fc3 0xcb25a0c1c105a1 0x11d424f432d9412) (w 0x5fc0bc81e49687 0x2d1e0e585c2968b 0x137a572c51515c9 0x2d2628c81a509fa))) (q (q (w 0x2d2e0bf817903c5 0x26c25a6c0290abd 0x146c2e449b186ae 0x2d4627a853c969f) (w 0x23125a9c3570725 0xc6c1cb4b558796 0x2d660ae829096af 0x12725adc5191595)) (q (w 0x144c23b4b5d8a2e 0x11bc3994b5f8a22 0x25c1c280608e67 0x11c46343858122) (w 0x2d6e0d68b5a96c3 0x26fa3e3c5190f8d 0xd2445e49bf8ad2 0x2d8e159830c917b)))) (q (q (q (w 0x254e207895301b1 0x78a5b2c153157d 0xd5c4d54b6780fe 0x6400f81e89357) (w 0xa2c57685c716d3 0x69452c4b6b851e 0x2dbe1a4897e96db 0x16b25b8c5a90b56)) (q (w 0x16241f4831512fe 0xc5c1d4497f96e2 0x70c0e381e496e7 0x1140db4b758b8e) (w 0x4ec5a28b7783d2 0x149a5bcc17f02f2 0x155c23c4b7b8946 0x99404e827896fb))) (q (q (w 0x2dfe13a883684f3 0x2e0625785130a79 0x4325c1c51110dd 0x5fc2a1410d8096) (w 0x2e1e200828e970b 0x170a5c4c2b30b51 0xd5c2194b8b8b06 0x2e3e1d38318971b)) (q (w 0x1202335c66b0901 0x14197488d911a 0x25521eac3d513e6 0x13324aac5cd09d2) (w 0xcf43d24b91832a 0x12dc24b47a58692 0x2b8e2348ae29727 0x75a5cac187051d))))))) (q (q (q (q (q (q (w 0xa142d647f78fee 0x1dda5cbc4b51412 0x20143a74b999092 0x2e6e156828a900b) (w 0x1ece23787b30769 0x1dd25cec2ad0b59 0xaac1864b9f883a 0x2e8e05982609743)) (q (w 0x2bda5d2c26f0ab2 0x14e61a284c10a72 0x1d6257bc5190b91 0x9bc1454ba7973e) (w 0x2eae5d2828c9753 0x255a0eec1dd0b91 0x120a5d6c40d067e 0x1140f2469b8d36))) (q (q (w 0xa2c0558260808b 0x7741454baf851e 0xeac3468aa483bb 0x11602281e89763) (w 0x21c42d483e914d5 0x5f40f44a6b8b5a 0x12ec4384bb38306 0x2ede1588140976b)) (q (w 0x2ee620b85ad174d 0x11dc5ddc1550281 0x2efe1118140977b 0x26e2396c0c70e59) (w 0xfac58849b987fa 0x1e3e234878e9623 0x20d21c8c5110721 0x144c4ca48358a32)))) (q (q (q (w 0x107620e8758932b 0xc02542c5131509 0xe945274bc18b9e 0x213e289884e949f) (w 0x230a323c5cb0c8d 0x146c56a48c38b9a 0x2d462888b5095ab 0x1fe25acc0d716b1)) (q (w 0x5f45ca47f98b96 0x2ed609d8bb4972b 0x1eba3d4c5d10f51 0x173c55847af8b96) (w 0x20c00180849563 0x2162e684ec8107 0x283a276c5cf0fd9 0x145c50547ed800e))) (q (q (w 0x283e2e786e69417 0x25925e1c5cf117d 0x17343e549658b96 0x26842c5855e8f97) (w 0x27c600c89f0978b 0x78a5e3c15d1449 0x11bc2414b299652 0x1140e181b69793)) (q (w 0xc4c2864bcb83ca 0x2f3e1908484979b 0x2f46031814303d1 0x23125e9cbcb0a79) (w 0x140b44bd58756 0x544430426184c2 0xa3a5ebc51502be 0x2f342614bd98032))))) (q (q (q (q (w 0x2f3604781308987 0x225edc15f16e1 0x2f6c1474bdd8346 0x2f8602489d697bf) (w 0x131624b8a090989 0x214e58e882510a5 0x137c26e804d0365 0x2f8e248855e963b)) (q (w 0x1bf25f2c2750b51 0x9bc1464be78742 0x93c0ee4be98b52 0x137c1bf850e83bb) (w 0xcb6196849e97d7 0x43a5f6c35709a1 0xd340194bef8152 0x2fc61698140869b))) (q (q (w 0x9543f04bf385aa 0x1ac635884d097eb 0x2fde5e2815908ed 0x13ba5fcc255143a) (w 0x5dc50e43a38746 0x92c0a044ef94c6 0x2ff61f2858897f7 0x2ffe3c5856b0f0d)) (q (w 0x166a600c46f12cd 0xf1c2ae4c038946 0x2b0628a8ac0980b 0x301e16882df17f5) (w 0xb4246cc8d909c1 0x302614680a98152 0x95450e801f0519 0x55c5fd828c9817)))) (q (q (q (w 0xcac24e4c0d803e 0x16aa607c4770052 0x2f62608c58107ce 0xd0c2d64bd98036) (w 0x92c2c44c13868a 0x10c457458984aa 0x5740f54c1585a2 0x30660e28044982f)) (q (w 0x2282604c2531811 0x21c260dc7c70a32 0x35414644c38986 0x307e0af828a983b) (w 0xa34147815917f5 0x308e0ac832c9843 0x191e2e5893f0c8d 0x24fe21889bf0b6d))) (q (q (w 0x1f3c3d6868d0dbe 0x30965518b9c937f 0x15c409c4c278976 0x16a455085ac9853) (w 0x30b615984b71857 0x30be1388b450281 0x2ede2d48b89176d 0xaa4618c2af0281)) (q (w 0x1f3c33783969867 0x12402688c6986b 0x13615a85aa8093 0x50261bc06b0f89) (w 0xa3461cc27102f2 0xaac0a04c3b8522 0x30fe126828a987b 0x1f5c620c0eb0e21)))))) (q (q (q (q (q (w 0x1b242a74c438252 0x8fc364c46f1722 0x153c36381d2988b 0x65407587168d8f) (w 0x17fc3ff82c3058a 0x15dc2d447179886 0x2d8c1768130988f 0x1d82624ca730452)) (q (w 0xe9418c4c4b86ae 0x16f42c085431826 0x16a453984bb0452 0x312653984bb1892) (w 0x9f2620c0fd1881 0x22de0a48b91116e 0x22da486c3571219 0x288245bc23f08de))) (q (q (w 0xf743534a218a26 0xcd40ba84ad06e6 0x121c26885530a9e 0x65445b81d30906) (w 0x22ac3d8880d08de 0x9f431988890c6e 0x228a319c149047e 0x273c62446378a22)) (q (w 0x228e2578a208d4f 0x22de39581950e69 0x1c32353c2eb0d4d 0x3143964a2181da) (w 0x7543e987d68e5b 0x1a40a486209893 0x313637b8743018a 0x125a627c0691891)))) (q (q (q (w 0xf1c5744c518a26 0xd243c74ae988d2 0xd0c3c74c53867e 0x12245d64c558676) (w 0xc6446688ff0f1e 0x10f446788c718a6 0xed2629c3c708d2 0x1ec1cb4c578b9a)) (q (w 0x316e0758a5298b3 0x1f7c241856911d9 0x1b5c2f388cb0b36 0x31760fc830091db) (w 0xb0c162803b0339 0x318625b8a9e98bf 0x318e40285831099 0x1882632c57b0ee5))) (q (q (w 0x1ec0954c6780f6 0x31ae14680bf18d3 0x29aa636cb390e41 0x1782637cb81095e) (w 0x34c3ac406f80de 0x18bc3684c7188d2 0x99e13382470ae6 0x18be46086f50ea5)) (q (w 0x1e22118c17f0461 0x2e4237ac5d50ba6 0x1c12d48c189d2 0x31d614b89b698e7) (w 0x138c51a85191459 0x9542b04a2d89ba 0xa426d81b4946b 0x235e09f88d6836b))))) (q (q (q (q (w 0x7a2546ca8d0865 0x1a40944c7782a6 0x1ee42cd4c7981fa 0x15cc53b86d08f73) (w 0x15a4544457384d2 0x31ee1b184e49513 0x31f624b8bb30989 0x2260ac1ab1829)) (q (w 0x6bc0f341018202 0x95c4b6856698ff 0x320e45584cc9903 0x16a2642c0f90bad) (w 0x5545c94c87895e 0x13c630584f09727 0x21c2644c0bf10cd 0x315a645cb810386))) (q (q (w 0x502646c4e91906 0x324610c8c8f8426 0x18fa649c4171365 0x82459a4c9581fa) (w 0x159c4d083d0992f 0x209c41f893e87a3 0x32661748140927f 0x4b264dcb7715a9)) (q (w 0x327e1638c9d9002 0x16aa650c86b18ad 0x175a651c57b0562 0x27e44124ca5819e) (w 0x32a600d8ad0994f 0x32ae32585fd14a5 0x32b60c68143167d 0x2de2657c23f0c7d)))) (q (q (q (w 0x32c60c3851516a2 0x15a4659c5d11805 0x32de2f58c5a996b 0x33c0954cb98c8a) (w 0x121c19a84ac9977 0xe1c18c4cbd8906 0x150a65fc53f10d2 0x48c1414cc1802e)) (q (w 0x281c2da4cc383b2 0x3d46424a079722 0x321627485269723 0x3292662cb910bbd) (w 0x11cc2414ca58196 0x331e0ca88be88e7 0x2eda664c475086d 0x1d40374bb7896e))) (q (q (w 0x332e059825a80df 0x3336238806f0d31 0x13d4667c5110a7d 0x2926524854e99a3) (w 0x32fa669c07b03b1 0x1f440964cbf87ce 0x2d7423d849a99ab 0x33661ab898299af)) (q (w 0x71e0df81c709c1 0x14fc2a085051451 0x28a61d28b8e8a0b 0x6541614b8f8a0a) (w 0x8ac112814099b7 0xb0c0508a7a99bb 0x2da45764cdf858e 0x57c57c828b008a))))))))) (q (q (q (q (q (q (q (q (w 0x33862378c8c96d3 0x338e5b8826f12fd 0x18f43cf87d50589 0x3f4180864b0bfa) (w 0x32c610c8cb08fab 0x27925b5c04516d5 0xd245344ce58722 0x16aa534c611188e)) (q (w 0x28cc2c184c10692 0x28061278a0099cf 0x25ec2194ce988ea 0x1aec279497b858e) (w 0x12c41d385408d77 0x33b60fc86e699d7 0x33be49d88b509a1 0x33c613682710515))) (q (q (w 0x1f5a679c1870a79 0x9943ee4cf580f6 0x33de3e88cf48fbb 0xa3a67cc151175d) (w 0x33ee0958143017e 0x71a624c07b1891 0x29ac29e4cfd808e 0x12bc10e895c94d7)) (q (w 0x1bcc1244cff855a 0x1bce55a81388493 0x762680c15d16d5 0x2ae2681c12b0fa6) (w 0x7a43904d058bc2 0x7b4031814303a2 0x926050824883a3 0xdfa683c0690d21)))) (q (q (q (w 0x13fc2704d0988ea 0x226e190889a89ff 0x1c82685c4bb14d5 0x156c0124d0d915e) (w 0x12fc2d64d0f8ab2 0x7145c04d118632 0x69c27f4d138396 0x341e0fb8d0689ff)) (q (w 0x1272685c2291a15 0xfac2c44d15896e 0x34662e687709a2f 0x16a41f38349084d) (w 0x12fc18c4d1b8b56 0x347e10881e69a3b 0x1ec0ea4d218342 0x1ce614a87389a47))) (q (q (w 0x31a2692c1a714b1 0x5440f44d27818e 0x25a40f44d29842e 0x15dc34a4d2b82a2) (w 0x34be48181409a5b 0x34c617082dd0281 0x171c25d822b0a79 0x7dc036861a9a67)) (q (w 0x34de1b184e09a6b 0x34e638c80ed0ecd 0x104235bc5d70d6d 0x2b741474d3b96ae) (w 0x17143038ad895bb 0x5243fb8b329a7b 0x171405f8adc8fef 0x8cc31f4add90ce))))) (q (q (q (q (w 0x8be0c1822e9a7f 0x24f26a0c159175d 0x5dc29e4d43832a 0x24a628089289a8b) (w 0xc0c0a18293051d 0x12bc2d64d4783ae 0x352e0c681d89a93 0x4026a6cbfb12b9)) (q (w 0x1408741018206 0x1408a4d4f8006 0x3f43954d518006 0x14fc117853a9aa7) (w 0x5f45d7422f8b8e 0x355e2d68d558c22 0xd9c2088003065d 0x33b62ea8cec9ab3))) (q (q (w 0x2a461618a9103b1 0x308e2e384751845 0x125a6adc5890b55 0x35762e3818702f2) (w 0x2b2a6afcc4b0edd 0x15ec2d54acb8b8e 0x2f3e0a48bce9ac3 0x21c26b1cb7d16e1)) (q (w 0x4826b2c53d0396 0x2c720e4c2f50392 0x359e2e384df0382 0x332e2ae8ccb0abd) (w 0x16a2304c6091a21 0x6541644d118af6 0x65435889828593 0x35a612b80088d63)))) (q (q (q (w 0x5026b5c8070b65 0x35b60c181bf837e 0x4a26b7c2d50281 0xd5c54c4d7181d6) (w 0x9b413a855e9533 0x1d1c0ca87809ae7 0x2f9c03687ca9aeb 0x6545484d778dfa)) (q (w 0x180c40685ff0ffe 0x224e0ca88929523 0x29162e38a4512dd 0x2eba6bcc06915b9) (w 0x35ee0ac84b7188e 0x2a126bec0eb1265 0x33ec0eb4d7f89ea 0x7b403d8adc99f7))) (q (q (w 0x2a4e1548a9295bb 0x27f655681c313f9 0x25c4127847512b9 0x36063038126955b) (w 0x2d8a110c2210281 0x30a26c1c227025e 0x1f5c0618749156a 0x30923a4c12b0252)) (q (w 0x4f40bb8183143a 0xac0714c298556 0x38e15587f48057 0x2e323faccf1175d) (w 0x361e0948d858d0e 0x109a6c4cabd0d29 0x311c3088abd097e 0x144427a8b1c9b17)))))) (q (q (q (q (q (w 0x363e00c84649b1b 0x364609e8d4108f1 0xa3c20a80231189 0x36561538c3c9b27) (w 0x159a6cbc4930829 0xe0422f4d9996be 0x36761fe85669b37 0x25ae09e8bf712d5)) (q (w 0x2b8a5fbc0bf166d 0x2bc51282910166 0x1e12512ca250522 0x3502571c74b032a) (w 0xb546a64d41827a 0x4f46134d4d855a 0x2fdc1474c278556 0x123c4ff84289b3f))) (q (q (w 0x10562078415067a 0x1572247c0e90f85 0x36862bb86111372 0x21c26d1c57716e1) (w 0x4ec1148da58966 0x36a607e82c49b4f 0x100e010840311f5 0x1b7c45a8233140d)) (q (w 0x23ee3d6893b198e 0x281e38680ed0e7d 0x1ba26d5c4af1739 0x2cd26d6c5ff0ffe) (w 0x2eba360c1fb0d82 0x9845d74daf92fe 0x2ffc591426192ba 0x2c82591c7870f02)))) (q (q (q (w 0x3ac3024b218ad6 0x24b43cf87109b63 0x36ce27486e28e23 0x223f3c7e703a9) (w 0x230c3b34db58362 0x36e62b587a89b6f 0x18ba1a6c1890699 0x144c49c462f839a)) (q (w 0x27f628b89fc9273 0x33aa110c2270441 0x175464b4ceb8a26 0x34ae2e38d2a992f) (w 0x2912680c5c71a01 0xaa45f44a45896e 0x30b609e8c2c97d3 0x30ba3e6c5d50f99))) (q (q (w 0x146c5b44c2f8052 0x33fe25d8cfe96d3 0x2daa5bdc5d116f5 0x1a9c6134b6b8b8e) (w 0x30ee0e08c3a984f 0x35ea6abc2af1aad 0xab46124d7b855e 0x2fe609e8bf8984b)) (q (w 0x355a685c6a71a15 0x4f46bd4d57827a 0x31d62e98c749af7 0x2e3a294c5cd0a51) (w 0x13ec5164225844a 0x2dce18a8b72945b 0x2c8e3c48b230ef5 0xf4c1f1831706d1))))) (q (q (q (q (w 0x2ffc46f436990e6 0x50246fc7890eba 0x16042134b8f8386 0x2e861138ba097ff) (w 0x2e8e1468ba31b25 0x13a43b74dbb987a 0x166425485b49b7b 0xa7c36b8827089a)) (q (w 0x1ebc376893b0c8e 0xa941d1429f8ad6 0x149c29585710ade 0x23ea152c5990b3e) (w 0x181c69343a389d2 0x1d02254c7590b8a 0xa34094825501d6 0x219c3e780bf0bd6))) (q (q (w 0x1dbc4b9876c8adf 0x23ee075898a8b3f 0x191a6dfc0c71259 0x1dd43b9877710da) (w 0x370e0348ad89b83 0x7141698c290281 0x35de6bb876e9853 0x1f2a6e2c3a11665)) (q (w 0x1e644b147cb8742 0x854390441d883a 0x78c5ec80da92c7 0xa2c14782530596) (w 0x4f43908151175e 0x258e15584a912c6 0x13126e3c2530011 0x372e0af8dc98a36)))) (q (q (q (w 0x1dcc3b88db90ed9 0x31c6be4db98eee 0x373657b87209afb 0x1dcc3b8829f0e25) (w 0x1dd45678ba70eee 0x2da4390429f92c6 0x130e261886092c7 0x12a46e7caf50e41)) (q (w 0x137a14fc29f1ba3 0x12a43904dd38a32 0x375e5a787209bab 0x1c8410e88eb0281) (w 0xb4c5e24dd981c6 0x95439080291bb7 0x20b43904ddd8b92 0x12a414f872103ba))) (q (q (w 0x1d646be871283bb 0x22c4aa4d7d8e82 0x1bf43b782a51012 0x1ddc6be812f0eb2) (w 0x1eb436a86bf0946 0x1dc43b68775174e 0x12a46ee872115ee 0x12a43908b4f053e)) (q (w 0xa940ee830c854b 0x774149841c83bb 0x83c56641dd8eea 0x1dc2152c30d042a) (w 0x11459d41dd83ba 0x774182815f0a36 0x12a46ee872115ee 0x25ac4ae41dd853e))))))) (q (q (q (q (q (q (w 0x172412a8bf50a2a 0x77214fc95f08ee 0x35e438141dd9ba2 0x1dba110c1ed0442) (w 0x1dcc3b887771642 0x1dd420ec7ad0dbe 0x15ac3cc87b8959b 0x37c3dd47b98eee)) (q (w 0x1e6459b87a90f5a 0x1db43ba87770ad6 0x1dd23d4c7730ee2 0x1ee63b987710f72) (w 0x376a3d4c7a90e41 0x33523ddc25508ee 0x24fc34d4b2180f6 0x1ca4391844b0946))) (q (q (w 0x1c2438f87250e4e 0x11b4074810b1642 0x2fc5e289370206 0xa3447880090286) (w 0x36546058a1d183a 0x1ea412a87bb05aa 0xb4c416469b83ba 0x1c7e4a281e28e13)) (q (w 0xa2c14782cb017e 0x1c960a881408e47 0xb5438482d30e46 0x1c9e166843e8e47) (w 0x1ee2391c7230d35 0x1c8e39187298526 0x11dc39182551bb5 0x98234dc69b15ee)))) (q (q (q (w 0x1c0a391cbaf02ee 0x21b44614703932e 0x22c10087488f53 0x50437e876102de) (w 0x25543d482e9025e 0x22e27485b50946 0x301404582e510d9 0xc3446185b50ad2)) (q (w 0x7742748b7b03da 0x1afc36f87770ede 0x11dc2e287ad0c0e 0x1dc43b68acd0d36) (w 0x230c64c886c8117 0x1b7c2cd8569180a 0x11dc0ee87ad0daa 0xaac1538293159a))) (q (q (w 0x1ddc3b784a30116 0x22e3ba87710eda 0x36e43dc80df166d 0x37e0458af70e42) (w 0x15be389807b0add 0x22c06f8af70e42 0x2d5a394c7290e93 0x6940f347a986a2)) (q (w 0x1a640a284728f73 0x15c4330865b0bca 0x1ec436a80850b36 0x1eb4210841f10d6) (w 0x1e6443c81b918ae 0x2a920a2c76d0282 0x18f43fd82c51382 0x166e1e1895688e7))))) (q (q (q (q (w 0xa9c14984c70289 0x1c843a485450556 0x1dc4045872915ee 0x4f467c465b8eee) (w 0x1e446bc86fc8d33 0x1b12394c12f0ee2 0x1bdc05f8b351386 0x128c0bb8227051e)) (q (w 0x7b43a1814100f6 0x5041138be68e87 0x128c62b886b0a56 0x1d2618681ed05ca) (w 0x3a40288351009d 0xb140468393031a 0x1ffc2f987f30586 0xe8409585ff0c06))) (q (q (w 0x8cc05f80d715da 0xa2c14786ff0106 0x50403d8177044e 0xb9439087430e92) (w 0xb94110830d03da 0x1c84394830d11e6 0xaac0a2877080a3 0x131c0288293054e)) (q (w 0x1c840ee85450cb6 0x1a6c04580df15ee 0x1072028c7750eee 0x1f2a045c05112e6) (w 0xaac6a0408d83f6 0x9544b58bf281bf 0xe8c3b7414592e6 0x7ee39089730e82)))) (q (q (q (w 0x24fa110c3c70875 0x3ac16243a38896 0x22c0a281fa883b 0x2d3c3bb877100a2) (w 0x35dc3a0405180a2 0xaac10a8b688117 0x7ee0228904828b 0x1dd2046c0690119)) (q (w 0x2fdc207405180a2 0x31ac14987af082e 0x15342a783ab0466 0x15ac23785eb1112) (w 0x1dcc3b787cf1276 0x257c3bb87210eda 0x1dba2f9c05103ba 0x17cc3ba465b92be))) (q (q (w 0x1d822f9c051134e 0x24f411980f315e2 0x1c4c3b78195198e 0x1a6e39084770e82) (w 0x1cfc3868dc30ded 0x7744af869a8e53 0x1a6e2f98051053e 0x31e40748ae90ec1)) (q (w 0x219c2f580bf0252 0x1d0437e80690f9e 0xa7c390869b025e 0x77602881dd0be6) (w 0x7740718acf0d35 0x3f46d641dd80a2 0x1444d381dc853f 0x1a62028c05115ea)))))) (q (q (q (q (q (w 0xb6402841dd8556 0x1a660ca89508be7 0x12a41758bf71b75 0x14417385f30e42) (w 0x1d0e4e5895c8d37 0x15ba164c2330591 0x1a6c39082ed060e 0x2b74186456f80a2)) (q (w 0x29ca2b7c7210ade 0x15be028856f0556 0x29ca34dcb7703c9 0x1442b785f303ba) (w 0x1d0449687128e93 0x54414782ed017e 0x21443e785eb0556 0x2bdc3a484771402))) (q (q (w 0x15be02885f30ade 0x29ca3a4c0bf132d 0x31a439047af81c6 0x1f3c05f85eb0f77) (w 0x1d840a18a248f97 0x2cdc3eb81d9017e 0x17142f5881d00f6 0x1c843a081950f9e)) (q (w 0xa7e14f8cf491e3 0x4bc38980eb058d 0x1ffc40681d50f22 0x2fc09585ff0c06) (w 0xa7c3b083c7082a 0x65447885c900f6 0x12a43b8859f0e82 0x15bc23e85f30e42)))) (q (q (q (w 0x37c42845f380a2 0x2e8442848f185ce 0x10524a8c2e70f22 0x4ac3b080bf078e) (w 0x188c2f5807b053e 0x172403d89510fb2 0x1dc42cf874111e2 0x17cc16c87210952)) (q (w 0x2d3c028856f08fa 0x1462b789a70ade 0x11220ac2531839 0x275c5b0459f82a2) (w 0x31fa2f9c04903ce 0x14c09948f180fa 0x24a029c0970126 0x119204bc0970236))) (q (q (w 0x287208dc255102e 0x10c0a081511696 0x6ac16882dd05c2 0x63430d481784aa) (w 0x6bc63d495185a2 0xf0c2b049558a32 0x270e22c843c92d7 0x292a4e5c0631911)) (q (w 0x146447849d784ae 0x289603e8ac091e3 0x167a468c8d10631 0x17ac67a459f8432) (w 0x2b0667b87209497 0x2b366c681c10c6d 0x86456ec15103c9 0x13e45724b218a2a))))) (q (q (q (q (w 0x2cee2e08ca695cb 0xd3a4b6c0b312d9 0x159a5b0c4bd005a 0x117a5bbc0af0162) (w 0x1ef41624c6b91fe 0x194e329864505fe 0x7a40f5817f1679 0x2cf601184128f7b)) (q (w 0x25aa63cc1ab05a1 0x20840a0496b8afa 0xf2c2b34821905a 0xd7c21d4c7b84ae) (w 0x329e48f853e98ff 0x10fa1e4c0d50791 0x245a1afc35f0216 0x7e42934c7f98fe))) (q (q (w 0xc5c1e2891699ab 0xd3c0c0802e99f3 0x12bc4ba402f8a82 0x31440bb8bb48303) (w 0x1e2a451c8a3095e 0x1daa4bac5d10b96 0xd923c2c785171a 0x1b0c5c6436586fa)) (q (w 0x10c46db87648d87 0x3146413883f0f0a 0x1d5c27485cd1361 0x1d4c387874d0ea2) (w 0x26c6628864c8e1f 0x1e22628c07b0e41 0x1c826a0c5cb0b9a 0x2abe031807b155e)))) (q (q (q (w 0x1a1c6bbc0fd0861 0x2dcc6cd46878f3e 0xba41168ca69af3 0x1dbc6258a94994f) (w 0x201c4614a958e62 0x1d843b78c4b1306 0x3cc5464d8d8ee2 0x1eb436f88c29b5b)) (q (w 0x3144a14db78b9a 0x336666c87669b73 0x22524dfcd3f137d 0x18c449f4cab9956) (w 0xc4c18a845e8c63 0x1bec0ca8d349b77 0x13444dd842e9b87 0x18f41ab819519b6))) (q (q (w 0x2d8a355c6ab0ff6 0x36144cc47fb8452 0x361607e89be9377 0x35a240cc1491031) (w 0xe1c6354dd180fe 0x18c2635ca0b08ea 0x18c6325864d0c7a 0x20146c2c4451b09)) (q (w 0x1b661c086d89bb7 0x366a6edcddb0ec1 0x1dba6cdc92b1366 0x377607e86c38d86) (w 0x14546534ddf888a 0x33d44cc87210dfa 0x1dbc5c6868f0c0e 0xe04653c0fd088a)))))))) (q (q (q (q (q (q (q (w 0x366c23b88ff08be 0x376c2318ddf1092 0xe041c3898e9bc3 0x104405f812c9bc7) (w 0x1b62096c31b071e 0x5046f2c37d038e 0x2e741f584bb08be 0x379e288899d1472)) (q (w 0x88c1858d610281 0xc2e28886d90452 0x158414982331535 0xc2c22f83eb0b56) (w 0x1ac06286870756 0x118c222812f0dfa 0x2b3a185cde70e62 0x2124231830b0ff6))) (q (q (w 0xc2e6ed8de11b0a 0x212600280ab1291 0xe04116812f1981 0x1d824a4c389070e) (w 0x12ec4ac430b8616 0xc2e18587769983 0x2a261628a890b6d 0x35da4dfc0f3137d)) (q (w 0x36dc66c4d618756 0x350449d883f0ede 0x96a66cc30b088a 0x35844ab4d858796) (w 0x24ec41f8dbb088a 0xc2c6a08cd918d6 0x1db409689669ac3 0xeac1a8845708da)))) (q (q (q (w 0x1dc407e84310866 0x181c2228d610b8e 0x232c49d883f0b8a 0x350466c8c6b0dda) (w 0x4b63b087750616 0x16e422bcdbd0ee1 0x3366222893b104e 0x16da6b0cc6b0616)) (q (w 0x209c6dd88e30ad2 0xc2c2228d611276 0x1aac36f4d61825a 0x2ac33b4dbd9186) (w 0x13a46b58b8c9bb7 0x13e041804e9ad7 0x20e46188071719 0x173e2e685cf0ea5))) (q (q (w 0x5a403c30b1ac2 0x15726b0c3810712 0x157a6f0c5a70912 0x1a3c23685ed0592) (w 0x3f41ab8b8d0d62 0x11146358ddc8593 0xacc4728b628d63 0x3f44ef86fc91cb)) (q (w 0x32626f3c12f1bbb 0x238c2bd8de711ca 0xc2c35884631b76 0xc2c68c812d100e) (w 0xc2e6f0840c825b 0x1e32096c12d0ec1 0x4b43bb46b192ea 0xf9c6dd8428825b))))) (q (q (q (q (w 0x36f43b74807825a 0x24ac3b08dd70ee2 0xe042228c6b100e 0x239609683e708be) (w 0x8cc21787fd19b5 0x15a42ae855f0756 0xd5c35586df0b6e 0x2bd439088050ede)) (q (w 0x23944028cd908ee 0x32fa217c761088a 0x7e46e645b78a22 0x2f040f685b70ee2) (w 0x1d843a780fd0c62 0xf9c22f8381088a 0x10be096842f100a 0x377c2e68ca70ee1))) (q (q (w 0x117c1c084630ec2 0x1aae217812d07ce 0x3772472cdb90e61 0xb9447981411b06) (w 0x25d647282ad1bce 0x7b4390818d189d 0x16dc57a86fd09c2 0x17343b889490a22)) (q (w 0x10a41be876112ea 0x117c1c083870d56 0x4b41f384631b76 0x16842ae442f885e) (w 0x1aae495853b08ee 0x36324a4c3571245 0xf9c22f83870d56 0x11142e383fb0e3a)))) (q (q (q (w 0x1aae096842f100e 0x15841198bc30e9d 0x63438e853b0b42 0x2f7a4bac5c709c2) (w 0xa4c390828d16fa 0x13b439882ff03f2 0x1dc407e8cab0c62 0x20144ba87610e9e)) (q (w 0x31ac4038401088a 0x1aac270818d09ba 0x171c6dd83fb119a 0xf9c217845f070e) (w 0x33d43b044ed825a 0x188c4bac5eb0c63 0x874390807b03aa 0xa322dbc5b703da))) (q (q (w 0x2f0e156828f1ac6 0x1d843b885cd11c9 0x63427685b71786 0x1aac63584dd09c2) (w 0x1c744668387100e 0x171c2008dbb08be 0x1ddc09683e7085e 0x1d5437a8752825b)) (q (w 0x13b6369876e885f 0x16de4268761088a 0x1c4c62581951b59 0x312c4c146ab8ede) (w 0x111449d883f0ede 0x13d428889f88deb 0xe1c4ff84608eab 0xbfa403ca0b08ea)))))) (q (q (q (q (q (w 0x1d3c2e286550546 0x29d24c1c84d0eea 0x28ec6bb4a0b8626 0x1f3c4a1868d017e) (w 0x243e48787129477 0x2d3c6b0804f0011 0xe2409982b5141a 0x9c417981c50382)) (q (w 0xc2c1e583e308c2 0x169c30883651206 0x4b44c181110aee 0x1ec38b404f857e) (w 0x157c1198af50e42 0x15dc027847711c6 0x13e09689831416 0x2eb42af83cb0ced))) (q (q (w 0x116c25a8b0d08ee 0x169c30882bf009e 0x13e09689830aee 0x9c4288886f05e5) (w 0xafc50588e311b6 0x44630889730aee 0x1dc42ea8be70bd1 0x1a1c3b042f38e9e)) (q (w 0x44422d8b0d017e 0x13c4b98bad0756 0x260c2bb85a7088a 0x175443d404f825a) (w 0x1c4c3b880fd08e6 0x1972088c7610e9e 0x442185c4071bb6 0x15dc2d38445095e)))) (q (q (q (w 0x1b62088c6110526 0x11841358141038a 0x11dc47189ff0abe 0x240c3088a0b0222) (w 0x1d82088c5c70aee 0x1c84164c76f0592 0x17a6178814086cb 0x12d423b855f04d6)) (q (w 0x1844481811108b6 0x4b44c185770b4e 0x236c6ac4111809e 0x9c40a0886f06fa) (w 0x240c3088a0b100e 0x28ea33bc5c70aee 0x1d843a787710baa 0x19dc22d84b9067e))) (q (q (w 0x169c027830b0222 0x11144c185770c22 0xd92027c12d057e 0xb22088c44515ea) (w 0x36145a6430b888a 0x1c845a785c912ae 0xafc42580510616 0x4b4027811105ce)) (q (w 0x212c37a41119416 0x4b417681108617 0x2efc36c4111809e 0x1c8219fc513150a) (w 0x39c088436595fa 0x1d84425890e8223 0x282c40389570756 0x4b4088844512be))))) (q (q (q (q (w 0x446096804f05da 0x9e2cb8595004d 0x1044244849317a5 0x25ac136825b0156) (w 0x87436c846111fe 0xcfc23044898b8e 0xb242be85bb0afe 0x1114244833f8e42)) (q (w 0x21242b34489857e 0xafc244847715de 0x87419f44899416 0x11841c086d911a2) (w 0x13c222848907c6 0x444505812d0b8e 0xb9c424825a867f 0x378c23083e312d6))) (q (q (w 0x13c15f833f100e 0x239219fca0b025a 0xcfe19f87611096 0x13c19f82ed0259) (w 0x11dc0a28a72867f 0x87436c846111fe 0x39c16441458b8e 0x4b422281450e42)) (q (w 0xb262f58710828b 0xb243228da90ec1 0xaac0be828f017e 0x8b4539823316a2) (w 0x263c2308b7312d6 0x5144038de309ea 0x1d820a2ca0b025a 0x8c55742c98616)))) (q (q (q (w 0x181c19786fd15b2 0x1c4c2e28a3b13be 0x171c22280fd1096 0x51416488071416) (w 0x444096804f067e 0x4b402782ed0ec2 0x15dc4818a728047 0x8e096804f0046)) (q (w 0x8c1f38a0b0851 0x282c4038de28223 0x260c1768110828b 0xfec5a74111825a) (w 0x8cc41d856108ee 0x6542f68721058a 0x3cc5c68a8d0d1e 0x15dc3b787131896))) (q (q (w 0x36a44e084308593 0x1114164430b81fa 0x1d840118111025a 0x444212812d08b6) (w 0x2ec432242c98046 0x63413682c70ac2 0x12ec270886f0282 0x3cc2bb87ef0a22)) (q (w 0xc7c2528338867f 0x29dc0708661073a 0x1dc44cf830105fe 0x45c05b80b9067e) (w 0x3cc239864b0bf6 0x105c389876d0e9e 0x20fc18540b78aee 0x1c8431885ff0ffe))))))) (q (q (q (q (q (q (w 0x18c0628c9e8173 0x13845d98731031a 0x2e457b851916d6 0xacc6238a691b46) (w 0x1a9c389814101e6 0x2dc173857705d6 0xe041c3837d0ec2 0x1114403846106da)) (q (w 0x8c088812d07ce 0x444212845b0592 0x1d5a011c12d0046 0x2de420878d0ba6) (w 0x1b4c45a85691309 0x2e61ab893b1b66 0x3862328b3d0235 0x294a088cd410d61))) (q (q (w 0x27bc394411781da 0x4b639f874b0e1a 0xb265ce84bb1a99 0xc2e289813b1b49) (w 0x1d0208ec11d08c5 0x2fc69d43398046 0xed44cb83ab0fe6 0x1bf41ab806b0da6)) (q (w 0x1bcc5c6433f8ede 0x80c41f80cf0ae2 0x265c20b859d03fa 0x20a419f8c751276) (w 0x1dd43b786fd0e62 0x201422281fd8e9e 0x235c0d58c2e8407 0x287406a8bf50012)))) (q (q (q (w 0x9540af8b590522 0xcfc1018776867f 0x80e6bc892b0672 0x158219fc161157d) (w 0x11416580090796 0x39c0a0815515aa 0x247c5c082df05b6 0x80c10f833f05be)) (q (w 0x1d8423183390a26 0x254407489ba8407 0x1bf40fe81f704aa 0x20143bb876f0e9e) (w 0x35e4495872100f6 0x80c01184450e82 0x24ac38e8d9a83fb 0x3ec5588d04843f))) (q (q (w 0x209c32580a3019e 0x1eb43698b371b0e 0x1cc403d8c751276 0x1c843b7874f0eea) (w 0x1ddc2228203100a 0x10c606b8464867f 0x614048447382c6 0x5044de8bf90456)) (q (w 0xb6c08f82df05a2 0x118c19f82550232 0xce40fe8203023a 0x16da08ec761043e) (w 0x11dc47f89870756 0x324436c411f823a 0x145419c8ad308be 0x47c08e847711fe))))) (q (q (q (q (w 0x2bfc11980dc83fb 0xeac37685670bce 0x1d3c3b6873109da 0x474222880508ee) (w 0x26e44be40dd83fa 0x80e16f814083fb 0x95448581fd1982 0x47c19c8ad301ba)) (q (w 0x1d8408e847708c6 0x47616b833881bb 0x1dc206ec46301ba 0x101c232411f8172) (w 0xcfe51a8159043f 0xbca244c2db0405 0x3452179c74f15fe 0x127a249c51b02aa))) (q (q (w 0x58628d832b02c2 0x1dda276c51b1725 0x1ec3cd457188ae 0x1cc43b88aff03f2) (w 0x31463445b78e9e 0x1c822fdc7370ba7 0x242a2dbc8050b6e 0x2e20fec25503fa)) (q (w 0x1d1c2e68745088a 0x2cac3ab40b98e96 0x1dbc3bb811f0b9e 0x2e416b844501ba) (w 0x1d8406e84630046 0x37614b82fe8173 0x47e1c3837d1069 0x2b4403e8d790a81)))) (q (q (q (w 0x2cfc0f381530012 0x146457281410432 0x1d4c06e873682a7 0x1a7413f40dd8f12) (w 0x1db4398882912ce 0x2dc37688cb0bce 0x1eb432580dd0eea 0x9640a982d7016e)) (q (w 0x1584236823304a2 0xfac47f83e7146a 0x31ac08f845f07c6 0xce405c8463035a) (w 0x37614b88ec816f 0x54e1f183e712ad 0xb4416d84db1789 0x1d3c39c82fe84a3))) (q (q (w 0x2e642e7c7ad0c96 0x19de19c846305ae 0x6c4482842901c1 0x464128468789c2) (w 0x117c1c3837d0d0e 0x31ac6dd846302a6 0x28d2128c2550172 0x30ea343c3e307d6)) (q (w 0x9442e384e1080e 0x28d422f837d070e 0x2e4635868712b6 0xce405b867704aa) (w 0x255c2aa88e2816f 0x47c4af85b684a3 0x31ac0a9845f0672 0x1dda2dbc0b91b76)))))) (q (q (q (q (q (w 0x4742db46779a32 0x240c10145b788c6 0x28ac1f183eb14be 0x1cc234ec11f08be) (w 0x240c02646b19672 0x1361f183eb14be 0x7b42e2881d1a45 0xdf4270818d0db2)) (q (w 0x2014026845f070e 0x8bc69981408da7 0xfec27f838714be 0x171c4668a2b0e3a) (w 0x118c34e87210da6 0x16dc2e387411b76 0x8be01180b9016e 0x117c51583eb11c5))) (q (q (w 0x201435843eb9b76 0x8bc1f5811f0e42 0x31ac05b80230e82 0x8e231811d0172) (w 0x13ba08ec5111bc9 0x144436c811d1866 0x36d4271411d823e 0x3841288a7d01ae)) (q (w 0x136c08c88ee845f 0x118c2e4822f03fa 0x47c1be83871b76 0x8c343845f023a) (w 0x46605c80b718d6 0x30cc60584151b69 0x4642e384e109fe 0x1a1c22f838706fa)))) (q (q (q (w 0x8c05c80b70672 0x3144088c688047 0x1dba05cc149016f 0x1d844268713134a) (w 0x201c0114119888a 0x193c0a480dc823b 0xa5c3e6876d0f32 0x213406ec7710eea)) (q (w 0x118439081450e62 0x474011815315ee 0x2420feca0b0232 0x6241b38041008e) (w 0xb2c5a884e10266 0xb844b58cdd0282 0x263c2308b7305ba 0x171c50584f5028a))) (q (q (w 0x1a4c20840418046 0x9fc0a180bf0f8e 0xbfc32581130fbe 0xf9c1198775052e) (w 0x47c23083e312d6 0x1c82048ca0b0046 0x1cc4426809101ba 0x47419c81fd0082)) (q (w 0x4a2020c74f0232 0x37632580918bfa 0x44e32587a71a45 0x8c02082e30671) (w 0x106011833905b2 0x1bf208cc17f14d1 0x1c4c3b787711532 0x61462341458ec2))))) (q (q (q (q (w 0x4640a28099002e 0xe041c481410266 0x27fc569846105c2 0xce457a8b4f08ee) (w 0x1320c4c0230082 0x2e14623404d87ce 0x5120fec1410976 0x8c40c2822f8132)) (q (w 0x8c609984b7188e 0xe240fe8d3114a2 0x170416e82e10702 0x10419c804d08c2) (w 0x8c20c4c1890046 0xffc2ae84770926 0x5040fe890307f6 0xb7417083810712))) (q (q (w 0x15dc02684610b82 0x8c02083390312 0x62631782f2809b 0x1db40a4899f101d) (w 0x7f631787310e9e 0x8c628884bb0a75 0x5e25080170311 0x61404c807b03f9)) (q (w 0x8c408c8017188e 0xe041c481410266 0x11842e082dd05c2 0x2bdc3908a0b02a6) (w 0x104026811d0672 0xfec32e40178046 0x13840a082cb1206 0x170416e82e106fa)))) (q (q (q (w 0x2662e3857708c2 0xf9c52f89031659 0x13400b809907c6 0x8c02085770672) (w 0xb8c011833905b2 0x24c200bc0230672 0x17245af804181ce 0x614099822e809b)) (q (w 0x2f8c0a08a1d02fe 0x8c2df82dd05c2 0xe241c085c904aa 0xce4026868708c2) (w 0x11dc020404d802e 0x5c19c804d0083 0x2cb42df833e809b 0x8c026804105ba))) (q (q (w 0xce417180170672 0x1ec34840418046 0x2fc3a7877103f2 0x1c84217842901c2) (w 0x282c4038461023e 0x104011895f0d0e 0xce417180170672 0x55c08d404d8046)) (q (w 0x6c40a0890508ca 0xdf408f84e105ba 0x1a1c4038461070e 0x171c011801705c2) (w 0x10419c804d05c6 0xb6419c40418046 0xa32020c0230082 0x30cc308804d9372)))))))))) (q (q (q (q (q (q (w 0x15dc12a8a3505c2 0x8c00b80410672 0x2d6406a8008802f 0x8cc43f40238522) (w 0x57c57c82910526 0x2fec138828c8083 0x2d1414740998282 0x3862e3809902a2)) (q (w 0xa24004801903d5 0x6460b40e784a6 0x47e2e38c18823b 0x1c82099c0c71025) (w 0x12ec54f415383ce 0x7f615885848313 0x12ec1598aa30311 0xfca117c6a7027a))) (q (q (w 0x93c0a042518c92 0x136026856285e7 0x141219ccc4d0e55 0x1fc452b433f8446) (w 0x19ac1cb43818aee 0x20fc4da43878642 0x92603b82488713 0x1c321f1c5791205)) (q (w 0xfae39f87450dba 0x35344ae826d04c1 0x117e00d816a885f 0x118616387fd1549) (w 0x136e59f8ca903cd 0x138e093879f1441 0x13fe16a8c2717e1 0x32f22b1c18d0fcd)))) (q (q (q (w 0x276c2ff45858286 0x18be0a186208b6f 0x258a324c4d71689 0x317417f829303da) (w 0x2fc42a464f8602 0xaa45d485aa8cd7 0x181c335828e8d0f 0x2cd431286c50286)) (q (w 0x93460e462580f6 0x42c57581e28cd7 0x111446146938356 0x1ac658684c08d3b) (w 0x2b121e4c4690791 0x41c60346d38a2a 0x29ac2808a2a820f 0x12ec1578cc10a7a))) (q (q (w 0x1c06d46dd8276 0x28c44146f38006 0x144c49246f587b6 0x1ce62818ad68e53) (w 0xc023c6c58112ed 0x20746a347a78caa 0x1c5f047df8caa 0x14640d680948fe3)) (q (w 0x1ff61a58032812b 0x54414580e7051d 0x2a2073c519035a 0xa1460a40a984a6) (w 0x7aa403c5c7023e 0xa245fd81e519fa 0x10d2409c5190356 0x78a344c5530d12))))) (q (q (q (q (w 0xabc146483597b6 0x2ccc40f8a469083 0x368452a8610903f 0x1bbe1d986ee9093) (w 0x9c4456871d0b55 0x9c468d487b84ea 0x11e426e8a9490ff 0x21fc2008017051a)) (q (w 0x9c413685ab119a 0x20943a081410ec2 0x170c6988739088a 0x12ec5938995100a) (w 0x17543b885c70a76 0x50243fc84d0e9e 0x21fc2c188cd838a 0x171c29f853b0976))) (q (q (w 0x17543b88805109a 0x304c213487f8e9e 0x12ec29e817f0b5a 0x23ec3a048d18b8e) (w 0xbc417083210e26 0x201442684af0eda 0x21fc1cc85d50ee2 0x236e3a786fd0eb2)) (q (w 0x171c46d81c50a79 0x236e3a785d50ee2 0x23961d383a513c9 0x21fc402887b1099) (w 0x2bfc05c876c90f7 0xffc147849d0e62 0x1c842d688d10802 0x5dc10c817f0b02)))) (q (q (q (w 0x171c25d853d152e 0x233405cc5d50ee2 0x21fc426880510f6 0x312c1c948d18e9e) (w 0x21bc301876f0fe6 0x27e43898ae715b2 0x1d8403588d105e2 0x28a437e88db08d2)) (q (w 0x17543b885c70b02 0x21fc05c81410732 0x1d3c43d884d100a 0x1c8403186d291a3) (w 0x18dc3b786ab1b0e 0x11ac079804f08f2 0x2cec3a087130ec2 0x344c17884450e3a))) (q (q (w 0x170c0e081c505c2 0x21ec05c814111a2 0x1d3c2ea877110fe 0x13e402884d0b8e) (w 0xc6c190849d0ed9 0x74417e40b98b8e 0x18ec3f98281072a 0xfdc341867f0caa)) (q (w 0x105c1cc85c70172 0x1cc406481790526 0x140c1388141055e 0x28ac3ac85350b52) (w 0x17543b885011296 0x213402788050e9e 0x2e6402804f0b7a 0x171c25d89d30a81)))))) (q (q (q (q (w 0x21ee13885aa85fb 0xbbc3a08a150265 0x321c3b682dd0642 0x105c515875904e2) (w 0x1dc42808c6310f6 0x2134402804f0baa 0x215c3ac487f8e9e 0x1db4036841710af)) (q (w 0x1c842d686fd084a 0x8ac18c847b092e 0x15dc0bb821902fe 0x12ec17e85410b02) (w 0x13d42e3887f0282 0x1dc428185010172 0x2014027874f0baa 0xecc21a404f909a))) (q (q (w 0xbf623787828173 0x1722279c6b709e5 0xdf41b346b7809e 0x84c57d86d290ff) (w 0x1ac423885491a3 0x1dc42ea874e908f 0x1dcc319873091b7 0x2012319c76d0ede)) (q (w 0x3cc23048ed9a62 0x11863b987130766 0x16aa47dc4bb11d9 0x1dca47fc903145e) (w 0x6543b684cd08de 0x502487c7410ede 0x249640288ad0e72 0x269a495c72d0255)))) (q (q (w 0x30cc319494b809e 0x28ac22e86aa8c67 0x11143b0884d100a 0xee412186888d57) (w 0x6640c984f28773 0x3fe07f83b88d13 0x1cc00783b713b1 0x1f640e983f302e2)) (q (w 0x1abc40e867d1196 0x16340ca890f0d6a 0xafc46d851f109a 0xc843b7877308de) (w 0xf8eda 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(7,2698708711536842819409030476105374371108225071),(11,133605495619799),(17,7932924208295196278922),(18,9187577560622870315190),(19,5679394114126483548703681950130186),(20,16040878255),(21,5679728347962234942314914181677062),(22,954875282531164297),(23,4888650044064419881129710902706310),(32,571983612963129092403693576218),(34,1071953480082833547),(36,1094495120404078731),(38,604188189753717388217981264050),(39,14966849665),(40,1117014766332076160),(41,62871226962398280093360264),(47,544755278406032920444406988938),(55,222654258888719),(65,4612194984015327617050),(66,1657393389933232205),(69,70729023284838300075294767),(70,4612194984013112664081),(72,27716173838),(74,1058448728514699406),(75,7674638254518985408648),(76,842273747176325270),(84,842273747041968275),(90,17833685210871661313736710),(91,30790016950310),(92,12765664862997775466522),(110,21542158350),(111,8929264569304701395113),(112,67404514350054094482522262),(113,1085473625350676640),(114,138555110105300),(115,71031291813405979881840778),(127,4243192539749424783379),(128,102814874558598),(130,8966104026352293486731),(131,8080516178031825715357),(134,914332989407846546),(136,138555110064257),(137,176474837868586),(139,157236270129181),(140,76473745663680668939722921),(141,73450729886136376067539078),(142,8781474434036232544391),(143,1004398935782244491),(150,623987673119892091971343695919),(153,48384350666778),(156,222104838832168),(162,1080992568060379280),(169,1071953479747092526),(176,1040455773166362759),(184,891425031574052344718489616454),(192,75264524673637914204905686),(196,1121528812863496361),(205,17531121683048928624328710),(218,1076485117055426698),(223,98967926169768),(227,1071985917487882413),(228,5111711971772808855189187672096916),(232,130845172359183),(238,8929093428670369226921),(253,71939019191277631579668631),(254,1121515068766822581),(257,102816418168989),(261,33851841631294956146851856),(271,73450471757835527735664806),(272,8966117539901095993546),(274,9187564047073665196177),(279,1121529364297031849),(280,9187564045975697359017),(292,34456525915544701768949770),(296,31435871780660690543067206),(304,599232499111769452597506064552),(307,36272091640008663909163026),(316,1378133375638200343),(335,58829979476015),(338,869295894897623197),(347,136352328261814),(349,3449203),(356,616566985831226315848868618414),(377,1094475326778867880),(382,9150638968851158327395),(386,1040437629077037231),(389,9298244509318174343337),(392,216059672625224),(404,8781690634857973473415),(406,8781690634858845749382),(412,69520097636370898410143791),(415,75264524673627467636285613),(416,7416487435123968778406),(422,15637487750),(425,3357685765020355543046),(428,1071983718934585510),(431,8191345281055344517259),(434,128654537875499),(436,599233709365912283561411625098),(440,1630361895557636173),(442,183624683593798),(447,1071985919098724522),(448,76473745663681218024767700),(450,435806883542358030672054009992),(451,3837386691975114735630),(452,1878069771271626781),(456,1085496717980950733),(465,1032515441575166157706720682010),(470,27506272503542194532073478),(474,3473536),(484,8486488680434569994374),(488,8966135553199758000274),(490,4908912643605202259445476209877192),(497,1121529912375287977),(501,70730204065627242857185294),(513,14564253847),(522,968376736571383955),(526,172627285393437),(535,616567288062577631766661939368),(536,8966085996559346221191),(539,9335174031210683580598),(551,3431499767861029175324),(553,121510733349021),(555,131957099831405),(557,139103053611165),(559,1035927981128999055),(560,73145767885217261785931818),(561,138553297944732),(562,1094477526070509718),(569,8966158069546815512711),(580,12550733981),(583,29059407886),(585,1121523314097250473),(588,8781695141208057757735),(596,14362345519),(597,4722929492202868973616),(609,5111781311226268831380319266767016),(610,74962256325246109491724454),(621,596759038619039029267589882026),(625,1288131758479073302),(630,1121523315976298665),(631,73450729886136926427553966),(632,33853944816841031007174696),(633,307042983687456023622700843014),(639,9187568552321285054647),(642,75264524673627467636146349),(645,9335151511563212128460),(660,563012083009585200),(668,70428415436174596618125454),(689,770141927713751054),(695,9150621010532977008768),(696,138554573144173),(697,297140974715081595626671513649),(706,891425033308082321392344514600),(707,9335169527061367455956),(708,9298262511619103187123),(717,73450730043780507719344328),(718,576527280542253112),(719,8892402600856377434251),(731,1292596872448065618),(738,3539072),(743,136352328237184),(745,19193585711),(747,213856219643910),(748,13651153631026661179442),(749,216055242899462),(750,218254266155014),(751,213308745809960),(752,222652312666118),(753,224851335921670),(754,224853617901608),(755,3449143),(756,139100301885597),(757,3514655),(758,3547451),(759,38690238422652148918214738),(761,601710798259604159010306146443),(763,3449113),(764,3514649),(765,1288161447038025775),(766,3383583),(770,8590147598),(771,3547423),(772,626472924366146531820909822121),(773,218256548134952),(774,3187043),(775,3186983),(776,1139547611231617208),(777,3186987),(778,3318099),(781,4722659243236857823246),(784,216198623187353614),(786,3732416491816081467434044198608913),(787,9187564044322335940742),(789,3186995),(791,752127529204236302),(792,157244792987695),(793,338961451346780558906403980927212328517679),(794,31131869222130632009891854),(795,1139543212648317098),(797,3547447),(798,3383611),(799,70372704010266),(803,68727597850716),(804,71939831082232093640876201),(807,11806956639301940420673),(808,2176968032516785356826),(809,129361814882706616601763866),(810,3547457),(811,576491542320398358),(812,4206317070399232901192),(813,16175054954),(814,1139547611231568050),(815,4722776358269995270214),(816,224306009833544),(817,4722848424660730306640),(819,3383631),(821,968375087236817043),(822,2744448),(823,3514703),(825,34457559077345613054541842),(827,16913399937),(828,186368428949510),(829,1544798451580813394),(830,3449175),(832,3514711),(834,8892402629997260972201),(835,1121515066753458342),(836,2515296122368783587787465577086982),(838,3514715),(840,576496489652731918),(841,542274261241364605049249054859),(842,9003105606939157643476),(843,70376864800818),(844,4722848400468722704410),(845,71939720181063231424790694),(846,1711489362825191531),(847,2941056),(851,139104932995265),(853,4746631082646319041589923839172655),(854,2973999),(856,72544146395566073649102998),(857,2974031),(859,15973482625),(860,1085494518957662409),(861,37480832969660159670714408),(862,1558304301049856059),(864,576522881690099729),(865,1053912687723634714),(867,287236849347309189185243791398),(868,287236849716500806075570077743),(873,1085463729074946190),(875,3449209),(876,1085498366912733360),(877,8590467128),(878,75264524673629115225866409),(880,70377133670492),(881,576529479565672540),(883,8590467120),(884,1414189110826229786),(885,576517933821083735),(886,3440768),(887,4722884447410435317786),(888,28723617905),(889,14362534027),(890,28110587807869520008265734),(897,1080943083996971030),(900,106115422888111),(903,623994323983066653078063677499),(904,1288149350664855574),(907,70730203930465924903460878),(910,14832836817),(911,6494042137350181486614),(913,599232499111769452597506089134),(914,824257699600760999),(915,8191345281055143190707),(916,1121528813870252208),(918,14362787863),(921,8486321992267675230262),(924,1139543212849496237),(929,8486331036855090684078),(932,10134487057),(938,1139543212648112304),(945,8486484158686758821927),(962,104581381609640741120475162),(966,9335174030110903435477),(967,1094495120471548102),(968,95667176218673),(969,2629919),(970,21542158358),(971,56630687957009),(972,136354877808745),(973,4722659247635441254414),(974,157788509052976),(975,157236270161942),(976,128650578813027),(977,12482994203),(978,1094503917571219657),(979,238052857880624),(980,183632066568206),(981,1035947773545725979),(982,3383424),(983,1139543209829392544),(984,3481959),(985,4722884455657577693222),(986,824256599686439062),(987,100617260703894),(988,8781708621766947348622),(989,19194560534),(990,71937986182618902122774670),(991,74962256325246109491986630),(992,119311240405195),(993,29058351118),(994,70374851567630),(995,1058448728514674830),(996,11142297321521979711530),(997,11678179456),(998,1441214007528063023),(999,3506304),(1000,2351232),(1001,2482463),(1002,55617339787114704177422384),(1003,157236270161934),(1004,11142315338119512449038),(1005,1094477525801844870),(1006,34457448275268036261675048),(1007,1072111387911986405949902807054),(1008,9298276039463032791218),(1009,126457864577158),(1010,1085496714558021771),(1011,216198623455821838),(1012,19193585678),(1013,837771247731761298),(1014,8929066404873044705419),(1015,1139543212648366288),(1016,1071953480082743435),(1017,3481935),(1018,1089973376754573478),(1019,31133049948863736691679246),(1020,1441220608355999797),(1021,1121528811319795872),(1022,119308287025286),(1023,3416379),(1024,2580767),(1025,10537107514),(1026,16913006721),(1027,67404514359065691985125515),(1028,8590647310),(1029,8781690611216795689130),(1030,3481903),(1031,4722659243236857790478),(1032,1292563883072208918),(1033,581888342498510284646044065931),(1034,252231819058135054),(1035,9335146978823103701131),(1036,4722830383870988599310),(1037,4722830383871055749134),(1038,3547439),(1039,34760417753075723381899278),(1040,71938207521027039251513483),(1041,1040432131183337622),(1042,139103053766856),(1043,3416445),(1044,136352328237113),(1045,869293696008708268),(1046,106114953126063),(1047,842269349062525062),(1048,842267148361449518),(1049,8781708627814328426662),(1050,5050924178590775604089392517693582),(1051,1139544862318485724),(1052,2176963526167573512214),(1053,1139547611231699122),(1054,1094504467595583658),(1055,3416411),(1056,1121496924475957398),(1057,1139547611231748312),(1058,2744607),(1059,43985162911761),(1060,76473745663672971351752855),(1061,16644964481),(1062,16644571265),(1063,1085494517078286505),(1064,139101174399144),(1065,76473524208164645364777099),(1066,19193315345),(1067,117654657105934),(1068,539802914745270831757384581259),(1069,1044962120432017583),(1070,14631010331),(1071,72846562326922064265871494),(1072,74962293218737005958398120),(1073,8781519474430888452238),(1074,576509136654090262),(1075,8590114830),(1076,1085498366644265136),(1077,3481969),(1078,138553096110173),(1079,130857655943341),(1080,76171219038350535755694252),(1081,8634076146023963771018),(1082,3691829382131362203385991015104562),(1083,986406530055766216),(1084,4722911480553876947000),(1085,136905573990581),(1086,4722659249284373151770),(1087,121510666264714),(1088,8633918497494601515146),(1089,3099395317538511470598),(1090,1918659564040838266886),(1091,32340684347767820887670790),(1092,3416435),(1093,11142315338119445266446),(1094,35063091988392191936053318),(1095,71939720181062681064751242),(1096,1080966175620202523),(1097,3947868971642804027406),(1098,175930450911287),(1099,138550948733084),(1100,599232499111764944048062873734),(1101,13208332681419566800943),(1102,3121467),(1103,1071985919098314891),(1104,1071985919098216587),(1105,5111783787106347402141422176354478),(1106,9335052420824927125704),(1107,9664061455),(1108,8191345281055680061587),(1109,3481963),(1110,139104060407989),(1111,130853629173902),(1112,8590319642),(1113,1414193508872806426),(1114,3416427),(1115,8633913996085943459883),(1116,1103514963975757970),(1117,35063092006408789468790858),(1118,8006792252681929171110),(1119,70372704010282),(1120,109412398870107956040917039),(1121,1711436585461702748),(1122,8486502191235264069766),(1123,1094495120404332698),(1124,13356577678601401155658),(1125,3449191),(1126,12081045672),(1127,999919527894032538),(1128,8892402627794412347534),(1129,134704738697353),(1130,119311240364231),(1131,136352328261805),(1132,1090000867967975594),(1133,16107700353),(1134,9298280542513911234761),(1135,7626810007715158032282966800859192),(1136,136903694680169),(1137,9187577558973267247304),(1138,76473745654671269923790993),(1139,1914089222441615402),(1140,8486326530506415587462),(1141,106115020226720),(1142,105565667000449),(1143,1094477526070542490),(1144,1058442681200550027),(1145,106115221528736),(1146,139104060383445),(1147,1139547611231781084),(1148,1121530462131003561),(1149,9187564044323544064129),(1150,9335110969269954388122),(1151,136905573990572),(1152,1121530462063894697),(1153,136905573990569),(1154,118209782145162),(1155,98416760938634),(1156,47832715575325),(1157,1094498968359362743),(1158,481935743770910742),(1160,1288079527045947421),(1161,1099011915513651410),(1162,157783878352922),(1163,8634076146574324023500),(1164,15906275496),(1165,15906316456),(1166,175930249584696),(1167,1135037413930541228),(1168,7505387856700126030729720984199195),(1169,13356005721448725102666),(1170,596759038729674472008298332289),(1171,1085498363892015185),(1172,76473745654669620723523789),(1173,157244525559822),(1174,157234122432534),(1175,9335124487216131956941),(1176,1099011914909311159),(1177,8590147606),(1178,8590385178),(1179,8966176068551893532811),(1180,1085494518957400233),(1181,3408000),(1182,70372703944730),(1183,1032515441575166157706788298778),(1184,70377133736044),(1185,70374851567638),(1186,9597616150),(1187,576517383058546710),(1188,13356005721448725102683),(1189,132506654867585),(1190,576509136654090295),(1191,183632468197446),(1192,463043377573878745002741719054),(1193,8191327264458147283090),(1194,1058470171944280203),(1195,8486502191785355919560),(1196,1121523865061089449),(1197,623996742240588306150480822446),(1198,8486331036855090659496),(1199,16175161566),(1200,157236001693722),(1202,563016480854835255),(1203,13208413754460270772294),(1204,824256049930616982),(1205,1139544310817661106),(1206,116010826260627),(1207,9187550532427432263849),(1208,1121529913046130869),(1209,15772475614),(1210,235859874373679),(1211,1121530463808970968),(1212,1121502422369616022),(1213,7018491221147943374168108472688666),(1215,623997044361407791257462669479),(1216,1121529911972389045),(1217,2031808),(1219,9298276039463033012434),(1220,43985431379982),(1221,43985162944529),(1222,75264118773201901591347400),(1224,8781713157805590659276),(1225,1504258906229702730),(1226,1121528814205984976),(1227,8590114833),(1228,19193348113),(1229,101167352135815),(1230,1121530462130938039),(1232,133605831123122),(1233,40686628061198),(1235,16175128798),(1236,76171219038350535755956428),(1237,4722929494952654946395),(1238,1292583126337929242),(1239,1842129483595890698),(1240,794833676403340975669575827482),(1241,9187573055923462799573),(1242,1558314197728321565),(1243,70373106712624),(1247,73446966471072129072193565),(1249,9335052420824926757018),(1250,43985431379985),(1251,576527280542253111),(1252,62127373238289),(1253,10134610048),(1254,70377133318200),(1255,136902151184556),(1256,136904768422005),(1257,1121530463204548777),(1258,1878051077896093722),(1259,1094498968963309715),(1262,76473450493254742402875596),(1263,8590147601),(1264,34760602292582301121052759),(1265,76473745650166570851860680),(1267,999920078252826699),(1268,999917878961135639),(1269,8892402629447505019053),(1270,114857140314786375599358009),(1272,999917328870269063),(1273,73148203422957272563351750),(1274,8929296117045168758982),(1275,9187550532427432255689),(1276,1085498367919333552),(1277,128107668996300),(1278,1094503917571096749),(1279,1139544311555875029),(1280,1139544311555612853),(1281,15973703895),(1282,1085473625417687185),(1283,981886983817609243),(1284,1071983720075436198),(1287,8389140528),(1288,1139543212648243404),(1289,1540287703315832914),(1290,10469466139),(1291,9298244509318174679241),(1292,9335169527061703000269),(1293,599233709365916789913845137612),(1294,1094477526137757862),(1295,32038452888361113923944458),(1297,1139544862318362829),(1298,1085463728873414795),(1299,1540294300318351379),(1300,132505379938449),(1301,136903762043084),(1302,626468692609219500911581560987),(1303,12416549032),(1304,1139541013624946888),(1305,1139547610493149365),(1307,576524531696156754),(1308,1121529912375042229),(1310,138554908754132),(1311,1121523315305275561),(1312,9335174030111171870889),(1313,119311374540951),(1314,9187519004481060266153),(1316,576524531696156722),(1317,235851351547951),(1318,9335174031210750632136),(1319,1085495067303846033),(1322,9335174031209609765079),(1323,76473745663681218024734920),(1324,1085496717980573866),(1325,14564376781),(1326,8191340771957957787802),(1328,76473745663681217957617864),(1329,73450729886136926427529384),(1330,9187573052624927908041),(1331,100065692762251),(1333,623997044324505297010300420268),(1334,19194404878),(1335,869295894964699280),(1336,139101174333608),(1337,16980123816),(1340,157236001693710),(1341,34456489031063754745643026),(1343,1121529913046376658),(1344,1121529913046393045),(1345,102266796662930),(1346,1085497268072095913),(1347,1094477525197996179),(1348,7708093149182888026352109174087706),(1349,74962256325246109492125894),(1351,1396163716999208998),(1352,86747216783386328040857614),(1353,1139547609419407541),(1354,8634058111276569813051),(1357,30790016974862),(1358,70730351792736862870347980),(1360,1135041812513890484),(1363,931005870027791523546487750760),(1364,116009685147786),(1365,8781713157803979694219),(1366,616567590478459443214514765992),(1369,1747432393037717551),(1370,222657211752454),(1371,175930450911285),(1372,1819489987075645487),(1373,102816485294234),(1374,133605831155925),(1376,95666102296635),(1377,1094503917571219669),(1379,999920078253801619),(1380,8781695141208057569449),(1381,8670987650769452613770),(1382,9335137998015013798062),(1383,12953387165),(1384,1049465169229701254),(1385,1121529913046163637),(1386,1040428282691272873),(1389,9335052420824927109274),(1390,8781474434586324058281),(1391,1896072624640639014),(1392,8191340772507713200275),(1393,9298212957725321977899),(1395,114912589840528),(1396,1094495120403939478),(1398,98416425255046),(1399,8966135548799832473746),(1400,1094498968963571890),(1401,73450582456316567458594962),(1402,16175055023),(1403,15772401839),(1404,1040432681274695830),(1406,128646820257835),(1407,12214345785),(1408,128655343083563),(1409,1135039063399309484),(1410,31131758528153741401669642),(1411,13651113095330943262802),(1412,1878064824006098994),(1413,11437499272096421175334),(1415,1360113478899384337),(1416,16443654365),(1417,8670987649669068832938),(1418,9298240007917839073450),(1419,8781690634855624401031),(1420,130873009199293903900368938),(1421,126456051392551),(1422,71939794188743396533059756),(1423,9187564047074940698790),(1424,1085468127255675049),(1425,7505115550093248009750285254524978),(1426,9335174031210079281335),(1428,70729023428980979499384970),(1430,139100771745960),(1431,1004422028144042184),(1432,1071985919098462378),(1433,1504258906229702670),(1434,13577380161131920097297),(1435,8590319638),(1437,9335137999663945965744),(1439,1085464278964977830),(1440,102816283992218),(1441,8966189605742276296870),(1442,1071958427885191337),(1443,139104597278893),(1444,1139539913509036205),(1445,833262149740863630),(1446,1099011915781652655),(1447,15503966383),(1448,1139543212648366256),(1449,1504261105521393678),(1450,73450730043779953600913542),(1451,183631797108750),(1452,968374537145409671),(1453,8670987648018593210506),(1454,1058473471284658342),(1455,16175194339),(1456,4888595568657767060404891605606545),(1457,1121502421899878560),(1458,8781442908838773792903),(1459,6494042137350181625991),(1460,1040432681274704047),(1461,8228076619823022727334),(1462,1085496717980590253),(1463,1080992019110371495),(1464,9187577558973266985127),(1465,14295900304),(1466,1067475718978773158),(1467,133605830647955),(1468,8781704123665549222057),(1469,13577348635934797389872),(1470,134705611301043),(1471,1139543212648267957),(1472,1121528814205984944),(1473,132506923385005),(1475,8228225256203448934566),(1476,1121530463204679849),(1477,1139547610761887925),(1479,130304208887976),(1480,213858971246598),(1482,128105386942614),(1483,616566079173800141666003640499),(1484,16913465473),(1485,1121502422369714342),(1486,1121523865061171383),(1487,16643727447),(1488,869295344739156113),(1489,4908912643605091443856000754811030),(1490,134704335896755),(1491,16644751449),(1493,9039854957905986379926),(1494,8597218688323234226386),(1495,8929061902373466046630),(1497,1071984816164249742),(1498,76171514199768713148104873),(1499,9187577554022981533865),(1500,127557711626329),(1501,1040430481714544807),(1502,8634098642579275219111),(1503,1085473625149415592),(1504,175930249584688),(1506,9298276039463032750258),(1507,73146875099735434166681735),(1508,13208386729564038815782),(1509,71939831077705953421156518),(1510,114909770907791),(1511,13208337187767973240879),(1512,1071953480081793039),(1514,8486502191231237406803),(1515,74962293209700666021634215),(1516,101167351849095),(1517,75264635363083714307678375),(1518,788225054022451334),(1522,136904768422069),(1523,9664602193),(1524,1121523862846480534),(1525,76171182144862937689718954),(1526,1630361895557619754),(1527,981870491076845706),(1528,106115422847144),(1529,12953542824),(1530,76171477315281164759933111),(1531,10134487087),(1533,842273747646120104),(1534,1135041812513841332),(1535,9335174032308987150536),(1536,108203325485551235583762502),(1537,113643749955257346237980728),(1538,1099011914909573335),(1540,842274297670353043),(1541,1094477526137757831),(1542,6899911046515666509959),(1543,70730720759141332610760839),(1544,1139547609755197624),(1545,136903225057464),(1546,8781492450084345192587),(1549,8670987630975357599883),(1550,968375087236792467),(1551,1040432681274720431),(1552,8523238036351483216022),(1553,601709892007997355495731306630),(1554,76171514204269011489185972),(1555,9187568552321285021865),(1556,9298280515572252205233),(1557,9298280542513306992820),(1558,9298280542513239957673),(1560,1121498024323219628),(1562,70373710807054),(1563,70374851567633),(1564,12416549031),(1566,869296445190471852),(1567,828762948898177171),(1568,119857236893723),(1569,1288149350664855566),(1570,287236849716500806075570118703),(1571,1139547611231748280),(1572,409860004905345066),(1573,14630608971),(1575,3357573160184586780689),(1576,1425423),(1577,1094502817254269082),(1578,1094495120404390089),(1579,28455182449),(1580,183623408468015),(1581,157234122645533),(1582,1441222257086570543),(1583,94911671576630320557309996),(1584,1121523315305357481),(1585,134703060787329),(1586,136905640812658),(1587,26391433494550),(1588,19193520150),(1590,11677990967),(1591,623997044324505296460544606380),(1592,122610243788823),(1593,837769598330101899),(1594,66524816007216),(1595,8781442908838773768327),(1596,842270998598467723),(1597,1094498968694874259),(1598,614090803816416128956676489358),(1599,8634076146574324023435),(1600,1094498966614499475),(1601,1914089222441812010),(1602,111225898334040836727963696),(1603,1121530463808970936),(1604,10134487054),(1605,5111783787106347402141972267663531),(1606,563012083009732650),(1607,1085466478122492072),(1609,9187573055923462774873),(1610,70374851567666),(1611,1657386792259166225),(1613,4827792911429812183138106617438374),(1614,173174826385422),(1616,24764194929),(1617,1121529912375124149),(1618,213858702778378),(1621,70373106704410),(1622,1085464278963937319),(1623,576523978181894170),(1624,9335137971074227364009),(1625,13872496542763753201720),(1626,13873054991866326212664),(1627,235849204031517),(1628,173177041248285),(1629,157233853874183),(1631,8892402621749917253808),(1632,1121528812863414441),(1633,767614100285683728870908674075),(1634,2176950012070290743302),(1635,576519580135342127),(1636,9335174031210683621558),(1637,9003105606937009897652),(1638,4206317070396749398031),(1639,1085497268340654256),(1640,1139543212648169648),(1641,166029410254886),(1642,111225898279994892218802223),(1643,1089998668676251814),(1645,1414189110826254383),(1646,132503232192657),(1647,777460801234050365134383431720),(1648,4612203994514123972650),(1649,623997044361407791257462661287),(1650,626472924403067052012930293960),(1651,626472924366146514227314466984),(1652,9335147005214604058805),(1653,1085494517279621265),(1654,7583834159),(1655,576519582752784426),(1656,12282405030),(1657,8892402629994106716329),(1658,157236270161967),(1659,70374851567663),(1660,8966171584196203208917),(1661,91284451747277604525563918),(1663,75264524651099022461124785),(1664,8228076619823022727303),(1665,211692274780913678),(1667,576496489585623057),(1668,8966189605742276354218),(1669,75264524673617020665036969),(1670,130853494702126),(1671,9187573052623585460403),(1672,1121529913448792245),(1673,136905372786861),(1675,9298262516566905512115),(1677,1121530462466654392),(1678,1121524414548639913),(1679,8781438404139701903502),(1680,8781492448434943303822),(1682,1085496717980688557),(1683,19193847855),(1684,8781474434036165386382),(1685,8228072111824878878862),(1686,76473745663672971553325268),(1687,1121530462130831532),(1688,16980074664),(1690,576496489585786897),(1691,8781713157805120503947),(1692,1080983767806246939),(1694,70374851321870),(1695,98414881103898),(1697,576519580135317530),(1698,8892402629997260775591),(1700,1121528813870317752),(1701,1360181098864492558),(1702,75264118642582117221253288),(1703,119857237680263),(1704,119859250946183),(1705,837769592356388891),(1706,5132066194291335560398244335222953),(1707,9335174016363987919017),(1709,623997043402050974995499638963),(1710,1040455773703315625),(1711,15705260107),(1714,9298244511517399384240),(1715,8707921672963121168558),(1716,1094475326778589318),(1717,316950433269073898224441057306),(1718,128105185681579),(1719,106115422912680),(1720,157234122432526),(1721,16309305525),(1722,8855491099955487432747),(1725,9335174024610325127337),(1726,117660227698816),(1727,9335137998015349399721),(1728,29058351126),(1729,1121502421430018193),(1731,481935743770640398),(1732,9003105606939157668054),(1733,76473745663672971284644009),(1735,8965959893569615552647),(1736,8929246551057766998185),(1737,69521425950599285541626006),(1738,106115288719532),(1739,69823841904471627846181014),(1740,1094507216642916530),(1742,8966135552650069295255),(1743,828762947891232815),(1745,76473745663680668939780263),(1747,76171219038350535688724649),(1748,172629432950834),(1749,9187564043225643098295),(1750,3394610777814538207261),(1751,5111783787408652625982233968566452),(1752,70372703838222),(1755,68727060914268),(1756,70374851567671),(1759,157236001726493),(1760,1135043461781340316),(1761,539785383180780344018467250223),(1762,12322934004626560786446),(1763,842273747645841542),(1764,74962256293718159898509478),(1765,74962256293718160435437736),(1767,16175054894),(1768,73448995856160250357997706),(1769,1062978719843737770),(1770,14362722432),(1771,15503966254),(1772,8892199938872944361518),(1773,102266997989527),(1776,75264635376620353927921863),(1779,7121168378312147034171)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539380,get4 s2539380 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539380 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27843b985771b11 0x213420b88050ec2 0x16ec50d40738eb2 0xabc3f543b98aee) (w 0x157413580b30282 0x16ee42688051076 0x16342d482930c66 0x1444289851f109a)) (q (w 0x236c28a872116be 0x170450d46338e82 0x13c40288db0a22 0x8cc1d588748fd7) (w 0x1fac41d855d1262 0xee42d486330526 0x105c402804f0a06 0x14545af8511109a))) (q (q (w 0x144c3b687590642 0x274c47647eb91b6 0x16fc50d4875909a 0x201402788750aee) (w 0x23b646d8511109a 0x15dc487c1c50c65 0x7b44768741001e 0x1d6403987eb0a86)) (q (w 0xc541988349084a 0x213420b88050626 0x1dbc289876d16be 0x1adc28a87210a22) (w 0x14b4319400f91b6 0x201441285c3168e 0x1aac511433191b6 0x201419880731456)))) (q (q (q (w 0x144c3b68b5f109a 0x145439085110ede 0x1cc2198c74111b6 0x1b242a182330e86) (w 0xc643b98501188a 0x16042bb85a10b4a 0x20143a083310ad2 0x1dbc289876d109a)) (q (w 0x1adc28a87210a22 0x220a198c00f11b6 0x121c0cb8079063e 0x207446581d303ae) (w 0x22ec35a86af0762 0x65e23783570996 0x5bc3f3800b110d 0x3a4084807b0012))) (q (q (w 0x20941af88811a62 0x90411b81970ec2 0xdb4288876f009e 0x1db40a481ed100a) (w 0x236c28a87210a26 0x121c1c784ca8017 0x20743d888ab03ae 0x2c2a786cf0d96)) (q (w 0x1c843a187310292 0x144c3b6846f0a2a 0x7b446d85110ede 0x1d8441287268017) (w 0x22ac265835106ae 0x2c119854f0d96 0x1dcc280846f0a86 0x15dc2d085a50632))))) (q (q (q (q (w 0x201402785690b02 0x1dbc289876d109a 0x3c46d86b70a22 0x14c443a400b8662) (w 0x23ec2a1419791b6 0x2a72120c8db109a 0x28ac18c807307ce 0x2c0cb82410a02)) (q (w 0x2014027800f0662 0x144c3b68b5f109a 0x236c35b85110ede 0x1d6469684608017) (w 0x1d043b081950d56 0xc64222845d08aa 0x16841a485c30482 0x1dbc5af884d0a86))) (q (q (w 0x236c28a87210a22 0x1adc00584e711ea 0x65c487400f900a 0x1b1a0cbc8db0a62) (w 0x1cc2120c149047e 0x1d040ca82410e46 0x1dcc23781ed0e42 0x229c0ea42418eda)) (q (w 0x33742a786cf103a 0x7560f688db0466 0xeac3ac84251149 0x153444d83510ec2) (w 0x222446584d117da 0x74c30e861f116a 0x7543a187310292 0x7b428a8721009e)))) (q (q (q (w 0x11bc2d285830ad2 0x3c0cb85770ee6 0x144c3b6884d100a 0x236c35b85110ede) (w 0x28ac3fb875883a7 0x221c1b6837700f2 0x153c05282370d76 0x7b428f85b10a9a)) (q (w 0x6443b6877308de 0x5040b787310e42 0x169412081d305c2 0x14443b785690aee) (w 0x160c46d85130a2a 0x1adc005800f032e 0x75a005c805109a 0x2c367881d114e))) (q (q (w 0xb840a481410456 0x7b4390876d0e62 0x160c2bb85a50482 0x65c2b48805109a) (w 0x1454288876f001e 0x2e35b88db0a26 0x207430388a719f5 0x8cc66e854f0d9e)) (q (w 0x1dcc237800b0e86 0x15a42c185770b4a 0x1c8400781ed032e 0x144428a876d0ede) (w 0x213440286b70a26 0x14cc35b400b91b6 0x1d82007c00b11b6 0x23943b68773103e)))))) (q (q (q (q (q (w 0x21344028b8111ee 0x1db203cc39911b6 0x11b403980a58302 0xe4c33488b50996) (w 0x1dbc1cc876106ae 0x139c40283a51422 0x108c3ac80790a5e 0x1c74007884d1452)) (q (w 0x245c00588db082e 0x28a41d283e11422 0x1c7446d8805009e 0x1f0c36740738016) (w 0x3a42b4846f0a9a 0x29742e1876f0756 0x2b9c02783910876 0x295c3b983a90706))) (q (q (w 0x213440288db16e6 0xe4c35984d080f3 0x1dbc2378357032a 0x236c4028741159a) (w 0x29b41684181839a 0x13442a7818d0466 0x19a430388b51112 0x11bc1ab83930ce2)) (q (w 0x15a42d08b510ede 0x1e43b081810b86 0x1dcc5c0876d08f2 0x2dcc1d48a570706) (w 0x2134402800f00e6 0xd0c38e839911b6 0x2784052400f8016 0x1d6420b84e70a5e)))) (q (q (q (w 0x245c3b0876f0846 0x13c38e83a51422 0xf841f4855d0ee6 0x213446d800b1452) (w 0x2c51488f5100a 0x11da039c8db100a 0xe9450880731296 0x201400788a700e7)) (q (w 0x2012007c00b11b6 0x1ce46d800b00e6 0x84c10c8b8b0281 0x29646d884d100a) (w 0xe0c05289290a79 0x1c8428a80730752 0x2c38e8343001e 0x2e402884d11b6))) (q (q (w 0x211a007c67b07e5 0x2eb42d3407381a6 0x1e20c0c977014b 0x14f428a8721114e) (w 0x71423c876d0a86 0xc4c22a8a4f1a26 0x2014426800b1086 0x74e2df85a6832f)) (q (w 0x170c2c083d5079d 0x20142dd861083ab 0x249211bc84d0016 0x27741bd837d0462) (w 0x2134402851109ba 0x90618d84988463 0xc443d886a502e1 0x165419b83550d96))))) (q (q (q (q (w 0x223400788bb0a9a 0x2622007c46f0642 0x10ec56d835101d2 0x13c03d8dce82e3) (w 0x12e40e9431191b6 0x213422a84510632 0x74e402800b11b6 0x2fc1d585b710a9)) (q (w 0x1e5c3ac8413081a 0x2e043b7876d08de 0x210c3b9804f0eaa 0x169c2b4833b100a) (w 0x12e41cc83a70dfa 0xc7e005884d11b6 0xc541c0895f1435 0x74c402804f0626))) (q (q (w 0xcc646d800b109a 0x160428181970631 0x201451985a70282 0x236c005884d1982) (w 0x11e44728078832f 0x65c25785350eda 0x236c198817114c2 0x74c0278311109a)) (q (w 0x22e203cc399100a 0x2b1c21d89770aee 0xe4c59983510eda 0x1cc453c86030fe6) (w 0x2c027839900f2 0x2014188884d11b6 0xee203cc3ed03a6 0x12bc4ca87ef0a02)))) (q (q (q (w 0xe5a0b8c9770f1a 0x19f43f983f913ce 0x29e406986010c06 0xd4407489a2866f) (w 0x33921bbc43b15b6 0x123c21f438189ea 0xe1c24083510d46 0x11e41c0876f08de)) (q (w 0x12841bb8a610ee6 0xcdc3988331032e 0x1e40b8876d0642 0x213446d800b07da) (w 0x20140e9804f0622 0x504170826080f3 0x140451188ad0b46 0x2eb41e08a610632))) (q (q (w 0x33040e98197095e 0x213446d8af50016 0x150a0b8c805009e 0x50428181c5063e) (w 0x33040b884b91466 0x201442688db0016 0x10fa0b8c0790eb2 0x2fc07484130f52)) (q (w 0x181c3f9812b0252 0x34ba0cbc6cf0d96 0x9c40058805168e 0x1e8218fc00b0b56) (w 0x269c0a0876d1482 0x2c402804f05c2 0x1542198c84d11b6 0x254a19bc81513d2))))))) (q (q (q (q (q (q (w 0xcc42a683ab1152 0xa4c19b823f0e82 0xc440cb81710e62 0x160c2b4804f0016) (w 0x1d6418f85770ee6 0x213440281d300f2 0xeac583876e82e3 0x2eb43b684790702)) (q (w 0x236c2d68d490972 0x13c0058311032e 0xc7c2bb87730ad2 0x20140e980790eb2) (w 0x24aa03cc171109a 0x236c0058cc10622 0x1fbc6af4171909a 0x1fcc59983970732))) (q (q (w 0x201419081710c06 0x236c25d80790622 0x290423d4171909a 0x12ec421851312de) (w 0x1d640b8876c832f 0x2c46d884d032e 0x21141cb4171900a 0x1dbc06283570256)) (q (w 0x27cc18d87610e62 0x5c452089030b02 0x330403c8311009e 0x2c46d84bb1086) (w 0x20120b8c805109a 0x5c440285e905de 0x13441b88688832f 0x22d419180ff0996)))) (q (q (q (w 0x17fc6c389a308de 0x8dc62180fd0ee6 0x1dbc23b874106ae 0x4fc6318b7f05ba) (w 0xc4428f88050b62 0x1db40cb80790ec2 0x3fe42688db095e 0xe1c3ac81d512ad)) (q (w 0x8c43b7835708de 0x140c47b877308f2 0x12bc3b680ff0282 0x201402784a10972) (w 0xc4442688db0016 0x3fe03c876102e2 0x10d41d989f30eb1 0x1d8402789a30636))) (q (q (w 0x2c07f88430ee6 0x17fc41f8805109a 0x1e40cb885d0252 0x2e0c3b7404f8622) (w 0x1604027835106ae 0x236c40285030b86 0x13e03c8761109a 0x1d04149823f1535)) (q (w 0x28cc16e85af0e62 0x1dcc027814118c6 0x2c40280ff1086 0x13e0b88311109a) (w 0x3fe426800b0b4d 0x10cc1a8886f11fd 0x17fc3b7883f0a22 0x116c42e81291b0e))))) (q (q (q (q (w 0x2c40280ff0972 0x1d84188884d11b6 0x16fc027844500f2 0x219c005c04f100a) (w 0x1c44271873e809f 0x1cc442e8caa80f3 0x264207fc00b0e9e 0x2daa0b8c4dd06f6)) (q (w 0x26fa0cbc2af02a2 0x17ac09341d38896 0x8c60d28d1e83ab 0x8de2e3882d03d1) (w 0xfe2177c5c71a11 0x2c3e743118d02 0x4941f88396863f 0x171c5cb43318cde))) (q (q (w 0xdc6584893a866f 0xdde13a826d0ac1 0xe062e381a51661 0xe1e1478a430b59) (w 0xed2092c7d30249 0x144c2a043b191ce 0x9c45f243b38966 0xf3e1588d108773)) (q (w 0xf5627485cd1281 0x44e0fc81130f99 0x7921f3cda303c9 0x120a1f8c1e708be) (w 0x2cc12f44338d3e 0x321c5508d4884bf 0xec61ab83b08897 0x221222dca290a81)))) (q (q (q (w 0xb1c01c800d0326 0x1f3c2f589330252 0x6fa006c93b0ffe 0x15ac371403982fe) (w 0x117e23a8aca88bb 0x43621d810d0879 0x34c221dc04303c5 0x54404c446182a2)) (q (w 0xa3414989cc8133 0x2c230878b059a 0x123e04c82d50ea6 0xa341198ce31645) (w 0xaec32a82ff0526 0x11e46e986ed0b8a 0x2c3a9848f11de 0x26416a81cb0382))) (q (q (w 0x44204cc46102be 0xa3a230c00b055a 0xb5461e448f8132 0x212c028449996d6) (w 0x264125882d0932 0x1b6a271c09912f2 0x14c63a9852d8016 0xa44247829309c6)) (q (w 0xa4c29840998132 0x10c168448f8556 0x502271c1ab1696 0xa9c298448f891e) (w 0xbfa247c293091e 0x2fc16880e90f2a 0x68404c82870526 0xab43a9800b091e)))))) (q (q (q (q (q (w 0x14c416a88d68a63 0x14c6145848f891e 0x2fcc299c00b1265 0xb44074853102a2) (w 0x442298c099017e 0x1a4a088c56f05b2 0x219c43981ed00c6 0xb8c2998d390dce)) (q (w 0xaec2a98b230756 0x11bc04c80bf0dda 0x1e1c28c87810ef6 0x146c08887530016) (w 0x95416682330b8e 0x1a443a945358a62 0x18c0f6882d0016 0xa2429a81eb03ca))) (q (q (w 0x26405f85310496 0x34c436a88de8a63 0x54415187ad082a 0x123c4cd828b0012) (w 0x1d4c00582cb0f12 0x242a20ac5310356 0x28740af8aa908ee 0x50229ac1ab035a)) (q (w 0x68420a82d310c6 0x14c404c848f0a6a 0x2da4088804e882b 0x18c0ef81db16d6) (w 0x26424780bf082a 0xb2c14541118a62 0x123c298811103c2 0x105c47084808223)))) (q (q (q (w 0x11bc37689471196 0x2aa42b341df8642 0x77c3c38255143a 0x2fc28d80290ef6) (w 0x1056088848f0132 0x302c29a80a90011 0xcb2298c48f0132 0x77c3bd815f162e)) (q (w 0x4442478099017e 0x14c43c3847b07da 0x24143ae8781082a 0x47400444158132) (w 0x26428c81ad0152 0x14c400584148a63 0x14c613a8140882b 0xa2c0a8853597b6))) (q (q (w 0x44416a809915da 0xb2c0f1454d891e 0x64145824b105a 0x123c04c854d003e) (w 0x2c49d4019882a 0x31fc4da8766882b 0x1e2c5fe8b6b0e32 0x105416c882d05ae)) (q (w 0x153c36688890d1a 0x11e460d878108de 0x8cc3c380190ef6 0x2c442b4828b0496) (w 0x124a2a6c48f143a 0x2d8a2a8ca3f0806 0x1f402782d70262 0x16a40c181e300c6))))) (q (q (q (q (w 0x26405f85510a9a 0x123c08880190356 0x714005871e8a9b 0x2fc2a68bfb05aa) (w 0xa2c00c81ab0132 0x1f4381454d891e 0x2c04c8019017e 0x1e2c1c485fe8aa3)) (q (w 0x1c640a082e1024e 0x3a4081876704ea 0xb443498bdb0f02 0x123c05f81e70a32) (w 0xa2400c81ab0222 0x15442a681510132 0x640e285348033 0x15340a88111091e))) (q (q (w 0x6416a85348033 0x123c088854d02a2 0x1d9c07e87468033 0x72c2e0891e8133) (w 0xe261758b988223 0x140c430448f8016 0x30a418645358276 0x200420e454d855a)) (q (w 0x4f40a884988aa3 0xb540a0821517e6 0x3404004449985a6 0x1a422b7c5c7008a) (w 0x2c0d581eb00c6 0xa3c05f85c70df2 0xa2c129856f03da 0x2744383458382a2)))) (q (q (q (w 0x26dc44482a30a9e 0x1c0437f846f082a 0x2401080e710b6 0x15bc0f681830b06) (w 0xa3c11982530e0a 0x1be4005828b143a 0x14b437c402182a2 0x8624c80210526)) (q (w 0x39e20e80eb1939 0x24a24cc3490981 0xb618c802d0686 0x33c03880b50589) (w 0x17b430389330252 0x15be17d800b0b8a 0x160e17d800b0dcd 0x32c2b781370019))) (q (q (w 0x2c2e28607024e 0x192c62e413785f6 0x33440c187ee8adf 0x16be14a879a8b2b) (w 0x24a2dbc0690c41 0x32fa29cc34d0a72 0x19dc43345bb8e3a 0x309c16c8063017e)) (q (w 0x18ce1258d6f04aa 0x19a6319800b1395 0x130418a83491ab5 0xd2612582551856) (w 0x92c5908c8f167d 0x1a262378a488cf7 0x265a348cc271a99 0x6fc69480210016)))))))) (q (q (q (q (q (q (q (w 0x92c6808237023a 0x371c5ec8289017e 0x1db2010c2870b8e 0x2c5fb411d90ae) (w 0x2cda34fc721037f 0x19dc59b46a58016 0x1a9427f82d90d57 0x843908255017e)) (q (w 0x1a9616c86768043 0x50235bc7a10ed9 0x346a35dc4bb1a4a 0xf842d546c79a2e) (w 0x24ca1e9cbfd07a6 0x10f407480bf0cee 0x954129824b07a6 0xa1c6e380d70d8e))) (q (q (w 0x13fc29946cd8042 0xf4c21e80e90d9a 0x92c12982550d8e 0xa1c6e380d7017e) (w 0x134c2e143d38042 0x134e21e843f1172 0xb3426985bf1a35 0x134c166836889a7)) (q (w 0x94c12a85c907a6 0x371c01080d7050e 0x1d640ef876e859b 0x172428d876d0ee6) (w 0x2c0df87210f8e 0xa1c5ec8289017e 0x9540108dc701ae 0x1d8442e86ee8043)))) (q (q (q (w 0xb5c43687730eb2 0xb3412a82d90cee 0x8406b825509fe 0x4ec69840219b8e) (w 0x1c1434486fe837f 0x8ac02780690e02 0x150a0efc6a70016 0x234c0188501074a)) (q (w 0x1c82018c18b0696 0x15a4018821903be 0x50425d8cc10b52 0x92c12a8233037e) (w 0x840018289017e 0x6ac33d4031850e 0xc42898b1e837f 0xc6144825508f6))) (q (q (w 0x11e41b08a111a91 0x6c431b84f511b2 0xa1c01082550062 0x77e51580da8063) (w 0x6fc22586910d3d 0x95401880210512 0x3352018c24b050e 0x2c3a787710ae2)) (q (w 0x346c18b89e2859b 0xd7a1a5c5a1084e 0x16b42d481df1622 0x1a4c0e281410306) (w 0x94c12a84690cd2 0xa1c01080030496 0x30ac171814486bf 0x7140a08183042e))))) (q (q (q (q (w 0x92c143803104aa 0xa2401081ab03c6 0x18cc027414586be 0x51605f814500c6) (w 0x306c205849308f1 0xa2412a8af71026 0xc06d81450042 0x8639082530042)) (q (w 0x5163c08d870ecd 0x1ec3b78d870ec1 0x8405f86aa86bf 0x102c24f43698062) (w 0xcb62e3832d074b 0xf4e3c581f90ead 0x1d3a269c46901b5 0x2c63485fd0ade))) (q (q (w 0x2fc1b482d90ee2 0x3162010c0310042 0x1dc2018cc69108a 0x40c436436997ce) (w 0x7e464241038216 0x13fe3af875d0eb6 0x14ce2e381b11629 0x112e147844b02d1)) (q (w 0x15be15784bb1855 0xa4c319c6db0e9d 0x112c156800b0c6f 0x92c01080030ade) (w 0x26dc3a7444b84aa 0x1bf442e89988cd3 0x109c23485c50c0e 0x2c5b985890b56)))) (q (q (q (w 0x30ac0e584b90a7e 0x80c14282d50426 0x6ac51281bf01c2 0x92c12a856f0896) (w 0x25fa0dfc5c70042 0x38408f880702be 0x8412582550356 0x92c618828e81c3)) (q (w 0x3084671411f8042 0x95408f82850897 0x1b14166411f8042 0x7e400585898fbe) (w 0x1ec0a2467b80f6 0x11a4436867b1a72 0x51469384fe828b 0x1d3c30387210016))) (q (q (w 0x12843d685c50d7e 0x95461580210016 0x122c29982d50496 0x95414281691856) (w 0xb7c09d80030496 0x3860df80e1023e 0xa3c15684610c6d 0x38601081bf01c2)) (q (w 0xa3a08fc48b1855 0x504157856f0896 0x516010824b04aa 0x37040dfc4690951) (w 0x50410a8adc8897 0x1c82125c24b0b8e 0xb2c16b824b0896 0xb645cc82d504aa)))))) (q (q (q (q (q (w 0x112e0d68dd28497 0xb5416c81450495 0x118616987248497 0x63401680631a05) (w 0x4c41898c0900c2 0xb5c21380db0de6 0x25642d484010af2 0x4f40be81771856)) (q (w 0x266c2a6872117e2 0x118414680bf0286 0xab41258b9b05aa 0x1ec68144a985b2) (w 0xb645cc87ca89ff 0xa2c16a84a908c2 0x35ba125c24b051a 0x92e12582ab054e))) (q (q (w 0x12a62e38a03002d 0x8540a882ab16d5 0x18de5cc87ce8adf 0x8dc0f381c317ad) (w 0x14fc37887708387 0x18c6b885eb179a 0x72c45787770e26 0xab417582e9061a)) (q (w 0x92c3a0820f0b8e 0x22bc0318db0846f 0x1d042e382e90e26 0x19ee11b884b0496) (w 0x1d62344c2e90e25 0x70a348c4691012 0x70e107813f0b8e 0x11a43ac83891011)))) (q (q (q (w 0x8dc33d81c300c6 0x92c3e287408d27 0x123c3b081c300c6 0x70e11b867b0d26) (w 0x11dc21c8aab1551 0x8de2e38d7306ee 0x1adc2438d810d45 0x634484467b8eda)) (q (w 0x1dcc23c867b09be 0x1d640758321046e 0x1c4c3a085c708d2 0x1db4678814305ca) (w 0x9b414680bf183e 0x92c2b78141054e 0x100423542378386 0x74c6e0467b933a))) (q (q (w 0x8dc3b0867b1732 0x9d43bb8713051a 0x1d0417382e504da 0x92c2b78141054e) (w 0xb9409842378386 0x19ee0e1856f0282 0x2e6409984171339 0x19ac3ac89330642)) (q (w 0x6340f3807d0012 0x24b42ff87ff058e 0x1c4c13a876d01d6 0x4bc1738d0116d2) (w 0x1d042e3867b0436 0x15bc0a082a70496 0x2dea099c0bf0386 0x2dc43b687751942))))) (q (q (q (q (w 0x7b46788275060a 0x376418687770ee2 0x8dc27381cd05ce 0x70c2b78141054e) (w 0x4cc136828c846f 0x15bc0a082a7046e 0x109c4ac41338386 0x143c0be8313062e)) (q (w 0x36c0558d0b0516 0x143a06dc2ad0b8e 0x15e4213831310d2 0x5f44ac85a9184a) (w 0x5042e380db051e 0x1a444940db855a 0x70e3b787410dfa 0x16a461285571ace))) (q (q (w 0xa3c119814302fa 0x92c09987211082 0x1d2437e4237855a 0x342c287c677060b) (w 0x360c2e380db046e 0xab412582f70282 0x143e287828e81b7 0x360c06d81571a16)) (q (w 0x50412585c705ee 0x8a428740db855a 0x50406d8177044e 0x360c18240db855a) (w 0x1004660867705ee 0x89e12580db0282 0x1bf40c68791189d 0x2fac3a087710ec2)))) (q (q (q (w 0x4cc39085c70a12 0x360c11b86dd0496 0x16a4612855705ee 0x2104147817d02ee) (w 0x171c06d8469044e 0x36e15681410496 0x35ec0bb8119175d 0x36fc4008da88233)) (q (w 0x1d043ac87130ec2 0x156c47b84d50882 0x346c25f834b120e 0x15dc62386f31b16) (w 0xa3c5d782330802 0x1a9c1768d571736 0x36c156824b0282 0x184043802c844f))) (q (q (w 0xbb418686f30262 0x355c2138313055a 0x1b3a016c1330496 0x65466385211632) (w 0x1dbc36486b70a9e 0x1d043b8876d0ee6 0x8cc12581330e42 0x1a9c016884100c3)) (q (w 0xb612582ad1af6 0xb4200806111d1 0x16042de8d911ace 0x55c5b88da30ad2) (w 0x355c6bd8119044e 0x4cc0a080db0d4e 0x1c4a016c2ad0496 0x1ec06382e901ce))))))) (q (q (q (q (q (q (w 0x4cc39084690eb2 0x1912030c24b0e82 0x1d8407e82c51496 0x4cc390874100c2) (w 0x20f408f40618496 0x1ffc374876f1ace 0x72c075892d0bfe 0xba438982eb0382)) (q (w 0x257412587410e42 0x2fc14581330276 0xb40308233051a 0x36c4389402d855a) (w 0x18c2030c07b0e82 0x1d0403d86910fa2 0x34fc14640db8e42 0x212c06d4119817e))) (q (q (w 0x36e1258133005a 0x47e06f84751271 0x504113c3890b89 0x36c548876f023e) (w 0x349c303807b0e82 0x4cc1258721005a 0x365208fc4690eb2 0x349c303811f044e)) (q (w 0x11a43ac8ba7023a 0x4cc390802d00f6 0x89e24787ce823f 0xa2c3b7817d16a1) (w 0xb141638233032a 0x36540a08a05112e 0x3f406d822d044e 0x33d42ff87ff0bd6)))) (q (q (q (w 0x1d04016811f0ec2 0x8de12581330e42 0x38c09882ed0c6d 0x33d42f580db0282) (w 0x8dc3a0811f0ec2 0x92c0998721005a 0x1d8467a85eb044e 0x1d04390802d023e)) (q (w 0x33d206dc1330496 0x1d843b7807b1522 0x4cc12587210e82 0x36a071c0db054e) (w 0x4f4556411f85ce 0x89c643842e844f 0x1d02113c2a7027a 0x1d84099824b1582))) (q (q (w 0x36c13a82271732 0x38e071811f0266 0x3752113c27501b5 0x8de09980e308d2) (w 0x321c4ce84170239 0x11a415382271732 0x38e11b80db01c6 0x38a11bc3650e81)) (q (w 0x36c390807b05ce 0xb9c33b40e38266 0x1d42153c0e301b6 0x14941e981f909d2) (w 0x2fba182c00b0a56 0xd2e28d8823182a 0x321a1b2c2110e41 0x28e21c4c2a90af6))))) (q (q (q (q (w 0xaa4127857b009a 0xfa44348426809b 0xf4e2898c871a92 0x2fea217c2d90a99) (w 0xa3c14682d502a2 0x5040a8869a891f 0x1dc43c88620897f 0x1fd40e282f289ab)) (q (w 0x2e6c1568ba1061a 0x143e2a8892c8a13 0x328c1e78b6f1735 0x344c0a04521849e) (w 0x2e64028454d92ba 0x46608c89328aa3 0x123c01084610515 0xa3a230c2ad05aa))) (q (q (w 0xab45cd80218042 0x156e00d8d8e891f 0x30e22b7c1c10151 0x242a2c0c8ef0382) (w 0x2a4056856f036a 0x160414840a9800e 0x46a0dac255051a 0x6d45bb80290922)) (q (w 0x95400280a90522 0x245c1f28a1a8153 0x21dc48b44919432 0x15022b7c8251432) (w 0xa8c3c145818a2a 0x86010828a8c43 0x822c0c4bb0b01 0x10fa31bc157055e)))) (q (q (q (w 0x365c23b44d389a6 0x1582335caf1078e 0x2a33dc57d078a 0x14542cf42a7854e) (w 0x88623482208b3f 0x369a348c5770ab9 0x115450c46938a26 0xf2600283c88d57)) (q (w 0x2a362c5d518b9 0x146c56446c78f5e 0x112e0e5844a8d93 0x28b2284c42f0a11) (w 0xacc68546cd86ba 0xb266d582c88dc7 0x136a2f7c5cd0bdd 0xc545b044db8a2a))) (q (q (w 0x17562ea864e8ddf 0xc02327ca950ec1 0x192c37cc2fb0016 0x256237fc12b0bfa) (w 0xabc147849b0806 0x79a24dc4b702b2 0x1b8a380c1ad0a32 0x174443c46e38276)) (q (w 0x1c0e28889dc8ba3 0x339a22ec5cb08b9 0x1c2f945cb8552 0xe9e1d386ee8be7) (w 0x35aa377c5131145 0x1e7409447058b9a 0x31e2034c06903ee 0x155420647078216)))))) (q (q (q (q (q (w 0x133c35681d8881b 0x163c2c882508d5b 0x170c1eb84e7001e 0x1dbc2488a1b0d6e) (w 0x1d643b683210a3e 0x3e3b98b990d56 0x134c2a18351129d 0xa3407484bd02ae)) (q (w 0xc2416381410516 0x17b436382eb060e 0x94633f87f30d06 0x17b442980e9058d) (w 0x241fc868304a2 0xa2c14680bf02ae 0x16f417583070282 0xc841d586c70ab2))) (q (q (w 0xfca128c9a70eda 0xb0c3228681174e 0x8dc128855f0466 0x3c50089d715ea) (w 0x1db419083ab0e82 0x2e644af84770eb2 0x1912007c9a700a2 0x1c4c07982c712ea)) (q (w 0xb641768741046e 0x15444af8af50e42 0xd3a128c76101c6 0xff4204852f02f6) (w 0x17243fa84bd0b0e 0x3c2b783c11746 0xb644d386ab122e 0xbac0a086c7060e)))) (q (q (q (w 0x5ee153884b05ce 0x275c08683c7001d 0xb644d3847702f6 0x257c153884b05da) (w 0x142007c2a71096 0x3e007811f823e 0x92c06d82e51af9 0x3c5cc855108d2)) (q (w 0x24fc2ff8c42801f 0x3cc6e0807b049e 0x1c4c3bb87410ec2 0x4cc39082e510da) (w 0x2e642a8824b01b6 0x47c128884a82f7 0x2bd2007c00f02f6 0x212c08f417b81c6))) (q (q (w 0x47c0df8462823f 0x36c099872105ca 0x1dd4007884b00a2 0x38c1738550823f) (w 0xb642a841bf823e 0x2142128c11f01c6 0x47c0718551037e 0x1d846258dac837f)) (q (w 0xd540138482869f 0xb1c1c9846f01e2 0x232c33780bf0ee6 0xa342af87ff0bee) (w 0x8cc30e861f0c46 0x50c03681c303b2 0xd1c514818b0dfa 0x209425e85430732))))) (q (q (q (q (w 0x16fc389834f08a2 0xaac11482ed0222 0x11dc11b876f037e 0x1c84128895f0e82) (w 0x15444d3876d02f6 0x111408f80e300a2 0x2fb2007c775001e 0x1c82013c4350a96)) (q (w 0x146031807b0f72 0xa3414580bf0c5d 0x47e2e6877681e3 0x172c0a0417b85d6) (w 0x105c6aa8bb8837f 0x6fc09e82d9023a 0x11f41f6800f055a 0x1c8208ec17b023e))) (q (q (w 0x5040eb817b82a2 0x311c06f41bf8286 0x37e00782ad096e 0xb9c0a0876d05b2) (w 0x1ddc175811d023e 0xc8c442411d8b9a 0x8ec1218035090a 0x1dcc00485230376)) (q (w 0x368c00f8143037e 0x3074146828b0eda 0x504119816f01be 0xb9c17582c5058e) (w 0x1d0433b800f055a 0x180c3ff88cb101a 0x35c407585ff0c02 0x47435287410eb2)))) (q (q (q (w 0x47613a899c806b 0xa408fc849051d 0x1bf469481dd02a2 0x1d6403d806b0e42) (w 0x29c4031800f055a 0x6fe2e6877705d6 0x70e23b8d8b03b9 0x86c1738b690282)) (q (w 0x1ac39086fd15ee 0x8de00782ad00f6 0x3c15680df0385 0xbac15382368387) (w 0x17340df83ed0eee 0x8de16c8776837f 0xd62e68035037e 0x7740a8811f0385))) (q (q (w 0x2bdc0a080df08ee 0x37e00782ad05d6 0x1c4a01ac0350ee1 0xd433b811f85da) (w 0x185c11c85dc806b 0xb1401f819d143e 0x81c10084e9058e 0x1ffc4358b350a4a)) (q (w 0x262c2ff86030646 0x1b041d089991392 0x2a605485c8807f 0x67637e8791161d) (w 0xbb401a80610e41 0xb6401680df05b2 0x1a22030c00f05ce 0x25fc531874103a6))))))))) (q (q (q (q (q (q (q (q (w 0x1843bb813f0276 0x37e00782ad006a 0xab44ae82f319c5 0xbda0dfc061001e) (w 0x2405487411bce 0x55c4bf802d061a 0x37c0df813d02ee 0xd4030800f055a)) (q (w 0x11dc26c8ae08153 0x25b44eb85c9051a 0x55c4bf800904ae 0x2dc40308227027a) (w 0x1c4a06fc00f055a 0x1ffc0ce812f083a 0x23cc62b893b101a 0x8cc1a48741033b))) (q (q (w 0x1d8406f895d037e 0x3c15681430152 0x18439087770ee2 0x3c1568d9f006a) (w 0x1422054c0350e42 0x1dbc04686fd025e 0x1c4c172802d12e6 0x1d0405f807b01ce)) (q (w 0x2e6c247828f0466 0x1ddc3b8800f055a 0x37e05480610e42 0x9343a0819d0281) (w 0x1ddc3b8823304a6 0x50c03080350e42 0xa32073c00f055a 0x58c00480e717ee)))) (q (q (q (w 0x1c8405480df02b2 0x2a601a800f055a 0x37e054813315ed 0x9bc34384990b51) (w 0x1841568daf03ba 0x2e6c0548133169e 0x2ca2073c00f091e 0xab45ec80df105a)) (q (w 0x2d3c0738521091e 0x2400780a90266 0xab45cd828f0156 0xab464040df801e) (w 0x37c0ae8009001e 0x2a40998b4f08ee 0x67613a8b7081cf 0x4cc5a780e712fe))) (q (q (w 0xab403080df0152 0x2a40998af7001e 0x37e3368dc48153 0x1245158b7d1625) (w 0x2e741b1822101e2 0x30dc25087610b52 0x2bdc39087910c4a 0x2a401a800f055a)) (q (w 0x1bf4035877117ce 0x2fc3588be881cf 0xab46d7813d10ce 0x3c60308035001e) (w 0x3a407e8c530ec1 0x1843bb84a1007e 0x1dc403580df0eb2 0x3f44e2403f806a))))) (q (q (q (q (w 0x10ea0dfc7611896 0x23144678289105a 0x6fc1e3804915e2 0x1c8401f8b9d1456) (w 0x39c23b876f011a 0x37c3ac80f10a42 0x1d043b68be700d6 0x3c3b887770dfa)) (q (w 0x2a40018061006a 0x267420086f2807f 0x4cc29082751132 0xc007803f01b6) (w 0x46a01fc0a9000e 0x1ec4bf84d5017e 0xc030872104ea 0x845b881430152))) (q (q (w 0x12600782ad007e 0x5440a082db0261 0x84217804905aa 0xfe00782ad007e) (w 0x42c2ff83a30ec1 0x2fc49b8c6901d2 0x5142e4811b0a3a 0x4ec3bb871312fe)) (q (w 0xd43908169027a 0x84054800300c2 0x10bc097824b055a 0x2fca024c03f001e) (w 0xab4010804902a2 0x88442c4049801e 0xd0c38e87c1084e 0x14e45ce87fd0126)))) (q (q (q (w 0x5042bc81e100aa 0x54413a8daf1042 0x124001806116e2 0xc3409780a900fa) (w 0xfc00782ad0436 0x78c0d182f680ab 0xc34097805519e2 0x3c156821b00fa)) (q (w 0x12401f80a900c2 0x4bc287871280ab 0xa3c2848233017e 0x1d0400782ad1736) (w 0x4ec6c182f6811b 0x1540468169027a 0x184007803f0092 0x23201fc0a90006))) (q (q (w 0x25ca024c00f091e 0x1e440458cf1005a 0x1c843b887770092 0x3c247803f00c2) (w 0xb40998b4e805b 0x100408e402d807e 0xa34379897301b6 0x17fc3ff841d0466)) (q (w 0x1c4c3a0807b1ae2 0xab40548159159e 0xb40af8721001e 0x151c1334049807e) (w 0x230c2da80ef089a 0x209c3748cdb1182 0x334a02ac7ff116a 0x1dbc0ca80550c3a)))))) (q (q (q (q (q (w 0x2b3c389804908ae 0x3c2c682770e82 0x1ddc3b881590286 0xfc016815f0e42) (w 0x2fca01ac061006a 0xd401f802d02b2 0x14343a18542805b 0xab41898c13142e)) (q (w 0xd6007802d0d4e 0x7b44388d991479 0xd421383fd18ce 0xb2431385a907d2) (w 0x38c4af8c0d039a 0xa3405f80210286 0xb435382d5028a 0x3a01fc00f055a))) (q (q (w 0xfc390404988c2 0x344c637403f8092 0x1564af802c8093 0xd423b8d9d084d) (w 0x1534612813b0616 0x16a45ce83b907d2 0x1a9c146801f0c4e 0x7e00782ad005a)) (q (w 0x1d0401ac07b1125 0x73400f82330ede 0x38c02a803f0286 0x38c4af401f805a) (w 0x100c4fa4055805a 0x33fc2898dab0712 0x3c156828d0e86 0xb411182290282)))) (q (q (q (w 0x1db435b848280c3 0x2fa43b98c870942 0x18414482f304de 0x75c30f88cb00aa) (w 0x73415686fd00da 0x50411681ed0286 0x7c01682230452 0x17ac634401f801e)) (q (w 0x8cc66d80558c8a 0xab414780bf1736 0x7c007803f0e82 0x373c01680e30cb6) (w 0x122007c02d01c6 0x154162401f8a26 0xb468386f6805b 0x35440b4828f017e))) (q (q (w 0x11a409a812101d2 0x1d3c4ae82330016 0x1bf2016c721001e 0x28a4373803f83ee) (w 0x14fc00585790e9e 0x98439081cb038a 0x3c689813b027e 0x157455e8b2e8093)) (q (w 0x1d64375876c80ab 0x11dc27087c10846 0x3c005805508da 0x192c01f830080ab) (w 0x336c3b7403f8c7a 0x172201fc03f0e82 0x14fc25081c100aa 0x4fc13081cb038a))))) (q (q (q (q (w 0x1242d58d130276 0x1adc21940498972 0x2c02ac76d0ee6 0x298c0108143001e) (w 0x11e435d813b1a26 0x4ec09f804914c6 0x1dba024c4a11a26 0x3c0058741198e)) (q (w 0x25741198a630e42 0x1242888d130276 0x840a1805480c3 0x124288806104c2) (w 0x4fc007800b0942 0x1d3a024cd130276 0x3c0058a29007e 0x16b41f485430466))) (q (q (w 0x72c0e2853d0a22 0x298c4ae85a90e42 0x344c09f80491856 0x5c34a403f8276) (w 0x12e42dd882516be 0x184462388f711ea 0xfc17082610aee 0x344c0e2813b027e)) (q (w 0x2ccc3b6403f8396 0xfec3ac87cf0cde 0x1f0427084770aba 0x704689800f0016) (w 0x2bd429e85a10732 0x72c0e285150a7e 0x158403e8d688093 0x14fc02483e116e6)))) (q (q (q (w 0x145429e85a100c6 0x1bf2024c1cb038a 0x5740244055837e 0xfc0e086d3167e) (w 0x28a40404049838a 0x22e144856680c3 0x5742d5857900c1 0x22e0458410811b)) (q (w 0x2bd404584071755 0x3c027408b8b56 0x11045d2828d017e 0x1b640458af508d6) (w 0x1f94023831908ee 0x15e43f1808d0fe2 0x27e468980490b56 0x1b4c0318b3f02ba))) (q (q (w 0xfc28a853f0382 0x22024c1c50396 0x12412a8c09182a 0x70459f815d0a2a) (w 0x17a01fc03f038a 0x2bf41634049826a 0x13e09485ff0ffe 0x2c3b28dc30e99)) (q (w 0x22c07e804e8117 0x376c2b0408b80f6 0x24e2bc8de0811b 0x192c16386c51ae9) (w 0x310c2ff85fd0ffe 0x13a054c7411882 0x11a443683eb1882 0x36e2f5831e809f))))))) (q (q (q (q (q (q (w 0x11a443683eb1886 0x184431040df801e 0xbfc20081950526 0x1d3c1538653058e) (w 0x17ac3ff864b001e 0x310462185ff0bfa 0x1c8406f84690e82 0x159c5b4847681bf)) (q (w 0x8cc20381ed0526 0xb14329830105fe 0x1ffc325874f054e 0x310c2ff85fd0bd6) (w 0x11a400787411882 0xa8c3b440e381be 0x24fc23b84e71702 0x8cc54485b903da))) (q (q (w 0xb143c2830105fe 0x1ffc41f88270c96 0x310462185ff0bfa 0x39e17d800b07d6) (w 0x21b43a7800f0c9d 0x21b407380ef87d6 0x2d6c450809481cf 0x50425986c881e3)) (q (w 0x31cc5e2411d96da 0x6942258b4908be 0x11d408e81411b96 0x4ce324853c823b) (w 0x14043ed896b0631 0xc9c1958bcb008a 0x213c0aa853d0616 0x5162e384b30432)))) (q (q (q (w 0x14ea0e1c53316b5 0x13dc0b8853f1ada 0x74208417186fe 0x207458d81d883a7) (w 0x31439741dd8b8a 0x77603d81dc83c3 0x1a5c3ba4201831a 0x2e6411982078e62)) (q (w 0x8864d089ff1502 0x2e643b08c950e81 0x2a041108255044f 0x27fc23489a10466) (w 0x1c8403d80de8443 0xbec23480ee8473 0xc9c545841081df 0x171c28583190ab2))) (q (q (w 0x168420842438952 0x60c56a424b8aba 0x22543a7424d8d92 0x17f432582d50016) (w 0x504101885d024e 0x95439880c508d2 0x1eec0d5824c84a3 0xa6413f86390bd6)) (q (w 0x3141288a450eea 0x95411987310012 0xb543a7424d84b2 0x18042f3827b052a) (w 0x50439880c50ba6 0xcac24f814302b6 0x9340b087210b8e 0x117a0adc23304aa))))) (q (q (q (q (w 0x5862e3889f034e 0x1dbc38282df10d9 0x5843b087770ee2 0x3a4170858b095e) (w 0x127c0be81411682 0x157c2028569092a 0x11a42e3815b0ace 0x704177415b8442)) (q (w 0x25241ce865882c3 0x1a2c43588ab0a4a 0x312c3828435088e 0x3f40b084570ede) (w 0x1d843a087770ee2 0x12bc18c867706da 0x11a42a289f71076 0xeac0ad847d0442))) (q (q (w 0x504250855f0ad2 0x101424f849502fa 0x1520b0c5c70ace 0x1efc39c83991452) (w 0x24ea126c5c70626 0xc6441f84b11096 0x3f4625824d086a 0x12543b087410ede)) (q (w 0x12540be81410b8e 0xeac20285c7093e 0x13f46b3424d88d2 0x5845e2824d023a) (w 0x125424f817d0282 0x11a42e38567080a 0x20f208ec15b0442 0x1d1a0b0c1a90396)))) (q (q (q (w 0x9363b38781053e 0x14fc514808b0ded 0x203c0fc81f7049a 0xa9c0e281cb00f6) (w 0x8840b0874f0286 0x5640a081630012 0x3c24f815f0e42 0x47420283cb04b6)) (q (w 0x22e2e3846902b6 0x13f426282890485 0x4ec2e385030a0e 0x20f4405823882c3) (w 0x58417881c1038a 0xa3a0b0c5c70aee 0x125c24f85a30816 0x12342d641f78b8e))) (q (q (w 0x92c24a424387fe 0xa2414282430497 0x7de2ae85c703ee 0x35740ac83a5051d) (w 0x7dc2c581610282 0x4740ad82210b8e 0x81a0b0c08b0aba 0x245462141f79096)) (q (w 0x12cc0fb424d9882 0x125c2bb82330282 0x1ec38b874084a7 0x7040e281e50e42) (w 0x4ec17884c502e2 0xc642bb823304a6 0x88423485c71412 0x157408e815b02c2)))))) (q (q (q (q (q (w 0x18445742538116 0x1860a081650e72 0x140403084b31a89 0x94c0fb86b90632) (w 0x8cc11085c70aee 0x2bbc00380050aba 0x4740ad808b02c2 0x7de2e3824a80c3)) (q (w 0xba4031886d01dd 0x92e23485c7115e 0x1c12129c64f0e81 0x1d143a3870d01da) (w 0xad2076c73f0e96 0x117a125c1650496 0x594121824b034a 0x21b4129416588d2))) (q (q (w 0x16c1c5808f0242 0x171c5ba888f0102 0x16e234836b0952 0x3b4387807b0151) (w 0x1ec07740a990da 0x2a6234886d0152 0x181c35f83050bf5 0x1ec1ca86710cce)) (q (w 0x4d40e280970732 0x2a402e812105d2 0x16c39080870066 0x70422f40338952) (w 0x125c25084af0066 0xc640fb831b02ca 0x261c52289f70282 0x2ddc05380ab00c2)))) (q (q (q (w 0x5845778005000e 0x474045855d0ad2 0x88423485c702b6 0x1cc46dc87408067) (w 0x186234805b8ec2 0x6941f840878cee 0x70c043408b8282 0x171c045408788d2)) (q (w 0x19dc01982008117 0x14cc02d40978e42 0x11a404380971596 0x18dc0a040878cee) (w 0x244ad81a7012f 0x14cc12a89311596 0x2a600782f4814f 0xcc0438c7b014e))) (q (q (w 0x2c540e084690442 0x16cc3bb40a78b8e 0x3be33b85ff104e 0x4766218a070251) (w 0x11a40e1838105e9 0x21e043800f014e 0x24c400486370b15 0x2c0ee40a798f6)) (q (w 0x63439080330dc6 0x88456581b3014e 0x5c44c884f90282 0x48623480870b8e) (w 0x56e1e582590acd 0x29c0908b9903b9 0x88456581b3031a 0x264427c81410066))))) (q (q (q (q (w 0x1c8423485c702e2 0x1b8c17a40a7810e 0x13e40a08ccb0b16 0x171c04381711322) (w 0x11a405381b10442 0x13e405381b10152 0x11a42e381711322 0x24dc17a4121810e)) (q (w 0x264427c889f001e 0x171c043846902e2 0x21744c44161814e 0x2f1415b825b05ae) (w 0x26220b2c07b08d2 0xb440e4812d1882 0x5943718d0f026a 0xe6429b83470316))) (q (q (w 0x10141d3807b005e 0x1c8425483ab07f6 0x12f400380bd113e 0x13e40a082210632) (w 0x21c23481711322 0x171c09084e506a2 0xc019816102da 0x5fc42f402f814e)) (q (w 0x261c51585ad0822 0x12f40b080d9005e 0x29c00180070632 0x13e40a080330442) (w 0x21c2e381711322 0x2c02d402f88d2 0x332c2c586e3014f 0x50401780f10442)))) (q (q (q (w 0x21c0b8899109f2 0x89a06cc5c708d2 0x1b7401181218466 0x3640a880f10b3e) (w 0x13e40a0802f0432 0x21c23481711322 0x5dc5c340238b8e 0x2ed4017c2af1982)) (q (w 0x5dc4b440878b8e 0x3645ca887081b3 0x171c0438987080e 0x21ac16640878276) (w 0x16b42508c690c06 0x10042038721130e 0x287414784bf017e 0x21c09d800f0b8e))) (q (q (w 0x2f12043c2210046 0xabc5fa80f18242 0x242c203811a8243 0xcc0ab81510152) (w 0x87c48540a98276 0x16b40c180868237 0x101c2b38987050e 0x21e05482210802)) (q (w 0x2a40438121051d 0x115c2da408788d2 0x44c3268ae3104e 0x1dc2054c7710d8a) (w 0x2a43a7411399da 0x2a6153800f0046 0x1140f4801d0011 0x169420880a90e42)))))))) (q (q (q (q (q (w 0x171c2ae89870ad2 0xa4c08d8c7b0442 0x124071401d851e 0x2408a806300fe) (w 0x11a42e3804503d2 0x1622024c00f0952 0x3c03d877103f2 0x2f402487210e9e)) (q (w 0x169c47184a10626 0xa9c01180330442 0x2e941fd800f18f6 0xaf4148811b003a) (w 0x761478087001e 0x13a024c1c103c9 0x12a409a807b0392 0x37417f404f801e))) (q (q (w 0x1ec06f81c901d2 0x1c843a78225026a 0x50415e80bd0092 0x88425485c7003a) (w 0x3c63d82a70046 0xa3c149811b010e 0x10e0218114803b 0x7604388cd0039)) (q (w 0x17409a811500bd 0x1dc202bc05900ae 0x18c37f805983f2 0xb457680530e9e) (w 0x13040f283450e42 0x15c01f81c50382 0x11a401984a90b8e 0x2f405f811b001e)))) (q (q (q (w 0xd34043814118f6 0x10042b382870b5a 0x35c1108407130e 0x68c0f5401d803a) (w 0x38c031802d911e 0x46c0a0801d0472 0x7604380230b8e 0xfe14484070acd)) (q (w 0x1c3c62089b10605 0x1b4c0f380ed03da 0x3c0ae80090346 0xeac2b482930472) (w 0x159c2af828d0282 0x21c63d82a70b8e 0x11a4436801d007e 0x14e01180e300c6))) (q (q (w 0xfec5d285ab044d 0x15e142823308d2 0x7b43878c4110f9 0x2f7436981e701da) (w 0x15a4628800f02ba 0x8cc02b855d0282 0x171c071806300a6 0x21c63d82a70046)) (q (w 0x14e234886d003a 0x10e0e48043115d 0x4d4457807d0011 0x10e007815d0086) (w 0x1ec3b881f9101d 0x1d3c6a8804f044a 0x504021872102d2 0xcc25484690b8e))))) (w 0x21c00782a70046 0x2f4029801d0286 0x11a40788c7b0442 0x87))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(5,1572993),(6,38689574096640875436392466),(7,1581239),(11,133605495619799),(12,1080966727188471920),(14,623995230382305989514925342886),(15,9298280541963484070064),(16,1121499123901980838),(17,76171292811811633061617844),(18,9187577560622870315190),(19,7343088965789655503639749220188186),(20,16040878255),(21,5679728347962234942314914181677062),(22,71939720181062681534709902),(23,75264524606075120815317161),(24,40686628233238),(25,8966158075596545646772),(26,481917599077490726),(28,101716906614955),(31,73450582474330965766627479),(32,571983612963129092403693576218),(33,623995230382305989515126694068),(34,1071953480082833547),(36,1071953480082890918),(38,9187573047676252905653),(40,1071985915743019023),(42,981863890785271867),(44,131945757810735),(45,119859251167360),(48,1004420926887346304),(52,576496489585655825),(55,222654258888719),(57,391857152744415249),(60,1288149352678916118),(65,4612194984015327617050),(66,1657393389933232205),(67,623995230382305989514925342889),(69,581901339926824181354634535080),(70,9003105598140916899991),(72,27716173838),(73,75264598429080764441837767),(74,1058448728514699406),(75,9187320822455069933703),(76,1080983769819512859),(82,75264635318068610969821394),(83,119859653853366),(90,17833685210871661313736710),(91,30790016950310),(92,12765664862997775466522),(108,100617193595030),(109,2351296),(112,76171514118675878886400139),(114,138555110105300),(115,623995230935757852971581538318),(119,10589566137364560838748),(127,119859653820572),(128,102814874558598),(129,1135009920837574749),(130,8966104026352293486731),(131,8080516178031825715357),(134,67103500542408130997485714),(136,15906717917),(137,16106659887),(139,157236270129181),(140,828762945340530714),(142,1288149352678916110),(143,16980123676),(146,166577756618766),(153,4888650044971704627210636840263849),(155,3947895998188907462682),(156,222104838832168),(162,601711705507443275628719497385),(169,1071953479747092526),(173,1094498968694907027),(184,72846562340430665400033460),(189,100616656707630),(192,75264635367608206870896850),(196,1121528812863496361),(203,9187482952041386860713),(205,17531121683048928624328710),(206,9187559539074112331943),(218,1094477526070411414),(223,981843548008046609),(227,1071985917487882413),(232,130845172359183),(233,7969961829221199372423),(234,28789915670),(239,9187455941986816770182),(240,119858981978135),(253,71939019191277631579668631),(254,1121515068766822581),(257,102816418168989),(259,136351656706098),(261,33851841631294956146851856),(272,1094498969232007381),(279,1121529364297031849),(280,8781708621217057087630),(283,12953542780),(284,601709589481358502468903092380),(288,8781695141208056717351),(292,34456525915544701768949770),(294,981870484633501710),(296,73450471757822333126336680),(303,1089987120515678387),(316,1378133375638200343),(335,58829979476015),(338,869295894897623197),(339,14966775937),(347,136352328261814),(349,3449203),(382,9150638968851158327395),(389,9298244509318174343337),(392,1932092074401251350),(399,3506368),(404,8781690634857973473415),(406,8523413698176286384262),(408,129667846083137943130816526),(411,616563963369134864528970277043),(412,69520097636370898410143791),(415,75264524673627467636285613),(416,7416487435123968778406),(421,4685776416824698670783515229126811),(425,3357685765020355543046),(428,1071983718934585510),(431,1053962165746524186),(434,97318390079534),(436,16107307089),(440,576524531696025650),(442,183624683593798),(443,16309174453),(447,1071985919098724522),(450,435806883542358030672054009992),(451,75264192524140601371189414),(452,9187573055923462529205),(456,1085496717980950733),(467,72845750544066088493457553),(470,27506272503542194532073478),(472,576520133112717354),(473,1085494517749383337),(474,3473536),(484,1035948325248360595),(487,1121529913448865973),(488,8966135553199758000274),(489,9187564043225508806832),(490,68727262290027),(497,1121529912375287977),(499,42041886288400677170076260665316991146),(504,71939572589096243238879400),(518,74055672591455035493900486),(522,3408064),(526,172627285393437),(536,8966085996559346221191),(539,9335174031210683580598),(551,3431499767861029175324),(553,121510733349021),(557,8892402627796895400081),(558,563016481593196636),(562,1094477526070509718),(569,8966158069546815512711),(580,12550733981),(585,1121523314097250473),(589,1121523315976364201),(596,133605629862103),(597,4722929492202868973616),(607,589330187723301519778324537516),(609,5111781311226268831380319266767016),(621,72846377850447738093035690),(625,6899915547366716153995),(630,1121523315976298665),(631,73450729886136926427553966),(632,33853944816841031007174696),(633,307042983687456023622700843014),(639,25841342136342),(642,75264524673627467636146349),(660,563012083009585200),(662,12885434424),(664,16443080872),(666,76473708761184222754242733),(685,1094477526070321287),(689,770141927713751054),(696,138554573144173),(697,297140974715081595626671513649),(704,9187564030578574876841),(705,532528),(706,891425033308082321392344514600),(714,1139543212648169641),(717,73450730043780507719344328),(718,576527280542253112),(727,576496490122706958),(731,216198623187353617),(738,3539072),(743,136352328237184),(744,544997684231733304),(745,19193585711),(746,1441278886633414721),(747,213856219643910),(748,13651153631026661179442),(749,216055242899462),(750,218254266155014),(751,213308745809960),(752,222652312666118),(753,224851335921670),(754,224853617901608),(755,3449143),(756,139100301885597),(757,3514655),(758,3547451),(759,4612194984015327617106),(761,73451025178174335816687755),(764,3514649),(766,3383583),(770,8590147598),(771,3547423),(772,626472924366146531820909822121),(773,218256548134952),(774,3187043),(775,3186983),(776,1139547611231617208),(777,3186987),(778,3318099),(781,4722659243236857823246),(789,3186995),(792,157244792987695),(793,12885950520),(794,31131869222130632009891854),(797,3547447),(799,70372704010266),(803,68727597850716),(807,1053962171786690619),(808,2176968032516785356826),(809,129361814882706616601763866),(810,3547457),(811,576491542320398358),(814,1139547611231568050),(815,4722776358269995270214),(816,224306009833544),(817,4722848424660730306640),(820,105561706659888),(821,601709589444483044662576472214),(823,3514703),(825,34457559077345613054541842),(827,16913399937),(828,186368428949510),(829,1139544311086096562),(830,3449175),(832,3514711),(834,8892402629997260972201),(838,3514715),(840,1139547611231699154),(841,9298244509318174482601),(844,4722848400468722704410),(845,71939720181063231424790694),(846,1711489362825191531),(847,12886327447),(850,131954348875905),(851,139104932995265),(854,32644945066118975328665614),(857,2974031),(859,128658296430691),(860,1085494518957662409),(862,1558304301049856059),(865,1053912687723634714),(866,175929444278319),(870,76473229078273864857125019),(873,1085463729074946190),(875,3449209),(876,1085498366912733360),(877,8590467128),(878,75264524673629115225866409),(880,70377133670492),(881,1121528814339891369),(883,8590467120),(886,3440768),(887,623997044324487282064853745838),(888,28723617905),(890,28110587807869520008265734),(892,21475369008),(896,1058448728581857422),(897,9335137998015014060236),(899,986391134678147211),(900,106115422888111),(907,70730203930465924903460878),(916,1121528813870252208),(918,14362787863),(921,8486321992267675230262),(938,1139543212648112304),(945,8486484158686758821927),(967,1094495120471548102),(969,2629919),(972,136354877808745),(975,157236270161942),(977,12482994203),(978,1094503917571219657),(979,238052857880624),(981,1035947773545725979),(982,3383424),(984,3481959),(985,4722884455657577693222),(986,824256599686439062),(987,100617260703894),(990,71937986182618902122774670),(992,119311240405195),(994,70374851567630),(996,11142297321521979711530),(999,3506304),(1000,2351232),(1002,55617339787114704177422384),(1003,157236270161934),(1004,11142315338119512449038),(1005,1094477525801844870),(1006,34457448275268036261675048),(1007,1072111387911986405949902807054),(1008,9298276039463032791218),(1012,19193585678),(1014,8929066404873044705419),(1017,3481935),(1020,1441220608355999797),(1021,1121528811319795872),(1023,3416379),(1024,2580767),(1025,10537107514),(1030,3481903),(1032,1292563883072208918),(1035,9335146978823103701131),(1036,4722830383870988599310),(1037,4722830383871055749134),(1038,3547439),(1041,1040432131183337622),(1042,139103053766856),(1043,3416445),(1044,136352328237113),(1045,869293696008708268),(1047,842269349062525062),(1048,842267148361449518),(1049,8781708627814328426662),(1050,5050924178590775604089392517693582),(1051,1139544862318485724),(1052,2176963526167573512214),(1053,1139547611231699122),(1054,1094504467595583658),(1055,3416411),(1057,1139547611231748312),(1061,16644964481),(1066,19193315345),(1070,14631010331),(1072,74962293218737005958398120),(1074,576509136654090262),(1075,8590114830),(1076,1085498366644265136),(1078,138553096110173),(1079,130857655943341),(1080,76171219038350535755694252),(1081,8634076146023963771018),(1085,136905573990581),(1087,121510666264714),(1090,1918659564040838266886),(1091,32340684347767820887670790),(1093,11142315338119445266446),(1096,1080966175620202523),(1097,3947868971642804027406),(1098,175930450911287),(1102,3121467),(1103,1071985919098314891),(1109,3481963),(1110,139104060407989),(1111,130853629173902),(1112,8590319642),(1113,1414193508872806426),(1114,3416427),(1115,8633913996085943459883),(1118,8006792252681929171110),(1119,70372704010282),(1120,109412398870107956040917039),(1121,1711436585461702748),(1122,8486502191235264069766),(1123,1094495120404332698),(1124,13356577678601401155658),(1125,3449191),(1127,999919527894032538),(1128,8892402627794412347534),(1130,119311240364231),(1131,136352328261805),(1134,9298280542513911234761),(1141,106115020226720),(1143,1094477526070542490),(1144,1058442681200550027),(1147,1139547611231781084),(1148,1121530462131003561),(1150,9335110969269954388122),(1152,1121530462063894697),(1153,136905573990569),(1154,118209782145162),(1157,1094498968359362743),(1158,481935743770910742),(1160,1288079527045947421),(1161,1099011915513651410),(1162,157783878352922),(1164,15906275496),(1165,15906316456),(1166,175930249584696),(1168,7505387856700126030729720984199195),(1169,13356005721448725102666),(1171,1085498363892015185),(1174,157234122432534),(1175,9335124487216131956941),(1176,1099011914909311159),(1177,8590147606),(1178,8590385178),(1181,3408000),(1182,70372703944730),(1185,70374851567638),(1186,9597616150),(1187,576517383058546710),(1190,576509136654090295),(1192,463043377573878745002741719054),(1194,1058470171944280203),(1195,8486502191785355919560),(1199,16175161566),(1200,157236001693722),(1202,563016480854835255),(1203,13208413754460270772294),(1208,1121529913046130869),(1209,15772475614),(1211,1121530463808970968),(1213,7018491221147943374168108472688666),(1216,1121529911972389045),(1217,2031808),(1222,75264118773201901591347400),(1224,8781713157805590659276),(1225,1504258906229702730),(1227,8590114833),(1228,19193348113),(1232,133605831123122),(1235,16175128798),(1236,76171219038350535755956428),(1237,4722929494952654946395),(1238,1292583126337929242),(1239,1842129483595890698),(1241,9187573055923462799573),(1242,1558314197728321565),(1243,70373106712624),(1249,9335052420824926757018),(1250,43985431379985),(1251,576527280542253111),(1255,136902151184556),(1258,1878051077896093722),(1259,1094498968963309715),(1263,8590147601),(1269,8892402629447505019053),(1270,114857140314786375599358009),(1272,999917328870269063),(1276,1085498367919333552),(1277,128107668996300),(1278,1094503917571096749),(1281,15973703895),(1284,1071983720075436198),(1287,8389140528),(1289,1540287703315832914),(1290,10469466139),(1292,9335169527061703000269),(1294,1094477526137757862),(1297,1139544862318362829),(1299,1540294300318351379),(1300,132505379938449),(1301,136903762043084),(1303,12416549032),(1304,1139541013624946888),(1307,576524531696156754),(1308,1121529912375042229),(1318,9335174031210750632136),(1322,9335174031209609765079),(1324,1085496717980573866),(1325,14564376781),(1330,9187573052624927908041),(1331,100065692762251),(1333,623997044324505297010300420268),(1335,869295894964699280),(1336,139101174333608),(1337,16980123816),(1340,157236001693710),(1341,34456489031063754745643026),(1343,1121529913046376658),(1345,102266796662930),(1346,1085497268072095913),(1347,1094477525197996179),(1351,1396163716999208998),(1353,1139547609419407541),(1363,931005870027791523546487750760),(1369,1747432393037717551),(1370,222657211752454),(1371,175930450911285),(1372,1819489987075645487),(1373,102816485294234),(1377,1094503917571219669),(1382,9335137998015013798062),(1384,1049465169229701254),(1385,1121529913046163637),(1386,1040428282691272873),(1391,1896072624640639014),(1395,114912589840528),(1396,1094495120403939478),(1398,98416425255046),(1399,8966135548799832473746),(1400,1094498968963571890),(1401,73450582456316567458594962),(1402,16175055023),(1403,15772401839),(1404,1040432681274695830),(1407,12214345785),(1408,128655343083563),(1409,1135039063399309484),(1410,31131758528153741401669642),(1413,11437499272096421175334),(1421,126456051392551),(1422,71939794188743396533059756),(1424,1085468127255675049),(1426,9335174031210079281335),(1430,139100771745960),(1433,1504258906229702670),(1435,8590319638),(1437,9335137999663945965744),(1439,1085464278964977830),(1440,102816283992218),(1441,8966189605742276296870),(1442,1071958427885191337),(1443,139104597278893),(1446,1099011915781652655),(1447,15503966383),(1448,1139543212648366256),(1449,1504261105521393678),(1450,73450730043779953600913542),(1451,183631797108750),(1452,968374537145409671),(1453,8670987648018593210506),(1454,1058473471284658342),(1458,8781442908838773792903),(1459,6494042137350181625991),(1460,1040432681274704047),(1461,8228076619823022727334),(1467,133605830647955),(1468,8781704123665549222057),(1469,13577348635934797389872),(1472,1121528814205984944),(1476,1121530463204679849),(1479,130304208887976),(1480,213858971246598),(1484,16913465473),(1487,16643727447),(1491,16644751449),(1497,1071984816164249742),(1498,76171514199768713148104873),(1499,9187577554022981533865),(1500,127557711626329),(1501,1040430481714544807),(1502,8634098642579275219111),(1503,1085473625149415592),(1504,175930249584688),(1506,9298276039463032750258),(1507,73146875099735434166681735),(1508,13208386729564038815782),(1509,71939831077705953421156518),(1511,13208337187767973240879),(1512,1071953480081793039),(1514,8486502191231237406803),(1523,9664602193),(1526,1630361895557619754),(1527,981870491076845706),(1528,106115422847144),(1529,12953542824),(1533,842273747646120104),(1535,9335174032308987150536),(1536,108203325485551235583762502),(1537,113643749955257346237980728),(1538,1099011914909573335),(1542,6899911046515666509959),(1543,70730720759141332610760839),(1544,1139547609755197624),(1546,8781492450084345192587),(1553,601709892007997355495731306630),(1558,9298280542513239957673),(1562,70373710807054),(1567,828762948898177171),(1568,119857236893723),(1571,1139547611231748280),(1572,409860004905345066),(1573,14630608971),(1576,1425423),(1577,1094502817254269082),(1578,1094495120404390089),(1580,183623408468015),(1581,157234122645533),(1583,94911671576630320557309996),(1584,1121523315305357481),(1586,136905640812658),(1587,26391433494550),(1588,19193520150),(1590,11677990967),(1592,122610243788823),(1594,66524816007216),(1595,8781442908838773768327),(1597,1094498968694874259),(1598,614090803816416128956676489358),(1601,1914089222441812010),(1603,1121530463808970936),(1604,10134487054),(1605,5111783787106347402141972267663531),(1606,563012083009732650),(1609,9187573055923462774873),(1611,1657386792259166225),(1613,4827792911429812183138106617438374),(1617,1121529912375124149),(1618,213858702778378),(1622,1085464278963937319),(1623,576523978181894170),(1624,9335137971074227364009),(1625,13872496542763753201720),(1626,13873054991866326212664),(1627,235849204031517),(1628,173177041248285),(1629,157233853874183),(1633,767614100285683728870908674075),(1634,2176950012070290743302),(1635,576519580135342127),(1636,9335174031210683621558),(1637,9003105606937009897652),(1638,4206317070396749398031),(1639,1085497268340654256),(1640,1139543212648169648),(1641,166029410254886),(1643,1089998668676251814),(1645,1414189110826254383),(1647,777460801234050365134383431720),(1648,4612203994514123972650),(1652,9335147005214604058805),(1653,1085494517279621265),(1654,7583834159),(1655,576519582752784426),(1657,8892402629994106716329),(1659,70374851567663),(1660,8966171584196203208917),(1665,211692274780913678),(1670,130853494702126),(1673,136905372786861),(1677,1121530462466654392),(1678,1121524414548639913),(1680,8781492448434943303822),(1683,19193847855),(1684,8781474434036165386382),(1685,8228072111824878878862),(1690,576496489585786897),(1691,8781713157805120503947),(1694,70374851321870),(1697,576519580135317530),(1700,1121528813870317752),(1701,1360181098864492558),(1703,119857237680263),(1705,837769592356388891),(1707,9335174016363987919017),(1714,9298244511517399384240),(1715,8707921672963121168558),(1720,157234122432526),(1727,9335137998015349399721),(1729,1121502421430018193),(1737,69521425950599285541626006),(1748,172629432950834),(1755,68727060914268),(1756,70374851567671),(1763,842273747645841542),(1764,74962256293718159898509478),(1767,16175054894),(1768,73448995856160250357997706),(1771,15503966254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539380 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43c6a78c1502d1 0x9540da81410406 0x21c00e803f0086 0xcc23485c718f6) (w 0x10e2e388d0803b 0x59c0b5801b115d 0x171c00e80330276 0x1dbc02a87408037)) (q (w 0xb62e3802c809f 0x18c03d80538e42 0x15e0f0886680ab 0x47202ec57101dd) (w 0x176436805d00aa 0x11a402e805501cd 0x332c2b4801b0046 0xe64027401b803a))) (q (q (w 0x6e174801a80ab 0x17600280070101 0x6c005801d00c1 0xb7c16a80fe8037) (w 0x6e00d801d08d2 0x7aa02fc9350e61 0x18c03d87210342 0x1dbc2b883b080ff)) (q (w 0x2e62043c6770ec2 0x171c00586770dc6 0x1d3c57f86da8153 0x20fc4da871305ae) (w 0x1ddc3b780a91276 0x8c23487610282 0x1dc205ec01b003a 0x3763bb876f07aa)))) (q (q (q (w 0x1b8c07e81370e9d 0x1dbc398874102de 0x3742e387610282 0x2f466585690b16) (w 0x11a4011801d0036 0x116c02e401b8442 0x6dc10c81e709b6 0x63426d4007800e)) (q (w 0x17b42de82c70a7a 0x2bbc1d584350d1e 0x762003c219000e 0x65403d80c5024a) (w 0xd5c00387211636 0x1dbc398874101fa 0x8842e381410ec2 0xcc00d8ccb08d2))) (q (q (w 0x1c0e28534800f 0xcc2e38ccb0aee 0x23dc43040078036 0x171c09d8503038a) (w 0x7600d80330952 0x14fc1cc8a29009d 0x1542a040238b8e 0xfec20284bd074e)) (q (w 0x16f42ae83190282 0x171c00e80230a02 0x7600d84690442 0xa9c00786e70e9d) (w 0x1e003801d03da 0x7600781130e9d 0x17ac39e879f0e99 0x36405f87cf0dce))))) (q (q (q (q (w 0x7439084bf03da 0x4ec00782a70b8e 0x8e3e88078803b 0x7600384690039) (w 0x23da027c3fb1aad 0x17ac32940559232 0x1d043a7811d1882 0x79c0f28063007e)) (q (w 0xbc40e281c10472 0x3c15384690b8e 0x7600d801d0282 0xfe234884b00b5) (w 0x1c00d8ccb0aee 0x1e645534007803a 0x7642587710eea 0x1bb436b82991805))) (q (q (w 0x1db439887710eea 0x332c2b480331096 0x1760b887028067 0x1c8403180bf1a55) (w 0x1d0467b87c51286 0x13f40a080798ec2 0x11a402e884b1322 0x74c69540bd8b8e)) (q (w 0x2d6406b84290ab2 0x7041b081410012 0x13ec2e184dd1ace 0x31ec05e831306fe) (w 0x17411084a90066 0x171c234801b000e 0x10dc02780548067 0x12a400380330d22)))) (q (q (q (w 0x11a407f40078036 0xb6417189310067 0xca027c01b000e 0xb6407f403385c6) (w 0xb8c00384690036 0x2f6003805d8036 0x156405e87b508c9 0x13e0038407009e)) (q (w 0x1c027890b00b9 0x2c4148668809f 0x1c0278b2c80bb 0x2f9c4e240078036) (w 0x1dbc1ab87710dfa 0xa3407f401b8ec2 0xcbc2c584110b4a 0xf2c18983170ac2))) (q (q (w 0x12c004836717de 0xb5416f886f1a9e 0xb8423485c708ea 0x1c0a082511682) (w 0xb845cc89348097 0x13e3988b4101d2 0x1dc416f886d0105 0x2d04074804f1a26)) (q (w 0x11a43b0800708ee 0x5043b782e10eee 0xd7a027c04b04a2 0x4041a5872110da) (w 0x2d04074804f08e6 0x50412882e108d2 0x12e003804b08ee 0x193a027c4750115)))))) (q (q (q (q (q (w 0x13c3a082e910da 0x3c0038141041e 0x2fb2027c04b08d2 0x18c40ca85ff116a) (w 0x22e3b087410ede 0x1fa439540bd88da 0x3763e787c50bd6 0x2b7c30040df801e)) (q (w 0x1db43a08b1b0c62 0x13e4111853d0942 0x1ec3b080df0cee 0x11d4234800f0b8e) (w 0x11a40278721017a 0x12c003814108da 0x23da027c14105d6 0x3f400d40bd8396))) (q (q (w 0x84c10887610e82 0xce43e287608037 0x1cc42d7874e81bf 0x39e359839281c7) (w 0x12c03040ed8996 0x8a030c04f0016 0x2fc005846905e2 0x235c5a38557051a)) (q (w 0x1bf2011c4a9017a 0x18c44cc87210422 0x1ddc5e0864b0bfa 0x3be3a781ed01fa) (w 0x1ec02883650df5 0x317a078c1291332 0x2acc30c862d048e 0x4ac06185d70bc2)))) (q (q (q (w 0x6e42e381ed00a2 0x2adc07a80f9098e 0x1cfc3a680f1141e 0x1eb432585c70ed6) (w 0x17142f687cf0bd6 0x3bc02840f18016 0x1d0400585c70f8a 0x8c13b854501e2)) (q (w 0x7ea011c47708d2 0x1c84020815f0036 0x1d043a7808b01fa 0x171c01184750ec2) (w 0x184005846d08d2 0x1c0a0804b009e 0x24146e882908037 0x6c2e381511a52))) (q (q (w 0x85c2e38b648047 0x12e1a0832e8083 0x12c20888bd0851 0x322410b8041056e) (w 0x18c47b85c30afa 0x171c0f281e909ae 0x8c23a800b0952 0x1c02080090796)) (q (w 0x12e00d821711e2 0x8c027c469014d 0x14600d821711e2 0x4a430086d70039) (w 0x2a1c2b080e90ad2 0x1c040d687db00c6 0x5f46238b5100a2 0x8c23a804b02f2))))) (q (q (q (q (w 0x1c02080090796 0x7600d821711e2 0x12e0d68101150d 0x14600587c500ad) (w 0x2c02880dd0e7d 0x4ec17c804b08d2 0x23c402080090046 0x7600e801b042e)) (q (w 0x740318701009d 0x6c10b88f10046 0x8e21183e2803b 0x23dc01189011461) (w 0x10600d84a90aee 0x1bf43b882090dcd 0x7600e800b0e9e 0x2c845b584d719e5))) (q (q (w 0x12e10c85c702a2 0x1d3c00588290db5 0x6c00e804b00a3 0x4cc535404b800e) (w 0x1c2e384bb0082 0x12c00d82190276 0x2c6c05b401d803a 0x11d4390804b8e62)) (q (w 0x20a402540579052 0x7402b80068097 0xbd42ab883680af 0x5f40c38a1d0516) (w 0x55c21840618276 0xbd426b88ef0202 0x1845a8853d05f2 0x4ec00384a90b8e)))) (q (q (q (w 0x1e202bc0570036 0x5fc23a800b09de 0x6c23480570096 0x74390800708ea) (w 0x3a42b184e08097 0x37c29d89510f82 0x1ec2ab8a2b09ee 0x5fc11585a90b5a)) (q (w 0x11d423485c703da 0x6c01184bb000e 0x1554644841080af 0x28ac18c89030676) (w 0x150429e84f700f6 0x2c2e3874f00ae 0x12ec00e8721000e 0x8e025801b0046))) (q (q (w 0x12c011802f0db9 0x1d3a011c01b0b8e 0x16bc398402f80b2 0xbe005874f005e) (w 0x8c00e872100f6 0x1edc00e869e8047 0x1e200ec0230036 0x11a4011801d04aa)) (q (w 0x1c8200ec00b0036 0x119425f80238116 0x11b423485c701b2 0x7423b81590276) (w 0x8a025c01b000e 0x60c0c38045143a 0x12c2058905093a 0x11b423485c702b2))))))) (q (q (q (q (q (q (w 0x1c00e84770036 0x1cd414f872a8047 0xffc2d6404b8e5e 0x13a02bc4b70926) (w 0x325c37e404f8046 0x1eb435f874f0ee2 0x7b402e40598016 0x128402c405d8046)) (q (w 0x1140f48081181e 0x11dc0aa85c700ba 0x166003801b003a 0x6343b78c4b19dd) (w 0x11b4234821715aa 0x6c00e84770016 0xe5a02cc059000e 0x1dbc6258bed0d66))) (q (q (w 0x1ef40c680630ec2 0x124c02b831b168a 0x11a42e3815500b2 0x7423b801b08da) (w 0x1c82027c04f000e 0x1ec011804f005e 0x3142017c04f0e42 0x1c23b802f028a)) (q (w 0x38a027c01b003a 0xcc005830b03da 0x7423b802f0046 0xce02780070036) (w 0xcc025800b18d9 0x6c01781450e42 0x7400384770046 0x312c076401d88d2)))) (q (q (q (w 0x1c84273807b0ede 0x2a140a283b30732 0x8a4236846908ee 0x8e00e80070036) (w 0x11a416b800f00b5 0xbe00d80a9003a 0x11a4017885d00bd 0x6c054801d001e)) (q (w 0x61c5148a6e805f 0x20dc5a882ed0afa 0x8a4254802f0b2a 0x8e011801d0036) (w 0x171c23b8bbd1935 0x8c01f402f8276 0xb6400e800f0082 0xb6400e4033803a))) (q (q (w 0xbe10a802e807f 0x2e22020c84b18d9 0x12c02084b70aee 0x11dc01f802f0e42) (w 0x6c00384690066 0xbe011801d001e 0x1dbc3b889ab0eed 0x8c054846d0ec2)) (q (w 0xbc234801b000e 0xfe42a86fc8067 0x8f41a986730869 0x108420f832301fa) (w 0x25944b380850e82 0x1dd4103879905ae 0x45c389803f1b06 0x1afc2f5868d1196))))) (q (q (q (q (w 0x3143d687cf0dda 0x1cc43b687710eee 0x2a401984750ec2 0x740078023005e) (w 0xfb4003846d0036 0x219a003c4690a8a 0xb943a78c7503a2 0x31408b82810e26)) (q (w 0x179c3e785eb0532 0x1c2e387310dda 0x11a43b08b990eea 0xa8c00786328037) (w 0x2e6400d800f0e9e 0xa342e7401b8eea 0xb9c13884070016 0x6c2bf826d0ac2))) (q (q (w 0x3ec124401b800e 0x36e4499865710ce 0x2c1498731018a 0xfec65185ab1472) (w 0x15ec13185450ac2 0x11a43b0801b000e 0x1392003c00704da 0x41200dc4dd171e)) (q (w 0x8642c0401d86c6 0x15ec4b880248047 0xbe069892c804b 0x21fa019c3211801) (w 0x15dc4814041808e 0x12e2f58330808f 0x171c031807b02a5 0x17fc3ff88b2809f)))) (q (q (q (w 0x16603b83ac80af 0x1c8202ecd530e5d 0x219c63480631766 0x1863e785eb0b8e) (w 0x105418f804b13a9 0x2d52025c07b06ae 0x237203cc005000e 0xe0c39440818a8a)) (q (w 0x11c51740859702 0x1a4c5df40478c22 0x29e39987348117 0x12b2054c1950f91) (w 0x145c5a140b78d52 0x11a41e389f081b3 0x37e003895e81bb 0xc62023c0bd008d))) (q (q (w 0x15d2071cac30f4a 0x1adc46440ed8da2 0xfd2077c7710ede 0x1e4c3cf40f18d02) (w 0x145e340ff923a 0x2c405681b4800b 0x2b612a890b07a2 0x29ac0018ad10089)) (q (w 0x2ed41f881c1036e 0x3332022c515043a 0x2c60ca87d90f92 0x1834037881908e1) (w 0x7c40fa85df0272 0x2c60ca88c10162 0x1ae2080c0070b91 0x26a418c833b081a)))))) (q (q (q (q (q (w 0xc645328513000e 0x28ac4d989771086 0x16aa082c4af010a 0xf0c2bc840f011a) (w 0x108c2cd408d800e 0x1e7a087c007062a 0xb544384113818a 0xb5c09841158a2a)) (q (w 0xb540c38140822f 0x1b8208dc30d11d6 0x2e64047853f09ce 0x21b45f984bb1766) (w 0x45408d811705ae 0x45628a842b0b62 0x4ac09380671721 0x47655b8cc480cf))) (q (q (w 0x3dc499809f0869 0x45207bc7cf0d1a 0x20046b84115843a 0x5f434d4121883a) (w 0x9ac41141258276 0x4b60c681e2824f 0xae2098c4af1915 0xbec2964133801e)) (q (w 0x4de007874e826b 0xeac21f83511241 0x10fa0a2c9c308b2 0x54e49183510d3a) (w 0x55e0ca81f91891 0x24720b0c56b07a9 0x32b4161416593da 0x8fc31d85ed1616)))) (q (q (q (w 0x36606c877282cf 0x236515808d0631 0x8fc11a823d0161 0xed4663881d1156) (w 0x2bc43b940b18b8a 0x5ae007873082d3 0x2c16a87fb17e1 0x5b416c8b9882db)) (q (w 0x2c58086a50016 0x2c04352800a82db 0x2c08b8b0082e3 0x2a044c16d0112) (w 0x14c4643411785b2 0x2e640a4876d0d26 0x5de005817105aa 0x319a0bec2d30015))) (q (q (w 0x5bc3058629041a 0xa0c132817d0282 0xbec16a81770502 0x147c3b781910016) (w 0x5c45808089022e 0x5b400583070bce 0x2243008c688113 0x5b60b5800a8113)) (q (w 0x2260b680c50111 0x5b20b8cbf30015 0x31439841778192 0x18d20bec00b001e) (w 0x1d620c1c76d018a 0x17ac38b8ae914f2 0x8cc04482c30c8a 0x1cc405580af0e82))))) (q (q (q (q (w 0xb641768a8304ba 0x1ec136800b001e 0x524689876c815f 0x2e6415f889305ee) (w 0x1a4c0c1418782da 0x8cc044800b02e2 0x1a4c0a0418382da 0x61c0a482e90eda)) (q (w 0x5b40c187411126 0x8cc005807b015e 0x502057c76f04da 0x1a440c1c477176e) (w 0x2a0c12e80b30aee 0x212c33b82d905d6 0x2ce136800b001e 0xf3c23d40af815e))) (q (q (w 0x61e00784af0dde 0xc6c18c8c9307ed 0x2a3c0a1849d06b2 0x1abc149863b0cfa) (w 0x1d6439683d30d6a 0x2142738105099a 0x14f42a0846d08f6 0x12bc37781870116)) (q (w 0x216005800f0a26 0x2143b6814909fd 0x734044876f1732 0x316a042c16d018a) (w 0x1d0438980eb122a 0x5b400582d305ca 0x4163f087728117 0x2a0c3c5670ee5)))) (q (q (q (w 0x231c3b0418b94e6 0x2d4c074875906a2 0x19bc1638b330726 0x76430e86230ffe) (w 0xe6451486fd00da 0x2c00787310292 0x1d646298c408323 0x232c1638bcf01d2)) (q (w 0x1cc430e861f0ffe 0x334c250800b001e 0x2bc4d081910a86 0x1db40a484770452) (w 0xbb40078731150a 0x2243b782d90e82 0xd20c8c00b010a 0x3c3988149047e))) (q (q (w 0x6443b940358016 0x1d04542876d006a 0x2c042876f05b2 0xeac5d38a12806b) (w 0x1d8457887590ace 0x1ab430f83570cfa 0x2bc044807b03b2 0x52401a84e70ede)) (q (w 0x3c04286a70e62 0x64623e84770016 0x340a073c0e7099d 0x31540a1875902ee) (w 0x1d8433d831906b2 0x22403d80e706ae 0x1404273876f015e 0xecc1cc8513006a)))))))) (q (q (q (q (q (q (q (w 0x8a404281910eda 0x9041ca40e78016 0xecc1cc807b1126 0x11bc3b685130966) (w 0x190c3f988ab099a 0xb643a0823f0586 0x2c114800f0e62 0x139c073877308f6)) (q (w 0x2143b78089006a 0xb0a01ac0850316 0x2163b9823f1972 0x15e07e80570225) (w 0x39e41d85770305 0x2243a08713010a 0xb6417382eb015e 0x2160b6800b05da))) (q (q (w 0x19dc04280351095 0x7b44934035806a 0x1ec40eb8b33179e 0x1a0c33f881d0fe6) (w 0xeac07840858292 0xc8404283f68113 0x7f446e8318810b 0x2d72057c6a71946)) (q (w 0x19743b94113867a 0x21603d808482ef 0x1db46a488d519ad 0x60e0b681430292) (w 0xb5423c8d6712ad 0x2e0418c857907ca 0x50411184f913f2 0x7345158189015e)))) (q (q (q (w 0x64600580350a22 0xb5423c8d6712bd 0xc640a0857909f2 0x12e425784bb015e) (w 0x2be0058035039a 0x1444005822313d5 0x6964e7800a8347 0xd405781a30b5a)) (q (w 0x15ec0c185b6815f 0x8a406486fd0282 0x68c53581ed045a 0x2bc2d283e90b42) (w 0xd428881910eb2 0x2be00586a702da 0x144419f837b10dd 0x1a120c1c3170016))) (q (q (w 0x13dc0c185310976 0x2c01a8511015e 0x2bc0d285a8815f 0xd428880848307) (w 0x694643876d02da 0x2c72042c417015e 0xd428881cd02e2 0x12ec643854508f2)) (q (w 0x13dc05781a50306 0x37c3b94171806a 0x2143ac8a2b02e2 0x6942d5817d006a) (w 0x70452c4085815e 0x264a057c085006a 0x23435087590cde 0x2bc23684790906))))) (q (q (q (q (w 0x704270835106f6 0x128428889f905aa 0x52466783990346 0x13e41118b810eda) (w 0x2c0b68035010a 0x2141758676810b 0x15c3a040af8016 0x1cc433b876105b2)) (q (w 0x15e005800f010a 0x1dca06fc01711ed 0x21433b80df00ae 0x28ac2de85aa80af) (w 0x15c27e84fb034a 0x15e0428677006a 0x182206fc6cd11f9 0x293423c41719456))) (q (q (w 0x5c418984fb01be 0xbac17381a50282 0x25cc04286770016 0x15e02b8469006a) (w 0x1a8c3898607005d 0x12840a4848305da 0x10dc623876d08da 0x1d6439880351992)) (q (w 0x15c16c8741001e 0x2bc0d2800b0cee 0x24b408f402f810a 0x34c33b82d90e82) (w 0x15c3ac80850e62 0x18e42f5800b001e 0x8fc3ac80d30506 0xb643a0802f0ee6)))) (q (q (q (w 0x214398867700ae 0x524017c00b001e 0x2c00787310eda 0x44e25a811281bf) (w 0x12dc0898bff0b51 0xbc0a18a7318c2 0x15c05781a501be 0xd400580850cee)) (q (w 0x2c6bf818a805f 0xbc42580351732 0x2c16c8acc80af 0x2e644258035039a) (w 0x3cc4bd4085805e 0x1d042228b3b0ec2 0x1a8c2f68229022e 0x128424186a10d1a))) (q (q (w 0x13d42888a730d0a 0x1cc40a4884b006a 0x1db4042846d001e 0x2e64176871300ae) (w 0x1382057c00b005e 0x1bf4573806d1a96 0x2bc41b857d1452 0x128424186a3103a)) (q (w 0x8a42ca86850eaa 0x2e6427a851114e6 0x1db40a4884b006a 0x2c007802f0e62) (w 0x15c042847908da 0x2ecc031824c805f 0x212c270818d0b52 0x11541be81410e82)))))) (q (q (q (q (q (w 0xb9c17682eb0db2 0xbc390851905b2 0x2c18385c10b7e 0x16a46088d1c806b) (w 0xbb4126874080af 0x1b6031800b05b2 0x1b4042cb3b1095 0xb9c175814100ae)) (q (w 0xbc39085190b7e 0x63401a800b060e 0xbac02b814080db 0x2c18385bf05ce) (w 0x2ecc5a840af806a 0xb9c17581411096 0xbc39085190016 0x1b603680af01bf))) (q (q (w 0x50402b80850081 0xb9c17581e709c2 0x1c8428c85c10b7e 0xd40058307005e) (w 0xbac0d2403580da 0x1060058035061a 0x1040a08cb11095 0xbc3908035061a)) (q (w 0x2c16c82e705d6 0x1cc41908072806b 0x1bf41cc800b001e 0x28641d44041811e) (w 0x1d6202bc75519a2 0x23c02b81010082 0x32c46bf830d0eda 0xb6406f884b19a2)))) (q (q (q (w 0xbac28c80350282 0x2c173802f0e42 0x3c65b8730806b 0xb643a082ed0e26) (w 0x33241f340418016 0x22cc1638773031a 0x1c4c07580410c8a 0x1a9c4e787310e82)) (q (w 0xbb4175800f006a 0x1c8428c800b05b2 0xbc390882b005e 0xd600582e705d6) (w 0xbac017882b0e41 0x1912020c00b05ce 0x221202bc2c703aa 0x6640c9809f04d2))) (q (q (w 0x13342a9854f002a 0x1ec445582bb090e 0x194441c86430c82 0x50c273816f1166) (w 0x1db43b7846f047e 0x49429e8bcb02aa 0x2c16c884b0a2a 0xbc3908041006a)) (q (w 0x3ac38d406d8316 0xbb43d88bc90b2e 0x179407640738016 0x64c1ee859304d2) (w 0x1b2c16185530a9e 0x11bc2d880730c86 0xeac220876080e7 0x132c2a98351085a))))) (q (q (q (q (w 0x1cc0b386b50d9e 0x8fc237806d01d2 0x444273816f0ede 0x2f2c0aa876d0286) (w 0x212c28a81250a7a 0x10401a800b05b2 0x1b60c5802f0e42 0x1ce00582ed1429)) (q (w 0x64c1fc83250169 0x159416383ab0332 0x180411987ff0cfa 0x34c4b088390bfe) (w 0x1dcc080875900e6 0x2ef40aa876d00da 0x14f42de8bcb0286 0x62c28a816f024a))) (q (q (w 0xbac01787211096 0x10400582d905ce 0x22ca020c0350ede 0x1dcc17687131972) (w 0x1a9c05982eb01ce 0x2c01a82e70082 0x2c176871301d6 0x2c16c874102da)) (q (w 0x106408812a806b 0x1dca036c11b1ac9 0xd45cc4073978a 0x23e2af8772810b) (w 0xfc409d82b314d5 0x21401a800f09b6 0xbc390821d0a2a 0xa4c00f40af8016)))) (q (q (q (w 0x4ac30085e70502 0x50c04280af018a 0x14540f38063167e 0x2c0178721043a) (w 0xd433b803502da 0x2be01a8676803f 0x2ce0a3814d0169 0x14c206fc1c1003d)) (q (w 0x2140d285ab0312 0x39e06f800b015e 0x29ac25d83770281 0x109c1f080df034a) (w 0x214073803510d2 0x87433b40e7815e 0xd4005802f0e42 0x39c28a80ae81db))) (q (q (w 0x2be017872101da 0x2bc0038af50ced 0xbe01a802f0e42 0xbc117808b0281) (w 0x2c06f801f031a 0x2e01a8677010a 0x2c4a2401f8fa2 0xd600585c4805f)) (q (w 0x162042c2830c76 0x277a02cc39d0736 0x2c302408b8016 0x1e603c8772815f) (w 0x22c206fc00b10cd 0x2c59b40e78016 0x1f3a079c72101db 0x2c4cb41118016))))))) (q (q (q (q (q (q (w 0x45e41e87728227 0x1dca012c4750049 0x93c3b9411b878e 0x51e2ae8772823f) (w 0x1dca0a6c5610ee5 0x11d43b941678aca 0x5be2a2847a82db 0x1dca0b8c5770ee5)) (q (w 0x2c2cc417d8afa 0x6261e287728307 0x149a0c5c3cd0ee5 0x2c2da41918016) (w 0x68e12a87728333 0x14aa0d2c00b05fd 0x151423c41a78016 0x6ce48587728363))) (q (q (w 0x1dca0dbc00b0cad 0x2c4a641c39302 0x72e005865e8393 0x16720e9c00b0f59) (w 0x2c37641d58016 0x796005893a83bb 0x1dca0fbc00b0769 0x2c49941fb9342)) (q (w 0x8063c7877283fb 0x1dca101ca550ee5 0x2c55b420d9472 0x866005861a842f) (w 0x1dca10fcaf30ee5 0x2b4c3b94221964a 0x8962a287ec8447 0x28da113c00b0f65)))) (q (q (q (w 0x20ec3b942298016 0x8b65a687728457 0x1dca117cc050ee5 0x151461642359262) (w 0x8f6005863e8473 0x1dca120c00b1129 0x2c61a424395d2 0x92600587d4848f)) (q (w 0x1dca125cce90ee5 0x2c45f424d92e2 0x946005881a849f 0x34d2129c00b1279) (w 0x308c3b942558016 0x9664fe877284af 0x1dca12dc00b195d 0x275c3b9425d9226))) (q (q (w 0x98e005865284c3 0x1dca132c00b1285 0x17cc3b94267902e 0x9c65bb877284df) (w 0x206200bc0170ee5 0x33e43b9427b8016 0xa1e00587a684ff 0x26da145c8ef0ee5)) (q (w 0x2c3ef42918016 0xa9e3488772853f 0x36e2006c00b0019 0x2c4a342ab8016) (w 0xad60058d3c855b 0x33ba15bc3cf0ee5 0x2c1d842b98016 0xb0e0058662857b))))) (q (q (q (q (w 0x1dca164c00b10c9 0x2c08c42cd8712 0x6d60da87728233 0xdc216fc66b0ee5) (w 0x2c03442e38016 0xbbe2ad877280d3 0x1dca026c04d0ee5 0x29fc3b940938126)) (q (w 0x2f605e877285e3 0x12aa02ac0550ee5 0x2c03042f38016 0xbd6005869880c3) (w 0x81a17bc00b138d 0x1c3b942078016 0x7600e8772800f 0x17a02dc00b00b5))) (q (q (w 0x56c3b9405f8016 0x406080877282b7 0x1dca17dc00b1a85 0x2c36140e381c6) (w 0x162a2800485ff 0x472023c0470ee5 0x151412f411d8016 0x43e087877284bf)) (q (w 0x1dca056c0ad0ee5 0x2c07b40dd81ba 0x596005816481ef 0x331a046c08d0ee5) (w 0x2c05843018016 0x9601287728017 0x1b2013c357004d 0x21ca036c515043a)))) (q (q (q (w 0xa5409a40b18236 0xc1628d8c7c8607 0xc1e0fb846f1905 0x132185c89d0331) (w 0x1afa166c2cd08ee 0x8ec66d431383a6 0xc5e2518bc8862b 0x7f217ac23f05e9)) (q (w 0x8cc0a6431f81d2 0x19344138198829b 0xc9e075825a864b 0xfc2195c7b103ed) (w 0xcbe09d85150342 0x5a413880ab0485 0x15a40a640ab843e 0xebc1ef8228829b))) (q (q (w 0x9c605f829e843f 0x44214bc2970349 0xa4c08c429f8622 0xc4614981348233) (w 0x26b2198c0d70009 0xa0219cc79f01fa 0x85453840b38166 0x17a19dc2eb061a)) (q (w 0xb543a0833d81d6 0xacc0a082e90e26 0x1d02158c00f0562 0x128416982b7064e) (w 0x83c38981910282 0xc3415281ed042a 0x1cc42b883130562 0x273a0c8c771001e)))))) (q (q (q (q (q (w 0x6460c8833b05d6 0x15ac6598dc90ed9 0xbc0f5421582de 0x2dec182876c805f) (w 0x1dd43b881ed03b6 0x634266846d11d6 0x15c410a822d005e 0xa040a182e70eee)) (q (w 0x1b5c2f386bf116a 0x3140ee81d303ca 0x1dc4398827304d6 0x6443ba800f0ede) (w 0x83c024402f8526 0x76e17580728093 0x76c2368c4b1245 0x8cc05f800705be))) (q (q (w 0x2a3c13e82810eb2 0x1ddc14980490286 0x79445a81dd0bce 0x644017814105d6) (w 0x1dbc3b8800f0e62 0x8cc20e87408093 0xba403982d50e26 0xd42f680490052)) (q (w 0x644017814105d6 0x504175877702c2 0x1dd43b78771005e 0xe1401f402f8322) (w 0x138c06f806305ae 0x181c119823f0e82 0x4ec0c88035040e 0xbc062818502fe)))) (q (q (q (w 0x412024c00f0e62 0x18c0f4802905b2 0x314103823301be 0x5fc0c8800f0e62) (w 0x416024802f02f2 0x8cc3b68cb5011d 0x81c28d80290dae 0x1240828b7903ba)) (q (w 0x3c3b88293005e 0x1c4a017c1910eea 0x17ac062892d054a 0x1d0400787310222) (w 0x1c241864049805e 0x1b2017c02f0092 0x2de4099404985b2 0x23ac28a830d0092))) (q (q (w 0x136a036c02f043a 0x14f40e0806d1702 0x1245bc891b0282 0x145410e88eb061a) (w 0x2ca017c00f005e 0x6dc0fe85e701f2 0x1db4197874103ba 0x102024c1b90e62)) (q (w 0x1b4c59f80630286 0x273c06280490262 0x145400787310526 0x112020c6a7043a) (w 0x1046b28bf3095e 0x145400786a7176a 0x280c3ac4041843a 0x18c08a8a790ec2))))) (q (q (q (q (w 0x4445d981250bd6 0x1cc43bb8d650986 0x104007821d0a2a 0x96c0808758808b) (w 0x44407585eb12c2 0xb6417687410e26 0x136a024c00f0e62 0x1246b280450382)) (q (w 0x116007821d0a2a 0x122c119823f00e5 0x1c4c59f80630242 0x7044578d650e82) (w 0x4fc17582d505d2 0x87428a800f0e62 0x23a020c0450082 0x122c0318121047e))) (q (q (w 0x12628a8b3f03ce 0x3ac024818d04a5 0x9b417282750e26 0x1a4c5f981410e82) (w 0x87428a87311aca 0x1260208045001e 0x50454281551795 0x10402482e705b2)) (q (w 0x10610e8515008a 0x1cc406f8c710b91 0x33840c58166808b 0x31dc0c682cb105e) (w 0x21b4022806303ce 0x1ddc1ea8db70ad2 0x1dc416c8bf305ae 0x1db423b876f0082)))) (q (q (q (w 0x1160178309001e 0x1dd2024c0c501bd 0x5bc5f9816109da 0x1ddc02287710ede) (w 0x2eec0f4406d8082 0x1d6453c806305a6 0x1b42e482d5000e 0x1cc408885eb008a)) (q (w 0xda42944045801e 0x1dc402281ed0436 0xb6402087770ede 0x1c4c097803e808b) (w 0x4440fe85eb01d6 0x3c398875901a6 0x1b601780450e82 0x1d041328a030ec1))) (q (q (w 0x1140078731018a 0xcf4389404580da 0x44a036c00f025e 0x1d0403686fd018a) (w 0x1cc2036c00f0e62 0x1bf4035800f0092 0x1adc0a982368093 0x1b7c017806d0b8e)) (q (w 0x146c0f288b503a6 0x1dbc0208771008a 0x90c53380b080e7 0x3a442e807302b6) (w 0x1b401485c700be 0x124097800f008a 0x1cc1df4029805e 0x1c4c42e86751222))))))))) (q (q (q (q (q (q (q (q (w 0x1dc074812f0002 0x28c2f586fd00e2 0x44c06f81fd07b2 0x1ddc156829f0de2) (w 0x1d6416c80d30642 0x146c3b6806d0052 0xbc0208771008a 0xefa014c00f0e62)) (q (w 0xa7c1ec80a30cf2 0xdc03b8321055a 0x15ca017c0df03fa 0x36dc09a858307be) (w 0x3034010404187aa 0x28aa022c13f0552 0x1260b880471446 0x4a2022c045012d))) (q (q (w 0x122036c07101f6 0x3140fe4049802e 0x23e003846a80e7 0x50204bc21116cd) (w 0x6b404a88af1576 0x171c41940958a32 0x5641c3849c8167 0x40625b85c7055e)) (q (w 0x60a082c0fd00ad 0x44e25384810666 0x4d208ac2130a09 0x13c6b841198232) (w 0x94c2f581ed031a 0x48607581110b06 0x171c5ad889f0449 0x34846948140824b)))) (q (q (q (w 0x171c031807b0e42 0x18c07480948267 0x2209dca7912c2 0x1ca09fc1090216) (w 0x5cc66f415981d2 0x19542f686f9034a 0x192c074809082c3 0x7540a681b68123)) (q (w 0x59e28c8230829b 0x95a098c5130261 0x11a40584007800e 0x1d3c03486fc8163) (w 0x56e0ad80aa80d3 0x2fb426581bd0335 0xcac5e4417f86ae 0x4442a480f0830b))) (q (q (w 0xa6406482f7036e 0x5cc0dd8a7a81e3 0x64619082468317 0x2be20cdc1af1a6d) (w 0x49e0af832d024e 0x8fc2c181d10505 0x4620d7c0350c76 0x1cc4007874f01fa)) (q (w 0x1d0423487610556 0x2ae414d81348373 0x1d3c06f80c3156a 0x6ee2348761001e) (w 0x6ec39081970911 0x6e4057846910ba 0x65e1518134815f 0x3c3a780af0eea))))) (q (q (q (q (w 0x3c2c1874e815f 0xae2057c0af0377 0x1dbc0af83570d6e 0x1c840c681ad03d2) (w 0x2bc031807b009e 0x11a43b0808f0b8e 0x4c404340af8372 0x111413e88ad1052)) (q (w 0xaf427382ff004e 0x1cc43b0818d0ede 0x9c16d885c804f 0xae435b81550282) (w 0x50c014876f06ae 0x7a4380818d0342 0x1d842e38063009e 0xd431d81110d1a))) (q (q (w 0x1222013c1f71156 0xd5c5ab404f82aa 0x2cc0b7876f093e 0x5fa027c5c7009e) (w 0x6c4092876f0d6e 0x33c0658713009e 0x1c8401380df056a 0x7dc455866f057e)) (q (w 0x1cc408885eb00da 0x4442f585d30ec2 0x11a404780af0e62 0x31407640278372) (w 0x13c0dd8730809f 0x21e01381ed0e42 0x1d3c01381ed0b05 0xa5414840af801e)))) (q (q (q (w 0x31401f821b0e9e 0x2bc39881110bd6 0x9e01381ed010e 0x71a042cb1b0109) (w 0xe40f5408786c2 0x78c390403983d2 0x1774332835a815f 0xec01e82b88167)) (q (w 0xaa413a85aa8197 0x2ee40bc8038819f 0x37c030872100c6 0x18601385c701da) (w 0x371a092c02708d5 0x68439040e181c2 0x556632887a8263 0x386070813f1681))) (q (q (w 0x1db209fca930bd1 0xa4c1ba8b690642 0x283c48e816503da 0x178c330813f0eee) (w 0x3e407a80770e42 0x19bc32586df0e26 0x4840fe80df01da 0x105c3a0811103a6)) (q (w 0x1d3c20c841b174e 0x9c3ac80c7001e 0x4fc0678b2c827f 0x59620b8027174e) (w 0x1c8406f815d00fd 0x5040b280ed01c2 0x494063813f019e 0x1d645d384170b8e)))))) (q (q (q (q (q (w 0x4bc152407f804e 0xfc389874f0526 0x3ac39081af036e 0x13c06f823f0bd6) (w 0x171c3a0811100e6 0x33e01387590192 0x4ec01483030e9d 0x3b408887210bd6)) (q (w 0x1fc39880c9019e 0x18203fc0270eb2 0x1d6403f813d018e 0x57c016407f804e) (w 0x3b40318d0c805b 0x504064c5c701be 0x1fc0aa8759018e 0x18420b8027174e))) (q (q (w 0x2e9c20b80c702aa 0x186013875900fe 0x4da03fc0270eb1 0x1cc2070c775032e) (w 0x3843ac877501e2 0x45a078c02700c2 0x1c0a084fd0352 0xc62001c0030496)) (q (w 0x24bc0be80090652 0x5b4001825d04c2 0x2240a640038b8e 0x1c82003c2990222) (w 0x1c3ba4089812a 0x3c4030872d0e62 0x1e01380e10eb2 0x17c415080bb0055)))) (q (q (q (w 0xc7409082170bea 0x42ed81a510aa 0xedc1d7874f0e82 0x192c008803707ea) (w 0x37c2fc85eb0d02 0x4440e982c903fa 0x6030807f018e 0x1db4022816f024d)) (q (w 0xab40648133012a 0x18c03d803f0e42 0x7f406f85eb01d2 0x1c03080010222) (w 0x1cc2000c07f018e 0x74c325874f0482 0x27ea000c0010023 0xaa452d85a90312))) (q (q (w 0x5041068c650386 0xc62015c007004e 0x38c0c382f1066e 0x5b412c835d0872) (w 0x9c0e283d2806f 0x10c390403f800e 0x17f40958d2700c6 0xfc149891d0c96)) (q (w 0xfe0638007095e 0x349c031802d0e41 0x175432585fd0256 0x1c01b803f0ee2) (w 0x1ddc03f80c70002 0xde156876c805b 0x184013802b0202 0x1fc063808f000e))))) (q (q (q (q (w 0xa14029402b8002 0x5dc03d80031a36 0xb41d58171017a 0x1a04031813707ea) (w 0x9c08880df006e 0x31c047800700c2 0xe015800100fe 0xc0d1831f1681)) (q (w 0x1fc06380010056 0x12dc53940018022 0x8fc1418143093a 0x1d04398831b0c76) (w 0x171c16c82c9006a 0x3c3ac800700c2 0x2fcc0674003804e 0x1c00182390e62))) (q (q (w 0x400780270e5a 0x59c01281408007 0x1c8437e80290926 0x3b418d806300d6) (w 0x18439881c901be 0x9c3968759000e 0xe0018001001e 0x1cb43ac8061006d)) (q (w 0x4001800f004e 0xe3d187608003 0x269a003c2690331 0x457b40118002) (w 0x9e0008af4804b 0x44b9402b8e42 0xde000895e805b 0x2d3a01fc0250e41)))) (q (q (q (w 0xbec39040438002 0x14e38980eb004e 0x33b4030c0430e41 0x1d62035c0110ee2) (w 0x6540b0407f8486 0x1be45c88ab2811f 0x312c05c40958252 0x51438940b98ec2)) (q (w 0x2ee00080e901d6 0x2f61e483310011 0xd4414f81230321 0x11644e1843f0756) (w 0xc8407480eb0e26 0x7b409640c98002 0xe3c39081a709a2 0x74c35f8ced071a))) (q (q (w 0x13ac26640cf80c6 0x19409440e18326 0x30c060811d0bc2 0x4e42ef820b00ce) (w 0x19e19281a480cb 0x1960b9829b00c9 0x8f404e823b0019 0x34c03f400d83fa)) (q (w 0x47c01c407f817e 0x14640ae8b59051e 0x1ec01f403981ae 0xef200fc01f0252) (w 0x105c2e840c18cf2 0xe606e80388187 0x24745e0809d0315 0x1ffc3258da9058e))))))) (q (q (q (q (q (q (w 0x37607e85ff0bfa 0x160a00fc003003d 0x192c3fc806f1572 0xf4059406f83a6) (w 0xf6599839706de 0x1d62059c0771975 0x502002c00517aa 0xb340118515022a)) (q (w 0x13dc25c808c8047 0x2362888ccf0a82 0x3c607c80f51609 0x1e2011ca290045) (w 0xff4147407981aa 0x15415382af02a2 0x1435e4047808e 0x1a3405f87210172))) (q (q (w 0x1d0408881fd01ce 0x43b780030ec2 0x19841cf81be800b 0x64c12485e50416) (w 0xa6c1508449088e 0x3fc48680570526 0x8c37e40558ec2 0x73402a80dd1332)) (q (w 0xc3b0874104ee 0x412011c51f0ede 0x1c84318819501ba 0x43c02487770046) (w 0x1dbc3b0874104ee 0x1d640258dce8047 0xc3b089830046 0x1f72011c0010ede)))) (q (q (q (w 0x1ffc1248da9040a 0xce42ff82930326 0x9dc3cf80ff00ae 0x1af404f80c08093) (w 0x1f5c036868d00ee 0x12405f80dd04c6 0x11c3bb8083088e 0x1d8400b83ed04ee)) (q (w 0x16200bc04d1896 0x64416181cb00e2 0x1c8400b87590642 0x14011877102ae) (w 0x7c23b876f1896 0x1d043b687610006 0x1602d806b1306 0x282418c81890125))) (q (q (w 0x38c004816301b2 0x93400d835d06c6 0x145c0b6849b04c2 0x41e0898c802f) (w 0x7e21280808037 0x8e445823b01e1 0x2fc3548585051d 0x4442f580df135e)) (q (w 0xa32023c1dd1196 0xeac2a982330622 0xaec06f80bf118a 0xb12024c00103ba) (w 0x8cc2b480e90616 0x40c38147087a 0x5c410181808097 0x802026c0010236))))) (q (q (q (q (w 0x35c0ef80310636 0x90c4678351017e 0xc6000811b0886 0x46c0b882030149) (w 0x65410c40558002 0x7e4016876f00af 0x1dc45a7872100f6 0xb600887410002)) (q (w 0x39c3b786b70175 0x1d0457a8721159a 0x40ee82bb0362 0x1d040e6806480b3) (w 0x8c66d405b8a3e 0x38402d872100f6 0xe443b786b7001a 0x247400d81730632))) (q (q (w 0x1643bb801f141e 0x1d040e9864b0362 0x17b440e81110bd6 0x462006c76d006a) (w 0x1dbc0ee82bb0176 0x6c405e89550d6e 0x343b88ced0e42 0x1d040028415116a)) (q (w 0x20d200dc983005a 0x7b4149818d0ad2 0x283c48e8ce10332 0x18c00d87770ae2) (w 0x25543b786b70092 0x33b439080bd0662 0x6c4002800d0ee2 0x22d40e986df0c96)))) (q (q (q (w 0x260c016876d082a 0x89c0e88046801b 0x4643b786b701f2 0x1db42c6851512be) (w 0xf200dc0010a3e 0x39c0688095062a 0x6c390807b01da 0x283c48e829302e6)) (q (w 0x192c21580590eee 0x19bc2f5874103a6 0x1a0451380350bda 0x1db43ac83210222) (w 0x1db406481188037 0x87c252844e803f 0x3bc461848106aa 0x3ac012876f0d6e))) (q (q (w 0x1c8400f87770232 0xc8400d877119da 0x232c45a800d0eb2 0x74c36f81dd082a) (w 0x14215802d0eda 0x9fa006c7411306 0x1ca46758a2908a6 0x86412a81ed0dfa)) (q (w 0x1c84029807b032a 0x400b876f004e 0x7e02087768037 0x1c8403d81f900ad) (w 0x1dc400b876f0086 0x39a00bc7410036 0x1d0402687590192 0x7b4046876e8037)))))) (q (q (q (q (q (w 0x192c1638bc1032a 0x17fc2fe8a290ffe 0xc4074812900d2 0x1ddc03d8079021e) (w 0x1db401387210036 0x260c002800d002e 0x23c01e40238e82 0x19bc06680d103de)) (q (w 0xd40178a0f01ce 0x8c3ac83210222 0x1c8403d801b0eee 0x1d0413b842b004e) (w 0x1400680170eda 0x21c581401b9306 0x9bc0cd810d08ce 0xe428c8009003a))) (q (q (w 0x4b200ec0010236 0x35c576828900fa 0x7fc6c986fd02c2 0x1b9414981ed0412) (w 0x11140cc806705e6 0x8bc0b4804b0ad2 0x9dc00e84770ae2 0x43c03c811b0ee2)) (q (w 0x43a080550eee 0xc404886c4803b 0x1e400e872100f6 0xba00ec771002e) (w 0x6c00e8759018e 0x260c00680170eda 0x375a002c0050856 0x3608885eb18d2)))) (q (q (q (w 0x3200bc0290e41 0x3c3988001018a 0x22dc646873a801b 0x6e05387350e6e) (w 0x6c00ec23f0601 0x35c4176870a8037 0x330a011c00f00f6 0x8c11f82f51636)) (q (w 0x179c08885eb032a 0x6c01a881d03ba 0x6e007800d0ede 0xa0a005c00b0efd) (w 0x5240fa81f1016a 0x1dc407c800b0152 0x20740ee85e70ede 0x1d44b080d3006a))) (q (q (w 0x1c8408885eb14f2 0x7d40f880b48017 0x52414188910047 0x2c17687150152) (w 0x29e449680f900ea 0x1dbc0b580d312c2 0x1c8400d80ab0eb2 0x7742f381110bd6)) (q (w 0x3c23b8035103a 0x17417d400b801a 0x2c390876f001e 0x330c03a80228037) (w 0x264054814904f6 0x179c0ca87ab01f2 0xbec01a881d03ba 0x1c843b7800d0036))))) (q (q (q (q (w 0x2e01280290016 0x6e16080230f91 0x8e074807f01d9 0x9607e800f03c1) (w 0x37c14180750035 0x1eac04c8763004a 0x179c00780fd01f2 0x3401a881d03ba)) (q (w 0x8fc06280848037 0x2c006800f0e42 0x17c011801a804b 0x2c390800f004a) (w 0xa0a005c00f0e62 0x7742f380df17a2 0xa400e87208037 0x7600787310ede))) (q (q (w 0x1cc410e80c50035 0x1a00dc511001e 0x5cc26f85df09ce 0x9440c6818f1616) (w 0x329412786df0bce 0x1ddc0e981dd00f6 0x1c8456680851636 0x6c43b680f90036)) (q (w 0x3c398823f001a 0x1cc005801d0a22 0x3ca003c00f0e62 0x1c001807f0052) (w 0xdc007873101d2 0x3c02f40038016 0x104a001c7410006 0x421f40078002)))) (q (q (q (w 0x3600088728017 0x1c82000c00102a5 0x6ac390401b82ba 0x8e1128720803b) (w 0x1c82012cb590e41 0x1c1c39040198032 0xa61338720804f 0x1d3a016c0970e41)) (q (w 0x34c01740318006 0x1cc41818030805f 0xc00280308073 0x1615f80038072) (w 0xfc018c01700a1 0x1db42b883068073 0x8c12f800c807b 0x8e0018abb05a2))) (q (q (w 0xa01ec03d0edd 0x42400140418216 0x11e16880028087 0x912024c005033d) (w 0x68c001404b800a 0x1460988002809b 0xa00ec01d0005 0x144014053859e)) (q (w 0x15e0d9800280ab 0xa02cc2210005 0x1413c405b8446 0x19616e800280bb) (w 0xa033cbfb0005 0xa2c0014069846a 0x1c6083800280d7 0xa039c2d70005)))))))) (q (q (q (q (q (q (w 0x9c00140198032 0x860108002804f 0xa03ac1b50005 0xbbc001407d8206) (w 0x206056800280ff 0xa014c0290005 0x371c00140839062 0x1160228002810b)) (q (w 0xa043c0890005 0x140bf400385c2 0x22601f876e800b 0x20942df8a2b11f1) (w 0x2e029800b08aa 0x3a41fc83ab0019 0x1d644b080d30642 0xd4403281410016))) (q (q (w 0x1cc43b686b70572 0x44434080350c0e 0x1440c68039007e 0xfc01e8089003a) (w 0x3a402f400b831a 0xfc0058023001b 0x2c453382428017 0x11dc398815b02b2)) (q (w 0x1db200ec00b007e 0x1d642158731005e 0x30a005c00b003a 0x37c05f80070546) (w 0x50c3ac831b019e 0x1adc18b803312ce 0x1db43b787990e9e 0x7dc3d888ab0eea)))) (q (q (q (w 0x284a003c019001e 0x1a043b68759173e 0x15c0b483ab0222 0x2c23b8007009a) (w 0x5ec0104007807e 0x67461f401d855e 0x11404181410552 0x2c003801d00a2)) (q (w 0xb600d802c8047 0x22c00486fd008a 0x11c01380e90086 0xc0008776805f) (w 0x21401686fc8003 0x407480410116 0x1b7c455802f00ce 0x1dbc35b81d303ee))) (q (q (w 0x8c00e803f0032 0x2ba000c00b000e 0x240e2801b00fe 0x984126802705f2) (w 0x1c4000804d00b2 0x11dc003801d0046 0xac005800f007e 0xe17e877c8003)) (q (w 0x18c039885d0251 0xc414b80870e9e 0x195430387750e62 0x1e0068001006a) (w 0xeac21a805510b9 0x7c3b085b1054e 0x2cc07b80050d6e 0x1a344558c4b00da))))) (q (q (q (q (w 0x4440fb874f0c0e 0x11dc3b78017006a 0x1cc4003858d007e 0xac00087610ee2) (w 0x1dc1918246800f 0x312c07b806d000a 0x1db43b0876f0d6e 0xd40fb86071156)) (q (w 0x392002c001007e 0x9403c80090052 0x134040806903f6 0x401f8477000a) (w 0x1f42f7400b800e 0xeac028800900d6 0x5043bb8079004a 0x16c115808100ae))) (q (q (w 0x1d8401f84770ede 0x64026801d0002 0x1c00580050056 0x13c398400180c2) (w 0xdcc27940058002 0x76418382b90296 0x1bd2003c1f7101a 0x26323819906f2)) (q (w 0x240a58015044d 0x17ac06f81290196 0x1ec408986df0222 0x260e986d503ee) (w 0xcd40ba85e3016d 0x89c0c281d7002a 0x3644381d88017 0x1ec01a827101d9)))) (q (q (q (w 0x4007874f03f2 0x69200bc771000a 0x241144019853a 0x4600880168013) (w 0x32c00381cf0015 0xd440e809b08de 0x840a1800a8037 0x4d423782930196)) (q (w 0x3b404d858d0ede 0x1ec01a881d01ce 0x7601b851f0eda 0x2acc307814f0019) (w 0x7409b400d83e6 0x5c00280010022 0x764264854e803b 0x54009804b18b2))) (q (q (w 0x36559800d0c56 0x32009c04903b1 0x77415d81110cde 0x3603d8035103a) (w 0x1bc05180a10bb1 0x77415d81fd01be 0x27404f82e2802b 0x8609b8004803f)) (q (w 0x6a011c037002d 0x1e0c3be828703de 0xd403d80e701da 0x221c19182268037) (w 0x7bc0f98007160a 0x1adc14380cb0032 0x1ec32a876f0eda 0x3b4073809b006a)))))) (q (q (q (q (w 0x8c000851f0036 0x8400e8011002e 0xf6c278845c800f 0x12c2ec83bb061e) (w 0x2ae455986150c56 0x1fe414381ef03e6 0x184c00940198caa 0xa1c0f78ab3160a)) (q (w 0x11fc0c14013903a 0x12c2ec854f07de 0xec315801903b2 0xa1c0098ab301f6) (w 0x207408885eb0252 0x77415d81d30daa 0x7c01a86550ff2 0x17409a4013802a))) (q (q (w 0x17842b6862d0a9e 0x7bc005814b160a 0x1df400182870196 0x1ec0ee82bb0f06) (w 0x39c04d8035103a 0x34143400381da 0x39c04d80350ef2 0x11bc004400b81da)) (q (w 0x1fe4005856b0026 0x195403d80030ad6 0x840038037006a 0x9dc000801d0022) (w 0xe00b851f000a 0x4a405f80e900e9 0x1ec001800118d2 0x600280db0002)))) (q (w 0x800f0009 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h48 h55 h59 h61 h76 h79 h94 h95 h97 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3931 u48 48) u76 76) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2539380 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1198,Z2203,Z3463⟩,⟨(R (R Z348 u79 79) u103 103),(R (R Z1366 u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3722⟩,⟨Z650,(R (R (R Z1630 u16 16) u30 30) u31 31),Z2793,Z3913⟩,⟨(R u82 Z1008 82),(R u98 Z1942 98),Z3003,Z4158⟩⟩,⟨⟨(R u65 Z129 65),Z1222,(R u12 Z2243 12),Z3540⟩,⟨(R u1 Z423 1),(R u12 Z1411 12),Z2647,Z3791⟩,⟨Z719,(R u39 Z1763 39),Z2874,(R (R Z4025 u48 48) u112 112)⟩,⟨Z1051,(R u39 Z2021 39),Z3111,Z1051⟩⟩,⟨⟨(R u65 Z227 65),Z1251,(R Z2327 u125 125),Z3593⟩,⟨(R u15 (R u12 Z513 12) 15),Z1464,(R Z2696 u114 114),Z3829⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1829 98),(R Z2910 u128 128),(R (R Z4056 u48 48) u112 112)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2091,(R u94 Z3223 94),(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1286 u81 81),(R Z2377 u112 112),Z3641⟩,⟨(R u12 Z579 12),(R u94 Z1535 94),(R Z2750 u125 125),Z3874⟩,⟨Z962,Z1888,(R (R Z2961 u123 123) u125 125),(R (R Z4124 u48 48) u112 112)⟩,⟨Z1168,(R u98 Z2145 98),Z3325,Z1168⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1202,Z2211,Z3488⟩,⟨Z353,Z1381,Z2623,Z3737⟩,⟨Z663,(R u94 Z1646 94),(R Z2801 u114 114),Z3943⟩,⟨(R u82 Z1012 82),(R u98 Z1949 98),(R Z3016 u114 114),Z4163⟩⟩,⟨⟨(R u12 Z159 12),Z1226,(R (R Z2275 u76 76) u112 112),Z3547⟩,⟨(R u65 Z443 65),Z1424,Z2664,Z3800⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z1782,(R Z2883 u55 55),Z4033⟩,⟨Z1059,(R (R Z2059 u103 103) u112 112),(R (R Z3119 u123 123) u128 128),Z1059⟩⟩,⟨⟨(R u65 Z237 65),(R Z1260 u17 17),Z2337,Z3613⟩,⟨(R u12 Z522 12),(R (R Z1473 u31 31) u61 61),Z2719,Z3837⟩,⟨Z935,(R u98 Z1839 98),Z2922,Z4063⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2103,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨(R u15 Z308 15),(R u18 Z1303 18),(R u127 Z2420 127),Z3682⟩,⟨Z618,(R u94 Z1540 94),Z2755,Z3881⟩,⟨(R Z966 u81 81),(R (R Z1901 u97 97) u103 103),Z2965,Z4131⟩,⟨(R Z1180 u95 95),(R u98 Z2157 98),Z3335,(R Z1180 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1211,(R Z2220 u123 123),Z3496⟩,⟨Z400,(R (R Z1393 u95 95) u123 123),Z2633,Z3745⟩,⟨(R Z667 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u127 Z2834 127),Z3951⟩,⟨Z1027,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3083,Z1027⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),Z1230,(R (R Z2299 u47 47) u61 61),Z3572⟩,⟨(R u65 Z450 65),Z1433,Z2679,Z3806⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),Z1799,Z2892,(R (R Z4041 u48 48) u112 112)⟩,⟨Z1069,Z2070,Z3177,Z1069⟩⟩,⟨⟨Z247,Z1268,Z2361,Z3617⟩,⟨(R u15 Z530 15),(R (R Z1499 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),Z3849⟩,⟨Z948,Z1852,(R (R Z2935 u59 59) u61 61),Z4074⟩,⟨Z1135,(R Z2112 u97 97),(R u63 Z3269 63),Z1135⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u94 (R u82 Z1325 82) 94),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3688⟩,⟨Z626,(R u94 Z1546 94),(R Z2776 u50 50),Z3885⟩,⟨(R u18 Z974 18),(R u34 Z1910 34),Z2978,(R (R Z4137 u48 48) u112 112)⟩,⟨Z1186,Z2185,Z3352,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1215,(R u12 Z2227 12),Z3524⟩,⟨Z405,(R u12 Z1404 12),Z2643,Z3773⟩,⟨(R u94 Z707 94),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 Z2847 127),Z3957⟩,⟨Z1043,Z2011,(R Z3092 u59 59),Z1043⟩⟩,⟨⟨(R u1 Z206 1),Z1241,Z2313,Z3578⟩,⟨(R u12 Z472 12),(R Z1444 u76 76),Z2690,Z3813⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1824,Z2904,Z4048⟩,⟨Z1076,Z2083,(R (R Z3201 u30 30) u61 61),Z1076⟩⟩,⟨⟨Z287,Z1280,Z2365,Z3632⟩,⟨(R (R Z559 u76 76) u79 79),(R u94 Z1530 94),Z2738,Z3861⟩,⟨Z952,(R u39 Z1867 39),Z2948,(R (R Z4115 u48 48) u112 112)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u34 Z2119 34),Z3318,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u39 Z319 39),Z1344,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3706⟩,⟨(R u15 Z632 15),(R u94 Z1552 94),Z2783,Z3903⟩,⟨(R u82 Z998 82),(R u34 Z1922 34),Z2994,Z4153⟩,⟨Z1191,(R (R Z2196 u47 47) u59 59),Z3437,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1199,Z2205,Z3464⟩,⟨(R (R Z350 u79 79) u103 103),(R (R Z1367 u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z3724⟩,⟨Z652,(R (R Z1631 u16 16) u31 31),Z2794,Z3914⟩,⟨(R u82 Z1009 82),(R u98 Z1943 98),Z3004,Z4160⟩⟩,⟨⟨(R u65 Z130 65),Z1223,Z2252,Z3542⟩,⟨(R u1 Z424 1),(R u12 Z1413 12),Z2652,Z3792⟩,⟨(R u15 Z735 15),(R u39 Z1765 39),Z2877,Z4028⟩,⟨Z1052,Z2030,Z3112,Z1052⟩⟩,⟨⟨(R u65 Z231 65),Z1254,(R Z2328 u125 125),Z3594⟩,⟨(R u15 (R u12 Z517 12) 15),(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z2697 u114 114),Z3830⟩,⟨Z917,(R u98 Z1836 98),(R Z2911 u128 128),Z4059⟩,⟨(R u82 Z1109 82),Z2093,(R (R Z3224 u125 125) u128 128),(R u82 Z1109 82)⟩⟩,⟨⟨Z300,Z1288,(R Z2378 u112 112),Z3652⟩,⟨(R (R u12 Z587 12) u16 16),(R u94 Z1536 94),(R Z2751 u125 125),Z3875⟩,⟨Z963,Z1898,(R Z2962 u123 123),Z4127⟩,⟨(R Z1176 u95 95),(R u98 Z2148 98),Z3327,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨Z88,Z1205,Z2214,Z3489⟩,⟨Z363,(R (R Z1389 u95 95) u123 123),Z2624,Z3738⟩,⟨Z664,Z1649,(R Z2802 u114 114),Z3944⟩,⟨Z1021,Z1955,(R Z3017 u114 114),Z4164⟩⟩,⟨⟨(R Z164 u2 2),Z1227,Z2276,Z3553⟩,⟨(R u65 Z446 65),Z1425,Z2665,Z3801⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z1792,(R Z2884 u55 55),Z4034⟩,⟨Z1063,Z2064,(R (R Z3120 u123 123) u128 128),Z1063⟩⟩,⟨⟨(R u65 Z238 65),Z1262,Z2339,Z3614⟩,⟨(R u15 Z524 15),(R u94 Z1478 94),(R (R Z2721 u55 55) u61 61),Z3839⟩,⟨Z936,(R u98 Z1840 98),Z2932,Z4064⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2106,(R u63 Z3265 63),(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u82 Z1316 82),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3683⟩,⟨(R u15 Z621 15),(R u94 Z1541 94),Z2762,Z3882⟩,⟨(R Z967 u81 81),(R (R Z1904 u97 97) u103 103),Z2966,Z4132⟩,⟨(R Z1181 u95 95),(R u98 Z2160 98),Z3337,(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1212,(R Z2221 u123 123),Z3498⟩,⟨Z402,Z1394,Z2636,Z3756⟩,⟨(R Z668 u79 79),(R u98 Z1735 98),(R u127 Z2837 127),(R (R Z3952 u48 48) u112 112)⟩,⟨Z1032,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3084,Z1032⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1235,(R (R Z2300 u47 47) u61 61),Z3574⟩,⟨(R u65 Z452 65),Z1438,Z2680,Z3808⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),(R u34 Z1801 34),Z2895,Z4044⟩,⟨(R Z1070 u81 81),Z2076,(R Z3198 u61 61),(R Z1070 u81 81)⟩⟩,⟨⟨Z275,Z1273,Z2362,Z3618⟩,⟨(R u15 Z531 15),(R u94 Z1527 94),Z2729,Z3854⟩,⟨Z949,(R u39 Z1854 39),(R (R Z2938 u59 59) u61 61),Z4075⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2114 u97 97),(R u63 Z3271 63),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u39 Z316 39),(R u82 Z1329 82),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3697⟩,⟨Z628,(R u94 Z1547 94),(R Z2779 u50 50),Z3886⟩,⟨(R u18 Z981 18),(R u34 Z1911 34),(R Z2989 u50 50),(R (R Z4138 u48 48) u112 112)⟩,⟨Z1187,(R (R Z2191 u47 47) u59 59),Z3395,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1216,(R u12 Z2232 12),Z3536⟩,⟨(R u1 Z417 1),(R u12 Z1406 12),(R Z2644 u123 123),Z3786⟩,⟨(R u94 Z711 94),Z1746,(R u127 Z2850 127),Z3959⟩,⟨(R Z1044 u17 17),(R u39 Z2014 39),(R Z3093 u59 59),(R Z1044 u17 17)⟩⟩,⟨⟨(R u1 Z211 1),Z1242,(R Z2323 u125 125),Z3579⟩,⟨(R Z484 u2 2),(R Z1445 u76 76),Z2691,Z3817⟩,⟨(R u82 Z906 82),(R u98 Z1826 98),(R Z2906 u128 128),Z4049⟩,⟨(R u18 Z1077 18),(R Z2086 u33 33),Z3220,(R u18 Z1077 18)⟩⟩,⟨⟨Z289,(R Z1282 u81 81),Z2374,Z3633⟩,⟨(R (R Z560 u76 76) u79 79),(R u94 Z1532 94),Z2739,Z3866⟩,⟨Z953,(R Z1877 u33 33),Z2958,Z4119⟩,⟨Z1158,(R u34 Z2122 34),Z3319,Z1158⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z1362 u31 31),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3718⟩,⟨(R u15 Z633 15),Z1606,Z2787,Z3908⟩,⟨(R u82 Z999 82),(R u98 Z1932 98),Z2995,Z4154⟩,⟨Z1192,Z2197,Z3451,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1200,Z2207,Z3465⟩,⟨(R (R Z351 u79 79) u103 103),Z1369,(R (R Z2619 u55 55) u59 59),Z3733⟩,⟨Z653,(R u94 Z1643 94),Z2795,Z3915⟩,⟨(R u82 Z1010 82),(R u98 Z1944 98),Z3007,Z4161⟩⟩,⟨⟨Z139,Z1224,Z2257,Z3543⟩,⟨(R u1 Z426 1),(R u12 Z1414 12),Z2653,Z3794⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z1766,(R Z2880 u55 55),Z4030⟩,⟨Z1053,Z2053,Z3113,Z1053⟩⟩,⟨⟨(R u65 Z232 65),(R Z1256 u17 17),Z2329,Z3595⟩,⟨(R u15 (R u12 Z518 12) 15),(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z2699 u114 114),Z3832⟩,⟨Z924,(R u98 Z1837 98),Z2912,Z4060⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2096,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨(R u15 Z302 15),(R u18 Z1290 18),(R Z2379 u112 112),Z3665⟩,⟨(R (R u12 Z588 12) u16 16),(R u94 Z1538 94),(R Z2752 u125 125),Z3879⟩,⟨(R Z964 u81 81),(R (R Z1899 u97 97) u103 103),(R Z2963 u125 125),Z4128⟩,⟨(R Z1177 u95 95),(R u98 Z2151 98),Z3328,(R Z1177 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1208,(R Z2217 u123 123),Z3491⟩,⟨(R Z377 u16 16),(R (R Z1390 u95 95) u123 123),Z2630,Z3739⟩,⟨(R Z665 u79 79),(R (R Z1657 u95 95) u128 128),(R Z2804 u114 114),Z3945⟩,⟨Z1023,(R u39 Z1965 39),Z3071,Z4167⟩⟩,⟨⟨Z186,Z1228,Z2294,Z3560⟩,⟨(R u65 Z447 65),Z1427,(R Z2673 u50 50),Z3803⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R Z1794 u97 97) u103 103),Z2886,Z4039⟩,⟨Z1064,Z2065,(R (R Z3122 u123 123) u128 128),Z1064⟩⟩,⟨⟨(R u65 Z239 65),Z1264,Z2348,Z3615⟩,⟨(R u15 Z525 15),(R u94 Z1479 94),(R (R Z2722 u55 55) u61 61),Z3840⟩,⟨Z937,(R u98 Z1841 98),(R (R Z2933 u59 59) u61 61),Z4069⟩,⟨Z1129,Z2109,(R u63 Z3266 63),Z1129⟩⟩,⟨⟨(R u39 Z310 39),(R u94 (R u82 Z1319 82) 94),Z2488,Z3684⟩,⟨(R u15 Z622 15),(R u94 Z1542 94),Z2767,Z3883⟩,⟨(R Z969 u81 81),Z1905,Z2972,(R (R Z4135 u48 48) u112 112)⟩,⟨Z1182,Z2170,Z3339,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1213,(R Z2222 u123 123),Z3517⟩,⟨Z403,(R u12 Z1400 12),(R Z2641 u123 123),Z3763⟩,⟨(R Z670 u79 79),(R u98 Z1736 98),(R u127 Z2841 127),Z3955⟩,⟨Z1038,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3088,Z1038⟩⟩,⟨⟨Z194,Z1236,(R (R Z2302 u47 47) u61 61),Z3575⟩,⟨(R u12 Z460 12),(R Z1441 u76 76),Z2681,Z3809⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),(R u34 Z1802 34),Z2897,Z4045⟩,⟨(R Z1072 u81 81),Z2077,(R (R Z3199 u30 30) u61 61),(R Z1072 u81 81)⟩⟩,⟨⟨Z276,Z1274,Z2363,Z3619⟩,⟨Z554,(R u94 Z1528 94),Z2732,Z3858⟩,⟨Z950,(R u39 Z1855 39),Z2946,Z4077⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2115 u97 97),(R u63 Z3273 63),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z317 15),(R u94 (R u82 Z1332 82) 94),Z2525,Z3703⟩,⟨(R u15 Z630 15),(R u94 Z1548 94),Z2781,Z3900⟩,⟨(R u18 Z983 18),(R u34 Z1916 34),(R Z2991 u50 50),(R (R Z4139 u48 48) u112 112)⟩,⟨Z1189,(R (R Z2193 u47 47) u59 59),Z3417,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1217,(R u12 Z2233 12),Z3538⟩,⟨(R u1 Z420 1),Z1407,(R Z2645 u123 123),Z3787⟩,⟨(R u94 Z713 94),(R u39 Z1751 39),(R Z2855 u103 103),Z4019⟩,⟨(R Z1046 u17 17),(R u39 Z2017 39),(R Z3094 u59 59),(R Z1046 u17 17)⟩⟩,⟨⟨(R u1 Z212 1),Z1247,(R Z2325 u125 125),Z3589⟩,⟨(R (R Z509 u66 66) u76 76),(R Z1446 u76 76),Z2692,Z3823⟩,⟨(R u82 Z907 82),(R u98 Z1827 98),(R Z2907 u128 128),Z4050⟩,⟨(R u18 Z1083 18),(R Z2088 u33 33),(R u94 Z3221 94),(R u18 Z1083 18)⟩⟩,⟨⟨Z293,(R Z1283 u81 81),Z2375,Z3635⟩,⟨(R (R Z561 u76 76) u79 79),(R u94 Z1533 94),(R Z2747 u125 125),Z3868⟩,⟨Z960,Z1886,(R (R Z2959 u123 123) u125 125),Z4120⟩,⟨Z1162,(R u34 Z2125 34),Z3321,Z1162⟩⟩,⟨⟨Z329,(R (R Z1363 u31 31) u59 59),Z2594,Z3719⟩,⟨(R u15 Z634 15),(R (R (R Z1627 u16 16) u30 30) u31 31),Z2788,(R (R Z3909 u48 48) u112 112)⟩,⟨(R u82 Z1000 82),(R u98 Z1936 98),Z2997,Z4156⟩,⟨Z1196,Z2200,Z3460,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1201,Z2209,Z3467⟩,⟨(R (R Z352 u79 79) u103 103),Z1370,(R (R Z2620 u55 55) u59 59),Z3735⟩,⟨Z654,(R u94 Z1644 94),Z2799,Z3916⟩,⟨(R u82 Z1011 82),(R u98 Z1948 98),(R Z3015 u114 114),Z4162⟩⟩,⟨⟨(R u12 Z146 12),Z1225,(R (R Z2271 u76 76) u112 112),Z3546⟩,⟨(R u65 Z440 65),Z1421,Z2655,Z3799⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z1780,(R Z2881 u55 55),Z4032⟩,⟨Z1058,Z2056,(R (R Z3118 u123 123) u128 128),Z1058⟩⟩,⟨⟨(R u65 Z233 65),(R Z1259 u17 17),Z2335,Z3596⟩,⟨(R u15 (R u12 Z519 12) 15),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2700,Z3835⟩,⟨Z926,(R u98 Z1838 98),Z2921,Z4061⟩,⟨(R u82 Z1115 82),Z2102,(R u127 Z3260 127),(R u82 Z1115 82)⟩⟩,⟨⟨(R u15 Z305 15),(R u18 Z1297 18),(R Z2381 u112 112),Z3680⟩,⟨(R (R u12 Z590 12) u16 16),(R u94 Z1539 94),Z2753,Z3880⟩,⟨(R Z965 u81 81),(R (R Z1900 u97 97) u103 103),(R (R Z2964 u123 123) u125 125),Z4129⟩,⟨(R Z1179 u95 95),(R u98 Z2154 98),Z3333,(R Z1179 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1210,(R Z2219 u123 123),Z3495⟩,⟨Z388,(R (R Z1392 u95 95) u123 123),Z2632,Z3741⟩,⟨(R Z666 u79 79),(R u34 Z1723 34),(R Z2805 u114 114),Z3946⟩,⟨Z1025,(R u39 Z1971 39),Z3082,Z1025⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1229,(R (R Z2297 u47 47) u61 61),Z3561⟩,⟨(R u65 Z449 65),Z1429,Z2678,Z3805⟩,⟨Z817,(R (R Z1795 u97 97) u103 103),Z2888,Z4040⟩,⟨Z1065,Z2067,(R Z3123 u128 128),Z1065⟩⟩,⟨⟨Z244,Z1265,(R Z2351 u48 48),Z3616⟩,⟨(R u15 Z529 15),(R u94 Z1481 94),(R (R Z2724 u55 55) u61 61),Z3841⟩,⟨(R Z941 u17 17),Z1850,(R (R Z2934 u59 59) u61 61),(R (R Z4070 u48 48) u112 112)⟩,⟨Z1130,(R Z2111 u97 97),(R u63 Z3268 63),Z1130⟩⟩,⟨⟨(R u15 Z314 15),(R u82 Z1323 82),Z2499,Z3686⟩,⟨Z624,(R u94 Z1545 94),Z2768,Z3884⟩,⟨Z970,(R u34 Z1906 34),Z2977,(R (R Z4136 u48 48) u112 112)⟩,⟨Z1184,Z2174,Z3341,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1214,Z2223,Z3521⟩,⟨Z404,Z1401,(R Z2642 u123 123),Z3765⟩,⟨(R (R Z694 u16 16) u30 30),(R u98 Z1739 98),(R u127 Z2843 127),Z3956⟩,⟨Z1039,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3089,Z1039⟩⟩,⟨⟨(R u1 Z205 1),Z1239,Z2307,Z3577⟩,⟨(R u12 Z471 12),(R Z1443 u76 76),Z2682,Z3810⟩,⟨(R u18 Z894 18),(R u34 Z1813 34),Z2901,Z4046⟩,⟨(R Z1074 u81 81),Z2080,(R (R Z3200 u30 30) u61 61),(R Z1074 u81 81)⟩⟩,⟨⟨Z281,Z1277,Z2364,Z3620⟩,⟨Z558,(R u94 Z1529 94),Z2733,Z3860⟩,⟨Z951,(R u39 Z1866 39),Z2947,Z4078⟩,⟨(R (R Z1154 u31 31) u55 55),Z2117,Z3317,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1341,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3704⟩,⟨(R u15 Z631 15),(R u94 Z1551 94),Z2782,Z3902⟩,⟨(R u82 Z997 82),(R u34 Z1917 34),Z2992,(R (R Z4140 u48 48) u112 112)⟩,⟨Z1190,(R (R Z2195 u47 47) u59 59),Z3434,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1218,(R u12 Z2239 12),Z3539⟩,⟨(R u1 Z421 1),(R u12 Z1410 12),(R Z2646 u123 123),Z3789⟩,⟨(R u94 Z717 94),(R u39 Z1752 39),Z2859,Z4024⟩,⟨(R Z1048 u17 17),(R u39 Z2018 39),(R Z3096 u59 59),(R Z1048 u17 17)⟩⟩,⟨⟨(R u1 Z213 1),Z1248,(R Z2326 u125 125),Z3591⟩,⟨Z512,Z1447,Z2693,Z3826⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),(R Z2909 u128 128),Z4055⟩,⟨(R u82 Z1103 82),(R Z2089 u33 33),(R u94 Z3222 94),(R u82 Z1103 82)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1285 u81 81),(R Z2376 u112 112),Z3639⟩,⟨(R u12 Z575 12),(R u94 Z1534 94),(R Z2748 u125 125),Z3873⟩,⟨Z961,Z1887,(R (R Z2960 u123 123) u125 125),Z4123⟩,⟨Z1167,(R u34 Z2134 34),Z3323,Z1167⟩⟩,⟨⟨Z332,(R (R Z1364 u31 31) u59 59),Z2598,Z3721⟩,⟨Z637,(R (R (R Z1629 u16 16) u30 30) u31 31),Z2789,Z3912⟩,⟨(R u82 Z1007 82),(R u98 Z1937 98),Z2998,Z4157⟩,⟨Z1197,Z2201,Z3462,Z1197⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
