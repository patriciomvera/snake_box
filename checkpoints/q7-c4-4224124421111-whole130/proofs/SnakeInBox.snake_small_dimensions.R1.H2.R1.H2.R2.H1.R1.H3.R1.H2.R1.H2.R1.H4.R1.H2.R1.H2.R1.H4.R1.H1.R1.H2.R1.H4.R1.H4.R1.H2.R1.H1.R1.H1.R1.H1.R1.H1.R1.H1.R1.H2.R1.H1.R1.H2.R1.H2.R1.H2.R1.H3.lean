import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2576200 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 1396146674501730326) (lf 122060287901856) (lf 3514795)) (node (lf 117110136316053) (lf 4094124061) (lf 130307900334251) (lf 16241524850)) (node (lf 2214830105) (lf 7047094345) (lf 8121131123) (lf 15704899690)) (node (lf 97318524510375) (lf 7852499029) (lf 3277077) (lf 136355548954736))) (node (node (lf 891803995751907463) (lf 66524279136297) (lf 1876195) (lf 3457387)) (node (lf 100065759912070) (lf 35738222010401) (lf 132507057873101) (lf 136349643374616)) (node (lf 352291) (lf 112163810721930) (lf 66528305946681) (lf 12482797626)) (node (lf 131953275027600) (lf 188022394601542) (lf 3326245) (lf 131953275027600))) (node (node (lf 112159850864778) (lf 136901614297241) (lf 1044962122311188646) (lf 3408249)) (node (lf 1269787) (lf 1597507) (lf 13577380161132188794928) (lf 1425443)) (node (lf 127005875364007) (lf 15906611405) (lf 7852630109) (lf 133053792796736)) (node (lf 133602810945683) (lf 14564270233) (lf 3391803) (lf 133602810945683))) (node (node (lf 10403094675) (lf 103916399648939) (lf 136904835915977) (lf 3539327)) (node (lf 85837127663781805736280076) (lf 1876169) (lf 64329148424243) (lf 15704342563)) (node (lf 1342130966025822242) (lf 16174948497) (lf 8657969217) (lf 15704342629)) (node (lf 7852171285) (lf 6241820701) (lf 3457359) (lf 7852171285)))) (node (node (node (lf 1597575) (lf 100617327796375) (lf 106993846205060452603936802) (lf 3342691)) (node (lf 1237015) (lf 4094074909) (lf 1071986469458690218) (lf 10939990040)) (node (lf 88521223381137) (lf 15638012103) (lf 8121131093) (lf 102266795671606)) (node (lf 130853696299178) (lf 16443416787) (lf 3375389) (lf 130853696299178))) (node (node (lf 109961364504713) (lf 66524279119897) (lf 1892455) (lf 3375473)) (node (lf 48930482233367) (lf 11806492703664571351072) (lf 16175194343) (lf 100066027552796)) (node (lf 1400995) (lf 5167996941) (lf 13872528070710125068344) (lf 126456320278586)) (node (lf 63225878454323) (lf 1777753) (lf 3309867) (lf 63225878454323))) (node (node (lf 936836693155217544) (lf 136902151184537) (lf 66528037642343) (lf 3187075)) (node (lf 3959644179) (lf 811075) (lf 132507057856721) (lf 12482723875)) (node (lf 1035927981531652258) (lf 663627) (lf 1711438234930479164) (lf 1876163)) (node (lf 133603213598867) (lf 6241804363) (lf 3350935) (lf 133603213598867))) (node (node (lf 12013723795) (lf 103366643826858) (lf 1117020816129425608) (lf 1335440)) (node (lf 121506572181645) (lf 1026937276964864194) (lf 1666395641519685682) (lf 16241279011)) (node (lf 129205167022219) (lf 7718215763) (lf 3260675) (lf 16241279077)) (node (lf 16443154611) (lf 121510263619740) (lf 3424599) (lf 16443154611)))) (node (node (node (lf 1335443) (lf 101167352037526) (lf 8634112179769926238370) (lf 3539303)) (node (lf 3691192343) (lf 106115557187741) (lf 1941613) (lf 105563317338136)) (node (lf 10805813393) (lf 15638143177) (lf 136905641320629) (lf 12214640694)) (node (lf 62126769446957) (lf 14564368533) (lf 3440927) (lf 62126769446957))) (node (node (lf 11476885643) (lf 66524279021593) (lf 1612345848116068390) (lf 3482023)) (node (lf 84628054252200188107210760) (lf 106115557105825) (lf 16040911023) (lf 13087506460)) (node (lf 1482915) (lf 7315496973) (lf 136905641107641) (lf 136351925076026)) (node (lf 92484965266054652776169490) (lf 5973286937) (lf 3309875) (lf 92484965266054652776169490))) (node (node (lf 1812111379) (lf 1116998273120764056) (lf 66527500754985) (lf 3416479)) (node (lf 102814874558611) (lf 1859779) (lf 1085498367919587536) (lf 1597475)) (node (lf 3825541159) (lf 1712209) (lf 3129472) (lf 16107044931)) (node (lf 1482805) (lf 190221686292506) (lf 3522881) (lf 1482805))) (node (node (lf 14161436819) (lf 1548349) (lf 59930564976683) (lf 12886081600)) (node (lf 8117414155484147122316) (lf 843847) (lf 134706483585203) (lf 12215238710)) (node (lf 8633913991695749628042) (lf 133604958691475) (lf 3350935) (lf 128658296356966)) (node (lf 12685058197) (lf 14967054545) (lf 3178841) (lf 12685058197)))) (node (node (node (lf 11208302727) (lf 66524279136309) (lf 827491) (lf 3342697)) (node (lf 100615582834835) (lf 103916332548252) (lf 7584194637) (lf 126454038577176)) (node (lf 12953329817) (lf 1663051) (lf 1117027413064843444) (lf 131953610063926)) (node (lf 132504104607919) (lf 9003002018649834406036) (lf 3195173) (lf 132504104607919))) (node (node (lf 147339658756109) (lf 101717107974297) (lf 128108608413863) (lf 3309941)) (node (lf 7969714099905612644488) (lf 106115490054304) (lf 62129722499121) (lf 128653330300956)) (node (lf 56628540153895) (lf 15906480331) (lf 136905573990584) (lf 15369502784)) (node (lf 100617462112403) (lf 16711885013) (lf 3522871) (lf 100617462112403))) (node (node (lf 3422773267) (lf 1414163272303001642) (lf 108807751456828358694338600) (lf 3408255)) (node (lf 102265051635850) (lf 1679555) (lf 1085497268139327664) (lf 1335397)) (node (lf 7046897705) (lf 14027432081) (lf 1056881) (lf 16643981379)) (node (lf 7852171315) (lf 761941) (lf 3342661) (lf 7852171315))) (node (node (lf 86321931657363) (lf 4362575931) (lf 1630362445917274154) (lf 1876112)) (node (lf 270359) (lf 5436416071) (lf 134156727763122) (lf 1597614)) (node (lf 4094042157) (lf 5973385299) (lf 3547567) (lf 131957099724906)) (node (lf 31339772796951) (lf 14564335777) (lf 3473755) (lf 31339772796951))))) (node (node (node (node (lf 1138823) (lf 1396146124410372118) (lf 120960776274080) (lf 3162467)) (node (lf 117110136348821) (lf 4362575925) (lf 130307900137643) (lf 16644178040)) (node (lf 4362346525) (lf 7047159881) (lf 66528306159669) (lf 16107552880)) (node (lf 131403519221927) (lf 7852433429) (lf 3375385) (lf 136355683172466))) (node (node (lf 84122371432583) (lf 66524279136281) (lf 1908965) (lf 3539307)) (node (lf 100065692762246) (lf 35738221944865) (lf 130307833233612) (lf 10469269532)) (node (lf 417827) (lf 128656485138570) (lf 66527500640313) (lf 13087752250)) (node (lf 131954281685136) (lf 188022394601494) (lf 3309863) (lf 131954281685136))) (node (node (lf 112160656171146) (lf 106115288703129) (lf 1071984270166769830) (lf 3424633)) (node (lf 3959660571) (lf 581699) (lf 13577380161131920359472) (lf 1425571)) (node (lf 127005338427527) (lf 14832738445) (lf 7852630077) (lf 136352327729216)) (node (lf 102816619585683) (lf 16711884953) (lf 3506491) (lf 102816619585683))) (node (node (lf 12013707411) (lf 103916399583387) (lf 136905372803273) (lf 10201727000)) (node (lf 121506840682651) (lf 1745101) (lf 63228563054643) (lf 15704809578)) (node (lf 102816082649227) (lf 1080978823225868432) (lf 3162371) (lf 15705350250)) (node (lf 12416622771) (lf 6241755165) (lf 3490127) (lf 12416622771)))) (node (node (node (lf 1204363) (lf 828762948696850582) (lf 106994141352965631956762658) (lf 3424615)) (node (lf 1677910035) (lf 4094009373) (lf 1071986469458493610) (lf 11678187544)) (node (lf 106113677893785) (lf 14564335817) (lf 8121131061) (lf 105565330604086)) (node (lf 130853696299174) (lf 14295916693) (lf 3522845) (lf 130853696299174))) (node (node (lf 10403029131) (lf 35737953443865) (lf 57731273482311) (lf 3408241)) (node (lf 48932092846103) (lf 11806492703664571285536) (lf 16175194287) (lf 102265050841116)) (node (lf 1466531) (lf 6241787981) (lf 13872528070709319761976) (lf 128655343566906)) (node (lf 32439284424723) (lf 8120901717) (lf 3211569) (lf 32439284424723))) (node (node (lf 936845490254913676) (lf 864792845495992472) (lf 62129454243913) (lf 3219847)) (node (lf 221203) (lf 1630403) (lf 132507057856689) (lf 12483584058)) (node (lf 1035923583015338118) (lf 663623) (lf 1711438234930348092) (lf 15435874371)) (node (lf 6863008549520194945170) (lf 6241804315) (lf 3375425) (lf 6863008549520194945170))) (node (node (lf 14161207443) (lf 103366643826842) (lf 1117024664621449416) (lf 1425552)) (node (lf 8117288054694580748428) (lf 1630279) (lf 1666395090623021106) (lf 16241680498)) (node (lf 837765199679471754) (lf 942163) (lf 3285391) (lf 16242221170)) (node (lf 12685090997) (lf 14967087321) (lf 3473751) (lf 12685090997)))) (node (node (node (lf 1597587) (lf 100617260679318) (lf 8929260084949279064226) (lf 3178857)) (node (lf 3691175955) (lf 103916399665309) (lf 7584194667) (lf 13087473688)) (node (lf 12953329821) (lf 14564270217) (lf 134706483601589) (lf 15369420854)) (node (lf 62126769446953) (lf 16443482325) (lf 3490079) (lf 62126769446953))) (node (node (lf 13624369291) (lf 94298575369917379513745432) (lf 1612345298024710182) (lf 3391859)) (node (lf 119309428007063) (lf 106115288670369) (lf 1974385) (lf 10469810204)) (node (lf 1876149) (lf 100344827939109294114947084) (lf 136904835801273) (lf 12885450816)) (node (lf 92487031301390908245950482) (lf 8120901657) (lf 3424567) (lf 92487031301390908245950482))) (node (node (lf 3422724115) (lf 1531963) (lf 66528037642313) (lf 3441021)) (node (lf 102814874558603) (lf 630857) (lf 1085498367919587504) (lf 1335363)) (node (lf 7046766631) (lf 7583965261) (lf 1958111) (lf 16107724912)) (node (lf 3825639475) (lf 190221686226970) (lf 3547567) (lf 3825639475))) (node (node (lf 7748434236364146507923) (lf 35738222026805) (lf 58830516477995) (lf 1179715)) (node (lf 8117414157133615890572) (lf 126457260597442) (lf 133605898215603) (lf 12483674170)) (node (lf 3288703019) (lf 116562394103954) (lf 3449251) (lf 131956831289446)) (node (lf 16443220149) (lf 14967054497) (lf 3359067) (lf 16443220149)))) (node (node (node (lf 11208417415) (lf 35737953558569) (lf 860261) (lf 3359083)) (node (lf 100615582834823) (lf 105565801316508) (lf 7584194605) (lf 128653061865496)) (node (lf 12953329809) (lf 630859) (lf 2039929) (lf 133053121708086)) (node (lf 132503030849681) (lf 5973368903) (lf 3227941) (lf 132503030849681))) (node (node (lf 86321394720907) (lf 136901614297269) (lf 131407143526567) (lf 3342709)) (node (lf 7969822190145161576596) (lf 106115489988768) (lf 62129454063665) (lf 131951865233436)) (node (lf 1324087979945549858) (lf 14832771277) (lf 136904768684216) (lf 126456722931776)) (node (lf 133602945179827) (lf 14564368537) (lf 3178809) (lf 133602945179827))) (node (node (lf 5570256915) (lf 1414163272303001626) (lf 108807751488355205353373736) (lf 3441023)) (node (lf 102264984453258) (lf 1745091) (lf 1990771) (lf 1876131)) (node (lf 1400875) (lf 132505178579089) (lf 1056833) (lf 16644595832)) (node (lf 4094107701) (lf 6241820701) (lf 3490125) (lf 4094107701))) (node (node (lf 99516339626131) (lf 33539064504349) (lf 1630361895557480490) (lf 15436218470)) (node (lf 221207) (lf 5973286983) (lf 1099011914909499570) (lf 1425509)) (node (lf 7315267629) (lf 6241820755) (lf 3383707) (lf 133056611369066)) (node (lf 30239992635415) (lf 122060556402896) (lf 3490139) (lf 30239992635415))))) (node (node (node (node (lf 1204359) (lf 101717107957927) (lf 1859683) (lf 3260771)) (node (lf 954862087250813074) (lf 4362575917) (lf 131407411962027) (lf 85772107743256)) (node (lf 4362346521) (lf 14027399367) (lf 7852679253) (lf 16241770610)) (node (lf 96768768688294) (lf 14564368595) (lf 3490073) (lf 96768768688294))) (node (node (lf 110511187435657) (lf 35737953542169) (lf 1941733) (lf 3244397)) (node (lf 1253401) (lf 35737953509409) (lf 131957302001868) (lf 10940022812)) (node (lf 811043) (lf 1679437) (lf 13872528070710125199448) (lf 12483076154)) (node (lf 1466419) (lf 188022394503190) (lf 3162411) (lf 1466419))) (node (node (lf 114908697043081) (lf 136902151184565) (lf 1071983720075411622) (lf 3449251)) (node (lf 237595) (lf 614467) (lf 132507192074449) (lf 12214255651)) (node (lf 127005875298439) (lf 15906480269) (lf 7315628093) (lf 1876035)) (node (lf 133603213631667) (lf 136903761928345) (lf 3522875) (lf 133603213631667))) (node (node (lf 14161191059) (lf 102816351084699) (lf 1117024664621465828) (lf 10470162460)) (node (lf 121506572230797) (lf 1876173) (lf 1666395641519816786) (lf 16107044899)) (node (lf 129205167055019) (lf 1728595) (lf 3187075) (lf 16107044965)) (node (lf 12685058227) (lf 14832803997) (lf 3359063) (lf 12685058227)))) (node (node (node (lf 1335435) (lf 101167352135846) (lf 106994141370980030466244642) (lf 3457383)) (node (lf 3691192343) (lf 95507501207548606221221916) (lf 1062978719843958954) (lf 100065759117336)) (node (lf 10805813401) (lf 15638077641) (lf 112434528969722038816768052) (lf 12214362166)) (node (lf 130853629149350) (lf 14832836821) (lf 3359007) (lf 130853629149350))) (node (node (lf 11476770955) (lf 66524816023593) (lf 1612345848116297798) (lf 3441009)) (node (lf 48932092911641) (lf 11806492703664302850080) (lf 16040943847) (lf 105563585773596)) (node (lf 1859747) (lf 7315529805) (lf 136905641238745) (lf 131953878499386)) (node (lf 63225878470707) (lf 5973385241) (lf 3162419) (lf 63225878470707))) (node (node (lf 936845490254913672) (lf 1116998273120780468) (lf 62129454243881) (lf 3375485)) (node (lf 483355) (lf 1663171) (lf 132507057660081) (lf 12885426211)) (node (lf 1035927981061849222) (lf 614471) (lf 1711438234393477180) (lf 15436636262)) (node (lf 8929043885775664726162) (lf 5570650139) (lf 3408193) (lf 8929043885775664726162))) (node (node (lf 12013756563) (lf 103366643761306) (lf 1925227) (lf 12214992950)) (node (lf 8117414157133615939732) (lf 598087) (lf 134706483716307) (lf 16643981347)) (node (lf 1053937981793255562) (lf 679955) (lf 3293443) (lf 16643981413)) (node (lf 12416622741) (lf 14967087313) (lf 3490135) (lf 12416622741)))) (node (node (node (lf 873787397950750854) (lf 1515577) (lf 8929278099347788546210) (lf 3260777)) (node (lf 188435) (lf 106115557138589) (lf 7315742797) (lf 10201374744)) (node (lf 106113677861009) (lf 15638012041) (lf 136905641074869) (lf 126456051843126)) (node (lf 1369155862660481064) (lf 14832803989) (lf 3522847) (lf 1369155862660481064))) (node (node (lf 13624500363) (lf 94300641405253634983526424) (lf 128108608643271) (lf 3424627)) (node (lf 119307280490633) (lf 869298094524989600) (lf 62129722695761) (lf 15369207836)) (node (lf 15302295714) (lf 14027432139) (lf 136905574121688) (lf 13087801408)) (node (lf 92487031319405306755432466) (lf 66526426767385) (lf 3473719) (lf 92487031319405306755432466))) (node (node (lf 3422740499) (lf 33539064487963) (lf 66528037642281) (lf 3359103)) (node (lf 85772310036618) (lf 11953940565911115726914) (lf 1085498367919390896) (lf 1597603)) (node (lf 3825606697) (lf 7583965257) (lf 1949918) (lf 16241279043)) (node (lf 4094074931) (lf 190221015138330) (lf 3178821) (lf 4094074931))) (node (node (lf 10182981059645284720658) (lf 35738222026797) (lf 1630362445917470794) (lf 1597584)) (node (lf 2214813719) (lf 109964519030918) (lf 134156727894226) (lf 12886327360)) (node (lf 3020251149) (lf 133055068520594) (lf 3482023) (lf 133056342933606)) (node (lf 16443154581) (lf 14966988961) (lf 3391835) (lf 16443154581)))) (node (node (node (lf 13355901063) (lf 35737953558553) (lf 893029) (lf 3391851)) (node (lf 83573018345606) (lf 1581121) (lf 7315497005) (lf 131951596797976)) (node (lf 1335331) (lf 876619) (lf 66528306077785) (lf 136351656640566)) (node (lf 132504104607889) (lf 5973270551) (lf 3260709) (lf 132504104607889))) (node (node (lf 112710479093899) (lf 106115288719513) (lf 1071984270166999238) (lf 3252619)) (node (lf 7969822190145161576584) (lf 106115221553312) (lf 13577380161132188991568) (lf 133051376877596)) (node (lf 1324114368224616482) (lf 15906513101) (lf 8658002029) (lf 128655746220096)) (node (lf 102816485367955) (lf 136903762026649) (lf 3211577) (lf 102816485367955))) (node (node (lf 5570453523) (lf 1414163272302936090) (lf 136905372803303) (lf 3473791)) (node (lf 1286173) (lf 1679561) (lf 64329148555347) (lf 15435874339)) (node (lf 58827831877675) (lf 16174948553) (lf 8658034801) (lf 15435874405)) (node (lf 7852204085) (lf 761933) (lf 3408207) (lf 7852204085))) (node (node (lf 99516339658901) (lf 4094124085) (lf 131407546245347) (lf 15704653930)) (node (lf 157232310468630) (lf 7047028807) (lf 133605831098546) (lf 1876142)) (node (lf 7315365933) (lf 6241853525) (lf 3244301) (lf 136355146301546)) (node (lf 1396146674501828646) (lf 122060556402848) (lf 3539291) (lf 1396146674501828646))))) (node (node (node (node (lf 1335431) (lf 101717107957911) (lf 63229100089443) (lf 3309923)) (node (lf 954862087519248530) (lf 4362575901) (lf 1071986469458690250) (lf 10200834072)) (node (lf 35736342732825) (lf 14564270279) (lf 7852679221) (lf 16644423800)) (node (lf 1071953480082866342) (lf 14832804051) (lf 3522841) (lf 1071953480082866342))) (node (node (lf 109960827576454) (lf 66524816023605) (lf 2007269) (lf 3285391)) (node (lf 31338296188951) (lf 11806492703664571351088) (lf 16175194347) (lf 11678220316)) (node (lf 1368227) (lf 6241755211) (lf 13872528070710125199416) (lf 15369453626)) (node (lf 32439284441139) (lf 188021991850006) (lf 3244331) (lf 32439284441139))) (node (node (lf 792721505079361672) (lf 136901614280857) (lf 1908841) (lf 3539321)) (node (lf 3959660571) (lf 680003) (lf 132507192074417) (lf 12215148598)) (node (lf 819750800901554310) (lf 8707854109071898132620) (lf 1711438234930479196) (lf 1597541)) (node (lf 133602945163411) (lf 1117012018828214424) (lf 3326269) (lf 133602945163411))) (node (node (lf 10403111059) (lf 846779546229620890) (lf 1080992019110461640) (lf 1179683)) (node (lf 121508719763613) (lf 1876181) (lf 1666395641519816754) (lf 16107462768)) (node (lf 129204361715851) (lf 696403) (lf 3227907) (lf 16108003440)) (node (lf 12148170901) (lf 14832738461) (lf 3408215) (lf 12148170901)))) (node (node (node (lf 1597579) (lf 101167352135830) (lf 133606435250403) (lf 3506535)) (node (lf 204823) (lf 106115557187765) (lf 1071985919098699946) (lf 102264782405656)) (node (lf 106113677893777) (lf 14027399305) (lf 136905641320661) (lf 13087719478)) (node (lf 1450033) (lf 16443449557) (lf 3408159) (lf 1450033))) (node (node (lf 13624254603) (lf 66524816023577) (lf 1612345848116297766) (lf 3457393)) (node (lf 84628054252200188107210772) (lf 106115557171377) (lf 16040943791) (lf 10469531676)) (node (lf 10773348927599370633250) (lf 7315628109) (lf 136905641238713) (lf 133053390143546)) (node (lf 63225878437907) (lf 8120901705) (lf 3277107) (lf 63225878437907))) (node (node (lf 1204243) (lf 1116994424628740248) (lf 66527500755017) (lf 3391869)) (node (lf 3959644179) (lf 1728707) (lf 132506789224625) (lf 12886237248)) (node (lf 3288670247) (lf 183623811153990) (lf 1711431637323710524) (lf 15705071722)) (node (lf 8929061900174174208146) (lf 190221686292554) (lf 3440961) (lf 8929061900174174208146))) (node (node (lf 14161240211) (lf 102816283967642) (lf 59930565173291) (lf 12483428410)) (node (lf 8117414157133615939724) (lf 6912811079) (lf 134706483716275) (lf 16644333688)) (node (lf 1053944578863022218) (lf 7718199315) (lf 3326211) (lf 16644874360)) (node (lf 16443187381) (lf 14967087265) (lf 3539287) (lf 16443187381)))) (node (node (node (lf 10134560903) (lf 35737953558581) (lf 1876069) (lf 3309929)) (node (lf 450583) (lf 105565801365684) (lf 7315742765) (lf 15369175064)) (node (lf 10805780625) (lf 8560262142083443769480) (lf 1103514964915290292) (lf 128655075131446)) (node (lf 106114751783057) (lf 16443416725) (lf 3178789) (lf 106114751783057))) (node (node (lf 147337511141389) (lf 106115288719541) (lf 128108608643239) (lf 3506547)) (node (lf 6789122479188201341064) (lf 106115490054320) (lf 62129722695729) (lf 126454307012636)) (node (lf 1368103) (lf 14832738507) (lf 136905574121656) (lf 12885729344)) (node (lf 102816619602099) (lf 12691900403601361141784) (lf 3506487) (lf 102816619602099))) (node (node (lf 5570224147) (lf 33539064422427) (lf 108807456308923179341512744) (lf 3383707)) (node (lf 102265051635858) (lf 1646787) (lf 1085498367650955440) (lf 1876003)) (node (lf 3288670217) (lf 16174948557) (lf 1056889) (lf 16241942642)) (node (lf 3557187605) (lf 1810525) (lf 3293509) (lf 3557187605))) (node (node (lf 10182981059645553156114) (lf 35738222026781) (lf 1630362445917470762) (lf 1179749)) (node (lf 270363) (lf 1646665) (lf 134156727894194) (lf 1425475)) (node (lf 7315234859) (lf 1744981) (lf 3514795) (lf 136354877866086)) (node (lf 1499191) (lf 14832836769) (lf 3440987) (lf 1499191)))) (node (node (node (lf 13356032135) (lf 66524816023607) (lf 958565) (lf 3441003)) (node (lf 100065759912082) (lf 35738222010417) (lf 110016382146554406048989228) (lf 133051108442136)) (node (lf 319523) (lf 129206375243915) (lf 66528306077753) (lf 105565599039546)) (node (lf 105564995960976) (lf 5570617367) (lf 3309861) (lf 105564995960976))) (node (node (lf 112710479126669) (lf 136902151184567) (lf 1071984270166999206) (lf 3375481)) (node (lf 7969822190145161560200) (lf 869298094524989600) (lf 13577380161132188991536) (lf 136349911810076)) (node (lf 100617059360903) (lf 14027432077) (lf 8657936477) (lf 131954281152576)) (node (lf 133603213615283) (lf 16711885001) (lf 3359035) (lf 133603213615283))) (node (node (lf 10134659219) (lf 1414162721943142426) (lf 132506789404873) (lf 3506559)) (node (lf 85837127663781805736280084) (lf 1745097) (lf 64329148555315) (lf 15436374118)) (node (lf 1342104577746755618) (lf 14027399313) (lf 8658034753) (lf 15436914790)) (node (lf 4094074901) (lf 761885) (lf 3440975) (lf 4094074901))) (node (node (lf 117108525703317) (lf 4094124077) (lf 130307900334283) (lf 16107307120)) (node (lf 1318945) (lf 5973352521) (lf 2007157) (lf 15436464230)) (node (lf 7315234829) (lf 7852466261) (lf 3227925) (lf 133057014022256)) (node (lf 1396146674501828630) (lf 122060556337312) (lf 3318163) (lf 1396146674501828630))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e1608f8125085d 0x16323c3c30b05d1 0x1e262e5858d8cae 0x195c2e5478b81fa) (w 0x1e3e06680fc8f1b 0x9aa2e8c5790ba1 0x191432147918182 0x18b22e7c5cf0f27)) (q (w 0x10f2316c6430c8a 0x112437f4643881e 0x1e5e22485248f2b 0x15423ccc0cd0e51) (w 0x19522bdc57b0caa 0x195c2df479b8cae 0x175c2ff859e8b7f 0x18323cec2d5025e))) (q (q (w 0x1e86219879f8aea 0x15443cdc79b0c7d 0x121a3d2c7970f47 0x83a3d3c2cd05a2) (w 0xcd43c347a9842a 0x1eb632b86288f57 0x1ebe2a884c30caa 0x6323d8c5790b29)) (q (w 0x4fc10847b382ca 0x197c2a847b58136 0x15442bc86608f6f 0x1aea3ddc5950f73) (w 0xbac1d047bd84ee 0x1f06044820e8f7f 0x523e1c1430885 0x16b23e2c12b0392)))) (q (q (q (w 0x4bc0d985970c92 0x16b613c82a68367 0x12fa3e3c1ef0a31 0x124c224852b0c5a) (w 0x9c43c847c98aae 0x1f2e0f181ca8f23 0x15fa3e6c5bf0b95 0x10fa2bfc57d0c7a)) (q (w 0x90c09a47cf8282 0x1f4e31885e08fa3 0x178a3eac35d0801 0x15cc2d947d78c02) (w 0x193c32885cc8ae7 0x173632b85f28b67 0x17022e1c5770b85 0x1f662c785c18ca2))) (q (q (w 0x19322e1c5c30bf5 0x1b3c00a47db8b9a 0x1b2c00a46cf8e6a 0xa6415c46cb8e46) (w 0x1f7e32d85508fbb 0x35a3dcc7b90b71 0x5206bc0d90016 0x173c29440d98db6)) (q (w 0x1b6e32285e88b9f 0x17923f0c3a50b22 0x1f9631f87e38cae 0x15cc2c847e7874a) (w 0x1c3c36380148fd3 0x1fae0a082128d8f 0x164a3f6c6510c9d 0x192c2cc45778aee))))) (q (q (q (q (w 0x83a3f7c12f0b7a 0x15ac2d747f18482 0xb522b5c59d036a 0x15c42d047f38baa) (w 0x58c0c64571825e 0x1fd628881348b43 0x10843fbc42709ed 0x1fee01882688ff3)) (q (w 0xada3fec1650915 0x103c24447ff8332 0x200e0a0818a9003 0x179c402c6510be9) (w 0x156c2ab8742900f 0x202e3cf85ea9013 0x2036093812b0419 0x60c407c1e50419))) (q (q (w 0x4d2408c80d026a 0x20364068141101e 0x203e0a084b10885 0x1952409c1410319) (w 0x1e362a882ab0f1a 0x9dc3974815850e 0xdac3a048178d7a 0x206e14386a69033)) (q (w 0x207616582d10889 0x8d240fc4490861 0x5211ac76d0fde 0x21a3f7c6c30df2) (w 0x109c27a408783ce 0x49c0a548218842 0x134c18684689047 0x180432f482589aa)))) (q (q (q (w 0xa3c0db8268904f 0x108c21385369053 0xc2c18884d69057 0x15d62ba862e905b) (w 0x3c019848b0829 0x109419e84a4905f 0x20ce0c7818a9063 0x186a31ac6450c69)) (q (w 0xaa230dc4770f5a 0xa622d9c54b0b66 0x109425147ad83d6 0x78c0f5826a906b) (w 0x19063f68640906f 0x20e615487cd04b5 0x165c41dc6490ac5 0x18ca41ec12f0002))) (q (q (w 0xc4c01346338ca2 0x1df410f873c8627 0x15942b18000907f 0x15963f6862a8ac7) (w 0x62a315c50109d1 0x87c35048418032 0x1f3412e4843843a 0x52609381488f9b)) (q (w 0x2116378821f0de9 0x152a2bcc5790b89 0x101424348478a02 0x4b421084129093) (w 0x212e2df864c8827 0x21360188033091d 0x622427c21f0559 0x9ac0b5485182ca)))))) (q (q (q (q (q (w 0x2156318862090a7 0x187242bc1ad04b5 0x15e412c461d8ca2 0x216e24884d090b3) (w 0x130242ec4470859 0x124c2a6485f831e 0x218e111874290c3 0x1ab2432c6450c15)) (q (w 0x14d43a148678502 0x1342434c4ff0a02 0xefc174486b88d2 0x14ec0f7851690db) (w 0xecc294486f8a6a 0x1cec203873c90e3 0x21d6223853a90e7 0x14d243bc1e30495))) (q (q (w 0x59c0c6487988ce 0x21f642a847890f7 0x5243fc8230425 0xaea344c6930d12) (w 0x684440c2bd03d6 0x441d85d48343 0x79415c45d585aa 0x10423e5c7cb0396)) (q (w 0x20f241dc4b1095e 0x14620d5c1a70356 0x20ec27b488383e6 0xfa20d0c1a103ca) (w 0xd7417448858522 0x14d4213886e910f 0x222e0e282129113 0x2236200833b07f9)))) (q (q (q (w 0x223e16e82e3078e 0x1eae1ff87ab07f9 0xff2448c1c504dd 0x1042449c3ff0616) (w 0xc1c17a44118842 0x225e1c984f4912b 0x20022b5c56b025d 0x5fc3ce4801895a)) (q (w 0x89c11683830662 0x37c070854b0a9a 0x172c2c4864d0552 0xcc604780fc82ff) (w 0x83a44cc1c509f9 0x19442c7489b8372 0x15443cd8528913b 0x196244fc5010f37))) (q (q (w 0x15441e788a1900a 0x229618d85d49147 0x40c14380c502fd 0xc1422148a78abe) (w 0x103c27a48a9861a 0xcc43ec825c9157 0xa1c15447d98186 0x173c15448ad8ab6)) (q (w 0x4441b145cf8abe 0xb8c16f83fb07fa 0x128e1a084a2915f 0x135a458c49308e9) (w 0xae2459c55308ba 0x22742fa48b58216 0x1eae2a987aa913b 0x25445bc3670ba9))))) (q (q (q (q (w 0x22da45cc3a50742 0x113409d48b786da 0x154245dc433085a 0x22fe31888bd8cba) (w 0x168c45d860d8c1a 0xbc4000856d0bfe 0x112c45b83a7012a 0x19142f4860b085a)) (q (w 0x22ee18d82f10cb6 0x23061e083bb05d1 0x14ac0c7844709ad 0x21b2461c22f055a) (w 0xd5c443486d8772 0xc7406283d2910f 0x1444159824a918b 0x131e26385350a76))) (q (q (w 0x17e2463c4a309a1 0x9a2310c6210c62 0x3f2464c1e903e6 0x180431b48cb8186) (w 0x13da31bc5fb09ca 0x7a409a48cd838a 0xdcc467c4f509fa 0x234620782f505be)) (q (w 0x4d2469c5130269 0x234c27b88d58376 0x1be41b948d785d2 0x51c46b82df119e) (w 0x1be437e86c3088a 0xc7c468840f0aa6 0x1be437e86c3091e 0x2346005840f0aa6)))) (q (q (q (w 0x13f40b485130395 0x1b0c20788d109ea 0x69427c45138016 0x1ee63dc81fe91a3) (w 0x45c05d80810269 0x78c27c40818776 0x1f463e8824d03de 0x14a40ff84ff11a1)) (q (w 0x195c300863f0b6e 0xecc1d285e50bda 0x144c37f808d05e2 0x2346378868b0446) (w 0x19aa46bc7bb01f9 0x1f4404048d9822e 0x20637e86c30cd6 0x2023e8c7e903fd))) (q (q (w 0x234428d800b0146 0x14e40f181348103 0x234610a81fe8fd3 0x183c21684470a6e) (w 0xe942f686010b6e 0x1a2a2dbc1a50de2 0xbc42db83bd0122 0x13e420287e90752)) (q (w 0x1bf4361850f09ea 0x2022dbc6ff0de2 0x144c2db87070aae 0x144e3f080fc8103) (w 0x22941a7832b07a5 0xebc1b685b7916e 0x22423f0c3a5074e 0x234c27a48db82d2))))))) (q (q (q (q (q (q (w 0x1bf436188dd881e 0x13e443687e891bf 0x1bf436188e18a1e 0x4ea471c6f905c6) (w 0x1034216843308a2 0x15b42ff86070b46 0x182c07e80950002 0x196c2e986450b2a)) (q (w 0x1bdc2a880cd0cc2 0x11b426d86fb0d82 0x239638382f10de6 0x17a42f080f90fc1) (w 0x194432286310bea 0x33432c865b0cba 0x238c38388e50aa2 0x1bdc46d86f305e2))) (q (q (w 0x7dc1bb86fb0d82 0x1f8604088df0dfe 0x23960e288d309f1 0x4ec2b685ff0b45) (w 0x10cc216800102a6 0x19143c7860b012a 0x1544300865b0b26 0x1bdc47286f30f6e)) (q (w 0x7dc37e86c30d82 0x154c018848f080a 0x164e46f86ff05e2 0x100c473c3610cd5) (w 0xe9438183a911d3 0x182c21680f90892 0x180432d85ed0c8a 0x35c3db855107ca)))) (q (q (q (w 0x1c1c2c980ff11ca 0x123c20282f111c6 0x1bf436187e10062 0x20446f86ff0aa6) (w 0x155c47087068103 0x1bf436180810b27 0x1542040c2e30df2 0x193c32887e18cb2)) (q (w 0x9c407886a691bf 0x23862a3854907be 0x154432a86570c9a 0xe5c1c987070aae) (w 0x11fc27a84ff0a1e 0x1244040802f0066 0x154441385ec805f 0xbc423fc3a50103))) (q (q (w 0x1a2c472c091104f 0x1fa437f83a9077a 0x143c27a84f9081e 0x9ba475c6c30dfa) (w 0x23b63e284fd0902 0x16da477c7bb0f1d 0x17841d283a7075e 0x191431885f50bd2)) (q (w 0x196432d865d0ca2 0xbc42a88097019a 0x1b0437b88ed0de6 0x5402783770df6) (w 0x1bfc38386c30df2 0x151c1ee88b68b6f 0xe941d3864d075e 0x180432a85ed0cae))))) (q (q (q (q (w 0xbc404b87b70aa2 0x16dc03684f909fe 0x1bec36086f70dfe 0x1be401780150922) (w 0x16de47587070d86 0x13f424787c502d5 0x1b0c2c948eb8aa6 0x164e17186f90dfa)) (q (w 0x18041d985ed0749 0x22404c87b70d16 0x1be400a81c700e6 0x19c43f40738d86) (w 0xe5c38382f100e6 0x1bc40e384f90a1e 0x103c37f85930b6e 0x1be4017801511d6))) (q (q (w 0x1be419040738d86 0xbe01782e300e6 0x22d2039c8df0a8d 0x194432c45b78522) (w 0x176416a464f8c9e 0x1bf436188d28bb3 0x234e04b847e916b 0x1b0c45a88d509f1)) (q (w 0xf9402148d58dfa 0x45c01180490806 0x22941a783510cd6 0xebc1d9836d0d16) (w 0x17b41d283a70752 0x25c3db86010bc6 0x1c1c17888d50de2 0x1bec36086f711c6)))) (q (q (q (w 0xbc001837705c6 0x22d427a402f8dfe 0x22d600f843e8bc7 0x1b0c46e8593005d) (w 0x1834216402f8dfa 0x1c0c306c4490b27 0x23761a883fa91ab 0x13d423ec47d0aa9)) (q (w 0x23b630085ec91d7 0x193e2a8864f0a99 0xd8a478c3df0d4d 0x129c1fd83fd022e) (w 0x23d608b840091e7 0x97c47bc5790cc1 0x174c2dc48f98aa2 0x24411187b88b73))) (q (q (w 0x178e27785e291f7 0x178c23ec47d09f9 0xbe01788eb005e 0xae22f1c28104b5) (w 0x3fc1ff48fd8232 0x164425e80fd06a2 0x17a432b86450c52 0x22fc31745e58bca)) (q (w 0xe9247fc4bd0c5f 0x19142f48901811e 0x240e34585510cb6 0xfec1d483c305e2) (w 0x156437e81e90a32 0xcf437f870311d6 0x1be417484a10682 0x208a475c02f0dfa)))))) (q (q (q (q (q (w 0x2416106820f0036 0xe9a23ec8eb08f9 0x17a42a380fd0796 0x191407f864d0b2a) (w 0x196c20186570ba6 0x15441d486550cc2 0x23e2475c09711a6 0x1bc40e286f3019a)) (q (w 0x123c27f815b11d6 0x240a483c1a509ea 0x1bf443c83a90786 0x240c30687069207) (w 0x1564483840509de 0x2412306c6ff0e06 0x23ac37887f50f8e 0xbc430684f909fe))) (q (q (w 0x1244361847d0aa6 0x156419e83410672 0xba425086ff0e06 0xbe37e86f9005e) (w 0x1b0c017840f119d 0xe2443c402f8dfa 0x1836253855488fb 0x1542467c09701f9)) (q (w 0x180432fc65f0ab2 0x17b61b283a10bda 0x11f6174886d08f9 0x88c481c7a30a55) (w 0x1a2a484c6f1120f 0x17941d0490b822e 0xbc41d9808f018a 0x23cc457868b0d4e)))) (q (q (q (w 0x1be417487030892 0x112421645e58dfa 0x1c1c487c405121b 0x13fc1d4887909ee) (w 0x17a430588e10742 0x196c32b86450c9a 0x1c403285510caa 0xd041a2837300de)) (q (w 0x124437c86fd05c6 0xbc4381802f06ca 0x1bf425248e18dfe 0x2386381855911c2) (w 0x164a488c6db0745 0x1fa422384f7080a 0x2041d047e98a6a 0x229407d83d49227))) (q (q (w 0x17d42f483a7012a 0x196432d86510c8a 0x244c1d78551122b 0x1bdc17887e90e0e) (w 0xd9437d86c30d82 0xba41c4838506ee 0x1bf437c88e10942 0x4d23f4c6ff005e)) (q (w 0x1c1c37a8539048a 0xe243f485570ab6 0x238425082e9070a 0xbc37c86fd0d86) (w 0x2386035820e8fd3 0x245e222801d0425 0x123a48cc4ad0aa9 0x1fd427b491b82d6))))) (q (q (q (q (w 0x129248ec40f00e2 0x1fa448e837305c6 0x1b0c37e86f9005e 0x12f42b28546923b) (w 0x10fc00f82f4923f 0x248e2238921887a 0x972492c46b0879 0x7cc1354927819a)) (q (w 0x1be423589209253 0x1fa420784ad123a 0x117429a491d8dfa 0x246e190891a9257) (w 0xc17a81470889 0x4d40dd81bf1236 0xe2427b84ad081e 0x1b0c48e84a105d2))) (q (q (w 0x103c01786f90dfa 0x33412f402f8fd2 0x1fa6120821084bf 0x46c2a5881b0de9) (w 0x21e420083e709fe 0x234c48dc3a907f6 0x193437f82f10dfa 0x19ac1a886550cae)) (q (w 0xd1c01f86a6923b 0x19ac48e83d707be 0x3fc200492d86a2 0x19ac1e6835901fa) (w 0x234c1d48097074e 0x174c2ca82f1069e 0x196c32285e90cc2 0x154432e86310bc2)))) (q (q (q (w 0x44435345958dfe 0x19ac1eb83df0f56 0x15442ca891d125a 0x165637e86f905d2) (w 0x1c0c2ac86f10aaa 0x119c29d47ab805e 0x19142f488b8923b 0xd54335891b0cb6)) (q (w 0x1bec36086f706a2 0xbc438183250dfa 0x195432b864d0dfe 0x1bcc0ad825e9173) (w 0x13f444c848d034a 0xd3c18c88bb080a 0x1bec36086f71172 0x174c2e282f103ee))) (q (q (w 0x197431885e10cc2 0x1c0c2ac86ff0aa2 0x444335425f805e 0x22e61a883ff0b8b) (w 0xfec48dc3590cd5 0xd3c1e483a10752 0xf5c1ef86a71172 0x18c42f485e104be)) (q (w 0x154432d865d0c8a 0x1bfc17887030ab2 0x14440dd84f884bf 0x1eac12f82e89173) (w 0x151a12fc6fd0df2 0xea425a887909fe 0x195c32688d3085a 0x196c322860b0caa)))))))) (q (q (q (q (q (q (q (w 0x101421647ab8aa2 0xc6445284870606 0x12d4475492d869e 0x10343d5842d07ae) (w 0xb542eb85ff0c0e 0xd9c496835106aa 0x182c2f083a706da 0x191431884ff0bd2)) (q (w 0xea432d865d10f2 0x11b404b88d30aa2 0x23c34547ab85e2 0xea41e188eb874a) (w 0x24be06683d2925b 0x121c44c83190de6 0x22ec1a749318aa6 0x24c4202842d096a))) (q (q (w 0x1bec36086f70a8e 0x195c32686f105e2 0x196432885f50caa 0x178432d86450c16) (w 0x100a25ac65d0c62 0x19461a885f58b8a 0xd3c18c88491175 0xf5c1ef86a70ca2)) (q (w 0x24b443c84ff096a 0x191431885e90bc2 0x1eac2a8865b0cba 0x1bec36086f705e2) (w 0x1be4174832509b6 0xbc38185590dfa 0x97e12f85530dfe 0x1a2a25ac5d705a9)))) (q (q (q (w 0x101427a4631845e 0x182c3cb842d09fe 0x196c32b86450c7e 0x1956224855d0caa) (w 0x13d427e81e90a31 0x157432a85508cb3 0x8bc08382a88cab 0x19763d18524820f)) (q (w 0x17fc303840d0b25 0xebc1d582d50bae 0x1b0437b82f10caa 0xc9423684db0df6) (w 0x1c0c38384490aba 0x1be4174825f0dfe 0xd6c26a425f8dfa 0x164e306825e85ab))) (q (q (w 0xae22ebc35710d5 0x14e40f2865587e6 0x4d4288824509f2 0x10143fa84f48f57) (w 0x196c322860b085a 0x1eac37a855b0aa2 0xd5c26882f1088e 0xba437f802f0d86)) (q (w 0x97c25386fd0df2 0xd6c33545938b26 0xba4017859310d6 0x97c25386fd0df2) (w 0xd6e1de853884bf 0x15422c9c6010bf5 0x25c0ff45fb91ee 0x1fd6471825e8f57))))) (q (q (q (q (w 0x212637f87a50e05 0x149245dc4a710d5 0x11241d9808f0fce 0x23cc381868b05e2) (w 0x206c2e747e7894e 0x1a2c37a83b3045e 0x22bc1b181170236 0xff407f83fb05c6)) (q (w 0x238e3f385548b9f 0x1bfc3fa870705c6 0x97c1c9838f09fe 0x1bfc17888d491ef) (w 0x13d4202870711ab 0x155447b87f5094e 0x121c01a832091ef 0x17ec12d49318912))) (q (q (w 0x1bfc48687028bf7 0x2354473886a9267 0x1be437e8931080a 0x155c47b85530e0e) (w 0xbc12f82e30e0e 0x22fc2f0425f8fea 0xf423fac34f0bc3 0x1002450c5511142)) (q (w 0xd3a45fc3ff071a 0x1bf409a48f785e2 0x103c27e84f503d2 0x134212fc6c304be) (w 0x101446a493588ba 0x24de25387030ab2 0x244a49cc20f0de1 0x1c1c43c83a905e2)))) (q (q (q (w 0x1bf42768559126e 0x1c0c37f825f06ca 0xd443fa4913894e 0x97c1c2838707f6) (w 0xea42f647f58aa6 0xba419b833507f6 0x97c37c86fd0fea 0xbc425387030aa6)) (q (w 0x1bfc017848d0632 0x1f6437945ed9226 0xecc4848543038a 0x3fc22487e70bca) (w 0x13dc35387070d16 0x22bc23e88f307fa 0xb8c1c28389070e 0x97c1b286f90dfa))) (q (q (w 0x244c25387030aa6 0x220c42945e58dfe 0x52e0a582128fb3 0xbc36185950fb1) (w 0x56c2f284a70aa6 0x1bc448984f70dfa 0x1ac03780710296 0x17941b980050016)) (q (w 0x56c12f86f90d86 0x46c335414b8bda 0x152c40d86f50b2b 0xf442f986570c9a) (w 0x8322f2c6a7018a 0x52a2f6c20f0036 0x52e25387030ab2 0x52c01784f31261)))))) (q (q (q (q (q (w 0x10b22f9c25f0df2 0x17a430583a10606 0x154448a865b0c8a 0x17cc27b840505e2) (w 0x1bdc17483770712 0x1be437e86fb0d82 0x17a637f825f06ca 0x21a209c2d10825)) (q (w 0x4b4208408780c6 0x73e09581ce8823 0xdca0a3c127028d 0x109c28b4373859e) (w 0x105609684148a2f 0xbd2179c2cb05e5 0x4ac0e642f58596 0x5ae094816a839b))) (q (q (w 0x5b20b7c12902dd 0xb34190416d8252 0xdd616783748643 0x72a0a6c1270299) (w 0x109c3e341cb8256 0x146621385188be7 0xc8a0b8c12902e1 0x108c2324323859a)) (q (w 0x182e211846688cb 0x1292235c42308d5 0x108c23444a5884a 0x1916096883a88d3) (w 0x220a32bc2cb1129 0x4840b0465b8726 0x1b0e2ae879682c3 0x116222bc41b08ad)))) (q (q (q (w 0x106c22d44598836 0x143620f850c88b7 0x6c20dac1230369 0x47c09d41b18246) (w 0x127e20e849e8277 0x4f20afc12102bd 0x494205413d823e 0x102609284088817)) (q (w 0x1f2a206c1250819 0x48c0d947978256 0x1f1e157880c8367 0x22ba11ac6ed0469) (w 0x4a409a47cb87ca 0x1f9e096882e8fb3 0x22da3fac2c51149 0x156c40a480d858e))) (q (q (w 0x68609881a0902b 0x22b6c56d0001 0x159c000456f8ade 0x62b480008acf) (w 0x4ba2b4c597025d 0x166c09745978b32 0x166e2ce812e8b33 0xcca097c59f025d)) (q (w 0x19842a843338bb6 0x161630085848aa3 0x161a199c6010665 0x174c2c545878ba6) (w 0x167632486028b17 0x165a2cfc6490b49 0x18f42b345978c96 0x166631e85988acf))))) (q (q (q (q (w 0x18522d2c6270c09 0x189c00045d38c4e 0x166e313859a8003 0x12d22b6c5ff0ad9) (w 0x17242e344b58bfe 0x15be2e4856e8b8f 0x52093c1270029 0x4b400a41318262)) (q (w 0x47608e8014825b 0x52094c1290029 0x1b4c00a412b8256 0x176e36c80148b93) (w 0x522ffc6df0029 0x1b9c00a46018dd6 0x181635280148c07 0x5230ac6ef0029))) (q (q (w 0x19a400a46278dc6 0x1e0038134802b 0x4d2006c00d0269 0x1b5409a40118022) (w 0x102e164840a826b 0x1032204c2c90811 0x1064205440d8592 0x102620c84088817)) (q (w 0x362206c4190819 0xb4420840d98e92 0x105621084148c7b 0x196a322c4210c89) (w 0xb440964649884e 0x476368811c825b 0x176a160c2c10b91 0x1d2409a45c98e8e)))) (q (q (q (w 0x176e3a685fe826b 0x180a2ffc7570c01 0x1ac430246018ea6 0x18163ad86148c07) (w 0x5230ac74f0c4d 0x156c2d640158cea 0xabe15788108b5b 0x682313c0310fcd)) (q (w 0x202c21641a183e6 0x101404883a70c97 0x24c434586f105e2 0x14e42238249047e) (w 0x156c38386f50a6a 0xd940a585e90aae 0xba41c486ff070a 0x1bf437c802f04be))) (q (q (w 0x1c1c2eb89328bd3 0x10b41d484470a6a 0x1f7c36d88650742 0xbc37e84f7080a) (w 0x97c2f4814b06ca 0xeac25a45d78dfe 0x19861d0865b875e 0xf54334c0fb074d)) (q (w 0x1f843ef88050db6 0x13b424383190d4b 0x52c1b2802f0bae 0x17a4171837300e2) (w 0x13b637f82f104be 0x101427b85110021 0xe9c2f5879f085a 0x208c10986f1012e))))))) (q (q (q (q (q (q (w 0xd5c43584d1088e 0xbc427685590e06 0xdcc002806b00e2 0x97c1b2802f0dfa) (w 0x52c2f482e30dfe 0x13b603883728297 0x51c10781ef0021 0x1c417a84f7088a)) (q (w 0xb8c1b9800500d6 0x12b424380350642 0x97c0a5840f1002 0x23da0a5c6fd005e) (w 0x22f43e985d7863a 0xd44369c7010bd3 0xfec38385570dfe 0x13d41c7850f0726))) (q (q (w 0x1b560a586f90822 0x1b4e37f814b0da5 0x1c1c23e84c50a69 0xfec1a886d30aae) (w 0x1b541c383850712 0x11f637c86fd05d2 0x178a369c3510bad 0x104427a45e3818e)) (q (w 0x155236ac14b0df2 0xa7c293447d88fa 0x18fc25f85490db3 0x1f842bd85750fda) (w 0x6441146df917a 0x34003812a8dc7 0x1a2c06683308dcf 0xf52375c0ff021a)))) (q (q (q (w 0x1f9e06686ef863a 0x13da400c2770551 0x1be420884ed89da 0x1b5423e82e30296) (w 0x1a9c11788ac8dab 0x1bac36983fe9017 0x17042f186a707ce 0x1edc3f087d30aee)) (q (w 0x20143f046d3917a 0x20be18e88a29023 0x196241dc34109a9 0x1e72429c2e30dfa) (w 0x1044429488385fe 0x214e0a5847d0df2 0x114622784510f39 0x131c26c852f056d))) (q (q (w 0x1bcc08c81c50aaa 0xa1c14087030dea 0x151c2a5849304e2 0xf9c19d86a711be) (w 0x13fc38083d70682 0x104427e86d510a6 0x11f4446814b0df2 0xfec1a885e8898f)) (q (w 0x52c38086ff098e 0xe94177880c898f 0x71437880910746 0x1b4c3db86f311da) (w 0x131c1d483c30d16 0x1b0437d84fd034a 0xc9437f86f90822 0x214c0a5870108fa))))) (q (q (q (q (w 0x131e018816c85df 0x1b4e002806b10fd 0x2c037816d04dd 0x21fe2bd85ca90a7) (w 0x22562a5879107a1 0x15ec3f0864d100a 0x18be31784c09147 0xdca12bc25708f1)) (q (w 0x13c417188a590a6 0x11f40a586d505de 0x1f8440287e6915f 0x1c0445786f306ca) (w 0x1c1a177c2ef0296 0x227419848af8aae 0x23ce34580c5118a 0x72437e86f90dcd))) (q (q (w 0x52c37c841109fa 0x11c42a749098a22 0x20143f6825d07a6 0xcc4345454f8b82) (w 0x244e44680ff0232 0x244c29883f70fb9 0x31c140854f0b1e 0x1c041eb83e70d4e)) (q (w 0x1bcc2ad86f509fe 0xa042a7858e8a63 0x1a9c066833107be 0x3fc08c81130d16) (w 0x2424379853107fe 0x156c38186f506ae 0x1c0445785110ab2 0x14c627f847d0296)))) (q (q (q (w 0xdca2a7c56d0b61 0x144417186fd0022 0x1b541778531115e 0x4dc10842ef88fa) (w 0x14a43f283a288fb 0x16c604083a28a63 0x1b561ab85590e05 0x225a484c0c5119d)) (q (w 0xe2427e4897870e 0x202c345438989ee 0x46c08b81110dea 0x100c383866b01fe) (w 0x175c1c7850f06a2 0xd942e587d309ea 0x225c352857b117a 0x1a9a405c2f1063a))) (q (q (w 0x244e1eb83e7118a 0x4dc38387e90d15 0x14943788089011e 0xc0446983a50862) (w 0x175c27f880d05fe 0x1f4c3cf88ed09ea 0x22f43db83650c7e 0xba419286a50af6)) (q (w 0x1b0437d86fd1016 0xbc418e86f90822 0x1fa60a587010dfe 0x1b9a405c50f115d) (w 0x155c383853903c6 0x202c27a8371070a 0x104437e82e90712 0x202e3f4814b0df2)))))) (q (q (q (q (q (w 0x1bd448ac19d0cd5 0x1564381855b09aa 0x1b5417785530682 0x1962499c7e91016) (w 0x24de17186fd0a36 0x100c296891509ad 0x156c38186f50b2a 0x13d449b87070ab2)) (q (w 0x52c2a986f90822 0x1fa440586d505de 0x201c1ea42ef9266 0x1bcc04b80cd074e) (w 0x1c436988530de2 0xb8c177836506e6 0x1bfc18e82f11016 0x2312177c14b0e02))) (q (q (w 0x1552369c7b70b26 0x202e38187e98952 0xc7445e88551162 0x225c429c701080a) (w 0x33e067815e9267 0x1c1c17787e90b9d 0x173e27f838f0a1e 0x214e0a5885305dd)) (q (w 0x22f249bc83509a1 0x1c0438188b110aa 0x13d449985ce9277 0x1bf417482ef10a6) (w 0x158a2e7c14b0df2 0x12d43f985a9019e 0xf541768177065e 0xd3c23a847b079e)))) (q (q (q (w 0x1edc3e988550b26 0x1b0437b86fb117a 0x32c2b640cf863a 0xf5449ec60710a7) (w 0x1edc06785930816 0x136c18e86c10dee 0xd441bb84290e02 0xd941c2893307f6)) (q (w 0x1be437e82e90b9e 0x3aa2e7c14b05de 0xa142b84933805a 0xd3c1758924927f) (w 0x1edc49d87d7080a 0x143c49549418dfa 0x251617685d49287 0x101446286211161))) (q (q (w 0xf5c1f288970d4e 0x111c47f4621863a 0x124c4a0850f0a6a 0x23ca4a0c7010e06) (w 0x1a9c07f811707be 0xd4432884030cd6 0xbbc38186211282 0x154c37c86fd05d2)) (q (w 0x52c38085cf063a 0xf9436986a68c43 0xf7c46248f387ae 0x251e1d988c29283) (w 0x44c08686f50d16 0x100c07f89410d4e 0x20142e5863f11ce 0x1c1c47987e10af6))))) (q (q (q (q (w 0xba417786211286 0x173c2a986f90dfa 0xf4a2e7c14b0e02 0x1bcc066825b0a8a) (w 0x18743788475038a 0x1f8447d85c1100a 0x1a2c3838405034a 0x21b41c784f509f2)) (q (w 0xc742e783850776 0x1c0437e86f905d2 0x194435345cf8296 0x23ce40889128c43) (w 0x248a369c3df0da5 0x4442014913880a 0x1b4c353866b06b2 0x52c38085cf11e6))) (q (q (w 0x248e035837291e7 0x15b24a4c1450421 0x19643038373009e 0x1bf449d84050816) (w 0xb8c26d86c10dee 0x18224a5c701063a 0x22c205894d8ade 0x1ec442a80fd1162)) (q (w 0x231408085fd0bf2 0x231618e83df018a 0xf9c1ac811107fd 0x2314353866b129f) (w 0x1bdc4a583c30d16 0x1c0438184db0d82 0xae4138854c918b 0x1ee43f082150fda)))) (q (q (q (w 0x6940e286f10122 0x15962b285489297 0x173c17784291189 0xab2462c14b11e6) (w 0xd943df495190fe 0x9c406080ee8f7f 0xd9417586a492a7 0x24ec2028659124a)) (q (w 0x2556380831d0dfa 0x14cc49084051275 0xd2c26049578df2 0x15ec4768629125a) (w 0xd54406434b8f6e 0xaf40c7834a925b 0x124c18e83f312ae 0x154c4aa87010e06))) (q (q (w 0x52c17785cf05c6 0xcc21a5c8c511e6 0x24ec2bb840b127a 0xc7436086f70f6e) (w 0x5540d9493d8e02 0x1bd4082893c92af 0x25541e1868b0696 0x10a426d88c50aa6)) (q (w 0x52c2e782e305de 0x1fa4177434b91e6 0x1c3f748c58696 0x90c49ec00d0022) (w 0x13e24aac6fd0572 0xf540d2895986ca 0x1bcc28c80cd04b6 0x25541388291052a))))))))) (q (q (q (q (q (q (q (q (w 0xf1c3f085c1100a 0x256c48a88b292b7 0x1b4c353831d07e6 0x173c1ab82e311e6) (w 0x1c04177834b118a 0x4dc22149158296 0x14ac10082eb088e 0x1bc4422809711a6)) (q (w 0xe94176880c908b 0x56c464495b8746 0x13e4202851908f6 0x22960e288a50cb2) (w 0x14a40e8822d0365 0xdb427c84ff0a32 0xf540d2815d06ca 0x33413c825b04ba))) (q (q (w 0x21140fb88a50de6 0x201430e863f0ae6 0x1f842bd87df0b82 0x136c37d86fd0e0e) (w 0xcc2422c6f50e02 0x17443d882ab12a6 0x101408284750c46 0x63c3458491068a)) (q (w 0x22cc1e184d11242 0x245437a884508ba 0xfac18e86d30d4e 0x12a41ab88c507e6) (w 0x1be447983a90696 0x1c042e782e305de 0x5743ce434b8296 0x211606283308b9f)))) (q (q (q (w 0x464089868b0d4e 0x124c32748a581fe 0x832459c7010e06 0x117446348c5886e) (w 0x16441d9891091e7 0x244630e84748b23 0xcc2317c4930c5d 0xee44a149158f76)) (q (w 0x155c38187071287 0x1be437e82e90ab2 0x1c1a4a9c2ef0696 0x1c0c2ab84a911e6) (w 0xbbc0a586fd0ab2 0x23ce1a589530daa 0x202c4aec5590695 0x155c1a5480b85de))) (q (q (w 0x258608c840292bf 0x1a2c4b1c08f12b5 0x229420183a90786 0x187c37a87b10db6) (w 0x101423a855b0c46 0x117426889210922 0x257c383895d0e06 0x1be44058553063a)) (q (w 0x52c38086c10df6 0x254c36a832505de 0x177a0a5c8f30696 0x151a1a5c4e50c6a) (w 0x1f6c1e845df8922 0xf4440383a28c3f 0x188e1b583b3011e 0x101436ac4911261))))) (q (q (q (q (w 0x18d432684e50a8e 0x202e1e885f70b9a 0xae2298c0910a61 0x31445048f3842a) (w 0xf9435383d706d6 0x1c1437c86fd05d2 0x24442ee49538296 0x101c24985d7063a)) (q (w 0x175e37c89310e02 0x177634580c51229 0x10b41e785930c1d 0x24f2488c31d05e2) (w 0xaa24aec6fd048a 0x22741e8487f90fe 0x46434580c50662 0x124426a495f81fe))) (q (q (w 0x1fb40c7854d12cb 0x152a4b3c7e1102a 0x187e14080c70c3e 0x152c2f184e107a1) (w 0x140447186fe89c3 0x24644a9814b0e0a 0x18cc0d284e891c7 0x1bcc451c7e11146)) (q (w 0x154c40580cd12d3 0x14041b586f911c6 0x24c2471c14b0e0a 0x1be4209896b894a) (w 0x181c175866092db 0x13942028409124a 0x1f843db863311da 0xff42a9896d0852)))) (q (q (q (w 0xf7c1ee86a70b8a 0x1bec37e850111c6 0x11b438389530dee 0x19860a5870506d6) (w 0x3fc1b181170bb9 0xdac45045dd8d4e 0x1fd41d783a091c7 0x23b446b8095069a)) (q (w 0x1f8440283d50f6e 0x171435380c512db 0x25ae202896a92df 0x1bfa4b8c6f909ca) (w 0x1a9420382eb124a 0xd441b5831d019e 0xddc1fe84030aa6 0x1c144a986fd05d2))) (q (q (w 0x1be40a584150e02 0xdac4b746618cc2 0x1b0437d866101fe 0x1be437e82e906ee) (w 0x19860a587050e0e 0xdac452808f0b21 0x1f022c8c1190d16 0x8bc44f47c1834a)) (q (w 0x16c604785b092df 0x25d634589738752 0x1bf4174836b0776 0x19840a587050df2) (w 0x14c611185308cc3 0x185a4bbc2ed0fe9 0x254c4744617896a 0x244c29246618cc2)))))) (q (q (q (q (q (w 0xdac4b9491389ca 0xeec345814b0e0a 0x1be437e82e90cc2 0xecc46c868a8cc3) (w 0x25e604783a292e7 0x23644b7c96f0d15 0x23662c886f512e6 0x1c124a6c94d0811)) (q (w 0x17aa46cc14b11b2 0x101c1d0847510aa 0x25ce1b5831d05e2 0x198638388d90cc1) (w 0x1e7230fc3df0c3d 0x14e246cc49b0932 0x18d427284ff12ba 0x20c449887df080a))) (q (q (w 0x133c15e497b8df2 0x154c4bd895d0a76 0x52c382836b0806 0x19841dc895307fa) (w 0x25ee37c86fd05d2 0x176407a82ed074d 0x150c2b883d10552 0x5ec0c984990a82)) (q (w 0x85422384c3097a 0x13fc28385390a6a 0x1b6c31a859312e2 0x1f7c3db85cb0c52) (w 0x1bdc37d87030af6 0x239c4bec36b0d82 0x154c1bb897b0dea 0x52c382840306a2)))) (q (q (q (w 0x19841dc895307fa 0x25ee37c86fd05d2 0x10f422384930979 0x18a438182eb0dfe) (w 0x15ec47386a5080e 0x1c0420a831d019e 0x154c1a8836b12f6 0x52c38283fd0806)) (q (w 0x19841dc895306ee 0x33e37c86fd05d2 0xfec2aa84a706c5 0x129c08885dc92f7) (w 0xfec067855512f6 0x1bf417483b912a6 0x22b22eec6610df2 0x13fc3538539042a))) (q (q (w 0x1bd44be89710ca2 0x172c3d88635114a 0x3fc2bd85510fbe 0xf7c4af497186d6) (w 0x259a4bdc1130d4e 0x1714353881b07be 0xdac4b8897b0dea 0xddc2ee855307ea)) (q (w 0xba433083b912a6 0x33c07f86f90dfa 0x1a9a2eec14b0e0a 0xf5406286618b8a) (w 0xc741b587b70b26 0x1c1406785dd0e02 0x13fc29c40cf8296 0x1e322eec54b042a))))) (q (q (q (q (w 0x31c270495384f2 0xbc421644e187be 0x25c611f853a92cf 0x9c440d89550de9) (w 0x1a2c2e6864d0a96 0x314280862307a2 0x33c1eb83e70d4e 0x17360a5870506d6)) (q (w 0x25ee06283df07a1 0x33c2e6891b0805 0xf7c2f245cd8e0e 0xf422f2c6a70a02) (w 0x1f844b6880507b6 0xdac2e286a7018a 0x1c1438386c10df6 0xf6e2e680ff0296))) (q (q (w 0x173606081a504d5 0x25a231bc637079d 0x1a9c1eb85010c3e 0x33a4b4c36b07ce) (w 0x33c4b483ff1236 0x244a48dc14b0e0a 0x21243ef86350f26 0x111c32e48498df2)) (q (w 0x197628084a109a2 0x1e4c17889130dfd 0xc743ef86a50c6a 0xdac424865d0e02) (w 0x1be448d855307e2 0x1c1428083a9019e 0x21261ed87070296 0x115a489c6fd1279)))) (q (q (q (w 0xd941e7445782b2 0x121c18c83ce9237 0x103c2568365127b 0x124c2a3496984be) (w 0x127e312849e92db 0x24c2312c44710b5 0xa14097497d85ba 0x190e256864292ff)) (q (w 0x12b4207897d12d1 0x67426b49698df2 0x2606207865892fb 0x12b44c1c40f090d) (w 0xcac193834e930b 0x26043df8642930f 0xb7416f845f126e 0x115c29447bf8952))) (q (q (w 0x43c15d44578a4a 0x262614a8912821f 0x13a40d281f91271 0x102249cc2150112) (w 0xc9c23a498b8c0e 0x24e41d1498d865e 0x18662b886189273 0x97a4c7c3430091)) (q (w 0x97e37e898105be 0x260c01782dd0949 0xc2421f402f895a 0x17cc4824991888a) (w 0x26560f985189327 0x103c4c183371261 0x26660f281cc932f 0x9b24cdc26f04da))))))) (q (q (q (q (q (q (w 0x267e0b4899d81a6 0xd5c1ed83a90cb9 0x19760678707094e 0xffa4d0c5c51091) (w 0x224c4d049a3910e 0x16c434549a18b8a 0x1fd22d8c3a90782 0x201427483d5035e)) (q (w 0xf643ef87e10c6a 0xb7417b80cd1016 0x1be44d085531092 0x1a9c2e286c10df6) (w 0x1c1c1b585010c3e 0xf4412a854a9017 0x18d440287ed09d2 0x202c1eb87df0fc2))) (q (q (w 0x1c1c382850106d6 0x1f9e1b587e69017 0x202c38087e1100a 0x217c15d480b8e0a) (w 0x202e40586f290bf 0x26860c9822d0b59 0xf0413c86310551 0x3fc2ca83fb0dea)) (q (w 0x1bf437c89a3110e 0x1002318c2df0e0e 0x7bc10749a58b8a 0x1c4008814709ee) (w 0x190c1b9801f00d6 0x103c12f845f1322 0x269e25382df0dfa 0x100c34583a91201)))) (q (q (q (w 0x1a9c37a86eb12aa 0x2406138828104f2 0x23ae1d483c111d5 0x1a9c37a83df02fd) (w 0x100c07f86eb0b2a 0x1b0437b86fb1202 0x20320bfc0cd0e0e 0xf4c1e889018636)) (q (w 0x23ac0bf83d712ab 0x15ec3d886db100a 0xbc42a887df0fc2 0x1bec06689a70dfe) (w 0x221c17b86f30d82 0x52c16f86fd0df2 0x104432c417f9016 0xd9420083a90f7e))) (q (q (w 0xf5c1f4882f0dd6 0x221c16e86f30c62 0x52c16f86fd0df2 0x15443d885d11016) (w 0x5fc38087df0db6 0x1bae1b286588c63 0x117c066841107aa 0x20143188553126e)) (q (w 0x5fc380831d0fc2 0x1bcc37e86f9110e 0x202c0a582df05ba 0x97c18c891a82ff) (w 0xc6c32d4631805e 0x19641b283a1079e 0xbc4202840d0c0e 0x11b431886ff11aa))))) (q (q (q (q (w 0x1c1c37b86fb0dfa 0x202c0a582df09b6 0x1f8440287df0db6 0x95c1e9491b82fe) (w 0x1c04459831d0926 0x187440286f31236 0x95e0bf87030fc2 0x97c190800b06e5)) (q (w 0x11b420688d5005e 0xb7c16e84db0e0e 0xf6425a860702fe 0x95c1ee86f70df6) (w 0xbe405814b05ee 0xf5412bc4050dd5 0x1c04066831d1162 0x1f84402861d005e))) (q (q (w 0x52c16f817f0e06 0xbe37e86f31016 0x13620bfc65d0e09 0xa7c0c785490922) (w 0x111c35386f5102a 0x14943cd810d0232 0xfec07f83a9078e 0x140437e86f91346)) (q (w 0x33c1ab82e30e0e 0x1f843f687df0f26 0xf5c1b5882e84bf 0x1c140bf870104be) (w 0xf044b786f482ff 0x268c1fd85910752 0xb7c38386fd0df2 0xf5c451425f86ba)))) (q (q (q (w 0x20bc1eb825e8b23 0x5fc306870106d6 0xfcc1ed417f8e0a 0x17142f2425f9092) (w 0x100a1edc36b0e0e 0xd742d883db0b22 0x14040bf836b04be 0x5fe01787070e0a)) (q (w 0xe822c8c2f10741 0x1044178865906ca 0x1be41d487bf0dfe 0x206a208c2df0dfa) (w 0x1a2c11782a90b8a 0x3fc45283c10dea 0x1bf437c89a307f6 0x52c1ae82df0e0e))) (q (q (w 0xfa420889a48b63 0x17443d886db0b62 0xb7430685510fbe 0x5fc0a5835d05be) (w 0x1a9c1ef88a68823 0x1bd44a3868b021a 0x1bdc37d80ff114a 0x264c27c45b18d82)) (q (w 0xe843788365038a 0x32c3fa45e591a6 0x134232ec3d1079e 0x10b4223851d0bbe) (w 0x19741b28659080a 0x100c1eb85e50756 0x20143f688eb0b62 0x1ec436d88650f26)))))) (q (q (q (q (q (w 0x1f7c3f0857b0ba2 0x1bf437f82f10aa2 0xbc38386c10df6 0x52c1ae82f705be) (w 0x16c6208855302fe 0x16c422f89a7126d 0xb741ae84110aa6 0x21220bfc17f0296)) (q (w 0x227a208c70507b6 0x18d436d83a91272 0x22522d8c5010fbe 0x6941ed889307ae) (w 0xbc208836b09d2 0x1fb440287df0c6a 0x1c1c38285010fc2 0xea41e0896e87b7))) (q (q (w 0x177e1af866a8823 0x1bd411788ad0cc1 0x3fc2a885d10e0e 0x17961e0868b0b2a) (w 0x224c2f285df07f5 0x41a2f2c3db0296 0x9aa083c6a71036 0x9c44a58269098e)) (q (w 0x1c0c38088b30926 0x124c138885e898f 0x15d438187011166 0x41c4854661917a) (w 0x102a083c6f50cd6 0xc742b4893b0b3a 0x18c42a68701050a 0x142c28486ff11b2)))) (q (q (q (w 0x14ac3cd844908aa 0xea41e0868b045e 0x1c1c36086f70df6 0x1fb440287df0f26) (w 0xbdc26d87030fc2 0x177c20046eb8296 0x1bc60a586f50dd6 0x131c379c6430dfd)) (q (w 0xc44295868b0892 0x1c0c1d483c1060e 0x131e0a587df0f26 0x198426189690f29) (w 0x131c20083511062 0xaec15c818f042a 0xbc38386f10522 0x22f42ba87e1100a))) (q (q (w 0xfa41eb817f0e06 0x52c16e82df0bca 0x17941f485c507b6 0xf6c0a582df05ba) (w 0x131e2ef814a87b7 0x23641168193054d 0x15342a5850b0a12 0x20bc12b88b08a57)) (q (w 0x95e3f0861d063a 0x1c04318896b11a9 0x171408345e584ae 0x17162ef8402820f) (w 0x258a208c6f50822 0xf04375868b07ba 0x1c1426384030752 0x1c1c36086fb0822))))) (q (q (q (q (w 0x97c0bf87df0db6 0x228a208c6f507b6 0x1c122efc50106d6 0x10441eb85df0bca) (w 0xbc38386fd0df2 0x5fc38187e1100a 0x97c16f82dd0aa6 0x175c37f441187b6)) (q (w 0xc341828831087a 0x16c4202840306a2 0x1c0c280836b09ca 0x16c616e87df0c6a) (w 0x1c0420287f51161 0x190c21e836706da 0xbc404786ff0746 0xc1c18888eb0d16))) (q (q (w 0x1b0437d83a90782 0x16c438285c505ee 0x18743ef86db0e0e 0x154c0bf87030fc2) (w 0x12fa2d8c3db04be 0x235422484050daa 0x95c38086310dfe 0x177c15d8705031e)) (q (w 0x10442d883d7110a 0xbc38386fd0df2 0x22f42ba87e1100a 0xb742a9817f0e06) (w 0xbe1ed825f05be 0x1ec401788a5020d 0xbe38385510ba2 0x12f2083c4a5090d)))) (q (q (q (w 0x24da0bfc3530932 0x95e16e84a908be 0x18ea12fc1c50419 0xd0425243db8ae2) (w 0x169c0b04411890e 0x8fc15b45a78b32 0x10f400f81468b63 0x78c0e745c5887e)) (q (w 0xe9a2ebc2130422 0x24822efc36f012a 0xba22f2c43d060e 0xaf2318c3c5077a) (w 0xe4c43746618492 0xe3419d87868dab 0xb7c231886e8dd7 0x1e1e25084d08de3))) (q (q (w 0xaa23cac46110dd 0x9e415547bf84f2 0x4ec2b685a29017 0x206e25684128277) (w 0x212616f830d10dd 0xa1c40a84b90a99 0x1934335811b0dea 0x57a25cc0ff0af6)) (q (w 0x13922cfc5690b3e 0x14e242fc7df0c6a 0x6dc13548858476 0x7cc28b48958526) (w 0x2294088819e9147 0xf5c1ef84030d4e 0x164c49e84a709aa 0x117420987b70aee)))))))) (q (q (q (q (q (q (q (w 0xb8c250835710de 0x1bf425386f1019e 0x67e382836b005e 0x229616f82e3019d) (w 0xbb41d380550add 0x229e3038609096a 0x1540a781fb0275 0x102417883a70862)) (q (w 0x150427284e9114e 0x1a9c32884c3097a 0x1bec1eb83d907be 0x5fc1b586c10dee) (w 0x194425c86a68277 0xd0419e84bd0806 0x53e2bd86290922 0x1b0437d83550cb9))) (q (q (w 0x64441e41fb86d6 0x1bd40fd84c30326 0x141c02c853912ba 0x139427584ff0a0a) (w 0x1bdc37d8487080a 0xf3c18c83d10d82 0x33c0a784ad06d6 0x18d409d85930f2a)) (q (w 0x1edc47687df10ca 0x21bc223857b0c52 0x67c38188a50dfa 0x33e382846d005e) (w 0x33c37f82f10cd1 0x219431a813b07a2 0x1f7c31488ed0b26 0x1c0c223857b0f6e)))) (q (q (q (w 0x11b437e819f10de 0x1c141b588a5005e 0xf5c1ef8620819f 0x20bc26e85468277) (w 0x18a432684bd0276 0xc74382857b1276 0x33c38087030926 0x1bf4437844708ba)) (q (w 0x222209dc8a5005e 0x2194178842d088e 0x4ec37f84070fbe 0xbc06787010e0a) (w 0x7432b40cf914a 0x53e1b585908277 0x25d20cfc8870f0d 0x33c017836b0786))) (q (q (w 0x2040a740cf8e0a 0x53e28888848103 0x25220fdc08d01f9 0x71413544b98136) (w 0x14440df84f889bb 0x10143cf842c8a83 0xbc437946218bd6 0x13b427a465185d6)) (q (w 0xbc4216840509db 0x111c45287df10ca 0x33c0a584610dfe 0x4441f44657805e) (w 0x24c42a9840107f6 0x124424984050e02 0x19344328547085a 0x19ac178857b0fbe))))) (q (q (q (q (w 0xefc16e88a50df2 0x118437f830d088e 0x13fc01780cf0296 0x71448246578cae) (w 0xe9c07d83d08cbb 0x124c3808651101a 0x23b42c985470932 0x1bec2bd87b70c9a)) (q (w 0x14d427f82f70d82 0x33c0a583bf0cae 0x14444894651805e 0x194438184630a6a) (w 0xbc067814b077e 0x1a9c26385f48ca3 0xefc32883d707be 0xbe01780cf0296))) (q (q (w 0x14e2067c28109c1 0x165c2d544c78a2a 0x11744114195832a 0x16ae0f4892889c3) (w 0x17d60c881930ae1 0x1432328c23f0571 0x143231cc4b50c72 0x25c3c743db87b6)) (q (w 0x19a600c80268caf 0x14642f981f30571 0xafe13882be8d83 0x6c2379c1c904dd) (w 0xdac1d146f78b5e 0x1e1e1b583a08df7 0x9aa3cac4490985 0x170c12e48858f8a)))) (q (q (q (w 0x16562ca84008b87 0x1c02452c36b12bd 0xea443684a112e6 0x156438186fd0df2) (w 0x229e24885570e0e 0x101c29e853f0c6d 0x52c382836b12e6 0x155c38383a9077e)) (q (w 0x1bfc3808595063a 0x1c0c37a84a9094e 0x155401785590ab6 0x156447387028a7b) (w 0x15e412e453f805e 0x18de4ae853a8b2b 0x14ea29ec53f0a79 0x2294353453f8566))) (q (q (w 0x262415c47018226 0x179437f48a58a66 0x13440cf88a7082a 0x25ec37a86a7114a) (w 0x1bf443683f10ab6 0x179c40283b90df2 0xdac1d185590e06 0xea41df814b0e0a)) (q (w 0xfcc1e1868b011e 0x22bc017853d0aa6 0x156401745e5805e 0x44c47887008d17) (w 0x118c177870511d2 0x1a2c38185e508ba 0x1a9e017855b0dea 0xae437cc3931145)))))) (q (q (q (q (q (w 0xfbc4ae86fd8a72 0x117423186a705de 0xbc2ad86f50c6e 0x1a2c38185e50a7a) (w 0x145a017c02f115e 0x14f629b82ef871e 0x24922f2c1f30a6d 0x1ac0934637881e)) (q (w 0x58c136468b8036 0x1bfe117871c8d4f 0x1532380c40f091d 0x115446c48a58502) (w 0xa0c15448a788a6 0x7742a548af844e 0x202a459c2830552 0xba23e6c2790f9a))) (q (q (w 0xfec46ac3e707ca 0x9cc11282a891cf 0x9b40f2826e91d3 0x4400686c691d7) (w 0x13d2363c0070e26 0x62a478c38f070a 0x66c0c4490b886e 0x24a60b2826c9237)) (q (w 0x632498c38506e5 0x67c436493982de 0x66c0c5493b8772 0x248e1c28922927b) (w 0xc824a3c1bf04d1 0x252624784890672 0xae2363c7130d8d 0x257614a894b8486)))) (q (q (q (w 0x3b24afc1c904d5 0xa5415c496381a2 0x25ae14a86c692d3 0x3ca03dc07b12c5) (w 0x260a030c0ef00c2 0x1b413440ef894a 0x104075496384da 0x1b5636a853492df)) (q (w 0xa6a437c60b10dd 0x1a4095497383ca 0x13d40f481ca92eb 0x125c2a4498389fa) (w 0x264e0c781849313 0x6224d2c1631335 0x50410849a78956 0x4a4093818c9353))) (q (q (w 0x26b60a384449357 0x110a4d7c16b091d 0x6b427449b18622 0x26d6415876e9367) (w 0x1112274c63309d1 0x19042a449b7803a 0x26e622e843e8c83 0x9f60d3827d04b1)) (q (w 0x139a4ddc4930a91 0x108c37349bd880e 0x26fe29c853503c6 0xce62448339091d) (w 0x1aea4e0c0970745 0x13b24e1c72d0186 0x156425e49c591e2 0xb3c4e289be938f))))) (q (q (q (q (w 0x26fe27b84f500e2 0x271619c84a50911 0x216613c88590aa1 0x27260af856d0b51) (w 0x272e34081970e81 0x1dac00680070bfd 0x3400386ca939b 0x12c40a649cf8e4e)) (q (w 0x61a4e8c189030a 0x1c4e9c129024e 0x273a4eac135001a 0x444ea49cf8022) (w 0x275e09f818c93ab 0x1c00680110d9d 0x26c10949d98e72 0xe242f949db827e))) (q (q (w 0x12bc0c449dd89ee 0x135c19e883493bf 0x81412649e189a6 0x264417a49e383c6) (w 0x279e207844493cb 0x10fa4f4c2f10e75 0x7ac13449eb881e 0x27be03784f893db)) (q (w 0x27b24f8c38706e5 0x49c10949ed83c6 0x27d632284f693e7 0xd3a4fbc88709ad) (w 0x91400349f9863a 0x27f6257894893f7 0x1dea4ffc4ad0885 0x14043404a018a02)))) (q (q (q (w 0x129c254863c9407 0xff444683e8940b 0x28262038714940f 0x11c026833f0085) (w 0x282e14782b8808f 0x1eca4fec16513f9 0x27b415c47b3895e 0x5942474a0d851e)) (q (w 0x284600d87b2941f 0xfa24acc4ff12b1 0x257a509c2dd05be 0xea41fe49ef93de) (w 0x50c0c54a1587ae 0xd641af82e8942f 0x286e00d818a9433 0xc442334a1d8aa6))) (q (q (w 0x2472233c5370a72 0x119c28b838f05be 0x76c1958882923b 0x151c25e817902aa) (w 0x220e2ac84bf0a92 0x9aa50fc1810419 0x7a40f988c90062 0x288e22484be9443)) (q (w 0x95a512c0250171 0x289e16f82d7110e 0x28a622e84a909a5 0x135426c84a908d1) (w 0x28b644383fa9457 0x23fa517c31d07a5 0x11aa47fc5590926 0x141b94a318622))))))) (q (q (q (q (q (w 0xc17a4a3385ea 0x27741074a358642 0x14c61d98530946f 0x28e6250845f05d1) (w 0x22f251dc23f0419 0x1a3a3d0c4070f42 0x1a3251ec7310766 0x11aa51fc71d0766)) (q (w 0xecc3024a41861a 0xabc2aa4a438d12 0xb7c1718362855f 0x291e0f4820c948b) (w 0x1552409c4b11025 0x12c42aa41838306 0x292e09f809c9493 0x8441068069039d))) (q (q (w 0x60e0c1820c80d3 0x9a526c4af0aa9 0x59c0c44a4f861e 0xb7446087d494a3) (w 0x7ee08081fa8fab 0x25d2529c24911f9 0x2956135826d02c6 0x2fa52bc017004d)) (q (w 0x18c41238a5980fa 0xc4418a80be8c63 0xb4420a4a5b88d2 0x19161688644882b) (w 0x128a345c2cf0d15 0x12bc3fe44a3884a 0x24d625489348ffb 0x202a085c10b12b9)))) (q (q (q (w 0xa4c03d480b8ab6 0x257600886e680f7 0x2182423c557108d 0x108431348618ab2) (w 0x1bc617086f08c4f 0x22ba422c1011089 0x109451c48af8aae 0x29762578a509473)) (q (w 0x18e232cc8210cb1 0x129c49d4639883e 0x272609089c89277 0x1e92233c82b08cd) (w 0x4cc31847a58aba 0x68609981a08c63 0x247a44fc557113d 0x156c2d9491f8ab2))) (q (q (w 0x67e253819e8b67 0x229a46cc41d11b1 0x156c45948a78836 0x114620d84509167) (w 0x230a36fc5570dbd 0x1405048c38abe 0xd4190409f813e 0x2572050c4870912)) (q (w 0x15640bf495d826a 0x27be0e489ee82ff 0x3ba3e6c55b0f99 0x2c4d240ef895a) (w 0x265e2568996934b 0x254a31bc4ad0c6d 0x156c42c49538ab6 0x241e2ab890690b3))))) (q (q (q (q (w 0x13da4e7c727139d 0x175a52fc3890a32 0xa1c2d94a61827e 0x103c45a82f48b67) (w 0x10e40a648b58c86 0x8dc4ea4439803e 0x20d616e883494c7 0x622532c4ab0aa9)) (q (w 0xbc42184a6782de 0x29ae09b818a94d3 0x282536c3350641 0x29c61728a6f884a) (w 0x8dc4894a738842 0x108c21284d294eb 0x12ac0a0882494ef 0xfd42aa4a798316))) (q (q (w 0x20d641a846894f7 0x13f253ec14108cd 0x26442354a7f80de 0xbac4074a81887e) (w 0x16f41194a83888e 0x225c27645978b2e 0x121c01a816a8b7b 0x186422c4a858912)) (q (w 0x186622e853688b3 0x2a1e29b81e9041d 0x60a544c281108d 0x11243c141838376) (w 0x11243be4a8b8eea 0x444d54a8d8ee2 0x2a3e09a8007001a 0x1c00680110bb5)))) (q (q (q (w 0x1d7c39d82371523 0x3400886049527 0x8fc54ac76f000e 0x27942224a97846e) (w 0x2a6618e847a93cb 0xd162688345126d 0x2a6e4bd87db0a95 0x9aa54ec28f13a9)) (q (w 0x129c53d4a9f80ce 0x2a860e289dc94f7 0x298a551c36b09c9 0x1daa531c4210c8a) (w 0x2732552c76f0a02 0x3400886050a02 0x4b2552caa5000e 0x1084003800d0022))) (q (w 0x2aa60db895c954f 0x34555c011024d 0x14043bf4aad826a 0x2ac61ef86be955f) (w 0xada559c3df0d79 0xa3c4148ab58302 0x156f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220456510832658),(3,15302295687),(6,15302295691),(8,15302295699),(10,80274013634694),(23,174),(35,6493974575657780330632),(48,8117414157133615882380),(52,8929061902373466046630),(57,70376529690716),(61,8117409665079062012051),(64,70376462540888),(67,116560246309013),(79,12215058583),(80,1071986469458690252),(103,114860719424489438063321117),(107,12483526811),(108,125903880405126),(119,8966198612941531087050),(131,8855509141299683492042),(133,106115020071065),(135,869298093987963025),(142,80273610948643),(147,873790146729820294),(148,873792345753075846),(149,873796743799586950),(150,124804368777350),(151,14905419600110310195234),(152,873797843311214726),(154,1597620),(157,14564253847),(158,161635054714919),(163,100067236438150),(164,126456052433063),(165,16309092526),(166,126456052375686),(167,1121529912375042229),(175,163831125213227),(176,163834346438699),(181,102266259726474),(182,128654538793098),(183,128655344099466),(184,1053944579064422538),(191,202317723664461),(193,73450434724720398302585007),(202,33853612532238480413360162),(207,72846451646456523369586882),(208,4929219817146688823524470216196240),(213,247607957310063223078939590690),(216,11289668611578937106450),(217,282280554095039643588122443794),(218,11289920815357093109778),(229,837769598330101906),(230,1089971177462849682),(231,1089973376486105234),(253,1288059731944095769),(282,614054529363309102598229131288),(299,1085496168560591049),(303,1094477526137757862),(318,1414162722278776874),(343,68916962941701234212872367),(351,869295894964731965),(352,80273610948675),(362,8892402629995448893585),(375,134706416525492),(377,15436677319),(378,13423403142),(393,119306676412550),(400,13691871370),(401,15705137290),(408,157232310468633),(409,129661279064764051601571852),(412,1071985919098724522),(418,8892402628897749467277),(421,1508769654561849426),(429,1121530461929537689),(441,14228807826),(442,16242073746),(452,133605831123122),(493,2434178864865468816020628893401122),(516,194620672491619),(517,194621209362531),(518,194621209395299),(520,8855509141299683631306),(521,16242229475),(522,16242262243),(540,128106460790951),(552,2454431560583041301546289728946210),(555,7627077366491404415415201427030088),(556,2434149150677748454006948261855266),(557,13282196226605859799080),(562,136355549880550),(563,1121530463741853880),(564,136355080093896),(565,136355549880520),(574,101167351906343),(575,70374650331158),(591,14610325769466728251436),(593,15906717917),(594,16108069068),(602,14942313105852063088706),(604,1040432681274515591),(611,1121515068766748853),(622,1094478076094898330),(624,9187564044322335940742),(628,1878064824006098994),(630,134156727894228),(646,13724918087124272185396),(649,396355252263272470),(651,134706416484532),(652,136355885252788),(661,4237577170420579582050390828394424811882250274),(664,4722911482201734832153),(670,9187568547375093317812),(671,9187523502581115920545),(672,1121529911972421813),(679,168779464327186),(680,3539072),(689,213859441066002),(690,1661898639029403708),(691,218257487577106),(692,14315123789751604543522),(693,2312442300355490579888528234397714),(694,222655534088210),(695,224854557343762),(696,15089887040847405711394),(697,3449143),(698,3481969),(699,3514655),(700,3547451),(701,3383424),(703,2269453),(706,3514649),(707,3547417),(709,3547421),(710,3383583),(712,188023401283666),(713,3514715),(714,1950091627960025114),(715,2028399433919380983149711151349784),(716,14647165183078376472610),(717,14794739135668052885538),(718,3187043),(719,30225285546889652440727586),(720,1071959527396786315),(722,3285347),(723,32040223802813787805122594),(725,134702725243034),(726,1441187618846343216),(728,1121502422705299632),(729,4280058992004220321821),(731,869297544769020057),(732,3547447),(734,134156727894237),(735,3383611),(736,3416379),(737,1562782060006162458),(738,8781695141208057626798),(739,3350845),(740,80273610948709),(742,103366642786331),(743,145657470096019569166547312004427082432546),(744,3547457),(745,3285353),(746,30226244885683271100547090),(747,8929061901822569136274),(748,15052993570294320398402),(749,1035908187906162790),(750,114857140314786373384503353),(751,188024206442515),(752,2744448),(753,172627285393437),(754,1121523863249158325),(756,70375925669968),(758,101167352135815),(761,136355885252793),(762,123616834470152191827386402),(765,576493741612089370),(767,1089951383434608754),(768,1080944184179867760),(769,702641815480746012),(770,1116972981198831736),(773,131957033582792),(774,16175161566),(778,1053922586415644778),(779,13318999627365622546498),(780,1121530463808970936),(781,1661887643309064234),(782,3416427),(783,576524529481244701),(784,1544859473737998406),(785,544998783004655641),(786,1085498366039531625),(787,8929296118144344219787),(789,1666398390298755122),(790,3088753),(791,576522881891696688),(792,616555801939071663091001532552),(793,3416435),(794,3449203),(795,614091710584585833374241325254),(796,297140974714950986839901093940),(798,15705358563),(800,1697927436048367676),(801,1094503917638443206),(802,16040878255),(804,136355885326525),(805,1544791853705740358),(807,70375992688700),(808,1121502422705299616),(810,1004422026868785336),(811,157234122645536),(812,1117026313418997970),(813,14942407690241203339330),(814,8966153550553824026798),(815,3506289),(816,1121502421899804825),(820,109962371137673),(836,684627416971264024),(837,116009685147786),(850,70374247710790),(851,846779546028163211),(864,1117027411990945952),(865,13872496542763753201752),(867,12215287862),(869,837749804301860922),(871,864771402066083904),(873,8590811165),(874,9187568547375831818456),(876,930969599633468175431185702961),(877,3449175),(879,4464634545524142047297),(881,126455515504777),(883,1026927379749429394),(885,1026942225639678146),(887,190222692925466),(888,1121529364297220297),(889,1094477525197996179),(891,14757656497436332810258),(892,134706416558269),(893,188024206589974),(894,75264561490556619406639264),(895,9150404751430072582169),(896,8966189605742276329642),(962,196819561537571),(963,188024206590022),(964,2629919),(965,176473763954710),(966,576496490458251296),(967,157234122457110),(968,102816283074587),(969,3449209),(970,111225898316026437949849648),(971,7121280982050149761170),(972,126456320278555),(973,576527280542253112),(974,2028448957264014187371642338213922),(975,3481959),(976,4722884455657577693222),(977,3088512),(978,544999334170386520),(979,130857723322563),(980,100617260548153),(981,170428060852274),(982,103916332589212),(983,576522881690370096),(984,3547423),(985,129205167055014),(986,828762948495417479),(987,3506304),(988,576491542320398358),(989,2351232),(990,8855139778499468304443),(991,11806492703664504242208),(992,101167351095319),(993,8781695141206178521223),(994,8965991420966902775942),(995,69823878667341090608521391),(996,36574175489444981777039408),(997,1080985970856861853),(998,2398342468351354470426),(999,8781695141208057634991),(1000,1292563883072307222),(1001,3481935),(1002,72846193346988650546856089),(1003,3514703),(1004,15302295723),(1005,3121499),(1006,7121280983149728497820),(1007,3440768),(1008,3408000),(1009,3383639),(1010,3088727),(1011,190223230001211),(1012,16175128798),(1013,1040432131183337622),(1014,3416445),(1015,95667310641286),(1016,1121496924475826326),(1017,14315123807345938333762),(1018,3689727158347127603218),(1019,133606032556210),(1020,16309330098),(1021,846779546229497995),(1022,1062978718233223343),(1023,1085473625686343855),(1024,96718788228419618752167965),(1025,1071983717189550255),(1026,3416411),(1027,2842967),(1028,16644571265),(1029,1441187618846277664),(1030,450405597570465826),(1031,1044962120432017583),(1032,2842752),(1033,127005875364010),(1034,35737349390365),(1035,8929061886975671803965),(1036,133053792542784),(1037,133056947904739),(1038,130857387450534),(1039,13208413754460270542886),(1040,16309330130),(1041,126455515504774),(1042,74962293218737005958824112),(1043,70375657111574),(1044,869297544702107818),(1045,16711983288),(1046,1085498366644265136),(1047,70375925579858),(1048,16108069073),(1049,130853629116465),(1050,1117023015421157606),(1051,102816753819802),(1052,316932297315501120111107112986),(1053,8892402621749313249456),(1054,30225580694794831592177682),(1055,9150639008432972570679),(1056,1071953480082595975),(1057,1116976274834137143),(1058,19193372697),(1059,1711434386572542012),(1060,9187568545176003158217),(1061,3121467),(1062,1071985919098314891),(1063,96718788480624496352821280),(1064,1071985916481241263),(1065,222655534088219),(1066,3481963),(1067,11585073225236054728730),(1068,35738087735338),(1069,1085498367650955373),(1070,1612416766616289350),(1071,576524531696156754),(1072,1711429987989159996),(1073,9150449786876590481433),(1074,3449191),(1075,864776894657568827),(1076,8560262133281712922688),(1077,614091106047893552814687387848),(1078,1121521666105114818),(1079,616567288431679170618536394952),(1080,13872528070710124806169),(1081,8634112159971199967296),(1082,136903694680169),(1083,864792845495984280),(1084,75264635363109006095352008),(1085,1071985915675852939),(1086,1914089222441615402),(1087,576496490458316832),(1088,106115020226720),(1089,4237642502641024136902981601790237691821367330),(1090,73449401725068866288173190),(1091,1085492868750647490),(1092,1121529363693240532),(1093,1094477526070509718),(1094,122060287877280),(1095,1117014767137194136),(1096,1094477526070542490),(1097,122060556279968),(1098,842273747780214938),(1099,133605831188693),(1100,1094498968359362743),(1101,828762948898046099),(1102,2842911),(1103,66528171720760),(1104,70374918864922),(1105,134706416484541),(1106,14020102016151365050397),(1107,299615645683329272013247643682),(1108,1071983718934585510),(1109,1099011915513651410),(1110,1441187618644819997),(1111,1441218405574549536),(1112,1630365194696540234),(1113,14020966698481915174944),(1114,8966189605742343676104),(1115,3689722655297256308770),(1116,1121529911972389045),(1117,614091105974102072920221810888),(1118,3473536),(1119,122060086575264),(1120,1026940025743884441),(1121,62480206769723252257225476491819876377),(1122,8597223194669492920498),(1123,72846562335930364978766032),(1124,134702725243050),(1125,1288061931168702486),(1126,1099011914909311159),(1127,157233854021658),(1128,1396217593001820182),(1129,70374650331191),(1130,1026942224498704541),(1131,70370891874326),(1132,279807395206457740615961870370),(1133,8966176068551893532811),(1134,122060556402769),(1135,3121280),(1136,950360688727310483),(1137,70376462450714),(1138,576517383058284569),(1139,68916963045294472143847581),(1140,96718788228419618550841369),(1141,102816485294234),(1142,3514711),(1143,70372703862806),(1144,133605831155925),(1145,106115489857593),(1146,999917878491947153),(1147,183625354707018),(1148,576493191252230170),(1149,576527276448301081),(1150,106115490054297),(1151,62129588469840),(1152,450405597503356962),(1153,576527279736946744),(1154,1035929081647349934),(1155,544992735422504985),(1156,157233854021661),(1157,8781699644807752057007),(1158,13208413754460270772294),(1159,13208891140419489685574),(1160,3948071662766516830290),(1161,1474734),(1162,70370891874329),(1163,71939609680746622754275463),(1164,15772475614),(1165,1085498363825438865),(1166,75264561576132711256883380),(1167,4280153591239116816464),(1168,8781695141208057774274),(1169,14564352151),(1170,614090803816416130059610947782),(1171,172627352576042),(1172,1058449279075868826),(1173,1121530463808970968),(1174,4169414566256264708130),(1175,190221686227003),(1176,14564352146),(1177,66497229585940075653529739),(1178,1121528814205984976),(1179,8892402628897749467340),(1180,8781704123664878059658),(1181,75264524660127665212825794),(1182,1085498363825406097),(1183,123616354697178089397747746),(1184,23220543517),(1185,1121529914053157077),(1186,30226244885682721344733202),(1187,1094478076094881962),(1188,1071985919098437770),(1189,869298094323531929),(1190,3911169165218671771666),(1191,122059549286545),(1192,576496490189815840),(1193,35738087718944),(1194,12765597309552113762330),(1195,2312442300053332916468614301057042),(1196,133602609111123),(1197,12618023354763682529302),(1198,15302295731),(1199,1094478076094660755),(1200,990910679237533849),(1201,103366643761299),(1202,1085498366040080493),(1203,196819561537634),(1204,869295895300276381),(1205,869298644146430006),(1206,14020102020550821240924),(1207,544755278406032920444406988938),(1208,1121523865061171383),(1209,105565801308316),(1210,873796744135131270),(1211,3689727158347060494354),(1212,188022394601497),(1213,23220338717),(1214,8892402627796627103889),(1215,122105197422659802929365026),(1216,74962366992199753001500882),(1217,8966135548799832473746),(1218,1094504467595583690),(1219,183624683593798),(1220,14020102020550418202669),(1221,222108463186019),(1222,1630361895557636173),(1223,8154397742012795330696),(1224,1071983720075436198),(1225,96218677297201),(1226,136355885252797),(1227,8966180598543021744322),(1228,1089975025887764626),(1229,8929066404872709161106),(1230,846779545692643467),(1231,1058449279075721355),(1232,11806461204855794393129),(1233,72846193346999097115558048),(1234,8929066404873044705419),(1235,132502963740842),(1236,1040432681274695830),(1237,8781523973630522900614),(1238,71939609680754869359984774),(1239,71939757254709658328088714),(1240,8781690629910171271334),(1241,13651113095329265180727),(1242,15369437304),(1243,8781690634855624401031),(1244,9187564047074940698790),(1245,14020102020550821240892),(1246,13651113095330943262770),(1247,136905574211810),(1248,188022394601527),(1249,1080966175620202523),(1250,1080994768225058986),(1251,1657386792527921232),(1252,297269464196800530),(1253,1089968428347703360),(1254,133052987752562),(1255,12483723322),(1256,819751900950118534),(1257,71938244396500786684706950),(1258,1071982067720781999),(1259,1071957328373563527),(1260,12886376512),(1261,824256600088977543),(1262,1117026313418776754),(1263,129204428857514),(1264,1085498367785369776),(1265,1116998273120755879),(1266,1071983720075149446),(1267,8966189605742276296870),(1268,126456722677824),(1269,8966189605742343676070),(1270,102816753819818),(1271,1099011912359174291),(1272,14832787602),(1273,58639654561363699512197254),(1274,9003105614084372316335),(1275,72846562326920965626806448),(1276,183625623142470),(1277,1121521664494346375),(1278,1058470169796796554),(1279,1058473471284658342),(1280,1089999760805240938),(1281,133050571628661),(1282,16175194339),(1283,999917878760439964),(1284,8486321992267675230262),(1285,869297544769216672),(1286,869297544567799968),(1287,8781708649256550097071),(1288,1058448728514551943),(1289,14832705692),(1290,122056528863321),(1291,1071983716719779975),(1292,1026937277300359313),(1293,1071953480082710663),(1294,1004399485672153223),(1295,6789226075725338370219),(1296,134702725243019),(1297,111225898316026438285582384),(1298,65289410570967669760229521),(1299,1085496168560754889),(1300,1121528814205984944),(1301,9150670557826466250928),(1302,72846193346999097384140994),(1303,190222693007386),(1304,136355549880537),(1305,116562394153159),(1306,112163810771143),(1307,9150679559526484951190),(1308,72846525446946367144100034),(1309,1121502422369714342),(1310,1116994972370542650),(1311,1116992773347287094),(1312,136355549880529),(1313,9150269687976908865625),(1314,131955691233424),(1315,1103483076057931942),(1316,15503966383),(1317,6752296552731908432018),(1318,15772401839),(1319,114908629901446),(1320,1071985915743035531),(1321,136902151209113),(1322,58639839069350577686372486),(1323,109961297395849),(1324,65288783476248604570755208),(1325,74961998034774437586477204),(1326,129204428857483),(1327,1117026313418735794),(1328,73146875099735434166681735),(1329,8375691105909326872751),(1330,16175055023),(1331,8781704123664945242250),(1332,196819561537574),(1333,130853696299047),(1334,14027415690),(1335,1071985919300223180),(1336,130857656164578),(1337,15973834981),(1338,106115288719534),(1339,132507124932784),(1340,614091106047893551712155599023),(1341,132506923442337),(1342,75264635363083714307678375),(1343,1094498966211616915),(1344,9150666055327894225062),(1345,1040432130981437511),(1346,8781713157805590397102),(1347,9187523484988258820246),(1348,14020070494802264154141),(1349,9150675058121249792105),(1350,9150639029324163661929),(1351,130857186001071),(1352,126459139489894),(1353,1035929631402541120),(1354,16644472952),(1355,106115288719480),(1356,199018786078762),(1357,4722888951009458487325),(1358,71939498851666691932684463),(1359,846779546229465235),(1360,9150679559526753444023),(1361,203417436708962),(1362,136355683663989),(1363,1859764),(1364,125356876423347),(1365,8412589094906520223878),(1366,125356406530182),(1367,1090003059340124272),(1368,136349911810141),(1369,133051376877661),(1370,7121289990348647784615),(1371,58337570707452373950128295)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576200,get4 s2576200 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576200 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35255cc5010e39 0x258e4b1826d0066 0x149a55dc39310dd 0x1ff438b4abd8892) (w 0x277a55fc4910926 0x12ac48d49df82ca 0x2b06554826e9237 0x206e245881b0919)) (q (w 0x9ba561c1c504d1 0x6c1074ac580ce 0x83a563c1c504be 0x2b2e00d8ac99552) (w 0x1bea566c13f0315 0xc2c29d4acf8766 0xf0c04e4ad1861a 0x7140db851695a7))) (q (q (w 0x2b5e033820e95ab 0x123a133c1c304ce 0xdac4884ad9895e 0x20d641a89e09223) (w 0x1e924f0c1410419 0x237c4234adb8766 0x25642a54add8aae 0x15ec2c9864d07a2)) (q (w 0x14f44b849598f6e 0x14dc177853a8a7b 0x229c1d7852495bf 0x7fa570c55711b2) (w 0x9145534ae3835a 0x8ec5534ae58a6e 0x34008868895cf 0x1a2634b80070d2e)))) (q (q (q (w 0x4400680070c29 0x2a9c52f4ae98ec6 0x116e30b845a95d7 0x62a30bca7713a9) (w 0x56c0c34aed829a 0x3b40158040830f 0xc533404181e6 0x2bbe06286aa94cf)) (q (w 0x1a32578c08f0d1d 0x52579c097011e 0x1d7c5484af5801a 0x273600889cc9523) (w 0x80257bc5591179 0x30c0fd4af9812e 0x87408282a895f7 0x288454f812695fb))) (q (q (w 0x834107801b03e6 0x26ca510c1e903de 0x30c2fd49b386d6 0x109c2118534953f) (w 0x2c06082869895ff 0xaea581c21f12a1 0x2c1e08d8b05832e 0xb4416782db0cb1)) (q (w 0xf7c2ad8a9a9613 0x71427c4a9b850e 0x1914242816c9617 0x170e2e183d2890b) (w 0x18ea49fc283127d 0x2c360ee850d0bea 0x15c20dec1bd04d5 0x152210cc2210432))))) (q (q (q (q (w 0x12fa587c4bf0a3e 0x1eca588c5270a86 0x215423b4b138282 0xc5618a804c962b) (w 0x127a58bc3c30a71 0x28e426a449f8b32 0x124c58a8af68b33 0x2c6e1b084d49633)) (q (w 0x15222cac5950aa1 0x63c0c44b1d91be 0xff41f28a18963f 0x253c4608b218802) (w 0x13f41c483729647 0x2c9e0ad8b1e964b 0xf4a594c1370405 0x14e2238c54d08e2))) (q (q (w 0x1002595c511048a 0x9446a4b2d9432 0x43e0cb810e965f 0x2f405f80790145) (w 0x2c0e2af8b029663 0x2ec05b80190625 0x2a7a599c1eb03e2 0x118c4fb4a9f835a)) (q (w 0x2cde50c8402966b 0x2ce64d183b907f9 0xff41ff83bb1431 0x2cf60d685fa9677) (w 0x2af259fc24311f9 0xd041744b418aba 0x20b626a882d1687 0x15a4064c0c90ac5)))) (q (q (q (w 0x24e0498562968b 0x21b25a3c2450571 0x2d261ff840107ce 0x139a5a5c59d0811) (w 0x181c09784090a06 0x2d3625384d48a07 0x2c5a416c38d1059 0x10542204b4f8492)) (q (w 0x56c40949ff93fe 0x2d4e20789e496a3 0x24725aac31d125d 0x96a233c46703d2) (w 0x16342df878f0f82 0x16fe06682ab0b96 0x10c23e0c40709d5 0xf1429d491d826e))) (q (q (w 0x8321e2c24108c2 0x1e925abc1e503d6 0x288a50acadd142a 0x157e2af84490db2) (w 0x84236cc86d07f9 0xd644364b598112 0x2cee08b8b3a96b7 0x2d761f288871691)) (q (w 0x82a5afc23914b1 0x2412105c1e51666 0x2cce11f845d0332 0x1aa25b0c5010d79) (w 0xdac3154b63843e 0x6d62a781b496cb 0x26722a7c2930d8d 0x344f9499d82c6)))))) (q (q (q (q (q (w 0x2aa409a8011000e 0xa6e14d826a93e7 0x16025b3c14113c9 0xb1c1d345818002) (w 0x62c0174b698586 0x63c5b6c13716d7 0x48c02c81b496df 0x25c3e888ce836b)) (q (w 0x2dc620783388fa3 0x15a25b9c40f0d71 0x25cc1374b75842e 0x26fa4b9c16504da) (w 0x1ffa279c4f109e6 0xdac4bd4b77953a 0x210c37f868c96f3 0x210c43186908dff))) (q (q (w 0x4400680d49087 0x83c11c89f281ab 0x27363b589cc90c7 0x154c55387d90911) (w 0x1a0c10f866c96f7 0x2dfe093820c96fb 0x1aea5c0c007001a 0x3541374b83818a)) (q (w 0x2aa443140d58fb2 0x2e1e06188d6970b 0x17525c4c1a50bf5 0xb2c21e4b8b8196) (w 0x4b45924b8d85a2 0x21a5c7c1c5158e 0x21e05e80b70722 0x1f1206ac95d01a9)))) (q (q (q (w 0x2bd21c8c26b133e 0x25724cfc0070022 0x640434af583d2 0x6604d85ed0422) (w 0x21e001800501b5 0x3aa5c8c0cd0e11 0x9c05f4b93807e 0x2e064ae8b80972b)) (q (w 0x218a5bfc12b16fd 0xc0431c4863838a 0x83c04c8b248c73 0x2b5656a8538972f) (w 0x24324a4c5531291 0x144429c4b9985e2 0xb525cec2471737 0x2e216ac5530942))) (q (q (w 0x10ca1c6c38d072a 0x6fc135443385e2 0x217642e853a973f 0x2a525b1cb630d7d) (w 0x180a5d0c6c7043e 0x2e8e00680070022 0x2ea5d2c2f10e51 0x18021dec3bd00fe)) (q (w 0x2e9e00680070022 0x1b943b287510f39 0x2a162a98a848f3b 0x24d25d4c3a90175) (w 0x144429b4bab8922 0x2ebe16e8636975b 0xbba5d8c3690ba9 0x2ece29d8537150e))))) (q (q (q (q (w 0xdac37d80f507a1 0x2ede3ed8546976b 0x2ee64ae80111649 0x13da5ddc95d1649) (w 0x2baa5dec1e503e6 0xa3c4a54aeb92ba 0x4d40088b809297 0x252453887d89703)) (q (w 0x49a538caa70aa6 0x83c10685ed0132 0x445538bba977f 0x2e9e3b38ba69777) (w 0x267a5e0c2f10ee5 0x227c4e6499f8cf2 0x2f164da895c9787 0x16025e3c2951399))) (q (q (w 0x2a522c0c6c90e42 0x227c3bf47219786 0x2d8436186b69787 0x2f0e5e187809793) (w 0x2aa455287a50ebd 0x2f2e0db8ba7152a 0x2aaa5e6c169091d 0x2aae0068135000e)) (q (w 0x73a5e7c4491205 0x33412d4bd183d2 0x2f560858ba697a7 0x28ee00881271475) (w 0x206a44dc0991135 0x2abc4de4bd78922 0x28024dec77f0ef2 0x14044dd4a018926)))) (q (q (q (w 0x26ee3b987750ee2 0x2e8a5ecc49300e5 0x9c05e4ba38d6a 0x18145e7860097b7) (w 0x12b43804bdd8bb6 0x289e1708a268e03 0x67a3e7c4b10f9d 0x8ec543419f85ca)) (q (w 0x22d625688b4950f 0x200a3eac2d70fa9 0x15745114bdf8962 0x2f862a9818a9447) (w 0x2122412ca771049 0x106c22c484985c2 0x167e090859e88b3 0x82a24fc41d093d))) (q (q (w 0xb7c59a420b83d6 0x2c8e0848b22966b 0x14f20d5c1230355 0x20ac233453d847e) (w 0x14ae2b0852a88cf 0x1f520cfc2d9033d 0xc2c424456185c2 0x1f5616b8b348617)) (q (w 0x18ba424c237156d 0x29dc416462f8ab2 0x9a4212895c905b 0x1dca55bc8290912) (w 0x21c24dec781137a 0x2cd634e8781155e 0xf8429288a70a91 0x2b7411487930fda))))))) (q (q (q (q (q (q (w 0xa0444f87df0fc2 0x23c46542298a02 0x23761eb88dc97c7 0xf1a5f2c2cf09e9) (w 0xd8c1e3c401117e 0xecc3cd48bf911e 0x2f9e3448aa5152a 0x2b3a5f4ca4317b9)) (q (w 0x27343448a95011e 0x2fae11b87df0db6 0x2a525f3c21517cd 0x40435d4bed852a) (w 0x1c841d9868897df 0x2fc61478a948e43 0x2a525f9c8c10801 0x1c8610a82370e42))) (q (q (w 0x2fd633181010cc9 0x268e1fe83bb1345 0x2f14003800d1475 0x20ac28d828f026a) (w 0x2ccc29b4a3b847e 0x2cce11f81e503e6 0xd443d2851f0985 0x290c5ee86010bb6)) (q (w 0x3c009875b078e 0x242bd862905ae 0x147e2498a22878f 0x2792521c3b31205) (w 0x1c0068011024e 0x2f765538bc5826a 0x2fa25fbc3b30d35 0x2fa6003800d0022)))) (q (q (q (w 0x2fe621382e709d9 0x2fee2aa84b1005d 0x18b6511862d0d85 0x4aa320c6410d85) (w 0x292c1074bfd8386 0x287e50f8267041a 0x18b624985010c59 0x2a02525cbcb143d)) (q (w 0x2ada5e5c1410962 0x1bda55bc4af02ca 0x186c51140018002 0x1a6434f84070926) (w 0xecc34e461b8766 0x2ffe28f8a908def 0x63c30d815b1052 0xacc5258bf70dee))) (q (q (w 0x2a2a30dc57b0c52 0x1a6237bc903113e 0x140434f48298766 0x20a422485270766) (w 0x854525cb350dee 0x15ec31f861b056e 0x287a30dc119005e 0x1c843b782b71552)) (q (w 0x186e08c802f0c36 0x1cb439483b30c59 0x18b6395868f0e5e 0x1e92390c2811375) (w 0x2f243908a231402 0x2fdc28f88288e43 0x270c19847218e42 0x19342bb87210d3a))))) (q (q (q (q (w 0x15ec3db86290c7e 0x18fc525462d8c5a 0x63c15b82150af6 0x23c5c3462d8c5a) (w 0x1cc4500c6bf0e43 0x3fc30d862d0d42 0xe9230dc1190226 0x1b0c31f87e305e2)) (q (w 0x1ca457883b30a02 0x1cc4347872f0e5a 0x280e50187a48c5b 0x1a7a50fc67f0cf6) (w 0xf5c1d986851512 0x1934261835107f6 0xea4224857b0c52 0x2cd6526802e9497))) (q (q (w 0x186a500ca010d41 0x2f2c335461b966a 0x46c30d8919082a 0x12bc0b289c48c37) (w 0x1e4c3618a908cd7 0x124c1d985490ca6 0x2ba45528ba70d12 0x1902329c271051e)) (q (w 0x1ca42498a3d0a02 0x1906395872f0e5a 0x232c203839d1219 0x2fdc1d986850d3e) (w 0x15dc3ef88651406 0x2f8c35d439d8f6e 0x15dc4dd839d0d3a 0x19042bd87b70c9a)))) (q (q (q (w 0x1cc21cec2710ca6 0x1a840478bf1170e 0x244a1cec39d0d7e 0x1a62320c28f0cd6) (w 0x1b743a587750452 0x15ec31f8bc91406 0x8a41d986628453 0x270c48a42298c5a)) (q (w 0x18b450082290d3a 0x8a6209839d0c82 0x46c1148bdf005d 0x186c15881130232) (w 0x8dc30b439d81fe 0xbc3ff81990956 0x20d4412461b873a 0x12ac158860d0c5b))) (q (q (w 0x1fa41ce861b005e 0xa0434242b1873a 0x2d821ceca3d0766 0x186e2a6854907be) (w 0x1906335865317e1 0x2a9c3e382370571 0x2f9a3a5cbcb0842 0xecc3e447c7847a)) (q (w 0x2a4c5748689174e 0x2adc10a8237152e 0x19040c7829d0572 0x2fec1588413005e) (w 0x124c2b28a228c83 0x104c548866b15d2 0xa3c5d38271031e 0xbc5f88aa51492)))))) (q (q (q (q (q (w 0x190411e82b9051e 0x19ac32945658562 0x29d45318a951492 0x220415d82bd047a) (w 0x211a2b2c2b10aca 0x292c1fe877f07ae 0x40435b46418752 0x8a43318bef1406)) (q (w 0x1d2c5f582b9032e 0x28f2114c2b1005e 0x8a441488df0c82 0x2fac15c8271031e) (w 0xac42b2802f0e96 0x8a601781970d06 0x2e9c54a8aa515b5 0x8a414a8a910d12))) (q (q (w 0xbc3a58beb0572 0x293c05f42298562 0xea450f46418802 0x7c4105809b0c82) (w 0x8f415c81970532 0x2a9450a89cc83e3 0x7c414a8bd51522 0x9c42b2802f0e96)) (q (w 0xac4114823d0572 0x7c601781970d06 0x2f0a105c4af0911 0x22043e342298dee) (w 0x7c615881f1057a 0x66425588810c2d 0x7c42b2c02f0913 0x212412f41f18562)))) (q (q (q (w 0xbc3228aa114be 0x2e8a158c555038a 0x60c4e786890e42 0x23fc46e88608307) (w 0x11245fb83a9073a 0x1ac04e439d979e 0x15dc5f186648c2f 0x46c33786630f6e)) (q (w 0x7c407f82b10226 0x1d2c5ef46418232 0x1bde3af8be88ca7 0xbc32081830579) (w 0x1bda0c1c1f10562 0x60c10a8237179e 0x124c55888a48e43 0x1d2e398877d0d7e))) (q (q (w 0x1c8410a839d1051 0x1934526874b0306 0x7c4158802f0af6 0xa545ff8ae88e43) (w 0x1f1e15e82b9031e 0x1f2611b82150ded 0x2fdc200835111fd 0x1f242248bcf0752)) (q (w 0x15ec31487c7042a 0x20965f682b88f93 0x20d610a823717d1 0x1f263e4876f104a) (w 0x19040178a4d0e42 0x1d9c41a81828e43 0xa545d341838e42 0x60c412c8350572))))) (q (q (q (q (w 0x60e32087210ece 0xf1c14c81a10aa9 0xaf415c818f032e 0x7c4158802f0c82) (w 0x1d2c1ce86f68343 0xbc2bd864d149a 0x8dc10a81f10562 0x2fbc34e41a18342)) (q (w 0x60e0c181a1073b 0xbc52686410f92 0x6843b388248343 0xaba0c1c6410306) (w 0x8f415e82b90266 0x2bdc2ba87c68343 0x6845d38a950532 0x194c0c1823d0572))) (q (q (w 0xac40178a4d0c82 0x12ac316418383e2 0x7c601781990343 0x60c3f481830c1a) (w 0xabe0ad825c8307 0x220a158c11b0cfd 0x30c12d43c791b2 0x1a7c08086bc8c83)) (q (w 0x1bde11b89688ca7 0x222a390c3df1511 0xe4c27c474b9046 0x4b45508b7e8f8f) (w 0x29343bc47c99612 0x9ac0e181289047 0x1bbc39e482584da 0x2ec18980b6906b)))) (q (q (q (w 0x48c09284ea816f 0x1f061b587c08627 0x1bec1d282f10ee9 0x229611c820e9107) (w 0x2382353c6a71049 0x63c428407180e2 0x21460368a7e904b 0x2a6246ec63d0cb1)) (q (w 0xdbc5d848df880e 0x24565508ac691c3 0xa9a4b4c7d90319 0x21407849bb9622) (w 0x108c21284d0810b 0x61e0c7818681e3 0x21e2500c15b17ad 0x10c0244a039576))) (q (q (w 0x285614388608087 0x260a50fc49308f1 0x288e16882cf0026 0x1c2a4a6c2c91299) (w 0x15643c04a4b9086 0x40c3324a4f8aae 0x298e06683d094bf 0xba53ac1110cdd)) (q (w 0xa545a34a7f8332 0x2a4e0cd802e9513 0x28ba54bc19b0ce1 0x4043484aa19022) (w 0x4143424aa58d5a 0x31c14085c29563 0x41439a45c3863a 0x2aee5c48958956f)))))))) (q (q (q (q (q (q (q (w 0x24aa537c42114dd 0x66c4014adb8a22 0x20ee19d883a9007 0x22ee19d83411175) (w 0x2aee14080c71575 0x80259ac35f0801 0x28ba09cc2210272 0x21e25a3c493176e)) (q (w 0x1f6c517487995fe 0x156c39f47db90c2 0x44c5a44b618ab2 0x2ac60818ab0970f) (w 0x1de23cbc79709f1 0xc744584b5596aa 0x23d61af88f49763 0x2cd2593cb2704b9))) (q (q (w 0x1ef439f4b358236 0x2ede37f82ac8f7b 0x7ea552cab11549 0x1afc38e8ab1818a) (w 0x6fc4ae4bc38d42 0x22164ce88849793 0x9aa3e3c3870f8d 0x3444e94bc99792)) (q (w 0x34409449d381a6 0xc656184dd0062 0x9a25eac0d10259 0x2f5e3e280d10252) (w 0x2f52442c99d110a 0x34c5eb4bd581a6 0x2f8e0b1812897af 0x2f9e1c383931615)))) (q (q (q (w 0xab25f4c1030d69 0xd8452f4b1f963e 0x178a5f5c0ff0802 0x20e22f1c7211096) (w 0x26a41098215034a 0x27b410747218282 0x1b4a41cc9f31552 0x23c289484b8ab6)) (q (w 0x27b608d86808a27 0x1a7a4f9c55b0e82 0x144e1d483c30a26 0x100c37e82451399) (w 0x156c3a082f10a26 0x11744be86808a27 0x1d0406285130eea 0x194a289c9f30ab6))) (q (q (w 0x194a4bec0dd0786 0x25f420186fd0492 0x1d0406e89f30a26 0x2a244e645138ab6) (w 0x1d0428986bd0226 0x62401745138ab6 0x131e12284c692fb 0x144c4f9c3610d01)) (q (w 0x144c25587048a27 0x2a261688be48a27 0x18645728ae710ed 0x21de250863d08ba) (w 0x24430788ed0749 0x1a44385873b085a 0x2a9c0dd855b13d2 0x2f9620283c30752))))) (q (q (q (q (w 0xc7c1a3802d0915 0x52404f8021025a 0xa44ae81bb0382 0xbcc5f2819d0332) (w 0x24d4268863d088e 0x21b4502887709aa 0x208427c84f5110e 0xa654483c3077e)) (q (w 0xb61df81990295 0x27a439d864b0741 0x111c26a802d0ab6 0xea431e893b0942) (w 0x21b44438a05080a 0xc7423a402d8842 0xe8c2f588550293 0x1a4439e870b0122))) (q (q (w 0x12445728ae70ab6 0x24d422e8619081e 0x10142108887005a 0xd9454483c30752) (w 0x156c38540298052 0xc7e2ad8690805b 0x13b21a3c55b0e75 0x108444340298052)) (q (w 0x156c39c464b85a2 0x21de2ad87349043 0x44006819d0029 0x27dc2ad89d9000e) (w 0x24dc1f88554926b 0x52a16cc93505b2 0x109c1df82d90956 0x52e014852d0a22)))) (q (q (q (w 0xb4416687d9091d 0x14b40a584a71276 0xa601484270a22 0x13b4007851114e1) (w 0xff4201864b110e 0x14444ae414b95fe 0xb441678a8909fa 0x1f54231853e85b3)) (q (w 0x2e6c5bd452d95fe 0xba425084d50566 0x29ec1fd82d90a5a 0x52e57f84a70296) (w 0x13b416cc5111771 0x18f456d8aa68a5b 0xa40a58aff0a5a 0x2bfc43b88868297))) (q (q (w 0x2eea29fc14b0052 0x2bfc23185350a22 0x2bfc553852c88c7 0xe9a49ac0290a22) (w 0x91c27c8af306ca 0x2dec49bcae703c6 0x10b430788ed14f7 0x101431e84a105e2)) (q (w 0x14e42768347088e 0xba449a892b0a6a 0x21dc1fd8aff08c6 0xa6014814b0a7e) (w 0x183c4768937154d 0x52e1788405085a 0x23c0168241063d 0x78c4ae453f812e)))))) (q (q (q (q (q (w 0x183e1a3814b09ee 0x131c15987d912f9 0xfec20185530c1e 0x14d4223894305ce) (w 0xa41dc850f0a72 0x131c1738bba8567 0x19ba307c0290772 0x41433849358f1e)) (q (w 0x184418f87b1126a 0x10140e5842d0482 0x13e427a81ed00c6 0x14d422385390732) (w 0x2db421846118a1e 0xb249ac2f10f3e 0x18440d28b0b0f56 0x17ac1d3836509f2))) (q (q (w 0xbc429f89350b6a 0x1314267860f068e 0x111c10a82b306c2 0x250c1dc85350a72) (w 0xa628980290a1e 0x225c287814b0a71 0x29ec31e402d87d2 0xd04171853909da)) (q (w 0xcdc2438aa70a22 0x14b20a5c5530682 0x52a2dac8210c7a 0xcdc2da84870c42) (w 0x208401682e30682 0xb61a382f10aa6 0x14d4268850f1685 0x111c22e802c8297)))) (q (q (q (w 0xfac23188d50296 0xa4289855307da 0xb62aa882110ee 0xb40a5c4ab005d) (w 0x118e57f8bba805b 0x16d6289802d1656 0x2814276842705b1 0xfac1dc85130aaa)) (q (w 0x2752014c0290b6a 0xcf44fb886d098e 0x11745148b8d09ae 0x27ec5bb42d994ee) (w 0xb6453b814d14ce 0x132405042d98316 0xfcc29c44c786ae 0xa640f9860d0a27))) (q (q (w 0x5943ff82bd0226 0x9144ea42d985b2 0x16d416c81888b6b 0x6644ea42d994ee) (w 0x2992307c82b005e 0x183c3ff81f30a26 0x3f43c78aee8c1f 0xbc44bd86b68c23)) (q (w 0x8fc307462186d6 0xbc0cc84ab05b2 0x9142ac8ba685b3 0x24d62ac867e8c1f) (w 0x24de0b2896315b1 0x14e2125c1ef0495 0x10024a1c23b148e 0x182c29d495d905a))))) (q (q (q (q (w 0x21d643a84be92c7 0x1af24fdc19b0d01 0x291c30c4a05850e 0x2c04e46198476) (w 0x14407e4a678006 0x2732028c08b015e 0x394024408b8486 0x3fc582870494f7)) (q (w 0x22c3298681178e 0x2a264e587048ca7 0x3fc32982bd053a 0xcf619e881a8ca7) (w 0x15ec2e8864d0a55 0x206e2ad82790aa2 0x1dac0818b230d79 0x1a0432987410eae))) (q (q (w 0x2b960ad859495b3 0x1d0456c81050d3d 0x230420146538ca6 0x23f2577c11715b3) (w 0xd9458548fd847a 0x2b160e18ac49687 0x83c09f81c3024d 0x1f944384b778422)) (q (w 0x2d0a3f2cacf0a02 0x5042224b4389fe 0x27f44ce89369737 0xe465eb8390926f) (w 0x245e2a98145122d 0x134c26a8413098d 0x7ea4cec5531452 0x10f44f4489d913a)))) (q (q (q (w 0x1014514c55305d6 0xdac1ea4bb9874e 0x267454b86f4978f 0x10b4203873d0942) (w 0x27a41d085eb0f3e 0x21b4159836b0e76 0x1ce4404802d08ba 0xfac1d484470e6a)) (q (w 0x29aa159cb6107e2 0x19c437a84310336 0x154c1d385eb0f3e 0x1cec016836b088e) (w 0x2d84404845d13d2 0xef403e85168bd7 0x1a4429c810d0176 0x17ac044808f0a7e))) (q (q (w 0x2d8401684db0566 0x11f438542b39012 0x22404b853f0862 0x25ec2fc85eb0f3e) (w 0x1cec4f482b30d5a 0x2024016845d06d6 0x2ee2159c44716c2 0x21a429d84e50a7e)) (q (w 0x18d442286910786 0x17f42fb87b10db6 0xb41ef836b07a2 0xef61598b611012) (w 0x20d223ec7b11089 0xdac51483a7100e 0x17ae1598741082a 0x3ca1dec3bd0d59))))))) (q (q (q (q (q (q (w 0xbbc0f981f5068a 0xfcc1f583f11276 0xbbe2a9853b0a6e 0x24ec29a81ef13b1) (w 0x136c177853f0bd6 0xef45b08809005a 0xd1615987350e72 0x136c177883713b1)) (q (w 0x1ce45b08809005a 0x1c7c06082b30e6a 0xd1406286ad019a 0x3c00980148567) (w 0xba177c009002b 0x156c159434582ca 0x1ab44a786708567 0x1bec2f787b1108a))) (q (q (w 0xea401682b3011e 0x21dc43683c3063e 0x156c5b088211012 0xef619b8320863f) (w 0x1cf229bc2b30aa9 0xd2c4fc453f8ab6 0xfec27f835106d6 0x208415986d50a6a)) (q (w 0x101c178831f09b6 0x129c29f84a9068e 0x20245b0802d0a6e 0xfec1eb89108697) (w 0x101c1a58447098a 0x12a425383470a7e 0x2d8401682b30a6e 0x1f62016c31f1012)))) (q (q (q (w 0x1cb2159c53903d6 0x164c517431f835a 0xd2e005896e868f 0x292a29bc1ef148d) (w 0x2404531453f8dfe 0x286433845eb925e 0x109c44345f78e72 0x17f65c689208bf3)) (q (w 0xe9a37fc36b07a1 0x1eec308480786d6 0x121c19a80a09013 0x139c31a87de9043) (w 0x2484182843c90d3 0x21de04c8b84860b 0x25e2488c5f31615 0xf7c55d49218766))) (q (q (w 0x24dc5de800c9277 0x24de0b2840f1292 0x20824b7c5531501 0x2b444b149799062) (w 0x26762a98a8e92c7 0xcc2514c55316e1 0xaa43c88a47820a 0x1e4608285d10f62)) (q (w 0x2e3a525c8ed074d 0x2c92535c1c515ae 0x154c4be4abb90a2 0x13a627487e092fb) (w 0xf741ec8b8b07a9 0x1f8441782ed100a 0x13e256bc31d0d4a 0x1daa5b0c1f303ca))))) (q (q (q (q (w 0x2b5a5b8cad706d6 0x4742e482c106d6 0x27344e282c18c2a 0x1f64008800d000e) (w 0x2e9c2ac8aa71776 0x1d8c2768b709717 0x105c36b874514de 0x2e2c21382e505ce)) (q (w 0x105e5d38aa70ab2 0x1b5e20f841910bd 0x11ee090812508f5 0x1a9436b82c315ad) (w 0x1f8430e847b06d6 0x44c37b447b863a 0x914567877c8daf 0x1b5c15c8af30d36))) (q (q (w 0x1ae408982950216 0x1edc40288ed12f6 0x9a237bc36b0fc2 0x28fc5718a3d068a) (w 0x85412281e30df6 0xa5408582b915e6 0x1f9434247458226 0x85412282430d7e)) (q (w 0x1aac0d68bd294df 0x19925b8c271051e 0x2dc415c8b8b8236 0x1d14354809714de) (w 0x29be1a683a68e8b 0x3340448b7187aa 0xa3c0f286ab041e 0x8dc36b8b8b0572)))) (q (q (q (w 0x15cc1b5897b0e8a 0x1f7c2e0880511da 0x11ec37b87e10f6e 0x153237bc553082e) (w 0x9c4397825d1402 0xc6408c88fd1296 0x21141e9877b0d3e 0x1af406283df1282)) (q (w 0x2a2444047458dae 0x23f614e890901fe 0xe9422382eb13fd 0x4dc1d989070452) (w 0x8541228af90f06 0xa5408582b90d3e 0x25c47e86bd0226 0x23b42b987450e36))) (q (q (w 0x170440287ed0aee 0x1bdc3f087b70fbe 0x2ef220bc553082e 0xae456b86b716e6) (w 0x2e2c35186b305e2 0x1f84402897b074e 0x1bde3db88ed16d2 0x1bdc15c836516c1)) (q (w 0x1d1653e802e8def 0x13247ec291021d 0x39441b49078046 0xfc4608aef14b2) (w 0x22f2072c0230092 0xf9c5c9487d90fa 0x158446a89a29403 0x2a26148826c9347)))))) (q (q (q (q (q (w 0x2eb22f2c1eb0bc9 0x92c29d4ad7848a 0x156458e424b8a6a 0x1bc1b94b1d8926) (w 0x2ef455d826a96e7 0xf0447a4abb837e 0x15ae0ea856a91eb 0x2c7e0b284af163d)) (q (w 0x269a4d1c10d1345 0x88c3cd4b8b8332 0x6fc4f884f8971f 0xc7443e4b9393de) (w 0x9a40b2863c90fb 0x206640c8834975b 0x1bbe38b836b0ddd 0x243439d48358e36))) (q (q (w 0x9740ae883c9773 0x230a5dec7e10b82 0x1762461c5cb0c7e 0x16525e9c35506a6) (w 0x187a5ebc0c704ee 0x77c41e461f8a02 0x144057815702f2 0x193a028c0b1055a)) (q (w 0x140403940b184f2 0x193e216877282af 0x20025f2c40f1291 0x7ac10748018206) (w 0x2fb63b38aa9174e 0x1a9a5f7c1030d75 0x1a9e5f6813f0ea6 0x2fc606880d30c01)))) (q (q (q (w 0x27bc3c08aaf0b65 0x7bc11d839d0e7e 0x1aec10a8239046e 0x1fec30083df16ee) (w 0x1d9c3a98aa9174e 0x1a9c5f886bb17da 0x2ad413345b3827e 0x1a9e0db86e684cf)) (q (w 0x2e9a3fdc1b7174d 0x1fec10949ef8472 0x14415445b38b66 0x16142bb85cb00a3) (w 0x1d4408287b70af6 0x1cfc01687650dca 0x1e045d382370766 0x1a742d982150112))) (q (q (w 0x8ec5d347fb93de 0x27be10687fb8ff6 0xb439f810311ad 0x2ad41478ba6956b) (w 0x27bc09f8bf10d76 0x16cc044826f0182 0x2ad6527818293df 0x12bc3ef86351379)) (q (w 0x154c2588ab5005a 0x6344f781c5034a 0x26f62d989ef0412 0x9a43b387530dcd) (w 0x2b144de8269036e 0x18f444c49bd8b66 0x59412f81410d16 0x70c35349ef82c6))))) (q (q (q (q (w 0x1fec3a98767041a 0x1dfc527847a8d4f 0x26f40b2877913de 0x21724dec7fb0b66) (w 0x1f7c41388650752 0x13f242ec2f1080e 0x1dfc0e2825f0d16 0x12c4322877310ba)) (q (w 0x26f43fd85b30112 0x27bc56286008d17 0x27be3fd85b3158e 0x1dcc0a089b713c9) (w 0x1fec2d9808910ba 0x27bc3bf8415137a 0x1802345c7790d16 0x12bc0b28ac513ae))) (q (q (w 0xb4345485d8b66 0x7cc5d3468b90ba 0x83453e826710bb 0x16cc3a989750c02) (w 0x832133c7fb137a 0x1d9c133801b1552 0x99e34587fb0b66 0x29f2345c02d0fc1)) (q (w 0x1a9c4de87fb10ba 0x824133816304d2 0x2052133c6a70b66 0x2cbc02645b38206) (w 0x1a9e1ef86b8809b 0x1fee35c81030e79 0x2176398821f0e3d 0x25d63a181030d7d)))) (q (q (q (w 0x26de06a828f167d 0x23e24dec0cd0e59 0x28ec32849ef835a 0x14361c0850c9477) (w 0x193413c80b10a92 0x9cc2b44a7d8af6 0x2ad607d809304b6 0x235c3dc80c916e9)) (q (w 0x15442bc81ab156a 0x86c0d5c29d005a 0x172c15582ad04ea 0x2ad614e802d0af6) (w 0x155c3bf80290f05 0x23447740298ab2 0x28960848a24958f 0x2e2412c4af1049))) (q (q (w 0x38c53d4b2f872e 0x1bae375882c81c7 0x2b52416cb170139 0x2b7c30582df0622) (w 0x283a188c1b7038a 0x101c4344a0f895e 0x70c06c8aa890d3 0x70e25887ee81b3)) (q (w 0x81c3f7c82b1551 0x25e62a9897894f7 0x81c0db882b000d 0x44436c40d981b2) (w 0x201a103c8d5129e 0x99c38146d985e2 0x253e37d87408e07 0x26e219ac3350679))))))))) (q (q (q (q (q (q (q (q (w 0x8142d0433d8952 0x29ec0b188391056 0x6dc48942058aa6 0x5941054205840a) (w 0x12a60dd88a48417 0x146c11f89b51701 0x2245c4820e8b43 0x244e57f8b2c9073)) (q (w 0x14ea4dac8370fb1 0xaf24dcc2410786 0x12f256ac11b032e 0x14ea17cc2f905fa) (w 0x3040754adf90da 0x8dc5ab82b881d7 0x20e641c88d6965b 0xc4611f83111209))) (q (q (w 0x83409f88491559 0x8fc4158ac914f6 0x241653d82109093 0x2ab600f801d1115) (w 0x26d43fbcaa70fed 0x26d60f581c51122 0x4a409682cf1131 0x1ac242889896eb)) (q (w 0x1372242c00b158a 0x26d60e2820f136a 0x2144322843b0e95 0x142428213136a) (w 0x21a43a0443b838a 0x1216016873d0e76 0x1f623a5c9050419 0x1fdc3ec4869884a)))) (q (q (q (w 0x241652f86708fef 0xb20cfc2e3033d 0x12b44f542d985b2 0x1f5617087d493d7) (w 0x1efa44dc2391135 0x183c01647bf8ab6 0x28060888a008c1f 0x170a562c42117f1)) (q (w 0x155c30f45c387be 0x1bae53b86ea8c3f 0x21aa463c0f1118d 0x2bfc36a40f181e2) (w 0x21ae16e88ba8dab 0x1f92182cb8d0609 0x4842d347e58aae 0x22ee2ac8bd88b4f))) (q (q (w 0x2382262c4c5098d 0x2bfc43744c7858e 0x186e2ab861a90df 0x2c42470caff1405) (w 0x155c1144a038aba 0xa7401682aa8453 0x183e3078a4e9623 0x21aa5c0c55d179d)) (q (w 0x2bfc15942e585ca 0x55e2ab81568567 0x2d1a058c55b0161 0x146c114455b8ab2) (w 0x21ae08587d88453 0x15424c4c27f1311 0x464331866508fa 0x1a0a23ec11b0226))))) (q (q (q (q (w 0x11f408d85578aae 0x2d1e11b8a9488fb 0x2f3e23e8565149d 0x83c04486f7082d) (w 0x8dc36b82b903ca 0x11f45e78183133e 0x2e0211bc47d0aca 0x1a5c3af84178766)) (q (w 0x2d1c2b28ba70282 0x62c4ea8215047a 0x154c0cb8ad51102 0x11f411b8bcf0306) (w 0x29cc0064183805e 0x18ac35f400d94e2 0x3211bc36b018a 0x16840c1400d8aa6))) (q (q (w 0x2cb40f98744847b 0x159632887dd08fb 0x1592158c5590561 0x8fc06e82b11476) (w 0x156435d42b18306 0xac6158823d0dae 0x194411f847d0479 0xa0441c447d8306)) (q (w 0x44c11f86650186 0xac423e80ff0236 0x11f408d866f0306 0x11f60a0802e8563) (w 0x60c11f82b10e96 0x16c4147823c8acb 0x212418845a18306 0xac62b282b10306)))) (q (q (q (w 0x194415e8b330479 0xc461588183047e 0x1fba2b2ca7f0561 0x44c14c8183047e) (w 0xc442b285b103ca 0x10ec26b46518306 0x14f41fc8ad30532 0x44c15889710bca)) (q (w 0x6c2b285b10622 0x8fc328820f041a 0x18340b742998306 0x624289882d0016) (w 0x168411e84ab03e6 0xc44158829909c2 0x83400d85650b62 0x60c11f8651041e))) (q (q (w 0x8f625280a08307 0x2a9211fc7d90671 0x3ca14cc0ff01da 0xae06d80d70056) (w 0x1cc206bc29701d9 0x271206dc68f045e 0xac14c42b18aa6 0x314354431181fe)) (q (w 0x138607b8a2e87f3 0x1c7a29ec1d30369 0x1edc3c685770f1e 0x168642e87088acb) (w 0x1c6439f821f0f01 0xe3e1c785188b63 0x269a2f2c21f0f7d 0x2102240cb4d0902)))))) (q (q (q (q (q (w 0xa1c355460d8aa6 0xac076465184f2 0x1b5e08684028057 0x1bde2438869091d) (w 0x104c27581a50fd5 0x2dfa3a2c4db080a 0x1d7e11c889b0f6a 0xba3f7c0970e29)) (q (w 0x14444df482d895e 0x2126223891c9083 0xe8c1d082f10fdd 0x4ae43d812a90bb) (w 0x1534459817b0ad1 0x21a615582a902aa 0x247612c81730b4d 0x25c65a4835f040d))) (q (q (w 0x178a4d3c4ff1175 0x90458b45e3835a 0xc6420284109477 0x1f4c3cf834f085a) (w 0x2c7e58f802e95a7 0x1cf438b884f0ef9 0x1cec3ca8742909f 0x271a3cac02d0e7e)) (q (w 0x154c4ea49c78926 0x31406686aa965b 0x2b16562876a9667 0x40c13b8b270555) (w 0x2c9e2a885790ba2 0x20625a3c2151071 0x2d8a408c02d1022 0x40c39a48198206)))) (q (q (q (w 0xd845774b4d8d62 0x235c04b866c96ff 0x2fb6204885e97b3 0x24125fcc4490cf5) (w 0x25f25fdcaa516fe 0x30063c68bff831e 0x27a2556caad05e9 0x2422601c2eb0c6e)) (q (w 0x52435c87170206 0x1edc45e857710aa 0x1de43e087728293 0x238c2e684e88f83) (w 0x60c3564c0586d6 0x301e111822f0d52 0x2c9a604c2410971 0x154c35f87310186))) (q (q (w 0x2c9e0c18743005a 0x30c59388cf0e39 0x1c1e38386bf0e62 0x5d402981d712ad) (w 0x38406f82a90556 0x1a12029c58b0ba2 0xbec2ec4175980e 0x162e26d86f083af)) (q (w 0x267c378c2451415 0x25022abc6d30aae 0x46433180c5113a 0x155e0c1866d0aae) (w 0x1f6c0178b8b0cfd 0x170c14080c702b6 0x155e1ef85570cde 0xb41ef80c71541))))) (q (q (q (q (w 0x54421745578aae 0x156454f415182b2 0x19fc332866f0cda 0x1cac2038728885f) (w 0x170e50487168ab3 0x2762369c4ad13cd 0xa3c5cf47db8472 0x251e1478946913b)) (q (w 0x29241518bf91405 0x18a431f864d0a56 0x1a0c5be857b0b96 0x255e33b86730cce) (w 0x198c33a86791345 0x255a4f3c671020a 0x19d446a83d705ee 0x19fc016802f0cf2))) (q (q (w 0x255e338890513ce 0x2e02504c4ab14f1 0xe1405c4a0b845e 0x29e6523869a870b) (w 0x107c20c8aa30ed1 0x2a865b28682953f 0x1dd43c1851f0ef5 0x2a8e08286a08a3f)) (q (w 0x2c9e4de8a470d39 0x1e3a5b2c8ed0745 0x29823c4c7bf0f12 0xe2c1c24a61800a) (w 0xe2e0c78acc870b 0x2c94037806b1369 0x352566c1c51132 0x1fe453580d103de)))) (q (q (q (w 0x1ce23fcc00b038a 0x40c3014b8b97d2 0xd0c46046038d9e 0x2b821a1c4011676) (w 0x2ec24d0c5491342 0x27ac21f86b9080a 0x149c55e84470d6e 0x26ea21fc7df0f26)) (q (w 0x14740bf85d90bea 0x13e41b289c1075e 0x10fc27f850b0a12 0x1e4c36d8201026e) (w 0x15443ef85d10b72 0x1a8c35986ad005a 0x1eac0d280970d5e 0x22f42ba868b0c3a))) (q (q (w 0x10fe01685510b72 0x103c48186250291 0x209c21f86b70d76 0xb40fb8097043e) (w 0x2e8a0a4c405053a 0x52435480190472 0x1220a4c5530cb2 0x28644ba81490686)) (q (w 0xea41dd83c31262 0x2e2c3588023000a 0x40c07f8aa514be 0x3dc1e94149853a) (w 0xbc44168ad28687 0x1ae445586b70892 0x22f44028343063a 0xa7401689750d16))))))) (q (q (q (q (q (q (w 0x1ae21a1c6bb07ae 0x14d4455844711fe 0xe4c1c3834310f2 0x23d42008a0706a2) (w 0x2e2c35880ff1676 0x2fac35d8a5f154a 0x50c5404343853a 0x1e6c1be85468a3b)) (q (w 0xa9c49f85d90a12 0x114c2bd864d0b96 0x14262bd8629097e 0x151e10a825f16c5) (w 0xf1a312c65110fd 0xf1e113822d0a46 0x1aa24ddc09b14c1 0x9fc35681830432))) (q (q (w 0x1a8c35986ab0ca2 0x229c0ea85028433 0x15742938abd08aa 0xa3213fc49b0a02) (w 0xf1c0ed821904a6 0x176425a85c704fe 0x193431a849b0932 0x1f7c56e81570c52)) (q (w 0x1abc35186b30af6 0x86628088bb0aba 0x1824204836910bd 0x76c24d88a70ae2) (w 0x1a8c3598add02ae 0x140445d855d0d5e 0x1574294852502b2 0x15743d185010f4a)))) (q (q (q (w 0x46415a41db8d7e 0x8540c7829f0d5a 0xbfc34285270986 0x9c42ae83b508a6) (w 0x9fc1d5821884ff 0x15ec56e86290c7e 0x1afc280855d03b6 0x86608b866483b7)) (q (w 0xf6413fc3dd0bb1 0x1b7c2298455127e 0x1abc35186b30a8a 0xbac4928620851b) (w 0x28418c82dd0d4a 0xdac42f8405090e 0x164c25986b50aa6 0xad635f855d0f6e))) (q (q (w 0x149411383d9114d 0xad41fe83a9113e 0x2c742a486b90922 0xf5c35786a3051a) (w 0x15742bd864d0c7e 0x1afc28081db0432 0x196c178898a8433 0xdac37d83a710be)) (q (w 0x1aa404b83dd08f6 0x1acc10c86ad0306 0x23b40ed85010d5e 0x76e35f855d0f6e) (w 0x5d434283b3113d 0x1eaa0bac6bf03b6 0x2a9c19e41db843e 0x155c33242199556))))) (q (q (q (q (w 0x181c2828bec851b 0xad618e856d0fea 0x2c9219ec4b11735 0x251c20943b58376) (w 0x277c0cc8a8f138a 0x1b821e3c165095e 0x121e09081251532 0x2752281ca9d0575)) (q (w 0x18ec53e45299102 0x21642fa84df0aaf 0x2154249827d08ee 0x2c742a8857915ee) (w 0x17d42ab455d84f2 0x17ec07a81fe8aaf 0x174410b81a70f7e 0x15c613c85510b72))) (q (q (w 0x157426f8639097d 0x15d413e847710b2 0x15442bc8af710aa 0xcac13c8b1d0702) (w 0x173a13ec4930162 0x86c195827d0602 0x15d42d6862f097e 0xe042a885d115ee)) (q (w 0x124c0588279163a 0x1f5c239834e84fb 0x13ac02d856c8603 0x1bb42ec82fd0602) (w 0x18cc3db876d0eb2 0xe042598a4f0fc2 0x124c0588279163a 0x101c22c405b8e62)))) (q (q (q (w 0x12ec02d82d3131a 0x17d40588af710aa 0x12cc52784930aae 0x1bb40c8812f0e62) (w 0x23fa02dc76d0326 0x215c02d82d397a6 0x15742fa8557035a 0x1db43ac86ed04fa)) (q (w 0x12cc52785510af2 0x2c413c8b1d0702 0x15c4398877d0926 0x16e39884b3149e) (w 0x1a02180c1110d01 0xcae3ab876b12e2 0x28ba22ccbff0c5d 0x181c25a885307b2))) (q (q (w 0x1d5437482f10816 0x22dc35244738ed2 0x11641a9835508e6 0xc7443e8bb102b6) (w 0x124c3b487550dd2 0x22f442a87b70b26 0x20ba239c77f0052 0x2d1225ac3d906ce)) (q (w 0x23c41344bb91d2 0x15761808ab289bf 0xffa2b8c27111e5 0x15c1ea45c792ba) (w 0x1edc2c980cb11ae 0xc0c291845a80af 0x2934382445b82b2 0x77c12a81b48a47)))))) (q (q (q (q (q (w 0x16e446780af03fe 0x194c3aa87b10b0e 0x77e1d9871b012e 0x1d022c3c4ab1279) (w 0xa446b42ab8556 0x173e04486530182 0xb43a089930f19 0x9b40c1820904e2)) (q (w 0x1c140b189a504de 0x1a7a2e7c6530b9e 0xa4c4e646219562 0x15dc07e80c50d7a) (w 0x295404486530f6e 0x17fc03380290e0a 0x11a07ec7570b9e 0x1a044e5811b11fa))) (q (q (w 0xc00b829d0e0a 0x43452c404781fa 0x1c6c10e869f0786 0x1a7a2e7c2150e96) (w 0x87c117871b0136 0x1e0c2e789cc8bff 0x254414386bd0bfe 0x1c1450d818f0f1a)) (q (w 0x3f400b801b0ca6 0x5e0238741005a 0x173e3bd849310f9 0x56c4cd80d904dd) (w 0x30400280030b9e 0x224023802d11ae 0x1dfc329852301fa 0x36638280170956)))) (q (q (q (w 0x1b7c2fa837f17a5 0x22bc2ff822911fe 0x3643c1851f1516 0x12ac258877f0926) (w 0x15ec2e58629002e 0x3f4023802d0e82 0x1d5437485230ef6 0x5e32987050ed2)) (q (w 0x12c4023cae50311 0x36606182810e0a 0x30c14080470e09 0x11e39780290d7a) (w 0x2ef42b7844d05a5 0x2c7443081d907c2 0x1dec3bf864d00aa 0x12ac2bd85fb11ae))) (q (q (w 0x3643ba8047095e 0x1c143b487550dd2 0x30c140802901fe 0x272a023c72f0d7a) (w 0x3fc0c7870512a6 0xaaa023c72f008e 0x232206cc18f0332 0x36438240fd82ca)) (q (w 0x12440cd8b1a81b3 0x27243bd887d08e6 0x21a413882851252 0x1af42b188fd0e82) (w 0x314065872f0d02 0x1ba446b88ef0182 0x154c38287690eaa 0xa42bd864d0b96))))) (q (q (q (q (w 0x2dec28a83988503 0xd8450c883100fe 0xebc46a87830806 0x203423f82f70752) (w 0xd9418d834d0ef6 0x3dc1e883d3145e 0x40c34f86bd0d02 0x1dac3b486e9020a)) (q (w 0xa43f088050eae 0x93a140c28101fe 0x2b54440808b0b6a 0x1dac3a089cb0306) (w 0xd3a045c5530e0a 0x11fc1d382ff0792 0xf641ee85d905da 0x3e42b7808b0502))) (q (q (w 0x1b6c3b487550dd2 0xa445e87d30fbe 0x9e45c4408b81fe 0x2e144e6872f114a) (w 0x60c3a080290ed6 0xdb404a8b708503 0x1b6c340808b0557 0xa43f088050fbe)) (q (w 0x27ec26a408b81ee 0x11cc43e849113e6 0x1c140ad81650ef6 0x33439780290aa6) (w 0x1d041388c0085a7 0x1cbc1698a8904da 0x30406280cd0d7a 0x1c6a169c08b0052)))) (q (q (q (w 0x233c044869f0502 0x22c16988d70662 0x22e01487b70aee 0x15ba140c1e30fd5) (w 0x27e40eb831d00ae 0x148a0ebc8bd0fa6 0x77443f42d38116 0xdb62fa893f163a)) (q (w 0x12ac1bfc08b0aa9 0x292438243e18e0a 0x2dbc218444d8116 0x11e18080468863) (w 0x1d5c3b588d51409 0xff40868a0488e7 0x87434f83c308e6 0xb43c1878d12a2))) (q (q (w 0x22c329829d1606 0x664317877e8a47 0x1c140c785230e82 0x2732291c3510ef6) (w 0x239434f45cf9102 0x148c4f685ce8bff 0x87c10d83da8a47 0x153443f8377092e)) (q (w 0x11cc17488b30a96 0x1ba41fe888d07ae 0x194c3ab876b0ed2 0x172c3a0877b0116) (w 0xf6e016857b0c9a 0x271c5458b5b0d01 0xd4422687570ed6 0x1a7c04888828b9f)))))))) (q (q (q (q (q (q (q (w 0x173c3bf88870776 0x1d5c3b583db0752 0x15ec314877b089a 0x148c01687b711da) (w 0x1cbc13885cc87b7 0x87457d8afd0f72 0x1af434f808d03f6 0x15ec2e58111022e)) (q (w 0xf6c34085510f62 0x7ee291802d0e82 0x11cc2a680d912c9 0x12ac045865307ae) (w 0x36614e802d0e0a 0x1d5c3b58b3b0d01 0x15ec2e5864d01b2 0x7ec045829d005a))) (q (q (w 0x3641fd83a90bfe 0xb42bd85cb0c9a 0x11343ba808b053a 0x27b41ff40d983f6) (w 0x22c3ab86eb07b7 0x3643a081990956 0xfea291c1fb0e0a 0x66426a85230946)) (q (w 0x1c1425580d90e82 0x188206cc1fb0116 0x193450a87410232 0xa432f857b0aee) (w 0xfec47383d70d7a 0x22c3ab876b0802 0x3643bf81fb0ef6 0x1d0458286808947)))) (q (q (q (w 0x19344308a1504e2 0x235401486bd0af6 0x1d5c3b583d707ee 0x3643bf877b0e0a) (w 0x7ec1ed80d98946 0x87402843db8116 0x1a0408b869f011a 0x15442e585830f62)) (q (w 0xf6c01687410af6 0x128c1d480d907fe 0x194c3b487550dd2 0x1e0a06cc1fb0116) (w 0x1af4088832b03be 0x1a7c10e887f115a 0x7dc045865311ea 0x15ec2e5855101b2))) (q (q (w 0x1f540d041178d02 0x1a020d0c4ab0332 0x2e041d481df966a 0x11343ba808b0446) (w 0x7ee08b874101b2 0x1d02195c11917e5 0x22c06c811703be 0x1dfc0fd878283bf)) (q (w 0x1a7c382844d0342 0xb7408b87410656 0x1dac3ab808b01b2 0x7ec43681de83f7) (w 0x1dac3ab80d905ba 0x23fc1858a8a83bf 0x6843bf81df06a2 0x3643bd844d0e0a))))) (q (q (q (q (w 0xa601481170e82 0x104c382866b008d 0xb4c0144047889a 0x2304461869e8053) (w 0x194c3ab876b0752 0x1c6c0c187410116 0x282c34f40d98052 0x1dac43688c10f06)) (q (w 0x1d0422687750eae 0xea4014871b0306 0x2f5c029825a822f 0x1da43978817018e) (w 0x15e43a0808b0ca6 0x1c6c0c1802d0aa2 0x1a7a029c6bd0052 0x2cec34f40c789be))) (q (q (w 0x1e0c114822f0d02 0x1d0404587570ed6 0x1c6c0c1844d0752 0x143458e41a18052) (w 0xdb414f863b10c2 0x22c32987690dd2 0xb42bd864d0e82 0x77e014871b0306)) (q (w 0x1cbc22380171765 0x8ac0ef8953097e 0x22c3298215044a 0xb42bd86290e82) (w 0x124c014871b0306 0xc0435e41df8a36 0xf0c34f81df115a 0x11c2e5877b0342)))) (q (q (q (w 0x22c329877f0af6 0x1c6c0c18741005a 0x14cc56440478052 0x63c39784d7002e) (w 0x1dac43f895104f2 0x1d04016808b0ca6 0xa438d84ab0306 0x15742a641a18e0a)) (q (w 0x63c14f84d50922 0x15ec32681a10e82 0x1c142558183005a 0xffc02380290e36) (w 0x6dc04241df8116 0x83c00580d3007a 0xa1c00b8b770d7a 0x254c3c6872f04e2))) (q (q (w 0xf0c0d0821503be 0x1d5c3b5886d0772 0x1d0401686530e0a 0x11c014871b0306) (w 0x186a00bc08b07fe 0x43424886bd050e 0x230c16e869f01e2 0x1134329864d01b2)) (q (w 0xa438d81830e82 0xffc02384ab0752 0x5c3c187050116 0x1c6c0c1802d0af6) (w 0xb7423940178052 0x1e0c2bd878d01b2 0x1d04016808b0ca6 0x63c014871b0306)))))) (q (q (q (q (q (w 0x5c38284ab0dd6 0x11cc3c6403d8eae 0x1bac0c7803d077e 0x194c38287570956) (w 0x60c3a0802d0116 0xf600b80290e36 0x2184029820b0ef5 0xf9c1a0864d08e6)) (q (w 0x1dfc08b857b05ba 0x1c1400b83d7007a 0x1d04016844d0826 0x5e014871b0306) (w 0x1dfc08b83590d01 0x2304063403d802e 0xea400b803d06ae 0x11343ba87570ed6))) (q (q (w 0xa438d8183005a 0x147c2498874802f 0x1cbc10a866b0ef6 0x194c382895312a2) (w 0x5c3a084130116 0xf843bf857b0c52 0x1c6c0c1802d089a 0x285435e403d8052)) (q (w 0xfec20083d70222 0x15ec32680170116 0xf843bf8681005a 0xa438d81830e82) (w 0x1c141bf84af0ef6 0x17641f18a14808f 0xddc3e5844b0d7a 0x11c1a88a1911fe)))) (q (q (q (w 0x12bc340877b06da 0x193401e837f0326 0x5c1f0877f0af6 0x1c6c0c1802d0e82) (w 0x194c22687750052 0x1dac3ab87050116 0x5e37487550ed2 0x1ec41eb82990f1d)) (q (w 0x253c06685ef0c46 0x22ac00b86910766 0x8ec0f78b570e86 0x19c04c805f0fb2) (w 0x204c0b386cf00d6 0x2c4c38f81410e72 0x27843f580890306 0x2b9c52187428053))) (q (q (w 0x27fc2228691088e 0xa400e809b0da6 0xb43f589e1042a 0xa625881410306) (w 0x2a5a01ec02d1205 0x5f42b440478306 0x15e406484bf04b2 0x15ec2a888f90c52)) (q (w 0xf411880470e7e 0x63c4ff815b088e 0x74450d801d13ae 0xb40e785d70d9e) (w 0x50439b87330d9a 0xa40d2871f0962 0x1a201ec1831626 0x5040c181b904a2))))) (q (q (q (q (w 0x11e05280291626 0x11c2eb8a670079 0x146c0528b130282 0xa40dc89d8807b) (w 0x139a029c183008f 0x18cc25f82590a86 0x15443f086290af2 0x56c22384050af6)) (q (w 0x744eb89ff088a 0x1cfc43d818f0d9e 0x73c2eb861917be 0xb401e874300a6) (w 0x69438f84b10282 0x60c58980170052 0x1d0c4a189d8807b 0x50401e83a90766))) (q (q (w 0x11c37a403d8306 0x50439a812b0306 0x1a444dd80290962 0x60c37a8b13007a) (w 0x60c0dd89d8807b 0x60c37a803d0052 0x50409d89428053 0x1bd40148415067a)) (q (w 0x2a5c540403d8306 0x1f6400585d7007a 0x50439c818b1272 0x1bd401484150962) (w 0x60c39c8aa90306 0x2a0454b818a807b 0x50401484150962 0x1f62014c1830dea)))) (q (q (q (w 0xf44f087390476 0x204c01481830dea 0xe92014c1830dea 0x60c3ed403d9506) (w 0x240c476803c808f 0x1a443a183b30f6e 0x22410a80470476 0x27640dd87eb13c2)) (q (w 0xa40c186f5005a 0x11e2568b52807b 0x2782029c5011639 0x17844fc405f834a) (w 0x9e42ee87be80d3 0x22e412802e810b 0x5a063c4071761 0xb3450740c98da6))) (q (q (w 0x109c57a40d985a2 0x4ae4ee8016822f 0x138c09dc4fd002d 0x1d320bec365080a) (w 0x6a412d41a1971a 0xd945b241b984f6 0x6741b085c6839f 0x7ee5798ae283bf)) (q (w 0x5a114cbcf0059 0x2b5449a42318a5a 0x946016802f0c1e 0x29dc11485b50579) (w 0xbc255802d0332 0xb6114825105b2 0x1542114c8cf0f76 0x9662dc8251805a))))))) (q (q (q (q (q (w 0x9ee32c88f10f95 0x1e3214fc6f3002d 0x1cb439f87bd17de 0x24ec35642d3805a) (w 0x201406742d9805a 0x15ec3f0864d0b82 0xb6401686ad002e 0x86656d821885b3)) (q (w 0x22841b2854113b1 0xb6438f80c507be 0x16f2180c02d0d5a 0xd4420183d7134e) (w 0x21f4202815b08b2 0x22f442a84931762 0x259c35b432b805a 0x14d4202840f088e))) (q (q (w 0xba1bfc3c3137e 0xd0419b86510ffa 0x100c1eb83e90a96 0xdfc27f850f1432) (w 0x2194326832b0d72 0x1ac41a187df0af6 0x2e2c180810317de 0x3fc4828aa50786)) (q (w 0x40c1a14301805a 0x9340f187c6866f 0xe541c680bf0136 0x2d341808b3b140e) (w 0x24140118b8b01fe 0xb8c021424d954a 0x263c1f440438046 0x10e01183ed0086)))) (q (q (q (w 0x2fbc40c843f0d51 0x154c18089750206 0xd3c1d789008687 0x1c2c4f4897b11a6) (w 0xd0c35686cd0e6e 0x22f43e9830112ea 0xdfe01687e1100a 0xe1427c89e30041)) (q (w 0xbcc1bf809b0032 0x2414011830101fe 0xcac35c4019954a 0xbce07f810317de) (w 0xbcc35689410e79 0xbce01687e1100a 0xdfc00c809b165d 0xd6453682f301de))) (q (q (w 0x100c1a88a1906be 0x180c011824d0086 0x3fc5528905169a 0x2dbc26140199716) (w 0x112440f83d30692 0x1cec4f480c507be 0x25d41a186ad0e7e 0x1f7c43285530602)) (q (w 0x1f84402857b0c52 0x59c0174043805a 0x20c41a08402849b 0x154c126848b094a) (w 0x23da126c0ff05e6 0xf7c20186b706a2 0x236c59983d307ae 0x10c12683190066))))) (q (q (q (w 0x22f43f087d3100a 0xce01682f301fe 0x8f416e82f50c6d 0x154c1798033081e) (w 0xce0018b8b0602 0x1f8440284e10ff5 0x22c38f424d805a 0x18a419b82d90f2a)) (q (w 0x11ac12686430af6 0x10041eb82f506a2 0xc0198b3b11ea 0x2e2c5528b4d0602) (w 0xce01680ff120a 0xe4c39d890f09f5 0x22345038c0301de 0x22e39f8b3b11ea))) (q (q (w 0x103c13587f90085 0x13e44ac84fd04e2 0xf4c39e83190116 0xd9443288051282) (w 0x22843e287df0fc2 0xb6406283df0e3e 0x2d3418089750d5a 0x3fc4828b8b154a)) (w 0xb40198019000a 0x87 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,19949416089176902293798930),(3,15302295687),(6,15772410036),(8,15302295699),(10,13087408262),(11,1982578),(12,601711402611729908094144167969),(20,133056410607680),(21,66497856892333821558685842),(22,129),(23,174),(24,73449401725068868234485894),(25,73451098951627186046591009),(30,15503646784),(32,66498447197151379519078544),(33,73451098951627186045976609),(35,1094503917570801798),(38,4624936622001245744124300981641361),(40,29233222134318968871025431756740292259702865338390),(41,544998784414605372),(43,70373710495763),(45,74962034730069013874352183),(47,1040432681274695731),(48,8117414157133615882380),(52,70375925481542),(56,116010826260627),(57,70376529690716),(61,8117409665079062012051),(64,70376462540888),(66,7708108006276379245437733780807712),(67,12483518599),(73,1751936542622105623),(79,12215058583),(80,1071986469458690252),(88,59379802447931),(91,55616491349509745386061958),(99,1630366294610894951),(100,1058472919313989746),(103,114860719424489438063321117),(106,125356876398748),(107,544751652587908354480348020884),(108,129205704024239),(109,9150422813657874776121),(113,8154397715624180719752),(114,37887217101444921128443229766203613319),(117,8117288054694178029595),(119,8966198612941531087050),(120,74962293218737005958660296),(126,1103511113872875695),(131,8855509141299683492042),(133,106115020071065),(135,869298093920854161),(139,2007219),(142,80273610948643),(147,873790146729820294),(148,873792345753075846),(149,1117016964818419826),(150,124804368777350),(151,14905419600110310195234),(152,873797843311214726),(154,1597620),(156,11437526317883373985814),(157,124258908258418),(158,161635054714919),(163,100067236438150),(164,8966094986712948678689),(165,1974511),(166,126456052375686),(167,1121529912375042229),(168,1612345298024603689),(171,66528171884636),(175,163831125213227),(176,163834346438699),(181,102266259726474),(182,128654538793098),(183,128655344099466),(184,1053944579064422538),(186,1116978477213294620),(190,97863179329587),(191,202317723664461),(193,1581239),(195,1071952929722081323),(202,33853612532238480413360162),(207,132506923630797),(208,130857454559334),(213,2028404388097574244851605074886688),(216,11289668611578937106450),(217,282280554095039643588122443794),(218,4206154918270511505435),(220,11585073224685896048666),(222,846779546430816403),(225,1076487314333581446),(229,837769598330101906),(230,1089971177462849682),(231,235859404849174),(235,21269818398001154251172089938600804384),(237,1396182409300860978),(239,72846562281866276380082321),(248,1117025214444388545),(253,93698466319586960555311159),(258,9187482954240879911051),(259,75264044986217359140429969),(261,1062978719843836079),(268,9187573055923462897880),(276,3691249690),(280,1121521666709160050),(282,614054529363309102598229131288),(283,13651707593022280974363),(286,1080994768225059020),(287,8781708650357672485044),(293,9187523502581048852632),(294,1053947876390699041),(296,432),(299,1085496168560591049),(300,311),(303,1094477526137757862),(307,1080966727188471920),(317,74962367014715001956614301),(318,1427411047019597837418233354204868028995600418),(319,15052993575242659594306),(320,8523229028602338467990),(326,85771571519547),(332,66498004475290311619412001),(333,7084391996402779259034),(335,842266599142613106),(341,190238463049747),(343,1414224295265525786),(344,1080993118353612970),(345,1121530462130905259),(346,21269980662233068093871446354439716882),(351,869295894964731965),(352,8633733827916962201715),(361,8855301948774091194416),(362,8892389112049741201553),(364,105563585773627),(370,9150670557278187004109),(375,1597584),(377,601711403275952339324572500001),(378,13423403142),(380,13577380161132188737607),(384,9187573055371089248289),(386,1071984270166999249),(389,136905439715529),(392,544751652661722347974299893793),(393,203417369329699),(394,8597119597583875178641),(399,8855274888140710928435),(400,13691871370),(401,15705137290),(405,8966122041297739849835),(408,157232310468633),(409,129661279064764051601571852),(410,1090000316467355818),(411,8966117537697843650593),(412,1071985919098724522),(414,1040455772025577647),(417,601711402869984339420399542305),(418,15772115115),(419,235852425560090),(421,544755278406032920444407013520),(429,1121530461929537689),(438,67959377712739882749833610321031610400),(441,14228807826),(442,16242073746),(452,133605831123122),(453,1071957328373276721),(455,136355885293748),(456,73450914385105060206190726),(462,1080949682677350433),(474,1094498966547374226),(478,14832722058),(482,1121523314298642585),(483,8671005667915063582895),(508,100066027552795),(516,194620672491619),(517,194621209362531),(518,194621209395299),(520,8855509141299683631306),(521,16242229475),(522,16242262243),(523,544997684231471129),(535,72542412185414074188587068),(536,13208940670668870565937),(537,196819494387750),(540,128106460790951),(541,1094506113641406611),(552,2454431560583041301546289728946210),(555,7627077366491404415415201427030088),(557,277330306792439746886575341625),(561,136905506881716),(562,136355549880550),(563,9187568551774012244147),(564,136355080093896),(565,136355549880520),(568,940939006663134092958282113050),(573,8590876779),(574,15503646887),(575,70374650331158),(576,8892389114248965783727),(578,73148646198845036336513074),(579,24295325731),(580,132504104591520),(591,277331515939561726010775109666),(596,1094475326912929942),(602,8590811221),(604,1040432681274515591),(605,3568293472953451970434335979400704360964120601),(610,1085496718450770129),(611,4243201542550767337506),(622,1094478076094898330),(624,190222693007393),(628,576524531696025650),(630,134156727894228),(633,136905506840755),(641,71939498851665591682850976),(644,1427412408149085803584713210843268570927136802),(649,1121530462600626337),(651,134706416484532),(652,136355885252788),(654,74962256325246109491781767),(660,8781677105915471716512),(661,517282369294109227816516188389196844990498),(662,1121529913180700884),(664,4722911482201734832153),(667,134702456807590),(670,4206154918270847049755),(671,1116998272919207993),(672,1121529911972421813),(675,614091708628920171944114331676),(679,851283146125320246),(680,3539072),(683,174244512595931768941197051559227867668514),(684,8634112156672665083962),(685,522479686363349018),(687,7627097171416228316220263823319101),(688,1085489569477165209),(689,213859441066002),(690,58035302106791361212842006),(691,218257487577106),(692,14315123789751604543522),(693,2312442301262406305528384630046738),(694,222655534088210),(695,224854557343762),(696,106113609998393),(697,3449143),(698,3481969),(699,3514655),(700,3547451),(701,3383424),(703,2269453),(704,152294843170834),(706,3514649),(707,132502896558225),(709,1121528812863561843),(710,3383583),(712,188023401283666),(713,3514715),(714,576493741612023834),(715,2028399433919380983149711151349784),(716,4888650044971741538728028323463344),(717,14794739135668052885538),(718,3187043),(719,3689610052110553276456),(720,9150449853955188408377),(722,3285347),(723,3911160132179417456680),(725,134702725243034),(726,1441187618846343216),(728,9150666030035837517881),(729,4362469405),(730,75264413948116582201163951),(731,869297544769020057),(732,3547447),(734,134156727894237),(735,455617247535926560282353467424),(736,3416379),(737,8634112154473641828406),(738,8781695141208057626798),(739,72846562281873973028716704),(740,80273610948709),(744,3547457),(745,3285353),(746,30226244885683271100547090),(748,15052993570294320398402),(749,1035908187906162790),(751,188024206442515),(753,544998780790300701),(754,11806461178467112640544),(756,70375925669968),(757,12765597309552113967138),(758,101167352135815),(761,136355885252793),(762,123616834470152191827386402),(763,954878032988340288),(764,1103514414085710018),(765,576493741612089370),(766,1071984270166999240),(768,1080944184179867760),(769,7084252366119948566561),(770,1116972981198831736),(773,131957033582792),(774,1004399485672038535),(776,1288131758478589974),(778,1053922586415644778),(779,116008678514822),(782,3416427),(783,544998782333837341),(786,6862891427334929711136),(787,8929296118144344219787),(789,1666398390298755122),(790,9150670558927722954928),(792,616555801939071663091001532552),(793,3416435),(794,3449203),(798,15705358563),(800,1414163272303001629),(801,1094503917638443206),(802,16040878255),(804,136355885326525),(805,132506386596049),(807,108207716328554185647472710),(808,102265050898493),(810,1004422026868785336),(811,157234122645536),(812,1117026313418997970),(813,14942407690241203339330),(814,8966153550553824026798),(815,3506289),(816,1121502421899804825),(820,109962371137673),(836,12080840728),(837,3408064),(850,70374247710790),(851,128653330301021),(864,1117027411990945952),(865,13872496542763753201752),(867,12215287862),(869,837749804301860922),(871,864771402066083904),(873,1094503917571063974),(874,1121529363693281496),(875,990910679237238937),(876,188024206712854),(877,3449175),(879,4464634545524142047297),(881,126455515504777),(883,1026927379749429394),(887,12766200841383090503706),(888,1121502422638174368),(891,1071985919098699956),(892,134706416558269),(893,188024206589974),(894,75264561490556619406639264),(895,190223229878298),(896,1094503917571096746),(897,131953946189936),(899,86447346691911527884062752),(912,38385170492571267276562905856058064922),(930,111834013960417611940257874),(933,1121499123901980838),(943,7158160958848662446218),(962,196819561537571),(963,188024206590022),(964,292766415130460182),(965,176473763954710),(966,576496490458251296),(967,157234122457110),(968,130873119857278282312908825),(969,3449209),(971,604188189163308970826026713234),(972,126456320278555),(973,576527280542253112),(974,594245071879327059109264850984),(975,3481959),(976,4722884455657577693222),(978,544999334170386520),(979,130857723322563),(980,100617260548153),(981,170428060852274),(982,103916332589212),(983,576522881690370096),(984,3547423),(985,129205167055014),(986,828762948495417479),(987,3506304),(988,576491542320398358),(990,8855301932278463569979),(991,1441187618846343200),(992,111834493805477343605424178),(993,8781695141206178521223),(994,8965991420966902775942),(995,133605495578802),(996,74962366776000577105117318),(998,2398342468351354470426),(999,1044962122311065775),(1000,252231819058216986),(1001,3481935),(1003,3514703),(1004,15302295723),(1006,7121280983149728497820),(1007,3440768),(1008,3408000),(1009,3383639),(1010,544998780588728342),(1011,190223230001211),(1012,16175128798),(1013,1040432131183337622),(1014,3416445),(1015,126456051843095),(1016,1121496924475826326),(1017,14315123807345938333762),(1018,3689727158347127603218),(1019,133602743828651),(1021,1053947876390813729),(1022,1062978718233223343),(1023,1085473625686343855),(1024,11806492703664504242205),(1025,8892402627245193420945),(1026,3416411),(1027,188024206442518),(1028,837755301188075542),(1029,1441187618846277664),(1030,450405597570465826),(1031,1044962120432017583),(1032,1089999765569536026),(1033,127005875364010),(1034,35737349390365),(1037,2454451366717270632810497949786146),(1038,130857387450534),(1039,13208413754460270542886),(1040,1071986469458690257),(1041,1080985968104570986),(1043,70375657111574),(1044,1035911485299933273),(1045,16711983288),(1046,1958123),(1048,16108069073),(1049,130853629116465),(1050,12766236898771908083738),(1051,102816753819802),(1052,55617339787097661344317466),(1053,1085498366912733360),(1054,30225580694794831592177682),(1055,9150639008432972570679),(1056,136905506963637),(1057,1116998270905163831),(1058,19193372697),(1059,1711434386572542012),(1060,1612416770911297606),(1061,7181180957),(1062,1071985919098314891),(1063,6490985162157264901185089604812832),(1064,133605830647955),(1065,222655534088219),(1066,3481963),(1069,1085498367650955373),(1070,1540357528612438098),(1071,576524531696156754),(1072,1711429987989159996),(1073,8966144543354501931158),(1074,3449191),(1075,864776894657568827),(1076,64475265903538121929229968093898620960),(1077,1026926829389455513),(1078,1121521666105114818),(1079,75264561576132710451806408),(1080,13872528070710124806169),(1081,8634112159971199967296),(1083,1026923531659845779),(1084,9187577558973267247304),(1086,70375992811562),(1087,576496490458316832),(1088,106115020226720),(1090,73449401725068867697614982),(1091,1085492868750647490),(1092,1121529363693240532),(1093,1094477526070509718),(1094,122060287877280),(1095,1117014767137194136),(1096,1094477526070542490),(1097,122060556279968),(1098,842273747780214938),(1099,133605831188693),(1100,1094498968359362743),(1101,100617461899411),(1102,1094480824873951386),(1103,66528171720760),(1104,70374918864922),(1105,134706416484541),(1107,299615645683329272013247643682),(1108,1071983718934585510),(1109,1099011915513651410),(1111,1441218405574549536),(1112,1630365194696540234),(1113,14020966698481915174944),(1114,1094503917638443208),(1116,1121529911972389045),(1117,63779258589276),(1118,3473536),(1119,74962256253171468594249872),(1120,1026940025743884441),(1122,8597223194669492920498),(1123,8892402628897749573840),(1125,1288061931168702486),(1126,1099011914909311159),(1127,157233854021658),(1128,1396217593001820182),(1129,70374650331191),(1130,1026942224498704541),(1131,70370891874326),(1132,279807395206457740615961870370),(1134,9150679563927685857490),(1135,1630366294208208938),(1136,75264561576132710787383496),(1137,70376462450714),(1140,96718788228419618550841369),(1141,102816485294234),(1142,3514711),(1143,70372703862806),(1144,133605831155925),(1148,576493191252230170),(1149,576527276448301081),(1150,869297544165040273),(1151,62129588469840),(1152,450405597503356962),(1153,576527279736946744),(1154,105563586428961),(1155,7674638256168789745799),(1156,157233854021661),(1157,8781699644807752057007),(1158,13208413754460270772294),(1160,74962366888605413948203191),(1161,75263823598273473931378833),(1162,9150679559526753427591),(1163,8523413698177427456135),(1164,15772475614),(1165,132502896590993),(1166,6368939089060312379133258705018920),(1167,4280153591239116816464),(1168,188024609194009),(1169,14564352151),(1170,614090803816416130059610947782),(1171,172627352576042),(1173,1121530463808970968),(1174,4169414566256264708130),(1175,190221686227003),(1176,14564352146),(1177,66497229585940075653529739),(1179,73450914551760239067619503),(1180,8781704123664878059658),(1181,133599253192733),(1182,1085498363825406097),(1184,23220543517),(1185,1121515066753458342),(1186,30226244885682721344733202),(1187,1094480824873951402),(1188,1058470172212674698),(1189,869297544567718041),(1190,477437642238345234),(1192,576496490189815840),(1193,35738087718944),(1194,12765597309552113762330),(1195,74961592165876818852839457),(1197,12618023354763682529302),(1199,1094478076094660755),(1200,990910679237533849),(1201,9187559539076260044984),(1204,1071982067720773798),(1205,869298644146430006),(1206,14020102020550821240924),(1207,9150666051479267958950),(1208,75264044986214058323845265),(1209,8670834508588026921114),(1210,1116998271174115361),(1211,3689727158347060494354),(1212,1080993118353613009),(1213,23220338717),(1214,14966718634),(1215,122105197422659802929365026),(1216,74962366992199753001500882),(1217,8966135548799832473746),(1218,1094504467595583690),(1219,183624683593798),(1220,14020102020550418194477),(1221,222108463186019),(1222,1630361895557636173),(1224,1071983720075436198),(1226,136355885252797),(1227,8966180598543021744322),(1228,1089975025887764626),(1229,8929066404872709161106),(1230,125359292317871),(1231,1474704),(1232,284384107415871224427976406346571955788056758766174242),(1233,8892357586301855441049),(1234,8929066404873044705419),(1236,1040432681274695830),(1237,8781523973630522900614),(1238,71939609680754869359984774),(1239,71939757254709658328088714),(1240,8781690629910171271334),(1241,1666395641519497271),(1242,1094477526070411414),(1243,1026926830463189145),(1244,136904768413849),(1246,131953878499355),(1247,136905574211810),(1248,188022394601527),(1249,1080966175620202523),(1252,297269464196800530),(1255,12483723322),(1256,819751900950118534),(1257,589318098501967333686550683782),(1258,1071982067720781999),(1260,12886376512),(1261,824256600088977543),(1264,1040432681274720431),(1266,1071983720075149446),(1267,8892330548208933666849),(1268,126456722677824),(1269,1094503917638443174),(1271,4722884429266077171738),(1272,14832787602),(1274,9003105614084372316335),(1275,72846562326920965626806448),(1278,1058470169796796554),(1280,923324245609709713),(1281,931042135182631542382517485616),(1284,74962293209725405503029423),(1286,869297544567799968),(1288,1058448728514551943),(1289,14832705692),(1291,1071983716719779975),(1292,1026937277300359313),(1293,1071953480082710663),(1294,1004399485672153223),(1295,1630365194696343594),(1296,1103488573884522677),(1297,133603750527158),(1298,65289410557456870878118033),(1299,132506856513737),(1300,8966176092743834116266),(1301,9150670557826466250928),(1302,72846193346999097384140994),(1303,190222693007386),(1304,136355549880537),(1305,116562394153159),(1306,112163810771143),(1307,9150679559526484951190),(1308,72846525446946367144100034),(1309,136905573720217),(1310,1116994972370542650),(1311,1116992773347287094),(1312,136355549880529),(1314,131955691233424),(1315,157234525061145),(1316,15503966383),(1317,235850747658262),(1318,15772401839),(1320,1071985915743035531),(1321,136902151209113),(1323,109961297395849),(1324,65288783476248604570755208),(1325,74961998034774437586477204),(1326,129204428857483),(1328,8929061901823173116039),(1329,190221686292539),(1330,16175055023),(1332,196819561537574),(1333,8965959894120512315530),(1335,188021991890966),(1336,129207583015050),(1337,15973834981),(1338,102265387196474),(1340,10552591536044666003482),(1341,1121499123834839191),(1343,16174817457),(1346,8707921672963121168558),(1347,1121523862846480534),(1350,9150639029324163661929),(1351,130857186001071),(1352,15436513382),(1353,16174686353),(1354,16644472952),(1356,199018786078762),(1357,63777177870365),(1358,71939498851666691932684463),(1359,24832262245),(1360,1666468211233546290),(1361,1116976278525190177),(1362,105563586494497),(1363,1859764),(1364,125356876423347),(1365,15302295719),(1366,1094484673970004151),(1367,1090003059340124272),(1370,247607957531442168561255333920),(1371,107215268880409),(1372,1116992770998689846),(1373,133605830910133),(1375,61057653792573687728021558),(1376,1026923531659985050),(1377,1094478076094898346),(1378,1876082),(1379,576493191587692569),(1381,8412557571909225865351),(1382,133605830910135),(1383,1540297600731914262),(1384,136903225057464),(1386,106115221545105),(1387,1121529913448865973),(1388,68916889222287180860489881),(1390,66528171753532),(1391,9187523509178924023992),(1392,62476170260689333168981113226119151650),(1393,11437499272096421175318),(1395,136904432885943),(1396,15704948842),(1397,136355751166132),(1398,8781686107067412504710),(1399,68916889222287180860432529),(1400,102264782405655),(1401,12215058455),(1403,3473521),(1404,170428060852262),(1406,11806492703664571342873),(1407,16711983320),(1408,1035911484024561697),(1409,544971292731113504),(1410,869298093920878737),(1411,106115489980561),(1412,16644989123),(1413,1099011913835569335),(1414,19940793260981850140194676532354359330),(1415,7708226811946639649682388093968432),(1416,1441187618913386528),(1418,1914089222441812010),(1419,136905573728409),(1420,62129588420650),(1421,1085498367919128721),(1422,63779258589244),(1423,96722736381128480890748960),(1424,68916963045286772877795473),(1425,8412715203391997026449),(1426,133605830836370),(1427,10552618576337215291457),(1428,1396207697397170198),(1429,1121529912375124149),(1430,1026943322668007599),(1432,534845714274322056791045767302),(1433,12483526683),(1435,68916889258320375925964945),(1436,75264524628596969726034080),(1437,8412715217688131215505),(1438,4722884429816101527578),(1439,106115490029721),(1440,13872496542763753201720),(1441,1094477526070108243),(1443,55313078884100571448737818),(1444,75264044986221757186965661),(1445,213862125977699),(1446,107215269888033),(1447,136905573802137),(1448,127005875363883),(1450,12766227891567956033595),(1451,103916131229862),(1452,101167352037399),(1454,616566985757466376545426997405),(1455,65288746582760457151651976),(1456,133604757184693),(1457,9150404801458388541468),(1459,8781690634856765448326),(1460,22951780374),(1461,15973351590),(1462,15973351463),(1463,15972311079),(1465,14228807835),(1466,73449143448125039587704966),(1468,23220609053),(1470,1116992772810219577),(1471,72846193337983100559499409),(1472,544997684231733304),(1473,131951865233435),(1474,1026923531659845782),(1475,75264044986221757187235997),(1477,125906967560225),(1479,4722911482202137485337),(1480,102266795638811),(1481,9003105604188365086901),(1482,534850550051387489403224064134),(1483,8966135534505979953305),(1484,1612355194636263522),(1486,1121529912375025817),(1488,1116992775226138681),(1489,12080873500),(1490,126456320024634),(1491,16107602032),(1492,6789122479188201341017),(1493,1121528813870252141),(1494,8486524694388450672815),(1495,614091710584585833374241366214),(1496,199019188805730),(1498,12766687193307663761441),(1499,792356585258758943291015036960),(1500,886434588447054839993682411584),(1501,16309321908),(1502,174242352316368503129464844244816872292370),(1503,7158165463548002771082),(1504,131956831289415),(1505,10552654602935479763064),(1506,1071983720209858740),(1507,190223229730842),(1508,1094500066394595482),(1509,9150666051479267631279),(1510,8781708649256550097035),(1512,1103514962096447634),(1513,15053052125886106181698),(1514,1022419930287661190),(1516,819734305608826906),(1517,534850550051387489403358281862),(1518,130857387720884),(1520,122607359090854),(1521,7158178969948368552070),(1522,8966176092743833829514),(1523,1094496219781619895),(1525,8892330561403005444129),(1527,1080949679992610849),(1528,8855279414832968810608),(1530,85772108693537),(1531,1053925883809448025),(1533,596756015824757559786036494369),(1534,7158178974346951868550),(1537,5030639293108927133475592353669184),(1538,6936818015221639438428),(1540,1121523313090437255)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576200 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10142078b990d6d 0x71c04c8865146e 0xcdc17983430fbe 0x64021810317de) (w 0x2a9418089750066 0xa944814019805a 0x18a422983550986 0x1422019c02d0af6)) (q (w 0x280c3cd84550a86 0x1f7c3c982a30542 0x10e016857b0c52 0x89c11688d9161d) (w 0x1e6a045c02d054e 0x22c15285f50a16 0x10c29583d90bb2 0x172c314864d0066))) (q (q (w 0x1a8c35786b30af6 0xce016810317de 0x2c2c60188d30e15 0x152c43084ff0e7a) (w 0x2032021c02d0e7e 0x2c2c38588d305f2 0x1cdc36684ff0a86 0x1492045c02d06ca)) (q (w 0xa240458073114e 0x1e4c314864d0086 0x1f7c2bd836506ce 0x3141ef871f1142) (w 0x1b3439982d90e7e 0x230419280330d5a 0xea41e08975169a 0xc045528b8b0032)))) (q (q (q (w 0x2e745d14019805a 0x1eac35440338786 0x1f1c5f381a50087 0x153417486510542) (w 0x40c07884910682 0x10a045c02d07ae 0x28bc5998be70a8e 0x69446387fb086e)) (q (w 0xe4c44b84f91156 0xf5c3f08805070e 0x15ec3268a130116 0x154c01987df0ae6) (w 0xd845a68aa50206 0xb45c58019120a 0x22e549883a8087 0x642a9804307d2))) (q (q (w 0x28840a34043920a 0x8fc0cd803502d6 0x28a44c286d309da 0x154c20784a105aa) (w 0xd616e82f505c6 0x24142a98a931635 0x214c1ea41478032 0x102c32c860706ca)) (q (w 0x51c2488475080a 0x10a401a87fb063a 0xcc35786a309b6 0x1f8440288bd10aa) (w 0x5245fd82e30206 0x2d341b080430806 0x2e2c4828aa50032 0x237201ac02d01fe))))) (q (q (q (q (w 0x3c42c884a106ca 0xb8c1d480350d6e 0x10c5fd840305ba 0x154c1b087df0db6) (w 0x645a681030066 0x3fc5c58905154a 0x2a4c5154033805a 0x2fac1e188c10682)) (q (w 0x2d3401985611676 0xd845528b8b01fe 0xb92019c9050032 0x23041a0824d132e) (w 0xd8459d84010786 0x1ab400c80ff07be 0x2a944828b8b0e6a 0x154c04540358066))) (q (q (w 0x67c4c084688087 0xf7c450824d06ca 0x100c1e182e305ba 0x1ab406280350086) (w 0xd8407f80331716 0xb45528019120a 0x10b422d87aa806b 0x1cec4f481a511a6)) (q (w 0x22ac27c84050e16 0x225c5f3873d0636 0xfa44a083d30726 0x20141b2836716fe) (w 0x228401a857310ca 0x3141ef87df0fc2 0x1cdc39a82d90e3e 0x12cc01986ad0e66)))) (q (q (q (w 0x2e2c4828aa50032 0x218c3484019805a 0x22404b808f0e16 0x1ce449d88d70e3e) (w 0x64356802d018a 0x1d42bf80388067 0x1534459836702f6 0x25ec3c680e101be)) (q (w 0x16242e5828707be 0x1f84402857b0c9a 0x2543db8577108a 0xd601680c511ae) (w 0x189201cc4a91775 0x2e1432886ab168e 0xcc404486a90d0a 0x1edc2bb88d7119e))) (q (q (w 0xbfc2ec4043805a 0xc6c1e9407583ae 0x1ae41ef80c5006a 0x22e01687e1100a) (w 0x1f7c36d807512b5 0xa140af4075805a 0xf7424a886910fa 0x15bc2b185a900ea)) (q (w 0x33406580fb10a6 0x1acc35a8043096a 0x22c42586a30d5e 0xcc2bd864d0b96) (w 0xf4a021c02d0032 0x162440280e10652 0xa1c2bd87e1006a 0xd601683df018a)))))) (q (q (q (q (q (w 0x59414d88370cb9 0xd203ac891038a 0x2c7a045c0330032 0x304599807516c6) (w 0x172c02180330032 0x1a1206fc02d0af6 0xcc404486a90072 0x15dc06f88d7119e)) (q (w 0x29cc00c808b0f6e 0xe601685530086 0x1a1451d81170fe1 0xb446b8089011e) (w 0xe40198019006a 0x2ccc4b9802e8067 0x1aa404b88d70182 0xb402180190116))) (q (q (w 0x30403a8b328073 0xe203ac0390086 0x245a019c0750066 0x5040238bbb0376) (w 0x103c2a98a73005e 0x28201cc0430066 0xdcc28e82e30996 0x2c944c189eb09e6)) (q (w 0x154c0028a170286 0x132c4e84075881e 0xb8c0b389250142 0x704276813105be) (w 0x154c539800d03d2 0x22e0238439081e 0x103c0458117137d 0x13b40f4800c81bf)))) (q (q (q (w 0x103c06f88b505be 0x27dc16e823c81bf 0x103c2a98a73116a 0x29cc5d7823c81c3) (w 0x28aa078c40f0aa6 0x3c4262845f1472 0x60429680e10872 0xe24592800b17ca)) (q (w 0xbc03a804701be 0x103c2a98a731446 0x1d655d8bba808f 0x1d402340df881e) (w 0xe4207855314e6 0x1982019c0430066 0x145458b4039832e 0x26740174047848e))) (q (q (w 0x3861f88aff00eb 0x17a430a4047808e 0x3c00988210342 0x192c26784cd0012) (w 0x2bfc1a88553110e 0x19b2098c02d07e2 0x2e745dd414795f2 0x4c412481a28293)) (q (w 0x7cc5dd415f808e 0x2c5c0d18a531146 0x11c09883f115fe 0x13bc462413182be) (w 0x13f4104844482bf 0x2f6c04c837302be 0xfc42a984b905ea 0x182c0cfc30d07ea))))) (q (q (q (q (w 0x90451d80470a2e 0x2e520d0c9b9061a 0x75e0f481f50bda 0x1e9c3a785e90e99) (w 0x67c443823f8992 0xc340eb85170342 0x154c4dc8a3b0482 0xfc457f83f506a2)) (q (w 0x8fa0cfc02d008e 0xd442a9888708ba 0x68601683f115fe 0x75e2a98a1b005d) (w 0x75c05e860d005d 0x75e1f883f50262 0xcc0eb80271661 0x67c1fa81310cc2))) (q (q (w 0x2fa0ebc3f115a2 0x145c0fa80bb14ae 0xfc458b8ad103ae 0x51a0ebc04707ea) (w 0x62c09b87df0ae6 0x4c4017802d0aa6 0x4c60eb8215033e 0xfc41af804710dd)) (q (w 0xb020cfc13106c2 0x3c00982cd0dee 0xb42a982d10012 0x75c02382e883af) (w 0xfc457f8017048e 0x11e098835f06b2 0x3420a8aab13c9 0x145c1cb80bf0046)))) (q (q (q (w 0x4c457f83f50aa6 0xfc40238b17033e 0x1e9c23d874e817f 0x2fc28a88311432) (w 0x154c00b8047162e 0x4c41b083f115fe 0xfc457f8149005a 0x2fe593873e808f)) (q (w 0x4c60c183730f2d 0x2ba20a4c55317b9 0x67e016800d08f6 0x75e016847b0ef1) (w 0x4dc100847b0e2d 0x130c0c78a1713ca 0x18a42b9802f03ae 0x5c20a857b0fbe))) (q (q (w 0x8fe0168af30aa6 0x11403780210259 0x3b421b84350076 0xcc27b84f901e6) (w 0x1eba010c3f507da 0x9ac4044249805a 0xdd403780ed0532 0x8fc3d38a190732)) (q (w 0xd8441888790042 0xfd41f683510aa6 0x78c122821515fe 0x2bcc04f81eb03da) (w 0xc3422380470476 0xfc407081ef0a6a 0x242c0174021805a 0x3cc019823f12f2))))))) (q (q (q (q (q (q (w 0x68c1b18879067e 0xfd41f683510aa6 0x7ac0f68245042a 0xc3422380470476) (w 0xfc407081ef0a6a 0x2bb4017409f8042 0xe640198375000a 0x24ac0d084cf0082)) (q (w 0x14d4010809f06ae 0x7bc0f681eb0476 0xfb42a980e1048a 0xba010c3f507e2) (w 0x14ec2678aff165a 0x840d0853a813f 0x145404f40e187e2 0xfc4010853901c2))) (q (q (w 0x1d2c23e860a813f 0xfc4010853b15a2 0x10144bc40e1813e 0xdac23d885f0e7a) (w 0xfc4010853909fe 0x6860168017013e 0x30415288cf1069 0x45c0f9826b047e)) (q (w 0x111c2a9860b13aa 0x15dc3458805031e 0xbc410802d0f6e 0x154c12484bd0922) (w 0x14e40238aff06a2 0x8429d844715a2 0x684070809f07e2 0x386016857b0c52)))) (q (q (q (w 0x27c070897903ad 0x1ecc01740e1802e 0x38420a8413086e 0x3861f880210a76) (w 0x3341b58a6f178d 0x5c348871f011e 0x1f7c36d868b100a 0x12ec39541a1805a)) (q (w 0x62c21b88210dc2 0x291c5b4860b11fe 0x2b442a9808f020a 0x15dc3ef86db0b96) (w 0x5ec248818f0f6e 0x64c2bd8629097a 0x14ec223809f0492 0xb41a883f10042))) (q (q (w 0x17ec0d485a6847f 0x9e447f80cd04ba 0xbc00b823f0d1e 0x1a2c3198a9f0b82) (w 0x15ec31484bd02f6 0x111c12481a10326 0xd441f880210a76 0x3843db8577017e)) (q (w 0x11e0168047013e 0x2e9a070c17b093d 0xae40c781f30492 0xfd41a88047057a) (w 0x8429d84470a72 0x118a023c09f07e2 0x8429c80470a22 0x2dbc2d6402187e2))))) (q (q (q (q (w 0x154c5be866f15f2 0x27e3df866e808f 0x68628c8aa709d9 0x23bc337423f8042) (w 0xb40dd820f0112 0x172c5be809e849b 0x10204fc02d0af6 0x7b40f580f3067e)) (q (w 0x19c4126809e83db 0xc3c52b80ba813f 0x198a126ca5900fa 0x19c4126829b820a) (w 0xfb411f81ed013e 0xcc01083f507e2 0x6a41ec89a0813f 0x238c2e5863f0c9a))) (q (q (w 0x9e4066857b09d2 0x199c33786730a02 0xdac34186710cfe 0x8fe0108017005a) (w 0x221c126c133033d 0x5c11f82a385de 0x17e4276409f813e 0x192c15180171612)) (q (w 0x109c276423f8042 0x2fd440442a38842 0x2ec14a82a595e6 0x1ac0c183f10572) (w 0x4c40e084f900ca 0xfd404f80210d82 0x7b41524131805a 0x60c1f681310486)))) (q (q (q (w 0x68401683f5013e 0xa5421741318042 0xfd415c8271154e 0x27c0c18017047e) (w 0x2fd430841a18262 0x60c12181ed15e6 0xfb40d08aa703db 0x27c3db857707ea)) (q (w 0x7b403a41a1805a 0x4c400b824d07da 0x27c3db83f50aee 0x11ec5464075805a) (w 0x63c2618447060a 0x20840eb8075057a 0x154c2bd86290342 0x8fc418802106a2))) (q (q (w 0x4c400b83f5013e 0x1bc1a54075805a 0x1040f9839906ea 0x84a020c2e30106) (w 0xa5a041c0b90cd2 0x264015802716be 0xfb403f80830136 0x69416f83f507e2)) (q (w 0x291c33182790bf6 0x19c406687b70aee 0x9e01680750306 0x9c5fd80350cc9) (w 0xb6c17383ed0ce2 0x60c03a8a4505c6 0x66429440278cde 0x19b4023802f0ce2)))))) (q (q (q (q (q (w 0x15ec3ef85cb0ae6 0x1d41738a45004e 0xb401083f50aa6 0x21f42a284e0804f) (w 0xa9c0ad867d1606 0x4dc5b7818d0f66 0x19b42a9821f028e 0x1f7c2b9857b0b96)) (q (w 0xb401787b70b26 0x11e1958016806b 0xb41fa83f108f6 0x5945068a8e80eb) (w 0x122433f80750cfa 0x154c01780350ce2 0x84341802707ea 0x2d0c43840358cf2))) (q (q (w 0x1e442f786471242 0x8bc3f28017038a 0x1aea04fc02d011e 0x2a6c332413182ea) (w 0xdac01086830a02 0x1040cf4147802e 0x5c1fa83f107da 0x10433a88868083)) (q (w 0x10600b824d028e 0x189c13782091151 0x4b40b4833506c6 0x104c43b8b850136) (w 0x104418867d12f2 0xd4013855308f6 0x1060168017049a 0x4b45ea89331121)))) (q (q (q (w 0x1fc041809b0132 0xfc41f6835d110e 0xcc0108b0907ea 0x2b3421081c50306) (w 0x2c2a041c035004e 0x137404c899506e6 0xdcc4884147936a 0x51c06880d314d6)) (q (w 0x840198083148a 0x10401a8183004e 0x10601a81830ce2 0x198a041c1830ce1) (w 0x20c0138683013e 0x9e0208021006a 0x181c2b688530555 0x25f40ad887d081a))) (q (q (w 0x10601682c9024a 0x25e43b985e90ef1 0xd44020818f0982 0x1f7c36d857b0c52) (w 0x9c1b087b70b26 0xcac3b94041805a 0xfd41f883510bd2 0x20e016802706c2)) (q (w 0x10204fca8d0ef1 0x27c020c8210922 0x154c22383050106 0x136c01383610042) (w 0x136c2a98040828f 0xbc443284308083 0x1de43b887df0492 0xd442a980830082))))) (q (q (q (q (w 0xb40a3802706c2 0x51e23583048083 0xd7c01085530082 0x25e2020c02706c2) (w 0x1dc20b4c02706c2 0x287a0d0c09f14d2 0x2dbc12441ed863a 0x154c0f6809f0342)) (q (w 0x1f7c432802106a2 0x5a40eb88bd10aa 0xb40138361002e 0x154c0ad81470343) (w 0x9c1af83610042 0x842a9814683db 0x51e013836106be 0x1304124846f1519))) (q (q (w 0x51c0d0897d031e 0x18a40b481d703da 0xd4402080170af6 0xb401383610042) (w 0xdac280885e8083 0x9e412d4147805a 0x76c38b41a1819a 0x76e0d0872b159a)) (q (w 0x85415c81e515d5 0x1cf40c187170f56 0x5c1c481a503b6 0x1d3c3b18a19028e) (w 0x9c01083f50efa 0x15e43ef85730082 0x5a0edc02d0aa2 0xc140418777028e)))) (q (q (q (w 0xd442a985e91482 0x10401383610042 0x106016816903b6 0xb41ee849900e5) (w 0x5a606582aa8107 0x13040628179006d 0x12641e9854d0666 0x159c2ec857d07ba)) (q (w 0x1d740b487f50ade 0x5c20787730dba 0x18a432686db0b26 0x15ec3ef87b7028e) (w 0xbb417882c3080a 0x9fc1e74037805a 0x164c0b487f50ade 0xdac3ef87b70db6))) (q (q (w 0x1bb43bb840f002e 0xbc417680370eda 0x1d0a01bc02d0586 0x9741388279160e) (w 0x840138731019a 0x76e5dc873e82f3 0x796396890d0e51 0x9e41388b0703b5)) (q (w 0x104202802706c2 0x5c20781e5124e 0x21942bc8179028e 0x1ff420287df0aa2) (w 0xbc418848b02b6 0xddc01b834f0632 0x10421082d11432 0xd44010802706c2)))))))) (q (q (q (q (q (q (q (w 0x1edc3eb802d0aa6 0xa4c5534037805a 0x110c0a2803102f3 0x60c55680331482) (w 0xd7c1b080210aa6 0x18f420a82d1004e 0x2b5439e41db8082 0x1fd20f2c215043e)) (q (w 0xd3c46981ed875e 0x110a104c02d05d6 0x2be409b820908d6 0x164c0b4802f03ca) (w 0x1d842b986db0fae 0x1f7c3db877d0dc2 0xddc1af80750e2e 0xd8421082d11432))) (q (q (w 0x154c1a88021004e 0xb402080370c7a 0x203c4ed82f480eb 0x69453c846b005e) (w 0x3343db85fb0aee 0x60c39e872b04f2 0x1d40ed832b005a 0xd841af83f507e2)) (q (w 0x18f420a8021004e 0x1752010c041006e 0xbb423a8169092a 0xc7436d859310aa) (w 0x1f7c3db88bd00d2 0x1d4437287650ef2 0x28641bb84050042 0xd84020842105a2)))) (q (q (q (w 0xb401b8351004e 0x6b410b891c8043 0x103c420402782aa 0x1060dd8016806f) (w 0x5a034c1bf002d 0x144400b40758382 0x6fe27b80168377 0x5a0e0c4f5002d)) (q (w 0x103c00b41db89f2 0x8263e2801683cb 0xab211fc4db0829 0xb41534249805a) (w 0x73626d81cc849b 0x149a12dc02d0a49 0xdc400b427f805a 0xa9e2788016854b))) (q (q (w 0x12fa155c02d0a99 0xb42a442ad805a 0xb26016854a8583 0x5a0e2c1c5002d) (w 0x72400b42d58a1e 0x71e0e380168393 0x104a154c02d0551 0x136c44442d989b6)) (q (w 0xb9644c801685b7 0x1ee2177c659002d 0x222c00b42f3805a 0xc1601688fa8603) (w 0x234a186c8b9002d 0x260400b430f805a 0xca632180168637 0x15ea195c02d0d49))))) (q (q (q (q (w 0xb43cd4333805a 0xcde0168456866b 0x1f8219fc02d0fbd 0xb43db4341805a) (w 0xd2601688bc8687 0x23e21a5c02d0a61 0x225c00b435d805a 0xdd61c4801686e3)) (q (w 0x33a1bbc02d11ad 0x136c18540cf805a 0xdfe27680168617 0x2020a7c14f002d) (w 0x23c400b4081805a 0xe1e01688e8870b 0x5a1c4c4db0df9 0x136c4d240ef81de))) (q (q (w 0xe5626d86d4871b 0x1e821cbc4db0df1 0x257c00b4399805a 0xf86016885e87b7) (w 0x5a1f4c9f5002d 0x136c55743ed916a 0xfd6466801687e3 0x5a1fbcac3002d)) (q (w 0x2c2400b425f84be 0x1ce0168072881f 0x5a209cb0b002d 0x260c00b44158a82) (w 0x10c601685fa885f 0x11c221ac02d15f9 0xb42df4437805a 0x10fe016878c8873)))) (q (q (q (w 0x119a221cb25002d 0x1c0400b444d89b6 0x115651b801688a7 0x5a22bc02d0b29) (w 0xb459e4459972e 0x117e01688ee88b7 0x5a231c915002d 0x214400b44678f92)) (q (w 0x11ae016872088d3 0x2eda237c885002d 0xc400b4471805a 0x11ce5e480168063) (w 0x228223ec4db1331 0x288c00b4489805a 0x5c016893a8943 0x129626d88e08947))) (q (q (w 0x238a25ec4f3002d 0x224400b44bf805a 0x130e5dd80168983 0x25421c8c391002d) (w 0x2cac00b44c5805a 0x133601688008993 0x5a267cabb002d 0xb44f744d5926e)) (q (w 0x137e0168bbc89bb 0x142270c02d158d 0xb44134051805a 0x13be016879089db) (w 0x5a23dc02d08f5 0x2e4c00b44f195ae 0x13d6016887c89e7 0x17a227bcb61002d)))))) (q (q (q (q (q (w 0xb423f44f9805a 0x13ee2de801688ff 0x121227ec02d1071 0xb417c448589b6) (w 0x14263fb801685f3 0x5a285cb75002d 0x136c4cd450d936a 0x10ee21d80168a1f)) (q (w 0x2622274c02d09d1 0xb45ec4511805a 0x145e26d88108a2b 0x21fa28ec841002d) (w 0xb44b6451f805a 0x14960168b8e8a47 0x3012293c02d0ac9 0xb44274529805a))) (q (q (w 0x14c644e80168a5b 0x5a299c947002d 0xb413e43b5876a 0x150626d8a9e84fb) (w 0x12ea2a1c4db14c1 0xb415a44bb805a 0x151626d8bd0856b 0x5a2a3c02d0aad)) (q (w 0xb425a4549959a 0x15e0168056896b 0xa21b6c02d06d9 0x1f1c00b402989b6) (w 0xb6016808489b7 0x5a042c27b002d 0x2e7400b42198432 0x12a6254801684f7)))) (q (q (q (w 0x5a00cc019002d 0x22c00b40438086 0x3c607880168117 0x5a06fc0df002d) (w 0x57c00b40338066 0xa8e151801682bf 0x19c200bc037002d 0xd4201403796fa)) (q (w 0x1ef4396403587fa 0x153646f873a8a97 0x9b61ed8be304d9 0xd0a1edc3330c99) (w 0x9fa1a3c3df068e 0x13fc16445518a02 0x15760d682f28aaf 0x15861a484071629))) (q (q (w 0x172a2b2c4f50e2d 0x21541a445678666 0x1c2c0d684848af7 0x15fe1e18af28afb) (w 0x16261a188ed0df5 0x16f62bf85958752 0x124438c835709b1 0x16cc160818f096e)) (q (w 0x211a1abc447050e 0xa2c2cb44d987be 0x23041ab84d90512 0x1b143888af3011e) (w 0x1934354870f0e26 0xccc31f825b02b2 0x16f438e889f1572 0xd0c47686fb0752))))) (q (q (q (q (w 0xbf426342898752 0xd0c476847f0746 0xd5e47687868517 0x165c2dd85111695) (w 0x18ac1f081a90466 0xa2c1ab839f05e2 0x1c4414e85b70e12 0x193410a83430d8a)) (q (w 0x96c0ac833f0c6a 0x227c28083330c7e 0xc9414480a50752 0x8ce38787131182) (w 0x184c2b4849b066d 0xa2e13c82c10ac6 0x102419b828500a5 0x16bc2d285d30b36))) (q (q (w 0xf84215828b0362 0x1c441cf82fd0c56 0x18d4326870d0d8a 0x18fc12d8159067e) (w 0x227c11385010666 0x1e1c37d80950752 0xd0c47682330e16 0x25ac15c40538752)) (q (w 0x854029853f0226 0xa241d4851b113e 0x566579858880a7 0xea4029871d0786) (w 0x8ce36d833e80a7 0x352144c215113d 0x128c384828b9296 0x19b41ac840300a6)))) (q (q (q (w 0x3fc38981010d1a 0x8459d429d8d52 0x404346866d15de 0x1aa43878713053a) (w 0x1c2425f84a2853b 0xa7406283d70516 0x3fc080868d0e26 0x128c384429d8d52)) (q (w 0x159c12642fd8d52 0xa74081870a849b 0x42c363429d8d52 0x1c3c3898b22864b) (w 0x28044604337853a 0x1fc0748b3686af 0x1fc05a8b3681d3 0x2b6203fc02511aa))) (q (q (w 0x9446a803f008a 0x2d619b866c808b 0xfc46080e90171 0x3a61e1827a8173) (w 0x3cc5b9805309ed 0x23041dd8357007e 0x3fc387871307d6 0xa7403e866d016a)) (q (w 0x1c240718836866f 0x18c452c871d1036 0x23541f382f7004a 0x1c6419b840307ae) (w 0x1c2c017819b0d8e 0x1c343628711064a 0xa7407f870f0e26 0x38e33680b50042))))))) (q (q (q (q (q (q (w 0x1c4c19b804d0805 0x8414e80ff0e1e 0x1b1c071866d016a 0x2d60d281da809b) (w 0x38e02681050d19 0x227a0e0c3650381 0x1c7410a804d147e 0xa7414a82b9048a)) (q (w 0x1b1c071870b01fe 0x24841b281da81c7 0x78c071834311da 0xae4122871d03de) (w 0x414385829501fe 0xa74363804d0d1a 0x1c2c29f8050809b 0x1e3c017870911fa))) (q (q (w 0x1c44052808f0766 0x1c74026870d0d8a 0x1c24483846e80a3 0x13143df8271031e) (w 0x172c026870f0552 0x39423740e38666 0x1c3c38986c70a9e 0x115a072c0210222)) (q (w 0x68406681b302e6 0x394384895304f2 0x1c4445780e3045a 0x15e438e8021009a) (w 0x164c476816904a2 0xd0c2bb80510d1a 0x44419985cb0b06 0x1c2c4b5810e81c7)))) (q (q (q (w 0x1b1a071c02f01c6 0xc5407185350376 0x84088840311aa 0x1312072c7130e1e) (w 0x1b1c0dd8539042a 0x3940c781970e16 0x2ec2072c0e3009a 0x5c20287170af6)) (q (w 0x66c36382310e32 0x13b438a804b0e26 0x21b41dc8af3007e 0x1c4c07283a90786) (w 0x38c01081110e1e 0xb6408340e3805e 0x3961ca858b08c2 0x2ae456e82710a51))) (q (q (w 0xc6438480e50e3a 0xf9c2c983cf14c6 0x1c5c1a183d711aa 0x14c23d836b0806) (w 0x1c4c2a9802101c6 0x2c82029c1110e1e 0x15dc02840e38222 0xccc1a185cb0b06)) (q (w 0x4444b88b230d1a 0x146389870f00a6 0x19b2029c2790a3d 0xa44239405180a2) (w 0x41e1b584e881cb 0x26c2087c13d03f9 0xf5c25f41b3860e 0x2d627f80b483fb))))) (q (q (q (q (w 0xa761b4838107c1 0x241c025803b024d 0x17f201dc19b127a 0xd2a025c2e10846) (w 0x25dc1e741278a02 0xc1e0a08be085c3 0x26ac4f28167047d 0x10840254315903a)) (q (w 0x11840d9824a864b 0x8ec5738bc48367 0x87c1544325864a 0xd2e5258342866f) (w 0xd6635683df15b9 0xb6e16f846105b5 0xda615c81f30fb9 0x21821cac65110cd))) (q (q (w 0x124c2b0439f87b6 0x1bec1fa872687b7 0x10842c687e30f1e 0x16241fa4409884e) (w 0x172c15482790e4e 0x854082808f0812 0x2bfc41586970752 0x276421384211476)) (q (w 0x101c0a344098266 0x1094105842b8ec6 0xbc210842707ea 0x4cc54884090ede) (w 0x10ac257848a8417 0x56c5e38319005e 0x10941a08457100a 0x3344ec82791522)))) (q (q (q (w 0x82c56281330e4e 0xba105c4090ede 0x108c210820b0f9e 0x8544158ba08417) (w 0x96457c43f58266 0x1c4c09989d907ea 0xbc454842598416 0xdac1d382eb0882)) (q (w 0x4dc21184210266 0x109c210837f0db6 0x1c4c19f809705ce 0x13f2105c2590416) (w 0x24343b74259842a 0x1026532802e87eb 0x12a211c11b133d 0x12e01784210962))) (q (q (w 0x4cc173819f0545 0x82c09984228547 0x138c48983f48843 0xc3c3d583a70752) (w 0x19e456a8215012e 0x10243b38421158a 0x12c54882f10546 0xcfc2dc86db10ca)) (q (w 0x60c389802f04a2 0x4cc17387490416 0x24009809c8097 0x82e59983768267) (w 0xa8e1ca86510e3d 0xe9a072c04b01c9 0xb9e1b2808905d6 0x1f62174c04b05d1)))))) (q (q (q (q (q (w 0x12c49243958096 0xfd602588c0874f 0x4218dc04b0635 0x12c00340118096) (w 0x102602586e6800f 0x28b2210c04b1431 0x12c4fb44238096 0x109e02589d4884b)) (q (w 0x2b02215c04b1551 0x12c56544418096 0x11fe0258a9c88df 0x2d22245c04b1675) (w 0x12c59144c78096 0x35602580d489b3 0x11ca271c04b12d1 0x12c46a44738096))) (q (q (w 0x13f60258a8e89d3 0x16d2261c04b0985 0x12c11845118096 0x153e02589a28463) (w 0x26da26ac04b09a9 0x12c5c345618096 0x81e02582068acf 0x21aa2bdc04b1555)) (q (w 0x12c5c245838096 0x16360258ade8b17 0x140a2cbc04b12e1 0x12c50445038096) (w 0xf1e02583c68b4b 0x37a2d9c04b1671 0x12c0a440df8096 0x16d6025899c8293)))) (q (q (q (w 0x2d7210cc04b0431 0x12c14545b78096 0xd5e02583568517 0x11203fc04b00fd) (w 0x12c05c40458096 0x12e02580e28173 0x2c32071c881084d 0xe7c28f843f0702)) (q (w 0x11bc3a54381963a 0x9543d5446f8476 0x10d610e8435148e 0x9e43df80271015) (w 0xb14161832a804f 0xe141bf42c3858e 0xb1e13b8640858b 0xe162e888330491))) (q (q (w 0x26b2237c46f0729 0x37c4d745bb895a 0x45c1bf82e30642 0x50c0f284ad0886) (w 0x16fe00180050192 0x26b22e6c1170885 0x16fc25681e51492 0x110c25e808a8b9f)) (q (w 0x22e25081e5085e 0x5c1ba859901e1 0x2524006818100ea 0x1354250808b0016) (w 0x12b44d685cf0042 0x16fc064832903ca 0x25242418a84802f 0x15ea045c549135e))))) (q (q (q (q (w 0x12b4045800b076a 0x32400b814103ca 0x2c2e640179232 0xce4229832106fe) (w 0x114a045c1e5095a 0x5c2568339146a 0x22e0f2808b05be 0x3260f2851d0985)) (q (w 0x3260648a330635 0x79425680a105ba 0xb8c05040f1802e 0x2860f284ad01e2) (w 0x132c06f818b135d 0xbd41f68003003e 0x3bc16f8017095a 0x22c050848305c6))) (q (q (w 0x32400b401f83ca 0x2c0b540c9803e 0x45c2e284430a92 0x3bc212837f0302) (w 0x12b416e89910612 0x120c00b82cb03ca 0x32400f808b0142 0x110c0f48394802f)) (q (w 0x5c200fc37f0016 0x11ca045c5490282 0xdcc217826504c2 0x5c00f808b0886) (w 0x133c0e485088117 0x5c00f808b02de 0x2ec230853e803f 0xbac10a843d0572)))) (q (q (q (w 0x25c2dc834b15f2 0x22e274805104a2 0xda4360852f0bf9 0xfbc2a980331426) (w 0x9c416440a189f6 0xd0404587ed0193 0x8c422a408b87ae 0x7c14f80a10116)) (q (w 0x1403289e5026e 0xdcc153806b16e6 0x154c1b882cf06ca 0x13ec27f83eb07de) (w 0x4ec0f48148803f 0x16d200fc01f09f6 0xa4c0de406591d6 0x2860bc84728117))) (q (q (w 0x7140688bd50885 0x37e1fb8293000e 0x13f2077c2670e59 0x3c6257816511d6) (w 0x233c101853d15f1 0x5e616187b10b72 0x1a4a0c0c29b0ce1 0x84457941bd956e)) (q (w 0x87402941e58112 0x10b417d825a80a7 0x10ac1094267889e 0xf3c4c385d48537) (w 0xdac1d783ab0fea 0x10cc36e42a78586 0x130a16ec11f024a 0x147a16fc0310526))))))))) (q (q (q (q (q (q (q (q (w 0x45401c425984b2 0x45623d87708073 0xb8e017839500c9 0xf3c1be83dd0fe5) (w 0xd2c1768563056a 0xdac42e87ef02d2 0x1b741a188ed0b26 0x251217ac2c30eba)) (q (w 0x1b5c34c43098586 0xd2c1d0808f0752 0xf5c1ec83dd0612 0x23b40b4875d0dba) (w 0xd0c2c9897b0d6e 0x2f3444a8a708637 0xf3c06087290632 0x1adc18d84bf14c6))) (q (q (w 0xdac1a1859312f6 0xbd416c85530042 0x233c06080f085eb 0x5541c384de8637) (w 0x1cfc2a582d3099a 0x2342e887190306 0x1d94372837704a2 0x23616186bb0e5a)) (q (w 0xc8639f854b0a3d 0x6a40b981551079 0x10c422b832105a6 0x152c39687650dca) (w 0x270c161873f17de 0x236046877885a7 0x2d2022c0450171 0x2484292830506ca)))) (q (q (q (w 0x165c02587810752 0x4c1a188ed0cfe 0xc1626c867e8173 0x2e600980b90d3a) (w 0x117a190c43b0aa9 0xc843968329811e 0x1c640c1873f020a 0xc1205cc69d0172)) (q (w 0x2e605c83058026 0x28041ab8a2505d1 0x19fc0ed806f054a 0x19fa037c0790026) (w 0x2e605c82a58222 0xce6107808906ed 0x100c18483a9061d 0xda61eb83d907ba))) (q (q (w 0x5c18783030c9d 0x2d541a68901081a 0xda453183d3145e 0x195c07f856f0c12) (w 0x1d94372872d137a 0xd0c2c982510f62 0xc0e16183490f3e 0xc0c068808b174d)) (q (w 0x2e4010804f0e32 0xe3c1c9840286e7 0x2efc3f8806f0be6 0x41434e80991136) (w 0x84005801301fe 0x60c39f81c70172 0xc4396406f86e6 0x4c002827104f2))))) (q (q (q (q (w 0x96205cc1830e7e 0x2e4381872d137a 0xdcc0c1873f00de 0x2e613c825880df) (w 0x60c39f872d137a 0xc1434e41c78e06 0x60c39f81c7020a 0x100c51284e8860b)) (q (w 0x1845f8829686e7 0x226c1b983eb06ae 0x26402283050042 0x19fc082869d00f2) (w 0x60c39f81c701fe 0x26ca030c013000a 0x179c1f8872d0c66 0xd5c4e0878117e2))) (q (q (w 0x1c6400283a90786 0xdac009807900c2 0x51c3c041c780de 0x104420282d905b6) (w 0x71c20184e9077a 0x2c2a9802103ae 0x1364009810d00de 0x16520e3c67f0026)) (q (w 0x1bc0308719012e 0x1e0416d82d8852f 0x13a41de81270822 0x154c01081d70806) (w 0x4c1b582970096 0x18438c806f0016 0xa9433f81c70d3a 0x2c5c183768017)))) (q (q (q (w 0x1e042f1872c80c3 0x12bc0cb80390a06 0x19fc1a38779005e 0x3fc5f7839d0e7e) (w 0x2c5c186bb00c2 0x60c1694039812e 0xe438c8703009e 0x122c33f40398016)) (q (w 0x2582037c01300c3 0x2c03780330042 0xbb44aa406f8072 0xd0c18783df0b26) (w 0x1b9401981830e32 0x1845c186bb0eca 0x2c009806f0752 0x208c01740618072))) (q (q (w 0x2c5c186bb068e 0x1c64145830280df 0xcc01083ef0306 0x2c027806100de) (w 0x8a438c40618072 0x232093c18300df 0x13c190802f149a 0xe7409380330d3a)) (q (w 0x2c01c8b8300c2 0x2e0c030839d00de 0xb0c32d400b8016 0x186161856c8073) (w 0x1fca037c2c30add 0xb0c2ec408d8586 0x71e1618562824f 0x214a0ebc2c30a55)))))) (q (q (q (q (q (w 0xb0c4e4428b8586 0xa961618450852f 0x24a169c2c315c1 0xb0c0da40938586) (w 0xc1616184de836b 0x2ad20d5c2c30355 0xb0c5e943578586 0x9f6161827c873b)) (q (w 0xad21d0c2c30975 0xb0c00042b58586 0x37e06f84c08003 0x2d619a80b505e5) (w 0xd940ec81b507a9 0x76617980b5066a 0x18f2161c5b70b65 0x279c48243ab8902))) (q (q (w 0xef60618456876b 0x1cf439585e50ef9 0x23c27643ed8e2e 0x126022804887e3) (w 0x2a6423a8177052d 0x1c44984177863a 0x53c186823b00e3 0xfde138851e852f)) (q (w 0x2c045c081a11479 0xe2c01744119546 0x2fc20884c50717 0xd0c2bb85530306) (w 0x1a208c3410b82 0x112450144258472 0x9345518b01085f 0x18fc31485cb0492)))) (q (q (q (w 0x1d0a219c38b0666 0x10cc39d8691082e 0xd0c2bb8183017e 0x2fe2a98215084a) (w 0x36a20bc7b5005d 0x170420b84110342 0x2fc2f681a50682 0x56c0c6802e8823)) (q (w 0x207c066813706ba 0x1c7c39d873f0e86 0x17b40d2841113d2 0x60c1a4879f017e) (w 0x104601e80bf8aa6 0x63220bc1a50341 0x17040178279055e 0x3340a285530682))) (q (q (w 0x5a157c411017e 0x25bc49c8405028e 0xabc398802f0aa6 0x2fe05f81450006) (w 0x1d7c0c087cd0ce1 0x161c0ad818f072a 0xbc09f818d0316 0x240018183019a)) (q (w 0x12205fc0bf0aa6 0x40c355866f0046 0x15a2011c00901fe 0x10fc2628285045a) (w 0x12619985cb115e 0x6362a981c70716 0x414347809b0045 0x23b42c98169031a))))) (q (q (q (q (w 0x1b2438f87310686 0x840c180bf0e4a 0xcc08680bc8047 0x8443da85450dc6) (w 0x28ec04d83c30bda 0x140c182411812 0x10427e409b8046 0x154c09f85430426)) (q (w 0xa8c29340bf805e 0xfac0f3802b0532 0x8ec4a185130bda 0x140c18b570a6e) (w 0x1c04d8023010e 0x6c0448a1d031e 0xf3a00dc0bf005e 0x2532011c30907ba))) (q (q (w 0x5a427586ed08f6 0x23b42c986350a02 0xdac1a1833f020e 0x284411f84448137) (w 0x138a00ec145003a 0xbc00e8213036e 0x760a2801b0aa6 0x100c07f878b0491)) (q (w 0x3040ed84f31246 0x63c5ab88950a6e 0x842a98a1d09c6 0xc0404481c5007a) (w 0x6c0a2825f042a 0x5b40c1801d0066 0x74019801701be 0xe00d80030306)))) (q (q (q (w 0x4fc36c80890535 0xd0c4768115005e 0x6c001863d0a92 0x6c017813f0f66) (w 0x1ca457886d88007 0xd0c2e588ed0f7e 0xc2aa401b8666 0x13fc0e0401d895e)) (q (w 0x1a7205fc6c30b22 0x2fbc33f810509b2 0xdda06fc73f0ea6 0x15a20a2c43103f2) (w 0x5942dd416d838e 0x70624984f4831b 0x80a0fcc4a10251 0x6b419f8573012e))) (q (q (w 0xb2c22281370d96 0x84609684b10252 0x7dc10885bb02e1 0x84609482cb025a) (w 0xcf40b884ad135d 0xb2c09682110e1e 0x5aa0b8c129059a 0x4b40b881f9067a)) (q (w 0xba0b5c1290596 0x4b409482cb067a 0xb2c2bd844482e3 0x7e4034813a83f3) (w 0x11ec30a41f9859e 0x5c40fc82cb031a 0x70c096812902d6 0x18540e0860082d7))))))) (q (q (q (q (q (q (w 0x56c01780d90956 0x12bc0b741718252 0x1b3a0b7c02f02e2 0x115c387818304f2) (w 0x59436580cd09ba 0xd2442a88df0e9e 0x176c017812902b6 0x20341a5416582d6)) (q (w 0xbc4276832d05fe 0x36430a84f509f2 0x56c07d80cd0e46 0xbc09485c9023a) (w 0x4ea08ec16b0bb6 0x142c365835d034a 0x4741bb80970e1e 0x4a4167812d02b6))) (q (q (w 0x65c576411d82ca 0x28c5d484ec825b 0x28e09a807d01fe 0x91c126842f0eb5) (w 0x180409a80a3042a 0x5340c58587031e 0x4b436781bd0c06 0x176c199863f0c52)) (q (w 0x1b2c13c84568147 0x36446f8614825b 0x60c367812d0a16 0x56c1a488550146) (w 0xbc0b585db02de 0x3e407b86750252 0x1c62051c129023a 0x4c051411d863e)))) (q (q (q (w 0x4b62a98a508253 0x209ac2811351 0x2254398416588be 0x1d0a0b5c0c1019a) (w 0x33438f416f86b2 0x4242a9803a82e3 0x1d40dd81da8077 0x116c2b882f280eb)) (q (w 0x78c0ed4109835a 0x88c5c0418d83de 0x2b741ef81748387 0x65c4e841758a36) (w 0x19142ae808483f3 0x246c01740858956 0x8fe08186aa8423 0x91e22d82a10ab9))) (q (q (w 0x1d0a0c2c185005d 0xf429f424d9546 0x32c1bb425f845e 0x8161028bfc8503) (w 0xa6611d8a210a71 0xecc198816b0e0d 0xabe06680b88537 0x15dc51e829b0d22)) (q (w 0x14fc0fd429b8686 0x9442dc829b147e 0x195c51f41fb947a 0x15dc51e81fb0306) (w 0x59411b41fb8686 0x23c376816b0196 0x15dc0e883b30662 0x7dc1a086330686))))) (q (q (q (q (w 0x6000810682d7 0x1a1c350850102d2 0x23b40e881f702d6 0x7ec12983430b26) (w 0x9c4149816e820f 0x6945b7826b098a 0x154c29f81ff0402 0x5ae57982510b72)) (q (w 0x9ac08d81a51541 0x20dc0b5828f0572 0x28fc57983770182 0xd0431981fb020e) (w 0x60c05c8690820f 0x117c0668af30173 0x5be51e832902d7 0x15dc19880c105c5))) (q (q (w 0x22bc00041fb8686 0x1a84348850102d2 0x7dc0c181fb0d0e 0xd0c2c988ed020e) (w 0x5bc12983330b96 0x41e1b483ce8003 0x1a0c0b4834d0222 0x23b42bb86ed1786)) (q (w 0x262a11bc3430b26 0xa2c0a386d908f6 0xe6c11b83b30d0e 0x28fc5798377100e) (w 0x23b431985410002 0x601083430682 0x15a424e82850581 0xb7411581c7011a)))) (q (q (q (w 0x5c401781410036 0xccc32681830662 0x18cc2a0833f10ca 0x13c1a185770682) (w 0x83c099809d0532 0x250c29c84ff022e 0x41d481d10476 0x67c1d683b10006)) (q (w 0x13e06680b88037 0x13c34782990d11 0x41d4801b0d26 0x1b243fa80228037) (w 0xdac27081690696 0x1441a1859311da 0x15041a185770c22 0xec457983410c66))) (q (q (w 0x14e2011c01b075a 0xcc204ec8370b56 0x67a05cc3430aee 0x8c05c80c1013a) (w 0x1a6a000c0010752 0x1a3c060802f01e2 0x1a3432b837708f6 0x2bcc1a185770002)) (q (w 0x4cc10740018036 0xea411d8299036e 0xdac0b482e08037 0xeb405486ed100e) (w 0x14a451e40238766 0xdac531850104e2 0xf5c01186a115ba 0xea401080ff0806)))))) (q (q (q (q (q (w 0x15041a1859311da 0x8e00083410c66 0x273a05cc171097d 0xe24122804d15c6) (w 0xf5c07f80b90306 0x276208bc2510b72 0x6e01181830036 0xaca099c0c1097d)) (q (w 0x4cc137826b072e 0x6c02682f3034a 0x100c1eb8105022e 0x8c1d4802101fe) (w 0x6e00080ad0152 0x1b6427482db05e9 0x11ec07a86850d36 0x1a4c1b586ff12f6))) (q (q (w 0x23b42c980230036 0x3fc20183d70686 0x61d480210002 0xcc5ea889503f5) (w 0x6e0c180030a92 0x56c046849509e9 0xc6c03281c70efa 0xa042bb80c1005e)) (q (w 0x6c51f834306ee 0x1db4376808f02de 0x41d983b1075a 0xc16f80328037) (w 0x53c26140238306 0x6c00083a900cb 0x1cb4023872a811b 0xea41f7845f022f)))) (q (q (q (w 0x117c53a820a8267 0x86400b81330806 0x1cb2099c0210752 0x4dc1a78587073a) (w 0x19bc0bc87f500de 0x1ca4384802f05e2 0xa043eb86c90e4a 0x4cc1a1825108be)) (q (w 0xeb41d8808f011a 0x272046c01b0002 0x2761bb84c30182 0x6940be4133811e) (w 0x6c099808c82fb 0x8a00dc0010752 0x6c0b786930002 0x14fc1c286908047))) (q (q (w 0xbc0bc80e5026e 0x242446786850182 0x15dc0118a3f15e6 0x5bc1a1825104a6) (w 0x8e00d80010aa6 0x6e00d816b0d1d 0x6c0328af30139 0x6e00083a90046)) (q (w 0x5a41b282e10695 0x694476859303b6 0xf9417983430d82 0x4040c186bf147e) (w 0x43b686ed049a 0x8407f840307ae 0xecc05680a90752 0x2402011c01b075a))))) (q (q (q (q (w 0x24bc531808d8ec2 0x101408b83031762 0xf5c00b801f0432 0xd0430e80210806) (w 0xd0c2c988ed02d2 0x40626484c2813b 0x100c01981b309d1 0x194010801b01fe)) (q (w 0x20741d480010046 0x5f41a5416b8aa6 0x111c39d89e9085a 0x4dc080824b02d6) (w 0xcfc2dc88650402 0x2a408282f304a2 0x8c032804d015a 0x8e00d83a90002))) (q (q (w 0x192428686170825 0x1524019803117aa 0x1a4c00081830006 0xd0c2c985eb147a) (w 0x1a5434386a1075e 0x3fc20183d70046 0x2a600d83a90042 0x1a743428a2709d1)) (q (w 0x2fdc2028bb11282 0x100c0008017003e 0x1a4c1d4802101fe 0xd0430e83430b26) (w 0x1462056c0230036 0x18f40ed802f01fa 0xf9417982ef034a 0x28f400080330a7e)))) (q (q (q (w 0xebc1a185930bd6 0x100c1eb86950d0e 0x28fc1d4802101fe 0x20a4178834b06ca) (w 0x2bcc00d86a1015a 0xae207ec0230152 0x32610a85210192 0x69426d86c103b5)) (q (w 0xd9407e80c905e6 0x2b441482f10696 0x19340548a3f15e6 0xf5c00086a10666) (w 0x8400d80ff0806 0x13a2054c0230752 0x128c2f5868505ee 0x3fc20183d70002))) (q (q (w 0x1a541d480210036 0xd0c2c986930d0e 0x2ec434e40ad8046 0x7c10c869b080a) (w 0x6c07f8403002e 0x405483a90042 0x6e01183410c3a 0xd2c1b284150985)) (q (w 0x2bcc00d869905e2 0x2a4056868f00ca 0x61d480010046 0x2d200dc3c7005d) (w 0x88c011c343039e 0x2a6078802e80cb 0x2b604780010b11 0x1cea064c3f10eed)))))))) (q (q (q (q (q (q (w 0x13b438a40f189da 0xe943df8ba481fb 0xd0c19988ed0b96 0xe42080c22f0002) (w 0xcc001810107ee 0x5c0c180f1045e 0x5c00080fd0002 0x103c00b80c9011e)) (q (w 0x32207ec001015a 0x244056801700ca 0x562048c00101fa 0x3f6000824d0306) (w 0x42c480a7113d 0x13b458040a781fa 0x40604780fd81e2 0x24405380170306))) (q (q (w 0x19402641598002 0x3240ac8af302d7 0x404880a7002e 0xbc0c783068123) (w 0x1cc2053c2790872 0x1c7420780a705be 0x7142778250814f 0x29c10a87890e62)) (q (w 0x1d0c047871d0006 0x13bc39840a78086 0xbcc0298251034a 0x1d0c12680a71086) (w 0x24404780c9015a 0xa540a440a78002 0x5220acc1130572 0xe8c1b28159031a)))) (q (q (q (w 0xd0c2bb88ed1786 0x32404780a70306 0x3c2053c0ad0002 0x1602064c22f04be) (w 0xe0c1b280770826 0x13fc05783a303c2 0x117c140858511da 0x10c06e8343066a)) (q (w 0x1dc011805080ef 0x10c00080a70192 0x29a021c091015a 0x402180fd04be) (w 0x246082803c80ef 0x1dc04880230099 0x29c056804301fa 0xc457840438002))) (q (q (w 0x2bcc28f87bf04e2 0x10a018c3330b96 0xfe41bb4043811e 0x2b4032807780a2) (w 0x60c5798001014e 0x60c579816b0086 0x405680a70086 0xd7413a85a68087)) (q (w 0x71434780cd0862 0x8b4113820f034a 0x2243508695042a 0x5a032c04315e6) (w 0x24627686990b12 0xa2410781a50135 0x10c35080010102 0x1a4c03280308137))))) (q (q (q (q (w 0x26c01980f90086 0x2440448af30006 0x10c348846d0002 0x457980908063) (w 0xc602180310306 0x10c018847b0d35 0x117c205817680cb 0xd0430e805709da)) (q (w 0x274c2864091863a 0x2bcc001804f0d1e 0x63c01780910112 0x71c03780490c12) (w 0x154c019831d00ae 0x1a4c34386950002 0x194348869b0d42 0x1a3a048c0310086))) (q (q (w 0x26e20981db082e 0x2c74160885b0d39 0xcd412d82a1088e 0x8434880010aa6) (w 0x244199864d0c7e 0xc402186a10d36 0x1a3429f82f28063 0xd940ed809b034a)) (q (w 0x19434880010746 0xd042e0834311da 0x3e401884ff0086 0x39434240318122) (w 0xddc34780c1018a 0x2bcc032804308be 0x1a22048c0310306 0x270415c836509ee)))) (q (q (q (w 0xd0c01188ed042a 0x19434686a10002 0x2bcc04880ff0086 0xc32011c0310306) (w 0x524192814f00e2 0x14401940318aa6 0x8c14b84c28087 0x152416882de80cb)) (q (w 0x196056806480e3 0x10d410e81b505e5 0x15dc2e585b902e2 0xd0c199825106ee) (w 0x24c2048c043011e 0x10541f583f300f6 0x74401980910266 0x130c03280ad0046))) (q (q (w 0x4dc1004065815a 0x2124543407b870a 0x13b4432808903ca 0x8c11d8001067e) (w 0x79c1f583108123 0x13dc03a81db0a72 0xe8c1b28415031a 0x6ec579833f0db6)) (q (w 0x8c00081490062 0x1d605680650063 0x1d403280010201 0x91427b865480cb) (w 0x2ca422240758992 0x26e2a9840502fa 0xe8c1b280750291 0x2bcc000833f0db6)))))) (q (q (q (q (w 0x8c05680650306 0xd9403a84c2814f 0x2b419f86db10ba 0x60c05380010046) (w 0x13c4261406580ca 0x8143f5407588ba 0xc027868f005e 0x8c2c4808915e6)) (q (w 0x404086990d26 0xf644bb404f80ca 0x164c5da83d50f0e 0x13c04a80f511da) (w 0x41b585890686 0x13e03286870d2a 0x2ec423a8bab0d39 0x187403786090816))) (q (q (w 0x1a1c011834100ae 0x1a6c18e84290042 0xc4032804f002e 0x2443444031809e) (w 0x1a6417884ed15e6 0xc603280010062 0x26c5d880750d39 0x23b430e85b91382)) (q (w 0xd04128869b05d6 0x13c00b830f0686 0x1a3457984ed0d32 0x8c03280310306) (w 0x4d427140018002 0x26a404c83148047 0xe1410a88130972 0xc60a080010aa6)))) (q (q (q (w 0x168a011c1410045 0x88409e804f80c2 0x16e40d68ae30406 0x344045406584a2) (w 0xb34051848e80eb 0x1d7c213408b8026 0x22a048c0010aa6 0x2a52045c5530012)) (q (w 0x26e000875b0ebe 0x90429d88491285 0x4743e040a78002 0xa2056c3410c66) (w 0xc601782510062 0xa9c24781670135 0xcac1d48319014e 0x1f5c2a9836b0102))) (q (w 0x177c19f88650b26 0x67c1a188ed05e2 0xcfc43282f505ba 0xb641a086330a82) (w 0x4dc02f0062 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1826968),(1,14966775943),(3,1474695),(5,16107331696),(6,15772410036),(8,1474707),(10,13087408262),(11,15772475506),(12,105563586183201),(13,129208052883643),(14,129204898619527),(15,1040455773703610482),(16,1827025),(17,1071983717189542038),(19,6491148534273734228535673084108832),(20,127005874872384),(21,66497856892333821558685842),(22,940931153109909556066077073440),(23,174),(24,1040454121750945824),(25,122608432676978),(26,990910677492433040),(27,1116998272919142457),(28,1824024376250146892),(29,4888612898608874596651465681551505),(30,15503646784),(32,100617462112370),(33,1004408282234634294),(34,58638805916562366233976973),(35,8228220722362553606251),(36,117270269065080567744446496),(37,999917877552455825),(38,12214255649),(39,19797393426),(40,12215099446),(41,292766415063351321),(43,4966318099),(45,74962034730069013874352183),(47,1040432681274695731),(48,27179368466),(50,299616249887777480767975899154),(52,102816485367922),(55,27447803922),(56,842273746169413746),(57,7785513052),(58,102816485187731),(59,100059182268438),(61,8783050953143073149600597297856534),(63,58638805916562366166868105),(64,7718363224),(65,7785553997),(66,41210915914936517314555475727823069206),(67,12483518599),(69,1058470172212879498),(70,8633553653691337736226),(72,8228121655819296432266),(73,213858702868503),(77,1058468520260427808),(78,41376907157610496458447153184043884578),(79,9150666053128802877545),(80,1022419930287652978),(81,94018043199622),(84,15772115098),(86,72544183289034427643879536),(88,59379802447931),(90,63473070155292609173970966),(91,55616491349509745386061958),(92,864793390754791488),(95,931034281038656337069954883672),(99,1630366294610894951),(103,14021083914121372983325),(106,12550832284),(107,544751652587908354480348020884),(108,129205704024239),(109,9150422813657874776121),(111,1080985969245421601),(112,277331515939561726011110653986),(113,1071962825998852256),(114,869297542957056114),(116,136901345615986),(117,8117288054694178029595),(119,1080964527627829306),(120,1035933473317584918),(126,8486367048603638439958),(131,7018228754280543187615870945083410),(132,58336574272455841167917078),(133,106115020071065),(135,93702598165047054264844328),(138,128658296430694),(139,594281949245650724417591722042),(142,8855274924974552252467),(147,1837523629186318408),(148,107213860454534),(149,1117016964818419826),(150,1058468519791157387),(151,14905419600110310195234),(152,1117024659453141020),(156,11437526317883373985814),(157,124258908258418),(162,2213875032562933694490),(163,8121114722),(164,15503974580),(165,1974511),(166,126456052375686),(168,1612345298024603689),(171,66528171884636),(175,74055303674590706443673714),(176,163834346438699),(178,16322417255883434493132818),(180,23222468627),(182,3689583026114474033170),(184,105565599039515),(186,702628070041722940),(188,130870426092171431447363606),(191,202317723664461),(192,105563317993505),(193,1581239),(194,11812552870),(195,1071952929722081323),(198,115461137539186),(202,33853612532238480413360162),(207,14966751347),(208,172627688120370),(213,247607655078608315573086732320),(216,11289668611578937106450),(218,513442246847520795),(220,11585073224685896048666),(222,107215269855265),(223,134155586650226),(224,7584178218),(225,4464621029226359218201),(226,102816619585650),(227,26105626642),(228,102816350888050),(229,837769598330101906),(230,819754100241612915),(235,63144820470472317848695823777910980642),(236,7018013338810617847984440914403350),(237,134154512908402),(239,72846562281866276380082321),(246,36573695793023825802969106),(248,1117025214444388545),(252,7121262963802745479302),(254,14832001050),(259,9187478457788816138385),(260,7158178972145177116786),(264,16174629009),(276,3691249690),(280,136904365998194),(281,343),(282,614054529363309102598229131288),(286,1080994768225059020),(287,837755296960430113),(291,34759015656392787813941270),(292,1441187618644951072),(294,1116998270905679905),(296,432),(299,1085496168560591049),(300,6751801097942783492122),(301,1693419988130267224),(307,113652235457531251960594505),(310,58639839069350577686233202),(317,1121515066619011186),(318,19940712114008344683219228701697114146),(319,1693419988130267192),(325,27179368475),(326,85771571519547),(334,63228496027733),(335,842266599142613106),(337,105565599793213),(338,299613227610234533879222730786),(339,7018540703383969845597762994061330),(340,1441187618913452064),(341,208914457788476),(342,1657386792527921200),(343,100609676501024),(344,1080993118353612970),(346,284757040333755787418626441234),(351,869295894964731965),(352,208914994790460),(353,9187564038276364107933),(354,134155586969714),(355,1414166021082071069),(356,208914994659388),(361,7626485627525553365354138858487842),(362,136905641074802),(364,15436898419),(366,24026857507),(370,1017928977057505394),(371,188030649950359),(372,116561924391106),(375,1117016966630621298),(377,30790016974870),(378,1058472371235479654),(380,1657386792527667271),(382,837769596718956598),(385,72543223860144624026181650),(386,2170465433734650055646644197867538),(388,3689727158896816308242),(389,136903225057395),(391,5906153527),(393,203417369329699),(397,10552596058890377289760),(400,999901933895573618),(401,15705137290),(408,157232310468633),(409,413),(411,11806461178467179749408),(412,828762948695752730),(414,1040455772025577647),(415,420),(416,416),(417,428),(418,15772115115),(419,7180886042),(420,424),(421,5503500310),(427,30225543832837929415491616),(429,1121530461929537689),(436,62870046028475397860245522),(438,8295785334684867015603541810364448),(440,124259646742642),(441,4381515516083909446329330547458193),(442,124259109585010),(443,2147696662),(447,134155586928754),(448,2434171436923259975317096075903008),(451,11806208973589042167833),(454,6899902034917157068915),(455,136355885293748),(458,1474731),(460,517972787932479526),(462,1837530777085706321),(463,62129588371516),(464,53171148233307038469627069818936188953),(467,74962256325246109491986630),(469,8892366596250828931247),(474,1085489568873054241),(478,32989308600349),(482,1121523314298642585),(493,517976086736068650),(496,63779392733266),(500,9003087574945777442930),(502,792356587177400502835592642592),(506,119310703411353),(516,106664708956306),(517,194621209362531),(518,194621209395299),(519,16644595826),(522,1121511768487010418),(528,116562259886225),(529,8892330563606056435906),(533,12550856883),(536,32989308665882),(539,114860718492224520297209882),(543,35738154827808),(544,102816619511962),(545,124256760512626),(550,9187559539074112315507),(555,32989308600346),(556,8338757084265414074482),(557,517946946456313882),(559,3959685142),(561,9150602976892342558834),(562,136355549880550),(563,74960300722629581623836786),(564,124255217016946),(565,4685689757393953241241532473016346),(567,1121499123834773639),(568,96723215973969593341706272),(569,103366643630194),(573,942187),(574,851280397144834163),(575,8781519477730228699311),(578,70730646814484620961644594),(579,24295325731),(580,6174687258),(581,999920076575678609),(591,277331515939561726010775109666),(592,107214867447922),(594,75264487744115471537471603),(596,824258247879999602),(602,876629),(607,7718273050),(609,1474674),(610,35737886392352),(611,9187478462186862674077),(614,1441187618846343197),(615,124257364779122),(620,999905780441489553),(624,32439284269081),(628,121509458231453),(630,6912933910),(634,7248633898),(635,115461405974642),(636,7181492304),(637,134155587002482),(647,6899902032168378056819),(648,9187550511533959545007),(650,100065222066202),(651,1053947873639006234),(652,136355885252788),(654,136904365744242),(655,35738154893344),(657,1711431637659377756),(662,792356587177400500631468638240),(664,869297544567668850),(665,869297544567799922),(672,24831221861),(675,19940732411275647949252554162543403042),(676,124257364795506),(678,109416273042152204259557418),(679,1085489569007378585),(680,1693419988063158328),(683,208923651702844),(684,8634112156672665083962),(685,522479686363349018),(687,7627097171416228316220263823319101),(688,106115422716057),(690,1053942375611023402),(691,9187478462186862944413),(692,14315123789751604543522),(693,2312442301262406305528384630046738),(697,3449143),(698,3481969),(699,3514655),(700,3547451),(702,579425458704555253046377447483),(703,136903761772567),(705,106114348982425),(707,132502896558225),(708,7718240278),(709,102816619372694),(710,1121523864255873208),(712,188023401283666),(713,3514715),(715,9187478454487999553681),(717,14794739135668052885538),(718,3187043),(719,3689610052110553276456),(720,9150449853955188408377),(722,9150670557824788332719),(723,3911160132179417456680),(726,1441187618846343216),(728,9150666030035837517881),(730,14966751407),(732,3547447),(734,136903761772659),(736,3416379),(737,8634112154473641828406),(739,72846562281873973028716704),(744,3547457),(757,12765597309552113967138),(762,123616834470152191827386402),(763,954878032988340288),(768,1080944184179867760),(770,1116972981198831736),(773,131957033582792),(782,3416427),(783,544998782333837341),(789,1666398390298755122),(790,9150670558927722954928),(793,3416435),(794,3449203),(798,15705358563),(802,16040878255),(815,3506289),(837,3408064),(851,128653330301021),(865,13872496542763753201752),(876,188024206712854),(879,4464634545524142047297),(887,12766200841383090503706),(888,1121502422638174368),(897,131953946189936),(930,111834013960417611940257874),(943,7158160958848662446218),(962,196819561537571),(963,188024206590022),(964,292766415130460182),(967,157234122457110),(972,126456320278555),(974,594245071879327059109264850984),(975,3481959),(978,544999334170386520),(980,100617260548153),(981,170428060852274),(982,103916332589212),(984,3547423),(990,8855301932278463569979),(991,1441187618846343200),(993,8781695141206178521223),(1000,252231819058216986),(1001,3481935),(1003,3514703),(1011,190223230001211),(1012,16175128798),(1013,1040432131183337622),(1014,3416445),(1016,1121496924475826326),(1018,3689727158347127603218),(1021,1053947876390813729),(1023,1085473625686343855),(1025,8892402627245193420945),(1026,3416411),(1030,450405597570465826),(1031,1044962120432017583),(1034,35737349390365),(1038,130857387450534),(1046,1958123),(1055,9150639008432972570679),(1062,1071985919098314891),(1066,3481963),(1070,1540357528612438098),(1074,3449191),(1081,8634112159971199967296),(1084,9187577558973267247304),(1088,106115020226720),(1094,122060287877280),(1095,1117014767137194136),(1097,122060556279968),(1101,100617461899411),(1103,66528171720760),(1111,1441218405574549536),(1112,1630365194696540234),(1113,14020966698481915174944),(1117,63779258589276),(1119,74962256253171468594249872),(1125,1288061931168702486),(1127,157233854021658),(1128,1396217593001820182),(1135,1630366294208208938),(1141,102816485294234),(1142,3514711),(1154,105563586428961),(1156,157233854021661),(1158,13208413754460270772294),(1161,75263823598273473931378833),(1167,4280153591239116816464),(1174,4169414566256264708130),(1175,190221686227003),(1176,14564352146),(1184,23220543517),(1189,869297544567718041),(1190,477437642238345234),(1193,35738087718944),(1195,74961592165876818852839457),(1201,9187559539076260044984),(1213,23220338717),(1215,122105197422659802929365026),(1222,1630361895557636173),(1226,136355885252797),(1231,1474704),(1244,136904768413849),(1246,131953878499355),(1248,188022394601527),(1264,1040432681274720431),(1268,126456722677824),(1272,14832787602),(1278,1058470169796796554),(1295,1630365194696343594),(1303,190222693007386),(1304,136355549880537),(1309,136905573720217),(1310,1116994972370542650),(1314,131955691233424),(1316,15503966383),(1318,15772401839),(1324,65288783476248604570755208),(1325,74961998034774437586477204),(1326,129204428857483),(1330,16175055023),(1338,102265387196474),(1341,1121499123834839191),(1343,16174817457),(1352,15436513382),(1353,16174686353),(1362,105563586494497),(1363,1859764),(1372,1116992770998689846),(1375,61057653792573687728021558),(1383,1540297600731914262),(1384,136903225057464),(1386,106115221545105),(1390,66528171753532),(1396,15704948842),(1400,102264782405655),(1401,12215058455),(1403,3473521),(1404,170428060852262),(1408,1035911484024561697),(1409,544971292731113504),(1410,869298093920878737),(1416,1441187618913386528),(1419,136905573728409),(1420,62129588420650),(1422,63779258589244),(1433,12483526683),(1439,106115490029721),(1440,13872496542763753201720),(1447,136905573802137),(1448,127005875363883),(1452,101167352037399),(1455,65288746582760457151651976),(1457,9150404801458388541468),(1459,8781690634856765448326),(1461,15973351590),(1462,15973351463),(1468,23220609053),(1473,131951865233435),(1480,102266795638811),(1484,1612355194636263522),(1491,16107602032),(1494,8486524694388450672815),(1496,199019188805730),(1504,131956831289415),(1507,190223229730842),(1509,9150666051479267631279),(1514,1022419930287661190),(1521,7158178969948368552070),(1534,7158178974346951868550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576200 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x59c045875f033d 0x1caa045c0010562 0x145a053c47b055e 0x162c04d80a702e2) (w 0x45400086d90112 0xc41a188ed0136 0xccc2e580268063 0x1c5a013c3410b82)) (q (w 0x2de4354409b88f6 0xd341e740a780a2 0xdac0b4834b06d2 0x2ccc013810d0d92) (w 0x25c467831b02e2 0x84000846d014e 0x18cc2a0859311da 0xd0c2bb802f0682))) (q (q (w 0x43408340a78062 0x5a41a586b9069a 0xdac484848708f6 0x164c47680210002) (w 0xd0431985410c3a 0x26c1a18577012e 0x100a018c031014e 0xd2c1d480f503fa)) (q (w 0xd0c47680ff0f0e 0xec341409b86d6 0x11740a380990d7e 0x203c40e84050e8a) (w 0x42a98141067a 0xdac4bd83410c66 0x26c17583430b26 0xee018802f0042)))) (q (q (q (w 0xec17a82f10135 0x24201dc0210062 0xeda048c19b025a 0x14142c481c70be2) (w 0x13ac27280890246 0x22c2028745028e 0xd043198001014a 0x26c176802f06d6)) (q (w 0x164c476802102d2 0xee01d80310686 0xbb415a80f7178d 0x23b4243816905e2) (w 0xd0430e83430b26 0xd04319854106d6 0x84018809b0076 0x23b436c82b48077))) (q (q (w 0xc4c2c482fb0686 0x32c1a0863306d6 0x100c1eb84bf079e 0xdac04d85890752) (w 0x25c1a1859301fe 0x18cc2a0803b009a 0xc601080310682 0xee2a9800316cd)) (q (w 0x4642a9819901c5 0xdac30f408b8002 0x2d3c09886830cde 0x220459f819703e6) (w 0xc404580010232 0x26e46786ee8117 0xc4000810b0115 0x67a045c02f033e))))) (q (q (q (q (w 0x408c808b1296 0x10410640318062 0xc400081410472 0x154c2dc807a8117) (w 0x29613c838080f7 0xc4000810b0985 0xc405084ce814f 0x1d4498827a815f)) (q (w 0x1d60188001082a 0x133c03482931759 0x154c40140c98062 0x3745538bca81bb) (w 0x38e58e867c81bb 0x52207ac54704f9 0x117c2d041018116 0x9441bb817100f6))) (q (q (w 0x1ee0188043012e 0x6d2080c02f0202 0x233c3d581d504aa 0x1fb42bb85b90592) (w 0x13fc345834304a2 0x10c2c68535042a 0xb4417483c508c2 0xf5c00f83e507ce)) (q (w 0x8408083c30806 0x40188033021a 0x19c4157866e803f 0x2fc01c86068203) (w 0x24340bf8405081a 0x1ca407782f10892 0x2fe01887250e62 0x117c04484a90019)))) (q (q (q (w 0x21940808091017e 0xcfc47686290c7e 0x7c00083430666 0xbc2368031081e) (w 0xc402085b4801b 0x409584588123 0x24401740bf8062 0x7c006863d017e)) (q (w 0x3403d802e801b 0x7e07484c2801b 0x3600680010062 0xc459988cf05f9) (w 0x340c183430aee 0x1c2006c00d014e 0x130a001c0310006 0x25c1bb80c1015e))) (q (q (w 0xcc00680030086 0xc426140718062 0x1d603a84c280f7 0x403880a70ac1) (w 0x22c06e400d801a 0x1fac059840280e3 0x10dc0d283d713c2 0x115c21888050fda)) (q (w 0x19f406682790d16 0x8400080710cde 0xf4018801701fe 0x9040af403d801a) (w 0xec01e8a3b1372 0x2da01dc0310002 0x3cc0438067007e 0x13dc0c680ed0056)))))) (q (q (q (q (q (w 0xea41fa83a306ca 0x3fc01080310806 0xae000807d001a 0x2c402d841d03ad) (w 0x5a408b830304f2 0x3fc0108031090e 0x9442e8834311da 0x11c39e403d801a)) (q (w 0x95c0b4803d0606 0xf5c1f584e905ee 0x5c01980ff0042 0x1fb430e88050942) (w 0x10c1a188ed0d16 0x35a01ec00d0062 0x76c0e5806300da 0xea41c783a306ca))) (q (q (w 0x3fc01084030056 0x3401884a10066 0x23b404b803d007f 0xf601880430686) (w 0x13a417b84870139 0x187401e83c30806 0x402184a10d16 0xcc00680ff0042)) (q (w 0xaa01ec031002e 0xc400084a90112 0xf401d802e8057 0x13fc24880728077) (w 0x27c452d81db09a2 0x8e444d804100fa 0xc400085530986 0xf5c00680ff0042)))) (q (q (q (w 0x940d18a5c807b 0x3fc000875f16be 0x1ec0188033001a 0xcc1f584e9007a) (w 0xf601d8031081e 0xcc01e802b0985 0xd0c4768031081e 0x19ec5cc86828057)) (q (w 0xac017403d8cfe 0xf9428c84fa8057 0xe3c16240478062 0x2fc02080470806) (w 0x3407f80210062 0x104015863c8083 0xae01d80310066 0x10601b85ad0cdd))) (q (q (w 0x10439b85eb0e3d 0x1a2c402818f0336 0xb7401582510ba2 0xf5c01d833f10ca) (w 0xcc20784e905ee 0x7bc27d40418062 0x10426b83ab14b6 0x3407f80210aa6)) (q (w 0xcc000807d0076 0xb9c0c640418062 0x941b98a59062e 0x8f42328405007a) (w 0x42a9807d0082 0x23b400680ff0042 0xec19f88650686 0x103c27483e707d6))))) (q (q (q (q (w 0xc426180310066 0x1ddc10f80b4804b 0x217407884ed06ca 0xbc01284030752) (w 0xd0c47680ff0042 0xac02180970076 0x2ea012c00d0062 0x7bc177844300d6)) (q (w 0xfac1f281e903ea 0x18f401f84fb008e 0xac0218097004a 0x3fc000834311da) (w 0xec0188033001a 0x7e0188001003e 0x161c01b81d90d05 0x2845ea8143069a))) (q (q (w 0xc3c4e0836505de 0x13a420183a90776 0x3fc010800104ae 0x5c207809704a6) (w 0xd0c476868b100a 0xcc00f80030086 0x232012c00d0062 0x3dc1e883d3145e)) (q (w 0x18744028017090e 0xbdc00680310d16 0xc401983d709d2 0x28c43e18bd48057) (w 0xf041d380310142 0xc3c17585530002 0x9401584030752 0x10c20780ff0042)))) (q (q (q (w 0xc4019801f0006 0x130a001c02f001a 0x7c01880330192 0xcc03a802f0006) (w 0x1992001c01f0062 0x13dc56a836512f6 0xbc2618b3f0486 0xd0c2c980310002)) (q (w 0x29c00140018006 0x22401140018002 0x3600087e88007 0x2932001c00306ed) (w 0x4532401f8002 0x2242354021805e 0x68410a805e8047 0x1e3c2c785c10f12))) (q (q (w 0x8e06682790046 0x9639885a1113d 0xa011c023005d 0x334001402b8962) (w 0xae015802e8007 0xe01784b10005 0x9cc0c980930ad1 0x10c41ab845f04ea)) (q (w 0x1bb438e8781035a 0x2f2a018c0cd0eda 0x59401784e7080a 0x3ec01580cb03ee) (w 0x18cc0158501115e 0x1cc4128868b0ba2 0x8e011800d0d92 0x20c019c039025d))))))) (q (q (q (q (q (q (w 0x64c01285010506 0x1cb4581851f0322 0x1b2439887090b42 0x4743e840258e4a) (w 0x9406687190b62 0x5d201dc00d0046 0xec13c845b00a2 0x8c01280cd0062)) (q (w 0xc241a54023801a 0x10143a2829d0112 0x5a44a640259796 0x23b42c9847b028e) (w 0xc636487310686 0x23b40b48025005d 0xc9c34586330626 0xdac1a1859307aa))) (q (q (w 0x18cc2a080cd097e 0x10a4018800d0d16 0xc40668246804b 0x10a4012804d012e) (w 0x25c38540238046 0x1c7c0b8845f0056 0x13404b8064804b 0x23b42c981690052)) (q (w 0x1c7c36684290686 0x8e0118743004a 0xac22f80970e31 0xa6006872d137a) (w 0x1cc2018c0011491 0x17d402440038006 0x22bc20586090b3a 0x1c94395831d1162)))) (q (q (q (w 0x10a40158487019a 0x187400b82510ba2 0x8c014868b0006 0x15ac027810e8007) (w 0xc740c8819300ae 0x16843958b03066e 0x174439287310e12 0x187424382510b72)) (q (w 0x25c38b402b8d16 0x18242058bb08077 0xc7402b803d80de 0x121c015845f0076) (w 0x5c001868b0c3a 0xe01184290052 0xa620d841d0559 0x1a3a001c0030049))) (q (q (w 0x64391866f09b2 0x400181050046 0x9e45a88456804b 0xee00080de8057) (w 0x1d6c12684d90d05 0x94066802a807f 0x8c00b402b805e 0x16b40c384568083)) (q (w 0x9442e884b104f2 0x2be409b802f019a 0x9401d805b043e 0x10412885b9009a) (w 0xe00680030056 0x5a400b803d0e79 0x1a2c47685930c3a 0x1b3401184290686))))) (q (q (q (q (w 0xe001800d0e7e 0x5e0b080610b51 0x155200fc01f005d 0x64c0d540238002) (w 0x1332012c3570322 0x172c0618277028a 0xc4017402b8666 0xf62d2802e8063)) (q (w 0x1b140e980550609 0xac16388cb0e22 0x10fc5b181550186 0xd0c2bb82a30a3e) (w 0x233a020c2510af2 0x10e38f86ad0186 0x11da023c2770779 0x11da024c15d092e))) (q (q (w 0x1a62027c15d02f6 0x1d3400086b70a9e 0x16e2d3804680af 0x4840b981af002d) (w 0x9442bc8047058e 0x9740b98194802f 0x9e41288579019a 0xe1c3df895302aa)) (q (w 0x153c35083330b96 0x1cc44a980170d7e 0x12cc3b686ed0eb6 0x12c337405f8002) (w 0x147c44f82a30752 0x186000872301b6 0xb0411683e301c1 0x1aac28f843f15ba)))) (q (q (q (w 0x1b24030854f0546 0x140432684b30e46 0x172c236805f115e 0x1e12030c0010666) (w 0x15c269849f088e 0x8bc248817b065e 0xb040c78155002e 0x9e44a987bf15ba)) (q (w 0x17c28088af00c2 0xcfc2e5864d10ca 0x11b425980030666 0x8940ca4057894e) (w 0x6e411a405f82aa 0x10435f81f70186 0x13c02f86a10a9e 0x147c0aa85790c3a))) (q (q (w 0x254c20382510d16 0x1ddc398877d04f2 0xc3b686ed0eb6 0x13e00080570966) (w 0x16bc16084970b35 0x8b42a781b10546 0x1c9439180db043e 0x55a02fc0010d92)) (q (w 0xde41528495131a 0x147c44f827f050a 0x22bc273805d00be 0x18fc32686350c3a) (w 0xcfc34583e10b96 0x1ca439585590666 0x127a02ec5010d92 0xf4020405f8dc2)))))) (q (q (q (q (q (w 0x18401e805080c3 0x1244197817b00be 0x55410f82270582 0x147c56e864d031e) (w 0x1404259833312a6 0x15c027805d04f2 0xe84198403d8006 0x172c39886ed0eda)) (q (w 0x13e28f81550666 0x11421883d701d5 0x26403c81a91166 0x181402786a1046a) (w 0x1c74088801d14ba 0x11b400b80270262 0x1a0c017875b0eda 0x63c199864d0b96))) (q (q (w 0x64413c851f02aa 0x5e3c0873112a6 0x49c22582f90859 0x2c741b6898d0a0a) (w 0x1df42498407073e 0x1e7c42a8155002e 0x254c28f85770aea 0x1e0413c865f15ee)) (q (w 0x1db437687770e62 0x126424d8032802f 0x9fc36f88af045a 0xccc22485cb0c7e) (w 0x1b24394872d0f4a 0x96a00ec5010e4a 0x1b7425b812f0072 0x9e0bd841d0ee6)))) (q (q (q (w 0xb4a019c6e5093d 0x1124361878506fa 0x219431f80270066 0x147c1138155067e) (w 0xb040bd8add065e 0x140413c83330c9a 0x1e72013c953002e 0x101c1f0826706f6)) (q (w 0x5ec01384930ee6 0x55411382c1065e 0x2b7431f864d10ca 0xccc19f89530a3e) (w 0x5c00e82790a02 0xc1200bc003007a 0xddc21880550352 0x153c1988690803b))) (q (q (w 0x1c7c39a80cf0d5a 0x15e42c983330c9a 0x41a1857704a2 0x19c2013c01702e2) (w 0x43405d80bd00fe 0x1c7c39a80cf0d5a 0x15e42c983330c9a 0xddc044834304a2)) (q (w 0x5c41bb80ab0d22 0x1e945a083a9042a 0x140439d80270e7e 0x5c199863f0e86) (w 0x6d43d540178006 0x5c38485a1119e 0xe742a7872c802f 0x13b40378a3d004f))))) (q (q (q (q (w 0x1c8c27c84b501f6 0x406586c90e4a 0x1bc01340339666 0x13e41a384b50d56) (w 0x1a3c36487250e46 0xddc04a80010662 0x15dc394872b0066 0x7c00182af0686)) (q (w 0x1cc44578016804f 0x3344678050802f 0x15cc1f680170082 0xd0c19f85cb0aee) (w 0x5e00f80270666 0x9e20f841d0581 0xa1402c81390ad5 0xcfc28f82f30ae6))) (q (q (w 0xe61eb85568067 0xf5c047848b0d21 0x5c439a8671145e 0x164c38f845f0e7a) (w 0x7c01ec0010686 0x5a41534017802e 0x23b43eb808105e2 0x1dda020c3430b26)) (q (w 0x3e436c40458db2 0x13e1a188ed0eee 0x1d3435b84d91601 0xc00b81030cf6) (w 0xb7402080558002 0xcfc31a854110ca 0x1060018017009e 0x203202bc0f7002d)))) (q (q (q (w 0x16607c84ed075e 0x7b42c8405d87aa 0xf741ec805d0792 0xd0c2c988ed02d2) (w 0xf54496834e80bb 0xfc00c405f85e2 0xfe00080170082 0x10041d480f909d9)) (q (w 0x407f83b506c2 0x5c02a80df0083 0x5fc02c40618002 0x11243c283330c52) (w 0x166244833f10ca 0x5c02a803f00ae 0x1e1402b805d00c2 0x15401f80610892))) (q (q (w 0x15e00b833f10ca 0x107c20e855f004d 0x18fc314806100ae 0x15401f83330c9a) (w 0x1cfc02e8058807f 0x1cdc36681710082 0x5c01f873b0e86 0x64c12440038006)) (q (w 0xd4c40640178436 0x2c64370403f86aa 0xd6a020c121024a 0x224c1b1405585aa) (w 0xafa02bc00107fe 0x80412e8059842a 0x62c0c4813702b6 0xcfc2b9809701fe)))))))) (q (q (q (q (q (q (q (w 0x60c02682510af2 0x18604b810880bb 0x4dc22b80590401 0x15cc0c4818b02b6) (w 0x1ffc0174059867e 0x19636c872880c7 0x40ef40678466 0xd9c33b87f480d7)) (q (w 0xbdc1eb8489125e 0x15c066816905ba 0x23b407f888f117e 0xcfc43283430b26) (w 0x70c39840578002 0x1b6394872d0d1e 0x12c57983a908be 0x14408984d90b2e))) (q (q (w 0x1be00080310306 0x1c60c1809700a1 0x1c4039c45f0cdd 0x21402e406f80de) (w 0x65c1b28799042a 0x2174276806d15aa 0x165c02583a9005e 0xd0c476811309b2)) (q (w 0x14403780970062 0x267a02ec0010306 0x2914118406d8216 0x15c066856700c2) (w 0x1bc02e866f00da 0x60c31e80510226 0x15e000801f0062 0x17602b8b330451)))) (q (q (q (w 0x17438b83470d51 0x15c599801f0306 0x18608d851480bb 0xbc56a87ad1609) (w 0x7ac127406d81fe 0x17402b806c80df 0x19f4146866e80bb 0x15e00f805700ba)) (q (w 0x67415e806f0575 0x44c161854f0306 0x164337405d8002 0x16601784ab0332) (w 0x25c02e807301ee 0x15c0c180510226 0x15c0a5806a80bb 0x2ccc0c1851480d7))) (q (q (w 0x130a035c06b00ba 0xaec1d481eb0b12 0xd840ce8401057a 0x13404b80590002) (w 0x2ccc02b818300d6 0x3fc030405780ba 0x60c02e8b3300ae 0x1c8c066822880af)) (q (w 0xbc0fc867480b3 0x2400980a30306 0x100202bc057001e 0x41fd405d8002) (w 0x1ae00083fc80c3 0x108a036c0011119 0x4245406f8002 0x1ce00084c680e3))))) (q (q (q (q (w 0x153a03ac00109b1 0x410340798002 0x1f6000891280f7 0x255a03fc0010b2d) (w 0x42e340818002 0x21600082c28107 0xc82025c0010095 0x41da40878002)) (q (w 0x22e0cb802e8003 0xba046c3a909d9 0x58c017408f827e 0x24e322802e8123) (w 0xba04ac38d005d 0xfa4017409993fa 0x28655f802e813b 0xba053c47f005d))) (q (q (w 0x36401740ab8a22 0x2c65f1802e815f 0x4a2017c26d005d 0xa059c009001e) (w 0x106427340b580ae 0x25c03340b7883e 0x2ee088807e80cf 0x19ba05ec30b0949)) (q (w 0x3fc391823f00fe 0x123205fc0570e3e 0x2ce16882cd0166 0x1ec402b8171119d) (w 0xb7401240c984a2 0x18d40d680b710ca 0x31c39e4025867e 0x94065c73b0e7e)))) (q (q (q (w 0x7c02b83410c3a 0x7c0fb80ad00ce 0xdbc0a9816c804b 0x13ac2838399085a) (w 0x21cc2be89e90092 0x7dc366873b0e7a 0x2dc1a0861d10ca 0x12619f8635035a)) (q (w 0x1d3c3fd807f0cf9 0x15c23d80ad81fe 0xc400f8025016a 0x15c05f8002804b) (w 0x167c18e8478816f 0x5c1a0861d0926 0xa1414183330b96 0x1b2405a851b0702))) (q (q (w 0x1cac012872d0e4a 0x2dc02b871f003e 0x9443d88042816f 0x12c338404380ae) (w 0x2d439a83c30086 0x138405b404380ae 0x10e02180570d22 0x1d401a83d70059)) (q (w 0x292016c3c3021a 0x1ae435d86b30d46 0x7dc02c802b005a 0x146c02180b7004a) (w 0xccc32685cb016a 0x1a1c052402b803e 0x14c013869b0d3a 0xccc326802b04f2)))))) (q (q (q (q (q (w 0x2dc02180b50a36 0x17da015c01f004a 0x1cd4039807f148a 0x15fc179402d81fe) (w 0xf5c0ee81a700d6 0x9c1558b1d01ea 0xb405682790926 0x2d428d803b0082)) (q (w 0x15c00c868b0fda 0x3fc05b802503ee 0x2daa012c01f0056 0x140424240279526) (w 0x12438f402b8e86 0x212016c01f00ae 0x9415482a314ea 0xee39183330b96))) (q (q (w 0xb412885790341 0x1c7a016c067035a 0xee02b80030076 0x154151803900dd) (w 0x1a3c03c83c3162e 0xc01d8215043a 0x1c8c199864d005a 0xe601280570e3e)) (q (w 0x51201dc0570079 0x172c13c87bf019a 0xe601c80c90666 0x24000814d004d) (w 0x15c00c80b5010a 0xe407f802d03ee 0x20a013c0250296 0xb60a583611526)))) (q (q (q (w 0x36013800d0049 0x16a00ec1510039 0x147c0b9819303a6 0x9dc023843f0862) (w 0x101c00e40258186 0x30c26682770f3e 0x1aa41a485cb004a 0x1c4402887150666)) (q (w 0x15c38587090d8a 0x11343f8401d801a 0x1940448af10482 0x1a42013c34311da) (w 0x2e419883d700e2 0xe602b873502e2 0x182c19889b90d25 0x96201ec2d7019a))) (q (q (w 0xf405d80cd0546 0xf612887b100ae 0x9443d8801d0072 0x1f9c33e4039816a) (w 0xe41a18593003e 0x7605a801d004e 0x19fc12c80bb0f79 0x1d4c39f872d137a)) (q (w 0x3402b801d0e32 0xd1c012401d816a 0x1c640288b910d52 0x15c38587090e22) (w 0xd4c02f4025801a 0x2ec18e84f91666 0x1b2439287230e56 0xd0c2c983490fa6))))) (q (q (q (q (w 0x9601e8024804f 0x2d400f803b004e 0x10433b80a4804f 0xec013866f0cfa) (w 0x7405a801f0a36 0x1cb4012867e804f 0x15c05a80270e7e 0x7c0528770804b)) (q (w 0x1b743ae80030a36 0x943b9873b0e52 0x76018801d00ae 0x28ec038839300f9) (w 0x9603f8aa50786 0x2914568806d05d1 0x60403983c30482 0x2d407f8057120a))) (q (q (w 0x94006801d009a 0x13405a80ff00ae 0x2ca012c00d003a 0x156c48f874f0922) (w 0x13fc223835107ae 0x28ec4dc805d00d6 0x6f400180cd0786 0x7402680ff00ae)) (q (w 0x943a98723001a 0x1b6434c40038042 0x761298002801b 0x1dda012c0a90005) (w 0x20fc2a8402787b6 0x18fc38b877d013e 0x1a400140398666 0xf614780028077)))) (q (q (q (w 0xa020c2930005 0x8240014043868a 0x1261328002808f 0xa029c0d30005) (w 0x34400140558522 0x166134800280af 0xa02dc26b0005 0x714001405f84de)) (q (w 0x19e048800280cb 0xa034c1c90005 0x98c001406d84c2 0x1c6172800280df) (w 0xa039c29f0005 0x264001407d812a 0x20e215800280ff 0xa042c4410005))) (q (q (w 0x29c00140918142 0x2662318002812b 0xa04fc4670005 0x35400140a188e6) (w 0x29e3818002814b 0xa054ca7b0005 0x14c400140ad8a1e 0x2d629980028167)) (q (w 0xa00dc01b0005 0x1bc400140b78a92 0x2ee47580028173 0xa057c0af0005) (w 0x39400140b18162 0xbe0178002817f 0xa061cbfd0005 0x740bc40c988de))))))) (q (q (q (q (q (q (w 0xe0438002819b 0x233c04b801d0065 0x1cfc3b987810b62 0x1ec438c86e50eca) (w 0x924015401d84a2 0xccc2e58185031e 0x170c55c84e48057 0x21e13880588067)) (q (w 0x272067c3db0e29 0x1dca036c06d132a 0x213403f409d91be 0x1f403f40d1905a) (w 0x18b203ec2d901a2 0x3460c7807f8296 0x29fc055809500c5 0x32405840638296))) (q (q (w 0xddc060805e812b 0x1a054c0890152 0x26540df4007807a 0x2ae2a6873c807b) (w 0x215433e80c70cf5 0x2b3c00640c98692 0x4c404b8583008a 0x26c1b580c50066)) (q (w 0xd0c2c988ed0aee 0x36012833f0c6a 0x2c00681c10071 0x36058802502b6) (w 0x63c54980370491 0x340f880ab00fe 0x215419985cb02b6 0xada006c0250692)))) (q (q (q (w 0xce23e81cd03c6 0x14019800700b5 0x19f4064809c800f 0xd2442a80070116) (w 0x272003c02502b6 0x1c01c84f50926 0x941a4885502b6 0x1e440a8b62800f)) (q (w 0xccc2e584710492 0x3441a488550156 0x56c006800703e2 0x2ec0084007804a) (w 0x1e003800d815a 0xe52008c0910ac9 0x287a012c0070166 0x25c467834b079a))) (q (q (w 0xd2442a83430aee 0x1aa41438b108067 0x7201bc70b00a2 0xccc2e5852d0066) (w 0xe604b80cc8067 0xe2022c37500d9 0x2c022801116da 0x56c01780470162)) (q (w 0x4603380430646 0x18f4221803b0729 0x1c00880050086 0x1602182510c7a) (w 0x2c44262821712fd 0x47c4f4828b002e 0x233c01c80330052 0x140c78037003a))))) (q (q (q (q (w 0x9442e586290aee 0x1c01283330686 0x16010804302b6 0x14438b89410d51) (w 0x2ec03984088023 0x16003800500be 0x1e38b80cf0e31 0x164c2bb88cf0021)) (q (w 0xf402c40178686 0x30400f8016803b 0x12fa002c005004b 0xea403583d701ee) (w 0x13407f80970b12 0xb40004029800a 0x2fc052400181fe 0xea407e402d8166))) (q (q (w 0xd2017c04b00ea 0xbc040867b011a 0x6402680ff012e 0xa4002802d0033) (w 0xae40f781be805f 0x3fc024806f072a 0x15420480588067 0xcc05a80a500ae)) (q (w 0xa400f863d000a 0x140148019005e 0x6605c8394800b 0x31435b83db0d71) (w 0x1c04b83771706 0x56c00c811300c6 0xb400d800d000a 0x360608016800f)))) (q (q (q (w 0x2172003c025000d 0x1b6408a40198752 0x201400880970037 0x1f4345834311da) (w 0xb5443c4011800e 0x2a012c42106be 0x16c221827101c6 0x7fc10a89628017)) (q (w 0xdfc27f800b034a 0x16e40308025148a 0x5c07d807704a2 0x840118093105a) (w 0x2b42014c0050022 0x2c1b181a511a2 0x9442dc80250676 0x2e1b8837f09fe))) (q (q (w 0x965c185230d71 0x17401280e70141 0xdc41bf84ff0016 0x1dc484802907ae) (w 0xd0c07d87ed0aee 0x8400380170d16 0x44011882d0126 0x87434d400b800a)) (q (w 0x6941e581ff1176 0x2f0409d801700ee 0x16e400c83a506ca 0x94427f80f111da) (w 0xf0c1bf8af30686 0x2a00bc3a90772 0x20b40498017001a 0x1c00880210046)))))) (q (q (q (q (q (w 0x2f402e4007800a 0x2005c0ff00d6 0x14003800b00c6 0x8c2000c0050b7a) (w 0x24c07f806b06e2 0x1a4204400d8046 0x3400c83650276 0x24c28e834311da)) (q (w 0x1400380010046 0x2ba40638ba68003 0xc7435340059522 0x5b2003c4bf178e) (w 0x5540c8800503a2 0x2ac053851f087e 0xd2442a84870306 0x6a006c27102b6))) (q (q (w 0x461a188ed01f2 0xcfc31a8541001a 0x16c0b4863d016e 0x41a1859311da) (w 0x2140008083003e 0x23b400d400d8002 0x8ec10783430112 0x2541ca80830006)) (q (w 0x1a12001c001003e 0xefc1e1866300f6 0x2e00581050206 0x1df2006c0210019) (w 0xa1c0ba4017804e 0x23c10940198262 0x22400c80570162 0x5c055801106ee)))) (q (q (q (w 0x3040c1834910aa 0x29c006804902b6 0x27a008c01f0002 0x4008809908d2) (w 0x34033801f0c7a 0x85419c40118042 0x21c12885d10552 0x32c008800d0182)) (q (w 0x60c00f834910aa 0x10400240178002 0x40c0988059003e 0x440c180cb002e) (w 0x7c000834910aa 0x8545ac8376800b 0x5e0c1808f0056 0x5c0618053000d))) (q (q (w 0xd0c2c980110182 0x7c00281a5001a 0x18ac02740078002 0x140d2800706d6) (w 0x72002c33f0c6a 0x4002806506ea 0x84008801f0c7a 0x1ea2001c003000b)) (q (w 0x9c4065851f0152 0x215400280030306 0x16400f80010692 0x2c28b40038006) (w 0x7c00081830006 0x2dc002800d0182 0x20c000801f0c7a 0x601880210002))))) (q (q (w 0x24000400385a2 0x1e1678000800b 0x2004c00f0001 0x1b44000400b8026) (w 0x3e3a38000801b 0x24002800b0145 0x13e401f834a8023 0x2bc3a7809705e2)) (q (w 0x36000800d001e 0x3438780c700e1 0x2bc3a783410c3a 0x4018874d0c02) (w 0x2400380030016 0x84400a4003800a 0x1400080110006 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h15 h31 h39 h43 h45 h55 h59 h61 h62 h79 h84 h86 h95 h103 h107 h109 h112 h123 h125 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u8 := (R u39 (R u15 (R u7 Z309 7) 15) 39)
  have u5 := (R u39 (R u15 (R u7 Z315 7) 15) 39)
  have u3 := (R u39 (R u15 (R u7 Z318 7) 15) 39)
  have u23 := (R u39 (R u15 (R u7 Z320 7) 15) 39)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have good : Claims4 f s2576200 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z1366 u31 31) u59 59),(R (R u112 Z2486 112) u128 128),Z3763⟩,⟨Z501,(R u62 Z1510 62),Z2733,(R Z3915 u8 8)⟩,⟨(R u15 Z778 15),(R u34 Z1811 34),(R u62 Z2966 62),(R Z4029 u23 23)⟩,⟨Z1156,(R u34 Z2134 34),Z3417,Z4163⟩⟩,⟨⟨(R Z139 u71 71),Z1403,(R u98 (R u82 Z2577 82) 98),Z3806⟩,⟨(R (R Z563 u79 79) u107 107),Z1618,Z2782,Z3938⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1900 u103 103) u109 109),Z3087,Z4051⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3496,(R (R Z1231 u84 84) u86 86)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1430,(R Z2644 u123 123),Z3859⟩,⟨Z618,Z1659,(R Z2883 u55 55),(R Z3981 u23 23)⟩,⟨Z961,(R u98 Z1948 98),(R u62 Z3194 62),Z4076⟩,⟨Z1271,(R u112 Z2267 112),Z3591,Z1271⟩⟩,⟨⟨(R u65 Z437 65),Z1478,Z2681,Z3886⟩,⟨Z695,(R u98 Z1737 98),Z2922,Z4007⟩,⟨(R (R Z1046 u5 5) u23 23),(R u112 Z2057 112),(R u63 Z3273 63),Z4143⟩,⟨(R u18 Z1308 18),(R u62 Z2348 62),Z3684,(R u18 Z1308 18)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1381,Z2511,Z3774⟩,⟨Z512,(R u62 Z1519 62),(R Z2748 u125 125),Z3921⟩,⟨Z814,(R u98 Z1828 98),(R u62 Z2977 62),Z4034⟩,⟨(R (R Z1179 u71 71) u95 95),(R u98 Z2151 98),Z3451,(R (R Z1179 u71 71) u95 95)⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),Z1410,Z2594,Z3826⟩,⟨Z572,(R Z1629 u31 31),(R u127 Z2837 127),Z3944⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1912 34),(R Z3094 u59 59),Z4059⟩,⟨Z1242,Z2223,Z3524,Z1242⟩⟩,⟨⟨(R Z401 u71 71),Z1439,Z2652,Z3866⟩,⟨(R u15 Z630 15),(R u34 (R u1 Z1669 1) 34),Z2897,Z3985⟩,⟨(R Z965 u84 84),(R u39 (R u7 Z1962 7) 39),(R u62 (R Z3199 u61 61) 62),Z4090⟩,⟨Z1280,(R u45 Z2281 45),Z3613,Z1280⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1495 u95 95) u125 125),(R Z2697 u84 84),(R Z3899 u8 8)⟩,⟨Z715,(R u98 (R Z1745 u66 66) 98),(R (R Z2935 u59 59) u61 61),Z4011⟩,⟨Z1069,(R u43 Z2067 43),Z3323,Z4147⟩,⟨(R u82 Z1323 82),(R (R Z2380 u109 109) u126 126),Z3719,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1392 u95 95) u123 123),Z2537,Z3792⟩,⟨(R u43 Z522 43),Z1529,Z2753,Z3925⟩,⟨(R u112 Z818 112),(R u98 Z1839 98),Z2995,Z4042⟩,⟨Z1197,(R u98 Z2158 98),Z3463,Z1197⟩⟩,⟨⟨(R u65 Z237 65),Z1414,(R (R Z2619 u55 55) u59 59),Z3830⟩,⟨Z590,Z1646,(R u127 Z2850 127),Z3948⟩,⟨(R u82 Z903 82),(R u34 Z1924 34),Z3113,Z4063⟩,⟨Z1256,(R u43 Z2232 43),Z3560,Z1256⟩⟩,⟨⟨(R u1 Z411 1),(R Z1446 u84 84),Z2656,Z3875⟩,⟨Z650,(R u98 (R u65 Z1695 65) 98),(R Z2906 u128 128),Z3990⟩,⟨(R u18 Z972 18),Z2011,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4095⟩,⟨Z1288,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3619,Z1288⟩⟩,⟨⟨(R u65 Z452 65),Z1500,Z2710,(R Z3903 u8 8)⟩,⟨Z722,(R u43 (R u39 Z1763 39) 43),Z2948,(R Z4017 u23 23)⟩,⟨Z1075,Z2100,Z3328,Z4153⟩,⟨(R u82 Z1331 82),(R u112 Z2466 112),Z3725,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1398,(R u34 (R u18 Z2551 18) 34),Z3800⟩,⟨Z541,(R (R Z1551 u86 86) u126 126),(R u62 Z2767 62),Z3934⟩,⟨(R u112 Z822 112),Z1852,(R Z3017 u126 126),Z4046⟩,⟨Z1217,Z2166,Z3489,Z1217⟩⟩,⟨⟨(R (R (R Z270 u2 2) u5 5) u8 8),Z1423,Z2630,Z3848⟩,⟨Z613,(R (R Z1655 u95 95) u128 128),Z2875,Z3956⟩,⟨Z926,(R u98 Z1937 98),(R (R Z3120 u123 123) u128 128),Z4072⟩,⟨Z1264,(R u112 Z2261 112),Z3579,Z1264⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1469 u31 31) u61 61),Z2671,Z3882⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1731 98),(R Z2911 u128 128),Z4003⟩,⟨(R u18 Z985 18),(R u112 Z2052 112),(R u63 (R u62 Z3266 62) 63),Z4099⟩,⟨(R u18 Z1297 18),(R u62 (R u45 Z2335 45) 62),Z3641,(R u18 Z1297 18)⟩⟩,⟨⟨Z486,(R u62 Z1504 62),(R (R Z2724 u55 55) u61 61),(R Z3911 u8 8)⟩,⟨(R u15 (R u7 Z729 7) 15),(R u34 Z1800 34),(R (R Z2961 u123 123) u125 125),(R Z4021 u23 23)⟩,⟨(R u18 Z1087 18),(R u34 Z2119 34),Z3339,Z4158⟩,⟨Z1344,(R u112 Z2479 112),Z3738,Z1344⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1367 u31 31) u59 59),(R (R u112 Z2487 112) u128 128),Z3765⟩,⟨Z504,(R u62 Z1513 62),Z2736,(R Z3916 u8 8)⟩,⟨(R u15 Z780 15),(R u34 Z1813 34),Z2969,(R Z4030 u23 23)⟩,⟨Z1162,(R u34 Z2137 34),Z3432,Z4165⟩⟩,⟨⟨Z172,Z1404,(R u98 (R u82 Z2583 82) 98),Z3809⟩,⟨(R (R Z564 u79 79) u107 107),Z1620,(R (R Z2804 u86 86) u126 126),Z3941⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1904 u103 103) u109 109),Z3091,Z4052⟩,⟨(R (R Z1234 u84 84) u86 86),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3505,(R (R Z1234 u84 84) u86 86)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1432,(R Z2645 u123 123),Z3860⟩,⟨(R u15 Z621 15),(R u34 (R u1 Z1663 1) 34),(R Z2884 u55 55),(R Z3982 u23 23)⟩,⟨Z962,(R u98 Z1949 98),(R u62 Z3195 62),Z4077⟩,⟨Z1273,(R u112 Z2268 112),Z3595,Z1273⟩⟩,⟨⟨(R u65 Z440 65),Z1481,Z2690,(R Z3895 u8 8)⟩,⟨Z701,(R u98 Z1739 98),Z2932,Z4008⟩,⟨Z1063,(R Z2060 u103 103),Z3317,Z4144⟩,⟨(R u82 Z1316 82),(R u62 Z2349 62),Z3686,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1388 u95 95),Z2512,Z3787⟩,⟨(R u15 Z513 15),(R u62 Z1520 62),(R Z2750 u125 125),(R Z3922 u23 23)⟩,⟨Z815,(R u98 Z1836 98),(R u62 Z2978 62),Z4035⟩,⟨(R (R Z1180 u71 71) u95 95),(R u98 Z2152 98),Z3458,(R (R Z1180 u71 71) u95 95)⟩⟩,⟨⟨(R u65 Z225 65),Z1411,Z2597,Z3827⟩,⟨Z575,(R Z1630 u31 31),(R u127 Z2841 127),Z3945⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1916 34),(R Z3096 u59 59),Z4060⟩,⟨Z1247,(R u43 Z2226 43),Z3546,Z1247⟩⟩,⟨⟨(R Z403 u71 71),(R Z1441 u84 84),Z2653,Z3868⟩,⟨(R u45 (R u15 Z631 15) 45),(R u98 (R u65 Z1689 65) 98),Z2898,Z3986⟩,⟨(R Z966 u84 84),(R u39 (R u7 Z1965 7) 39),(R u62 (R Z3200 u61 61) 62),Z4091⟩,⟨Z1282,(R u45 Z2283 45),Z3614,Z1282⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1496 u95 95) u125 125),(R Z2699 u84 84),(R (R Z3900 u8 8) u23 23)⟩,⟨Z719,Z1746,(R (R Z2938 u59 59) u61 61),Z4012⟩,⟨(R Z1070 u86 86),(R u45 (R u43 Z2076 43) 45),Z3324,Z4148⟩,⟨(R u82 Z1325 82),(R u112 Z2462 112),Z3721,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1393 u95 95) u123 123),Z2538,Z3793⟩,⟨(R u15 Z524 15),Z1532,(R u62 Z2755 62),Z3927⟩,⟨(R u112 Z819 112),(R u98 Z1840 98),Z3001,Z4043⟩,⟨Z1200,(R u98 Z2160 98),Z3465,Z1200⟩⟩,⟨⟨(R u65 Z238 65),Z1415,(R (R Z2620 u55 55) u59 59),Z3835⟩,⟨Z601,Z1649,Z2859,Z3953⟩,⟨(R u82 Z914 82),Z1929,Z3117,Z4065⟩,⟨Z1259,(R u43 Z2233 43),Z3575,Z1259⟩⟩,⟨⟨(R u1 Z414 1),Z1447,Z2664,Z3876⟩,⟨Z652,(R u34 Z1719 34),(R Z2907 u128 128),Z3991⟩,⟨(R u18 Z974 18),(R u39 Z2014 39),(R u127 Z3260 127),Z4096⟩,⟨(R u18 Z1290 18),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3620,(R u18 Z1290 18)⟩⟩,⟨⟨Z455,Z1501,Z2719,(R Z3904 u8 8)⟩,⟨Z723,(R (R Z1793 u103 103) u107 107),Z2958,(R Z4018 u23 23)⟩,⟨(R u18 Z1077 18),(R (R Z2112 u107 107) u109 109),Z3333,Z4154⟩,⟨(R u82 Z1332 82),(R u112 Z2468 112),Z3733,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1399,(R u34 (R u18 Z2557 18) 34),Z3801⟩,⟨Z546,(R (R Z1552 u86 86) u126 126),(R u62 Z2768 62),Z3935⟩,⟨(R u112 Z823 112),(R u45 (R u39 Z1854 39) 45),Z3071,Z4047⟩,⟨Z1218,(R u43 Z2172 43),Z3491,Z1218⟩⟩,⟨⟨Z275,Z1424,Z2633,Z3849⟩,⟨Z614,(R (R Z1656 u95 95) u128 128),Z2878,Z3957⟩,⟨(R (R Z938 u3 3) u23 23),(R u98 Z1942 98),(R (R Z3122 u123 123) u128 128),Z4073⟩,⟨Z1265,(R u112 Z2262 112),Z3581,Z1265⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1470 u31 31) u61 61),Z2673,Z3883⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1732 98),Z2912,Z4004⟩,⟨Z1023,Z2053,(R u63 (R u62 Z3268 62) 63),Z4100⟩,⟨(R u18 Z1299 18),(R u45 Z2336 45),Z3677,(R u18 Z1299 18)⟩⟩,⟨⟨Z491,Z1506,(R (R Z2726 u55 55) u61 61),(R Z3912 u8 8)⟩,⟨(R u15 (R u7 Z735 7) 15),(R u34 Z1801 34),(R Z2963 u125 125),(R Z4026 u23 23)⟩,⟨(R u18 Z1089 18),(R u34 Z2122 34),Z3341,Z4159⟩,⟨Z1355,(R (R u112 Z2482 112) u128 128),Z3739,Z1355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1369,Z2488,Z3771⟩,⟨(R Z509 u66 66),(R u62 Z1515 62),Z2739,Z3918⟩,⟨(R u15 Z783 15),(R u98 Z1826 98),(R u62 Z2971 62),(R Z4031 u23 23)⟩,⟨(R (R Z1176 u71 71) u95 95),(R u98 Z2145 98),Z3437,(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨Z185,Z1406,(R u98 (R u82 Z2586 82) 98),Z3813⟩,⟨Z565,Z1623,(R (R Z2805 u86 86) u126 126),Z3942⟩,⟨(R u18 (R u1 Z840 1) 18),Z1905,(R Z3092 u59 59),Z4057⟩,⟨Z1235,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3517,Z1235⟩⟩,⟨⟨Z392,Z1433,(R Z2646 u123 123),Z3861⟩,⟨(R u45 (R u15 Z622 15) 45),(R u34 (R u1 Z1666 1) 34),Z2891,Z3983⟩,⟨Z963,(R u98 Z1950 98),(R u62 Z3197 62),Z4088⟩,⟨Z1274,Z2269,Z3596,Z1274⟩⟩,⟨⟨(R u65 Z441 65),Z1490,(R Z2695 u84 84),(R Z3896 u8 8)⟩,⟨Z706,(R u98 Z1740 98),(R (R Z2933 u59 59) u61 61),Z4009⟩,⟨Z1064,Z2064,Z3318,Z4145⟩,⟨(R u82 Z1319 82),(R u112 Z2368 112),Z3716,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1389 u95 95) u123 123),Z2513,Z3789⟩,⟨(R u15 Z518 15),Z1521,(R Z2751 u125 125),Z3923⟩,⟨(R u112 Z816 112),(R u98 Z1837 98),Z2989,Z4036⟩,⟨(R (R Z1181 u71 71) u95 95),(R u98 Z2154 98),Z3460,(R (R Z1181 u71 71) u95 95)⟩⟩,⟨⟨(R u65 Z226 65),Z1412,(R (R Z2615 u55 55) u59 59),Z3828⟩,⟨Z584,(R Z1631 u31 31),(R u127 Z2843 127),Z3946⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1917 34),Z3111,Z4061⟩,⟨Z1248,(R u43 Z2227 43),Z3553,Z1248⟩⟩,⟨⟨(R Z404 u71 71),(R Z1442 u84 84),Z2654,Z3873⟩,⟨(R u45 (R u15 Z634 15) 45),(R u98 (R u65 Z1692 65) 98),Z2901,Z3987⟩,⟨(R Z967 u84 84),(R u39 (R u7 Z1971 7) 39),(R u62 (R Z3201 u61 61) 62),Z4092⟩,⟨Z1285,(R u45 Z2294 45),Z3615,Z1285⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1497 u95 95) u125 125),Z2700,(R Z3901 u8 8)⟩,⟨Z720,(R u43 (R u39 Z1751 39) 43),Z2946,Z4013⟩,⟨(R Z1072 u86 86),(R u45 (R u43 Z2077 43) 45),Z3325,Z4149⟩,⟨(R u82 Z1328 82),(R u112 Z2463 112),Z3722,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1394,Z2539,Z3797⟩,⟨(R u43 (R u15 Z525 15) 43),Z1538,(R u62 Z2761 62),Z3932⟩,⟨Z820,(R u98 Z1841 98),Z3007,Z4044⟩,⟨(R (R Z1205 u8 8) u23 23),(R u98 Z2161 98),Z3467,(R (R Z1205 u8 8) u23 23)⟩⟩,⟨⟨(R u65 Z239 65),Z1418,Z2623,Z3837⟩,⟨Z606,(R Z1653 u95 95),Z2871,Z3954⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86),(R u98 Z1932 98),(R (R Z3118 u123 123) u128 128),Z4066⟩,⟨Z1260,Z2243,Z3577,Z1260⟩⟩,⟨⟨(R u1 Z420 1),Z1453,Z2665,Z3880⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 (R Z1729 u2 2) 34),(R Z2909 u128 128),Z3992⟩,⟨(R u18 Z981 18),(R u39 Z2017 39),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4097⟩,⟨(R u18 Z1293 18),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3632,(R u18 Z1293 18)⟩⟩,⟨⟨(R Z483 u2 2),Z1502,(R (R Z2721 u55 55) u61 61),(R Z3905 u8 8)⟩,⟨(R u15 Z725 15),(R (R Z1794 u103 103) u107 107),(R (R Z2959 u123 123) u125 125),(R Z4019 u23 23)⟩,⟨(R u18 Z1082 18),(R (R Z2116 u107 107) u109 109),Z3335,Z4155⟩,⟨(R u82 Z1334 82),(R u112 Z2470 112),Z3735,(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1400,(R u34 (R u18 Z2560 18) 34),Z3803⟩,⟨(R (R Z560 u79 79) u107 107),Z1606,(R u62 Z2773 62),Z3936⟩,⟨Z830,(R u45 (R u39 Z1866 39) 45),Z3085,Z4048⟩,⟨Z1228,(R u43 Z2179 43),Z3493,Z1228⟩⟩,⟨⟨Z282,Z1426,(R Z2641 u123 123),Z3854⟩,⟨Z616,(R (R Z1657 u95 95) u128 128),(R Z2880 u55 55),Z3958⟩,⟨(R (R Z940 u3 3) u23 23),(R u98 Z1943 98),(R u62 Z3188 62),Z4074⟩,⟨Z1267,Z2265,Z3582,Z1267⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1471 u31 31) u61 61),Z2678,Z3884⟩,⟨Z671,(R u98 Z1735 98),Z2920,Z4005⟩,⟨Z1032,(R u112 Z2054 112),(R u63 Z3269 63),Z4141⟩,⟨(R u18 Z1303 18),(R u62 (R u45 Z2337 45) 62),Z3682,(R u18 Z1303 18)⟩⟩,⟨⟨Z497,(R u62 Z1507 62),Z2727,(R Z3913 u8 8)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u34 Z1802 34),(R (R Z2964 u123 123) u125 125),(R Z4027 u23 23)⟩,⟨(R u18 Z1094 18),(R u34 Z2128 34),Z3375,Z4160⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R u112 Z2484 112) u128 128),Z3741,(R (R Z1363 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1370,Z2499,Z3773⟩,⟨(R Z510 u66 66),(R u62 Z1516 62),(R Z2747 u125 125),Z3920⟩,⟨Z789,(R u98 Z1827 98),(R u62 Z2972 62),(R Z4032 u23 23)⟩,⟨(R Z1177 u95 95),(R u98 Z2148 98),Z3439,(R Z1177 u95 95)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1407,(R u98 (R u82 Z2587 82) 98),Z3823⟩,⟨Z571,(R Z1628 u31 31),(R u127 Z2834 127),(R Z3943 u23 23)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1910 34),(R Z3093 u59 59),Z4058⟩,⟨Z1236,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3521,Z1236⟩⟩,⟨⟨(R Z400 u71 71),Z1436,Z2647,Z3864⟩,⟨(R u45 Z628 45),(R u34 (R u1 Z1668 1) 34),Z2892,Z3984⟩,⟨(R Z964 u84 84),Z1955,(R u62 (R Z3198 u61 61) 62),Z4089⟩,⟨Z1277,(R Z2273 u107 107),Z3604,Z1277⟩⟩,⟨⟨(R u65 Z443 65),(R Z1494 u95 95),(R Z2696 u84 84),(R Z3898 u8 8)⟩,⟨Z713,(R u98 Z1742 98),(R (R Z2934 u59 59) u61 61),Z4010⟩,⟨Z1065,(R u45 (R u43 Z2065 43) 45),Z3321,Z4146⟩,⟨(R u82 Z1322 82),(R u112 Z2370 112),Z3718,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1390 u95 95) u123 123),Z2525,Z3791⟩,⟨(R u43 (R u15 Z519 15) 43),Z1527,(R Z2752 u125 125),Z3924⟩,⟨Z817,(R u98 Z1838 98),Z2994,Z4037⟩,⟨Z1182,(R u98 Z2157 98),Z3462,Z1182⟩⟩,⟨⟨(R u65 Z227 65),Z1413,(R (R Z2616 u55 55) u59 59),Z3829⟩,⟨Z588,Z1643,(R u127 Z2847 127),Z3947⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1922 34),Z3112,Z4062⟩,⟨Z1254,(R u43 Z2231 43),Z3559,Z1254⟩⟩,⟨⟨Z406,(R Z1444 u84 84),Z2655,Z3874⟩,⟨(R u45 Z637 45),(R u98 (R u65 Z1694 65) 98),Z2904,Z3988⟩,⟨(R u18 Z971 18),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u62 (R Z3202 u61 61) 62),Z4094⟩,⟨Z1286,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3616,Z1286⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1499 u95 95) u125 125),Z2707,(R Z3902 u8 8)⟩,⟨Z721,(R u43 Z1754 43),Z2947,Z4014⟩,⟨(R Z1074 u86 86),(R u43 Z2080 43),Z3327,Z4150⟩,⟨(R u82 Z1329 82),(R u112 Z2465 112),Z3724,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1395,Z2541,Z3799⟩,⟨(R u43 (R u15 Z531 15) 43),(R (R Z1548 u86 86) u126 126),(R u62 Z2762 62),Z3933⟩,⟨(R u112 Z821 112),Z1850,(R Z3016 u126 126),Z4045⟩,⟨Z1216,(R u98 Z2163 98),Z3488,Z1216⟩⟩,⟨⟨(R (R (R Z268 u2 2) u5 5) u8 8),Z1421,Z2624,Z3840⟩,⟨Z612,(R (R Z1654 u95 95) u128 128),Z2872,Z3955⟩,⟨Z917,(R u98 Z1936 98),(R (R Z3119 u123 123) u128 128),Z4071⟩,⟨Z1262,(R Z2249 u48 48),Z3578,Z1262⟩⟩,⟨⟨(R u1 Z421 1),Z1455,Z2670,Z3881⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1730 98),(R Z2910 u128 128),Z4002⟩,⟨(R u18 Z982 18),(R u112 Z2051 112),(R u63 (R u62 Z3265 62) 63),Z4098⟩,⟨(R u18 Z1296 18),Z2329,Z3639,(R u18 Z1296 18)⟩⟩,⟨⟨(R Z484 u2 2),Z1503,(R (R Z2722 u55 55) u61 61),(R Z3910 u8 8)⟩,⟨(R u15 (R u7 Z726 7) 15),Z1799,(R (R Z2960 u123 123) u125 125),(R Z4020 u23 23)⟩,⟨(R u18 Z1083 18),Z2117,Z3337,Z4156⟩,⟨Z1341,(R u112 Z2474 112),Z3737,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1401,(R u34 (R u18 Z2561 18) 34),Z3805⟩,⟨(R (R Z561 u79 79) u107 107),Z1617,Z2776,Z3937⟩,⟨(R u18 (R u1 Z833 1) 18),Z1888,Z3086,Z4050⟩,⟨(R (R Z1229 u84 84) u86 86),(R u43 Z2185 43),Z3495,(R (R Z1229 u84 84) u86 86)⟩⟩,⟨⟨Z288,Z1427,(R Z2642 u123 123),Z3858⟩,⟨Z617,(R Z1658 u128 128),(R Z2881 u55 55),Z3959⟩,⟨Z960,(R u98 Z1944 98),(R u62 Z3191 62),Z4075⟩,⟨Z1268,(R u112 Z2266 112),Z3589,Z1268⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1473 u31 31) u61 61),Z2679,Z3885⟩,⟨Z694,(R u98 Z1736 98),Z2921,Z4006⟩,⟨(R (R Z1044 u5 5) u23 23),(R u112 Z2055 112),(R u63 Z3271 63),Z4142⟩,⟨(R u18 Z1305 18),(R u62 (R u45 Z2339 45) 62),Z3683,(R u18 Z1305 18)⟩⟩,⟨⟨Z498,(R u62 Z1509 62),Z2732,(R Z3914 u8 8)⟩,⟨Z777,(R u34 Z1810 34),Z2965,(R Z4028 u23 23)⟩,⟨(R u18 Z1095 18),(R u34 Z2131 34),Z3415,Z4162⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R u112 Z2485 112) u128 128),Z3756,(R (R Z1364 u31 31) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
