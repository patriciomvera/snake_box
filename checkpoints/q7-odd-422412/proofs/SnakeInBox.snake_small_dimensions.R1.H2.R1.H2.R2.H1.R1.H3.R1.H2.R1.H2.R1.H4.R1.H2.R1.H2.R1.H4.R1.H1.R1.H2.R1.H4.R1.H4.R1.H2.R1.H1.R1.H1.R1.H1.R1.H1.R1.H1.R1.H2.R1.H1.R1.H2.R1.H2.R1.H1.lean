import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2441957 : Store4 := (node (node (node (node (node (lf 2113554) (lf 14564368537) (lf 2113554) (lf 2113554)) (node (lf 270359) (lf 62129722712141) (lf 270359) (lf 270359)) (node (lf 2007225) (lf 3514795) (lf 2007225) (lf 2007225)) (node (lf 13423403142) (lf 3187075) (lf 13423403142) (lf 13423403142))) (node (node (lf 11879587981) (lf 14967054497) (lf 11879587981) (lf 11879587981)) (node (lf 161635054714919) (lf 1085498367919587536) (lf 161635054714919) (lf 161635054714919)) (node (lf 66524279136281) (lf 3309863) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241787981) (lf 131951596797976) (lf 6241787981) (lf 6241787981))) (node (node (lf 3691175955) (lf 1612345848116297798) (lf 3691175955) (lf 3691175955)) (node (lf 11879669927) (lf 66528306159701) (lf 11879669927) (lf 11879669927)) (node (lf 1414162721943142426) (lf 3342661) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1974481) (lf 1490998) (lf 1974481) (lf 1974481))) (node (node (lf 3959660571) (lf 132506789404873) (lf 3959660571) (lf 3959660571)) (node (lf 1378133375436873746) (lf 3129472) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 35737953509409) (lf 3424615) (lf 35737953509409) (lf 35737953509409)) (node (lf 14832804051) (lf 1966192) (lf 14832804051) (lf 14832804051)))) (node (node (node (lf 9799024774) (lf 6241804363) (lf 9799024774) (lf 9799024774)) (node (lf 2214830105) (lf 16175194347) (lf 2214830105) (lf 2214830105)) (node (lf 1396146674501828630) (lf 3490073) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 15638012103) (lf 3383707) (lf 15638012103) (lf 15638012103))) (node (node (lf 10134659219) (lf 122060556337312) (lf 10134659219) (lf 10134659219)) (node (lf 127005875298439) (lf 1990771) (lf 127005875298439) (lf 127005875298439)) (node (lf 12416639129) (lf 3277107) (lf 12416639129) (lf 12416639129)) (node (lf 15906513101) (lf 105563585773596) (lf 15906513101) (lf 15906513101))) (node (node (lf 100615582834823) (lf 128108608643239) (lf 100615582834823) (lf 100615582834823)) (node (lf 15973302438) (lf 16712114419) (lf 15973302438) (lf 15973302438)) (node (lf 103366643826858) (lf 3424599) (lf 103366643826858) (lf 103366643826858)) (node (lf 942163) (lf 136351925076026) (lf 942163) (lf 942163))) (node (node (lf 483355) (lf 131957033582792) (lf 483355) (lf 483355)) (node (lf 16308953267) (lf 8658034753) (lf 16308953267) (lf 16308953267)) (node (lf 106115490054320) (lf 3457387) (lf 106115490054320) (lf 106115490054320)) (lf 9003002018649834406036))) (node (node (node (lf 891803995751907463) (lf 190221015138330) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 10805813401) (lf 1958123) (lf 10805813401) (lf 10805813401)) (node (lf 101167352135830) (lf 3490079) (lf 101167352135830) (lf 101167352135830)) (node (lf 15638012041) (lf 3506559) (lf 15638012041) (lf 15638012041))) (node (node (lf 14161240211) (lf 63229100089443) (lf 14161240211) (lf 14161240211)) (node (lf 58827831877675) (lf 1666395090623021106) (lf 58827831877675) (lf 58827831877675)) (node (lf 12953526425) (lf 3391803) (lf 12953526425) (lf 12953526425)) (node (lf 183623811153990) (lf 1277980) (lf 183623811153990) (lf 183623811153990))) (node (node (lf 1253401) (lf 1071984270166999206) (lf 1253401) (lf 1253401)) (node (lf 1369155862660481064) (lf 13872528070710125199448) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 1548349) (lf 3391835) (lf 1548349) (lf 1548349)) (node (lf 1744981) (lf 131954281152576) (lf 1744981) (lf 1744981))) (node (node (lf 102265051635850) (lf 1630362445917470794) (lf 102265051635850) (lf 102265051635850)) (node (lf 133603213631667) (lf 3195139) (lf 133603213631667) (lf 133603213631667)) (node (lf 178126521466952) (lf 3482023) (lf 178126521466952) (lf 178126521466952)) (lf 188022394503190))) (node (node (node (lf 13624500363) (lf 14832738461) (lf 13624500363) (lf 13624500363)) (node (lf 1581217) (lf 13577380161132188991536) (lf 1581217) (lf 1581217)) (node (lf 35737953558569) (lf 3227941) (lf 35737953558569) (lf 35737953558569)) (node (lf 876619) (lf 102264782405656) (lf 876619) (lf 876619))) (node (node (lf 10537345173) (lf 15705358563) (lf 10537345173) (lf 10537345173)) (node (lf 15771984011) (lf 134156727894194) (lf 15771984011) (lf 15771984011)) (node (lf 33539064487963) (lf 3522881) (lf 33539064487963) (lf 33539064487963)) (node (lf 16174948557) (lf 128655075131446) (lf 16174948557) (lf 16174948557))) (node (node (lf 7969714099905612644488) (lf 1908841) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1466419) (lf 136905574121688) (lf 1466419) (lf 1466419)) (node (lf 12685107357) (lf 3514795) (lf 12685107357) (lf 12685107357)) (node (lf 7852466261) (lf 136354877866086) (lf 7852466261) (lf 7852466261))) (node (node (lf 8117414157133615939732) (lf 1071986469458690250) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1466517) (lf 3326211) (lf 1466517) (lf 1466517)) (node (lf 14228750536) (lf 3342709) (lf 14228750536) (lf 14228750536)) (lf 5973385241)))) (node (node (node (node (lf 1138823) (lf 16711885001) (lf 1138823) (lf 1138823)) (node (lf 221207) (lf 1639370194860736556) (lf 221207) (lf 221207)) (node (lf 2007229) (lf 3547567) (lf 2007229) (lf 2007229)) (node (lf 5973286983) (lf 3219847) (lf 5973286983) (lf 5973286983))) (node (node (lf 114361021759628) (lf 14966988961) (lf 114361021759628) (lf 114361021759628)) (node (lf 12282290311) (lf 1085498367919587504) (lf 12282290311) (lf 12282290311)) (node (lf 66524816023593) (lf 3244331) (lf 66524816023593) (lf 66524816023593)) (node (lf 7315529805) (lf 136349643374616) (lf 7315529805) (lf 7315529805))) (node (node (lf 188435) (lf 1612345848116297766) (lf 188435) (lf 188435)) (node (lf 11812552870) (lf 204517015437396) (lf 11812552870) (lf 11812552870)) (node (lf 103916399648939) (lf 3457359) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728595) (lf 105565599039546) (lf 1728595) (lf 1728595))) (node (node (lf 237595) (lf 136904835915977) (lf 237595) (lf 237595)) (node (lf 1378164162030886930) (lf 1958111) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 11806492703664571351072) (lf 3457383) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 16443416787) (lf 1982578) (lf 16443416787) (lf 16443416787)))) (node (node (node (lf 11208417415) (lf 190221686292554) (lf 11208417415) (lf 11208417415)) (node (lf 4362346525) (lf 16175194343) (lf 4362346525) (lf 4362346525)) (node (lf 1396146674501730326) (lf 3359007) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 14564335817) (lf 3408255) (lf 14564335817) (lf 14564335817))) (node (node (lf 10403111059) (lf 122060287901856) (lf 10403111059) (lf 10403111059)) (node (lf 126456052375686) (lf 63228563054643) (lf 126456052375686) (lf 126456052375686)) (node (lf 16711622839) (lf 3309875) (lf 16711622839) (lf 16711622839)) (node (lf 15906611405) (lf 126454307012636) (lf 15906611405) (lf 15906611405))) (node (node (lf 83573018345606) (lf 128108608413863) (lf 83573018345606) (lf 83573018345606)) (node (lf 1450033) (lf 16712114389) (lf 1450033) (lf 1450033)) (node (lf 103366643826842) (lf 3473751) (lf 103366643826842) (lf 103366643826842)) (node (lf 679955) (lf 1523770) (lf 679955) (lf 679955))) (node (node (lf 102814874558611) (lf 136355080093896) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550824083) (lf 8657969217) (lf 12550824083) (lf 12550824083)) (node (lf 106115490054304) (lf 3244397) (lf 106115490054304) (lf 106115490054304)) (lf 5973368903))) (node (node (node (lf 13490135177) (lf 1810525) (lf 13490135177) (lf 13490135177)) (node (lf 1319069) (lf 1958119) (lf 1319069) (lf 1319069)) (node (lf 101167352037526) (lf 3522847) (lf 101167352037526) (lf 101167352037526)) (node (lf 8560262142083443769480) (lf 3539327) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 14161436819) (lf 194620672491619) (lf 14161436819) (lf 14161436819)) (node (lf 163834346438699) (lf 134706483585203) (lf 163834346438699) (lf 163834346438699)) (node (lf 16711688377) (lf 3522875) (lf 16711688377) (lf 16711688377)) (node (lf 1712209) (lf 102266795671606) (lf 1712209) (lf 1712209))) (node (node (lf 48930482233367) (lf 1044962122311188646) (lf 48930482233367) (lf 48930482233367)) (node (lf 1581233) (lf 13872528070710125199416) (lf 1581233) (lf 1581233)) (node (lf 35738222026797) (lf 3490139) (lf 35738222026797) (lf 35738222026797)) (node (lf 6241820755) (lf 133053792796736) (lf 6241820755) (lf 6241820755))) (node (node (lf 102264984453258) (lf 1630361895557480490) (lf 102264984453258) (lf 102264984453258)) (node (lf 133603213598867) (lf 3260675) (lf 133603213598867) (lf 133603213598867)) (node (lf 1679561) (lf 3391859) (lf 1679561) (lf 1679561)) (lf 188021991850006))) (node (node (node (lf 10537246859) (lf 14967087321) (lf 10537246859) (lf 10537246859)) (node (lf 19596148776) (lf 13577380161131920359472) (lf 19596148776) (lf 19596148776)) (node (lf 35737953558553) (lf 3260709) (lf 35737953558553) (lf 35737953558553)) (node (lf 13691871370) (lf 105563317338136) (lf 13691871370) (lf 13691871370))) (node (node (lf 1237015) (lf 16242229475) (lf 1237015) (lf 1237015)) (node (lf 128655344099466) (lf 134156727763122) (lf 128655344099466) (lf 128655344099466)) (node (lf 1414163272303001642) (lf 3547567) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 1712333) (lf 131953610063926) (lf 1712333) (lf 1712333))) (node (node (lf 7969822190145161576596) (lf 66528037642343) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 32439284424723) (lf 136905574121656) (lf 32439284424723) (lf 32439284424723)) (node (lf 1581121) (lf 3260771) (lf 1581121) (lf 1581121)) (node (lf 7852499029) (lf 1884262) (lf 7852499029) (lf 7852499029))) (node (node (lf 8117414157133615890572) (lf 1071986469458690218) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 2007219) (lf 3350935) (lf 2007219) (lf 2007219)) (node (lf 1630279) (lf 3252619) (lf 1630279) (lf 1630279)) (lf 8120901705)))) (node (node (node (node (lf 1204359) (lf 14564270233) (lf 1204359) (lf 1204359)) (node (lf 157232310468630) (lf 132507057873101) (lf 157232310468630) (lf 157232310468630)) (node (lf 1499191) (lf 3383707) (lf 1499191) (lf 1499191)) (node (lf 14027399367) (lf 3416479) (lf 14027399367) (lf 14027399367))) (node (node (lf 5570224147) (lf 122060556402896) (lf 5570224147) (lf 5570224147)) (node (lf 15503646887) (lf 1085498367919390896) (lf 15503646887) (lf 15503646887)) (node (lf 66524816023577) (lf 3309867) (lf 66524816023577) (lf 66524816023577)) (node (lf 14027432139) (lf 1245208) (lf 14027432139) (lf 14027432139))) (node (node (lf 450583) (lf 1612345848116068390) (lf 450583) (lf 450583)) (node (lf 15973351594) (lf 204517216788564) (lf 15973351594) (lf 15973351594)) (node (lf 103916399583387) (lf 3490127) (lf 103916399583387) (lf 103916399583387)) (node (lf 696403) (lf 128655343566906) (lf 696403) (lf 696403))) (node (node (lf 3959644179) (lf 136905372803273) (lf 3959644179) (lf 3959644179)) (node (lf 12550856883) (lf 1949918) (lf 12550856883) (lf 12550856883)) (node (lf 11806492703664571285536) (lf 3506535) (lf 11806492703664571285536) (lf 11806492703664571285536)) (node (lf 16443449557) (lf 2031736) (lf 16443449557) (lf 16443449557)))) (node (node (node (lf 13355901063) (lf 190221686292506) (lf 13355901063) (lf 13355901063)) (node (lf 4362346521) (lf 1974511) (lf 4362346521) (lf 4362346521)) (node (lf 1396146124410372118) (lf 3408159) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 15638077641) (lf 3441023) (lf 15638077641) (lf 15638077641))) (node (node (lf 14161207443) (lf 120960776274080) (lf 14161207443) (lf 14161207443)) (node (lf 3825606697) (lf 1666395641519816786) (lf 3825606697) (lf 3825606697)) (node (lf 136902151184567) (lf 3424567) (lf 136902151184567) (lf 136902151184567)) (node (lf 8707854109071898132620) (lf 131951865233436) (lf 8707854109071898132620) (lf 8707854109071898132620))) (node (node (lf 100065759912082) (lf 127008828350631) (lf 100065759912082) (lf 100065759912082)) (node (lf 62126769446957) (lf 2039929) (lf 62126769446957) (lf 62126769446957)) (node (lf 103366643761306) (lf 3490135) (lf 103366643761306) (lf 103366643761306)) (node (lf 14228807826) (lf 126456722931776) (lf 14228807826) (lf 14228807826))) (node (node (lf 102814874558603) (lf 136355549880520) (lf 102814874558603) (lf 102814874558603)) (node (lf 16308986035) (lf 3162371) (lf 16308986035) (lf 16308986035)) (node (lf 106115489988768) (lf 3285391) (lf 106115489988768) (lf 106115489988768)) (lf 188022394601542))) (node (node (node (lf 10403029131) (lf 1567303803253391388) (lf 10403029131) (lf 10403029131)) (node (lf 1319065) (lf 1974385) (lf 1319065) (lf 1319065)) (node (lf 100617260679318) (lf 3178789) (lf 100617260679318) (lf 100617260679318)) (node (lf 1663051) (lf 85772107743256) (lf 1663051) (lf 1663051))) (node (node (lf 1243039678521843730) (lf 194621209395299) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 12550758539) (lf 133605898215603) (lf 12550758539) (lf 12550758539)) (node (lf 16711622809) (lf 3350935) (lf 16711622809) (lf 16711622809)) (node (lf 7583965261) (lf 105565330604086) (lf 7583965261) (lf 7583965261))) (node (node (lf 48932092911641) (lf 1071984270166769830) (lf 48932092911641) (lf 48932092911641)) (node (lf 16174817457) (lf 13872528070710125068344) (lf 16174817457) (lf 16174817457)) (node (lf 35738222026781) (lf 3178845) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852433491) (lf 136352327729216) (lf 7852433491) (lf 7852433491))) (node (node (lf 1286173) (lf 130307900334251) (lf 1286173) (lf 1286173)) (node (lf 1515699) (lf 3285391) (lf 1515699) (lf 1515699)) (node (lf 1745097) (lf 3424627) (lf 1745097) (lf 1745097)) (lf 1777753))) (node (node (node (lf 13758603405) (lf 14967087313) (lf 13758603405) (lf 13758603405)) (node (lf 1368103) (lf 132507192074449) (lf 1368103) (lf 1368103)) (node (lf 66524816023607) (lf 3326245) (lf 66524816023607) (lf 66524816023607)) (node (lf 5436448843) (lf 126454038577176) (lf 5436448843) (lf 5436448843))) (node (node (lf 204823) (lf 16242262243) (lf 204823) (lf 204823)) (node (lf 3288703019) (lf 133605831098546) (lf 3288703019) (lf 3288703019)) (node (lf 1414163272303001626) (lf 3178821) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 16174948553) (lf 133053121708086) (lf 16174948553) (lf 16174948553))) (node (node (lf 7969822190145161560200) (lf 66527500754985) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 63225878470707) (lf 136905573990584) (lf 63225878470707) (lf 63225878470707)) (node (lf 35738222010417) (lf 3309923) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852433429) (lf 1917034) (lf 7852433429) (lf 7852433429))) (node (node (lf 2214813719) (lf 1071985919098699946) (lf 2214813719) (lf 2214813719)) (node (lf 1548473) (lf 3449251) (lf 1548473) (lf 1548473)) (node (lf 598087) (lf 3375481) (lf 598087) (lf 598087)) (lf 8120901657)))) (node (node (node (node (lf 1204363) (lf 16711884953) (lf 1204363) (lf 1204363)) (node (lf 1318945) (lf 16108069068) (lf 1318945) (lf 1318945)) (node (lf 1396146674501828646) (lf 3277077) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 14564270279) (lf 3359103) (lf 14564270279) (lf 14564270279))) (node (node (lf 3422773267) (lf 122060556402848) (lf 3422773267) (lf 3422773267)) (node (lf 15503515783) (lf 1085498367650955440) (lf 15503515783) (lf 15503515783)) (node (lf 66524279021593) (lf 3211569) (lf 66524279021593) (lf 66524279021593)) (node (lf 15906480331) (lf 102265050841116) (lf 15906480331) (lf 15906480331))) (node (node (lf 100615582834835) (lf 128108608643271) (lf 100615582834835) (lf 100615582834835)) (node (lf 15973351590) (lf 136905641320661) (lf 15973351590) (lf 15973351590)) (node (lf 102816351084699) (lf 3408215) (lf 102816351084699) (lf 102816351084699)) (node (lf 7718215763) (lf 131953878499386) (lf 7718215763) (lf 7718215763))) (node (node (lf 221203) (lf 136355549880550) (lf 221203) (lf 221203)) (node (lf 12282388627) (lf 8658034801) (lf 12282388627) (lf 12282388627)) (node (lf 11806492703664302850080) (lf 3391851) (lf 11806492703664302850080) (lf 11806492703664302850080)) (lf 16443482325))) (node (node (node (lf 13356032135) (lf 190221686226970) (lf 13356032135) (lf 13356032135)) (node (lf 10805813401) (lf 16040943847) (lf 10805813401) (lf 10805813401)) (node (lf 101167352135846) (lf 3440927) (lf 101167352135846) (lf 101167352135846)) (node (lf 15638143177) (lf 3473791) (lf 15638143177) (lf 15638143177))) (node (node (lf 12013756563) (lf 1859683) (lf 12013756563) (lf 12013756563)) (node (lf 1400875) (lf 1666395641519816754) (lf 1400875) (lf 1400875)) (node (lf 136901614297241) (lf 3522871) (lf 136901614297241) (lf 136901614297241)) (node (lf 614471) (lf 136349911810076) (lf 614471) (lf 614471))) (node (node (lf 100065759912070) (lf 1071984270166999238) (lf 100065759912070) (lf 100065759912070)) (node (lf 62126769446953) (lf 66528305946681) (lf 62126769446953) (lf 62126769446953)) (node (lf 102816283967642) (lf 3539287) (lf 102816283967642) (lf 102816283967642)) (node (lf 16242073746) (lf 128655746220096) (lf 16242073746) (lf 16242073746))) (node (node (lf 102265051635858) (lf 1925227) (lf 102265051635858) (lf 102265051635858)) (node (lf 16308920467) (lf 3187075) (lf 16308920467) (lf 16308920467)) (node (lf 106115221553312) (lf 3375473) (lf 106115221553312) (lf 106115221553312)) (lf 188022394601494))) (node (node (node (lf 11476885643) (lf 14832803997) (lf 11476885643) (lf 11476885643)) (node (lf 12953329817) (lf 13577380161132188991568) (lf 12953329817) (lf 12953329817)) (node (lf 1515577) (lf 3195173) (lf 1515577) (lf 1515577)) (node (lf 630859) (lf 100065759117336) (lf 630859) (lf 630859))) (node (node (lf 10537312403) (lf 133606435250403) (lf 10537312403) (lf 10537312403)) (node (lf 15772115115) (lf 134156727894226) (lf 15772115115) (lf 15772115115)) (node (lf 1531963) (lf 3375425) (lf 1531963) (lf 1531963)) (node (lf 7583965257) (lf 126456051843126) (lf 7583965257) (lf 7583965257))) (node (node (lf 84628054252200188107210772) (lf 1071983720075411622) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1974449) (lf 13872528070709319761976) (lf 1974449) (lf 1974449)) (node (lf 12953559227) (lf 3318163) (lf 12953559227) (lf 12953559227)) (node (lf 6241853525) (lf 1572928) (lf 6241853525) (lf 6241853525))) (node (node (lf 6936696433977169445004) (lf 130307900137643) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1548467) (lf 3293443) (lf 1548467) (lf 1548467)) (node (lf 1745101) (lf 3277173) (lf 1745101) (lf 1745101)) (lf 8120901717))) (node (node (node (lf 14026907785) (lf 14967054545) (lf 14026907785) (lf 14026907785)) (node (lf 161631833489447) (lf 132507057856689) (lf 161631833489447) (lf 161631833489447)) (node (lf 66524279136297) (lf 3211559) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241755211) (lf 128653061865496) (lf 6241755211) (lf 6241755211))) (node (node (lf 3691192343) (lf 1892455) (lf 3691192343) (lf 3691192343)) (node (lf 7315365933) (lf 2007157) (lf 7315365933) (lf 7315365933)) (node (lf 1414163272302936090) (lf 3293509) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 1712329) (lf 136351656640566) (lf 1712329) (lf 1712329))) (node (node (lf 1269787) (lf 136905372803303) (lf 1269787) (lf 1269787)) (node (lf 63225878437907) (lf 136904768684216) (lf 63225878437907) (lf 63225878437907)) (node (lf 35738222010401) (lf 3342691) (lf 35738222010401) (lf 35738222010401)) (node (lf 14564368595) (lf 136355548954736) (lf 14564368595) (lf 14564368595))) (node (node (lf 270363) (lf 1941613) (lf 270363) (lf 270363)) (node (lf 1515669) (lf 3482023) (lf 1515669) (lf 1515669)) (node (lf 843847) (lf 3449251) (lf 843847) (lf 843847)) (lf 16711885013)))))
set_option maxRecDepth 65536 in
private def p2441957 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21419b83890615 0xf9e1c483368617 0xce21f4c0690109 0x8dc12743398606) (w 0xfb612d82d087d7 0xc16182838705c1 0xd8a1f7c389070d 0xfbc1be42ff85fe)) (q (w 0xdba1f7c2e106c7 0xb8414d83870712 0xfc618183128713 0xa0c18c837b06d5) (w 0x2dc06442838136 0x124051811286d7 0xfd61c882e087e7 0xfde17083030725))) (q (q (w 0x29c12a43138626 0xfee1b8834287f3 0xd121fec1bd0455 0xbf4196434586b2) (w 0xcb61c2833085fb 0xcba198c38d05c1 0x1c037438d87ee 0xdfc1a4406f80e2)) (q (w 0xc3a1a4c30f00e3 0x29408a43f785fa 0xc06180831087ff 0xc6c07182f50651) (w 0x26c17d831c85eb 0x5a606a816885f7 0xd1c188c38506a1 0xc7617f834a8637)))) (q (q (q (w 0xca6052829304a9 0xec21a3c0a50191 0xf9c1c3435182aa 0x9121c3c2e102ca) (w 0xd641c843e784b6 0x10060d482868723 0xdd2201c0cb018d 0x3f40a5437586fe)) (q (w 0xe04176440581ea 0x26c00083150703 0xdce1c28372880f 0xbb617782ed0001) (w 0xbbe08d811d0745 0xda2181c3030665 0xe141b3433386e2 0x48609083d486cf))) (q (q (w 0x5e21b0c37f06c1 0x40416f42038406 0x9a416c436985b2 0xe1605c80c886ff) (w 0x5b60b780fd02d9 0x5c400083810679 0xa4c1488238867b 0x6f60de81788703)) (q (w 0x602204c0f10229 0x79c15b440b830e 0xbd617a809a881b 0xaf2207c03d0109) (w 0x39c088441181e2 0xb841b182d48827 0xd8e188838a85ab 0xada20ac1970679))))) (q (q (q (q (w 0x71419e4417846e 0xe3c17044198396 0x5e21b8c371071f 0x80a102c2050402) (w 0x6e40de420383fe 0xe361c68108837b 0x42220dc3130109 0xe2c17043f787ee)) (q (w 0xb841c8834c8717 0x5fc20ec1f10723 0x108618983e8883f 0x10721a0c34102e1) (w 0xd641a6441d808a 0x108e1818392869b 0xcba0a0c2e10282 0x25c0b5432f8676))) (q (q (w 0x109614482e48677 0xb5a213c0450109 0x96c12042d787de 0x10a6016811087df) (w 0x602215c28f05c9 0x93c216c251001e 0x10c6136824e885f 0xb62219c1030295)) (q (w 0x3a415d443584be 0xcfc0b844378592 0xadc07d82bc82e3 0xd4e1ac8352867f) (w 0x422211c42305c1 0x108c09e4439808a 0xd0e1b883428847 0xd8e17083630419)))) (q (q (q (w 0xa821b8c17f0361 0x2c087443b84be 0xb9c1f6443d8222 0xbde17b800087db) (w 0x217cc2f90001 0xbcc00042f185e2 0xbce18a809a8003 0x26a18ac3170135)) (q (w 0xe4c170409b8632 0xc261ac830885c3 0xc52178c38305e1 0xdec04d43158706) (w 0xc5e1b6835a8137 0xbda000c36d0001 0xd5c0b842f786ae 0xbe619a82f882e3))) (q (q (w 0x5c218cc31d0481 0x7ca0b8c1fb03ee 0xc4403882110106 0x732041c38b0662) (w 0x6641b8431d8066 0xc7618e82b8866b 0xcaa1abc305066d 0x18c213435985ee)) (q (w 0xdb60f0840c86b7 0x78e15c81e30579 0xb921b8c31b0421 0xb1c21a437b8516) (w 0xe4e01681cc8707 0x8a2206c0a90225 0x10fe10c81bb0126 0x1062220c35702cd)))))) (q (q (q (q (q (w 0x18c2074443836e 0xe0e0ff8382888b 0xf4106831b03dd 0xd9218dc1c903fa) (w 0x5fc120820b06a6 0xd5c0b144478332 0x11260e4836286af 0x7ba225c17d0829)) (q (w 0xccc1a5444d807a 0x5fc11881ed04e2 0x842227c1c90332 0x3ec0a5445180d2) (w 0xfae14783ea88a7 0x9e222ac237067d 0xb0c1684457846e 0x6840cf81b085a3))) (q (q (w 0x95c0c482508343 0x53c07b814c88b3 0x11760de822888b7 0x7b2228c19908a1) (w 0x3c4087445f82fe 0x26c19180b288c3 0x45407a81128137 0x93c0c3842e8647)) (q (w 0x996132836888c7 0xab2232c2850541 0xb72233c33106ea 0x3940a544698256) (w 0x34205446b82b2 0x11b60e4845e8817 0x11b2232c1bd08c9 0xb2423443918722)))) (q (q (q (w 0x1036024840c88d3 0xaea237c0f10295 0xada238c2c901da 0xb2c16e431d863a) (w 0x34418a832688e7 0xc9e07d843281a3 0xbee06680cf05f5 0x5aa219c04507d1)) (q (w 0x7240f744758206 0x11e60e481ec88ef 0x10c223dc303027d 0x4941df447d846e) (w 0x120611b827c88ff 0x5e2241c06505f1 0xada242c219042e 0x7320f2c1e503be))) (q (q (w 0x2ec064448783be 0x7fc23282028913 0x122e06b80c688cb 0x11b20efc1df0725) (w 0x5221b8c1c906e2 0x69c0cd439381da 0x52a246c27d04f6 0x1ac03c448f81e6)) (q (w 0xa1c22b4037806e 0x124614680c488af 0x952089c0a50225 0x3d416e4493831e) (w 0x9ec0d3827c892b 0x126602281ee892f 0xf820f2c1e50639 0x79424a449b85d6))))) (q (q (q (q (w 0xbdc19241e58572 0x30c14980aa864b 0x28c06440c3818a 0x127608082b8892b) (w 0x60224fc28d018d 0x8dc12b44a188b2 0x12960bf83cc8947 0xaea253c0fd0291)) (q (w 0x7840e644a98062 0x129e07a84a683c3 0xa9a255c3810571 0x6640d844ad837a) (w 0x9561478254895f 0x12c6144828b0471 0x2c1b5c29106d5 0x12a6254848e8967))) (q (q (w 0x5e225ac0a7018d 0x31a0ddc1bb037e 0x12e617184b78016 0x16225dc25b0531) (w 0xa2c15140598026 0x66410742a384be 0x12fe0c7826c897b 0x13060c080050399)) (q (w 0x130e0cd80030301 0x986142826102f1 0xf72262c18d04d9 0x3ec08744c78332) (w 0xd1e14983468993 0xb92265c29305c9 0x2e406242918522 0x5cc10283fc899b)))) (q (q (q (w 0x133e01c805c87fb 0x9ac0c7819100b9 0x63e145843a80bb 0x111201bc159006d) (w 0xa2423241918112 0x134002804e84d7 0x9ec00c819a809b 0x3cc254401984f2)) (q (w 0x3ce1478456809f 0xc8a13dc28f08f9 0x8dc216443b8146 0x8c4121442d87d6) (w 0x3c12580aa8487 0x111614682e48497 0x31a05dc0bb0189 0x5fc1ed40c5813a))) (q (q (w 0x119601882bc88af 0x946128845904d9 0x9b612c817b0651 0xca61ed825b07c9) (w 0x27a1b6c36d0639 0x97c16d447d863e 0x1286250825685b7 0x9ca254c1990421)) (q (w 0x3c424e42738332 0x134e140833c89a3 0x53a169c25b05a5 0x3c40a4414f81ca) (w 0x1184005811089ab 0x28c06344d781e2 0x6340c582de89b3 0xc5618a847c8317))))))) (q (q (q (q (q (q (w 0x43a223c1c9088d 0x374084447d814a 0x2ee00180ba8213 0xe5a26dc063074d) (w 0x58a26ec045007a 0xe7226fc11b011a 0x474220439d811a 0x3ae075814a89c3)) (q (w 0xb72271c0a506d5 0x98415244e5840e 0x11ee23d82e084c3 0x8ac11382170375) (w 0x13a621f820509cf 0x13ae15e81e30399 0x13b6164813305b9 0x1382277c1bb0455))) (q (q (w 0x75416244e185d2 0xb160e0822c83ab 0x89c11482010375 0x13ce06e842289e3) (w 0xb4a098c1310675 0x19417642d385ce 0x10602082ec80cb 0x8a411582190405)) (q (w 0xabc0ea82b08433 0xb0a0eac3790466 0xd7c0ea42af83b6 0xb0e14482a483ab) (w 0x94e12a823d04a5 0x43a19dc2370941 0x89a27ac0f701fa 0x25427844f78406)))) (q (q (q (w 0x13e609484ce89e3 0xc1a071c35901c5 0x32c06240018002 0x9e01380e2860f) (w 0x38e02283f7084d 0xace15982b503c9 0xe5a15ac15702d1 0xe6a1acc2ef08fe)) (q (w 0x11da090c2ef0242 0x4a408842ef8692 0xe5e0ac84528693 0x1ca1fbc0d90845) (w 0x1232229c003000a 0xb2416e447f85c6 0x3b40a5448d826a 0x3740e482b089f7))) (q (q (w 0x9ee0b9827a89fb 0x13fe07b81030571 0xb5a280c0690795 0x11c209450384b6) (w 0x120614784808827 0x12ea216c28f0859 0x23c27444bb85ce 0x14160fe83a489d3)) (q (w 0x1172283c32905ad 0xb5a100c2270402 0xa4c128422783fa 0x141c1f0445d814a) (w 0x1426069816c8a0f 0x3540b6450b8132 0x34e069816e82db 0x10a209ec0610279))))) (q (q (q (q (w 0xbc23240338066 0x9ce1188272805f 0xed2214c4d109ad 0xb9c1f041218242) (w 0x134625e83dc88cb 0xe6a106c0690419 0xe52044c3a90112 0x11941f24395811a)) (q (w 0xe5604583948753 0xba61f282e907ad 0xf5a044c3950111 0x221cac3b10116) (w 0x11bc00b84d780d6 0x35c01144d589aa 0x1b603684d68047 0x2224dc49b07ad))) (q (q (w 0x4cc23944d7816a 0x8e407a82da88e7 0x35c152450d850a 0x6f410184b10a1a) (w 0x7b2258c2bb056e 0xc6622b83db0632 0x7d411c826b04b2 0x664138450d845e)) (q (w 0xfc0f7834b0666 0x4ac1ee83a50782 0x63c16d823704fe 0x7d411781bd0a1a) (w 0xc7425881c3040e 0x70c0f9403f8592 0x3d409a82bb09ba 0x9041b2834d0256)))) (q (q (q (w 0x96416dc22f02fe 0xb6416e831d07b6 0xfe01f82c9086a 0xf41e0812f0749) (w 0x3d415c434b808a 0x9641c183db05b6 0x7fc16382dd05b2 0x7ca01fc3e3007e)) (q (w 0x80c23941ff82fe 0xa8c15381a9095a 0x4cc15a41a984be 0x31c0d480ab0176) (w 0x2ee11082dc8157 0x5a40b78103084a 0x1112055c1330156 0x5a60b481030176))) (q (q (w 0x6a604283e909b5 0xa34055812d02d1 0x132416e40ab81aa 0x1c025412d8256) (w 0x29412b40038006 0x5a60e482108097 0xa8e12f826b0869 0x7cc0fa834b05b9)) (q (w 0xa8c1ed845708da 0xbac1f0803f0392 0x5e2151c3d705d2 0xa1410182650596) (w 0xafc156822f04f2 0x6540cc83dd0546 0xc441b980710422 0x724171830d061e)))))) (q (q (q (q (q (w 0xba417583e1007e 0x3e402d417987ae 0xf0410380950222 0xd6c01d834b074a) (w 0x22c0bc80850322 0x16e17483d70762 0x23401e82ef081d 0x2160fa8207074a)) (q (w 0x99424280930589 0xf8401f805b010a 0x16e1eb82e905d6 0xba41cb840505b9) (w 0xf2c03183b100be 0x8a042c05b00d2 0x88410f8203003a 0x16c03183b1010a))) (q (q (w 0xf5c17583e105d2 0x9ac11e84628047 0x80c011843e80b7 0x9e41ee408585d2) (w 0x8ec12c83190462 0x63c15081c907b6 0x7d401f82a90356 0x126c17482030372)) (q (w 0xa9401081ac82f3 0x80c0dc80230452 0xf72010c49b05d2 0x8413f8285089e) (w 0x5e40fa803f07b6 0x8624d82e90406 0xaa4010825f00b5 0xa34174849b007e)))) (q (q (q (w 0x18c1b840218936 0x6540d3818f07b6 0xfc04283b10042 0xba410181b903ea) (w 0x8c17240218936 0xba4010836880b7 0x8941098446810b 0x8c40428259053a)) (q (w 0xa2c14483db07ba 0x126c01f802300b6 0xf1a010c02105d2 0x404264402381ba) (w 0x16e1ac8120807f 0x7ca042c3070215 0xc4c0d441218392 0x9e40d2801882f3))) (q (q (w 0x10bc0c2824e831f 0x696126836a830b 0x63a0d3c1fd0899 0x23420741ab8802) (w 0x6e61a681f2835b 0xaea101c02f09d5 0x7ca07bc10301ee 0x89610881af835e)) (q (w 0x8061fe84850401 0x52a0e6c0310399 0x80e07684ff0406 0xaea100c0910401) (w 0x13e02780ed03c2 0x7860a480b70471 0xef41dc81c90951 0x9361f783cc8453))))) (q (q (q (q (w 0xcb409f80b1080d 0xd0c19a40b18716 0x6dc0da8340827f 0x93e04583ac836f) (w 0x43a08ac0e50229 0x841c5425f81ca 0xf2408e83c284cb 0xf5404583ae84d7)) (q (w 0x4c60ab813084f3 0xbca142c069078d 0x19417940418082 0x56c01080410836) (w 0x59c0a981190513 0x84182833702ca 0x23c02c411982b6 0x23e17181aa80b3))) (q (q (w 0x121421f809309ed 0x5960bf812082b7 0xd220d5c47707a5 0xfdc088428b81d2) (w 0x264069429d8076 0xa7614e841a81a7 0x3c408880fd08dd 0x2ae05580208223)) (q (w 0x82150c1290825 0x119428342a38266 0xa8e15183a8854b 0xa9215ac2e70a05) (w 0x1140ff42a5859a 0x2640b683a883ff 0x5b60fe82b48133 0x222143c2870031)))) (q (q (q (w 0x1342162c08700f2 0x5403d42c78a02 0xf2200ac07300de 0xb12037c399024a) (w 0xf0a039c087002a 0xfd41c3830107d2 0x9ae13583b2859b 0xeec1e8811d07bd)) (q (w 0xb0c13a849085b7 0xb0e1a883ca84eb 0xffa00ac01500f1 0x8bc11d82b101b2) (w 0xfcc00442e78552 0xeda150c1290542 0xb240f242e9808a 0x7b40bf82e883cb))) (q (q (w 0xe1400441ed83de 0x26e05e809a85d3 0x56e10c81bf02b5 0xe9a0dfc12f09c9) (w 0x7fa10cc06300d2 0x68c13841ff8392 0xa3c251419d833a 0xbbe0ab84fa85d7)) (q (w 0xe8a0abc1570725 0x6b41d04307811a 0xd340f7430d850a 0xe94280840e861f) (w 0xc6606584d88627 0x13ac018802d0221 0x10ea088c0f10822 0xa4c025432d8092)))))))) (q (q (q (q (q (q (q (w 0x106c01282108097 0x961fa835300ce 0x122a0d1c1a30505 0x10c1124283851a) (w 0x3d41ff41cb8396 0xcd6253847c844b 0xfc410982c507d1 0x6ac034834f0636)) (q (w 0x105c1f1839b03fa 0x4ac08084f507aa 0xb401580470052 0x2941a380b90012) (w 0xec28584e30786 0xf52014c47d07fe 0xe6c12c812b044e 0x3402482eb04a6))) (q (q (w 0xffc23e81170052 0xa6052850b0042 0xbca015c02105ad 0x19414c813b017e) (w 0xb840a0836f0606 0x49c06b83d1060a 0x94c05782590056 0x12dc00684950196)) (q (w 0x29401083230012 0xa406c83c30526 0xa2015c50b09c6 0xc015402d81ce) (w 0x144052802d0646 0x120c1b981d48057 0x125405781410716 0xac01683850012)))) (q (q (q (w 0xa4c052823f0042 0xa406c83c304de 0xae28584e307c6 0x7d40fe812d07a9) (w 0xae28580a50056 0xa4c052802d05d1 0x142c015839b065a 0xac07480288057)) (q (w 0x294205812c8053 0xae014823d0096 0xc8c01580d704a1 0x8f414980a5018e) (w 0x9b40f840298052 0x7f41fa82d7069a 0x4a4095839b07aa 0xffc23e803b022e))) (q (q (w 0xa4285802101d2 0xb6147833a8057 0xf8a025c343095d 0x12741f1405185d6) (w 0xaac15e83e280cb 0xc3a073c1c3045e 0x26401041278386 0x8415180d28133)) (q (w 0x264099816e81a7 0x34c055802101aa 0x26617080218132 0xe92055c0b708b5) (w 0x106c01d83c10516 0xc04031835b0322 0xe541d8802107ea 0x6414f80c280c7))))) (q (q (q (q (w 0x5d40bb80b90862 0x3ec077831d0012 0xb4125823705c6 0xb8c13d8286805b) (w 0xb2c0dd40c3846e 0xf42069c13509ca 0x42c1e040d5861a 0x32c25a84a1013a)) (q (w 0xdbc17e83e10536 0xb8c11e83050662 0x2209ac02109ba 0x6c00f80310022) (w 0x1ec03c8249048e 0x87403182b90576 0x841c440118446 0xb140a58178803f))) (q (q (w 0x7a40e7803100f2 0x7041bf80110376 0x3d40998223043a 0x137402680fd01fe) (w 0xb640c680d30256 0x46010821f0202 0x4416e82cb0379 0x2941344031843e)) (q (w 0x4416f818b04be 0x8a2026c031043e 0x4d402f8161084e 0x9a407d81030296) (w 0xc04132831104b2 0x9fc0c7802107ea 0x6cc171801f052e 0x9640c582dd01a6)))) (q (q (q (w 0xc410f801105be 0xc141b783d7009a 0x7e01883e10042 0x8f411d824906d5) (w 0x87c00882df003e 0x7240d78168803f 0xe6c1e1803d00d2 0x1c4132831107c6)) (q (w 0xc4a018c0210662 0xfd418080d3011a 0x7c01883a50042 0xb74111847501a6) (w 0xb74164821f0022 0x23a008c21f0022 0x6141ed401f8382 0x6cc171813f098a))) (q (q (w 0x7c1ee81c10022 0x19c0e5401f8042 0x13612683d08063 0xcb4052804705d1) (w 0x8dc1f182e305ce 0xf2c27e83c1003e 0x8dc1f181c9045e 0xb3c0854079803e)) (q (w 0xf0404e80450932 0x2dc262833504aa 0xe9406c8079034a 0x72423381a70562) (w 0xbf4117823707c6 0xcc403883e506ea 0x840e0801f0022 0xf6c22b824080f3)))))) (q (q (q (q (q (w 0x8bc1f080790652 0x70400f833106c2 0x9c2008c0210022 0xccc0be803109a6) (w 0xe3c025807106a6 0xf74263833107ea 0x744117801107c2 0x6cc0e0801f0376)) (q (w 0x8dc0f240118042 0x1e607483e2803f 0xf8a047c0ed07c5 0xb241f140d381de) (w 0x3b615c83e281d3 0xf8a077c2b707c5 0x8dc1f140fd8576 0x4ce154823c81ff))) (q (q (w 0xa5a09ac02102cd 0x3c41f1413b8042 0x586010816281e3 0x8ea0b1c0210535) (w 0xcfc1f141678552 0x5e6010838c82df 0xf8a0bec40907c5 0x8420e4185886e)) (q (w 0x63622a83e28317 0x20a0c7c3eb07c5 0x8418240838042 0x69601082d48323) (w 0xe2a0d3c0210661 0x841fa41ab8042 0x6ce010838e835f 0x5020ddc02105a1)))) (q (q (q (w 0x78c1f141418042 0x72e010841a837b 0xf8a0e7c31d07c5 0x841c841d188d2) (w 0x3ce07983e283ab 0x119a0f1c48f07c5 0x12ac1f141e98042 0x87621683e283e3)) (q (w 0xf8a10fc46107c5 0x84211422388e2 0x8a601084de844f 0xf8a11bc021070d) (w 0x12041f1423b89d6 0x91e010847a847b 0xb5a124c02109e5 0x84210424b8042))) (q (q (w 0x94621483e2849b 0xf8a017c02f07c5 0x13ec1f1425389aa 0x97e010836284ab) (w 0x1122134c2b307c5 0x84220426d8042 0x9ee27683e284e3 0x2c2101c20307c5)) (q (w 0x8420f40b18042 0x13e02783e284ff 0x4fa07bc0f707c5 0xdb41f1413f8042) (w 0xa5e010829c850f 0xd5a0f2c1e507c5 0x8416642998042 0xa7617783e28537))))) (q (q (q (q (w 0xf8a0abc15707c5 0x8401241118222 0xa61548028804b 0xf8a010c0210095) (w 0xa2c1f1404b891a 0x18e03183e28517 0xf8a016c02d07c5 0x7c1f140c38186)) (q (w 0xa8e13983cc803f 0x5360f184d70299 0x5e20f1c11b0531 0x96c12142a981ba) (w 0x3f415f81a48487 0x11dc03881a68557 0xade103804a8567 0x3ba15cc0d901f9))) (q (q (w 0x24c27340ef8386 0x41e05081068577 0x9b20c3c1870925 0xafc15c42bd8426) (w 0x71c0ed81e88573 0x76e225820a838f 0x2425080b90265 0xb260fa82b283d3)) (q (w 0x61e131818706d1 0x6ba0b0c11d02c1 0xb0c1eb41b98372 0xa5e08b829684c7) (w 0x70c01d817b03e5 0x1de01c807683e7 0x8a40d681390871 0x55409e41398236)))) (q (q (q (w 0xce42018134827b 0xb0e05380508453 0xb207dc0fb0475 0x3fc0b7823b04d2) (w 0x6f413080c2805b 0x11fc06080d3003e 0x132c008802d000e 0x1440c780ff051e)) (q (w 0x7e02880a50586 0x66c0e7800701f5 0x3fc1478497047a 0x125c261823c800f) (w 0x1c0ba801f051e 0x13040c6400781fe 0xa3c00c8173005b 0x62028c01f01fe))) (q (q (w 0x3fc147805102ee 0x3c14f80c68033 0x7c1478181043a 0x9dc0bb80f302ea) (w 0x7a007c0070032 0x12b2016c00f005a 0x11640c480f30182 0x7c07f828f02e6)) (q (w 0x3c003801904ee 0x5640754007805a 0x660ac8254801f 0xcbc21380270219) (w 0x68419e401f87e2 0x7ec0fb84150416 0x564129402d8392 0x30614b829880a3))))))) (q (q (q (q (q (q (w 0xe82061c20908bd 0x1212063c08d09d2 0x5e202cc22d00b2 0x8e2075c1a50572) (w 0x2a419140f384ea 0x3fe030824681f7 0x121a058c0b107b9 0x7440c2812b0066)) (q (w 0x96422b82448067 0xbfc24f82a7013a 0xa340d981c101ae 0x141415a416f87b6) (w 0x9c20b9c307073a 0x142c06a81730632 0x5ce0d7830105c6 0xcdc09a808d0749))) (q (q (w 0xf520bac3190322 0x5d41e6839b02da 0x6bc180850b01aa 0x35617181170252) (w 0xe9401e808d0499 0x3541f9817300de 0x50405780c880df 0xf541f38069013a)) (q (w 0x12941e183cd07a2 0x35421e80d900de 0xb8c28581b305fe 0xe92064c02b00df) (w 0xc040d680fb0092 0x3240378069035e 0x28c14140498796 0x4bc1f940498092)))) (q (q (q (w 0x98c14d406f8092 0x86c07c8015058a 0x4ac09680bb087a 0x1428584f5007e) (w 0x32c037804908a6 0x10ec005803b0972 0x12cc09982568017 0xb8c08a80a9001a)) (q (w 0x4d2006c0a90016 0x77c11680870616 0xfc02f80fd009e 0x12e406584f508d6) (w 0xec078802b0022 0x2a410f811702fa 0x142c00680630016 0x59401d8114801b))) (q (q (w 0x6bc1a683db0146 0x2c00682390222 0x2e00580a306d6 0xfb422f82bf01dd) (w 0xf44063824e801b 0x8e01183ba802b 0x44a01fc2e30999 0x1a41e14049844a)) (q (w 0x34c07480fc809f 0x40407a80fc80df 0x9240af82a88147 0x2ee18383d48153) (w 0x16e092802b00b5 0xc4a033c0670395 0xf92063c1af0602 0xb72064c3a503fa))))) (q (q (q (q (w 0x103a069c405064e 0x34a06ac1af0602 0x35606a80d380be 0xe9406481f5018e) (w 0x72401881da818f 0xe940fc80530242 0x44043822d0426 0x6bc1a9834d03ea)) (q (w 0x34c0e540c9818e 0x39e06c80e681a7 0x31c0fe850b0175 0x18c0c3848481df) (w 0x440638087045a 0xb8c0fa80c901de 0x90407381b881e3 0x3c412c83cd094a))) (q (q (w 0x42c04e827b06d2 0x2640d3832f06c2 0x154029808d02f2 0x32407781d10782) (w 0x14e1d280c703ea 0x1560d7812701d5 0x31e01e80530565 0xe72064c27f0799)) (q (w 0x322073c0c904fe 0xd2077c12500b6 0xc2402b81dd0002 0x1d40d781a500ce) (w 0x1541e0400180c6 0xf940778000806b 0xf92000c0c700a6 0x14c00080e700b6)))) (q (q (q (w 0xd4046802a80ab 0x31c00080e700aa 0x142c01e805307ca 0x31c0198001874a) (w 0x46c01381788057 0xcdc197804f0272 0x64404c81cb0602 0x9e1e0803d035e)) (q (w 0x86c1108037090d 0x18c01380d50446 0x9e01580c70002 0xae114809d0215) (w 0xb7407c821b00e5 0x28c07b806f01fa 0x1c40f781c30446 0xcc07484dd034e))) (q (q (w 0x31c013800100a6 0x7a2000c3a50a16 0xd1c2068113008e 0x41718229022e) (w 0xbdc1904027814a 0x43408f80a10067 0x26419780dd0212 0x3e035800e806b)) (q (w 0xa201bc2a10001 0xda013c099004e 0x20c0ca827d0172 0xf6c0bf82e30392) (w 0x20a023c02702ce 0xf6c0bf84c70392 0x9e013804700a7 0xf2a023c0450781)))))) (q (q (q (q (q (w 0x21202ac3c10866 0xf5c02284e1023a 0x26419782e30782 0x16e0ff83c080af) (w 0x19e0d7834d07b6 0x1141f2820701a5 0x41e0805500ae 0x9e01381af0602)) (q (w 0x7d403e82bd0459 0xd3404384790372 0x85202bc1c9035e 0x8341608169033e) (w 0x6fc07083e500d2 0x8cc15882ad057e 0xbdc1aa835d0656 0x1d402b817f05da))) (q (q (w 0xd341ca81c90062 0x6ac1b981af06a6 0xfc01b406b820a 0x9bc035403781ae) (w 0xfe0008011004e 0x84c03e82c90459 0x131c0e4820b02d2 0x1ae0d78353010e)) (q (w 0xfe0138011007e 0x82c15681d90895 0x8b41ae82130466 0xacc01881f505ee) (w 0x21c02d81c900ae 0xdcc0d78353069a 0x9bc1e080450356 0x1ac013803f0022)))) (q (q (q (w 0x1422013c0270022 0x9c01fc001012e 0x4a403c810e804f 0x15e0138001014a) (w 0xae171832f0055 0x12a02dc0270031 0x4111800f090e 0x5640f0400f804e)) (q (w 0x12e0138203011e 0x13c015824d04d5 0xf0402280990396 0xb1a035c0570057) (w 0x8b410982650622 0x44003806b040e 0x401380630122 0x8d417c835e80d7))) (q (q (w 0xf6c1f0803107de 0xd34013845707ca 0xdc0d38361035e 0x9bc03582650622) (w 0x75c17c81b6806f 0xb1c2578031001a 0xf941ed83e107ba 0x8e4013816f08ae)) (q (w 0x6bc1a9834d068a 0x1ac01b819106fa 0x9c15b400d8056 0x36285800d0002) (w 0x2e013800b00a1 0x1140e5805f00b5 0x18c006800b0782 0x340008131004e))))) (q (q (q (q (w 0x3dc00e807a801b 0x7d410281ef0386 0x21c0088027045a 0x760008039001a) (w 0xc440038213058d 0x18a015c02704ca 0x1140158027003a 0xae1e081af069a)) (q (w 0x4145803b0039 0x15c015401d804e 0x400984f88057 0x9c031800d010e) (w 0x9c031821b090a 0xd340138063003a 0x404143401d835e 0x35c15380f300ba))) (q (q (w 0x34043801105c6 0x18c00080390056 0x7cc0514037804e 0x4c02c84cf0326) (w 0x401c803704ce 0xd3400680870022 0x121410d802b035e 0x3aa01bc02700c6)) (q (w 0x9fc0e183d9023a 0x8b40fa81ed0192 0xd340438011006e 0xf04022802b035e) (w 0xadc0068027003a 0xa0a00ec0270002 0x7400c806d014e 0x133a015c02700c6)))) (q (q (q (w 0x400c81cd0146 0x4c0068087004e 0x410d8217090a 0x6013801d00c6) (w 0x6425f83f900d9 0x62c0bd82e3004e 0xac000822d03ea 0x2c1e080870022)) (q (w 0x340138063003a 0x9c02580628003 0x18c0078001003a 0x601f801d004e) (w 0xdea005c03b0091 0x2c0e5400d8002 0x3e00082908017 0x10aa008c0010889))) (q (q (w 0x1a400540138002 0x54c06780408033 0x3741138119049a 0x7603483bf07be) (w 0xf2a013c0cf0511 0x8c07140198032 0xf2c03483bb05b6 0x1382011c00d0032)) (q (w 0x9e0a983c1004e 0x8c01382490781 0x641e58069003a 0x13a405d401d801a) (w 0xbb41aa402384f2 0x71c158821501be 0x8440cf845d045e 0x9b40e481af06a6))))))))) (q (q (q (q (q (q (w 0x34132837300d2 0x9e00e83cb0116 0x1141e580690151 0x7600e80270782) (w 0x93400580450769 0xd2013c3c3009e 0xc401483c1008a 0x8fc0d7834d06a6)) (q (w 0x7600e83d50786 0x2c12680450775 0x2e00683c7050a 0x41a014c0010995) (w 0x33c01282f50066 0xf142708199019a 0xcbc1e483b304d6 0x11c12640258132))) (q (q (w 0x2c0038019004a 0x2e013801d047e 0x2341ca84e90731 0x5200cc0010016) (w 0x13d403b40158002 0x12400b801b0006 0x2941498489068e 0x2c1ca8013010e)) (q (w 0x1e00e80068007 0x2341ca84e9073d 0x7ac01040138002 0x70c0e981b70556) (w 0xd4c163845105f2 0x5e406c80db035e 0x5400983e5023a 0xf04022801d0032)))) (q (q (q (w 0x340058003000e 0xc94059400387ae 0x2e00082e4800f 0xaea006c15501fd) (w 0x974125801383ea 0x49413880d10002 0x98c0a98201074a 0x5e00083cb052a)) (q (w 0x8041d8809b0019 0x8dc0928123074a 0x41e580170532 0xf94001826f07b6) (w 0x4f406f80b08033 0xe9410083b100c2 0x5c14c81250246 0xf2c1ed80990606))) (q (q (w 0x41f280030032 0x58c05f81a2802f 0x96c091815d0976 0x2f406f80068033) (w 0x264181800d027a 0x6400982a4800f 0xf6c0c8836f04c6 0x36000826f07c2)) (q (w 0x1c1d284e90761 0x3414c8237024a 0xf2c00183e504de 0xc52003c001002e) (w 0xf2c0a9811d0246 0x674140813a801b 0x7640c183408027 0x9c415282d305f6))))) (q (q (q (q (w 0x90c0c8837d001a 0xf6c1ee823107de 0x361f081a706c2 0x58409180cd0629) (w 0x4c0068299046e 0x1c1ee82310486 0xd9c1ed83e10652 0x99419b836f06c2)) (q (w 0xf940018191034e 0xf9a003c3d7002e 0xb4c0bf8123013e 0x3415784bc801b) (w 0xd7c1bc831f046a 0x115c1f782f905e2 0xf84021810507b6 0x6441be800702de))) (q (q (w 0x69c1b081af06a6 0x14041f280030396 0x1e0d7830100aa 0x84c01e84f10735) (w 0x9341e7804f097a 0x40d783530786 0x1e003800f001b 0x7540bf80310059)) (q (w 0x6bc1a9834d068a 0xf6404081648027 0xe7200bc1af069a 0x1c04583ab09d2) (w 0x4c00cc0010006 0x5e0018007002e 0x106200dc07f000d 0x844040827f03f6)))) (q (q (q (w 0x65c0b881ba803b 0xdf412f820f038a 0xd740d783530322 0x30a010c31706ee) (w 0x840d0801d02e2 0xd4c1a6834506ba 0x72010c17f035e 0x5fc25e81990342)) (q (w 0x84422181b0803b 0x8c003402582fe 0x20413f40238002 0x21c0e0822b03ea) (w 0x8411a40278002 0x6bc1a98345003a 0x96c22b83ef003b 0x9c0d38361002a))) (q (q (w 0x5c00c80230036 0x7200ac003000e 0xd841e8804d04b6 0x13c00981a7004e) (w 0x5425283cd07aa 0x13c2001c003000e 0x427440078002 0x5600084ee8027)) (q (w 0xaea00bc00102b5 0x142c00140018002 0x6604980168007 0x98c0f180950731) (w 0x6a200dc50b0126 0xf0c00d8045002e 0xc04c83f10a16 0x2641f884328037)))))) (q (q (q (q (q (w 0x21c00b401b8036 0x6c28583950006 0x36285800c8037 0x30200ec01b0781) (w 0x142c00c806904c6 0x8640da80248043 0xf1400c8199027e 0x6bc1a981b307f6)) (q (w 0x76010801c8033 0xc007800d0032 0xf4400e83c6801b 0xf6c2858003001a) (w 0x79c00a400d8052 0x22410381bf000e 0xc043850b002e 0x4400d800d0782))) (q (q (w 0xa003c1370007 0x23c001400d8156 0x5e05b8002802b 0xa00cc1470005) (w 0x52c001401b8292 0x8605a8002803b 0xa011c1430005 0x3940014025828a)) (q (w 0xae0a78002804f 0xa016c2510005 0xa74001403388b6 0xde0ab8002806b) (w 0xa01cc1110005 0x1c00f4003829a 0x8c08181f0800f 0x8e08180ec803f)))) (q (q (q (w 0xf6a01dc2a3079d 0xccc05783dd04e6 0x36019800d0366 0xd201ec4e107ad) (w 0xf41f2403f801a 0x3140228006807b 0xe001801f0782 0x5c11c80150475)) (q (w 0x2640068003000a 0x32c01e83c08007 0xe019803f0006 0x6bc18084270781) (w 0x1e011801a800b 0xe001805f0009 0x400981f501cd 0x61ca83c1008a))) (q (q (w 0x160338003006a 0x64012806502d5 0x8e40018037010e 0x40028067001e) (w 0x5941ed40018006 0x2c1c081e48007 0x101a000c00100ce 0xa6411b80ad019a)) (q (w 0xccc285803b07c2 0x160a880af0366 0x6bc1a680810005 0xc411c8039000a) (w 0x6bc1a9834d003a 0x4013800f0002 0xe00880010056 0x22002c00f00a5))))) (q (w 0x4002802d005e 0xc010800f0472 0x1403c80068007 0xc00782390002) (w 0x52 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2441957 : (runProg 5 (evenMask 217) (s2441957,get4 s2441957 0) p2441957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h31 h43 h55 h59 h61 h62 h79 h84 h86 h95 h103 h107 h109 h112 h123 h125 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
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
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u39 := (R (R (R Z4113 u62 62) u103 103) u126 126)
  have u45 := (R (R (R Z4132 u62 62) u109 109) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u8 := (R u39 (R u15 (R u7 Z309 7) 15) 39)
  have u5 := (R u39 (R u15 (R u7 Z315 7) 15) 39)
  have u3 := (R u39 (R u15 (R u7 Z318 7) 15) 39)
  have u23 := (R u39 (R u15 (R u7 Z320 7) 15) 39)
  have u90 := (R (R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u84 84) u86 86) u114 114)
  have u26 := (R u90 Z1288 90)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u72 := (R (R (R Z3917 u8 8) u62 62) u126 126)
  have u87 := (R (R (R Z4033 u23 23) u62 62) u126 126)
  have good : Claims4 f s2441957 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17) u33 33),(R u112 Z2262 112),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17) u33 33)⟩,⟨(R u15 (R u7 Z729 7) 15),Z2756,(R u15 (R u7 Z729 7) 15),(R u15 (R u7 Z729 7) 15)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z3337,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R (R (R Z1794 u97 97) u103 103) u107 107),Z3866,(R (R (R Z1794 u97 97) u103 103) u107 107),(R (R (R Z1794 u97 97) u103 103) u107 107)⟩⟩,⟨⟨(R u72 Z393 72),(R u112 Z2468 112),(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R (R (R Z940 u3 3) u17 17) u23 23),(R Z2906 u128 128),(R (R (R Z940 u3 3) u17 17) u23 23),(R (R (R Z940 u3 3) u17 17) u23 23)⟩,⟨Z1404,Z3505,Z1404,Z1404⟩,⟨(R u34 Z1916 34),Z3936,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z2615 u55 55) u59 59),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u87 Z1156 87),Z2968,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3641,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u112 (R u72 Z2057 72) 112),(R (R Z4049 u62 62) u126 126),(R u112 (R u72 Z2057 72) 112),(R u112 (R u72 Z2057 72) 112)⟩⟩,⟨⟨(R u15 Z621 15),Z2679,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1256 u17 17) u26 26),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z1623,Z3787,Z1623,Z1623⟩,⟨(R u98 Z2148 98),(R (R Z4164 u62 62) u126 126),(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u45 Z2281 45),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u15 Z778 15),(R u127 Z2834 127),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3437,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u98 Z1828 98),Z3881,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R u65 Z434 65),(R (R u112 Z2485 112) u128 128),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z963,Z2912,Z963,Z963⟩,⟨(R u90 Z1423 90),Z3559,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u98 Z1943 98),Z3946,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨Z546,Z2624,Z546,Z546⟩,⟨(R (R u87 (R Z1181 u71 71) 87) u95 95),(R u90 Z2995 90),(R (R u87 (R Z1181 u71 71) 87) u95 95),(R (R u87 (R Z1181 u71 71) 87) u95 95)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3719,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u45 (R u43 Z2076 43) 45),Z4063,(R u45 (R u43 Z2076 43) 45),(R u45 (R u43 Z2076 43) 45)⟩⟩,⟨⟨(R u45 (R u15 Z634 15) 45),(R (R Z2696 u84 84) u114 114),(R u45 (R u15 Z634 15) 45),(R u45 (R u15 Z634 15) 45)⟩,⟨(R u90 Z1265 90),(R u63 Z3271 63),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3806,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,Z2166⟩⟩,⟨⟨⟨(R Z139 u71 71),(R (R (R u45 Z2302 45) u47 47) u61 61),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u112 Z816 112),(R u127 (R u87 Z2847 87) 127),(R u112 Z816 112),(R u112 Z816 112)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3465,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1841 98),Z3885,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨(R u65 Z450 65),Z2499,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1032,(R (R Z2938 u59 59) u61 61),Z1032,Z1032⟩,⟨(R u90 Z1432 90),Z3591,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z3960 u62 62) u126 126),(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R (R u39 Z1979 39) u47 47) u55 55)⟩⟩,⟨⟨Z565,(R Z2642 u123 123),Z565,Z565⟩,⟨(R (R Z1205 u8 8) u23 23),(R Z3092 u59 59),(R (R Z1205 u8 8) u23 23),(R (R Z1205 u8 8) u23 23)⟩,⟨Z1500,Z3735,Z1500,Z1500⟩,⟨Z2117,Z4075,Z2117,Z2117⟩⟩,⟨⟨(R (R Z668 u79 79) u109 109),(R (R Z2721 u55 55) u61 61),(R (R Z668 u79 79) u109 109),(R (R Z668 u79 79) u109 109)⟩,⟨Z1274,Z3319,Z1274,Z1274⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3830,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,(R (R (R u43 Z2195 43) u47 47) u59 59)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R u112 Z2370 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u112 (R u72 Z823 72) 112),(R Z2881 u55 55),(R u112 (R u72 Z823 72) 112),(R u112 (R u72 Z823 72) 112)⟩,⟨Z1399,Z3491,Z1399,Z1399⟩,⟨(R u45 (R u39 Z1866 39) 45),Z3924,(R u45 (R u39 Z1866 39) 45),(R u45 (R u39 Z1866 39) 45)⟩⟩,⟨⟨(R u90 Z497 90),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u87 Z1065 87),(R (R Z2960 u123 123) u125 125),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z1453,Z3619,Z1453,Z1453⟩,⟨(R u112 Z2051 112),Z4045,(R u112 Z2051 112),(R u112 Z2051 112)⟩⟩,⟨⟨Z613,Z2647,Z613,Z613⟩,⟨Z1235,(R (R Z3118 u123 123) u128 128),Z1235,Z1235⟩,⟨(R u90 Z1532 90),Z3763,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u34 Z2131 34),Z4156,(R u34 Z2131 34),(R u34 Z2131 34)⟩⟩,⟨⟨Z720,(R Z2747 u125 125),Z720,Z720⟩,⟨(R u90 (R u82 Z1322 82) 90),Z3327,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3849,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,(R u43 Z2227 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u112 Z2266 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 (R u7 Z735 7) 15),(R (R Z2778 u50 50) u62 62),(R u15 (R u7 Z735 7) 15),(R u15 (R u7 Z735 7) 15)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z3339,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u34 Z1801 34),Z3868,(R u34 Z1801 34),(R u34 Z1801 34)⟩⟩,⟨⟨(R u72 (R Z403 u71 71) 72),(R u112 Z2470 112),(R u72 (R Z403 u71 71) 72),(R u72 (R Z403 u71 71) 72)⟩,⟨(R u87 Z960 87),(R Z2907 u128 128),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z1412,Z3521,Z1412,Z1412⟩,⟨(R u34 Z1917 34),Z3938,(R u34 Z1917 34),(R u34 Z1917 34)⟩⟩,⟨⟨(R u43 (R u15 Z525 15) 43),(R (R Z2616 u55 55) u59 59),(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,⟨(R (R u87 (R Z1176 u71 71) 87) u95 95),(R (R (R Z2990 u26 26) u50 50) u62 62),(R (R u87 (R Z1176 u71 71) 87) u95 95),(R (R u87 (R Z1176 u71 71) 87) u95 95)⟩,⟨Z1478,Z3684,Z1478,Z1478⟩,⟨Z2064,Z4050,Z2064,Z2064⟩⟩,⟨⟨(R u45 (R u15 Z622 15) 45),Z2681,(R u45 (R u15 Z622 15) 45),(R u45 (R u15 Z622 15) 45)⟩,⟨(R (R Z1260 u17 17) u26 26),(R u127 Z3260 127),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R Z1629 u31 31),Z3789,(R Z1629 u31 31),(R Z1629 u31 31)⟩,⟨(R u98 Z2151 98),(R (R Z4166 u62 62) u126 126),(R u98 Z2151 98),(R u98 Z2151 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R u45 Z2297 45) u47 47) u61 61),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u15 Z780 15),(R u127 Z2837 127),(R u15 Z780 15),(R u15 Z780 15)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3460,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R u98 Z1836 98),Z3882,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨(R u65 Z443 65),(R (R u112 Z2486 112) u128 128),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z2932,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u90 Z1424 90),Z3560,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u98 Z1948 98),Z3955,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨(R (R Z560 u79 79) u107 107),Z2630,(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,⟨Z1182,(R u90 Z3007 90),Z1182,Z1182⟩,⟨(R (R Z1496 u95 95) u125 125),Z3721,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u45 (R u43 Z2077 43) 45),(R (R Z4064 u62 62) u126 126),(R u45 (R u43 Z2077 43) 45),(R u45 (R u43 Z2077 43) 45)⟩⟩,⟨⟨Z650,(R (R Z2697 u84 84) u114 114),Z650,Z650⟩,⟨(R u90 Z1267 90),(R u63 Z3273 63),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z1655 u95 95) u128 128),Z3813,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,(R u43 Z2172 43)⟩⟩,⟨⟨⟨(R u72 Z185 72),Z2329,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u112 (R u72 Z818 72) 112),(R u127 (R u87 Z2850 87) 127),(R u112 (R u72 Z818 72) 112),(R u112 (R u72 Z818 72) 112)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3467,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1850,Z3886,Z1850,Z1850⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1046 u5 5) u17 17) u23 23),Z2948,(R (R (R Z1046 u5 5) u17 17) u23 23),(R (R (R Z1046 u5 5) u17 17) u23 23)⟩,⟨(R u90 Z1433 90),Z3596,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2011,Z4034,Z2011,Z2011⟩⟩,⟨⟨Z572,(R Z2644 u123 123),Z572,Z572⟩,⟨(R u87 (R u72 Z1216 72) 87),(R Z3093 u59 59),(R u87 (R u72 Z1216 72) 87),(R u87 (R u72 Z1216 72) 87)⟩,⟨Z1502,Z3739,Z1502,Z1502⟩,⟨(R u34 Z2122 34),Z4076,(R u34 Z2122 34),(R u34 Z2122 34)⟩⟩,⟨⟨(R (R Z670 u79 79) u109 109),(R (R Z2726 u55 55) u61 61),(R (R Z670 u79 79) u109 109),(R (R Z670 u79 79) u109 109)⟩,⟨Z1280,Z3323,Z1280,Z1280⟩,⟨(R u98 Z1735 98),Z3835,(R u98 Z1735 98),(R u98 Z1735 98)⟩,(R (R (R u43 Z2196 43) u47 47) u59 59)⟩⟩,⟨⟨⟨(R u72 Z275 72),(R u112 Z2462 112),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R Z2884 u55 55),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50)⟩,⟨Z1400,Z3493,Z1400,Z1400⟩,⟨(R (R (R Z1900 u97 97) u103 103) u109 109),Z3925,(R (R (R Z1900 u97 97) u103 103) u109 109),(R (R (R Z1900 u97 97) u103 103) u109 109)⟩⟩,⟨⟨Z512,(R (R (R Z2538 u81 81) u97 97) u114 114),Z512,Z512⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z2961 u123 123) u125 125),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3620,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u112 (R u72 Z2052 72) 112),Z4046,(R u112 (R u72 Z2052 72) 112),(R u112 (R u72 Z2052 72) 112)⟩⟩,⟨⟨Z614,Z2652,Z614,Z614⟩,⟨Z1247,(R (R Z3119 u123 123) u128 128),Z1247,Z1247⟩,⟨Z1606,Z3771,Z1606,Z1606⟩,⟨(R u34 Z2134 34),(R (R Z4157 u62 62) u126 126),(R u34 Z2134 34),(R u34 Z2134 34)⟩⟩,⟨⟨Z723,(R Z2748 u125 125),Z723,Z723⟩,⟨(R u90 (R u82 Z1323 82) 90),Z3328,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z1746,Z3854,Z1746,Z1746⟩,(R u43 Z2231 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u112 Z2267 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z2782,(R (R (R u15 Z747 15) u31 31) u47 47),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1341,Z3341,Z1341,Z1341⟩,⟨(R u98 Z1826 98),Z3875,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R u1 Z421 1),(R (R u112 Z2482 112) u128 128),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u87 Z961 87),(R Z2909 u128 128),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1413,Z3524,Z1413,Z1413⟩,⟨(R u98 Z1932 98),(R (R Z3939 u62 62) u126 126),(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨(R u43 (R u15 Z531 15) 43),(R (R Z2619 u55 55) u59 59),(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,⟨(R (R u87 (R Z1179 u71 71) 87) u95 95),(R (R (R Z2991 u26 26) u50 50) u62 62),(R (R u87 (R Z1179 u71 71) 87) u95 95),(R (R u87 (R Z1179 u71 71) 87) u95 95)⟩,⟨Z1481,Z3686,Z1481,Z1481⟩,⟨(R u45 (R u43 Z2065 43) 45),Z4060,(R u45 (R u43 Z2065 43) 45),(R u45 (R u43 Z2065 43) 45)⟩⟩,⟨⟨(R u15 Z630 15),Z2690,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u90 Z1262 90),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z1630 u31 31),Z3791,(R Z1630 u31 31),(R Z1630 u31 31)⟩,⟨(R u98 Z2157 98),(R (R Z4167 u62 62) u126 126),(R u98 Z2157 98),(R u98 Z2157 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R u45 Z2299 45) u47 47) u61 61),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u15 Z783 15),(R u127 (R u87 Z2841 87) 127),(R u15 Z783 15),(R u15 Z783 15)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3462,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R u98 Z1837 98),Z3883,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R u65 Z447 65),(R (R u112 Z2487 112) u128 128),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u18 Z981 18),(R (R Z2933 u59 59) u61 61),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1427,Z3575,Z1427,Z1427⟩,⟨Z1955,Z3957,Z1955,Z1955⟩⟩,⟨⟨(R (R Z561 u79 79) u107 107),Z2636,(R (R Z561 u79 79) u107 107),(R (R Z561 u79 79) u107 107)⟩,⟨Z1197,Z3071,Z1197,Z1197⟩,⟨(R (R Z1497 u95 95) u125 125),Z3722,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R (R (R Z2112 u97 97) u107 107) u109 109),Z4073,(R (R (R Z2112 u97 97) u107 107) u109 109),(R (R (R Z2112 u97 97) u107 107) u109 109)⟩⟩,⟨⟨Z652,(R (R Z2699 u84 84) u114 114),Z652,Z652⟩,⟨(R u90 Z1268 90),Z3317,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z1656 u95 95) u128 128),Z3823,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,(R (R (R u43 Z2191 43) u47 47) u59 59)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z2355 u48 48) u62 62),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u112 (R u72 Z821 72) 112),Z2859,(R u112 (R u72 Z821 72) 112),(R u112 (R u72 Z821 72) 112)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3488,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1852,Z3918,Z1852,Z1852⟩⟩,⟨⟨(R (R Z484 u2 2) u26 26),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z484 u2 2) u26 26),(R (R Z484 u2 2) u26 26)⟩,⟨(R u87 Z1063 87),Z2958,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R u90 Z1436 90),Z3613,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u39 Z2014 39),Z4035,(R u39 Z2014 39),(R u39 Z2014 39)⟩⟩,⟨⟨Z584,(R Z2645 u123 123),Z584,Z584⟩,⟨(R u87 Z1217 87),(R Z3094 u59 59),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z1503,Z3742,Z1503,Z1503⟩,⟨(R u34 Z2125 34),Z4077,(R u34 Z2125 34),(R u34 Z2125 34)⟩⟩,⟨⟨Z671,Z2733,Z671,Z671⟩,⟨(R u90 (R u82 Z1316 82) 90),Z3324,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u98 Z1736 98),Z3837,(R u98 Z1736 98),(R u98 Z1736 98)⟩,Z2223⟩⟩,⟨⟨⟨(R u72 Z288 72),(R u112 Z2463 112),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z917,Z2891,Z917,Z917⟩,⟨Z1401,Z3496,Z1401,Z1401⟩,⟨(R u34 Z1906 34),Z3934,(R u34 Z1906 34),(R u34 Z1906 34)⟩⟩,⟨⟨(R u43 (R u15 Z519 15) 43),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,⟨(R u18 Z1077 18),(R (R Z2964 u123 123) u125 125),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3632,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u112 Z2054 112),Z4047,(R u112 Z2054 112),(R u112 Z2054 112)⟩⟩,⟨⟨Z617,Z2656,Z617,Z617⟩,⟨Z1248,(R (R Z3120 u123 123) u128 128),Z1248,Z1248⟩,⟨Z1617,Z3773,Z1617,Z1617⟩,⟨(R u34 Z2137 34),(R (R Z4161 u62 62) u126 126),(R u34 Z2137 34),(R u34 Z2137 34)⟩⟩,⟨⟨(R u15 Z725 15),(R Z2752 u125 125),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z3333,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R u43 (R u39 Z1751 39) 43),Z3858,(R u43 (R u39 Z1751 39) 43),(R u43 (R u39 Z1751 39) 43)⟩,(R u43 Z2233 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u112 Z2268 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z777,(R (R (R Z2805 u86 86) u114 114) u126 126),Z777,Z777⟩,⟨(R (R Z1363 u31 31) u59 59),Z3417,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R u98 Z1827 98),Z3880,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R u1 Z423 1),(R (R u112 Z2484 112) u128 128),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u87 Z962 87),(R Z2910 u128 128),(R u87 Z962 87),(R u87 Z962 87)⟩,⟨Z1414,Z3546,Z1414,Z1414⟩,⟨(R u98 Z1937 98),Z3945,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨Z541,Z2623,Z541,Z541⟩,⟨(R (R u87 (R Z1180 u71 71) 87) u95 95),Z2994,(R (R u87 (R Z1180 u71 71) 87) u95 95),(R (R u87 (R Z1180 u71 71) 87) u95 95)⟩,⟨Z1490,Z3718,Z1490,Z1490⟩,⟨(R u43 Z2067 43),Z4061,(R u43 Z2067 43),(R u43 Z2067 43)⟩⟩,⟨⟨(R u45 (R u15 Z631 15) 45),(R (R Z2695 u84 84) u114 114),(R u45 (R u15 Z631 15) 45),(R u45 (R u15 Z631 15) 45)⟩,⟨(R u90 Z1264 90),(R u63 Z3269 63),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z1631 u31 31),Z3803,(R Z1631 u31 31),(R Z1631 u31 31)⟩,(R u98 Z2160 98)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R u45 Z2300 45) u47 47) u61 61),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u72 Z814 72),(R u127 Z2843 127),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3463,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1839 98),Z3884,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R u65 Z449 65),Z2488,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1023,(R (R Z2934 u59 59) u61 61),Z1023,Z1023⟩,⟨Z1430,Z3579,Z1430,Z1430⟩,⟨(R u39 (R u7 Z1971 7) 39),Z3959,(R u39 (R u7 Z1971 7) 39),(R u39 (R u7 Z1971 7) 39)⟩⟩,⟨⟨(R (R Z563 u79 79) u107 107),(R Z2641 u123 123),(R (R Z563 u79 79) u107 107),(R (R Z563 u79 79) u107 107)⟩,⟨Z1200,Z3087,Z1200,Z1200⟩,⟨(R (R Z1499 u95 95) u125 125),Z3724,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R (R (R Z2116 u97 97) u107 107) u109 109),Z4074,(R (R (R Z2116 u97 97) u107 107) u109 109),(R (R (R Z2116 u97 97) u107 107) u109 109)⟩⟩,⟨⟨(R (R Z667 u79 79) u109 109),Z2700,(R (R Z667 u79 79) u109 109),(R (R Z667 u79 79) u109 109)⟩,⟨(R u90 Z1271 90),Z3318,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R (R Z1657 u95 95) u128 128),Z3826,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,(R (R (R u43 Z2193 43) u47 47) u59 59)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R u112 Z2368 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u112 Z822 112),(R Z2880 u55 55),(R u112 Z822 112),(R u112 Z822 112)⟩,⟨Z1394,Z3489,Z1394,Z1394⟩,⟨(R u45 (R u39 Z1854 39) 45),Z3923,(R u45 (R u39 Z1854 39) 45),(R u45 (R u39 Z1854 39) 45)⟩⟩,⟨⟨(R u90 Z491 90),Z2525,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u87 Z1064 87),(R (R Z2959 u123 123) u125 125),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z1447,Z3614,Z1447,Z1447⟩,⟨(R u39 Z2017 39),Z4044,(R u39 Z2017 39),(R u39 Z2017 39)⟩⟩,⟨⟨Z588,(R Z2646 u123 123),Z588,Z588⟩,⟨(R u87 (R u72 Z1218 72) 87),(R Z3096 u59 59),(R u87 (R u72 Z1218 72) 87),(R u87 (R u72 Z1218 72) 87)⟩,⟨(R u90 Z1527 90),Z3756,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u34 Z2128 34),(R (R Z4078 u62 62) u126 126),(R u34 Z2128 34),(R u34 Z2128 34)⟩⟩,⟨⟨Z718,Z2736,Z718,Z718⟩,⟨(R u90 (R u82 Z1319 82) 90),Z3325,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u98 Z1739 98),Z3847,(R u98 Z1739 98),(R u98 Z1739 98)⟩,(R u43 Z2226 43)⟩⟩,⟨⟨⟨(R u72 Z392 72),(R u112 Z2466 112),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R (R (R Z938 u3 3) u17 17) u23 23),Z2898,(R (R (R Z938 u3 3) u17 17) u23 23),(R (R (R Z938 u3 3) u17 17) u23 23)⟩,⟨Z1403,Z3500,Z1403,Z1403⟩,⟨(R u34 Z1910 34),Z3935,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩,⟨⟨(R u43 Z522 43),Z2594,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u18 Z1094 18),Z2965,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3639,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u112 (R u72 Z2055 72) 112),Z4048,(R u112 (R u72 Z2055 72) 112),(R u112 (R u72 Z2055 72) 112)⟩⟩,⟨⟨Z618,Z2678,Z618,Z618⟩,⟨Z1254,(R (R Z3122 u123 123) u128 128),Z1254,Z1254⟩,⟨Z1618,Z3774,Z1618,Z1618⟩,⟨(R u98 Z2145 98),Z4163,(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩,⟨⟨(R u15 (R u7 Z726 7) 15),Z2753,(R u15 (R u7 Z726 7) 15),(R u15 (R u7 Z726 7) 15)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z3335,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u43 (R u39 Z1763 39) 43),Z3861,(R u43 (R u39 Z1763 39) 43),(R u43 (R u39 Z1763 39) 43)⟩,(R u112 Z2261 112)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2441957 ok2441957)
