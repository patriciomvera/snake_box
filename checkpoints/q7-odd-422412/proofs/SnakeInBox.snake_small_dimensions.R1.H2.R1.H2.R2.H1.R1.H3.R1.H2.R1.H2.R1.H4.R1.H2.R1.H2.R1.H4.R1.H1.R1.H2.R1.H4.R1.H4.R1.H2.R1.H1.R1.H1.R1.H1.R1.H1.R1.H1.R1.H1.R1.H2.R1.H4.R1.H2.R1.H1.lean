import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2576200 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 1597507) (lf 132507057660081) (lf 12214255651)) (node (lf 3959644179) (lf 7583965261) (lf 8658034801) (lf 131954281152576)) (node (lf 1053937981793255562) (lf 51133398212635) (lf 3227973) (lf 138554706460786)) (node (lf 35737953558581) (lf 127008828350631) (lf 3375485) (lf 35737953558581))) (node (node (lf 110511187435657) (lf 1876173) (lf 133605831098546) (lf 15704342563)) (node (lf 121508719730843) (lf 102158438002440724053245970) (lf 3482023) (lf 16107724912)) (node (lf 62126769446953) (lf 8389369941) (lf 3391835) (lf 62126769446953)) (node (lf 136902151184537) (lf 136904835915977) (lf 12214992950) (lf 136902151184537))) (node (node (lf 10403111059) (lf 860233) (lf 1117027414004498644) (lf 105565330604086)) (node (lf 106113677893785) (lf 761941) (lf 3326245) (lf 15369715802)) (node (lf 92487031301390908245950482) (lf 1135028616763637916) (lf 3309923) (lf 92487031301390908245950482)) (node (lf 1548349) (lf 1071985919098699946) (lf 100065759117336) (lf 1548349))) (node (node (lf 10256777044238889312274) (lf 7315497035) (lf 14020102025498824769596) (lf 119859250413626)) (node (lf 1324114368224616482) (lf 122060220809414) (lf 3359035) (lf 16644874360)) (node (lf 93091568025198314593337364) (lf 827491) (lf 3457393) (lf 93091568025198314593337364)) (node (lf 106115557187741) (lf 1135039063399366860) (lf 10940022812) (lf 106115557187741)))) (node (node (node (lf 1597575) (lf 811075) (lf 1085498367650955440) (lf 12885426211)) (node (lf 102814874558611) (lf 132505178579089) (lf 8657969217) (lf 14362001475)) (node (lf 7315234859) (lf 1558295504352788506) (lf 3342667) (lf 7315234859)) (node (lf 66524816023607) (lf 1908841) (lf 3506557) (lf 66524816023607))) (node (node (lf 13624369291) (lf 6912811079) (lf 68727329415221) (lf 16241279011)) (node (lf 2214813719) (lf 133605361377491) (lf 3211543) (lf 16644595832)) (node (lf 132504104607919) (lf 8389369885) (lf 3244381) (lf 132504104607919)) (node (lf 33539064487963) (lf 1117024664621449416) (lf 1597584) (lf 33539064487963))) (node (node (lf 14161240211) (lf 1663051) (lf 8121131113) (lf 119858981978166)) (node (lf 352291) (lf 14832804051) (lf 3244331) (lf 133055537627226)) (node (lf 133602945163411) (lf 761889) (lf 3457383) (lf 133602945163411)) (node (lf 68723839311931) (lf 62129722712109) (lf 13087473688) (lf 68723839311931))) (node (node (lf 118207768879239) (lf 7315628109) (lf 139104597410012) (lf 128655343566906)) (node (lf 3288670247) (lf 999917328870719638) (lf 3178813) (lf 131956831289446)) (node (lf 30239992635415) (lf 1876195) (lf 3391859) (lf 30239992635415)) (node (lf 105565801365660) (lf 16040943847) (lf 10469531676) (lf 105565801365660)))) (node (node (node (lf 1335443) (lf 1859779) (lf 1666395641519816786) (lf 1597603)) (node (lf 120409073885339) (lf 50033618231379) (lf 3195139) (lf 1876035)) (node (lf 7315365933) (lf 999920078253801626) (lf 3162451) (lf 7315365933)) (node (lf 66524816023605) (lf 66527500755017) (lf 3408255) (lf 66524816023605))) (node (node (lf 7674638256168252833928) (lf 118210990497927) (lf 112434528969722038816768052) (lf 16912449571)) (node (lf 1318945) (lf 8929206034056162730178) (lf 3408159) (lf 14362124374)) (node (lf 32439284441139) (lf 139103053766861) (lf 3375457) (lf 32439284441139)) (node (lf 1414163272303001626) (lf 1630362445917470794) (lf 15436218470) (lf 1414163272303001626))) (node (node (lf 117108525703317) (lf 12175328519691929477186) (lf 16712106216) (lf 128655075131446)) (node (lf 1400995) (lf 1098999269653364884) (lf 3162419) (lf 15436914790)) (node (lf 1089973376418857106) (lf 63229100089443) (lf 3457387) (lf 1089973376418857106)) (node (lf 35738221977629) (lf 110016382146554406048989228) (lf 15369175064) (lf 35738221977629))) (node (node (lf 1253401) (lf 15906513101) (lf 1139544861982818492) (lf 12885450816)) (node (lf 7046897705) (lf 712729) (lf 3375425) (lf 131957099724906)) (node (lf 1396146124410372118) (lf 1892455) (lf 3309941) (lf 1396146124410372118)) (node (lf 11806492703664571351088) (lf 1974385) (lf 10469810204) (lf 11806492703664571351088)))) (node (node (node (lf 13355901063) (lf 1679561) (lf 134706483585203) (lf 14631067738)) (node (lf 981870491076804746) (lf 50033618214931) (lf 3293443) (lf 15436636262)) (node (lf 130853696299174) (lf 6241869901) (lf 3473751) (lf 130853696299174)) (node (lf 94300641405253634983526424) (lf 108807751456828358694338600) (lf 3539327) (lf 94300641405253634983526424))) (node (node (lf 3422773267) (lf 1646665) (lf 136905641320661) (lf 14631157850)) (node (lf 270361) (lf 1744981) (lf 3195173) (lf 131955757547606)) (node (lf 32439284424723) (lf 139103053652125) (lf 3490145) (lf 32439284424723)) (node (lf 103366643826858) (lf 130307900137643) (lf 16912613500) (lf 103366643826858))) (node (node (lf 5838675991) (lf 1053954476615417994) (lf 16712007864) (lf 105565599039546)) (node (lf 1867938) (lf 47834326425623) (lf 3391797) (lf 16108003440)) (node (lf 4094107701) (lf 133606435250403) (lf 3309933) (lf 4094107701)) (node (lf 68723839311901) (lf 132507057873101) (lf 133051108442136) (lf 68723839311901))) (node (node (lf 1946378259) (lf 614471) (lf 8658067577) (lf 12885729344)) (node (lf 1342130966025822242) (lf 598041) (lf 3522881) (lf 133057014022256)) (node (lf 101167352135830) (lf 1612345848116068390) (lf 3424633) (lf 101167352135830)) (node (lf 106115557171377) (lf 13577380161132188991536) (lf 131951865233436) (lf 106115557171377))))) (node (node (node (node (lf 1138823) (lf 581699) (lf 1085498367919587536) (lf 12215148598)) (node (lf 6107127827) (lf 663625) (lf 1056889) (lf 133053792796736)) (node (lf 1053944578863022218) (lf 1558296054712647754) (lf 3293509) (lf 138555109113976)) (node (lf 66524279136309) (lf 1071984270166999238) (lf 3391869) (lf 66524279136309))) (node (node (lf 109960827576454) (lf 1876181) (lf 2007157) (lf 15704809578)) (node (lf 6936696433977169445004) (lf 102158438020455122562727954) (lf 3514795) (lf 16241279043)) (node (lf 1369129474381414440) (lf 6241820701) (lf 3473755) (lf 1369129474381414440)) (node (lf 136352328261784) (lf 136905372803273) (lf 12483428410) (lf 136352328261784))) (node (node (lf 12013723795) (lf 15638012103) (lf 1135041812513980628) (lf 12214362166)) (node (lf 106113677893777) (lf 958549) (lf 3211559) (lf 126458467762266)) (node (lf 92487031319405306755432466) (lf 1135028616360984732) (lf 3342691) (lf 92487031319405306755432466)) (node (lf 35738222026805) (lf 1941613) (lf 102264782405656) (lf 35738222026805))) (node (node (lf 100615582834835) (lf 6241787981) (lf 14020102025498287898684) (lf 12483076154)) (node (lf 100617059360903) (lf 122060220809366) (lf 3391803) (lf 16912449637)) (node (lf 1499191) (lf 860261) (lf 3482023) (lf 1499191)) (node (lf 139101174472891) (lf 16175194347) (lf 100066027552796) (lf 139101174472891)))) (node (node (node (lf 1204363) (lf 1630403) (lf 1990771) (lf 12886237248)) (node (lf 120407060603027) (lf 132505178546321) (lf 1056833) (lf 14362894422)) (node (lf 4094042157) (lf 999920078253867210) (lf 3359055) (lf 4094042157)) (node (lf 66524279136297) (lf 66528037642343) (lf 3539325) (lf 66524279136297))) (node (node (lf 13624500363) (lf 6912925767) (lf 68727597867093) (lf 16241680498)) (node (lf 270359) (lf 120410953375891) (lf 3244315) (lf 16912449603)) (node (lf 132503030849681) (lf 105181121517887267174711324) (lf 3293533) (lf 132503030849681)) (node (lf 33539064422427) (lf 1925227) (lf 14630912090) (lf 33539064422427))) (node (node (lf 14161436819) (lf 6107537483) (lf 8121131065) (lf 12214640694)) (node (lf 417827) (lf 16443416787) (lf 3309867) (lf 136354072559706)) (node (lf 133603213598867) (lf 663585) (lf 3342697) (lf 133603213598867)) (node (lf 68723570860085) (lf 68726792478765) (lf 117657945423896) (lf 68723570860085))) (node (node (lf 118209782161559) (lf 14832738507) (lf 139104597409980) (lf 131953878499386)) (node (lf 3825541159) (lf 712789) (lf 3277117) (lf 133056342933606)) (node (lf 1396146674501828646) (lf 1908965) (lf 3424627) (lf 1396146674501828646)) (node (lf 1581121) (lf 16040943791) (lf 13087506460) (lf 1581121)))) (node (node (node (lf 1597587) (lf 11953940565911115726914) (lf 1666395641519816754) (lf 14362001443)) (node (lf 120409073868947) (lf 63227757764691) (lf 3227907) (lf 1597541)) (node (lf 96768768688294) (lf 999919527894007962) (lf 3277139) (lf 96768768688294)) (node (lf 66524816023593) (lf 66527500754985) (lf 3441023) (lf 66524816023593))) (node (node (lf 1204243) (lf 127008023044231) (lf 112434676543674628493180980) (lf 16912769148)) (node (lf 4362346525) (lf 8043744303020015894674) (lf 3490079) (lf 15369683030)) (node (lf 63225610018867) (lf 121510733389981) (lf 3408225) (lf 63225610018867)) (node (lf 1414163272302936090) (lf 1630362445917470762) (lf 15704653930) (lf 1414163272302936090))) (node (node (lf 1237015) (lf 120410282221707) (lf 136905574121656) (lf 131953610063926)) (node (lf 1466531) (lf 1761367) (lf 3277107) (lf 15704342629)) (node (lf 3825639475) (lf 106993846205060452603936802) (lf 3506539) (lf 3825639475)) (node (lf 68723839311925) (lf 110016824868412175078228012) (lf 126454038577176) (lf 68723839311925))) (node (node (lf 720660063086346376) (lf 15906611405) (lf 3129472) (lf 13087801408)) (node (lf 1400875) (lf 991317) (lf 3408193) (lf 133056611369066)) (node (lf 101717107957911) (lf 1612345848116297798) (lf 3342709) (lf 101717107957911)) (node (lf 11806492703664571351072) (lf 62129722695729) (lf 15369207836) (lf 11806492703664571351072)))) (node (node (node (lf 13356032135) (lf 1745097) (lf 134156727894226) (lf 1876003)) (node (lf 1286173) (lf 63227757748243) (lf 3326211) (lf 15704342595)) (node (lf 130853629149350) (lf 8389369947) (lf 3490135) (lf 130853629149350)) (node (lf 106115288719513) (lf 108807751488355205353373736) (lf 10201727000) (lf 106115288719513))) (node (node (lf 5570256915) (lf 598087) (lf 139104664576213) (lf 1876142)) (node (lf 532513) (lf 696403) (lf 3227941) (lf 136353804124246)) (node (lf 63225878470707) (lf 1135028616763703500) (lf 3514795) (lf 63225878470707)) (node (lf 103366643826842) (lf 1071986469458690250) (lf 85772107743256) (lf 103366643826842))) (node (node (lf 3691175955) (lf 1679437) (lf 2072701) (lf 12482797626)) (node (lf 1368103) (lf 1540278906820018198) (lf 3424567) (lf 16241279077)) (node (lf 3825639445) (lf 8634112179769926238370) (lf 3342701) (lf 3825639445)) (node (lf 95507501207548606221221916) (lf 139104396091597) (lf 136349643374616) (lf 95507501207548606221221916))) (node (node (lf 3959660571) (lf 183623811153990) (lf 8658067569) (lf 15369502784)) (node (lf 102816082649227) (lf 991257) (lf 3547567) (lf 136355548954736)) (node (lf 101167352037526) (lf 1612345298024710182) (lf 3449251) (lf 101167352037526)) (node (lf 106115490054304) (lf 13577380161132188794928) (lf 136349911810076) (lf 106115490054304))))) (node (node (node (node (lf 1204359) (lf 614467) (lf 1085498367919587504) (lf 12482723875)) (node (lf 6107389979) (lf 925777) (lf 8658034753) (lf 136352327729216)) (node (lf 3288703019) (lf 1558296054712647706) (lf 3342661) (lf 3288703019)) (node (lf 35737953558569) (lf 1071984270166999206) (lf 3416479) (lf 35737953558569))) (node (node (lf 13624254603) (lf 1026937276964864194) (lf 68727597867123) (lf 16107044899)) (node (lf 8117414157133615939732) (lf 120410953392339) (lf 3547567) (lf 16241942642)) (node (lf 1369155862660481064) (lf 8389369933) (lf 3490139) (lf 1369155862660481064)) (node (lf 1531963) (lf 1080992019110461640) (lf 12886081600) (lf 1531963))) (node (node (lf 14161207443) (lf 15638077641) (lf 1135043461982748884) (lf 13087719478)) (node (lf 106113677861009) (lf 696341) (lf 3309863) (lf 128657491050586)) (node (lf 102816619585683) (lf 14967070935) (lf 3359079) (lf 102816619585683)) (node (lf 35738222026797) (lf 68727060930667) (lf 105563317338136) (lf 35738222026797))) (node (node (lf 118207768879251) (lf 7315529805) (lf 139104664527069) (lf 15369453626)) (node (lf 127005875364007) (lf 118211594469526) (lf 3506491) (lf 16913309820)) (node (lf 31339772796967) (lf 893029) (lf 3506545) (lf 31339772796967)) (node (lf 139100906021021) (lf 16175194343) (lf 102265050841116) (lf 139100906021021)))) (node (node (node (lf 1335435) (lf 1663171) (lf 64329148424243) (lf 1597475)) (node (lf 102814874558603) (lf 114912656949392) (lf 3162371) (lf 14630469699)) (node (lf 3288702989) (lf 8191345281055680184474) (lf 3457359) (lf 3288702989)) (node (lf 66524279136281) (lf 62129454243913) (lf 3359103) (lf 66524279136281))) (node (node (lf 86321394720907) (lf 12027736550504451858498) (lf 68727597867061) (lf 16643981347)) (node (lf 221207) (lf 133605092909203) (lf 3490077) (lf 16913031292)) (node (lf 132504104607889) (lf 139103053766869) (lf 3342685) (lf 132504104607889)) (node (lf 32439015923739) (lf 59930565173323) (lf 1179749) (lf 32439015923739))) (node (node (lf 46732801122323) (lf 7181279307) (lf 8121032761) (lf 15369420854)) (node (lf 811043) (lf 16443482325) (lf 3326251) (lf 138553095848026)) (node (lf 837769598262853778) (lf 1585337443753263136) (lf 3359083) (lf 837769598262853778)) (node (lf 68723570860077) (lf 68727060930637) (lf 119856968712216) (lf 68723570860077))) (node (node (lf 118209782145171) (lf 15906480331) (lf 139104597278908) (lf 136351925076026)) (node (lf 3825606697) (lf 712777) (lf 3326269) (lf 136354877866086)) (node (lf 1396146674501828630) (lf 1941733) (lf 3178869) (lf 1396146674501828630)) (node (lf 35738222010417) (lf 16040911023) (lf 117658213859356) (lf 35738222010417)))) (node (node (node (lf 873787397950750854) (lf 1679555) (lf 1666395641519685682) (lf 14362632278)) (node (lf 120409073868939) (lf 63228026200147) (lf 3260675) (lf 1876163)) (node (lf 1071953480082866342) (lf 1810525) (lf 3342675) (lf 1071953480082866342)) (node (lf 66524816023577) (lf 66528037642313) (lf 3473791) (lf 66524816023577))) (node (node (lf 3422740499) (lf 963880284776317062) (lf 112434676557187076642734132) (lf 12215238710)) (node (lf 270365) (lf 8929188018558074372242) (lf 3522847) (lf 126458199326806)) (node (lf 32439150206995) (lf 139103053766813) (lf 3440993) (lf 32439150206995)) (node (lf 1414162721943142426) (lf 1630362445917274154) (lf 16107307120) (lf 1414162721943142426))) (node (node (lf 1677910035) (lf 129207314768011) (lf 16712106168) (lf 136351656640566)) (node (lf 1859747) (lf 5839151127) (lf 3309875) (lf 15705350250)) (node (lf 4094074931) (lf 106994141352965631956762658) (lf 3178861) (lf 4094074931)) (node (lf 35738221912093) (lf 110016824881924623227781164) (lf 128653061865496) (lf 35738221912093))) (node (node (lf 828750302635278472) (lf 14832738445) (lf 1958111) (lf 117660629778496)) (node (lf 58827831877675) (lf 696345) (lf 3473729) (lf 136355146301546)) (node (lf 100617327796375) (lf 1612345848116297766) (lf 3252619) (lf 100617327796375)) (node (lf 11806492703664571285536) (lf 62129722499121) (lf 126454307012636) (lf 11806492703664571285536)))) (node (node (node (lf 891803995751907463) (lf 1876169) (lf 134156727894194) (lf 15435874339)) (node (lf 85837127663781805736280084) (lf 63228026183699) (lf 3350935) (lf 15705071722)) (node (lf 1450033) (lf 6241869853) (lf 3211609) (lf 1450033)) (node (lf 136902151184567) (lf 136905372803303) (lf 10470162460) (lf 136902151184567))) (node (node (lf 5570453523) (lf 7047028807) (lf 139104933028053) (lf 16644423800)) (node (lf 4362346525) (lf 6241820755) (lf 3260709) (lf 138552827412566)) (node (lf 63225878437907) (lf 995415378645057692) (lf 3539297) (lf 63225878437907)) (node (lf 103366643761306) (lf 1071986469458690218) (lf 10200834072) (lf 103366643761306))) (node (node (lf 5838659603) (lf 5436448843) (lf 14020102025498824900700) (lf 13087752250)) (node (lf 56628540153895) (lf 122609976631495) (lf 3522871) (lf 16242221170)) (node (lf 7852204085) (lf 8929260084949279064226) (lf 3285391) (lf 7852204085)) (node (lf 95509714816837451367415836) (lf 1080994218402152652) (lf 138548666662936) (lf 95509714816837451367415836))) (node (node (lf 6107144219) (lf 1712209) (lf 1056893) (lf 126456722931776)) (node (lf 129205167055019) (lf 12691900401952093700120) (lf 3178821) (lf 138554572243056)) (node (lf 100617260679318) (lf 128108608643271) (lf 3187075) (lf 100617260679318)) (node (lf 106115489988768) (lf 13577380161131920359472) (lf 138548935098396) (lf 106115489988768))))) (node (node (node (node (lf 1335431) (lf 680003) (lf 1085498367919390896) (lf 12483584058)) (node (lf 10404369013426366930962) (lf 7583965257) (lf 1056881) (lf 138551351017536)) (node (lf 4094009387) (lf 1558296054712582170) (lf 3162439) (lf 4094009387)) (node (lf 35737953558553) (lf 1071983720075411622) (lf 3473789) (lf 35737953558553))) (node (node (lf 11476885643) (lf 1630279) (lf 66528306159669) (lf 16107462768)) (node (lf 8117414157133615939724) (lf 133605092925651) (lf 3383707) (lf 16643981379)) (node (lf 106114751783057) (lf 6241755165) (lf 3539291) (lf 106114751783057)) (node (lf 33539064487979) (lf 1117020816129425608) (lf 1179715) (lf 33539064487979))) (node (node (lf 12013756563) (lf 15638012041) (lf 2039929) (lf 117659958689846)) (node (lf 319523) (lf 7852499029) (lf 3162411) (lf 131956025983066)) (node (lf 133603213631667) (lf 761937) (lf 3424615) (lf 133603213631667)) (node (lf 35738222026781) (lf 62129722712141) (lf 10201096216) (lf 35738222026781))) (node (node (lf 100615582834823) (lf 5436448781) (lf 139104664395965) (lf 126456320278586)) (node (lf 127005338427527) (lf 122060220711062) (lf 3522875) (lf 128658296356966)) (node (lf 31339772796951) (lf 958565) (lf 3539313) (lf 31339772796951)) (node (lf 139101174472861) (lf 16175194287) (lf 105563585773596) (lf 139101174472861)))) (node (node (node (lf 1597579) (lf 1728707) (lf 63228563054643) (lf 1335363)) (node (lf 120407060603019) (lf 1728595) (lf 3187075) (lf 14631329882)) (node (lf 7315267629) (lf 999920078253867162) (lf 3490127) (lf 7315267629)) (node (lf 35737953542169) (lf 62129454243881) (lf 3383707) (lf 35737953542169))) (node (node (lf 936836693155217544) (lf 127008023060679) (lf 66528305913909) (lf 16644333688)) (node (lf 157232310468630) (lf 133605361344659) (lf 3359007) (lf 119861129461846)) (node (lf 1466419) (lf 121510733455517) (lf 3318163) (lf 1466419)) (node (lf 1414163272303001642) (lf 58830516477995) (lf 1876112) (lf 1414163272303001642))) (node (node (lf 86321931657363) (lf 7181393995) (lf 13872528070710125199416) (lf 126456051843126)) (node (lf 1368227) (lf 14832803989) (lf 3211569) (lf 15435874405)) (node (lf 1089971177395601554) (lf 1859683) (lf 3391851) (lf 1089971177395601554)) (node (lf 68723570860061) (lf 68727060930605) (lf 10201374744) (lf 68723570860061))) (node (node (lf 118209782145159) (lf 14832771277) (lf 139104060407996) (lf 138550948364346)) (node (lf 7046832169) (lf 991319) (lf 3350935) (lf 138553901154406)) (node (lf 1396146674501730326) (lf 2007269) (lf 3277173) (lf 1396146674501730326)) (node (lf 35738221944865) (lf 1080995317913796782) (lf 119857237147676) (lf 35738221944865)))) (node (node (node (lf 13355786375) (lf 1745091) (lf 1666395090623021106) (lf 14630469667)) (node (lf 837755303000948874) (lf 63228026216531) (lf 3285391) (lf 15435874371)) (node (lf 130853696299178) (lf 6241869909) (lf 3424599) (lf 130853696299178)) (node (lf 94298575369917379513745432) (lf 66528037642281) (lf 3506559) (lf 94298575369917379513745432))) (node (node (lf 5570224147) (lf 1035937878814244998) (lf 139104933028083) (lf 1425475)) (node (lf 4362346521) (lf 8929206032956583854226) (lf 3178789) (lf 128657222615126)) (node (lf 63225878454323) (lf 139103053717661) (lf 3473761) (lf 63225878454323)) (node (lf 103916399583387) (lf 1630361895557480490) (lf 16644178040) (lf 103916399583387))) (node (node (lf 3691192343) (lf 981896882577490058) (lf 136905574121656) (lf 138550679928886)) (node (lf 10773348927599370633250) (lf 5839052823) (lf 3326259) (lf 16107044965)) (node (lf 7852171315) (lf 106994141370980030466244642) (lf 3244397) (lf 7852171315)) (node (lf 68723839311917) (lf 139104396091627) (lf 131951596797976) (lf 68723839311917))) (node (node (lf 1269787) (lf 663627) (lf 1949918) (lf 119859653066816)) (node (lf 1342104577746755618) (lf 991305) (lf 3506497) (lf 138554169589866)) (node (lf 101167352135846) (lf 13208337187768711561254) (lf 3375481) (lf 101167352135846)) (node (lf 11806492703664302850080) (lf 13577380161132188991568) (lf 128653330300956) (lf 11806492703664302850080)))) (node (node (node (lf 84122371432583) (lf 1745101) (lf 134156727763122) (lf 15436374118)) (node (lf 85837127663781805736280076) (lf 102157552558725185994768402) (lf 3449251) (lf 16107044931)) (node (lf 62126769446957) (lf 68725718605909) (lf 3359067) (lf 62126769446957)) (node (lf 136901614297241) (lf 132506789404873) (lf 1335440) (lf 136901614297241))) (node (node (lf 12013707411) (lf 663625) (lf 1135043461982863588) (lf 102266795671606)) (node (lf 88521223381137) (lf 7852433491) (lf 3309861) (lf 14630559834)) (node (lf 92484965266054652776169490) (lf 1135028616763703452) (lf 3162467) (lf 92484965266054652776169490)) (node (lf 102816283967642) (lf 1071986469458493610) (lf 10939990040) (lf 102816283967642))) (node (node (lf 5838921751) (lf 6241755211) (lf 14020102025498824900668) (lf 117660227125306)) (node (lf 1324087979945549858) (lf 122609976631447) (lf 3211577) (lf 16643981413)) (node (lf 7852236853) (lf 1876069) (lf 3375473) (lf 7852236853)) (node (lf 95509714830349899516968988) (lf 1135037413930598604) (lf 10469269532) (lf 95509714830349899516968988))) (node (node (lf 50031738724379) (lf 663629) (lf 8658067521) (lf 128655746220096)) (node (lf 129204361715851) (lf 1794139) (lf 3195205) (lf 136355683172466)) (node (lf 1515577) (lf 128108608413863) (lf 3219847) (lf 1515577)) (node (lf 106115221553312) (lf 132507057856689) (lf 1425571) (lf 106115221553312))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9ea382c2a905c1 0x1c2637d8707850a 0x1c2e101820906e5 0x1c3606380cd06e9) (w 0x12ba2a2c58f0a89 0x1c3e27884af8b1e 0xe2c388c2fb0ba5 0x1c562c784f08e27)) (q (w 0x1c5e37d82fb0bad 0x2ec38cc085015d 0x13e238dc6cb0cda 0x1c4437644f9894a) (w 0x15e62bd85788e23 0x1c7636180850ccd 0x11ca38fc4af0a61 0x1632253c4a70b1a))) (q (q (w 0x1382390c5310b1e 0x14bc25f44e18b1e 0x84c391c0d70a06 0x152625085488e4b) (w 0x8441dd472786f6 0x5fc0bc4729841a 0x1cb62c7855e8e57 0x1cbe23983fd0b1a)) (q (w 0x155a398c4a50969 0x84c1e985010aea 0x1cce07e811a87a7 0x1cd603380e302f5) (w 0x16622cbc59708e5 0x12d439bc473094a 0x1ce60e385f8896b 0x1cee0f981c70bdd)))) (q (q (q (w 0x1cf61bd80db02f9 0xff239fc06905cd 0x157c0fb8741889a 0x52c00a474389e2) (w 0x15f4268474581a6 0x35c0a084b709a3 0x1d1e0c4816a8283 0x11e421681cb08bd)) (q (w 0x1d2e27084f08e93 0x107a3a6c0e50709 0x1614299474f886e 0x185400a47518b06) (w 0x14ec29c47538d16 0x14362b1850c8eab 0x136a287c53b0a1d 0x1c7c1a6449f893e))) (q (q (w 0x160c2c284f289b7 0x22c04780148e3f 0x147e2c7851e8117 0x161427147578a62) (w 0x19623acc4b109c7 0x22c330475b8916 0x52045c65d0c0e 0x23430cc68f0c32)) (q (w 0x22e04580910112 0x523aec51f0b01 0x52356c6330d5a 0x52305c6730c16) (w 0x11ca303c65d0c0e 0x1cdc26e45938b26 0xdbc0f4846a8e6f 0x4c04b475f86da))))) (q (q (q (q (w 0x83c1854761801e 0x4bc0d84763841a 0xdb41b784688ecb 0x145e2bd85168ecf) (w 0x180e32286030029 0x1952198c3310449 0x160a322c64705de 0x128c25947698b0a)) (q (w 0x137c2bf84b88947 0x67c0bc44b381ae 0x1b9431980d88ed7 0x50c24b84d28c67) (w 0x185406c4497897a 0x13f410944d38d66 0x34406981b88c2b 0xdb41b7846a8edb))) (q (q (w 0x1db63b680d90edf 0x127606b849d0981 0x56e109815b0e45 0x1072260c43708a9) (w 0x5f2391c36906de 0xba23b8c0cf01a6 0x1072174c20b041e 0x163c2854773886e)) (q (w 0x1dde2c285208eeb 0x1de623f84790d09 0x1dee24584830d09 0x1df60e481c70bf9) (w 0x11cc0fa87150b19 0x199c0e385f48e2b 0x1e061c583788eff 0x66636f84b30331)))) (q (q (q (w 0xba617487710029 0x12ce1b4836f0835 0x101c2028245074d 0x199c03d85f48ee3) (w 0x121c24186fa8f07 0xdac1b784528f0b 0x1e2625085608f0f 0x15aa2a6c58f0a99)) (q (w 0x1c7c0f9456b8af6 0xdb41ef478b88c2 0x1e3e27881f28f1b 0x12dc3c8c57d0919) (w 0x15a23c9c0d70002 0x13c40fa45698b0a 0x1bd40c4867e8f2b 0x123c24680008f2f))) (q (q (w 0x123e2128414891b 0x1e660c381890bb5 0x1182252c4a509cd 0xda41ae44e7884a) (w 0x13842c0435d81aa 0x1e76194845c8f37 0x1e7e01380290781 0x142a3d0c3d70779)) (q (w 0x128427a450b8e5a 0x62435444a18ac2 0x4ec20b44f58ce6 0xcb619683308e5b) (w 0x6c2198c5630aa1 0x16142a745518276 0x1e8e25281ae8a9f 0x11ba3d2c3c30805)))))) (q (q (q (q (q (w 0x83c18947a7859a 0x15f428847a9841a 0x118a3d5c4fd0a23 0x63434247ad878a) (w 0x1ec615483128f5f 0x151a3d9c3c507f5 0xe9c20145478af6 0x1ed6097817c8af7)) (q (w 0x19fa3dbc44308a1 0x11423dcc67d06a2 0xcc41da47bb874a 0x17242df80148f7b) (w 0x43c884fc8b7f 0xfac1ad44fd8426 0x4e43c945c987da 0x119c22241318262))) (q (q (w 0x1e460a3817c8273 0x6fa3dfc17f02ed 0xda41ad47c1828e 0x11f4245868686b7) (w 0xcfc10f83408f87 0xd0629d8564867f 0x106a2b2c2a905c5 0x125c06b47c5859a)) (q (w 0xc4c135830e892f 0x1f260a384208f8f 0x16423e5c5850961 0x11cc18187cd8eee) (w 0x1f4623e831b0f9f 0x6ca3e9c24b09f9 0xa412c47598eb2 0x11023eac30f0616)))) (q (q (q (w 0x9cc1ef44198832 0xedc0d6841687bf 0x1f661e283b08faf 0x14823edc0c103f5) (w 0x21418387190f96 0xa6414884fc8a43 0xa662ca84728523 0x1f418345638ac6)) (q (w 0xf7c2014595849e 0x1f7603d80ae8f97 0x14e23efc31b060d 0x51c20e43418682) (w 0xe3414383f68fc3 0x18ec2ff80d88fc7 0x18ee02982e48bff 0x2ba39bc73702d9))) (q (q (w 0xa141fb47e5896a 0x1fa62c884728fcf 0x117c3f5c5830b0a 0x1fbe25a87188fdb) (w 0x1f6a3f8c7eb08b9 0x16142c847f383c2 0x141410945838b06 0x164638f84628a0b)) (q (w 0x118a28dc53b0a35 0x16622c1c4730b06 0x11cc0da87f5894a 0x137627d84dc8fef) (w 0x13ee170801905c5 0x118a3fcc17f03fd 0x14e629c853b0b12 0x142e383850b07ed))))) (q (q (q (q (w 0x162627d823705c1 0x6600d801902f5 0xfdc2b0c5630ac1 0x1fee3ab834c8ac7) (w 0x2ba3fec3e308ed 0xe2c1b947ff80be 0x200e02281789003 0x84a402c3e908ed)) (q (w 0x6c11a45018a02 0x114200dc383070a 0x7c0174807873a 0x14c405a834c805f) (w 0xa14239858d0b1e 0x163e1d284588b1b 0x84a404c085060d 0xd3c20d45038a06))) (q (q (w 0x2036222841a9017 0x101a407c10f07a5 0x1eac10948118512 0x149629d85248f57) (w 0x5b23fac7f508e5 0xf8c2bd481380be 0x14602882d0902b 0xef41dd802b04ad)) (q (w 0x205e3fa81b085a3 0x1c8623987210699 0x1f3418248198636 0x7840dd47cd88e6) (w 0x2076115827a9037 0x118240fc22b0e0d 0x67422a48218f36 0xd76108835c9047)))) (q (q (q (w 0x5421adc0d506b5 0x83c159415181a6 0x11061b784408567 0x8d2221c36f0885) (w 0x34c0a742358416 0xade10782b6829f 0x402081c0d10205 0x83412b410181a2)) (q (w 0xac610782b084af 0x8da15ac20f0569 0xdbc21f42378416 0x536069814c887f) (w 0xf72222c36f0889 0x83412c43dd86da 0xe961b583a484b3 0xf821d4c36b0751))) (q (q (w 0xdac1d343e186da 0x1ec61a287b0874f 0x10622e4c0d50b91 0xb3409c441986de) (w 0x3e606480f88273 0x8b2219c3670865 0x814128422d8406 0xe661b1839884a3)) (q (w 0x10d21cdc3630735 0xd9c218443586ce 0x50e06581428863 0x37a09fc0cb027d) (w 0xd941ea40df818e 0xf461b283d087ab 0xa7a151c2070545 0x81c150429f840e))))))) (q (q (q (q (q (q (w 0x3de06480f68543 0xd52070c0c701c1 0x3341a94355819a 0xd5e066835686a7) (w 0x6620a0c0cb0281 0x8143e941998c5a 0xa4610382908fa7 0x23a1c4850e85)) (q (w 0x126c00044998932 0x124624880008937 0x2249c4930001 0x12dc06b4001892a) (w 0x12de25c80d6892b 0x35a25cc4bb01ad 0x12fc06b44bb897a 0x58626c816081af))) (q (q (w 0x11ca109c4ff0425 0x16140b044738b32 0x12b629d84ac82c3 0x141a25ec57d0a7d) (w 0x15f426344bf8afa 0x12462bf8490898f 0x84a25bc57f096d 0x15d424942138afe)) (q (w 0x12e62ba84b88927 0x226cc5750a01 0x157425d40018aba 0x13fe297852a8977) (w 0x140a24cc52f0931 0x13bc26645018a5e 0x135e27784d6899b 0x126a276c4ef09d9)))) (q (q (q (w 0x33c00a449b89de 0x35606a8014819f 0x52068c0d10029 0x183c00a40d381a6) (w 0x140e30f801489df 0x52283c62b0029 0x178400a452b8c4e 0x14ee31780148a5f)) (q (w 0x5229fc6230029 0x1c06c40158b3e 0x3600680d8800f 0x362008c01101b1) (w 0x8241aa40d98c22 0xd4e104835286ab 0xd521abc20906ad 0xd841a9435586c2))) (q (q (w 0xd5e1b0835686a7 0x17221adc21106b5 0xb2c20c455d86d2 0x4e61b781388833) (w 0x13ba06ac21101a9 0x1a5406c44ef8402 0x140e34c850281b3 0x14aa283c6a50a0d)) (q (w 0x17ac297452b8d42 0x14ee354853a8a5f 0x5229fc69d0a7d 0x78c3b640158b52) (w 0x15f623e88188aeb 0x145c18480ad05b5 0x15fe3f485930eee 0x5322c2c24f1039))))) (q (q (q (q (w 0x7b4227459982e6 0x1da42bb83f908be 0xa643f484a70f12 0x3400380d283db) (w 0x16a60e381f28b3f 0x1f3a2e4c7770fd1 0x9cc20345e1849e 0x183e11f87248bd7)) (q (w 0x18461c883930e49 0x13c230fc0270131 0x15841fd4623894e 0x128625083fa8ac3) (w 0x15ea26ac49909a9 0xb243e243db87b6 0x107416584208af7 0x189e1f284768597))) (q (q (w 0x201a315c1d70939 0x17242ca462f8872 0x1db6147880a8d4b 0x7d22c8c59103e9) (w 0x188c0fb44a18942 0x1f3e24d85148f8b 0x160a405c28f083d 0xe743e54819878a)) (q (w 0x1cae097872a8f97 0x10241e1811d0b21 0x15822c8c39d0806 0xa3c1874561878a) (w 0x4740e081fc903b 0xa7614e87d2904b 0x7ca413c7eb08c1 0x103423046238c46)))) (q (q (q (w 0x20ae02987e49053 0x1562416c4230821 0x1c92417c3d10a02 0xfda418c3cf079a) (w 0xf742344833878a 0x20de14782e2906b 0x5fc41cc42308a9 0x72438a483b88c2)) (q (w 0x1f6e0cd87da907b 0xf5241fc44108d1 0xa82420c3b10212 0xce411247ab8f56) (w 0xa3c2f04843866e 0x10ec1538050908b 0x156e24e855a80a3 0x113a423c4250fe1))) (q (q (w 0x21261cb83fd01da 0xada425c3c508b9 0x11617382e1008a 0xe0a1e8c55707a1) (w 0x155e11783e5073e 0x7f23d2c3890f49 0xd642ab412d825a 0x101c12284048aaf)) (q (w 0x8b6116827a848b 0x106a426c3590775 0xb9a427c43b054e 0x97c13d485180d6) (w 0x1f3c151485384c6 0x1f3e13682588547 0xcaa42ac0c303f9 0x106a26cc4d90a52)))))) (q (q (q (q (q (w 0xf414f4529851e 0x11da42bc4130822 0x94413d4859868a 0xff4134880e84a3) (w 0xb9a42dc38b07ee 0xec242ec373044e 0x152a12fc26904be 0x8bc170485f893a)) (q (w 0x212e212884a90c3 0xe12431c08f0f61 0x6f2432c3870486 0x2440dd486783c6) (w 0x213413582d090d3 0x53c0df42d186b2 0x136e26d80ae909b 0x1182435c08d0379))) (q (q (w 0x4840f8486d8896 0x10b421588310326 0xfda0f8c46308c2 0x20da140c281079a) (w 0x924188486f80a6 0x12412c831090e3 0xad63ea82b50016 0xcce199832f0449)) (q (w 0x21ce1dd827307c1 0x21d60bf842308a5 0x13e43b481f308c2 0x9f41a6853d0a66) (w 0x132407c45918b22 0xe742c844c98972 0x21de14287208b23 0xca40e785390699)))) (q (q (q (w 0x14e60a8817c839f 0x7da3e5c3e50f95 0x17416d487982fe 0x6840ff487b8536) (w 0x86c1d187b690fb 0x1ede0d084588747 0x7d243fc1c903e5 0x79c23748818392)) (q (w 0x6f4023814e9107 0x126c28448858372 0x221e115887b04a2 0x1042444c4c701ed) (w 0xd44445c5930ad6 0x223e1c48382911b 0xa72448c28f05c9 0x15ac2c9429d852a))) (q (q (w 0x22560e485909127 0x225e139826d0615 0x20ca44cc1470375 0x14a42f04833850a) (w 0x133e25b84ce8a53 0x10f43dd4125824a 0x55c21a443d8436 0x115a0abc411082e)) (q (w 0x1064238489b82fe 0x227610d833c8833 0x227e08f81210939 0x22861c980dd06e9) (w 0x7ea451c1530281 0x15c421841fb8186 0xa3c3e848a58a02 0x57c16188a4914f))))) (q (q (q (q (w 0xab403682e29153 0x118c454845c9157 0x22b602f87189153 0x1142457c14b037d) (w 0x64424e43a18742 0x22ce10f83dc9163 0xff21a0c34107f9 0x1d140dd48b58716)) (q (w 0x22e6124881e916f 0x10ae216842b1061 0x178a03fc07f0609 0xc6c18e865703ca) (w 0x99c162815a885b 0x27c04e80ed021a 0x27e0ca8654813b 0x20c2086c0f3022d))) (q (q (w 0x126a0adc395072e 0x74c0f942678102 0x57423042c58322 0xf5245dc1d303e6) (w 0x71c3ca48bd84ca 0x343014795894e 0x6f245fc64d0022 0x1c45f48c18122)) (q (w 0x223e1a7888e917f 0x45a461c12b022d 0x4ac08c44018802 0x1d5e3ab8302918b) (w 0xf041de826d04ad 0x22fe32688be918f 0x1f62464c48b0b2d 0x11c0dc476d8eda)))) (q (q (q (w 0xcb41874047837a 0x233602180d29197 0x117a467c14d0841 0xaac17148d18796) (w 0x2356154842091a7 0x213246bc2a9119d 0x33c08d48d981f6 0x8bc112411b81a2)) (q (w 0x11ac139833c91b7 0x1e1c37048dd88da 0x238609d816a91bf 0x113a471c24305cd) (w 0x36c3da48e5884a 0x1b261a886c88f6b 0x1f82473c3510825 0x9b41e048e9886e))) (q (q (w 0x3f42ff48eb877a 0x23be1f585fe91db 0x1ec2fc48f188ee 0x122437e48f38cd6) (w 0x1f9e24387e691eb 0xf8647583e10779 0x1e8e0e487a308e5 0x23de07b84990995)) (q (w 0x1b7400680070a0d 0x3400386068a0f 0x33c08a48f98cca 0x3400388fb81a2) (w 0x4447c48fd81b2 0x23f600888fc91f3 0x11bc23582cd0881 0x2406008860a91ff)))))))) (q (q (q (q (q (q (q (w 0x240e33d80fb000e 0x19ec003800d1201 0x107416584449203 0x4561f38114920b) (w 0x101420482710f19 0x8d6432823484e3 0x19d633e822b0ce9 0x1102483c54506e9)) (q (w 0x17f221fc43f0f4e 0x5f23d3c31b063a 0x157420e4909819e 0x17ec17d85ba9217) (w 0x1b2c17d85cc921b 0x2446127827a921f 0x962489c2ad05c5 0x5f212cc3130f8e))) (q (q (w 0xfac463491581c6 0x17bc19486cc922f 0x109437949198f4e 0xf8c1f2835a9237) (w 0x247e1a8864e923b 0xf72490c24b0521 0x3f448b492384e6 0x1cce1f58732922f)) (q (w 0x202a492c0fd0781 0x248c236480b8846 0x39c08c446d88d6 0x9bc196833c9247) (w 0x163a196c2cd1086 0x110e22a84430436 0x3b40ac82630c1d 0x117c22e83f70216)))) (q (q (q (w 0x1f1222ac47b07f2 0x87c146458f8916 0x183e142834c843f 0x23021fcc38b07f1) (w 0xcb4237492783ca 0xf94202432d88d6 0xa404b439d873a 0x224e4498412812f)) (q (w 0x892494c24f060d 0x1411b492b8516 0x158a496c2b7008a 0x11ba2b1c47b078a) (w 0x15cc219492f862a 0xd4439382989263 0xbbc17885da8e4f 0x1aec17d85ca9267))) (q (q (w 0x93c37b46bb9266 0xba617487529267 0x162249ac3ed08ed 0x54249bc2e10486) (w 0x5460bd81770086 0x11da49cc0f30225 0x90c22c493b87d6 0xdac228493d85c2)) (q (w 0xa14329493f86de 0x1576108855c9283 0x1c121efc36d07bd 0x2ec2d24705868a) (w 0x220623f88809287 0x167a3d9c47b0f65 0x11e427349458022 0x1eb623d87ac89cf))))) (q (q (q (q (w 0xe8a48ac06f1229 0x11e416243a3843a 0x183e243860e858b 0x20323eac7630fa9) (w 0x81c3d5480d8966 0x10f6111843c8f57 0x20ca452c3671149 0x32447b4833890e)) (q (w 0x2126240884891ef 0x20c23c5c47f0f15 0xd8c0ad483186ca 0x22ee23f88ba82b7) (w 0x1842215c3650855 0x1d8c15a461186c6 0x7b623c81ec856b 0x95a2c8c3e50b21))) (q (q (w 0x95e1dd83bd0056 0x1f8a4a2c0d91289 0xcdc02847e3890e 0xa0623d828080a3) (w 0x2362425c4811095 0xfa416848d98016 0x73e23e81ce85a3 0x1e8a41ec47f1079)) (q (w 0x120442d47a388fe 0x2256245889490b7 0x23e22c8c48b0b21 0x38c29c48f98cca) (w 0x25261a88374928f 0x11da3c6c2190f19 0x40c08b494b87ce 0x253606d81188207)))) (q (q (q (w 0x8844a7c36d04ad 0x10124a9c36912a3 0xb9a202c36b06da 0x3943b84955846e) (w 0x1e341d3495787ce 0x14cc3b487ac874f 0xe1443283a88f1b 0x12dc26f81968753)) (q (w 0x1bbc1c58702832f 0x256626180de89bf 0x1bfa1ccc85f0731 0x1bd237fc6eb0716) (w 0x46a42fc6e70716 0x256e003800d0022 0x44281495d81b2 0x14ea281c007001a))) (q (q (w 0x1b84003800d0022 0x8d611a838692bf 0xeda4b0c24f0611 0x1040dd4963849e) (w 0x259e035817892cb 0x10424b4c1471209 0x1094372496b852e 0x352372c6e10dba)) (q (w 0xda4003800d0022 0x25be00880ce92db 0x25c637e84250df1 0x113a275c4bb09d5) (w 0x133c09149738716 0x133e154841a8247 0x126a4bac2a909f5 0x1e34307407980f2)))))) (q (q (q (q (q (w 0x25de04883108f1b 0x6fa461c3e71185 0x51c0dc4979928a 0x25f644f850492f7) (w 0x11b447f88b30881 0x22ce1f583c08883 0x9c247fc4b712b1 0x9241894271874e)) (q (w 0x25660368178874f 0x1fae23c87eb09cd 0x202e182880b08c1 0x165c25385250b02) (w 0x260609d816c92ff 0x260e013802b0f61 0x174400680110b7d 0x14fa4c2c5d1000e))) (q (q (w 0x1b54008800d000e 0x4400380d0930f 0x262e4b689049313 0x17fa4c6c07b0bdd) (w 0xd44361498f87ce 0x2636042898c9323 0x1e82290c24f0a41 0x101447e47a187c6)) (q (w 0x17fc09483e71327 0x17c02b85ca932b 0x265e24187208b97 0x1792081c0030205) (w 0x164323499980fa 0x522e5c5cb0b82 0x1b442814647801a 0x141e00885068a07)))) (q (q (q (w 0x266e1e182490769 0xa624cec3450ac9 0x89c00e499f88f6 0x3ac0ae80d6803b) (w 0x6243e249a186ce 0x269609381fc9347 0x18aa4d3c3210a01 0x227c2b9462b83a6)) (q (w 0xbcc0af84331353 0x14124d5c1f3089e 0x10c24d6c3250642 0xf024d4c15d1352) (w 0xc944d349af84aa 0x5462058150934f 0x26c60c581830939 0xf4a4d9c94d06e9))) (q (q (w 0xcc41d949b584d2 0xbcc17b8830936f 0x129c2c0886c9373 0xa823c7c4a70f1e) (w 0x1fd40d9486d8576 0xf4625c83d08feb 0x12e61e289b7133d 0xaca4ddc0bb0c45)) (q (w 0x202a159c4210596 0x35a165c7690eee 0x36c089480b934e 0x26fe1948720937b) (w 0x21524e0c0810919 0xc6c26d4855824e 0xc124e1c47d010a 0xd6443249c58f56))))) (q (q (q (q (w 0x268e24289a290cb 0x1fa4e3c285132d 0x122c38a49c9863a 0x273615f84349397) (w 0x1e4a4e7c05b0919 0x4ec40b49d1820a 0x2756240897293a7 0xdd41bd823d0735)) (q (w 0x15041ab8374847b 0x104c4e684168737 0xd4c2138412939b 0x532213c54101ae) (w 0xf8c20349d78096 0xb0c49849d987ae 0x2141654931893a 0x122c4dd42cb8636))) (q (q (w 0x2143b282ca9377 0x1d9612788088597 0xbf6109851d05f9 0x228a144c2891255) (w 0x14760d981af0072 0x452451c3510971 0x3941ad411592ae 0x7a4196492b8232)) (q (w 0x276e08e87c492af 0x1d4a4d5c9ab03ed 0xb0c219406380c6 0x156c1ea4433889e) (w 0xe7c14584088ab7 0x1fa42a783b68517 0xdca4eec351073f 0xc5443849df8452)))) (q (q (q (w 0x27860c485e290e3 0x1b2a26ac4d50285 0x21aa4f1c7030636 0x34484486b81f6) (w 0x251406c8011000e 0x279630786fa9213 0x21e24984ab010d 0x124e101820705b5)) (q (w 0x47406d81190bfd 0x32c01c84d48957 0x77627581dc89ab 0xc6c23044eb82aa) (w 0x27a60c0849493cf 0x16d2011c2470045 0xc6c4134247850a 0x1e6404f85c0904f))) (q (q (w 0x1e643d785c4813f 0x36400689888f33 0x149416a83048f5f 0x26264b6877285ab) (w 0x266008800d0131 0xb562cb82d50fc9 0x141a4f5c4b30db9 0x1ebc1de45078dba)) (q (w 0x1c824f6c47512da 0x6243114247848e 0xac1dc87ce93df 0xee606781768057) (w 0x1d9a3e7c007001a 0x27c61108223067a 0xd0614283410c1d 0x6fa4f9c48d0aa9))))))) (q (q (q (q (q (q (w 0xb924fac9450f5e 0x1afc26c49f7846e 0x1ebc04c81be93f3 0xc9c191850493f7) (w 0x1a342f0869a8647 0x74424e49fd840e 0xb524ffc1f30a0a 0x4bc40b42d5810a)) (q (w 0x26264a289889403 0x280e108820b0705 0x1c843bb825d060d 0x27ea502c3190fd2) (w 0x18ac4d649fb928a 0x1c0088646940f 0x2826042863e8c8f 0xee23e7c9450f9d))) (q (q (w 0x12a403043b981a6 0x12a614283fc80c3 0xc12463c475118d 0x204214ec307053a) (w 0xdea1ecc47507b2 0x27842fd48118456 0x22fc0c4895e93c3 0x1c008852e9417)) (q (w 0x2f43ca4a0d801a 0x1c008852a8f2b 0xa5c20b4a0f801a 0x122c3ca4a118276) (w 0x185c34687248f2b 0x1a7c3924a138d7e 0x1b12392c6250dae 0x107250ac6f70636)))) (q (q (q (w 0x13f250bc41b13ae 0x2d42f34a198526 0x287618e85e69437 0x117250fc31d0b29) (w 0x287c2f2445d8eba 0x25cc37a475d8cd2 0x19b2510c6e70de2 0x288e333866b12e6)) (q (w 0x7f22cec0b50b39 0x25144c54a25818a 0x27ec1a284d29317 0x36400887ce944f) (w 0x28a61b687ae8f9f 0x27ea515c0b50fb9 0x28b64b6847512a2 0x11d446389510f5d))) (q (q (w 0x2e42e248c792da 0x1c30c49518176 0x2612517c011001a 0x2d42dd4a318172) (w 0x1b6450745bb8172 0x28be3608a2e941f 0x166a519c2fb0cd9 0x191a51ac5b705f6)) (q (w 0xbec38146478b5e 0x28cc2e14a378bba 0x1c0c19485fa9467 0xd3414287169473) (w 0x166e05c859a9477 0x7ea51ec2f10ba5 0x25143b941fb83ce 0x290618d85e0947f))))) (q (q (q (q (w 0x290e33780850d99 0x24365198a2b1219 0x25ba515c26f0675 0x25be00680d9000e) (w 0xfe2221c7870885 0x16e42d985b5078a 0x1bc44b888e6948b 0xf1448d4a478df2)) (q (w 0x1f7438c85ee9237 0x29261e287f08fbb 0x1b1a506c5f31419 0xd144ba4a4b8f5a) (w 0x268606389a092eb 0xa2a3a6c3ed0e99 0x10c4b2428b87ca 0x1e7623e879c92cb))) (q (q (w 0x1dc21fcc48107f1 0xd8c1cc4771880a 0x20be1b2882e8733 0x26d21e8c36507a1) (w 0x1a344fc49b586ca 0x156e1b2855a93f3 0x209a098c0cb0261 0x12240f8482788fa)) (q (w 0x122623e89e683e3 0x15821a0c4870681 0xf9444a456188f6 0xb2e23e82ca912b) (w 0x1ba210fc21b043d 0x23024f3c6fb148e 0xf141fc48c183c2 0x124e2498688948f)))) (q (q (q (w 0x3400880cf0469 0x17fa06cc0d9000e 0x293e23b8a4d87da 0xea607283ed0751) (w 0x140a32fc2ef0cbd 0x11542274a47948e 0xfac07e83e094a3 0x1bec51c860e94a7)) (q (w 0x9c613887709473 0xef23b8c96d0751 0x15744824a5587d6 0x157623b81470bfe) (w 0x261a35ec2ef0d79 0x291e0ff811d148e 0x175252bc20b05c1 0x20c422a4a5985f6))) (q (q (w 0x2976154830a94b7 0x89252fc07b0361 0x252c2ff486190c2 0x298e177895e94c3) (w 0xbbc35c4a6589a6 0x197c33646b98df6 0x89c06d87808cbf 0x66c173817b14cf)) (q (w 0x1ed41bd4a6980d6 0xb9c1478227082e 0x25144b347b585c6 0x151c5344a6b8336) (w 0x257c17d89850b26 0x26545328a0f0a06 0x5144ac4a69949e 0x29b6113880092b3)))))) (q (q (q (q (q (w 0x16c252bc20f14ad 0xd443da45b1948a 0x17641c588e48f6b 0x1c4451b87170aee) (w 0x1152472c4a705f6 0x1c342e785d5078a 0x1c4451b87170e16 0x113422582fb05e6)) (q (w 0x23942af85810a8e 0x157447884a70b26 0x20f4162889e88ab 0xa040f885050692) (w 0x129c3c484f10b02 0x171c2e2899f0392 0x1c5c38985cf0b7a 0xbcc17b8a33146e))) (q (q (w 0x7c6534845505f6 0x294222ac06b05d1 0x19fc1c58425078a 0x182433e86870d06) (w 0xfe22dec6710cf2 0x18a435186eb12fa 0x1124212891b0502 0xfe617b82f306ce)) (q (w 0xe2c0f6c3c503d9 0x1bca2e7c6b50d6e 0x212a0f6c6ff03da 0x7dc510889f135a) (w 0xd84097896702fe 0x104420a80cd0412 0x1ac171828f03da 0xbbc16283f90b9e)))) (q (q (q (w 0x15dc2af84f105ee 0x1fa42b484a70b02 0x1bdc03587b483db 0x7b437787010d7a) (w 0xbcc534893b0b7a 0x129c2c085770abe 0x164c2a387e90ad2 0xbcc05d85bc83db)) (q (w 0x129c2c085770abe 0x7b653481ed1276 0xb8c378828f1119 0x1be435c893b00d6) (w 0x17fc0f686e912e2 0x3544b441ed83e2 0x10462ae81ec87f3 0x10560be804b0a71))) (q (q (w 0x1a1c33b8a410cfd 0x5ec44f88788abb 0xa041b080db0a0a 0x1c2c38683730f02) (w 0x1eb22dec2c50716 0x1b0c37381c90636 0x2ec2de45cf8cce 0x157c2c085470b9e)) (q (w 0xbcc253859309e2 0x1ac173822705ee 0x24422dec2ef09a6 0x1b342cb850f050a) (w 0x24ec2ae85bd0dee 0xb9c113828f0bfe 0x134c03582e30552 0x7c420881ed05de))))) (q (q (q (q (w 0xeb41b9455d94d2 0x16042a3844908c6 0x1f442538593104e 0xc6c2ff893b0de2) (w 0x1ba433586c70392 0x89c2ae86810dfa 0xb8c173828f0552 0x7b417784d300d6)) (q (w 0x7b653481f10822 0x2620f8c903037d 0x51c07d81bf012a 0x6ec0a280d08133) (w 0x1ac0314411837a 0x199c3f786c280c7 0xfdc1d6885a8abb 0xe2c1848305068e))) (q (q (w 0x134a1d6c2f705e6 0x1242dec2ef05c6 0x18c2df45cf8082 0x5d408946298082) (w 0x17b418e860e82eb 0x227c19146a38d5e 0x184c34486b10c1e 0x1e0428145ed8bda)) (q (w 0xb9c0bd822701b6 0x64417782f70bda 0x151c0ba81f302fe 0x164c08e84f10a62) (w 0x240407d8715094e 0x6f40df81c103ca 0x29b20baca6901f6 0x134c14782e7075a)))) (q (q (q (w 0x21402982ef0b7a 0x196433c86710fde 0x165c29284a70abe 0x14e22f6c5930a8e) (w 0x2674309c2e714ce 0xbec26985c500d6 0x151c2f6867705de 0x2c22d867d0b26)) (q (w 0x14c035890c8d6b 0x28cc38c890e8d6f 0x26aa375c05300d6 0x14e40bd840b02fe) (w 0x1e0440080db06c2 0x6c2379c38b0e1a 0x1d0c01a889f0386 0x18542828347091a))) (q (q (w 0x15740428a05060a 0x1a5c36786670d86 0xa3c11386f30c3a 0x134c37585bd05ce) (w 0x2c17782f305ee 0x128c253857709e2 0x11cc25285970a4a 0x1f5a2aec5930a8e)) (q (w 0xaa42ea85d906a2 0xc3c1248255051e 0x28cc19a87e50622 0x128c029806b0d6e) (w 0x1fa42b4854f0b2e 0xb9c11386f28bab 0x13c4005845b0baa 0x164c2a384a70aee))))))))) (q (q (q (q (q (q (q (q (w 0x175617784d305f6 0x89c30788710e0d 0x1754388806b05ce 0x143c2ae82ef09a6) (w 0x116c25385970a62 0x5d60ba8a690d6a 0x3fe1f580ff135d 0x5d62ff817503d9)) (q (w 0x13c42bb85470de5 0x271a2eac4a70b26 0x1b2436245d9863a 0xd841d687330f22) (w 0x89c3c0880101b6 0x1a8c17182e7051e 0x151c38582ef1056 0x164c298855f0a4a))) (q (q (w 0xeb61c584a70b2e 0xeb42fa85d90d85 0x1dc22d808d012a 0x134c1548612875b) (w 0x151c02982ef0b7a 0x17b42c987e50cee 0x17522ecc00b0cfa 0x134c41582e7044e)) (q (w 0x22c44dd45d585de 0x47c2fa877f0646 0x265c3a1808f0242 0x1a5c30e84a70aba) (w 0x1dc2ec85d50d9e 0xa1417b8a690016 0x17fc0f6845b075a 0xa9c20f400b82ea)))) (q (q (q (w 0x182c0a281f082eb 0x1d4c3598010828b 0x5fc4ac83b883db 0x295c20881c103e6) (w 0x13c40a282ef03da 0x10520a2ca69094e 0x22ac2de82e714ce 0x11542df41ed80da)) (q (w 0xbec26981ed03e3 0x140c2c9854705de 0x51600585ff028a 0x7c41dc80710345) (w 0xba20f6c2d314ae 0x7c617782fb0c52 0x7c21d6ca1d0ced 0x2e00581450b9e))) (q (q (w 0xc3a0a2c0bb1435 0xbbc26941f1866a 0x115605d8900882b 0x182a2aec0bb0cf9) (w 0x29a422a45cf8176 0x258433b400b8016 0xebc1b945d58cfe 0x7140e180f90c22)) (q (w 0xd41138817036a 0x132c24d82e70612 0x16f42808505051e 0x176617982f70d72) (w 0x1ae22f6c6d90019 0x7044dd817f12b2 0x4c53486810822 0xc22208c00b0a56))))) (q (q (q (q (w 0xaac36380850fa6 0x1ae403185bd051e 0xbbc17982f70e2e 0x1b5c31285970a4a) (w 0x1044335852b0066 0x1ed2155c00b0bda 0x1bc42b4854700a6 0x22cc3f485930fca)) (q (w 0x2641ae86f90d72 0x1ba436c85ff011a 0x9c01480770016 0x14c2ec40298556) (w 0x281429284a50a8e 0x165c23985930fca 0x1a7c3128a690d02 0x1dc363866b0dae))) (q (q (w 0x64c01a89d08823 0x26ec40b87f50322 0x23c2fc81c70f2a 0xa433587e50822) (w 0x1a7c3128a690d02 0x1dc00586e90dae 0xb8c35c40298556 0x6440c989d0811f)) (q (w 0x71c3ca89bb0fea 0x104024808e8823 0xaac00580290a56 0x29a400586810176) (w 0xa601b87aa8017 0x1f4a047c3350bf5 0x20dc18242ab85d6 0x1f4a2b4c5970a4a)))) (q (q (q (w 0x14c2b445d98472 0x2c4af45698fca 0xadc10d89548017 0x32c06684168bdb) (w 0x18a607d85fe8c27 0x8922f6c5ed05c5 0x298400543db87b6 0x34c3d089048d47)) (q (w 0x200a359c0d501a2 0x5fc4dd46b58096 0x7b60f687528d6f 0xcea364c35112c5) (w 0x2ec33d46eb8af6 0x1be614d8a188de7 0x1bfe27181c90595 0x6c2385c06d1339))) (q (q (w 0x13dc27281f30e56 0x13de07d81be89cb 0x10820bac43b02e9 0x234a388c149055a) (w 0x94c185471380da 0xdac1b6840284a7 0x94e12987d48e2f 0x1cae13582730775)) (q (w 0x236a399c0db10c9 0x233a3bfc70514ae 0x1e06108820f0026 0x95a3cac81d091d) (w 0x1e6432047a187ae 0x120423c86fc8f33 0x1bdc49486cc8f6b 0x200e2e489288fab)))))) (q (q (q (q (q (w 0xc1440eca4b0d89 0x20ae3b487770faa 0x1bc29f85210c31 0x11ec37d453f80a6) (w 0xe0408c483788f2 0x193402b85d08703 0x21c6042830490cb 0x21c2401c0851005)) (q (w 0x87c51545c98b92 0x15a60428568843f 0x19da43cc0bb0cfd 0x21dc363488d8176) (w 0x22c6147887090ef 0x17fa412c8250f59 0x2cc2f748d38256 0x24a40d587ac91b7))) (q (q (w 0xcc42928581076a 0x11ec4cf8597094e 0x2072472c24f078a 0x1b1a40ec6770392) (w 0x20943d947658eca 0x240e500897e904b 0x11cc0c484f910fd 0x2436365847f0c92)) (q (w 0xcea48dc369129d 0x240a4a7c2190436 0x169448680850392 0x20f42d2490d9286) (w 0x9cc203811d1286 0x1f2c1ad857b0676 0x263c38b87c3121a 0x2022486c21f062a)))) (q (q (q (w 0x16cc278824f0a3e 0x39408c811d1102 0x13ca4aac943062a 0x101c08e88810dfe) (w 0xd6c2bd833b04e6 0x87c4a1898f12aa 0x16ac2d2890d0bfe 0xc5404289028dff)) (q (w 0x101a486c1c90f86 0x9bc13988d3131e 0x22541ad857b0676 0x724486878f0d96) (w 0x225637f87c3062a 0x19dc401c8030cfd 0x22563e18315112a 0x107c13782c90675))) (q (q (w 0x4bc21183c3080e 0x6c423084630256 0x147c25285810bfe 0x21e404289290a4e) (w 0x225437f87c3062a 0x200a231c98f0392 0x223423187c3062a 0x9cc3754463912a)) (q (w 0x2292375c2d106b2 0xb0c13f82831176 0x209c39084f90ed2 0x107a37fc4730fd2) (w 0xcec16482cd128a 0xf66095894b07b2 0x200e3bb82771011 0xc5444ac7e90afa))))) (q (q (q (q (w 0x3e43fb49558f86 0x1eac282803d099a 0x250c1ec85fe92b3 0x118c486867b12aa) (w 0x26ec3b4883a87b3 0x9bc2f544638fd2 0x1e3c23186ca8bd7 0xf6433b888d0392)) (q (w 0x28aa1ecc7c3062a 0x205241dc7cb0c5e 0x191a486c26f04e6 0x240c05881c1025a) (w 0x2141ec8315112a 0xf664b683ba825b 0x27da096c47d0259 0x53444ac0050086))) (q (q (w 0x4b60968a2e92ab 0x200e3f488030e41 0x1f0c34380bb0d9a 0x4b64ca812d062a) (w 0xb3420f882312a9 0x72433f49698592 0x1fa43bb89031252 0x218625988609207)) (q (w 0x240e18a80851205 0x2562472c8e50ec9 0xb2c179824b039a 0xbdc042880910e2) (w 0x27f447286d30dea 0x11cc3f484a50eee 0xc5441b840b05a6 0x11242b142cb825a)))) (q (q (q (w 0x1b14224c2851492 0xb2c472c6c70d96 0xb2e0968837062a 0x532299c5330c1d) (w 0x3740b74959855a 0x22c42c4416f8316 0x1fa43bb894f062a 0x4b441b82cb0dd6)) (q (w 0x25fe09385fe92fb 0x30451a49ab83fa 0x25b443949af8186 0x1ddc18a83070492) (w 0x2002439c8370fd2 0x21443949bb84f2 0x4b4165897d08ea 0x11840ac844e90e7))) (q (q (w 0xdd4074842b1062 0xbcc30a84bd06ae 0xa143f382f707fa 0x157c2bb85470502) (w 0x1fa425385930ed2 0x1a341d5840b062a 0x1b0c1c586170d7e 0x1b1c41b82cb0dd6)) (q (w 0xb2e43986cb025a 0x277a1abc6eb1205 0xc54458442b8482 0xf421587aa897b) (w 0x21443887f70576 0xefc33e834f01e6 0x72412d826b0776 0x118419d83c306ca))))))) (q (q (q (q (q (q (w 0x1eec21182cd0fe2 0x12f4259858908ea 0x1da42a38903129e 0xd5c3f485930eee) (w 0x4b4205831505a6 0x89c44742cd8596 0x1e2448883b11066 0x16042c387750a9a)) (q (w 0x93c3d683c5050a 0xefe021859886af 0x10ae1e2845d1251 0x1eea22ec19f12cd) (w 0x11fc34044bd927e 0x4b4166858788f6 0x208c4b68a16859b 0x10ac5074599834a))) (q (q (w 0x10ae2118085130e 0x4b418a86eb0b32 0x10722ccc2cb059a 0x208c20d841d92b2) (w 0x1dd614785c88dd7 0x10ac25e47bb8b12 0x89413987bb13da 0xc542cc894f12d2)) (q (w 0xb3449f812d034a 0x4b6517847d0596 0xb2e05d87fb1011 0xb3614280bb0e41) (w 0x18ca215c7b50e05 0xa14363412d825a 0x1d963b286f08b33 0x17fa3dac24f0fb1)))) (q (q (q (w 0x211440647bb8252 0x17da3f8c6f706b6 0x1fa43bb85e100fe 0xb8c02987dc9047) (w 0x165c2518823051e 0x1cfe118873e90e7 0x223e2f08a590de9 0x21ce3bd814510e5)) (q (w 0x9bc1edc98f07b5 0xd6c427833d0432 0x694096875f0c4e 0x51443988769163) (w 0x21ce3bd83151162 0xb8c46780430841 0xa3c171806b10ef 0x70c30884329163))) (q (q (w 0x1922219c1f3038a 0x5fc0c4807500d6 0x1b0c05f80210866 0x140431385ab0ae2) (w 0x15dc48782f304fe 0x11cc253872109f2 0x1a3422d840b062a 0x8e436586170d7e)) (q (w 0x21da219c6c11086 0xb8c430806b06b6 0x1d5451d8871051e 0x6943f485970eee) (w 0x4b419b8339062a 0xc543ba88608ae3 0x1dd619b83390ef6 0x1ddc43888b112a1))))) (q (q (q (q (w 0x1dd41ad81a50fd2 0x1dec09683150ae2 0x271a2b8ca6110e6 0x15c436586c7111a) (w 0x200a2b8c31514c2 0x21ce3bd8775862a 0xa2a3b8c7710bfd 0xb741c1428b8256)) (q (w 0x11d41b4836b0966 0x1944b688ce85bb 0x1ddc438828f05ca 0x8bc14587710fd2) (w 0x1dec4a885ff034a 0x4ac122422f9286 0x194039428b88ea 0x2514210404f809e))) (q (q (w 0x1ddc438828f00e7 0x210c117835b0fd2 0x1dec09683150de6 0x205a117c873028a) (w 0x71c20887e5006a 0x1a341c1c5ef131a 0x104636586170d7e 0xc4081802d0c31)) (q (w 0x8409580bf009e 0x243c36385ab0bfe 0x6944cb827d050a 0x210c010c6cb08ea) (w 0x1b0433b888d0822 0xc542b8877b045e 0xf8c122402d825a 0x213c19e403187ae)))) (q (q (q (w 0x13e168835904e6 0x19da081c2191139 0x1afc30b86cb0706 0xc542b4822f8d1a) (w 0x10cc2cc42458ef6 0x15a433b83150e42 0x914096877b062a 0xc1e13b8306848b)) (q (w 0xe0e1eb89571029 0x8be3bd8775045d 0x16ac363812b0061 0x1dec39085ff050a) (w 0xcdc48d822510e6 0x91423a822f0672 0x8be016812d062a 0x162448682c90679))) (q (q (w 0xf5c3af82d10206 0x1f9c40783fc848b 0xbdc142838b05e6 0x17c42f485f90bea) (w 0x157c292807f0bf6 0x19da208c4a70b2e 0x96c208843391b6 0x162414782c9067a)) (q (w 0xc54122804f0206 0x8bc3bd83ab08b6 0x9160d2812d005a 0xf8c208c96d04ad) (w 0x210a2b4c33907ae 0x92c1e945718de6 0x1f9c1fe8809021e 0xe2c2af852505e6)))))) (q (q (q (q (q (w 0x1a042538597050a 0x2ec33c86710d0a 0x116c18a824b8aba 0x201411c877b0756) (w 0x8bc12285690ae2 0x8bc446812d005a 0xa2e1eb828a848b 0x1dc41e9c465142d)) (q (w 0xa2c12582d106b2 0x89411c888d0bfe 0x51419c83371236 0x91423a877b1286) (w 0xc5401683ab045e 0xb6096845b034a 0x7a616481e911b9 0x8be16f83bf0e9d))) (q (q (w 0x285c1be81e905c9 0x91649f898883d3 0x242a016c12d005a 0x24d423b858912b2) (w 0x6943c28a690bfe 0x1b1a125c02d14c2 0x106a168c6cb0902 0x11dc1ad890b12b2)) (q (w 0xb7e0d285ff126a 0x106c19bc86106b5 0x11b22b4c21b0432 0x149c25281b10382) (w 0x11b618a808510e2 0x11b22b8c90b0bfd 0xa3c1688571025e 0xb7c53484770ad2)))) (q (q (q (w 0xb40968a610496 0xb4652785888497 0x183a16fc7851045 0xb7c2f786c7016a) (w 0xb4414784a70a62 0xb4653083150f0a 0xb4216fc33710ed 0x1e142e442d18206)) (q (w 0x2c44d585aa866f 0x1b1c142872108db 0xa3c5308785066e 0x694016831505be) (w 0xb4419c81390876 0x1e12125c24b025a 0x92c168ca6914c2 0xb92125c8f1005a))) (q (q (w 0x5d40a680430702 0x4a42f5833d0af6 0xb7e0d285ff08ea 0xd6c46788950841) (w 0xb7e08181a505be 0xb2419e87bb0bd5 0x4b423a802d05be 0x25540ba42df8496)) (q (w 0x243419bc33d0592 0x27c40d282df009e 0x23f216fc103025a 0x11d4401859d024e) (w 0x265a1c0c78513e2 0x17bc3638285016a 0xe042ff443b8d96 0x16ec3ba43818876))))) (q (q (q (q (w 0x15a605a8a0c8877 0xb7c09683150701 0x264a16fc24b005a 0xb412584750252) (w 0x26942cd43818bfe 0x1e1451d85718162 0x12cc4b680728b37 0x165c2928871051e)) (q (w 0x11b401040738f0a 0xe0403986c11086 0xb7c0f3824b062a 0x1042010c12d005a) (w 0xf4c12b407387ae 0x11d419c81a512da 0x92c16f8021025a 0xcf4495857a8043))) (q (q (w 0x17fc23a81290bd6 0x13c486807285bf 0x4b44f8847505be 0x29ac21d40738206) (w 0x84039878513e2 0xb7e125812d005a 0xb7c2f7858d0d8d 0xb418a80730f0a)) (q (w 0x91a039c0210496 0x1f6c18a857110aa 0x17fc3c2812d03ce 0xe04016802100e6) (w 0x10dc4b686ea8043 0x4b40d2802d0042 0x40c027890c8043 0x12cc42286d4805b)))) (q (q (q (w 0x4b605e85f880e7 0xcf2123c7390d01 0xcea125c215042e 0xb9216fc215042e) (w 0x83c00485cf0a7e 0xb96009800f0416 0x3cc2cd81290229 0x14c43ed81b50bfe)) (q (w 0x149c28f82e5094a 0x11d41dd869d1252 0x1194233843705c2 0x4bc042824b05be) (w 0x1a3c3c084210836 0x83c1058695041a 0xc540d280210422 0x1c0c24286868043))) (q (q (w 0x1a942f341158ef2 0x206433f424b8cfe 0x45608a86870d02 0x17842a784230ed9) (w 0xb8612787e91492 0x22da172c8370855 0x20c494438190d6 0xbdc292827f0f56)) (q (w 0x232439085e105e6 0xf4c41d866c87a7 0x1f0c205831505a6 0x19a432c86630cca) (w 0x104601086590176 0x16cc2db85ad07a5 0x6ea1e9c2d30b4a 0xc541e9442b928a)))))))) (q (q (q (q (q (q (q (w 0x1f2a21dc7c30816 0xf9410f843b0e2e 0x10ee3c786fe843f 0x1196046808911f5) (w 0x18cc4af878f1201 0xe040e087c3062a 0xf7c1ce846788ca 0xf9410f812b1246)) (q (w 0x23f210fc33f0822 0x87c4a1812b0de6 0x7042c8421f87ca 0x248c23284670702) (w 0x19dc44685ab0256 0xc5410f86cd0cc2 0x87e1f2833f0042 0x1eaa1cec7c307a5))) (q (q (w 0x87c2ff43d385e6 0x9c04480d0843f 0x19621efc97b1132 0x178433444118176) (w 0xcec110895a88cb 0x87c1ad857b07ce 0x18bc4c5421f8bfe 0x17ac19d857b06b6)) (q (w 0x17fc09483e7080a 0x22406a421f843e 0xe764a1839c88cf 0x157c30781ef0f65) (w 0xa142a9854d0eaa 0x11b626680f683df 0x1f641da83550a86 0xd5c1e281d703de)))) (q (q (q (w 0x19bc32c866b049e 0x7be1f683710cd2 0xfb411980e7070d 0x22406881b881cf) (w 0x8ce43583810e8a 0x39c11980a113e9 0x25b42bd833b0442 0x84205831503de)) (q (w 0x119a050c33f043e 0x2842ff40e7811a 0x239436640a1945e 0x70442a85a283df) (w 0x19ac2ff83ed06ae 0x1a1aac6690cde 0x78449a823305ba 0xc541aa82dd8bfe))) (q (q (w 0xd5416e866086ab 0x87c19f80210142 0xb9418a84648143 0xe7405f802e85bb) (w 0x10ea017c40b111e 0x4543f889fd0176 0xc5401782330382 0xa3c16e82e50816)) (q (w 0x8419f821f101a 0x15ec19d827504de 0xbe2ff80a106b6 0xc1408ac0770855) (w 0x78417287e90eee 0xb7419d8221005e 0x87c19f8021062a 0xd6c2bd880d051e))))) (q (q (q (q (w 0xc5417281ef0142 0xc54170402f843e 0x19bc335847b0cd2 0x161c47a868683df) (w 0xb7607d80d084eb 0x21e4172c2850af9 0x70408a43058de2 0x1ddc34084630fbe)) (q (w 0xc1412787e905c2 0x1a1c16686fc822b 0x9d4110811504ea 0x7bc1ad857b0676) (w 0x87c050802f0042 0x1c1194115862a 0x4542ff81e10467 0x840f7833b0442))) (q (q (w 0xd6c2bd821f067e 0xe3445441158142 0x1a343f485630ed2 0xa141e2847b0d7e) (w 0x102c18a833b04b6 0x1b1436684470af6 0x454361821f0d8e 0xbe050835b005e)) (q (w 0xba050c2c90b11 0x25b42bd411591e2 0x9ac1ec41ef8676 0x45423a81ef04e6) (w 0x8447c402f805e 0x7be49d8638822b 0x2ec1a6827f07a5 0x149417b89290076)))) (q (q (q (w 0x178425385970a62 0x198c18a82d30cda 0x87e3ad86590cd2 0x9ae334835b0a51) (w 0x17fc49a822f03d1 0x7a621b84c108a2 0x9ac0f483a11085 0xc543ad821f086e)) (q (w 0x1984332802f0816 0x149450f41e98042 0x19a433085e50b2e 0x87e010866d0906) (w 0x79c2d188550bfd 0x7a4010821f045f 0x2d43fd421f805e 0x198418a85e5143e))) (q (q (w 0x19ac14284870cd2 0x9aa139c021132a 0x121c13988430742 0x87c21b89950cd6) (w 0x1994017831503d2 0x27fa0f4c0210cc2 0x48417982f709f2 0x183c1a0853d023e)) (q (w 0x96c016866b0716 0x198c3028665062a 0x2f433684830cb6 0xbc02786670bca) (w 0x40c02783370042 0x19640c481e9005e 0x87e010866d0c7e 0x7cc511815f03b9)))))) (q (q (q (q (q (w 0x47c09084f90af2 0x183c1a0853d0a6a 0x2ec3fe866b0716 0x120c331860508b6) (w 0x19b431f86590312 0xbc18a86670136 0x840f4821f100a 0x168c14585fe84d7)) (q (w 0x5ac3998a2284e7 0x4840ee815502be 0x15e40fb81f3023e 0x14f429a84f909ba) (w 0x2ec139866b0c1e 0x26c421826b08ea 0xc5432c8189043e 0x1814332802f08b6))) (q (q (w 0x120c31f81e90cc6 0xcda10fc0210cda 0x13c0818665005a 0xb601081e9005e) (w 0x16c2a284990735 0x136c1a085310956 0x19ac142838b0c1e 0x11d403e80b5005a)) (q (w 0x1794027866711e2 0x1814017840b062a 0x7a41d5865b0cc2 0x8433684830c7e) (w 0x84017821f045e 0x1ca016c02f048a 0x1b04370867b090a 0x17ec35286f480e7)))) (q (q (q (w 0x1ddc02d89c483d3 0x1f94502823f05e6 0x268a10fc9970fd2 0x23da117c5eb023a) (w 0xdc0f9896303aa 0xa6439b84f90662 0x261c0c485e108e6 0x15ec0ba834f025e)) (q (w 0x27f41f2822f067a 0xa0c1e9422f862a 0x87c4cb808304fe 0x8bc2f885f70bc2) (w 0x87e205831505a6 0x5d43a280fb1185 0x4ac49185eb067a 0xc5410f81e882eb))) (q (q (w 0xc543bd80210496 0x87e517802f028a 0x8be14280bd0e41 0x1ddc14285950bf1) (w 0x1252135c7e90e42 0x7cc08f812103a2 0x14f427c89cf03ee 0x1f4142860f09b6)) (q (w 0x188436985f70de2 0x92c0f4818904d6 0x7a63bd89fd028a 0xcc0a184ab0e8d) (w 0x248c07d84d101a2 0x4840e88117092a 0x7dc0f9811d023e 0x14f41f684f909ba))))) (q (q (q (q (w 0x1b1c0c4860f0c72 0x185c2f786cb0cee 0x5143bd840b0d7e 0x8418a821f03d2) (w 0x5d431a40fb805a 0x194a0a1c3e50b42 0x190405e8143138e 0xc5407d86550bc6)) (q (w 0xf6a05ec02d005e 0x9bc18a80730206 0x2f41ad884f067a 0xbcc5094073805e) (w 0x13e40f981d105ee 0xd0429e811f0242 0x1b1c1c581890c1e 0x17bc36586770d86))) (q (q (w 0x96c0a2877b03d2 0xbc1ad884f067a 0x2f618a80bd00e6 0x178c320822f0ca5) (w 0x1dec18a8073017a 0xb451688f100e7 0x1dbc119407380e6 0xb4039802f03ca)) (q (w 0xbc01685750bfe 0x213c395833c805b 0x27c41698a2680e7 0xbc122802c817b) (w 0x3ee4e3866a805b 0x4e444c861f12f5 0x11dc48e87110fc2 0x2264013897a8287)))) (q (q (q (w 0x245409c81ed004f 0x293c1ad83ef0fc2 0x50c23b814705a6 0xb4455802d022a) (w 0x50e08a802f017a 0x25ec01389150201 0x51c0a181e507be 0x406016802f022a)) (q (w 0x19941c1411591e2 0xd0425589068287 0x19ac307838b0a62 0x13c1a786670286) (w 0xbc18a80730206 0x2ec23a866d0202 0x13e0108659022a 0x1ce01685570ee1))) (q (q (w 0x40e0108273005d 0xf0c12b834f1365 0x1e2408e87e70bfe 0x14c429b83410a8a) (w 0x40c335860f0716 0xce442180730cce 0x45423a80bb009e 0xc54332866d0cb2)) (q (w 0x13e080802f0042 0x2422039c0bd005d 0x79448d83df00de 0x45423a80730672) (w 0xb40178101009e 0x19945358a32809f 0x1ce010802d009e 0x1cc0178575009d))))))) (q (q (q (q (q (q (w 0x19940178989009f 0x25b447440738042 0xbc016804f00e6 0xbe31d8736805b) (w 0x82c33984f5090a 0x3c00987c90c06 0x83c210812f0012 0x7ea027c6a90422)) (q (w 0x120c017801502fe 0x10dc354804f067a 0x108420d8603025e 0x85432e82df0f92) (w 0x82c10b800f0026 0xb41088009041e 0x1e6c27340218042 0x8ac16d402d8362))) (q (q (w 0x13e3b087a8805f 0x1ce05787191331 0x2f617a82f90a09 0x40613f83190699) (w 0xe92081c3150f59 0x15424d411591c6 0x5d61a287128287 0x13f20f4c09112f1)) (q (w 0xe620f6c2bd0076 0x42c24e41fb81e2 0x40e0e081028417 0xc2210ac48b1201) (w 0xd4437a421f852e 0x8ce4f983d4845f 0x8ca125c13b0cd5 0x4240d9423381ea)))) (q (q (q (w 0x27c3cc42578222 0x9ae09d8170813f 0x1142137ca570d15 0xac2139c807126e) (w 0x280c00d4275925a 0x3c00980148037 0xa2e14b82da802b 0x1ce3ee80730cc1)) (q (w 0xac61eb87290659 0xa643e287890e81 0xb260f281b8857b 0xb6a166c47512b9) (w 0x78442a42df8a36 0xbd63de829885c3 0x1fb2182c1e10379 0x1582196c3c508f6))) (q (q (w 0x12c0a74337850a 0xce60aa84968097 0x93c4b1840f0611 0xf9c1ff81168677) (w 0x5960b2823c822f 0xbd211ec50f0b2d 0xa5c4b042f5849e 0x19da19ec6490ca2)) (q (w 0x13f219fc2150e76 0x281403f80370576 0x1ec3f285970a4a 0x19f203fc721047e) (w 0x3d43c943419002 0xd3e3f484e30366 0xd5617582ed0a09 0x26fa1abc23d0b09))))) (q (q (q (q (w 0x7242c1438188fa 0xc2c04b830e8707 0xb8617085fe812f 0xe1e23a83ed0015) (w 0x1fa2059c0b30b51 0x62432c439b842a 0x10cc19f439d8cda 0x214335433f8cc2)) (q (w 0x4ec3fb43a18d8e 0xf6e23d859687b3 0x273c0d881c30929 0x27044f443df815a) (w 0x4c41ef87e50e6e 0x7ac10a8473094a 0x7dc0e2818507bf 0x85425384f103ea))) (q (q (w 0x69c0f943ef83d6 0x85407480ed02d6 0x15c3f743ff83d6 0x18e0338062881f) (w 0x224a033c3eb1249 0x1c7c244443386a2 0x1e1c4a2443b83ea 0x8ac145417382e6)) (q (w 0x114647386c48517 0x2952231c1270c8d 0x4a4202446581fa 0x2164010412988ea) (w 0x1f3c0cd86bb08ea 0x1dbc235846f087e 0x23f40fc87ce887f 0xd1453241f988ea)))) (q (q (q (w 0x10fc0f381f913e2 0x11d423188fc887f 0x167221fc43f06da 0x2c40cd81ff024e) (w 0x254c52344678b76 0x26143ed819b03f2 0x2c417f84750172 0xea4319899f0f12)) (q (w 0x119c4ca896d141e 0xbec4c241f98bfe 0x4a44e386d88753 0xc6c1d4819b0f9e) (w 0x10fc4af81f90c66 0x1e242d841298bfe 0x24fc3e7419b8532 0x4a4517419d833a))) (q (q (w 0x6745328345033a 0x14c50081788253 0x7e618d82d482f3 0x1f921d4c40d0911) (w 0xdfc1d2417982f2 0x10360b9817a86ff 0x51c3e087230f5d 0x35410787c8887f)) (q (w 0x3464bd896501a2 0x19fc33e84330d05 0x4ac2044433842a 0x5de20681768813) (w 0x103610d82a51195 0x2972233c1e510d1 0x10dc20d446b868a 0x11be23f887e8837)))))) (q (q (q (q (q (w 0x1a8a013c02701a1 0xf9c1c340d18906 0x88e111840c870f 0xb2a206ca570b11) (w 0x86c05042cb8916 0x11f606484c88143 0x256a23dc47b1491 0x81c0f6448587c6)) (q (w 0x125e10386f883db 0x8ca21dc48b0875 0x122c3c742338192 0x112624184488917) (w 0x7d20cdc4830335 0x3420fac1eb042a 0xd1411140d1888e 0x28610b80a08447))) (q (q (w 0x211a10bc3e30f41 0x11fc1c1447988f2 0x11fe1a2877e8707 0xba255c09509ed) (w 0x734468402f80be 0x4a609482d08993 0xdb436e802108d1 0x254c006402186de)) (q (w 0x4a2168c475118e 0x90c1bf4129833a 0xa141e281ce833b 0x90e07285fe839f) (w 0x23aa1bfc3bf083d 0xd1416844cd8f5e 0x13d652187d489a3 0x108227bc08512c1)))) (q (q (q (w 0x1b320a5c2ad0296 0x12cc4ae42ad9266 0x93c3e885ff051e 0x13444c38633145e) (w 0x13da259c475068a 0x120c14787e90eee 0x28bc47c895f119e 0x102c01089870022)) (q (w 0x12cc50b8437068a 0x4a40d187ce8907 0x68c031817c8347 0xb4c4b78945001a) (w 0xd1420584b30042 0x12cc0108a3f0906 0x1a120bec3450816 0xe7431f41a38176))) (q (q (w 0x1a040c486fa873b 0xc7403f44838ca6 0xd14168817c80ff 0x85e266821682fb) (w 0x25143d782c9144d 0xb4c259802102fa 0x227a010c3450816 0x624237417d8302)) (q (w 0x82168c6cb0593 0x15f433b402192da 0x17940ec866e8967 0x28a41e044cd8efa) (w 0x4ec38043bb8776 0x6d60d981b50392 0x1a02268c05f0c9d 0x95443144fd850a))))) (q (q (q (q (w 0x14a6142866a8a4f 0x233402080d50841 0x13ec12a82e3061e 0x356010846b0552) (w 0x11f2235c2411359 0x27227dc1af020a 0x25d4269409d847e 0x22d4342453585de)) (q (w 0x14de10a86810cfa 0x14f611583511001 0x198403e80850bc9 0x17c2d0407d931a) (w 0x2824324453f8fca 0xbe14b802e8a87 0x1b14357853d0d85 0xbb4191454d8d96))) (q (q (w 0x844894553869a 0xe8e20583a28aaf 0x15c612e82650761 0x3c607880eb06e9) (w 0x15e601082a705c5 0x15ee33483510ccd 0x6ca2c1c91f0ca1 0x21418441b39042)) (q (w 0x1b6c4b586b08b0b 0x161e1b383610d7e 0x10fa002c005128d 0x51c3e482b30092) (w 0x1c841fa83828093 0x112c4134589907a 0x113452d458d8c46 0x82a2c8c1910326)))) (q (q (q (w 0x82e22f83fb02b2 0x165609489b10bc5 0x212410585e7079e 0xbdc1a389ad0b22) (w 0x129c2af85770b02 0x12042f485df0be2 0x179a105c321084a 0x179426681cd0b2a)) (q (w 0x133622d85df0be2 0x123c0b68037053d 0x127409481550bc6 0x1584315810b0bce) (w 0x15ac42b8353065a 0xe5c239859309ba 0x129c2bb844f12e6 0x269c30a85410a22))) (q (q (w 0xbbc17b8347135a 0x1e9c19083250416 0x12042f485df0be2 0x82e2fd842508b6) (w 0xe5c0ad8155084d 0x1094240844f12e6 0x6940ed415b879e 0x56c2c88159099a)) (q (w 0xf34282850109da 0x157c2c0856b079e 0x129c2c987eb08f2 0x12042f485df0be2) (w 0x129c2bb842508f6 0x17ec24082f305ee 0x4e420f415b8416 0x8423b4139829a)))))))))) (q (q (q (q (q (q (w 0x86c153840c83b7 0x107420d420b8042 0x27242fb421b886e 0xd4e1bf8456854f) (w 0x25e1548021012d 0x25721bfc27d0f49 0x258c31043cd87d6 0x25ea20ec0c9019a)) (q (w 0x1b844a2442783ca 0xe1c0ed4457922a 0xe1e22b8129042a 0x115e06480cd0765) (w 0x25da23bc0911035 0x40405e4481866a 0xc22247c5970eaa 0x149404187e5006e))) (q (q (w 0x12b404e44cd8b2e 0xca42cb83810c46 0x12b61f388c4813b 0xac2276c2850701) (w 0x50c05e40318062 0xcb40ae86228563 0x27ba0aec89f0c56 0x39406845118c56)) (q (w 0x150608c80e381c6 0x1cda018c03113b1 0x8543f286230352 0x4a4480459583d6) (w 0x167612487d68b37 0x3cc18881030379 0xf143ec83b30492 0x16a6212832c8207)))) (q (q (q (w 0x1ed211ec23d1221 0x248413d45ad86a2 0x8ac16d82ed0696 0xb6e2cb851b0a1e) (w 0x18522d8c039082d 0x141a2ddc3170632 0x83403345c991aa 0x241428340678422)) (q (w 0x108621085068b9f 0x283a098c131035d 0x6be10a8995090e 0x141a10ac4c10a0d) (w 0x36c49c4487942e 0x12d60d784b48983 0x6bc23945e58ffe 0x17a6457850688e7))) (q (q (w 0x1a022abc5570a0d 0x17ae343867f0b52 0x1a04123812d0e29 0x20a230cc1af0cd6) (w 0x129c40b87cd0b02 0x49c43e461f835e 0x18d60d7872e8c5f 0x17e21e8c10f07a1)) (q (w 0x217c378415b82b6 0x2140e481b08c73 0xd061a086808c77 0x3b409d818109f5) (w 0xaa6154850689f7 0x141a20fc41f0a0d 0x6bc0fb435986b2 0x53e205814e83ef))))) (q (q (q (q (w 0x141a15bc40b056d 0x6bc2274437886e 0xabe1578506889f 0xfda1fdc1af07f5) (w 0x6bc22f43f7835e 0xd360d7834c88bf 0x141a230c1af08c1 0x10e42834147828e)) (q (w 0x5260a485068873 0xff20f9c1af03e5 0x1ec428343fd835e 0xd76205835c8ce7) (w 0x141a33dc7c90a0d 0x6bc39b4683901a 0x1a563c885068d17 0x112351c40b107d))) (q (q (w 0x6bc28540458816 0x15fe0d7857e8a17 0x141a253c1af094d 0x6bc2c9405180a2) (w 0x1a960d787e88b27 0xa622cbc1af0b2d 0x6bc2f04299835e 0x1abe0d787f68bc3)) (q (w 0x141a358c1af0fc9 0x102c15a46bb8e0a 0x1b6e4558506856b 0x14e236ec8d70a0d) (w 0x102c46c45398816 0x1be60d787268dd7 0x141a37fc1af1115 0x25d428347018ee6)))) (q (q (q (w 0x133e26785068e0b 0x136a388c1af0e41 0x102c37244db835e 0x1c4e20589708dcb) (w 0x110238ac97b0a0d 0x233c28344418816 0x1c7e4c185068e2f 0x141a390c1af102d)) (q (w 0xacc2834727933a 0x1ca60d789dc8567 0x281216ac1af05a9 0x6bc3fa472b835e) (w 0x1cce20588848e5f 0x274a39bc1af1445 0x102c2214739835e 0x1cee20589e68887))) (q (q (w 0x1392005c1af0015 0x6bc3f744e5835e 0x1ace35985068e83 0x141a2f6c40b0bd9) (w 0x26428343f987f2 0x1c2e38585068133 0x1f3223fc47f0a0d 0x6bc0804745835e)) (q (w 0x1d3e3e085068203 0x141a13ac40b04e9 0x6bc059441b8836 0xf660d783d88167) (w 0x103a1a7c1af069d 0x6bc15e440f835e 0xe7e0d7839e857b 0x1fa17ac1af05e9)))))) (q (q (q (w 0x6bc1ab407f835e 0x7e60d781f886af 0x10ca0bcc1af02f1 0x10fc28344338816) (w 0x9e0138506887f 0x141a3adc40b1099 0x6bc26447238e46 0x91612285068993)) (q (w 0x141a29fc1af0a7d 0x6bc31140d581aa 0x12860d784a08c47 0x141a0dac40b0369) (w 0x14d428340218042 0x154e0d785528a6b 0x141a293c5270a0d 0x6bc254414b8296))) (q (q (w 0x76e0ed85068953 0x141a3afc1af13b5 0x25c283421b8436 0x109e2138506812f) (w 0x162209cc1390a0d 0x6bc0d94589835e 0x16360d7858c8367 0x161a1c3c3870a0d)) (w 0x5878816 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220456510832658),(2,8929061901823173116039),(3,1867911),(5,9150666050929243381894),(6,1867915),(8,1867923),(10,13087408262),(12,109413756493959),(13,8781695141208057888968),(14,747680010643497031),(16,14967038066),(17,128102769434758),(19,6936818045460558168178),(20,282280555275775397087943393303),(21,15906463915),(22,309521584070553912365539541018),(23,12618090917005437362231),(24,76473450493254742536847536),(34,8191336271657536372851),(35,103366643761299),(36,8966135553199758074039),(37,133055068422323),(39,999919526887243932),(40,9335020892325443477618),(48,14462634693044667080722),(49,824242854582894678),(51,129205704024239),(57,10552519497145680920598),(60,1842008533760188443),(62,119859250954267),(63,30226503095057157787484189),(67,27203266172774358056132626),(69,707150362641645626),(71,9335169515515353694236),(75,66499000721085074328666226),(76,68915671624572379876909170),(78,174245343079359020701373032303038839365658),(79,1116998272919207993),(80,1035949974918717653),(89,1441187618846343197),(94,1837523628649365529),(103,873790146729820294),(104,1035949972367917177),(105,873796743799586950),(106,8670960626972464005234),(107,14905419600110310195234),(108,1071983720209858774),(111,161631833489447),(112,161635054714919),(113,999899734335611001),(115,1022419930287661190),(120,1612345298024603689),(123,163831125213227),(124,163834346438699),(125,8855274891437903659040),(127,1058470171944280203),(128,193520154026016),(129,63145672581771598898732953907856498786),(134,130853696299051),(138,8855486620552499224726),(139,1085497817961980074),(141,8781523973630522900614),(145,30225506907821285801525282),(146,33853612532238480413360162),(148,1581239),(150,1080949679992610849),(152,6368924223503971487847260795256872),(156,614085060385566118166249226354),(159,11289668611578937106450),(160,282280554095039643588122443794),(161,1842008533760155671),(162,12886179873),(163,102816619585650),(164,100617327632498),(165,1017931725836279922),(166,102266796662930),(167,100067571810419),(168,837770698042949747),(171,921139219441970303187357958226),(173,9150666010240803037212),(174,556723222466168892127839933873859724591136),(176,126034796609696959604080660),(178,59822521210098784730594229708680224808),(183,11437526317883373985814),(185,136901480046743),(186,120410953146515),(187,136901547188390),(188,6789226010846232313882),(190,1012669107979486758199131250722),(203,2028399433919380983149711151349784),(204,614054529363309102598229131288),(205,76171182126845784897822768),(206,131957033328807),(209,136352327729185),(215,129),(217,37783211921946417352228890),(218,777502511240898437642916806682),(231,4612194984013112541213),(237,15973671026),(238,2515266397298923014271456770277404),(244,1026941124114464925),(246,30226576958603994689978395),(247,129207516217434),(248,9335052420824926757018),(249,1441187618913452064),(250,1441187618913386528),(251,1441187618644951072),(252,562999987039330336),(253,297137347494716231541116469282),(261,133606099574997),(265,14499591248083033849922),(266,139104932528242),(267,76473450493254742537158874),(269,76473745587105728426328178),(271,12765664862997775466522),(273,9335038907827223019674),(278,100957333674372041076719688),(279,9150638968851158327395),(281,2515296122368783587791314941730834),(282,8781690634858845749382),(283,126457260597382),(286,576519582283071558),(289,15503646887),(290,16980582514),(291,8855301932278463569979),(293,8855274888140710928435),(296,100957481266341228285886534),(297,8634076146574324023435),(299,1414190210337841178),(300,8634076146023963771018),(303,1630361895557636173),(307,1842008535437951003),(309,11437499272096353927190),(311,14899765334),(312,76171477306280565729444016),(313,75264635367608206803747010),(314,69521425964111185747443827),(320,1657393389933232205),(324,8892357580805304238225),(325,12618090917005437362198),(328,30226503189645946920697890),(332,424),(334,856689267492560266759206354970),(335,12470404365078758055954),(336,12470512451469814947858),(337,34457706651298202059554834),(339,104580717175511741775888443),(340,120410953375858),(341,30226503189641548605440018),(342,1135035763588563019),(343,120410684416114),(344,3689691124599756103703),(345,8338910223695174844530),(346,579423041886100378984556101747),(347,981901281160478835),(350,4464621016580431937568),(354,11806479223652350337056),(356,96718677800160054364004384),(357,3394610781114079911995),(358,15302647983),(360,6490985157319089344654892337651744),(362,414381199336103968),(365,316943783586671117214463303702),(366,7158178969948368552070),(367,1932092074401251350),(368,106115422724241),(370,68727060783136),(372,67102135172563114608607318),(378,59380809293866),(382,297135835747199956538173702168),(386,869297543829495962),(387,1558296054712639514),(401,15052993575241854238749),(406,563013732679901244),(408,3481963),(409,8412710713539151020189),(411,68727060914224),(412,2312442301262406305528384630046738),(413,896373164769245056595105497114),(414,856725237389530740534217719834),(415,96722109214379864847237176),(416,886437612163876186140134916160),(422,193520221159456),(423,17780452848009836217045239751548026898),(425,75264635376620903280885911),(426,1837523629387644994),(427,481941791085092944),(428,129208120270962),(429,15705358563),(430,15436898419),(447,1085498359395721297),(448,68724845707293),(449,563009333223759931),(451,9150553435096881234034),(460,297137347494716228791800496162),(461,3408064),(462,9150449853955188408377),(463,58830449360938),(464,1080983769819512859),(465,1135044011469906035),(466,131957033582792),(467,999919527893614667),(468,114852565067372189482188851),(470,981890282352779328),(476,7158165463545855164550),(477,130857656139978),(479,102266997989527),(486,15772450991),(488,277331515939561726011110653986),(489,299615947582657213401764790290),(490,13429788193594314162220),(492,517946396431958042),(493,28723617905),(494,131957302051020),(495,2028404388097574244851605074886688),(496,9298240007917839073450),(503,247607957531442168561255333920),(507,1657386792527921232),(508,623996740100554288130782445682),(509,1657386792527724592),(510,1657386792259289136),(511,6491138615640113003696900110884896),(512,8892402630545473134762),(514,132507124932784),(516,8892402627796626956433),(518,1035949974516023496),(519,409860005374984217),(520,105565598990369),(522,1753209),(524,76473708738656327737770163),(525,1139547610090717298),(526,199027308847139),(527,134154512908402),(528,124258908258418),(531,9334894775044075135090),(533,125356943564954),(534,6973711533054328791094),(536,13724918087124272185396),(537,70730646814484620961644594),(538,13724936103172250435636),(539,139104933027954),(540,136905641074802),(541,37783211917445566571085856),(542,1139547611030405333),(543,102816619380850),(544,9335169525961721348211),(545,9298280541413661147251),(546,138555110105300),(548,563016481458970716),(551,1693419988130267192),(552,916146359274931756155043266610),(554,1572897),(555,199018853261347),(558,1121514516997619865),(559,1711436585663037500),(560,1711436585662906428),(561,12953460911),(562,1062978719843836079),(563,1139531114798792861),(565,15053106171831487537218),(566,224854020554795),(567,11806479192865622130720),(569,432),(571,986394433817034909),(572,563016481593196636),(573,563013732679901276),(574,3911160132179417456680),(575,69823878784448976517693554),(576,9335052420824390131869),(577,9150666030035837517881),(578,1085496718114963631),(579,1099002566376079474),(580,1711436585662898236),(581,4612231004564197179424),(582,213859441066002),(583,123315156417585040410804249),(584,216058464321554),(585,188030850195478),(586,14315123789751604543522),(587,34760307054594133097775138),(588,222655534088210),(589,224854557343762),(590,15089887040847405711394),(591,3449143),(592,34156139261156903793066016),(593,3514655),(594,3547451),(595,413),(596,202317723664432),(597,986391134678147211),(598,132502896558225),(599,3383583),(601,8043645175990665609248),(602,287),(603,14499591230488700059682),(604,563012083009732650),(605,14794739135668052885538),(606,1121530463741853896),(607,3187015),(608,96768767647783),(611,3186987),(612,14020088509751536082989),(614,576510785048805395),(615,1099002568590942322),(616,1035927976699158551),(617,1753174),(618,4206154918270511505435),(619,3350835),(620,2515266406971510306941989988876316),(621,414375148330893334),(622,3547447),(623,9298276032309361516649),(624,3383611),(625,3416379),(626,1059731987518848873676346228762),(627,14020088512500852293692),(629,2515266397298923009767857142906908),(630,68727060299805),(631,80273610948675),(634,104581381609640745281486940),(635,1558304301049856059),(636,3547457),(637,52174531574135881825911143057186021425),(638,131954280898624),(639,3318109),(640,14942313105852063088706),(641,1884262),(642,15052993570294320398402),(643,1982578),(645,4169450606598088638534),(646,3481935),(647,3514703),(648,67959377742454674933051391419256946720),(651,3449175),(653,3514711),(654,52174511276858908223245567086349860904),(655,3383643),(656,3948017612971300880406),(658,3514715),(659,8670956121169920614514),(660,131953878245434),(661,1080944184179867760),(663,702641815480746012),(665,228706002632736),(666,120405583929458),(667,911198831170329078187952701488),(668,6863013045421294633075),(669,1116972981198831736),(670,108203325485551235583762519),(671,819734302857363482),(672,8781650078820149354617),(673,981886985562406939),(674,3383655),(675,3449191),(676,3481959),(678,7261716727097430492021553269448794),(679,3416427),(680,11585073225236054728730),(681,1010265461218737063579445624861),(683,118207567519858),(685,307042983687456028022492430370),(686,126456722931745),(688,563012083009585200),(689,563012083009781840),(690,1094496769940316310),(692,1277985),(693,3449203),(696,1630361895557537869),(698,16980123835),(700,133605092925590),(701,8634112156672665083962),(702,68725584298016),(703,409875400350056518),(705,8634112154473641828406),(706,1558295504352788539),(707,1666451723256750181),(708,4612194975767178207264),(710,4612231004014441365536),(711,35737886392352),(712,34714767393886764328940354632155995598598684745762),(713,420),(714,2398342472750273396758),(715,428),(716,131956025802833),(717,1499200),(718,7505387883296789250697935456788507),(719,125357346152594),(724,4612231017211802509372),(726,109412398879118454434881627),(728,13651108582383788711955),(733,14315123812294747291714),(734,122059884773497),(735,684627416971264024),(740,1017933926738837618),(741,117659959230487),(743,1135043460707270770),(746,104580717454782197068726298),(748,60752212194323608551833618),(752,58830046847058),(754,47832447057946),(756,842266599142613106),(757,623994323982949520452337795132),(758,569519521498012310903213572211),(767,174),(769,819735405792378934),(771,837749804301860922),(773,864771402066083904),(775,193521630543904),(776,2454431560583041301546289728946210),(777,203417369329699),(778,14315123807345938333762),(780,8855301948774091194416),(783,37783175028475312430604314),(785,35738154893344),(787,16175128798),(788,12550758539),(789,123617277192009961460531234),(791,9187347839653445312657),(793,2064508),(794,62129386946608),(796,9150666053128802877545),(797,11585118278275161350194),(802,136353804632118),(803,144),(815,136353804664890),(825,986406529451376754),(826,1035945574924869696),(829,1017928977057505394),(833,9298276030116244635762),(837,30790016974870),(842,842273746773524594),(849,9335169523761758765171),(850,416),(854,1134987379708313724),(855,32438948806682),(856,2147696662),(857,614091105937023891002551746674),(858,116010826260627),(859,12415672380),(860,136355549724784),(861,120410953269362),(862,138552827412601),(868,13355960682153648021546),(877,999917327058362482),(878,68312389450507019835555954),(882,1135043460908097651),(885,6899902034917157068915),(889,15369502753),(892,517972787932479526),(895,63779392733266),(896,1139547610090455154),(898,120410952753266),(899,183626025746502),(900,12323542065895017365574),(901,986406528176250994),(902,196819561537571),(903,2629919),(904,6174670880),(905,9298239943588489093232),(906,846779546565165170),(907,8338874179505261527154),(908,1288079525166710806),(909,86447346669393527330840598),(910,1035947773545725979),(911,986406527370879090),(912,32989308665882),(913,15369388146),(914,594245071879327059109264850984),(915,120410952876146),(916,517972787932512298),(917,50032946708506),(918,13651108582383788974135),(919,32989308600346),(920,3547423),(921,846779546498056307),(922,828762948495417479),(923,931005871798895159290219675704),(924,517946946456313882),(925,7505115550093174195750185911320626),(926,108205613165563492789141574),(927,999917328266371207),(928,50031738748950),(929,124523824041323385426673696),(930,50583642456090),(931,11437526296992653131814),(932,14020088512500382261301),(933,2629947),(934,1044962122311065775),(935,842273747041992818),(936,3121505),(937,963850593868234838),(938,3514721),(939,1589821252104241226),(940,1292566082363932698),(941,6899902032168378056819),(942,12766200843584865525818),(943,97311141593120),(945,122060556427459),(946,104580938887782971285930043),(947,16980418780),(948,3416445),(949,1121496924475826326),(951,16980418748),(955,3416411),(961,1035930179346415643),(963,16711983288),(965,37783211921949166198521888),(966,4612194984015327363104),(969,30225580694794831592177682),(970,7505041265227561212034497792335922),(971,9150639008432972570679),(974,1711436585663037469),(975,1071985919098314891),(977,562985691509047338),(980,122060489121946),(982,14020088508102268911676),(983,1867947),(987,136904768495769),(988,8634112159971199967296),(991,100617260679225),(995,999919527894032538),(1000,68725584314442),(1001,30226503176130749723328530),(1002,104581381609640741120475162),(1004,13356005721448725102666),(1009,1657386792527913033),(1011,202317723697256),(1017,869297544769020057),(1020,106114684551225),(1022,16175161566),(1023,1288077325875019802),(1024,13208413754460270772294),(1028,1558296054712582203),(1029,2535548816574497813501294384840738),(1032,1612345298024849446),(1033,1396163716999209010),(1037,869297544366366874),(1038,7707909931336695836263705259753531),(1039,1504264404861640778),(1042,7708226831593123118503808989888592),(1045,8458388799046729633384101302468634),(1046,1666466560019808338),(1047,277331515939597768003812868140),(1048,2535581007851665260734022372622370),(1049,1657393389933256808),(1050,9335151511563212128460),(1052,16711614581),(1054,562985691509030944),(1056,7383693401798483610300883088785451),(1060,113652604392412726822567977),(1061,114852565094406983399596124),(1064,999917328065290393),(1065,183624683593798),(1066,869298093920854161),(1069,4103505916690493054526937070523963172245274690),(1070,108207052178234428414025826),(1074,125906296438807),(1075,1139516821147566234),(1078,1522279351986053138),(1079,122060219768855),(1080,1558296054712647739),(1082,136904767873081),(1084,128655746220065),(1085,1540294300318351379),(1086,1121502421899804825),(1088,11806479192865622065184),(1089,1139540462862344349),(1091,465561775549407417097021457150760245018658),(1092,213858904277035),(1094,119859653066785),(1096,118210788769875),(1099,1067475172176052429),(1101,136905574121529),(1103,123616834470152191827386402),(1104,13208413748962376736809),(1105,4612203994514123972650),(1106,297140974714950986839901093940),(1107,116006866083914),(1110,10551947485560669921312),(1113,1058470170803429546),(1116,1504313883556110423),(1117,114859759342597481028821024),(1118,13429788193594314203180),(1119,1490998),(1120,986394433816969373),(1121,132502896590993),(1122,1085498363825406097),(1124,3506241),(1129,16174686353),(1135,15369437304),(1136,11437499272096421175334),(1142,15772115115),(1143,1958123),(1144,1925342),(1145,1080966175620202523),(1147,297269464196800530),(1148,1523770),(1151,30225137972937062562979874),(1152,1572928),(1159,136354072821850),(1160,1504261105521393734),(1162,968374537145409671),(1163,8670987648018593210506),(1164,138553096110173),(1171,1139531114798727325),(1172,1558304301117038618),(1175,139104060145757),(1176,307044495029306073437113221154),(1178,15503966383),(1180,96768768655403),(1182,9187478466036227449016),(1183,2040037),(1184,131953609809974),(1185,12886081569),(1186,1867955),(1188,13208386729564038815782),(1189,16175055023),(1190,130853696299047),(1192,12886147105),(1199,2031736),(1200,1558304301049856026),(1201,1630361895557619754),(1206,227),(1207,1867943),(1211,8191345281055143190685),(1215,12953460881),(1216,11437499272096421175318),(1218,1245208),(1219,1917034),(1223,1974511),(1224,8486484121854260568154),(1227,66526628151328),(1229,1630433370859986986),(1232,1819518574713471015),(1233,544971292731113504),(1235,14942425704639981224002),(1236,19940793260981850140194676532354359330),(1237,106115489857681),(1238,15053106169082238533698),(1239,136352395174045),(1240,123617129618052973334986786),(1242,307042076882487431396084695084),(1243,1914089222441812010),(1244,309521583996843500562431672354),(1245,13208413754460270772299),(1246,96768768688167),(1248,1751936542890541083),(1249,4612095889977903415318),(1252,1558295504352665629),(1253,35738154827808),(1254,921139219441970303187357696050),(1255,1751936542622105623),(1258,13872496542763753201720),(1259,116010960470195),(1263,1612345848116297801),(1264,9150404801458388541468),(1265,1135043460169924701),(1266,12987624852548561371168),(1269,15369650290),(1276,539779337260333621221463228444),(1277,125358956830876),(1283,2535548816574497813508442351271970),(1285,136351656190009),(1287,1966192),(1288,111829881506892948957519927),(1290,1135035763588415581),(1295,190222692999197),(1298,869298093987930257),(1303,1785946),(1304,1245217),(1305,136351925338170),(1307,138555109343356),(1308,106394770402125176441339936),(1310,126454038577239),(1313,1135026965348057115),(1318,1958119),(1321,9298240006267967332527),(1327,1414163272303001629),(1328,1974494),(1329,2031703),(1330,2031830)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576200,get4 s2576200 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576200 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12247c1af091d 0xd4c28340058816 0x15962b2850686a7 0x12a2bcc5790a0d) (w 0x6bc04e404b8816 0x82e1058506813b 0x1332024c0490a0d 0x6bc0ae440b835e)) (q (w 0x13360d7851082bb 0xb6a11ec1af0479 0xf8c01841af835e 0x91e123866a8063) (w 0xb6e33e86c90ced 0x1a92283c4a70b01 0x109422745118eee 0x61e0c386228ec3))) (q (q (w 0x1db614c8351136d 0xcc417a89910765 0xa3c27b42f58532 0x1dce1c589488ee3) (w 0x10ce320813b0865 0x273228bc5170b25 0x12742b7854b02ca 0x5960c081850976)) (q (w 0x188a25dc6230cb1 0x2d42f9454b8312 0x14be05a852e8adf 0x1b742e480430e4d) (w 0x1b7628682988087 0x6ec052803f029d 0x8741b5801a807f 0x29617687d28037)))) (q (q (q (w 0x6a0ddc56b0b25 0x25b406c401b86d2 0x6240f9401b8036 0xb7e16f859681b3) (w 0x1eb23bac5eb0d09 0xe4c22745078a0e 0x5e60bf81788727 0xa323bbc62300ee)) (q (w 0x874201840511a6 0x263c1b6836b0442 0x8860bf88de843b 0xa3639189d713d5) (w 0x2c201c06f0009 0xdac1b4874d080b 0xc543074779843a 0x87436c87670ef7))) (q (q (w 0x1d9e37984a70a62 0x18cc18d86f30b11 0x1b6433289010ece 0x110c3bc477d843a) (w 0x240423785ff02fe 0x129c27887670c66 0x1b041a2821d0cca 0x882221c6f30efa)) (q (w 0x1934379846f01b2 0x1d9c31981c90886 0x199425384f11202 0x5743f189ac8443) (w 0x1a4430d835f078a 0x87436c89010242 0xfac45c83ba8887 0x22042ff84430daa))))) (q (q (q (q (w 0x199448083690b12 0x87436c83db0a1e 0xeee37987670c66 0x13c42af822109a6) (w 0x282a110c503094e 0x13740b5817f08a6 0x36c480836f08e6 0xda41b583e9070a)) (q (w 0x1d34326813b0c9a 0x19941b583690bfe 0x226c0b543db8442 0xe1432680db0276) (w 0xdbc1b483ed0e9a 0x16a4370822106d6 0xf6c36a847309ba 0x1b6433289010392))) (q (q (w 0x17fc3b38633043a 0x1d341dd85028443 0x133c14684d30bfe 0xc6c278855f0d82) (w 0xdbc1b48507094e 0x72410e86d906d6 0x199448087670c66 0x23bc1f043bb8442)) (q (w 0x1c8c09787a301e6 0xda411083bb0daa 0x24043b38633043a 0x57423542218cca) (w 0xcdc30788330242 0x2404348861b06be 0x87436c84a70abe 0x23243aa87670c66)))) (q (q (q (w 0xdb41b484650daa 0x17fc37982211202 0xa3403d87388443 0x15d433281290c9a) (w 0x1dbc0f385f30382 0x14c4307436d8442 0xb842b743bb894e 0x18cc18d83bb0442)) (q (w 0x1b521edc5af06da 0x2994412834511e2 0xdb431982210696 0x129c2c0855f0162) (w 0x17421f0c3db0d82 0x6843c344438172 0xd241f044538442 0x134a1f0c44308a6))) (q (q (w 0xfc0bf84cf1026 0xdbc1b480c10fe6 0x4bc04881290c9a 0xfe11081e108ee) (w 0x1a2c0bf818d11bd 0x4bc01f85d110ca 0xc5419485f308ee 0xf6c36083e10776)) (q (w 0x4a4326847309ba 0x1b641b686330442 0xe54264880a807f 0x1b8437284490e92) (w 0x1604348861b06be 0x157c3f3833701de 0xfc1468665094e 0x18cc1e282210252)))))) (q (q (q (q (q (w 0x26020c6c6d906da 0x1e1c229817f10ca 0x193423984dd031a 0x4a401f828d0cca) (w 0x20c43f3418d8442 0x1a4430d8183089a 0x212431982f30c9a 0x1b94253855f0aee)) (q (w 0x4a401f828d06da 0xbdc36c82850442 0xe120c1c93f0dc2 0x238436880db07d2) (w 0x15dc26e818313aa 0x1b8437284a708e6 0xa340c686d5127e 0xda436c803f0cca))) (q (q (w 0x884094864d06d6 0x7f201fc21d06da 0x1d5c1a6418383c2 0x87605d8680831b) (w 0x107a110c6bd0e05 0x28c1678445029a 0xfc00640a3814e 0x113c2128220801b)) (q (w 0x89601f8224814f 0x1a008c03f0021 0xfc1994007807e 0xb3e01f8944851b) (w 0x27ea194c03f0b3d 0xfc3d74333807e 0xda601f842a86bf 0x12121b5c03f08fd)))) (q (q (q (w 0xfc144436d807e 0x7a601f81e88513 0x85a1b7c03f12dd 0xfc1e64217807e) (w 0xb3601f82cc870b 0xc204cc03f0131 0x129c2af4031807e 0xaec01d82a2807f)) (q (w 0xee358822b05be 0x188c4e582c71351 0xe7a151c32d0a0e 0x4361048205021a) (w 0x43415dc12b0b4d 0xdb2086c5ff07ca 0x18dc086869b0402 0x11bc27d8880821b))) (q (q (w 0x70401842018392 0x6240fb80d9023a 0x81c104872c8063 0x81c1028584858f) (w 0xb1e0dd82c686db 0xe241cac4090b4d 0x152413d837304fa 0x17c24985190a1a)) (q (w 0x1a2410482050406 0x76c1f1810d0d2e 0x9f616381db87c6 0x3f423281170729) (w 0xd741f1827d0cb6 0x119208bc10d03b6 0xb1c32d80fd0802 0x4340ed835d07c6))))) (q (q (q (q (w 0xdea07ec637022e 0x80c2c98547129a 0xdfc1d841178412 0x1434198837304f6) (w 0x80c2c982990a8e 0x1a5c0edc209040a 0xf9c07e869b021a 0xcd42b440fd8c6e)) (q (w 0x814101857e821b 0x1b74383427d840e 0xdfe1028203058f 0xdb6346851106d9) (w 0x1c1a0ddc1bb082d 0x3f434f82050406 0x1a7a07ec5970a1e 0x230c31b437f86fe))) (q (q (w 0xe5638f837f0b4e 0x8407e86db0c85 0x13bc03787268777 0xeec1ca80fd0c86) (w 0xeee530837e872b 0x11d41af896d0781 0x1cd40a484ee8783 0x14c2e3819f0ed6)) (q (w 0x95428b849305e2 0x190c1dd86370782 0x5261ca868901fa 0x11d40ed801b0d2d) (w 0x52434d839506fe 0xbbc344401b8776 0x6c3534149872a 0x8140c6401b8292)))) (q (q (q (w 0x9f43444149840e 0x29820c6c01b0d1a 0x1aaa0c6c18d0042 0x2ec0a4831b048a) (w 0x1a340948671050a 0x3f4321818d0d3e 0xd6434d41498036 0xcc440087d90d2e)) (q (w 0x1dc18485230a92 0x814101843f0b9e 0x63434f82070412 0x1a9c07e8643028e) (w 0x6c34686ab0292 0x79404c86368293 0x1bc036802709de 0x9e0a480fd0c86))) (q (q (w 0x80c01382df0d11 0x1a52013c053040e 0x3f4321802706de 0x196c00d836c804f) (w 0x8240dd401b804e 0x297a00dc01b040e 0xaec08b4027838e 0x1a7a036c69708ea)) (q (w 0x814101806d058e 0x4bc2a3873c80db 0x18da00dc01b0b26 0x5fc0bb406d80da) (w 0x36c33880bb0b1e 0x4a42c9854706f6 0x80c10480fd0c86 0xe7c34d41178d2e))))))) (q (q (q (q (q (q (w 0x46408983eb01e6 0x1a9c08b811d0c6e 0xdec03780db01a2 0x164c16f85470d12) (w 0x81c10482050406 0x1b434b80fd0c86 0x80c34b801b00a6 0x6e07e86430412)) (q (w 0x1c1c34f88c50b4d 0xfb436e82050406 0x190c31b801b01ca 0x31443e401b81fa) (w 0x39600d814280db 0x3f61d587b9073d 0x7ca08bc289080d 0x14c08cc0af0e1e))) (q (q (w 0x33c17480b70f7e 0x83c16980210b7e 0xfe421082b308ba 0x22403b80e70c16) (w 0x51c094808d0122 0x1c5421381c1000e 0x105c11388908113 0x9fc1a6408d86e6)) (q (w 0xa94050830e816f 0x39e08d85fe8143 0x1bf208dc759015d 0xe444ef4143842a) (w 0x5de12d82248293 0x31c06688110c39 0x5e60bc8622831b 0x16ea062c0c50c5d)))) (q (q (q (w 0x8ec11e41bb939e 0x76e00d83470b76 0x80e34082470c45 0x4dc08280ed0f25) (w 0x1c8439782030c32 0x91c33586d70c4a 0x4b600d8681025a 0x7d40f980ed0a39)) (q (w 0x2682101c4f9094a 0x17c40981710932 0x23cc09642058036 0x81e03282e2825b) (w 0x1bc2104c2cd0bfd 0x1d54272422586a2 0x50e0e48142847b 0x91e127884112c5))) (q (q (w 0x6ea010c0210db5 0x6c00041bb8036 0x96e00d84988003 0x216a13ec01b0935) (w 0x6c26c42898036 0xace00d8500854b 0x141215dc01b0c29 0x6c10942c78036)) (q (w 0xb3600d848c8427 0x2292174c01b0921 0x6c44343478036 0x99e00d826686db) (w 0x18421b7c01b11ed 0x6c03c437b8036 0xdfe00d882e80f3 0x26b21c8c01b134d))))) (q (q (q (q (w 0x6c4e743958036 0xf0600d89c08777 0xc8a1e6c01b1369 0x6c26a43238036) (w 0x21e00d808687b7 0x8ca05ec01b0179 0x6c1a742338036 0xf7e00d83de869f)) (q (w 0xbf21f0c01b07dd 0x6c1aa42fd8036 0x1fe00d807e86ab 0x16421f2c01b0aa5) (w 0x6c24743e98036 0xfbe00d89b887db 0x281a04ec01b0139 0x6c09843f98036))) (q (q (w 0x100600d85ba8263 0xea158c01b0561 0x2243a7401b8036 0x2260eb837a8077) (w 0x1fa050c3450141 0x1ce4320407f816a 0xbac15243458cb2 0x1434388885305da)) (q (w 0xaa418744078532 0x107e16682ba8813 0x1a0a213c14b0085 0x2ec343442b86b6) (w 0xec4084836e887f 0xd52221c24f12c6 0x4d40b0444590a6 0x70c0c8842f009a)))) (q (q (q (w 0x130c1748213096e 0xeec24a404d81be 0x1b5c33581c3026b 0x59c35841618c4a) (w 0x15ac0b241678e42 0x163c1a881c50a92 0x20f44e582990b26 0x189436b86f11346)) (q (w 0xf640e2847c82cb 0x6040c2813b0e42 0x13741ff83de8427 0x129c23983d909e2) (w 0x189436b86e902ca 0xe8439c866a82cb 0x18941dd80ae885f 0x189424a83a1096a))) (q (q (w 0xb3420044498dae 0x114e1668494889b 0x272a155c2ed0555 0x13a04ec1d9013a) (w 0x194a027c763066a 0x9040fd41d98496 0x13c40fa81f702b2 0x15443a580d883f7)) (q (w 0x1b8c17b81ba8497 0x107a0ddc31b0c62 0xd3412e829505ee 0x14943aa88091392) (w 0x20c13e425d863a 0x192c1f680e50d62 0x4440fd431d8c02 0x96a0fdc3fd07f6)))))) (q (q (q (q (q (w 0x21432c405580aa 0x8ec22643fd8cee 0xc06041830104f6 0x1c64030c2e900c1) (w 0xeec17982ba85d3 0x7140748124883f 0x268c22ec7470386 0x4ec016446581b2)) (q (w 0x56e0ad85fc88d7 0x260223aca251461 0x162c05484dd0ff2 0x1b44af84e7005a) (w 0x25b447c80430276 0x28c40e081e70c66 0xd240588129117e 0x1d12016ca31144a))) (q (q (w 0x11ac210406d851e 0x25b40d0895f00da 0x18cc47c808503fe 0x79c0088a2f029a) (w 0xd2401684750382 0x28c409488bf0162 0x15a44bf80b10306 0x5c011402d8c8e)) (q (w 0x5e104807505ce 0x17fa011c20905c5 0x824428406d9186 0x2a625685fe80eb) (w 0x14e20c1c49d058d 0x1d40cf8459033a 0xb422a419d80d6 0x11560bf8458805b)))) (q (q (q (w 0x22ec14182c3068d 0x15f4244861f0b1a 0x1da439581c90636 0x11ae25384f10d4a) (w 0x824358886f0e89 0x62e0c5844e88eb 0xbcc14282890c1d 0x40420f447f85ee)) (q (w 0x121625385310e82 0x17fa244c41f0d61 0xc941aa448d818a 0x124602e827c891f) (w 0x124e292805309c9 0x126630b801b0d85 0x61a24dc3850bfd 0x96c262418787f2))) (q (q (w 0x17c13540e181c2 0x8ac429836c84d7 0x1bb41b6c60f050a 0x143c0c682ef0d72) (w 0x164c2a385970a36 0xb7c4298496896b 0x18b436f860f0456 0x143c25385310d72)) (q (w 0x12de17682ef0b2e 0x111624884450c1d 0x12dc31686df05ae 0x143c25385310d72) (w 0xaea16bc2ef0b2e 0xd441b982cd06c6 0x8ac1b6885310f6 0x8021b9c18d0c1e))))) (q (q (q (q (w 0x1a9427184a709e2 0x195c456866e8403 0x1c11a44b78d9a 0xcf63ff833c846b) (w 0xd5a261c1c90545 0x1bb437a84cf850a 0x45a26ac6cb0df6 0x73c32941178256)) (q (w 0x73e31f85e30ca2 0xbbc316801b0dd9 0x136402f864489b3 0x10de21b848689cf) (w 0x5e2243c49106a9 0x1fc3244491815a 0x192c300863f0bc6 0xc1e183871089df))) (q (q (w 0x107a27dc2090c4d 0x19b431f850185ee 0x165c3aa81010cc6 0x14461dd81da8a0b) (w 0x145e36f86550dea 0x824328877105c5 0xd8412386d28a33 0x102c166451d8aaa)) (q (w 0x194415d824f0a47 0xeec28e45398c96 0xc5c17b8539090a 0x1d5408083070a2e) (w 0x145e2cb86b1083a 0x17fc28ec2091295 0xbdc1e985e08a73 0x198c336866905de)))) (q (q (q (w 0x20c52181010636 0x72412543d3810a 0x154e10487fc8497 0x7140e181210269) (w 0x4ec39083e10e82 0x1b7c31686550df6 0xbdc2424569810a 0x17fc1048934890b)) (q (w 0x27e411388528adf 0x14c0e481c705ce 0x143c17b82f309a6 0xbbc38885950c46) (w 0x8240c486610b2e 0x9fc192834c8b0b 0x63c24e80bc8b17 0x16360cc818f8b16))) (q (q (w 0x268c32b4591826e 0x162c1aa459f907a 0x1ac429885a784ce 0x4841ef45af894e) (w 0x19b21efc3e1023e 0xbbc4f240fb81f6 0x17ec09d80268b77 0x227a013c66d0caa)) (q (w 0x1f9a2dfc32303a2 0xdfa1b1c36306ca 0xb1a1bfc321021e 0x171e2c582f705e6) (w 0x173e06587a30c61 0x1ec0e381670165 0xd1a059c4a709e2 0x1c441c1846104ca)))))))) (q (q (q (q (q (q (q (w 0x71e25385810392 0x123c1a384c90939 0xbb417581c7064a 0x16542c081850302) (w 0x1ac20e3c05f094e 0x16c13e426584ce 0xf8c10b434784ca 0xe0e3ae8660842f)) (q (w 0xcfa153c2a70d89 0x149425384f109ee 0x1ad42f6433f8b2e 0xcfc0bf85ff000a) (w 0x14c171828f054e 0x14941c184a300e6 0x342039c2090b2e 0x17c424242a78806))) (q (q (w 0xf6405980c90bde 0x58c03e8383004e 0x11cc25285970a4a 0x1a2c08284ea804f) (w 0x268c06c86c91142 0xe74333857b0a0a 0x198c302866d0cd2 0x129c27881630cc2)) (q (w 0xe6c2a785930a8e 0x9e013809b0ade 0x165c29280850a2d 0x1afc23286ca867f) (w 0x13c40b1833f0c2e 0x4ec2c9849f094e 0xe0e1cd854f004e 0x12741598323016d)))) (q (q (q (w 0x17fa05bc1d101ae 0x123e04283d91272 0x1dc03d808f0621 0xa3c2ce408f8412) (w 0x4744de85fe89d7 0xaf408783cc8a0b 0x1f9c17b8285062e 0x157c335866d01f6)) (q (w 0x199c330838b094e 0x116c2b7866d0cd6 0x2a1e6c3ab0a72 0x19542ff8053000a) (w 0x8242cb84a30e36 0xa9e10482a68b3b 0x193c325847f0ca5 0x16742ff8415054e))) (q (q (w 0x157c298853908b6 0x1b2a2e8c56f094e 0xd8c24a45698ad2 0xf622f9c3a10782) (w 0x31c07485f31272 0x4740e181c501b6 0x15a44d180d90e8e 0x17440b1813b0bfe)) (q (w 0x129c2af84f10a72 0x1252074c593093e 0x174604283c10d7e 0xf361e683ab01d1) (w 0x1952202c2090809 0x17fc269840507be 0x1bb431686df06da 0x129c29886fb0cda))))) (q (q (q (q (w 0xdb62cb851b0a1e 0xa222f9c2ff0756 0x3ec2af82f305ee 0x19ac1428663094e) (w 0xf342f983ab08b6 0xa262b786670a72 0x17fa25ac4b509a5 0x7642324611854e)) (q (w 0x1b5c25a86110ca6 0x129c29884f10c4a 0x7662b78593093e 0x193a232c2a70969) (w 0x12d6367861d07be 0x12d423fc36308fd 0x116c0ec85ff08ca 0xf342f982ff0756))) (q (q (w 0x129c2af85310a72 0x10520ecc56f0512 0x58c2ce82898c22 0x19b21e6c5390ade) (w 0x9c31f45698ad2 0x194a013c1d908b6 0x76429c845b0706 0x1341dd82648707)) (q (w 0x48412f82bb058e 0xbcc1a880c7023e 0x183c25a8773057a 0x3a41c18363050a) (w 0xf342b482f7004e 0x151c253855f0a62 0x14e41cd854f0b26 0xb5c26940278ade)))) (q (q (q (w 0xa2437685ff080a 0xa92074c5390ade 0x2284179811f016e 0xbdc12f89a301b2) (w 0x199c2bd80fb0c7e 0x181433686690cd6 0x129c29884f10cc6 0x14b207dc5930a8e)) (q (w 0x2cc12f832b068e 0x19541a8860f0582 0x18b437686f50df6 0x582132c4a70a62) (w 0x165431188a1038a 0x1bc4241865306a2 0x15bc2c985470dd2 0x47c090804c82c3))) (q (q (w 0xa14307863504be 0x192c2c1877305ee 0x153c25385310ca2 0x164c2a3838b0e1a) (w 0x261c1a8808c809b 0xbbc0b684d300a6 0xe2c026813b0312 0x3ec1328161096a)) (q (w 0x151c24f845b01d2 0xe6c2a785930ad6 0xbfc2b7853903b2 0x47449c4027804e) (w 0xe741c984cc809b 0x10942e386110c7e 0x19b433786670cbe 0x15dc29886630c0a)))))) (q (q (q (q (q (w 0x3a62b78027094e 0x16e207dc3d108bd 0x17fc10480e3095a 0x11841bf845e82c3) (w 0x10942c581c9107a 0xfc41d582f702c2 0x257c25385810a62 0x1c0c100865482db)) (q (w 0x117406c41d98dbe 0x195c37186310276 0x18040c983d084cb 0x72423782c508be) (w 0x99421282c90b16 0x3a40b681d90b3e 0x160429884f107e2 0x9c2c9849f094e))) (q (q (w 0xea443840e98756 0x138428f87690c76 0x5b60e484f109e6 0x414162819308f9) (w 0x6cc0b6878b0c96 0x21418d843b0496 0x113a0b6c1c9084a 0x160417982f707d2)) (q (w 0x1094253855f0aee 0x19ac33786670716 0x6ce33186050cda 0x129c298855f08fd) (w 0xeac37787030dfa 0x162418d836c83b3 0x10142ff424b8df6 0x1922144c56f04cb)))) (q (q (q (w 0xa240b686bf0402 0x15bc12582ef09a6 0x14c423285fe82db 0x5b417f824b094e) (w 0x3a42b781b303b2 0xfa20b6c0270756 0x624325860105ee 0x157c2c083210906)) (q (w 0x724253848b0c46 0x764125816d084a 0xeac013856f0366 0x135c2e340e981d2) (w 0xdec2b8871082db 0x113c0eb83f905e6 0x4fc0c480d91142 0x524209803d02da))) (q (q (w 0x151c2b5854f058a 0xe6c27c87550aee 0x165c37f84a70b26 0x199c2bd8473084a) (w 0x181433686690cde 0x145414f403d8cc6 0x16c15f849d091e 0x104c0e181c501b6)) (q (w 0x4743458813082e 0x62406c88e11142 0x58432b859f0276 0x13e426e85470ad6) (w 0x1bdc23983510b26 0x1bbc38186e30c62 0x15bc01380e9007a 0x13242c88412827f))))) (q (q (q (q (w 0xeca0b0c62d0dbe 0x6620b6c0f50796 0x1b7c0b0818f0852 0x164c2b581630c5a) (w 0x20f40e4862301da 0x19540c0812482c3 0x153c076816d02c2 0x20f431187550b02)) (q (w 0x165c25383510736 0x1b7c31686ed0dea 0xf409f81c907e2 0x4962b7802701d2) (w 0xc940c8819301f5 0x20f424586230b02 0x3ee31081c9094e 0x17fc10483e70a81))) (q (q (w 0x60a0b0c83d023a 0x193c32586010292 0x6440c984c90b06 0x151c19283210312) (w 0x122c31180fb0b02 0x10940e484a70b26 0xfc409f812502c2 0x15bc01380e9007a)) (q (w 0x88403a8a3681f7 0x29c0298890824b 0x4ec0c4868b082e 0x200411381250cae) (w 0x1bdc37e835109be 0x129c2bb86ef0e06 0x29e2c9856b0a8e 0xf14092c7e30729)))) (q (q (q (w 0x1bd437d87ad02ba 0x157c36f862d0dda 0xfba09fc4a70b02 0x5220aec6f10c42) (w 0x16a4374872506a2 0xc94190810f02ba 0x1094162848b08be 0x20f423780ed027e)) (q (w 0x16042a380a70392 0x3ec253859309e2 0x3a4013856f007a 0x3d408783b2804f) (w 0x15c41e383f6807b 0x1ac409a8196814f 0x3c43b681ab020e 0x3a60ac85930a8e))) (q (q (w 0x112c26982a70865 0xff207dc65905de 0x4d610480770622 0x4d207dc0fb0bfd) (w 0x42412b80fd0492 0x154c07d413f8cb2 0x3ee2b780270d0a 0x41c358805501ad)) (q (w 0x3c43b680e90356 0x1560ac85930a8e 0x105c029828f0b79 0x1db40d581a70d62) (w 0x164c2b5867d0cb2 0x3a6104867f0f72 0x22f417982b30ab1 0x3c63888571047e))))))) (q (q (q (q (q (q (w 0x3a41e18111125e 0x1a1c1f886790382 0x19fc3dc839b0a9e 0x19041dd898081d3) (w 0xbcc26982bb054e 0x1c441778571047e 0x164c24f86790c12 0xe6c2a786590bfe)) (q (w 0x34402980048223 0xc5409a83450d62 0xec42ff82490222 0x19fc3dc839b0a9e) (w 0xcd42f340058412 0x95c09f83fd00f6 0xae435141118cb2 0x1964042807b0656))) (q (q (w 0x8ca09fc3150d0e 0x4fc3978721027a 0x97c1ea855909fe 0x141e1811101e2) (w 0x1a1432c867901d2 0x153c23984a507e2 0x15bc3dc80fb0736 0x9c34385530cfe)) (q (w 0x1a1423f8680800b 0x129c2af85310cfa 0x9c1d5856f000a 0x7c4275813481d3) (w 0xff403d85e7066a 0x164c2b5865900ee 0x3c6104839b0a9e 0x107c2ff82a70c81)))) (q (q (q (w 0x19e4304867505ee 0xe6c2a7867f014e 0xe2c3dc84a70abe 0x151c34083410cfa) (w 0x19fc07886b10b26 0x1407486870f72 0x162b780270d0a 0x117c18a81a90f29)) (q (w 0x82403b842508f2 0x3ee13e85c681d3 0x196433c86090102 0x129c29880050d0a) (w 0x89c03a4111804e 0x26c4075864106f2 0xe441ca85c501ae 0xbbc17b82fb09a6))) (q (q (w 0xc840e6837b089e 0x11e422f8749064a 0x109432c86790c12 0x151c25385810aee) (w 0x4f413e40758b26 0xef407986af0b8e 0xd7408880750786 0x19f432c86790c12)) (q (w 0x129c2988685000a 0x35e1f1856f004e 0xb1c4d882650c81 0xbcc17b84d3079e) (w 0x182417780750502 0x27541c5855f0cf2 0x19f434084a70aee 0x1a1400284250ade))))) (q (q (q (q (w 0x9c203ac0d7004e 0x17fc2d283e70256 0x9c002807508b6 0xf1402a40d78ade) (w 0x35c340877513aa 0x15dc03a87b90cfe 0x196433c8609094e 0x109422d856f0cfa)) (q (w 0x160138685000a 0x9e14283010c1d 0x181433185390742 0x143c25385310cc2) (w 0x3743a340558b2e 0x42c0e181a90ba2 0x21430b89a301b2 0x164c24f84a709e2))) (q (q (w 0x15e439f817680eb 0x243c26980630576 0xf0417782f305ee 0x185c34780d10006) (w 0x1b0c03a85430d7e 0x15410480850d96 0x1022001c0050ade 0x19ac104865f0ef6)) (q (w 0x1425385310a72 0x165c28788b880ab 0x102426985390df6 0x1c0c04785fb066a) (w 0x82403d80770dda 0x82429a80d080c7 0x10c018835a80eb 0x13c403a8415117e)))) (q (q (q (w 0xc6002856f094e 0xd6c10385270d65 0xcbc3418a370a6a 0x8243d482a90812) (w 0xc42fe80770442 0x1dc02a806300f6 0xc62b780050006 0x7c418a860f0bf1)) (q (w 0x129c29882a90812 0x38c0bd40758412 0x1d420a408f8412 0x1dc02a806300f6) (w 0xc42b780050006 0x4e401280a280eb 0x19400586ad017e 0xaa420487270ce6))) (q (q (w 0x88451b85350b72 0x2b400d40258412 0x1d401285fc8147 0x15403d80630062) (w 0x1dc002856f0006 0x82403780d08007 0x2442018c727004b 0x11fc071801f003a)) (q (w 0x19b406882851466 0x17fc2d182090cce 0x143c253855f0a62 0x19ac2cb86b100a6) (w 0x24c200ec6610a72 0x1cdc090811f02be 0x18fc1ce89a30976 0x15dc29c866b003a)))))) (q (q (q (q (q (w 0x198c0018005094e 0x762b7866d0c0a 0x1c2200fc3870bfd 0x18b436f822b0556) (w 0x1ac4287805d0d96 0x14e400f84d30b2e 0xf5c08b401f8dda 0x18f42db851707ce)) (q (w 0x1442cb85250d52 0x134c365840f0bb6 0x2cc2fd83f100be 0x1c0c00f86b10caa) (w 0x1441ef86fa80a3 0x7c32a839b0a9e 0x142b786df0c5a 0x194200fc01d0006))) (q (q (w 0x1aba028c64912c2 0x5fc097858f009a 0x34404780e3122a 0x17fc35880530412) (w 0xc00e801f0ade 0x194a026c01f082a 0x189436b86c7090a 0x193c24286c280ab)) (q (w 0x15423f83630c3a 0x18e253855f0a62 0x15427b82850b09 0xa3c02885970a4a) (w 0x14c29285570e2e 0xeac1ad86b10b2e 0x134c3ff864480ab 0x165c251806300aa)))) (q (q (q (w 0x14e4002856f009a 0x76001801d003e 0xa8400fc27d0a29 0x1563938414809b) (w 0x82435880530ac9 0x1d6029872680c7 0x9f41aa824d103d 0x18b437686f50df6)) (q (w 0x94c06940bf8dbe 0x2a069c2090842 0x2fc29a800b8412 0x1742cb850f0936) (w 0x1ac429c806309a6 0x1ac4029805480c7 0x142b78062817f 0x134a031c01d0006))) (q (q (w 0x14c32a805f0e4e 0x14c002801d00aa 0xe00180630d62 0x76307831501a9) (w 0x3ea02ac4a309c9 0x185c35f84a70a62 0x204a031c0850102 0x18fc1ce87ff07b6)) (q (w 0x14c41e940d5800a 0x35e330845b094e 0x102c184831f0099 0x165c292824f1252) (w 0x1814330866901ae 0xb4c002849b0006 0x23e04785fe809b 0x5fc0ca85cd00d6))))) (q (q (q (q (w 0x72404286cb0c46 0xc02681c902f2 0x21403186ca81af 0x35c32f81c902f2) (w 0xc6c23a40638006 0x150c04282d081af 0xd4174864881bb 0x1ac439081670196)) (q (w 0x11bc04f807101ba 0x128c169804d0392 0xc25384f10b2e 0xb1406a404d80c6) (w 0x7e432440718cda 0x134c03880dd0ffe 0x13c4251849f009a 0x18c25385970b26))) (q (q (w 0xc4336404d8006 0x134c17f80a280c7 0x1814002804d00c6 0x3ea031c56f0cce) (w 0x134c02e86050cc6 0x18c35880530e4e 0x1400184a70a62 0x10aa031c66d009a)) (q (w 0x17ec29d832f04aa 0x19cc204806f0062 0x1dc154870b0e4e 0x28c37640318412) (w 0xc426982ff0c5a 0x23a038c45b00f6 0x188c0bf84d900a6 0x1c426982ff0392)))) (q (q (q (w 0xc622d807b0062 0x1c61b3836508bd 0x134002856f0061 0x1632018c00300c6) (w 0x22040a980ed020a 0x138c27885310362 0x46408d84b1095e 0x18b436f81c9015e)) (q (w 0x23c02982e2811f 0x23e10482a902c6 0x28e08280710281 0x3b42c08191006a) (w 0x188c35887210e5e 0x58c047883d094e 0x54c051408f8392 0x1cbc076858100ba))) (q (q (w 0x129c31186b10e42 0xc404784d3107a 0x140b180630392 0x21a018c04d0006) (w 0x26c031c68b0072 0x18fc302845b0686 0x10243e380a100a6 0xc2b782a90e4e)) (q (w 0xe74002804d05fe 0x21e10480770062 0x75c01c816f0671 0x164c311868b093e) (w 0xc04384d300be 0x19b43028663000a 0xe7431f856f0cce 0x1d435880398062))))))))) (q (q (q (q (q (q (q (q (w 0x134a03ac04d000a 0x18fc01c80750bca 0x19429d40398062 0x2784293872700d2) (w 0x10c05982c906b6 0x13c40e48623117e 0x17c00d4065894e 0x18b4376865500d3)) (q (w 0x27c03284d305fe 0xc401c81c90c46 0x14026856f0006 0x1d4164864480eb) (w 0x27c03284a709e2 0xc401c81c90c46 0x15bc0028003009a 0x165c29283068007))) (q (q (w 0xbdc01b844c8063 0x19e430485d50062 0x165c29286770e82 0x126c32c83fd0d0a) (w 0x3ec34340318006 0xcd420484148073 0x2042f380390412 0x19e4304807700f6)) (q (w 0x2fc25385310cb2 0xc00280310d0a 0xf1c13183f68007 0xc605d8002800b) (w 0xb426982ef0d09 0xe00180310073 0x7da018c03f06c5 0x15f4337403f8242)))) (q (q (q (w 0x1b1a032c661009b 0x185c35f864907be 0xfe0c2803e80eb 0x21e31886e307bd) (w 0x23e1a687511039 0x91c08488890aa9 0xe7c2a781010762 0x129c127839b0a62)) (q (w 0x103204fc57b0cd2 0xa2c2698277114e 0x8242cb851b0afa 0xa0c14e83a3015a) (w 0xc6c2cb857d0a4a 0x198c30286670cde 0x28e029823c8143 0x270a059c20903dd))) (q (q (w 0x28e142860f0146 0x93c05fc52303b5 0x181429486690e22 0x10f402240d58cc6) (w 0xfb2022c239046e 0xba413e84f70da6 0x17b41718033051e 0x14942a78053083a)) (q (w 0x165c1cd87410946 0x3540b1820905a6 0x15bc24d85ff0806 0x9f41aa40dd8a72) (w 0x1d04395848681db 0x184c24d80d5010a 0xa5c2c9856b0b0e 0x35629c80dd09a6))))) (q (q (q (q (w 0x1afc36680450549 0xe2443a40458412 0x7242b1832d08de 0x1cc04d804481bb) (w 0xdca022c0030806 0x114039c4d305da 0x1b141a8825f01ba 0x151c2a785ff0936)) (q (w 0x14c4160850f0a36 0x165c2c9839b09e2 0x166436384a70e22 0x15bc06a86610d86) (w 0x1d02022c5390006 0x7e43718631090e 0x13206ac2d50632 0xba2026c529048a))) (q (q (w 0x1d0420584a30562 0xa1416583190b2e 0xab437e86e30c62 0x124c29040dd85a6) (w 0x28c04286f10eca 0x91406e81c90636 0x28e026808502c6 0x28c269824501a9)) (q (w 0x14e4001849b009a 0xebc1bb40a3808a 0x159c2af82030a8a 0x8a43f180df0a16) (w 0x96c15d84c5071a 0x128408f81210782 0x63c2e640d58102 0x12bc02a853100d6)))) (q (q (q (w 0x1afc30b80af0232 0x6411b40558392 0x173417e819f0472 0x15402982b105ce) (w 0x1284090811f01aa 0x23c1e283250642 0xb4c12286cd0392 0x1b1c3308163088e)) (q (w 0x1b0c30b86bf0b32 0x82400180b30d8a 0xbb413e83228033 0x1c44261805d080e) (w 0x6426984990456 0x166436380b30d8a 0x198436186170d7e 0x111c29c80450146))) (q (q (w 0x198200cc56f0006 0x47426040458142 0x84c1f081b502d6 0x1b8c31885ff0276) (w 0x127c04280d70cae 0x15623984a50b26 0x1afc32482010d99 0x12dc02a84d280d7)) (q (w 0x114035808508d6 0x128c1ae83ab042e 0x8e413a406b8b2e 0x15c17182fd087a) (w 0x19435884d300a6 0x40430787ff0582 0x19ac31f8529004e 0x111c33186050cc2)))))) (q (q (q (q (q (w 0x143c25184a70a62 0x1122032c2090b2e 0xf640e181c507fe 0x1b5c329842f07c2) (w 0x127c25384f10c4a 0xcc2ec408f8b26 0xadc13a827b0c26 0xb9c1718227051e)) (q (w 0x23c1428031087a 0x14942878307062e 0x1ac2c9856b0b2e 0xc1d58055010a) (w 0xce104874100a6 0xbac02e86130149 0x134c2c38297043e 0x1d43a080850066))) (q (q (w 0x14942b5806b00ca 0x15bc00185970b26 0x13433040338032 0x195c04386fc809b) (w 0x156122808508d6 0x165c2518245096d 0x132035c4d303f2 0x154c026807500aa)) (q (w 0xce00c80030066 0x198404f845b0089 0x76a022c3f10006 0x132c4e680f906c2) (w 0x96c0e181c50ae6 0x154402d83470776 0x1074183813b07b2 0x14c26980d70a32)))) (q (q (q (w 0x111c0428741067a 0x15ac2cb85250946 0x153c23984a50b26 0x13602280030736) (w 0x824147868f04e5 0x134c14d820480ab 0x114420b842300aa 0xf8409d8351007a)) (q (w 0x185c35f86490d8a 0x127c022804d0d86 0xe6c2a785930ad6 0xc41ef403d8006) (w 0x15440e281650063 0x165c2928519083a 0x14c0428473094a 0x21419e84d30e82))) (q (q (w 0x1d42cb85250946 0xe6c2a7803d00ca 0xcc00c856f0006 0x19bc43687d0807b) (w 0x134a022c2d3048a 0x9f4289804506aa 0x14c420581010002 0x181433484a7049e)) (q (w 0x144427a40458cc6 0x1bdc32b86e30c62 0x165c3a080d70a4a 0x114042835b0436) (w 0xf4517804500d6 0x642b780030066 0xce18a830c8033 0x189436b85a70df9))))) (q (q (q (q (w 0x72424885ae807b 0x151c0c686cf0dde 0x16c413e40458b26 0x2f407286b103da) (w 0xbe4334857b04be 0x67430385c301fe 0x198c1ae81750806 0x15ac29487110c0a)) (q (w 0x151c2a780730b26 0xb04298850f0a36 0x165c2c9839b0bfe 0x19ac2948711094e) (w 0x13617f80030cce 0x33c0bf875f0225 0x5d400683b906be 0x1562ff84030032))) (q (q (w 0x116415a82190749 0x67c0228385087a 0x1ba43078a3d062a 0x19610484a70a62) (w 0xd5404d827f080d 0x8ac43d86d7025a 0x101a035c5970a36 0x1ac142836307ca)) (q (w 0x8ac253855f0a62 0x162c038835480d7 0x21ec13e806b0392 0x129c2c085310456) (w 0x17fa035c5970a36 0x151c0c6806b00ca 0x13402a84d30b26 0x6417f80030a72)))) (q (q (q (w 0x1ac137404d8ade 0x14e4104865d0c1a 0x6417f804d0d32 0xe141ad404d8ade) (w 0x1c1406940558836 0xfac29380e680cb 0x17241df893c80d7 0xa34037806b06b6)) (q (w 0xc3c39387c70686 0xaa402a820b0042 0xd6c032406b8412 0xaa4307801d062a) (w 0x7243bb806a803b 0x15400e866b0dfa 0x14742b782a90042 0x129c2988019009a))) (q (q (w 0x214c24340658006 0x8ac222801a80d7 0x14c433186670cd6 0x6342cb850f094e) (w 0x50a037c5930a8e 0x1640bc85d7033e 0x634374801b015a 0x16600185930a8e)) (q (w 0x114115806b0035 0x1643078363048a 0x194269818d00de 0x14c42af850f0a8e) (w 0xbfc25385970b26 0x64026851d0ade 0x1e3434e40458006 0xd7c45983150392))))))) (q (q (q (q (q (q (w 0x1d8c02786a10d5a 0x3c009820d0cba 0x147402282110012 0x262ff82090032) (w 0x272a007c0630d61 0x4e253855f03f6 0x103425e828f1059 0xc450740458412)) (q (w 0xdd41c484548063 0x31c066861d11c2 0x1362c98547093e 0xa3c41a889708d1) (w 0x13e20984170846 0x22fc47c804d0061 0xc2b780090a72 0x188425c86308063))) (q (q (w 0x121a026c0c9019a 0x180432b85af0b16 0x129c298864b0c7e 0x3c0be835480b3) (w 0x14a4276858b0026 0x198c302866f0cd6 0x4e02f84a70a62 0x18e160818705f9)) (q (w 0x10426d8315012d 0xdac3e380770116 0x14c1be83530872 0xbfc39387050d76) (w 0x14a410480430552 0x1341b183de8083 0x914253855f141e 0x10c27d804106b2)))) (q (q (q (w 0xc40048019117e 0x91402c40418006 0x3242e7406589a6 0x4c01e836307be) (w 0x157c298805f0d62 0x13ec0328245094e 0x111c1b8804109a6 0xc4004801905fe)) (q (w 0xabc0a640138006 0x382020c41b0e02 0x2040b880eb018e 0x7fa032c13b1302) (w 0x220a035c0b108c6 0x164269406f866a 0x10432a40598086 0x266c188404185de))) (q (q (w 0x1ce104833500de 0x1d637e80d70d8d 0x105c3d6828f0065 0x1f640d681ab0492) (w 0x1dc32785831146 0x194c4c380590412 0x164c2b584a70b02 0x15bc1ad86a50a9e)) (q (w 0x1952019c1290cae 0x30c1c585c110fa 0x20cc2c582b1024e 0x17fc4c385a1039e) (w 0x194c300864b0c9e 0x129c2af85310252 0x195c01986b10ade 0x21542d040338252))))) (q (q (q (q (w 0x1ec2f1805983ce 0x98407640878252 0x10d2045c76d0e52 0xa4c16c815f1002) (w 0x23e0d884170826 0x12541c780a706a9 0x9f42b6808f026e 0x17404580f5059a)) (q (w 0x15ac2a384a70abe 0x153c23984a50b26 0x176358845b0d4a 0xd4030c2b100c1) (w 0x1db435783b704c2 0x153c09486010c96 0x114a045c6b10d4a 0x23401b815f071e))) (q (q (w 0x151c0d884170826 0x11cc25285930ad6 0xe3c42e408f80a6 0xd409b81a7069e) (w 0x134c04580f5011e 0x15bc327858300ba 0x151c09486010c96 0x82435880530b26)) (q (w 0x10c02084d280bb 0xd6c019808700ba 0x194c2b785ff130e 0x11d426940338252) (w 0x150c32b81f90636 0x16409480330c92 0x4a401985ff09de 0x31400b84588067)))) (q (q (q (w 0x3a437680178342 0x1e0c2e983c50182 0x129c2c0856f0dde 0x10626985930ad6) (w 0x105c20982bf053d 0x1454020835100b3 0x14c02f805704ce 0x20404285930ad6)) (q (w 0x1db2020c04d0276 0x104c4d083c901ea 0x5c412d806506a2 0x127c02680411302) (w 0x4ec04085930ad6 0xafc00f829e8083 0x5b420b8413040a 0x1ba431286fd06a2))) (q (q (w 0x15ac24f813b0082 0x15bc352854f0b26 0x140a00fc081010a 0x13400d40418ade) (w 0x10401e805f010a 0x4a400f804309a6 0x14c42ff898706b6 0x7e2b78033094e)) (q (w 0x14c401ec3950c1d 0x1f8c13386bf094e 0xe845218617078a 0x261c042801f0e3a) (w 0x7e2b784a70abe 0x82437681150f6d 0x10941cb818a8083 0x174c0e584950082)))))) (q (q (q (q (q (w 0x1ba426986cf0dde 0x4289805906a2 0xf6408380c9059a 0xbfc02187390276) (w 0x15ac25385770252 0x1bba020c4d30b26 0xf202ec6c301ae 0x1f8c35f803d84fa)) (q (w 0x157c29883c501ae 0x14c00b4065894e 0x5c2808702802f 0x1cac03f85fd0182) (w 0x19436686e30bba 0x15c02d8987009a 0x10402e80750d62 0x134c029805b00ae))) (q (q (w 0xd6c00f87ff0d62 0x165c25185ff130e 0xf7200bc56f0066 0xcd4037831104da) (w 0x1dc2b78783003f 0x1dec18740418412 0x4ec1a88417051e 0x164c2b584a70a62)) (q (w 0x21400d406f8412 0x32403985de8037 0x134c02f801a80e7 0x1cc094806f0086) (w 0x1a942a7807700f6 0x6c00f88f28037 0x1dc2b7835b0082 0x21542d5401b8412)))) (q (q (q (w 0x21400d807d03ce 0x1641a885028037 0xf6406480010a26 0x4a417f80430276) (w 0x7e26985930ad6 0x27340ef825d00b1 0x57c274856d0a26 0x104c1dd800106ce)) (q (w 0xf641a881070192 0x164c2b587390276 0x16c2cb84a30ffe 0xc8c4fc40418d62) (w 0xe2c179800504fa 0x1afc365860f05ee 0x129c2af85310c2e 0x162cb852509ee))) (q (q (w 0xa3c002833f0d8d 0x1042ab821b0e2e 0x14c02d801f0a06 0x6c3ff86b109a6) (w 0x128c2a7801708b6 0x7ac01985970d4a 0x261c2b7835b0252 0x6844c240058bfe)) (q (w 0x2e4531801780d6 0x17fc002802d09a6 0x1052002c5ff070a 0x252c002401b805a) (w 0x1647c85ff0412 0x7e2dd82ef13c5 0xce0ed84bf0459 0x13a02cc57d0c91))))) (q (q (q (q (w 0x10c269404f8412 0xa3c1d3839e80d7 0x8242c9856b082e 0x1ce10482e680df) (w 0xc4a03ac2090621 0x824185407b8412 0x1fe104876280fb 0x342040c20904b1)) (q (w 0x8242f640858412 0x22e10481f0810f 0x25da047c2090e7d 0x82413a40978412) (w 0x27e10481028137 0x1202050c20901c5 0x1bac2ff40a38412 0x29e48b85fe814b))) (q (q (w 0x17fa056c9150bfd 0x294c2ff40b18956 0x19e03385fe8167 0x17fa04cc0990bfd) (w 0xb742ff40a18142 0x15602a85fe817b 0x134a00bc0170bfd 0x25b411a40c1805a)) (q (w 0xd9c1b084128187 0x140188658818b 0x1a1c27e84b2819b 0x19e402f81ae819f) (w 0x1a437740d18182 0x1a62c98547031a 0x332069c0050821 0x942066c0050822)))) (q (q (q (w 0x35628482c70476 0x102001c0050005 0x19f433f87b901e2 0xc422d849b000a) (w 0x183a020c0cd000a 0x19fc1e28347024a 0x182433e86870d02 0x376253855f0a62)) (q (w 0x10406e80050061 0x14066813b018a 0xc624d85930ad6 0x137413580c70409) (w 0x5b409d80c108e6 0xa6c20986a50a9e 0x164c2b58351082e 0x13a020c0c10276))) (q (q (w 0x2234020843f021a 0x34c1a8813b1422 0xc406088790aba 0x126c2c9856b000a) (w 0x1bd423f86e68063 0x129c2af85310de2 0x31e11286e88083 0x1a0433b85ad0cfd)) (q (w 0xc2066c67d0d0e 0x58c21b40318ade 0x376001896d0062 0x37e23d82c30861) (w 0xfe414382410ac5 0x74c315857301be 0x181400184470546 0xc400286590cc6)))))))) (q (q (q (q (q (q (w 0x129c278803f0cd2 0x19ac00286590936 0x34e06980dd0cde 0xb1a009c0050025) (w 0x162c1a383210482 0x1824069860f1066 0x1a1c33f86810cf2 0x374253855f0a62)) (q (w 0x48a06fc0050936 0x141c1c781cb039a 0xd2c1a485630ac2 0x19e430480d301c3) (w 0x37c343867f0d02 0x1433e849b01ba 0x72c0e6839881c7 0x3041a482ed0a0e))) (q (q (w 0x34c19b883301de 0x1a043048003088e 0x129c2af86870cfe 0x1424d80dd01be) (w 0x134a06fc0e306e2 0x6417f804300d2 0x3740188163000a 0x6624d835b01be)) (q (w 0x47c261847d0261 0x20f423984a5009a 0x6042c081c900e2 0x129c278846f030a) (w 0xe840e3806a8087 0x59c02186250de2 0x640e4846f00e2 0x111c069803102c6)))) (q (q (q (w 0x13c41ad80df0006 0x126c06e84a70b02 0x37a009c0df0026 0x4e29c80130176) (w 0x22fa00cc3cb0e49 0x242cd40318026 0x195a004c031000a 0x126c33f403180b2)) (q (w 0x30424b824d0087 0x10a026c0050cf2 0x13402a843f01c2 0x2ac16f82ed051e) (w 0x8ac2088679103e 0xa642a4818d0a1a 0x10e06080050aba 0x21e437c80db02a1))) (q (q (w 0x8ac4a8819f0936 0xc06080050aba 0x1360098009117e 0x4c45f819f0429) (w 0x72441c832c80ab 0x67c2088055087e 0x22fc24d887912a2 0x13400280090026)) (q (w 0xe00180090086 0xb452682430185 0x22fc002821d0006 0x2a2001c0130012) (w 0x14e400140058142 0x1102004c1a50007 0x1102009c00303c6 0x156a021c00303ca))))) (q (q (q (q (w 0x7541cf826103a2 0x31c450876d01b2 0x1ba437d85f90de2 0x129c27886530c4a) (w 0xd02026c2990a92 0x1a143dc80fd04f2 0x1a8a02ac2990a92 0x14c43b683c30ef6)) (q (w 0x16fc3074059894e 0x268c06c82f700d3 0x193c37686cf0bea 0x88c147861300b2) (w 0x129c29884f10102 0x110202cc5930ad6 0x10c0268059036e 0x10e001845b01e6))) (q (q (w 0x134c17782d70dd9 0x10407980550086 0xac20c404388b6 0x28c23383350116) (w 0xae001809103ca 0x10a02cc0691345 0xc314849b0026 0x10c01581448087)) (q (w 0x11b2015c49b0026 0x14dc1fb8323021e 0x179c17b838b0c1e 0x1a0433e84fd00aa) (w 0x157c29886850cf2 0x10e0048145094e 0x364090819111fd 0x1ccc0e089cb0c46)))) (q (q (q (w 0x129c27883650792 0x1dcc38687e70006 0x1524253855f0716 0x16406c40558532) (w 0x193c30e86cf0bea 0x13c44af82f700aa 0xc49384a70a62 0x75417980b680ab)) (q (w 0x31c06c88a105ee 0x1b5c37486fb0bf2 0x13c402a86530c4a 0xa642a484a70a62) (w 0x51422d80410086 0x227a021c003124e 0x6443a183230c02 0x15625382f70312))) (q (q (w 0x126c009802b0085 0xc5412480968057 0x1bbc1e28479076a 0x1cec03783510dda) (w 0xcc40488477025e 0xc2c9856b0532 0x1bb445187028087 0x18e43cb876080b3)) (q (w 0x15dc32886f50dee 0x26ec1cf4069894e 0x1ae14c854906a2 0x1ac038c4ed0ddd) (w 0xe0413b839e80d7 0x1ae03586fd018e 0x1aa02cc0590df5 0x10c0ad8059016a)))))) (q (w 0x1ba021c0f3130e 0xd443b9800f02d2 0x195c34386ef0312 0x2414c854905fe) (w 0x1b3c01f83f8801f 0x212c2d4864f0cfa 0x13c417b800f1146 0x7c4a70b02)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,26910933010),(1,186),(2,132503433257081),(3,135),(4,59),(5,1117024664419754118),(6,139),(7,188589798783212016187720619366005779078912300296699932),(8,147),(9,9335169525961721389171),(10,13087408262),(11,136902149939224),(12,39879375452079448622408461366052945960),(13,991265),(14,7139977699100080861787128182218784),(15,106394770402125180601819168),(16,118209782112370),(17,14430126230),(18,1035946124077359225),(19,871610737132260105716228161563),(20,282280555275775397087943393303),(21,626472622134691629812212482163),(22,1761313),(23,12618090917005437362231),(24,9298140897929308061728),(25,55497439294417823013681521491817611336),(28,136352327270433),(29,842273747042017394),(30,871547570758185230896489299986),(31,11806425149669825126432),(32,74962256307231154380816416),(33,5111781310923889784503627614085235),(34,916150893558925515597280075874),(35,103366643761299),(36,8338910223695779127410),(37,116010692010099),(38,2765619114574625652050310054219292120445173792),(39,7505118023555179703296150748282930),(40,104580717454776699510505498),(42,30242391355473553416123937513472786461),(44,623996742056120814831286444074),(46,76170813119898467512352794),(48,30226318672649668186529810),(49,1393959927061522421161691832781101256916877344),(50,36225823912722908569586194279940964370),(51,15772180667),(52,5111781310923889784488783468453994),(53,41875550224955182482187518191025258525),(54,16174629009),(56,9298194903193161564189),(57,14430027926),(58,120960977551514),(60,224852409819163),(61,120410617757850),(62,120960977617098),(63,14765744323),(64,1053962723422060682),(66,126456119214201),(67,69521278376613707965841523),(68,20771641865699893555423531057457561634),(70,7505377983404543734616880419979314),(71,118210990121095),(75,990912328102273181),(76,842273746102345842),(77,8486484175187554664563),(78,37782621504524573244366874),(79,7708211984171665776226566818062434),(82,842273196212314227),(83,1058470171877269642),(86,118209782366343),(88,120409074057355),(89,1135039063265132731),(94,873801143523885190),(95,32342455442390870424567840),(96,704545),(98,203417369485362),(99,8855491124144945102947),(102,7342856270845887814179474625159232),(103,9298239996919835787296),(104,58032239780644138707599393),(106,1010260021273968278926596374604),(107,968342645468561434),(108,11806461178467179749408),(123,163831125213227),(128,193520154026016),(148,1581239),(162,12886179873),(163,102816619585650),(165,1017931725836279922),(167,100067571810419),(171,921139219441970303187357958226),(173,9298276037809067155484),(185,136901480046743),(205,76171182126845784897822768),(209,136352327729185),(221,9297703999837923893271),(237,1747455486003486811),(238,2515266397298923014271456770277404),(244,120409073991837),(249,1441187618913452064),(250,1441187618913386528),(270,131954281152545),(279,9150638968851158327395),(290,16980582514),(303,1630361895557636173),(318,27447803922),(328,30226503189645946920697890),(332,424),(335,12470404365078758055954),(338,307039356319764441765379637276),(342,1135035763588563019),(349,1747451636638908488),(355,1837523629186318408),(358,26105626642),(359,179),(365,896338109720888330699430953002),(368,106115422724241),(370,68727060783136),(378,8486484121854327742506),(382,36271464324609369694601240),(384,100948995705521076491796507),(386,869297543829495962),(387,1558296054712238106),(398,819705163584634905),(404,13020586130),(408,3481963),(409,14631264412),(411,68727060914224),(413,896373164769245056595105497114),(414,7018421895296153251793295267594266),(427,481941791085092944),(429,15705358563),(430,15436898419),(431,171),(433,24696987749),(436,12617998490),(439,31888790347794),(441,32705024531995672066387165878907689323205965185056),(448,68724845707293),(463,58830449360938),(470,981890282352779328),(476,7158165463545855164550),(477,213858702868503),(509,1657386792527724592),(512,1747451637243011144),(517,50032745381907),(526,199027308847139),(531,8338914727844826472562),(534,6973711533054328791094),(542,1139547611030405333),(543,138551351017505),(544,9335169525961721348211),(545,13355924648408021155858),(551,1693419988130267192),(555,199018853261347),(569,432),(577,9150666030035837517881),(580,299611715456781780870829965338),(582,136902150922385),(588,69521277921717156292329494),(589,235),(593,3514655),(595,413),(596,202317723664432),(611,3186987),(615,508965588677910615),(616,1035927976699158551),(617,1753174),(618,74962256307231160689164375),(627,614087780616202638885584035872),(630,68727060299805),(636,3547457),(638,131954280898624),(641,1884262),(642,11408908327),(646,3481935),(647,3514703),(648,32342455442390869149499415),(653,3514711),(658,3514715),(661,1080944184179867760),(663,702641815480746017),(665,228706002632736),(668,241),(669,1116972981198831736),(670,108203325485551235583762519),(671,819734302857363482),(676,3481959),(677,544971293066715168),(678,7261716727097430492021553269448794),(686,126456722931745),(693,3449203),(695,231),(696,1630361895557537869),(698,16980123835),(702,68725584298016),(703,409875400350056518),(705,8634112154473641828406),(707,1666451723256750181),(709,193522435727392),(713,420),(715,428),(724,4612231017211802509372),(740,1017933926738837618),(741,117659959230487),(752,58830046847058),(756,842266599142613106),(757,623994323982949520452337795132),(769,819735405792378934),(773,864771402066083904),(775,193521630543904),(777,203417369329699),(788,12550758539),(829,1017928977057505394),(837,30790016974870),(856,2147696662),(859,12415672380),(868,13355960682153648021546),(892,517972787932479526),(895,63779392733266),(896,1139547610090455154),(902,196819561537571),(904,6174670880),(905,9298239943588489093232),(906,846779546565165170),(917,50032946708506),(920,3547423),(921,846779546498056307),(925,7505115550093174195750185911320626),(935,842273747041992818),(937,963850593868234838),(938,3514721),(941,6899902032168378056819),(953,108203325485551235583762470),(974,1711436585663037469),(975,1071985919098314891),(1002,104581381609640741120475162),(1009,1657386792527913033),(1023,1288077325875019802),(1037,869297544366366874),(1045,8458388799046729633384101302468634),(1049,1657393389933256808),(1075,1139516821147566234),(1094,119859653066785),(1104,13208413748962376736809),(1105,4612203994514123972650),(1119,1490998),(1120,986394433816969373),(1142,15772115115),(1143,1958123),(1164,138553096110173),(1171,1139531114798727325),(1184,131953609809974),(1185,12886081569),(1199,2031736),(1206,227),(1218,1245208),(1219,1917034),(1227,66526628151328),(1233,544971292731113504),(1237,106115489857681),(1239,136352395174045),(1253,35738154827808),(1264,9150404801458388541468),(1265,1135043460169924701),(1287,1966192),(1290,1135035763588415581),(1295,190222692999197),(1308,106394770402125176441339936),(1330,2031830)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576200 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x3c06387130dfd 0x244040828f0c26 0x164c2b5806b02b6 0x3e001806900b2) (w 0x3042ae853d0439 0x10c0348059001e 0xa642a480f30c52 0x2304001400f8006)) (q (w 0x1dcc28284a88087 0x1524253855f0716 0x62037c0710532 0x2284099879d05e6) (w 0x1cec389858b05ee 0x194c37486fd018e 0x129c2c0853100de 0x164c2b582990a92))) (q (q (w 0x56c05a8a390033 0x129c29889870086 0x1be24d802b001e 0x16a42f580d90cad) (w 0x1c40e0873280e3 0x1a400784a709e2 0x14f42ae400f8006 0xa642a4800f0182)) (q (w 0x1bc507895f00d2 0x5a007c49b0056 0x15d400140178172 0x228c27685f48057) (w 0x55c1dd856c80df 0x1f403b828f0d62 0xb041cf824900ea 0x1bbc3078351062a)))) (q (q (q (w 0x129c29886570c62 0x1bc03ac5930ad6 0x294025808080df 0x1772025c003037e) (w 0x195c02b85b9091a 0x17c402d803c80fb 0x17d201ec4ed0bc6 0xf43f182870702)) (q (w 0x14c403780c9078a 0x16d201ec4a70abe 0x194c02b85d7091a 0x1dc358807d007a) (w 0xd7c021802b0096 0x111c24d8987002e 0x23b4001403d801e 0x20604a800280fb))) (q (q (w 0xa045c0930005 0x78400140918122 0x2560dc80028127 0xa050c1bd0005) (w 0x6fc00140a383ca 0x2ae00480f68153 0xa05bc1470005 0x19ec00140b9836e)) (q (w 0x32621680028187 0xa069c5e90005 0x2940014047808e 0x36e4338002814b) (w 0xa06ec00906dd 0x249c00140a7814e 0x38638a800281bf 0xa071c00903b9))))) (q (q (q (q (w 0x25c00140e586d2 0x39e3a78002812f 0xa074c3330005 0xb8400140eb83d2) (w 0x3be182800281db 0xa058c0b10005 0x52c00140f18eb6 0x3de40d800281eb)) (q (w 0xa059c0b30005 0x27c00140498092 0x19e0338002813f 0xa04cc0990005) (w 0xec00140bd817a 0x2600484428007 0x183c1248315012d 0x1bc03a83c5076a))) (q (q (w 0xa6419884a70a62 0x16c13e80d48077 0xa1435882c1064e 0x17dc02580770c1e) (w 0x194437886210da6 0x1434253853105fe 0x13a037c0df0532 0x9e418a86f902d2)) (q (w 0x14c41a8839f0c1e 0x1ac42c9856b094e 0x13e281804b00ee 0x180c03982310089) (w 0x164c2b5804f0b06 0x1ac4029808b0102 0xdca027c04b00ee 0x14c426882ed05d6)))) (q (q (q (w 0xa642a4850d094e 0x1ce35885970a36 0x41c1fd89cb09f9 0x129c2af83c9020a) (w 0xdc2c1841680eb 0x37201ac05b006a 0x134c027803780ea 0xd403782ff00e6)) (q (w 0x51402580770d62 0x13e2c9856b01be 0x134c2eb808f0089 0x31c29587ff00ae) (w 0x1cc4358804f0ca6 0x1dc2c9856b08e6 0x514025808b0102 0x13b42fb404f81be))) (q (q (w 0xdc01d406f8dee 0x244027844700de 0x12c03b86b1006a 0x17e201dc5930ad6) (w 0x1b5c34086fd013a 0x1dc048803b0c4a 0xf41af804f0096 0x27a01dc49b001e)) (q (w 0x157421f809106a2 0xec10e8987028a 0x3c01e835f009e 0x129c14c85810662) (w 0xbfc273400f8936 0x14c400e403b89a6 0xd6c5078427094e 0x74122803a803b)))))) (q (q (q (q (q (w 0x172200ec00f0936 0x3c24d835b059e 0x2a406983288077 0x14fc24685ca807b) (w 0x11cc39884d3015e 0x190404e85e28097 0x1ffc300864b0cae 0xf403b80910096)) (q (w 0x2994239873109a6 0x3c1af801d0076 0x2d400d85fa801f 0x624345401d8086) (w 0x2a402f812f0072 0x740d181450122 0x3c45f80c106be 0x5c0758144803b))) (q (q (w 0x3e007801d06be 0xee200ec2cf0159 0x1c094860b0d6e 0x2a4058808b0382) (w 0xb3c007835f012a 0x8bc376400f8a72 0xee042853a8073 0xa1430780550d95)) (q (w 0x1344f08a1f06c6 0x13e40e080a303e6 0x129c2af853108e6 0x10416d85970a4a) (w 0x110414c833108b6 0xd74053801301e6 0x223201ec00f014a 0xf44c3855d0d92)))) (q (q (q (w 0x4c14c833101e6 0x3c052835d014e 0xf400880f0807b 0x1c406c8652807b) (w 0xbcc2b880888087 0x1bf42be8133089e 0x1c4c241873b018e 0x189437486c70ca6)) (q (w 0xa6419884a70aee 0x1a402185930ad6 0x1bba025c47309f2 0x9a41e282a50d92) (w 0x183c17b82f505e6 0x129c298873b018a 0x164c2b582990662 0x4bc07b404d80b2))) (q (q (w 0x2cc035815b009a 0x16400d805906ba 0x13e1ae80b3130e 0xf2432b803f01c5) (w 0x1340aa80cb078a 0x13e403580430096 0xa6419880cd08e6 0x1a417a836500b2)) (q (w 0x13c06680bb007f 0x2cc14c833101e6 0x12e007835d007a 0x7f44d5811d0335) (w 0x640ad8093135e 0x257c1ae80b30033 0xd7405989870036 0x704050404f92be))))) (q (q (q (q (w 0x257c23984f90086 0x1a414c8331019a 0x33405d835d0166 0x2cc14c8331009e) (w 0x3c01e804b06ba 0x3640648648807b 0x704051860f075a 0x129c298847309f2)) (q (w 0x9c08084888087 0x190433c86770c12 0x165c28784a70a62 0x10c072404b85ee) (w 0x13e0078a0f0056 0x15630785110d61 0x1bec32a86cb004e 0x143c02786df0c5a))) (q (q (w 0x129c2cb80410a62 0x13e03e845b001e 0x157444684cf0439 0xac02780c1130e) (w 0x1a02027c07d001e 0x10c27c865301b2 0x257c021c1c108e6 0x3c05180db028a)) (q (w 0xc2027c04f0142 0x1c05e40319282 0xf400f84d301ea 0x1f4253853106b6) (w 0x135201ec00f009e 0xf4060806985de 0x3a201ec00f00fa 0x1be01e800f01de)))) (q (q (q (w 0xc4037854b019d 0x7044af804f001e 0x257c00d803d0142 0xcec3b986c68037) (w 0x134c026805d02d2 0xc400f86b100d6 0x1dc009898700b2 0x149425385310036)) (q (w 0xa6419885490b2e 0xf603e80f3001e 0x13632786c90c91 0x265c211831508e1) (w 0x15dc1f983f5089e 0x1b1a027c3c3094e 0x13a02cc6e90d92 0x1b2a027c9a30312))) (q (q (w 0x16402786ed0d92 0x10417a82db009a 0x2e401e803f08b6 0xcc400d80f300fa) (w 0x29a01ec00f0532 0x183a026c8ef0f3e 0x4c00c86fb13c6 0xf42538531130e)) (q (w 0x3c00d835d009a 0x11c0a780948027 0xd400440198086 0x6401c86cb0d62) (w 0xcc403b845b0082 0xf42c9856b0532 0x3c00d835d009a 0x41c0fa40198026))))))) (q (q (q (q (q (q (w 0x1ac401a80dd020a 0x4c00c803f019a 0x13e4198856b009a 0xd7423982990b26) (w 0x4e00d8077001e 0xbcc1dd824d0575 0xcc40278457076a 0x37200cc2f70532)) (q (w 0x268c02d8019023e 0xbcc39580288033 0x64324805105de 0xd8c2cb85250d62) (w 0x12c17b84a70abe 0x283c22d80410086 0x195402a86ca8033 0x283c1b180190c5a))) (q (q (w 0x129c02085310abe 0x126c009802b08b6 0x4e007801b00ee 0x19436681bb0fa9) (w 0x165c292838b0e1a 0x1ac402d82990a92 0x18b403287028033 0x261c358805b0032)) (q (w 0xc400f84d300ba 0x129c2988a0f0026 0x6c03b800f0936 0x30424d80688027) (w 0xa92009c00f0026 0x11411c82c700f2 0x183c1a882c104be 0x1afc36386c30d8a)))) (q (q (q (w 0xcc425385310c2e 0x662c9856b0532 0xa14307841d0601 0x165c28784a70a62) (w 0x157c1b182990662 0x24378401b894e 0x20c00d801f818e 0xcc424d845b0032)) (q (w 0xa7c0ab40198532 0xd442b685130582 0x1b141dd80010c1e 0x192430b86c70d86) (w 0x15ac01a84a70a62 0x8e404d40018b26 0xc5c17e843d0046 0x165c2928447060e))) (q (q (w 0x1cc4057805305a6 0x157c1b1872b08e6 0x15c18e4023894e 0xa4011801e8053) (w 0x6405780350002 0x126c22d844705a6 0xa6419884730e62 0x1b0a000c5930ad6)) (q (w 0x194a00cc6c706e6 0x184c01386e9005e 0xbb41758019052e 0x42698587067a) (w 0x146c29285490ad6 0x164c39885310a1e 0x11cc25385970532 0x3c00982450936))))) (q (q (q (q (w 0x2620580088003 0x1bbc37b82ad06a2 0xcc41ae80b30d9a 0x131c05540198532) (w 0xc843f181050576 0x183c45183c5066e 0x1b1c36186c50b16 0x129c2af85310d7e)) (q (w 0xd74059801a8047 0x2cc06b8083003e 0x7e14c833106ba 0x134c14b82770605) (w 0x8c2be831b003e 0x2cc2cb85250032 0x3b4067401986ba 0x17bc3f1838f00c6))) (q (q (w 0x162c1e288330b56 0x1b1436684ed0c1e 0x14c422386170d86 0x129c2af836305a6) (w 0xab405f860e803f 0xd8c29886310dee 0x7c17284a70abe 0xa442f0401f941e)) (q (w 0x1bf437881010636 0x126400d86250dae 0x134c3ff805f05da 0x129c3988531003e) (w 0x6424d803108e6 0x6009800f0002 0x1574446860901a1 0x445f80170176)))) (q (q (q (w 0x629c8013001e 0x94056812f0119 0x1b0c2a683510716 0x15ac14c85490d96) (w 0x2e0058a0f0b26 0x93c364840b006d 0x283c14c83310252 0xa1417780328027)) (q (w 0xbdc009824f0c1e 0xd8c2cb850f0a62 0x4e253855f141e 0x4c01c824f0011) (w 0x2600582990662 0x183a005c45b0082 0x14c40058009142a 0x68a004ca0f094e))) (q (q (w 0x3044c3855d0a7a 0x15240948a0f0012 0xa542f040098532 0x9f416682c70802) (w 0x107408082f70816 0x161c2d985ab049e 0xa6419884a70a62 0x1400e85930ad6)) (q (w 0x257c0028943010a 0x4094800f0012 0xc04c40058936 0x2b4010803b017a) (w 0xd6c00280b70092 0x16000800f0936 0x1d4c0cf82f11309 0x1dc05440098772)))))) (q (q (q (w 0x2e02981730d62 0xd7c0058007010d 0x1c004400b8022 0x3c0058011001a) (w 0x15fa004c001000a 0x22341158297049e 0x2406089870aba 0x4094800f0936)) (q (w 0x246441585328013 0x38400180770382 0x30c147835f01ce 0x3c24d835b0e02) (w 0x2429c8a0f016e 0x122001c001000a 0x24001802d12da 0x62b7800f0002))) (q (q (w 0x8340004003841e 0x263068000800b 0x1c42005c6930001 0x1fc04883150a5e) (w 0x34008800700f6 0xe00180050002 0x102c0ed83bb00c1 0x1c44080801b015e)) (q (w 0x1a3c12783570182 0x165c25187550006 0x15bc34c852b050a 0x2c00480670d3a) (w 0x44003800d0002 0xc03680148007 0x3800106be 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h7 h15 h31 h39 h44 h48 h55 h59 h61 h79 h84 h86 h90 h95 h103 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u108 := (R u44 Z2223 44)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2576200 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1659,Z2901,Z3983⟩,⟨(R u15 Z630 15),(R u39 Z2014 39),(R u63 Z3269 63),Z4075⟩,⟨(R Z1072 u86 86),Z2285,Z3635,Z4166⟩,⟨Z1395,Z2636,Z3873,Z1395⟩⟩,⟨⟨Z185,(R u98 Z1740 98),(R (R Z2964 u123 123) u125 125),Z4007⟩,⟨Z707,Z2088,Z3335,Z4096⟩,⟨Z1200,(R u48 Z2341 48),Z3735,Z1200⟩,⟨Z1439,Z2681,(R Z3901 u8 8),Z1439⟩⟩,⟨⟨(R u65 Z443 65),(R u44 (R u34 Z1813 34) 44),(R Z3015 u90 90),Z4035⟩,⟨Z815,(R u44 (R u34 Z2128 34) 44),Z3496,Z4126⟩,⟨Z1259,(R Z2379 u112 112),Z3773,Z1259⟩,⟨Z1500,(R Z2752 u125 125),Z3923,Z1500⟩⟩,⟨⟨(R Z536 u3 3),(R u34 Z1911 34),(R Z3200 u61 61),Z4055⟩,⟨(R (R Z940 u3 3) u23 23),(R (R Z2217 u108 108) u123 123),Z3589,Z4150⟩,⟨Z1311,(R u34 (R u18 Z2551 18) 34),Z3829,Z1311⟩,⟨Z1529,(R Z2805 u86 86),Z3942,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u34 (R u1 Z1669 1) 34),(R Z2910 u128 128),Z3987⟩,⟨Z650,Z2053,(R u63 Z3273 63),Z4081⟩,⟨(R u18 Z1083 18),(R (R Z2302 u47 47) u61 61),Z3670,(R u18 Z1083 18)⟩,⟨Z1401,Z2647,Z3878,Z1401⟩⟩,⟨⟨(R u65 Z238 65),(R u39 Z1752 39),Z2972,Z4011⟩,⟨(R u15 Z725 15),Z2102,Z3424,Z4100⟩,⟨Z1217,(R u48 Z2345 48),Z3745,Z1217⟩,⟨Z1453,(R Z2699 u84 84),(R Z3905 u8 8),Z1453⟩⟩,⟨⟨(R u65 Z450 65),Z1852,(R u44 Z3085 44),Z4040⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2148 98),Z3521,Z4130⟩,⟨Z1277,(R u48 (R u44 Z2448 44) 48),Z3789,Z1277⟩,⟨Z1504,Z2757,Z3927,Z1504⟩⟩,⟨⟨Z547,(R u34 Z1922 34),(R (R Z3224 u125 125) u128 128),Z4060⟩,⟨(R u18 Z971 18),(R Z2222 u123 123),Z3598,Z4154⟩,⟨Z1355,(R u98 (R u82 Z2577 82) 98),Z3835,Z1355⟩,⟨(R (R Z1547 u86 86) u90 90),(R u127 Z2843 127),Z3947,(R (R Z1547 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 (R u65 Z1695 65) 98),(R (R Z2933 u59 59) u61 61),Z3992⟩,⟨Z654,Z2065,Z3319,Z4088⟩,⟨(R u18 Z1094 18),(R Z2326 u125 125),Z3697,(R u18 Z1094 18)⟩,⟨Z1407,Z2655,Z3882,Z1407⟩⟩,⟨⟨Z405,Z1781,Z2989,Z4015⟩,⟨Z777,Z2111,Z3462,Z4116⟩,⟨Z1236,Z2363,Z3758,Z1236⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z2721 u55 55) u61 61),(R Z3912 u8 8),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z498,(R Z1877 u5 5),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4045⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2166 u108 108),Z3553,Z4142⟩,⟨(R Z1286 u90 90),Z2499,Z3806,(R Z1286 u90 90)⟩,⟨Z1512,Z2776,Z3933,Z1512⟩⟩,⟨⟨Z565,(R u98 Z1943 98),(R Z3228 u125 125),Z4065⟩,⟨(R u18 Z985 18),(R u48 (R u44 Z2230 44) 48),Z3614,Z4158⟩,⟨(R (R Z1367 u31 31) u59 59),Z2594,Z3848,(R (R Z1367 u31 31) u59 59)⟩,⟨(R Z1628 u31 31),Z2859,Z3953,(R Z1628 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1735 98),Z2948,Z3998⟩,⟨(R Z666 u79 79),Z2077,Z3325,Z4092⟩,⟨(R (R Z1180 u71 71) u95 95),(R u48 Z2331 48),Z3721,(R (R Z1180 u71 71) u95 95)⟩,⟨Z1418,Z2671,Z3886,Z1418⟩⟩,⟨⟨(R u1 Z423 1),Z1799,Z2994,(R Z4024 u23 23)⟩,⟨(R u48 (R u15 Z784 15) 48),Z2117,Z3489,Z4120⟩,⟨Z1247,Z2375,Z3762,Z1247⟩,⟨(R (R Z1495 u95 95) u125 125),Z2736,(R Z3917 u8 8),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u15 Z519 15),(R Z1901 u103 103),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4050⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90),Z2185,Z3564,Z4146⟩,⟨(R u18 Z1299 18),Z2525,Z3816,(R u18 Z1299 18)⟩,⟨Z1516,Z2782,Z3937,Z1516⟩⟩,⟨⟨(R u15 Z619 15),(R u39 (R u7 Z1971 7) 39),(R u63 Z3265 63),Z4071⟩,⟨(R (R Z1046 u5 5) u23 23),(R u48 (R u44 Z2241 44) 48),Z3619,Z4162⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z3860,(R (R Z1390 u95 95) u123 123)⟩,⟨Z1643,(R Z2881 u55 55),Z3957,Z1643⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 (R u1 Z1663 1) 34),(R Z2906 u128 128),Z3984⟩,⟨(R u15 Z631 15),(R u48 (R u39 Z2016 39) 48),(R u63 (R u48 Z3270 48) 63),Z4076⟩,⟨(R Z1074 u86 86),(R (R Z2297 u47 47) u61 61),Z3639,Z4167⟩,⟨Z1398,(R Z2641 u123 123),Z3874,Z1398⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u98 Z1742 98),Z2965,Z4008⟩,⟨Z718,Z2089,Z3337,Z4097⟩,⟨(R (R Z1203 u8 8) u23 23),(R u48 Z2342 48),Z3738,(R (R Z1203 u8 8) u23 23)⟩,⟨(R (R Z1446 u84 84) u90 90),Z2690,(R Z3902 u8 8),(R (R Z1446 u84 84) u90 90)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1828 98),(R Z3016 u90 90),Z4036⟩,⟨Z817,(R u44 (R u34 Z2131 34) 44),Z3500,Z4127⟩,⟨Z1260,(R Z2381 u112 112),Z3774,Z1260⟩,⟨Z1501,Z2753,Z3924,Z1501⟩⟩,⟨⟨Z541,(R u34 Z1916 34),(R Z3201 u61 61),Z4057⟩,⟨Z960,(R (R Z2219 u108 108) u123 123),Z3591,Z4151⟩,⟨Z1341,(R u34 (R u18 Z2557 18) 34),Z3830,Z1341⟩,⟨Z1530,(R u127 Z2834 127),Z3944,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 (R u65 Z1689 65) 98),Z2912,Z3988⟩,⟨Z651,Z2056,(R u63 (R u48 Z3274 48) 63),Z4082⟩,⟨(R u18 Z1087 18),(R Z2323 u125 125),Z3680,(R u18 Z1087 18)⟩,⟨Z1403,Z2652,Z3879,Z1403⟩⟩,⟨⟨(R u65 Z239 65),(R u39 Z1763 39),Z2977,Z4012⟩,⟨(R u15 (R u7 Z729 7) 15),Z2103,Z3445,Z4101⟩,⟨Z1218,Z2354,Z3747,Z1218⟩,⟨Z1455,Z2700,(R Z3908 u8 8),Z1455⟩⟩,⟨⟨(R u65 Z452 65),(R u39 Z1854 39),(R u44 Z3087 44),Z4042⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2151 98),Z3524,Z4131⟩,⟨Z1280,(R u48 (R u44 Z2453 44) 48),Z3800,Z1280⟩,⟨Z1507,Z2762,Z3929,Z1507⟩⟩,⟨⟨Z548,(R u98 Z1936 98),(R (R Z3225 u125 125) u128 128),Z4061⟩,⟨(R u18 Z972 18),(R u48 (R u44 Z2224 44) 48),Z3602,Z4155⟩,⟨(R (R Z1363 u31 31) u59 59),(R u98 (R u82 Z2583 82) 98),Z3837,(R (R Z1363 u31 31) u59 59)⟩,⟨Z1606,(R u127 Z2847 127),Z3948,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u34 (R Z1729 u2 2) 34),(R (R Z2934 u59 59) u61 61),Z3995⟩,⟨Z663,Z2067,Z3321,Z4089⟩,⟨(R (R Z1176 u71 71) u95 95),(R Z2328 u125 125),Z3703,(R (R Z1176 u71 71) u95 95)⟩,⟨Z1412,Z2656,Z3883,Z1412⟩⟩,⟨⟨Z406,Z1792,Z2990,Z4016⟩,⟨(R u15 Z780 15),Z2112,Z3465,Z4117⟩,⟨Z1239,Z2364,Z3759,Z1239⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z2722 u55 55) u61 61),(R Z3913 u8 8),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨Z512,Z1887,(R (R Z3119 u123 123) u128 128),Z4046⟩,⟨(R u82 (R u65 Z864 65) 82),Z2170,Z3559,Z4143⟩,⟨(R u18 Z1290 18),Z2511,Z3808,(R u18 Z1290 18)⟩,⟨Z1513,Z2778,Z3934,Z1513⟩⟩,⟨⟨(R Z613 u108 108),(R u98 Z1948 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4066⟩,⟨Z1023,(R u48 (R u44 Z2235 44) 48),Z3615,Z4159⟩,⟨Z1370,(R (R Z2615 u55 55) u59 59),Z3849,Z1370⟩,⟨(R Z1629 u31 31),Z2872,Z3954,(R Z1629 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1736 98),(R (R Z2959 u123 123) u125 125),Z4002⟩,⟨Z671,Z2080,Z3327,Z4093⟩,⟨(R (R Z1181 u71 71) u95 95),(R u48 Z2332 48),Z3722,(R (R Z1181 u71 71) u95 95)⟩,⟨Z1426,Z2673,(R Z3895 u8 8),Z1426⟩⟩,⟨⟨(R u1 Z424 1),(R u44 (R u34 Z1801 34) 44),Z2997,(R Z4027 u23 23)⟩,⟨(R u48 (R u15 Z787 15) 48),(R u44 (R u34 Z2119 34) 44),Z3491,Z4122⟩,⟨Z1248,(R Z2376 u112 112),Z3763,Z1248⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z2747 u125 125),Z3918,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u15 Z524 15),Z1905,Z3177,Z4051⟩,⟨Z917,(R (R Z2196 u47 47) u59 59),Z3575,Z4147⟩,⟨(R u18 Z1302 18),Z2537,Z3817,(R u18 Z1302 18)⟩,⟨Z1521,Z2793,Z3938,Z1521⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u63 Z3266 63),Z4072⟩,⟨Z1063,(R u48 (R u44 Z2242 44) 48),Z3620,Z4163⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z3861,(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R Z1655 u95 95) u128 128),(R Z2883 u55 55),Z3959,(R (R Z1655 u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u34 (R u1 Z1666 1) 34),(R Z2907 u128 128),Z3985⟩,⟨(R u15 Z634 15),(R u48 (R u39 Z2019 39) 48),(R u63 Z3271 63),Z4077⟩,⟨(R u18 Z1077 18),(R (R Z2299 u47 47) u61 61),Z3641,(R u18 Z1077 18)⟩,⟨Z1399,(R Z2642 u123 123),Z3875,Z1399⟩⟩,⟨⟨(R u65 Z227 65),(R u98 (R Z1745 u66 66) 98),Z2966,Z4009⟩,⟨Z720,Z2091,Z3339,Z4098⟩,⟨(R (R Z1205 u8 8) u23 23),(R u48 Z2343 48),Z3739,(R (R Z1205 u8 8) u23 23)⟩,⟨Z1447,(R Z2696 u84 84),(R Z3903 u8 8),Z1447⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1837 98),(R Z3017 u90 90),Z4037⟩,⟨Z820,(R u44 (R u34 Z2132 34) 44),Z3505,Z4128⟩,⟨Z1273,(R u127 Z2420 127),Z3784,Z1273⟩,⟨Z1502,Z2755,Z3925,Z1502⟩⟩,⟨⟨Z542,(R u34 Z1917 34),Z3220,Z4058⟩,⟨Z961,(R (R Z2220 u108 108) u123 123),Z3595,Z4152⟩,⟨Z1343,(R u34 (R u18 Z2560 18) 34),Z3831,Z1343⟩,⟨Z1536,(R u127 Z2837 127),Z3945,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 (R u65 Z1692 65) 98),Z2922,Z3990⟩,⟨Z652,(R (R Z2059 u103 103) u112 112),Z3317,Z4083⟩,⟨(R u18 Z1088 18),Z2324,Z3684,(R u18 Z1088 18)⟩,⟨Z1404,Z2653,Z3880,Z1404⟩⟩,⟨⟨Z275,(R Z1770 u3 3),Z2978,Z4013⟩,⟨(R u15 (R u7 Z735 7) 15),Z2106,Z3456,Z4102⟩,⟨Z1228,Z2361,Z3749,Z1228⟩,⟨Z1464,Z2706,(R Z3910 u8 8),Z1464⟩⟩,⟨⟨Z469,(R u39 Z1855 39),(R u44 Z3091 44),Z4043⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2160 98),Z3525,Z4132⟩,⟨(R Z1282 u90 90),(R u48 (R Z2459 u47 47) 48),Z3801,(R Z1282 u90 90)⟩,⟨Z1509,Z2767,Z3930,Z1509⟩⟩,⟨⟨Z554,(R u98 Z1937 98),(R (R Z3226 u125 125) u128 128),Z4063⟩,⟨(R u18 Z981 18),(R u48 (R u44 Z2228 44) 48),Z3604,Z4156⟩,⟨(R (R Z1364 u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),Z3842,(R (R Z1364 u31 31) u59 59)⟩,⟨Z1617,(R u127 Z2850 127),Z3950,Z1617⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 Z1731 98),(R (R Z2935 u59 59) u61 61),Z3996⟩,⟨Z664,Z2070,Z3323,Z4090⟩,⟨(R Z1177 u95 95),Z2329,Z3706,(R Z1177 u95 95)⟩,⟨Z1413,Z2664,Z3884,Z1413⟩⟩,⟨⟨(R u1 Z420 1),(R Z1794 u103 103),Z2991,(R Z4017 u23 23)⟩,⟨(R u48 (R u15 Z781 15) 48),Z2114,Z3467,Z4118⟩,⟨Z1241,Z2365,Z3760,Z1241⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z2724 u55 55) u61 61),(R Z3914 u8 8),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R u15 Z513 15),Z1898,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4048⟩,⟨(R u82 (R u65 Z866 65) 82),(R u44 Z2174 44),Z3560,Z4144⟩,⟨(R u18 Z1293 18),Z2512,Z3810,(R u18 Z1293 18)⟩,⟨Z1514,Z2779,Z3935,Z1514⟩⟩,⟨⟨(R Z616 u108 108),(R u98 Z1949 98),(R u127 Z3260 127),Z4068⟩,⟨Z1032,(R u48 (R u44 Z2236 44) 48),Z3617,Z4160⟩,⟨Z1381,(R (R Z2616 u55 55) u59 59),Z3854,Z1381⟩,⟨(R Z1630 u31 31),Z2875,Z3955,(R Z1630 u31 31)⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),(R u98 Z1737 98),(R (R Z2960 u123 123) u125 125),Z4005⟩,⟨Z694,Z2083,Z3328,Z4094⟩,⟨Z1182,(R u48 Z2333 48),Z3726,Z1182⟩,⟨Z1427,Z2678,(R Z3896 u8 8),Z1427⟩⟩,⟨⟨(R u1 Z426 1),(R u34 Z1802 34),Z3003,(R Z4032 u23 23)⟩,⟨(R u48 Z793 48),(R u34 Z2122 34),Z3493,Z4123⟩,⟨Z1254,(R Z2377 u112 112),Z3764,Z1254⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z2748 u125 125),Z3920,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u15 Z525 15),(R u34 Z1906 34),(R Z3198 u61 61),Z4052⟩,⟨Z926,Z2207,Z3579,Z4148⟩,⟨(R u18 Z1303 18),Z2538,Z3823,(R u18 Z1303 18)⟩,⟨Z1525,(R Z2802 u86 86),Z3939,Z1525⟩⟩,⟨⟨(R u15 Z622 15),Z2011,(R u63 (R u48 Z3267 48) 63),Z4073⟩,⟨Z1064,(R u44 Z2247 44),Z3632,Z4164⟩,⟨(R (R Z1393 u95 95) u123 123),Z2623,Z3866,(R (R Z1393 u95 95) u123 123)⟩,⟨(R (R Z1656 u95 95) u128 128),(R Z2884 u55 55),Z3960,(R (R Z1656 u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u34 (R u1 Z1668 1) 34),(R Z2909 u128 128),Z3986⟩,⟨(R Z643 u5 5),(R u48 Z2028 48),(R u63 (R u48 Z3272 48) 63),Z4078⟩,⟨(R u18 Z1081 18),(R (R Z2300 u47 47) u61 61),Z3642,(R u18 Z1081 18)⟩,⟨Z1400,(R Z2646 u123 123),Z3877,Z1400⟩⟩,⟨⟨(R u65 Z237 65),Z1746,Z2969,Z4010⟩,⟨Z721,Z2093,Z3341,Z4099⟩,⟨Z1216,(R u48 Z2344 48),Z3741,Z1216⟩,⟨Z1452,(R Z2697 u84 84),(R Z3904 u8 8),Z1452⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1841 98),Z3071,Z4039⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2134 34),Z3517,Z4129⟩,⟨Z1274,(R u48 (R u44 Z2446 44) 48),Z3787,Z1274⟩,⟨Z1503,Z2756,Z3926,Z1503⟩⟩,⟨⟨Z546,(R u34 Z1918 34),Z3222,Z4059⟩,⟨Z962,(R (R Z2221 u108 108) u123 123),Z3596,Z4153⟩,⟨Z1344,(R u34 (R u18 Z2561 18) 34),Z3832,Z1344⟩,⟨Z1542,(R u127 Z2841 127),Z3946,Z1542⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 (R u65 Z1694 65) 98),Z2932,Z3991⟩,⟨Z653,Z2064,Z3318,Z4084⟩,⟨(R u18 Z1089 18),(R Z2325 u125 125),Z3686,(R u18 Z1089 18)⟩,⟨Z1406,Z2654,Z3881,Z1406⟩⟩,⟨⟨(R Z401 u71 71),Z1780,Z2981,Z4014⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z2109,Z3460,Z4114⟩,⟨Z1235,Z2362,Z3756,Z1235⟩,⟨(R (R Z1469 u31 31) u61 61),Z2719,(R Z3911 u8 8),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨Z486,(R u39 Z1866 39),(R Z3093 u59 59),Z4044⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2161 98),Z3546,Z4141⟩,⟨(R Z1285 u90 90),Z2488,Z3803,(R Z1285 u90 90)⟩,⟨Z1510,Z2768,Z3932,Z1510⟩⟩,⟨⟨Z558,(R u98 Z1942 98),(R (R Z3227 u125 125) u128 128),Z4064⟩,⟨(R u18 Z983 18),(R u48 (R u44 Z2229 44) 48),Z3613,Z4157⟩,⟨(R (R Z1366 u31 31) u59 59),(R u98 (R u82 Z2587 82) 98),Z3847,(R (R Z1366 u31 31) u59 59)⟩,⟨Z1620,(R Z2855 u103 103),Z3951,Z1620⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 Z1732 98),(R (R Z2938 u59 59) u61 61),Z3997⟩,⟨(R Z665 u79 79),Z2076,Z3324,Z4091⟩,⟨(R (R Z1179 u71 71) u95 95),(R u48 Z2330 48),Z3719,(R (R Z1179 u71 71) u95 95)⟩,⟨Z1415,Z2665,Z3885,Z1415⟩⟩,⟨⟨(R u1 Z421 1),(R Z1795 u103 103),Z2992,(R Z4020 u23 23)⟩,⟨(R u15 Z783 15),Z2115,Z3488,Z4119⟩,⟨Z1242,Z2374,Z3761,Z1242⟩,⟨Z1481,(R (R Z2726 u55 55) u61 61),(R Z3916 u8 8),Z1481⟩⟩,⟨⟨(R u15 Z518 15),(R Z1900 u103 103),(R (R Z3121 u108 108) u123 123),Z4049⟩,⟨(R u18 (R Z900 u2 2) 18),(R u44 Z2179 44),Z3561,Z4145⟩,⟨(R u18 Z1297 18),Z2513,Z3813,(R u18 Z1297 18)⟩,⟨Z1515,Z2781,Z3936,Z1515⟩⟩,⟨⟨Z618,(R u39 (R u7 Z1962 7) 39),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4069⟩,⟨(R (R Z1044 u5 5) u23 23),(R u48 (R u44 Z2240 44) 48),Z3618,Z4161⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2617 u55 55),Z3858,(R (R Z1389 u95 95) u123 123)⟩,⟨(R Z1631 u31 31),(R Z2880 u55 55),Z3956,(R Z1631 u31 31)⟩⟩⟩,⟨⟨⟨Z172,(R u98 Z1739 98),(R (R Z2961 u123 123) u125 125),Z4006⟩,⟨Z695,Z2086,Z3333,Z4095⟩,⟨Z1197,Z2335,Z3733,Z1197⟩,⟨Z1430,Z2679,(R Z3899 u8 8),Z1430⟩⟩,⟨⟨(R u65 Z440 65),(R u44 (R u34 Z1810 34) 44),(R Z3013 u90 90),Z4034⟩,⟨Z814,(R u34 Z2125 34),Z3495,Z4125⟩,⟨Z1256,(R Z2378 u112 112),Z3765,Z1256⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z2750 u125 125),Z3921,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u15 Z531 15),(R u34 Z1910 34),(R Z3199 u61 61),Z4054⟩,⟨(R (R Z938 u3 3) u23 23),Z2209,Z3582,Z4149⟩,⟨(R u18 Z1306 18),Z2541,Z3826,(R u18 Z1306 18)⟩,⟨Z1526,(R Z2804 u86 86),Z3941,Z1526⟩⟩,⟨⟨Z628,(R u48 (R u39 Z2013 39) 48),(R u63 Z3268 63),Z4074⟩,⟨Z1065,Z2276,Z3633,Z4165⟩,⟨Z1394,Z2630,Z3868,Z1394⟩,⟨(R (R Z1657 u95 95) u128 128),Z2898,(R Z3982 u23 23),(R (R Z1657 u95 95) u128 128)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
