import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2573735 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 4094074901) (lf 136905372803273) (lf 3539327)) (node (lf 10403111059) (lf 16980091067) (lf 1666395641519816786) (lf 2064508)) (node (lf 8117414155484147122316) (lf 14832771277) (lf 8658034753) (lf 8117414155484147122316)) (node (lf 1400973) (lf 5570650139) (lf 3293509) (lf 1400973))) (node (node (lf 84122371432583) (lf 35737953558581) (lf 131407411962027) (lf 102264782405656)) (node (lf 204823) (lf 106115490054320) (lf 68727597867061) (lf 204823)) (node (lf 88521223381137) (lf 1080978823225868432) (lf 3162383) (lf 88521223381137)) (node (lf 1071953480082866342) (lf 139103053652125) (lf 3440987) (lf 1071953480082866342))) (node (node (lf 1207006482650996746) (lf 136902151184537) (lf 16175177963) (lf 133051376877596)) (node (lf 6789122479188201341064) (lf 1646665) (lf 13872528070710125199448) (lf 6789122479188201341064)) (node (lf 56628540203047) (lf 14564368595) (lf 3326245) (lf 56628540203047)) (node (lf 16174686383) (lf 63229100089443) (lf 3178861) (lf 16174686383))) (node (node (lf 114908697043081) (lf 103366643761306) (lf 62129722695729) (lf 128655343566906)) (node (lf 102265051635858) (lf 7181279307) (lf 14020102025498824769596) (lf 102265051635858)) (node (lf 1400875) (lf 188021991850006) (lf 3506487) (lf 1400875)) (node (lf 63225878437907) (lf 1071984270166999238) (lf 3375481) (lf 63225878437907)))) (node (node (node (lf 9799024774) (lf 1396146674501828646) (lf 136355080093896) (lf 100065222246416)) (node (lf 14161240211) (lf 139101174472861) (lf 134706483716275) (lf 136354877866086)) (node (lf 270359) (lf 15906480269) (lf 3195139) (lf 270359)) (node (lf 1941681) (lf 190221015138330) (lf 3342663) (lf 1941681))) (node (node (lf 106507) (lf 66524279136281) (lf 1062978719843958954) (lf 128653061865496)) (node (lf 3691175955) (lf 869298094524989600) (lf 139104933028083) (lf 3691175955)) (node (lf 10805813393) (lf 942163) (lf 3375389) (lf 10805813393)) (node (lf 1450033) (lf 14967087265) (lf 3514795) (lf 1450033))) (node (node (lf 10537279629) (lf 1531963) (lf 16980517101) (lf 1425454)) (node (lf 1269787) (lf 5973352521) (lf 136905641238745) (lf 1269787)) (node (lf 10847144912192706764806) (lf 14832836821) (lf 3244331) (lf 10847144912192706764806)) (node (lf 16174817457) (lf 133606435250403) (lf 3375473) (lf 16174817457))) (node (node (lf 936845490254913676) (lf 35738222026805) (lf 13577380161132188794928) (lf 138550948364346)) (node (lf 85837127537679366701088780) (lf 1679437) (lf 139104597410012) (lf 85837127537679366701088780)) (node (lf 1342130966965346314) (lf 8120901657) (lf 3359035) (lf 1342130966965346314)) (node (lf 102816619585683) (lf 1071983720075411622) (lf 3187075) (lf 102816619585683)))) (node (node (node (lf 581639) (lf 101717107957927) (lf 59930564976683) (lf 126453501706256)) (node (lf 117108525670547) (lf 35738221944865) (lf 134156727894194) (lf 136355146301546)) (node (lf 2214830105) (lf 1513254010118275088) (lf 3326211) (lf 2214830105)) (node (lf 1062952877965000844) (lf 8389369885) (lf 3244369) (lf 1062952877965000844))) (node (node (lf 5033517067) (lf 66524816023593) (lf 62129722712141) (lf 138548666662936)) (node (lf 100615582834835) (lf 1745101) (lf 138555110105330) (lf 100615582834835)) (node (lf 12953329817) (lf 16242073746) (lf 3440927) (lf 12953329817)) (node (lf 62126769446959) (lf 14832836769) (lf 3359079) (lf 62126769446959))) (node (node (lf 139271) (lf 1414163272303001626) (lf 16175194347) (lf 105565330604086)) (node (lf 3959644179) (lf 15638012103) (lf 136905574121656) (lf 3959644179)) (node (lf 127005875298439) (lf 14832803989) (lf 3522863) (lf 127005875298439)) (node (lf 1466419) (lf 1892455) (lf 3391859) (lf 1466419))) (node (node (lf 5570224147) (lf 68723570860085) (lf 132507057856721) (lf 131954281152576)) (node (lf 121506572230805) (lf 5167996941) (lf 1139544861982818492) (lf 121506572230805)) (node (lf 12550758539) (lf 16711885001) (lf 3522875) (lf 12550758539)) (node (lf 102266796662930) (lf 66527500754985) (lf 3416479) (lf 102266796662930)))) (node (node (node (lf 11208302727) (lf 101167352135830) (lf 1630362445917274154) (lf 136349106503696)) (node (lf 1237015) (lf 11806492703664302850080) (lf 68727597867123) (lf 138554572243056)) (node (lf 4362346521) (lf 16174948553) (lf 3514795) (lf 4362346521)) (node (lf 3154468903) (lf 16980353229) (lf 3424599) (lf 3154468903))) (node (node (lf 11476885643) (lf 94300641436780481642561560) (lf 1639378441399517260) (lf 1277980)) (node (lf 1253401) (lf 6912794631) (lf 2039929) (lf 1253401)) (node (lf 1368103) (lf 7852433491) (lf 3195173) (lf 1368103)) (node (lf 62126769446929) (lf 122060556337312) (lf 3342697) (lf 62126769446929))) (node (node (lf 1215997189231296518) (lf 103916399648923) (lf 16040943791) (lf 138550679928886)) (node (lf 483355) (lf 15638143177) (lf 68727329366077) (lf 483355)) (node (lf 3825541159) (lf 5570617367) (lf 3309875) (lf 3825541159)) (node (lf 63225475784723) (lf 1612345848116068390) (lf 3539315) (lf 63225475784723))) (node (node (lf 10134659219) (lf 12953559227) (lf 1085498367919390896) (lf 1917034)) (node (lf 121508719730837) (lf 14027432139) (lf 8658067577) (lf 121508719730837)) (node (lf 129204361715851) (lf 1117012018828214424) (lf 3522881) (lf 129204361715851)) (node (lf 3825639475) (lf 13282196226605859799080) (lf 3408255) (lf 3825639475))))) (node (node (node (node (lf 1138823) (lf 1499191) (lf 1117024664621465800) (lf 83572547584016)) (node (lf 12013723795) (lf 139100906021021) (lf 1666395641519816754) (lf 128658296356966)) (node (lf 8117414157133615890572) (lf 15906513101) (lf 8657969217) (lf 8117414157133615890572)) (node (lf 1941675) (lf 190221686292554) (lf 3342661) (lf 1941675))) (node (node (lf 110511187435657) (lf 35737953558569) (lf 1071986469458690250) (lf 105563317338136)) (node (lf 3691192343) (lf 106115490054304) (lf 13724918087124272185396) (lf 3691192343)) (node (lf 106113677893785) (lf 1728595) (lf 3244303) (lf 106113677893785)) (node (lf 130853696299178) (lf 1135028616360984732) (lf 3490139) (lf 130853696299178))) (node (node (lf 86321394720907) (lf 105565532897432) (lf 139104127639757) (lf 136349911810076)) (node (lf 7969714099905612644488) (lf 5436416071) (lf 13872528070710125199416) (lf 7969714099905612644488)) (node (lf 56628003266567) (lf 14832804051) (lf 3162407) (lf 56628003266567)) (node (lf 106114751783057) (lf 194620672491619) (lf 3244397) (lf 106114751783057))) (node (node (lf 114910844559497) (lf 846779546229620890) (lf 62129722499121) (lf 131953878499386)) (node (lf 102265051635850) (lf 7181262859) (lf 14020102025498287898684) (lf 102265051635850)) (node (lf 58827831894059) (lf 1777753) (lf 3522871) (lf 58827831894059)) (node (lf 11289668611578937106450) (lf 1071984270166999206) (lf 3424633) (lf 11289668611578937106450)))) (node (node (node (lf 1105927) (lf 1396146674501828630) (lf 136355549880520) (lf 102264245534736)) (node (lf 14161436819) (lf 16980091037) (lf 134706483585203) (lf 138553901154406)) (node (lf 221207) (lf 1712209) (lf 3227907) (lf 221207)) (node (lf 1548429) (lf 1810525) (lf 3162443) (lf 1548429))) (node (node (lf 221195) (lf 35737953542169) (lf 1071985919098699946) (lf 131951596797976)) (node (lf 3691175943) (lf 178126521466952) (lf 136905641320661) (lf 3691175943)) (node (lf 12953329821) (lf 679955) (lf 3490077) (lf 12953329821)) (node (lf 35737416622121) (lf 14967054545) (lf 3162467) (lf 35737416622121))) (node (node (lf 112710479126669) (lf 33539064487979) (lf 16175177933) (lf 131953073193006)) (node (lf 3959660571) (lf 7047094345) (lf 136905641238713) (lf 3959660571)) (node (lf 100617059360903) (lf 16443449557) (lf 3309867) (lf 100617059360903)) (node (lf 16174686353) (lf 15705358563) (lf 3441009) (lf 16174686353))) (node (node (lf 936845490254913672) (lf 35738222026781) (lf 13577380161131920359472) (lf 1572928)) (node (lf 85837127663781805736280084) (lf 5436448843) (lf 139104597409980) (lf 85837127663781805736280084)) (node (lf 12550791339) (lf 16711885013) (lf 3391803) (lf 12550791339)) (node (lf 133603213631667) (lf 1908841) (lf 3219847) (lf 133603213631667)))) (node (node (node (lf 4764917767) (lf 101717107957911) (lf 58830516477995) (lf 128652524994576)) (node (lf 117108525703317) (lf 11806492703664571351088) (lf 134156727763122) (lf 138554169589866)) (node (lf 2214830097) (lf 16174948557) (lf 3350935) (lf 2214830097)) (node (lf 1433647) (lf 68725718491165) (lf 3342673) (lf 1433647))) (node (node (lf 10403029131) (lf 66524816023577) (lf 68726792478797) (lf 100066027552796)) (node (lf 100615582834823) (lf 14228750536) (lf 136355885498580) (lf 100615582834823)) (node (lf 12953329809) (lf 1744981) (lf 3490079) (lf 12953329809)) (node (lf 62125695688721) (lf 14832771233) (lf 3424615) (lf 62125695688721))) (node (node (lf 385041) (lf 1414163272302936090) (lf 16175194343) (lf 1490998)) (node (lf 221203) (lf 14564335817) (lf 136905573990584) (lf 221203)) (node (lf 100067236438150) (lf 16443416725) (lf 3211569) (lf 100067236438150)) (node (lf 32439284441139) (lf 57731273482279) (lf 3424627) (lf 32439284441139))) (node (node (lf 3422773267) (lf 68723570860061) (lf 132506789224625) (lf 136352327729216)) (node (lf 121506572230797) (lf 6241787981) (lf 3129472) (lf 121506572230797)) (node (lf 15772115115) (lf 14564270233) (lf 3350935) (lf 15772115115)) (node (lf 133053390700723) (lf 66528037642313) (lf 3539325) (lf 133053390700723)))) (node (node (node (lf 11208417415) (lf 101167352037526) (lf 1630361895557480490) (lf 138548129792016)) (node (lf 1677910035) (lf 106115557171377) (lf 66528306159701) (lf 136355683172466)) (node (lf 4362346513) (lf 14027399313) (lf 3547567) (lf 4362346513)) (node (lf 1360113478899417126) (lf 14832738461) (lf 3490135) (lf 1360113478899417126))) (node (node (lf 13624369291) (lf 106115288719513) (lf 1639378441600868428) (lf 126454307012636)) (node (lf 119309428007063) (lf 1468229558448218118) (lf 66528306077785) (lf 119309428007063)) (node (lf 30239724216359) (lf 6241853525) (lf 3227941) (lf 30239724216359)) (node (lf 11216124826914795094032) (lf 122060287901856) (lf 3391851) (lf 11216124826914795094032))) (node (node (lf 1187857) (lf 103916399583387) (lf 16040911023) (lf 105565599039546)) (node (lf 102814874558611) (lf 15638012041) (lf 68727329235005) (lf 102814874558611)) (node (lf 3825606697) (lf 188022394601542) (lf 3408183) (lf 3825606697)) (node (lf 32439284424723) (lf 1612345298024710182) (lf 3277173) (lf 32439284424723))) (node (node (lf 10403094675) (lf 106115557187741) (lf 1085498367650955440) (lf 1966192)) (node (lf 8117288054694580748428) (lf 14832738507) (lf 8658067569) (lf 8117288054694580748428)) (node (lf 129205167022219) (lf 6241804363) (lf 3547567) (lf 129205167022219)) (node (lf 7852171315) (lf 136905372803303) (lf 3441023) (lf 7852171315))))) (node (node (node (node (lf 1204359) (lf 31339772796967) (lf 136355549880550) (lf 85771570872336)) (node (lf 14161207443) (lf 12953559197) (lf 1666395641519685682) (lf 131956831289446)) (node (lf 2214813719) (lf 14027432077) (lf 3162371) (lf 2214813719)) (node (lf 1548465) (lf 190221686292506) (lf 3162439) (lf 1548465))) (node (node (lf 83572548509830) (lf 35737953558553) (lf 1071986469458690218) (lf 1245208)) (node (lf 3691175955) (lf 106115489988768) (lf 13724936101522781667380) (lf 3691175955)) (node (lf 10805813401) (lf 696403) (lf 3178773) (lf 10805813401)) (node (lf 130853696299174) (lf 14967087321) (lf 3539291) (lf 130853696299174))) (node (node (lf 10537246859) (lf 136351858475160) (lf 16980484331) (lf 138548935098396)) (node (lf 7969822190145161576584) (lf 5973286983) (lf 13872528070710125068344) (lf 7969822190145161576584)) (node (lf 56628540137479) (lf 16443416787) (lf 3211559) (lf 56628540137479)) (node (lf 132504104607919) (lf 194621209362531) (lf 3342701) (lf 132504104607919))) (node (node (lf 936836693155217544) (lf 102816283967642) (lf 13577380161132188991568) (lf 133053390143546)) (node (lf 102264984453258) (lf 1486246156249423882) (lf 139104664527069) (lf 102264984453258)) (node (lf 58827026554891) (lf 8120901717) (lf 3211577) (lf 58827026554891)) (node (lf 11289920813158069854226) (lf 1044962122311188646) (lf 3449251) (lf 11289920813158069854226)))) (node (node (node (lf 188423) (lf 1396146674501730326) (lf 1925227) (lf 105562780467216)) (node (lf 10182981059645284720658) (lf 1581121) (lf 133605898215603) (lf 131957099724906)) (node (lf 157232310468630) (lf 62127843418129) (lf 3260675) (lf 157232310468630)) (node (lf 1941693) (lf 8389369941) (lf 3342667) (lf 1941693))) (node (node (lf 352267) (lf 66524816023605) (lf 1941613) (lf 133051108442136)) (node (lf 188423) (lf 1679561) (lf 139104664576213) (lf 188423)) (node (lf 106113677861009) (lf 7718199315) (lf 3359007) (lf 106113677861009)) (node (lf 62125695688745) (lf 14967054497) (lf 3309923) (lf 62125695688745))) (node (node (lf 13758603405) (lf 33539064487963) (lf 16980484301) (lf 136351119769646)) (node (lf 237595) (lf 14027399367) (lf 136905641107641) (lf 237595)) (node (lf 127005875364007) (lf 14564368533) (lf 3359023) (lf 127005875364007)) (node (lf 132504104607889) (lf 16242229475) (lf 3457393) (lf 132504104607889))) (node (node (lf 7674638256168252833928) (lf 68723839311931) (lf 132507192074449) (lf 126456722931776)) (node (lf 85837127663781805736280076) (lf 6241755211) (lf 139104597278908) (lf 85837127663781805736280076)) (node (lf 11745452171) (lf 14564368537) (lf 3440955) (lf 11745452171)) (node (lf 133602945163411) (lf 66528037642343) (lf 3375485) (lf 133602945163411)))) (node (node (node (lf 4765048839) (lf 100617327796375) (lf 1630362445917470794) (lf 131951059927056)) (node (lf 116558434312338) (lf 11806492703664571351072) (lf 133605831098546) (lf 133057014022256)) (node (lf 4362346525) (lf 14027432081) (lf 3449251) (lf 4362346525)) (node (lf 3288719403) (lf 16980353237) (lf 3359063) (lf 3288719403))) (node (node (lf 11476770955) (lf 66524279021593) (lf 68727060930637) (lf 102265050841116)) (node (lf 83573018345606) (lf 1630279) (lf 138554908754132) (lf 83573018345606)) (node (lf 864779649611399312) (lf 5973385299) (lf 3522847) (lf 864779649611399312)) (node (lf 35737416572945) (lf 122060556402896) (lf 3457383) (lf 35737416572945))) (node (node (lf 385035) (lf 1414162721943142426) (lf 16175194287) (lf 131953610063926)) (node (lf 3959644171) (lf 15638077641) (lf 136904768684216) (lf 3959644171)) (node (lf 126455515504774) (lf 9003002018649834406036) (lf 3162419) (lf 126455515504774)) (node (lf 63225610018867) (lf 1612345848116297798) (lf 3473779) (lf 63225610018867))) (node (node (lf 5570256915) (lf 68723839311925) (lf 1085498367919587536) (lf 138551351017536)) (node (lf 121508719763613) (lf 7315529805) (lf 1958111) (lf 121508719763613)) (node (lf 102816082649227) (lf 16711884953) (lf 3375425) (lf 102816082649227)) (node (lf 133053122240658) (lf 66528037642281) (lf 3359103) (lf 133053122240658)))) (node (node (node (lf 13355901063) (lf 100617260679318) (lf 130307900334251) (lf 85772107743256)) (node (lf 1677910023) (lf 106115557171361) (lf 66528306159669) (lf 138555109113976)) (node (lf 35736342732825) (lf 132505178546321) (lf 3383707) (lf 35736342732825)) (node (lf 96768768688294) (lf 16980353181) (lf 3539287) (lf 96768768688294))) (node (node (lf 13624500363) (lf 136902151184567) (lf 139104396091627) (lf 128653330300956)) (node (lf 119309428007061) (lf 13423403142) (lf 66528306077753) (lf 119309428007061)) (node (lf 56628003282983) (lf 7852466261) (lf 3260709) (lf 56628003282983)) (node (lf 12953460911) (lf 120960776274080) (lf 3457387) (lf 12953460911))) (node (node (lf 3288473613) (lf 103366643826858) (lf 1080995317913796782) (lf 1523770)) (node (lf 102814874558603) (lf 8560262142083443769480) (lf 14020102025498824900700) (lf 102814874558603)) (node (lf 7046832169) (lf 188022394601494) (lf 3424567) (lf 7046832169)) (node (lf 63225878470707) (lf 128108608643239) (lf 3342709) (lf 63225878470707))) (node (node (lf 12013707411) (lf 139101174472891) (lf 1085497268139327664) (lf 1982578)) (node (lf 8117414157133615939732) (lf 15906480331) (lf 8658067521) (lf 8117414157133615939732)) (node (lf 1450155) (lf 6241804315) (lf 3178821) (lf 1450155)) (node (lf 4094107701) (lf 132506789404873) (lf 3473791) (lf 4094107701))))) (node (node (node (node (lf 1204363) (lf 31339772698647) (lf 131957033582792) (lf 95667175669776)) (node (lf 12013756563) (lf 16980123837) (lf 1666395090623021106) (lf 133056342933606)) (node (lf 270363) (lf 15906611405) (lf 3187075) (lf 270363)) (node (lf 1450125) (lf 190221686226970) (lf 3211591) (lf 1450125))) (node (node (lf 109960827576454) (lf 66524816023607) (lf 1071986469458493610) (lf 126454038577176)) (node (lf 188435) (lf 106115221553312) (lf 13724936103172250435636) (lf 188435)) (node (lf 106113677893777) (lf 63227623530515) (lf 3227925) (lf 106113677893777)) (node (lf 130853629149350) (lf 14967087313) (lf 3318163) (lf 130853629149350))) (node (node (lf 112710479093899) (lf 136352328261784) (lf 139104396091597) (lf 105564793733166)) (node (lf 7969822190145161560200) (lf 7047028807) (lf 13872528070709319761976) (lf 7969822190145161560200)) (node (lf 10846928735012546469894) (lf 14295916693) (lf 3326247) (lf 10846928735012546469894)) (node (lf 12953460881) (lf 194621209395299) (lf 3285391) (lf 12953460881))) (node (node (lf 936845489248239752) (lf 1548349) (lf 13577380161132188991536) (lf 136351925076026)) (node (lf 51131384569883) (lf 13691871370) (lf 139104664395965) (lf 51131384569883)) (node (lf 1342130966160039946) (lf 8120901705) (lf 3309881) (lf 1342130966160039946)) (node (lf 11289920815357093109778) (lf 1071984270166769830) (lf 3539321) (lf 11289920815357093109778)))) (node (node (node (lf 319495) (lf 1396146124410372118) (lf 59930565173323) (lf 1179664)) (node (lf 86321931657363) (lf 35738222010417) (lf 134156727894226) (lf 133056611369066)) (node (lf 1318945) (lf 62127843385361) (lf 3293443) (lf 1318945)) (node (lf 1941645) (lf 8389369933) (lf 3178833) (lf 1941645))) (node (node (lf 614411) (lf 35737953443865) (lf 68727060930667) (lf 136349643374616)) (node (lf 450583) (lf 1745097) (lf 139104933028053) (lf 450583)) (node (lf 10805780625) (lf 14228807826) (lf 3408159) (lf 10805780625)) (node (lf 35737416622097) (lf 14966988961) (lf 3342691) (lf 35737416622097))) (node (node (lf 139275) (lf 1414163272303001642) (lf 1135039063399416012) (lf 102266795671606)) (node (lf 3959660571) (lf 14564270279) (lf 136905574121688) (lf 3959660571)) (node (lf 127005338427527) (lf 16443482325) (lf 3457327) (lf 127005338427527)) (node (lf 1080969475564880016) (lf 16242262243) (lf 3482023) (lf 1080969475564880016))) (node (node (lf 3422740499) (lf 33539064504349) (lf 132507191877809) (lf 128655746220096)) (node (lf 121506840682651) (lf 7315497035) (lf 139104060407996) (lf 121506840682651)) (node (lf 15772016811) (lf 136903762026649) (lf 3473723) (lf 15772016811)) (node (lf 133603213598867) (lf 66527500755017) (lf 3391869) (lf 133603213598867)))) (node (node (node (lf 10134560903) (lf 101167352135846) (lf 1630362445917470762) (lf 133050571571216)) (node (lf 116558702747794) (lf 11806492703664571285536) (lf 2007157) (lf 136355548954736)) (node (lf 2214797329) (lf 132505178579089) (lf 3482023) (lf 2214797329)) (node (lf 3288719399) (lf 14832803997) (lf 3408215) (lf 3288719399))) (node (node (lf 13624254603) (lf 94300641405253634983526424) (lf 1639371844329750604) (lf 105563585773596)) (node (lf 100065692762246) (lf 6912811079) (lf 138555110105300) (lf 100065692762246)) (node (lf 19596214312) (lf 6241820755) (lf 3178789) (lf 19596214312)) (node (lf 62126769446953) (lf 122060556402848) (lf 3309929) (lf 62126769446953))) (node (node (lf 385031) (lf 103916399648939) (lf 16040943847) (lf 136351656640566)) (node (lf 221195) (lf 14027399305) (lf 2072701) (lf 221195)) (node (lf 126456052375686) (lf 5973368855) (lf 3277107) (lf 126456052375686)) (node (lf 63225878454323) (lf 1612345848116297766) (lf 3506547) (lf 63225878454323))) (node (node (lf 5570453523) (lf 68723839311901) (lf 1085498367919587504) (lf 1884262)) (node (lf 121506572181645) (lf 7315628109) (lf 1949918) (lf 121506572181645)) (node (lf 129205167055019) (lf 136903761928345) (lf 3440961) (lf 129205167055019)) (node (lf 133053390676114) (lf 13282196222757367775272) (lf 3383707) (lf 133053390676114)))) (node (node (node (lf 13356032135) (lf 1515577) (lf 130307900137643) (lf 100065759117336)) (node (lf 3691192343) (lf 106115288670369) (lf 68727597867093) (lf 3691192343)) (node (lf 35736342700049) (lf 16174948497) (lf 3244301) (lf 35736342700049)) (node (lf 1071953480082866342) (lf 139103053717661) (lf 3391835) (lf 1071953480082866342))) (node (node (lf 42333143965709) (lf 136901614297241) (lf 132507057873101) (lf 131951865233436)) (node (lf 119309428007049) (lf 15436669062) (lf 66527500640313) (lf 119309428007049)) (node (lf 30239724199943) (lf 7852499029) (lf 3309861) (lf 30239724199943)) (node (lf 11879702673) (lf 1859683) (lf 3539307) (lf 11879702673))) (node (node (lf 5436219409) (lf 103366643826842) (lf 1974385) (lf 126456320278586)) (node (lf 85772310036618) (lf 1663051) (lf 14020102025498824900668) (lf 85772310036618)) (node (lf 7046897705) (lf 188022394503190) (lf 3473719) (lf 7046897705)) (node (lf 63225610002451) (lf 131407143526567) (lf 3252619) (lf 63225610002451))) (node (node (lf 14161191059) (lf 12685107357) (lf 1990771) (lf 2031736)) (node (lf 8117414157133615939724) (lf 13758980237) (lf 8658034801) (lf 8117414157133615939724)) (node (lf 1548459) (lf 6241738779) (lf 3227973) (lf 1548459)) (node (lf 7852204085) (lf 136904835915977) (lf 3506559) (lf 7852204085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a7e0d981b90c8d 0x1a7c30381b10c19 0x1a7e16982b28c0f 0x16c2350c0530c21) (w 0x17dc29645b18bee 0x434351c5750a5b 0x1a9e2fb85748d4b 0x15e2354c0d90219)) (q (w 0x32412f45798a36 0x1ab62f285e28d57 0x17942e545778aee 0x178e23585cb8bc6) (w 0x1532357c3c907c1 0xfb4260454d8bee 0x14742fa84f28d63 0x1ace2fb85f48a3b))) (q (q (w 0x14fa2b4c5f70ad1 0xaac09b85810b4e 0x16d628b85b48d6b 0x1acc2f046b787b6) (w 0x1ac435cc4f30d67 0x1af617c869e8d77 0x11ac2fa85f70b91 0x146c29a46bf89e6)) (q (w 0x14ec2ef85c28d83 0x69a21cc1370872 0x5040cd46c382ee 0x1b1e0d882988d8b) (w 0x1802364c5ff09e5 0x14d4365c4f30a36 0x1b36135863e8a6b 0x22367c4bf08d5)))) (q (q (q (w 0x17a42aa46d183de 0x79609b81e50a6e 0x137a2aac26d0525 0x1b4e27c84a104e2) (w 0x1b560d683f508cd 0x5bc36bc1c10345 0x1aae13386aa8db3 0x1b6e0bf818309d5)) (q (w 0x11d22b4c5690ae9 0x177c29346dd887a 0x177c2bf451f8a3e 0x1b7e18c83ba8a4f) (w 0x15aa28ac5150ab9 0x15ae297855d8be2 0xa8c370c185054d 0x1b9628985828dc7))) (q (q (w 0x158a2fdc5fb09e5 0xe5415946cb8d96 0x62415246e78732 0x1bae14386e989de) (w 0x3822a7c5170a9d 0x1662070c0e3000e 0x17dc2ca40e38bca 0x145429845958bc2)) (q (w 0x154628d85508b33 0xa922fbc16d0345 0x872376c287037a 0x17c42f746ef829a) (w 0x146628c85328de3 0x4dc2b285eb0a71 0x15962be82aa8a67 0x144e09b85130a81))))) (q (q (q (q (w 0x134a2a0c175034d 0x9f412f46f38952 0x97c01c825c8deb 0x1be60bb84268def) (w 0x69237dc3c90849 0x1bfe0e286fd829a 0x165c380c5f10b3d 0xacc18983b48e07)) (q (w 0x135425784010dce 0xc64373470589a6 0x1c2625484ce8e0f 0xa1c385c1c90549) (w 0x1c3e09886e28e1b 0x3e404b47118476 0x69a07cc07906a2 0x9ac3224713829a))) (q (q (w 0x1a9c2fa471584da 0x18ea2fac4f3052e 0xf62353c65f04d6 0x14cc11b43d987da) (w 0x14ce27a8540846f 0x1ec1a880f1012d 0x11dc16a840881e3 0x16a42ff435188f2)) (q (w 0x2c40f482188a83 0xb4c16c847a8bff 0x145e28b85cc8e2f 0x1c660bf818d084d) (w 0x1c6e139816304a5 0x69238ec1af0531 0x17942e9471f8352 0x1c862f8855a8ba7)))) (q (q (q (w 0x15a412847238ba2 0x17a42824569852a 0x4dc00085370e4b 0x97a0b2c1650e4f) (w 0x17c42e8472984ce 0x1cae2ba82968ba3 0x141628385050001 0x692283c4990909)) (q (w 0x58c326472d8032 0x146c2b8464d8cce 0x15c624c84e08a37 0x1cbe01c803b0855) (w 0x13b2398c43d0849 0x12ca399c49704ce 0x173c2de47358696 0x1cde0c281a28b7b))) (q (q (w 0x774128473982fe 0x16ee2f885ba8e77 0x146c127473d8ab6 0x1d061fe84748e7f) (w 0x162a3a1c34f09dd 0x1264340458b8bd2 0x1d1e1f584c68e8b 0x18523a4c27d09d9)) (q (w 0x64c0d8864b035e 0x1d2e21784e28c97 0x16ca3a6c42f08d1 0x9cc31b45b38bca) (w 0x1d3e20484748bcb 0x167a3a8c3710565 0xd0c159459f8e42 0x1d4e25a84ce8e43)))))) (q (q (q (q (q (w 0x133a3aac3690989 0xf4c2334757880e 0x1d660aa821c87a7 0xaac00087250af9) (w 0x116c22c83ca8afb 0x9f413d83a28e4b 0x1d7612282a28eb7 0x8723afc3190565)) (q (w 0xc041db476183d6 0xac41bc87638776 0x1af41db4765855a 0x7ac13246bd8772) (w 0x1da613c82608ecf 0x1dae1dc82d3076d 0x13a23b6c26709dd 0x146c128476f8696))) (q (q (w 0x1dce1a7848e8ee3 0x43237dc4570df5 0x7ac24a47758142 0x4cc18a83b88eef) (w 0x13cc35984c48ef3 0x17e23bdc4990d67 0x167c105477d8e02 0x167e19481dd070a)) (q (w 0x1dfe16a82cd07cd 0x94a3c0c3c9091d 0x1e0e06587750ad6 0xc823c2c18d09d1) (w 0xabc1da83b70252 0x10bc20a47878562 0x1e2e09182a28f13 0xc4415585270b21)))) (q (q (q (w 0x164627a86bc8a4f 0x15f619583250af9 0x173c2fec5fd09e5 0xdcc1b682b28b9f) (w 0x1d461b587508d7b 0xe1a3afc3130ebd 0x62423a478d819a 0x32c086478f88f6)) (q (w 0x180c089861c8f23 0x14442b9858c8f27 0x82a2c6c00105ca 0x14d408647958d96) (w 0x4342cc820a8f2f 0x1e6610f820a8b33 0x17c42fcc5f909e5 0x15042cd45ef8bde))) (q (q (w 0x17c61af854189e6 0x10aa3cdc5350d51 0x17bc26e479d8306 0x1e8613d878a8f3f) (w 0x17c22c1c5830555 0xc2c1da45f1815e 0x1e9623884ce8f47 0xeea2cdc5a90b35)) (q (w 0x146c30047a7825e 0x1eae27982550f53 0x1e522b1c57b0ac5 0x9422bdc0a30452) (w 0x87c15347ad84e6 0x1ec609882a28f5f 0x17323d9c563041d 0x173e23285cd8b9e))))) (q (q (q (q (w 0x85c10c801b02a9 0x1ede22884f68f6b 0x131a3dcc0af0219 0xfb41ea46b98d72) (w 0x1ef604282188f77 0x13b23dfc45709ed 0x15fc15547858f0a 0xf8c00f82bc8aff)) (q (w 0x133a3e1c3e10f83 0x12a427447c587f6 0x1f2620384d48f8f 0xaaa3e5c0d9070d) (w 0x12dc24745818b02 0xaac37285468f9b 0x151e1d682a28557 0x168a372c36f09a5))) (q (q (w 0x1ea427945a38b52 0x1f3e057820a8f53 0x1094211803d05cd 0x1f4e3d482508fa3) (w 0x12b43eac39509d1 0x1f6613382a08faf 0x1df6279877d0709 0xd241dd47db819e)) (q (w 0xfec23a47dd8772 0x1f8609c83d68fbf 0x85a3f1c17f09dd 0x134a3f2c2190036) (w 0x1f404b47e7847a 0x1ac627f86b08fd3 0x1b5236cc4550db1 0xe5c3c346d589fe)))) (q (q (q (w 0x1fae08b86a88f0f 0x2287c50f0001 0x142400045118a22 0x142e28580008a13) (w 0x4da000c50d0001 0x14e409b450d8a6e 0x14e629d81368a6f 0x4da29dc53d026d)) (q (w 0x180427941378a7e 0x14ae2d4852a89e7 0x161229ec5e90b55 0x17a4290453f8bd2) (w 0x150e2f485428a43 0x14da284c5eb0a11 0x177c28545378bd6 0x14e62ef85388a17))) (q (q (w 0x22bfc5df0afd 0x171c29d40018b8e 0x143e2d3850e8a77 0x14422c0c5a70b01) (w 0x13f42aa45118ae6 0x15ce08887828aab 0x16161b383650b01 0x1eb22d3c08b065d)) (q (w 0xa3c26145a9819e 0x178423384df0b57 0x17e428e85170de2 0x640aa45c78bfa) (w 0x17a613582948bbf 0x11e22d3c5a70921 0xb2435a45eb860e 0xfbc1f886b48c03))))))) (q (q (q (q (q (q (w 0x1404287588f07 0x9940bf825e810b 0x15d23d6c0890eb3 0x1aac1c247ed8a3a) (w 0x173423447ef89c2 0x1fce28785588fe3 0x1dca3fac0cd0f71 0xd1424a47738686)) (q (w 0x114c27b43458922 0x1fe60c684ec8fef 0x34c28747d58faa 0x12ac3e247fb8056) (w 0x1ffe14282a48ffb 0x86a400c3f30d69 0x14442d7480382a2 0x201609483b88a23))) (q (q (w 0xa62403c39b062a 0x6a414b48098fda 0x15de2bb84c69017 0xf9a406c3230925) (w 0x12dc249480f8272 0x204e06687749023 0x85a40ac18508f1 0xfec3c7481787ba)) (q (w 0x206e13e84ee9033 0x1fc23ecc21f0fb1 0x14d43ba47f1885e 0x1ff61b587fc903b) (w 0x2841c2870306b9 0x13da40fc32906d2 0x87c1514821874e 0x2096066877c9047)))) (q (q (q (w 0xa5240ec0cd1039 0x6a43d747ed8fda 0x120420784dc8f5f 0x12121c1c6f10706) (w 0xca43be440f83a2 0x20a613387ec904f 0x12022dbc5810b6d 0x2841ae482b8ba2)) (q (w 0x20be08b8774905b 0x11aa418c4350d69 0x87c25e82a70352 0x13042e485e1098e) (w 0x9e415248338bc2 0x173a41bc1c9106b 0x12bc3c24839885a 0x20f625784e89077))) (q (q (w 0xe1241fc26d0be9 0x212420c0cd0722 0x74412f40858116 0x8ec3c548438192) (w 0x1ec04a478b84f6 0x13a2422c10301fe 0xe8415948478966 0x144c2e2439f873e)) (q (w 0x211c1a4876e9093 0x212e21784dc8edf 0x11da21bc5c3086d 0x1aba426c47905aa) (w 0xf243e646af88ae 0x21461e48422909f 0x130426381ff0949 0x114c1fe878e894b))))) (q (q (q (q (w 0x215609382a490a7 0x105236ec4510db9 0x16e242bc2f705da 0x126442548598a26) (w 0xf243ce885090b7 0xb441f1485d88ae 0x139c12f485f87d2 0xbec3e848618926)) (q (w 0x21461e4885110c7 0x982432c1f504c9 0x21a60bd886781ba 0x2042435c75f0771) (w 0x22c3d6481183d6 0x21be0be82a490db 0x20c411881b70525 0x138c27084a1093e))) (q (q (w 0x21ce0b9842a90e3 0xa8c06280f9018d 0x1f441fe83cc81f3 0x1b7621e84510dba) (w 0x25a43ac1eb042d 0x1e606280c700f2 0xcbc06187e910c1 0xc002801d01be)) (q (w 0xabc01182dd057e 0x1acc3998294857f 0x1e763ce84228e67 0x218629c854902cd) (w 0x1a243bc23d0541 0x7c0a948798316 0x21f622384e890f7 0x21ee1f1887b07c1)))) (q (q (q (w 0xaca40cc4531031 0xb3c3e1487f8802 0xdbc15942cf87c2 0x904153436f86ee) (w 0x22061a7875286ef 0x1a7a441c3fb0f8a 0x1d4a34fc3490602 0x1352442c2af0802)) (q (w 0x9b414a48878482 0x111414084ee9113 0x98404381f49117 0x115c1e6488d84ba) (w 0xabc16a8752911f 0x17ec2e984809123 0x225604f810c9127 0x97a401c0b31005))) (q (q (w 0x1124275489783d6 0x169e2d3848e9133 0x154a44dc2790541 0x1d5a0ddc1bb0a6e) (w 0xb922a9c2af095e 0x129a172c5650b16 0x162e240848703f6 0x11e244ec44509d5)) (q (w 0x21ea44fc4410396 0xaca450c4d5047e 0x4c15d483b9076 0x211a009c35d06b6) (w 0x144a423c2b30886 0x8f415148a3836e 0x229e24b85a6914b 0x169a454c1c70549)))))) (q (q (q (q (q (w 0x2bc35448ab8992 0x11e40c682a4915b 0x99c15448af8392 0x22c60f782648553) (w 0x1ca2390c2fb0e41 0x12c41aa472983d6 0x22ce24b848486ab 0xd7245ac04f0a09)) (q (w 0xca41ad48b78652 0x22ee368825e9173 0x211a45ec70306c1 0x139426748478dce) (w 0x230627285a6917f 0xeec1dc83710dcd 0x20ae41585969187 0x1dc2462c51b04a5))) (q (q (w 0xa9a3b8c5d903ba 0x62427548c78392 0x232e1a584b49193 0x2336250849f1061) (w 0x10a2467c0cf0709 0x5d413048d18912 0x23561e4842a91a7 0x68a46bc27309c5)) (q (w 0xfd441848d982c2 0x1cc0f248db87e6 0x8b413a829491bb 0xa540ff84e091bf) (w 0x6ac28648e184ea 0xe6c1cb82b291c7 0x9a4115829491cb 0x23a60d5813691cf)))) (q (q (q (w 0x1caa475c115052d 0x123a395c51d04d6 0xf82476c34b0682 0xd0419748ef877e) (w 0x6940be81a68683 0x109417e82e691e3 0x71c3ff48f38856 0x3fc03d810291eb)) (q (w 0x23e60c484ee91ef 0x23ee130808704b9 0x68238dc0cf0e35 0x220426741a18352) (w 0x1d4e20387529103 0x87c24087230419 0x1c8e26784d5092e 0xd4247ec1830345))) (q (q (w 0x7c424a48ff8382 0x21960ba88649203 0x86a481c4550345 0x54c1f44905829a) (w 0x774132865c82a7 0x4f4393490783a2 0x77424241438286 0x242e2e884849213)) (q (w 0x822486c5510335 0x72444d490f83ba 0x134c14e82429223 0x139e27384b49227) (w 0x24560e98271049d 0x137a226c44d09dd 0xf042414917885e 0x246e20084749233))))) (q (q (q (q (w 0x13aa48ec4a90b4d 0x10aa48fc4450502 0x183a17ec42505fa 0x2bc1ae492180a6) (w 0x197406586389247 0x198c065863e924b 0x24a647685a6924f 0x24ae22884410849)) (q (w 0x10ac130803b05cd 0x5cc17e8425031a 0x123c248808b03e2 0x24be15785a6925b) (w 0x19aa498c9210c91 0x24bc3ab49338362 0x5cc495892d08ae 0x123c045892903e2))) (q (q (w 0x63413049298922 0x1cfc279492d884a 0x67422d81568e7f 0x52c0d341578346) (w 0x13ac1a784b2925f 0x115436b493589de 0x52c059821c8daf 0x12441a284b6926f)) (q (w 0x24ee22c81a29273 0x98249ec455033d 0x217c15e493f8e72 0x250e1e483e89283) (w 0xcba4a2c2811119 0x1d0c25949478686 0x112422a88fe8e87 0x2526222842491ff)))) (q (q (q (w 0x24fa4a5c45902de 0x1d0c258493f82d6 0x1d0e3af847a8963 0x253628985af0789) (w 0xf9a4a7c45911e5 0x7d412f495188ae 0x254e3a2867c83eb 0x185a4aac4990d1d)) (q (w 0xf2a4abc61b0932 0xe8a4acc45108a6 0x13aa4adc3b70ec6 0x53c0d3495d8952) (w 0x253e0bb894e829f 0x2032361c4590d85 0xabc1d1480d892e 0xd8c1db495f855a))) (q (q (w 0xaca4b1c38b12c3 0x6924b2c3150636 0x1cdc12e49678036 0x24ae0b7892a8e6f) (w 0x134426982d9080d 0xd2c15787c892d3 0x18024b5c969096a 0x11940ad81fd05e6)) (q (w 0x13ec23384df09ba 0x23be15a88ee8c03 0x6c44b6c3ed08cd 0x25c613e82a092df) (w 0x25ce157875f10a5 0x13ba3a0c4530e81 0x114c23b49758dce 0x1d7c1da497787f6)))))))) (q (q (q (q (q (q (q (w 0x25e427a874292f3 0x25f6223875092f7 0x173a18ec31d0565 0x105a2e7c4fb085e) (w 0x14197497f82c6 0xc15e4981857a 0x86c0f8498385ce 0x261e11e889a930b)) (q (w 0x26261cf828b09e1 0x17f24c5c23d042d 0x68a35bc3c10d6e 0xda4310498d837a) (w 0xb54205498f8cce 0x101c23989029323 0xac4190499385aa 0x23f423b4995855e))) (q (q (w 0x116c38949978382 0x266622d84f68e27 0x266e0de82870541 0x86c10b808303ed) (w 0x267622c84f683ef 0x68a4cfc2d7004d 0x1af436f49a182f2 0xc7c49049a3855a)) (q (w 0x22560888894934b 0x24824d3c2410f61 0xd3c27349a98ef2 0x1be622c86f889cf) (w 0x1d323efc4530fbd 0x13e42b8474d89f6 0x1d2e27d874a8ae3 0x237a409c1111025)))) (q (q (q (w 0x13fc4b748df89f2 0x268622c89a092df 0x1dea35dc4ff0d75 0x13f4470477b89f2) (w 0x20ce27f883291c3 0x257a2e3c4f90b8d 0x13fc42d42bf857e 0x2196003886490b7)) (q (w 0x1b72428c45710a1 0x13f441f46dd855a 0x142c2918058907f 0x26ae13e84b68a47) (w 0x1f024d6c2451135 0xf5a3e0c6af0792 0x91415049af8782 0x26ce22a84f69363))) (q (q (w 0xd424dac2f905cd 0x6944dbc455029a 0x26ee1d784f69373 0x12524dec14d12d1) (w 0x26f410d49bf8112 0xf8c42f840a9383 0x270e39c82a48817 0x271634583ed0d39)) (q (w 0x1a24e3c7730b4d 0x15140a349c98092 0xfde42c83f69397 0x134242cc3530129) (w 0x9cc2b849cd87f6 0x1a1c1f6869a939f 0x25064a083e893a3 0x274e27088cd09c5))))) (q (q (q (q (w 0x11e236bc16b0dad 0xea427b49bb9376 0x275e0e4898693ab 0x24e24ecc08104bd) (w 0x112427749db83d6 0x1124258889893bb 0x3341c8881e93bf 0x278e187883093c3)) (q (w 0x27960ce821104b9 0x6f444d49e782d6 0x1a6424c86949137 0x27ae1c8864293d3) (w 0x23ec130803b01bd 0x27be1a7875293db 0x24ea4f8c3ed0985 0x9fc130493b82ee))) (q (q (w 0x109c447842893e7 0x223e0f5825c8853 0x1a24fac08104c9 0x6c10c49f78616) (w 0x69a00dc1eb10ea 0x52c0d249f982d6 0x27f6133825c93f7 0x37a4ffc369116d)) (q (w 0xb4c26a4a01873a 0x7ac25a4a0385aa 0x10ae22c842a940b 0x272a503c1891269) (w 0x53410b4a098a6e 0x283612b82a09417 0x15c627c85ef0ae1 0x13861c2880d09c1)))) (q (q (q (w 0x1b2428e85a30bda 0x134446584d4901b 0x236c1b384c0941f 0x82a508c4f91062) (w 0x21b42494a1383ba 0x285e0b588fa942b 0x286633b81410ca5 0x286e14381c90541)) (q (w 0x13aa50ec4a909a1 0x208423a4a1f8996 0xa7c23783ba88eb 0xecc23e446f89ea) (w 0x13bc23a846f054a 0xa1c50f84eb099a 0x822237c4491436 0xf040a0897f0e7a))) (q (q (w 0x114c43d447583ba 0x208613e825c8e7b 0xfe417783390b6d 0x121c24182c702ba) (w 0x66c1eb83db0836 0x153c1e0816308ea 0x17442af85bd0b6a 0x5040ee82090ab6)) (q (w 0x157e228873088eb 0x67a2dbc3fb0e79 0x33431a473182c2 0x2bc050861e8e7b) (w 0x286e02986128c3f 0x1862486c90d09e5 0x13ec2fe4a1f80a6 0x288e057820c9443)))))) (q (q (q (q (q (w 0x28960cd802d0e4d 0x252244ac0cb1129 0x6c414b494982e6 0x89408c8294944f) (w 0x28ae0ed820e9453 0x19c2484c3291211 0x25fa303c64b0c0e 0x1c0f84a2d885e)) (q (w 0x28c61138808945f 0x124a519c1c30549 0xe2c07f4a3583d6 0x28e613a8512946f) (w 0x177251dc02d02d1 0x28ec0cd4a3d9146 0x7fc51e84a29477 0xf162d683c48947))) (q (q (w 0x5260cd800f0291 0x5222d6c1750e6d 0x105a2a1c50d0a86 0x35428247378b7a) (w 0x28fe1ba84d2947b 0x11e221bc539086d 0x23142794539863e 0x29062f784de918b)) (q (w 0xef2521c1a90345 0x2592522c3630716 0x291e1dd83b7072e 0xcba524c8070d7a) (w 0x290a525c495068a 0x10441c34a4382c2 0x1ff43af4a4d89c6 0x1bc438084e0949f)))) (q (q (q (w 0x6f409187fe89c3 0x294e09c819c94a3 0xeea52ac7251271 0x2ac2824a5792ca) (w 0x13bc426839e8157 0xb5c23d439f8892 0x23c05b42db85b6 0xef2047c0c5018e)) (q (w 0x14045184a5986c6 0xce619c84a694b7 0x129e25487f90f8d 0x1d0a3fcc4490f8d) (w 0x25941de4a5d8802 0x29861ba84af14bf 0x298e435836b076d 0x2592532c34d0205))) (q (q (w 0x299e1db83b906da 0x1f4a534c4a909d9 0x22d42b24a6b83ba 0x29b627f89f0916b) (w 0xfe2537c1b1107d 0xf6e1eb83db058e 0x11e438b83070565 0xfe6085820e860f)) (q (w 0x143438bc0d11479 0x24541fc813f0276 0x13cc28d85630f56 0x2ae05280aa827f) (w 0x1d421fcc1630e7d 0x1cfe1dc83bb0736 0xce62418339090d 0x144c29e85dd0786))))) (q (q (q (q (w 0x15428743c38a1a 0x22c0f8453d80ae 0x201618f8804922b 0xc1a51ec39d09dd) (w 0x14f409b43078692 0x29ce37383b694e3 0xf964a883cf07c9 0x25460be8189084d)) (q (w 0x11e423d844b10fd 0xc5e18b831c88f7 0x26dc49e431d88f6 0x26de1e0848690ff) (w 0x17d2424c8490875 0x171421d4a758362 0x25fc20d851305de 0x29de1f686be8b8b))) (q (q (w 0x29e62fc85bb0835 0x25b253dc53d11d1 0x16ae28083ed0b56 0x86a53ec751076d) (w 0xc6c3734a7f8132 0x299e0978a669503 0x2a0e1cb875f0e7d 0x22a2542c2850545)) (q (w 0xa1c1514a87850e 0x190424c86449513 0x2a3611386329517 0x219a0f3c7f303cd) (w 0x3744f947f382ea 0x27ce0c1826090cf 0x202c0334a8f831a 0x65c0d286489017)))) (q (q (q (w 0x79a548c1a90272 0x6d414c41e780e6 0x166605785989527 0x2a5613080350201) (w 0x24a254bc2770c71 0x186a245c48b091a 0x14c302492980a6 0x2a6e02b87fa9533)) (q (w 0x134a54ec34f1409 0x15d438e4a9f89ce 0x161c15d471d8a3a 0x27ce14089f28b0f) (w 0x24d2550c28113b9 0xa0412f81eb13e6 0x1ec1a9809693e7 0x25e1a987e880f7))) (q (q (w 0x1e5a551c0cd0c7d 0x24943cb4aa58196 0x2aa60e887d2954f 0x23124eec28b13b9) (w 0x364136883f032a 0x2ab61fd84d49557 0x7ac00d86f70011 0x1406f46f78bfe)) (q (w 0x5cc2124aaf8006 0x1fa2558c4f5151e 0x30606280c1069a 0xd3612f88690da1) (w 0x1f9410d80190181 0x36432740198166 0x1f9625784d28183 0xe8614583a10899))))))) (q (q (q (q (q (q (w 0x28c2326c64d0d21 0x227a3f4c5010362 0x236c235489f89ea 0x2aae27e8aaa9463) (w 0x64253ac50314e9 0x2ace02481730882 0x23ca55aca0509a5 0xb428748f389ea)) (q (w 0x19e4217867a956f 0x2a3654686429573 0x2aee32982270cfd 0x2af60ee8329090d) (w 0x3ea55fc18d08ed 0x5fc21240fb8316 0x24542484ac189ea 0x13d44a44915891e))) (q (q (w 0x35c17183889293 0x2b0e0e6892085c7 0x97a562c28713bd 0x27c43334ac784f2) (w 0x24824f8c65f0cc6 0x1c6c3214ac9838e 0x1a3238dc6670d3a 0x183a565c66302c6)) (q (w 0xa92566c67b0366 0xa8a091c27b0246 0x9e44544acf84f2 0x189449287749153) (w 0x14c3ba860295a3 0x2b56066863895a7 0x2b5e31888130c89 0x138a56ccab90d01)))) (q (q (q (w 0x215256dc6811572 0x19a242ac63d050a 0x49c47a4add81b2 0x1c6e38d8690824f) (w 0x23d634c877b0d29 0x2b7e33e877b0d01 0x2a2e54586b10c75 0x2b8633481630d25)) (q (w 0x1a5a56fcadf0cfd 0xa1c44e48f591ea 0x2b8e1f686b8913b 0x1c6a518ca3108d1) (w 0x10bc4aa471b8f52 0x1a0c24c89168f53 0x1a1e342868b0d0e 0x156248bc0530c05))) (q (q (w 0x10bc3cf45598a7a 0x2b9606d800892ab 0x31251bc043146d 0x2afc1524ae7804e) (w 0xa143854abf8392 0x181e0c9860695d3 0x27ea46ac45711a9 0x11bc56249fb89ea)) (q (w 0x1f0622b87c0958b 0x1b1a041c08313b1 0x116c37e46c78a06 0x25b627f896c8dfb) (w 0x2aca4ecc4f50349 0xe543ea4ab38396 0x7be0f78a148fab 0x292250ac2af14b9))))) (q (q (q (q (w 0x13e451841218242 0x21c628188709463 0x1f52524c27f1565 0xb4c44844ad895a) (w 0x1f5627d87f085a7 0xe7a18ec1cb0639 0x27a43aa428b8516 0x278a1cfc62b0d2e)) (q (w 0x11ac250849f046a 0x8d626084c708ce 0xe0e38085d10705 0xcb40fc855903c5) (w 0x174c10188930906 0x14c4ab432d8bf6 0x216c07384de8ab3 0x2a6450d8681085e))) (q (q (w 0x1b042ac867b15a6 0x39e28e84f30bda 0x19ec35d87bf0d41 0x287c33e80e70ab2) (w 0x1fc61b4891681cf 0xd7a073ca1f01ce 0x114c1f082b50216 0xf3c50d83c10d42)) (q (w 0x1b0456985fb01c6 0x32c19687b709e6 0x13041f58a9915a6 0x15642f086c10d66) (w 0x19f4073851d09e6 0x4cc490432d8fe2 0x1fc61b486308ab3 0x146456980cb0cb9)))) (q (q (q (w 0x1e4242dc6c91532 0x9cc2b948918142 0x1e8e1c587a2922f 0x178e263830b0bc5) (w 0xde61dd87dd06f1 0x1dea3b2c7650642 0x145c51847dd92c6 0xca43ed49579442)) (q (w 0x190c34e89eb0cce 0x11f416c83788fb7 0x1f742b843798776 0x1ae43bd89c48fbb) (w 0xe5c53283b692c7 0x156456482a493c7 0x18b4409864093d3 0x297608b86049437))) (q (q (w 0x286c2b883910c3a 0x146456b8a1f01ce 0x9e44f440e78d92 0xeec1858a3094cb) (w 0xd8c4c7836504e2 0x1faa138c77b0fba 0x18c433487eb8142 0x1992138c2710c36)) (q (w 0x9c431686170fd6 0x6a41cf81c7143e 0x156415182a5043e 0x14742f085c914ca) (w 0x39a138c6c90a32 0x39e1388267050a 0xa9c56b821f0fb9 0x1b2428c81c7024e)))))) (q (q (q (q (q (w 0xa143ed412784ce 0xa1450d4127824e 0x146413880e7024e 0x39e53285590d92) (w 0x39c11d85590dc5 0x49e35e83ba81cf 0x9c62ac883701cd 0x185e3c9811114b9)) (q (w 0x614385432d865a 0x216a3c9c55901ce 0xcb43178619022e 0x2ba40c68379063e) (w 0x1564138870b0f26 0xdb443540e781ce 0x8ec3714271876e 0x2292073c55901ce))) (q (q (w 0xcb611e82a7030a 0x13b2073c0e70ab2 0x232239ac3b70e6a 0xa9439a83950966) (w 0x39c143855901ce 0x12cc14388a48967 0x223a073c55901ce 0xbac15544b382fa)) (q (w 0x58c3a684190292 0xc3435a4149885e 0x128424f83f507e6 0x19843aa82350faa) (w 0x19a4331898f0c16 0x17842e486210cce 0x127c0a442ab8a3a 0x27141fa83ed07e6)))) (q (q (q (w 0x14742e486b90d66 0x17f42a785f90b76 0x18c418587d48293 0x5241b183690776) (w 0x10bc1e98a2c8293 0x24340a4869d0d12 0x16ec28e85c902c6 0xda457141498bf2)) (q (w 0x1a44314868307a7 0x1b4c4a641498292 0x1a0e2178a2d0daa 0x14742f685c91252) (w 0x287c1e885f90b76 0x28c418685808e6b 0x127c1fa83f3026e 0xda43aa86b90942))) (q (q (w 0x1a4434986130c52 0x172410181490e6a 0xaac33d851d0bc2 0x1ae41f686768557) (w 0x1cd650f862506d2 0x71c15587bf0cf6 0x8ec25981a908fe 0x156415282a3043e)) (q (w 0x12ce2ac870b01ce 0x1c2e33183f90d19 0xb043b5838b13a5 0x1f760c284b28f27) (w 0x1fae25982790cb9 0x128424f89f712ad 0x172434186290eaa 0x16ec28e85ed0bc2))))) (q (q (q (q (w 0x5260a483d10bf2 0x2b8431885730c89 0xaac0a4871a8ae7 0x62c10f847f0406) (w 0x9e43f582850ae6 0x1f74153823b01ce 0x5262ac84b304ce 0x524565892704a5)) (q (w 0x17e42ae8267050a 0x52625982790fd6 0x180c30983d30d05 0x16ec28e85ed0b92) (w 0x1b4c46e42ab8bf2 0x10bc1fc816304a6 0x15ce1c988d687a7 0x4dc1f988db0b02))) (q (q (w 0xda4250849f0d72 0xf4c42a86290eaa 0x14742f685e10556 0x1c6a155c5f90aba) (w 0x23721e9c279050a 0x1d541fc825303f6 0xaac3498ae10c62 0x80c0d981ad07a6)) (q (w 0x8ec10f826708fe 0x17e42ae851d0bc2 0x12cc2ac82a704f2 0x5740f241b381ce) (w 0xda425080730d72 0x1c2c315875504a6 0x6cc34b86991596 0x17e42f0855d0292)))) (q (q (q (w 0x11fc10187eb0a3a 0x9e411d821f04ce 0x12cc2ac87dd054e 0x23343aa414981ce) (w 0xfd41f683f30c4e 0x1a4185846908d6 0x288428e85170bc2 0x1a41b485e28367)) (q (w 0x19fc0d98631138a 0x8ec10f818b0e6a 0x12cc2ac87dd054e 0x1d920d9c1490f7e) (w 0xe4c2c042ab8f26 0x1b4c1c9c8d7026e 0xfb41f984610c76 0xd9c250883087a7))) (q (q (w 0xf4c26384c308ca 0x1a418589650666 0xa9c10f82850316 0x17b42f08a210a2e) (w 0x14742f682ab0a3a 0xaae153823b04ce 0x18c44e283690d71 0xa9c11d821f0556)) (q (w 0x6cc0d6865d0cfe 0x12cc2ac87dd04f2 0x52633d81490f7e 0x6ce2ac86e10965) (w 0xf2c4768773076d 0x1edc0c683790ebe 0x8ec0a4855901ce 0x39e25981b30536))))))))) (q (q (q (q (q (q (q (q (w 0x39a0d9c3690c51 0x1172073c1490fee 0xa1c4f441498326 0x172c35840e781ce) (w 0x7a4004429b92da 0x10bc24c829a8557 0x53422d840a8537 0x1ae44b189d08667)) (q (w 0xf4e1b4862686f3 0xda431684990c61 0xde41e983ed0986 0xa7c4f3439f873e) (w 0x102e07386491136 0x198c32f83690535 0x198431086690cca 0x10bc44886308537))) (q (q (w 0x9cc34344b392da 0x1ea434945818d16 0x16044b686bb0966 0x10bc3f844b39516) (w 0x12cc0d983d312da 0x18ac49387748967 0x17b428c84b30b03 0x147436485c90bc2)) (q (w 0x17841cf429b8536 0x6a4150821f0a3a 0x284552429b8536 0xa6c31786670c86) (w 0x4c4095810f0816 0x18b44e786308537 0x19221cfc3690c3a 0xa6c073840b933a)))) (q (q (q (w 0xf3c19986488537 0xa6e073829b0f7e 0x12ce364851915a1 0x1bf432445cb84f2) (w 0x4ac09885ca8bc7 0xd4214dc10f0536 0x19240e2845511fa 0x18b6073829b0b97)) (q (w 0x18b422986ff0c91 0x235a14dc29b01ce 0xb6c01344538de2 0xda4139861c85b7) (w 0x39c324462d931e 0x20d4341c1bd0ccb 0x267c06346878536 0x116421246d38776))) (q (q (w 0xde61bc88f48dff 0xe2c2f7839f131d 0xe7e1bc8363076e 0xa141cf87db0d35) (w 0x8ec10f82a50d0e 0x266414d8683054e 0x21fa1cfc0e70c92 0xa94324818d02fe)) (q (w 0x39c14d839f0392 0x7ac52a86488537 0x1e8c3a5439f89ee 0x17be1b1862d0b9e) (w 0x2b8c1f681b30fe2 0x189c448863a8c5b 0x224432146878cbe 0x173a34dc62f0cce))))) (q (q (q (q (w 0x182c11ac23500be 0x18f2385c6210cc2 0x17244488605046a 0x1b2428c851d0bc2) (w 0x173c02f896c846b 0x8d43018629085e 0x14742f085c90e16 0x2244334405f87da)) (q (w 0x6ca11ac6450c62 0x1a6c1f6805f0bde 0x4cc3438581046a 0x1b242f685190256) (w 0xe7c324899d0a3a 0x4c414d810f01ce 0x39c32486830dfa 0x6ce0de86fc80bf))) (q (q (w 0x17c11ac1bd054d 0xe4a2c0c0e70c92 0x127c32f863b119a 0x2b8c1fa83f30942) (w 0x160410f84c7098a 0xe7c28e85ed0bc2 0x235a1c9c29b01ce 0x1a44321842f13d6)) (q (w 0x18b41e944c58cce 0x13142c08393043e 0x192428e85ed133a 0xe4e14d80e7073e) (w 0x1a2c2c0821f0c59 0x17b44ce83930d3a 0x39c1cf86490a3a 0x6f43ff43938536)))) (q (q (q (w 0x39c324839307a7 0x10cc2b9439380be 0x131c250849f0f06 0x18fc2c0821f0eaa) (w 0x1a6428e85ed0bc2 0x267434686630d0a 0xa6c073839f0c92 0xe4c34b862b06d2)) (q (w 0x17c073864907a6 0xa6c11d82348537 0x39c324805f0366 0x17c07385ca80bf) (w 0x1f8202fc05f0fee 0x20c430040e78b62 0x8d62ac86488367 0x281a14dc0cb04a1))) (q (q (w 0x60c4f2439384fa 0x9f41c98971126a 0x223a1c9c05f0cca 0x9f4332839302d6) (w 0x43c259439380be 0x1bb41c981310256 0x1c3202fc66500be 0xa243744393846a)) (q (w 0x24cc0cd4289873a 0x12860aa8760873f 0x12ce0b8828104c1 0x1972262c2ab04bd) (w 0x8540ce45738f36 0x4dc0068ab68b03 0x172e56a87968b63 0x19f22f7c329136d)))))) (q (q (q (q (q (w 0x8c45494601916e 0x7b404284948c5b 0x157c0bf89de810b 0x14742ba87328ccb) (w 0x131646984c48d07 0x26fa045c08b0f79 0x4ac1444687810e 0x1a3608c86248513)) (q (w 0xc822fbc1bd0bed 0xe4446b469b85a6 0x119a374c6390cba 0x2ae4374470b8362) (w 0x18e42d4865c8dd3 0x1cc60d487308e37 0x1cce0b089fd09bd 0x1dcc3e687210f39))) (q (q (w 0x1cd64f787568e43 0x18123b2c3690c49 0xb3a3c9c11d023e 0x244c53447a387f6) (w 0x13e434c47a98952 0x13ec34b47bd89fe 0x45430247db89f2 0x17dc32447dd8236)) (q (w 0x13ec33d45f7934a 0xe12374c6e90fc3 0x70449847eb81b2 0x24c223dc47b0fe3) (w 0x4443114831838a 0x46430e48358c6e 0x2036554880c90ab 0x1a96514809f0d49)))) (q (q (q (w 0x25442f5c3010bd5 0x33c406485b85f6 0xc6c1dd486b84e6 0x1a763de869c90ff) (w 0x1e9a42ac11510a9 0x46c30747a78636 0x140433f48918cd6 0x213246bc66b11a7)) (q (w 0x1432426c43d08a2 0x13fc33d48db845a 0x21fa47ac67f11bb 0x19c243fc9210266) (w 0x215441a46cd8d9a 0x215654b8680906b 0x23f632281150ce9 0x189234ec7db0d39))) (q (q (w 0x2b8a088c6390222 0x189433b86530452 0x13f433547db8cfe 0x210431c49138d02) (w 0x19ec27d84dc929b 0x50430449519572 0x1fcc45d49578c22 0x258e0b582609177)) (q (w 0x2b92079c0f300d1 0x1b443ac499f81ba 0x19e455c84168da3 0x2b9445d49b78d02) (w 0x1bc43f748bb8fe6 0x50432a47ef8e02 0x114442d49bf8d0a 0x9f446489ac90b7))))) (q (q (q (q (w 0x225c01c888e935b 0x254e4a9867e8073 0x87410f81d10ad1 0x246a2b4c14d120a) (w 0x2ba24e7ca150312 0xdd444349d18256 0x25ec4be847c93a7 0x111c159497b8ebe)) (q (w 0x72c3f8497d8f8e 0x73441849e588f2 0x10fc23c89131063 0x1d443af89590796) (w 0x279c22587de93cf 0xdc44be875f0ea2 0xeac27b444b8b4e 0x15641dc478f8f1e))) (q (q (w 0x192427a89a893cf 0x1e3c3a8891308aa 0x112c264837112fa 0x1e3e4d286488897) (w 0xed427a831d08f5 0x24c2225c44b0ebe 0x4cc23c81830346 0x13d43fc8913053e)) (q (w 0x12ac26983b5077a 0xb9a14fc44b06d6 0x5fc1e584270bee 0xebc41b82a5122a) (w 0x1ff43f384f70562 0x1e94267847308da 0x112c1b584ab053e 0x17de08b860c88f7)))) (q (q (q (w 0x1e943e3847b1225 0x112c255836b053e 0x273c373429f8cfa 0xe542d389590ebe) (w 0x26cc3c7444b8952 0xf2c2208479074e 0x244c0e487fd0ee6 0x11ee14f867d0896)) (q (w 0x275423d8ae90745 0x112c48981c90bd6 0x256a23dc67d053e 0x1dcc32489d10ab2) (w 0x11ec27a895908aa 0x19f414f844b1226 0x169c26686e288f7 0x112c48984f712b2))) (q (q (w 0xe941d8836b0cfa 0x197214fc29f08f6 0x1a0431c8625122e 0x60c4dd82a48897) (w 0x1f4223dc1a302fe 0x134a238c31308e2 0xca44a645eb875a 0x2a7c1da47c78d02)) (q (w 0x434354873c8fcf 0x71422a847a8e7b 0x223223dc5590c92 0x4e41ed47f984fa) (w 0x1fe60b587f887b7 0x10aa3f0c7e10d01 0x178a215c17713da 0x178e14b8a270352))))))) (q (q (q (q (q (q (w 0x2d248bc3070775 0x66a4adc003000e 0x112440a497d82b2 0x26a625787c4902b) (w 0x150a1fbc15f07ed 0x3c406149bb92fa 0x63408140f1876e 0x140434149cf831e)) (q (w 0x275635e83bc8d07 0x9dc51349e9825e 0x1ec611d87b093d7 0x285a4f7c9ed0851) (w 0xc8c51a49f78e72 0x27d60f489f493fb 0x27fc24c85950ea9 0x27f624b89fc8b2b))) (q (q (w 0x10aa503c14d07d1 0xd32215c94f0fe6 0xf34238434d933e 0x13d44bb847708f2) (w 0x774065859888e3 0x19ac281867a88ef 0x1dc63b8890892ef 0xc6427484af0565)) (q (w 0x13d440a83a70626 0xc660c6866b11a6 0x13bc1d3891b0dcd 0xc64224881589ea) (w 0x140c33d866b11a6 0x19ac27e86810cd6 0xbee17d82e68633 0x235a469c1cb1241)))) (q (q (q (w 0xc644d9491b8ea2 0x23b44ac84f6942b 0x11243b74a178632 0xdac4898349142e) (w 0x13240c2897a8693 0xe6422384ef10fa 0xd2446b89131236 0x4a41db434992ee)) (q (w 0x1b7c5394447873a 0x1f7e3af87de8dbf 0xed427287410dcd 0x1b9c1d986dc8e83) (w 0xfee1fd87c28dbb 0x1f7a45fc8bf08f9 0x20f44bc47df9352 0x235c1a489130632))) (q (q (w 0x25e425787a512ee 0xd244bb88d7076a 0x25da3d2c3191226 0x5f44a2483d942a) (w 0x1c1410f84750cba 0x1404329883d0c92 0xecc45f866b0a06 0x1b7433c86e70802)) (q (w 0x235c14f847f0f4a 0x25dc18c83490dbe 0x4d223ac6771226 0x11d426a823f0396) (w 0x1b7c1d988bf073a 0x1e9437384010632 0x244c1a4897711ae 0x11d43a087c488eb))))) (q (q (q (q (w 0x25dc36f87a50766 0xc64489834911ae 0xd2622487de8633 0x1c7223ac43d12e9) (w 0xbe43e8411f823e 0x20a444c46dd8846 0x26243128639023a 0x134c200821f047e)) (q (w 0x183a08ec449099e 0x24ac18e8649023e 0x4f448646df88a2 0x106c17788490356) (w 0x17e42dd816312fe 0x18e43c985e8827b 0x11540e0831d0516 0x120c0eb813d0c92))) (q (q (w 0x174c36f86790782 0x135c28e85fb0aea 0x132c3da428b88be 0xc5c24188bf03a2) (w 0x17ec30785d30396 0x1b7c33c83c1023e 0x1b5c324844909de 0x19f4145865d0502)) (q (w 0x125c25784a9079a 0x1f8a08fc677023a 0xa2e224855f10b6 0x1354200844912e9) (w 0xd24335811f043e 0xf6c4ec43178632 0x17ec32485b31366 0x614140865d027a)))) (q (q (q (w 0xa2c33c83c1062e 0x144c20085b90566 0x87c117822b09aa 0x117c26b84b9023e) (w 0xf3433e84af0cee 0xc64335811d0952 0x4e40fb411f8692 0xf042fd85b307ae)) (q (w 0x174c2fd413d8cfa 0x1b5c3da81d10906 0xa2c33c83c1027a 0x13541f584010566) (w 0x19dc08f8625047e 0x19f41e684af092e 0xd24335811d0952 0xbec3f1411d8632))) (q (q (w 0x10f42af8423007a 0x464404411f88a2 0xa2e08c86a4827b 0x1a0421687d11571) (w 0x12ac2a98469079a 0x17f433f8517099e 0xc5e33d867714ee 0x224c24b84e912a5)) (q (w 0x15ca1a4c67d0652 0x9e414280a10222 0x19ac1bb82a50c4a 0x145c23581a90362) (w 0x19ec1d7830b0bfa 0x8cc31243db87d6 0x1f0c16683e08837 0x11a40a681a0859b)))))) (q (q (q (q (q (w 0x2af4216841d0ca6 0xefc1e4867d0692 0x17f428b85fb0ba6 0x99c21689748343) (w 0x58446289b7082e 0x16ec32e877f034e 0x69e33c88f50bf2 0x294414386e90d01)) (q (w 0x8a433586250546 0x194c511821f044e 0x6840d38139029a 0xefc185867f0cf6) (w 0x17ec28a865d01b2 0x68647a85f90de2 0x1a04216876d1189 0x69e516897f02c6))) (q (q (w 0x126c0fd82ed1001 0xe2424386d508ca 0xca4413842d1126 0x19e41e4867d0692) (w 0x145c0d08649034e 0x3642d185d30b76 0x1b242fd85f90bfa 0x23d433f867b0cba)) (q (w 0x24ca0d0c3bf0616 0x125c4a984690e92 0xd244498517085a 0x7ee33e83290bfa) (w 0x11a422786eb1265 0xc2c33d842d0606 0x6c4454866a887b 0xc2c33d8469159a)))) (q (q (q (w 0x23d42fe8517075e 0x99c4488a26889f 0x1f5c277866b12ca 0x113c55c86811036) (w 0x147428b8575087a 0x19ec0fd83c90bfa 0x6841df830b11ea 0x7ee27a83a7075e)) (q (w 0x183c44881b9052d 0x13bc335896504ce 0x2ae4340881b0fae 0x10f61d3867b085a) (w 0x10f42348a43082d 0x14742dd85170aea 0x19e41e785f90bfa 0xefc18588f50cf6))) (q (q (w 0x13d41d383af0342 0x254a0fdc1fb0c92 0x19f419488931116 0xefc0d081fb0792) (w 0xebc1d388f509ea 0x6844c882cc8343 0x23d435f41a189ea 0x68433b83ed0616)) (q (w 0x19e20fdc67f0cf6 0x63434086dd0b9e 0x6c433582a50dd6 0xebc1d3830b09ea) (w 0x19ec0d0867707da 0xb360fd81a90cfe 0x1a0436e86f10dd1 0x1bb40c683d30bf2))))) (q (q (q (q (w 0xd2220bc2a504f2 0x12b4216867d0782 0x173c28b868108ca 0xc2c47a86790bfa) (w 0x68433b83ed074e 0xd264b2867f0cf6 0x13d41a488390db9 0x19dc1f6830b11ea)) (q (w 0xd2633f867b0342 0x183c0dc84170cd5 0x6a416686490692 0xebc47a84f503f6) (w 0x13d44e141fb8cf6 0x39c4ec42cd875e 0x19ac0dc846b0b92 0xfb418588f5059a))) (q (q (w 0x19fc33d81a10cee 0x39e30781fb077e 0x23d407381a90d7d 0x19ec33b83ed0616) (w 0x39e49881a10cfe 0xa9c11d87651065 0x6a40d8866b1432 0x19ec33b83ed062e)) (q (w 0x5bc0cf42cd8a3a 0xb3423586490352 0x16cc28b83d70272 0x259420185fb0bfa) (w 0xf2c073831b062a 0x19dc1f681fb077e 0xc2c1d783ab0342 0x23d433f867b09ea)))) (q (q (q (w 0x4a4153866a81cf 0x1ae431c821f0466 0x1b2428c83691026 0xf1c15b83d4833f) (w 0x16bc2e788cd0932 0x19ac27488a30d02 0x20cc0ad849703fe 0xef41b186b90d62)) (q (w 0x17ec2d986ad0a3a 0x17f428b8465085a 0xbc02c41a187da 0xf6415c87fb070e) (w 0x143409b81390a42 0x6a433f822d13b2 0xa5202cc1b70c92 0x13ac31c8267022a))) (q (q (w 0xd9c4668681073a 0x16426184c7092e 0x168c33f83ed036e 0x17ec2d986ad0d92) (w 0xe2c216851d0aea 0x1644e1866a80b3 0x4bc02d84f50c92 0x6a41f6819f0c4a)) (q (w 0x286451140598cfe 0x87c11d865303f7 0x1640d8866b054e 0x67c312812f0342) (w 0x17f428a851708ca 0xfb41e881a90bf6 0x2aec51140598cfe 0x69409c814d0ca6)))))))) (q (q (q (q (q (q (q (w 0x6a427a81b10c92 0x194a0cfc5fb0a2a 0x4e40a681a19446 0xe44435867c83ff) (w 0x1a0432e86390f8e 0xa941438279050a 0x168c0cf866b0266 0x6a402c86770d92)) (q (w 0x21ac413867c80b3 0x197431c89250722 0xa1c13c82850d02 0xb3609982b7854a) (w 0x18e42ba852d1025 0x4bc09482990c4a 0x23941de4315821e 0x1240368023017e))) (q (q (w 0x18e408a880880db 0x19ac18a824700da 0x39c02c821f059a 0x18e205fc67b11ea) (w 0xc5440481151392 0x1bec2188678859b 0xca4192867d0b06 0x14fc2a1801302c2)) (q (w 0x1bf428685130c92 0x12fc55d8227045a 0x153c364859b059a 0xfd41f986770bfa) (w 0xa9a166c42d0cfe 0xb3423443178266 0x1642fe851708d6 0x1a02166c3170cd6)))) (q (q (q (w 0x10b424b84d909d6 0xe54460431784ce 0xc521a4c3c910a2 0x2fc16643158836) (w 0x2fe33d88f501ce 0x4cc09783150cd5 0x4f6119813c859b 0x12fc44988ef1171)) (q (w 0x145c23583eb097a 0xca436485fd0b36 0x9d4518431589ea 0x2b7c149868106ca) (w 0x19f4258831509d6 0x8c03c43158cfe 0xe941ce80798dce 0x2ae434087d709de))) (q (q (w 0x11a431283150df6 0x19ac28b8575027a 0x5f40e385fd0a3a 0x1641668189030a) (w 0x19fc47a867b01ce 0x18e209ec0bf0cee 0x1f5408a8681147a 0x1bec33586791012)) (q (w 0x6240c2817d038e 0xc5433542cd843e 0x145c0c48185038e 0xb3427985fd0af2) (w 0x16433b80bf027a 0x2fe33d88f501ce 0x18e415f88130c49 0x4f61d2839d0dce))))) (q (q (q (q (w 0xa0c33588eb0c71 0x2fa15fc26704fa 0x19fc33d805914ee 0x4f202cc0e711ea) (w 0x14d41d480e7080a 0x18e406688270cfa 0xf441c588f5073a 0x19240798962817f)) (q (w 0xa9433581b110aa 0x6a423184e304ce 0x17e437886810716 0x2864197881081e7) (w 0xf5c1a68649000a 0xbec1df83cd0df2 0xe6c1cb88690fa2 0xb9209ec3d109ea))) (q (q (w 0xf5432482c300aa 0x1c8416f83bf0df2 0x33433e8325070e 0x18e43e3894d12be) (w 0x1b242d183ed0716 0xbd421685fb0b66 0x145c4b68ab9085e 0x19fc33d88f50bfa)) (q (w 0x21c433542cd8d02 0x4f416082670eb6 0xb341cd839711ca 0x3cc4b6842d1572) (w 0x16cc37885170aea 0x17ec2fc85fd0a3a 0x13d41f680bf0d02 0x39c47a867f0cf6)))) (q (q (q (w 0x2fe1d4838b00b2 0x138c33e842d10a1 0x23d433f857115b6 0x1fba09ec6810716) (w 0x19f44a98329081e 0x225c32942cd8d02 0xc561c289230192 0x28d40e887cf0ca5)) (q (w 0x12f418a83230926 0x254423384970976 0x23d433f867b1572 0x1dcc453879e862b) (w 0xc5442883c9085a 0x145c09e8267059a 0x168c28a85d30de2 0x17e42fe80f30b36))) (q (q (w 0x19ec34086c90bf6 0x149a079c38b11ea 0x168c192838705c2 0xd2433c86c90efa) (w 0xb0406688270cfa 0x3cc1ce86e70c72 0x39c47a80bf0cee 0xea41c5805900b6)) (q (w 0x18e44358680817f 0x149c16088e50dce 0xe1c33e832505d6 0x3642d188270efa) (w 0xe2c05f865d0d92 0x2fe02c805b11ea 0xa8c233819f0cd5 0xf6413383170cee)))))) (q (q (q (q (q (w 0x4e4097865d0fa6 0x86c3128a3503a2 0x26405084970432 0x87c329835f0982) (w 0x166c35685b30a2e 0x17ec2fe86b90be2 0xc8c33f83810d92 0x1a02079c3290cfa)) (q (w 0x1f4c26d826709da 0x74432e80d90f96 0x26424b8219146a 0x87c329835f0982) (w 0x17c42cd85a30d5a 0xc8c36485fb0d72 0x19aa09ec3290cfa 0x3cc09e419f9576))) (q (q (w 0x19fc16482cb0586 0x194c0e8857a81e7 0xef41a58a350926 0x1f2c31c865d0252) (w 0x1b2428c85a31026 0x4f6194867d0646 0x1f6c114880f1445 0x19fc31283690ca6)) (q (w 0x225c14184b68593 0xef416c82c9146a 0xad4064865d0252 0xd7c1c387cb0c72) (w 0x166c2d185151026 0x13d436485fb0a32 0x1894050867f06d2 0x27a4312813d0566)))) (q (q (q (w 0x149c17482eb05e6 0xca4192867d01e6 0x3ce02d867f0646 0x1df209ec3691059) (w 0x4c06b86bb067e 0xc442c7853f0a0a 0x29c05682c30a4e 0xba41b1835d06b6)) (q (w 0x189409789e9077a 0x3cc364859b027a 0x19ec02d8059017e 0x16607388f50cfe) (w 0xc343be833f1169 0x2b4053860f061e 0x27cc340405b86ba 0x19742828565093e))) (q (q (w 0x16c06480d901ae 0x183c187830d0cfe 0x2b405389230ca6 0x2414498405b86ba) (w 0x1aec3598677043e 0x248c329867f00b6 0x19aa02dc35d0132 0x2fe13e82bf0372)) (q (w 0x3ce33581b908d1 0xafe27787b1085a 0x864208823b01e5 0xc40e882ed0b1a) (w 0x1fac12987d30712 0x99c05f865d01b2 0x157436485a3057e 0x15d42fe85170bf2))))) (q (q (q (q (w 0xb1c2e740318a3a 0x13c282858d0aca 0x3643f58389071a 0x2fe36485a30c1e) (w 0xfb451c85890025 0x11ac2fa83f307ea 0x1e2c33588910372 0x1af417480bf0cba)) (q (w 0x1a044a68125077a 0x17f42d185170062 0x26405380ad0d92 0xd741ad805b0ca6) (w 0x183c33f85411246 0x202428b86ce8027 0xc60dc867f0bfa 0x17d411881fd0a25))) (q (q (w 0xc418685831012 0x43c33f836706ca 0xc6098866b0372 0xef202dc72b0cb9) (w 0x183c00983630062 0xb3406487288027 0x17e43be85f50ba6 0x209431c40318bf6)) (q (w 0xe2c01880bf873a 0x19fc52d86528063 0x197406c877c81e7 0x6e401880f2859b) (w 0x9a018c38b059a 0x6407c827d12be 0xe9411d87b10f16 0x6f409140198752)))) (q (q (q (w 0x168c490894d0c92 0x19ac05f86810d92 0xe2c166860f0062 0x7440648ac68063) (w 0x2bc10f87950efa 0x6431c86530f42 0xb3401888910226 0x4e30780130716)) (q (w 0xc54324878103f5 0x12dc329821f0352 0x1e84091827b14a2 0x168c2cd838b0032) (w 0x1bc42fd85150d92 0x1a042fe85170bf2 0xca433e8323072e 0x23d407380590026))) (q (q (w 0x99c37b40318cf6 0x20242fa80f3043e 0x183c33588910372 0x18e408987f4817f) (w 0x2fc00c80310ca6 0x19f430786c90a32 0x39c02c80130652 0x1e5a018c67b11ea)) (q (w 0x64079c653015e 0x18e4066860f0226 0x19f401880bf073a 0x39c02c80130652) (w 0x23200cc67b11ea 0xfc07480ed0402 0x13c282857d0a4a 0xb040898573001a))))))) (q (q (q (q (q (q (w 0xc941ce86e70c72 0x197406c838b0656 0x1e52018c6c90a56 0x87c24980af03a2) (w 0x1ec415184b70ca6 0x99c13683970cd6 0x1a04435880d0c72 0x6432e80d90062)) (q (w 0xc8c307838b0752 0x189400983290cfa 0x19ec47a80e700b2 0x248452886488033) (w 0x1922018c5731122 0x26dc0d381610e26 0x1eec33b884f0cf2 0xc405783590ca6))) (q (q (w 0xef41b687cd077e 0x19f4191867f024a 0x16431280130652 0x36400c867b01ce) (w 0x16ec2fd85b30cba 0x21aa018c8f50bf2 0xc431c803f8722 0x4c194867d0d02)) (q (w 0x23d407380590c4a 0xafa018c65d0cf6 0x19dc186871302fe 0x12941f983ed0aca) (w 0x192400085050bb6 0x3402783570ca6 0x44c2b988ad1242 0xcac19283290c1e)))) (q (q (q (w 0x1ab436485190cba 0x135c2fe85170bf6 0x3a61d086bc817f 0x2fc31c8125077a) (w 0x1894009867f0062 0x19ec47a80e700b2 0x6e452d40318032 0x1e84307866b1122)) (q (w 0x40c51a80bd0ca6 0x3a413f804d096e 0x4941de836d0d7a 0xca433e83230cfe) (w 0x27dc004404d8026 0x7ac32485ad126e 0x1e5c05786531242 0x334307811309ea))) (q (q (w 0x64018804d0c72 0x189400983290cfa 0x16407388f50cf6 0xf2435886768027) (w 0x6651a8777092e 0x64133828315b5 0x23d433f867b112e 0xb2411487468033)) (q (w 0x19f415a80190ca6 0x27fc1af832306fa 0x145437880c9027a 0x17e43cb859b0d5a) (w 0x207431c86c90bf6 0x45c1b480a10ae6 0x16430780130172 0x23d433f867b09ea))))) (q (q (q (q (w 0xf2439c842a8027 0x43c522401989ea 0x168c08688b70fd6 0xca406c85190b36) (w 0x13627a88f08063 0xb14176841305c9 0x95455e802d0676 0x248c1b087eb0712)) (q (w 0x166c2d1855d0ba2 0x77410785610ab6 0x4e40a68653015e 0xca432e80d9009a) (w 0xf0417240598cfa 0xb419d82c505da 0x1fac1c48255157a 0x15742e8892306c2))) (q (q (w 0x15842ad859b0b46 0x36405781dd041e 0x13d43ce40bd8652 0x8f42f588a4817f) (w 0x121418c8267092e 0x146c2e985f904a2 0x39e2d285a10e02 0x8f445283ad09a9)) (q (w 0xf5c18c826707d6 0x146c2da85f904a2 0x121c2ec85d50ba2 0xb7c05f86790782) (w 0x36400980e70712 0x4e405e86530652 0x6f415040bf8cba 0x3a650187c881cf)))) (q (q (q (w 0x4643cb40f98756 0x48e31280a1022f 0x8f411f83190cd6 0x39c1438680834f) (w 0xc4364831909f6 0x69c10c80f90132 0x2f432980bf03a2 0x197406c80130272)) (q (w 0xc6205ec6770cf6 0xc42fc83af0546 0x242413385d70ba2 0x2fe32e80d90ee2) (w 0x4c05f849712d1 0x2f40fb8653015e 0x16633e8059079a 0xc6427d86eb0d01))) (q (q (w 0x167c3ca810f0716 0x194c05781dd0b32 0x16405ec21f034e 0x197406c80130cf6) (w 0xf6c26a40598cfa 0x4c36480310756 0x164324867d0cba 0x21dc1d488f88063)) (q (w 0x13ec34082870546 0x166009867b0632 0x18940e888b3147d 0x174c04c80a10432) (w 0xca400985fb0062 0x1a0202cc0590cfa 0xc6427d85eb1512 0x2bc05f8031092e)))))) (q (q (q (q (q (w 0x4c33d80590ca6 0x19ec33e80bd0cfa 0xc632e80d90026 0x29a446483a90549) (w 0x13ec34084a9050e 0x166009867b0632 0x12a414388c90549 0x6f40e38930817b)) (q (w 0x1382073c2b7017f 0x1a0413980f98722 0x1ea431c852f03a2 0xeb409587b90b32) (w 0x194c073810f0752 0x364009823d0482 0xc402c821f0cba 0x7de534868081cf))) (q (q (w 0x7ee14a888904ce 0x1dd4329823f0c49 0xe7431c42018f72 0x22240fd826b0d02) (w 0x8042968575052a 0xe7453441fb843e 0xa4c2aa82670d02 0x158c5118a910af2)) (q (w 0x18e411f865309e6 0x7ec08c81150c4a 0x4c27a80e70cd6 0x16410f865d01b2) (w 0x17ac05e40e78062 0x4ac54240bd8952 0x74412584e083f7 0x197406c855d0e36)))) (q (q (q (w 0x2b4212ac6390722 0x112c12a81110a5e 0x2e405e868103f6 0x7ee07380310026) (w 0xade09886e1134d 0x7ec27d80bd0d01 0x4c33d82b70c4a 0x189205ec0e70062)) (q (w 0x43c09281fb8eea 0x203431c838b077a 0x1b04340826d007e 0x13cc25484c91406) (w 0x3640098969080e 0xc6407380310cba 0x178a01fc0bd0cd6 0x1dd4329852d0aea))) (q (q (w 0x2ae2145c1190516 0x137c0b0842d0df6 0x17e42ae86f104a6 0x125c254868104da) (w 0xc64018865d01b2 0x4c01f80bd0cd6 0x99c13681f6856f 0x28fc1d286250516)) (q (w 0x19ec01f82b709a6 0xc432e80d90026 0x2f4335831901ce 0x13541ba81228063) (w 0x2f418c866b0062 0x4c32e80d901ce 0xfe08c87748063 0x6a44b2806d0c71))))) (q (q (q (w 0xa4c0878891022a 0x133c10f82010956 0xfc312837509aa 0x2f614686c10af2) (w 0x22440d4896500d9 0x87c25582950526 0xdd409284d5099e 0x24fc324406d851a)) (q (w 0x189408c8a7501cf 0x324066863900da 0x13cc2bc84f5017a 0x9ec05f82a480db) (w 0xc440986390256 0x2f44e98624817b 0x5ac32440bf8026 0x74450c825d0247))) (q (q (w 0x194c05787951446 0xdd426a821f047e 0x1f3a0fbc4f30ac6 0x97c32981d1044a) (w 0x189401f80c9112e 0x19ac036826703ee 0x13cc3608563017e 0x16433d80310026)) (w 0xdb 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(9,16644964575),(12,8966176092743833968815),(13,1094477526137757831),(24,16107954362),(28,1094478076094898315),(31,157234525061145),(38,14966710438),(44,133606770729089),(45,6862765291909606015005),(47,1117014766332076160),(54,1094506666417504479),(60,5131996864511053262767691108917393),(61,134700644655253),(65,103366643605651),(66,8966153571994233585811),(69,116010826260627),(71,534845714274322056791045767302),(75,134702188167317),(85,213858702778378),(94,1288161449790152729),(95,1288161450394378433),(96,102266795638811),(112,12483526811),(113,3449175),(115,130854434324526),(116,9187559539076260044984),(120,67103352702712924521808008),(121,100064148324378),(124,1032515441575166157704640307226),(125,8117418660733243310228),(136,10470228001),(139,576496488176361494),(142,9335174030109896605879),(143,139104396075234),(144,122056328028305),(145,12550758446),(147,999913480177057945),(155,27112407080),(158,188024609194009),(159,38690238179429178918953002),(161,3800263492205931544586),(164,1080995317913796655),(167,1071983716652630151),(169,71939609680754869359984774),(171,819751900950118534),(178,32340684347767820887670790),(207,136352328237113),(208,170436516577318),(211,136901614297114),(217,4237642504136466491769222900821201007961079848),(221,4132304886632685043728),(242,4206100871776380977170),(243,34456525915544701768908806),(247,134156727574675),(250,8929070911221920907410),(251,75264192596192148296245376),(253,157240363581466),(255,1396242889823281208),(282,12953436321),(283,4427475312559356444696),(298,126039482650200215494041643),(312,1085489570752233625),(324,16980123805),(333,1414163272303001629),(335,136905371951218),(340,869295894964731965),(341,842273747645841542),(359,1071984270166999257),(361,1135044011537080521),(365,8892402597006006100102),(369,190222692925451),(381,14832722058),(382,1071985919098724522),(387,8892402621749917253808),(396,1572993),(398,1121528814340046993),(406,136902151168160),(409,9150666051479267631279),(412,921139219441970303187357696050),(416,14564352146),(418,133605831123122),(424,9150670558927857172656),(426,623996742129862807912986591380),(439,136903761952921),(443,1121502421899804825),(444,5111781311528574055189794104475704),(449,1032480683002443316612723081298),(457,139104395731118),(463,11142698173774585741350),(481,7504798598752878648182125481050152),(482,222109000056931),(489,106114617442461),(498,1089998668676251814),(507,4427691511731091611700),(508,4722848401019082522671),(509,9187564047074940698824),(517,15772401710),(532,1090000867967975594),(539,4132561623149539917864),(540,4575283480918569156648),(547,1139532766012219537),(549,1135009371148976170),(550,139102986543292),(553,126035239624317294332043293),(567,139104932995265),(568,75264561580639609889218736),(570,1139543212648104124),(571,4243016880121228558365),(573,16174817441),(581,9187573052623585460403),(592,73450729886136376067539078),(593,297140974715081595626671513649),(595,139104933011676),(598,16980533461),(601,139100771532939),(610,6936818045462168944774),(624,1032515441575166157706788044826),(627,134706416558269),(633,3539072),(642,213856219643910),(643,13651153631026661179442),(644,216055242899462),(645,218254266155014),(646,26038665256),(647,222652312666118),(648,195164521971718),(649,27447951400),(650,3449143),(651,3481969),(652,3514655),(653,3547451),(654,3383424),(655,2269453),(657,207175479537516550),(662,3383583),(665,1004405532986228875),(666,2351232),(667,26374209576),(668,1085498367919128721),(669,26911080488),(670,27179474962),(671,3187015),(672,2809984),(675,1004422026868785336),(678,3383599),(679,3481903),(680,3547439),(681,9335174029561080512725),(682,11806479192865622130736),(684,12953329711),(686,3416379),(689,3547447),(690,213310893555784),(692,38385170492571267276562905856058064922),(693,2580767),(696,563016481593065532),(697,102263171579926),(699,11843386222601269084216),(700,3547457),(703,218258695880776),(704,6752314572079763898519),(705,224306009833544),(706,222659225526348),(707,1765467133854670854),(709,921139219441970303187357958226),(712,1076481271449346208),(714,38690238458685341567229974),(716,252231819058216986),(717,3514711),(721,3514715),(723,134156727894228),(724,1414199006430904349),(725,7627097171416228316220263823319101),(728,234210822807805970),(729,3449191),(730,3481959),(731,9187564043226314096814),(733,3416427),(734,3481963),(738,60150082105389207237457291260216033320),(739,37783396497502685851615297),(741,85770497163286),(742,3022976),(743,563012083009781840),(744,3416435),(745,3449203),(751,126455515504777),(753,792351447360810974627047637024),(754,7084252354570109820987),(756,96718788228419618752167965),(759,1666395091227172914),(762,576496490458251296),(763,864770297587572761),(764,3408000),(765,3440768),(766,3473536),(767,842274297670213779),(768,188032729415702),(771,1080969473349263407),(779,85772108693537),(783,12215058455),(790,96718788480624495413166097),(805,1080943079768596527),(806,9150639005139001606187),(818,9335169527061703123170),(833,76472675203001665288863776),(835,133605830647955),(838,10201079841),(845,76171514204273410609610896),(846,138555110064257),(847,14832836817),(848,126453501706287),(849,2629919),(851,8486340029205837258813),(852,157234122457110),(853,102816283074587),(855,1094503917638443206),(856,13872496542763753201752),(857,576527280542253112),(858,378344154973241384),(859,4722884455657577693222),(860,576527279736946744),(861,544999334170386520),(862,14564294809),(864,3547423),(865,129205167055014),(866,11142297321521979711530),(867,11806425149669892284448),(868,3506304),(869,2547840),(870,8855301932278463569979),(872,1094477524124123270),(873,549710666226090511218712379526),(874,13577348635934796931113),(875,16174768303),(876,16175161519),(877,16980541611),(878,1071986469458690257),(881,12953518240),(882,1121530461929537689),(883,16980353224),(885,139102986444960),(886,139101174358176),(887,1040432131183337622),(888,3416445),(889,1139547611231617208),(890,1139516821147631770),(893,1094504467595583658),(895,1062978719843737770),(896,3416411),(897,2842967),(898,9335174030110299455672),(899,139104395960529),(900,1139547611231748312),(901,111225898279994892218802223),(902,139104395731104),(903,12953518233),(904,12953510041),(905,127005875364010),(906,1134992872366907451),(907,213858971246598),(908,130857655943357),(911,130853629116465),(913,5050894460773731803735194545209366),(914,16040878255),(915,234209172063862790),(918,1071953480082595975),(919,1071985919098314891),(920,1071952929722081323),(921,940890953706573412557417971755),(922,623997044361407791259945992392),(923,1914089222441812010),(924,15973458095),(925,11585073225236054728730),(926,1288131758478589974),(927,1121518366965891229),(929,1085498367650988208),(930,138546586230899),(932,1139544860908855483),(933,14020088508102268911676),(934,13577366650333239574576),(935,74962293218737005958660296),(936,16711885004),(937,623997044361407791259610415304),(938,13872528070710124806169),(939,9187577558973267247304),(940,12550815898),(942,9150454358654328242328),(943,16174973137),(944,1094477526070509718),(945,122060287877280),(947,1094477526070542490),(948,106115422830746),(949,122060556279968),(951,9335169527061367455961),(953,133605831188693),(954,157232310468633),(955,1094498968359362743),(956,999920077314203793),(957,563016481593032760),(961,4464585000429071990836),(962,16980541660),(963,1080985970856861853),(964,13356005721448725102666),(966,190221686226973),(967,16174948526),(968,1288061931168702486),(970,576491542320398358),(971,70370891874326),(972,1396217593001820182),(973,70372703862806),(974,130857656139978),(975,576529479565672540),(977,9187564047074940698841),(979,999917878022185105),(981,576493191252230170),(982,116011027546259),(983,106113609965617),(984,106115490046105),(985,1950088878576943126),(986,1035929081647349934),(987,16175161566),(988,157233854021658),(989,13208413754460270772294),(990,138554572284025),(991,15772475614),(992,1094503917638443208),(993,1071984270166999240),(994,1121530463808970968),(995,190232424317043),(997,190221686227003),(999,170428060852274),(1000,1071986469458690252),(1001,576493741612089370),(1002,563012083009585200),(1003,139104530301141),(1004,106114683740217),(1006,85771571175457),(1008,16913399937),(1010,1139547609419653304),(1011,75264561495060220040683704),(1012,4464621008333423632416),(1014,576496490458316832),(1016,16174686352),(1017,846779546028187787),(1018,157233854021661),(1019,16175128798),(1020,9335142478522279706799),(1022,1121529914053157077),(1023,106114684551325),(1025,1040432681274515591),(1026,1085489570752209041),(1027,122059549286545),(1028,576496490189815840),(1029,6490886100053603915788347133886496),(1033,19193372697),(1034,9335174030111239037116),(1035,8597223194669492920498),(1036,136905372786896),(1037,1139540462862344379),(1039,544998783004655641),(1040,1139516821147631786),(1041,106115489857593),(1043,70376462450714),(1045,1544798451580813394),(1047,157231907807249),(1048,16174817457),(1050,105563586494497),(1051,132504104689824),(1053,1139547609688015048),(1055,562985691509030944),(1056,190223900885021),(1057,103366642786331),(1058,66498742345056558871937164),(1059,9335169527061300281544),(1060,4575296993366718709800),(1061,114852675792886373922201692),(1062,1139543212648112304),(1063,76171477315286115515269330),(1064,1094504467595583709),(1065,132506654998729),(1066,138548934615101),(1067,1630361895557636173),(1068,134700376170642),(1070,133606435250378),(1071,1071983720075436198),(1072,3910943956098701656074),(1073,8781713157805590683851),(1074,8929066404873044705419),(1075,102815746990219),(1078,14161502355),(1079,106115489947808),(1081,1071985919098699963),(1082,1094477526137757862),(1083,1121502422705299632),(1084,936852638154358929),(1085,8781695141208057626798),(1086,1139544862318362829),(1087,999917878022512687),(1088,9298280542513307295960),(1089,76171514204273961841959128),(1090,9298280542513911234761),(1091,1121523865061171353),(1092,96718788498638895130804256),(1093,139103993299131),(1094,1089974476467519658),(1095,1094478076094898346),(1096,12886081569),(1097,576524531696156754),(1098,1288061932712206361),(1099,1094478076094898330),(1101,106115422945455),(1102,139104597401793),(1103,1085496717779533969),(1104,616566079210716153310124294297),(1105,1842034374364004401),(1108,106115422748817),(1109,9187573051525080752340),(1110,157234122645536),(1111,1085498366040219808),(1112,1094477525197996179),(1115,188024206589974),(1116,188024206590022),(1117,8965964399368870273158),(1118,190770770919446),(1121,1139547609822265504),(1122,576493741612023834),(1123,132504104665248),(1124,139104597016753),(1125,138554908754137),(1127,1558296054108479517),(1128,74055672631994578025996458),(1129,16174686255),(1130,1094503917571096746),(1132,130853696299051),(1133,1747463180235776040),(1134,16107184249),(1135,11806479223652350337056),(1136,114859759342597481028821024),(1137,1747432393037717551),(1138,14832697501),(1139,96718788228419618550841369),(1140,1819489987075645487),(1142,133605831155925),(1144,15973343398),(1145,1058470172212674698),(1146,16644964481),(1147,8117414157133615882380),(1149,103366643761299),(1150,1135012669683630113),(1151,1139547061341700271),(1152,8966135548799832473746),(1153,132502963740842),(1154,1040432681274695830),(1155,765696606766293043),(1157,1878064824006098994),(1158,576487143736950822),(1159,11437499272096421175334),(1160,132504104689848),(1162,1099011914909302966),(1163,72846562281881120793821344),(1164,13651113095330943262770),(1166,1139547611231699156),(1167,139104597401787),(1168,1179695),(1169,188022394601527),(1170,12483526683),(1171,1080966175620202523),(1172,138548129792047),(1173,132506923581615),(1174,8781708649255543324826),(1175,1071957328373563527),(1176,1425552),(1177,105560699969583),(1178,1139547061408858300),(1180,1135043461848514738),(1181,129205167063215),(1182,1085464278964977830),(1183,130854434496666),(1184,1071983720075149446),(1185,8966189605742276296870),(1186,1139543759182545066),(1187,14832787602),(1188,1139539913509429435),(1189,139103993348271),(1190,190225981612114),(1191,1058470169796796554),(1193,138555110080629),(1194,4722929496602325114972),(1195,8486322008206566809616),(1196,16175194339),(1197,10201784459),(1198,1139547611231781052),(1200,122060555944025),(1201,103366643802266),(1202,14228791441),(1203,1071953480082710663),(1205,9298280542513844240568),(1206,13577348635934797389872),(1207,111225640025577860217970735),(1208,1139516821147680944),(1209,16175128777),(1214,11142090152090762821673),(1216,116562394153159),(1217,112163810771143),(1218,6863017556168821358738),(1219,1121502422638190768),(1221,1121502422369714342),(1222,130854837149866),(1223,1116994972370542650),(1225,1049465171041706154),(1226,131955691233424),(1227,132507124957359),(1228,15503966383),(1229,139101174431919),(1230,15772401839),(1231,102814874558598),(1232,129204428857483),(1233,1085489569477165209),(1234,16174948399),(1237,9150688559029829476539),(1238,76473708774670279739097240),(1239,13208386729564038815782),(1240,9150454358654328373400),(1241,16175055023),(1242,14027415690),(1243,13356577748428912345130),(1244,74962293218737002804281519),(1245,747746613439941906456316862506),(1246,75264635363083714307678375),(1247,8855473083357954695207),(1248,75264635363083714307678358),(1249,1071962825998852256),(1250,9298276032309361516649),(1251,134156727894237),(1253,14462490573459618586630),(1254,1121530463808970936),(1255,1067474068704567444),(1256,16174817437),(1258,990906280922316953),(1259,1121528811319943351),(1260,122607359090854),(1261,9298276039463032807607),(1262,139104395952285),(1263,1139547061408899260),(1264,563016481592549401),(1265,8191313738812502548620),(1266,132507124990160),(1267,999920077515530287),(1269,792320315381066004991593152541),(1270,914334090999971996),(1271,73148720008337135053914268),(1272,7626800101776549144912080545464376),(1274,842273747041968275),(1276,130854434496678),(1277,1004403334030155911),(1278,1094477526070108243),(1279,1540297600731914262),(1280,1139532212162674826),(1281,136903225057464),(1282,9298262511619103187123),(1283,8781690634857772146863),(1284,1992482572432706953222),(1285,1040432681274720431),(1286,7121285486749288890539),(1287,1135044011537268920),(1288,7626495532557135621407211329585192),(1289,11437499272096421175318),(1292,126456051392551),(1294,1139547611231748280),(1295,136349106503727),(1297,170428060852262),(1298,747731501535123798469728419846),(1301,11437247068317056942099),(1302,109412398870107956040917039),(1303,102266796662923),(1305,869298093920878737),(1306,1099011913835569335),(1307,56825417187140971892138077),(1308,1842040971433844776),(1309,91284894117785883143168038),(1311,136905573728409),(1312,576529479565672508),(1315,999917875270754449),(1316,1085496715363197073),(1317,133605830836370),(1318,7708172342585058639872488351555610),(1319,1121529914053157073),(1321,96768768688167),(1323,999917878760439953),(1324,120960239009881),(1325,544971292731113504),(1327,990910679505698961),(1328,76473745672676868380369041),(1329,1121528813266370720),(1331,122060555886737),(1332,1139547611231649980),(1333,4722884429816101527578),(1334,13872496542763753201720),(1335,4612194960923368480800),(1336,28590456766482),(1338,508942496047685664),(1340,576519582752784426),(1341,292762566370123794),(1342,1121518367771558048),(1343,101167352037399),(1344,139103053684881),(1345,9187564038278176047261),(1347,139101174235281),(1350,9150404801458388541468),(1351,15906332826),(1352,15972311079),(1354,66497856896835771717288075),(1357,27179474971),(1358,9298262516566905512115),(1360,139104395952315),(1361,131951865233435),(1363,837755301188075542),(1364,806214706070511642),(1365,562985691509022752),(1366,1121528813870317752),(1367,10470252679),(1368,1058470172212813978),(1370,623997043402050974995499638963),(1372,131957099831405),(1373,136351656190009),(1375,1085498367650832544),(1376,1062978719844131005),(1377,132504104607791),(1378,139104463233217),(1380,12953460783),(1383,106115422945440),(1384,1288131758479573024),(1386,1277979),(1388,138554573144173),(1390,138550948364315),(1392,9298212957725321977899),(1393,4722911480553876947000),(1395,534850550051387489403358281862)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573735,get4 s2573735 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573735 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x206a100c54709a9 0x5f40c182a50752 0x9f4100823d111a 0x80618c84fb0d02) (w 0x34c15c81b90a45 0xd84363829901ae 0xa2e0508119007e 0xa2c312828103ed)) (q (w 0x13cc3608579043e 0x7de33b86c90b36 0xdd445b80a10c49 0x1f4433c42b786c6) (w 0x189409283c1139e 0x1f1c24082b106a6 0x125c25a828b1102 0x1354267821f03ee))) (q (q (w 0x166c05f866b056e 0x15e436087010ba2 0x80427985f90d92 0x1b433e83cd0652) (w 0x4c33d84f50cee 0x4e4391406d8062 0x13d41f083e5077e 0x4e41df83e283ef)) (q (w 0x158c2e88a230902 0xad41b0859d0b2e 0x194c24b80af03ee 0x13d41ba823f099e) (w 0x7de33e8329043e 0xf8415a854106c1 0xefc449428b89ea 0xa2e33e84970516)))) (q (q (q (w 0x133c15fc541056d 0x7dc31280a10516 0x19ec33e82010652 0x7de03680310026) (w 0x194c51a81ef0681 0x194a0f7c3631246 0x124c51a81d10f2a 0x2842a081ef0646)) (q (w 0xc41ba84cd0c4a 0x7dc02c8013043e 0x19ac1bf803e83df 0x1b042dd80bf0f12) (w 0x19ec27985f912aa 0x1a04267849700b2 0xefc00981ef0e12 0x7dc03683c90cf2))) (q (q (w 0xa54355803e8403 0xa2e08c85790d82 0x17cc164c733136d 0xb363408ab90b7e) (w 0xdec16fc59b06c1 0x16ec1f38789056a 0x17e436489550272 0x8fc32980af1446)) (q (w 0xb342b182010c4a 0xefc1e484890cf2 0x1b4018867b09ea 0x133c24b8059043e) (w 0x7dc0f787090d02 0x1b2c0ff42018026 0x164009821f1142 0x8041f181ef03ee))))) (q (q (q (q (w 0x90a0f7c06d09ea 0x1641018535017e 0x292a02cc1ef03ee 0x2fe0f5877710da) (w 0x7dc10080590ca6 0x20436840598062 0x6c10c895b016a 0x20ac15b401b8912)) (q (w 0xdec49140818652 0x1b242dd859b0f12 0x194c27d89550bf2 0x1f0400d86810cf2) (w 0xefc040867d143a 0xdd41b882cf092e 0x16426a84d106c6 0x4c33d84f500da))) (q (q (w 0x2f4335401b8062 0x1e5427982250d82 0x2b3c18c40598142 0xdd431283ad00b2) (w 0x28d4329849303a2 0x4c00d84c90062 0xd0424687ac80b3 0xb2202cc03100b2)) (q (w 0x2ae42fc85bb0de2 0x1b633d868109f6 0x21d450c86c30c91 0x17ec2d983d70272) (w 0x13ec03683c90cee 0x1bcc24b84890d02 0x4c33d805909a6 0xc400d83bf07d6)))) (q (q (q (w 0x1b61b588aa80b3 0x5cc496872f11e5 0x20602c803109ea 0xc2c1c5810f0779) (w 0x2bc2e789550f2e 0x1a1c52581eb0ca6 0x29020f7c4fb0192 0x1e5a0fbc26104ce)) (q (w 0x10641de837f021e 0x25542dd830b0716 0x13ec05785f90b9e 0x1ddc045832e83ff) (w 0x7dc0b081ff0ca6 0x20433c8ab903de 0x125c255868109f6 0x16403684d30de6))) (q (q (w 0xfac01880130cf6 0x3240fd40598036 0xef412f810f024a 0x137c1c581d104ce) (w 0x134c24b8955090a 0x14642cd87c7056e 0xc2c38085d10de2 0x2ae42e785f90d92)) (q (w 0x4c33d868109f6 0xca400d83eb0062 0x1b633c80590cfa 0x20ec040c2810899) (w 0x4c045c3ff0dce 0x206a0f7c01b0062 0x25c415183a90312 0xf04449831904fa)))))) (q (q (q (q (q (w 0xc424b81ef0cee 0x19e402c867d0652 0xc6436441f780da 0xadc3a4859b03f7) (w 0x1b40fb84d3074a 0x16433e80310026 0x252415884b480db 0x7de018805900da)) (q (w 0x21cc173872f1561 0xc403684f503ee 0x7fe15f84d283ef 0x252434084fb03ee) (w 0x19f401880130cf6 0x4a0fbc06d00b2 0x7fe02c867d03fe 0x13ec0ff84971125))) (q (q (w 0x19f4194867b0d02 0x7fe0fb8059077e 0xffc0ff86e71115 0x16403681f7079a) (w 0x16600d80310026 0x1b612080bd0c49 0x18e205ec0590026 0x9fc14a81f7822a)) (q (w 0x69c32941ff84ce 0x9840e880c90f9e 0x2f433581ff04ba 0x13cc28c85150af2) (w 0x5cc10f86c90bf6 0x132c48f868109f6 0x6c02c80130cf6 0x1c2c32440bd8062)))) (q (q (q (w 0x974340816b1572 0xc433d81ff03de 0x16410f801b07d6 0x19aa0ffc579017a) (w 0x14642e481ff00da 0x1b24279851d03a2 0x16410f80130f2a 0x7bc340406d815e)) (q (w 0x1b633d806d09f6 0x13ec34086db1289 0x162c170878883df 0x428285db0aca) (w 0x18041b0833d0572 0x16ec2e8859b05c6 0x1b2444981df0e02 0xf040f787950bf2))) (q (q (w 0xb042d3867d0652 0x19dc1e58407055e 0x19ec32980af00da 0x132c10f80310972) (w 0x19e400d801300b2 0x6c40734001817a 0x87c0d388090192 0x8f433581190632)) (q (w 0x164000823f0c4a 0x13d433d80130062 0x4e0d888088003 0x17e200dca0109dd) (w 0x16619480319216 0x2234036c18912b9 0x239413840bd82fa 0x5ac4c640e79346))))) (q (q (q (q (w 0x10bc27d8a40834f 0x8320ffc49703df 0x7443ac4201832e 0x226044832e84e3) (w 0x1e9a15bc1891275 0xafe53386e706e6 0x2982009c5030025 0x4bc26984af00f2)) (q (w 0x125c21685aa80f3 0xe541fe87428583 0x232c55642c98dce 0x39e09280e6859b) (w 0x2732167c1c51205 0xd0c04442cd859a 0x1e5c2d882528113 0xb72171c5f90aba))) (q (q (w 0xb761d986e70762 0x236a172c4990f3d 0xba614b8295036a 0x23ca179c6e30631) (w 0x234444e430d8792 0x4542f4430f888a 0xc5e08a863e862b 0xc6433881150f2d)) (q (w 0xc642fc432b8c7e 0x18f408a866e8683 0x199c113865a8687 0x1e343e586348693) (w 0x190a1a6c5f90e02 0x198a1abc673022a 0x1ecc279435981b2 0xd46224835086b7)))) (q (q (q (w 0x66a1afc1dd0f55 0x15ac2d4437b8362 0x4da1bfc1dd112a 0x27c3cd438184d2) (w 0xd1e1a38100871b 0x9821cdc1250ed5 0x4941dc43a181be 0xdcc42343a9873a)) (q (w 0x1a7c18343ad86da 0xece51f80b4860f 0x101c15782d91569 0x24f21ecc1eb141e) (w 0x5f449741c18382 0xf6e27a82ab13f6 0x1d4426a84010001 0x21f1c213055a))) (q (q (w 0xfd637383e79542 0x23cc1e682cd0001 0x84c1f183f502e6 0x8d419643e383d6) (w 0x19e42f78676846b 0x17441fec67d07eb 0xfa411a84018682 0x7ac0e883e3079e)) (q (w 0x13d4155801d042a 0x6c43a6423587b6 0x6f4506819c87b7 0x84c0e382151262) (w 0x4a453e43e3930e 0x143a201c8e5100e 0xac09b848500ea 0x9d426c822f0ba2))))))) (q (q (q (q (q (q (w 0x17d440483410f2e 0x1a3c33786290232 0x1732202c319085e 0x1014233440f8632) (w 0x116c1fe44058632 0xff4499864887fb 0x103c20283410ba2 0x10160c0806687fb)) (q (w 0x74433d83fd0d01 0xf8c059800b0132 0x7ac50783eb0556 0xff611a84f70426) (w 0x202045c08b07c9 0x5ac1d040818732 0x280c1da87e7073a 0x2043a885530566))) (q (q (w 0xff427b808b08ba 0x7410a81e903d6 0x22e1558213046a 0x139417d81730851) (w 0x154c1598a03076a 0x4d21f2c75109a6 0x164417f866b1016 0x15e4214883505f2)) (q (w 0x13cc13382570506 0xac41cc844309de 0x13dc1ec831907ca 0x8d41f1808b0f7e) (w 0x7ac15580b3002e 0xb34200408b8426 0xf8c10981eb03a2 0x4d611a808b0f6e)))) (q (q (q (w 0x4d438280810ea1 0x22e10982350116 0x20d440a83750da5 0x11bc18c8797021e) (w 0x37403d81910396 0x12cc27580c90066 0xc224828102e2 0xce109808b0132)) (q (w 0x2d209ac1750381 0x232c1d941c186de 0x7a404580030397 0x8d610981eb0066) (w 0x31c236831f05b5 0x95e0878835077a 0x26412b83190b95 0xd4c43388d313ae))) (q (q (w 0x8d42698a9d140a 0x192450781710006 0x84c09a81eb0066 0x18f2019c2150116) (w 0x4d606686411232 0x174409a80cd0c75 0x4d618c83410f2e 0x7a404580030169)) (q (w 0x232424b8134846b 0x74427b858108b6 0x26740ba809903d6 0x192404582150a66) (w 0x1c4c1ec413587c6 0x22c0ba80330426 0x22c12c84b282eb 0x1b4a12bc64902ea))))) (q (q (q (q (w 0xafc03d8135021e 0x95c29984c50fe6 0x19240ba8a3f06ea 0x22c0018215046a) (w 0x1e4448407b8426 0x20406e81c1106a 0x22c00181e90966 0x4d6109810f0546)) (q (w 0x10c0e0869b0779 0x37447280ff008e 0x119434a40438006 0x10b42e885c90906) (w 0x6441df83410a3a 0x13d403180611282 0xac4063830b0642 0x2a7404b83bd076e))) (q (q (w 0x28fc1ba8497140a 0x5c41ff8043106a 0x4d450783eb07b2 0x8540f481eb03a2) (w 0xc64019808b0006 0x10e109810f0546 0x432023c17b13dd 0x27ac335406395aa)) (q (w 0x15d433d86390d02 0x18e04c80630a5a 0x2d204bc9330cf5 0x18c03d40c78e22) (w 0xf8c18c80430066 0xd4c06e8a948087 0x134c5028a9d0086 0x84c0f481eb0396)))) (q (q (q (w 0x252021c08b0006 0xd408080ff024a 0x13ba01ac0dd04c2 0xcaa04ac0430306) (w 0xfac28e85c908ce 0x1c4426a86070632 0x2d404c837500f2 0xd404a82610192)) (q (w 0x13b427784af085a 0x84c045800303d2 0xd6021803300f6 0x11c22e800109ed) (w 0x134c26a84e507fe 0xd41ce86e706e2 0xcc04581eb0086 0xd603d81930426))) (q (q (w 0x10e00184e70765 0x10c0878001076d 0xc0e58033006a 0x84c0f581e90116) (w 0x11e18c80628087 0x72c02380010f0d 0x134c50280430006 0xcc03d80030396)) (q (w 0x7ac0f482130116 0x7a40458003018e 0x10e1b587e48067 0xd412c84b30065) (w 0x5dc37f40338116 0x2645548218806b 0x18e16583f6808f 0x135203cc12900d5)))))) (q (q (q (q (q (w 0x23c203dc23f06ea 0xa9a045c14d08b6 0x135204ac1330386 0x7bc33c40b58ea2) (w 0x99c4ce867b0d02 0x125c0de899b0542 0x31e02f823d1382 0x16044c581ff1379)) (q (w 0x99c0bf899d0cf2 0x6f44cd82a10d02 0x19ec063805f047a 0x4cc19640c79262) (w 0x31e02f80c701bb 0x37434e8133150d 0x23d406340dd818e 0x37606e8930826b))) (q (q (w 0x4d406e823d1335 0x287a063c0c70fc2 0x31a06ec92909f2 0x13e433f41758726) (w 0x231a02fc05f02ef 0x17c2ac817b847a 0x192406381750d02 0x11e023879680bf)) (q (w 0x17e06389b300bd 0x207c29782550cf9 0x13e4312844b15a2 0xa9c089867f0476) (w 0xc7c1d7860f02f6 0x1a041c8865d01b2 0x14ba063c05f0c72 0x43c56884f908a6)))) (q (q (q (w 0x21dc15287b10cfe 0x31c23c842d031a 0x197427a86810722 0x31e02f89d10c72) (w 0xd4422482c909dd 0x13d4063846f050e 0x17c000883100be 0x4d411e889a80bf)) (q (w 0x37a063c00100be 0x60c49a8897010a 0x237450f408582e2 0x4d6000813482e3) (w 0x24c2019c0330435 0x4d41968133018e 0x31c4eb805e818f 0x5d656280c6826b))) (q (q (w 0x4c431c89e10c49 0x19f4063883713a2 0x5d434081350cfe 0x60c23c417580be) (w 0x72413c83af111e 0x5d406384f5106e 0x214410417b80be 0xd1449c82891356)) (q (w 0x1fdc4d989590922 0x5d40f5817b09ee 0x17e02f80c7026a 0x91c49c81250109) (w 0x60c0be847d0996 0x7ac3da8491111e 0x11f42658938810b 0x2140c68281030a))))) (q (q (q (q (w 0x17c0f584910f6a 0xd143af89b30fee 0x21627b81eb12b2 0x91c49c80810d79) (w 0x2141dd87b5099a 0x256424883450ebe 0x17c27b89b30fee 0x5fc041408583d6)) (q (w 0x5fc3b340c793ea 0x20e0418008826b 0x128209ac135112d 0x4d4343872507be) (w 0x7ac00280c7043a 0x454053810c818f 0x28ec01685490a16 0x18e4296854d06f6))) (q (q (w 0x99c149827f0aea 0x19ec335888f0362 0xf2c005840d0842 0x1c941ef864902aa) (w 0x214124805f0632 0x86410f813909ee 0x4d406481eb043a 0x7ac0638a4a8017)) (q (w 0x14ba005c00b09ee 0x1a0408a810d01f2 0x99c18c866b0c72 0x7ac13f87590192) (w 0x2c04c805f0502 0x19ac08b8624810b 0x32404c805f0632 0xe404180b3112e)))) (q (q (q (w 0x85a005c00b010a 0x44c30640338066 0x123a041c7dd0c6e 0x11ec18c40858952) (w 0x45e27e888881f3 0xd20aac5010c59 0x13e42ca4035856e 0x2f60c280bc82eb)) (q (w 0x25520bdc3750759 0x140c2f1419189f6 0x72e3de83788383 0x2b8a0f4c3190699) (w 0x13e417241ff89fe 0x72e25c81ca8427 0x288a10bc2b506c1 0x13fc30a421b9522))) (q (q (w 0x270a11ac70d0c32 0x5cc479423b837a 0x13d41d78478847b 0xc345178938848f) (w 0xccc0b780351296 0x98212ac3c91256 0x95e27a88f30e5e 0x199a07dc0fb01f9)) (q (w 0x197212cc6210466 0x5bc18642a381b2 0xc2417f842282df 0x2aac34042ab89ea) (w 0x13d44cb42b78cba 0x248402686488593 0xb361c686248597 0xb6e15281bd1261)))))))) (q (q (q (q (q (q (q (w 0x193a172c1f903cd 0x89c34b42f98692 0x12da17fc6550ce2 0xb3432e43098696) (w 0xc361138116859b 0x1cb2166c2cd0ca5 0x9dc334432b89ea 0x108a196c7150c6a)) (q (w 0xeec27a83bd10c6 0xd2622c86488667 0x14321a5c9230ca5 0xa5c14a815b11c2) (w 0x1cfc18d8402852f 0xd4611f8a3e869b 0xc64335805b0c71 0xd862ac831880b7))) (q (q (w 0xe641ca83ff0565 0xde64ae867c86df 0x8d21c6c1310dd5 0x11244f24235950e) (w 0xe4e00083a709ea 0xe5631c826b0cd5 0x13bc1d6c4490001 0x87c02343b38726)) (q (w 0x241c08a83150ca6 0x1f4c0b086390cfa 0x13cc2bc865d118a 0x99c492831901c2) (w 0x11e2070c66b0766 0x13bc3eb81850ebe 0x13d40708001075a 0x58c46240e18726)))) (q (q (q (w 0xeb624b86ba862b 0xe340c4c1891361 0x12a41c984ef00be 0x1e14070828701c2) (w 0x8a433f43b38726 0x444312846f08ee 0x432e867d0ca6 0xecc070805f0c72)) (q (w 0x284c3ec873a8767 0x14c428a852f0aba 0x3841c9838c877f 0x277400040e18766) (w 0x1822070c0e10726 0xaca1c6c6510236 0x16433e43b38606 0x974244825680b3))) (q (q (w 0x3841c983e684af 0x17c18c805881c3 0x60c12e81d1092e 0xe4e3c2828109de) (w 0x1b6c0e8849700b1 0x209c064826104be 0x1661c582810cfa 0xca441388430061)) (q (w 0xc6402c839287b3 0x60c00d405980be 0x223c01c8897018e 0x384140805909ee) (w 0x18cc02f86368037 0x19ea01cc2290466 0x1a3433540598362 0xa0611f8802818f))))) (q (q (q (q (w 0xe4e0c58181111d 0xca445b8703119d 0xe601c861c87bf 0x9821f1c47f1109) (w 0x2a451543e590de 0xbac17a84148153 0x57c0ac83d685d7 0x15d4102855482b3)) (q (w 0x58c28e83f9121a 0xf0432f415f84da 0x115c4a142058cc2 0x19c408d861487cf) (w 0xff6073860287ef 0x1012200c4551371 0x464317440582fa 0x134c1a982b2881f))) (q (q (w 0x166c1ae43539406 0x45c35186a88823 0xda42bb86c68827 0x38415f44158466) (w 0x1acc19d84dc857f 0xa4c51c8583093e 0xfcc28e85ed0aea 0xfce28e85c908ce)) (q (w 0x8b411884bf0365 0x105e2d187c68367 0x135c32184ff0d92 0x6360c684248837) (w 0x58c362853d0789 0xf140d68a70878b 0x6e433741ad945a 0x116c50343c58c26)))) (q (q (q (w 0x43402887168843 0x259402489e28847 0x1261ce80e10772 0x10961db87790ea1) (w 0x2022214c2671045 0xee2117c1ab045e 0xbd421c442b922e 0x10e6426847485eb)) (q (w 0x10f60b5801b1289 0x49a1cdc39d0735 0xda434141278262 0x17c33544438466) (w 0x17c04586468893 0x76419384868897 0x17042e185050afe 0x574230843b1092))) (q (q (w 0x2434163802f0022 0x17442fe85b5135e 0xf0453c82ef0bf2 0x7660e88a0a82bb) (w 0xb1e253836f0e11 0x20fa177c39d076d 0xf2a193c1b90236 0xb1c2548915113a)) (q (w 0xb3c324436f80be 0xf9e1f3867c859f 0x6b209fc163027d 0x16f40ee81d303b6) (w 0x13cc2fe813f0aa2 0x29a40448084827f 0x6b609882448113 0x1c940b587690112)))))) (q (q (q (q (q (w 0x9f415282a100be 0x2512044c1bd034e 0x22602f808902d6 0xb7415a88bd0709) (w 0xe2c0648aaf004a 0xb742cd8216834f 0x1424280250bae 0x69c37a81f503a2)) (q (w 0x4ac099861f0652 0x24d415084cb0482 0x21bc0be84971036 0x19f44a286db0306) (w 0x26c2012c27d00be 0x17c36d817d0952 0x5c43cb418384fa 0xf2a0d3c61f0952))) (q (q (w 0x69c4d68085058e 0x17c32481330762 0x12b419780890192 0x60c3b4827d11f6) (w 0x2f43ae4089804a 0x2f613e805f054a 0x17c40d8a690311 0x43c044418984fa)) (q (w 0x22601280bd0312 0x3bc04489ed061d 0x1da412e80bd0312 0x96012827d0306) (w 0x1b9c35e82d701e1 0x23ec55780b7024e 0xf94375886f073a 0x38413e805f0262)))) (q (q (q (w 0x91448840818102 0x17c040802508de 0x2060b1865c804b 0x22618c80250cf2) (w 0x2243f088370631 0x2de0bb86808113 0xd8433c80890101 0x22656183188103)) (q (w 0x2f632c84f90cad 0x7ca077c0890fc1 0x1b618c805f00da 0x3c618c813302e1) (w 0x1b407880530469 0x9407780890632 0xdba036c0ef0632 0x22653483b1004a))) (q (q (w 0x1b418c85590549 0xc6414387e080db 0x9e40f940ef80da 0xc6402f829f08fe) (w 0x2f2077c0ef00da 0x2da05ec31900be 0x1b418c828701de 0x1b143d7890e80db)) (q (w 0x15bc2b6854f0a2a 0x50418c81dd049e 0x3bc49c867c81df 0xf2c0368081017a) (w 0x3bc32940bd87a2 0x20402f80bd053e 0x197418c829d04ce 0x9e407c8319054e))))) (q (q (q (q (w 0x16dc35040818632 0x17c14f847f079e 0x3740c980810632 0xc6409988788103) (w 0xa92040c081063e 0x724040831901f2 0x125433e40818632 0xc6443f86e6817b)) (q (w 0x139424840ef81c2 0x2b0c183847d12b2 0x28c32e83df0cfa 0x3bc1b182d9004a) (w 0x49c32986390c4a 0x1b418c805f0dce 0xe741cc838b01c2 0xc62036c0810e0e))) (q (q (w 0x1b407089a513ce 0x6b4150406d8102 0x20618c805f054a 0x2482051c1c702e1) (w 0xc642ac8319150e 0x1092036c06d0fc2 0x38409988c31502 0x3c6143831881df)) (q (w 0x2482093c3c9080d 0x3be3f0831901de 0x220c1e684410665 0x11bc3db83a5074e) (w 0x5de14f847f0632 0x1b40e4844108e1 0x60e14f847f0632 0x3bc0c1817714c5)))) (q (q (q (w 0x3be18c855900da 0x5de13781d704a1 0x10420c1c0e1016d 0x214433e41898646) (w 0xc640e68538834f 0x73418f842a835b 0x3c405182a0838f 0xc6402f80ef048a)) (q (w 0x72414384388147 0x28e03683190146 0x114422081ad01b9 0x3bc03680a30d3a) (w 0x1a7415f81708147 0x3843df40dd8146 0x2de05b806d01df 0x4c44d18409157d))) (q (q (w 0x37405b806d08a2 0x1b60c183190146 0x4c4036824105e5 0x202036c3190146) (w 0xc640368649037a 0x28e0de86488103 0x20205bc31900da 0x1972040c3190112)) (q (w 0x43c057873d077e 0x2043fc89250cfa 0x2dc152812b00be 0x194c18c806d0c92) (w 0xc64143831900be 0xc6403682ce8103 0x1f82044c0810fc2 0x5fc15240818102))))))) (q (q (q (q (q (q (w 0x192418c81c50112 0x1b604080f900da 0x13ca040c7b90a6a 0x22c433e408980da) (w 0x1b3418b85f4816f 0x37603686630ce2 0x102078c1f70cd5 0xa402e808d0a3e)) (q (w 0x3b407588e1064a 0x9dc1c888410bea 0x14742f685290aea 0x146440985f90e02) (w 0x3343cb80a70d92 0xb841c3402980da 0x19e41c880cd0052 0x17e438086810c72))) (q (q (w 0x1b4070866b01e2 0x3b417883868083 0x17e401485290e02 0xe4406682770a3a) (w 0x3c4340863900da 0x2014c0e10cd6 0x1c043e3405d863e 0x40a046c0e10682)) (q (w 0x13d40d187390302 0x1040498931019b 0x1061d78377074e 0x104075c6d91261) (w 0x1064ca87f1132a 0x14540798a230719 0x13409c806d0bf6 0x61407f80ed8192)))) (q (q (q (w 0xa40e7821f030e 0xe9c03d888709aa 0x1043af83ab075e 0x984041805a81f3) (w 0x73c0c280ed01fe 0xebc1d3824102fa 0xb5419083050352 0x16e020875f01f2)) (q (w 0x13648083dd0099 0xcbc026814f1175 0x12d40c2802911ee 0x38427a81cf02fa) (w 0xc1420383af074e 0x28fc38782d50642 0x13607c80410ebe 0x136026821f00b5))) (q (q (w 0x282c25a84890841 0x8fc40181cf057a 0x101c026805f06a2 0x3843af80f905aa) (w 0x122440b404d8082 0x125410a83e880b7 0x2b9c058832f00b6 0xeac27a8803057a)) (q (w 0x12d420382d5075e 0x8fc1a8804101c2 0x1043af807b05aa 0x13d44b389308083) (w 0x314195893080b7 0xeac1d7804d00b6 0x16c013808e80b7 0xebc02683770052))))) (q (q (q (q (w 0x9e1d58a030082 0x4e42fd85150341 0x24c403684f5034a 0x9c10f8041009a) (w 0x3ac4ca402780ba 0x1d7c093404180ba 0x133c16a80410b4e 0xb6c01440418756)) (q (w 0x11407f404d875e 0x109a01dc9b50076 0xec4228181031e 0xebc1d384f5009a) (w 0x26d44d089308077 0x13d401d81850e32 0x9fc13c80288077 0x1360b98257008b))) (q (q (w 0x17425580270075 0x2654422403b8082 0x2fc1c983cb149e 0xebc1d380290486) (w 0x11401d805d004e 0x1741d7804505b6 0xa940c388448083 0x1b45534045850a)) (q (w 0xe9c022c0450c2e 0x17c013861f075e 0x1ff41e5891480b7 0x17c02d89950956) (w 0x106020803b00ba 0xf2c1a282110595 0xec02e89950ffa 0xee01380410486)))) (q (q (q (w 0xec020c75f0001 0x90c04589308077 0xeac25a875f0eae 0xec07082d3004e) (w 0x3fc04880e480b7 0x1ce4066816d0302 0x13d44d286491326 0x23423983af074e)) (q (w 0x19f41d584cf0f8a 0x1ee02d89950076 0x1ec26582c90f1d 0x1d4a02dc05b132a) (w 0x5ac36b89950e26 0x24c407082d30756 0xec013805b0486 0x9e4437888c80b7))) (q (q (w 0x2654022407b80be 0x187c1d783a70392 0xdfc31c404580be 0x1a0431286530cba) (w 0x1ec02282a5050a 0x9c1d780e10cfa 0x17401d805b00be 0x26940668648804f)) (q (w 0xc4c1a983af074e 0xeac01384d508e6 0x135423982a70052 0x41d58027075e) (w 0x46c08c8602804f 0x43435181168077 0x116448819f0cd6 0x13c053850505d1)))))) (q (q (q (q (q (w 0x15cc136857500a2 0x183c448866b0a3a 0x9c02f86810cfe 0x14632e806d01c2) (w 0x192404981c50199 0x44c31289a50c72 0x2bc456882f008a 0x1a04329865d0546)) (q (w 0x1044ca83af074e 0x9c02886c90a32 0x106307806d01c2 0x67c335821b1011) (w 0x145432984f51122 0xebc41b806d0bf6 0x11600080270082 0x179c09e89fd0ea9))) (q (q (w 0x19f40f5828b0b3a 0x1b4050823302ea 0xe4c198835480a3 0x9fc07e810301b6) (w 0x14431280290126 0x433f866b0ebe 0xeac1d380e10d02 0x17c0208027075e)) (q (w 0x106c31f4027808a 0x36413682508083 0xe3c21a879e808b 0x1eec32f405b80da) (w 0x174013407b8cc6 0x7740cc835a804f 0x19f202ec06d06be 0x123c33e408d8df6)))) (q (q (q (w 0x246249867c811f 0xf3a062c3c90cf9 0x1b414c40cd88fe 0x396036829281b7) (w 0x1302075c06d098d 0x1b426140ed80da 0x3f6036846881f3 0x119a081c06d08c9)) (q (w 0x1b426f412780da 0x53e0f5867c827b 0x19f20b5c4ab0cf9 0x1b414a416d83da) (w 0x5d6036846a82e3 0x1e520c0c47f0799 0x1d8433e418380da 0x6b6256867c8343))) (q (q (w 0x19f20dec84f0cf9 0x1b428e41c98d5e 0x76e03686b2839f 0x17e20f5c06d0bf5) (w 0x1b436441ed80da 0x7d603685fc83e7 0x1e5a0fbc7730cf9 0x11fc169421580da)) (q (w 0x86e2d3867c842f 0x19f211ac47f0edd 0x1b4473424191da 0x93e42e867c8487) (w 0x1ada128c47f10c9 0x11fc4b5425780da 0x9de036889284df 0x277a142c7c10cf9))))) (q (q (q (q (w 0x223c33e428788fe 0xa4e480867c8517 0x293214ac06d0fa5 0x1b41fc429980da) (w 0xa7e03685f4853b 0x19f2163ca4b0cf9 0x19f2164c06d09c2 0x1b448642cb91aa)) (q (w 0xb4e03688c4859f 0x27c216ac47f1119 0x1b453542d780da 0x72e23f81ca85b3) (w 0xe0a16dc06d0d71 0x11fc33242dd80da 0xbce4ed867c85e3 0x15a2182c6870cf9))) (q (q (w 0x1b42b9430780da 0xc4e23f8734861f 0x254a18cc48b0cf9 0x1b4413432588fe) (w 0xcc63b3867c8657 0x19f2199c06d1011 0x21433e4345923a 0x6600c867c810b)) (q (w 0xba2171c06d05c5 0x1b453c42e980da 0x2e005867c86a7 0x11a1aac9c70cf9) (w 0x4d433e404780da 0x5ee23f817a826b 0x19f2018c06d0061 0x5bc33e435b894e)))) (q (q (q (w 0x3ce03680f282df 0x212a1afc06d0fd9 0x1b4166436180da 0xa5e0368296859b) (w 0x8ba1b7c06d07b1 0x1b420a422f80da 0xc56036831486ef 0x57a1bfc06d07e5)) (q (w 0x2fc33e415f80da 0xe0e23f843c817f 0x4fa0aec06d02b9 0x95433e406d80da) (w 0x136026867c827f 0x17b212ac6cd0cc5 0xa641294385839e 0x33e067839104e6))) (q (q (w 0x94e0fa83c10e6d 0x15d2139c6770cf2 0xfb44d74387839e 0x3f40318126871b) (w 0x3f61ba861e80c7 0x49e0f9859b116d 0x155a07ec0fd06c6 0x3920f1c1e30a76)) (q (w 0x3dc52f40e5870e 0x1844ea40938126 0x8e01188e50096 0x12c35e80930185) (w 0x1860e880908097 0x13ba049c129148d 0x38414183a90606 0xd601a887a8187))))))))) (q (q (q (q (q (q (q (q (w 0xd7a07bc3290061 0x6a414f4283844e 0xa0e141866a8607 0x2f21c3c38b0655) (w 0x125c030407f80fe 0x25040bc80cc80c3 0x89c0b841798012 0xb7e16f81f2871f)) (q (w 0xe461fd87a307c5 0xe4e19685e50ce9 0xc421c2c3850e95 0xc2c081431180a6) (w 0x11e10f80468733 0x196a1d2c36301d9 0x196a1d3c6630026 0x128a196c393065a))) (q (q (w 0xe141af829f067e 0x90410d433f83de 0xa6e135829a8483 0xe4e2bc871f01b5) (w 0x30c1dc80e70641 0xe74070876b057e 0xeae02681f08187 0x86c15882e70f39)) (q (w 0x115c27b82c70756 0x141f38151018a 0x26640a943ab8006 0xebe1d58457018a) (w 0xa4c1638319027d 0x1c0b7413f818a 0x54c1d78019027e 0x661d580c508ae)))) (q (q (q (w 0x5b4182807f0201 0x107c00482ab1582 0x1e7447982e705f6 0xcbc4a3834680ff) (w 0x4040928858827f 0xffc25b40ff81fe 0x23c07f81f711ca 0xdc01e818d027e)) (q (w 0x1fc003872f0f3a 0x31422b80e10052 0x6402f83ab0392 0x11140de40198f7e) (w 0x217c0468211016a 0x31422b82fd0566 0xdc01a8292806f 0xb9c00382c7065e))) (q (q (w 0xbf416582b305a2 0x1e00c80c508ae 0x115c17e89830595 0x31400382af0032) (w 0x6f42648284800f 0x640628981011e 0x132c4c2403581de 0x2f4002801f003a)) (q (w 0x260415e8285009a 0x6406283b50436 0x26040de401d806a 0x1f440d382ad003a) (w 0x6406284570dba 0xac43e8401981de 0x6606284570032 0x1c00c841f049d))))) (q (q (q (q (w 0x6640c8000800f 0x189200ec27f0515 0x46c199401f807e 0xac17240358372) (w 0x158c3dc820f1446 0x17dc31140378d82 0x67c009403b8076 0xda01ec28d0cf6)) (q (w 0x2241998057032e 0x2a6c0864037815e 0xf5416280ec807f 0xfb4075404d87de) (w 0x11e023835e80ff 0x198c06e819505a5 0x29ec167408d84aa 0x8e011804a811f))) (q (q (w 0x12e10c80990429 0x464315812107ed 0x76c0308182816b 0x316070844680c3) (w 0x230a06ec0e10751 0x17c08e40eb81c2 0x3fe070839a81df 0x1c12080ca8314c5)) (q (w 0x87c06d411d81c2 0x54e06582d2827f 0x84094802300c9 0x7c07888910166) (w 0x36415b802700be 0x38402f81fb0a32 0x23c2010c05f0cd6 0x13d401086490296)))) (q (q (q (w 0xccc118850c8043 0x8e0e7857511be 0x3da010c0210cb9 0x744070867f0e8a) (w 0x54414080b3043a 0x14440c867e81ef 0x3dc34080010c4a 0x1124010802701c2)) (q (w 0x3de27a89f880a3 0x24820b6c02102a2 0x5c0b68649080a 0x1440d08029003a) (w 0x84013805f02a2 0x32413883f4802f 0x7ac2e980c7042a 0x14602f83cb017e))) (q (q (w 0x2cc02881810479 0x720a8c0030132 0x1440a8802902e6 0x8402f80990166) (w 0x11e433d4051802e 0xb3c2a881a9073e 0xf2c0b0841d0112 0x2fc014801d0272)) (q (w 0x9c27a805f0342 0x7602880170042 0x874059c1d107e9 0x740f585d300a2) (w 0x4a40324051802e 0x61c130892101be 0x14001817d030a 0xe82032c021004e)))))) (q (q (q (q (q (w 0x248403380790316 0x14001819b02c2 0x2242a88021004e 0x1640c78246800b) (w 0x2484335806700d6 0x177c0328005004e 0x64c02f80510272 0x84001823d002e)) (q (w 0xe00b801d0302 0xc324814b01ed 0x249c04640038042 0x19c405a8316800b) (w 0x760168860802f 0x8633f82290c49 0x982028c15d04a5 0x148a02cc17d030a))) (q (q (w 0x36432d4065805e 0xb64214818280cf 0x104322406b83ba 0x17602e865c8083) (w 0x192203cc11b0c25 0x103c339408d833a 0x159429f82ba816b 0x3c008825681bf)) (q (w 0x3de0ad897c801f 0x52e31283690cfd 0x7cc28c82a30ee9 0x576033832a82a3) (w 0x4547805908f1 0x9c27a82150192 0x4d202cc1510142 0x6240304135933e)))) (q (q (q (w 0x31c02c406183e6 0x204c4e8863880b3 0x16404486c10002 0x54627a88ae80b3) (w 0x5e202cc0590c49 0x1c4c40189050162 0x16427a8393043e 0x38c45b40b1829a)) (q (w 0x64c058844a81c7 0x9c44f89310112 0x60449540b18002 0x227c30740b18162) (w 0x9c058864900a6 0x296407640b18002 0xc9433f88e5024a 0x38401380590f8e))) (q (q (w 0x7cc2f085a302db 0xe443e183eb039e 0x33407084f512e6 0xd44192416f8162) (w 0xca41e08481092e 0x5e607080590cf2 0x5bc33b81ed0ba2 0x161a058c0010162)) (q (w 0xb7c00882c50a12 0xca406b80d3024e 0xf4432980af0f72 0x5be05881f30a32) (w 0xf8c133832506dd 0x14141c588e5052e 0xb7c1b182b9077a 0x35c0698127061e))))) (q (q (q (q (w 0x2bc3dc81250652 0x19dc32987c70d02 0x38401380590cd6 0x14640e785ed0aea) (w 0x5bc05881f30b46 0xe1c1de40b18002 0x22e416f8363020a 0xca40f9859b021e)) (q (w 0x2c444f889081a7 0x5b2082c001004e 0xf844b9839107d6 0x178427a81790cee) (w 0x17440f985a3039e 0x38408280cd03da 0x9c05880d3056a 0xf8c19240d38002))) (q (q (w 0x433c88e505ba 0xd8c1de838b129a 0x168c0878329024e 0x38434081ed03e6) (w 0x194c0578105004e 0x2962058c0b101a6 0x9c0a840d391ca 0x542082c0590262)) (q (w 0x16401380b10262 0x9b419f40b18002 0x5340df89d88263 0x5460f783c4829b) (w 0x197413680d9008d 0x384335868102db 0x5e628883c682df 0x194c0c2c0af061d)))) (q (q (q (w 0x61a0b7c16f030f 0x5be0b7818780be 0xe05880030269 0x2bc10a80c9127d) (w 0x5bc27a80030ca6 0x67c01b41358052 0xc32982490cd6 0x19240b780b10052)) (q (w 0xc74000416f826a 0x4d432484f51242 0x5bc1ba83bd072e 0xa402c8125004e) (w 0x4d40828000826b 0x1bbc05d83bc826b 0xa640e8838b1416 0xb4c14a87010de2))) (q (q (w 0x1e406c826d0682 0x1640a686810c16 0x1c070810f004e 0x64c225811b0162) (w 0x21c07d40bb826a 0xc8c04881f100fa 0xef41b1830906ba 0xa408780e1004e)) (q (w 0x203ec1350162 0x9c03e88e510a6 0x7cc2cd80af0052 0x6601380190ca6) (w 0x1a0433c826d0629 0x384335865d0546 0x2ec32480b1000e 0x10fc3a740198032))))))) (q (q (q (q (q (q (w 0xdcc35e802709ea 0x12dc1aa407d80b2 0x21e07080b1072e 0x21c1de83090481) (w 0x43c07080270162 0xe2c1644087826a 0x11413683bd03a2 0x1974151868100fa)) (q (w 0x21c1e5866b0002 0xa409a810f004e 0x641a0855d0162 0xc74448401981c2) (w 0xdd41de83970002 0x16427a801900fb 0xa409a810f004e 0x214c06980608033))) (q (q (w 0x9c000867f033e 0xc32980af021e 0x2c409a80290032 0x452488908007) (w 0x4d400180870796 0x13d403e80190052 0x4d4087802700b2 0x600081050052)) (q (w 0x44ce40038fee 0x9e00089b28033 0x10aa014c099060d 0x192202cc31f0252) (w 0x87c0ec4027804e 0x14bc2ae8413008a 0x36413680290d52 0x11600087b68053)))) (q (q (q (w 0x182a030c0010f7d 0xc34340407d857e 0x19ac32e867f0ca6 0xbe43bd8668810f) (w 0x5541c040918cce 0x266282850f05d2 0xa655580290c91 0x406380e701e1)) (q (w 0x12609480488163 0x192449082bf003d 0x3640f985190116 0x2ee32e80290d02) (w 0xafc31080af13fd 0x3862c2813681a7 0x24424c827500b6 0x6dc30580d30cd2))) (q (q (w 0x296c1af80350b36 0x193c17c866303e6 0x7742cc40918cce 0x24406c8653033e) (w 0x2d2048c0030176 0x2d600083570242 0xb14008836501bd 0xe2417682df024e)) (q (w 0xcac19481f30b46 0x224405a81090023 0xf44048865d01b2 0xc33d40918cd6) (w 0x2ee0008998816b 0x1a0432480491241 0xa40458267072a 0x2242bc865d0382))))) (q (q (q (q (w 0xafc3074029816a 0xb34043803501bf 0xa40448579033e 0x1882014c66b016a) (w 0x46c078860b0242 0x21e00080290232 0x1a0200bc001002d 0x31c448826d057e)) (q (w 0x22c3248679062a 0xa404380d900c2 0x2d604880068117 0x3c403c81210c51) (w 0xee203cc0010232 0x40d6839d12ca 0x155439882d281f7 0x15e422d868104da))) (q (q (w 0x1a02082c0d90112 0x41432481b102be 0x19fc1138a230272 0x5c03c889101f6) (w 0x244078810f010e 0x2d404485630ca6 0x19ac00180290116 0x1e6287854a8053)) (q (w 0x64324408782ce 0x24600084f68117 0x192205ac0bb0c91 0x1a0205dc9a50802) (w 0xb8a07dc67b14de 0xa6c3c881f900de 0xa7c546815b0196 0x7cc28c832d06be)))) (q (q (q (w 0x54a082c0890a36 0x604178413584d6 0x294c324414d8052 0x75c0a1808e82a7) (w 0xc5414e80d501a2 0x23e34886490c9a 0xd4c006802f0a1d 0x784126824b042a)) (q (w 0x144c09b85dd0672 0x3460f585d304d2 0x431d80e70c4d 0x26c027850e81ab) (w 0x14340dd8423013a 0xd8c0494143826e 0x6d416d81558c36 0x186a0afc00107e2))) (q (q (w 0x57c0a1805300b2 0x18c411983330352 0x117c196826901ce 0x40f985190cd2) (w 0x4d40ca801c80b3 0x8c431880e70c8a 0xd7c14f822d0466 0x57e000866900b2)) (q (w 0x1a2a0b3c0af1425 0x1034228814d02be 0x23fa0a6c67f0052 0xafc302415f8052) (w 0x14c31280dd02df 0x8cc0af8649134a 0x58c2e2418984d6 0x18f431d818d8782)))))) (q (q (q (q (q (w 0x66e0008804831f 0x66c309818d0c21 0x6bc0d5818f073a 0x62419988ff0c92) (w 0x117c33f826b04d2 0xa41a085bb029a 0x78417141898cba 0x4d20c6c0cb0536)) (q (w 0x6a422a863911b2 0x63c0ca8134833b 0xa7c22f819d0c92 0x63e1af8231045a) (w 0x57c32481af07f9 0x8cc0c7839d0336 0x19740c4835f053e 0x19fc01483410b76))) (q (q (w 0x17120afc001029a 0x18c43248ae1045e 0x9a402c80e708aa 0x1a4c334845f065a) (w 0x16600083410b76 0x18c4073818d0c89 0xd7c11682330462 0xf04044851b00b2)) (q (w 0x57c334868b0d26 0x433f8029029a 0x25b417a817480b3 0xfb41168231051e) (w 0x26c03281e8829b 0x1cf41c58621013a 0x182c27682bf018a 0x7fc01a849706c6)))) (q (q (q (w 0x99c0a683a705ae 0x14640e785e10b92 0x19fc02c866303e6 0x19620680290cbe) (w 0xa7c12c81b900f9 0x14c504407d86be 0x8b411882bf0c16 0x51a04dc259044e)) (q (w 0x182c29b854501a6 0xb5c01a81b7093a 0x5404d83a70666 0x1984102838d00f6) (w 0x197c331807d00ca 0x73c2f080590cfe 0x7ac2d981f30b36 0x53431340658052))) (q (q (w 0xbba03dc2330c56 0x18ec04dc17b024a 0x53412a409d8002 0x103403d809d0136) (w 0xe74221407b8002 0x102a04ec63b0c4e 0x34e00082550d8e 0x18ac1f8864b0285)) (q (w 0xd8c53680f9018a 0xe742768683092e 0x17842ba809d01a6 0x99c0f98519039e) (w 0x276199826904d6 0x34e12a803502dd 0xe7409289610d05 0x9ac03d809d01a6))))) (q (q (q (q (w 0x1ee00081cf0b92 0xe6200ec01d0269 0x8d41dc809d885a 0xe41ce80c50252) (w 0x6e40d88603003a 0x1724315862707da 0x8c4119822d039e 0x6e40b7401d8002)) (q (w 0x78404340c58c7e 0xa6c0ca802d001a 0x7cc28c81350f22 0x312043c0890a36) (w 0xa7c00e80870136 0x19fc206807b06be 0x4032802900b2 0x13c42c283ac803b))) (q (q (w 0x4dc1ce842d0862 0x18ac313803912da 0x14c0a340398c52 0x1eec00a86050a8a) (w 0xf041c682bf0a6e 0x16cc12a86a70c7a 0xa3c01c822703d6 0x172413382330462)) (q (w 0xfb40ba407b839e 0x37418586770cf6 0x8c4147803900f6 0x99c0e785c90466) (w 0x272a01cc26904d6 0x14dc1ea807b802a 0x1b1c0db838d0782 0x954353863d07da)))) (q (q (q (w 0x18540da81428137 0x4d631580490c96 0x13c2024c0490c21 0xd8c24b83b5013a) (w 0x1241f681ff14da 0x26c1ce8135006a 0x17842e4857502ce 0x14540f98519039e)) (q (w 0x9ac13381eb0b66 0x401c833304d2 0xd8c0ff867a8093 0xe7409283b70cee) (w 0x9ac01c804901a6 0x1ec3dd40398002 0xf041c681b10a6e 0x126314862b0c4e))) (q (q (w 0x22428d818d0189 0xa7c1af8231045a 0xdb41d9823480f7 0x49407f80dd076e) (w 0x8c4024807b073a 0xa7c1c7822d0466 0x19400e803906be 0x73c2ba80590cfe)) (q (w 0x401481eb0b66 0x72c01a8154803b 0x73c2e4832d029a 0x420686990d16) (w 0x186c09080408073 0x8cc0dc80870c62 0x103401c835f053e 0x1a6433480290cfe)))))))) (q (q (q (q (q (q (w 0xe60008059003a 0x10c41618311028d 0x25b40ba85930a8a 0x8c414785130a6e) (w 0x1a640e785c9044e 0x19a413480150d26 0xbac21881028093 0xcf4162858280cb)) (q (w 0xccc0e58a6d1146 0x73c2f082690092 0xf043dd838d0cd2 0x7ac2d9868b0d26) (w 0x8c450440498d32 0xd7c1c78a75045a 0x1eec00a80650092 0xe434983c1071a))) (q (q (w 0x743458699138a 0x15d42e485b30b76 0xa40e781eb0682 0x50a00ac0590cfe) (w 0x56c0f985191556 0x15d41218117107e 0x190c073862f039e 0x117c333883f010e)) (q (w 0xbdc21b401d8002 0x45c2b8813d02b6 0x237c32e826d107e 0x15d42f6801d0932) (w 0x103422f8015039e 0x56c1158142803b 0x32c0bb82368073 0x39c08286430406)))) (q (q (q (w 0x23c0c980390c5e 0xd7c0ad85190a36 0x9b441f81f30112 0x135c01486890cce) (w 0x400e845f002a 0x89c11881e28073 0x10cc42b82128093 0x1dec07c83350f06)) (q (w 0x237c24180770092 0x15d42f085d30b76 0x73c0f5834104ee 0x126432f8661040a) (w 0xed41f583a48093 0x194a02cc00108fa 0x4f421680590176 0x17b40d482270716))) (q (q (w 0x20fc1af85710bc2 0x1241368499039e 0x54014801d0072 0x8c421a80e0803b) (w 0x3e42e388df0073 0x73c1f685750bc2 0x126432f86630d76 0x4dc2c280ec8093)) (q (w 0x284202cc68508c2 0x16421b86b10676 0xd7c116815b0bc2 0x17b409e857105ee) (w 0x19fc24c826d039e 0xcdc35a4059907e 0x1a141e08277009a 0x4f417b8059085e))))) (q (q (q (q (w 0x17b42d9815b045a 0x20fc1af85710bc2 0x9b424c81cf03d6 0xa400e867f0092) (w 0x1a0a00ac66b002a 0x199c0738259131e 0x13b200ec001073a 0x1f413384ef0582)) (q (w 0x17841ce801d06b2 0x199c32f81cf0b92 0x36456e89250052 0x37c0278098803b) (w 0x146405680a7003e 0x73c0f982150aea 0x1a0400e865d0cfe 0x79a024c16d003b))) (q (q (w 0x288c3e780d7028a 0x197c32782f90f72 0x792014c0150052 0x30410a8295014e) (w 0x9b408b830d0462 0x145446f80490052 0x7cc0f585750a32 0x7400a867f039e)) (q (w 0x14144748022802b 0x15d446f80550a7a 0x54335401d839e 0xd9c1b281b2802b) (w 0x52011c6bb14da 0x48400f4029820e 0x7cc28c80f11122 0x19ac00080150052)))) (q (q (q (w 0x88c0db80da802b 0x19e40678638803f 0x1260b586e48053 0x1bc4380855d0051) (w 0x43c083806a8053 0x17c0c38653015e 0x2bc083805c809b 0x13e0c3805f0ca6)) (q (w 0x43c08983d30c69 0xe2c492832a80b3 0x49c1b183b70126 0x192402680590c16) (w 0x194c057810f009e 0x136000818700be 0x13e33d806d0d01 0x19e202ec21f0551))) (q (q (w 0xafc498404f809e 0x194144811080cb 0x61c3298649009e 0x116c11d406580be) (w 0x1c0c3810f00ca 0x197400087f7009a 0x5641f68238800f 0x14f40bc856707ae)) (q (w 0x83c10680a903a6 0xa3433d86771432 0x7ac2d9851500be 0x196057805500ae) (w 0x4e4169805d0419 0x14540d181a502c2 0xb94106405d83d6 0xac0a08057041e)))))) (q (q (q (q (q (w 0xae3608563021a 0x19fc010814b00fd 0x71a010c67b0cee 0x164305406b8002) (w 0x1784090802080b3 0x1972036c001039e 0x103408880b900ca 0x17c0c3804d0ca6)) (q (w 0xd34036404d800e 0x43c02689210002 0x1c02f81870ca6 0x64498404d8116) (w 0x43c026845100d6 0xd340104019830e 0x73c2f0812b0242 0x402f8653000e))) (q (q (w 0x1c1e98930800f 0x249404040078256 0x8602f8653000e 0x87c106817f14a5) (w 0x13604a8a330386 0x134324804f0cb9 0x2bc0448563021e 0x13600c805f0ca6)) (q (w 0x1c02682bf0221 0xa4340404d8042 0x13432e89310dda 0x1c010810f03da) (w 0x91415340078032 0x404073805f039a 0x16200cc0010256 0x192422a81c500ba)))) (q (q (q (w 0xb3408380219242 0x4ac07380af0032 0x4003805f0ca6 0x1a40c582a48033) (w 0x2bc010831f039a 0x1c02f81870ca6 0x3ca003c019124a 0x644928007021e)) (q (w 0x41dd400780be 0x8600083b48033 0x1d8a014c001076d 0x4403404d8002) (w 0x1660008a66809f 0x48202ec0010e7d 0x407340658002 0x2e000800a80d3))) (q (q (w 0x295a035c0010805 0x41a6406d8002 0x600082ee80ef 0x192203dc7250c91) (w 0x55c324407d84a2 0x21e4a7864880ff 0x1922047c1930b6d 0x258c324409387a6)) (q (w 0x2661c18648812b 0x3c204dc2bf1241 0x52000c10f0002 0x1c3354015800e) (w 0x5a40378078813b 0x824106802d001a 0x6c40a086c5121e 0xec0278834801b))))) (q (q (q (q (w 0xb600083750ea2 0xc4a027c12900ed 0x1dc4484079842e 0x43c00380f10153) (w 0x184a056c015030a 0x43c1a1811b00ee 0x46c03b861a8173 0x18a05dc10f11fa)) (q (w 0x172403140c1885e 0x6c400981cf0442 0x12403640c58fd2 0x564068404986ea) (w 0x1a4c1e2883e8197 0x3461708418819f 0x4c2a882691375 0x34e0d8808914ea))) (q (q (w 0x171a060c1fd0181 0xfb419286811572 0x36e056865281af 0xd41e080cb053d) (w 0x183c33c83270372 0x188a01ac1f50b6a 0x5743ba838b00b2 0x1872033c00700ce)) (q (w 0x11c196826b057e 0x13c39e80d90142 0x11e04486c1000e 0x22436080db00ce) (w 0x22c01a4067802a 0x1974033866b0972 0x19ec33b8015000e 0x11e02380da806b)))) (q (w 0x1972033c1ad0689 0x11e00a809d008e 0x197406781310d01 0x1c04e8067008e) (w 0x5404583cb0972 0x248201ac67b006a 0x47809e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139102718001185),(1,1974503),(2,8855301948774091194415),(3,1581242),(5,12550856818),(6,51513710409126157980705782282666303535),(7,63229100089351),(8,544998783675744278),(9,508942495779250208),(10,2031802),(11,131954281152545),(12,14497218720),(13,16980074679),(14,37783396267782815871025158),(15,11806425149669825126432),(16,14765719760),(17,7708246691522965002630325261361217),(18,16980123835),(19,1974318),(20,14765719712),(21,1072090532207288853196399968278),(22,139104932593697),(24,63779392602162),(25,1121499123901980838),(26,1080990366888738848),(27,34456784196986082125275168),(28,309521583996843513207687946292),(29,105563317993505),(30,9150666024530427109408),(31,1824115082402201622),(32,9298276037809067155484),(33,139104932765880),(34,1974507),(35,16711393327),(36,9187307299009991942258),(37,828762948695752730),(38,14497194144),(39,16711393425),(40,307043890308155370335036063782),(44,14765203601),(45,68727262289997),(46,136903157612701),(47,1581239),(48,1925351),(49,911160140858078926698029940784),(50,10537345169),(51,139104932872306),(52,16174522521),(53,136902620717201),(54,118761484189841),(59,136899936362641),(60,623997044287575774020696154227),(61,16040878126),(62,6899902023371278147630),(63,819751900614279214),(64,3691249690),(65,105563586428961),(66,1139547610090717298),(67,1058470169796493358),(68,432),(69,1925166),(70,96768433111086),(71,9187564043226314096687),(72,238),(73,106113610784814),(74,103366643630126),(75,131954280636463),(76,139100771213358),(77,16979796015),(78,1523776),(81,12953460782),(84,1121501871070224417),(85,213858702778378),(86,1523767),(88,16174809121),(89,1666460520424038515),(90,1892398),(91,842266599142613106),(92,9187532496580391739425),(93,9298280515018267566113),(94,124258908258418),(95,124257364795506),(96,7464236255425580095622086169927728),(97,1139513520800637081),(98,34156139360236095259664416),(99,12886147105),(102,15705333875),(104,1630362445917298730),(105,279805278885238586821382062112),(106,1085493960878817304),(107,5111781310923889293554088256790593),(109,1523894),(113,231454915887126),(114,35738154893360),(116,9187559539076260044984),(117,139104932724896),(119,1139547611097399479),(120,12886179873),(121,12214075418),(123,1360118426701742121),(125,9298239912798270644256),(126,136903761772659),(142,1139547611097399480),(143,139104396075234),(145,12550758446),(155,27112407080),(159,1441253589946597408),(164,1080995317913796655),(167,102816619585650),(168,579413972138124777814206414897),(169,96768432128039),(172,1612345298024603689),(178,32340684347767820887670790),(181,136905641074802),(184,1441187618913452064),(192,15436898419),(193,30790016974870),(200,563013732679901276),(207,136352328237113),(231,413),(245,420),(249,428),(250,424),(251,124259646742642),(253,3506368),(256,11437233557518913232918),(266,2147696662),(269,134155586928754),(279,292759817054060569),(299,517972787932479526),(311,9298280541413661147251),(313,1053968764360294442),(315,63779392733266),(321,864757652935598112),(323,1139547061341356147),(335,35738154827808),(347,1135009365041209376),(351,16979796113),(359,26391433527334),(362,846779546498056307),(377,9298276030114566692978),(383,9150666030035837517881),(385,97311141625888),(402,138555109056627),(406,1135012671697158205),(408,842273747041992818),(409,35737886392352),(416,3408064),(420,16040943662),(421,188028702883922),(424,136905573720217),(425,58830449360938),(429,139104932823154),(432,14020088509751939129436),(443,36574175475913289422340121),(444,1139547610761625714),(445,11142342363015744405542),(447,2535600816102105108162437013962792),(450,563012083009683516),(458,105563585749051),(481,7504798598752878648182125481050152),(493,111225787599529898595065903),(498,869298094726185114),(523,235862156869747),(548,1499200),(643,13651153631026661179442),(645,218254266155014),(650,3449143),(651,3481969),(652,3514655),(679,3481903),(680,3547439),(689,3547447),(700,3547457),(717,3514711),(721,3514715),(730,3481959),(733,3416427),(745,3449203),(767,842274297670213779),(783,12215058455),(856,13872496542763753201752),(864,3547423),(867,11806425149669892284448),(874,13577348635934796931113),(883,16980353224),(888,3416445),(890,1139516821147631770),(915,234209172063862790),(919,1071985919098314891),(930,138546586230899),(936,16711885004),(939,9187577558973267247304),(948,106115422830746),(972,1396217593001820182),(995,190232424317043),(1002,563012083009585200),(1018,157233854021661),(1023,106114684551325),(1025,1040432681274515591),(1050,105563586494497),(1051,132504104689824),(1055,562985691509030944),(1066,138548934615101),(1079,106115489947808),(1086,1139544862318362829),(1096,12886081569),(1108,106115422748817),(1135,11806479223652350337056),(1137,1747432393037717551),(1160,132504104689848),(1168,1179695),(1187,14832787602),(1195,8486322008206566809616),(1202,14228791441),(1207,111225640025577860217970735),(1226,131955691233424),(1231,102814874558598),(1247,8855473083357954695207),(1281,136903225057464),(1292,126456051392551),(1297,170428060852262),(1298,747731501535123798469728419846),(1307,56825417187140971892138077),(1325,544971292731113504),(1336,28590456766482),(1338,508942496047685664),(1343,101167352037399),(1347,139101174235281),(1361,131951865233435),(1367,10470252679),(1373,136351656190009),(1380,12953460783),(1384,1288131758479573024),(1388,138554573144173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573735 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x29d2050c9210069 0x2840278005072a 0x5404e865d000e 0x10c4b24005806a) (w 0x4c196821f01d6 0xd6027800714ea 0x1872021c0b50009 0x24840278035025e)) (q (w 0xde407d4035845e 0x18c21680350786 0x9a413581630496 0x4c41f80d304ce) (w 0x2740d8865d14ea 0x12e400283d1015a 0x7ac2e981f50a2e 0x1633d8043002a))) (q (q (w 0xd4402c834f00d9 0xd603b883506ea 0x2654501804d0565 0xec02e8375047e) (w 0x5408780070106 0xd405680050ca6 0x194c00a810f000e 0x9c002c0ad000a)) (q (w 0x8fc08e82b6806b 0xd41ba809d01b6 0x2b42021c005002a 0x1c0fd8519008e) (w 0x2c40218035002a 0x924002c005000e 0x560128004800f 0x12012c1730009)))) (q (q (q (w 0x974002403584f6 0x11e13080048087 0x1202cc2630009 0x994002406384be) (w 0x1de003816880db 0x12041c14f0009 0x9f4002409d8246 0x2b613c80048143)) (q (w 0x12065c27f0009 0x17fc00240cf84b6 0x3663b4800481a7 0x1206dc8370009) (w 0x1f400240b7816e 0x21e043800480fb 0x1206ec9110009 0xbcc00240df9152))) (q (q (w 0x39e4cf800481c3 0x1204ac0950009 0xb5400240eb8662 0x2e005800481db) (w 0x12019c0330009 0xf94002401b8036 0x3ee37a800481f3 0x1205fc0bf0009)) (q (w 0x30c00240998132 0xde0038036800b 0x83a003c0070055 0xae2b180af02a6) (w 0x162061c2670085 0x21a02cc1d104ce 0x21a07fc3490e5e 0x9ca03ec0ff00fa))))) (q (q (q (q (w 0x60403e408795b2 0x1fe051807e80fb 0x744329802b0111 0x28c14140ff80da) (w 0x11c133865301fe 0x3ca07fc09d0cfe 0x3fe07f81018192 0x2b608780ad01f1)) (q (w 0x3c44488065018d 0x2b607f80ad00cb 0x33e08780cf10dd 0x33c0498aaf00fd) (w 0x19405680ff021e 0x27406c407f81fe 0xd8c1a540ad8202 0x99c181802a819f))) (q (q (w 0x224036804703a2 0x19ac329808702c2 0x404056807d0132 0x2dc4a3402b804e) (w 0x1ec04e808506b6 0x5ac3ab40858122 0xa7a04cc9650636 0x19ec335868102a2)) (q (w 0x3a2031c06304ce 0x18c0e8820b043e 0x2644ca821b092e 0x194c04485630042) (w 0xd2404280f30216 0xac013809100f6 0x280a010c07f015a 0x18c19081d10f32)))) (q (q (q (w 0x2242b180990602 0x18e0fb821b092e 0x2a8c32283610c79 0x2dc07a8094816f) (w 0x86c24b80630032 0x1fd4010838b03ee 0x42c37885190ca6 0x2b4079834103e6)) (q (w 0x2441a4807b004e 0x8603f802b010a 0x18a2031c161008d 0xdf41058191044a) (w 0x2f4079865303a2 0x33c191867b0d02 0x125c335859b0ac6 0x86c30f81f30112))) (q (q (w 0x2161b5837500ce 0x1ec04281010041 0xac01380910692 0x1e2010c07f015a) (w 0xa441c2402b802a 0x19ac05c80bb0faa 0xc2c015802d002e 0x43c014838b0032)) (q (w 0x8403e80270057 0x1e603f80fd00fe 0x7dc1d180931121 0x64014804d0132) (w 0x24403d8067021e 0xa605182a68033 0xa441a804f0075 0xdac1ba821b099a)))))) (q (q (q (q (q (w 0x1e4048807b0032 0x1fc010810f004e 0xf0419482768033 0x62010c6770cf2) (w 0x2cc03640298036 0x27407581eb0ba6 0x187201dc0190116 0xdc41ba860300d6)) (q (w 0xac08c81150236 0x6a409f402b8116 0x5c410f804a809b 0x32406180890af2) (w 0x17c335809d0076 0x32c021404b8032 0x19ac02581150082 0x64014809d00be))) (q (q (w 0x10e53f82148083 0x15e4021804d0119 0x2cc02040438112 0x38404581eb0ba6) (w 0x22c1e580190052 0xac3354029804e 0xa400c805f0096 0x6404583cb017e)) (q (w 0x19ac01580428083 0x20c00d826f0422 0x32402f809d0082 0x9c00c80290076) (w 0x940434019816a 0x9606c801502c2 0x9e00c803d0cd5 0xa64df82ff1445)))) (q (q (q (w 0xdea015c9210031 0x153c33d803b9432 0x9400c866b03ea 0x94013403d82c2) (w 0x38c1b18000804f 0x9c32981eb015e 0x67c0064027804a 0x39402c8182801b)) (q (w 0x2bc0068689044e 0x7ac28a81f50a9e 0x3620681b10ca6 0x3433b80d70cfd) (w 0x145432980290cd6 0x6401e802703d6 0x153c01d400d804a 0x29d4133806303ea))) (q (q (w 0x88410440278cd6 0x9c33d402983aa 0x29c2013c0250032 0xee0fa854f01ee) (w 0xec01ec16100d9 0x83c0e881df03aa 0x145433681411446 0x18ea01dc0af03d6)) (q (w 0x640a08957009e 0xdec0e8803c8083 0x45408d8041041e 0x153c32980af0076) (w 0x640f5851503ea 0x340128027002e 0x296a012c045001b 0x2ac1064027832e))))) (q (q (q (q (w 0x67c0148a5b11c6 0x1540f585150cd6 0x3c01787268053 0x7e40ac816506a6) (w 0x854106820f00e6 0x15c33c83c1015e 0x14540fa85b50282 0x9433b801903d6)) (q (w 0x46406a400f8ca6 0x2c2012c66d022a 0x504106821f01ba 0x7ac28a8653015e) (w 0x36c012402f8032 0x3c087800d005e 0x3e09680de801b 0x7c11082071449))) (q (q (w 0xbe0968a86804b 0x3600680c90101 0x194a01dc05104ad 0x94363400d801a) (w 0x294335867b012e 0x73c2ba8057042a 0x4da012c0890aa2 0x1b1c00f8221007e)) (q (w 0x73c2ba866b0cf6 0x9408580890d82 0x9c014401f8032 0x7c047866b0cfe) (w 0x7e066800d0032 0x4340e880c901f5 0x189410f809f0416 0x158c564802f0542)))) (q (q (q (w 0x28404489210d82 0x1843298019003e 0x184006401f801a 0x9e09980de804b) (w 0x19ec56c80c50cd6 0x7c00683d11242 0x3400180250032 0x7e224800d8ca6)) (q (w 0x32428580a70429 0x58403b80470a92 0x4e402a8057059e 0x6c410f82670066) (w 0x19ec206801314ea 0x3400c805f0cd6 0xddc04d8624804b 0x7c33b867f07da))) (q (q (w 0x19ec01280610032 0xccc01c86b08053 0x19fc192896f11be 0x19dc34080970cf6) (w 0x15e42e485e10cd6 0x940148089039e 0x18400c800d00be 0x29d42e480c0804b)) (q (w 0x25c33c81cf0026 0xf4400d86810cd6 0x12e4012801900be 0x524048401b801a) (w 0x6e01280190036 0x240c880e7146d 0x200c3a2868110aa 0x189415f80d3025e))))))) (q (q (q (q (q (w 0x183c10f823304ce 0x19e4029801314ea 0x64006801f0cfe 0x1892004c01b004a) (w 0x8cc3078ad9057e 0x19dc33f805312de 0x73c2e484490026 0x64006801b0012)) (q (w 0xc004c67b004a 0x21f424b80208007 0x3bc1b887510dce 0xc004800d008a) (w 0x183c02787c6801b 0x340f980530b46 0x1cc283400d8032 0x85402b801d00ea))) (q (q (w 0xc2009c1eb0ba6 0x7200dc06f00e2 0x4e009801b00ae 0x604004811f0d01) (w 0x65c01d401b8006 0x99c143401d832a 0x1a0433c801d053e 0x64004801b0cee)) (q (w 0xe00f800d0006 0x135c33f83250025 0x64006801f0006 0x26008867e8007) (w 0x3b2006c41703e5 0x3401a87ff02fa 0xc087866b002a 0xf6c185805c8023)))) (q (q (q (w 0x2e4016800d0176 0x73c2e4810f002e 0x36001828d0032 0x19ec56c805b06fd) (w 0x1264511813b012e 0x433f8681044e 0xa3400680e306c6 0x2240f585630022)) (q (w 0x194c057801900c2 0xa3405840018006 0x600180010022 0xc08780df1241) (w 0x13c55d400d8032 0x248450c80f11446 0x194c33580890ac6 0x3400080190006))) (q (q (w 0x3c2006c4490003 0x2e41ed830b00ba 0x5c01680610176 0x73c2e4805f021e) (w 0x640018001001a 0x4240838008801b 0x2c41e88003001a 0x26000805f0006)) (q (w 0xc9433f80230d01 0x31c33b804f000a 0x224433580f10cf6 0x73c2e485e10bda) (w 0x402f8003021e 0x402f80b10012 0xe00580018006 0xdc31282250ca5))))) (q (q (q (w 0x19ac00c80010ca6 0x19da004c003018e 0x640008089000e 0x640138920800f) (w 0x2bc00340098012 0x1e001865300c2 0x2e078810f0151 0x296a003c065000d)) (q (w 0x145433f819f0402 0x194a006c66b03d6 0x4bc024821f006e 0xac00480010032) (w 0x2bc00640018cd6 0x632980010032 0x664068400b8016 0x19e451186d506fe))) (q (q (w 0x67c04b868115b2 0xd042dd867b0cfe 0x172433581eb0a2a 0x43c002800b039e) (w 0x407880690ca6 0xc00c80070012 0x158009001e 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h31 h39 h43 h55 h59 h61 h79 h84 h86 h95 h103 h107 h109 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u97 := (R (R Z4080 u39 39) u103 103)
  have u45 := (R (R (R Z4104 u39 39) u103 103) u109 109)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have good : Claims4 f s2573735 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1305 18),Z2690,Z3886⟩,⟨(R u65 Z443 65),(R u86 Z1535 86),(R (R Z2933 u59 59) u61 61),(R (R Z4113 u39 39) u103 103)⟩,⟨Z722,(R u98 Z1942 98),(R u63 Z3271 63),Z722⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u45 Z2294 45),Z3639,(R u86 (R u82 Z1108 82) 86)⟩⟩,⟨⟨Z172,Z1395,Z2739,Z3924⟩,⟨(R u43 (R u15 Z519 15) 43),(R (R Z1654 u95 95) u128 128),Z2978,(R u43 (R u15 Z519 15) 43)⟩,⟨Z814,(R Z2060 u103 103),Z3382,Z814⟩,⟨(R Z1178 u71 71),Z2375,Z3737,(R Z1178 u71 71)⟩⟩,⟨⟨(R (R Z270 u2 2) u22 22),Z1439,(R u86 Z2783 86),Z3958⟩,⟨Z612,Z1799,(R Z3092 u59 59),Z612⟩,⟨Z935,(R u98 Z2145 98),Z3496,Z935⟩,⟨(R u86 Z1212 86),Z2499,Z3810,(R u86 Z1212 86)⟩⟩,⟨⟨Z392,(R (R Z1497 u95 95) u125 125),Z2872,Z4060⟩,⟨(R (R Z667 u79 79) u109 109),(R u45 Z1860 45),(R Z3200 u61 61),(R (R Z667 u79 79) u109 109)⟩,⟨Z1023,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3578,Z1023⟩,⟨Z1254,(R Z2641 u123 123),Z3858,Z1254⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1363 u31 31) u59 59),(R (R Z2697 u84 84) u114 114),Z3901⟩,⟨(R u65 Z450 65),Z1542,Z2947,Z4156⟩,⟨(R u15 (R u7 Z729 7) 15),(R u98 Z1950 98),Z3319,(R u15 (R u7 Z729 7) 15)⟩,⟨(R u86 (R u82 Z1115 82) 86),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3651,(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1404,(R Z2751 u125 125),Z3935⟩,⟨(R u43 Z528 43),(R Z1658 u128 128),Z2992,(R u43 Z528 43)⟩,⟨(R u112 Z818 112),(R u45 (R u43 Z2076 43) 45),Z3451,(R u112 Z818 112)⟩,⟨Z1182,(R u112 Z2465 112),Z3763,Z1182⟩⟩,⟨⟨(R u86 Z287 86),Z1447,(R u86 Z2794 86),(R (R Z4022 u39 39) u103 103)⟩,⟨Z618,(R u34 Z1810 34),Z3111,Z618⟩,⟨(R Z941 u17 17),(R u98 Z2154 98),Z3521,(R Z941 u17 17)⟩,⟨(R u86 Z1223 86),Z2525,Z3826,(R u86 Z1223 86)⟩⟩,⟨⟨(R Z403 u71 71),Z1501,(R Z2883 u55 55),Z4064⟩,⟨Z693,Z1905,(R (R Z3224 u125 125) u128 128),Z693⟩,⟨(R (R Z1048 u17 17) u22 22),(R u43 Z2233 43),Z3589,(R (R Z1048 u17 17) u22 22)⟩,⟨Z1273,(R Z2646 u123 123),Z3866,Z1273⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1369,Z2710,Z3912⟩,⟨Z492,Z1620,(R (R Z2960 u123 123) u125 125),Z4160⟩,⟨(R u15 Z778 15),(R (R Z2033 u39 39) u48 48),Z3327,(R u15 Z778 15)⟩,⟨(R u86 Z1126 86),(R u45 Z2339 45),Z3691,(R u86 Z1126 86)⟩⟩,⟨⟨(R u1 Z213 1),Z1412,Z2756,Z3939⟩,⟨Z541,(R u98 Z1739 98),(R (R Z3013 u90 90) u114 114),Z541⟩,⟨(R u112 Z822 112),(R (R (R Z2116 u97 97) u107 107) u109 109),Z3463,(R u112 Z822 112)⟩,⟨Z1191,(R u112 Z2474 112),Z3784,Z1191⟩⟩,⟨⟨(R u15 (R u7 Z305 7) 15),(R (R Z1470 u31 31) u61 61),(R u127 Z2834 127),Z4035⟩,⟨(R u15 Z630 15),(R u98 Z1828 98),(R (R Z3119 u123 123) u128 128),(R u15 Z630 15)⟩,⟨Z963,(R u98 Z2161 98),Z3543,Z963⟩,⟨Z1235,Z2594,Z3835,Z1235⟩⟩,⟨⟨(R u1 Z421 1),Z1507,Z2897,Z4075⟩,⟨Z704,(R u34 Z1912 34),(R Z3229 u128 128),Z704⟩,⟨(R u86 Z1057 86),(R u112 Z2266 112),Z3596,(R u86 Z1057 86)⟩,⟨(R (R Z1282 u81 81) u90 90),Z2656,Z3875,(R (R Z1282 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1390 u95 95) u123 123),(R (R Z2724 u55 55) u61 61),Z3916⟩,⟨Z512,(R Z1631 u31 31),Z2966,Z4164⟩,⟨(R u15 Z783 15),(R u112 Z2054 112),Z3337,(R u15 Z783 15)⟩,⟨(R u7 Z1141 7),(R u112 Z2369 112),Z3719,(R u7 Z1141 7)⟩⟩,⟨⟨(R u65 Z237 65),Z1420,(R (R Z2778 u22 22) u50 50),(R (R Z3949 u39 39) u103 103)⟩,⟨Z565,(R u43 Z1766 43),Z3071,Z565⟩,⟨Z917,(R u34 Z2125 34),Z3489,Z917⟩,⟨Z1202,(R (R u112 Z2485 112) u128 128),Z3800,Z1202⟩⟩,⟨⟨(R (R u7 Z323 7) u39 39),Z1479,(R u127 Z2847 127),Z4049⟩,⟨(R u45 (R u15 Z634 15) 45),(R u98 Z1839 98),Z3195,(R u45 (R u15 Z634 15) 45)⟩,⟨(R u18 Z972 18),(R u43 Z2185 43),Z3560,(R u18 Z972 18)⟩,⟨Z1245,(R (R Z2619 u55 55) u59 59),Z3841,Z1245⟩⟩,⟨⟨(R u65 Z434 65),(R u86 Z1528 86),(R Z2909 u128 128),(R (R Z4109 u39 39) u103 103)⟩,⟨Z716,(R u98 Z1932 98),(R u63 Z3265 63),Z716⟩,⟨Z1065,(R Z2273 u107 107),Z3619,Z1065⟩,⟨(R u18 Z1290 18),(R Z2673 u50 50),Z3882,(R u18 Z1290 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1341,(R Z2694 u114 114),Z3895⟩,⟨(R u65 Z446 65),Z1536,(R (R Z2934 u59 59) u61 61),Z4153⟩,⟨Z723,(R u98 Z1943 98),(R u63 Z3273 63),Z723⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3641,(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨Z185,Z1399,(R Z2747 u125 125),Z3925⟩,⟨(R u43 Z522 43),(R (R Z1655 u95 95) u128 128),(R Z2989 u50 50),(R u43 Z522 43)⟩,⟨Z815,Z2064,Z3385,Z815⟩,⟨(R (R Z1179 u71 71) u95 95),(R Z2380 u109 109),Z3739,(R (R Z1179 u71 71) u95 95)⟩⟩,⟨⟨Z275,(R (R Z1441 u84 84) u90 90),Z2787,Z3959⟩,⟨Z613,(R u34 Z1800 34),(R Z3093 u59 59),Z613⟩,⟨Z936,(R u98 Z2148 98),Z3498,Z936⟩,⟨Z1216,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3813,Z1216⟩⟩,⟨⟨Z398,(R Z1498 u125 125),Z2875,Z4061⟩,⟨(R (R Z668 u79 79) u109 109),(R u45 Z1872 45),(R Z3201 u61 61),(R (R Z668 u79 79) u109 109)⟩,⟨Z1038,Z2223,Z3579,Z1038⟩,⟨(R Z1256 u17 17),(R Z2642 u123 123),Z3860,(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1364 u31 31) u59 59),(R (R Z2699 u84 84) u114 114),Z3902⟩,⟨(R u65 Z452 65),(R u86 Z1546 86),Z2948,Z4157⟩,⟨(R u15 (R u7 Z735 7) 15),Z2011,Z3321,(R u15 (R u7 Z735 7) 15)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2329,Z3661,(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1406,(R Z2752 u125 125),Z3936⟩,⟨(R u15 Z529 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2994,(R u15 Z529 15)⟩,⟨(R u112 Z819 112),(R u45 (R u43 Z2077 43) 45),Z3456,(R u112 Z819 112)⟩,⟨Z1187,(R u112 Z2466 112),Z3765,Z1187⟩⟩,⟨⟨Z288,Z1452,(R u86 Z2795 86),Z4030⟩,⟨(R u15 Z621 15),(R u34 Z1811 34),Z3112,(R u15 Z621 15)⟩,⟨Z960,(R u98 Z2157 98),Z3524,Z960⟩,⟨(R u86 Z1224 86),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3828,(R u86 Z1224 86)⟩⟩,⟨⟨(R Z404 u71 71),Z1503,(R Z2884 u55 55),(R (R Z4067 u39 39) u103 103)⟩,⟨Z694,(R u34 Z1906 34),(R (R Z3225 u125 125) u128 128),Z694⟩,⟨(R u86 Z1051 86),(R u112 Z2261 112),Z3591,(R u86 Z1051 86)⟩,⟨Z1274,Z2647,Z3868,Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1370,Z2719,Z3913⟩,⟨Z498,(R Z1628 u31 31),(R (R Z2961 u123 123) u125 125),Z4161⟩,⟨(R u15 Z779 15),(R u112 Z2051 112),Z3328,(R u15 Z779 15)⟩,⟨Z1129,Z2349,Z3696,Z1129⟩⟩,⟨⟨(R u65 Z225 65),Z1413,Z2761,Z3944⟩,⟨Z546,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3015 u90 90) u114 114),Z546⟩,⟨(R u112 Z823 112),Z2117,Z3465,(R u112 Z823 112)⟩,⟨Z1192,(R u112 Z2476 112),Z3787,Z1192⟩⟩,⟨⟨(R u15 (R u7 Z308 7) 15),(R (R Z1471 u31 31) u61 61),(R u127 Z2837 127),(R (R Z4038 u39 39) u103 103)⟩,⟨(R u45 (R u15 Z631 15) 45),(R u98 Z1836 98),(R (R Z3120 u123 123) u128 128),(R u45 (R u15 Z631 15) 45)⟩,⟨(R (R Z964 u81 81) u84 84),(R u98 Z2163 98),Z3546,(R (R Z964 u81 81) u84 84)⟩,⟨Z1236,Z2598,Z3837,Z1236⟩⟩,⟨⟨(R u1 Z423 1),Z1510,Z2904,Z4077⟩,⟨Z706,(R u34 Z1916 34),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z706⟩,⟨(R u86 Z1058 86),(R u112 Z2267 112),Z3613,(R u86 Z1058 86)⟩,⟨(R (R Z1283 u81 81) u90 90),Z2664,Z3879,(R (R Z1283 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1392 u95 95) u123 123),(R (R Z2726 u55 55) u61 61),Z3917⟩,⟨(R u15 Z513 15),Z1643,Z2968,Z4165⟩,⟨(R u15 Z785 15),(R u112 Z2055 112),Z3339,(R u15 Z785 15)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u112 Z2370 112),Z3722,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),Z1426,(R (R Z2779 u22 22) u50 50),Z3955⟩,⟨Z601,(R (R Z1769 u33 33) u39 39),Z3085,Z601⟩,⟨Z922,(R u34 Z2128 34),Z3491,Z922⟩,⟨(R Z1205 u22 22),(R (R u112 Z2486 112) u128 128),Z3803,(R Z1205 u22 22)⟩⟩,⟨⟨Z353,Z1481,(R u127 Z2850 127),Z4050⟩,⟨Z650,(R u98 Z1841 98),Z3196,Z650⟩,⟨(R u18 Z981 18),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3574,(R u18 Z981 18)⟩,⟨Z1247,(R (R Z2620 u55 55) u59 59),Z3847,Z1247⟩⟩,⟨⟨(R u65 Z437 65),Z1529,(R Z2910 u128 128),(R (R Z4110 u39 39) u103 103)⟩,⟨Z719,(R u98 Z1936 98),(R u63 Z3266 63),Z719⟩,⟨Z1069,(R u45 Z2281 45),Z3620,Z1069⟩,⟨(R u18 Z1297 18),Z2678,Z3883,(R u18 Z1297 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1343,(R (R Z2695 u84 84) u114 114),Z3896⟩,⟨(R u65 Z447 65),(R u86 Z1540 86),(R (R Z2935 u59 59) u61 61),Z4154⟩,⟨(R u15 Z725 15),(R u98 Z1944 98),Z3317,(R u15 Z725 15)⟩,⟨(R u86 (R u82 Z1113 82) 86),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3642,(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),Z1400,(R Z2748 u125 125),(R (R Z3928 u39 39) u103 103)⟩,⟨(R u15 Z524 15),(R (R Z1656 u95 95) u128 128),(R Z2990 u50 50),(R u15 Z524 15)⟩,⟨(R u112 Z816 112),(R u45 (R u43 Z2065 43) 45),Z3412,(R u112 Z816 112)⟩,⟨(R (R Z1180 u71 71) u95 95),(R u112 Z2462 112),Z3741,(R (R Z1180 u71 71) u95 95)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z1444 u84 84) u90 90),(R u86 Z2788 86),Z3960⟩,⟨Z616,(R u34 Z1801 34),(R Z3094 u59 59),Z616⟩,⟨Z937,(R u98 Z2151 98),Z3500,Z937⟩,⟨Z1217,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3817,Z1217⟩⟩,⟨⟨(R Z401 u71 71),(R (R Z1499 u95 95) u125 125),(R Z2880 u55 55),Z4062⟩,⟨(R (R Z670 u79 79) u109 109),(R (R Z1875 u33 33) u39 39),Z3220,(R (R Z670 u79 79) u109 109)⟩,⟨Z1039,(R u43 Z2226 43),Z3582,Z1039⟩,⟨(R Z1259 u17 17),(R Z2644 u123 123),Z3861,(R Z1259 u17 17)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1366 u31 31) u59 59),Z2700,Z3903⟩,⟨(R Z483 u2 2),Z1606,Z2958,Z4158⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z2027,Z3323,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u45 Z2335 45),Z3670,(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1407,Z2753,Z3937⟩,⟨(R u43 (R u15 Z530 15) 43),(R u98 Z1735 98),Z2997,(R u43 (R u15 Z530 15) 43)⟩,⟨Z820,(R u43 Z2080 43),Z3460,Z820⟩,⟨Z1189,(R u112 Z2468 112),Z3773,Z1189⟩⟩,⟨⟨(R u86 Z293 86),Z1453,(R u86 Z2799 86),Z4032⟩,⟨(R u45 (R u15 Z622 15) 45),(R u98 Z1826 98),Z3113,(R u45 (R u15 Z622 15) 45)⟩,⟨Z961,(R u98 Z2158 98),Z3536,Z961⟩,⟨Z1228,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3829,Z1228⟩⟩,⟨⟨Z405,Z1504,Z2891,Z4073⟩,⟨Z695,(R u34 Z1910 34),(R (R Z3226 u125 125) u128 128),Z695⟩,⟨(R u86 Z1052 86),(R u112 Z2262 112),Z3593,(R u86 Z1052 86)⟩,⟨Z1277,Z2652,Z3873,Z1277⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1381,(R (R Z2721 u55 55) u61 61),Z3914⟩,⟨(R (R Z509 u66 66) u90 90),(R Z1629 u31 31),(R (R Z2964 u123 123) u125 125),Z4162⟩,⟨(R u15 Z780 15),(R u112 Z2052 112),Z3333,(R u15 Z780 15)⟩,⟨(R u7 Z1132 7),(R u112 Z2367 112),Z3716,(R u7 Z1132 7)⟩⟩,⟨⟨(R u65 Z226 65),Z1414,Z2767,Z3945⟩,⟨(R (R Z560 u79 79) u107 107),Z1746,(R (R Z3016 u90 90) u114 114),(R (R Z560 u79 79) u107 107)⟩,⟨(R Z824 u79 79),(R u34 Z2119 34),Z3467,(R Z824 u79 79)⟩,⟨Z1199,(R (R u112 Z2482 112) u128 128),Z3789,Z1199⟩⟩,⟨⟨(R u15 (R u7 Z314 7) 15),(R (R Z1473 u31 31) u61 61),(R u127 Z2841 127),Z4046⟩,⟨(R u15 Z632 15),(R u98 Z1837 98),(R (R Z3122 u123 123) u128 128),(R u15 Z632 15)⟩,⟨(R (R Z966 u81 81) u84 84),Z2166,Z3553,(R (R Z966 u81 81) u84 84)⟩,⟨Z1239,(R (R Z2615 u55 55) u59 59),Z3839,Z1239⟩⟩,⟨⟨(R u1 Z424 1),Z1513,(R Z2906 u128 128),Z4078⟩,⟨Z713,(R u34 Z1917 34),(R u127 Z3260 127),Z713⟩,⟨Z1063,(R u112 Z2268 112),Z3614,Z1063⟩,⟨(R (R Z1285 u81 81) u90 90),Z2665,Z3880,(R (R Z1285 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1393 u95 95) u123 123),Z2733,Z3918⟩,⟨(R u15 Z517 15),Z1644,Z2969,Z4167⟩,⟨Z789,Z2056,Z3341,Z789⟩,⟨(R (R Z1176 u71 71) u95 95),(R u112 Z2371 112),Z3724,(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨(R u65 Z239 65),Z1427,Z2781,Z3956⟩,⟨Z607,(R (R (R Z1794 u97 97) u103 103) u107 107),Z3086,Z607⟩,⟨Z924,(R u34 Z2131 34),Z3493,Z924⟩,⟨(R u86 Z1210 86),(R (R u112 Z2487 112) u128 128),Z3806,(R u86 Z1210 86)⟩⟩,⟨⟨(R u7 Z356 7),(R (R Z1495 u95 95) u125 125),(R Z2855 u103 103),(R (R Z4053 u39 39) u103 103)⟩,⟨Z652,Z1850,(R Z3198 u61 61),Z652⟩,⟨(R u18 Z983 18),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3575,(R u18 Z983 18)⟩,⟨Z1248,Z2624,Z3849,Z1248⟩⟩,⟨⟨(R u65 Z440 65),Z1530,(R Z2911 u128 128),(R (R Z4111 u39 39) u103 103)⟩,⟨Z720,(R u98 Z1937 98),(R u63 Z3268 63),Z720⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u45 Z2283 45),Z3632,(R u86 (R u82 Z1103 82) 86)⟩,⟨(R u18 Z1299 18),Z2679,Z3884,(R u18 Z1299 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1349,(R (R Z2696 u84 84) u114 114),Z3900⟩,⟨(R u65 Z449 65),(R u86 Z1541 86),(R (R Z2938 u59 59) u61 61),Z4155⟩,⟨(R u15 (R u7 Z726 7) 15),(R u98 Z1948 98),Z3318,(R u15 (R u7 Z726 7) 15)⟩,⟨(R u86 (R u82 Z1114 82) 86),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3644,(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1401,(R Z2750 u125 125),Z3934⟩,⟨(R u43 (R u15 Z525 15) 43),(R (R Z1657 u95 95) u128 128),(R Z2991 u50 50),(R u43 (R u15 Z525 15) 43)⟩,⟨Z817,Z2074,Z3415,Z817⟩,⟨(R (R Z1181 u71 71) u95 95),(R u112 Z2463 112),Z3756,(R (R Z1181 u71 71) u95 95)⟩⟩,⟨⟨Z282,(R (R Z1446 u84 84) u90 90),Z2793,Z4019⟩,⟨Z617,(R u34 Z1802 34),(R Z3096 u59 59),Z617⟩,⟨(R Z938 u17 17),(R u98 Z2152 98),Z3506,(R Z938 u17 17)⟩,⟨(R u86 Z1222 86),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3823,(R u86 Z1222 86)⟩⟩,⟨⟨(R Z402 u71 71),Z1500,(R Z2881 u55 55),Z4063⟩,⟨Z681,(R (R (R Z1900 u97 97) u103 103) u109 109),Z3222,Z681⟩,⟨(R (R Z1046 u17 17) u22 22),(R u43 Z2231 43),Z3586,(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z1260 u17 17),(R Z2645 u123 123),Z3864,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1367 u31 31) u59 59),Z2706,(R (R Z3906 u39 39) u103 103)⟩,⟨Z486,Z1617,(R (R Z2959 u123 123) u125 125),Z4159⟩,⟨Z777,Z2030,Z3325,Z777⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u45 Z2337 45),Z3689,(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1411,Z2755,Z3938⟩,⟨(R u43 (R u15 Z531 15) 43),(R u98 Z1736 98),Z3003,(R u43 (R u15 Z531 15) 43)⟩,⟨(R u112 Z821 112),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3462,(R u112 Z821 112)⟩,⟨Z1190,(R u112 Z2470 112),Z3774,Z1190⟩⟩,⟨⟨(R u15 (R u7 Z302 7) 15),(R (R Z1469 u31 31) u61 61),(R Z2800 u114 114),Z4034⟩,⟨(R u45 Z628 45),(R u98 Z1827 98),(R (R Z3118 u123 123) u128 128),(R u45 Z628 45)⟩,⟨Z962,(R u98 Z2160 98),Z3540,Z962⟩,⟨(R Z1233 u84 84),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3830,(R Z1233 u84 84)⟩⟩,⟨⟨(R u1 Z420 1),Z1506,Z2895,Z4074⟩,⟨Z701,(R u34 Z1911 34),(R (R Z3227 u125 125) u128 128),Z701⟩,⟨(R u86 Z1053 86),Z2265,Z3594,(R u86 Z1053 86)⟩,⟨Z1280,Z2655,Z3874,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1389 u95 95) u123 123),(R (R Z2722 u55 55) u61 61),Z3915⟩,⟨(R (R Z510 u66 66) u90 90),(R Z1630 u31 31),Z2965,Z4163⟩,⟨(R u15 Z782 15),Z2053,Z3335,(R u15 Z782 15)⟩,⟨(R u7 Z1135 7),(R u112 Z2368 112),Z3718,(R u7 Z1135 7)⟩⟩,⟨⟨(R u65 Z227 65),Z1418,(R (R Z2776 u22 22) u50 50),Z3946⟩,⟨(R (R Z564 u79 79) u107 107),(R u43 Z1754 43),(R (R Z3017 u90 90) u114 114),(R (R Z564 u79 79) u107 107)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R u34 Z2122 34),Z3488,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨Z1200,(R (R u112 Z2484 112) u128 128),Z3799,Z1200⟩⟩,⟨⟨(R u15 (R u7 Z317 7) 15),Z1478,(R u127 Z2843 127),Z4048⟩,⟨(R u45 (R u15 Z633 15) 45),(R u98 Z1838 98),Z3177,(R u45 (R u15 Z633 15) 45)⟩,⟨(R (R Z967 u81 81) u84 84),(R u43 Z2174 43),Z3559,(R (R Z967 u81 81) u84 84)⟩,⟨Z1242,(R (R Z2616 u55 55) u59 59),Z3840,Z1242⟩⟩,⟨⟨(R u1 Z426 1),Z1516,(R Z2907 u128 128),(R (R Z4108 u39 39) u103 103)⟩,⟨Z715,(R u34 Z1922 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z715⟩,⟨Z1064,Z2269,Z3616,Z1064⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z2671 u50 50),Z3881,(R (R Z1286 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1394,Z2736,Z3923⟩,⟨(R u15 Z518 15),Z1649,Z2977,(R u15 Z518 15)⟩,⟨Z794,(R u112 Z2057 112),Z3375,Z794⟩,⟨(R Z1177 u95 95),Z2374,Z3735,(R Z1177 u95 95)⟩⟩,⟨⟨Z262,Z1430,Z2782,Z3957⟩,⟨Z611,(R (R (R Z1798 u97 97) u103 103) u107 107),Z3091,Z611⟩,⟨Z934,(R u34 Z2134 34),Z3495,Z934⟩,⟨(R u86 Z1211 86),Z2488,Z3809,(R u86 Z1211 86)⟩⟩,⟨⟨(R u7 Z363 7),(R (R Z1496 u95 95) u125 125),Z2859,Z4059⟩,⟨(R (R Z666 u79 79) u109 109),Z1852,(R Z3199 u61 61),(R (R Z666 u79 79) u109 109)⟩,⟨(R u18 Z985 18),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3577,(R u18 Z985 18)⟩,⟨Z1251,Z2633,Z3854,Z1251⟩⟩,⟨⟨(R u65 Z441 65),(R u86 Z1534 86),Z2912,(R (R Z4112 u39 39) u103 103)⟩,⟨Z721,(R u98 Z1938 98),(R u63 Z3269 63),Z721⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u45 Z2285 45),Z3635,(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u18 Z1303 18),Z2681,Z3885,(R u18 Z1303 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
