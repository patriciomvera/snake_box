import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2576200 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 1335397) (lf 141841429446674) (lf 141841429446674)) (lf 92487031319405306755432466) (lf 122610110881943) (lf 139104664395965)) (node (node (lf 15944596496403) (lf 131954281152576) (lf 15944596496403) (lf 15944596496403)) (lf 33539064487963) (lf 139103053766813) (lf 3244337)) (node (node (lf 981886983818403978) (lf 138555109113976) (lf 981886983818403978) (lf 981886983818403978)) (lf 1859779) (lf 136905372803273) (lf 3539297)) (node (lf 7046897705) (lf 14832738445) (lf 1085498367919390896) (lf 1179715))) (node (node (node (lf 891803995751907463) (lf 12886327360) (lf 891803995751907463) (lf 891803995751907463)) (lf 93091568025198314593337364) (lf 136903761928345) (lf 8658034753)) (node (node (lf 10256777044238889312274) (lf 16241279043) (lf 10256777044238889312274) (lf 10256777044238889312274)) (lf 1548349) (lf 63229100089443) (lf 3506491)) (node (lf 221207) (lf 56630687899719) (lf 130307900334283) (lf 3178861)) (node (lf 102816082649227) (lf 131955422757064) (lf 134156727763122) (lf 100065759117336))) (node (node (node (lf 13624500363) (lf 13087719478) (lf 13624500363) (lf 13624500363)) (lf 828762948696850582) (lf 122610379350219) (lf 3547567)) (node (node (lf 1261038683667218440) (lf 126458467762266) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 95509714816837451367415836) (lf 1892455) (lf 3293509)) (node (lf 1400995) (lf 13490512009) (lf 68727060930637) (lf 3178869)) (node (lf 131403384971431) (lf 133605092925651) (lf 136905641320661) (lf 10940022812))) (node (node (node (lf 3422740499) (lf 12483076154) (lf 3422740499) (lf 3422740499)) (lf 94300641405253634983526424) (lf 6241869853) (lf 3522847)) (node (node (lf 50031738724379) (lf 16912449637) (lf 50031738724379) (lf 50031738724379)) (lf 106115557171361) (lf 1908841) (lf 3424599)) (node (lf 127005875314855) (lf 1053954476615417994) (lf 16040943791) (lf 3506557)) (node (lf 132503030849681) (lf 16443416787) (lf 136905574121688) (lf 138548935098396)))) (node (node (node (node (lf 1597575) (lf 15704342563) (lf 1597575) (lf 1597575)) (lf 133603213598867) (lf 122609976533143) (lf 139104597278908)) (node (node (lf 117108525703317) (lf 14362001475) (lf 117108525703317) (lf 117108525703317)) (lf 1414163272303001626) (lf 995415378645057692) (lf 3326259)) (node (lf 10478164998020038606868) (lf 1679555) (lf 8855486620552901755048) (lf 3359079)) (node (lf 15637749927) (lf 663627) (lf 64329148555347) (lf 1179749))) (node (node (node (lf 92919001325703) (lf 14631157850) (lf 92919001325703) (lf 92919001325703)) (lf 30239992635415) (lf 1117012018962432152) (lf 3162371)) (node (node (lf 118207768879239) (lf 16913031292) (lf 118207768879239) (lf 118207768879239)) (lf 68723839311931) (lf 133606435250403) (lf 3350935)) (node (lf 106113677893777) (lf 118210990497927) (lf 131407411962027) (lf 3342701)) (node (lf 837765199679471754) (lf 1728595) (lf 68727597867123) (lf 13087473688))) (node (node (node (lf 85771571798154) (lf 15369420854) (lf 85771571798154) (lf 85771571798154)) (lf 35737953558581) (lf 122610245066955) (lf 3375385)) (node (node (lf 119307280490633) (lf 136354072559706) (lf 119307280490633) (lf 119307280490633)) (lf 139100906021021) (lf 1612345848116068390) (lf 3162443)) (node (lf 10773348927599370633250) (lf 14564270217) (lf 110016824881924623227781164) (lf 3252619)) (node (lf 130853696299178) (lf 133605092909203) (lf 1135041812513980628) (lf 105563585773596))) (node (node (node (lf 5570453523) (lf 131953878499386) (lf 5570453523) (lf 5570453523)) (lf 101717107875993) (lf 8389369941) (lf 3260709)) (node (node (lf 50031738707987) (lf 133056342933606) (lf 50031738707987) (lf 50031738707987)) (lf 106115490054304) (lf 66527500755017) (lf 3391835)) (node (lf 127005338427527) (lf 6241755211) (lf 62129722695761) (lf 3441023)) (node (lf 132504104607889) (lf 16443416725) (lf 136904768684216) (lf 12215148598)))) (node (node (node (node (lf 1335443) (lf 16241279011) (lf 1335443) (lf 1335443)) (lf 1089973376418857106) (lf 999917878962077846) (lf 1958111)) (node (node (lf 1237015) (lf 1597541) (lf 1237015) (lf 1237015)) (lf 103916399648923) (lf 14967070935) (lf 3424567)) (node (lf 121508719730843) (lf 1876169) (lf 59930565173291) (lf 3211625)) (node (lf 12416524425) (lf 1712209) (lf 1666395641519816754) (lf 16107307120))) (node (node (node (lf 900803498022609030) (lf 15704899690) (lf 900803498022609030) (lf 900803498022609030)) (lf 1396146124410372118) (lf 51133398278171) (lf 3260675)) (node (node (lf 819738705199775878) (lf 126458199326806) (lf 819738705199775878) (lf 819738705199775878)) (lf 68723570860077) (lf 827491) (lf 3473729)) (node (lf 105563922071696) (lf 1035937878814244998) (lf 1071986469458493610) (lf 3457393)) (node (lf 4094009387) (lf 63228026216531) (lf 68727329415221) (lf 15369175064))) (node (node (node (lf 936836693155217544) (lf 133053121708086) (lf 936836693155217544) (lf 936836693155217544)) (lf 66524279136297) (lf 999920078253867162) (lf 3244315)) (node (node (lf 7969822186296669536392) (lf 15704342629) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 138551150198940) (lf 131407143526599) (lf 3359055)) (node (lf 1368103) (lf 7181279307) (lf 139104396091597) (lf 3506553)) (node (lf 62126769446957) (lf 8929206032956583854226) (lf 66528306077753) (lf 119857237147676))) (node (node (node (lf 10403111059) (lf 12885450816) (lf 10403111059) (lf 10403111059)) (lf 136902151184553) (lf 8389369885) (lf 3211559)) (node (node (lf 102814874558603) (lf 133056611369066) (lf 102814874558603) (lf 102814874558603)) (lf 1597507) (lf 108807456308923179341512744) (lf 3293533)) (node (lf 8486322021408760414342) (lf 7315628109) (lf 13577380161132188991568) (lf 10201727000)) (node (lf 32439150206995) (lf 188022327492678) (lf 68727329235005) (lf 12886237248)))) (node (node (node (node (lf 13355786375) (lf 16912449571) (lf 13355786375) (lf 13355786375)) (lf 4094107701) (lf 136903762043081) (lf 1056893)) (node (node (lf 47832447000599) (lf 15704342595) (lf 47832447000599) (lf 47832447000599)) (lf 103366643826858) (lf 23623368796) (lf 3359035)) (node (lf 8117414157133615939732) (lf 1026937276964864194) (lf 1630361895557480490) (lf 3391851)) (node (lf 1400875) (lf 7583965261) (lf 134706483716275) (lf 85772107743256))) (node (node (node (lf 11476770955) (lf 16912859260) (lf 11476770955) (lf 11476770955)) (lf 100617327796375) (lf 1558296054712647706) (lf 3350935)) (node (node (lf 963870385950048390) (lf 136353804124246) (lf 963870385950048390) (lf 963870385950048390)) (lf 35738221912093) (lf 1876195) (lf 3178821)) (node (lf 352291) (lf 7047094345) (lf 68727060930667) (lf 3424627)) (node (lf 7315267629) (lf 102157552558725185994768402) (lf 112434528969722038816768052) (lf 133051108442136))) (node (node (node (lf 7674638256168252833928) (lf 12482797626) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737953443865) (lf 1810525) (lf 3359007)) (node (node (lf 3959660571) (lf 16241279077) (lf 3959660571) (lf 3959660571)) (lf 1441222253865304120) (lf 1071984270166999206) (lf 3277139)) (node (lf 100617059377319) (lf 120410282221707) (lf 16175194347) (lf 3375485)) (node (lf 97318524493969) (lf 5704933397) (lf 1693423836756607032) (lf 128653330300956))) (node (node (node (lf 14161240211) (lf 12885729344) (lf 14161240211) (lf 14161240211)) (lf 1116994424628641944) (lf 139103053766869) (lf 3309867)) (node (node (lf 120409073868939) (lf 136355548954736) (lf 120409073868939) (lf 120409073868939)) (lf 811075) (lf 132506789404873) (lf 3440993)) (node (lf 7046766631) (lf 13758980237) (lf 132507057856689) (lf 1425552)) (node (lf 63225610002451) (lf 122610110882003) (lf 14020102025498287898684) (lf 14362001443))))) (node (node (node (node (node (lf 1138823) (lf 1876131) (lf 1138823) (lf 1138823)) (lf 102816619585683) (lf 119311441649815) (lf 139104127525053)) (node (node (lf 46732801122323) (lf 133053792796736) (lf 46732801122323) (lf 46732801122323)) (lf 33539064422427) (lf 139103053717661) (lf 3162419)) (node (lf 981886983751221386) (lf 696393) (lf 136905372803241) (lf 3162467)) (node (lf 11879653543) (lf 15906480269) (lf 1085498367650955440) (lf 1597584))) (node (node (node (lf 1122313) (lf 1425475) (lf 1122313) (lf 1122313)) (lf 1499191) (lf 1117012018962530504) (lf 1056881)) (node (node (lf 100615582834835) (lf 16241942642) (lf 100615582834835) (lf 100615582834835)) (lf 35738222026805) (lf 106993846205060452603936802) (lf 3522875)) (node (lf 19193348118) (lf 6912925767) (lf 130307900334251) (lf 3195245)) (node (lf 129205167055019) (lf 114912656949392) (lf 1099011914909499570) (lf 102264782405656))) (node (node (node (lf 909820593553113227) (lf 117659958689846) (lf 909820593553113227) (lf 909820593553113227)) (lf 101167352037526) (lf 122610379350171) (lf 3383707)) (node (node (lf 101715631349911) (lf 128657491050586) (lf 101715631349911) (lf 101715631349911)) (lf 95509714830349899516968988) (lf 57731273482279) (lf 3342661)) (node (lf 1466531) (lf 14564335817) (lf 68727060930605) (lf 3277173)) (node (lf 96768768688294) (lf 133605361361107) (lf 139104664576213) (lf 11678220316))) (node (node (node (lf 5570224147) (lf 15369453626) (lf 5570224147) (lf 5570224147)) (lf 106115288719529) (lf 68725718605909) (lf 3178789)) (node (node (lf 3959644179) (lf 16913309820) (lf 3959644179) (lf 3959644179)) (lf 106115288670369) (lf 66528037642343) (lf 3473751)) (node (lf 127004935774343) (lf 1053962173196812426) (lf 16040911023) (lf 3359103)) (node (lf 106114751733905) (lf 14832836821) (lf 136905574121656) (lf 1425443)))) (node (node (node (node (lf 1204363) (lf 15704809578) (lf 1204363) (lf 1204363)) (lf 837769598262853778) (lf 999917878962176198) (lf 139104060407996)) (node (node (lf 116558434312338) (lf 14362894422) (lf 116558434312338) (lf 116558434312338)) (lf 1414163272302936090) (lf 1135028616763703452) (lf 3391797)) (node (lf 10478164998020038606860) (lf 1745091) (lf 9150634525732254580904) (lf 3424615)) (node (lf 12416589993) (lf 663623) (lf 64329148555315) (lf 1876112))) (node (node (node (lf 92919001391241) (lf 1425509) (lf 92919001391241) (lf 92919001391241)) (lf 1396146674501828646) (lf 1117012018828214424) (lf 3187075)) (node (node (lf 118209782161559) (lf 119861129461846) (lf 118209782161559) (lf 118209782161559)) (lf 33539064504349) (lf 8634112179769926238370) (lf 3375425)) (node (lf 106113677861009) (lf 127008023044231) (lf 129207851638955) (lf 3285391)) (node (lf 1053937981793255562) (lf 50033618231379) (lf 66528306159701) (lf 117657945423896))) (node (node (node (lf 112159850864778) (lf 126456051843126) (lf 112159850864778) (lf 112159850864778)) (lf 35737953558569) (lf 122610245066907) (lf 3424537)) (node (node (lf 6789122479188201341064) (lf 138553095848026) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 139101174472861) (lf 1612345298024710182) (lf 3244363)) (node (lf 1384611) (lf 15638012041) (lf 139104396091627) (lf 3375481)) (node (lf 130853696299174) (lf 133605361344659) (lf 1135043461982748884) (lf 10469531676))) (node (node (node (lf 10403094675) (lf 133053390143546) (lf 10403094675) (lf 10403094675)) (lf 136901614297257) (lf 6241820701) (lf 3309861)) (node (node (lf 10404369013426366930962) (lf 136354877866086) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115489988768) (lf 66527500754985) (lf 3490139)) (node (lf 127005875298439) (lf 7315497035) (lf 62129722695729) (lf 3473791)) (node (lf 1466419) (lf 9003002018649834406036) (lf 1121530463204868280) (lf 12482723875)))) (node (node (node (node (lf 1597587) (lf 16241680498) (lf 1597587) (lf 1597587)) (lf 3825639475) (lf 999917328870719638) (lf 1949918)) (node (node (lf 1677910035) (lf 1876163) (lf 1677910035) (lf 1677910035)) (lf 103916399583387) (lf 14967062742) (lf 3506487)) (node (lf 121508719763613) (lf 1745101) (lf 1630362445917470794) (lf 3309929)) (node (lf 15637881001) (lf 663629) (lf 1666395641519685682) (lf 16241524850))) (node (node (node (lf 900812294115631238) (lf 16107552880) (lf 900812294115631238) (lf 900812294115631238)) (lf 101717107957927) (lf 51133398212635) (lf 3285391)) (node (node (lf 963853893275631750) (lf 128657222615126) (lf 963853893275631750) (lf 963853893275631750)) (lf 68723570860061) (lf 860261) (lf 3506497)) (node (lf 105563922038928) (lf 1646665) (lf 1062978719843958954) (lf 3482023)) (node (lf 7315234859) (lf 50033618214931) (lf 68727597867093) (lf 126454038577176))) (node (node (node (lf 936845489248239752) (lf 136351656640566) (lf 936845489248239752) (lf 936845489248239752)) (lf 66524279136281) (lf 999920078253801626) (lf 3375389)) (node (node (lf 7969822190145161576584) (lf 15705350250) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1581121) (lf 131407143526567) (lf 3457359)) (node (lf 56628540153895) (lf 7181393995) (lf 1080994218402152652) (lf 3539321)) (node (lf 62126769446953) (lf 1744981) (lf 70926621024313) (lf 10469810204))) (node (node (node (lf 12013723795) (lf 13087801408) (lf 12013723795) (lf 12013723795)) (lf 136902151184537) (lf 68725718556701) (lf 3309863)) (node (node (lf 120407060603019) (lf 136355146301546) (lf 120407060603019) (lf 120407060603019)) (lf 581699) (lf 108807751456828358694338600) (lf 3318163)) (node (lf 1384489) (lf 14027432139) (lf 13577380161132188991536) (lf 10470162460)) (node (lf 63225878454323) (lf 188022327492630) (lf 14020102025498824900700) (lf 1597475)))) (node (node (node (node (lf 11208417415) (lf 16912769148) (lf 11208417415) (lf 11208417415)) (lf 7852204085) (lf 119311441666201) (lf 8658067521)) (node (node (lf 3691175955) (lf 15705071722) (lf 3691175955) (lf 3691175955)) (lf 103366643826842) (lf 193522637176912) (lf 3391803)) (node (lf 8117414157133615939724) (lf 1630279) (lf 131407546245347) (lf 3457387)) (node (lf 58827831877675) (lf 7583965257) (lf 134706483585203) (lf 10200834072))) (node (node (node (lf 13624254603) (lf 102266795671606) (lf 13624254603) (lf 13624254603)) (lf 828762948696850582) (lf 1558296054712582170) (lf 3449251)) (node (node (lf 1253401) (lf 138552827412566) (lf 1253401) (lf 1253401)) (lf 68723839311917) (lf 1908965) (lf 3195205)) (node (lf 417827) (lf 14027399367) (lf 62129722712109) (lf 3473779)) (node (lf 7315365933) (lf 102158438002440724053245970) (lf 112434676543674628493180980) (lf 136349643374616))) (node (node (node (lf 1204243) (lf 13087752250) (lf 1204243) (lf 1204243)) (lf 66524816023593) (lf 6241869909) (lf 3408159)) (node (node (lf 6107144219) (lf 16242221170) (lf 6107144219) (lf 6107144219)) (lf 1441222253865304112) (lf 1044962122311188646) (lf 3342675)) (node (lf 96218610196615) (lf 129206375243915) (lf 16175194343) (lf 3391869)) (node (lf 132503030849705) (lf 7852499029) (lf 1693423836756508728) (lf 131951865233436))) (node (node (node (lf 14161436819) (lf 15369502784) (lf 14161436819) (lf 14161436819)) (lf 1116998273120665752) (lf 121510733455517) (lf 3326251)) (node (node (lf 837755303000948874) (lf 138554572243056) (lf 837755303000948874) (lf 837755303000948874)) (lf 1630403) (lf 132506789404841) (lf 3473761)) (node (lf 3825606697) (lf 14832771277) (lf 132507057660081) (lf 12214992950)) (node (lf 63225878437907) (lf 119311441748167) (lf 114852675792886373586534460) (lf 14362632278))))) (node (node (node (node (node (lf 1204359) (lf 15435874339) (lf 1204359) (lf 1204359)) (lf 133603213631667) (lf 122609976631495) (lf 139104597410012)) (node (node (lf 29139004497941) (lf 136352327729216) (lf 29139004497941) (lf 29139004497941)) (lf 32439015923739) (lf 139103053652125) (lf 3277107)) (node (lf 1286173) (lf 11953940565911115726914) (lf 132506789159081) (lf 3309923)) (node (lf 12416524455) (lf 8707854109071898132620) (lf 1085497268139327664) (lf 14362476630))) (node (node (node (lf 145140367032329) (lf 1597614) (lf 145140367032329) (lf 145140367032329)) (lf 31339772796967) (lf 977398781112287384) (lf 8657969217)) (node (node (lf 118207768879251) (lf 16643981379) (lf 118207768879251) (lf 118207768879251)) (lf 35738222026797) (lf 106994141352965631956762658) (lf 3178813)) (node (lf 88521223381137) (lf 12027736550504451858498) (lf 130307900137643) (lf 3244397)) (node (lf 129204361715851) (lf 131955422757008) (lf 133605831098546) (lf 105563317338136))) (node (node (node (lf 86321394720907) (lf 119858981978166) (lf 86321394720907) (lf 86321394720907)) (lf 100617260679318) (lf 121510733439179) (lf 3293449)) (node (node (lf 119307817394327) (lf 131956025983066) (lf 119307817394327) (lf 119307817394327)) (lf 106115557187741) (lf 1612345848116297798) (lf 3211591)) (node (lf 1859747) (lf 15638077641) (lf 110016382146554406048989228) (lf 3309941)) (node (lf 1071953480082866342) (lf 133605361377491) (lf 139104933028053) (lf 100066027552796))) (node (node (node (lf 3422773267) (lf 126456320278586) (lf 3422773267) (lf 3422773267)) (lf 106115288719513) (lf 68725718605901) (lf 3195173)) (node (node (lf 6107127827) (lf 128658296356966) (lf 6107127827) (lf 6107127827)) (lf 869298094524989600) (lf 62129454243913) (lf 3490135)) (node (lf 100617059360903) (lf 1679437) (lf 1080995317913796782) (lf 3383707)) (node (lf 132504104607913) (lf 16443449557) (lf 136905573990584) (lf 1425571)))) (node (node (node (node (lf 1335435) (lf 16107044899) (lf 1335435) (lf 1335435)) (lf 1089973376620322978) (lf 999917878962176150) (lf 1139544861982818492)) (node (node (lf 116558702747794) (lf 14630469699) (lf 116558702747794) (lf 116558702747794)) (lf 1414162721943142426) (lf 1135028616763637916) (lf 3359031)) (node (lf 121506840682651) (lf 1679561) (lf 9150666052578913616040) (lf 3457383)) (node (lf 11879653513) (lf 614471) (lf 63228563054643) (lf 15436218470))) (node (node (node (lf 110511187435657) (lf 1876142) (lf 110511187435657) (lf 110511187435657)) (lf 1396146674501828630) (lf 1794139) (lf 3195139)) (node (node (lf 118209782145171) (lf 14362124374) (lf 118209782145171) (lf 118209782145171)) (lf 68723570860085) (lf 8929260084949279064226) (lf 3408193)) (node (lf 88521156264080) (lf 1035945575462789314) (lf 1071986469458690250) (lf 3375473)) (node (lf 1053944578863022218) (lf 63227757764691) (lf 66528306159669) (lf 119856968712216))) (node (node (node (lf 112160656171146) (lf 128655075131446) (lf 112160656171146) (lf 112160656171146)) (lf 35737953558553) (lf 122610245001371) (lf 3490073)) (node (node (lf 7969714099905612644488) (lf 15435874405) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105565801365660) (lf 128108608643271) (lf 3293515)) (node (lf 1876137) (lf 1663051) (lf 132507057873101) (lf 3424633)) (node (lf 130853629149350) (lf 8043744303020015894674) (lf 2039929) (lf 13087506460))) (node (node (node (lf 12013707411) (lf 136351925076026) (lf 12013707411) (lf 12013707411)) (lf 136901614297241) (lf 8389369933) (lf 3326245)) (node (node (lf 102814874558611) (lf 138553901154406) (lf 102814874558611) (lf 102814874558611)) (lf 106115221553312) (lf 66528037642313) (lf 3539291)) (node (lf 6715398561535624495238) (lf 6241787981) (lf 62129722499121) (lf 3506559)) (node (lf 32439284441139) (lf 1761367) (lf 2072701) (lf 12483584058)))) (node (node (node (node (lf 873787397950750854) (lf 16643981347) (lf 873787397950750854) (lf 873787397950750854)) (lf 4094074931) (lf 136903762043093) (lf 8658067577)) (node (node (lf 3691192343) (lf 15435874371) (lf 3691192343) (lf 3691192343)) (lf 102816351084699) (lf 193522637176912) (lf 3522871)) (node (lf 121508719730837) (lf 1876173) (lf 1630362445917470762) (lf 3342697)) (node (lf 15637749897) (lf 663625) (lf 1666395090623021106) (lf 16644178040))) (node (node (node (lf 900812294652502150) (lf 16241770610) (lf 900812294652502150) (lf 900812294652502150)) (lf 101717107957911) (lf 50033349713947) (lf 3293443)) (node (node (lf 963870386017198226) (lf 131955757547606) (lf 963870386017198226) (lf 963870386017198226)) (lf 35738221977629) (lf 893029) (lf 3522881)) (node (lf 1335331) (lf 5436416071) (lf 1071985919098699946) (lf 3506545)) (node (lf 4094042157) (lf 63227757748243) (lf 68727597867061) (lf 128653061865496))) (node (node (node (lf 936845490254913676) (lf 138550679928886) (lf 936845490254913676) (lf 936845490254913676)) (lf 35737953542169) (lf 990912328639266970) (lf 3490077)) (node (node (lf 7969822190145161560200) (lf 16107044965) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35738222010417) (lf 127008828350631) (lf 3490127)) (node (lf 1324087979945549858) (lf 12175328519691929477186) (lf 1135037413930598604) (lf 3187075)) (node (lf 1369155862660481064) (lf 6241820755) (lf 1693423836756607080) (lf 15369207836))) (node (node (node (lf 14161207443) (lf 117660629778496) (lf 14161207443) (lf 14161207443)) (lf 136901614182553) (lf 68725718491165) (lf 3162411)) (node (node (lf 120409073885339) (lf 138554169589866) (lf 120409073885339) (lf 120409073885339)) (lf 614467) (lf 108807751488355205353373736) (lf 3375457)) (node (lf 3288670247) (lf 14832738507) (lf 13577380161132188794928) (lf 1179683)) (node (lf 32439284424723) (lf 188022327394326) (lf 14020102025498824900668) (lf 1335363)))) (node (node (node (node (lf 13355901063) (lf 12215238710) (lf 13355901063) (lf 13355901063)) (lf 4094074901) (lf 136903762043033) (lf 8658034801)) (node (node (lf 5838659603) (lf 16107044931) (lf 5838659603) (lf 5838659603)) (lf 103366643761306) (lf 23623368784) (lf 3440955)) (node (lf 8117414155484147122316) (lf 5839069255) (lf 131407546245323) (lf 3506539)) (node (lf 1342104577746755618) (lf 132505178579089) (lf 134156727894226) (lf 10939990040))) (node (node (node (lf 11476885643) (lf 105565330604086) (lf 11476885643) (lf 11476885643)) (lf 101167352135846) (lf 1558295504352788506) (lf 3482023)) (node (node (lf 1261021641035644936) (lf 14630559834) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 68723839311901) (lf 1941733) (lf 3227973)) (node (lf 811043) (lf 14564270279) (lf 68726792478797) (lf 3506547)) (node (lf 97318524510375) (lf 102158438020455122562727954) (lf 112434676557187076642734132) (lf 138548666662936))) (node (node (node (lf 1812111379) (lf 117660227125306) (lf 1812111379) (lf 1812111379)) (lf 66524816023577) (lf 6241869901) (lf 3440927)) (node (node (lf 32437539397651) (lf 16643981413) (lf 32437539397651) (lf 32437539397651)) (lf 1441222253865271344) (lf 1071984270166769830) (lf 3359063)) (node (lf 127005338443943) (lf 129207314768011) (lf 16175194287) (lf 3416479)) (node (lf 106114751783057) (lf 14564368595) (lf 136905641238745) (lf 133051376877596))) (node (node (node (lf 7748434236364146507923) (lf 126456722931776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1531963) (lf 139103053766861) (lf 3178801)) (node (node (lf 981870491076804746) (lf 136355683172466) (lf 981870491076804746) (lf 981870491076804746)) (lf 1663171) (lf 136904835915977) (lf 3490145)) (node (lf 3288670217) (lf 15906513101) (lf 1085498367919587536) (lf 12483428410)) (node (lf 92484965266054652776169490) (lf 119311441748119) (lf 139104664527069) (lf 14630469667))))) (node (node (node (node (node (lf 1335431) (lf 15436374118) (lf 1335431) (lf 1335431)) (lf 133602945163411) (lf 122609976631447) (lf 139104597409980)) (node (node (lf 86321931657363) (lf 138551351017536) (lf 86321931657363) (lf 86321931657363)) (lf 1414163272303001642) (lf 1135028616763703500) (lf 3309875)) (node (lf 51131384569877) (lf 1646787) (lf 136904835670185) (lf 3342691)) (node (lf 11342766217) (lf 5436432455) (lf 1990771) (lf 14630912090))) (node (node (node (lf 84122371432583) (lf 14362722390) (lf 84122371432583) (lf 84122371432583)) (lf 31339772796951) (lf 1117012018962530456) (lf 1056833)) (node (node (lf 100615582834823) (lf 16644595832) (lf 100615582834823) (lf 100615582834823)) (lf 35738222026781) (lf 106994141370980030466244642) (lf 3277117)) (node (lf 106113677893785) (lf 127008023060679) (lf 131407411962059) (lf 3309933)) (node (lf 129205167022219) (lf 131955422724240) (lf 2007157) (lf 10201096216))) (node (node (node (lf 112710479126669) (lf 12214640694) (lf 112710479126669) (lf 112710479126669)) (lf 1515577) (lf 121510733439131) (lf 3211543)) (node (node (lf 119307280507017) (lf 133055537627226) (lf 119307280507017) (lf 119307280507017)) (lf 139101174472891) (lf 1612345848116297766) (lf 3342663)) (node (lf 434221) (lf 15638143177) (lf 110016824868412175078228012) (lf 3342709)) (node (lf 1071953480082866342) (lf 120410953375891) (lf 1117027414004498644) (lf 102265050841116))) (node (node (node (lf 5570256915) (lf 128655343566906) (lf 5570256915) (lf 5570256915)) (lf 136902151184567) (lf 68725718605853) (lf 3227941)) (node (node (lf 6107389979) (lf 131956831289446) (lf 6107389979) (lf 6107389979)) (lf 106115490054320) (lf 62129454243881) (lf 3359067)) (node (lf 127005875364007) (lf 5436448843) (lf 1974385) (lf 3408255)) (node (lf 132503030800529) (lf 16443482325) (lf 1121530463204868280) (lf 12214255651)))) (node (node (node (node (lf 1597579) (lf 16107462768) (lf 1597579) (lf 1597579)) (lf 1089971177395601554) (lf 972895731106496662) (lf 3129472)) (node (node (lf 116558702772373) (lf 14631329882) (lf 116558702772373) (lf 116558702772373)) (lf 103916399648939) (lf 1135028616360984732) (lf 3408183)) (node (lf 103914386186389) (lf 1745097) (lf 1925227) (lf 3506535)) (node (lf 15637815465) (lf 183623811153990) (lf 1666395641519816786) (lf 15704653930))) (node (node (node (lf 110512261243017) (lf 15436464230) (lf 110512261243017) (lf 110512261243017)) (lf 1396146674501730326) (lf 51133398278219) (lf 3227907)) (node (node (lf 118209782145159) (lf 15369683030) (lf 118209782145159) (lf 118209782145159)) (lf 33539064438813) (lf 8929278099347788546210) (lf 3440961)) (node (lf 105563922071704) (lf 963880284776317062) (lf 1071986469458690218) (lf 3408241)) (node (lf 3288703019) (lf 63228026200147) (lf 68727329415253) (lf 10201374744))) (node (node (node (lf 792721505079361672) (lf 131953610063926) (lf 792721505079361672) (lf 792721505079361672)) (lf 66524816023607) (lf 999920078253867210) (lf 3522841)) (node (node (lf 7969822190145161576596) (lf 15436914790) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 138551351550138) (lf 128108608643239) (lf 3342667)) (node (lf 15302197410) (lf 6107537483) (lf 139104127639757) (lf 3449251)) (node (lf 1450033) (lf 8929188018558074372242) (lf 70926621122617) (lf 117658213859356))) (node (node (node (lf 14161191059) (lf 138550948364346) (lf 14161191059) (lf 14161191059)) (lf 106115288604825) (lf 6241755165) (lf 3162407)) (node (node (lf 120407060603027) (lf 131957099724906) (lf 120407060603027) (lf 120407060603027)) (lf 869298094524989600) (lf 66528037642281) (lf 3244381)) (node (lf 8486285992611741450374) (lf 7315529805) (lf 62129454063665) (lf 3539327)) (node (lf 63225610018867) (lf 47834326425623) (lf 68727329366109) (lf 12885426211)))) (node (node (node (node (lf 11208302727) (lf 16644333688) (lf 11208302727) (lf 11208302727)) (lf 7852171315) (lf 119311441764505) (lf 8658067569)) (node (node (lf 5838675991) (lf 15436636262) (lf 5838675991) (lf 5838675991)) (lf 846779546229620890) (lf 23623073872) (lf 3211577)) (node (lf 8117288054694580748428) (lf 1876181) (lf 1630362445917274154) (lf 3359083)) (node (lf 8560118009301034123400) (lf 925777) (lf 134706483716307) (lf 16912613500))) (node (node (node (lf 10403029131) (lf 16644423800) (lf 10403029131) (lf 10403029131)) (lf 101717107859607) (lf 1558296054712647754) (lf 3326211)) (node (node (lf 963870386017198214) (lf 133055269191766) (lf 963870386017198214) (lf 963870386017198214)) (lf 68723839311925) (lf 958565) (lf 3547567)) (node (lf 319523) (lf 7047028807) (lf 1941613) (lf 3391859)) (node (lf 3288702989) (lf 63228026183699) (lf 66528305913909) (lf 131951596797976))) (node (node (node (lf 936845490254913672) (lf 105565599039546) (lf 936845490254913672) (lf 936845490254913672)) (lf 66524816023605) (lf 999919527894007962) (lf 3522845)) (node (node (lf 1269787) (lf 16108003440) (lf 1269787) (lf 1269787)) (lf 11806492703664571351088) (lf 1071984270166999238) (lf 3162451)) (node (lf 1324114368224616482) (lf 129207314784459) (lf 1135039063399366860) (lf 3219847)) (node (lf 106114751783081) (lf 7852433491) (lf 13872528070710125199416) (lf 126454307012636))) (node (node (node (lf 12013756563) (lf 119859653066816) (lf 12013756563) (lf 12013756563)) (lf 1116998273120780456) (lf 105181121517887267174711324) (lf 3244331)) (node (node (lf 120409073868947) (lf 133057014022256) (lf 120409073868947) (lf 120409073868947)) (lf 680003) (lf 136905372803303) (lf 3408225)) (node (lf 3825541159) (lf 15906480331) (lf 13577380161131920359472) (lf 1335440)) (node (lf 63225878470707) (lf 1540278906820018198) (lf 14020102025498824769596) (lf 1597603)))) (node (node (node (node (lf 13356032135) (lf 12483674170) (lf 13356032135) (lf 13356032135)) (lf 7852236853) (lf 136903762026649) (lf 1056889)) (node (node (lf 5838921751) (lf 16107724912) (lf 5838921751) (lf 5838921751)) (lf 102816283967642) (lf 1859683) (lf 3473723)) (node (lf 8117414157133615890572) (lf 6912811079) (lf 131407546245291) (lf 3539307)) (node (lf 1342130966025822242) (lf 132505178546321) (lf 134156727894194) (lf 11678187544))) (node (node (node (lf 13624369291) (lf 12214362166) (lf 13624369291) (lf 13624369291)) (lf 101167352135830) (lf 122610379350227) (lf 3514795)) (node (node (lf 1261038683667218452) (lf 15369715802) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 68723570745373) (lf 2007269) (lf 3260741)) (node (lf 1368227) (lf 15638012103) (lf 68726792478765) (lf 3539315)) (node (lf 131403519221931) (lf 120410953392339) (lf 139104933028083) (lf 10469269532))) (node (node (node (lf 1812127763) (lf 119859250413626) (lf 1812127763) (lf 1812127763)) (lf 94298575369917379513745432) (lf 8389369947) (lf 3490079)) (node (node (lf 50029725442067) (lf 16644874360) (lf 50029725442067) (lf 50029725442067)) (lf 106115557171377) (lf 1071983720075411622) (lf 3408215)) (node (lf 100616656707719) (lf 981896882577490058) (lf 16040943847) (lf 3473789)) (node (lf 132504104607919) (lf 14832804051) (lf 136905641107641) (lf 136349911810076))) (node (node (node (lf 1220629) (lf 128655746220096) (lf 1220629) (lf 1220629)) (lf 33539064487979) (lf 121510733389981) (lf 3211569)) (node (node (lf 981886983818403986) (lf 138554706460786) (lf 981886983818403986) (lf 981886983818403986)) (lf 1728707) (lf 136904835915945) (lf 3514795)) (node (lf 7046832169) (lf 15906611405) (lf 1085498367919587504) (lf 12886081600)) (node (lf 92487031301390908245950482) (lf 122610110881991) (lf 139104664527037) (lf 14631067738))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x151a481c3c50815 0xe5c1c74905896a 0xbcc17c84c4920f 0x8fc2cd840c9213) (w 0x4dc09e84c69217 0x243e1a18318921b 0x1962488c7650e11 0x245635589138eca)) (q (w 0x1d9435549178246 0x246e07381229233 0x1ad248ec8c910da 0x1d3c3a646b58c82) (w 0x10aa490c6af123f 0x19043a949238686 0x135a3a9c6610bb2 0x106c18c49258952))) (q (q (w 0x24a63a786f8924f 0x24ae24e874d8e9a 0x138c2ea492d8bb2 0x23040738864925f) (w 0x24ce48986f49263 0x190e32187630c1d 0x1bd249ac7650e95 0x1d943b149378eca)) (q (w 0x24ee30786f51273 0x24443a5493d893a 0x24fe271892f098a 0x19aa34cc7650d31) (w 0xc140a486c10de6 0x250e31e870c9283 0x61411f49458996 0x24e649c874a928f)))) (q (q (q (w 0x252e49789498c1e 0x14b24a6c9350d19 0x8fa4a7c2fd0602 0x6242864951848e) (w 0x25561b9890e92a7 0x1d8c4abc7650e59 0x19824acc60f0aee 0x1d24392495b8c82)) (q (w 0x151e18285470d7a 0x90a4aec1a30399 0x1f6a4afc0a702ca 0x183a4b0c8c508c2) (w 0x19043b749638eda 0x259e33089658c1e 0x8fa4b4c2a70fb5 0x544122496b8122))) (q (q (w 0x2a4208496d8996 0x25c637a849c92df 0x25ce0a182090029 0x7fc33187550d05) (w 0x93c11546838292 0xb5e15482d692eb 0x18542da82ad0be9 0x5e00b803492ef)) (q (w 0xd62b889570e11 0x15f24abc6990d55 0x59c26c49798a96 0x25f620e85e892f7) (w 0x21ba4bfc5bf0b41 0x215a4c0c887058a 0x26064c082cb0592 0x260e3ad875d0ded))))) (q (q (q (q (w 0x261644587fb0029 0x1acc4c3c6ff0df9 0x1b4e39986d29313 0x1b524c5c1e505d9) (w 0x18ec34846d58dfe 0x1a46499849a8c77 0x263607780f30029 0x1bd44c7c7650dcd)) (q (w 0x1a6e3ae869a9323 0x189c42b49938cb6 0x1fb44c6885e932b 0x1ffc00a499790b6) (w 0x3b407887ff911e 0x524cbc99701ea 0x524ccc81b1152 0x523f8c8730fe2))) (q (q (w 0xba23f6c85b0fda 0x1da4307499b85a2 0x25964b28694933b 0x249a4cfc26f029d) (w 0xb343034927882e 0x40400580fe9343 0x3c00980fa81ff 0x200e40180148203)) (q (w 0x268e17e82ff089d 0x18124d2c7650d19 0x1b824d3c4bd097e 0xfd432e89a98e9e) (w 0x26b63b286dc9357 0x2e24d7c63b0cb9 0x1fa400a49b180e2 0x93c45c47e99082)))) (q (q (q (w 0x9124d9c8751086 0x11f418c49b582ce 0x26e64d686f4936f 0x197a4ddc75d0eb5) (w 0x10742f2463f8c7e 0x26f60c4814e8cbf 0x52434b87570cc9 0x2706136823e937f)) (q (w 0xb1c471881b133d 0x238c40d814e9387 0x80431986849037 0x75c41c46338cd2) (w 0x1fec0a749c59036 0x1ae418247fb915e 0x5040a18298938f 0x12f425f86069393))) (q (q (w 0x267e4e4899f1397 0x19b24e4c26f1036 0x73231cc1490c72 0x16fc2f2466d8342) (w 0x17a425f89bc939b 0x167a4e7c13f0bca 0xb1c14d49d1897e 0xa6c01e829893a7)) (q (w 0x26264c482da93ab 0x275e09f81430489 0x104a4ecc1a30389 0x14c24edc2fb05fe) (w 0x26a41fa49dd8346 0x27860ef82e693bf 0xa24347c69b0d1d 0x16fc2cf49e38462)))))) (q (q (q (q (q (w 0x279e254852e93cb 0x1b424f4c1670395 0x27b637a89eb8eca 0x22124f7c75d0dd1) (w 0x22c24f8c61b0c2a 0x22124f9c8b509ee 0x214a4fac6270c3e 0x59c0e649f78c3e)) (q (w 0xb6c48c876293f3 0xa9c43549fb8c1e 0xc0426f49fd8fba 0x138c26449ff85f6) (w 0x23744df82609403 0x26fe308866c84c3 0x280e3f288250029 0x275e4ed89d70029))) (q (q (w 0x1672502c61f11d5 0x722503c4b9097e 0x4fc0b74a098342 0x15fc1a2850a82df) (w 0x75c0e54a0b8b02 0x3643eb4a0d82b2 0x1bfc3b64a0f90ca 0x188c30f88f89423)) (q (w 0x12ec25f85e29427 0x28c101823e942b 0xd0c1a38582942f 0x286e31e87309433) (w 0x287625e837d0aad 0x72a50fc7650e2d 0x1d3c39c4a21839e 0x288e01c804e8e73)))) (q (q (q (w 0x1c5e16c89190e2d 0xa2248cc4bd0aa9 0x62c3fd495792ae 0x289e3aa8628944b) (w 0x28a60a480010cc6 0x1cda515c5ab0bb1 0x1aac16d47378eba 0x23cc127887e945b)) (q (w 0x28c60f5823a945f 0x18a631586290001 0x164a315c9bb0e5d 0x25342ed45938b52) (w 0x93c3dd494d845e 0xb441734a33849a 0x93c4104a3583ca 0x19043514a37903a))) (q (q (w 0x28e62d485f68c83 0x12b251dc2530bb1 0x1d62256c1450972 0xfc29a46998d32) (w 0x130c1154a3d807a 0x290627185da947f 0x1ac2521c54b0a5d 0x169c302463d8c7a)) (q (w 0x29160d181c88d63 0x182231ec63d0e61 0x8aa523c5a70542 0x152c302468f8d1e) (w 0x21cc12788a69493 0x29360fb85949497 0x113c4dbc479136d 0x3dc1e38456949f))))) (q (q (q (q (w 0x294e1f285c694a3 0x29562c785370d61 0x182252bc4470539 0x296e22c8a598b4e) (w 0x1c6a52ec0f708a1 0x60c0e4471b8e66 0x29862e3860494bf 0x1c62531c1f70511)) (q (w 0xf841e747198eba 0x299e13182e694cb 0xa1a534c1d90395 0x14dc2be4a6b8c82) (w 0x29be0e7858294db 0x29c617e82ff08ad 0x1ae436bc7550dad 0x29d627084c494e7))) (q (q (w 0x1822364c7550d91 0xcfc0cb4a77858e 0x14e42fc4a798682 0x29f6129888494f7) (w 0x1c2a53fc3c508ad 0x7c2094a818e9e 0xf8c18c4a838036 0x21f425084ca950b)) (q (w 0x24d649a86d0950f 0x15f42c0818f0a15 0xf941a483189513 0x2a362e485e09517) (w 0x2a3e43e84a110fd 0x178252aca550a25 0x1422548c4e10b4e 0x2a4e2f085e50326)))) (q (q (q (w 0x5ba54ac71b0a2d 0x2a6611f8a97830a 0x1e7400a4a9b848a 0x289c35c479d8f52) (w 0x12aa35cc3050002 0x28a2513c5630ac2 0x172a0f6c1ed03ea 0x52c00a4a9d8c02)) (q (w 0xba40c582788297 0x127c2cf4a9f85d6 0x2a8e10282449543 0x1612552c205053d) (w 0xa843054aa7839e 0x2aae1f286049553 0x1782556c6410511 0x12e42554aaf8a0e))) (q (q (w 0x186431388868957 0x2ace19e832e9563 0x12324c4c9890931 0x1cd2245c48b0626) (w 0x6140a7448d8dfe 0x2ad6102823f048a 0x114a55bc3c50819 0x25ba55cc47d06ae)) (q (w 0xf9c2ce496f924e 0x2af61e184511577 0x2afe28384190bc1 0x2b062f081930bc9) (w 0x2b0e209833d0819 0x522562c6091071 0x157c4f346338c66 0x2b4057801493cf))))))) (q (q (q (q (q (q (w 0x2b264998498958f 0x2b2e22b837508a1 0x1692566c0970245 0x1d7432d4acf840a) (w 0x183c49c85d895a3 0x1262569c5a91273 0x27bc3b34ad59276 0x117c56bc60f086e)) (q (w 0xd3c35c4ad98c32 0x2b76254859c95b7 0xd824c9c9930515 0x2b7e228844f007e) (w 0xb62570cac1029d 0x1552571c61b057a 0x1894307455586fe 0x1464142859495cb))) (q (q (w 0x2ba60f2857e95cf 0x160a575c5390a25 0x2bbe3088aed89ee 0xfd44dcc9b90939) (w 0x2bce09382e895e3 0x10ec48d8ad10dd1 0xeac35c46e981ce 0x1dac3074ad18766)) (q (w 0x1c3457ac7330ed7 0x2be6270858295ef 0x97416e85db039e 0xd4c06d843a95f7) (w 0x2bfe2aa857c95fb 0x48a580c9330939 0x24ac2ed4b0381b2 0x25c4d5492b89c6)))) (q (q (q (w 0x117c21d4b05959a 0x297e52f81cc960f 0x10e4584c9910931 0x2c362a7852c9617) (w 0x167a246c48d0df9 0xe6c2b84b0f840a 0x17fc2ab4b1189ca 0x82c0c1829d0b06)) (q (w 0x53a589c61102da 0x16742d28b1302c2 0xcfc19d83cd09b2 0x1844297832f061e) (w 0x26f426f4b138952 0x20b43f289bd89ae 0xb6258ac4a90c22 0xb141508821146e))) (q (q (w 0x207c3e18ab5053a 0x1b9c58380e701b6 0x1d643ae87650d5a 0x187c22f85f30eb6) (w 0x17042e188371072 0x10242ce83190b4e 0x2c545898405064e 0xd6c01f85371052)) (q (w 0x14d4297834d06ba 0x1844412882d0fca 0x82a356c00b0952 0x12a435685a5034e) (w 0x1e7a356c00b0fca 0x24404a840f082e 0x7ac349822c8dcf 0xf9432685a10dfe))))) (q (q (q (q (w 0x2c4129840f0182 0x2ad640e86e70f3e 0x8b2583c1eb0b41 0xac0a7496592ca) (w 0x2ad441687e50ef2 0x1ab419880230016 0xe3a011c493104a 0x2ad624e89ed93da)) (q (w 0x11424c84610f85 0x1d9402187790dea 0x148c0f5822d0d1a 0x103c1f2859d0b42) (w 0x169c583468d812a 0x1d2c34985d9045a 0x1b7437287650dfe 0x1a34413832307ea))) (q (q (w 0x20bc00580b1012a 0x20743cf82530d5a 0x1d9432981088d1b 0x48c14e86590542) (w 0x36c23085230416 0xfa43e1859d0b42 0x1fe3f2807f0112 0x36c329c9670245)) (q (w 0x494583c7c30cb3 0xe8203fc07f01aa 0x11402780510af6 0x1fc0618b070626) (w 0x1b9c01187790016 0x1a3440e8417081e 0x209435683311052 0x13e2a588388047)))) (q (q (q (w 0x2082011c0230925 0x9c40a7407f83d2 0x91c11640c39042 0x1c3c26284e10bc6) (w 0xfd437286ff0d26 0x2c1e0f5881d0d1b 0x2c1c20f80990f3d 0x2b8420a88270646)) (q (w 0x17042ce85a1093e 0x20bc40e882d0fca 0x13e0278832960f 0x1262589c61d0c2a) (w 0x27c1fa86e11252 0x115441384590646 0x20dc58980230922 0x2074356882f160e))) (q (q (w 0x24a614f881e8047 0x13e3118619009d 0x2b82580cb010245 0x15c2583c5c1082a) (w 0x1b9c3294b15872e 0x1e7c04c868c962f 0x16840f58ae1083e 0x20bc41687e50b82)) (q (w 0x26ac091468d903a 0x35c58cc09f1357 0x2c5c4138323104e 0xcc401180d7103a) (w 0x2c5e356882f104a 0x2c1c41383230d19 0x127c58b8b13106e 0x20bc011803d0a6a)))))) (q (q (q (q (q (w 0x184441687e50d5a 0x1f0c02280428047 0x148c56a84610ef2 0x20a420783e50b3a) (w 0x69c55240438922 0x48c04880428d1b 0x1a344b3881f01ce 0x209419884911052)) (q (w 0x13ec26c40438046 0x53c2ab81610d1b 0x1f94254859d0b86 0x1ab63088313105a) (w 0x1bd458bc3950939 0x11743618765060a 0x183c56a86a90ec6 0x1e7c04980010c6e))) (q (q (w 0x208c048840f082e 0x20a41e9882b0fc6 0x10c06b86530922 0x8c35688250662) (w 0x2c6e0f182ec8087 0x2c7624e83971065 0x1d9441c86f50a96 0x183c56a876308be)) (q (w 0x2c862168492963f 0x1154591c45915a9 0x2c9e5908b259052 0x2ca638284a70989) (w 0x552593c043164d 0x1c3c26584c502f2 0xef41f886e50dfe 0x1bcc35486730db6)))) (q (q (q (w 0x27400086350c6e 0x10b44d587e31046 0x209c19180d70926 0x127c11183d30b0e) (w 0x20bc308803d0a6a 0x8c0218b270d5a 0x1d9c3074023809e 0x1ab63ad875d0087)) (q (w 0x4743e149ab8bea 0x17cc2fa84670542 0x183c3b187650eb2 0xf9c41b88391626) (w 0x169c2e085c307d2 0xfc29088290b3a 0x14dc011835d0076 0x183c50886e48047))) (q (q (w 0xc8c593c3f51423 0x1694291829e9657 0x48c40f80d712e6 0x20a437389671236) (w 0x209401184910662 0x2cb64b3891a8dcf 0x2b52592cb1f1649 0x26343e18b2f88e2)) (q (w 0x20943f28b211052 0x1dc2d085c31072 0x8c00a86e7164a 0x6a2598c7e5104a) (w 0x18442d2853512e6 0x2b1c198840e9667 0x1bfc37283f4958f 0x1f40488b26966b))))) (q (q (q (q (w 0x1f944128015040e 0x2cdc0388a9a966f 0xfa456388270646 0x207410385a107ca) (w 0x12a4417804f1662 0x209401180151666 0x27c4ef4ac78fca 0xc8c4efc60f0ed2)) (q (w 0x20bc37388271663 0x1f9400a8207103a 0x16942e088371626 0x2b1c41285210b3a) (w 0xcbc4de46e78046 0x14841af86e70922 0x20b43f28023158e 0x8e3088313104a))) (q (q (w 0x20e4373c2c90f85 0x2b144dec45f08c2 0x2440674ac588be 0x1ab42f94ac78f3e) (w 0x2cde13482429667 0x117c56a4b3982be 0x29c59c814e9677 0x11645624b398f3e)) (q (w 0x2cf61628af2958b 0x1d9e3ad875d0ecd 0x2c7e2488b1f1051 0x1e7a361c6c30609) (w 0x1bdc24c4b3f819e 0x2cca5a0c75b0eba 0x170c41c8b4388be 0x57c0a74b458b4e)))) (q (q (q (w 0xfd412380910486 0x1d3c3a586e10bb2 0x183c3b187690eca 0x1b8641687e50b4e) (w 0x2c9406b8b051671 0xc8c40e882d0fca 0xb2c5794b25904e 0xc8c4ef8b2495e7)) (q (w 0x20bc0118b1f104e 0xc4c412835e963f 0x17043708836964b 0xb143e146e18b3a) (w 0x17642fd8a3708e2 0x1b743b2874b0eb2 0x27c14e83f50542 0xc8c370881d0416))) (q (q (w 0x2c94248844d104e 0x17042e188371072 0x14942ce85a50b4e 0x1f944178b1f0a42) (w 0x8c00280030a6e 0x155c0b1868c889b 0x7c26c4163829e 0x16742e181628a4b)) (q (w 0x11320b1c3130952 0x18440118163009e 0x1312011c82d0fca 0x58e41984e315ee) (w 0x1312226c0ab0f3d 0x146c3094035806a 0xf94346c59d0bf7 0x2c7e04c8af095ef)))))))) (q (q (q (q (q (q (q (w 0xd627183970069 0x17e2592c6ff0dc9 0x1a323b3c60f0ece 0x25ca59cc537168a) (w 0x2cc440e4b47834e 0x2ce44144b31905e 0x2c0d44b398046 0x19043b74b498416)) (q (w 0x2d36307828d1697 0xacc14486990bf1 0x1dc00a80f9103e 0x26343e180d703d6) (w 0x20e42d087e5104a 0x113c22c847907ce 0x8c29b8b3908ae 0x8c28e86128d33))) (q (q (w 0x1ad457146998d32 0x1adc34a498d8e02 0x26412989648d2b 0x2d3e57d88209673) (w 0x2d46205801d0819 0x16643704af795ee 0x1b8641783230d32 0x8c37085fb0b49)) (q (w 0x1a6457b88270d1a 0x2bdc4138b310046 0x2b822fdc0230d32 0x1a66416868d8fca) (w 0x1b861fa87330dc5 0x1cce2b8848d0929 0xb9a57bc2950351 0x8c3094b3183ca)))) (q (q (q (w 0x20ca011c5fb0abe 0x186441c45fb8c46 0x8e027802296a7 0x102a027c3970929) (w 0x1de25aacb510662 0x17a25abc1cf00aa 0x169c5994b5984d6 0x20e430b859d16b7)) (q (w 0x1db457280c296bb 0x1bf427086ff0bc6 0x20b43f284950e66 0x2bd439840c39066) (w 0x138c3b6c5710e63 0xe5c0618ae5906e 0x20cc30b8b5d0b32 0x14dc41c845f105e))) (q (q (w 0x8c18c854f0a9a 0x168257ac82d104a 0x14dc22f8af516b6 0x20e42a688330c2e) (w 0x209401183190a9e 0x1b843864af5905a 0x8fc0a880910996 0x1b860a7826b047a)) (q (w 0x169429a803d15ed 0x1da454084c48e1b 0x178c57bc60f09c2 0x10944ef881d04da) (w 0x185c41685991526 0x127c41788271066 0x1b844ef881c96b7 0x127c01a883716b6))))) (q (q (q (q (w 0x124441383230e1a 0x20a422784550c22 0xddc29b87e515ea 0x20e4419861706fe) (w 0xc642a6882f0a9e 0x1c3641688250046 0x2d2257ac3970e65 0x136400f8161168e)) (q (w 0x53c2e584ff09ae 0x157c2ce85a50a6a 0xddc2a7870d0952 0x20b43f280230632) (w 0x166c0614023904a 0x13a061c8330c46 0x17cc3ad875d0dee 0x167a386c6230b4e))) (q (q (w 0x1c34309851b0186 0x20cc0118537072e 0x146e4c8849a8187 0x30a386c26d0f3d) (w 0x30e2a7883908be 0xc641ee83e11525 0x8c412882d0186 0x188c1cb876c8187)) (q (w 0x20dc27185370eb7 0x30e41788330186 0x30c5a3c5590c25 0xe5c4dc83f08187) (w 0x8c1d483231373 0x18644198b49905e 0xc642a6854f1072 0x209c41688250786)))) (q (q (q (w 0x8c0618829078a 0x2d7604f81228187 0x2b925afc9490bb5 0x1ab42f985a71526) (w 0xe5c2a7883908be 0xf041fc88290632 0x14dc412882d0922 0x188c061882f0046)) (q (w 0x188c5a440c39066 0x30e06188271066 0x16ec36086f30e89 0xe6410d8ae5860a) (w 0x2c442b885d50bb6 0x138c311872d0e96 0x2d8627184c49693 0x8f25b1c18b0485))) (q (q (w 0x28441f84b6584c6 0x209c1d4832316cf 0x30c2a683190782 0x20bc011882d104a) (w 0x2c4c570883696d3 0xc641ee83e116d2 0x20b43f280c30a9a 0x8fa061c023104a)) (q (w 0x157c3094b6980ea 0x17a25b6c0c316d7 0x2dbe27f84d9030a 0x101426b84e115e9) (w 0x13fc0b084d895eb 0xc641ee8ae096e3 0x20725b9c54f0b7e 0x1af4182470d8e1a)))))) (q (q (q (q (q (w 0x14dc2d38b428d7b 0x20940118b731072 0x155a5a1c7e5105a 0x1ec57a83cd0626) (w 0x12a429b8b430b3e 0x2db441980c30abe 0x2dcc41c845f085a 0x1f9441688250046)) (q (w 0x2d0e27f814e95eb 0xea44dc831b09ae 0x8c061855f0952 0xf1441387e5105a) (w 0x20cc0118af51052 0x15c431585f29373 0x136400f832e8c57 0x254c26f4af589ae))) (q (q (w 0x13842b8495389ae 0x1d943968af5072e 0x101441383f10dba 0xea429b882516da) (w 0x254c18d88330046 0x30c254855f1372 0x13dc2f049b9905a 0x2bd427d814e96db)) (q (w 0xf042af84a916eb 0x1f944dc854d0632 0x30c0118825105a 0x20dc5b98b528187) (w 0x20b43f280c31626 0x90a011c023104a 0x24ec24a40c384ce 0x26e2589c45f1373)))) (q (q (q (w 0x16fc5a9c60508b2 0x8c5b9cb131072 0x18125bbc833072e 0xe5c4dc4b798b7e) (w 0x113c5bec45916f7 0x2ddc5bfc82906ae 0x20cc41688250632 0x2e06133882096ef)) (q (w 0x1d945c1c6f50929 0x2c8c5bc4b858ec6 0x20a41cb8b72970f 0x20cc0118b770922) (w 0x2dde1cb8b8496e7 0x117c5c2cb7b1065 0x209418c8b7f1713 0x20cc3118833105a))) (q (q (w 0x20e45be8b7896ff 0x8c419862316fe 0x13943798b2896fb 0xecc0008ad10c6a) (w 0x1d9438786dd07e2 0x125437e86f50dfe 0x1422594c3970646 0x2e2e2f48b7f8312)) (q (w 0x20a25c6c62316f5 0x2de422c89b71652 0x39c21d4b8f9072 0x188c5b98b209723) (w 0x277a590cb7d1066 0x20bc19188330c46 0x1b8610286e09727 0xa2c11e82a91701))))) (q (q (q (q (w 0x132c06b8b5b02a2 0x1164351870b08aa 0x1da45bb86b70e9e 0x1b8440f860f0ede) (w 0x6641918b93103a 0xd5c2968531093e 0xc643f28b211052 0x2dcc413882d104a)) (q (w 0x20bc01188330c46 0x209c5c78b7d0c22 0x1f8c411862316e6 0x8c28785871056) (w 0x209418c8365105e 0x10aa351c833105a 0x1b8620584130156 0xc7c360c6c10609))) (q (q (w 0x127c33584c50de6 0x16d40bd859d0292 0x176c2bb85a70b66 0x1d443878735125e) (w 0x12542a186fd0dfe 0xe5c271861d0e66 0x20a41ab844e8b67 0x208c2d9845908be)) (q (w 0xd94417882b0fc6 0x20cc41688250632 0x16722dac6a3106e 0x13142d38751893e) (w 0x1d3c3a5870b125e 0x18743b187690eca 0x172c2ce470b89c6 0x1874385860e8ed3)))) (q (q (q (w 0x125422c86048e17 0x1c242d387650dea 0x138c30e84c5127e 0x2c864198397105e) (w 0x125449784590d61 0x1ac630e86f50e96 0x187401183970c86 0x20bc41986a3106e)) (q (w 0x16ca2dac5b51072 0x20ac3f1882308be 0x6e42a34b5b906e 0x1ac635888388a8f) (w 0x183a5b9c74d0ba9 0x1ac43b287630c3a 0x2d6c4178833072e 0x20dc1b284911052))) (q (q (w 0x1c2a358c82f1066 0x20bc41988370646 0x1a8c2da86b1104e 0x8c41688250632) (w 0x132c0bc84f48b6b 0x140c0a746a3898a 0x2de41bd86b18afa 0x1f94358470b8ab2)) (q (w 0xe743bc46b1905a 0x2d6e30c8ad48ec7 0x15643584b7788be 0x20e430c8b130722) (w 0x209418c85b50e16 0x1ac63f2882d0046 0x39c06d86e7103d 0xecc1d58ada8dcf))))))) (q (q (q (q (q (q (w 0x13141c783f109d2 0x1d9438786d10dba 0x125437e86f50dfe 0x2a2236ec3230c3e) (w 0x8c3588b7d8ec6 0x156441688250632 0x2bdc2be46b18b6a 0x209c19186190ec6)) (q (w 0x1c2c41c86130922 0x14b424f882d0fca 0xc12385c55906ae 0x1c2c5be4a7394e6) (w 0x16d42ac86b11052 0x8c412882d0632 0x10545aa45b5905e 0x1b4448346b1904a))) (q (q (w 0x2ca437a834f0eca 0x2de441c845f092a 0x2a4c191839707c6 0x208c2ac88330bf6) (w 0x161c416882b0fc6 0x170441780230a1e 0x17ee16d8820869f 0x1baa385c1e90ef1)) (q (w 0xd3c30946eb8dfe 0xd3e2da86b1104e 0x149c54983e3089d 0x3e422b46b18ab2) (w 0x2d2e5a5860e96fb 0xd3c41486b10c25 0x16d42e0859d105a 0x1f9458385b4869f)))) (q (q (q (w 0x124c1a746b1905a 0x2b82358c6b1085a 0x186441c8b7907c6 0x2b862e0882d0fca) (w 0x1e7c583c09715e1 0x20cc5498397083e 0x2e064178323105a 0x1bfc2be870f14e9)) (q (w 0xfd457886e50722 0x1b9620f879f012e 0x17825c7c09f0459 0xc8c5c086e515ee) (w 0x1ac44148491104e 0x127c1a7861115c2 0x20bc01185c10b3a 0x252c419434f8b6a))) (q (q (w 0x117c2a08b288d63 0x2b865a388328dcb 0x2d544138b450dca 0x209441587e31046) (w 0xf94417850f0b0e 0x1b962da85c31072 0x2a22358c6b1105d 0x24d44974af78ab2)) (q (w 0xe4455a4935920e 0x24d441985591512 0xd345aa88270646 0x20b43728829089e) (w 0xd3c41b8023104a 0xf9c1f285a7105e 0x150439946e58b6a 0x20a422f85b30e67))))) (q (q (q (q (w 0x20cc227839709c6 0x1f8c41185590a4e 0xd3c41b86131056 0x181441c859d105e) (w 0x8c37285b507c6 0x209c19181628a4f 0x167424f8837105e 0xd3c4128b550ab2)) (q (w 0xfaa0b1c5270dca 0x11e430245278112 0x58e0b186128dcb 0xd7a4c6c98d0931) (w 0x2ca6297852d0082 0x20ca5a2cb4b0511 0x1cca5c0c82f16c2 0x16ce27185b3072e))) (q (q (w 0x208451b825d0899 0xd42f7893e889b 0x20e201ac3230b66 0x208c41980351642) (w 0x127c30f882b0fc6 0x1cce41783230b3a 0x117c49fc6051071 0x208c36e8b2188b2)) (q (w 0x1c2236ec82b0fc6 0x1384262849d126e 0x53a384c82f0afe 0xe8c384c70903ce) (w 0xc8c3998a890722 0x20bc189882d0fca 0x209c30888370c3e 0x187c0b1859d093e)))) (q (q (q (w 0x8c2da834f106e 0x127c1a6852c8e67 0xd61918035126a 0x1844296834d1569) (w 0x24d424f8708926b 0x20cc54483910746 0x1f8c4118323006a 0x20bc416882b0fca)) (q (w 0x169c2e188390c22 0x187c0b188270e66 0x8c2da8313106e 0x117c2d94035869e) (w 0x20bc41587e31046 0x24420745b39066 0x19845c081230636 0x1c0437f86b70e1e))) (q (q (w 0x11641f1849b0dfa 0x20e430386050dce 0x187c41983970b66 0x2c4c5a988388cc3) (w 0x20b43308a890722 0x2c4a330c8370c3e 0x20e42d98a890722 0x2ca424f86610b86)) (q (w 0x184401a84911052 0xd3c41b861f02c6 0x209441685b50626 0x7ac14340358046) (w 0xd3e162829a82c7 0x6a22d9c323071d 0x13842ea45b5851e 0x198641b882515ea)))))) (q (q (q (q (q (w 0x10345a880730029 0x1d943a586610922 0x1f941af89070da2 0xc6c419834d104a) (w 0x1b46020882d12a6 0xd7c309849116e9 0x1f940208825105a 0xc4c1f285c10da2)) (q (w 0x279c2d2859d0b4e 0x157c01184a90a5a 0x1f945a146d1806a 0x81c0b646fd905a) (w 0x7c1ff801516de 0x1bf426b84d915ea 0x1042da860b0ed2 0xdd43f289e70b4a))) (q (q (w 0x20b441286d10632 0x157c01184a90a5a 0xd42af8613006a 0x1b4627b857c8b6b) (w 0x186441b85bf1071 0x12a42ce85b50c3e 0x5442634035806a 0x8fc00d823c8b6b)) (q (w 0x1c3e13385e48e13 0x5a256c3010959 0x1b40464017830e 0x12ae0a284aa8e67) (w 0x5b2108c1430421 0xbfc1e6416d827e 0x171e25f85c6879b 0x12ba2e4c4bf0b91)))) (q (q (q (w 0xbec19644af828a 0xcbe17d832e865b 0xf42107c143041d 0x5040d443d185fe) (w 0x6b60a081ac8353 0xd7a0d5c1410355 0xbfc1e7435f85fa 0x5c609f8170879f)) (q (w 0x832198c2fb0661 0x50c105420d8286 0x172e25f85ca8417 0xd822a9c4bd0aa5) (w 0xbf41b1436185fa 0x1d9617e895486c7 0x1432284c4bb0a11 0x12f42ab450d8976))) (q (q (w 0x142e25d850a8aaf 0x2a2a3f2c49114fd 0xbfc5324935897e 0x255625f8a52926f) (w 0x2aca513c145144d 0xf9c54e4a5385f6 0x67e09c819e94cb 0x13c2497c61d125d)) (q (w 0x12dc2dd44f18966 0x29fe313849c8b77 0xd52192c2f30649 0x12cc279435585ea) (w 0x13d625984f489e7 0x16e22dec4b70b79 0x4ec10045b9896e 0x7fe09d81fe8403))))) (q (q (q (q (w 0x5520fec13b03f9 0x12d42a44155826e 0x151625a85448a93 0xee21dec2f70779) (w 0xbdc1dd43b985ee 0x67609c819c8777 0x12920abc13702ad 0x4f425144a5827a)) (q (w 0x129e09e84a68947 0x272251dc61f1475 0x4ec34149c39386 0x98640a82608d07) (w 0x26224e4c2f515b5 0xbdc56849898c4e 0x24ae30f892a9517 0x24b8c62112e1))) (q (q (w 0x18dc00046358c6a 0x18b631680008c6f 0x2317c62f0001 0x198c0a440018c62) (w 0x198e33281488c63 0x522332c6670291 0x19ac0a446678cd2 0x88634582208293)) (q (w 0xc12334c6bb0609 0x1dbc30743058d7e 0x8863ae82208c1f 0x1932325c74f0c95) (w 0x1bfc32a464d8dfe 0x193e35b864e8cab 0x1c0a32bc6b70cad 0x1d54337466b8eaa)))) (q (q (q (w 0x19d63aa86748cdf 0x18b2345c7570e45 0x1d5c331462d8eae 0x19a63ab86688cc7) (w 0x1992317c7490c5d 0x1d2435e46658e92 0x639580008d6f 0xc12333c72b0ccd)) (q (w 0x1bcc32243058e56 0x1aee37986cc8c8b 0x18d235ec6f30de1 0x1bcc36046358de6) (w 0x19ee354867a8d7f 0x18da344c6a90d11 0x4fc00a46378d52 0x5160a28014827f))) (q (q (w 0x5209ac1350029 0x50c00a41418282 0x1aa63fa80148287 0x52360c8010029) (w 0x204c00a46cd900e 0x1bce40780148de3 0x5237fc7c10029 0x202c00a4703902e)) (q (w 0x563bb80148e47 0x53a003c007029d 0x440a7400d801a 0x53e3fb814e8023) (w 0x128a252c2f90949 0xbe425344a385f2 0x129625884a4894f 0x129a251c4b10945))))))))) (q (q (q (q (q (q (q (q (w 0x224c40144a78962 0x1d2618084aa8e57 0x289a257c4b9095d 0x12fc532474f8972) (w 0x51618081448eab 0x1aa209ac7f30269 0x224436046a985e2 0x53e449814e8d83)) (q (w 0x1bc2366c8970d99 0x227c37946f19146 0x1bfe3e686fe8de7 0x1c8a381c8a70e05) (w 0x1e0c00a47239136 0xb5e30d82d6802b 0x2c4a3abc2c7133d 0x4841fb475d8c32))) (q (q (w 0x26744f789a9087a 0xd4c2d9476f8086 0x1dde34d82888b67 0x16723e0c2350415) (w 0x1c0a147cd8956 0xa9c16c47f3801a 0x1fde4f780428feb 0x1602400c35315ad)) (q (w 0x1ec2cf480386fe 0x13ac4a04807879a 0x1d454d480b89d2 0xf407e480f800a) (w 0xa7a40bc29b1027 0x190c35548918356 0x289e35a82da933f 0x15d2398c7310ae9)))) (q (q (q (w 0x18d4343463d8c7a 0x1dde3bb865a8d0f 0x2aea532c5511511 0xf842d24a9d87be) (w 0x156c3094ab38b3e 0x2b46074819c9577 0x1daa56dc9190af9 0x20c44198aeb0e36)) (q (w 0x19e456886289687 0x6cc1b886bf138e 0x146421b843d063a 0x1c6c375838f0a26) (w 0x20ac3b589630da6 0x2b461a987e31046 0x2db25a9c2bb0c71 0xc7435c4b758b82))) (q (q (w 0x2e4e2338afc9703 0x144a5cac3a90ea1 0x1d41e64b97893e 0x2e6e0b582429733) (w 0x18e231ec63d05b5 0x267c16e4b9d82fe 0xb7449085da973f 0x16042be81cf09c2)) (q (w 0x2e8631b86da9243 0x3400880071405 0x7ac1d485a09747 0x8fc0b0827a974b) (w 0x7ac5504ba79546 0x2bfe27b8afe9543 0x182a4a8c1eb12a1 0x14e43984ba9858e))))) (q (q (q (q (w 0x2eae1958a028e63 0x11425d6c55b0af9 0xfcc06b8baf8752 0x2ece1e484129763) (w 0x27225dac32b0825 0xc6c1c749c9876e 0x2ee629b85f2976f 0x20c25ddc6b505b1)) (q (w 0x9c45d14bbd96d6 0x267c16c4bbf905a 0x1f0c1f481189783 0x35c37380db0c12) (w 0x113412e8b3e9787 0x104259fc821048e 0x7ac4b54bc58122 0x2f1e1508bc092d7))) (q (q (w 0x1c4a5e4c5a70b1d 0x1afc3934bcb8d7e 0x1c442784bcd8a8a 0x1c45014bcf8cc6) (w 0xfc5e8c40d16a2 0x25025e9c44f08a2 0x15da2a0c5430a82 0x91c2e882ed039e)) (q (w 0x1754396874b0bb6 0x14e42b84bd58e96 0x20b42e2868c97af 0x2f662a986048d1b) (w 0x2d743864bdb8b8a 0x2f762e286048e1b 0x17925efc0d716b9 0x8dc2064be18b4e)))) (q (q (q (w 0x2f8e15489fa846f 0x17a25f2c1f712c9 0x16a449f4be784ce 0x1ec407493f8b4e) (w 0x46c035808a901f 0xc6c2094be9823e 0x2fb62e3860497d7 0x170c59080230aa5)) (q (w 0x2fbe412882d0632 0x20cc1cb88351372 0x20ac5458ad097e3 0x1982568c3970fc6) (w 0x2b4441884a90abe 0x116c35f8705094a 0x261c2ea849509da 0x209c4ce8963123e))) (q (q (w 0x20d441b88231056 0xc925f9c4c1072e 0x241c27686690d8a 0x258c48f86d50baa) (w 0x6340284bf5933a 0xe141b1800d00aa 0x116c5fa4363808e 0xd9441988231056)) (q (w 0xfb441b86b10982 0xeea5fbc82906a6 0x1b1c36d83250606 0x10dc21d80670c6e) (w 0x1bd44f5898f120e 0x208c1a98bf7092a 0x2fc441983970fc6 0x20dc35884c11052)))))) (q (q (q (q (q (w 0xd6c5d5430387da 0x157c1e4852d12a6 0x20c401180350952 0x20b43588bf30606) (w 0xd944198835106e 0x15d2181c82917e2 0x14dc1c1837d16ae 0x261c39684951642)) (q (w 0x20cc1cb89630c86 0x2d5e373843a8d8f 0x1b1a5d5c3750a59 0x20a45f883030b4e) (w 0x1d8e3b1857c8607 0x16cc1c883630ef1 0x1f0c3b1855b105e 0x20a4416845908c2))) (q (q (w 0x1b5456a85511062 0xc841f8436392c6 0x19ac1d486bf094a 0x95c318859d0292) (w 0x144c410819b093e 0x14dc40f82cb0a2e 0x2c8456286090f86 0x20ac22c845d08c2)) (q (w 0x19ae41a87e31046 0x1c4425584c109e1 0xe4c1d486690b3a 0x19ac24a84370672) (w 0xd8c18c83d30b86 0x261c2ea84e10302 0x26a448f89ef0e32 0x267402189631272)))) (q (q (q (w 0x20b4412883106a6 0x20d441488231056 0x6a429743638ace 0x2c843058597137a) (w 0xd3456b466b88b2 0x2a241c886dc97e3 0x127c2548597105e 0xd40118837105a)) (q (w 0x19ac5f846dd8ab2 0x1b74594852d06b6 0x8c01a85590752 0x20a441b882506c6) (w 0x2e021b1c827106a 0xea414483f101d2 0x127c559859d03d6 0x207c15085130632))) (q (q (w 0x2b1430485370aa2 0x116422e83db1642 0x208c415882d104a 0x3a61a985a70fc6) (w 0x2e0628981b30a91 0x127c3928bf38a32 0xe541c9859d0d6e 0x10dc24a83a90756)) (q (w 0x27bc38c898701d2 0x10c4b186411352 0x20ac1a9860f133a 0x169c2b388391046) (w 0x29245d58b2881d3 0x20c401185590dba 0x209c1b185a701d2 0x20d441c8829104a))))) (q (q (q (q (w 0x1d8c308890a86c7 0x182c165844d146e 0x116412385511642 0x2e5a36ec4610f86) (w 0xf04590859d0a6e 0x209436e83190b86 0x113420646dd905a 0x16142be81e90c22)) (q (w 0x127c2e1859c9217 0x14dc2a885130632 0xea41c887791216 0x138436e8437092a) (w 0x27bc38c89870baa 0x10c4b18939123e 0xd4c4168825133a 0x242e4168ba28dbb))) (q (q (w 0x154448584fb0ec5 0x9745dd47638ab6 0x144c410879f0e3e 0xa84165849f0112) (w 0x18242ce83eb0a6e 0xc642e183c11642 0x116423087c30ec6 0x242a5cbc82d104a)) (q (w 0x2eae2be8ba389f6 0x15442ad860506f6 0x1bd44c78b5697ef 0xe445d54b57892a) (w 0x2d5e303855b16ae 0xe4c5d5ca730775 0x10ec24a8067072a 0x1c743758987086e)))) (q (q (q (w 0x20d25fcc5370a26 0xd6c29646dd8dba 0x19ae590866b0b2e 0x165c544837b1491) (w 0x14b25fdc5590952 0xc643358bfb17e2 0xd42ac83a90782 0x209436e88310046)) (q (w 0x1b7641a8837105a 0xd4c1e08b970f99 0x29242a888310632 0x20b441284591642) (w 0xea41a984368f9b 0x15644f78b551062 0xdec54480430c22 0x20942a88bf70c0a))) (q (q (w 0x2a2641b87cd105a 0x12ac1a98bf916ad 0xd42ce8831093e 0x2a2418c83d30782) (w 0xfb436e85a70f9a 0x20b4412830306c6 0x20a441b88231056 0x182a181c8351072)) (q (w 0x18da36ec459137a 0x17e1a9843d00be 0x128c2ca80610c6d 0x1afc361870500be) (w 0xc8c18e845d08b6 0x261c1f883f3092a 0x258c4d4873913de 0x20cc1cb899d0086))))))) (q (q (q (q (q (q (w 0xec43f188231056 0x1b0a4dec8270f9b 0x10dc18e845d00be 0x26a44f783f107e6) (w 0xf4c1a9899d0086 0x15442a583191062 0x208c415882d104a 0x2b1c1f94a898fc6)) (q (w 0x24e44d4824704ba 0xfa41658821133a 0x2fb449f860b0f86 0x161c22c84611642) (w 0x2a2641b83b11512 0xfc421b83870929 0x258c4d489ef130e 0x2a24563c99d0086))) (q (q (w 0x26f641383b1137a 0xa2a192c325120d 0x52440f82a1035e 0x169c2d68ac50c12) (w 0x2a2622c87e31056 0x128c544842f0b1d 0x1c1419283530866 0x13b433486bf0d8a)) (q (w 0x15c42ba84e309de 0x116c22e88231056 0x1ce43078641072e 0x1cb44b186d5133a) (w 0xb2c59f43258c86 0x24fc30583e91272 0x14dc362cb2117da 0xfb441b8587064a)))) (q (q (q (w 0x24fe23087c308b2 0xc6c1c783950d71 0x16242ea84e109ae 0x156c5e1843d076e) (w 0x144c18c84a1105e 0x20ac41685370aa2 0x12bc1a987e31046 0x2a2641285870a1e)) (q (w 0x116441b85870d89 0x20c2362c4610f86 0x1b14544c54b1512 0x247c4f787190daa) (w 0x20dc4ce804312c6 0x20cc22d845d08b2 0x13c2362c9bd127e 0x24fe49c85d50302))) (q (q (w 0x267448f84a10b12 0x1adc388872517e6 0xd4c40083af0cd2 0x2b524dec0430e32) (w 0x144a362c8390d8a 0x152c41883530942 0xec45634ac58a6e 0x20a43628302967f)) (q (w 0x1b1616c88208607 0x2d5e24184850631 0x79c4854bc38c16 0x20025f9c77917e3) (w 0x2f0c3e14bf98752 0x20b441280db0dce 0xf0429346e78876 0x156433545278b86))))) (q (q (q (q (w 0x1ca2335c551006a 0x1f341924bc38c72 0x2fb2192c833106e 0xc9429b8b2107ca) (w 0x2fd2192c4590b0e 0x190c3638b490b4e 0xd4c41988231056 0x20dc29b80231062)) (q (w 0x279a363c83507da 0x10cc418828b0332 0x183c5fa864106a6 0x116c22e88231056) (w 0x58459b47cd8982 0xa843e686b093cf 0x2c84305881f0b4e 0x108c1f686c70dba))) (q (q (w 0xc9441a8bef0626 0x2e1422c845d08b6 0xc9641c88371066 0x20c42ac8bf10b01) (w 0xe541c989bd0ef2 0x258c4c384950722 0x1ac62b388231056 0x144a363c3e31555)) (q (w 0xd4c02187190ea2 0x247c38c8a888ea3 0x267402186d50dd6 0x1b1c5f647cd92c6) (w 0x20dc2c387cd1513 0x97438b85128f9b 0x249c2ce879f093e 0x20841b1882d104a)))) (q (q (q (w 0xf7430482a10596 0x20c418c83530b86 0x209429b80230aa2 0x20d44148837105a) (w 0x66c0b143639072 0x13a435f8149047e 0x28dc12b844d0baa 0x24e4320891f048e)) (q (w 0x20bc418860f133a 0x1d8c335882102e6 0x108c15082cb1216 0x182c40f85a70632) (w 0xd8c36e8b210d8e 0x11843e187cd106a 0x2b5422c845d08b6 0x20b44128303064a))) (q (q (w 0x20dc3f188231056 0x10f20b1c8391052 0xe4c4de430395ce 0x2cca192c495072a) (w 0x14e42f943638b52 0x1c5e4c3849c8cd7 0xf423e6c3971279 0x26f6208840b00ea)) (q (w 0x17dc555c1bb0a89 0x1c942a24b378be6 0x2e1627c84d69693 0x1ac25f7c3270ab6) (w 0x29b2358c8390a96 0x17542f98bf589c2 0x267448f86b10b52 0x12541c880431376)))))) (q (q (q (q (q (w 0x1ac62ac8963130e 0x8640c0853f0291 0x1afc2ea85f30bee 0xc941d785a915a6) (w 0xe4c35888311002 0x247c4dd8495072a 0x258c4ce8043130e 0x20dc3f188231056)) (q (w 0x10e2192c7cd1066 0x7a417546b18752 0x4a45a7879e97f7 0x12741c88779024a) (w 0x20bc5f7855b02c6 0x20942a58ac5095e 0x261c41c8587085a 0x2fb2562c83712c6))) (q (q (w 0x4940b18b4f861e 0x1fa5fec8390ef2 0x2d5203fc58115f6 0x181418786c707c2) (w 0x1fc308855b14c2 0x1e7c24e83910ef2 0x20b44128ac517fa 0x261c41c8587085a)) (q (w 0x20c2530c83712c6 0x1f8c411854b00be 0x49403f879e80bf 0x58c24e83910ef2) (w 0x1b0c2ad805f169e 0xfc4191831d105e 0x298441383b107e6 0x261c35a891f0e32)))) (q (q (q (w 0x26740218b250dd6 0x208c41589630c1e 0x116441b8587085a 0x11843e1845b08ba) (w 0x20cc192845f1072 0xc9c26b405f8f9a 0x58e2548bee80ff 0xc9619f833b0af9)) (q (w 0xd162c083450afd 0x2492530c1630045 0x7a42c149258abe 0x17cc2a88838958b) (w 0x20941e983d70632 0x1ae25a7c537105a 0x261c24a8bfd8726 0x2b1c1d583b312c6))) (q (q (w 0xece49288308757 0x157c5ffc4a90a59 0x300e0e789fa9803 0x30162ed821b0b75) (w 0x1672603c7cd1065 0xc641f28c098782 0x144c24f8bef172e 0x14dc530883106a6)) (q (w 0x20e43b1882d104a 0x58426e4a6188be 0x13ec51b8327172f 0x170c48589390632) (w 0x182c59082cb0b4e 0x2094021871914c2 0x11843e18459105a 0x156c22f88390ec6))))) (q (q (q (q (w 0x301c02f8835106e 0x170c6044a6195aa 0x301660285d49813 0x182410f82cb0d89) (w 0x20e449c85a70b76 0x34a605c60f0d6a 0x1e7c20d8125005a 0x91c410844d04ba)) (q (w 0x7a416582ee889b 0x302c123844d0252 0xccc18287430ef2 0x15442558c090632) (w 0x20ac41688250a96 0x117422c88351046 0x20e423087c308b6 0xe4455342ef88be))) (q (q (w 0x1754270849d05b6 0xa8416585a71042 0x261c177860b1642 0x26744b186b5123e) (w 0x20dc6038a610c1e 0x20e423087c308b2 0xbbe02f8ad508be 0x11361f8842f120d)) (q (w 0x20bc2528ad10765 0x20ac35f8705106a 0x301427083231046 0xc6c18e83050e86) (w 0x26a448f86d5089a 0x208c415899d12c6 0xece22d845f08ba 0x1afc19980e90cc1)))) (q (q (q (w 0x144c24f84a50e0a 0x14dc2a5883106a6 0x116c22e88231056 0x156c41a845f1072) (w 0x209c1d98833105e 0x20dc02f8ad505de 0x10c38c899d123e 0x28dc1928b9681d3)) (q (w 0x242c49c831909f6 0x2c8416585a70b86 0x20b441280e90c16 0x1d8c23087c308b2) (w 0x156c22f8839106a 0x209c1d98833105e 0x20dc02f8ad505de 0xe3c1ca8a8a80bf))) (q (q (w 0x26a436a83f1085e 0x17c191899d12c6 0x1f8c41582ef104e 0x2ff202fcad508ba) (w 0x20ac24e80e9872a 0x1e7a177c7e31046 0x261c17743b3812e 0xfd403183d512c6)) (q (w 0xc8c4ce89a907e2 0xdb41b4838e85df 0x18442ac8ade885f 0x15fc5f883a28cc3) (w 0xc3c18986610afa 0x169c2ea84e117da 0x198641b88250c0a 0x160a177c2ef104d)))))))) (q (q (q (q (q (q (q (w 0x1de42ad8bf11746 0xef23b1c391105e 0x28de1f883f500c6 0xef2177c2ef0ec5) (w 0xfc41fa80631742 0x8c27c8924877b 0x261c177849c8ec7 0x144c41842ef92c6)) (q (w 0x28dc18d83870ec6 0x271c38286d7094a 0x208c41583950d7e 0x1d8e41a8537105e) (w 0x24fa530c31d0779 0x2fb2553c99d123e 0x1986330860507c2 0x2a9e3348711154d))) (q (q (w 0xc12539ca73146d 0xea436c80350666 0x208c41583f1146e 0xf0c01a4ad1906a) (w 0x2e5e41688250632 0x11da5d0c12905d5 0x167235bc6b70dde 0xbbc60346ef8752)) (q (w 0x163c03483b885df 0xd5c2964ba38b22 0x12443094bfd8a9a 0xf1c0798a029817) (w 0x3036248844f08a6 0xaec2fa81b905b5 0xbb2607c2570292 0x20840948c1183d2)))) (q (q (q (w 0x1f8c4158779181e 0x303e12384710f86 0x303a609c355071d 0x175427584e90d7e) (w 0x208c4158ad30b52 0x267448f860f0d6a 0x11a423680431376 0x30561bc8050981f)) (q (w 0x643cf8125124e 0x24431b84130126 0xe441ca86c30246 0x208c415882d104a) (w 0x1f0c234846d0fc6 0x2f443bc849d08e2 0x35c01f80ef1406 0x11641e2844f08a2))) (q (q (w 0x305e23887c30922 0xe5c5538c0f1065 0x11b4411882b072a 0x20d424e85a908d2) (w 0x17c4148837182e 0x261c307895b05de 0xe2424e4aa792c6 0x2fbc41784a10a26)) (q (w 0x12bc56f83bf0632 0x14dc2a585511062 0x116441688250cc2 0x267448f82ef0922) (w 0x258c4c380430e32 0x17c4148aa71072 0xe5c24e46618b0e 0x261c3308b1c981f))))) (q (q (q (q (w 0x15644bc466192c6 0x15445f8858492f3 0x3014270897915be 0x20ac41286bf0e8a) (w 0x20e441484591046 0x64092805097e3 0xc341bc84130856 0x25e40918adf0122)) (q (w 0x175407784e11406 0xf4c23583db0f86 0xe4c419877917e2 0x20941c88395072e) (w 0xfc5e880d7106e 0x20e422c8451089e 0x20a441a83c50922 0x261c5538661093a))) (q (q (w 0x26744b1895b123e 0x17e02f82ef0c1e 0x48a177c0af1769 0xdc42a346618122) (w 0x144a2a3c5710aee 0x2f4a1b4c37106d2 0x2b52553c491078a 0xd5c5cb405f80be)) (q (w 0x2f461c08050976b 0x1c025e9c3270815 0x1c9c59b4bbb9776 0x16a43354b378d7e) (w 0x306607987e497e3 0x2ffc011830d0aad 0xcfc26c4c1b8abe 0xb1c14e4c1d89be)))) (q (q (q (w 0x26261538988983f 0x12a45ff83751651 0x2ffe107829e9653 0x48a610c3250815) (w 0xd1c4bc46918d22 0x7ac1164c238686 0x152c6118c20984b 0x3c414e4c218ab2)) (q (w 0x114c03c83ce984f 0x30ae19183f09853 0x20ba616c3a907e1 0xc9c4de4c2f924a) (w 0x13e456d49bd861e 0x114a618c30d0ab6 0x2c03c8c3386c2 0x8f261acadf079e))) (q (q (w 0x13e44bc4c37840a 0x24e452382d89873 0x11fc23d8318948f 0x30f62d385e29877) (w 0x30fe3328677033d 0xd1457481cf0bf5 0xd5c18c890b0a02 0x182c29685c50542)) (q (w 0x20942a585591492 0x14044bc45fb905a 0x31061c883971066 0xb9a279cbcb09e5) (w 0x17bc2894bcb84ce 0x5b600f816c9887 0x2952622c5510c09 0x114422983a9069a)))))) (q (q (q (q (q (w 0x13640b684d694ab 0x311e108824482db 0xb7257fc55b15fd 0x62c4854c49848e) (w 0xfda626c57f1897 0x3a2627c3b5013a 0x313c1f8838f075a 0x105418c40e98646)) (q (w 0x13f403f4c518832 0x137418d8b0480ff 0x9d40c280d70f3e 0x3134290890b08aa) (w 0x17a418783e115ea 0x209427b8b6d151a 0x314e413855f105a 0x301a62ac4690929))) (q (q (w 0x2dac248805f18a6 0xcf457a4c539052 0x1ad46244c5789ae 0x7a438085e31042) (w 0x1d941d1849d07ca 0x15f40e783910686 0x20b41ab85210afe 0x107c18c4c4980be)) (q (w 0x25c5804c598842 0x107c22a879f01ae 0x17242f14c5b87ba 0x27c3cf881d04da) (w 0x35c5804c5d812e 0x2efc2f14c5f88aa 0x163c53f85a71042 0x1b7c4d487370df2)))) (q (q (q (w 0x317462f83a907e6 0x20d4248882718b6 0x2fcc57746df89ee 0x127c62486df0722) (w 0x17c41284f718ae 0x314c60384910abe 0x2b8236fc82916d6 0x9cc1764ae18f9a)) (q (w 0x20ac1c480e895df 0x124441387e31046 0x11b424d4bf39052 0x2fcc31786cb1826) (w 0x313c28787e31046 0x20a424888270646 0x26a4369898715c2 0x20bc4ce876b12c6))) (q (q (w 0x1b2e41c88350dbe 0x1b7e1f1837b121d 0x243e18785011519 0x17a2365cb230d95) (w 0x152c27b857f1896 0x113a5f9c55f15c3 0x153c18c4c299852 0x1c0451388209893)) (q (w 0xe44485849d15d2 0x15fc2be82a1039e 0x157c2a584f70c16 0x312e02f8c07144f) (w 0x183c35a85fb180d 0x17a22fdc05f1052 0x12b42fd4c5384e6 0x17ee59186cb1896))))) (q (q (q (q (w 0x5b41df8491046d 0x2a3457a85e909b2 0x156c27b890f16de 0x1b2e15482d8846f) (w 0x301a279c17f09e5 0x17c412882d046e 0x312e0778450846f 0x30341ac8a03078e)) (q (w 0x2b5423887c30922 0x13dc26b832b1072 0x17c2ad8825095e 0x316e15482da981b) (w 0x13dc62b8c0d18a1 0x8dc02f882d0ab6 0x8de6038825095e 0x6742d881f30b21))) (q (q (w 0x1f8c415867b0c72 0x11a42d785f2981b 0x6bc2738c0d0d86 0x2c4428a85710aea) (w 0x2d0c1cb853906a2 0x1284411882b1066 0x1ce432187590e5a 0x20c40218719133a)) (q (w 0xe1c6218ba286a3 0x1c4c36b86a30646 0xe4c23486bf138e 0x128424e8ad5072a) (w 0x1ce454086430dea 0x159c0218719133a 0x20e411b882f06a2 0x17c2e688231056)))) (q (q (q (w 0x17ec4188829106a 0x156c5b7890a846f 0x2c9436a80e886a3 0x35c566870c81d3) (w 0xea4074834d08aa 0x17a42f085a70b1e 0x20ac19184c509c2 0x3a631f87e31046)) (q (w 0xc6c2c78a910989 0x24420684110752 0x124452a80d70ca6 0x258c02f80e9104e) (w 0x1c644ce87391502 0xd4441784a10086 0x2aa416c40e980be 0x8dc0748c068e1b))) (q (q (w 0x17ec4188825095e 0x28c2074c8351052 0x1d942be4a31848e 0x314420a844f0aa2) (w 0x135c62b83fb0922 0x182a548c55b09ee 0x2a446034aa98596 0x2a4602f882d104a)) (q (w 0x5e40aa86350ce5 0x13142658c4f13be 0x12843f188230646 0xf543614179964a) (w 0x24c2c783950c6e 0x194c2d3849d15aa 0x1f8c411882b0c0a 0x267439c86430dea))))))) (q (q (q (q (q (w 0x2dbc2a88b1c96df 0x29541b2879f01ae 0x209c2488c51083a 0x2a0439c871902f2) (w 0x258c4ce80430dea 0x2a4441784a10c86 0x17c416823701d2 0x20942578829106a)) (q (w 0x3a659185fb1062 0x20720bcc3571619 0x9d4135879f163e 0x182c1498532846f) (w 0x17ee1ab8ab90a9e 0xa6414e8077041d 0x8de11b890a94ab 0x17ee0bc86110bf5))) (q (q (w 0x1b3a548c56d0bf1 0xc8c6278c130c6e 0x2c3633a819c9573 0x1ce42c74b1f8c62) (w 0x138426b4b6f933a 0x169c5dc8c4c980f 0x20e427b8b6d0bd2 0x20e45a38b889773)) (q (w 0x80c1224c0d81d2 0x18443568bb89887 0x3a441c845f181a 0xea42074bb980be) (w 0x20e45dc8b88989f 0x169c34c4b8981d2 0x208c41583d3166e 0x190c3ac850f00be)))) (q (q (q (w 0x91c5f08b369773 0x208456c82dd075e 0x14b40e781e9069a 0x2ee418c854d0b02) (w 0x208c415882d104a 0xe541c8845f0a1e 0x190c3ac86ab0726 0x1de41cb8833106a)) (q (w 0x243c074805f1626 0x12b458983971066 0x20b460686111712 0x1de6074883900be) (w 0x1c142f084a31791 0xc742a386bf09c2 0x20ac22e845b089a 0x13042f6850f1046))) (q (q (w 0x2fcc41983970762 0x1b545928739167e 0x190c4b1899d0e5a 0x1de441a80e900be) (w 0x157c570805e921f 0x1aac2a7870c95c3 0x137419386430632 0x91c5df81851042)) (q (w 0x1a3448584ff0bd2 0x157c416882508b2 0x209c570883316f6 0x1a3602f8779121e) (w 0x17a4386c26b1215 0x243e29b857109c2 0x17a2570c4ff16b1 0x1564281857f0316))))) (q (q (q (w 0x28fc2c84b138a96 0x74416c8149042a 0x17a412382711042 0x15c440e86bf09c2) (w 0x14dc4878b110aea 0x5cc3f188231056 0xa2a487cb131066 0x1c842198675033e)) (q (w 0x15c418f8905120e 0x7442f484e10a8e 0x20ac16c82db048e 0xe5c22d845d1046) (w 0x207c15082cb1042 0xe5c48786dd0c16 0x169c4858b131066 0x116c23087c30d32))) (q (q (w 0x17b4287845908ba 0x1cb4355877900be 0x18ec4b186d50c86 0x10c34d899d0e72) (w 0x1a34417883501d2 0x151e589890a8867 0x151c41983971705 0x17c3bc86430866)) (w 0x867 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220456510832658),(3,15302197383),(6,15302197387),(8,15302197395),(10,80274013634694),(11,109962371203209),(17,1094505017351143598),(26,1094503916161794222),(33,3408000),(39,193522637348956),(47,16644423808),(63,9187550532427432255689),(97,1121502422369616022),(116,133052584951898),(127,119859250954395),(128,107214867234971),(154,80273610948643),(159,873790146729820294),(160,873792345753075846),(161,873796743799586950),(162,124804368777350),(164,14905419600110310195234),(165,873791246241448070),(167,1597608),(170,161631833489447),(171,161635054714919),(177,8966203116541158547657),(182,71939646596776408078729384),(183,1035923583082487942),(184,1035927981128999046),(188,9335124487216131956941),(206,163831125213227),(207,163834346438699),(212,102266259726474),(213,128654538793098),(214,128655344099466),(246,247607957310063223078939590690),(254,11289668611578937106450),(255,11289920813158069854226),(256,11289920815357093109778),(261,102266796662930),(262,133053390700723),(263,133053122240658),(264,133053390676114),(272,126034796609696959604080660),(283,75262458350014648405327942),(304,614054529363309102598229131288),(363,11806479192865622130736),(375,8523395679382683443335),(385,61484137894018148777336250832507191355),(386,14794739153262386675778),(402,1085498367919333575),(406,126458200129735),(407,117661167575174),(408,126457260597382),(418,1085498367919333552),(423,869297544366366874),(424,9187564043226314375342),(426,1486246157188956235),(431,119860459298954),(432,128656552321162),(433,4722929499351238410332),(436,1630361895557636173),(469,316942876597158501065779855394),(473,95667712876567),(476,12470404365078758055954),(477,12470512451469814947858),(478,846785444577864917581967147042),(486,981902380739747986),(487,1089988771796639890),(488,1089990970819895442),(535,183624683593798),(537,1090000316936863872),(550,103375480511049923709034566),(581,138553297944732),(582,3023201),(593,194620672491619),(594,194621209362531),(595,194621209395299),(597,128658297348290),(598,16242229475),(599,133056612294850),(632,13282160193960348811304),(633,2434149150677748508063339809095729),(634,13282196226605859799080),(644,1080992019110232232),(645,1117020816129196200),(646,1117024664621220008),(653,190773858107472),(658,8781695141208057766023),(659,626471110239484295984830455961),(672,20771479616325677961960456857401491490),(674,13429734148749316948012),(676,13429788193594314162220),(681,131957302051020),(682,1135037413930598621),(683,138554573168844),(713,13651153631026661179442),(729,12322906983029065572432),(730,1612380482799722594),(732,13724918087124272185396),(733,13724936101522781667380),(734,13724936103172250435636),(739,136355885498580),(740,138554908754132),(741,138555110105300),(765,76473229078274415552733371),(775,3539072),(788,213859441066002),(789,316950433269073898775002185808),(790,216058464321554),(791,218257487577106),(792,14315123789751604543522),(793,2312442300355490579888528234397714),(794,222655534088210),(795,224854557343762),(796,15089887040847405711394),(797,3449143),(798,38689795678261536532955184),(799,3514655),(800,3547451),(801,3383424),(802,3318025),(805,3449113),(806,3514649),(807,3547417),(809,8590147606),(810,3514653),(811,3547421),(812,70374851321878),(815,1121530462063755417),(816,19194372122),(817,14499591230488700059682),(818,14647165183078376472610),(819,14794739135668052885538),(820,14499591248083033849922),(821,114852675792886373922201692),(822,1071959527396786315),(823,3186983),(826,3186987),(829,3350827),(833,282280554095039643588122443794),(835,168779464327186),(836,3350835),(837,3219821),(839,1418664672638681126),(840,576511335207223318),(842,3547447),(844,136905573990574),(845,3416379),(849,7302553858654636807934968194465862),(852,80273610948675),(854,3121280),(856,1558361475721682970),(858,3547457),(859,2515266406971510306941989988876316),(860,30226244885683271100547090),(861,3318091),(862,3318109),(863,14942313105852063088706),(864,80273610948709),(865,15052993570294320398402),(866,11806780993968670212152),(867,139104060383445),(868,3187019),(869,11806492736650255753272),(870,1035908187906162790),(872,9187564047075276284112),(873,3481935),(874,3514703),(875,3187027),(878,9335115453625107456091),(879,1026942225639678146),(880,614085362801592058547415859383),(882,1139544861982810325),(883,856730980451337793905562968138),(884,414381198463688726),(885,3514715),(887,134156727894099),(888,1089951383434608754),(889,1080944184179867760),(894,136904835915950),(895,702641815480746012),(897,1116972981198831736),(900,101167352135815),(901,132504104607918),(902,136901614297262),(903,1121530462130938039),(907,28790751312),(908,3416427),(909,3481963),(913,1053922586415644778),(917,125903880405126),(920,4722929494952654798896),(921,116560246309013),(923,3416435),(924,3449203),(932,15705358563),(934,3088737),(935,131406874820783),(936,73753441059938500239777883),(937,1292603469920632888),(938,136355885326525),(939,1139516821147689113),(941,7584186472),(942,8389353552),(945,4036900427259791367370230841642498714975739980),(946,1026940026280878283),(947,576529479028670524),(948,76171477315282266889027794),(949,3473536),(950,576522881959002192),(951,4722776358269995270214),(955,1292566082363998234),(974,684627416971264024),(992,837771247530205330),(998,1048689),(1010,1094495120404332698),(1012,819735405792378934),(1014,837749804301860922),(1016,864771402066083904),(1017,1026927379682230418),(1018,11806492703664504242205),(1019,2842752),(1021,14362673238),(1023,981864992377716826),(1024,576519582350270546),(1025,8892402621749313249456),(1027,73753441132045579415355603),(1029,20106703344301110340738612848971055138),(1031,1035943925054292115),(1033,981878737481195666),(1035,65893393987040003142942866),(1037,16912810108),(1096,8633918497494601515146),(1153,8966117539351138853062),(1154,13429788191944845393964),(1155,183626025746502),(1156,196819561537603),(1157,1425576),(1158,196819561537571),(1160,3383655),(1161,3383583),(1162,2629919),(1163,21542158358),(1164,138554371817676),(1165,157236270161942),(1166,10552654622728702066710),(1167,3449209),(1168,596759038729620384827539202104),(1169,1117012018828288152),(1170,1094503917638443206),(1171,8412692696941886718105),(1172,801736402593333306),(1173,544997684231667768),(1174,576527280542187576),(1175,1693419988130340967),(1176,1035947773545725979),(1177,2892063),(1178,1103501219409182857),(1179,1103514963975757970),(1180,70376865300536),(1181,2891904),(1182,1048656),(1183,931039717589282765553613455432),(1184,2028448957264014187371642338213922),(1185,3481959),(1186,1914086473058533414),(1187,824256599686439062),(1188,3088512),(1189,576527280542457959),(1190,38690090808139122565496854),(1191,130857723322563),(1192,100615380738099),(1193,614090803816416130059610947782),(1194,136355885498585),(1195,1445688469694595098),(1196,576522881690370096),(1197,3547423),(1198,1071985916481233062),(1199,828762948495417479),(1200,1080983767806247005),(1201,3506304),(1202,576491542320398358),(1203,2351232),(1204,8855139778499468304443),(1205,101167351095319),(1206,108205613165563492789141574),(1207,564567761230140812156959137927),(1208,226507516149825),(1209,8965991420966902775942),(1210,11437526296992653131814),(1211,14020088512500382261301),(1212,1139543212648366288),(1213,8781695141208057634991),(1214,1121523864993988761),(1215,1139547611231568050),(1216,851266649557827642),(1217,3121505),(1218,963850593868234838),(1219,3514721),(1220,414366903805804573),(1221,1085473625417785504),(1222,4722929483404963938333),(1223,3383643),(1224,2892123),(1225,1292566082363932698),(1226,105565599572026),(1227,707150362641645626),(1228,1134987379708313724),(1229,9298028310144627245212),(1230,3440768),(1231,2629760),(1232,9335151509361370022044),(1233,122060556427459),(1234,3383607),(1235,16980418780),(1236,3449175),(1237,576529479565672508),(1238,3383639),(1239,2547999),(1240,963870386218524806),(1241,9150548936445525671993),(1242,1040432131183337622),(1243,9335079443522806939842),(1244,8590688336),(1245,3416445),(1246,73148535482366097423524041),(1247,1004405532986228875),(1248,1121496924475826326),(1249,869297544836096124),(1250,138551418560636),(1251,14315123807345938333762),(1252,284756435538813598374770049058),(1253,16980418748),(1254,1139547611231617208),(1255,136903694680231),(1256,133606032556210),(1257,1139516821147631770),(1258,103366643826827),(1259,67103315912804819283296390),(1260,8781708627814328426662),(1261,122060220686486),(1262,8781713157803979792559),(1263,70374583222327),(1264,1085473625686343855),(1265,18136064257745605194104854),(1266,1139547611231699122),(1267,1040432130579177622),(1268,1071983717189550255),(1269,3383631),(1270,194069171617862),(1271,3416411),(1272,136352327803005),(1273,9187528005075795230806),(1274,16644571265),(1275,136351656714294),(1276,1071983717189542058),(1277,70373106745392),(1278,8929061886975671803965),(1279,130857387450534),(1280,13208413754460270542886),(1281,95667310641286),(1282,136354877939814),(1283,16309330130),(1284,1071959527463968907),(1285,614091106047893552814687125672),(1286,1071962826468614313),(1287,1035930179346415643),(1288,2809984),(1289,16644964481),(1290,16711983288),(1291,842274297670213779),(1292,1085498366644265136),(1293,3481969),(1294,138554573168849),(1295,3383659),(1296,130853629116465),(1297,6494024117452704669832),(1298,117660160761942),(1299,626472924403062546213876646016),(1300,30225580694794831592177682),(1301,13872528070710057934904),(1302,1855553419583389744),(1303,9150639008432972570679),(1304,824250001340702771),(1305,1116976274834137143),(1306,76171218835662161023672476),(1307,103375628089504463476916294),(1308,114852675792889122835365948),(1309,1693419988129865753),(1310,1071985919098314891),(1312,13872528070709923864632),(1313,9335137999664885547178),(1314,1071985916481241263),(1315,96723400612533925896003640),(1316,1139544862318485724),(1317,1116999922856960055),(1318,13651108582383788974135),(1319,626466576841461225469628711106),(1320,8191340775256492564627),(1321,119311374540934),(1322,1089974476467519658),(1323,8154447284909110681770),(1324,139102986403957),(1325,139100838338653),(1326,8191345281055680061587),(1327,130853629149353),(1328,846785444577864917582168473634),(1329,11585073225236054728730),(1330,5132063720829920483788770644697288),(1331,869298094457880745),(1332,1071952929924366481),(1333,1950091627960090666),(1334,1085498367650955373),(1335,1085498367650955313),(1336,122060489121946),(1337,56826809262115181755195278930322440258),(1338,1612416766616289350),(1339,1139544860908855483),(1340,7416487435123968778406),(1341,114852675792884724251983932),(1342,9150449786876590481433),(1343,23622975553),(1344,3449191),(1345,999917328870465671),(1346,8412710712439907877058),(1347,886434588447027815095504207910),(1348,9335169527061367455961),(1349,30226503189645946920697890),(1350,76171514204269013838266580),(1351,8634112159971199967296),(1352,940873120095311652825176965169),(1353,75264635363109006095352008),(1354,1914089222441615402),(1355,1035929630799093894),(1356,69519986937908557633470598),(1357,8486326530506415587462),(1358,133605831188693),(1359,9150454358654328242328),(1360,134156726853683),(1361,1094477526070509718),(1362,1094477526070542490),(1363,8966108532151884112046),(1364,1139540462862344349),(1365,13429734148749316948029),(1366,1950091627960090650),(1367,1121530462131003561),(1368,16913006721),(1369,133605831123122),(1370,70374113493062),(1371,8966117539351138853014),(1372,465561775549407417097021457150760245018658),(1373,16175128798),(1374,8966135555399117086874),(1375,1121530462063894697),(1376,136905573990569),(1377,999917328870744214),(1378,8892402627796627103889),(1379,576511335945920594),(1380,19261292636),(1381,999919527894032538),(1382,157236001456153),(1383,1094498968359362743),(1384,6937165968859814829976138262609990),(1385,576529479901274168),(1386,1048668),(1387,576511335945879626),(1388,68725584314442),(1389,76171219038350535755956428),(1390,1099011915513651410),(1391,70730351792736862400512194),(1392,1121523315305275561),(1393,1441220604597829661),(1394,2515308503280075497729613917339700),(1395,7505387856700126030729720984199195),(1396,8892402629997260972201),(1397,13356005721448725102666),(1398,9187564047074940551344),(1399,1121502421899804825),(1400,576508586428514326),(1401,1139516820946133145),(1402,71939646596776410226426050),(1403,614091105974102072920221810888),(1404,1085498366040080489),(1405,7626978365444732941559694803607577),(1406,1558304301117038621),(1407,623997044324487282064988283088),(1408,70374113099798),(1409,157234122432534),(1410,47833453641753),(1411,576508586428514329),(1412,23287824476),(1413,576511335945879578),(1414,213858904277035),(1415,1099011914909311159),(1416,13577380161132188983369),(1418,1657395039200706664),(1419,23623368777),(1420,47833453879322),(1421,869295894494970001),(1422,193530154041472),(1423,30225285546889652440727586),(1424,1099008063128182875),(1425,1810560),(1426,3514711),(1427,70374583222294),(1428,601710798886883559748635672770),(1429,70375657103382),(1430,70374851567638),(1431,8590958621),(1432,1085473625686343849),(1433,576529479565672540),(1434,235851083202582),(1436,4722911466257004249113),(1437,8590958683),(1438,869297544769020057),(1440,25569525852),(1441,72544183036800958848581706),(1442,576493741612089370),(1443,16175161566),(1444,14610325769466728251436),(1445,2580608),(1446,576493191252230170),(1447,7707912408122804607885429369905235),(1448,999917878962176135),(1449,1012672734756945604285477224482),(1450,69521425955105635693035714),(1451,9335079443521531822237),(1452,1121523865061089449),(1453,1024092),(1454,157236001693722),(1455,70376865202232),(1456,13208413754460270772294),(1457,824256049930616982),(1458,869295345343209638),(1459,70374583320646),(1460,950360688727310483),(1461,15772475614),(1462,1121530463808970968),(1463,576524531696156754),(1464,9187550532427431993513),(1465,1589841045327085672),(1466,9187573055923462799573),(1467,1024091),(1468,1139547611231781084),(1469,8590860380),(1470,8191340772507713495179),(1471,8855486620552901755047),(1472,7383693401798483610300883088785451),(1474,8892402627248079315142),(1475,1139547611231780992),(1477,616566683599825468032359530663),(1478,925788),(1479,1396163716999209010),(1480,1558296054712582203),(1481,1558314197728321565),(1482,134156726853715),(1483,8966176086145489240238),(1484,981902380739747991),(1485,1040432681274491015),(1486,123616539322239865447612450),(1487,70373106712624),(1488,869298093987963025),(1489,916177787583101432530488442964),(1490,134156726722611),(1491,5030639290387257434695406179254422),(1492,1139540462862344379),(1493,2312442308819152052944432278290450),(1494,1085497268139516112),(1495,999920078253408339),(1496,103371348922331841861738518),(1497,8966117537150907105427),(1498,8966176086145422131374),(1499,183631797157962),(1501,1589841041568530488),(1502,127008492601450),(1503,136902151184558),(1504,70373106745400),(1505,13466573562360965169186),(1506,999917878962077719),(1507,103912439291960),(1508,1666466560019808338),(1509,1121502422705299632),(1510,2271899778577775247328590166507564),(1511,2271889873848535090615370251567138),(1512,8154397742012795330696),(1513,8523395679932775022793),(1514,1020120928945484383241955508304),(1515,111225898334040836727963728),(1516,9335151511563212128460),(1517,76473745650166570851934412),(1518,1139547610761887957),(1519,157240565358647),(1521,576529476142719024),(1522,4722884429266144387094),(1523,1121523865061171383),(1524,66498742345056558871937164),(1525,999917328870326343),(1526,9335169527061367455956),(1527,1085494518957662409),(1528,940873120095347694268727517276),(1530,1085498366039531625),(1531,9335151512112766492846),(1532,950329897300754523),(1533,1085473625686147217),(1534,8892402629447102718157),(1535,8929066404872709161106),(1536,1094504467595583690),(1537,97315369525308),(1538,931043344366755122988932989012),(1539,1071983720075411561),(1540,1139544311555875029),(1541,15973703895),(1543,23623368817),(1544,1085473625417711761),(1545,100957481266341228285886534),(1546,7674768884197953249416),(1547,7140116355638183410609267885973597),(1548,8966104026352293486731),(1549,76171292834334579537559726),(1550,1071983720075436198),(1551,1139516821147566234),(1552,76473450479736795956920521),(1553,1139543212648243401),(1554,1396214294534086678),(1555,846779545692643467),(1556,73148203431966121018425546),(1557,188023401275474),(1558,188030649032774),(1559,8966176093291911954534),(1560,9298244509318174605513),(1561,70730351792736861997449354),(1562,4908922547125590342974219367317698),(1563,1094477526137757862),(1564,9335137998015349522633),(1565,8412710713539151020189),(1566,136904768422005),(1567,32040223802813787805122594),(1568,9335174026810354942033),(1569,842273746773524627),(1570,1139544862318362829),(1571,8929061901822569136274),(1572,76473302905787504613982402),(1573,8191345281055679815827),(1574,8892402629997260906670),(1575,972895730300797011),(1576,9187505488733838868674),(1577,1121523865061171353),(1578,1585337445967896656),(1579,71939646596776410427867330),(1580,9187505488733100589209),(1581,11806492736650255753264)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576200,get4 s2576200 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576200 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9d43cf80991039 0x1624315454784d6 0x20cc5a183970a72 0x3a422f880106a6) (w 0x1ae22c4c831106a 0x1314289831f0a7a 0x162427b882f0942 0xebc1db8a810e32)) (q (w 0x20ac400899d0086 0x20d402f87e31046 0x3a422f883106a6 0x156c5aa458989c2) (w 0x14e44198c4d0c22 0xc3c2d385f30a6e 0x209c54685e10bd2 0x190c1d483b10eb2))) (q (q (w 0x17c41688251002 0x3a422f8831106a 0x17ce21988390b12 0x18da315c6fd00bd) (w 0x1b0c40f8303076e 0x20ac22e845b0dba 0x144c29b87e31046 0x19e4073819c8607)) (q (w 0x200421d83b70c6a 0x144c18f81b30606 0x20bc25084c50a32 0x2a0439c87190c56) (w 0x258c4ce80430dd6 0xd4c41a87e31046 0x17cc07484331062 0xcdc27943b789c2)))) (q (q (q (w 0xe5c48385750ae2 0x20ac29b83511066 0xd4626085cd1046 0x15f426b8391176d) (w 0x61426d468d8ab6 0x20cc483831b1216 0x11742f483510d1a 0x99c362468d88b6)) (q (w 0x164413f81f7103a 0x17842f485a7048e 0x146429b86dd103e 0x1a3441784a10a26) (w 0x1cb436a87390e32 0x258c4ce80430d56 0x209425788350c86 0x3a4219883106a6))) (q (q (w 0x1a361db805f0be6 0x1fe4de861100fd 0xc641b283510dcd 0xec41d7882700fe) (w 0x200439686d50dd6 0x10b4416864312c6 0xd4c41284af106a 0x1a3407484331062)) (q (w 0x17c1db85e10b8a 0xa14494407f8be6 0x17842d3859103d6 0x10ec28c80d70332) (w 0x10c37587390e32 0x20bc2508963133a 0x17c1db868d00fe 0x10cc4188353106a))))) (q (q (q (q (w 0xebc4e4407f81d2 0xd465bb80e8850b 0x58426d831b1569 0x1b7c51343af9216) (w 0x20943e6883312f2 0x18ac03f805f105a 0x20ca1dbc3511072 0x10ce1c8839712f2)) (q (w 0xeba2f9cb711215 0x17cc2ad8833072e 0x2c721d7c62b00be 0xe442c145f38ab6) (w 0x241c1c788330d1b 0x13640b6831b0306 0x1b541d785f309ae 0x12bc32189630dea))) (q (q (w 0xebe315882516d6 0x3a41d783531779 0x17ce00e8a52875f 0x12bc62b83ff09ad) (w 0x18ac1d78611076e 0x12621d7c07f104a 0x2094628854f1642 0x3a432186f5105a)) (q (w 0x1fc1a888390bba 0xec4615407f80be 0xc7c1818498876f 0xd4c2508839098a) (w 0x138403f88310b12 0x2a0437586430dea 0x10c38c899d0e72 0x258c59283b7104e)))) (q (q (q (w 0x20d407483af105e 0x20e4219849c80ff 0x1fc32186f506a2 0xd4c18f830280ff) (w 0xe5418143b78942 0x20e456a83b7071e 0x20c41a984a106a2 0x1bac39c871900fe)) (q (w 0x258c4ce80430daa 0x20d407483af105e 0x3a639c899c80ff 0xcf462b83fb0069) (w 0x209449284a90abe 0x13f45da8c1a8607 0xebe1e585a486a3 0x13f40118b2916f1))) (q (q (w 0x2de21dbc8250abe 0x209401183fb936e 0xd0c6184433905a 0x15442b286128b13) (w 0x25409146dd9642 0xdfc1bb844e8dcf 0x1e7e23e8b788ef3 0x3142487c0a71735)) (q (w 0x24a61e284910ef2 0xeaa4dec2050535 0x208c41580350666 0x2b1c1d4807f0fc6) (w 0x18fc60b8ad48757 0x20a432189630dea 0x304a4e4c07f16ee 0x156435d8833072e)))))) (q (q (q (q (q (w 0x127c253852d0e0a 0x1b8c3698943098a 0x3004417832307e2 0x2e5c1d4836506ae) (w 0x161c28780350046 0xe5c5eb40239052 0x289e616859c8d77 0x28fe41784ab0646)) (q (w 0x2c9435d883309ee 0x20c432189630e5a 0x13841a385dd0046 0x1fc5bb805f104a) (w 0xef2011c9c9104e 0x258c5bd8b2508d2 0x10841d94a8d8646 0xfc41fa83a9006a))) (q (q (w 0xc0c41783231422 0x2724413807f00be 0x298427943b38046 0x2dec62a857508da) (w 0xe5c29c86bb151a 0x2c94321872d0dea 0x2d3c1f844f392c6 0x1d8c2898469070e)) (q (w 0xe441c9857d0a6e 0x162462b849f093a 0x161c412882f0ab6 0x16264188839104e) (w 0x29ca1decc550779 0xe541c98ad508d2 0x20cc2c48323077a 0x1d64592871909e6)))) (q (q (q (w 0x190c4b180430dea 0x209c01183b31062 0x20ac41c8b771392 0x161c2e687e31046) (w 0x2e1a011c05f00fe 0x20b44128c510a9e 0xece03f802300be 0x1b8c24f89430989)) (q (w 0xc8c03d83f10b3e 0x20bc1d483dd079a 0x13841a383b7006a 0x113201ac8270b7e) (w 0x258c1d586d5164a 0xd4181882f0646 0x1fc02f8023085a 0x20ca01ac3b3104e))) (q (q (w 0xeac01a84591492 0x1fc011805f0b7e 0x8da01ac3b3104e 0x178c181882f0646) (w 0x20a421983471882 0x16fc1d98827006a 0xd603f802300be 0x16fc5bd8bf71065)) (q (w 0x8de03f802300be 0x182413882a10d89 0x8dc181c4591216 0x16fc31585e3048e) (w 0x1aac03f802300be 0x1b7440042378c86 0x12ac2ce83a907f2 0x20b44128c51046e))))) (q (q (q (q (w 0x1fc011805f0b7e 0x1d4211bc0351062 0xe44419855b14da 0x200424a8b7b0752) (w 0x1fc011805f0b7e 0xd441886430dea 0x178c12383030c56 0x8c02f85bf0c56)) (q (w 0x28fc32186ab00fe 0x258c5928237104e 0x8c02f85bf104a 0x1e7a11bc03500fe) (w 0xfca181cc511252 0x26944d6822d174a 0x9ac40e82d90d56 0x2efc48588210a8e))) (q (q (w 0xa8437e85e3048e 0x16fc56a84590c12 0x8dc4148303104e 0x20b402f807f0046) (w 0xea45b343ab904a 0x20bc25583230b3a 0x20a418188270756 0x8c2df8035046e)) (q (w 0x17c03f882d104a 0xd637788008047 0x242a11bcb771071 0xece41983ab8a06) (w 0xede18d8323185d 0x20c41a88a8d105d 0x1f8c41185670d76 0x190c39688390b0e)))) (q (q (q (w 0x2b5422c8aa7104e 0x1fc11b882900be 0x17c1d984e10046 0x161c1db8ad086a3) (w 0xecc27988308767 0x17343f188231056 0x11a44b18b250b0e 0x2a9c413883908da)) (q (w 0x20a402f8ad508b2 0xd44011807f046e 0x20bc3b18bac8767 0xc1436c8a370646) (w 0x20cc49e8391072a 0x2a9c41383510766 0x1c6422c846908da 0x258c0218ad5164a))) (q (q (w 0x20e42c388231056 0x1fc01182371052 0x181c1648488846f 0x1a621a8c5bf16f2) (w 0x1fc01182370b7e 0x201c2ce402380be 0x1fe0c7850880bf 0x19fa11bc54d0631)) (q (w 0xc621d9c1d50cc6 0x2f7418c43b797b6 0x30ec22943bd936e 0x113609682ec8867) (w 0x1222255c74d0931 0x74c31c44f3861e 0x54c263454783a2 0x4a4174458989d6))))))) (q (q (q (q (q (q (w 0x19fe13382e88c57 0x1a6635f87450b71 0xba2362c3751509 0x2b420646dd9386) (w 0x17042ce46ef8792 0xc623a6c3c10dfb 0x1d462a58c230d8e 0x1d8e18683130845)) (q (w 0xa7a3cfc09f1235 0x13f42f047e38412 0x1d1635f874489fb 0xf42403c3cb1895) (w 0x1d2c2ea482b87ba 0x26965b9849c9253 0x2726189855117d9 0xb7251fc3130aa5))) (q (q (w 0x1aac24e85db0ade 0x26743218987123e 0x12342bb456f92c6 0x29861d883f2891b) (w 0x15da536c3b107e1 0x25cc14d4a7389c6 0xeac3858582951b 0x187c41b86271042)) (q (w 0x242a553c6231066 0xf942f14ac795d2 0x2b1c2a88319177e 0x20b441283430756) (w 0x187c41b86271042 0x186441c86231066 0x17fc1734ad1954e 0x15ec5df85eb1627)))) (q (q (q (w 0x2a9c56883ab158e 0x187c41b86271042 0x186441c86231066 0x2efc58985e28bd7) (w 0x264424b4aa78e16 0x207c07084610876 0x182c16582c70f86 0x208441688250dbe)) (q (w 0xe4430c88390c4e 0x1f0e5df85e8892f 0x1c2c5538585092e 0x156441883530756) (w 0x20dc41988390bd6 0x187c31186191042 0x125e01188290c4e 0x15442be85dd0c09))) (q (q (w 0x1c2c55385848bbb 0x20dc31388210756 0x20e431188330c3e 0xf7456f470b8c32) (w 0x20a62a8854b0632 0x207439f81f71559 0x1284108823f0b1e 0x35c1d483c707fa)) (q (w 0x113c4178831103e 0x169c2ef8c2908a6 0x156441a82a1058e 0x182c30283730ab6) (w 0xef456386c716f2 0xd0c36f83ab1052 0x20dc41988390e16 0x187c31186191042))))) (q (q (q (q (w 0x8c41688250c4e 0x9c42f443bd892e 0x20841d587c2892f 0x188c41983bd0c4e) (w 0x187c41b43ab8046 0xeae01183ab077b 0xeac30885eb0045 0xeae1f285c88047)) (q (w 0x38421c45df8bc6 0x6c03a813e8bd7 0x215416487c48d8f 0x2632385c45f08c2) (w 0x97442947c388e2 0x20960d1829e903f 0x17e216bc99f05ad 0x6640e448298566))) (q (q (w 0x1502417c28b105b 0x18da2a0c4ed09de 0xadc16c483181c6 0x86c2fb483784ae) (w 0xb6241cc2b705b2 0x28b24c6c2a304aa 0x1fa24c8c643054e 0x28b64248011001a)) (q (w 0x722553c0f50539 0x77c0e24aad8a46 0x28b60038a2c958f 0x1672568c49f180d) (w 0x182a589c3e507ba 0x2ab42bf4b1d8592 0x2cde0f081c89643 0x72259fc1a30539)))) (q (q (q (w 0x12a4589457b8af6 0x2d3e09880ca9687 0x15f25b3c3dd0799 0x6b40e64b71899a) (w 0x2e0e0f081ca96e7 0x260e24e89830be9 0x2e625c3c15d09b1 0xddc1af4b8987ba)) (q (w 0x10a25cbc5350a5e 0x3012213c427061e 0x212451644298e8a 0x78c13782ec8e8b) (w 0x2e66104829a945b 0x2e6e16480ed0231 0x47a5d6c62712c5 0x5c2035c11b00d6))) (q (q (w 0xd1c18c4bb58312 0x12a42af8b4318ae 0x1fa44b983ae976f 0x2e545754bb99082) (w 0x2ef60ae81c4972b 0x2efe14e80770531 0x11425ebc1510399 0xf8c2284bdb936e)) (q (w 0x8e414f4bdd8632 0x2fce039814297c3 0x17d25fbc20b0b49 0xcf41984c018a7e) (w 0xf1c602c413081a 0x30360e781c2980f 0x2fda60bc3c50b49 0x6845ff4c1b878a)))))) (q (q (q (q (q (w 0x2f765658bdc9847 0x90a616c55d0391 0xa6c42e4c2f82ce 0x732618c2a10552) (w 0xa22620c141027e 0x12043e7468f8d1e 0x313619383189897 0x1824303837f0911)) (q (w 0x317650a88de98ab 0x28a262fc1f70455 0x1042630c2f90962 0x1722631c347067e) (w 0xc9c5ee4c658c02 0x2f764ed8413081a 0xf3a633c01d09bd 0x13dc26c4c6987be))) (q (q (w 0x2be61c88af898d7 0x178211bca19046d 0x14e42fa4a7594ea 0x37c040810898db) (w 0x37e25085908103 0x82a637c5bf161d 0x181c1ba8533051e 0x14ca638c54f0c0a)) (q (w 0x18143038445051e 0x14ce3018a56888b 0x295e29a861108a5 0x31ce28e84490c25) (w 0x14cc304829114ad 0x184c21f86088a67 0x31cc299851f051e 0x314402f820b088a)))) (q (q (q (w 0x167403d8c7105fe 0x10fe58985bf0b3e 0x12f4105844506a1 0x1ec6388b13087e) (w 0xd462df859f0b3a 0x2b042f084bb0fe5 0x167417f807b06a2 0x14d21a8c5bf0b3e)) (q (w 0x8a21fc52f06ee 0x158401144458346 0x1f6a299c6130a3f 0x126252bc86901b2) (w 0x62c2f14c7188e2 0x2c563118b1498e7 0x31d621f85570a5d 0x29ae1548a6b0c1d))) (q (q (w 0x19e60ce86350cf1 0x236c00680070de1 0x31e60eb800698ef 0x1fb263dc1d70fe5) (w 0x31f6431800d000e 0x7240e1856302e1 0x50409f81c498ff 0x32060a7800d000e)) (q (w 0x320263ec01118f9 0xf7c1e84c818022 0x5940e64c83888e 0x181c1f385c6990b) (w 0x443f84c878c16 0x322643d8007001a 0x322e0b280a70489 0x32362cf8ab30b95))))) (q (q (q (q (w 0x712647c5610391 0xdf448c4c918aba 0x72a649c57f0b06 0x12ac2ec4c958aba) (w 0x6141198276992f 0x326660e832e84ef 0x21d264dc4a909bd 0x168264ec87d0646)) (q (w 0x6140e24c9f80f2 0x24442634ca18316 0x32960c281ca9947 0x6140e14ca78316) (w 0x11843f04ca98316 0x4fc1224cab88be 0x32be3a7859e995b 0x15fa658c4610f8d))) (q (q (w 0xd4c1c74cb38a96 0x32de1e48c04996b 0xd8263fcca918fd 0x91265cc4571596) (w 0x9c40034cbb82ca 0x32fe2b08b96997b 0x32ac3e884711195 0x15642ad87489957)) (q (w 0x330e2df86069983 0x154a662c4a11095 0x56c0e54cc786fe 0x332e0eb814e9993) (w 0x257265fc1a3197d 0x68c29a495d8ac2 0x333e13882ec999b 0x182264fcc9f1731)))) (q (q (q (w 0x2c2663c607198e 0x32a2668c40d16a2 0x56c0e14cd3851e 0x6c0e54cd583b2) (w 0x8f45f9861119af 0x26dc2444cd98486 0x336e1f38b5706f6 0x178c2f2834716fd)) (q (w 0xf941878b8a96ff 0xe9a5c5cb7f0b92 0x2e7a1d2c3a5061a 0xc4c1d143a78c4e) (w 0x337e19186a299bb 0x332670c4e30ae5 0xb2455340cd805a 0x339616382e699c7))) (q (q (w 0x336e3038cdb0c15 0x339e27b855b0afd 0x2b52674c03f01f5 0xe444dc4ceb8c4e) (w 0x33be1388ce499db 0x178a074c0e90b21 0xd4c21d4cf184e2 0x33d61cf831899e7)) (q (w 0x1db267bc0f508a1 0x24923b6c6170a72 0x136267cc347067a 0x63c0e54cfb89fe) (w 0x2f7267ec15d09b2 0x11643054bdd8922 0x4a401c804c99ff 0xc341a0805700a6)))))))) (q (q (q (q (q (q (q (w 0x186430f89008073 0x3406133823c809b 0x340e313824d173d 0x251625089450ed5) (w 0x34160eb826305d9 0x341e2cd807b0421 0x2612684c35311e9 0x158c4fc49d793ae)) (q (w 0x342e396857093f3 0x2d52686c5630c25 0x842687c40b067e 0x3446121823d00e6) (w 0x184a689c1990385 0x6940e44d158ac2 0x12e1c1804a9a2f 0x46408f860b006e))) (q (q (w 0x178c1f282369a33 0x72a11bc5e91926 0x34760c78d1b8312 0x17a268fc5031925) (w 0x3202690c40b067e 0x348e25c874902ba 0xc5c25d84250bc1 0xba2692c311097e)) (q (w 0x1d12693c273058a 0xe5c4274d2983ca 0x34b60f187449a57 0x1d3a257c301095d) (w 0xbfc363474f8602 0x2e261fe8b888d8f 0x320a632c3e718c9 0x12f42aa4c8380f2)))) (q (q (q (w 0x240e24889028aab 0x27725fec55917f9 0x156c36849dd8ac2 0x28b60958a2c8da3) (w 0x349a362c2fd0d89 0x170c3724d27824e 0x316e30d8c5a8dcb 0x28e23f9c0110fe5)) (q (w 0x185c53d4a398c2a 0x2ef62b18bbc94f7 0x32ea659c5591965 0x105c2934cbb815e) (w 0x149e30a8836882f 0x13a41bc13d18c1 0x158468b404f8c46 0x345e31382d898c3))) (q (q (w 0x25ba690c4191a41 0x268c56f496f8012 0x1da6503876895bf 0x1a625d5c2f71755) (w 0x188c35d4699896e 0x19e609c86788d77 0x252a5bfca1516fd 0x1854569494b8c3a)) (q (w 0x1506259854095a7 0x202a41cc61b1071 0x187c4d2480b8966 0x30d64d18c34934b) (w 0x24825eac61d17a9 0x188457d49218c42 0x2d400280b695f7 0x14bc020835e816b))))) (q (q (q (q (w 0x53c3f940b78a5a 0x2c463118b108fe7 0x327a20bc483082d 0x18745f84c9f8412) (w 0x17ee23e85fa97e3 0x2ca2611c00b1845 0x186c5f14b298abe 0x29ae30d8a6a97c7)) (q (w 0x31f2697c2c70b95 0x5946234c7d90c6 0xc00280fa988f 0x34ce22c84509a63) (w 0x24942548525065d 0x34d65bf81ca8a4b 0x320269bc4a1098d 0x98c6404d39941a))) (q (q (w 0x246618689189a77 0x320269ec55d0c25 0x72269fc1cb02b2 0x5440e54d41835a) (w 0x351625e80b69a87 0x352625c8d47862a 0x352e25d84bd0afd 0x10426a6c32311d9)) (q (w 0x5645054d4f8662 0x142a6a8c55d02ce 0x26ec53d49199232 0x59c5bf4d538dee) (w 0x355e03c85a49aab 0x90a6accb130849 0x30742864d559aaa 0x1a5c12f4d5b89b2)))) (q (q (q (w 0x138c480425f8cc6 0x1040d4469791da 0x5520d4c52f0a5a 0x13dc2f14d5d8ce2) (w 0x23a427188fc9abf 0x239427188f29ac3 0x340088c409ac7 0x75c0a78c791acb)) (q (w 0x3400886cc9acf 0x1c0a6b4c1d718f2 0x237c003800d0022 0x326664c84de9ad7) (w 0x22ea6b6c3530879 0x14626b7c8b70b52 0x15745224d7186a6 0x12ae25585da948b))) (q (q (w 0x299a6b9cd1d0afd 0x148c2bf4a6783ca 0x35de1028c8c9aeb 0x5222c7c3b10b1d) (w 0x1d3c69d42bf857e 0x16a44714d3b8972 0x31da6bcc8df11b6 0x4438189990b52)) (q (w 0x35e66bc8007001a 0x1c00680110289 0x4409f4d7b8972 0x17261f085c89afb) (w 0x35fe47d85a911ed 0x119e3ef84671191 0x1a9a0dec1bd05cd 0x16a442946a78cce)))))) (q (q (q (q (q (w 0x360e0eb82e69b03 0x138c2eb4d8584e2 0x362663d81c89b0f 0x1672647c1a3191d) (w 0xf145a84d8b878a 0x354e6a9804e9b1b 0x362a6c7c0f508a5 0xd745be4d918b4e)) (q (w 0x2cde2ae8b369b27 0xa626cac7f3053d 0x1c414f4d97840a 0x8fa6cdc23f1b33) (w 0x36761028c370036 0x72a6cfc5470d85 0xcf45424da182ca 0x2a16206841313b6))) (q (q (w 0x171a223c4470799 0x171e6638c87147e 0x28fe2e283e30bc9 0x366a643c18f0385) (w 0x1c411f4d9b8406 0x14d214bc203052e 0x198c6ae4da38ac2 0x30f661e85909abb)) (q (w 0x324a6d2c1590395 0xd3422b49199232 0x36a6056823e9b4f 0x1fca699c3a91a65) (w 0x36ae11f824302c2 0x28e26d6c28f05cd 0x298251cc6150d5a 0x177c5f34a119422)))) (q (q (q (w 0x36be0eb8bbc97cf 0x36c62f183ab0bd1 0x36ba6d9c27109fe 0x2644a64daf8346) (w 0x7dc116494d84a6 0x33c66788d7a9b6b 0x1f926dbc26b1af5 0x1e72020c03d0082)) (q (w 0x1c3d8800d0022 0x1c39147b18f62 0x36e64698011001a 0x36ee13481590485) (w 0x36f600880070281 0x1f426dfcd7b1919 0x27844854dc181b2 0x15744854b319662))) (q (q (w 0x370c563890a9b87 0x34003813f0282 0x53c2e68c5d0022 0x370e2ae8022958f) (w 0x140c2f185ff15d2 0x178a563cac71662 0x12844604ae98b7e 0x37161ce83189663)) (q (w 0x1ba26e0c0e71b81 0x156c0b646e986a6 0x371e163829882db 0x181a521c5591485) (w 0x13dc0b64dc9858e 0x372e6a58c8082db 0x242c0ef8dcd8aba 0x2b1e56382711217))))) (q (q (q (q (w 0x373e04f80950f55 0x2b526e8c61f1371 0x187c49e4dd38c3e 0x35060018d409bab) (w 0x210a6ebc0db0f8d 0x373e6e787a1012e 0x1b326ecc00d0029 0x233c0068011000e)) (q (w 0x31de0088c769bb7 0x11426eec55b09b1 0x12441e28acb150a 0xcfc1a389029bbf) (w 0xcec1a189029bc3 0x240c2668d0e8687 0x378418c86c5153a 0x11445658a710fca))) (q (q (w 0x1b9a6f0c3c50922 0x185c3b547538ea6 0x379606c86e69bc7 0x2a826f3c1a314bd) (w 0x175c4ba84c70b4e 0x2a8648f863b1502 0xa1a6f4c24d05b1 0xe0c2ab419f833e)) (q (w 0x5dc10d81489bd7 0x2a40a04ded896e 0x130c62f4def814a 0x183c3a586950bae) (w 0x1a243a34df18c86 0x37ce10b81ff0b72 0x37d625f84bb0bc1 0x2e7a16bc61b05ad)))) (q (q (q (w 0x7741754df7849e 0x37ee10285a09bf3 0x37f63a785290355 0x345a4a4c9490bad) (w 0x11a435f4dff8d6a 0x380e12e8d169c03 0x1d1a5a9c2b716a5 0x2a444dc4e058a8e)) (q (w 0x1a62548c6430eb2 0xb6423684690436 0x381e29c8a7b0bea 0x382623684690d85) (w 0xadc2a38e0b95aa 0x1cb43ac8b111c0e 0xade29c86430d56 0x381610d8e050b71))) (q (q (w 0x26ec24d85f508d2 0x15c439a872f130e 0x1cd61ae85348e5f 0x3442700c46d1c01) (w 0xce42ea4e0d8b0e 0x136468e8d5a9c1f 0x384e0ac87fa9c23 0x131a52ec3cb14b9)) (q (w 0x19bc0ab4e159a86 0x33244c24e178c62 0x386e3a585da9c33 0x1f3a70ec71b0a29) (w 0xa841628a7b08e2 0x2c5c31c8e0a9c3f 0x1aac32186f50a4e 0x2d2c1454e0b8c86))))))) (q (q (q (q (q (q (w 0x2f02711c0e71c43 0x186c5e04e259366 0x1f3445a4e278552 0x26cc2f185031c53) (w 0x186c3fd8e27048e 0x57467d4e2b90ea 0x17d40dc8a2899f7 0x29ac5f1875903ea)) (q (w 0x1fe445688890c86 0x7d612482a90c36 0x1fec0b981991c4e 0x21d44218e2b0b4e) (w 0x2d263328b489c57 0x21d4154861b1c49 0x14e470e8de29c5b 0x38c60ed87fa9c5f))) (q (q (w 0x7d2715ce2b10b9 0x190c35582d90496 0x131a0fac2a90c36 0xaa45e04e339016) (w 0x14c41ab88aa9c6b 0x22bc62c854d16ee 0x140c3fd4e379116 0x1eac71b85e91c73)) (q (w 0x15847138247049a 0x22d430d87cc9c6f 0x210c71688b31c6e 0x73c0e44e2d90ea) (w 0x67a16bc2d71c6f 0x6bc33bc6650cee 0x183c535864117c6 0xaa430d87f9115a)))) (q (q (q (w 0x66c15b83b29c77 0x22b444481f517c6 0x169c458861b0ff2 0x93c12582490b3e) (w 0x21d442187491c4e 0x160a0fac5870a1e 0x38f627b85631c62 0x38f671e839114fd)) (q (w 0x38f445a839714fd 0xb5e2b182d69c7b 0x38f65d689871c79 0x21d40fa82d71366) (w 0x1b641dc41f59c5a 0x16442ca86670b5e 0x1cdc0cd80e301ce 0x186c0218a6b168a))) (q (q (w 0x389c43a42d78552 0x66c07188369c7f 0x22b45358b4505ae 0x7dc154861b0ff2) (w 0x38fc125824905af 0x38ac71681f5116e 0x7d642e88751086 0x131241bc5a718d9)) (q (w 0x2acc1e64387870e 0x20dc45943cd8b4a 0x15742b08caf116a 0x9bc3fd48379116) (w 0x38b609382ed1c57 0x10c4dd88370c25 0x185c69e88b4906f 0x7743c24837906e))))) (q (q (q (q (w 0xbb40c287fa9c83 0x390e0e587850252 0x390a722c15d0395 0x3643e78e439c82) (w 0x391e30881f510ba 0x39045a5cb4b105d 0x20dc30886191c8e 0x52241bc85d03ea)) (q (w 0x1aec58884e71c02 0x286c5998e478a72 0x169c30b8de30a72 0x158465788b51166) (w 0x343430988b10aba 0x222c3fc88ad1112 0x39243088e429c93 0xab415887cf03ea))) (q (q (w 0x20de41b885d0566 0x38b2721c641105d 0x5440e14e2d9c82 0x6646e782311c93) (w 0x19043e782871c5a 0x2d1430780d90d2a 0x210c45b81f70c32 0x2592725c85d1c82)) (q (w 0x390417382470c32 0xacc3e78e2d1b9e 0x22dc0fb8e4b0542 0x7d441b885d1086) (w 0x20de23889b883eb 0x18a2725ca1b1bc5 0xadc0ea4e4d81c6 0x199471e86811162)))) (q (q (q (w 0x93c12582491c76 0x29ac5e081af1366 0x1fe4456888917c6 0x21d4154861b1086) (w 0x21740fa81eb0b0e 0x92416b8e3a856f 0xadc45b8e3f0496 0x21d40fa81eb1086)) (q (w 0x261c24c42b790ba 0x1a0614486a105af 0x186415980d908e2 0x2e860ee8ba09c77) (w 0x4a4176824712c9 0x1a4271ec84303ba 0x38fe30c80e708be 0x373c30c8e3d0f09))) (q (q (w 0x7ac71d87cf1c5a 0x7d615b885d03ea 0x62c5748df71171 0x189c45d87fb031e) (w 0x124c68642b7839e 0x38ee09287849c5b 0x1e12358c6b10b41 0x35ca71ec7fb03b2)) (q (w 0x348c2cf4d738aba 0x35cc2ff854b0396 0x1fec2ae81f51176 0x22c42b18e449ae7) (w 0x1abc48f85d709c6 0x169c45c89b305b2 0x7d445d860516f2 0x2ba2727c8750c4a)))))) (q (q (q (q (q (w 0x3894728c2751a36 0x222c72785ff195e 0x7d445d87fb0542 0x38f46b988b50c4a) (w 0x1c0424c4e4f90ea 0x22ac65780e71c86 0x393c22c84810c02 0xa846b988b50c4a)) (q (w 0x7d445d885d1116 0x2e26b9c8751c7a 0x350406980d5010e 0x1fec6538a19005e) (w 0x170c2a8854b0632 0x22ec2ae86090c16 0xbe457888b03ea 0x38b45da8ced0b05))) (q (q (w 0x152c31381cb1a82 0x11642408b57068a 0x222c457855d005e 0x2522017c1f51176) (w 0x158c45880b989c6 0x2ed62548c1c81ab 0x2e460ec8b102ba 0x222c457854f0632)) (q (w 0x46c4d880d299db 0xe0c3b18d41030e 0x33b42a98ca70396 0x16fc45c87fb0b86) (w 0x182445a860b0b4e 0x26cc06a81f51176 0x18242d385bf1172 0x22d431281f51176)))) (q (q (q (w 0xe646cf40d590ea 0x26cc2d389389363 0x189466186071172 0x27bc3584ced90ea) (w 0x190c2718e1a8d63 0x22e44d98c1d1b3f 0x32bc3fd8e510aa6 0x2d5c2428ced0bfa)) (q (w 0xbc45a862501aa 0x22bc71d8e3d1ae6 0x21d40fa88bb1116 0x3563108df6805f) (w 0x38c445a86251321 0x21d401787cf039e 0x3645a54c1d90ba 0x21d43e782a70c4e))) (q (q (w 0x1d3c4f28e2499db 0x1f3c153862719da 0xbc0fa88bb10ea 0x3742017cc1d10ba) (w 0xadc4214c1d872e 0x2f1e3138bc6856f 0x24e445c4ced90ea 0x196a6b9c5a70b7e)) (q (w 0x22ac073891b0d62 0x35cc30484590902 0x22ec42e862719da 0x1eac1268dcf03ea) (w 0x72a358c84310ea 0xbc3584ced9a46 0x6640a88c908d63 0xa2c11788b51ae7))))) (q (q (q (q (w 0x18ec3558de90c4a 0x196c32e89130d36 0xa9c06c86e7049a 0x373c15b86b10f9e) (w 0x210c42e802f0f56 0x15a017c87503ea 0x153c3a442b7805a 0x1ac631389fa8c4b)) (q (w 0x18a270dc3d70b79 0x38ee48d8e2d8136 0x7dc4ba81751c2d 0x28a270bc2a3054a) (w 0x38c1438e3d835e 0x2f045a2869b0492 0x22b4444804313f6 0x5cc45b81f70ff2))) (q (q (w 0x210c43a87fb0c4e 0x37c470b4e4f90ba 0x22b445c89b31bee 0x183c34a88750ff2) (w 0x7dc02187370b22 0x17a26f8c843116e 0x9d42a8850318b2 0x222c45787fb1c52)) (q (w 0x18242d3860b1be2 0x7d445d86270542 0xbc727885d10ea 0x37de71288749be3) (w 0x31642ce84ff0c49 0x9d4560807b15d2 0x16fc5bc87fb0416 0x222c4578e4f1bee)))) (q (q (q (w 0x189c0fa8df11176 0x494025462590ea 0x1dc0368119023a 0x16646838bf70016) (w 0x1f3c10686090c16 0x37c431282a1054e 0x21d40fa88bb10ba 0x7dc01788b68097)) (q (w 0xbe421885d03d6 0x373c126862712c9 0x21d4421804b0f56 0x189c340404b805e) (w 0x116424088ab01ce 0x1a0606c89568c4b 0x6dc3188e2d1605 0x1a8432a863f0216))) (q (q (w 0xb6412582490512 0x1fe4456888905b6 0x36422c88751086 0x18943e786810c4e) (w 0xb5c359410b90ea 0x18c45648e3a836f 0x1fe445688890496 0xb5e43a86271086)) (q (w 0x22d4092839f056d 0x38ec31881d30f0a 0x73c3fc88ad1112 0x6dc16b82dd1592) (w 0x12045ab88ab0c4e 0xa9415382a30f9e 0x210c44588af0216 0x2b22085c45910ea))))))))) (q (q (q (q (q (q (q (q (w 0x1204455891b0c4e 0x1ddc6f241b788b2 0x6dc3e782a701b2 0x12c08587ab1b9e) (w 0x22ec421885d005e 0x33b2017c87503ea 0x16fc304404b8c22 0x6de0fb8b448217)) (q (w 0x329a15bce41005d 0x4a43c242d78aba 0x22ec16582eb0c4b 0x217232ac02f03ea) (w 0x22e430f855d1696 0x1a06150885d01b2 0x1dde45a83971ba9 0x19543e788b90d02))) (q (q (w 0x4ac3c24681856e 0x1eaa13cc27912af 0x169c13c826f0ea6 0x22e430f88430c12) (w 0x22ec32a87cf01b2 0x91c175885d03ea 0xadc340802f05ce 0x19561cb892a84f3)) (q (w 0x22aa3a9c61d1b0d 0x256c48d8de51896 0x1eac6e784990e02 0x22e430f84591086) (w 0x217434082e71c56 0xadc01781f51176 0x255c667427984f2 0x1d3c6ac42b78ff6)))) (q (q (q (w 0x27345748613068e 0x196c34d8a63116e 0x210c15b87ab1bca 0x1fec13882a11c82) (w 0xb2c3e780d904f2 0x217401781f51176 0x3643118b4a856f 0x1f3c15b861110ba)) (q (w 0x2b1c45a82a10596 0x7d445d82791c82 0x373c5f242b7805e 0x42c1238273116e) (w 0x390442182b705ce 0x2b1c45a862310ba 0xbc0fa88bb04f2 0x3641cb86908d03))) (q (q (w 0x9cc6e786250f9e 0x390415b82eb05ce 0x2b1c45a885d0c46 0x1a0422c802f04f2) (w 0x8da017c1f51176 0x22d44f98ce70ab6 0x7d6458888b115e 0x13d2017c02f104d)) (q (w 0x9e626384cb066e 0x160450c837f0631 0x1c1425384c6856f 0x164470d859489eb) (w 0x1a0625483508c4b 0x16422ddc3db0b75 0x1c140a484a30b5a 0x1c1627f8cf08947))))) (q (q (q (q (w 0xc3c1898a9d076d 0x2b264db860893e7 0x16025f2c07b0415 0x333e2a58c4b8ab2) (w 0x22ea15bc3e3056d 0x33c6313885d1c6a 0x391a683c6271781 0x158445a88b303a2)) (q (w 0x343430988b10aba 0x190c5f18ad50e5a 0x189c3fc88ad1112 0x356645c885d04ae) (w 0x3824071868903fd 0x6bc58b882f14d6 0x382c37a8641039e 0x2b54321860f17c6))) (q (q (w 0x356430886270552 0x88c3fc88ad1112 0x22e412b825b10ba 0x33c4413802f0b0e) (w 0x383c49e482f9176 0x17d40dc86391c12 0x190c5f1874b0eb2 0x222415486271472)) (q (w 0x22e442e87f9115a 0x95c4178d6f116e 0x22ec45c8cf104b6 0x35661a98b90905f) (w 0x35be1cb87170d65 0x139470387170ec1 0x35bc16c8c5b0e5e 0x22d445983970a72)))) (q (q (q (w 0x34342ae85611162 0x1fe445688890c26 0x217445d82a90c4e 0x1c5e2c3882f0b9a) (w 0x1fea3b0c1e10b01 0x38e42c14d6f84d6 0x6e434186769be3 0x316c15485f91072)) (q (w 0x1b263648c128cef 0x15145e68721063e 0x1b243a045458372 0x86c34c85b9063e) (w 0x11b423485450bea 0x27ac4dd80e30cee 0x1bd437b86411c86 0x37c41c8849d0e02))) (q (q (w 0x1fe445688890a1e 0xbc2c385cd0446 0x7d40bd842d0c22 0x73c67882470ace) (w 0xaa438b899f18b6 0x20bc42e88bb0c4e 0x19de68f87fa8a8b 0x316c0e786110a8a)) (q (w 0x189c4178717133e 0x33622a2c85d1176 0x73c4458c611c26 0x189c38b899f18b6) (w 0x33c4123885d1176 0x169c4c14699805e 0x14e439784e10bc6 0x22d41cb86991166)))))) (q (q (q (q (q (w 0x91c4cf8c5b0a8a 0x22b438b849319e2 0x22ec15486270ff2 0x161c41785cd10ba) (w 0x1a661ce8cf48a8b 0x300a2a2c545104d 0x217445d82a90c4e 0x1bde313899e8d93)) (q (w 0xd5418f8395071d 0x20c41aac6cf0d86 0x39c675846d08d2 0x7d44b18b4b0daa) (w 0x1b2437b82d9048e 0x1fe445688890a1e 0x217445d82a90c4e 0x1c5e2b38827105e))) (q (q (w 0x9e419b8e010e25 0x350c2508945098e 0x7d44ce8a8119d6 0xb6462d824702f6) (w 0x1c5c45986c90dee 0xaa431388ad1112 0x20bc2e6885d1176 0x159c4138545116e)) (q (w 0x21745f188ba83eb 0x1bde4f488b08d93 0x19ec2a381f3033d 0x39c236846906aa) (w 0x2d2c54886d30c82 0x22b44448de30c1e 0x22dc15486270ff2 0x7440e7850f104e)))) (q (q (q (w 0x22ec36481cf0dee 0xbc413854510ba 0x38ba0cfc1f5116a 0x66445883558942) (w 0x73c0e581c902ce 0x22d40cf88b30d92 0x22ec017882703ea 0x67e43a8545116e)) (q (w 0x74472385b10be9 0x33ac5f1872d0eb2 0x22c445985390c86 0x15742b18561116a) (w 0x189c3fc88ad1112 0x67c41388b70552 0x21d42a288bb10ba 0x7d64b58288833f))) (q (q (w 0x1fea2a2cd511921 0x22d40178e311b4a 0x72c0b387488d93 0x16041a28cda8def) (w 0x1cbe1668cda8e2f 0x2e7a417ce311169 0x189c3e6485d839e 0x260e051898492d7)) (q (w 0x209c364896b10e9 0x190c1cb89708d93 0x169c4a5496b8c4e 0x2ba41a3807e933f) (w 0xd1c5ab407f939a 0x26ee4e68ae90216 0x1322548c5bf1a69 0x2f0c2a44b4b82a2))))) (q (q (q (q (w 0x2f361b585489787 0x324627c839f0b05 0x336602187190a31 0x15844134cf18942) (w 0x209c2ae877699eb 0x14dc1fd47779172 0x17c27083470eb6 0x16fc4f989cd15d2)) (q (w 0x1fec13581591a22 0x22d4017888b115e 0x33d43bb855d0e9e 0x67e413819f0d92) (w 0x209a1fdc1591a21 0x8dc2bf46c98aba 0x1dde12787c4846f 0x2322100c6870401))) (q (q (w 0x2322343c90108be 0x309a4f9c90116ee 0x346564c278342 0x1fcc0a78011000e) (w 0x18bc32880ea995b 0x18be1348cac81d7 0x19463a28503109d 0x33d617982f707ed)) (q (w 0x54469ac1cb0045 0x1941004df1839e 0x1a9c16042018276 0x17da353c2150583) (w 0x140c11b4df788be 0x18c2705c1e71c0f 0x11c43cb4e0f8492 0x24ec709c4990ee6)))) (q (q (q (w 0x381e0f28e069277 0x1e421a5c34b0065 0x13fc26e4e17872e 0x44c086829a9c37) (w 0x140c0f385829c53 0x28cc40f87a09c6b 0x28cc53e87a4903f 0x38ee0ec8da494fb)) (q (w 0x390e0ac8b630395 0x36f60a7800d1b79 0x17a723c3d50d6d 0x2b046bd405f8b7e) (w 0x39462df89e51c9f 0x394e008800d01f9 0x1fca72ace2d138d 0x18bc11f4e5783ce))) (q (q (w 0x2c9421883f28c5f 0x10c64b18ad50ca6 0x14ba72cc8db18ed 0x396e3088d7b1b7a) (w 0x26e272ece171279 0x93c3bd4e5f9c2e 0x296c56a4e618f2a 0x4fc11e4a5b9272)) (q (w 0x3996003800d1cc7 0xc5418b8489134d 0xe5c246804e9ccf 0x1e5c22f8786891b) (w 0x1cce1f487329cd3 0xaf63ed82bd11f5 0x39ae3ed80db1189 0xa7a736c6290e41))))))) (q (q (q (q (q (q (w 0x103a737c7f31b7a 0x394c14f4e718662 0x11ac3614e739b7a 0x8143174e7588de) (w 0x18be3f9862e9cef 0x2d1273cc0d90ca5 0x5846884e7b83d6 0x12dc25985d49cfb)) (q (w 0x39463f98e509cff 0x2112740c4f70bd1 0x1ae2741c8ab013e 0x36f414c4e8581ca) (w 0x135a743c9cb0fe6 0x396a744c30105f6 0xd9c21d4e8b8a96 0x117402189b913de))) (q (q (w 0xc00280fc9d1b 0x39ce3f98e729d1f 0x3762748cb531c11 0x21526ecc0070022) (w 0x39c41d4e9396ee 0x3a5e01680509d2b 0x45a74cc5030bd1 0x3442044c47b0112)) (q (w 0x3a6e2f489cd0312 0x398a732c7f31cc9 0x191c0504e638286 0x191e1cb85768143) (w 0x10e25cbc611172d 0x3a62142c43b050a 0xc8c2654e9984ea 0x1dde3bb87de9d3b)))) (q (q (q (w 0x3400380110dfd 0x28543088e0a9d3f 0x3a861ca893c9c17 0x3400380110de5) (w 0x264631389909d47 0x203446a889d1281 0x6a630881a89d4b 0x2f962ce8be50b3d)) (q (w 0x1ae2753c5070631 0x16642f143ad875a 0x3aae23087c89d53 0x36f2756c46115f9) (w 0x3ab43e34eaf831e 0xb1c7434eb190ce 0xb1c2f686dc9d0f 0x23bc56388f28dbb))) (q (q (w 0x9cc4be4eb391ea 0x3ade3ab8ce49d6b 0x23944778d8711e5 0x21a46c3886c9d73) (w 0x186447d4d8790ca 0x1fcc6df4ebb8c46 0x39cc24887fa9b7f 0x53c0088e649d7b)) (q (w 0x30460958c109ccb 0x36f275fc4bd1b79 0x35ec3088b971a8e 0x1c24051813e9a8f) (w 0x10c2384c23f047a 0x1c3ff4431812e 0x3442760c011001a 0x3b0e0b084ff15d2))))) (q (q (q (q (w 0xba417381e90259 0x3a8e46b8ea29d8b 0x3b02763c32311cd 0x36f46e34ec1917e) (w 0x3762764c9cb0fe6 0x11c43ef478b8f16 0x23ec23887da9bb3 0x37666ec89009d97)) (q (w 0x78c766c12905d9 0x63c61b8be69d9f 0x2f25f3c2630306 0x98c4c54025804a) (w 0x262e6df8c76817b 0x2ec263bcc5d0fe5 0x25c4ce86531352 0x2fea768cb231763))) (q (q (w 0xb2c3154ed38252 0x3b563f989e48c57 0x273458985070849 0xf6c214450795d2) (w 0x252c1cd836d123e 0x375456a899d09c6 0x3b5e58987688853 0x15276cce690931)) (q (w 0x13542094edb8252 0x21bc07388ca9dbb 0x3b861bd84869dbf 0x512771c3130855) (w 0x3b2a772c0ad015e 0x23da773c49d072e 0x1262774c8fb15a6 0x1f3446b4ee79dce)))) (q (q (q (w 0x3bb63e68ea29dd7 0x2a6a774cee911f1 0x35f2777c7f3000e 0x35f6006814f000e) (w 0x16fc4e68b890b39 0x104c19e842a9de3 0x16fc5bf4ef3881a 0x32c6658885e96ff)) (q (w 0x203c1318d9d0281 0x14a45678dbd05fe 0xa6c01e89cb0aca 0x14a61638d97040a) (w 0x8fc12181830fe5 0x203e16389cb19ca 0x342a777c2631ddd 0x252c5c686430bde))) (q (q (w 0x324a2f7c39709c6 0xa22685c1e509f6 0x4fc6804ef581ce 0x100c5294d018022) (w 0x14e46704403803a 0x1e5c529c78f0f22 0x23bc6bf80de9def 0x16a46364ef991ee)) (q (w 0x239c47688e911ca 0x78e0f18e9e9df7 0x3a7e581891b0fa1 0x3b9e32186f51dcd) (w 0x2c6a77ec5391665 0x78c1764b1b8256 0x252a0f1cb3d0faa 0x12446c647d58b52)))))) (q (q (q (q (q (w 0x378625d8de09b1b 0x35a26f6c1371bd9 0x158c4bd48cf919e 0x32462ad8c9092f7) (w 0x36826b4c6111c85 0x157c2924da18c22 0x27a62b189e88a4b 0x72a670c61d19c1)) (q (w 0x352c5054e438c22 0xe619d80389417 0x348a58fc139163d 0x12d45a44d238e9e) (w 0x3a6e1358e9a9693 0x2f0a761c26b1d85 0x4ac0f14bc3896a 0x10ce538843283c7))) (q (q (w 0x7b2496c61f1259 0x18643e141ed8276 0x2e2e50a8b8a8f87 0x8da703cac71c0d) (w 0x187c24a42379a96 0x2c5e30f8b169dff 0x12326fbc6191bed 0x185c398448d8c46)) (q (w 0xade6a582b68e63 0x1fca703c14d1c0d 0x3c062978299097a 0x239a66ec30f19b9) (w 0x30ca77cc8f91df2 0x32e41e783df0626 0x3c0e25086cc9867 0x203a641cc831509)))) (q (q (q (w 0x203e16389cb1dde 0x33a2777c4e10b09 0x1694228844f040e 0x3c1e04b8b029e0b) (w 0x1a5a784c2ff0b39 0x33da785cb5f15a6 0xb145534f0d8752 0x1c0068d00954f)) (q (w 0x17345f3814f18ee 0x33825f3c267142a 0x33d44444c778a72 0x4409f8c9899eb) (w 0x34060a78007001a 0x3863eb80e11181 0x8f4787c28f0385 0x184c2b180229e23))) (q (q (w 0x5642b089d89e27 0x59c2b18d5a93b3 0x15840d18f009ab7 0x3c5663b88ce9e03) (w 0x35865af8f0b1ac1 0x21b43ef80971cf1 0xfd273cc8b90f76 0x1d2c4d68f0b8646)) (q (w 0x68c63a4f17925e 0x37640274f198ac2 0x3c1c3ed4f1b91f2 0x352c69c4f1d8f6e) (w 0x24645054f1f8aba 0x282e6bd8d5a9233 0x15842974f2183ae 0x35866b08ee89e47))))) (q (q (q (q (w 0x323205ec0bd1215 0x184c10280230e9e 0x8c0ee8e5c9217 0x1e3409487d6991b) (w 0x2d7c2718697165e 0x4a43ca4f259d46 0x3c9456a8dd91e4f 0x1ecc78387d69bb3)) (q (w 0x21a2783c8b110ca 0x376278ec8b51e3a 0x3234173824704c6 0x1e145d887709bb3) (w 0x4a40898ad51cd2 0x3b444624bb19dce 0x23ec45a87b716ee 0x2ec65d88dd89da3))) (q (q (w 0x2ec4093812b1275 0x2ec60118c8d13d2 0x3b42646cf2113d1 0x3c546dc4dd98f9a) (w 0x3b4617681cf03ae 0xbb4773c1d71ad5 0x378c50d8ed09e2b 0x75c4e28ea31ad6)) (q (w 0x32346ec826505da 0x2ec60118d151762 0x32366498d1b1231 0x2d1c01181df0aba) (w 0x12ac4364dd99762 0x2ec455d8dd88957 0x16d62da823c9763 0x376617d830b0dc1)))) (q (q (q (w 0x233c6dc8c771d45 0x1cb463bc1d7039e 0x6840e14ed18c86 0x3a8c6bc8c6c9e43) (w 0xa8478881591b72 0x190c3ac8ed105ce 0x2bc790814298db 0x8f4121820318f6)) (q (w 0x1a5c25084c702a2 0x22a447d88f511da 0x267454088ff11c6 0x8f414884529da3) (w 0x29ec0ac845908ce 0xb9c15082c51ad6 0x1284575834d1dce 0x23f447c88eb11e6))) (q (q (w 0x8c5d88ed118da 0x10c38c86430eb2 0x175c2718dda98db 0x190c3a58ea31af2) (w 0x31b46bcc263048e 0x35dc63682631ad6 0x31b60118d150e92 0x27147518e4b18ed)) (q (w 0x7743ca802303ae 0x2fac26449c58046 0x8440a8823900f6 0xe2c3b642119a22) (w 0x5440ac84c91b72 0x2a042718211047a 0x54471944c9933a 0x7cc5b7823d07aa)))))))) (q (q (q (q (q (q (q (w 0x14f429f84a103d6 0x3be44348a390bea 0x203444e8d7f11de 0x2a0477d84c911ee) (w 0x10c4ce87590e6e 0x16d2264c2a10c86 0x12844ce8a810422 0x23ec47a88ed0d2e)) (q (w 0x13944a0421191fe 0x34440a884c709ce 0x16c42d783690336 0x1c6c2fa85f90a2a) (w 0x14e425087591286 0x21b447986431bc6 0x229446e88f911d6 0x84426488fd102a))) (q (q (w 0x31b401182e70542 0x35e4108c9c51762 0x84610882631ad6 0x13261508cab14f5) (w 0x29ec26481291cd1 0x17d42d38d8b0542 0x73c17682e70542 0x13265d8853919c2)) (q (w 0x7d22dac8e10851 0x16d20facb0301b2 0x267454089090b0e 0x77452945b589c6) (w 0x256c0fa45f9839e 0x1e3a0fac60f0c82 0xa840fa87d90252 0x219c2fc82ed05ce)))) (q (q (q (w 0x1d6401185b50992 0x31b43a486430e5a 0x233c01141f58422 0x362c22f88c08993) (w 0xa8453d85f50b4e 0x190c3ac84c905ce 0x7d447688e50a72 0x7d610887491762)) (q (w 0x132601181dd0f21 0x16d63ed8b2f11f5 0x16d42fcc1290f21 0x7d60fa84c905da) (w 0x376c0fa82471b3d 0x98c75181f504c6 0x364423341f583ea 0x1f7c15988290bea))) (q (q (w 0x3c9c78a802288cf 0x13241318d6a8993 0x2ec4321875908ce 0x23e4479853910da) (w 0x1d2410881f51202 0x39f20fac53318da 0xf14227421184c6 0x7d678981f488cf)) (q (w 0x27a2264cbd30631 0x34f401145b583ae 0xfea0fac1f50edb 0xb1c2e3482984c6) (w 0x2506271875a91cb 0xb1c78081d713b1 0x7d401184ad11ca 0x77c2ae8c8091cb))))) (q (q (q (q (w 0x2d9476449c594ce 0x184c1028d970382 0x272c01189c511ca 0x167a472c1f5058e) (w 0x181c6bd84bd0fe6 0x8c1fd8eec938b 0x4ac72e49d991ca 0x2d966cf878c94a7)) (q (w 0x27664ec82631dd9 0x252c19185a7144d 0x233a513ce791e0e 0x91c1738cc7133e) (w 0x4a4165879516ca 0x2c9431f8749144e 0x22c2467ca5312c6 0x222445688b90852))) (q (q (w 0x233e2c385ed119e 0x18fc094812b1e39 0x233c49e89631c2e 0x23940fa89d91a2a) (w 0x75c17641f58046 0x190c1cb8bd4919f 0x35ac7518ddb09c6 0x7d4011899f9a0a)) (q (w 0x25841e28f0483eb 0x24f422c8e170252 0x23944ec87cd15aa 0x8c0fa8d150e92) (w 0x3a8a0fac023133e 0x267e12188e582b2 0x7d401181df1e3d 0xba41318e8683eb)))) (q (q (q (w 0x3c4c0fa49d9858e 0x294e1018da8944f 0x2d9618382ff1bb1 0x1e325d8ca091cc5) (w 0x1f544354bd39dee 0x2f56437886910ca 0x1d225f5c0410391 0xf947794c6d98c2)) (q (w 0x1bbc10380ad0b42 0x1f544414c778792 0x338643e8881110e 0x1ef43d987d50f71) (w 0x3584670825d0f6e 0x81454c8aa28fab 0x35de1ae85649533 0x21a43db82a91c05))) (q (q (w 0x1f526bcc88111f6 0x35e23eac90b144e 0x289c32186ab0f9a 0x2a5c62147d58faa) (w 0x184a54bc0a3142e 0x116407884531aee 0x2ddc56a87db118a 0x1f3437988fb165e)) (q (w 0x2dba54bc7d5152e 0x11643ed88c51e1a 0x2b545978b770942 0x23dc68a88e711de) (w 0x2a5c3e688fb1afe 0x275e05589d6952f 0x17d2485c90b152d 0xaa45f185a90ada)))))) (q (q (q (q (q (w 0x27ea474c8ed11d2 0x1b0c0a48547054a 0x24344a583db0d7e 0x39fc47484e31212) (w 0x96c12b83990736 0x2b543a587591502 0x190c4ce8d611baa 0x289c4858ce117aa)) (q (w 0x202c0dc89fa8733 0x11b423485d50bea 0x28e43a5875904ae 0x227440686431ac2) (w 0xaa447b8d7f11ce 0x23a65138ce111f6 0x242622f8b411bed 0x242c5ea839911d1))) (q (q (w 0x49402280548733 0x73c40386f31c2e 0x11641c887db118a 0x37545978b7717c6) (w 0x220447d886915aa 0x242c3ea8a270f9a 0x32a461b43998732 0xa7c07c8e5302b2)) (q (w 0x228a3eac2050342 0xa6c0a082051422 0x196437f82c9053a 0x5045f9829e8dff) (w 0x261437f87ff14e2 0x1bfe04880ab0146 0xa7414d82030281 0x23a60558982900f)))) (q (q (q (w 0x242e04381250195 0x70a4c1c96115a9 0x69439a4a119806 0xf042d047358ac2) (w 0x275e4eb879c952f 0x9ea5a0c25d1271 0x275c731814b0176 0x21da4ebc3ed16ca)) (q (w 0x118456a4b659d56 0x3386240845097ab 0x21da6b0c2c9100d 0x28426bbc87f1ada) (w 0xa7400682a102b2 0x3a843614a118342 0x202a6bcc09d0c6e 0x380c4c68b5f054a))) (q (q (w 0x364632186ab04ba 0x1546ecc1d91d45 0x1edc3c88045024a 0x375422d83911b22) (w 0x260c44e880d15aa 0x21a446280e71d1a 0x289c44088d71422 0x271c03086289bc7)) (q (w 0xa9c581846b168a 0x227440687db14ae 0x21a44b1863f11aa 0x1edc0928e969bef) (w 0xf6c18c893904ba 0x37dc08286b707a6 0xec1ac8e17162e 0x11641c8836d08a6))))) (q (q (q (q (w 0x235444e8ad51baa 0x190c37a800f11ae 0x17b45088de3085a 0x239c46b8a271102) (w 0x1edc37f823a9423 0x3a8c123825d02b2 0x201c10182a11a0e 0x289c44080230732)) (q (w 0x1bfe3e686f30026 0x3a8c123802b1215 0x49408c82a11a0e 0x36443db8791010e) (w 0x2584596845b0122 0x116444e880d118a 0x378e56a8dd506da 0xea41e38c2b1169))) (q (q (w 0x2b5422c8de308a2 0x289c4408963164a 0x284437f88690de6 0x1f3447380230732) (w 0x3c407c89828733 0x3237fc3990f9a 0x1e4409280510056 0x116c1c88d910f6e)) (q (w 0x22744068ad51baa 0x289c4408e8d11ae 0x35c46280ff10d2 0x18471e4037806e) (w 0x2d14710825704b6 0x1f6c15389911a0e 0x21a4329803701e6 0x203451388810dfe)))) (q (q (q (w 0x1f3447388d5113a 0x260a01bc39901ae 0x22d237fc0ed01ee 0x235444e880d1af2) (w 0x30144628e8d0ca6 0x35c4628ad508b6 0xdc379807100f2 0x38f24c1c7cd0732)) (q (w 0x341c710825704b6 0x3bc3ed82a71322 0x16c37f88691306 0x289c44080370de6) (w 0x1f3446a889d101a 0x23e201bc39901ae 0x18e201bc0370f9a 0x81c1d74399854a))) (q (q (w 0xc3c1ee8d4e875f 0x4f42ca46ff87a2 0x76c0e449838276 0x8a6a7c0231423) (w 0x1bfc6024d798342 0x299653283188dff 0x36926c8c76d006d 0x37de2ae8de383b6)) (q (w 0x291e32186ab148d 0x3425b4c07b16d1 0x1a0a719c33d0682 0x275c4c24e3d835e) (w 0x2a6e2ae8a9a93af 0x355a723c2f71c8d 0x12846b84d5780ee 0x394e54e84869c97))))))) (q (q (q (q (q (q (w 0x22402a802d1b89 0x3c59b80451446 0xed41d6402d83c2 0x2260568dde808b) (w 0x1a8416c89510511 0x62c6de43ad8d66 0x25460e581cd0d67 0x2a5a511c1a1053d)) (q (w 0xf242d24a978b86 0x301a73cc2071b8b 0xd642274c07815a 0xbfc17d840a9cfb) (w 0xc4c1bb8c289d2f 0x12ec25e857c9d43 0xcfe19f83309d57 0x12bc0a28ee51765))) (q (q (w 0x39f673e8ade9767 0x3b261ba837f0a59 0x2ed206ec0dd0c51 0x3a5c6264bb582a2) (w 0x13dc62b4c4d9206 0x37740c18d1e98af 0x168a0b6c16d09ee 0xc622d1c3df07ce)) (q (w 0x2fda6eec8d7113e 0x3b4618082ff0026 0x164a037c06f0115 0x32f41744593975e) (w 0x12e425e852c975f 0x3b9e2a580b6997b 0x23ea53eca7d1079 0x232a776c61d0c2a)))) (q (q (q (w 0x23e277bc8f519e6 0x72a77dc6150c2e 0x39c21c4f0189aa 0x8a783c7f71e0b) (w 0x35644624f0d83c2 0x37a404a89169ab3 0x351625c8d44922f 0x37a6186830f090d)) (q (w 0x2c8a788c1e113d1 0xdfc7294f159562 0x2e42729cb290952 0x1d7478ec9ef0712) (w 0x200a78fc4590086 0x2dd4770480386f6 0xdfc57b4aff95fe 0x34ec4f04ee186f6))) (q (q (w 0x2f42438113153a 0x122c01181df1006 0x7946bd41138ab2 0x3c7a69dc8030a5a) (w 0x1cc7384f1f8c32 0x7a476d4e71800a 0x82a76dc38106f6 0xf9c2d08f219ce2)) (q (w 0x44c770848707be 0x2d6e22c8b5a8227 0x26e23fbc7f71ded 0x232c78ec0431e3a) (w 0x3c9e2818b589e4b 0x2d6c22c8ab11e49 0x13422c87f69e53 0x1fdc72981128fef))))) (q (q (q (q (w 0x232c07388e31bd2 0x44e13e8f2916b6 0x121c3fbcedb0f2d 0x2bfc3a48a9d1db7) (w 0x3c82471c8e30916 0xf7c1f385a10e1e 0x44c4718e531db6 0x122c6f48b5b1e52)) (q (w 0x281c264411384fa 0x238e5c688c48993 0x8ba57fc3c90415 0x8a729c25102a6) (w 0x2d8276dc2eb03ba 0xc6c5684f29871a 0x286c65a85130d76 0x1d643af89eb143e))) (q (q (w 0xd4c53d8539072e 0x1d7e03987c08d77 0x167a3e0cdf51525 0x1c3c2ce89eb95fe) (w 0x231430b89b88e1f 0x3c7c462839708b2 0x3bb44804a1f8226 0x23ec75d8b7a9527)) (q (w 0x44e22c8113143e 0x35ec467c26f119d 0x35644774a1f824e 0x35661a98aea95a3) (w 0x1da2776c1df0045 0x23d43a48bf997f2 0x2c265848b909e3f 0x3c5479287f71d75)))) (q (q (q (w 0xf8c5ad848b090e 0x1f62089c4590226 0x10c4f788010bd6 0x1fde194896e8bd7) (w 0x10345fb80730b49 0x2d6e22c8f1c92df 0x8c0558dbb1415 0x2e460f08c909417)) (q (w 0x12ec503840509ad 0xd12648c6110972 0x2b52792c61103c2 0xd12795c45913ea) (w 0x1222796c54b0ab2 0x2ca4254837f1812 0x13ce18684f29e5f 0x2bda21dc3890875))) (q (q (w 0x3c92397c54b0e5e 0xb3462a4f258a96 0x188c31388809e63 0x3cbc74587c09e67) (w 0x16fc5608df509e6 0x37d45608e509e6b 0x44c7958df58b7e 0x2d5457f8cae9e6f)) (q (w 0x289c0118d0d0c26 0x3cdc3b6827d1426 0x23cc30e88ee9e73 0x232430e88c49e77) (w 0x32bc57f859c9e7b 0x2bfe68686130e92 0x1d2279fc27d0046 0xc342ce84c98992)))))) (q (q (q (q (w 0xa846634f41861e 0x3c1437686410512 0x8a7a1c45901ce 0x7ac7a14f45995e) (w 0x3d041d48f3d1e8a 0x3ce479f8a270c26 0x3ce679b81130eda 0x2d5279ec61f1ad5)) (q (w 0x284c2f54f3f9e26 0x17ac02788c48bd7 0x3cfc1d486430dea 0x17ae3b684591426) (w 0x17aa264c4c912dd 0x187c46445eb89e6 0x3c1e5098f0692df 0x3c1c5bdcb7b1189))) (q (q (w 0x13241d4876d1426 0x12142e1827d08b2 0x132679c81130bd6 0x17ae513876d1425) (w 0x13262998f370992 0x82c0398f01081d 0x200c2448a9d152e 0x9f4011861103be)) (q (w 0x2fdc73885a49e03 0x13cc13e8f010e92 0x122477688029e03 0x184479b8f0107be) (w 0x2a5a780c4c90226 0x3c1e24483df1e42 0x9f47808f2f1dc2 0x3c0627981131cce)))) (q (q (w 0x231278eca131e39 0x116478e88c9183a 0xb5c6404c1d9e02 0x18440ef89e11a96) (w 0x3cdc60e82cb0992 0x126260ec0230226 0x190c37a8f019426 0x116460e8f1d9426)) (q (w 0x122437b8a9c983b 0x8c30881df1006 0x3ce672180228def 0x35ec79fccb30312) (w 0x122405b8cdd03d2 0x3cbc770854b15ee 0x44c73386110dee 0x6f789e6))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220456510832658),(3,15302197383),(6,15302197387),(8,15302197395),(10,80274013634694),(11,109962371203209),(17,174),(18,84634547578176125953818644),(22,40047618304680856867353801497666265227),(23,117660227911766),(26,73753441131996094210474075),(27,74962256289212361784475776),(28,7416487440071771119761),(32,1094495120404078731),(33,3408000),(34,284756435391235138336974192674),(37,1053967122341167279),(38,16913465473),(39,23623245916),(47,76473745663672971553325268),(53,8117414157133615882380),(55,116562393759893),(63,76473745663680668939780273),(64,85837127803408787347546131),(68,73450656243292862095245459),(80,14462634693044667080722),(90,117659959230615),(91,8781713157805590659276),(92,4722911482203815600184),(94,132504104657056),(97,1121502422369616022),(102,65289410570967669760229521),(106,66524816007216),(110,14351864159359312568347),(111,13651113095330943262770),(112,8486484144393913065499),(116,576524531696156722),(117,27203266172774358056132626),(127,119859250954395),(128,107214867234971),(133,1139547611231649980),(137,76171292748756839694876731),(154,80273610948643),(159,873790146729820294),(160,873792345753075846),(161,873796743799586950),(162,124804368777350),(164,14905419600110310195234),(165,873791246241448070),(167,1597608),(170,161631833489447),(171,161635054714919),(177,8966203116541158547657),(182,5111783787106347402141422176354478),(183,1035923583082487942),(184,1035927981128999046),(188,9335124487216131956941),(206,163831125213227),(207,117660630597718),(212,8707921672963121168558),(213,128654538793098),(214,128655344099466),(219,4722884429816101527578),(222,7121289990348647784615),(241,7121285486747543805980),(246,30225580726326077036003368),(250,9150621010532977008768),(254,11289668611578937106450),(255,11289920813158069854226),(256,4206154918270511505435),(261,102266796662930),(262,133053390700723),(263,133053122240658),(264,8929264569304701395113),(272,126034796609696959604080660),(283,623997044324505297010971574448),(303,2028399433919380983149711151349784),(304,614054529363309102598229131288),(315,1116998273120755879),(316,891425031574052344718489354278),(322,856689267492560266759206354970),(331,6936818046012461760659),(347,72846562277375322143342768),(350,9298239962829606625341),(351,1000293334364073782189368819741),(352,2515266397298923014271456770277404),(363,132503567720617),(375,8523395679382683443335),(385,626472924476817990714052501698),(386,14794739153262386675778),(402,1085498367919333575),(406,126458200129735),(407,117661167575174),(408,126457260597382),(415,128108541304966),(417,1094495120404390089),(418,1085498367919333552),(421,1049431081818857606),(423,869297544366366874),(424,9335174031210683580598),(426,4612203994514123972650),(431,119860459298954),(432,128656552321162),(433,4722929499351238410332),(436,1630361895557636173),(451,13208337187768711651403),(460,1012665177679282912195445588002),(466,16107839632),(467,4362534960),(469,138554908754137),(470,1059731987519132603201716969498),(471,1094498968963309715),(473,33853612532238480413360162),(475,5132066196407620016681475903127746),(476,12470404365078758055954),(477,12470512451469814947858),(478,16644423809),(486,8966135553199758000274),(487,1089988771796639890),(488,1089990970819895442),(509,8929061902373466005673),(513,14564253847),(523,9335146994218279608473),(531,136354006220952),(532,316950131222090942203143422018),(535,183624683593798),(536,70374851797017),(537,68916963058801972490772634),(541,1558296054712639514),(543,1071985919098724522),(546,15772115115),(547,8154424767462272884882),(550,7121271971550816567440),(563,8966117539901095993546),(581,138553297944732),(582,62129387044912),(587,1121523865061171369),(593,549957784193497929607120731413282958934050),(594,194621209362531),(595,194621209395299),(597,74960263581420361867542584),(598,16242229475),(599,16242262243),(612,5030639287668244391348498563874875),(632,13282160193960348811304),(633,121510666248348),(634,122114716163302961300955174),(638,1121530463137759433),(643,626472924476808980763803721880),(644,1080992019110232232),(645,1117020816129196200),(646,1117024664621220008),(653,190773858107472),(655,1958123),(658,8966176093294126874824),(659,1441220608355999797),(660,5132051341127333068551268915929262),(665,1925342),(672,2535600816102142132265419658395682),(674,614091105974070521880817033386),(675,123616834470152191827386402),(676,13429788193594314162220),(681,131957302051020),(682,138554371817693),(683,138554573168844),(695,576527280340738104),(701,8892402630545473134762),(708,13208413748962376736809),(711,13651113095330339184727),(713,7505041265227561212034497792335922),(721,1094498969097773234),(729,12322906983029065572432),(730,1040437629077020841),(732,13724918087124272185396),(733,13724936101522781741108),(734,13724936103172250435636),(739,9335169527061636006076),(740,138554908754131),(741,138555110105300),(750,626472924403076050965243756749),(751,9298280542513307263160),(757,136354341593271),(759,576529479901257831),(761,119311374540951),(764,1080970024246812784),(765,9335110971468977643707),(775,3539072),(786,921139219441970303187357696050),(788,213859441066002),(789,1139516820946133137),(790,216058464321554),(791,1026921331629957270),(792,14315123789751604543522),(793,2312442300355490579888528234397714),(794,222655534088210),(795,224854557343762),(796,15089887040847405711394),(797,3449143),(798,38689795678261536532955184),(799,3514655),(800,3547451),(801,3383424),(802,3318025),(803,1657395039200673840),(805,3449113),(806,3514649),(807,3547417),(808,1121524412534620214),(809,8590147606),(810,66528037625912),(811,3547421),(812,70374851321878),(815,1121530462063755417),(816,19194372122),(817,14499591230488700059682),(818,14647165183078376472610),(819,14794739135668052885538),(820,14499591248083033849922),(821,114852675792886373922201692),(822,1071959527396786315),(823,3186983),(826,3186987),(827,623997044324505298111825313878),(828,297269464196800530),(829,3350827),(831,1121502422705299616),(832,9335174031210683621558),(833,282280554095039643588122443794),(835,1135043460169924701),(836,3350835),(837,3219821),(838,1085498367650693201),(839,18136064262251954405949466),(840,576511335207223318),(842,3547447),(843,9298276032309361516649),(844,8892357580805304238225),(845,3416379),(849,7302553858654636807934968194465862),(851,2515266397298923009767857142906908),(852,80273610948675),(854,3121280),(856,4362567728),(857,125356742156459),(858,3547457),(859,2515266406971510306941989988876316),(860,30226244885683271100547090),(861,589329278778118739702150029372),(862,3318109),(863,14942313105852063088706),(864,80273610948709),(865,15052993570294320398402),(866,1026942225639629000),(867,116009685147786),(868,132507191918678),(869,11806492736650255753272),(870,1035908187906162790),(872,1121528814205984976),(873,3481935),(874,3514703),(875,3187027),(878,1139516821147484313),(879,1026942225639678146),(880,614085362801592058547415859383),(882,1139544312226996437),(883,157233853972505),(884,481935743770910742),(885,3514715),(887,8966117537701804040339),(888,1089951383434608754),(889,1080944184179867760),(891,2765623199125961319334512213939383366831013947),(894,1121529913046376658),(895,599232500440088165882096926854),(897,1116972981198831736),(898,9187577554025263407273),(900,7158165463548002771082),(901,6973711533054328791094),(902,136901614297262),(903,616567893005251421379734544570),(907,626470506440747354461885137072),(908,3416427),(909,3481963),(913,1053922586415644778),(917,125903880405126),(919,344406966280501673237159065605688358551708),(920,563012083009585200),(921,134702188167317),(922,1058470171944280203),(923,3416435),(924,3449203),(930,12215189558),(932,15705358563),(934,1121529913046393045),(935,16040878255),(936,76473450479740094625972418),(937,13872496542763753201720),(938,136355885326525),(939,1139516821147689113),(941,7584186472),(942,8389353552),(943,102266997989527),(944,8892402629995650211985),(945,136354006221005),(946,1026940026280878283),(947,576529479028670524),(948,9298276039463033012434),(949,3473536),(950,1974494),(951,4722776358269995270214),(955,9150404801458388541468),(956,1067475172176052429),(965,1376400),(974,684627416971264024),(975,1288079527045980215),(984,11275534360),(992,9187577558973267247304),(993,68723839270941),(998,1048689),(1002,73450656099160081296490635),(1009,1094477525197996179),(1010,1094495120404332698),(1012,819735405792378934),(1014,837749804301860922),(1016,864771402066083904),(1017,15302287528),(1018,11806492703664504242205),(1019,68916963040788673559994503),(1021,14362673238),(1023,981864992377716826),(1024,576519582350270546),(1025,1085498366912733360),(1027,58639839069354975732777094),(1029,2454431560583041301546289728946210),(1031,76473044462196746395959446),(1033,981878737481195666),(1035,65893393987040003142942866),(1037,16912810108),(1039,1116992773347090489),(1042,1058448728716075162),(1044,8929093428670369226921),(1045,1089990971155439762),(1046,130853696299051),(1047,963867638781313110),(1048,1842008535437951003),(1051,70377133441053),(1052,14020966716625669070901),(1070,97315369525304),(1096,8633918497494601515146),(1127,869290946692645017),(1137,131956025819226),(1138,1080964527628279920),(1140,6752197464743073595478),(1153,1094495120471548102),(1154,13429788191944845393964),(1155,183626025746502),(1156,576529479565533244),(1157,55616380669045303061651592),(1158,196819561537571),(1159,1040432681274515591),(1160,3383655),(1161,3383583),(1162,2629919),(1163,4722659249834464329753),(1164,623996742093050394455605379240),(1165,157236270161942),(1166,10552654622728702066710),(1167,3449209),(1168,72846562344924362912047160),(1169,1117012018828288152),(1170,1094503917638443206),(1171,8412692696941886718105),(1172,1855553423341944936),(1173,544997684231667768),(1174,66528238764088),(1175,1693419988130340967),(1176,1035947773545725979),(1177,2892063),(1178,1103501219409182857),(1179,1103514963975757970),(1180,70376865300536),(1181,138548935262336),(1182,1048656),(1183,931039717589282765553613455432),(1184,66528037666919),(1185,3481959),(1186,4722884455657577693222),(1187,824256599686439062),(1188,576527280542384184),(1189,66528239034471),(1190,38690090808156164995727385),(1191,130857723322563),(1192,1071982068056318118),(1193,614090803816416130059610947782),(1194,136355885498585),(1195,963876433935147094),(1196,576522881690370096),(1197,3547423),(1198,129205167055014),(1199,828762948495417479),(1200,1080983767806247005),(1201,3506304),(1202,576491542320398358),(1203,2351232),(1204,8855139778499468304443),(1205,8121098305),(1206,108205613165563492789141574),(1207,136354072633434),(1208,226507516149825),(1209,8965991420966902775942),(1210,11437526296992653131814),(1211,14020088512500382261301),(1212,1139543212648366288),(1213,1044962122311065775),(1214,1121523864993988761),(1215,1139547611231568050),(1216,851266649557827642),(1217,203417369329699),(1218,963850593868234838),(1219,3514721),(1220,414366903805804573),(1221,1135043460841406578),(1222,11806492703664504217625),(1223,3383643),(1224,35738087718941),(1225,1292566082363932698),(1226,105565599572026),(1227,707150362641645626),(1228,1134987379708313724),(1229,9298028310144627245212),(1230,3440768),(1231,8855265918329080168560),(1232,9335151509361370022044),(1233,122060556427459),(1234,66528238960720),(1235,16980418780),(1236,3449175),(1237,576529479565672508),(1238,3383639),(1239,2547999),(1240,18777373889420711876228171802628988962),(1241,9150548936445525671993),(1242,1040432131183337622),(1243,9335079443522806939842),(1244,8590688336),(1245,626472924476817976968210743453),(1246,1094478076094898330),(1247,1004405532986228875),(1248,1121496924475826326),(1249,869297544836096124),(1250,1139544862452318376),(1251,14315123807345938333762),(1252,9335169527061703000269),(1253,16980418748),(1254,1139547611231617208),(1255,136903694680231),(1256,133606032556210),(1257,1139516821147631770),(1258,103366643826827),(1259,614085361952911191579049377878),(1260,1139516821147672736),(1261,122060220686486),(1262,1062978718233223343),(1263,70374583222327),(1264,1085473625686343855),(1265,18136064257745605194104854),(1266,1139547611231699122),(1267,1040432130579177622),(1268,127005875372207),(1269,73753441132043929946374326),(1270,194069171617862),(1271,3416411),(1272,136352327803005),(1273,138555109884024),(1274,16644571265),(1275,136351656714294),(1276,127005875364010),(1277,70373106745392),(1278,8929061886975671803965),(1279,130857387450534),(1280,13208413754460270542886),(1281,95667310641286),(1282,136354877939814),(1283,16309330130),(1284,1071959527463968907),(1285,9150666051478529433753),(1286,1071962826468614313),(1287,1035930179346415643),(1288,1085498363825438889),(1289,16644964481),(1290,16711983288),(1291,842274297670213779),(1292,1085498366644265136),(1293,3481969),(1294,138554573168849),(1295,1022423230030520473),(1296,130853629116465),(1297,842270998598467723),(1298,117660160761942),(1299,1117014766332076160),(1300,30225580694794831592177682),(1301,13872528070710057934904),(1302,106114214731921),(1303,9150639008432972570679),(1304,824250001340702771),(1305,1116976274834137143),(1306,76171218835662161023672476),(1307,103375628089504463476916294),(1308,563016481593065532),(1309,1693419988129865753),(1310,1071985919098314891),(1311,1139547609755197624),(1312,13872528070709923864632),(1313,1139543212648317098),(1314,1085496715363352751),(1315,9335043363591919509560),(1316,1139544862318485724),(1317,1116999922856960055),(1318,13651108582383788974135),(1319,626466576841461225469628711106),(1320,8191340775256492564627),(1321,968376736571383955),(1322,1089974476467519658),(1323,1080966175620202523),(1324,139102986403957),(1325,1139514068408672312),(1326,8966117539901095764115),(1327,130853629149353),(1328,1540294300586926102),(1329,11585073225236054728730),(1330,42041866001038708603197611320584765634),(1331,1085473625686335657),(1332,1071952929924366481),(1333,562985691509047338),(1334,1540294300586926150),(1335,1085498367650955313),(1336,122060489121946),(1337,111225898316026437949849648),(1338,108208048433055081740124230),(1339,1139544860908855483),(1340,7416487435123968778406),(1341,14020088508102268911676),(1342,9150449851754151936057),(1343,23622975553),(1344,3449191),(1345,999917328870465671),(1346,68916963067816319242567830),(1347,886434588447027815095504207910),(1348,9335169527061367455961),(1349,30226503189645946920697890),(1350,73449401725068866288173190),(1351,8634112159971199967296),(1352,5132066197314535787362824788246703),(1353,1135043461646393468),(1354,1914089222441615402),(1355,1139544310817661106),(1356,73450729886136376067539078),(1357,72846599211377172497481862),(1358,133605831188693),(1359,9150454358654328242328),(1360,69955552220664109067963232467118645286),(1361,1094477526070509718),(1362,1094477526070542490),(1363,986394433816969373),(1364,1139540462862344349),(1365,13429734148749316948029),(1366,8781717661405284794543),(1367,1121530462131003561),(1368,16913006721),(1369,133605831123122),(1370,70374113493062),(1371,8966117539351138853014),(1372,465561775549407417097021457150760245018658),(1373,16175128798),(1374,8966135555399117086874),(1375,1121530462063894697),(1376,136905573990569),(1377,999917328870744214),(1378,8892402627796627103889),(1379,139104932995265),(1380,76473561128674390548431036),(1381,999919527894032538),(1382,157236001456153),(1383,1094498968359362743),(1384,104580938887782971285930043),(1385,68727597850680),(1386,1048668),(1387,576511335945879626),(1388,68725584314442),(1389,76171219038350535755956428),(1390,1099011915513651410),(1391,8634076146574324023500),(1392,1121523315305275561),(1393,1441220604597829661),(1394,2515308503280075497729613917339700),(1395,7505387856700126030729720984199195),(1396,1139547611231748280),(1397,13356005721448725102666),(1398,9187564047074940551344),(1399,1121502421899804825),(1400,576508586428514326),(1401,1139516820946133145),(1402,71939646596776410226426050),(1403,614091105974102072920221810888),(1404,1085498363892015185),(1405,931027632500577751654765961241),(1406,1558304301117038621),(1407,4949509652880452048461849045680303),(1408,70374113099798),(1409,157234122432534),(1410,47833453641753),(1411,576508586428514329),(1412,576511335945814075),(1413,576511335945879578),(1414,213858904277035),(1415,1099011914909311159),(1416,1657386792527913033),(1417,133605831155925),(1418,202317723697256),(1419,23623311433),(1420,47833453879322),(1421,869295894494912657),(1422,1139540462862295197),(1423,3689610052110553276456),(1424,72846562340433964538658991),(1425,1810560),(1426,3514711),(1427,70374583222294),(1428,73450951463264434129682626),(1429,70375657103382),(1430,70374851567638),(1431,8590958621),(1432,8486484121854260568154),(1433,576529479565672540),(1434,235851083202582),(1435,132502896590993),(1436,4722911466257004249113),(1437,8590958683),(1438,869297544769020057),(1439,1058449279075868826),(1440,576527280542064665),(1441,1094503917571219669),(1442,576493741612089370),(1443,16175161566),(1444,277331515939561726010775109666),(1445,1612380482799722566),(1446,576493191252230170),(1447,475424591429361582716973351048),(1448,999917878962176135),(1449,123617277192009961460531234),(1450,69521425955105635693035714),(1451,9335079443521531822237),(1452,1121523865061089449),(1453,121504625549371),(1454,157236001693722),(1455,70376865202232),(1456,13208413754460270772294),(1457,824256049930616982),(1458,981890282352779328),(1459,981904030141407378),(1460,116010826260627),(1461,15772475614),(1462,1121530463808970968),(1463,576524531696156754),(1464,72846562344937014410477767),(1465,8781704123664878059658),(1466,9187573055923462799573),(1467,1024091),(1468,1139547611231781084),(1469,1080983765927034970),(1470,8191340772507713495179),(1471,76473745663680668939780263),(1472,7383693401798483610300883088785451),(1473,1085498363825406097),(1474,8892402627248079315142),(1475,8781695141208057569449),(1476,119861331779735),(1477,76171514204273412018733223),(1478,925788),(1479,1396163716999209010),(1480,1085494517279613073),(1481,1558314197728321565),(1482,896342341883292443312474710090),(1483,8670987650769452613770),(1484,1094478076094660755),(1485,76472675500278829288685715),(1486,123616539322239865447612450),(1487,70373106712624),(1488,869298093920854161),(1489,916177787583101432530488442964),(1490,134156726722611),(1491,5030639290387257434695406179254422),(1492,1139540462862344379),(1493,282280555275775397087943393298),(1494,3506241),(1495,9187505475537887035527),(1496,4827693862928411581504646276071558),(1497,579424553117143850369313489030),(1498,8966189605742276321319),(1499,601709892008019875145216262338),(1500,601707171482019217629267410998),(1501,1589841041568530488),(1502,1040428282691272873),(1503,103366643761299),(1504,70373106745400),(1505,307042983687456028022492430370),(1506,999917878962077719),(1507,12684107832),(1508,1666466560019808338),(1509,1121502422705299632),(1510,13429788193594314154028),(1511,2271889873848535090615370251567138),(1512,8154397742012795330696),(1513,7464550728467797836682471907729456),(1514,8590680093),(1515,130853629149223),(1516,9335151511563212128460),(1517,626466576841461225469494444186),(1518,69823878784448976383066262),(1519,157240565358647),(1520,6899906535768877908119),(1521,68723839295536),(1522,1099011914909302966),(1523,9298280515572252205233),(1524,66498742345056558871937164),(1525,73451025178174335816687755),(1526,9335169527061367455956),(1527,1085494518957662409),(1528,114852565094406983399596124),(1529,873796744135131270),(1530,1085498366039531625),(1531,8966135548799832473746),(1532,5111781311830288920194593298546779),(1533,1085473625686147217),(1534,1085496717980950733),(1535,8929066404872709161106),(1536,114852675792886373519163437),(1537,97315369525308),(1538,8486502191235264069766),(1539,69521425968616432762773638),(1540,1139544311555875029),(1541,15973703895),(1542,96218677297201),(1543,23623368817),(1544,1085473625417654417),(1545,100957481266341228285886534),(1546,7674768884197953249416),(1547,1094498968963571890),(1548,8966104026352293486731),(1549,73450582456316567458594962),(1550,5030639287365902246972648592949307),(1551,1139516821147566234),(1552,76473450479736795956920521),(1553,8929066404873044705419),(1554,1396214294534086678),(1555,846779546028187787),(1556,73148203431966121018425546),(1557,188023401275474),(1558,132502963740842),(1559,1040432681274695830),(1560,64684099083895969310842941),(1561,599233709365912283561411625098),(1562,599233709365916789913845137612),(1563,1094477526137757862),(1564,9335137998015349522633),(1565,8412710713539151020189),(1566,111834825837838182355058738),(1567,32040223802813787805122594),(1568,8781523973630522900614),(1569,842273746773524627),(1570,1139544862318362829),(1571,73146875099735434166681735),(1572,76473302905787504613982402),(1573,1085497268340654256),(1574,4929197530902468817515855537144012),(1575,972895730300797011),(1576,9187505488733838868674),(1577,1121523865061171353),(1578,9335151499467107565724),(1579,616566986126441793166587379906),(1580,9187505488733100589209),(1581,1441220604597854256),(1582,15369437304),(1583,11437499272096421175334),(1584,129204428857483),(1585,1049460773398061206),(1586,134706416558269),(1587,8781690634855624401031),(1588,1089992620221554834),(1589,9187564047074940698790),(1590,1035952720677560459),(1591,9335174031210079281335),(1592,193522637447197),(1593,1121530463204548777),(1594,9298240007917839073450),(1595,74962366933644158732271763),(1596,1026926829792256135),(1597,68915929924027608517173394),(1598,12483625018),(1599,6826115059173484216454),(1600,1071982067452338344),(1601,599231895977191869370015637654),(1602,1071957328373563527),(1603,1049434931854647462),(1604,12886278208),(1605,824256600088977543),(1606,623996742093050394455605379247),(1607,129205167063215),(1608,1094501718413795543),(1609,9298244511517399384240),(1610,132502963740838),(1611,576527280542285880),(1612,8781690634858845749382),(1613,8966189605742276296870),(1614,1035945574924869696),(1615,1099011912359174291),(1616,1071958427885191337),(1617,1860043827621675046),(1618,1071958427952341161),(1619,130854300278953),(1620,101716571013289),(1621,138553096110173),(1622,125356607864982),(1623,9003105614084372316335),(1624,981886983817895994),(1625,1139543212648366256),(1626,1504261105521393734),(1627,73450730043779953600913542),(1628,8634076146023963771018),(1629,968374537145409671),(1630,130857656164554),(1631,8670987648018593210506),(1632,16175194339),(1633,1139547611231781052),(1634,8486321992267675230262),(1635,1139544862251368636),(1636,1071953480082858119),(1637,107215337169071),(1638,8781708649256550097071),(1639,1139543212648169648),(1640,67103352950441142543122578),(1641,6973711534709368283305),(1642,788223404620783751),(1643,1071953480082710663),(1644,576519582752784426),(1645,76473265980763713637466300),(1647,7302553858654636807934968194588744),(1648,9335052420824926757018),(1649,1139531114798727325),(1650,1139516821147680944),(1651,1121528814205984944),(1652,914332989407846546),(1653,753729),(1654,1071985369409781935),(1655,9335174003719671251113),(1656,4722884455657577725994),(1657,1558304301117038618),(1658,188030850195478),(1659,8191345281055680061597),(1660,1094503917571219657),(1661,9187550532427431927977),(1662,1071983720075223209),(1663,139104060145757),(1664,8781690635959163076776),(1665,35737819283481),(1666,869295345141883040),(1667,4362567736),(1668,1135035757280059467),(1669,76171219038350535688724649),(1670,15503966383),(1671,70428415494743934782554306),(1672,1089973376754573478),(1673,96768768655403),(1674,15772401839),(1675,175926223011896),(1676,76472675504782428916056208),(1677,1071984816231407785),(1678,130857521504425),(1679,76171514199768713148104873),(1680,9187478466036227449016),(1681,1053967119187042471),(1682,136904567341208),(1683,1121502422637977753),(1684,1085473625283633206),(1685,131953609809974),(1686,869294795520090166),(1687,9150688559029829476539),(1688,102265051635847),(1689,999919524135018579),(1690,15973351590),(1691,13208386729564038815782),(1692,8781677105915941486767),(1693,596759038729742033150407164097),(1694,16175055023),(1695,1071982067922108591),(1696,8781704123664945242247),(1697,130853696299047),(1698,1071985919300157644),(1699,1058468522609672330),(1700,130857656164570),(1701,132507124932784),(1702,1135033558256771143),(1703,132507124449449),(1704,614091105974070521880817033383),(1705,563012083009683516),(1706,75264635363083714307678358),(1707,133605830647955),(1708,13356005721448725102683),(1709,74962256293718160435437736),(1710,30225137972937062562979874),(1711,1121530463808970936),(1712,626456299680560257235109888134),(1713,9150639029324163661929),(1714,8781677106465160364166),(1715,1071982068593205423),(1716,1004403333962997910),(1717,16644374648),(1718,1558304301049856026),(1719,1121513967376064598),(1720,1630361895557619754),(1721,1085464278963937319),(1722,72846562340433964538658987),(1723,104580717454782197068726298),(1724,12550758539),(1725,1859752),(1726,15302197415),(1727,9298249016208954138736),(1728,9150404784419448447030),(1729,869298094524981417),(1730,1121502422705234089),(1731,7626800101776549144912080545464376),(1732,589328374629765038460366045330),(1733,1099011914909573335),(1734,1094495120471548039),(1735,8191345281055143190685),(1736,9150621010532305518720),(1737,8670969634171383144587),(1738,1026923530787553434),(1739,1094478076094898346),(1740,842270998262898835),(1741,842274297670353043),(1742,1094477526137757831),(1743,576527280341049400),(1744,1004403334030155911),(1745,1058470170803429546),(1746,1071957328440713385),(1747,999919527893614667),(1748,968375087236792467),(1749,1040456870597681302),(1750,7121285486749288890539),(1751,8671010152272834715817),(1752,1135044011537268920),(1753,9298280542513239957673),(1754,11437499272096421175318),(1755,136904432885943),(1756,15704850538),(1757,824254950418882710),(1758,15302221992),(1759,1135043461848531112),(1760,119857236893723),(1761,1974511),(1762,1094498968694833299),(1763,1139516821147631786),(1764,1139544861982597307),(1765,1085498363892588712),(1766,132502963740840),(1767,117659959230487),(1768,8120926288),(1769,991324),(1770,991312),(1771,837755298705260571),(1772,1080961229093216368),(1773,15436415078),(1774,1080980472493310064),(1775,8966144560948835467414),(1776,1094502817254269082),(1777,1085498364362350761),(1778,1288061932712206361),(1779,1071985916481233065),(1780,138553297944777),(1781,138554573168781),(1782,1819518574713471015),(1783,7932973744041330139274),(1784,15972311079),(1785,36272091640008663909163026),(1786,139104933011672),(1787,132503433502889),(1788,869298093920878737),(1789,1099011913835569335),(1790,131406874632330),(1791,238048629981240),(1792,14942425704639981224002),(1793,1441218405574606873),(1794,19940793260981850140194676532354359330),(1795,75264524673617571024928937),(1796,15053106169082238533698),(1797,623997044324437722125168877713),(1798,837770698042949747),(1799,960671696029278924051612762146),(1800,74962256325246109491781798),(1801,1585405617769676928),(1802,108207642298418145547575394),(1803,16107307089),(1804,589324142725232530311913488470),(1805,9187550532425552830630),(1806,1914089222441812010),(1807,7707845546062093411765189583134806),(1808,576493741612023834),(1809,576510784109502506),(1810,614082944101267448821977718844),(1811,68723839295544),(1812,995398333932773533),(1813,963876435545759830),(1814,1751936542622105623),(1815,563012083009732650),(1816,1085485169820164182),(1817,7416487435122425118868),(1818,9187564047073396727953),(1819,130853629149233),(1820,1121528814004518998),(1821,1071957328373555345),(1822,2312442299146564760276648040136722),(1823,562999986569568278),(1824,963876435009069142),(1825,122607359090854),(1826,1071983716719780009),(1827,307039356319764441215623823388),(1828,96768768688167),(1829,13355960682153648021546),(1830,1751936542890541083),(1831,136905574080728),(1832,9335174031210213736616),(1833,11437526317883373985814),(1834,247613398103517356857091178519),(1835,1085492866535792785),(1836,16241721458),(1837,1062978719978348712),(1838,16107307136),(1839,131951060058204),(1840,1116992772810219577),(1841,7158165463545855164550),(1842,125356675096744),(1843,139103590629532),(1844,138553096011869),(1845,1080983767806246939),(1846,200665301532690),(1847,125356876300442),(1848,69521204589670402100715667),(1849,1026940574358634652),(1850,15052993575241854238749),(1851,8966144543354501931158),(1852,1094498968694874259),(1853,806214706070511642),(1854,8634076146574324023435),(1855,206716776947813),(1856,1121528813870317752),(1857,981902378725490711),(1858,247615514018867605335282303003),(1859,139101174456488),(1860,130857454854339),(1861,9335137998015148318888),(1862,70374851715098),(1863,119857237680263),(1864,2535548816574497813508442351271970),(1865,138550679658550),(1866,837769592356388891),(1867,122060287959235),(1868,1121528812863299737),(1869,9335174016363987919017),(1870,1612345298024849446),(1871,1288149350664855574),(1872,73148756843296081651089613),(1873,16107503728),(1874,594245071879327059109264850984),(1875,75264229480686291741327529),(1876,9187573050975391776947),(1877,132507124932816),(1878,190222692999197),(1879,128108406907051),(1880,12766200843584865525818),(1881,8633945489401927565418),(1882,1121523864994062489),(1883,1139516821147615385),(1884,7626800101776696917023053826572344),(1885,16913399937),(1886,8412719703144071921750),(1887,15906201768),(1888,14631108698),(1889,9335174024610325127337),(1890,8892199941622528704664),(1891,1080990361923018823),(1892,1071985919098855629),(1893,1135039057962598493),(1894,869295894964707473),(1895,869295894494945425),(1896,133603750527158),(1897,1085473625686122641),(1898,9335174031210213818536),(1899,9298276039463033053394),(1900,1585405621930426496),(1901,106115489857681),(1902,69823841904471627846181014),(1903,1135026965348057115),(1904,614091105937186065674684440776),(1905,1117012018358452376),(1906,1022435325195247754),(1907,76473450493254742402875596),(1908,9298276038914215903288),(1909,16108003456),(1910,16174817457),(1911,1085497266528452713),(1912,76473745663672971553079447),(1913,74961592138866218084008086),(1914,1414180314800414770),(1915,104581381609640741120475162),(1916,7505115550093248009750285254524978),(1917,136355549028477),(1918,4722929496602325114972),(1919,193522167414864),(1920,193530691453020),(1921,69518621698681124309262435),(1922,1558296054712647739),(1923,2821375060294558810736640182460372548991762588),(1924,134156727894211),(1925,188023401275414),(1926,16174686353),(1927,6973711531410632073382),(1928,1085494516071653521),(1929,1892574),(1930,16913244352),(1931,4464634545523806363670),(1932,9298240006267967332527),(1933,12987642871353170952312),(1934,16644964444),(1935,41875712506516145350334438129307189339),(1936,569517707998579934009532793011),(1937,1062978719843737770),(1938,76473450479737344772923537),(1939,1121528812863414441),(1940,13208413754460270772299),(1941,16644808896),(1942,1139543212648112304),(1943,5132051339615880605609152222871708),(1944,76473561083634545447092380),(1945,16107700353),(1946,344407132474565963443068161763721870852252),(1947,601705660287981833730274099259),(1948,14966718630),(1949,1117024664687747178),(1950,16644374657),(1951,9335137998014812389545)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576200 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x307437b8a1316b5 0x284c5bd84c91e6e 0x132479b84590dee 0x77c6e546f7983a) (w 0x307401182cb14ce 0x132479b86f70c22 0x2e8472f44c98226 0x284c08982cb08b2)) (q (w 0x132479b86f70046 0x2b046bd870e8993 0x9f479b84c90b7e 0x3cbc77044c98226) (w 0x25a444046f789e6 0x25a65c688d68e1f 0x1bda533c81f05b9 0x2c8a5adc751090a))) (q (q (w 0xada1decd3d077a 0xef4308802303be 0xf8c244837b1e56 0xef622c8f1d0992) (w 0x1db43088eed1431 0x3cac16589cb16ae 0x3c7426483bd0226 0x9f44d043bd88b2)) (q (w 0x12241bf81130b7e 0x268626483bd07c6 0x10e25bdcf330931 0x19040738ef5174a) (w 0x10e637a898f0e02 0x99c3a48ef11aa9 0x16fc5638aff1a1a 0x2e96382874895ff)))) (q (q (q (w 0xfe44bf859d0fe6 0x9f44d0802315fe 0x16fc1f18489062a 0x2bfe26483bd0226) (w 0x10dc43d8dff0dd9 0x91c1a982a10596 0x285446989cb0752 0x2bfc5ab88bf140e)) (q (w 0xef420c811308b2 0x35ec29644378992 0x22fe4bc85590a06 0x16fc45f843916f5) (w 0x75c54844398542 0x34542b08e5b04e2 0x10e621c8ac70046 0x199404280dd0211))) (q (q (w 0x6e448287210e4a 0x286c2708b15091a 0x1c0437d8ae90cae 0x3b04027817304e2) (w 0x1f444d08ac7118a 0x223445e87fd0f5a 0xdfc1ba82a10872 0x315418a836506f6)) (q (w 0x17b422c8f2f0912 0x107408985bf07c6 0x10dc28784c9077a 0x2d5c28f8d44810b) (w 0x106421b8085090a 0x21608984c9077a 0x376184830b090d 0x226c1a989f51611))))) (q (q (q (q (w 0x77c2a24113911e 0xa3401181991e02 0x263c08986410dea 0x14b444d8cf30dda) (w 0x17f42df86e10c22 0x16740f580e701ba 0xbf44478ed10b4a 0xbfc17d88930616)) (q (w 0x9f40428301060e 0x1884443408588b2 0x2e52089c9f11202 0x3bf440087190b4e) (w 0x2a4a183c3530086 0x36c37343bd9df6 0x10e63f98e28886f 0x21ba264cc271519))) (q (q (w 0x1fcc14d454596ee 0x19965bb87968bfb 0x2a8a370c9731121 0x5020b5c16b015e) (w 0x365c4de803d01da 0x224e0038d648e4b 0x1d245ba8d0b1b7d 0x200c2438a9d07c6)) (q (w 0x8c0ef855d1a96 0x10e417548bf9e2a 0x1c744c38efe8873 0x347428648d3872e) (w 0x132407681448a1b 0x76472249a1984e 0x32442b18dbf0cca 0x2a8a332c0231a1a)))) (q (q (q (w 0x27c66fd8161080e 0x1c7638e8987009d 0x1c1c33dc67b0339 0x2bac28b84a5151b) (w 0x1aec29c82bb0e3a 0x21bc42b886906a6 0x1c762b184c110ce 0x1374548c4ff1af5)) (q (w 0x2a4e2b1832b02d2 0x10240d0807d0289 0x17a426e85991942 0x35ec0ae84ff1582) (w 0x2a4c4d08111022a 0x165c72741158ac6 0x57470d4115822a 0xffc6bd89a18ac6))) (q (q (w 0x161c38e8d0d022a 0x5a426f411588b2 0xa62549c5630656 0x13244b980ed0282) (w 0x158c67d44c9984e 0x13240888e6f15ff 0x2a7424383151526 0x161c22c871d022a)) (q (w 0x122c33288bf010a 0x5ac39241118046 0x231422c8b8c822b 0x44645f81110ccb) (w 0x145c25281b11519 0x14e435d88d315d6 0x21bc434886d06a6 0x13042c3845910ce)))))) (q (q (q (q (q (w 0x143426e44a58ac6 0xb14264832b02d2 0x37a40118563094a 0x122c0888085117e) (w 0x5a645f845911c6 0xa84252cba10ef9 0x21a401185630d76 0x2eba286c86710de)) (q (w 0x132464885fd021a 0x8c1628d0d1b0a 0x143622c850d021b 0x5a4286810d10bd) (w 0x22fc24580850222 0x11645bb8f1e821b 0x1d2454e88bf077a 0x22fc22c88e3021a))) (q (q (w 0x219c22c83068223 0x5a643788690c2e 0x10e2183c1a10281 0xb142648d8518f2) (w 0x121c18a8f150046 0x22fc245808502d2 0x4440868749153a 0x43445f8664821b)) (q (w 0x21b430a8b22821b 0x352088c08510de 0xdd44ee41699c6e 0x28443f9443986fe) (w 0x5a4427448b8ac2 0x261c02788f91102 0x122c6c4811312c6 0xf9c6fd85a10412)))) (q (q (q (w 0x10e42438d4507be 0x43422c81a30ac2 0x93c55041118222 0xf7c1f18b548227) (w 0x446088802282d3 0x122e18a8317090d 0x14361ef83e71bf5 0x2a72332c5330219)) (q (w 0x34ea35dc3e71c9e 0x121a38ec37f06ea 0x396a243c71d0d76 0x1b7c15b837f03ca) (w 0x1844245848718a2 0x121c75d8ad4890f 0x44422c86651e2a 0x2654591410d821a))) (q (q (w 0x219c3a480348223 0xa841268dfe806b 0x126462a87a30e02 0x121e22c83e3083a) (w 0x3ab2088c0850221 0x1f1c245c9630dd6 0x21b430f886710be 0x2e840114665810a)) (q (w 0x1c76165877d0d77 0x43408880850cca 0x1f1c28d8eac8ccb 0x188c433885f08b2) (w 0x4345638869072e 0x13f401a451b810a 0x146c2428b5718a2 0x16fc56388690c46))))) (q (q (q (q (w 0x43422c81110cca 0xd6042885f10c6 0x1bdc43484e30955 0x21b430f886308b2) (w 0x2140868f2f10ca 0x2a5c1f18f208223 0x3cbc088848907be 0x93c01a810d09e6)) (q (w 0x214436883b10ae 0xf7e10f82c08223 0x1ad448f82d91b0e 0x1c0437c81d103a6) (w 0x21a4271804f091a 0x21843f585ed168e 0x20ec42b824f0c3e 0x1164432810510da))) (q (q (w 0xd40888b6b021a 0x3c9401144ab810a 0x2ed46c344fd8efa 0xb0410a821f0456) (w 0xb7416c81d103a6 0x1be435a8695123e 0x13f4434804f0e02 0x4145ab84ab0c22)) (q (w 0x116442b824f0222 0x1fac431810d0bda 0x187c41d803510c2 0x3c1a088c08510da) (w 0x13cc43186f716b6 0x21401a810d1e5e 0x244431a84f48957 0x123437a8df10136)))) (q (q (q (w 0xe5c271804f0d22 0x184406d84ab10d2 0x1f1c79788650a66 0x1fac086858708b2) (w 0xd4287885910be 0x214436861f1076 0x21408681110e3a 0x152c1668cc28223)) (q (w 0x16fc27984870f82 0x35ea243c99510ae 0x218c2438b57157e 0x1a041a885bf1076) (w 0x6e47368904890f 0x2ba4270848d0eb6 0x35ec32b808104e2 0x1e8c1b287010542))) (q (q (w 0x1074628849518aa 0x13cc3e387c107c6 0x1fac43185ed08b2 0x188c2df885910be) (w 0x2065638869072e 0x2d5c1658abf1389 0xd4434084870102 0xd428781110b7e)) (q (w 0xd6086808510c6 0xb72040c1730765 0x205c6e341119c6e 0xf242cd8487858e) (w 0x11643b68f1c8957 0x1fcc0c28d3489eb 0xb8c4018489152e 0x2a7c1638ec51396))))))) (q (q (q (q (q (q (w 0x116478e8611058e 0x13d408680351e56 0x3adc0eb8ebc8a37 0x272c1f6851b0046) (w 0x43401a8f2b058e 0x3324640451b89ea 0x13d430884c903be 0x3cac16389cb0a36)) (q (w 0x3c74011810d006a 0x3b2424444c988b2 0x75c3f944f59812 0x68c6e381c90a37) (w 0x1fa332c2c71396 0x2dfc0e1407f8316 0xc543f9807f1952 0x302462a8489051e))) (q (q (w 0x34343098749195e 0x13242df80351a7a 0x3b5237bc023021a 0x2684011471d9af6) (w 0xfe41ff859d0e92 0x16fc1f68ebd1582 0x2b0473948179cce 0xd440b86f6917f)) (q (w 0x14cc37bc10d0992 0x2b041fc897e902f 0xdd42988ebd051e 0xfb462a84890c06) (w 0x22fa469c6110b7e 0x12e440b88d307c6 0x16fc01a86f706a2 0x8a37bc10d0992)))) (q (q (q (w 0x331a40bc6110392 0x272c62885e10a02 0xd4245fc5bf0592 0x121455f88bf1af6) (w 0xb244e58b570b7e 0x43401a84c90dee 0x11646e9886c806b 0x204c6cb44c9810a)) (q (w 0x39e45878755137a 0x204e3098cc10def 0xf64de803d1b2d 0x2c3c65d875513ae) (w 0xfb478987490aca 0x13244098613040a 0x13446024565806a 0xf240518e791766))) (q (q (w 0x1594002800b18ee 0x3af22b2c0350c26 0xfb4532857d09f6 0xdfc1bd86110a1a) (w 0x102477289529027 0x18440b387d51546 0x3430089f08fab 0x2e9a45fc20513aa)) (q (w 0x2b407e48d3840a 0x1f5445f86e111a6 0x13cc733816b1416 0x5ac3a486f682d7) (w 0x399c27984891026 0x1324286810d0aca 0x32ec0d5416b806a 0xb243928d97007a))))) (q (q (q (q (w 0x434264820502d6 0x5ae299803d806a 0x328a264c8630e5d 0x138c37a848d1be2) (w 0x21942648869009e 0x13d42798f2f093e 0x21b401e810d08b2 0x1326042816b0c22)) (q (w 0x14dc43484e10eb5 0xc9c5948163124a 0x13f40864327810a 0x127c70a44fd810a) (w 0x2c540118537016e 0x12344888a1b039e 0x13c27186f50df6 0xc9c43284fd10d2))) (q (q (w 0x1844264848516ae 0x1164431886d02d6 0xc9e01e810d010a 0x3b94551815f1531) (w 0x10e429881a71d7a 0x3cbc244837f06ea 0x14341f68e6709ea 0xdd6308810d006a)) (q (w 0x2a8c73b815f04f5 0x351439280af1b3a 0x18441ba84850592 0x43401e832702d6) (w 0xb2c5d0403d806a 0x1bd44c78ead0f8e 0x187c011877d0932 0x21a20b5c86d08b2)))) (q (q (q (w 0x21b45a38a270c3a 0x77c6a88e42864f 0x54472144398a96 0x138c2bb84c7039e) (w 0x219421c8869072e 0x184427a8f2f093e 0x1bec50d86f51222 0x21b430f80230932)) (q (w 0x5ac433832710c6 0xd401e810d10be 0x12920b5c459010a 0x214011816b0596) (w 0x103a0b5c03d021a 0x9943a484d50856 0x294c0568e791886 0x315427984870956))) (q (q (w 0x996163850d040a 0xf41328e2913b1 0xd40b58205021a 0x2d1c5b5852884cb) (w 0x8146e381a30c26 0x1c94057880e864f 0x68c1938375022a 0x8141638dc704ca)) (q (w 0xd4086803d02d6 0x16741d48ad6807b 0x16fc22c8f130e92 0x265442f886706a6) (w 0x456042810d007a 0x13c4348dbd166d 0x8c4c786f51c76 0x5ae3be886315fa)))))) (q (q (q (q (q (w 0x2d5c6288abf1ca1 0x18440b587c7090a 0xd422c8867022a 0x218c086803d0b7e) (w 0x14cc08ac08510be 0x2d5c55f8c7c82d7 0x3cd2132c8630b7e 0xf40f08ccf0dbe)) (q (w 0x9944318023021a 0xc9e042810d007a 0xc9c3e083e31e61 0x5ac2798f2f0efa) (w 0x16fc042811504ca 0x8fa08ac10d007a 0x37ec6db89cd1712 0x5ae2df8c6f040a))) (q (q (w 0x75c7788c6d1dc9 0x8c63e8d550b6a 0x5ac08a8267158e 0x43401a803d0b7e) (w 0x188449c4035810a 0x2b3c3f488731496 0x169c004800f0026 0x229c18082ff0b3a)) (q (w 0x54123862a807b 0xf4244861f1272 0x16742d385bf114e 0x4c184885b01ba) (w 0x2417f830b001e 0xd604280350602 0x32b40ac8ca10485 0x2b1c47f403d8c22)))) (q (q (q (w 0x216311861911ee 0x125a06ec9510045 0x140c13885df0a06 0xc04784410d958e) (w 0x16fc2a88319022b 0x2b020b5c9a716f2 0xacc43242658b82 0x40453843278fae)) (q (w 0xdd61388c808203 0xf8e091891b1bad 0x36f221cc2c714a9 0xb1c67784391396) (w 0xe4c22e849a8873 0x3e45f081c28913 0x174012448d8342 0x13940a486350c8a))) (q (q (w 0x15dc10c82590376 0x286c16d82dd0aea 0x1c0437d86b50c9e 0x961cb8b0114fe) (w 0x18da12ccc630a11 0x124460344978126 0x12ae07a8d94894b 0x19e1ea80670d71)) (q (w 0x48a264c55b15d9 0x17604980bf00ba 0xbb426ac26f1cb1 0x47c064805089cb) (w 0x45c0648058823f 0x329472c4059808e 0x13ce2b08de68193 0x23f227ac621148d))))) (q (q (q (q (w 0x18e2042c61f010a 0x18446d244fd836a 0x14361018d988a13 0x2732294c18d0041) (w 0x124a298cef10606 0x76c011456581ee 0x1844281857f0aef 0x189c6448f3313ea)) (q (w 0x37630880dc8b6b 0x18442818c730b05 0xc6c26b8c9c8bbf 0x544543462b8c22) (w 0x184401181cb15fe 0x32242a5887f13ea 0x189c2da8ab11e66 0x1b8c3bf894303ce))) (q (q (w 0x220c257862b07ea 0x2ac464485030a96 0x25c4fa8f330b6a 0x3ce2315c62710ea) (w 0x18ac574818b030a 0x3ccc5588c890a06 0x3a62315c62713ea 0xe7c3bf464598b2)) (q (w 0x17140c583190b06 0x18ac62885e10bd2 0x322428186450f4a 0x3ccc313855110e6) (w 0x27d455885b5097a 0x2c94536418b8c22 0x16d625088f2873f 0x36f2315ce6d0a91)))) (q (q (q (w 0x7dc434427584ea 0x18ae0cd862a8c8b 0x1b8627b855b1d11 0xa2a37bc0d50f29) (w 0x29f237dc1bb0366 0x343c2f0472f903e 0x37c411745e196da 0x203e7448af48fab)) (q (w 0x5600780130029 0x1db2409cca51901 0x217a0c5cf330316 0x259c1f1ce9f07c6) (w 0x152c4a78cda90c7 0x14b41b980b690e7 0x234e6f884c6917f 0x3842471c2c90531))) (q (q (w 0x359c0e549058c22 0x2c941fb49538c22 0x118c742843c931f 0x200418e89ef08ca) (w 0xc761a9876f0086 0x2832232c2631b05 0x12c45b749958c22 0x4f428c49bd896e)) (q (w 0xbcc18e49c58272 0x27141d8876f137a 0xc761a980430e32 0x17a24dec2c51741) (w 0x1fea2f9c2430be6 0x275e0d18e31177a 0x242a4ecc02700ad 0x1daa4eec02b0326)))))))) (q (q (q (q (q (q (q (w 0x117c24c49f1952a 0x282e1378b3c93eb 0x291e27d855b0b05 0xa72529c087022d) (w 0xe4424e4a65858a 0x29f62df87fb0bbe 0x26ae29c86171355 0x254a398c3970e61)) (q (w 0x712543c2e7030a 0x1ec1074a8d96fe 0x18ce10a8632952b 0x1f3254fc6f5181d) (w 0x163421e4aa18316 0x37e22c6c3531ae2 0x387c3c28ab18256 0x2bae7208ce495af))) (q (q (w 0x373c56b88bb0eae 0x209c421802f045e 0x22cc4ce863b1542 0x2baa3abc6430eb2) (w 0x39041734ad7848e 0x22cc56b88bb1c3e 0x190c3ac8757048e 0x188c550802f104e)) (q (w 0xba451282ea8eaf 0x68c72081c8944b 0xbc41387570ac2 0x257441347579542) (w 0x1d5e3ab8151005e 0x194c6e789571449 0x25924abc0d70c46 0x91c715861d1b9e)))) (q (q (q (w 0x75c6c282e71172 0x7ac45788430bfa 0xbc41389570536 0xb1c70f88ba8bfb) (w 0xbc2fe87571166 0xb1c45d86170d5a 0x2a7a2fec02f0bfa 0x62c32185fd0316)) (q (w 0x38c472245fd8bfa 0x210a30bc55d0ff6 0x68c52146ad81aa 0x24f457c8b5e8eaf) (w 0x77c173855d048e 0x1ab443a8957858e 0x1ab601785fd116a 0xbc2fe89571169))) (q (q (w 0x5fc5e749578c3e 0x290e2ae8e44944b 0x73c2fe88b50ff6 0x1c5a54fc61f0d5a) (w 0xa840cc85150a6e 0x1aac38d82d90222 0x22c425086430ed6 0x255c43a89b3153e)) (q (w 0x173430f86ad039e 0x157445b88af1116 0x17f445a87571166 0x38e42bf4111805e) (w 0x15740cc85150a6e 0x1dac38d855d0392 0x17f445a8ac70316 0x22cc45884a11c62))))) (q (q (q (q (w 0x1fea356c5fd116a 0x44445c86ad15fe 0x22d401788b70eae 0xeac74041118bfa) (w 0x17f430b88b48757 0x15742bc81c88c2f 0x17f461688b48af3 0x17344d989488d5b)) (q (w 0x15740d18c8c9293 0x30b24abc1df0b9a 0x22d4017895703be 0x13844a449578bfa) (w 0x157401781a31926 0x22ec30a85fd116a 0x17f445a855d0392 0x25240e780d49293))) (q (q (w 0x444421895710ea 0x89413c49498c2e 0x2d4c2c88715044b 0x27ec4a187390496) (w 0x12843b5899d173e 0x22c43fc88ad1166 0x255e36a896284f3 0x1dac270894311a5)) (q (w 0x22cc64982790942 0x21d441786ad0346 0xbc45b88430316 0x22ec2fe88b50aba) (w 0x252430b88b10222 0x15740d1867684f3 0x19de0ef81c903be 0xbc4a488b904f2)))) (q (q (q (w 0x4442fe88b50aba 0x157433b802e84f3 0x1b0a33bc5fd116a 0x14fc29e8639063e) (w 0x1314263851502a6 0x1dac27089430e36 0x68c4598c930942 0x22b401786ad0332)) (q (w 0x157442188890ff2 0x16c445885fd116a 0x22e433b818b0b5e 0x9e471888bb0b52) (w 0x17f445a81110c2e 0x275c2564111916e 0x44425785fd116a 0x357a088c827005e))) (q (q (w 0x187c52d42798756 0x1fec0f282e7048e 0x2b1c45c802f058e 0x27c21d5c5fd116a) (w 0x68470c453d86a6 0x327c3fd8e310392 0xe4449645af8aba 0x154418c85050b06)) (q (w 0x170c2d388b9115e 0x1c5c445855d1c62 0x26cc2d787fb1c62 0xbc08888af1116) (w 0x17f445a855d0756 0x2b0436f85de8b5f 0x16fc0858d3d0ff6 0x22d4457888b0b5e)))))) (q (q (q (q (q (w 0x29f22d7c1110bfa 0x34f457482471776 0x389443a818b0a06 0x62c2fe88b50222) (w 0x1fec1d588750542 0x111a088c8270b5e 0xeae14d85a51aae 0x1b240118d1d0ff5)) (q (w 0x20ba223c5fd116a 0x324a2d7c8270bfa 0x111c52285df8aba 0x16bc2fe88b50222) (w 0x35b2017c02f104e 0x446422884d0762 0x28a2223cb6110f9 0x10c34d828b0336))) (q (q (w 0x1874520884a8b5f 0x255c2d945fd90a6 0x1aac3a58afa8b67 0xbac35982e88c2f) (w 0x1ab630c88368cef 0x734364ca5f02e1 0x6d410e8a288e2f 0xb7402e80bf02fa)) (q (w 0xaa43b3405d8182 0x113c67484508183 0x8764de802282fb 0x113e3088563006d) (w 0x3c607680f10de5 0x289a0dec1bd052d 0x80c63d8e431426 0x30c44f88d711ca)))) (q (q (q (w 0x23944a840c391ca 0x171a14bc8d7133e 0x267c46b87f319a6 0x62c4ce87391df2) (w 0xa5c2b085630186 0x30e0f588e51546 0x267c061826b1d45 0x9a61348ea28187)) (q (w 0x30e47280c30489 0x1aac02ec05d05b1 0x258c321864d0c7e 0x62c46a880d113a) (w 0x91c04882979102 0x3a8c3db82630186 0x1d9e11e826384d2 0x1d9a3fcc18b0ca5))) (q (q (w 0xb1c1de476791ca 0x73c24641f583ea 0x1fe473589fb1972 0x165477c83a90592) (w 0x30c048899d0e72 0x23bc47384a10542 0x22040c588f70ac2 0x7ac308856303ea)) (q (w 0x7343b382050522 0x7d606187670472 0x227c0e18c7b0ff1 0xa7406b829911ae) (w 0x7d414c8239091b 0x7d606180910a1a 0x235c11e81591cdd 0x7d4149828f04c6))))) (q (q (q (q (w 0x1b1c3a48ace8ecf 0x6840d18c3702ce 0x220412e82968d8f 0x31ec05382978f6e) (w 0x72c11e820317e6 0x68447c809111ae 0x7d40618263113e 0x28c0de82968ff3)) (q (w 0x1d9c3fc81650de6 0x98c0d088f90122 0x23120dec1f50186 0x23ec1de88b5063a) (w 0xa542e380af1866 0x8f41018bf3051e 0x23dc0de86110382 0x68c0d088ef0d8e))) (q (q (w 0x98c061889f03ea 0x158c59588e6837b 0x1bca0e0c0c30122 0x30c6ce86c70a1a) (w 0x319c64c41f584c6 0x24459588e702ce 0x7d425783ed0186 0x2bc37941c18382)) (q (w 0x70445a41f5815a 0x1bca0e0c0c303ea 0x15840d1850d190a 0x62c0e041f58186) (w 0x239411e41c183ea 0x98c061889f17e6 0x31ec7878d8483eb 0x1400d823d0fe6)))) (q (q (q (w 0x30c46b889f03ea 0x7060e081bd04c6 0x23120fac18b0085 0x390c3ed8e7d1726) (w 0x31ec16288fb0b92 0x1cdc37581f5183e 0x23bc25085910e7a 0x235c44f88e712ba)) (q (w 0x23dc0e081a10016 0x169c11e829103d6 0xa5e1318c3718ca 0xc7657084031341) (w 0xc7414b8c870bc5 0x6f40e081a10186 0x8f446b87f304c6 0x2c24641bd84c6))) (q (q (w 0x30c04881bd0342 0xfd2061c8e50382 0x215a0deca6d1d06 0x21a20e0c86d049e) (w 0x1552131c8c501ce 0x7dc5a642978c06 0x99c5f382ec863b 0xbe42898898877b)) (q (w 0xf6c2dc440385ea 0x1d6415480c10bea 0xa8c0a440c18c86 0x26c0f686350512) (w 0x62c30786410ca6 0xa8c318448d85a6 0x15560908e2d0512 0x194c4b28e4d1c1d))))))) (q (q (q (q (q (q (w 0x183c32081ed0aaa 0x92c2aac2d30316 0x1aac16d82dd054a 0x16e6169818b0c86) (w 0x12340a381b50b5d 0x256c091809b0b72 0x51e169818b0c1e 0x5ec115827f05b1)) (q (w 0x1236169818b02ea 0x30522d7c0d90fb9 0x25459645c986e6 0x33609280cc8e7b) (w 0x1d9e667818f12f1 0x48a3fcc0a711d1 0x1b7c15b48279266 0x1b7e2b08ccc856f))) (q (q (w 0x280a074c4a101d1 0x1ce461e482f8406 0x36f4250899d031e 0x254c0e587230316) (w 0x1b3441786df039a 0x8d40f5861113fe 0x81437881450472 0x80c0a182fd0e56)) (q (w 0x158c7818722839b 0xd4c66c48379a2a 0x29c417387ff0316 0x6641478295037e) (w 0x943ce41bf8286 0x62c3f88b2b11d2 0x1aa436081350122 0x6fc0e181cf0a36)))) (q (q (q (w 0x158c2ae86cd0de6 0x25743918613106e 0x1bc411c8235105e 0x734101872b040a) (w 0x6fe2b18a02804b 0x182c22c818b15a9 0xf94212830d0aa6 0x76c2f485e31b62)) (q (w 0x32146de828f031e 0x8144ae8da112a6 0x9405780a70472 0x73611a8a150c22) (w 0x146e3088a1d117d 0xfca0e6c1cd0045 0x26744d48ad51a66 0x15743e680c28e57))) (q (q (w 0x7340c580230c26 0x31ec6d681c2839b 0x73450a80230f3b 0x8d411c80250012) (w 0x30c41940258406 0x36c428187f2839b 0x15441ce85848fe3 0xd2406389350062)) (q (w 0x3c9c2f18577032e 0xc11c87f30a06 0x8d450a8025001e 0x31e2ad8c6a8063) (w 0x285410280310fe1 0x37c4614031846a 0xc455080c28b0b 0x8d40078a150f3a))))) (q (q (q (q (w 0x9611c80250406 0x8a018c3e107a1 0x102426f4025804a 0xb6a11ac6111932) (w 0x17921e8c881057a 0x31d2018c82b0062 0x5ba2f2c611034e 0x36c213cc24304f2)) (q (w 0x21ea3cec26b0a06 0x62c3088d4b10ba 0x9e412382670fe6 0x8143ce8003004a) (w 0xc541d18eaa84f3 0x2cdc01e86110622 0x9e601282790342 0xf450a82330cd9))) (q (q (w 0xf630880250342 0x19b6012870d0485 0x8cc50a8dab1715 0xf401282050cda) (w 0x9b4692403d84f2 0x68c7914233942a 0x19b60ee878a84f3 0x1c3630881df1a95)) (q (w 0x1e763088c0b0069 0x169c3f8c61f192d 0x182c22c8e65048e 0x20ae4e584650c0e) (w 0x184464082df1cc9 0x1164386896885bf 0x20ac4ca82df134e 0x12f44ca82de9057)))) (q (q (q (w 0x18443368c8085bf 0x20ac16f8465097a 0x11964ca8d6a85bf 0x2cec40d42df85be) (w 0x8c16f804d132a 0x1dac50d8bd28cdb 0x99c1198e649057 0x206c2f78dda8467)) (q (w 0x8cc16f84651ab6 0x2f475186231af6 0x317473240bd9a0a 0x19b4232c5cd04ce) (w 0x341405e84911d82 0x31744ca8e64817b 0x3b022f7c5cd04ce 0x12442f7866d132a))) (q (q (w 0x39941718c808bdf 0x1c3477542e38c22 0xb7c026899505c6 0x283411940bd817a) (w 0x2f630885ef017a 0x1fe0c1807f1a21 0x8fa05ec0bd0045 0x36f2119c0911cf6)) (q (w 0x77417642df830a 0x19fc16383bc85c7 0x8ce1198652877b 0x2742012c0250485) (w 0x81455282df1af6 0xbfc56745ef830a 0x2b3a336c141028a 0x2c28680751bfa)))))) (q (q (q (q (q (w 0x8fc2f782448a1b 0x134c54c45ef840a 0x9142f78d570e9e 0x134e10280050a1a) (w 0x21fc43e80e91105 0x76c52140e98316 0x19fe2ae85828a1b 0x1714564470d8046)) (q (w 0x7842c1482f861e 0xe2c02283f0906f 0x96012823c9087 0x21ee18783bf17b5) (w 0x320a33fc5030cfd 0x9ac01248af88fa 0x9c097415f82be 0x1d2202ac05500a6))) (q (q (w 0x234e60b83c51dba 0x62a042c0850315 0x124423348e5817a 0x23a62df859c88cf) (w 0x2a6a496c61918e1 0x11f44e449338ab6 0x129600284a4926b 0x27d230dc61b0d95)) (q (w 0xc5c41746cb8c32 0x25263118c0e905f 0x36424abc563170d 0x1864484495d8c3e) (w 0xdfe1bf8ea09213 0x113a3fbc30d0fed 0x352c15b444f8aba 0x21ee18b887a856f)))) (q (q (q (w 0x336a4b4ce9716a9 0x9c470349959396 0x26ce3b38e8a933f 0x36420b4c30f02d1) (w 0x53c44949bd8316 0x274609c8c3e829f 0x28924ebc07b1ce1 0x186459749f18966)) (q (w 0x224e2ac889293eb 0x162033c2f700cd 0xfb40de4059824a 0x11617b8044837b) (w 0xf421d5c5a30755 0x110c45743d18316 0x15be313856e8887 0x18aa016c1250059))) (q (q (w 0x188408945a38272 0x188630f882a8227 0xb6e169818b05b5 0x2572313c30b105d) (w 0xc443fb462b8b9a 0x20ae248887a8fef 0x3b9a0b4c30b02d1 0x18541b1482f8ab2)) (q (w 0x185679d8eb886c7 0x5b23e6c6230f99 0x1b8462b416d8ab6 0x21ee2488c4c8dc3) (w 0xb2332c5610cc9 0x10746c6402d81e6 0x257607c8a22915f 0x802014c0290041))))) (q (q (q (q (w 0xb645ae8b8f056a 0x280e35a895b0d2a 0x3002506c1270ced 0x2f42f54a158562) (w 0x236c01a86048bd7 0x3250dc4bf097a 0x28763088d471a92 0x1fe2f5826700fd)) (q (w 0x99c27f8ae90421 0x11942f542118bd6 0x1194108807e88cb 0x90a511c2ed00ff) (w 0x141c4144a258a62 0x17ac13382110e92 0x17ac1338a228a0f 0x56451285069447))) (q (q (w 0x27a423287491052 0x4ac0118d1503ba 0x317447281cd0f22 0x227c2f582670b9a) (w 0xd1c29884248a0f 0x2ba45898243018a 0x20a40ac8749139a 0x317468a84650422)) (q (w 0x3162f582670b9a 0x84675d86230a0d 0x8441de8a231335 0x8462f58267020a) (w 0x17ac1de8a231d75 0x188c2fc87da877b 0x452108c211077a 0x8c1fd80c50b7e)))) (q (q (q (w 0xbb467280bd08ca 0x1fc05ec5eb04ce 0x940c1846480ff 0x1fc2f580bd04ce) (w 0x2f60ac846480ff 0x8a062c2111cb9 0x17ac1338025017a 0xbb409482d0817b)) (q (w 0x17ac13381dd1796 0x8c05e80c500fe 0x173462e8d3880ff 0x1fc01181df0aba) (w 0x168203fc5eb04ce 0x9345e040bd8ebe 0x84668e8cb2818b 0x99e50e84fb12ad))) (q (q (w 0xef630881db1c89 0x15f2232c5e5197d 0x153445f85811d5e 0x99c0114507887e) (w 0x2dc60485570922 0x99e30883130922 0x124405b8c090aad 0x8a298c6110626)) (q (w 0x18442988a1d1bc6 0x25442245318922 0x28f414e45578f5a 0x8a2f2c611172e) (w 0x2fdc50e85eb89e6 0x124413389d70a62 0xf045598b13061e 0x1ef451d885484cf))))))))) (q (q (q (q (q (q (q (q (w 0x28ec42245319202 0x17e622f87ad1192 0x6400f895101a1 0x26fa414c0a9081e) (w 0x1b260d086110d92 0x184401188290286 0x17e429848bf93ae 0x14c602686430e96)) (q (w 0x190c37a88bf0932 0x134185831717ee 0x16741f485a70e9a 0x275c60484910782) (w 0x17e6589830f1566 0x22fe3d68b4110ed 0x117c3de8b41110d 0x1bd424c8687117e))) (q (q (w 0x2dca45fc04d0c86 0x103c198801f0006 0x81445f80230156 0xc3c30885f900fe) (w 0x169c559874d1626 0x124413383c10b3a 0x279c6df45f99812 0x1d3460483170156)) (q (w 0x32ac56a48bf8bf2 0x33c01981251337 0x2dcc0ae827701a2 0x22fc5fb800b00e6) (w 0xc3c30880231526 0x1d340268ab31626 0x99c1e0859d07d2 0xce2fc8c090922)))) (q (q (q (w 0x1d34026853115a9 0x12441e0859d0b4e 0x3bda13bc0331812 0x347413d43e99dbe) (w 0x8d4308897b185e 0x46211aca9302ce 0x9744364531859e 0x8d401148bf8f46)) (q (w 0x9dc01985f90e9a 0x36fc0d68bbc8067 0x2fdc00580231ace 0xc5c308803300fe) (w 0x99c1e0874d1812 0x5746df40338bf2 0xc5c5498973137e 0xcc2fc874d0616))) (q (q (w 0xce0118c091566 0x8c67e8c910fe5 0x6246be42358c22 0x169420284d709be) (w 0x8d66488611046a 0x2da133c0e71ad9 0x1eda13bc0471bd6 0x213c46288690e7a)) (q (w 0x1ccc6e2808c8617 0x8c68e8a1c862f 0x14b226bc6110922 0x17e6308838306f2) (w 0x3972399c0531cb9 0x146c2fc873303b2 0x17a4628843f1b7a 0x124475d86111a92))))) (q (q (q (q (w 0x18443598c748a37 0x17e46528a1c8bf3 0x36f22fcc6111a92 0x5c21f81cb031a) (w 0x25f428d8c510832 0x12446a485f90bd2 0xe5c185443f8c22 0x1194768843e8617)) (q (w 0x60c294443f8922 0x135c21f80228a37 0x2f942328022887f 0xcc248843f0b96) (w 0x135e75d8966887f 0xf8c0488d691439 0x8c232843f09ae 0x28f408144d78922))) (q (q (w 0x4cc13b811c8a53 0x1e7404584d70a62 0x184473c85290066 0x8c2488465059e) (w 0x287208ec43f00fe 0x8c08e80ab1b76 0x169208ec491087e 0x17a213bc3c90412)) (q (w 0x172c2828a19194a 0xcc7688be50632 0x287401184f303b6 0x124408e8d490a0e) (w 0x8c0ed8da50c22 0x1244308811d143a 0xb3e0c18b62823b 0x184421fcd3f0045)))) (q (q (q (w 0x135e167814d08cb 0x1b6045806d1b89 0x26e2045cd091195 0x14c630c85299cd2) (w 0x1e1c0ed867f17f1 0x14c41c8878b1cd2 0x14c63c787970c32 0x53a2fcc61114d1)) (q (w 0x2b6401183a9140e 0x36e440d8ec106a6 0x3aec4cf804c8d67 0x29a401147338316) (w 0x1844248811d0d66 0x3aec70b85288d67 0xcc35980230a62 0x1cca294c491023a))) (q (q (w 0x1b2c46245318c22 0x258c4c387cd11f6 0x324c399cebb0d67 0x60e30881890306) (w 0xe441cb8adb1bb9 0x1d7418883150976 0x60c40d8ec11afa 0xcc24885290c22)) (q (w 0x27bc133411d823a 0x2fdc30f83a90086 0x447608c7d1ad6 0x2c5c35c41839b72) (w 0x2164430886d01ca 0x117421e89c501ce 0x27bc38c898708b6 0xd4c02189631002)))))) (q (q (q (q (q (w 0x1d3651687948a53 0x256c3a686e70f75 0x21b407382670dda 0x14a40c5861f13ee) (w 0x2c0d68d4e8a53 0x184429483a917ee 0x2cb458b8e548a53 0x2264782845b08ba)) (q (w 0x1bb630f880911a2 0x2fdc00581ad1421 0x261c01186ed0752 0x187c021896313de) (w 0x14a4426886711e6 0xe4449e45298c22 0x187c0e581890b06 0x14a4464802303b6))) (q (q (w 0x286c0c184910c22 0x2f942df84910b0e 0x286c2324183823a 0x119608e84910b0e) (w 0x9ee03f827b1cc9 0x912232c4650305 0x1fcc006827b0ff2 0x11942bb827b9afa)) (q (w 0x161c08e8a1b07da 0x1fca0c1c1830922 0x27942df816b157e 0x286c019879d0306) (w 0x5ae2488587023a 0x18fc42b891b10ed 0xb3c048896313f6 0x18440118d3f039e)))) (q (q (q (w 0x36ea0c1c07f11ca 0x10fa232c0230156 0x218a167c611059e 0x34fc0ec81331a32) (w 0xa8416780910046 0x286c3ce86110306 0x23942488587023a 0xcc232806d00fe)) (q (w 0x4ce1fc8e9a80db 0xfb40368ed504f5 0x12442c3811d1436 0x232439e87ba80db) (w 0x247c6c3893910a6 0x1cbc0c1ca13133a 0x10fe4a5888084f7 0x14a65d5805b17ed))) (q (q (w 0x23e20e0c1c11075 0x15de4278881049e 0x13ac0a346ed8f9a 0x220447c82630bae) (w 0x213c46a880d113a 0x267448f8d8711ce 0x169c37686150f9a 0x284c11a899d123e)) (q (w 0x4740368be50b7e 0x14a20a3c49102d6 0xea41ea831f08ba 0x39c1338cb519e6) (w 0x24e447588dd1192 0x10c4f78587072e 0x1aea18fc9630daa 0x2b444b087910596))))) (q (q (q (q (w 0x27bc30a8d87063e 0x284c4ce891f0086 0x258457987b6863f 0x213c47c8ad11476) (w 0xc7c12387cd10d2 0x10c4f7899d123e 0x2f942d385bf1426 0x1b411a814707da)) (q (w 0x1b6248811d02d6 0x14bc0cc8e230f0d 0x75c17382a10bfe 0x18440118a1d145a) (w 0x51c185893c828f 0x4740368be51426 0x252c43441478922 0x2f942d3814710ca))) (q (q (w 0x51e0a3886d046a 0x60a0b5c26f1439 0x51c123816b0922 0x8d40368be50b4e) (w 0x24e447c41478922 0x169c3768a130f9a 0x20ba0a3c14717ca 0x24426b416b8a0e)) (q (w 0x2312185cb2d0307 0x22fc6cf431f9282 0xc7c185886910ae 0x239a185c07f1426) (w 0x974495431f8f9a 0xc2e185831e89af 0x39c1cb81831601 0xc2c43688c911f2)))) (q (q (q (w 0x2dc29b8a1d08ca 0x1844248816b1426 0x52c0578d68816f 0x14b40d4835b143a) (w 0x39e405b83090a9e 0x1b40b58235028e 0x124408e85871436 0x4cc76a40b78c22)) (q (w 0x1b405b88e906a2 0x12442c3811d1436 0x3b541fc8ac080db 0x47450d85bf11d2) (w 0x1b205bc4910b0e 0x2d9440041338bd6 0x1cbc683887f10ee 0x4c20a3c18b0922))) (q (q (w 0x328406880cf0056 0x23409981470046 0x29dc15082c9051e 0x18442cf8b0f0c12) (w 0x9dc08e80330f3a 0x101c1d480b700da 0xa60ad8028811b 0x184452f81a10296)) (q (w 0x101c17f806d04ee 0x1e92067c023080a 0xb6441e88851476 0x247c355829b0542) (w 0x6844ce864301fa 0x8c397818b14be 0x124408e8611090e 0x2dc2d3806d04ee))))))) (q (q (q (q (q (q (w 0x221432a888081a3 0x35b4479413190fa 0x194c49c89ef0aae 0x62c01184f303ea) (w 0xb2414d80d70e5e 0x6140c880208267 0x52c099851b05ce 0x33c06882c913aa)) (q (w 0x1b413b8491023a 0x101c1d482ff016e 0x2342cd85a7080a 0x33c4a38aa2819f) (w 0x1b4203808d0b36 0x1a6419d83a2811b 0xbec2bf85830aa2 0xa3c6508022819f))) (q (q (w 0x1792068c6110c16 0xcc41868553034e 0x286c06e41338006 0x51e2488587023a) (w 0x56e3088cd70045 0xb9a0a3c185028d 0x24e45258ccb1a5e 0x25cc38187e90c3e)) (q (w 0x2b3c05b82770066 0x16742d385a500da 0x8c05486c90307 0x1b40468acf046a) (w 0x56c05841a7828e 0x9dc0468acf034e 0x2e7c098415b80da 0x76c0c5872f0353)))) (q (q (q (w 0x56c0e7802312a6 0x286c0d380b10036 0x9dc2488587023a 0x2dc036808d159e) (w 0x73c0d4401b846a 0xbec09989731992 0x1cbc0c5860b0c22 0xc6428280ce82b7)) (q (w 0x33e17d855103b6 0x56c0d3cc7b05cd 0xbec308860b019e 0x22145b287f082b7) (w 0xb24163872f1a0e 0x286c3ce815b0542 0x9dc2488587023a 0x2b3c2ce85a70b4a))) (q (q (w 0x51c11a80b700da 0xcc046801b081e 0x34bc0d3415b8046 0x220406a88f8834f) (w 0x1cb470b8575109e 0x72c0e781d90c86 0x33c0998973003e 0x2b3c3ce860b0a6e)) (q (w 0x69c0c58611046a 0x6c20782fb0046 0x2342d2859d028e 0x286c0368277016e) (w 0xcc2488587023a 0x38cc4148330803f 0x8c00f82c9062e 0x51c00d840f02b6))))) (q (q (q (q (w 0xcc308808d0b3a 0x161c08e8a1b046a 0x2d3a00dc06d0922 0x10040e4818d03b2) (w 0xcc1648317058e 0x17fc0688611051e 0x6c1fc85a50b3a 0x7e3ce811d00da)) (q (w 0xd1c2be8d070261 0x184421589230e5e 0x23400f8022811b 0xcc15082c70bfe) (w 0x167405b811d046a 0x6c1fc806d159e 0x3f474786c8803f 0x1c0c1238938811b))) (q (q (w 0x1b405b82770306 0x62c1fc859d0b4e 0x3463e688f8819f 0x1004014c029019d) (w 0x23414e81a107fe 0x9dc00d83f9159e 0x1b400f8491046a 0x33e4e18d82811b)) (q (w 0x33c0468c270051 0x6c1ff84010bda 0xa6036811d003e 0xc342a981db1431) (w 0x184427980290856 0x6c05b806d0066 0x1e7408e801f0c16 0x238c75e401b8046)))) (q (q (q (w 0x1b400d87f31b7a 0x161c1f6811d1436 0x93c30d401b8922 0x6a014c8c9003f) (w 0x184471d40339af6 0x3322046c03300db 0xca05bc1d90c22 0x29448540cf8bf2)) (q (w 0x169c5e38608823b 0x4c6397827b0262 0x4741668aad0c15 0x1e7424886110262) (w 0x61c18080b70296 0x6240c28ae91966 0x23400d84a9019e 0x323c01981d918c2))) (q (q (w 0x1aca046c03303b2 0x236046818b0922 0x33e62585231859 0x99208ec18b1279) (w 0xe4408e4131882a 0x76400d808d019e 0x2afc624408d8066 0x1e742df8b790262)) (q (w 0xcc00d84b90602 0xb6408986ae819f 0x1e34730815109c6 0x73c0e2877b0f2a) (w 0x1dfc0c587910c7a 0x182429b85230542 0x2e2089c4a90c0a 0x1e543c687911cc2)))))) (q (q (q (q (q (w 0x169c254818b0efe 0x1e7430880cf0226 0x1e5a05cc08d0036 0x2e43c3808d0eba) (w 0x3aa205cc08d0922 0x36dc284823d031e 0x135c3b8411382b2 0x6c25487950f1a)) (q (w 0x4746ea88f8823b 0x1194089877f1c2e 0x6c0198e170172 0x624590408d811a) (w 0x2340ed86111c86 0x236011801b0066 0xcc00d84b9059d 0x13740c78d348173))) (q (q (w 0x18440b080b90812 0x6c04687490066 0x26841ff85e88173 0x1bdc3bd411389fe) (w 0x4760e581cf03b2 0x44c08e8a690efd 0x18440118ca702ba 0x6c04687490066)) (q (w 0x5742fc408d8172 0x1d241de80228173 0x21ca089c01b0066 0x7943b38f2d0596) (w 0xe440c98582823b 0x184476c893d1d9e 0x124432186f503ca 0x6c1808531011a)))) (q (q (q (w 0xc04298899b0066 0x4c624880330036 0x170c0c986990899 0x1d9c5248cb3023a) (w 0xc043ce86110262 0xcc0f2801b0972 0x44a08ec113011a 0x23401981e51e7e)) (q (w 0x4c42798a348263 0x474011826f143e 0x234019801b0226 0x287c27982d08227) (w 0x2340eb826f05ce 0x33b400d80230066 0x8c0eb801b0c22 0xa2a08ec033011a))) (q (q (w 0x190465884cb01c2 0x267430789b91502 0xc6418d8a7902a2 0x165c2e18927081e) (w 0x37bc0248605070a 0x6640d285230a56 0x127c180879d0922 0x385c1d28a1f0972)) (q (w 0x284c17382a1145a 0x12c25480cf0226 0x75c137811d19ca 0x23400d80330046) (w 0x184401181d70392 0x1f2024c08d0066 0x170c1f1808f0122 0x148c302859912ce))))) (q (q (q (q (w 0x2dc0a583c90392 0xb2c09680ff18c2 0x124430882e705da 0x44c50980490f3a) (w 0xc0433281d7019e 0x3294019808d0036 0x234019861103ae 0x75c025408f8046)) (q (w 0x6c047804b8046 0xca047c08d0066 0x12e046801b0096 0xc0404785311675) (w 0x1952067c01b0066 0x1f3446240e184a6 0x8c4c08d8481ff 0x38448086590fc2))) (q (q (w 0x1ef447680950e7a 0x3fc067885511f6 0x12408982d30922 0x23c298808d00fe) (w 0x12c25480330602 0x29403e401b8036 0x114c63484568067 0x12e10c82be8093)) (q (w 0x1f62968ebf0a69 0xa3415481f711fd 0x27c425408d8516 0x33e62c8c52811f) (w 0x3860cf807f005d 0x3062089c3971101 0x1074206411d86ba 0x4c61cb8868825b)))) (q (q (q (w 0x1692099c1db0cfd 0x11445f98071028a 0xf145a8835d081a 0x2d2a0a3c01b08ce) (w 0xc8c047415b89c2 0x38220c1c3f307e2 0x61e24c849d072a 0x63614381af13a1)) (q (w 0x220443e8a731109 0x39c3e3418f8316 0x64e6e0885f01b6 0x194c0cfc09f0ef5) (w 0x6a60ae8904834f 0x21da0e2c1e5148d 0x21120f2c7ad049a 0x347401142359d2a))) (q (q (w 0x584012423d8c22 0x1f1403f87c884cb 0x32da13bc25304ba 0x1e1a13dc0050036) (w 0xa3656a877308c2 0x1e6215fcdbb0c5d 0xdbc289427784ee 0x5dc26342cf86ce)) (q (w 0xdf426442d98302 0x1864599430b99ce 0x219c2508864862f 0xd1e662884c8677) (w 0xd2a1a8c55f1935 0x33e418c4195832a 0x1d1c2de434b9686 0x22dc56687b886b7)))))))) (q (q (q (q (q (q (w 0xdbe4d387f286cf 0x22f446c858f1159 0xd8a1bec4b70962 0x14623438588be) (w 0x1ef476f8acc874b 0x1e403a85ee87f3 0xf361028acf079a 0x62c30f86191d65)) (q (w 0x100676b8b5087ff 0xe92202c6bf0945 0x15a41b14407814e 0x102632186f5092a) (w 0x18e40f182b10f8d 0x17d45a982190f92 0x1efc3e987730ad2 0x13f20f1c181048e))) (q (q (w 0x10ae2fa85750432 0x150c2a082130945 0x38040f1842b0a72 0x17540c084ed1c12) (w 0x1f2c3df87d31296 0x1cb413b84690b52 0x1ce432187590e96 0x1f7a0f1c61d133a)) (q (w 0x78e3ef81e315a6 0x78c32184091251 0x78e3ef85a90c3a 0x2fdc6c587550539) (w 0x9de1e2801b08a2 0x102610587550b41 0x31a215c01b0c25 0x25a2226cd7d1af6)))) (q (q (q (w 0x6c18784150782 0x16fc4f588e88783 0x2f605e85e6890f 0x12561e2801b02f9) (w 0x2022251c39117e9 0x135e09c813d1ae2 0x145227ec1df0bbd 0x2692282c139027a)) (q (w 0x122a283c56b0ada 0x3962245c8c7010a 0x3b4a28dc4d51636 0x3d41a74523858a) (w 0xade0e782b68a53 0x116c296c3950d85 0x261c2448ad5127a 0x18c21e453192c6))) (q (q (w 0x258c37580e50ca6 0x194c140822c8a6b 0x157e3078695012a 0x1ab22b4c55d1705) (w 0x3cc378458f872e 0x214710459781de 0x2141548e208b37 0x1f745d087928b3f)) (q (w 0x220c2cd82a10566 0x39622cdc8350b3e 0x21ca2cfccb30312 0x7843c945bd9e5a) (w 0x26542c045df906a 0x20d42ae88a3068a 0x12042cb8452868b 0x23c429b853d118e))))) (q (q (q (q (w 0x20d42a5855d1a82 0x1e4c50c80cc8bcb 0x24dc18c808700ea 0x182422a836707c2) (w 0x231c24085970922 0x157445188db0a7a 0x258c31f85e5106a 0x20d42ae8d410aa2)) (q (w 0x152c4788517069a 0x9f44fe83450a6e 0x23fc71082a10bbe 0x3363b5871b0b36) (w 0x91c26a855f0f71 0x220c03f89e110a2 0x20d471082a1019a 0x1f3447b40cd810a))) (q (q (w 0x23fa066c86b019a 0x116422f8537163a 0x122c679853d0fba 0xd160428491118e) (w 0x27c3dc82bf10a1 0x2441a288b7012e 0x23c4021865313de 0x236c0cc80cd0346)) (q (w 0x3962066c085106a 0xd1630888351942 0xd9e3c981d91cb1 0x3360668835102e) (w 0xf8630881c91069 0xb447f859f0359 0x7440dc88f70182 0x27ec72685550e82)))) (q (q (q (w 0x21ac0738281118e 0x236c46c88a11022 0x4942728883106a 0x2e2a060c0cd010a) (w 0xb24640815d1a3e 0x23f406081a30536 0x924125824f03d6 0x35c46d822f0462)) (q (w 0x184441a81cb02a2 0x220c1f0899d0c76 0x214066812509ca 0x214471d8e588183) (w 0x48430888350182 0x184441a80c9019a 0xb7c06e40c18f26 0x8c2064c8db068a))) (q (q (w 0x65c12481510402 0x183c11e863b1406 0x285c428809f133a 0x228405b802b0de2) (w 0x184441a8a09010a 0x36c4638491116e 0x364435851b1106 0x1f740648e59019a)) (q (w 0x24f2015c7930182 0xe5c47b40c1810a 0x20d43c981e10193 0x20d2015c0c10056) (w 0x21456a40dd86ce 0x24f41c58b26832f 0x231c24888b7012e 0x1ee4042819708be)))))) (q (q (q (q (q (w 0x8f62d7886a832f 0xd1641a88db150d 0x254681824d0fa9 0xd14441850910a2) (w 0x184441a899d0c76 0x37401587b9010a 0x31442843459cb2 0x1ee404288350a12)) (q (w 0xa8472c80dd0056 0xb2c11e4085868a 0xd140428883058e 0x65c47f4085819a) (w 0x2f02015c02b010a 0x151c5a989ab0436 0x31609388ce810b 0xac41a8d3d0191))) (q (q (w 0x59c315402b8182 0x3260e580c182ca 0x2592066c5bd199d 0x62c3298bc10502) (w 0x17445e040dd85a6 0x1dfa0cbc2d30316 0x764644423d80fe 0x27a411e807f1042)) (q (w 0x2b9a11ec07f1042 0xea42298345869a 0xd9e06b8ce10902 0x26aa159c2b31471) (w 0x12846ac43e18b52 0x1d3c6c580348917 0x12a45fe8bb689ab 0x317c6b9828689cb)))) (q (q (q (w 0x14260fb86950c82 0x271a1a8c3510055 0x21ea28dc45b08ba 0x154623f847b18a2) (w 0x1eda2afcc170055 0x187c31187bb158e 0x166e1a581468b2f 0x165e30c85970f79)) (q (w 0x72c16389cb05bd 0x72616382e70392 0x842a9830d0659 0x355c1d5814b1752) (w 0x52e74382c7052a 0x1dec5c78b350d25 0xe403f8dcf005e 0x25cc010831b065a))) (q (q (w 0x2d40a589d303d6 0x17b44e1807f048e 0xb9c7438191030a 0x6140e181a1058e) (w 0xb1c64782e71d0e 0x7242b1874f0aba 0x227c2d38f168073 0x157404c8115112e)) (q (w 0x270c0e487a90ac6 0xbfc42088e9114e 0xbc17380390602 0xe616385ed00fe) (w 0xe405ac1d71d0d 0xc0417e86de8073 0x171c2ae8812822b 0xb9c21c8a550346))))) (q (w 0xb1c4e5807f016a 0x188c42740398072 0xe601c8022816b 0xffa0a5c61f0939) (w 0x186440d41918c46 0xb7e2cb818a8393 0x173c4bf0fe5 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220456510832658),(3,15302197383),(6,15302197387),(8,15302197395),(10,13087408262),(11,109962371203209),(13,16309280983),(15,11806479223652350386231),(17,174),(18,1121499123901980838),(20,792356586586802898517442912311),(21,1982578),(22,596756015787733446905841197195),(23,14362787926),(24,9187568539678109270162),(25,64987511238522682488291475),(26,133605495619799),(27,74962256289212361784475776),(28,139102583791803),(30,76171514118675878886400139),(32,1094495120404078731),(33,3408000),(34,34760307054594133097775138),(36,73148203427459771806204050),(37,1000293334364073784938147889181),(38,16913465473),(39,23623245916),(42,62871226962404327608647815),(44,4462667441652123926058495919726737),(46,435608955239042175873681338018896283901974),(47,76473745663672971553325268),(51,30226576958603994689978395),(53,8117414157133615882380),(54,1004403333962997905),(55,116562393759893),(62,1071985919098699944),(63,1581239),(64,51081248399779146898964514),(66,67959377742452257339824210677961392162),(68,73450656243292862095245459),(69,1135035763588563019),(70,777502515926371432365142917146),(71,1035927976699158551),(80,14462634693044667080722),(90,131953610203190),(91,1004398935513636999),(92,1040454121214517393),(94,616567893005278442977163165847),(96,999899734335611001),(97,1080966727188471920),(98,869290946692620441),(99,1121528813870399654),(100,8781650078820149354617),(102,76473450493254742536847536),(103,75264192587193745604616345),(104,16644964472),(106,66524816007216),(110,292766415130648598),(111,13651113095330943262770),(112,14362820694),(116,73148646198845036336513074),(117,27203266172774358056132626),(120,8855279414832968810608),(127,16107913306),(128,999919526887243932),(133,1139547611231649980),(134,1121529364297031849),(136,856725237389530740534217719834),(137,131954280898624),(138,129205704024239),(142,8966176086146227085451),(143,4462667441651496664702395689869452),(150,9187478466036227055766),(152,131953878245434),(153,1121528812326477993),(154,80273610948643),(159,873790146729820294),(160,873792345753075846),(161,873796743799586950),(162,124804368777350),(163,73450914502215694894686402),(164,14905419600110310195234),(165,23623311440),(167,130857185960104),(170,161631833489447),(171,161635054714919),(173,1612416770911297606),(175,1121499123834757255),(177,8966203116541158547657),(180,1035949974918717653),(181,76473450493254742537158874),(182,623997044324487282064853745838),(183,1035923583082487942),(184,1035927981128999046),(188,9335124487216131956941),(190,67103500542408130997485714),(193,1540357528612429906),(195,15054128501592962138178),(197,1572993),(198,6368939089060312379133258705018920),(199,911198831170329078187952701488),(200,15704531050),(201,119859250954267),(202,128102769434758),(203,544999883389018172),(206,163831125213227),(207,100065222516759),(211,819734305609277466),(212,74962256293718163119792297),(213,128654538793098),(214,128655344099466),(219,4722884429816101527578),(222,12618554831199376433222),(223,1076487314333581446),(224,9150449853955188408377),(226,1085494517749522601),(228,16912810113),(230,131953946189936),(241,9150287690829002579996),(242,8043645190834743615543),(246,30225580726326077036003368),(250,3408064),(254,11289668611578937106450),(255,11289920813158069854226),(256,4206154918270511505435),(261,102266796662930),(262,133053390700723),(263,133053122240658),(264,76473450493254739047080105),(270,106115422724241),(272,126034796609696959604080660),(274,59822521210098784730594229708680224808),(281,6789226048229694988314),(282,981886985562406939),(283,623997044324505297010971574448),(286,15503646784),(300,72544146395566073649102998),(303,2028399433919380983149711151349784),(304,614054529363309102598229131288),(305,1080983769819512859),(306,9187518983037966016681),(307,1558304301049856059),(308,1080965627676663920),(314,1121521663957360793),(315,5030639288877096410457339300364434),(316,1062978719843836079),(317,1094501167717859475),(322,856689267492560266759206354970),(326,119857237590144),(331,130307833176253),(345,4612231017210392829981),(347,8892402621749917138993),(350,9298239962829606625341),(351,1026921332099719318),(352,2515266397298923014271456770277404),(359,1630361895557537869),(363,132503567720617),(364,1612345298024603689),(365,175926223011888),(367,10201604120),(369,869295894897623185),(371,16443138216),(375,8523395679382683443335),(385,626472924476817990714052501698),(386,14794739153262386675778),(387,7158178969948368552070),(389,1121528813870227632),(395,68727262249052),(398,4722884429266077171738),(399,16108011622),(402,1085498367919333575),(403,8486340029207381065789),(407,117661167575174),(408,126457260597382),(413,8634112156672665083962),(415,128108541304966),(417,1094495120404390089),(418,7505387883296789250697935456788507),(419,8634112154473641828406),(421,73450914551760238665105602),(423,869297544366366874),(424,1058472919313989746),(426,4612203994514123972650),(429,15053101676479338151988),(431,119860459298954),(432,128656552321162),(433,563016481593196636),(435,503678055741797534664840061882084136280091),(436,1630361895557636173),(439,139102986330280),(442,75264413948116582201163951),(446,1666464917665529957),(447,8929291606847599067341),(450,563016481593196635),(451,13208337187768711651403),(460,1012665177679282912195445588002),(463,1932107468168159302),(466,8929061901823173116039),(467,4362534960),(470,1059731987519132603201716969498),(471,1094498968963309715),(473,33853612532238480413360162),(475,5132066196407620016681475903127746),(476,12470404365078758055954),(477,12470512451469814947858),(478,1085494518756008105),(480,1121529913314828501),(486,8966135553199758074039),(487,1089988771796639890),(488,96723363809152957745594416),(495,2515308499047396165929477815418908),(496,4612231017211802509372),(497,1288149352678916118),(500,104581381609640745281486940),(508,86447494243346119155220567),(509,8929061902373466005673),(512,623996742166783320956839018631),(513,199027308986435),(514,276877924064535709366595673838073737355698426647740450),(515,8929061901823173140615),(516,614091709883496945490031198354),(523,9335146994218279608473),(531,136354006220952),(532,316950131222090942203143422018),(533,16309403863),(535,183624683593798),(536,70374851797017),(537,68916963058801972490772634),(539,1288079524898250777),(541,1558296054712639514),(543,8855301913037278863424),(545,626470808303199817704183914646),(546,15772115115),(547,886434588447054839993682411584),(550,1121528813870416040),(551,9150661521487938240640),(562,118209782292633),(563,1094495670428688586),(579,76473745663672971351769270),(580,193522637168717),(581,109412398879118454434881627),(582,792375319292005981896594251817),(586,73450361095387682943762578),(587,1842008533760155671),(593,1085498359395721297),(594,1035948325248360595),(595,194621209395299),(597,8412701688745696755869),(598,16242229475),(599,16242262243),(612,1121528813870252208),(617,1094506113641406611),(618,9003105614086184558767),(619,199027308847139),(626,4929222291819206791374327395303618),(632,13282160193960348811304),(633,129205167055017),(634,1139531660124495928),(638,9298244509318241591471),(642,199018853261347),(643,544999334170435633),(644,8782880098679301788278089671180343),(645,1117020816129196200),(646,132506654728361),(653,14315123812294747291714),(655,1958123),(657,1085473625619013777),(658,8966176093294126874824),(659,1441220608355999797),(660,986394433817034909),(662,15052993570294655975490),(664,1837539023422971970),(665,1925342),(666,70374851690515),(670,576520133112717354),(672,2535600816102142132265419658395682),(674,138550948094010),(675,123616834470152191827386402),(676,13429788193594314162220),(680,5050921699992237423834841541525661),(681,131957302051020),(682,247607957531442168560986947618),(683,981884784526180375),(687,1017933926738837618),(690,1004420377198420115),(692,132502896558225),(695,66528037314616),(699,9150666030035837517881),(700,1085497817961980074),(701,8892402630545473134762),(706,916146359274931756155043266610),(708,13208413748962376736809),(710,896373164769245056595105497114),(711,8389533725),(713,7505041265227561212034497792335922),(717,4929207435329698830703160020533442),(721,2515296122368783587791314941730834),(729,4722848424660730306640),(730,9150638968851158327395),(732,30225580753349874091950114),(733,13724936101522781741108),(739,9335169527061636006076),(740,923349534779777160),(741,138555110105300),(750,626472924403076050965243756749),(752,616567892931446430686386995394),(759,1094477526070411414),(761,75264192524140601371189414),(765,9335110971468977643707),(766,113648177664763679797084214),(775,3539072),(779,124528251822921401642786841),(781,1441220604597854264),(784,76171182126845784897822768),(786,921139219441970303187357696050),(787,1139547609620979900),(788,213859441066002),(789,1035949972367917177),(790,216058464321554),(791,1026921331629957270),(792,14315123789751604543522),(793,2312442301262406305528384630046738),(794,222655534088210),(795,224854557343762),(796,15089887040847405711394),(797,3449143),(799,3514655),(800,3547451),(801,3383424),(802,8855274888140710928435),(803,1657395039200673840),(805,3449113),(806,3514649),(807,3547417),(808,1121524412534620214),(809,8590147606),(810,66528037625912),(811,3547421),(812,70374851321878),(815,1121530462063755417),(816,19194372122),(817,14499591230488700059682),(819,14794739135668052885538),(820,14499591248083033849922),(821,114852675792886373922201692),(822,73449143448125039587704966),(823,3186983),(826,3186987),(827,1026926830530420896),(828,297269464196800530),(829,224854020554795),(832,9335174031210683621558),(833,282280554095039643588122443794),(835,1135043460169924701),(836,3350835),(837,3219821),(838,1085498367650693201),(839,18136064262251954405949466),(840,576511335207223318),(842,3547447),(843,9298276032309361516649),(845,3416379),(849,7302553858654636807934968194465862),(851,2515266397298923009767857142906908),(852,80273610948675),(854,8389263389),(856,4362567728),(858,3547457),(859,2515266406971510306941989988876316),(860,30226244885683271100547090),(862,3318109),(863,14942313105852063088706),(864,80273610948709),(865,15052993570294320398402),(866,1026942225639629000),(867,73449143452635238231269527),(869,23623344219),(870,1035908187906162790),(872,1121528814205984976),(873,3481935),(874,3514703),(875,3187027),(878,1139516821147484313),(880,75264524673637914204905686),(882,1139544312226996437),(883,157233853972505),(884,481935743770910742),(885,3514715),(887,8966117537701804040339),(889,1080944184179867760),(893,1414190210337841178),(894,1121529913046376658),(895,599232500440088165882096926854),(897,1116972981198831736),(898,9187577554025263407273),(900,7158165463548002771082),(901,6973711533054328791094),(902,132506722107568),(903,8855301932278463569979),(907,8781686107067345354886),(908,3416427),(909,3481963),(910,1139547611231715496),(913,1053922586415644778),(914,73449401725068868234485894),(917,8191340741716421042198),(919,1116998272919207993),(920,68727060914224),(921,16913400026),(922,1058470171944280203),(923,3416435),(924,3449203),(930,12215189558),(932,15705358563),(935,16040878255),(936,76473450479740094625972418),(937,13872496542763753201720),(938,136355885326525),(939,9335137998015013806255),(941,7584186472),(942,8389353552),(943,102266997989527),(944,8892402629995650211985),(945,136354006221005),(946,1026940026280878283),(948,9298276039463033012434),(949,3473536),(950,1974494),(951,4722776358269995270214),(955,9150404801458388541468),(956,1067475172176052429),(965,1376400),(975,1288079527045980215),(984,11275534360),(992,9187577558973267247304),(993,68723839270941),(998,113),(1009,1094477525197996179),(1010,1094495120404332698),(1012,819735405792378934),(1014,837749804301860922),(1016,66528238862392),(1017,15302287528),(1018,11806492703664504242205),(1019,999917328266371207),(1020,824242854582894678),(1021,14362673238),(1023,981864992377716826),(1025,1085498366912733360),(1027,58639839069354975732777094),(1029,2454431560583041301546289728946210),(1031,8781695141208057888968),(1035,14966718634),(1037,16912810108),(1039,1116992773347090489),(1042,1058448728716075162),(1043,23689642006),(1045,9335038907827223019674),(1046,130853696299051),(1048,1842008535437951003),(1051,8892402627796626956433),(1052,14020966716625669070901),(1057,6936868840884262511121097659269154),(1070,97315369525304),(1085,601708682971479263127449272524),(1096,8633918497494601515146),(1097,8892389114797782065320),(1111,9187573043827760636039),(1127,869290946692645017),(1129,601709589444483044662576472214),(1140,1139547611231699154),(1153,1094495120471548102),(1155,183626025746502),(1156,68727262109756),(1158,196819561537571),(1159,1040432681274515591),(1160,3383655),(1161,3383583),(1162,2629919),(1163,4722659249834464329753),(1164,623996742093050394455605379240),(1165,157236270161942),(1166,10552654622728702066710),(1167,3449209),(1168,72846562344924362912047160),(1170,1094503917638443206),(1171,8412692696941886718105),(1174,23623344157),(1175,1693419988130340967),(1176,1035947773545725979),(1177,8892407104456205975686),(1178,9335169527061702992077),(1180,70376865300536),(1181,138548935262336),(1182,1048656),(1183,931039717589282765553613455432),(1185,3481959),(1186,4722884455657577693222),(1188,2883697),(1189,66528239034471),(1190,38690090808156164995727385),(1191,130857723322563),(1192,1071982068056318118),(1194,136355885498585),(1195,1044962122311000233),(1196,576522881690370096),(1197,3547423),(1198,986391134678147211),(1199,828762948495417479),(1200,1080983767806247005),(1201,3506304),(1202,576491542320398358),(1203,2351232),(1204,8486502191785355919560),(1205,8121098305),(1206,108205613165563492789141574),(1207,136354072633434),(1208,226507516149825),(1209,8965991420966902775942),(1210,11437526296992653131814),(1211,14020088512500382261301),(1212,1139543212648366288),(1214,1121523864993988761),(1215,1139547611231568050),(1217,203417369329699),(1218,963850593868234838),(1219,3514721),(1220,414366903805804573),(1221,1135043460841406578),(1222,11806492703664504217625),(1223,1932092074401251350),(1224,35738087718941),(1225,1292566082363932698),(1227,707150362641645626),(1228,1134987379708313724),(1230,3440768),(1232,1121523314097250473),(1233,122060556427459),(1235,16980418780),(1236,3449175),(1237,563013732679901244),(1238,3383639),(1239,2547999),(1240,18777373889420711876228171802628988962),(1241,9335137998015148318928),(1242,1040432131183337622),(1243,9335079443522806939842),(1244,8590688336),(1245,626472924476817976968210743453),(1246,9150621010532909899910),(1247,1004405532986228875),(1248,1121496924475826326),(1249,869297544836096124),(1251,14315123807345938333762),(1252,9335169527061703000269),(1255,136903694680231),(1256,3911160132179417456680),(1260,7674638256168789745799),(1261,122060220686486),(1262,70426164699198327459307665),(1263,70374583222327),(1264,1085473625686343855),(1265,18136064257745605194104854),(1266,1139547611231699122),(1267,1040432130579177622),(1270,194069171617862),(1272,277330306866150144393750085666),(1273,138555109884024),(1274,1024029),(1275,136351656714294),(1276,127005875364010),(1277,70373106745392),(1279,130857387450534),(1280,13208413754460270542886),(1282,136354877939814),(1284,1071959527463968907),(1285,869297543762387097),(1286,8412584595705207955609),(1287,1035930179346415643),(1289,16644964481),(1290,114852675792886373519155245),(1291,842274297670213779),(1292,1085498366644265136),(1295,1022423230030520473),(1296,130853629116465),(1300,30225580694794831592177682),(1301,13872528070710057934904),(1302,106114214731921),(1303,9150639008432972570679),(1304,824250001340702771),(1305,1116976274834137143),(1307,103375628089504463476916294),(1310,1071985919098314891),(1311,1139547609755197624),(1316,1139544862318485724),(1317,1116999922856960055),(1318,13651108582383788974135),(1319,626466576841461225469628711106),(1320,8191340775256492564627),(1321,66496823744058005826723980),(1322,1089974476467519658),(1323,1080966175620202523),(1324,139102986403957),(1326,8966117539901095764115),(1328,1540294300586926102),(1329,11585073225236054728730),(1330,869297543829495962),(1331,96723215973969597569703984),(1332,1071952929924366481),(1333,562985691509047338),(1334,1540294300586926150),(1335,1085498367650955313),(1336,122060489121946),(1338,108208048433055081740124230),(1339,1139544860908855483),(1341,14020088508102268911676),(1343,23622975553),(1344,3449191),(1345,999917328870465671),(1346,68916963067816319242567830),(1348,9335169527061367455961),(1349,30226503189645946920697890),(1350,42041886288400677170076260665316991146),(1351,8634112159971199967296),(1352,136904835916003),(1354,133055068422323),(1355,1139544310817661106),(1358,133605831188693),(1361,1094477526070509718),(1362,1094477526070542490),(1363,986394433816969373),(1364,1139540462862344349),(1365,13429734148749316948029),(1367,1121530462131003561),(1368,869298093920821393),(1369,133605831123122),(1370,70374113493062),(1371,8966117539351138853014),(1372,465561775549407417097021457150760245018658),(1373,16175128798),(1374,8966135555399117086874),(1376,136905573990569),(1377,999917328870744214),(1378,8892402627796627103889),(1379,139104932995265),(1381,999919527894032538),(1382,157236001456153),(1383,1094498968359362743),(1384,104580938887782971285930043),(1385,68727597850680),(1386,1048668),(1390,1099011915513651410),(1391,8634076146574324023500),(1393,1441220604597829661),(1394,2515308503280075497729613917339700),(1396,1139547611231748280),(1399,1121502421899804825),(1400,576508586428514326),(1403,614091105974102072920221810888),(1407,1121523315976298665),(1408,70374113099798),(1409,157234122432534),(1410,47833453641753),(1411,576508586428514329),(1413,576511335945879578),(1414,213858904277035),(1416,1657386792527913033),(1417,133605831155925),(1418,202317723697256),(1419,23623311433),(1420,47833453879322),(1423,3689610052110553276456),(1426,3514711),(1427,70374583222294),(1429,70375657103382),(1430,70374851567638),(1432,8486484121854260568154),(1433,576529479565672540),(1435,132502896590993),(1436,4722911466257004249113),(1438,869297544769020057),(1439,1058449279075868826),(1442,576493741612089370),(1443,16175161566),(1444,277331515939561726010775109666),(1446,576493191252230170),(1452,1121523865061089449),(1454,157236001693722),(1455,70376865202232),(1456,13208413754460270772294),(1458,981890282352779328),(1459,981904030141407378),(1460,116010826260627),(1463,576524531696156754),(1464,72846562344937014410477767),(1465,8781704123664878059658),(1467,1024091),(1468,1139547611231781084),(1469,193530154188892),(1470,8191340772507713495179),(1471,76473745663680668939780263),(1472,7383693401798483610300883088785451),(1473,1085498363825406097),(1474,8892402627248079315142),(1477,76171514204273412018733223),(1479,1396163716999209010),(1480,1085494517279613073),(1484,1094478076094660755),(1485,76472675500278829288685715),(1486,123616539322239865447612450),(1488,869298093920854161),(1489,916177787583101432530488442964),(1490,9187577555674530848937),(1494,3506241),(1496,4827693862928411581504646276071558),(1500,601707171482019217629267410998),(1502,1040428282691272873),(1503,103366643761299),(1505,307042983687456028022492430370),(1506,999917878962077719),(1508,1666466560019808338),(1510,13429788193594314154028),(1512,8154397742012795330696),(1514,8590680093),(1515,130853629149223),(1516,9335151511563212128460),(1518,69823878784448976383066262),(1519,157240565358647),(1521,68723839295536),(1522,1099011914909302966),(1524,66498742345056558871937164),(1525,73451025178174335816687755),(1526,9335169527061367455956),(1527,1085494518957662409),(1528,114852565094406983399596124),(1529,873796744135131270),(1533,1085473625686147217),(1534,1085496717980950733),(1535,8929066404872709161106),(1537,97315369525308),(1538,8486502191235264069766),(1542,96218677297201),(1544,1085473625417654417),(1545,100957481266341228285886534),(1549,73450582456316567458594962),(1551,1139516821147566234),(1552,76473450479736795956920521),(1553,8929066404873044705419),(1554,1396214294534086678),(1556,73148203431966121018425546),(1557,188023401275474),(1559,1040432681274695830),(1560,64684099083895969310842941),(1561,599233709365912283561411625098),(1562,599233709365916789913845137612),(1563,1094477526137757862),(1564,9335137998015349522633),(1565,8412710713539151020189),(1568,8781523973630522900614),(1570,1139544862318362829),(1575,972895730300797011),(1576,9187505488733838868674),(1577,1121523865061171353),(1580,9187505488733100589209),(1581,1441220604597854256),(1583,11437499272096421175334),(1584,129204428857483),(1586,134706416558269),(1597,68915929924027608517173394),(1599,6826115059173484216454),(1600,1071982067452338344),(1604,12886278208),(1605,824256600088977543),(1610,132502963740838),(1612,8781690634858845749382),(1628,8634076146023963771018),(1629,968374537145409671),(1630,130857656164554),(1631,8670987648018593210506),(1639,1139543212648169648),(1640,67103352950441142543122578),(1642,788223404620783751),(1644,576519582752784426),(1647,7302553858654636807934968194588744),(1648,9335052420824926757018),(1649,1139531114798727325),(1650,1139516821147680944),(1653,753729),(1656,4722884455657577725994),(1657,1558304301117038618),(1658,188030850195478),(1659,8191345281055680061597),(1663,139104060145757),(1664,8781690635959163076776),(1667,4362567736),(1670,15503966383),(1673,96768768655403),(1674,15772401839),(1675,175926223011896),(1677,1071984816231407785),(1678,130857521504425),(1680,9187478466036227449016),(1681,1053967119187042471),(1683,1121502422637977753),(1684,1085473625283633206),(1685,131953609809974),(1686,869294795520090166),(1688,102265051635847),(1691,13208386729564038815782),(1694,16175055023),(1697,130853696299047),(1701,132507124932784),(1702,1135033558256771143),(1705,563012083009683516),(1707,133605830647955),(1710,30225137972937062562979874),(1711,1121530463808970936),(1712,626456299680560257235109888134),(1713,9150639029324163661929),(1717,16644374648),(1719,1121513967376064598),(1720,1630361895557619754),(1722,72846562340433964538658987),(1723,104580717454782197068726298),(1724,12550758539),(1725,1859752),(1726,15302197415),(1727,9298249016208954138736),(1728,9150404784419448447030),(1730,1121502422705234089),(1733,1099011914909573335),(1734,1094495120471548039),(1735,8191345281055143190685),(1737,8670969634171383144587),(1741,842274297670353043),(1745,1058470170803429546),(1747,999919527893614667),(1748,968375087236792467),(1751,8671010152272834715817),(1753,9298280542513239957673),(1754,11437499272096421175318),(1755,136904432885943),(1756,15704850538),(1757,824254950418882710),(1758,15302221992),(1761,1974511),(1764,1139544861982597307),(1766,132502963740840),(1767,117659959230487),(1768,8120926288),(1769,991324),(1770,991312),(1772,1080961229093216368),(1773,15436415078),(1775,8966144560948835467414),(1776,1094502817254269082),(1778,1288061932712206361),(1782,1819518574713471015),(1785,36272091640008663909163026),(1786,139104933011672),(1787,132503433502889),(1792,14942425704639981224002),(1793,1441218405574606873),(1794,19940793260981850140194676532354359330),(1796,15053106169082238533698),(1797,623997044324437722125168877713),(1798,837770698042949747),(1801,1585405617769676928),(1803,16107307089),(1806,1914089222441812010),(1808,576493741612023834),(1811,68723839295544),(1814,1751936542622105623),(1815,563012083009732650),(1818,9187564047073396727953),(1821,1071957328373555345),(1822,2312442299146564760276648040136722),(1823,562999986569568278),(1825,122607359090854),(1826,1071983716719780009),(1827,307039356319764441215623823388),(1828,96768768688167),(1829,13355960682153648021546),(1830,1751936542890541083),(1833,11437526317883373985814),(1835,1085492866535792785),(1841,7158165463545855164550),(1842,125356675096744),(1844,138553096011869),(1845,1080983767806246939),(1850,15052993575241854238749),(1855,206716776947813),(1856,1121528813870317752),(1857,981902378725490711),(1859,139101174456488),(1860,130857454854339),(1862,70374851715098),(1864,2535548816574497813508442351271970),(1865,138550679658550),(1868,1121528812863299737),(1870,1612345298024849446),(1873,16107503728),(1874,594245071879327059109264850984),(1875,75264229480686291741327529),(1878,190222692999197),(1880,12766200843584865525818),(1882,1121523864994062489),(1885,16913399937),(1887,15906201768),(1888,14631108698),(1889,9335174024610325127337),(1891,1080990361923018823),(1893,1135039057962598493),(1894,869295894964707473),(1895,869295894494945425),(1896,133603750527158),(1898,9335174031210213818536),(1900,1585405621930426496),(1901,106115489857681),(1903,1135026965348057115),(1905,1117012018358452376),(1908,9298276038914215903288),(1911,1085497266528452713),(1913,74961592138866218084008086),(1915,104581381609640741120475162),(1916,7505115550093248009750285254524978),(1925,188023401275414),(1926,16174686353),(1928,1085494516071653521),(1932,9298240006267967332527),(1933,12987642871353170952312),(1940,13208413754460270772299),(1950,16644374657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576200 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35ea196c61f10d9 0x16fc47487490e0a 0xb1c105820d00f6 0x62c03f8a131d76) (w 0xffe2d2802a8757 0x1f6a21cc62310d1 0x7b414344bf8c46 0x165e3118ea283db)) (q (w 0x1c722cfc62311cd 0x16964f285bf174a 0x16be15581f30511 0x22a22dec97f0055) (w 0x9c40e445df8c32 0x9c42cb45e58316 0xb5c79e42718316 0x62c0118a1313c2))) (q (q (w 0x2b1c6c285968bcf 0x179e011818b0bce 0x32045098d1d0bc5 0x8c2b083151006) (w 0x179c0c582e10c02 0x178c51f8ea68bd7 0x8c630835e8bf3 0x17e4640435f8bd6)) (q (w 0x180c4a78601197a 0x62c17080230ac2 0x184a170c5eb0bce 0x1584170835f0882) (w 0x84450942e18046 0x84601185611e7a 0x2b1c13842e185c2 0xd7e0c582e105da)))) (q (q (q (w 0xd7c79e82d71425 0x62c01182e105da 0x107468e8c5285af 0x37945ae82df005e) (w 0x18fc0c5802300fe 0x12fc06c807f016a 0x179c16384390596 0x2a32170c18b158e)) (q (w 0xa2c01581990d02 0x36417086a114c6 0xdd405a8439097e 0x269c6408211158e) (w 0xb2c150807f05ae 0x15840c585e7058e 0x75c2cb42118046 0x8c108828b83be))) (q (q (w 0xa2c01142118316 0x86c514428b8316 0x1644259819b00c6 0x145428284030b2a) (w 0x250c38d87391a6e 0x1a3c4f1869f0d3a 0x14dc0b982a114c6 0x64425081f702a2)) (q (w 0x15fc0e5815d140a 0x844509855d1a36 0x179c79e80230516 0x174c06c87de85af) (w 0x179c16589431a6e 0x18e41ad42e18316 0xf5c25b85cf0436 0x16542c881390336))))) (q (q (q (q (w 0xb8434f873b050e 0x12842f382a10bda 0xea422a896e8437 0x144c2ca834d086a) (w 0x86c284871f0e7e 0x7dc25082d701ae 0x14dc0b981910542 0x5745028151052e)) (q (w 0x157468d857f0396 0x8c14582111426 0xaa10dc5e71e7a 0x17fc10d829797ca) (w 0x346c2bf81cb1a46 0xa2c509855d1e7a 0x1fc16382110046 0xb7a10dc18b0bce))) (q (q (w 0x2d746f2802f0cbe 0x16442d3818b00fe 0x12840fb869d0e72 0x6442578aff0b3e) (w 0xac53186a10c7e 0x8441d5814d0b4a 0xb2c25f80230542 0x86c563859704e2)) (q (w 0x344a0a6c18b0bce 0x3640a6419182a2 0xb2c10d8ac7097e 0x2d20a6c18b0bce) (w 0x62c03f89f7158e 0x2b1c21c40b5829a 0x62c2f382c7016a 0x179c16380b5065a)))) (q (q (q (w 0x13602680b58316 0x7220a6c0b51d75 0x177c2f282370a06 0x1360a6804d016a) (w 0xa2c026855d1d75 0x259c026c0b50046 0x183a0a6cb5d016b 0x2a9438b418b809a)) (q (w 0x13449e41c98006 0x7242ae80d08423 0x1e5466a8d6a8393 0x229c14f81c912e6) (w 0x303415089fa8393 0x13403f888502ca 0xa7400281c9041e 0x86c5df87028437))) (q (q (w 0x122c2d88080846f 0x22144808d6b13f6 0x3ab43ef8a650592 0x1bac150881511ba) (w 0xd4c28981b312c6 0x72401584a11ae2 0x1343b5871b11d6 0x23ac2508591046e)) (q (w 0x267439c81c90056 0x2512040c04d03d6 0x124445c832317ae 0x2044648cb90c22) (w 0x72401588eb11e6 0x13410d870300f6 0x2042798d6a8103 0x113c60181ca8103)))))) (q (q (q (q (q (w 0xa8446f800d02b2 0x13403f8885053a 0x72410d80811846 0x1f8c0154081853e) (w 0x86e13d802a8393 0x221c43f83e11101 0x220438789fa846f 0x2bba138c04d10d2)) (q (w 0x7640a7427b83ba 0x1344ac428b8c22 0xb7e0dc8b4885af 0x23ba0f1c1e30fb5) (w 0xf3401742e19ac6 0xdac599432d81c2 0x18dc3678c13085e 0x1344b186d5071e))) (q (q (w 0xd7e223888086b7 0xdd60e78199102d 0x5ec0fb82490319 0xeae1e2802a831b) (w 0xaa1e2c59d0055 0x12a401543cd8b42 0x10d64b9802a8807 0xaa21cc587095d)) (q (w 0x13416e44418b32 0x83e2c3820e85bb 0x1262223c04d0939 0x16fc015444f809a) (w 0x12762e1802a8933 0x176a254c04d0bb1 0x1342ea44af809a 0x141602685d6897f)))) (q (q (q (w 0xf3a1e1c3c30055 0xf2c01543cf8b0e 0xf261e4802a8797 0x15c2284c04d0ae9) (w 0x1342b94571809a 0x15d602685f48ae7 0x17da24dc04d0935 0x8140154597809a)) (q (w 0x8362c3820c840b 0xaa2ccc5c10055 0x81c01542098412 0x16763f2802a840f) (w 0x2552256c5870959 0x134515459f8b0e 0x16960268af08b43 0xaa2dfc04d15a9))) (q (q (w 0x2af401545c1959e 0x173e3b4802a8b87 0x25922e9c04d1569 0x2de401545d5809a) (w 0x1766551802a8baf 0x2c022edc04d1671 0x13458545df809a 0x179e02689de8bcb)) (q (w 0xaa2f5c58717d9 0x2494015416382c6 0x17de026876e8beb 0x24e22fcc04d0c85) (w 0x13449f45ff809a 0x105e20b802a8c07 0x10a307c04d1339 0x1344b14043809a))))) (q (q (q (q (w 0x1866026876a8c2b 0xaa30ec04d1699 0x2acc015461f953a 0x18f6372802a8c47) (w 0xaa321c04d0ca5 0x161c61a46539206 0xc0e181802a8cbf 0x2c1a332c5871851)) (q (w 0x1bbc015467f809a 0x1a3e2c38a888d03 0xaa349c5871391 0x1344c646999626) (w 0x1a7e60d802a8d3b 0xaa350c5871845 0x161c63246af9772 0x1aee02689448d67))) (q (q (w 0xaa364c5871715 0x1345b746cf9732 0x1b964f2802a8dbf 0xaa292c5250055) (w 0x362c01546ed9b1a 0x1bc602689b88ddf 0x35fa348c04d0d21 0x30dc01546f78b0e)) (q (w 0x1c5e026894c8e0b 0x36ca2e3c5870b8d 0x2ba4015471d8b0e 0x106020802a8e3f) (w 0xaa39dc04d1689 0xd0c015473d9bc2 0x1cfe6ef802a8687 0xaa085c10b0055)))) (q (q (q (w 0x297401547419376 0x1d9e0268cf08e9b 0x19623b4c04d1cfd 0x1347464659809a) (w 0x1dbe0268e208ed7 0x10c23c9c04d1c25 0x161c52a4431809a 0x6de02681b68f3b)) (q (w 0x3ba2214c04d0851 0x2b7401547b98b0e 0x1f760268ed88fab 0xaa3f1c5871df1) (w 0x1345af47e596fe 0xfee2c383fa9003 0xaa01bc04d006d 0x2a5c01543af875e))) (q (q (w 0xeb602683ac9007 0xdfa408c04d1659 0x161c49a437f8b0e 0x1bfe2c386fe9027) (w 0xaa410cbeb0055 0x355c01540898112 0x20be02689169053 0x299a01ac0350055)) (q (w 0x119c0154835809a 0x1c96392802a88cf 0xaa428c87b0055 0x161c08648639da2) (w 0x12260268488821b 0x30ca435caa50055 0x17c01548738b0e 0x21ee474802a80bf))))))) (q (q (q (q (q (q (w 0xaa3fac04d0fe9 0x13418e46c78d8e 0x176026805c863b 0x3362441c04d1655) (w 0x13429e4897809a 0x22860268bd48a7b 0x1caa2d9c04d0b65 0x134593472b809a)) (q (w 0xc62c380309147 0x3a2119c04d0465 0x19b401540e98b0e 0x17be2f7802a8cdb) (w 0xaa456c58717fd 0x22bc01548b791a6 0x22fe026893a915f 0x2852269c4d30055))) (q (q (w 0x161c22148c7809a 0x1bf637e802a8887 0xaa024c5870091 0x13414648d39bea) (w 0x69e02681a6851b 0xaa0a3c1470055 0x13433548d99daa 0x2362c3808c8cd7)) (q (w 0x61a00dc01b0055 0x4740154187809a 0x191e0268646823b 0x2172215c42b0055) (w 0x121c015485d809a 0x125624a802a890f 0xaa1a5c34b0055 0x161c1be44098812)))) (q (q (q (w 0x14c6026853086fb 0xaa1d2c5870749 0x161c20340bd817a 0x236e55b802a880f) (w 0xaa2c3c5871529 0xf0401544018802 0x9de13b802a8783 0x21229ac04d0a69)) (q (w 0x1354015404d809a 0x1356272802a810b 0xaa272c5510055 0xcb401545518b36) (w 0x3362ac80cc8057 0x1fcc6bd84bb09b1 0x1c3c434432d8c22 0x21f4725887689b3))) (q (q (w 0x1b3c183829c8b37 0x1c3e2d48504860f 0x175246fc1d90019 0x128470e48e383ee) (w 0x2cc428a48e58c32 0x23a630c871b0a7a 0x99a478c53d1099 0x40c08d48f78752)) (q (w 0x138c69b406b80d6 0x23f61cd89b08207 0x3a247fc4590b7d 0x21a2481c83d03ee) (w 0x1f3442749058f9a 0x213c12688e29217 0x29da471c8810f6e 0x1afc02549178b3e))))) (q (q (q (q (w 0xf84276847508e6 0x213a025c1810cd6 0x211c426804b09fa 0x138442a883f0fce) (w 0xa8429b85748097 0x11ce0ef89e10afe 0x3c642568daf0e89 0x1384025856108e6)) (q (w 0x91c3a58759097e 0x21546c08ad30bf2 0x214c47f87c5122e 0x11ce4fa87c48097) (w 0x249c23ac6931215 0x215447f88411092 0x207c27a44fd88e6 0x20f4239885509fa))) (q (q (w 0x12e47f88530096 0x1774248839d0519 0x15744fa88551a7a 0x23fc3e287cd109e) (w 0x12c424884118a2 0x204c427404b8046 0x1184235884511fa 0x26442df821104ae)) (q (w 0x1f9c42388531a0e 0x1f1441d82a7107e 0x213c2ae85dc851b 0x84412a88fd0722) (w 0x1f9c4238d071322 0x11ac22c82a7107e 0x10743d087c51076 0x8c2df804b051a)))) (q (q (q (w 0x1cbc683428d90aa 0x21044248c51124e 0x20ec3e282a705a6 0x11cc14644fd8096) (w 0xc34771428d89fa 0x16b4405838689fb 0x23945d185130336 0x2a043f3884b068e)) (q (w 0x186438d860f0e72 0x20fc42383050db2 0x2fbc48543878a1e 0xfb42878439070e) (w 0x242a199c3330422 0xccc42683878ea2 0xe1a199c8411092 0xd1a1c3c8411092))) (q (q (w 0x21345ec8513038a 0x293c1a68745070e 0xccc18c83e5077e 0x1244347853709fa) (w 0x11bc2358391108a 0x1c6c42a845908c2 0x18644fa85bf0422 0x20ec420884910a6)) (q (w 0x2ec146883d0096 0x2b1c48541c58f8a 0xa3441e89f510aa 0xaca0e2c1c50f8a) (w 0x204c485428d88e2 0x21542278461108a 0x214c2fc86f5051a 0x7143d08927083a)))))) (q (q (q (q (q (w 0x2104424804b1076 0x2c5c421404b8f8a 0x11bc41f87e7108e 0xf7432f41c5888e) (w 0x2c940e2428d95be 0x12c01788530c2a 0xd1c66f41c58f8a 0xdfc54086d11096)) (q (w 0xbc423828d0c1e 0xa362e6884f0096 0xace3a885590bb9 0xe5435f87130519) (w 0x11ac237883f108e 0xe4442781c50566 0x1f142308845088e 0xa36424884108b2))) (q (q (w 0xcce4258dcf1105 0x18442ee86e118b2 0x7141598439051a 0xbc4208849109e) (w 0x111c1c884590096 0x17e437a404b9292 0x12e2df804b038b 0xa36025847310a9)) (q (w 0x29841bfc9a90c1d 0x3d40378118870f 0x2b4a08cc3dd051a 0x1caa235c8530e5e) (w 0x3142237c02f1b9e 0x1bc08b846b06f2 0x46416482c510aa 0x21246c78cf707ba)))) (q (q (q (w 0x23fc14680f51082 0x1be14680f508de 0x12fc42781cf1ddd 0x20f46c083e10d62) (w 0xa8416482c510aa 0x17e4426811b0e96 0xdcc1ab837706f2 0x107423f843310a6)) (q (w 0x210442489270836 0x45e037828d01ea 0x32c42a824715a5 0x108c04383491736) (w 0x24467b83dd079e 0x3d42df872b08b2 0x1bc429802f051a 0xde452940cb822e))) (q (q (w 0x2b2c23f8433079e 0x32c62c8421083e 0x212407a806f022e 0x146a037c28d1082) (w 0x32e2df83350c52 0x211c693883d14fe 0x1bd4146883f0fce 0x32c6ea41178bf2)) (q (w 0x214c065c387013a 0x27459281bd022e 0x211c01783870c2a 0x45e422883f0fce) (w 0x1c2c3bd8047023d 0x37542df839108b2 0x45c493841d10a6 0x211414688411092))))) (q (q (q (q (w 0x46e2cf86088233 0x1214305838317d1 0x47e1648c51082a 0xb2408f88ff0235) (w 0xbc14688411092 0x1bc42287a10862 0x1bc42281191d26 0x91c52c85fe80df)) (q (w 0xbb208dc2cb05d2 0x7cc202411f9a52 0x252c1f084ed0a86 0x15d408f884f0a82) (w 0x1f9c42382e90542 0x12fc1238181107e 0x3604569846d08d2 0x20f42df811b10aa))) (q (q (w 0x1d643a58853051a 0x47e30787390bf2 0x23f4361839905b5 0xd9c42242e98736) (w 0x1dbc14380e70b16 0x14b2143c19b054a 0x292442682870c72 0x16a442a82e9109e)) (q (w 0x95c12d85a70b56 0x1f9c42384af097e 0x214c41d828d107e 0x183c39c874b0d56) (w 0x186438d818b0c82 0x1bd453f85bf06da 0x2e741d342878bf2 0x65c2e886c3054a)))) (q (q (q (w 0xd1a0cbc5ab0b5a 0x215426086df12f2 0x1b0c704860307aa 0x211c33186390e22) (w 0x17e43a5883f0fce 0x73c38642e98ace 0x242c17482a505b6 0x65c2ff825704b6)) (q (w 0xdb414384e10672 0x47c53f85bf0722 0x214c2fc86ab0dea 0x20ec41f87e7108e) (w 0x29a208fc8ff00de 0xe820aec15d0ac6 0xdcc56f81470ea2 0xa1e23383430756))) (q (q (w 0x1862174c35708cd 0x124420542ed9286 0xc961928b848693 0x1d0c38a82250c49) (w 0x92412586670c72 0xd9e0ab822a844b 0x24bc24f85a70ddd 0x214418d884b16c2)) (q (w 0x10221ccc8490ca6 0xf346e4860700e6 0x24bc3ad85a70a6e 0x212c2fe872f09c6) (w 0x213c1cc834b124e 0x11f41d58a851842 0x210442489b708f2 0x1be448f86f51222)))))))) (q (q (q (q (q (q (q (w 0xd2e4298459089e 0x157c41480730e7d 0x1040d540738d3e 0x1cbc672829d18f6) (w 0x1d542e787f1048e 0x21044938c5110a6 0x157c10486ef0b4e 0x1d242e1884900e6)) (q (w 0xeac22884591596 0x395c02941ab8036 0x21241cb884f0ef6 0xe644f6849a8733) (w 0x1fa418d83410076 0xd0c0d586ed0ca6 0x2b2c18c8459069a 0x21042e184510b3a))) (q (q (w 0x157c10483ab0036 0xee424874900e6 0x182c309851d15bd 0x119c329887b09fa) (w 0x1abc054855f0522 0x2124039845101f2 0x6ae1d5801b0826 0x6ac42a88271259)) (q (w 0x33dc22887c501ae 0xeac00d84130122 0xea0d5c84900e6 0x1bb442887e91b26) (w 0x6c4208acb18a2 0x1cc2af82090756 0x34b409742919092 0x643bd805100a6)))) (q (q (q (w 0x244c09180910826 0xe04457844f0dea 0x3e424786af06f6 0x173c14880d701ea) (w 0x212403983ab0036 0x1982028c61f08b2 0x11f43808a8512b6 0xeac00d8051089e)) (q (w 0xea028c4591092 0x2a0c00e84db0696 0x212439f873d0036 0xeac30f82910b9e) (w 0x1fa40208276803b 0x157c1048291003a 0x7630f884900e6 0x7600e80d700a1))) (q (q (w 0xc641bc83990ba5 0xca400c86990eca 0x3e418d86af0dda 0x119c22881ab069a) (w 0x21042af8073003a 0x761d5801b1092 0xe441cb8af7109d 0xd5c2908c510ba6)) (q (w 0xc6c194832b0e92 0x6c42488410826 0x119c1a6801d0756 0x244321403b8dda) (w 0x114406b803b00a3 0x207201dc01b0756 0xcc445b84d116e6 0xcf41f2831906ae))))) (q (q (q (q (w 0x1dc20988db079a 0xec3f4874d00e2 0x21042338451007e 0x741d5801b1092) (w 0x1d3c011401d91fe 0xfe2b0881c8077 0x1d12097c6d30c31 0x31e0638e81030a)) (q (w 0x21520d5c09d0d71 0xf4c23483191872 0x111c1b683910356 0x1f9c423844f162e) (w 0xbc4248841107e 0x9de2018bfd003a 0x152c31e83250631 0x1492148c40317fa))) (q (q (w 0x12fc2e784e1061e 0xea43ea85a70522 0x1be44d6891f07e2 0x31c42982770dea) (w 0x2124420840309aa 0x6aa063c01d005e 0x214c1088b170726 0xbc41f87e7108e)) (q (w 0x9de30a8987003a 0x1bf42cc849f14e9 0xf4c1e18277083e 0x183c540801d1b9e) (w 0x15f41ce877a8523 0x153424f84c509c2 0xf54615432597fa 0x740178277089e)))) (q (q (q (w 0x9de30a8987164a 0x20f419ec2470c35 0x212462c80cf0bd2 0xc6413b85011082) (w 0x1ad45408291064a 0x210442a818b0c1e 0x31c4258dcf1092 0x7401f87cd109e)) (q (w 0x78440e403f9076 0x8441c88ccf0ef6 0xfe3e6884f007e 0xf0c31182e70fa9) (w 0x242c5fe84f90632 0x100c1a885f50312 0xfc18d83231096 0x7401788491082))) (q (q (w 0x31e3898602807f 0x247c25f83390d7e 0x183c108836d08d2 0x5b44298d810b7e) (w 0x17b441f88470982 0x842067c439109e 0xccc017416d8722 0xa461d3883c84ef)) (q (w 0x357c0e781e9048e 0xc641f282770992 0x212462c8c5102da 0x1dec1cb884f1082) (w 0x2e4440e41e98422 0x213c3bd81e90666 0x31440178211072e 0x7a6420884918b2)))))) (q (q (q (q (q (w 0x5fc0c08ac50521 0x213c278877b0ab6 0x13841c884c1072e 0x9de2ee88128303) (w 0xc2c4298d81097d 0x33c38981e10302 0x211c13b88551c02 0x247c2df8459107e)) (q (w 0x8443bd83910c1e 0x33e3e6884f0ab6 0x211c7008d81018d 0x8a063c853107e) (w 0x1adc1e983191722 0x130406781e9018e 0x2124420883f108e 0x247c1468105108a))) (q (q (w 0x213c2df836d0c1e 0x33e108877b0f9a 0x33e06783950421 0xe543a880c710a9) (w 0x8440f480cf123e 0x130421685bf0c1e 0x33e2b388491082 0x46c0c0c1290ef5)) (q (w 0x214c2df8459051a 0x21145bb885503d2 0x9de06581bc8237 0x6d419c819707bd) (w 0x380c40085ff02fe 0x249c3d0872f106a 0x46c41e8277005e 0x11744d486ab10a6)))) (q (q (q (w 0x17e410881e916ee 0x211c42285bf0c1e 0x2124420883f0fce 0x1ada08dc28d020a) (w 0x1cbc2d088010672 0x41441f884708d6 0xdb4307891f051a 0x60442985bf0422)) (q (w 0x21042488927023e 0x46c216828d1092 0x2444ee418183d2 0x2764441850b0fd2) (w 0x7844258a190b06 0x213c3bd80cf005a 0x47c30880230f9a 0x5b408d828d1092))) (q (q (w 0x7a40c08427005e 0x46e092877a819f 0xa340c08427019e 0x34f448540cf83d2) (w 0x5b65bb8844823f 0x14dc2a7819911e1 0x1214164860b0f3a 0x1244422816d10aa)) (q (w 0xc2a0c0c0cf051a 0x60408f419783c2 0x33c189830d084a 0x46e146811b0046) (w 0xe5c42781970ef5 0x8c0678211023f 0x13f42488118832f 0x46c03780cf0ec6))))) (q (q (q (q (w 0x46c0c0806e8233 0x213c3b0877a8303 0xea422a87cd06ee 0x109408b818301ea) (w 0x26a41c88181005e 0x16fc307821108b2 0x1bc3088119032e 0xc4c186828d0236)) (q (w 0x1fa2037c023019e 0x1644ec80ef01e6 0x213c3bd81e1024a 0xe442df84590f9a) (w 0x166011828d0422 0x33c189830d084a 0x116c19a81aa822f 0x45c42281bd070e))) (q (q (w 0x16fc30782111352 0x20fc3f38847005e 0x14c208bc0cf06ca 0x211c40880930c6e) (w 0x10743d0883f0fce 0x466037883b022e 0x6b40e3801700a5 0x11c2ae8bfd03c2)) (q (w 0xc3e6877b109e 0x5e1088391061a 0x4cc0f081711929 0x12b400b877b1216) (w 0x21141088391023e 0xa3408b841d0232 0x5e0378023019e 0x5c067805909f9)))) (q (q (q (w 0x2ddc23a8854808f 0x16fc22c8047108a 0x53a00bc0cf002e 0x12ec40740479a3a) (w 0x1ce430740598622 0x32640d2843880df 0x162067c9ff1882 0x76c22640598972)) (q (w 0x4661c58210822f 0x1641358db71a01 0x46e1278d1680b3 0x221208fc98f0c29) (w 0x91c1194133846e 0x60668380d702e3 0x15f46a58f0d0745 0x12f425d83150622))) (q (q (w 0x93c2b741979b86 0x6ae05783a4834b 0x116402741bd806e 0x65c3e688d6838f) (w 0xb14506829c832f 0x233c01141e9832e 0x2c40cb8127001a 0x32119c07f0006)) (q (w 0x140c4be400d832e 0x65c6288cd084ef 0xa460cb8318851b 0x26da185c197124d) (w 0x65c0084311832e 0x1e0cb80068023 0xeda18ac19718a1 0x65c3a84319832e))))))) (q (q (q (q (q (q (w 0xc0e0cb8302864b 0x1fca199c1971875 0x65c5274341832e 0xd2e0cb8bdc8687) (w 0x1b121a8c19718f5 0x65c6404381832e 0xe660cb8a84870f 0x1d021cec1970e7d)) (q (w 0x65c31743a1832e 0xede0cb89b28747 0x262a1e1c1971b79 0x65c73243cf832e) (w 0xf7e0cb843287bb 0x2542044c1970111 0x65c0164405832e 0x10260cb8e56805b))) (q (q (w 0x224a205c19710a1 0x65c13a4415832e 0x53e0cb814e84eb 0x19da20dc1970955) (w 0x65c6be4421832e 0x10960cb84428847 0x236215fc197057d 0x65c0b54427832e)) (q (w 0x10ce0cb844c82d7 0x1392221c1970aa1 0x65c145444d832e 0x3360cb80cc8517) (w 0xaca235c19711bd 0x65c14342b3832e 0x1ce0cb8072850f 0x45a023c197008d)))) (q (q (q (w 0x17e43964117832e 0x1ac41ed8e04832f 0xf6e4d58d531a0e 0x225a237ca910e91) (w 0x11c617c82f5105a 0x11c4239c1e10f01 0x3732238c0230ab6 0x255a062c1df018a)) (q (w 0x156c27d8bbd1aea 0xbc4286841488eb 0x105641184711132 0xaa430d818d18b5) (w 0x73c15080cc88e3 0x33612782dd0236 0x121617b82f91499 0x1bbc14883e70885))) (q (q (w 0x58e201816317fa 0x1e021f3c06f0909 0xe442708443906e 0x1b4c4a1838f098a) (w 0xbcc04f8cf50dc6 0x225444482f905ea 0x15642158559082a 0x110a242c3e70857)) (q (w 0x21640d182790af2 0x10ac2568559090a 0x15ec13c4443882a 0x15641f388590346) (w 0x110c20a842b095a 0x350c26542799046 0xbe4179860f1502 0xe3c251851287cf))))) (q (q (q (q (w 0x2a04369871b098a 0xbd4179860f0c32 0x226420a889505f2 0x9e6411855d04f2) (w 0xbdc17a82f30bed 0x10560978906871f 0x1652215c2f505e6 0xbcc483406f80de)) (q (w 0x1b5413c889d05ea 0xdfc1f842798c2a 0xc621bfc2f705e6 0x10ac44e431988f2) (w 0x1e0459b882287e3 0x2482215c04107e2 0x1e9c1c8825d0a42 0x1aa42e988a50802))) (q (q (w 0x129418a83250616 0x15640b1814706ae 0x6c17882f505e6 0x21c41f8842b0756) (w 0x119c13c883f00fe 0x1e042048052828f 0x157c00c837306f2 0x2bc3a4841306c2)) (q (w 0x10ac13c883f05de 0x6c1d5846707e2 0xdcc5b84053828e 0x24cc1b084130ef2) (w 0x81c05683af094a 0x119c0a380530d52 0x6c1f88279107e 0x2622029c42b0756)))) (q (q (q (w 0x24cc42c87cb056e 0x2b404480f701de 0xbc400282070d02 0x9e441f807f10e2) (w 0x51e22c801b07e2 0x17641cc847f01f5 0x1aa454180af073a 0xeac00d8279107e)) (q (w 0x14c0a380530856 0x14c1bf888880a7 0x3ee22f8cea80a7 0x14c446838f1111) (w 0x14c00d876c80a7 0x234c622831480a7 0x14c1f841478932 0x58e0c2842280a7))) (q (q (w 0x14c17b82f900dd 0x184423983e680a7 0x105444e406f912a 0x1be17a82f300de) (w 0x183c0f58a8112d9 0x1bc411418580a6 0x91c012885880df 0x21c435883a70502)) (q (w 0x2a04265815100a6 0x9e441f807f0c1e 0x14e44a82f305f2 0x15840cc88971131) (w 0x73c41181cb0386 0x54431588a500a6 0x2a0444484cb015e 0xbcc3078643023e)))))) (q (q (q (q (q (w 0x20fc17b82f905ea 0x244037889504f2 0xbe41798895030a 0xb72029c279107e) (w 0x1e02037c6b51442 0xbcc483889d1706 0x59c2b1812f05ea 0x9e441f882300a6)) (q (w 0x18da08fc49700a7 0x14c408f812301ca 0x256c3f788790f4a 0x205a097c0530316) (w 0x2a3c44b41858516 0xd40a342798a1e 0xf94241860c828f 0x57e0af8006856f))) (q (q (w 0x345a177c01b0925 0x313a178c123122a 0xbce26285950636 0x114217ac0c310d1) (w 0xa4217bc3bf02d2 0x310401142f9877e 0x1584279814e86e7 0xdfe4c98122829f)) (q (w 0xe3e04882431b9d 0x9ac0b085f309b9 0xe3a0b0c4ff0c22 0x6c6e7826b139e) (w 0xe6634c805e871f 0x2b921f2c24d1c4d 0xf9e029845d08b6 0x12fa1d0c3a111f5)))) (q (q (q (w 0x16b475243f189d2 0x11c2c144158b56 0x4f474e88048857 0xcb44da4443826e) (w 0x27c3bd816713ce 0x38401186430122 0x5c4683445d8922 0x1fc3bf82a702e3)) (q (w 0x1e341918b190ef6 0x1dcc3be80d908ba 0x10ca22ec49101c2 0x9ea219c4c903ce) (w 0x3640b8427b8256 0xdd43b74473854e 0xdd615380d90d62 0xe5423cce2d0a35))) (q (q (w 0x120e02982110b7e 0x23c01784911182 0x121646688051096 0x9ac5ac81890049) (w 0x8b44d78122892f 0x128e22c844e845b 0x20ca255c8251065 0x4ac36e44b99a1a)) (q (w 0x37545bb8e1711f6 0x12ee20e88f9118a 0x1bca25eca0b1d45 0x341a268c0f701f2) (w 0x91226ac88109b2 0x1dc038823f02c6 0x6bc0bd8a2880ef 0x1dbc26a827103e6))))) (q (q (q (q (w 0x21a446a880d0e76 0x23e20b1c05309b2 0x54c62f8251025a 0x22d431484910c62) (w 0xaac37387b716ba 0x1cec31f863b055e 0x16c0fb86150c1e 0x1c406b88d5101a)) (q (w 0x1f6c07b886900f2 0x1dc42788e701de 0x1c410d407980a6 0x54e0a688b4825b) (w 0x1dc42780d7025a 0x1e625c807780f2 0xdd404f823d109d 0x1e424888b50c86))) (q (q (w 0x3bc43487db00ee 0x224203bc0d701ee 0x94c3f840798186 0x3be22c841911f2) (w 0xf2c03b88ff08a1 0xaae04f872a84e3 0xd34295851911dd 0x1c6c2cb845908aa)) (q (w 0x127c2fc86190eb2 0x7242de88fb0332 0x1dc36782a107fe 0x2c21a83cd0b4e) (w 0xabe1e58013000a 0xd34295889711dd 0x664157875508aa 0x72436783cd093e)))) (q (q (q (w 0x4c002843507fe 0x7261e580770016 0x3a8a157c3890de1 0xc3419780231342) (w 0x16fc22c845506c2 0x124403b800b000a 0xf2c13883ff0e92 0x168c2f685ca865f)) (q (w 0x1464289831306ca 0x16c005834d06c2 0xd8602986190e36 0xcbc1b084a308a9) (w 0x724434807711de 0x17e437a83cd093e 0x213a197c3cb07fe 0x179c04882470476))) (q (q (w 0x22d447c8f0b0bfe 0x165a11dc615164a 0x1a2c70083171556 0xe5435187110e26) (w 0x16f447d835b0726 0x132c0a8823b0b9a 0x143c20188e71d8e 0x18643ac8943065e)) (q (w 0xf3424f85a70bf2 0x2354406805b07fe 0x124445a83cb085a 0x239a11dc05304e2) (w 0x8c40a88c991106 0x22d404f860f0c76 0x12443088441062f 0x213c00281eb04e2))))))))) (q (q (q (q (q (q (q (q (w 0xcb2197c23b040e 0x54444188e709fe 0x18ec12382310bc6 0x7ac197860f0baa) (w 0x8ec103884f013e 0xcb61388491116a 0x2c0c0118a1f0fb5 0x175431f87b70aee)) (q (w 0x213c04f86150bb6 0xc5c47c8491116a 0x7ac103884f065a 0x124430880050476) (w 0x7260e4886904e2 0x8ee3ed89f511f5 0x8342488b3d0072 0x91c2bb82530f6e))) (q (q (w 0x175447c82230392 0x124445a809f03d6 0x22d404f85d484e3 0x13fc75143178922) (w 0x22d404f888311ce 0x91c2f182710922 0xc5e0f58271062e 0x25c08cc1191145)) (q (w 0xcbe45a87b7065b 0xcbc0118dbb1d45 0x2fcc2488317109e 0xc5e002800b0026) (w 0x2dea106c20d0391 0x1bd403f845108b2 0xc5c03d80770bf2 0xd2c252435b841a)))) (q (q (q (w 0x14005801317e6 0x1ee21a5c07700f6 0x18d46f643618aee 0x14c04f8b8f0462) (w 0x32e468a883286cb 0xc5c03b807b0016 0x2c1018078862f 0x58e52b816280f3)) (q (w 0x80e47c86f70951 0x2bfc39b80df11cd 0x32e4173804304e2 0x20cc59f88ef0872) (w 0x7ac03d83170b4e 0x2c403884f0392 0xa6c00280770026 0x27c08c40df80ee))) (q (q (w 0x1244220c8b504e3 0x30c412884f1972 0x30e03b800b0046 0x1e4222ac0770955) (w 0x3b1c751802302ba 0x1e4427809f07ee 0xf1c45a83a908aa 0x1dc30a8b250186)) (q (w 0x8c0c2879080f3 0xc5c14786b308a2 0x1dc06f807900f6 0x36ec17340798392) (w 0x4c5f9832f0046 0xd2c1ad80050016 0x23ba03dc079041a 0x270401b40c38942))))) (q (q (q (q (w 0x213c0518833136a 0x1ec002832f0882 0x36a419e88fa81bf 0x1fc440816319c2) (w 0xf1c03d807700b6 0x7242fc86ab01be 0x8a0aec07910d2 0x1e44123812905c6)) (q (w 0x37942ea88e30fb6 0x185431f87b7012a 0x2ac2106c84f03ee 0x1cec3c880230542) (w 0xcc0438a5702c6 0x57442781f7041a 0x1e4434807700b6 0x37c1e3807b0392))) (q (q (w 0x80c25184f48067 0x2204123826d11f2 0x2c009807f0e12 0xcc248832f00f6) (w 0x7242fc874b0dea 0x1dc138884e80ef 0xce0198491116a 0x113a03bc9870759)) (q (w 0x134c309407b92c2 0xa8415483a0810f 0xaa4392886881bf 0x220400980050542) (w 0x3b46b0415d80fe 0x3b60058013000a 0x58e1a98b811ae1 0x1f9437284cf0e3d)))) (q (q (q (w 0x23ec0ae82bc8393 0x8fa0aec07f1102 0x80e13480a3040e 0x1edc45a80970cb1) (w 0x42404384d8841b 0x47c36d83bb07b2 0x19642f287010cae 0x8341f6801b00f6)) (q (w 0x203402d87db12c2 0x1edc03f8033118a 0x37cc144407b8406 0x179438083d70c82) (w 0x57422f86cb1212 0x21c43485bd11f6 0xcc462805b0b9a 0x6c1e482070446))) (q (q (w 0x200c07d88fa810f 0xf2405680871de6 0x81c01988c50036 0x21e101807f1102) (w 0x2c14257833707cd 0x235447c825d0952 0x1b2c227865d123e 0x22d456689130dea)) (q (w 0x36dc0e4824081f7 0x3ec2de86e500ea 0x23ec07688690d3a 0x244c35586f50d96) (w 0x1ec04388b5159a 0x81c44082030f6e 0x1d601988c500fe 0x1ee03a8153109d)))))) (q (q (q (q (q (w 0x1b2c10b833907cd 0x1bd425484af089e 0x8b432e8913123e 0x11e2043c1230bbe) (w 0xce440040ed80a6 0x2354406844701da 0x23e404381c5118a 0x213c46a8033118a)) (q (w 0xe0c18540fb80ea 0x294093840d00d6 0xb2c30587b7167a 0x23ec123857704a6) (w 0x11644b0845f01f6 0x231400580130b7e 0xf2400d884f0066 0x1ae03a88f900f6))) (q (q (w 0x220207dc0a50819 0x42c15082cb105e 0x113c365845911f6 0x196448987db0dea) (w 0x3ea084c0950246 0x1ac08487b7083a 0x213c03d801b0792 0x1ae01988c500ea)) (q (w 0x18d2000c0530001 0x14c31b407580a6 0x3ee02986b680f7 0x271a084c0530609) (w 0x14c361415380a6 0x716029866882bb 0x18b20e4c0530c51 0x14c55c420380a6)))) (q (q (q (w 0x8360298830840f 0x202a10bc0530cf1 0x14c704422d80a6 0x9a60298e2c8483) (w 0x39d2171c0531c99 0x14c10042e780a6 0x3ae02980ea8403 0x168a182c0530851)) (q (w 0x14c2aa431780a6 0x176029805c866f 0x61a19cc0530b71 0x14c298418780a6) (w 0xd2e0298e90867b 0x146a0f6c05303d9 0x14c065435b80a6 0x17c299846e80a7))) (q (q (w 0x9343db841d083e 0x178c0c48705109e 0x1c0435a8d17048e 0x2b041778881089e) (w 0xb2475182c712c2 0x42a02fc4990542 0x10b447d805f11fe 0xd44504405f96ee)) (q (w 0xcac0a180230ac6 0x2df2065c89f0412 0xff432c88c506b2 0x42e048889f0616) (w 0x134402080cb053d 0x190a065c3ab0692 0x42c06581439cd6 0x2c11980b10fb6))))) (q (q (q (q (w 0x32e048807f0036 0xcc035834f1cd5 0x227c379843500e2 0xa7a065c0cb00d7) (w 0x2440a184d10082 0x42e035800b0466 0x1ac00582330285 0x5a4247400b8122)) (q (w 0x1042288acb183e 0x82411983ab09a2 0x32c085806b0016 0x13441ce400b8036) (w 0x39ac4b085e480d7 0x25842df40cb918a 0x2c03581e90217 0xb1418380228287))) (q (q (w 0x50c3db84370fb6 0x18fc462884f113e 0x1fc005806b0c2a 0x50c078810a8287) (w 0x2f42005c00b00d6 0x4ac2e4846706f6 0x1bb444f830b0f22 0x6c1d584130032)) (q (w 0x182424e8ef281e3 0x23ec22c82c70606 0x6c44f892d089e 0x1bd400586ed0756) (w 0x3c43db86e71226 0x144005807f109e 0x1400187db01fa 0x21a028c0d70016)))) (q (q (q (w 0x235402f88f904a6 0x21e3db807f109e 0x231425e87b7012a 0x1fc427805101ea) (w 0x12f4065405181ae 0x2a425d840d0752 0x1752065c00b0036 0x21c735834f03d6)) (q (w 0x17c47c8253012a 0x1fc42787b7118a 0x3092043c0cb00a2 0x169c38083cd0d2a) (w 0x23e412980ef089e 0x11641c0828d0f6e 0x114456580910152 0xeac3768457073a))) (q (q (w 0x2c0028051010e 0x6c44f807f109e 0x256c327805c8017 0x113c51987010d6a) (w 0x1164146884f0f6e 0x2b2c04880af0152 0x203446a839d08a2 0xcc1d5801b113e)) (q (w 0x2fc083844e80a3 0x1974489864b0dea 0x93404a882f0dce 0x8140578244810f) (w 0x1546ec8022817f 0xa1c1a1879106f2 0x15dc3e188fb08fa 0x1edc3fb88af0616))))))) (q (q (q (q (q (q (w 0x35c07a87db010e 0x2c440889f00a2 0x2a0c05f884f0dda 0x1d52005c01b0756) (w 0x208463f808512fa 0x1e44011830708d6 0x1cf4020886b0162 0x134403586f308a2)) (q (w 0xeac00d889f0016 0xe2429a400b8066 0x16fc1ca835b0392 0x23e440688d51baa) (w 0x2e00588c500be 0x294200dc49111b5 0x124417b40418922 0x215c0db883c80a3))) (q (q (w 0x221c1ba87e080ab 0x391c615405f80fe 0x8444d483950726 0x17c082860f0b7e) (w 0x124407088e1085a 0xd04384405f84fa 0x1e5c47d8e0b005a 0x9b401188a9072e)) (q (w 0x17e437a8a7e80d7 0x21e04b8882810b 0x1f84042806b0f7a 0x38403f888706ea) (w 0xfd2035c27d0922 0x240430b89ad0716 0x1ef2042c391012e 0x2c613e80e1065a)))) (q (q (q (w 0x12444fc81610785 0x1ac47640bf8046 0x4fc01e895c80d7 0x9b44af8025142e) (w 0x2fc035403d8046 0xf6454803d10de 0x124445d827110a9 0x2fe44188ec80d7)) (q (w 0x23b4065c09f1105 0x59c02c802481df 0x22ec04b8611017e 0x1ef4058886f0046) (w 0xf6248806b007a 0x3534380816700dd 0x1fc443867f088e 0xe5c04282f480b3))) (q (q (w 0x1ef4058825d00b2 0x221c48088bb0c22 0xd0411f405980fe 0x8c02c8dbb048e) (w 0x2ec2035c491007a 0x1ac4af886f0146 0x1384257824700be 0xe443cb81e10b06)) (q (w 0x22a437a874b0296 0x8c02c89010c22 0x23b43e688fb007a 0x1e5a02cc5f90922) (w 0x6d44f8405f9706 0x341c1d38395043e 0x1ae10885ff1002 0x23ec02c816700bd))))) (q (q (q (q (w 0x16630880230f9a 0x2154127881900d5 0x130402c803d1202 0x270c168405f8ace) (w 0x1e5c608812b17f6 0x5442b4406b818a 0x1e5c2c184e10e2e 0x1ac3de82110722)) (q (w 0x184402f888703be 0x124401e89011176 0x23ea01ec05910aa 0x8c01e805f8f9a) (w 0x15a40ad8582807b 0x250c47d802303c2 0x1b8c3cb8391072e 0x23b46a68f0b0b4a))) (q (q (w 0x16442a809f007a 0xf630884911176 0x54a02cc3ab08a1 0x1d242e7406b8392) (w 0x144c0d98216810b 0x34da058c3531ae2 0xdb403340bf85da 0x2d7422385bf066a)) (q (w 0xfcc31f85f90dea 0x19e30a8b250132 0x26668b8a310511 0x16dc04181f10441) (w 0x71433182a304ae 0x20e0aa86710406 0xa8c062c2690c61 0x3c640688d510d2)))) (q (q (q (w 0x3f639d82270c85 0xa944a187390449 0x186430783a70942 0x23bc06a8be30d62) (w 0x2742083c80d11aa 0x7dc39d831d054a 0xcda085c2490496 0xc743558695091a)) (q (w 0x239c08385f90316 0x21a20a1c80d11aa 0x48a0adc263036e 0x98c05a880d04d2) (w 0x2d646a880d0c62 0x18c20b4c1c906b5 0x35ec03e41c58392 0x7a629c853c80fb))) (q (q (w 0x3a2426f81890845 0x5040a281bf05f6 0x1c8c0f486f2837f 0x1ffc01181150aba) (w 0x292a0f4c61114e2 0x1d2c01a85050072 0x154c2fc84e30c16 0xc2408a8d3d0de6)) (q (w 0x29c41e285a7051e 0x22a443d88a70c22 0x1fa41ff829503d2 0x6640df86cd0cda) (w 0x8c0a0814505fe 0x223c0e389a283d3 0x185444b898706a6 0x157439186f30942)))))) (q (q (q (q (q (w 0x6640f48023022a 0x18440df86cd0282 0x7a42b081ac83d3 0x1ec19e41ad8046) (w 0x39c30e81fb03d3 0x392c44d81a30fda 0x4d40cc86190e36 0x1b3401181410d82)) (q (w 0x7a20d1c7ff037e 0x45439183530a6a 0x50401186c1026a 0x120c0ff41158ffe) (w 0x18410a80010d0a 0x39c408861d0ede 0x4d40cc81150fda 0x4560d187ff0d82))) (q (q (w 0x2d744208e3b0785 0x18fc01181ad0282 0x48444141358c2a 0x5043c181350347) (w 0x268a09ac1bf0d9a 0x4d44c2849111fe 0x40208ac141022a 0x213a080c9a30902)) (q (w 0x1bd44a441358c8a 0xd9c26185908283 0x6b60f782490456 0x3b20dfc26b1c15) (w 0x20644708987162e 0x261c22741ef88be 0x116427a41f188c2 0x974110cdd303ff)))) (q (q (q (w 0x190c072807a844f 0x1f9c423833d023e 0x1e243ba81e88467 0x9140ee8ecc848b) (w 0x934321812f01ca 0x2ec0118233012a 0x3b3c7604287848e 0xa1c42281e50f0e)) (q (w 0x1b22143c2470176 0x33940e5871d021a 0x1e1c46481dd070e 0xf8c12981e50046) (w 0x18fc05d8557108a 0x7a2086c2470c2a 0x190c3e987bf01ca 0x4341198095086e))) (q (q (w 0x185431f8611050e 0x9140ee812e821b 0x5440fc81cb00de 0x8c04a822f0baa) (w 0x62c34a80bb0466 0x1bc0ee8876825f 0x8c3c381510396 0x4bc2ab8845045e)) (q (w 0x1a5405d8611021a 0x22f402e410d8316 0x4be03f88770ffa 0x91c3c38e3b07b9) (w 0x192430a863f025e 0x8c30885f90d56 0x4be24882ef021a 0x23020f4c0251c19))))) (q (q (q (q (w 0x66429b88c311ca 0x2cdc2c08ccf02ce 0xe44465856903c2 0x25242238187118a) (w 0x1e1c011811f117a 0x1bd430887fd025e 0x1244177810d0bf2 0x190c07281c8821b)) (q (w 0xe2c262411f823e 0x1e2446e8433119a 0x12cc258876911aa 0x183c54085f90e96) (w 0xedc406412f8722 0x54c08f84d71032 0xe441ca812f067a 0x16fc4a4844708b6))) (q (q (w 0x1c6c086848916ee 0x4362fc86190dea 0x99208fc6111c69 0x1e52097cec304d6) (w 0x24c03a41f983c2 0xbbc0b381e88127 0x8be01181e98922 0x7a6011826d03d1)) (q (w 0x7a4117826b0f61 0x72439041e9821a 0xd4c25081630a6a 0x1e6c3db816b0f6a) (w 0x1ef43d686190e36 0x1224117cb770f9a 0x1eb43d985f90dea 0xc2119c4ad0c22)))) (q (q (q (w 0x107419f840f16d2 0x2ac136895f12fa 0xbbc0f482330046 0xe8a018c10d0922) (w 0x215a055c4650156 0x1eb20f4c87701ce 0x8be3d984ad045e 0x25ac3db8f110ee1)) (q (w 0x1e9424882ef0466 0xc405587bb00fe 0x2002018c023021a 0x3540e7858309c2) (w 0x8ba055c391049e 0x17e437a84890992 0xe5c3db83910f5a 0x1e940558f0d0f76))) (q (q (w 0x36c3d187990a46 0x1edc3d687a101ce 0xa12055c771072e 0xe54055864301da) (w 0x1854375879b0f5e 0x184410887ad0f42 0x9d4023897c8157 0x11e3088023030a)) (q (w 0x28648d82030141 0x213c30886510b05 0x23c40cc857881b7 0x214c1c28855199e) (w 0x14dc2c1884501b6 0xbbc01181e10b02 0xe44308877b0922 0xc41088397109e)))))))) (q (q (q (q (q (q (w 0x19f433781ac81b7 0xecc0ea8801082a 0x15dc08d80d5036a 0x3a8c0b98a2d1102) (w 0x23e470b88d5101a 0x62c34a85f90d56 0x10aa076c60f0e72 0x6161c8861103b6)) (q (w 0xe1c0d6c1e10f15 0x8c30880ed030a 0x2ac1cb8393072a 0x36c108810d0062) (w 0x8a06dc49105de 0x36c20e8e99035a 0xbbc08680310156 0x3afc2bc40ed8922))) (q (q (w 0x3a6407685810b06 0x8441c880230c22 0xc405580db083a 0x3b624882ef021a) (w 0x36c07680471c2d 0x84408680310156 0xeca018c49105de 0x25d415182a502ea)) (q (w 0xe1a023c11b01aa 0x78c3f040ab8c22 0x104400c819481b7 0xf7a00cc03101a6) (w 0xccc17440d386b2 0x276c561829081db 0x2cdc011410d8062 0x65631c815c830b)))) (q (q (q (w 0x91c4be87cd0f6d 0x6d62a785d6835b 0x20420eac2510a09 0x1f3447741e38906) (w 0x8ce13d8022845f 0x75e13781d705c9 0x36e2122c0d70e55 0x23ba129c78f145a)) (q (w 0x1002132c7cd1a7a 0x19c2f3426f8756 0x202413284911166 0x1ed403f884d11a2) (w 0x2e843c7406784a6 0x23d423087d90596 0x19c4618b770b7e 0xc424940678046))) (q (q (w 0x1bac04883ac84a7 0x9d644188c084cb 0x16fc12e81ff1175 0x22e4455887516ee) (w 0x88445d41ff8062 0x22e443a825d15a6 0xf2142c07f0062 0xcb414242878442)) (q (w 0xa366e78118850b 0xc4142828f805e 0x7fe03f81fe850b 0x232443b825d00b9) (w 0x18fc35587fd117a 0x18542fc84310c9a 0x7fe0ff807f012e 0x18440b381f90395))))) (q (q (q (q (w 0x22e404b888311d6 0x72e06880230062 0x1f3c07a8c311a0d 0x7fc113803d0f86) (w 0x97414280e1040a 0x72c018807f10ea 0x17fc2f88d0683f3 0x21f2113c25d0b7e)) (q (w 0x89c1434087810e 0x8f4043422784ba 0x1fc0e581f9044e 0x464017408783fe) (w 0x21c018828e8397 0x53e0a78022810f 0x8820fccb770f79 0x29bc35841ff848e))) (q (q (w 0xe5425f834b09c2 0x16fc6ea874b0722 0x2b4c308825b0bf2 0x1ebc2d487cd0f6e) (w 0xdba113c7bb0f36 0x1dc420485830312 0xe4422c8243047e 0x1edc0488dcf048e)) (q (w 0x46411082110b7e 0x1eac3dd86110f9a 0xe7a0c4c0870062 0x1e92029cbad00a6) (w 0x89a0c4c0870312 0x1e940c487bd010e 0xe2c51b4227810e 0x2c9423481090db2)))) (q (q (q (w 0x18542df8393072a 0x1eac3d78b770422 0x6243de82270062 0x4643d54109810e) (w 0x1fc01880871b9e 0x4bc3fd40878212 0x426018802f010e 0x1d5c192849702dd)) (q (w 0xe2c35d412f8bf6 0x54409788b30422 0x21c6b7815f004a 0x94c44580e1005e) (w 0x9625680311162 0x42401287cd1169 0x1b2c45d40258062 0x42630a89870062))) (q (q (w 0x1f3c0df83c30835 0x1f344fa8785065e 0x9445d81091156 0xc401780e11116) (w 0x172012c32d010e 0x794326863f0d56 0x21dc42286150bf2 0x8a02ec7fd117a)) (q (w 0x8fc0598d9b0d8e 0x8140438d6f02be 0x94018802f01c2 0x1b5c0a94025865a) (w 0x10bc2348395146e 0x16fc10889a90da6 0x1ec2059c60f0c32 0xc4012808702c2)))))) (q (q (q (q (q (w 0x9401887ab051a 0xe540228c2a8213 0x8444d486d3085e 0xc8c30786190b7e) (w 0x1ebc08487b3008b 0x9401887ab0f36 0x1ef20afc2ef025f 0xe4422c87b70566)) (q (w 0x16fc3e680b3071e 0x1ebc04388830422 0x943d583230f52 0x9421687b10062) (w 0x57c08487b3025e 0x47c2134161804a 0xe443db87bd0ee2 0x1d2410887cd0166))) (q (q (w 0x1ecc19187af010e 0x58401880250f56 0x4bc0af842d0212 0x21e50b8e62804b) (w 0x18440378247137e 0x243c0434109804a 0x73c1d38247137e 0x222c43a81671c86)) (q (w 0x94018802f01c2 0x30bc05180ce810f 0x1bc12389f9121e 0x59c01280310c22) (w 0x1be0c58023047a 0x1a4c14883d300d5 0x31c3bd803d1722 0x211c4208b170ace)))) (q (q (q (w 0xdb4429890b0fce 0x16fc04f809d08b2 0x130401181190422 0x124c2fc874b0dea) (w 0x8c043803100de 0x55c03a8672810f 0xc403781ca818f 0x13dc08b868c819f)) (q (w 0x27c41e890b14fe 0x21c0118611019e 0x1bc01785f90dea 0xb540c6406f8062) (w 0x1fe415f40879b6a 0x76c23a40cf804a 0xc4067802e822f 0x69c0908118819f))) (q (q (w 0x4be70b8210823f 0xe5c191842f040d 0x23540224157809e 0x2a0422187cd11ce) (w 0xb43c6415f8c1e 0x219436684730fae 0x202016c02510fa 0x58638181a101f2)) (q (w 0x8c15f80910231 0x1f9c0224167804a 0x5be04f8847013e 0x1bc0c4c119090a) (w 0x8e4084406f805e 0x33c15f800312ba 0xc444580e1004a 0x33e0c5803110ea))))) (q (q (q (w 0x183c54084430089 0x124c0b380ce808b 0x2312067c0310046 0x14e440880d00a6) (w 0xc7a084c39b0421 0x1ba0b3c11902de 0x11c2037c031019e 0x10c34d85f90d56)) (q (w 0x21543cf886e819f 0x77c055416f9196 0x45e03781170157 0x6360ee8a2d070d) (w 0x940d0c61108ba 0x108c64c41a780de 0x287c4678007800e 0x940188611024e))) (q (q (w 0x3c646d78d7a837f 0x94c0df81a70072 0x45e0378031022e 0x2ae1de80ab00dd) (w 0x1e0188611000d 0xe4003871d0351 0x94c0df80ab034e 0x45c03784390062)) (w 0x157 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,26910933010),(3,127008761438376),(5,1080982120619196528),(6,1376395),(8,1376403),(10,13087408262),(11,119309226369078),(12,576945348234175100076168495248),(13,986407080079573106),(14,986406528108871734),(15,11806479223652350386231),(17,174),(18,1826968),(20,792356586586802898517442912311),(21,1017933376915390550),(22,328070421540183112496870961670419683262566),(23,14362787926),(24,1827031),(25,131956093378672),(26,121510666362994),(27,9150666050929243381894),(28,139102583791803),(29,1958115),(30,138553432170620),(31,71032472414033342697488407),(32,986406529451647123),(33,416),(34,1035891143126843479),(35,53175407677989110053636523358566105122),(36,67103463626397585247453299),(37,9335029882482200567862),(38,8295815047059457006203898740146210),(39,23623245916),(40,1035948325248606362),(41,594277112398246252330416373847),(42,58035302350015978734583834),(44,8191345281056015335538),(46,65893541538460295594450966),(47,16913399932),(51,15705055338),(53,3689727158896883417106),(54,1004403333962997905),(55,14966849651),(57,8338914727845095194738),(58,27179368466),(59,106694455764897684624203802),(60,1080984319642722416),(61,27447803922),(62,130857655943336),(63,1581239),(64,74961887160650264221007992),(65,4649870087176116247950852350029505173521752098),(66,76171477274750968814780530),(67,52178486666293329288804682820804288534),(68,8080642278820318175346),(69,1135035763588563019),(70,777502511240898437642916806682),(71,1035927976699158551),(73,222653386530839),(76,6491148554827686996453195635974170),(80,708129208706739472801177206802),(85,127008559718515),(88,13355924648408021155858),(89,4612199483766530039878),(90,594277112176844758059879596072),(91,1004398935513636999),(92,1040454121214517393),(94,616567892599378012461369319538),(95,517972787999858726),(96,999899734335611001),(97,8855491060922825105507),(98,30225174866425209982042135),(99,459389154841870354),(100,8781650078820149354617),(101,6912925751),(102,96723400707168341942870071),(103,37783175091530655351660599),(104,16644964472),(105,67103463585864089290883211),(106,66524816007216),(109,9298276037809067155484),(110,292766415130648598),(111,41377089627486734568253672773764227131),(112,14362820694),(116,70730646814484620961644594),(117,3320675160739683721234),(118,581898015085775929732804878450),(119,1135033558256771127),(120,4868238852423336363898618708819991),(125,307039356319764441765379637276),(126,270248417060904986),(127,16107913306),(128,1139532766213857466),(129,108203325485551235583762470),(131,4868357695575536308215592518082608),(132,925769),(133,284758249259498832057036365850),(134,968390482211733654),(136,856725237389530740534217719834),(137,131954280898624),(138,94018043199622),(140,712726),(141,1441218405574606903),(142,8670956121169920614514),(143,12214992983),(150,1035946122198278258),(151,1966224),(152,131953878245434),(153,623996742056138868812214173756),(154,8855274924974552252467),(159,873790146729820294),(160,3375217),(161,39881586526881909498945701433584222234),(162,124804368777350),(163,76473745654661374050582642),(164,14905419600110310195234),(165,23623311440),(166,5838921754),(167,1925307),(169,1747451636638908488),(170,161631833489447),(171,58492969225599454308442043683412041762),(173,72543592795026647973068855),(174,1837523629186318408),(175,131956831314007),(176,614087780800692631159679533176),(177,901329760961728956335557140556),(179,1080990366620868695),(180,3689767699539866959890),(181,9335137999664885547226),(182,119858982264886),(183,86447494243346121168486487),(184,824194469963718682),(188,9335124487216131956941),(190,67103500542408130997485714),(192,824243948322521147),(193,1540357528612429906),(194,16174629009),(195,224323995410532),(196,1035950522056466519),(197,432),(198,1071962825931563153),(199,911198831170329078187952701488),(200,96768767647783),(201,119859250954267),(202,247613398103517349159771635746),(203,369),(206,163831125213227),(207,100065222516759),(208,67405694986716855682695321),(209,6912925723),(210,66528037314615),(213,7932937721842857205875),(214,9187559540175703318552),(218,9335174026811630264434),(219,517946946456313882),(222,5030631862445897198256961233477747),(224,9150449853955188408377),(226,3689583026114474033170),(227,23624130673),(228,26105626642),(229,14362787862),(230,131953946189936),(234,13872496542763148828713),(235,7121289985400442716313),(241,450409994475986978),(244,981890284365807643),(246,777456570030584209828701618216),(247,129666591857668816911130647),(248,28790448157),(250,3408064),(252,138548666392600),(254,11289668611578937106450),(255,139100637044801),(256,513442246847520795),(257,26374062098),(258,102816619585650),(260,102816350888050),(261,102266796662930),(262,224854087581723),(263,100067571810419),(264,80),(267,31888790347794),(269,1035946121862733938),(270,106115422724241),(272,139096341618744),(274,276899572657911084732245871725231149004965029429477410),(278,299613227610234533879222730786),(279,16108044394),(281,136902150922385),(282,981886985562406939),(283,623994323982949520452337795132),(285,138554572505200),(288,1837537374155546696),(290,999919519638183958),(297,1827034),(300,72544146395566073649102998),(303,2028399433919380983149711151349784),(304,614054529363309102598229131288),(305,1080983769819512859),(306,104881066652667023689203735),(307,1558304301049856059),(308,213858702868503),(311,623996741539576006402936725618),(312,712759),(314,1035947767103152150),(315,9187564034427402395801),(316,69520318695538267999698986),(317,1121502421832638609),(325,122607426199697),(328,116561924391106),(331,1099002566376079474),(341,999919524134969399),(343,753739),(347,9335115470120399896733),(350,9298239962829606625341),(352,2515266397298923014271456770277404),(359,1630361895557537869),(363,62129386946608),(364,1612345298024603689),(365,175926223011888),(366,175926222979120),(367,277331515939561726011110653986),(368,9150666053128802877545),(369,213858971303963),(371,1837523629790265373),(376,292766964886224918),(377,61484056442545548688442607980019204146),(380,8080642294216836841666),(385,76473745555581632492617842),(386,4575337528514627559524),(389,977399330331181209),(392,1139532216458084546),(394,1121515618656944322),(395,307042983687595652806087106578),(396,5132066196407619976145230966096066),(398,517946396431958042),(399,16108011622),(403,8486340029207381065789),(408,126457260597382),(409,995415927595483293),(411,30225543832837929147105314),(412,3689641581156973805602),(413,8634112156672665083962),(414,27381235803),(416,1466536),(417,76472749431397803013767362),(418,7505387883296789250697935456788507),(419,8634112154473641828406),(421,309515236398254127075517857826),(426,4612203994514123972650),(431,886437612163876186140134916160),(432,76171477301751673844031600),(433,563016481593196636),(434,767558188647140692636528295954),(436,1630361895557636173),(441,1071963373741097094),(442,122599909056541),(446,1666451723256750181),(447,270248416054034454),(460,76473745587107379774406770),(462,986406526230118514),(466,6863013050369096867955),(467,4362534960),(469,120410953375858),(471,1017933924591100018),(473,33853612532238480413360162),(476,12470404365078758055954),(477,12470512451469814947858),(480,1121522765482598514),(481,1401000),(485,120410684416114),(487,138555109474418),(488,96723363809152957745594416),(493,2535598340524442599377112110956578),(494,12349530280),(496,4612231017211802509372),(498,562985691509088281),(500,104581381609640745281486940),(504,1693419988130259017),(508,86447494243346119155220567),(509,6863017558368448749683),(511,124258908258418),(512,623996741539576004203577925746),(513,129208120270962),(514,130854300278950),(515,6863013050369298194547),(517,69823546729544850863652978),(523,9335020892325443477618),(528,106115489947808),(530,76472712537912401219207283),(531,1139547610090373234),(541,1558296054712639514),(543,8855301913037278863424),(546,15772115115),(550,616563963184649408843139489906),(551,2883676),(563,990912328974811250),(577,450409994207379479),(579,76473745587105728426328178),(580,23623065677),(581,109412398879118454434881627),(582,792375319292005981896594251817),(586,66499000721085074328666226),(588,139104933027954),(589,23623073872),(594,1035948325248360595),(595,194621209395299),(598,15436898419),(599,206716307046456),(607,206716307144808),(619,199027308847139),(620,8855301948774091194429),(634,1139531660124495928),(642,1693419988130267192),(643,544999334170435633),(644,1657386792527724592),(655,1958123),(659,1441220608355999797),(660,986394433817034909),(666,6107512851),(674,138550948094010),(675,123616834470152191827386402),(676,13429788193594314162220),(681,131957302051020),(683,981884784526180375),(687,1017933926738837618),(690,1004420377198420115),(692,132502896558225),(696,1657386792527921232),(697,1657386792527921200),(698,1711436585663037500),(699,9150666030035837517881),(706,916146359274931756155043266610),(707,116010692010099),(708,13208413748962376736809),(710,896373164769245056595105497114),(711,8389533725),(713,7505041265227561212034497792335922),(716,136905641074802),(717,896338109720888330699430953002),(718,986406529451376754),(727,11585073224685896048666),(729,481941791085092944),(730,9150638968851158327395),(733,13724936101522781741108),(735,92),(736,1017928977057505394),(739,9335169525961721348211),(746,30790016974870),(751,5368922134),(752,616567892931446430686386995394),(755,5839044663),(757,9335169523761758765171),(759,842273745968218226),(764,413),(775,420),(778,428),(780,424),(781,1441220604597854264),(782,32438948806682),(784,76171182126845784897822768),(786,921139219441970303187357696050),(787,1139547609620979900),(789,1035949972367917177),(792,14315123789751604543522),(793,2312442301262406305528384630046738),(796,15089887040847405711394),(797,3449143),(799,3514655),(800,3547451),(801,213014),(803,202317723664432),(809,986407080079966322),(810,66528037625912),(818,67103500542410331765948531),(822,56524034345510701504708722),(826,3186987),(829,224854020554795),(833,282280554095039643588122443794),(835,1135043460169924701),(836,3350835),(840,50582903799830),(842,3547447),(843,9298276032309361516649),(845,3416379),(848,6899902034917157068915),(851,2515266397298923009767857142906908),(854,8389263389),(855,559615093345517799776568885302),(856,4362567728),(858,3547457),(861,517972787932479526),(862,3318109),(869,23623344219),(870,1035908187906162790),(874,3514703),(879,63779392733266),(882,1139547610090455154),(883,157233853972505),(884,481935743770910742),(885,3514715),(886,986407080079450226),(888,753744),(889,1080944184179867760),(891,9298239943588489093232),(893,1414190210337841178),(895,569519521498012310903213572211),(897,1116972981198831736),(901,6973711533054328791094),(903,13872514559911175979064),(908,3416427),(909,3481963),(917,999919524134969366),(919,1116998272919207993),(920,68727060914224),(921,16913400026),(922,1058470171944280203),(924,3449203),(925,32989308665882),(930,12215189558),(932,15705358563),(937,13872496542763753201720),(942,8389353552),(943,102266997989527),(947,517972787932512298),(948,25233924197),(949,6107537434),(951,32989308600346),(955,9150404801458388541468),(956,1067475172176052429),(969,193530959200400),(974,846779546498056307),(992,9187577558973267247304),(993,68723839270941),(998,113),(1006,193530959708304),(1009,7505115550093174195750185911320626),(1012,819735405792378934),(1018,1441187618846343197),(1019,999917328266371207),(1032,6107389974),(1037,16912810108),(1045,9335038907827223019674),(1052,14020966716625669070901),(1070,11878801464),(1073,107214867447922),(1077,842273747041992818),(1081,579423041849184339849221587059),(1085,1139547610090717298),(1089,6912925718),(1099,58830449360938),(1104,745501),(1110,6899902032168378056819),(1111,9187464955233519591538),(1119,16912711824),(1123,14020088509751536082989),(1127,869290946692645017),(1129,139104932790386),(1138,517973337956999210),(1140,8486484121854327742506),(1147,1558361476728315963),(1153,579425458704555253046377447483),(1154,16107651130),(1157,16107618358),(1158,196819561537571),(1161,3383583),(1164,623996742093050394455605379240),(1166,10552654622728702066710),(1174,23623344157),(1175,1693419988130340967),(1176,1035947773545725979),(1185,3481959),(1197,3547423),(1198,986391134678147211),(1199,828762948495417479),(1204,8486502191785355919560),(1208,226507516149825),(1210,11437526296992653131814),(1211,14020088512500382261301),(1214,1121523864993988761),(1217,203417369329699),(1219,3514721),(1227,707150362641645626),(1228,1134987379708313724),(1233,122060556427459),(1246,9150621010532909899910),(1248,1121496924475826326),(1256,3911160132179417456680),(1273,138555109884024),(1280,13208413754460270542886),(1284,1071959527463968907),(1285,869297543762387097),(1287,1035930179346415643),(1303,9150639008432972570679),(1310,1071985919098314891),(1323,1080966175620202523),(1329,11585073225236054728730),(1333,562985691509047338),(1334,1540294300586926150),(1341,14020088508102268911676),(1344,3449191),(1349,30226503189645946920697890),(1351,8634112159971199967296),(1363,986394433816969373),(1364,1139540462862344349),(1367,1121530462131003561),(1373,16175128798),(1377,999917328870744214),(1381,999919527894032538),(1382,157236001456153),(1384,104580938887782971285930043),(1385,68727597850680),(1393,1441220604597829661),(1414,213858904277035),(1416,1657386792527913033),(1418,202317723697256),(1419,23623311433),(1423,3689610052110553276456),(1426,3514711),(1443,16175161566),(1454,157236001693722),(1456,13208413754460270772294),(1458,981890282352779328),(1459,981904030141407378),(1467,1024091),(1479,1396163716999209010),(1488,869298093920854161),(1503,103366643761299),(1505,307042983687456028022492430370),(1506,999917878962077719),(1508,1666466560019808338),(1510,13429788193594314154028),(1516,9335151511563212128460),(1519,157240565358647),(1521,68723839295536),(1528,114852565094406983399596124),(1538,8486502191235264069766),(1551,1139516821147566234),(1557,188023401275474),(1577,1121523865061171353),(1581,1441220604597854256),(1583,11437499272096421175334),(1604,12886278208),(1605,824256600088977543),(1628,8634076146023963771018),(1629,968374537145409671),(1631,8670987648018593210506),(1642,788223404620783751),(1648,9335052420824926757018),(1649,1139531114798727325),(1653,753729),(1657,1558304301117038618),(1663,139104060145757),(1667,4362567736),(1670,15503966383),(1673,96768768655403),(1674,15772401839),(1675,175926223011896),(1680,9187478466036227449016),(1683,1121502422637977753),(1685,131953609809974),(1688,102265051635847),(1694,16175055023),(1702,1135033558256771143),(1705,563012083009683516),(1710,30225137972937062562979874),(1717,16644374648),(1723,104580717454782197068726298),(1724,12550758539),(1725,1859752),(1730,1121502422705234089),(1735,8191345281055143190685),(1745,1058470170803429546),(1747,999919527893614667),(1754,11437499272096421175318),(1757,824254950418882710),(1768,8120926288),(1769,991324),(1773,15436415078),(1782,1819518574713471015),(1787,132503433502889),(1815,563012083009732650),(1821,1071957328373555345),(1822,2312442299146564760276648040136722),(1823,562999986569568278),(1826,1071983716719780009),(1827,307039356319764441215623823388),(1828,96768768688167),(1829,13355960682153648021546),(1833,11437526317883373985814),(1841,7158165463545855164550),(1844,138553096011869),(1857,981902378725490711),(1859,139101174456488),(1874,594245071879327059109264850984),(1878,190222692999197),(1880,12766200843584865525818),(1882,1121523864994062489),(1888,14631108698),(1893,1135039057962598493),(1901,106115489857681),(1903,1135026965348057115),(1915,104581381609640741120475162),(1932,9298240006267967332527),(1933,12987642871353170952312),(1940,13208413754460270772299)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576200 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a088cb5d0221 0x62401740ab8156 0x2ac018806f00fe 0x2ae15483da80df) (w 0x8a003cd7b000d 0x47c07040b98172 0x8c6fb812e822f 0x2e401881170172)) (q (w 0x11241ff4007800e 0x18446bd834100fa 0x27c01f407d80de 0xc408c80e0807f) (w 0x384441878c8173 0x1f208bc0070062 0x1b6129802300da 0x8c1298dbb00f9))) (q (q (w 0x24408b407d804a 0x462036c06d00fa 0xc4070806d007e 0x3222036c06f04a6) (w 0xf3c1ee8d6b03fe 0x2440118dbb00de 0x391a03ec0250172 0x60c0598b170726)) (q (w 0xc8c1ba82110b7e 0x20f4423883b10a6 0x2c944c3809f011e 0x10b403786150232) (w 0x1c018825301c2 0xb418f407d80fa 0x1c0368749075e 0x9b44af825300de)))) (q (q (q (w 0xb6012802300fa 0x2446dd83411381 0x384011802d1106 0xb603e80250062) (w 0xfbc2f388470165 0xea443d803d0232 0x384216806f0306 0xb430a8b250e92)) (q (w 0x1c129806d0062 0x126414b400780fa 0x1704225886a805b 0xf603781450cda) (w 0xf405185650bdd 0xc4102895d1916 0x94c012802300de 0xf401881ca807b))) (q (q (w 0xa2c722406d800e 0x1b404f819f0e8a 0xf401780230c22 0x1aba036c0070062) (w 0x1d140ec80b71412 0x18443bd814f0e92 0xf4129802300de 0xbc138806d000e)) (q (w 0x1e0188007007a 0x94c01281a10045 0x18440c6403d800e 0x1b600380250046) (w 0x49c46782710e89 0xc401780250046 0xf601e800700fe 0xf3c4c38a0b0f25))))) (q (q (q (q (w 0x1b4012806f0c2a 0xc4003803d0072 0x1bc69388be80df 0x9401e803900da) (w 0x2372003c031000e 0x10ec37840258ed2 0xf60038aba8063 0x1b643084831075)) (q (w 0x1be46e848310a5 0x5c42688f70819 0x58c4684017800e 0x345203ec7210962) (w 0x14d40e440a3800e 0x211c426815306a6 0x78c134807c816f 0x1bc22d8b17016e))) (q (q (w 0x135c4c384890062 0x34f2037c6150c86 0x2de011807d800e 0x2d1a05cc6cb1dbd) (w 0x2b4c4374117800e 0x31208fc86d0382 0x204415282a303a6 0x23e40fb873b0672)) (q (w 0x39c46e881510a6 0x8c0038d0c825f 0xe4c236849a829f 0x95431c81868313) (w 0x7cc0cfc261031b 0x2f8c06a88548343 0x6a60518022834f 0xcda0dfc0070c25)))) (q (q (q (w 0x72e19c81d103a6 0x3cc22880d305f1 0xad42a340d3800e 0x12d458a40f385ce) (w 0x3f43fa41d98966 0x17e435580d9054e 0x27c122864283b7 0x83432141dd800e)) (q (w 0x77c04d807a83bf 0x5ae2ac816a83bf 0x18aa0f2ceb110bd 0x1f4c0f141ff8356) (w 0xc740ed81390fa2 0x1854375819303ca 0x17540d786a683cb 0x35408d8e4b0b12))) (q (q (w 0x704432833b00da 0x21843f5886d10ce 0x17e4355822310be 0x7d438c860f1502) (w 0x1b60f28105029e 0x185437580e700dd 0x22f402388c880df 0x1aac111806f0ffa)) (q (w 0x7dc307863b0bf2 0x1b60fa871900da 0x39c18e8d130045 0x8161d4834483cb) (w 0x81e0e78e490045 0xda113c0b71209 0x214c0118091074a 0x1c30a863f123a)))))) (q (q (q (q (q (w 0xdf43e680528473 0x14e307873901c2 0x242c0ffc00703fd 0x2dc11c802300a6) (w 0x4bc464423d829e 0xb8c0ec8630825f 0x344c18e423f84c6 0x54409b8175047e)) (q (w 0x25d40e782a3054a 0x8c09780d50236 0x2dc11e822303ee 0x18ec2fc872d0d56) (w 0x6f2097c2270c1e 0x72c42941bd800e 0x55c01180e1037a 0x21b4475881511ba))) (q (q (w 0x1b542fc86f511f2 0x10b42878615164a 0x57e0af80e082af 0x11a0dec1ff0045) (w 0x57c0de884f026a 0x17e4355880d11aa 0x11e0a7860f0c76 0x233440281cb1095)) (q (w 0x55c3e68046826b 0x53c11380b7025e 0x8e40de8052808f 0x14e05b814f0446) (w 0x2dc2f6806d109d 0x14e02987cd008e 0x6f4022c04501c1 0x1b606888d511ce)))) (q (q (q (w 0x24bc08285ab01f5 0xdb41cd831f004a 0x21cc22782111a62 0x344036802303fe) (w 0x17b401b8003000a 0x11c2fc874b0dea 0x14c21680b7029e 0xa940784003800e)) (q (w 0x128406e8d070b12 0x239c4778577109e 0x160a7860f1502 0xda40e881d30105) (w 0x2c5c1cb804f05ae 0x213442383470206 0x243438c85f90dea 0x6943078a8109c6))) (q (q (w 0x24140688005026a 0x2dc02381f50006 0x73c6894003829e 0xde5bb885e800b) (w 0xb7c2ba405390de 0x3042b4879680db 0x18c2041c023000e 0x1a240c340dd85c6)) (q (w 0x7f4111811e81e3 0x149c2c8806901e2 0x183c35a89870e72 0x62c2d486150dbe) (w 0x2184436886f0676 0x79436d83b880d3 0x54404d83d70c72 0x16542c882a3054a))))) (q (q (q (q (w 0x16240e785d5171e 0x7dc127811b18be 0x1ce40418855034e 0x183c35a86951502) (w 0x206447a818b0942 0x1a4476890111c2 0x20e0a78003008e 0x237446381a10b21)) (q (w 0x14fc28a40f1902a 0x16c413040fb8336 0x205446e80f1031a 0x5ec30787390446) (w 0x3c65f182a91a0e 0x3c442982490765 0x1d6438c817b01f6 0x7d45f18d07130e))) (q (q (w 0x23cc30a85f90942 0x159c46e881511d6 0x11c03480830552 0x1b2078c14f0006) (w 0x1d64236825704b6 0x17e45f18ceb1a0e 0x322036c8090552 0x73c01180070aba)) (q (w 0xfc40ca40c997c6 0x231c42588470fce 0x11a4127825704b6 0x1b43a5875908da) (w 0xaa42fc8ceb1a0e 0x20c07880c90b52 0xc02380690ace 0x29c010406d829e)))) (q (q (q (w 0x12bc12e87bd004e 0x1c34b89010c56 0x840d288548043 0x2d843cb81510636) (w 0x23d447d84a10206 0x17e43a588ed1202 0x902010c60f1502 0x13429c80839622)) (q (w 0x23ac47988f914f6 0x1d6439688dd102a 0x141c477404d8bf2 0x239c1f88ea4814f) (w 0x11a40dc80a707c2 0x149c675857508da 0x186c0bd804d0b52 0x1d6401082a917c6))) (q (q (w 0x1b42fc86ab0e96 0x11c001814f00d2 0x14545e688968007 0x1ca43a3862504fe) (w 0x1ce415182a50c72 0x6e428a40218c1e 0x5d405f40478336 0x341c1d3802102fe)) (q (w 0x2b3407040218942 0x2394011828303fe 0x1340dd8bc2809b 0x1e943978dd306d2) (w 0x18fc44288570fde 0xb640fa87190c2a 0xc43e860f1502 0x97a026c219029e))))))) (q (q (q (q (q (q (w 0xa0c0d88643018a 0x183c54082d911ca 0xdc46e840698432 0x1a40dd8bc3059e) (w 0x1fbc10c804d0176 0x1c64442885710f2 0x183c54082d903ea 0x1360a7800310fa)) (q (w 0x21f443c81ff0089 0x22140a7872f0046 0x114c0f440458006 0x18aa036c00701ae) (w 0x11640368055080e 0x144c011834d0b7e 0x21fc54781f50e32 0xd3403640a7800e))) (q (q (w 0x215c0d986fb04f2 0x16b40f980e8817f 0x11641b480bf1786 0x13402280a70b7e) (w 0x45c547887f05b2 0x21f444288570fde 0x19043078a810ace 0xc0fa87190316)) (q (w 0x24c0a44045829e 0x1a414181b10c86 0x183c54082d911ca 0x13ac257404d8432) (w 0x16b403180750292 0x9fc32180e90b2a 0x1fbc47282830362 0x1d2c43e885710f2)))) (q (q (q (w 0x2a3c30787390bf2 0x33fc2df406990fe 0x221c15080690a6e 0x18ac04883a480d3) (w 0x116403680550c86 0x144c011834d0b7e 0x21fc54781f50e32 0x12043e44055800e)) (q (w 0x1bec05f81e901b2 0xf4c2f5409390ae 0x215c07380d908ee 0xc5a053c459110e) (w 0x29c3b7873b03f6 0xda42a487270d7a 0x15429b80930b7e 0x159c442885700d2))) (q (q (w 0x7d438c818b0c82 0x21fc0a78a8f008a 0x1160018887022e 0x11402ac7cd1101) (w 0x81403640458006 0x3643e4848119c2 0x1ce442b80d703d2 0x1c0fa87190c1e)) (q (w 0x1164140859280d3 0x35c2d483630aea 0x1ec0c3406d800e 0x21e43f780e30127) (w 0x17e437a804510ae 0x8b425f40a78006 0x25dc23684690562 0x215c3f783630aea))))) (q (q (q (q (w 0x17e43ac874b0b52 0x61c0fd807a817f 0x14dc29781990c3a 0x1fbc25680a7017e) (w 0x11443e885710f2 0xc2fc86f5110a 0x21f2053c559029e 0x1142d4814f087e)) (q (w 0x29e0538003110a 0x157471d81e11231 0x240c2f680230efe 0x221402285a9014e) (w 0x2fe0a7800310ae 0x4cc3a985390099 0x2a3c43f80bf1102 0x1fbc2fc874b014e))) (q (q (w 0x53c43e885710f2 0x221402285a90bda 0xc1413140038006 0x21944368861016e) (w 0x2312022c14f0006 0x230445e80b7060a 0x53c02280e71192 0xfcc07040458006)) (q (w 0x114402c81210752 0x1bd406b844f08b2 0x1c30a8b250bf2 0x1cc0668748809b) (w 0x48439540a7803a 0xc0268044817f 0x1c0608242808b 0x238418288ec809b)))) (q (q (q (w 0x101412140c591f6 0x1c057862a8193 0x59406440cd873a 0x342064c0af0ac2) (w 0x1430e40e9816e 0x32ec12381eb074e 0x1c315804d0182 0x1601186430122)) (q (w 0x13422c824709e9 0x3062fc86f5089e 0xc8c12d81551401 0x30401140f18ea6) (w 0x11407486430122 0x23140f1884e823f 0x47c3e6880d11aa 0x206a08fc227016e))) (q (q (w 0x494013805703ce 0x113c0a58e690722 0x1f8400280e107f2 0x1bd4465862b1142) (w 0x1c30a863f0bf2 0x9e03d86da800b 0x14d41ea80578776 0x23d41f4808b04ce)) (q (w 0x232c40c80230146 0x89c1f686150dd6 0x33ca092c11f0006 0x129c07882a30b76) (w 0x1c1c3a386710132 0x2d8403d820302a2 0x232c40c8d4d1402 0x38404e822311da)))))) (q (q (q (q (q (w 0xc00288fb024a 0x17e43a586ab044e 0x183c54086150dd6 0x190c048818b0c82) (w 0x114074814f023e 0x206447081e2800b 0x47c00288551196 0xc144194005844e)) (q (w 0x1d2c060831f004a 0x2dc04880d10bf2 0x2dc06240258c86 0xc0a780251202) (w 0x19544344025808a 0x70404f80e1014e 0x53c43688651076 0xd5c3a440998006))) (q (q (w 0xeac0398467021a 0x3843dd8481082e 0x76c04f80950fbe 0x1aa060c09110a6) (w 0x113c0c18b1707aa 0x1f9c108844f06da 0x3845ae809d108e 0x18fc59286f5014e)) (q (w 0x1aac04c80c10c2a 0x9402286430bf2 0x1ae0a78003000a 0xd5c29082b70219) (w 0xc441a182a102fa 0x2b0c096811b0e92 0x74039839d0036 0x29e00381010756)))) (q (q (q (w 0x23c4238305109d 0x1ac05380e116ba 0xc00280990182 0x18fc04885f90d56) (w 0x53c01286430c2a 0x3b4185406b808a 0x1cc00d8ac30e92 0x1f8407087bd0756)) (q (w 0x21540ed809f012a 0x244035886f1152 0xc0a780250c86 0x160038005008a) (w 0x9642980fd1a0d 0x22f42fc86f50125 0x11607380e30ffa 0x7045ae8201171d))) (q (q (w 0x2e2035c0031076 0x217c2f685f90dea 0x10f42318056811f 0x1bac1a98cf30a6a) (w 0x217c433808f0c2a 0xc0d480050fd6 0x134011405787da 0xaa40228170809b)) (q (w 0xa2022c005006e 0x2112014c23501ce 0x3f409d80610142 0x2ec01486430e76) (w 0x15c154861b0e5e 0x1aac30a863f07da 0x15e02280050bf2 0x1ae436852700d5))))) (q (q (q (q (w 0x1ac0148b5d02d9 0x18fc31d805701c2 0x17e430a860f0d56 0x21b2014c005008a) (w 0x68c0704045819a 0xc01480d7008a 0x1d22022c14f10ca 0xcc420080230192)) (q (w 0xeac02bcac30826 0x2184049406b800e 0x1ac070809d0fd6 0x1bd402286430122) (w 0xc00285ed0bf2 0x212022c14f0052 0x1f7c381847b06ba 0x167402c80af019a))) (q (q (w 0x35c1d58089073a 0x68c475406b800e 0x17b406c806b01c2 0x464048804c810b) (w 0x3841548d07048e 0x17b406c806b010a 0x12dc25a8574809b 0xc0a7804c80d7)) (q (w 0x13600280450052 0x84c0bd81af033d 0x1aac37a828918b6 0xdfc32d89130d36) (w 0x2374154812305e2 0x24402b4085902a 0xeac11185ed010a 0x1ac3414057800e)))) (q (q (q (w 0x95c0308085835e 0x1cec3b7817b0eb2 0x2f8c2fc8d070c86 0x15e154822300ae) (w 0x1d6404e82130109 0x190c39d876f02f6 0x3845f185f91a0e 0x114154804d00ae)) (q (w 0x14001814f0446 0x19407540458052 0x123c082804d8baa 0x24441d87eb0bda) (w 0xe7402c8acb00a2 0x10b4002814f0756 0x1140e080030052 0x18ca028c00701ae))) (q (q (w 0x18ec15d80651ca6 0x27c3078d070baa 0xc002805101c2 0x219443687eb10c2) (w 0x1140e0883b029e 0x1f1a02bc64300a3 0xd5c3e1846708fe 0x25400d87a30616)) (q (w 0x1cc3a480570122 0xa40028003029e 0x1140e0883b10b6 0x15c0a680e080af) (w 0x146022883b00a2 0xe7405480a50e05 0x1d243bb80d7023a 0x1cc0ed801f01fa)))))))) (q (q (q (q (q (q (q (w 0x1aac1548d07003a 0x35c05f401f8bf2 0x341c397801f01c2 0xa402280510552) (w 0x1c0a78003000a 0x95c0308e3c803f 0x3f439d876f0c86 0x1d64035801f004a)) (q (w 0x2f8c2fc8d0702f6 0x1402280510552 0x1bac01840058006 0x18c0b4401f8c2a) (w 0x1fbc6bb801f162e 0x1bd443b881110f2 0x221430a86eb0bf2 0x140d4885703d2))) (q (q (w 0x960498886803f 0x1641d48c2b01c1 0x94003848119c2 0x35c06c80e30f92) (w 0x21f442b88790fde 0x185459285f90dea 0x1f41828880804b 0x382014c5ed10f2)) (q (w 0x20f404e89bd04de 0x221c0c381df00f6 0x9432180230052 0x221442b88790fde) (w 0x1d24001801f10fa 0x140d485f90dea 0x762001c007029e 0x74c16e4005832e)))) (q (q (q (w 0x963ae886e803f 0x22f442281cb1189 0x92c00f40298ffa 0x206447081ca803f) (w 0x6cc58687208063 0x1c64244851302c6 0xd4c0fa86f5112e 0x11619d88670bf2)) (q (w 0x86a028c09100ed 0x14471f4057815a 0xcf2028c397009e 0xea403d826711a2) (w 0x135c37f8c0500b6 0x204437587190122 0x2414003861503ea 0x53c0d480230356))) (q (q (w 0xc845364059816e 0x27403d815d063e 0x16fc408876b08b6 0xdf44c1890501ce) (w 0x18543078b250e72 0x53c02c80e10762 0x16605b80ff016e 0x16e0da831511a5)) (q (w 0x90a032cb7700bd 0x21ec135815907fa 0x9403bc8d3084e 0x219c2d9802301c2) (w 0x963a488650262 0x23bc56882650dd1 0xaa422f805101ce 0x39c3a4807700be))))) (q (q (q (q (w 0x234a012c023004a 0x9403280518732 0xc0a781a90e92 0x2dc07f8059016e) (w 0x8ac0e78190804b 0x7dc0858339011a 0x215447088190046 0x183c31d80e716ee)) (q (w 0x232a02cc18b0c82 0x16445e8845019e 0x12b4287816b00a6 0xa9424680b480a7) (w 0x56c19c831d0546 0x1aac40688d5109e 0x1f34307863b0bf2 0x241401480e700a6))) (q (q (w 0x14e012814f00a6 0x23ea02cce8304e9 0xc65bb88550062 0x242a01ac03500b6) (w 0xd40708811013e 0x2414014890510c6 0x940018053022e 0x217c01b8044806b)) (q (w 0x12c424140378ace 0x77c15187470c4a 0x5c26b81f714c6 0x44404880e116ee) (w 0x18fc2e680e71022 0x183c39c86150dd6 0x7d438c818b0c82 0x1eb2022c0370006)))) (q (q (q (w 0xee420e809b00ba 0x211444783ed0bc2 0xd92029c0070752 0x1b6c02980e1076a) (w 0x16540ef85a707ae 0x7dc25080470b0a 0x22f442288c30672 0xdc02288c10ffa)) (q (w 0x1c6430787390c76 0x72a01bc00303ea 0xa940a18005800a 0x1bac00b84d714c6) (w 0x39c0c586410c2a 0x44407088110122 0x1854375863f01ce 0x1c6401b89050052))) (q (q (w 0xd4012814f03ea 0x216c0a38544802f 0xc8c04f83f4806f 0x1854592803701c2) (w 0x120a01bc8651076 0x2ddc42a88e11032 0xdc3a484871022 0x18fc028816e806f)) (q (w 0x1160708b770c2a 0x3b0201bc749006e 0x186c3d6824704ee 0x223c0a388cb07ca) (w 0x382028c5f90d56 0x217c422805100b2 0x121c0184037806e 0x11401b89050e92)))))) (q (q (q (q (q (w 0xdc48280290e92 0x53c0018035002e 0xc0c4694017804a 0x102a012c0070202) (w 0xa6186830f0832 0x70a018c26b07f5 0x45409f824710ba 0x53c252800d1cc6)) (q (w 0xc01881ab002e 0x53c05b815f0046 0x2dc3e6889e801b 0x28c3a4400d801a) (w 0x4741b9403190f6 0x1d7c69040358ac2 0x2bc01a87490abe 0xe74565848f0666))) (q (q (w 0xc41e0805708a2 0xaa40c080070756 0xc43e6886911f6 0x3403e814f0756) (w 0x37a018c003002e 0x5c43db84d904da 0x239c4418121012e 0x38448287cd0006)) (q (w 0x3403e814f0062 0xaa46a9889a801b 0x266408a8da308b2 0x216c4d18101113e) (w 0x24007801305fa 0x5c03e800d0602 0x190a006c023000e 0x11c1124031809a)))) (q (q (q (w 0xb32010c4a10042 0x20ac1df83eb021e 0xc4414885c50c4e 0xce40a088d4806b) (w 0xea45e440378bf2 0x11600389690f82 0x1bcc04383291789 0x18ec46a80330672)) (q (w 0x1c0c586410c1e 0x13840d64047800a 0x201462f84c7049a 0x2a0431d8137027a) (w 0x11c01a404d8c1e 0x158439a8179062a 0x1c28780030202 0x23bc0108106806b))) (q (q (w 0xd400288e711aa 0x2a042f685cd0046 0x7d438c860f0e72 0x1812002c003095a) (w 0x169c1d48bd90ef2 0x12010c5910b2a 0x2dc4858227009a 0xc0a7800d002e)) (q (w 0x140b380e0800b 0x1605b800d029e 0x92c12481af01b9 0xaa430d8a6b036e) (w 0x203446a88fb006e 0xd60fb85f90d56 0x4f44048e2f1031 0x1f3401a40378272))))) (q (q (q (q (w 0x2dc002890b120a 0x116424a4005801a 0x35c4cb80710d22 0x2f42cc840b1596) (w 0x1bb43298091099a 0x1cc1d5842d0036 0x35c2ef401b800e 0xc543d18acb012a)) (q (w 0x218c098801b083a 0x6e003801d0756 0x34c3db88af0289 0x23ec3ed83e5089a) (w 0x72a014c0290066 0x1cb4014803703b2 0x100c01285f903b6 0x74039803d0036))) (q (q (w 0x14006801710c6 0x774485401b8006 0x6c070803d004b 0x82a00dc00d002e) (w 0xa643d86e50796 0x10b401480b310a9 0x1d2400e80e1108e 0x3841918883007e)) (q (w 0x31a00ec84b003a 0x155a014c177026e 0x8c2019c41d03f2 0x7dc6da80e30052) (w 0xd62408aa88053 0xf647d8b771189 0x71201fc07f1215 0xbcc031821f09ce)))) (q (q (q (w 0x2a0414485950b22 0x62c320860f0e72 0x644be40478122 0x23ac139827b083a) (w 0x1ecc29c812700da 0x1d640a788ed141e 0x38430787390bf2 0x16441eb83b8809b)) (q (w 0x13425080518b2a 0x27c04a820d0db6 0x39c30787390122 0x13601b81f701c6) (w 0x37b429d819b11c9 0x1d401484a10b22 0xdc0268db50462 0x38c30787390c76))) (q (q (w 0x9c1dc402983ee 0x16542c8836507ae 0x203447d84a101f6 0x18ec0fb802911ce) (w 0x10c38c860f0e72 0x9e07180e7029e 0x9c03982ab01c1 0x8c033874900fe)) (q (w 0x1c06b814f007e 0xa6120804e804f 0x83445e85f90dea 0x3b7c3fe85391622) (w 0x39c013893104c6 0x53c2fc872d00ce 0x23ac12c8eb4804f 0x13bc0ea404d800e))))))) (q (q (q (q (q (q (w 0x18c40eb804d0b52 0xc9c3d982ad024e 0xa8407088cd11da 0x1b6402884a111ce) (w 0x6c409c81c90002 0x1cc0db81f7063a 0x17e43a5807f085a 0x14e070860f0e72)) (q (w 0x15e4608b7711d9 0x18c4019858913e5 0x9a425b821f008e 0xc7425081b10b22) (w 0x1ce454081b703ee 0x11e32180950c1e 0x2c4445e807b0051 0x1cb437a853916ee))) (q (q (w 0x6462940298bf2 0x1fc019827304f6 0xc1448040198122 0x22843f081270032) (w 0xa446588e10f7a 0x19c03f8037008e 0xf432180950136 0x26c04a805300ae)) (q (w 0x2d7432180e10122 0x8c0338749004e 0x53c01f86150c7e 0x114c1bb85528033) (w 0x283c013c481006a 0xce00380d7029e 0x16541d481c708a1 0x17e437a81f70942)))) (q (q (q (w 0xd6003860f0e72 0xd403980cb01c1 0x295a01ac0d700fe 0x1d240198035004e) (w 0x9e00380d7029e 0x64c1658ba10f0d 0x132013c0e7004e 0x376a019c8eb1b0a)) (q (w 0x15ca01ac127119e 0x9442778c5f02ea 0xd43eb85af0c62 0x144447387b30066) (w 0x1b6402884b10942 0x6c409c81c90002 0x6dc0fb831d0542 0x1cb403f842d00e6))) (q (q (w 0x183c39c863b0bf2 0xce070818b0c82 0x1ecc45080350fad 0x7c402840359182) (w 0x87c35286d90586 0x4e42c882690002 0x7dc18e84a10362 0x2d743078739036e)) (q (w 0x190c04d86150c7e 0x1f3403788c48003 0xcc01a8001090e 0x384048809b012a) (w 0x17b40138b5d0c86 0x10c31f87190032 0x1fc169803f0c2a 0x8c033814f0e92))))) (q (q (q (q (w 0x9e1a687668033 0x34f401180a30031 0x2dc4828023000e 0xce3ae88448033) (w 0x382010c0070041 0x369c44b403580e6 0x183c39c85950752 0x1c208403d800e)) (q (w 0x10e0038452807f 0x1fda023c0071971 0x1c6c7404d800e 0x126003804880a3) (w 0x8a003c0070cc9 0x335401140538d42 0x16e65f802280b3 0x8a02ecd850045))) (q (q (w 0x204011405f9e32 0x8e0b0802280cb 0x1b625b84b10b21 0x1be00c800510ad) (w 0xc62038c0190005 0x1a40004075861e 0x6443e887f151e 0x6400285ed0352)) (q (w 0x20c027400180de 0x220443f853903be 0x1bd43f7887d110e 0x12034c5f90e5a) (w 0x1b400080690032 0x1ce400c806f03ee 0x239a000c1a90c1e 0x122c43f40698186)))) (q (q (q (w 0x21f4443888110ee 0x60a7800080df 0xb600082230059 0x1c4016803b037d) (w 0x16fc084834a805b 0x1fac03885cd07b6 0x400c885710c2 0x17e4355801f10ce)) (q (w 0x21a400c88570352 0x6a01dc02d10de 0x6402a40778032 0x1cc077802e80ab) (w 0x41118019002e 0x6a43a48055005a 0x2ac4e881ec80e7 0x62c320803703a2))) (q (q (w 0x1d64154806b17c6 0x1aac30d824b0492 0x77401a40378bf2 0x186c07e803704c6) (w 0x411180730552 0x15403885cd0076 0xb42fc86ab0e92 0x2dc02a80770352)) (q (w 0xb618980748003 0x20f201acb6711a5 0x160008019000a 0xc00b801b0039) (w 0x60008019107a 0x14001c00d00a9 0x6400140058032 0x2152000c0050002)))))) (q (q (q (q (q (w 0x2dc00040038066 0x171a002c27d0003 0x171a006c001058e 0x2f0a00bc0010592) (w 0xae444b836b056a 0x1a42c488e50236 0x239c47c87db11de 0x17e4355884f101a)) (q (w 0xd7a00cc6191286 0x22145478279071a 0x17aa00dc6191286 0x1bd44728537038e) (w 0x3cc027401d8bf2 0x35408d8b170067 0x212c47588cd0fae 0x20ac1d48983003a))) (q (q (w 0x17e437a86ab008e 0x171a00ec60f0e72 0x5c00c801d0526 0x5e00085ed0332) (w 0x6c00b8167005d 0x35200bc22f0332 0x3400b401d8066 0x5e0008d790352)) (q (w 0x15c417381b90cf5 0x424271804f031e 0x21f4089801b0f92 0x1bd444288791102) (w 0x6e00285f90e5a 0x46c0e982571ab9 0x1e7415086b11a0e 0x17e435584b50a76)))) (q (q (q (w 0x40c4868b150002 0x250c2fc872d09c6 0x1646b540338c32 0x19407b80230f2a) (w 0x7408d40238002 0x212c40288cd0fae 0x1aac01181090066 0x467185f90dea)) (q (w 0x23e42bb8220803b 0x338c117801b003a 0x17e44b8401d8002 0x3400b801c8047) (w 0xd3402840178352 0x14e41b1851708b2 0xf425088eb11da 0x3d429481eb0fc6))) (q (q (w 0x183c39c86190e36 0xd54480401d8002 0x28bc387403391d6 0x213447988f505c2) (w 0x225a01bc5f90e96 0x18644a184a11e52 0x1562c788ec8077 0xe2444b403b8076)) (q (w 0x23ec034806b8d5a 0xcc47c403b8076 0x7406d803b0067 0xf200ec19900ce) (w 0x128408180310452 0x215444388ed049e 0x1430c8943085a 0x233400f834a8063))))) (q (q (q (q (w 0x2fc41f0884b10fa 0x1aac084803106aa 0x1b7a018c5f90eb2 0x260c01880690dee) (w 0x36c07a80470752 0xcc30787390076 0x35e400e8001006e 0x200ec0010332)) (q (w 0x81c3234031954e 0x17e439684e30206 0x15602a86191286 0x1bd402a892d11f5) (w 0x36c78d80558bf2 0x17e437a80670062 0xc60d48017003a 0xf8411b811b10a9))) (q (q (w 0x1c4150879c80e3 0xdc00e85f90d56 0x163c06d40738002 0x1cc032890101ea) (w 0xaf2039c001003a 0x23e408d88ad01ea 0x1cc42780791102 0x1aac00b801d0062)) (q (w 0x5e00081a90bf2 0x7ac3c684a10079 0x407a8529043a 0xb1c02e8e86803b) (w 0x7403340318002 0x4ac3de401d8332 0xa4c37384210f2e 0x225c1a6804301ae)))) (q (q (q (w 0x23b402784a108b2 0x256c2fc86f510aa 0xf600081990316 0xf41aa858f0fad) (w 0x1ac3ed403d8332 0x7401e88fb00d2 0x6a403381990062 0x161c023401d802e)) (q (w 0xc6000829f00a6 0x2543db82330f21 0x35c32187cd109e 0x5c0d4801d0062) (w 0x239c0138048803b 0x2013c00100f2 0x3e4000403d888a 0x12607b8000808f))) (q (q (w 0x202ec0f50001 0xa64000406b858a 0x1d614e800080e7 0x203bc29b0001) (w 0xa7c00040798592 0x1f6002819c80f7 0x203fc2090001 0x1c2c00040818526)) (q (w 0x2165df80008107 0x2029c0530001 0x1410b4087983e 0x16e02d80008113) (w 0x2c7a046cce30001 0x14160408f800a 0x14602880008127 0x204bc21d0001))))))))) (q (q (q (q (q (q (w 0x22b40004099839a 0x17e02f8000813b 0x201cc0390001 0x104000406580ca) (w 0x600580008083 0x8ba002c0050161 0xc54557400b8352 0x1dc23e83110c02)) (q (w 0x24421240438086 0x35c04086430c16 0x106020820f0086 0xf0c02081c7000d) (w 0x239444b8537069a 0x6642fc86f50942 0x6a4016800b063e 0x2f7c0134007802e))) (q (q (w 0xd341e18041005e 0x1a447288970a6e 0x62c4ad884f11ce 0x5c0d480070332) (w 0x116415740078016 0x9e44b834d00a2 0x2b8c41c824b0765 0x9c3ed8ecb07a2)) (q (w 0x23ec03488e50a7e 0x203446a888111ce 0x1d6435587cd109e 0x6a400580070bf2) (w 0x82003c199003a 0xe3422c86bb0452 0x1bd42508897009e 0x190c30787390bf2)))) (q (q (q (w 0x376a005c03101ae 0x2c366878d00b2 0x2e0188049008e 0x1fa401f83290089) (w 0x1ce4005804b068e 0x124023808d0c1e 0xc406b86430122 0x142435881128017)) (q (w 0x1cb429d81af0362 0xd1c2ca40218bf2 0x9e04d806100c6 0xbc00580210111) (w 0x190c013822f02ce 0x183c39c803101ae 0x107402680448017 0x2d7404a802f0f6e))) (q (q (w 0x2c42780690de6 0x1ce40c5895b0c86 0x12402380d70c1e 0x1f3411d400b8062) (w 0x1c005803100ba 0x1e0d48017003a 0x2005c025005d 0x1c00580178f9a)) (q (w 0x2e3e68098800f 0xba003c0b7000e 0x16d4475401d8306 0xe5c01188c88043) (w 0x345c00c87771d5a 0x62c35a82a100f2 0x8bc2cd86150dd6 0x6630c871b0bda))))) (q (q (q (q (w 0x16c00681990b8e 0x8e0038053095a 0x345c0d78257011d 0x8bc00c801b05b6) (w 0x1e40f5817300da 0x1ec04e80110542 0x34011806500ea 0x62c30786b50e72)) (q (w 0x12b4003805300b6 0x1c408d884e8023 0x1ce43e687e28033 0x4a43ee401b8c1e) (w 0x36c04b87dc8047 0x17c2fc86f50076 0x17c0338033095a 0x7c0494025895a))) (q (q (w 0x4ec29c853b10aa 0x641b0801b042a 0x1bc0c586b50076 0x12d401986190e36) (w 0x9400fc03711d2 0x12b4008805f0332 0x73c3104025800e 0x1ac01182eb1db6)) (q (w 0x17e437a805501b6 0x194256805f0047 0xb6256805f00ce 0x1ad400c82a100e9) (w 0x1c6c03780650316 0x12b402f80370c32 0x1c0088025005a 0x6600b80388023)))) (q (q (q (w 0x2d9408d80831089 0x1ad41508079009e 0x962fc86f50316 0xb643c830510f9) (w 0x2c5c0158a8b0039 0x235446280010912 0x4400387cd101a 0x17e437a803d0e92)) (q (w 0x460688615164a 0x1ad4427811b1101 0x76150818b004a 0x1d4003808700ca) (w 0x34ac00140118022 0x1c00887328007 0x45ae802a8023 0x40c4624001909e))) (q (q (w 0x6c02b82290b1a 0x19c01980030c86 0x1bac00880d7001a 0x186438d89430c2a) (w 0x6e01e8199000e 0x964258e4b1089 0x37442d384590c19 0x1d2c2b5856d0a0a)) (q (w 0x2312015c5370bf2 0xaa018c8e71c96 0x2322015c0d5049e 0xc401588eb1c96) (w 0x8bc474859b004a 0xf4040801b003e 0x186438d80110332 0x28f402d401b800e)))))) (q (q (q (q (w 0x1a1c02740258a3e 0x19c006802311f2 0x9400d85f90dea 0x360038011095a) (w 0x74042820f00e5 0x190c0138004803b 0x8bc00e80211192 0x1ce430c871b01ae)) (q (w 0x12b4012801b0c1e 0x6e00680070022 0x2240d781b105b5 0x7c0378643004e) (w 0x1ce4012800d0036 0x186430786b50e36 0x35c00384ad0316 0x6600c800d8022))) (q (q (w 0x17b401681a51215 0x1d240c5895b0002 0x6a4006801901a2 0x66003801101ae) (w 0xa446581ef1ded 0x185437584e3121a 0x190c04d86191286 0x205401489008037)) (q (w 0x8bc321809b0036 0x400c800300ae 0x6a43a4818b12b6 0x4406b8007001a) (w 0x1a400288ee8003 0x3fc072800d8f9a 0x4630c871b0352 0x48c013800d01fd)))) (q (q (q (w 0x62c4ad81a90022 0x183c39c86190e36 0x1fc00b8034801b 0x1d2400686e510f6) (w 0x600380010352 0x22c25085350009 0x17c46588ed11ea 0x1630c871b095a)) (q (w 0x6bc0a9867500f9 0x14e439884691622 0x230c0c4804f06aa 0x1bd445e88c51182) (w 0x145bb85f90e5a 0xba002c4ad00be 0x14001801704e2 0x2c05b80070002))) (q (q (w 0x24000c14f016e 0x1600780008007 0x454003c0130001 0x1bca004c0050006) (w 0x1c00180050f9a 0x140c28014800b 0x180010012 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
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
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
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
  intro h7 h15 h16 h31 h39 h44 h48 h55 h59 h61 h79 h86 h90 h95 h103 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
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
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2576200 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4003,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1260,Z2203,Z3222⟩,⟨⟨Z460,Z4075,Z460,Z460⟩,Z1453,Z2365,Z3547⟩,⟨⟨(R Z668 u79 79),Z4167,(R Z668 u79 79),(R Z668 u79 79)⟩,(R u98 (R u65 Z1695 65) 98),Z2690,Z3764⟩,⟨(R u18 Z985 18),(R u98 Z1949 98),(R Z2909 u128 128),(R Z3904 u8 8)⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z4019 u23 23),(R Z139 u71 71),(R Z139 u71 71)⟩,Z1311,Z2269,(R u63 Z3271 63)⟩,⟨⟨(R Z536 u3 3),Z4097,(R Z536 u3 3),(R Z536 u3 3)⟩,Z1500,Z2499,Z3595⟩,⟨(R u15 (R u7 Z735 7) 15),Z1754,Z2732,Z3810⟩,⟨Z1063,(R (R Z2058 u103 103) u112 112),(R (R Z2961 u123 123) u125 125),Z3923⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4037,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1391 u123 123),Z2304,Z3339⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4127,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,Z1525,Z2594,Z3639⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1829 98),Z2767,Z3842⟩,⟨Z1168,Z2093,Z2994,Z3942⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4057,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1418,(R u48 Z2333 48),Z3467⟩,⟨⟨Z628,Z4151,Z628,Z628⟩,Z1644,Z2647,Z3719⟩,⟨Z952,(R Z1901 u103 103),(R u127 Z2847 127),Z3878⟩,⟨Z1218,(R u98 Z2151 98),(R (R Z3118 u123 123) u128 128),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4007,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1280,Z2214,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z498,Z4081,Z498,Z498⟩,(R (R Z1470 u31 31) u61 61),(R Z2377 u112 112),Z3561⟩,⟨(R Z694 u16 16),(R u98 Z1731 98),Z2696,Z3784⟩,⟨(R u82 Z1000 82),(R u39 (R u7 Z1962 7) 39),Z2920,(R Z3910 u8 8)⟩⟩,⟨⟨⟨Z175,(R Z4024 u23 23),Z175,Z175⟩,Z1355,(R Z2274 u112 112),Z3317⟩,⟨⟨Z547,Z4102,Z547,Z547⟩,Z1504,Z2525,Z3613⟩,⟨Z817,Z1781,Z2739,Z3817⟩,⟨(R Z1070 u86 86),Z2064,Z2966,Z3927⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u86 86),Z4043,(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,Z1395,Z2313,Z3432⟩,⟨⟨Z606,Z4131,Z606,Z606⟩,Z1536,(R (R Z2619 u55 55) u59 59),Z3661⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1840 98),Z2779,Z3854⟩,⟨(R (R Z1179 u71 71) u95 95),Z2106,(R Z3016 u90 90),Z3946⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4061,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1428,(R u48 Z2341 48),Z3493⟩,⟨⟨Z637,Z4155,Z637,Z637⟩,(R (R Z1655 u95 95) u128 128),Z2655,Z3735⟩,⟨Z962,(R u34 Z1910 34),Z2871,Z3883⟩,⟨Z1228,(R u98 Z2163 98),(R (R Z3122 u123 123) u128 128),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4011,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1286 u90 90),(R Z2221 u123 123),(R u127 Z3260 127)⟩,⟨⟨Z512,Z4089,Z512,Z512⟩,Z1479,(R u127 Z2420 127),Z3575⟩,⟨Z707,(R u98 Z1737 98),Z2707,Z3794⟩,⟨(R u82 Z1010 82),Z2011,(R (R Z2934 u59 59) u61 61),(R Z3914 u8 8)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4029 u23 23),(R Z189 u66 66),(R Z189 u66 66)⟩,(R (R Z1367 u31 31) u59 59),Z2283,Z3323⟩,⟨⟨(R Z559 u79 79),Z4118,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1509,(R u34 (R u18 Z2551 18) 34),Z3617⟩,⟨(R (R Z827 u79 79) u112 112),(R Z1795 u103 103),(R Z2750 u125 125),Z3829⟩,⟨(R u18 Z1081 18),Z2076,Z2972,Z3933⟩⟩,⟨⟨⟨(R Z401 u71 71),Z4047,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1403,(R Z2325 u125 125),Z3445⟩,⟨⟨Z615,Z4143,Z615,Z615⟩,(R (R Z1551 u86 86) u90 90),Z2632,Z3680⟩,⟨Z917,(R u39 Z1855 39),Z2793,Z3863⟩,⟨Z1197,Z2115,Z3086,Z3951⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4065,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1438,(R u48 Z2345 48),Z3500⟩,⟨⟨Z652,Z4159,Z652,Z652⟩,Z1659,Z2670,Z3747⟩,⟨Z967,(R u34 Z1922 34),(R Z2880 u55 55),(R Z3895 u8 8)⟩,⟨Z1241,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3196,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4015,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1299 18),Z2257,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z522,Z4093,Z522,Z522⟩,(R (R Z1495 u95 95) u125 125),(R u48 (R (R (R Z2458 u16 16) u44 44) u47 47) 48),Z3589⟩,⟨Z720,(R u98 (R Z1745 u66 66) 98),(R (R Z2726 u55 55) u61 61),Z3803⟩,⟨Z1023,(R u48 Z2025 48),Z2947,Z3918⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4033 u23 23),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1381,(R (R Z2299 u47 47) u61 61),Z3328⟩,⟨⟨(R Z564 u79 79),Z4122,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1514,(R u98 (R u82 Z2577 82) 98),Z3632⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1811 34),Z2755,Z3837⟩,⟨(R u18 Z1089 18),Z2086,Z2989,Z3937⟩⟩,⟨⟨⟨Z405,Z4051,Z405,Z405⟩,Z1411,Z2329,Z3460⟩,⟨⟨(R u15 Z621 15),Z4147,(R u15 Z621 15),(R u15 Z621 15)⟩,(R (R Z1629 u16 16) u31 31),(R Z2642 u123 123),Z3703⟩,⟨Z948,Z1887,(R u127 Z2834 127),Z3873⟩,⟨Z1214,(R u34 Z2126 34),(R (R Z3094 u44 44) u59 59),Z3956⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4071,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1444 u90 90),Z2361,Z3524⟩,⟨⟨Z664,Z4163,Z664,Z664⟩,(R u34 (R u1 Z1669 1) 34),Z2679,Z3760⟩,⟨(R u18 Z974 18),(R u98 Z1938 98),Z2898,(R (R Z3900 u8 8) u23 23)⟩,⟨Z1251,Z2197,(R Z3201 u61 61),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4004,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1273,Z2205,Z3223⟩,⟨⟨Z469,Z4076,Z469,Z469⟩,Z1455,Z2374,Z3553⟩,⟨(R Z670 u79 79),(R u34 Z1720 34),Z2691,Z3765⟩,⟨(R u82 Z997 82),(R u98 Z1950 98),(R Z2910 u128 128),(R Z3905 u8 8)⟩⟩,⟨⟨⟨Z141,(R Z4020 u23 23),Z141,Z141⟩,Z1341,(R Z2270 u112 112),(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z541,Z4098,Z541,Z541⟩,Z1501,Z2511,Z3596⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u39 Z1763 39),Z2733,Z3811⟩,⟨Z1064,(R (R Z2059 u103 103) u112 112),(R Z2962 u123 123),Z3924⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4039,(R Z244 u71 71),(R Z244 u71 71)⟩,(R (R Z1392 u95 95) u123 123),Z2306,Z3341⟩,⟨⟨Z597,Z4128,Z597,Z597⟩,Z1526,Z2598,Z3641⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1836 98),Z2768,Z3847⟩,⟨(R (R Z1176 u71 71) u95 95),Z2096,Z2997,(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4058,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1425,Z2335,Z3488⟩,⟨⟨(R u15 Z630 15),Z4152,(R u15 Z630 15),(R u15 Z630 15)⟩,Z1649,Z2652,Z3721⟩,⟨Z953,(R Z1904 u103 103),(R u127 Z2850 127),Z3880⟩,⟨Z1225,(R u98 Z2154 98),(R (R Z3119 u123 123) u128 128),(R Z3981 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4008,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1282 u90 90),(R Z2217 u123 123),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z4082,(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,(R (R Z1471 u31 31) u61 61),(R Z2378 u112 112),Z3564⟩,⟨(R Z695 u16 16),(R u98 Z1732 98),Z2697,Z3787⟩,⟨(R u82 Z1007 82),(R u39 (R u7 Z1965 7) 39),Z2921,(R Z3911 u8 8)⟩⟩,⟨⟨⟨Z184,(R Z4026 u23 23),Z184,Z184⟩,(R (R Z1363 u31 31) u59 59),(R Z2275 u112 112),Z3318⟩,⟨⟨Z548,Z4114,Z548,Z548⟩,Z1506,Z2537,Z3614⟩,⟨Z820,Z1792,Z2745,Z3823⟩,⟨(R Z1072 u86 86),Z2065,Z2968,Z3929⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4044,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,Z1399,Z2315,Z3434⟩,⟨⟨Z612,Z4132,Z612,Z612⟩,Z1542,(R (R Z2620 u55 55) u59 59),Z3665⟩,⟨(R u82 Z901 82),(R u98 Z1841 98),Z2781,Z3858⟩,⟨(R (R Z1180 u71 71) u95 95),Z2109,(R Z3017 u90 90),Z3947⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4062,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1429,(R u48 Z2342 48),Z3495⟩,⟨⟨(R Z643 u5 5),Z4156,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R Z1656 u95 95) u128 128),Z2656,Z3739⟩,⟨Z963,(R u34 Z1911 34),Z2872,Z3884⟩,⟨Z1235,Z2166,(R Z3123 u128 128),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4012,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1290 18),(R Z2222 u123 123),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u15 Z513 15),Z4090,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1481,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3578⟩,⟨Z713,(R u98 Z1739 98),(R (R Z2721 u55 55) u61 61),Z3799⟩,⟨(R u82 Z1011 82),(R u48 (R u39 Z2013 39) 48),(R (R Z2935 u59 59) u61 61),(R Z3915 u8 8)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4030 u23 23),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1369,Z2285,Z3324⟩,⟨⟨(R Z560 u79 79),Z4119,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1510,(R u34 (R u18 Z2557 18) 34),Z3618⟩,⟨(R (R Z828 u79 79) u112 112),Z1799,(R Z2751 u125 125),Z3830⟩,⟨(R u18 Z1083 18),Z2077,Z2977,Z3934⟩⟩,⟨⟨⟨(R Z402 u71 71),Z4048,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1404,(R Z2326 u125 125),Z3451⟩,⟨⟨Z616,Z4144,Z616,Z616⟩,Z1606,Z2633,Z3684⟩,⟨Z926,(R u39 Z1866 39),(R Z2802 u86 86),Z3864⟩,⟨Z1200,Z2117,Z3089,Z3953⟩⟩,⟨⟨⟨(R u65 Z446 65),Z4066,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1439,Z2348,Z3505⟩,⟨⟨Z653,Z4160,Z653,Z653⟩,(R u34 (R u1 Z1663 1) 34),Z2671,Z3756⟩,⟨Z970,(R u98 Z1932 98),(R Z2881 u55 55),(R Z3896 u8 8)⟩,⟨Z1242,(R (R (R Z2193 u44 44) u47 47) u59 59),(R Z3198 u61 61),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4016,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1303 18),Z2258,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z524 15),Z4094,(R u15 Z524 15),(R u15 Z524 15)⟩,(R (R Z1496 u95 95) u125 125),(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3591⟩,⟨Z721,Z1746,Z2727,Z3806⟩,⟨Z1032,(R u48 Z2028 48),Z2948,Z3920⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4034,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1388 u95 95),(R (R Z2300 u47 47) u61 61),Z3333⟩,⟨⟨Z565,Z4123,Z565,Z565⟩,Z1515,(R u98 (R u82 Z2583 82) 98),Z3633⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1826 98),Z2757,Z3839⟩,⟨(R u18 Z1094 18),Z2088,Z2990,Z3938⟩⟩,⟨⟨⟨Z406,Z4052,Z406,Z406⟩,Z1412,(R u48 Z2330 48),Z3462⟩,⟨⟨(R u15 Z622 15),Z4148,(R u15 Z622 15),(R u15 Z622 15)⟩,(R (R Z1630 u16 16) u31 31),(R Z2644 u123 123),Z3706⟩,⟨Z949,Z1888,(R u127 Z2837 127),Z3874⟩,⟨Z1215,(R u34 Z2134 34),(R (R Z3096 u44 44) u59 59),Z3957⟩⟩,⟨⟨⟨(R u65 Z452 65),Z4072,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1446 u90 90),Z2362,Z3525⟩,⟨⟨(R Z665 u79 79),Z4164,(R Z665 u79 79),(R Z665 u79 79)⟩,(R u98 (R u65 Z1689 65) 98),Z2680,Z3761⟩,⟨(R u18 Z981 18),(R u98 Z1942 98),Z2901,(R Z3901 u8 8)⟩,⟨Z1254,Z2198,Z3203,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4005,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1274,Z2207,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z471,Z4077,Z471,Z471⟩,Z1464,Z2375,Z3559⟩,⟨Z671,(R u34 (R Z1729 u2 2) 34),Z2692,Z3773⟩,⟨(R u82 Z998 82),Z1955,(R Z2911 u128 128),(R Z3907 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R Z4021 u23 23),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1343,(R Z2271 u112 112),(R u63 Z3273 63)⟩,⟨⟨Z542,Z4099,Z542,Z542⟩,Z1502,Z2512,Z3598⟩,⟨Z814,(R Z1770 u3 3),Z2736,Z3813⟩,⟨Z1065,(R (R Z2061 u103 103) u112 112),(R (R Z2964 u123 123) u125 125),Z3925⟩⟩,⟨⟨⟨Z275,Z4040,Z275,Z275⟩,(R (R Z1393 u95 95) u123 123),Z2307,Z3357⟩,⟨⟨Z598,Z4129,Z598,Z598⟩,Z1529,(R (R Z2615 u55 55) u59 59),Z3644⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1837 98),Z2776,Z3848⟩,⟨(R Z1177 u95 95),Z2102,Z3003,Z3944⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4059,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1426,Z2337,Z3489⟩,⟨⟨(R u15 Z631 15),Z4153,(R u15 Z631 15),(R u15 Z631 15)⟩,(R Z1653 u95 95),Z2653,Z3722⟩,⟨Z960,Z1905,(R Z2855 u103 103),Z3881⟩,⟨Z1226,(R u98 Z2157 98),(R (R Z3120 u123 123) u128 128),(R Z3982 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4009,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1283 u90 90),(R Z2219 u123 123),(R Z3228 u125 125)⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z4083,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,(R (R Z1473 u31 31) u61 61),(R Z2379 u112 112),Z3572⟩,⟨Z701,(R u98 Z1735 98),Z2699,Z3789⟩,⟨(R u82 Z1008 82),(R u39 (R u7 Z1971 7) 39),Z2932,(R Z3912 u8 8)⟩⟩,⟨⟨⟨Z185,(R Z4027 u23 23),Z185,Z185⟩,(R (R Z1364 u31 31) u59 59),Z2276,Z3319⟩,⟨⟨Z554,Z4116,Z554,Z554⟩,Z1507,Z2538,Z3615⟩,⟨(R (R Z825 u79 79) u112 112),(R Z1793 u103 103),(R Z2747 u125 125),Z3826⟩,⟨(R Z1074 u86 86),Z2067,Z2969,Z3930⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4045,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,Z1400,Z2317,Z3437⟩,⟨⟨Z613,Z4141,Z613,Z613⟩,(R (R Z1547 u86 86) u90 90),Z2623,Z3668⟩,⟨(R u82 Z909 82),Z1852,Z2782,Z3860⟩,⟨(R (R Z1181 u71 71) u95 95),Z2112,Z3071,Z3948⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4063,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1430,(R u48 Z2343 48),Z3496⟩,⟨⟨Z650,Z4157,Z650,Z650⟩,(R (R Z1657 u95 95) u128 128),Z2664,Z3741⟩,⟨Z964,(R u34 Z1916 34),Z2875,Z3885⟩,⟨Z1236,Z2170,Z3177,Z3986⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4013,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1293 18),Z2252,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z518 15),Z4091,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1490,(R u48 (R (R Z2456 u44 44) u47 47) 48),Z3579⟩,⟨Z716,(R u98 Z1740 98),(R (R Z2722 u55 55) u61 61),Z3800⟩,⟨(R u82 Z1012 82),(R u48 (R u39 Z2016 39) 48),(R (R Z2938 u59 59) u61 61),(R Z3916 u8 8)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4031 u23 23),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1370,Z2294,Z3325⟩,⟨⟨(R Z561 u79 79),Z4120,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1512,(R u34 (R u18 Z2560 18) 34),Z3619⟩,⟨Z830,(R u34 Z1800 34),(R Z2752 u125 125),Z3831⟩,⟨(R u18 Z1087 18),Z2080,Z2978,Z3935⟩⟩,⟨⟨⟨(R Z403 u71 71),Z4049,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1406,(R Z2327 u125 125),Z3456⟩,⟨⟨Z617,Z4145,Z617,Z617⟩,Z1617,Z2636,Z3686⟩,⟨(R (R Z938 u3 3) u23 23),(R Z1877 u5 5),(R Z2804 u86 86),Z3866⟩,⟨(R (R Z1205 u8 8) u23 23),(R u34 Z2122 34),(R (R Z3092 u44 44) u59 59),Z3954⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4068,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1440,Z2349,Z3517⟩,⟨⟨Z654,Z4161,Z654,Z654⟩,(R u34 (R u1 Z1666 1) 34),Z2673,Z3758⟩,⟨(R u18 Z971 18),(R u98 Z1936 98),(R Z2883 u55 55),(R Z3898 u8 8)⟩,⟨Z1247,(R (R (R Z2195 u44 44) u47 47) u59 59),(R Z3199 u61 61),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),(R Z4017 u23 23),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1305 18),Z2259,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z525 15),Z4095,(R u15 Z525 15),(R u15 Z525 15)⟩,(R (R Z1497 u95 95) u125 125),(R u48 (R (R (R Z2460 u16 16) u44 44) u47 47) 48),Z3593⟩,⟨Z722,(R u39 Z1751 39),Z2729,Z3808⟩,⟨(R (R Z1044 u5 5) u23 23),Z2053,(R (R Z2959 u123 123) u125 125),Z3921⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4035,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2302 u47 47) u61 61),Z3335⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4125,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1516,(R u98 (R u82 Z2586 82) 98),Z3635⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1827 98),Z2761,Z3840⟩,⟨Z1156,Z2089,Z2991,Z3939⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4054,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1413,(R u48 Z2331 48),Z3463⟩,⟨⟨Z624,Z4149,Z624,Z624⟩,(R (R Z1631 u16 16) u31 31),(R Z2645 u123 123),Z3716⟩,⟨Z950,Z1898,(R u127 Z2841 127),Z3875⟩,⟨Z1216,(R u98 Z2145 98),Z3111,Z3958⟩⟩,⟨⟨⟨Z455,Z4073,Z455,Z455⟩,Z1447,Z2363,Z3545⟩,⟨⟨(R Z666 u79 79),Z4165,(R Z666 u79 79),(R Z666 u79 79)⟩,(R u98 (R u65 Z1692 65) 98),Z2681,Z3762⟩,⟨(R u18 Z982 18),(R u98 Z1943 98),(R Z2906 u128 128),(R Z3902 u8 8)⟩,⟨Z1256,Z2200,Z3220,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4006,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1277,Z2209,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z486,Z4078,Z486,Z486⟩,(R (R Z1469 u31 31) u61 61),(R Z2376 u112 112),Z3560⟩,⟨Z690,(R u98 Z1730 98),Z2693,Z3774⟩,⟨(R u82 Z999 82),(R u39 Z1959 39),Z2912,(R Z3908 u8 8)⟩⟩,⟨⟨⟨Z172,(R Z4023 u23 23),Z172,Z172⟩,Z1344,(R Z2272 u112 112),(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z546,Z4100,Z546,Z546⟩,Z1503,Z2513,Z3602⟩,⟨Z815,Z1780,Z2738,Z3816⟩,⟨Z1069,(R (R Z2062 u103 103) u112 112),Z2965,Z3926⟩⟩,⟨⟨⟨Z288,Z4042,Z288,Z288⟩,Z1394,Z2309,Z3424⟩,⟨⟨Z600,Z4130,Z600,Z600⟩,Z1530,(R (R Z2616 u55 55) u59 59),Z3651⟩,⟨(R u18 Z894 18),(R u98 Z1839 98),Z2778,Z3849⟩,⟨(R Z1178 u71 71),Z2103,(R Z3015 u90 90),Z3945⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4060,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1427,Z2339,Z3491⟩,⟨⟨(R u15 Z634 15),Z4154,(R u15 Z634 15),(R u15 Z634 15)⟩,(R (R Z1654 u95 95) u128 128),Z2654,Z3733⟩,⟨Z961,(R u34 Z1906 34),Z2859,Z3882⟩,⟨Z1227,(R u98 Z2160 98),(R Z3121 u123 123),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4010,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1285 u90 90),(R Z2220 u123 123),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R (R Z511 u66 66) u90 90),Z4084,(R (R Z511 u66 66) u90 90),(R (R Z511 u66 66) u90 90)⟩,Z1478,(R Z2381 u112 112),Z3574⟩,⟨Z703,(R u98 Z1736 98),Z2700,Z3791⟩,⟨(R u82 Z1009 82),(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z2933 u59 59) u61 61),(R Z3913 u8 8)⟩⟩,⟨⟨⟨Z187,(R Z4028 u23 23),Z187,Z187⟩,(R (R Z1366 u31 31) u59 59),Z2281,Z3321⟩,⟨⟨Z558,Z4117,Z558,Z558⟩,Z1508,Z2539,Z3616⟩,⟨(R (R Z826 u79 79) u112 112),(R Z1794 u103 103),(R Z2748 u125 125),Z3827⟩,⟨(R u18 Z1077 18),Z2070,Z2971,Z3932⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4046,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1401,(R Z2323 u125 125),Z3439⟩,⟨⟨Z614,Z4142,Z614,Z614⟩,(R (R Z1548 u86 86) u90 90),Z2624,Z3670⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),(R u39 Z1854 39),Z2787,Z3861⟩,⟨Z1182,Z2114,Z3084,Z3950⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4064,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1437,(R u48 Z2344 48),Z3498⟩,⟨⟨Z651,Z4158,Z651,Z651⟩,(R Z1658 u128 128),Z2665,Z3745⟩,⟨Z966,(R u34 Z1917 34),Z2878,Z3886⟩,⟨Z1239,Z2185,Z3194,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4014,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1297 18),Z2253,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z519 15),Z4092,(R u15 Z519 15),(R u15 Z519 15)⟩,(R Z1494 u95 95),(R u48 (R (R (R Z2457 u16 16) u44 44) u47 47) 48),Z3582⟩,⟨Z719,(R u98 Z1742 98),(R (R Z2724 u55 55) u61 61),Z3801⟩,⟨Z1021,(R u48 (R u39 Z2019 39) 48),Z2946,(R Z3917 u8 8)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4032 u23 23),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1375,(R (R Z2297 u47 47) u61 61),Z3327⟩,⟨⟨(R Z563 u79 79),Z4121,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1513,(R u34 (R u18 Z2561 18) 34),Z3620⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1802 34),Z2753,Z3835⟩,⟨(R u18 Z1088 18),Z2083,Z2981,Z3936⟩⟩,⟨⟨⟨(R Z404 u71 71),Z4050,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1407,(R Z2328 u125 125),Z3458⟩,⟨⟨Z618,Z4146,Z618,Z618⟩,(R Z1628 u31 31),(R Z2641 u123 123),Z3697⟩,⟨(R (R Z940 u3 3) u23 23),Z1886,(R Z2805 u86 86),Z3868⟩,⟨Z1213,(R u34 Z2125 34),(R Z3093 u59 59),Z3955⟩⟩,⟨⟨⟨(R u65 Z449 65),Z4069,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1442 u90 90),Z2354,Z3521⟩,⟨⟨Z663,Z4162,Z663,Z663⟩,(R u34 (R u1 Z1668 1) 34),Z2678,Z3759⟩,⟨(R u18 Z972 18),(R u98 Z1937 98),(R Z2884 u55 55),(R Z3899 u8 8)⟩,⟨Z1248,(R (R Z2196 u47 47) u59 59),(R Z3200 u61 61),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),(R Z4018 u23 23),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1306 18),Z2265,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u15 Z531 15),Z4096,(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R Z1499 u95 95) u125 125),Z2488,Z3594⟩,⟨Z723,(R u39 Z1752 39),Z2730,Z3809⟩,⟨(R (R Z1046 u5 5) u23 23),Z2056,(R (R Z2960 u123 123) u125 125),(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4036,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1390 u95 95) u123 123),Z2303,Z3337⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4126,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,Z1520,(R u98 (R u82 Z2587 82) 98),Z3637⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1828 98),Z2762,Z3841⟩,⟨Z1159,Z2091,Z2992,Z3941⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4055,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1415,(R u48 Z2332 48),Z3465⟩,⟨⟨Z625,Z4150,Z625,Z625⟩,Z1643,(R Z2646 u123 123),Z3718⟩,⟨Z951,(R Z1900 u103 103),(R u127 Z2843 127),Z3877⟩,⟨Z1217,(R u98 Z2148 98),Z3113,Z3959⟩⟩,⟨⟨⟨Z459,Z4074,Z459,Z459⟩,Z1452,Z2364,Z3546⟩,⟨⟨(R Z667 u79 79),Z4166,(R Z667 u79 79),(R Z667 u79 79)⟩,(R u98 (R u65 Z1694 65) 98),Z2682,Z3763⟩,⟨(R u18 Z983 18),(R u98 Z1948 98),(R Z2907 u128 128),(R Z3903 u8 8)⟩,⟨Z1259,Z2201,Z3221,Z3998⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
