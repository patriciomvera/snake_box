import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s2441957 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 11511308769138242289688) (lf 1585337443753263136) (lf 3244397)) (node (lf 3691175955) (lf 614467) (lf 139104127639757) (lf 136349643374616)) (node (lf 4362346525) (lf 663627) (lf 14020102025498824769596) (lf 12483076154)) (node (lf 130853696299174) (lf 712777) (lf 3506487) (lf 16242311282))) (node (node (lf 10403029131) (lf 1414163272303001642) (lf 1612345848116297766) (lf 3424633)) (node (lf 84122774184073) (lf 116561924391106) (lf 1085498367919390896) (lf 136349911810076)) (node (lf 352291) (lf 63227757748243) (lf 1056833) (lf 136352327729216)) (node (lf 11289920815357025861650) (lf 1558296054712647706) (lf 3195205) (lf 11289920815357025861650))) (node (node (lf 936845490254913672) (lf 68723839311931) (lf 13282196222757233557544) (lf 10470162460)) (node (lf 6107389979) (lf 14027399367) (lf 134156727763122) (lf 12215238710)) (node (lf 3288670247) (lf 8929188018558074372242) (lf 3211543) (lf 16644595832)) (node (lf 1515669) (lf 999919527894007962) (lf 3473751) (lf 1515669))) (node (node (lf 12013756563) (lf 16980091037) (lf 130307900334283) (lf 16912613500)) (node (lf 85837127663781805736280076) (lf 1679437) (lf 16712114389) (lf 12214362166)) (node (lf 128655344099466) (lf 1098999269653364884) (lf 3326245) (lf 136354072559706)) (node (lf 101717107957911) (lf 121510733455517) (lf 3514795) (lf 101717107957911)))) (node (node (node (lf 1204363) (lf 106115288719513) (lf 106994141370980030466244642) (lf 3482023)) (node (lf 100615582834835) (lf 1663171) (lf 138554371817676) (lf 100066027552796)) (node (lf 532513) (lf 663629) (lf 139104597409980) (lf 133053390143546)) (node (lf 106114751783057) (lf 8120885273) (lf 3391803) (lf 138554706460786))) (node (node (lf 13624369291) (lf 103916399648939) (lf 128108608643239) (lf 3375485)) (node (lf 720660063086346376) (lf 6912925767) (lf 64329148555315) (lf 12482723875)) (node (lf 827433) (lf 102158438020455122562727954) (lf 3227907) (lf 14630469699)) (node (lf 12550824083) (lf 122610379350219) (lf 3342661) (lf 12550824083))) (node (node (lf 5570207763) (lf 68723839311917) (lf 136905372803273) (lf 12483428410)) (node (lf 102814874558603) (lf 14027399305) (lf 68727329415253) (lf 1597614)) (node (lf 3288670217) (lf 7852433491) (lf 3490077) (lf 14362124374)) (node (lf 2007189) (lf 8389369947) (lf 3293529) (lf 2007189))) (node (node (lf 1220629) (lf 11806492703664571351088) (lf 1071986469458690218) (lf 100065759117336)) (node (lf 8117288054694580748428) (lf 6241787981) (lf 8121131065) (lf 12214640694)) (node (lf 7315234859) (lf 1540278906820018198) (lf 3162411) (lf 1966181)) (node (lf 101167352135830) (lf 139103053717661) (lf 3342691) (lf 101167352135830)))) (node (node (node (lf 11208302727) (lf 16711688377) (lf 133056612294850) (lf 3506547)) (node (lf 118209782161559) (lf 827469) (lf 16175194287) (lf 13087506460)) (node (lf 88521223381137) (lf 131955422757064) (lf 3129472) (lf 13087801408)) (node (lf 131954281685136) (lf 598041) (lf 3350935) (lf 131954281685136))) (node (node (lf 112710479126669) (lf 846779546229620890) (lf 1071984270166999206) (lf 3359103)) (node (lf 828750302635262088) (lf 127008023044231) (lf 1666395641519816754) (lf 14630469667)) (node (lf 56628540153895) (lf 133605361361107) (lf 3326211) (lf 15436636262)) (node (lf 133603213631667) (lf 121510733373595) (lf 3342667) (lf 133603213631667))) (node (node (lf 3422773267) (lf 106115557187741) (lf 1925227) (lf 14362476630)) (node (lf 120409073868939) (lf 7181279307) (lf 139104933028083) (lf 15436464230)) (node (lf 1342104577746755618) (lf 696341) (lf 3473695) (lf 133055269191766)) (node (lf 31339772796951) (lf 68725718605853) (lf 3473755) (lf 31339772796951))) (node (node (lf 117108257235091) (lf 106115288670369) (lf 1941613) (lf 13087473688)) (node (lf 8117414157133615890572) (lf 14832738507) (lf 16712106168) (lf 133053121708086)) (node (lf 7315365933) (lf 122609976533143) (lf 3178801) (lf 128658296356966)) (node (lf 35737953558569) (lf 1135028616763703452) (lf 3211625) (lf 35737953558569)))) (node (node (node (lf 13356032135) (lf 33539064487979) (lf 958565) (lf 3342709)) (node (lf 963870385950048390) (lf 1745091) (lf 132507057856689) (lf 126454307012636)) (node (lf 88521156264080) (lf 63227757764691) (lf 1056893) (lf 126456722931776)) (node (lf 63225610002451) (lf 51133398278219) (lf 3506497) (lf 63225610002451))) (node (node (lf 114910844559497) (lf 102816283967642) (lf 1908841) (lf 3473791)) (node (lf 6107144219) (lf 598087) (lf 134706483716275) (lf 1966115)) (node (lf 127005338427527) (lf 133605092909203) (lf 3514795) (lf 1966275)) (node (lf 1548467) (lf 8191345281055680184474) (lf 3277139) (lf 1548467))) (node (node (lf 14161191059) (lf 139100906021021) (lf 1630362445917470762) (lf 15704653930)) (node (lf 981886983818403978) (lf 120410282221707) (lf 16980549875) (lf 16644423800)) (node (lf 129204361715851) (lf 16443416787) (lf 3195173) (lf 126458467762266)) (node (lf 1396146674501828646) (lf 6241755165) (lf 3318163) (lf 1396146674501828646))) (node (node (lf 1237015) (lf 106115221553312) (lf 13429720636300764741676) (lf 126454038577176)) (node (lf 221207) (lf 15906611405) (lf 68727329366077) (lf 12482797626)) (node (lf 131403384971431) (lf 118211594469526) (lf 3309875) (lf 16108044394)) (node (lf 66524279136281) (lf 14967062742) (lf 3457387) (lf 66524279136281))))) (node (node (node (node (lf 1138823) (lf 12953526455) (lf 1859683) (lf 3309933)) (node (lf 5838659603) (lf 680003) (lf 139104396091597) (lf 138548666662936)) (node (lf 270365) (lf 614471) (lf 14020102025498287898684) (lf 126456320278586)) (node (lf 130853629149350) (lf 991319) (lf 3522871) (lf 16644964472))) (node (node (lf 11476770955) (lf 1414163272303001626) (lf 1612345848116068390) (lf 3449251)) (node (lf 88520954929289) (lf 1630279) (lf 1085498367650955440) (lf 138548935098396)) (node (lf 417827) (lf 63228026183699) (lf 3162371) (lf 138551351017536)) (node (lf 12550856883) (lf 1558296054712582170) (lf 3227973) (lf 12550856883))) (node (node (lf 7674638256168252833928) (lf 68723570860077) (lf 136905372803303) (lf 1179683)) (node (lf 10404369013426366930962) (lf 15638012103) (lf 133605831098546) (lf 12483674170)) (node (lf 3825541159) (lf 8929206032956583854226) (lf 3375385) (lf 16912449603)) (node (lf 2007225) (lf 1810525) (lf 3490135) (lf 2007225))) (node (node (lf 14161240211) (lf 1581121) (lf 130307900334251) (lf 85772107743256)) (node (lf 121506840682651) (lf 5436448843) (lf 16980549845) (lf 13087719478)) (node (lf 1053944579064422538) (lf 1761367) (lf 3162407) (lf 138553095848026)) (node (lf 101717107859607) (lf 139103053766861) (lf 3539297) (lf 101717107859607)))) (node (node (node (lf 1597579) (lf 136902151184567) (lf 133606435250403) (lf 3359091)) (node (lf 118207768879251) (lf 1728707) (lf 138554573168844) (lf 102265050841116)) (node (lf 2214830105) (lf 663625) (lf 139104597278908) (lf 136351925076026)) (node (lf 132504104607919) (lf 991317) (lf 3506491) (lf 138555109113976))) (node (node (lf 13624500363) (lf 103916399648923) (lf 128108608413863) (lf 3391869)) (node (lf 828750302635278484) (lf 12027736550504451858498) (lf 64329148424243) (lf 12885426211)) (node (lf 827437) (lf 120410953392339) (lf 3260675) (lf 14631329882)) (node (lf 16308986035) (lf 122610379350171) (lf 3211591) (lf 16308986035))) (node (node (lf 1812127763) (lf 68723839311901) (lf 131957033582792) (lf 12886081600)) (node (lf 120407060603019) (lf 15638012041) (lf 13724918087124272316500) (lf 14362722390)) (node (lf 7046832169) (lf 5704933397) (lf 3359007) (lf 126458199326806)) (node (lf 1098981675520901268) (lf 6241869853) (lf 3359067) (lf 1098981675520901268))) (node (node (lf 1243039678253408274) (lf 11806492703664571351072) (lf 1071986469458493610) (lf 102264782405656)) (node (lf 8117414157133615939732) (lf 7315529805) (lf 13872528070710125199416) (lf 126456051843126)) (node (lf 4094042157) (lf 122609976631495) (lf 3244331) (lf 16241279077)) (node (lf 101167352037526) (lf 139103053652125) (lf 3424615) (lf 101167352037526)))) (node (node (node (lf 13355786375) (lf 16711622809) (lf 827491) (lf 3178869)) (node (lf 118209782145171) (lf 11953940565911115726914) (lf 16040943847) (lf 117658213859356)) (node (lf 106113677893785) (lf 114912656949392) (lf 1958111) (lf 117660629778496)) (node (lf 1466419) (lf 991257) (lf 3375425) (lf 1466419))) (node (node (lf 112159850864778) (lf 103366643826858) (lf 8781695141208057757862) (lf 3383707)) (node (lf 1269787) (lf 963880284776317062) (lf 1666395641519685682) (lf 827427)) (node (lf 1324114368224616482) (lf 133604958691475) (lf 3350935) (lf 15704342595)) (node (lf 133602945163411) (lf 122610245066955) (lf 3457359) (lf 133602945163411))) (node (node (lf 5570256915) (lf 139101174472891) (lf 59930565173323) (lf 14630912090)) (node (lf 837755303000948874) (lf 7181393995) (lf 136905641320661) (lf 15704899690)) (node (lf 1342130966025822242) (lf 7852499029) (lf 3490079) (lf 136353804124246)) (node (lf 31339772698647) (lf 8389369941) (lf 3490139) (lf 31339772698647))) (node (node (lf 10537345173) (lf 106115490054320) (lf 68726792478797) (lf 117657945423896)) (node (lf 2214813719) (lf 15906480331) (lf 16712007864) (lf 136351656640566)) (node (lf 97318524510375) (lf 122060220809414) (lf 3211569) (lf 16108011622)) (node (lf 35737953558553) (lf 1135028616763637916) (lf 3309929) (lf 35737953558553)))) (node (node (node (lf 84122371432583) (lf 33539064487963) (lf 1892455) (lf 3252619)) (node (lf 1253401) (lf 1679561) (lf 132507057660081) (lf 128653330300956)) (node (lf 105563922071696) (lf 63228026200147) (lf 8658067521) (lf 128655746220096)) (node (lf 63225878437907) (lf 51133398278171) (lf 3522881) (lf 63225878437907))) (node (node (lf 792721505079361672) (lf 1548349) (lf 66527500755017) (lf 3506559)) (node (lf 50031738724379) (lf 7047028807) (lf 133605898215603) (lf 16241279011)) (node (lf 127005875298439) (lf 133605361344659) (lf 3547567) (lf 16241279043)) (node (lf 1466517) (lf 999920078253867162) (lf 3342675) (lf 1466517))) (node (node (lf 10403111059) (lf 12953559197) (lf 1630362445917274154) (lf 1966224)) (node (lf 981886983751221386) (lf 129207314768011) (lf 16443662549) (lf 16912859260)) (node (lf 129205167022219) (lf 14295916693) (lf 3227941) (lf 128657491050586)) (node (lf 1396146674501828630) (lf 8389369885) (lf 3375457) (lf 1396146674501828630))) (node (node (lf 1677910035) (lf 869298094524989600) (lf 13429788191944442740780) (lf 128653061865496)) (node (lf 157232310468630) (lf 14832738445) (lf 68727329235005) (lf 13087752250)) (node (lf 96768768688294) (lf 122060220711062) (lf 3326259) (lf 133056611369066)) (node (lf 35737953443865) (lf 761937) (lf 3506539) (lf 35737953443865))))) (node (node (node (node (lf 1204359) (lf 12416639129) (lf 63229100089443) (lf 3342701)) (node (lf 5838921751) (lf 811075) (lf 138554573168874) (lf 10469269532)) (node (lf 4362346521) (lf 183623811153990) (lf 139104664527069) (lf 128655343566906)) (node (lf 1450033) (lf 712729) (lf 3277113) (lf 16913399932))) (node (node (lf 13624254603) (lf 1414163272302936090) (lf 1612345298024710182) (lf 3187075)) (node (lf 101715631349911) (lf 5839069255) (lf 1085497268139327664) (lf 1425443)) (node (lf 811043) (lf 102157552558725185994768402) (lf 3187075) (lf 14362001475)) (node (lf 12282388627) (lf 1558295504352788506) (lf 3260741) (lf 12282388627))) (node (node (lf 1204243) (lf 68723570860061) (lf 132506789404873) (lf 1425552)) (node (lf 102814874558611) (lf 13490512009) (lf 2007157) (lf 12886327360)) (node (lf 7046766631) (lf 1744981) (lf 3244315) (lf 16913031292)) (node (lf 1548437) (lf 6241869909) (lf 3539287) (lf 1548437))) (node (node (lf 14161436819) (lf 35738222010417) (lf 130307900137643) (lf 10200834072)) (node (lf 86322065875085) (lf 6241755211) (lf 2039929) (lf 117659958689846)) (node (lf 3288703019) (lf 5839151127) (lf 3260711) (lf 15435874405)) (node (lf 100617327796375) (lf 121510733389981) (lf 3162467) (lf 100617327796375)))) (node (node (node (lf 1597587) (lf 136901614297241) (lf 128658297348290) (lf 3391859)) (node (lf 100615582834823) (lf 1859779) (lf 16175194347) (lf 105563585773596)) (node (lf 4362346525) (lf 132505178579089) (lf 139104060407996) (lf 138550948364346)) (node (lf 132503030849681) (lf 696345) (lf 3522875) (lf 132503030849681))) (node (node (lf 909820593553113227) (lf 103916399583387) (lf 127008828350631) (lf 3416479)) (node (lf 828746454143238280) (lf 127008023060679) (lf 63228563054643) (lf 1597475)) (node (lf 1315106069726691362) (lf 133605092925651) (lf 3285391) (lf 1597541)) (node (lf 16308920467) (lf 121510733439179) (lf 3342663) (lf 16308920467))) (node (node (lf 3422740499) (lf 11658900736126696652828) (lf 136355080093896) (lf 1179715)) (node (lf 120409073885339) (lf 1663051) (lf 13724936101522781798484) (lf 14631157850)) (node (lf 1400875) (lf 761941) (lf 3408159) (lf 128657222615126)) (node (lf 1499191) (lf 68725718605909) (lf 3391835) (lf 1499191))) (node (node (lf 1243039678521843730) (lf 11806492703664571285536) (lf 1062978719843958954) (lf 105563317338136)) (node (lf 8117414157133615939724) (lf 5436448781) (lf 16712106216) (lf 128655075131446)) (node (lf 3288702989) (lf 122609976631447) (lf 3309867) (lf 16643981413)) (node (lf 100617260679318) (lf 1135028616763703500) (lf 3457383) (lf 100617260679318)))) (node (node (node (lf 11208417415) (lf 136902151184537) (lf 860261) (lf 3277173)) (node (lf 118209782145159) (lf 1646787) (lf 16040943791) (lf 119857237147676)) (node (lf 106113677893777) (lf 1728595) (lf 1949918) (lf 119859653066816)) (node (lf 32439284424723) (lf 12691900401952093700120) (lf 3408193) (lf 32439284424723))) (node (node (lf 112160656171146) (lf 103366643826842) (lf 1071984270166769830) (lf 3408255)) (node (lf 1946378259) (lf 1035937878814244998) (lf 1666395090623021106) (lf 15435874339)) (node (lf 100617059360903) (lf 133605361377491) (lf 3449251) (lf 15705071722)) (node (lf 133603213598867) (lf 122610245066907) (lf 3490127) (lf 133603213598867))) (node (node (lf 5570453523) (lf 12685107357) (lf 58830516477995) (lf 1179749)) (node (lf 981870491076804746) (lf 12175328519691929477186) (lf 16712114419) (lf 1966254)) (node (lf 102816082649227) (lf 7852433429) (lf 3522847) (lf 138552827412566)) (node (lf 30239992635415) (lf 6241820701) (lf 3539291) (lf 30239992635415))) (node (node (lf 117108525703317) (lf 106115490054304) (lf 68726792478765) (lf 119856968712216)) (node (lf 270363) (lf 14832771277) (lf 136905574121656) (lf 138550679928886)) (node (lf 131403519221931) (lf 999917328870719638) (lf 3162419) (lf 136354877866086)) (node (lf 66524816023607) (lf 1135028616360984732) (lf 3342697) (lf 66524816023607)))) (node (node (node (lf 110511187435657) (lf 33539064422427) (lf 57731273482279) (lf 3375481)) (node (lf 3825410071) (lf 1745097) (lf 1085498367919587536) (lf 16107405340)) (node (lf 864779649611399312) (lf 63228026216531) (lf 1056889) (lf 16107700288)) (node (lf 11289668611578869858322) (lf 51133398212635) (lf 3547567) (lf 11289668611578869858322))) (node (node (lf 936836693155217544) (lf 35738222026797) (lf 66527500754985) (lf 3539327)) (node (lf 3959644179) (lf 663625) (lf 134156727894226) (lf 16643981347)) (node (lf 100067236438150) (lf 8929206034056162730178) (lf 3383707) (lf 16241942642)) (node (lf 2007219) (lf 999920078253801626) (lf 3359063) (lf 2007219))) (node (node (lf 12013723795) (lf 16980123837) (lf 1630361895557480490) (lf 16241524850)) (node (lf 1286173) (lf 981896882577490058) (lf 139104933028053) (lf 102266795671606)) (node (lf 102266259726474) (lf 16443482325) (lf 3260709) (lf 16107913306)) (node (lf 1396146674501730326) (lf 105181121517887267174711324) (lf 3408225) (lf 1396146674501730326))) (node (node (lf 3691192343) (lf 1597507) (lf 139104396091627) (lf 16107372568)) (node (lf 1318945) (lf 8707854109071898132620) (lf 14020102025498824900700) (lf 117660227125306)) (node (lf 1071953480082866342) (lf 999917328870719638) (lf 3359031) (lf 136355146301546)) (node (lf 66524816023593) (lf 761889) (lf 3539307) (lf 66524816023593))))) (node (node (node (node (lf 1597575) (lf 16711622839) (lf 106993846205060452603936802) (lf 3285391)) (node (lf 10256777044238889312274) (lf 1630403) (lf 131957302051020) (lf 11678220316)) (node (lf 270361) (lf 1712209) (lf 139104597410012) (lf 16107651130)) (node (lf 167129056116776) (lf 8120885321) (lf 3359035) (lf 136355683172466))) (node (node (lf 11476885643) (lf 1414162721943142426) (lf 128108608643271) (lf 3219847)) (node (lf 101715094462601) (lf 6912811079) (lf 1990771) (lf 12214255651)) (node (lf 368681) (lf 102158438002440724053245970) (lf 3195139) (lf 14362894422)) (node (lf 16308953267) (lf 122610379350227) (lf 3293509) (lf 16308953267))) (node (node (lf 1543675923) (lf 35738221912093) (lf 136904835915977) (lf 12214992950)) (node (lf 120407060603027) (lf 15638077641) (lf 68727597867123) (lf 1425475)) (node (lf 3825606697) (lf 696403) (lf 3391773) (lf 119861129461846)) (node (lf 2007229) (lf 6241869901) (lf 3211609) (lf 2007229))) (node (node (lf 7748434236364146507923) (lf 35738222010401) (lf 1071986469458690250) (lf 11678187544)) (node (lf 6936696433977169445004) (lf 7315497035) (lf 8121131113) (lf 119858981978166)) (node (lf 4094009387) (lf 5839052823) (lf 3309863) (lf 15704342629)) (node (lf 101167352135846) (lf 139103053766813) (lf 3309923) (lf 101167352135846)))) (node (node (node (lf 106662426919046) (lf 12953526425) (lf 133056343859394) (lf 3424627)) (node (lf 118207768879239) (lf 827465) (lf 16175194343) (lf 10469531676)) (node (lf 4362346521) (lf 132505178546321) (lf 1139544861982818492) (lf 12885450816)) (node (lf 132504104607889) (lf 991305) (lf 3178813) (lf 132504104607889))) (node (node (lf 86321394720907) (lf 102816351084699) (lf 1071984270166999238) (lf 3539325)) (node (lf 828750302635278472) (lf 118210990497927) (lf 1666395641519816786) (lf 14362001443)) (node (lf 1368103) (lf 118211795902611) (lf 3293443) (lf 15435874371)) (node (lf 102816619585683) (lf 121510733439131) (lf 3244363) (lf 102816619585683))) (node (node (lf 5570224147) (lf 12953559227) (lf 136355549880520) (lf 1597584)) (node (lf 120409073868947) (lf 6107537483) (lf 13724936103172250566740) (lf 1425509)) (node (lf 58827831877675) (lf 958549) (lf 3440927) (lf 16107880534)) (node (lf 31339772796967) (lf 68725718605901) (lf 3440987) (lf 31339772796967))) (node (node (lf 86321931657363) (lf 11806492703664302850080) (lf 1071985919098699946) (lf 10201096216)) (node (lf 8117414155484147122316) (lf 7315628109) (lf 136905574121656) (lf 16107618358)) (node (lf 7315267629) (lf 118211661586583) (lf 3326251) (lf 16912449637)) (node (lf 1515577) (lf 995415378645057692) (lf 3178857) (lf 1515577)))) (node (node (node (lf 13355901063) (lf 1531963) (lf 893029) (lf 3309941)) (node (lf 819738705199775878) (lf 1679555) (lf 16040911023) (lf 10469810204)) (node (lf 106113677861009) (lf 50033618231379) (lf 8658067577) (lf 12885729344)) (node (lf 63225878470707) (lf 1794139) (lf 3440961) (lf 63225878470707))) (node (node (lf 97317584773257) (lf 103366643761306) (lf 1071983720075411622) (lf 3441023)) (node (lf 3959660571) (lf 1646665) (lf 134706483716307) (lf 15704342563)) (node (lf 127005875364007) (lf 120410953375891) (lf 3482023) (lf 1966147)) (node (lf 1515699) (lf 999920078253867210) (lf 3162451) (lf 1515699))) (node (node (lf 10403094675) (lf 16980091067) (lf 1630362445917470794) (lf 15436218470)) (node (lf 981886983818403986) (lf 129207314784459) (lf 139104664576213) (lf 16241770610)) (node (lf 129205167055019) (lf 14832804051) (lf 3178789) (lf 14630559834)) (node (lf 11437233557518980268054) (lf 8389369933) (lf 3244381) (lf 11437233557518980268054))) (node (node (lf 14295441557) (lf 106115489988768) (lf 59930564993069) (lf 10201374744)) (node (lf 270359) (lf 15906513101) (lf 2072701) (lf 105565599039546)) (node (lf 131403519221927) (lf 122060220809366) (lf 3277107) (lf 138553901154406)) (node (lf 66524279136297) (lf 14967070935) (lf 3391851) (lf 66524279136297)))) (node (node (node (lf 109960827576454) (lf 32439015923739) (lf 1612345848116297798) (lf 3408249)) (node (lf 84626873552489231146975240) (lf 1745101) (lf 1085498367919587504) (lf 133051376877596)) (node (lf 319523) (lf 50033618214931) (lf 8658034753) (lf 133053792796736)) (node (lf 11289920813158002606098) (lf 1558296054712647754) (lf 3178821) (lf 11289920813158002606098))) (node (node (lf 936845490254913676) (lf 35738222026781) (lf 13282128667113555558440) (lf 10201727000)) (node (lf 6107127827) (lf 860233) (lf 134156727894194) (lf 16912449571)) (node (lf 126456052375686) (lf 8043744303020015894674) (lf 3178773) (lf 16643981379)) (node (lf 1548473) (lf 990912328639266970) (lf 3424599) (lf 1548473))) (node (node (lf 14161207443) (lf 139101174472861) (lf 131407546245347) (lf 16644178040)) (node (lf 85837127663781805736280084) (lf 1053954476615417994) (lf 16980582645) (lf 105565330604086)) (node (lf 128654538793098) (lf 16443416725) (lf 3309861) (lf 133055537627226)) (node (lf 1396146124410372118) (lf 139103053766869) (lf 3490145) (lf 1396146124410372118))) (node (node (lf 5838675991) (lf 581699) (lf 132507057873101) (lf 133051108442136)) (node (lf 2214830105) (lf 5436432455) (lf 14020102025498824900668) (lf 119859250413626)) (node (lf 130853696299178) (lf 712789) (lf 3424567) (lf 138554169589866)) (node (lf 66524816023577) (lf 663585) (lf 3178861) (lf 66524816023577))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x152a3c6c33506e5 0x3ec2c9854b8c66 0x1e4631985928f1f 0x1e4e3c183930cf9) (w 0x166a3cac0c101f5 0x2cc11a459b8a76 0x188631186208f2f 0x176a3ccc40b085d)) (q (w 0x18c4288479b8a96 0x18cc30e479d8a7a 0x1e8631986308f3f 0x18cc2c347a38bb6) (w 0x169c2ec855e8b0f 0x17b23d2c293025a 0x1e9e21285378a6e 0x1e8628887a10c39))) (q (q (w 0x119a3cfc79f0af9 0x15523d4c289051a 0x4d40f547ab8a76 0xf2c34e47ad811a) (w 0x18ec28847af8eba 0x144429d863c8c77 0x1a722aac5550f63 0x4bc0f647b3847e)) (q (w 0x23c1bd47b5884a 0x1ee60da800e8f6f 0x67c2ab86250ae9 0x7d40ec4575825a) (w 0x1ef612082688f77 0x1e5a3dfc2c106f5 0x161c2c947978476 0x1f0e23e849c8f83)))) (q (q (q (w 0x119a3e2c4d10981 0x94438647c788fa 0x96437b47c98e46 0x13b23e4c7c904be) (w 0x1c9c00747cb8892 0x14f629e86288f9b 0x16ca2efc5e10bbd 0x17842da45b38c12)) (q (w 0x14d629a857e8b6b 0x16522bfc79b0801 0x3a3cdc62b0c5a 0x172a3e7c0c70196) (w 0x14e42c545cb8c66 0x162631685888fa3 0x1bda3e8c7d10ba5 0x1f3c37f47d38a42))) (q (q (w 0x1cac00747cf8df6 0x33406280c90fab 0x1d1400747cf8f9e 0x1f66388800e8faf) (w 0x14423edc6fb001d 0x1ec42c147dd8c6e 0x36400480d68f63 0x2c00680d281af)) (q (w 0xa2414583b681a7 0x15f6319857c81b3 0x164a3cfc79f03b9 0x88a3efc1dd0afa) (w 0x14e42c047e18326 0x16fa2c0c55303ba 0x18cc2de47e38c46 0x1f9629a854e8b7b))))) (q (q (q (q (w 0x1d4a3f3c6e3001d 0x1fa638986e503ea 0xa823f5c13703d9 0xe0c37943e387c6) (w 0x18b431547ed8dca 0x1fc610a80b08fdf 0x7a229cc5390aa5 0x14b42bb4553841a)) (q (w 0xa4a296c55d0342 0x14cc2b047f38b3e 0x5540c14533825a 0x1fd626884f08ac3) (w 0x8d23fbc4d509e1 0x9c11947f984a6 0x5f23fec2350ff7 0xa2c1be417d82ae))) (q (q (w 0x55c235437d850e 0x20060c582728fff 0x11a2401c4d1097d 0x4dc0c048058816) (w 0x202631685cc900f 0x1d2a405c4d109d9 0x1c82406c74f0886 0x1bca407c5210a3a)) (q (w 0x71c27848118a3a 0x205609b81829027 0x205e120823f0d45 0x144413687910c61) (w 0x1c2240cc24b0f23 0x10da40dc69f047e 0x158240ec287051a 0x1b2400745618a26)))) (q (q (q (w 0x20860aa817e903f 0x1132411c32f06ed 0x2096250849f058e 0x8ca413c51d0f05) (w 0x6bc0f448298346 0xe0c36c482b8112 0x6140c0482d8d96 0x183e311860e905f)) (q (w 0x9aa011c0230075 0x182a418c5010f36 0x12843c0453d8a7a 0x6dc0df82348c17) (w 0x187e3f7861e9067 0x88a41ac59304d5 0x189429147c18f82 0x4b40008557106f))) (q (q (w 0x1836316860c9073 0x241dc59304d9 0x602291c5250a46 0x7d434045258022) (w 0x7d4362483d83e6 0x14ec2c6483f8d82 0x163626385008a77 0x13f2420c5870c51)) (q (w 0xa4237484387b6 0x11f42344845804e 0x21262628506908f 0x142a425c15702fd) (w 0x141a426c4c50476 0x7d43a0484f88fa 0x65c25a48518e22 0xf8e1ef83e290a7)))))) (q (q (q (q (q (w 0x212242ac08b06e9 0x17e2424c4af08e2 0x71c28348578c12 0x97428548598a1a) (w 0x21760cb822290b7 0xd022fbc62d0bed 0x14ec110434186b2 0x2186238849c90bf)) (q (w 0x218e144828b0781 0x167c2dbc6250b6d 0x219e21c841e90cb 0x1c82434c2530a15) (w 0xcd41e0486b83f2 0x17ae31185ea90db 0x13aa437c2450d19 0x9c0bf479f8f3e))) (q (q (w 0x21ce226849c90e3 0x13ca43ac19303d9 0x21e627688778386 0x21ee38c84050e35) (w 0x13b2424c84908ad 0x13b243ec439098a 0x5640c1444b8896 0x220642b845a90ff)) (q (w 0x220e13c81bf04ed 0xa4c00088370b3d 0x125c24a840c8b3f 0x22160d881ec906f) (w 0x1c8a443c1b10471 0xfca444c5190a42 0x7a21f8c3f1053e 0x6c411a83f3837e)))) (q (q (q (w 0x223619a83769117 0x4b2447c35d0979 0x124c402452d8a5a 0xf0417883ba900b) (w 0x224e03f80fa9123 0x7a244ac1b10985 0x18b42a64897834a 0x226e40486349133)) (q (w 0xf2444ec511073e 0xb3c2cf489f8a32 0x228e20584bc9143 0xeec1db802905bd) (w 0x229e0df84f0914b 0x22a628d824b04d5 0x12d2455c2f90911 0xd8210fc45d043e))) (q (q (w 0x110c251436f86de 0x22be0898274915b 0x1e5444cc8990b99 0x167a458c0c10746) (w 0x1442459c31f062e 0x17b430486398c72 0xb4c05c83a28bdb 0x22de455849c916b)) (q (w 0xe7c2fc86090ba1 0x8ca2e8c2d308ba 0x3ea2fcc1bd038e 0xf241d14609816e) (w 0x12bc2f086109173 0x120423346118ba6 0x12f40de84c28903 0x22f626d84bc9177))))) (q (q (q (q (w 0x1e41bc48bf8816 0x230e1c986669183 0x9e40c7825d0915 0x136c26048c584ea) (w 0x1ec63d881da918f 0x20fc46388c98326 0x1b0414f8645118a 0x230446183790146)) (q (w 0xfe436488bf056a 0x70c0db84c08147 0xde41c486ca9187 0x23163338009012e) (w 0x40c05880750d0d 0x155407d48c781fa 0x1a1c466c0b91197 0x1dc0588111119f))) (q (q (w 0x126c18848c7918e 0xa7c017803b007a 0x83c3628109119e 0x29632288c7014a) (w 0x23141bc80a70145 0x29436488bf056a 0x1b3446283791182 0x28e36488bf056a)) (q (w 0xfe2052c47d0db5 0x6dc27840a38146 0x134c462c4c1014f 0x29605286d4918f) (w 0xfdc41648cf8a2e 0x231c36c88cf0146 0x29628c80a48147 0xb2468c8c71059)))) (q (q (q (w 0x56c443402d805e 0x30446080fa910f 0x1b3444385550d86 0x2441bc488787ee) (w 0x221c469c1070cce 0x221e05186c9056a 0x234c05988c11195 0x22fc36482b5110e)) (q (w 0x28e05288d10146 0x18b4443c6350a21 0x234627f88bf8c56 0x8e2469c1070ccd) (w 0x23563dc84c308c6 0x235246bc08b06f1 0x1e5407d86c30166 0x155446b8667020e))) (q (q (w 0xfdc15a86cd1182 0x235636480a3001e 0x20b246bc5550f29 0x57246ac8c711aa) (w 0x144c261846f0f72 0x102c05288d491b3 0x28e36480a311b2 0x28e05184611179)) (q (w 0x1b6c230c2590d0d 0x13f246ac3c90796 0x1b6c1e488d9917e 0x18d246dc4c509ae) (w 0x2b2315c62b0c5a 0x236c26081b700ee 0x199c04783790026 0x11c41fb86cd0726))))))) (q (q (q (q (q (q (w 0x16a414940138146 0x28e055866680ef 0x20b22d4c1a70981 0x29446386d90026) (w 0x2962f6841e8027 0x140a2f6c0910ccd 0x117c28a479b8f36 0x170a46dc4bd08bf)) (q (w 0x18ac28145c38bc2 0x14ec31e462b8a22 0x237e288822711bb 0x160a470c20f04f1) (w 0x5c1bb45838b3a 0x12e445e459d86e6 0x12e422f84c28973 0x4e00988db0026))) (q (q (w 0x13aa22fc20d09e1 0xad41b944b983de 0x11fc36a48bd8b3a 0x4e36480130542) (w 0x199a46dc40b1175 0x123428a48e3841a 0x239e26a844a91cb 0x2382474c08501f5)) (q (w 0x1b143228667031e 0x23ae07e8109020e 0x10e425f84030149 0xe92052c4ed014e) (w 0xda404188a101f2 0x18b431185cd0b7e 0xe1c28886350c6e 0x1b1c15480a50db2)))) (q (q (q (w 0xd1418a86cf0d4a 0x1b2c19886cd06b2 0x1b5423f82a1065a 0x29636880130d92) (w 0x1b141c3c21109e1 0x294467851b0db2 0x11fc36d82a106b2 0x4c36486d508fa)) (q (w 0x16fe02f81e8814b 0x2942e6c4930a29 0x18d60ae846e8c47 0x1b0231bc8a70a15) (w 0x168c14948cf91c6 0x238e0db84be8b47 0x102c26a88ed8fee 0x6415948ef814a))) (q (q (w 0x10ba478c42f0862 0xdac41648f3889e 0x23bc47980130c46 0x188e052840b0926) (w 0x13b2477c1c70469 0xb7431a48f58886 0x23e609e843691ef 0x6ac47b80030566)) (q (w 0x12fc249840b034e 0xa84198832d06b2 0x4c364862308fe 0x22f2009c0a50816) (w 0x134428340a58d92 0x3c04588d28c47 0x204c45748f78d92 0x1a1c36288fb842a))))) (q (q (q (q (w 0x41c08181090cce 0x18c431985db0802 0xf2318c3c90a22 0x131428046338036) (w 0x16a626a85a891fb 0xe8a47fc403083d 0x169c14949018182 0x296052882c8b4f)) (q (w 0x1102481c30d0941 0x51620f8425028a 0xe4c1bb808b0ccd 0x241e1868644920b) (w 0x1b0a484c4d51189 0x118606080b908c2 0x4c484890710e5 0x1b5424686c90542))) (q (q (w 0x219643282929213 0x424362818f0c89 0x174e2f085d29217 0x1442486c0d10781) (w 0x231c48448dd91ba 0x243e04281da918f 0x292488c8e50da9 0x123443940a5918e)) (q (w 0xd8603a83609227 0x11a4233802b05b9 0x245e46e8222922b 0x1b1441f81ff0bd9) (w 0xf2428386da8bdb 0x231c416483f8786 0x14443d184009233 0x1e8a48dc3c90f47)))) (q (q (q (w 0x246c36d85070786 0x1b54439830711d6 0x9ca48ec6d90a3a 0xc1c48d491f8476) (w 0x1b6c36a887311d6 0xfdc366891d09ae 0x147405285131232 0x4c48488c70db2)) (q (w 0x144444d83a0814b 0x231e12882349137 0x3a484c2a90609 0x236c052491980ba) (w 0x7a400a81e6814b 0x248610584f0923b 0xcfa207c28d081d 0xa1c159433f8516))) (q (q (w 0xd0e14583428567 0xcf216ec28905b9 0xa1c15a433d8516 0xb7e14482de856b) (w 0xd02436c3f710d9 0x4840a943418516 0x10fe20a843e82a7 0xaaa266c4190999)) (q (w 0xa0416a42ab84fe 0x110620a844085ab 0x132a267c419099d 0x48c0d044cb8832) (w 0x67e091819e8343 0x11ea0cec1230339 0x105c23c447b882e 0xca6141832888f3)))))) (q (q (q (q (q (w 0xc9a192c2830649 0x4840a843278506 0x4ce08f813282a3 0x1022203c125080d) (w 0x22c4114409824a 0x15d609185749047 0x22ca450c2811141 0x146c40c48b38506)) (q (w 0x14be29780009033 0x2298c5310001 0x14a400045278a4e 0x629580008a53) (w 0x4b2295c5570259 0x156c09645578ab2 0x156e2ae812c8ab3 0xa4a096c55f0259))) (q (q (w 0x1694149455d8b42 0x144631e85108527 0x15222a3c62d0a8d 0x18942f245498bc2) (w 0x158e31285628abf 0x149a2b4c6250ad1 0x189c2ab45278c4e 0x1576313855c8aaf)) (q (w 0x1562294c61b0a51 0x186c2d145598c36 0x159630385648b43 0x156a000c6070001) (w 0x181c149455b8c0e 0x168e2ec85c88527 0x169a297c5d90a5d 0x16442b745a58bb2)))) (q (q (q (w 0x15ee2c8857a8adf 0x101a298c5910a61 0xa142044407850a 0x101e20984068813) (w 0x1032204c4130811 0xa340074591851a 0x1726356800e8b4f 0x3a2ecc27d001d)) (q (w 0x1cc400745e18e5a 0x181e39e800e8bcb 0x3a30dc739001d 0x1d0400746258d22) (w 0x18b639a800e8c4f 0x1ef231ec64f001d 0x146448d472d8a36 0xe9407c83688f7b))) (q (q (w 0x221c3ee88090fc6 0x242616989089237 0x9aa491c5890445 0x20244434925847e) (w 0x2276169889c924f 0x12fa494c2f90941 0x1e92495c33f00ca 0x57a21dc43b087a)) (q (w 0x57c11c492d804e 0x24c63ce8592925f 0x15322bcc52f0af1 0x120c43949239246) (w 0x223e1ab888e9267 0x24d625f83590985 0x14c249bc48f0a29 0x92429949398106))))) (q (q (q (q (w 0x24f626988f49277 0x22d249fc2a50b3d 0xf4445a4941924e 0x1e6e3cd826c9287) (w 0x9ba09dc13b03d5 0x14c42dd49459262 0x25261078274928f 0x8ca4a5c3150981)) (q (w 0x22da496c235125a 0x6143cd48b78886 0x110c24e84a308e2 0x247e0f7891e8f37) (w 0xe8c4a6c3231141 0x22fc280494f8742 0x254e498826a92a3 0x14024aac8990741))) (q (q (w 0xc7444d44ab8956 0x1a1c1af80ea92af 0x2cc23080b90a16 0x17b40ff80a286bf) (w 0xdea051c6c503de 0x131425745ed80f2 0x11e42d2860292b3 0x17c421f495b82e2)) (q (w 0x16c40f443f8aae 0xa42f8c3770b3a 0xcac4aec3b70776 0x2154047881e92bf) (w 0x258e12d827492c3 0x141a4b2c1bf0a15 0x23a44674967890e 0x576116815c919f)))) (q (q (q (w 0x13c24b4c31506ed 0x14040f7896b898a 0x25be120879092db 0x25c605c83d10741) (w 0xaaa308c611073d 0x136428349738b56 0x25de178846692eb 0x25e622b816908f5)) (q (w 0x20fe24184d9107d 0xe7a4bdc865064d 0x22f4369831505a6 0x221c289848d1012) (w 0xf0c46a850c92fb 0x25fe1e1885891ab 0x115a4c0c47110b1 0x11f436982d3080a))) (q (q (w 0x1014155498388e2 0x1b4c1698457060a 0x25fc23886d508fa 0x221c31d85f70b6a) (w 0xf1c1fd855d0b56 0xe0c1c786c70d9e 0xa822d5c6d90716 0x14344c2c3e907d6)) (q (w 0x1a1c362825f130f 0x262636481030212 0x22d41af83e90d0d 0x1b4c169835f8746) (w 0x1b24241847d0542 0x28c0e485089317 0x1b14136826f0476 0x12843228185031e)))))))) (q (q (q (q (q (q (q (w 0x2272051c401060e 0x22f4369898d862a 0x28c289848f091a 0x1b2436a898b1312) (w 0x221c40485110b36 0x1a1a4c5c63b0bbe 0x1b2405c8461130e 0x16ac4c544618746)) (q (w 0x16ae36c882d0d9a 0x177c1d180f50801 0xb4c443863b1012 0x177c4c4840081eb) (w 0xb341cf49878c76 0x124c18a898988ce 0x11824c5c0a50816 0x11864c586d305a6))) (q (q (w 0x115c2fd85d306bd 0x135c19684bd0806 0x120c36982a105a6 0xd7e36484710026) (w 0xffc230897d0145 0x261c2cd88090bbe 0x1b2428888870c76 0x20b436686d506be)) (q (w 0x1b6c2d586d70db2 0x135c196836086bf 0x118441f82a088c3 0xf0c1e586870daa) (w 0x199c2d586d706be 0x1b64364882d0726 0x18121afc6db0d9a 0x262c43945ab8a66)))) (q (q (q (w 0x87c1d245fb891a 0x15744b98304907f 0x199a4b9c38f07f6 0x43c135497d821e) (w 0x263e26388d8930f 0x23ca4c8c1410259 0x83c457499386d6 0xfbc08486c504be)) (q (w 0x17c1a1499590b2 0x26524cbc37b06e6 0xd7c23e829b053a 0x1b641c986670db6) (w 0x9ec21c84b886bf 0x42448586c5093e 0x4244a486c48973 0x11c411d84b8932b))) (q (q (w 0xd7c26384fd0a02 0x221c3f787dd0c42 0x28a1afc48d0db2 0x11e24ccc48d08fa) (w 0x266e27e850102e2 0x18044cc86db098e 0xd7c20083090b42 0x166c36a86c70d9e)) (q (w 0x20b444387ef0a22 0x1b4c36c838b071e 0x1a1c05c894e86bf 0x1a9436786450222) (w 0x11e630084789333 0xab42478445085d 0x1a9436385308c03 0xc2403b889d0646))))) (q (q (q (q (w 0x199c4cc835f01ea 0x1b3c1c7838b0726 0x177c2e983970d8e 0x21821afc6d90c76) (w 0x6f411a48618872 0x253e060894e9333 0x9da4cec0910279 0x268612f899f831e)) (q (w 0x260c36982d312e5 0xf1c36386cf08fa 0xe0c1e486db078a 0xf244bf86da9307) (w 0x221c2da85f71306 0x1b541af86d90c76 0x25fe14d891486bf 0xa4c05f85b9064d))) (q (q (w 0x3d440483090746 0x1b3c169889d110e 0x102c30040f58d8e 0x22e402983269307) (w 0x102420f82ff113e 0xa4c2d285b90bce 0x139c47584010612 0x20243f785df09fa)) (q (w 0x1f74443863b0bd6 0x1b6c23886c70d9e 0x4c4c186d108fa 0xe0c1c580f50da6) (w 0x1272149c6d7071e 0x25d24d1c2c30582 0xa6c14e811107de 0x28c18385fb0c8a)))) (q (q (q (w 0x20242ef88eb0802 0x1444443863b0b36 0x1b4c24686d7072e 0xe2c1c9866701ea) (w 0x1b54149838f0706 0x1b6c36c835f105a 0xcb448382a08147 0x241e36480a50bf6)) (q (w 0xb1e25082c7093d 0x241e24689071216 0x9b40a182490259 0x1024362842104de) (w 0x10e42f3818f0da2 0x16943228983030a 0xc242fd84a1093a 0x177c4838401060e))) (q (q (w 0x18ec2cd85eb1012 0x1b3c28887dd110e 0x123436b86a50d8e 0xe0c1c580f50da6) (w 0x20b436a8293071e 0x28e05186d906be 0x6140c7826f0d89 0xa4e155830481eb)) (q (w 0x1eda155c18504dd 0x124c3cc435f8562 0x102c4bf898a8bf7 0x1e661cb86c90926) (w 0x232a483c3090b3d 0xe924bac39b009e 0x20242988975017e 0x11f436982d3110e)))))) (q (q (q (q (q (w 0xf2436d86a50daa 0x1b3c1c7807707fa 0x25d61e283c70d8e 0x1e424bfc40b08cd) (w 0x9842864983830a 0xf2c34383c312ea 0x28c36c83c90db6 0x135c19684bc8147)) (q (w 0x262e048837a92eb 0x241a4d2c4d9097d 0xb9418249078616 0x7f409642e985d2) (w 0x1b14136826f048e 0x1a943678185031e 0x26a64a38328934f 0x2924d5c2f305bd))) (q (q (w 0x26b636482a10662 0x9da4d3c9a70c89 0x98428549af822a 0x16842eb83dc9363) (w 0x175e18a84bc87bb 0x12c425780550649 0xeec16d85f09367 0x119a2f8c3f7076e)) (q (w 0x14524dac47f05ae 0x11f442c49b787ee 0xcdc065881e9373 0x26ee1fb83b7077a) (w 0x4544dec18f04f1 0x270616a8304937f 0x234a3e1c48d0f85 0x26ea469c8f7011e)))) (q (q (q (w 0x1b444b982cd06be 0xfdc1b186c70d9e 0xf0c1c986670716 0x1edc19b881e86bf) (w 0x17c616d83f70be2 0xdec2f8808f1375 0x101436989c10546 0x16bc1fd83f706be)) (q (w 0xe2c36386cf0b42 0xf0c1c98667071e 0xf6c34383d70d9a 0x18ec30785b51366) (w 0x131c3f985b70fba 0xd8c36386cf07ae 0xa821afc38b071e 0x216420884830c02))) (q (q (w 0x3ea2d0c6c91372 0x168436a45f180f2 0x1b6c1fb86d112be 0x20b425386d906be) (w 0x23de05186cd0786 0x1b6c1e189b90da9 0x107c151837a92e7 0x12bc05984e70be2)) (q (w 0x22941668315077a 0x2164238848308ae 0x10141fb86d90d92 0x14443d586cd0da6) (w 0x17dc3ee860f0bd6 0x23dc4b986d5110e 0x20b41e1835f0db6 0xd7e36c83fd0146))))) (q (q (q (q (w 0xff61fb833512b9 0x20b41fe835f0dad 0xd7e05186cd0786 0xfd2452c3f7126d) (w 0xdca47bc86d0196 0x2d4343495d855a 0x2244150852307c2 0xddc2f880b30776)) (q (w 0xfdc35286c70d92 0x229645286cc8be3 0x25ce2d286031335 0xc2420080fd1329) (w 0x1b1c367845112e6 0xe4c333838b071e 0x265626385010476 0x101423988651365))) (q (q (w 0x177c27e89950da6 0x221c31d860f0fde 0x131c45286d10fba 0xe3c36386cf0dae) (w 0x23da432c38b0706 0x29416d829b053a 0x3f425c48a5866a 0x11cc11d87f30be2)) (q (w 0x1b3c27e850108e2 0x1eac1c5838f0d8e 0x1fbc3ee86210a22 0xdcc156848f110e) (w 0x232426044b987ee 0x22ea2f8c4c509d2 0x1b4c2f884b9081a 0x24440f86c1114a)))) (q (q (q (w 0x24141bb859d00f2 0x13dc432833507fa 0x20b41fb835f0d92 0xe4c33380a30d9a) (w 0x267421a435f8db2 0xab422287b706f6 0xfdc36489b907c6 0x57428644b9891a)) (q (w 0x25841ba415d8776 0x1b240ae83e31346 0xeb442c415d87ee 0x119c23482db02ba) (w 0x123423e84b9081e 0xf8c4af85a082bb 0xdd61fb86c90c02 0x12c44d98055128d))) (q (q (w 0xa8c20f84e7095e 0xe0c35286c706e6 0xeb636683f70716 0x14ac168847708ad) (w 0x4c4298852300ee 0xdec04886c10332 0x139c20f84210546 0xeb418a84af096a)) (q (w 0xe3c35286c70d9e 0x199c36683f70716 0xdd436884050726 0x221c2f5860f0bee) (w 0x57436984110fba 0x199c41686c90dae 0x28c36686d90726 0x269a0aec35f0db6))))))) (q (q (q (q (q (q (w 0x2d42cd84a50a5e 0x12f446585110a0a 0x1a1c3e1840d0206 0x1e416082c3055a) (w 0xddc1b983e307ce 0x1b6c0ae833507fa 0x1a9436386c906be 0x28c366882d07ee)) (q (w 0x32c43640a38db2 0x28e05186d482bb 0xd7e21b82c30861 0x8d21bac253046d) (w 0xbc448a43ad819a 0x8da1fec40b12fe 0xdca23bc2390372 0x15fc07d44b99346))) (q (q (w 0x123423e84b88aff 0x168625b85088973 0x24522f8c0c9046d 0x13a428045a18b42) (w 0xa741568996905b 0x229603c896890cb 0xa82464c1b103cd 0x13ba47bc3e507c2)) (q (w 0x9ac28081ef098a 0x178c2ee859b0fde 0x17763cd83070802 0x178e2ac856b02a5) (w 0x213a2eec4430bb9 0x63c250479b89be 0x24162418506909f 0xef418a82cd1091)))) (q (q (q (w 0x6dc0f548498776 0x22da4b0c1ed128f 0x7bc27848b7891e 0x12924cac26b12ff) (w 0x13cc28281ef01ea 0x1b54322844909da 0x28c1e18401060e 0x14442cd863b0bbe)) (q (w 0xc84041836881eb 0x267622188789337 0x22ba4d1c0a30daa 0x85413c48af84b6) (w 0x266c1bf859e934f 0x26ce184830b0552 0x1b2c35286c70d9e 0x10024e1c6cd07ee))) (q (q (w 0x16bc47589c107ae 0x1a9436389c30a52 0x1b2c154899b08a2 0x244436a86cd07ee) (w 0x18ec3f185b30bbe 0x268c36887dd0c72 0x21e22d7c6db0dae 0x111c43c47e38892)) (q (w 0x270e26f84ec9383 0x2716051879b0da9 0x16ba4e3c21509e5 0x40c07a49c5938a) (w 0x3d61f183e70d0e 0x1b3436485af138a 0x2716120826a8b5f 0x27261bd842b03d5))))) (q (q (q (q (w 0x207c19b80c70775 0x1a1c1fb89bb05b2 0x272e120826c9377 0x273646580510a45) (w 0x234c08180031375 0xb8426487f3139a 0xa8403c84af096a 0xdcc4af837b062a)) (q (w 0xaa415386cb07ee 0x21e421c841f0546 0x1b1c36786c90fc6 0x101436d80a30d4a) (w 0x1b443ee860f0bd6 0x1b5436986d71346 0x23d2469c5af0d9a 0x26cc182495f89be))) (q (q (w 0x26ce15485c30b6a 0xefc0598893119d 0x12bc18a89b3059a 0x10e427984ed098a) (w 0x1b1c36782a9083e 0x107a467c5390d4a 0xc5415184af10fa 0x232c03c837706f6)) (q (w 0x1b2c1fb88490166 0x17ac31d80a3119e 0x221c2fb87dd0c1e 0x85413d4849880a) (w 0x1a1c33386c504be 0x40c08381091216 0x257c368884901fa 0x1b3446986d50146)))) (q (q (q (w 0x9ee2d786d30dae 0x512333c25f0a19 0xe041bf85a50be6 0x1b3c15489b305a2) (w 0xb4620286a50d8e 0xa8c1bd80791399 0xb84185841f0fe6 0xa8420084c90872)) (q (w 0x40c25784b510f2 0x22f4343831506ae 0x1b2c1fb87e311ee 0x176c2f5860f05a2) (w 0x1b543ce863b0fba 0x1b244d186d1080a 0x139435286c70d9e 0xf0c36986d70146))) (q (q (w 0x16bc13d80f50db6 0x120207ac6cd0d92 0x95c285427b85ae 0x15a40a842d189be) (w 0x12ba240c52b05af 0x10142b4c7dd0c1e 0x12d402888a08b5f 0xc74352841b080e)) (q (w 0x1b3c16785a50bce 0x12c45046878d8e 0x1a1c36882a906d2 0x170c2e9860f0742) (w 0xdfc31d87dd113e 0x1a94367831d0702 0x1b6c1e484510dae 0x81c278404b81ea)))))) (q (q (q (q (q (w 0x212618a83788d0f 0x21f612a81a30469 0x1f4467c0b31195 0x81c0db86c1046a) (w 0x140c27883950476 0x11c426285c70d86 0x24544b9855d129e 0x1b3c364829f068a)) (q (w 0x28c27286a50d8e 0x1e743148451072e 0x1b5c07a863b0ba6 0x7bc4b5897291a7) (w 0x1b1444f826f0636 0x119c0c2818f059a 0x234c150847f0942 0x114436386cf0d92))) (q (q (w 0xc2418583070792 0x1b5c3ce86290b26 0x28c31886450daa 0x1b543f188eb01ea) (w 0x144c02589a3081e 0x12e36d80a31222 0x12c36a895f0145 0x2454178879a8c8b)) (q (w 0x1b2423e848d08ce 0x234e4be86c48f37 0x1914207879b0da9 0x3d41cb80a30096) (w 0xa9c239859e8097 0x1b44202841f08ae 0x17ac2fb86d50886 0x1f74443831b0646)))) (q (q (q (w 0x1a9436386cf113a 0x1b4c16986d70146 0x191621c80f50792 0x19143cdc8790145) (w 0x1b52322c04b0db6 0x242e05188eb8886 0x1b0c41f83230a61 0xf1c1e288d500ee)) (q (w 0x11c435286c70d9e 0x3040a846c388ae 0xe8c191852f0ada 0xa9c0b486c3113a) (w 0x101420f845d08ae 0x183c2fb890b0da2 0x1f7444385d30bd6 0x1b5c35286c70c76))) (q (q (w 0x3d402586d305a6 0x1912025c4390c8a 0x12e02580a31386 0x1f7207ac31b1299) (w 0x135434346458c1e 0x20fe1f186228d87 0x3ea2eec2410bb9 0xbcc1db48d580fa)) (q (w 0x23409d491185f2 0xb0c47588bc8277 0x8d2475c3730d92 0x6ac26049158362) (w 0x25924a7c4d5129b 0xae4182496b8786 0xd1c029897b0616 0xb4c44e84731172))))) (q (q (q (q (w 0x13f423887990da6 0x16d42e984ed098a 0x1b3c3ce863b0c52 0x28c02584a70d8e) (w 0x22723ccc90b0792 0x1b4c20685d78bae 0x84410988d292e7 0x100c20f82ff0802)) (q (w 0xc541cf82cd08ce 0x25cc24680a50026 0x1b2427886d50892 0x176c1e480a30096) (w 0x17ac31d85d30f3a 0x1b6c3cc86d10fba 0x12dc4c440138872 0x29624680a5062a))) (q (q (w 0x14c4bd830b0c61 0xb4c44e88b9068e 0xa8417080a50da6 0x13f423886d50892) (w 0x1b2400984c509a6 0x12c25386c70d9e 0x1e7431483c90146 0x4e36d863b0ba6)) (q (w 0x4c17fc4d509d9 0x1692009c0a30096 0xe7c1c0837f059e 0x102425e85e7062a) (w 0x179e20184a708a2 0x242418b831f120d 0x18ec2da83c9113a 0x1b5422480a4862f)))) (q (q (q (w 0x179c26284fd08e2 0xaa420f83170da6 0x1b4431485d30bd6 0x242c3ce863b0fba) (w 0x1a9436386cf0872 0x1e6c1e480a30096 0x23aa009c6db0026 0x1b3417f83f7066a)) (q (w 0x296051804b0026 0x26b415488ff1369 0x110c224848d0da2 0x1b3405186d50872) (w 0x1f742f5804b0026 0x28a009c0a50d96 0x103426a804b11da 0x1b2400986d50886))) (q (q (w 0x12c17f804b0146 0x9641f740138146 0x29626886230a12 0x1b5422186c912e5) (w 0x4c02584d109da 0x6fc28442ff8146 0x188a2f3c47d062f 0xcc41f182a10906)) (q (w 0x188c17f86cc8c47 0x11242f3840d097a 0x13b436486d50886 0x12c00984d109e2) (w 0x1344278896b0146 0x4e051804b0026 0xa82025c92b0979 0x5043d240a388fe))))))))) (q (q (q (q (q (q (q (q (w 0x61c2ab857285ff 0x155e26784ae881b 0xef22b9c1bd11dd 0x6f428745e791ee) (w 0x188e03880668a1f 0x1082318c29d07dd 0x9d221ec43d0262 0x185c26546a5822a)) (q (w 0xc5444f46c98b4a 0x1b463d587948d9f 0xdda369c34f0d91 0x12f23ccc3390126) (w 0x1b4c27e479b89a6 0x234e04287948da7 0x672475c1ad0981 0x111c276419d8aee))) (q (q (w 0x23fe241885891df 0x892483c7b90469 0x137c27849098fa2 0x84426f84f49217) (w 0x24ae26f850889eb 0x844139496b84ba 0x13d412e896b0932 0x1b6429086c509eb)) (q (w 0x146436d86d50a3a 0x25ae26c850a8db7 0x4a4b9c4d90a11 0x2ec1d040138db6) (w 0x5402f800e8db7 0x1bd412c868892fb 0x8da4c4c3c90796 0xd443d249a382aa)))) (q (q (q (w 0x37c0a3816d05da 0x7fc379435181c2 0x26ce0ab8238935b 0x1cb24ddc40b08dd) (w 0x914281472d9262 0x27360a6817e9387 0x14fc03549cf844a 0x274605e853080d7)) (q (w 0x20ea4e9c2eb08f5 0x8da41dc79d047e 0x96428649d5819a 0x2766214818093af) (w 0x8da4edc18d02fd 0x126c0bf49dd82ae 0x277e0dc850a8937 0x6024f0c1610305))) (q (q (w 0x6ac11949e3831a 0x11a417982dc93cb 0x96c4a449e788de 0x27ae0da823493d3) (w 0x3c24f6c5210c75 0x12fa02bc0ed00ae 0x8ca4f7c1ab09aa 0x21ca030c23700c2)) (q (w 0x79411c49f185f2 0x1f7e3ef826e93e7 0xdda4fac47509fd 0xcd426149f7866e) (w 0x27ee19a88ba93f3 0x5fa4fec15508ed 0x4dc0f549ff8922 0x4760c5811c9403))))) (q (q (q (q (w 0xa823efc1f30fbd 0xbe41f74a03855a 0x12ca502c50b0a12 0x10e42104a07832e) (w 0x282e0cb81d89413 0x20e2506c1bd0a11 0x10da507c2850826 0x187c27f4a11802e)) (q (w 0x21d609788748c3f 0x12c2509c86709d9 0x13444764a15880a 0x11a4179846e91db) (w 0x28660ab8012942f 0x145450dc4950025 0x287e0838674943b 0x288638380b70d39))) (q (q (w 0x122e50b848b08d1 0x217e120885f0a21 0x5460a8852f0ad9 0x285e1d783570685) (w 0x13aa511c1350305 0x70c25f461f8c3e 0x289e24a817e944b 0x127c25182f70911)) (q (w 0xace1af82b29453 0x1302515c1bf0465 0xd5c19f4a2d80c6 0x28ae0db8a2a945f) (w 0x28c61e483cb0d45 0x198a519c837097d 0x19d251ac6a10726 0x1a2a51bc7610726)))) (q (q (q (w 0xb4c1824a398796 0x28f619c83769477 0xb7e1e0889105bd 0x279a51fc13503d9) (w 0xf6c3b149e7892a 0x1baa518ca310d2a 0xb3c4594a41880a 0x291617c84869487)) (q (w 0x291e285850902ae 0x60a524c1c31456 0x55c4f34a4b8272 0x29360ab846e93cf) (w 0x27aa4a5c4c51295 0x29142854a2d945a 0x292413a4a458a12 0xebc5174a49849e))) (q (q (w 0x294609c8180949f 0x144c529c0150301 0x29560f581e71232 0x261417a83e307dd) (w 0x32c1de4a5786ba 0x296e290894494b3 0x79a189c29f0625 0x9c11a4a5d82e6)) (q (w 0x297e0de81c70bf2 0x2752530c01d0151 0x94c1394a6384b2 0x142452b850c94cb) (w 0x1294247844c94af 0x95c28444a58942 0x19142584a6789be 0x29ae23e850894d3)))))) (q (q (q (q (q (w 0x8d40138a2d01a9 0xb4c1d14a6d8466 0x29c618782a094df 0xd0c4cb80050569) (w 0x11fc22282a094e7 0x29de1e1850c94eb 0x29e628c851d0f15 0x43c29081f31289)) (q (w 0x10143d38638821f 0xe0c1c286808f4f 0x29f61c9867294f7 0x1dfa53dca7b0ea6) (w 0x6f40f34a7f85a6 0x205624b88149503 0x145229ec53d09fd 0x5dc1394a83892e))) (q (q (w 0xb0c45e41778a2a 0xe1433d4a8586e6 0x2a261c2867e950f 0x1452545c14d02f5) (w 0x5640bf4a8d892a 0x235607f88d4951f 0x2a461b982c309e5 0x72a549c0730161)) (q (w 0x14040348193098a 0x16243f780df0446 0xa82034c2450a8e 0x84c54944e389c6) (w 0x104614684108a8f 0x25f241bc28d106d 0x18c50b497d8516 0x1e361fb878c942f)))) (q (q (q (w 0x1ffa4dac48d1369 0x42432547ff892a 0x27a608989e8952b 0x272a53ec38314f9) (w 0x145c2c649cb8a36 0x28fe04a8a3e8b1b 0x2a3a507c125141d 0xa0c4bd4a8f892a)) (q (w 0x1b2620c86c892f7 0x20c20a8c12102a1 0x105421d48318a36 0x11a401582dc8877) (w 0xfa423042dd88ce 0x28b60da8a2c88c3 0x25ba1fec49307f9 0x146c42f496f8a36))) (q (q (w 0x168614585a090bf 0x1a8a2eec5210bb9 0x4d44b04a978206 0x2a6e12588309533) (w 0x108254ec9cd08b1 0x10ac09f4a9f880a 0x974139442b8032 0x9ca551c2031543)) (q (w 0xa6c2444aa58406 0x2a9e24885148913 0x602554c16102fd 0xad41bd4aab825e) (w 0x124409b8824955b 0x1226244844c955f 0xd7e218835f089d 0x3c2558c44309dd))))) (q (q (q (q (w 0xacc21b4ab380e6 0x2ad616983a48567 0x2ade3a884c70ea9 0x212a55cc2d308b9) (w 0x16c06a4abb8922 0x2afe02d8234957b 0x2892560c09103d1 0xc742574a258362)) (q (w 0x1e1426387809587 0x1a841e88760958b 0x2b260b98272958f 0x120609081670901) (w 0x18411b802901a9 0x289e0ab8a269597 0x14c22cec3350b39 0x3341de4acd816a))) (q (q (w 0x243616d890c959f 0x8ca4edc49113b5 0x16c11c4ad18362 0x232400a81e895a7) (w 0x8ec1194ad58362 0x10d256bc4ff0326 0x10d62c888370562 0x7a2565c3b11595)) (q (w 0x8c60d7823100b6 0x28a256cc49508dd 0xb341e044898912 0x2b6e04981e88783) (w 0x163256ec13703cd 0x140245fc517117e 0x18a44a5c3a11296 0x2b7e31d879d0ba6)))) (q (q (q (w 0x12c2570c19703b5 0x146c12081970a7a 0x2b8e12b82348a7b 0x2b96013802b10d9) (w 0x13ba573c51314a1 0x2dc34a4ae98932 0x2bb6248801295d7 0xa82577c4050eb1)) (q (w 0x3045754af1861a 0x2bce16988b095d7 0x211a57ac2530465 0x94c2844847891a) (w 0x2be609f818095ef 0x2bee042807d0ce5 0x19fa57ec51d0f45 0xc5544aff8726))) (q (q (w 0x2c0605c868a9553 0x1b92581caa9027d 0x2bee57d866900fe 0x772582c3f71119) (w 0x2dc46a4b07810a 0x2c2e0d589a49613 0x8824c3c1f3130d 0x50c0964b0d82a6)) (q (w 0x23c0074b0f8832 0x81c04b4b118116 0x2c4e00480030426 0x2c5644484df101d) (w 0x71c52f8abf001d 0x70c0f381e9002a 0x22644b84b17837a 0x2c660cb885e9133))))))) (q (q (q (q (q (q (w 0x282a503c31d140d 0x18742c184eb083a 0x245a58dc79d0a22 0x146c3964b1d816e) (w 0x2c7e0fa89448e5b 0x22ea590c18904ed 0x1302591c28d0516 0x24241d14b258362)) (q (w 0x1e863d084ea964f 0x116a594c3d30b49 0xf4c03b4b2b829a 0xb6c2374b2d87ae) (w 0x2ca61eb8b28965f 0x4ca598c1a90469 0x65c5058b0d024e 0x14ca093c5870afa))) (q (q (w 0x158c0994b3383ee 0x215c22c45638a56 0x1e74314882c966b 0xe3c2998b2d105b) (w 0x20b441a4b3784d6 0x164c59b482d8f3a 0xd1c19348358f3a 0x2ce646e8224966f)) (q (w 0x9ac24f81cf1411 0x217c2c98537030a 0x1d2c3ce863912de 0x12fc20184630816) (w 0x1d3c0a682410a36 0x1d343938a330dca 0x254a24fc7130212 0x2cee0848a098fd2)))) (q (q (q (w 0x254a58ccb190ea1 0x42459ec2410a36 0x161c4e88224967f 0x20c41c78593165a) (w 0x1c943a987e904d6 0x90428d86af0e92 0x20e2418c7130212 0x18a40ca84ff02de)) (q (w 0x1c943ce885f12de 0x90428d86af0e92 0x135441841958212 0x127e0a6849f098a) (w 0x2c6223cc55908f1 0x53438986e5093e 0x20c605b8692893f 0x424120851b1411))) (q (q (w 0x23d43a74a098e26 0x12fc22885911412 0x65224fc6fd093e 0x1e742c9826b03e2) (w 0x65608482410a36 0x13140a687130dca 0x254a24fc49f0dfa 0x53442f4b198212)) (q (w 0x1b9424f8751032e 0x2c6224fc6fd0e26 0x7bc3fb4b418482 0x23425a2cb3f1687) (w 0x2d1450448d1898a 0x6140bf4a098e26 0x282a396c72d168b 0x15b40934b478b06))))) (q (q (q (q (w 0x2b84040852f0ace 0x2d1c31741278afa 0x187c27f853d083a 0x13dc3a987e9156e) (w 0x1d4438982410a36 0x2344278441d8dca 0x11c420e8b3f03de 0x146c3a5840f08d2)) (q (w 0x1ec220ec7130482 0x164c135891701e6 0x1abc392812701e7 0x65c38982410a36) (w 0x2c32093c6e50ea2 0x25bc0b285590ad6 0x144442f81090a76 0x90428d86af0e92))) (q (q (w 0x107420d812703e2 0x1d440cb874d0e26 0x1d3424a8a090dca 0x25bc0a7840c824f) (w 0x1abc3a48109032a 0x2cfc0f884bf098a 0x114438986e50b22 0x10760c68650832b)) (q (w 0x1d3c29ec4d511e9 0x15ae24b872c8ab3 0x1fa230fc01d0541 0x1c4c0ca856b0ab2) (w 0x16e41924195824e 0x12c425a855b0992 0x18340a780bd0182 0x146c443885f122e)))) (q (q (q (w 0x1e7407945598482 0x1c4c120851b01e7 0x15ae3728751032e 0x15640a780bd141d) (w 0x1abc3a4885f122e 0x7c40cb82410a36 0x49c0ca87510ad6 0x1bf438986e5093e)) (q (w 0x130c49a833e824f 0x127e0a68b44832b 0x15663f788091295 0x14542b5c4910e9d) (w 0x23460c486508e5b 0x234432881151105 0x1bf405b86931297 0x23744e74a09824e))) (q (q (w 0x146450488d111bb 0x1bf4093872d0a26 0x1a4c4a581269413 0x49e50486fd048a) (w 0x41c34989e90ce5 0xf6c3d1494b8206 0x283e26a83869413 0x148a586c01513c1)) (q (w 0x7c42064b3f817a 0x217c58c8165168f 0x1b94357874912de 0x64c38982410a36) (w 0x1c4c08486fd024e 0x11c15e859e9693 0x100428082ed06aa 0x18a407080df01f6)))))) (q (q (q (q (q (w 0x161c2a485390bbe 0x2dc1ed82230b16 0x26ba023c519048a 0x7bc3d842ed8312) (w 0x1b940c4811504f2 0x27a457d85190ca2 0x64c4a580470d26 0x1d2435786fd024e)) (q (w 0x2002093cb490e4a 0x1d521aac1b9036e 0xfe4541458784c2 0xb2c16484a29297) (w 0x151e00e85468593 0x161a4d7c41d0e9d 0x25ac3aa4587824e 0x252c09f4b49824e))) (q (q (w 0xb1c23e81811552 0x12445a483e7130a 0x1d3c09387550e4e 0x2c7a2c3c9af0b0e) (w 0x2d263a9894b8a3e 0x8fc29080b711b9 0x2cea5a5c7130d26 0x14845a588371006)) (q (w 0x1d543898693047e 0x26bc37e8587024e 0x26be00e80408b0f 0x1b6a4b5c26112d5) (w 0x14843c84b3b8796 0x133e1a484ce9697 0x1e545a6c0810a45 0x1eec0a08562969f)))) (q (q (q (w 0x20e22b1c23d032e 0x137c3f44b5182ca 0x1d440cb871301e6 0x1c4c4d885210dca) (w 0x2d4e37e81270eaa 0x1fa458f8b1b0ac5 0x1c4c35787490ea6 0x183425885110b06)) (q (w 0x1b943a88197110e 0x8ec28584c509be 0x1c4c09387550a42 0x158e2c38b530dfa) (w 0x1b943a881971639 0x1a4c2908713047e 0x1bf42c387130ac6 0x1bf43f480f28ac7))) (q (q (w 0x3ce0c987130dca 0x2d4c07984d11361 0x3ce09385630eaa 0x64c0798b1d0d25) (w 0x1c4c29086fd0ac6 0x8ec0de850a81e7 0x49c3aa856301e6 0x65c2c3875081e7)) (q (w 0x158e37286fd0326 0x2041a382e30b3d 0x1e5448083a10802 0x14e42e985878bbe) (w 0x30429082230b16 0xf9c4c28747056e 0x1c9c35787490e4a 0x2dc3e049b18786))))) (q (q (q (q (w 0x14ac5a686088f83 0x152429c80e102da 0x9ac0f882230b16 0x1abc3a4872504da) (w 0x2dc1e187130dca 0x26c434987c10a42 0x161a070c7130dca 0x164c2cc854b0b96)) (q (w 0xc6c1ca416d8182 0x2d3c2a688090742 0x4b42d187f50ea2 0x1fa40fa81f10a56) (w 0x1abc3a4872503de 0x30415b809b0dca 0xc3c4d745878e26 0x614328874f0222))) (q (q (w 0x14840b6858704de 0xf9c4c28747056e 0x38411e823f0d26 0x1c9c35787490e4a) (w 0x3861e187130dca 0x75c11e834705fd 0x261c13782e30742 0x5b42bf88090a6a)) (q (w 0x22c4290854d0a9e 0x1d1c15b80c10f2a 0x1d2439283e7130a 0x7cc1e187270d5e) (w 0x2dc4918b0882db 0x2bec0b68693047e 0x158c07980e10ce6 0x49c3aa86e50dfa)))) (q (q (q (w 0x38638981090e26 0x142a079c51302fd 0x65c48b416d89a2 0xbfe46880e083af) (w 0x97c13b81150ca1 0x158e07081270eaa 0x147424888dd0df9 0x8ec37e80b70ea6)) (q (w 0xbfc2b186930e9e 0x9cc1078a7a8ac7 0xbfe17f80e10ac6 0x38417f84f50e9d) (w 0x13ca070c1270eaa 0x3843654127901a 0x14442cd899481c3 0x109415d844085ff))) (q (q (w 0x2cfc29544418842 0x161e10882748ac7 0x133e25884cf0969 0x142a2ccc40b11d9) (w 0x123425045a387c6 0x1562406c47d0f83 0x1d52468c3c90182 0x248e29086fd1682)) (q (w 0x67a4cac5211631 0x217c59680bd0af6 0x6140b2838f139e 0x14444b788350a76) (w 0x14841208109105a 0x1d24392872d0a26 0x7f437e81cd0d5e 0x1b2c07084a70ea6)))))))) (q (q (q (q (q (q (q (w 0x2cb22bdc7551246 0x13fc0b78533071e 0x22fc3ce896f0c52 0x1c9408482410a42) (w 0x1d4c37e86af0e92 0x7f42bd8ab70ea2 0x15ee3aa87531246 0x1cb606087e111a1)) (q (w 0x3823f0c18d0941 0xe5241ac57b0d86 0x29c21cac55d0b8e 0x14844c1455d861a) (w 0x171e37e87550482 0xbfa468c5211261 0xc1217fc52111fa 0x1dc16a82a70616))) (q (q (w 0xf5c1e989d10b62 0x18a42da80c105fe 0x49c3ce863b11ba 0x171c468826b03de) (w 0x1abc3a4872508a2 0x1bf43aa82410a42 0x17ca16ac6cb0af6 0x108422082bb1652)) (q (w 0xbfc55584050f4e 0x1e743ee86290bd6 0x272c0f78147024e 0x1d342e388d104d6) (w 0x14843a4872505aa 0x139437e87550482 0x1b2c41a87510af6 0x15ac36541278e26)))) (q (q (q (w 0x1c4c08481270577 0x2abc5478a54824f 0xbfe0e1831685ab 0xc5e070820514f5) (w 0x239423e841d05a9 0x164216ac0e10e4e 0x15ae0d389a515ba 0x17dc41284711539)) (q (w 0x201c3a58405110e 0x1d342b58751083a 0x384290831705aa 0xb1c52b42d58e9e) (w 0xb5438943178942 0x81c07042d5824e 0x49e09382d51216 0x1b2a16ac0890f99))) (q (q (w 0x6e45224127824e 0x4bc211441d89be 0x13ac1a784cc8ad7 0x15ee2d5847a899b) (w 0x128a23dc2e708f5 0x2912187c445061e 0x17dc22e45ab89be 0x171e20285b1910e)) (q (w 0x79a093c2bb024d 0x107a15dc1b9037e 0x124436545f3854e 0x3841018126906b) (w 0x1a22468c12712c6 0x15e40d048dd83ea 0x15e60aa85f08343 0x30e29485450185))))) (q (q (q (q (w 0x14a613f828306d1 0x61409781810025 0x48c02881a08a8b 0x17c61e485008343) (w 0x197a47ec15713b5 0xb2c00f49238706 0x25461e48950935f 0x26b641e89ad0cd1)) (q (w 0x20f641e886b0cd9 0x13c2259c6450965 0x21ae26f86458426 0xd962e983650741) (w 0x26c632d847d0cb1 0xd9631d83651195 0x295612b8b170a11 0x8d2538c20503d1))) (q (q (w 0x26aa54ec50d0756 0x194a232c02b08ca 0x1e124d5c6610792 0x1d72557c69d0496) (w 0x266258cc69d0172 0x2c6e059899984aa 0x1da58ec2b506f1 0x1cca1eac3d907aa)) (q (w 0x2c7e1418729113a 0xd925a0c1a314e1 0x64c48b43658182 0x1d1c04286e6969f) (w 0x2d4e05f859e8e8f 0x13f428082eb12b5 0xa34143842e92b7 0x26664cc84f096ab)))) (q (q (q (w 0xe8a496c1ab1259 0x1e8c5abc80905c6 0x3525acc3c7110e 0x2b8a5adc003000a) (w 0x8ec4c14b5d8346 0x2d8606086dc96bf 0x3a25b1c35d07d9 0x3aa5b2c3e100ea)) (q (w 0x26e25b3c07304c2 0x15040434b698786 0x8140d38ac096d7 0x1ff448e800e96db) (w 0x2dc6017803c96df 0x3d61d180f50741 0x240a5b9c2130fed 0x1092481c51308fe))) (q (q (w 0x6ac11a4b758552 0x219e43384f296ef 0x20ea46ec8dd0d41 0xc7425a483b821a) (w 0x148441d4b79832e 0x1da439b87a49077 0xf243ad4b7b8d72 0x1f243464b7d8efe)) (q (w 0xc6618c859e8f93 0x1a325bfc1030d19 0xf2c45a4b818796 0x2e1606487d89707) (w 0x1dfc3bc84f50ef9 0x2e260818640970f 0x12fa5c5c25d1489 0x2aa5c6c1b9038e)))))) (q (q (q (q (q (w 0x14643c24b8f86da 0x2e4e12789489723 0x26f25cac25d1291 0x40c30449bd822e) (w 0x2474044800e972f 0x20c437e491d83d2 0x2e6626c8a449063 0x2e6e11a87fd01a9)) (q (w 0x2e7608481070cd9 0x2e7e08381030cc5 0x9d4139818f0231 0x2e8e1c9870a9743) (w 0x2e9632f83930c7d 0x1e2a5d3c2071215 0x19aa5d4c6830726 0xfdc51b4ba39746))) (q (q (w 0xe143aa4bab94f6 0x45413c4bad8d06 0x2ec6083863e975f 0x42e33e810b0d39) (w 0x1a925d9c115133d 0x45446846a584be 0x2ed608a803e91a3 0x2ede38680c10ec5)) (q (w 0x2ee65d18b971469 0x169a5ddc2f507d9 0x1a825dec093012a 0x1af43b6878b008e) (w 0x1bfa5dfc70b0e7e 0x27a45c44a399472 0x2f0e4de86589783 0x225a5e2c0b90dfd)))) (q (q (q (w 0x2b1450a48978112 0x1a525e3c7810ef2 0x1d3a5e4c6090f2a 0x1d325e5c67d070a) (w 0xe1437e4a87950e 0xe143494bcd8cd6 0xfdc2ce4bcf8cc6 0x2c3e08f8b0e8b3b)) (q (w 0x49a4ddc4931375 0x123c18748d191a2 0x2afe02e8abe861f 0x201a421c5191085) (w 0x144c0c04807892e 0x11e620b847897a3 0x179a2bdc4170af5 0x40c02345e790c6))) (q (q (w 0x254628c8950808f 0x17c2565cacb046d 0x123c2ee45f18a32 0x1cb628c872c8bbb) (w 0x1dca189c29d0625 0x1d3a5e3c783178e 0x1fc3044bd38712 0x2f5e14584bc97ab)) (q (w 0x1c924eac25113a9 0x125c0094bd98a52 0x29741194bdb8a2a 0x1bf61c186fc94bb) (w 0x122a0cec0010339 0x20925eec49502ae 0xb2400f44898912 0x2f7e10189628593))))) (q (q (q (q (w 0x197a5f0c49508d1 0xe0c3aa4be3822a 0x2f9e0c4888297cb 0xdca5f4c4910911) (w 0x93c1394beb850e 0x2fbe0d181e697db 0x4c5f8c1890cb5 0x2fd60c9804697e7)) (q (w 0x1e4c5fbc1170cb5 0x2fce1018bf304f2 0x258e1018be312c5 0xeda4e7c0c1139d) (w 0x257415043b7866a 0x2f8e104827892bb 0x2fcc5fccaa70025 0x1e0c1c1874e97e7))) (q (q (w 0x1bf637e870a97f7 0xa8c25a88750849 0x21d61bb837b062a 0x2faa5fec1af15b5) (w 0x68c52e4beb8516 0x2ffe202887494bb 0x17e2600c1b315b5 0x28cc51288c902f2)) (q (w 0x4c59181b1106e 0x131c4a841798a2a 0x1de418a85ae944b 0x2fec546809106ee) (w 0x4c3b98ac50f02 0x5e60bc85af8f26 0x139c2818453083d 0x1f744a886290bd6)))) (q (q (q (w 0x2a343bc889f0f3a 0x1d7412083c90026 0x1c743c287730e0e 0xdec18a83350546) (w 0xe0c093809106ee 0x2fcc3c981790b5e 0x55412b8ad082f3 0x1a340628b8488a7)) (q (w 0x6bc00744e78206 0xb52519c2350b5f 0xddc09342d58122 0x2445dc4b858706) (w 0x101410f4bb980f2 0xc5419a867b0cfe 0xef41dd82cd05b6 0x2ee45d183e71196))) (q (q (w 0x18ec29c80790122 0x87e443860d0bee 0x2cbe24a8159165d 0x39a5dcc32d0981) (w 0x2e0438a4c038222 0x2dfe0848b7e9703 0x1c62602c3e70775 0x4243ec4c078212)) (q (w 0x1c6c55a87149813 0x139e08484e69817 0x1d741c9821f17f5 0x18ec29c80790f2a) (w 0x115420f421f8e0e 0x89c11e81530876 0xe9402682a3122e 0xc542b6853106f6))))))) (q (q (q (q (q (q (w 0x2fec5c285a500ee 0x2d6422ac38b071e 0x1ae43ae88d70182 0x18ec2e987690e6e) (w 0x1f742f585110a76 0x2fcc38e8b5d0e0e 0x10145978778981b 0x2c14207878110ea)) (q (w 0x2d7410f8c0d17f6 0x221c3ee860d0bd6 0x95c519421f8ee6 0x21d630d800d02f2) (w 0x1d7406088a10749 0xb545c28315066e 0xe2c1c7879317f6 0x2fcc31d85d30706))) (q (q (w 0x186c02287690d72 0x5e410f88750e0e 0x1e45ff421f8026 0x232c3bc860d0bd6) (w 0x2fec56c88870fba 0x5e4229840f0f02 0xa405987730026 0x11520bcc21f004e)) (q (w 0x174c29d85eb00f2 0x14443ee88cb16b2 0x1ae45f9871d0c76 0x1d7438387690e6e) (w 0x1345a844538166 0x265448b8b3903fa 0x32c34e823f1076 0x5e438388cb08a6)))) (q (q (q (w 0x1cdc35c8bf30e3a 0x87c05987730ed2 0x114e1bb8bfa82f3 0x265459c81fd16a1) (w 0x114a0fec23f1076 0x5e430d805b00c6 0x2fcc38e8109043e 0x87e1bf88a082f3)) (q (w 0x2ab20bcc1790f05 0x12d2229c343053a 0x4a22ac123024a 0x114c1bb487582aa) (w 0x24ce49982a088a7 0x28ca556cbf902f1 0x260c0bf49a39346 0x28ce08880aa9307))) (q (q (w 0x277a2dfc0650b7d 0xb1405649df837a 0x2d46084871295b3 0x2d7606580c71811) (w 0xfb25ffc4051571 0x745784c0d911e 0xbc0118b65007e 0x2bc60c6800b13b6)) (q (w 0x1cb218cc3210631 0x2c12607c5890482 0x92c3454c118126 0x30560aa82389827) (w 0x27da5dcc4d71771 0x22ac25049f78126 0x305e16182b49157 0x280e3c68beb1405))))) (q (q (q (q (w 0xb7260cc2c106e5 0x20f436f4c1b88fa 0x307628b8784907b 0x307e3bf8a6f0ec5) (w 0x2ec610c92714dd 0x1a3438d87230a2e 0x2ee39086f70e2a 0x602611c5170f05)) (q (w 0x3041d04c25885a 0x30860608c20984f 0x19b2614c927184d 0xc4c5dd4c2b8726) (w 0x22ae0c788aa8627 0x1c52616c1090e35 0xc546134c2f8212 0x30ce12d85869863))) (q (q (w 0x1a5261ac18d0025 0x3fc3364c378202 0x4143314c398d1a 0x2b7e5a78ade9877) (w 0x14440fa859b1389 0x30f63b0851b0dce 0x1e3e4c3807d0f1d 0x30fe14d829d07d9)) (q (w 0x30f4060824115bd 0x192a61eca950c96 0x12840c28a9512de 0x164444783ed05f2) (w 0x2bb44448c3d116e 0x240261ec3130786 0x19642c982d30b96 0x4dc0c081851396)))) (q (q (q (w 0x1652620ca950786 0x614621c9cb181e 0x223c1f682f90942 0x2a545768c410b22) (w 0x192c61e80130626 0x30456f4c3d8ca6 0x90444483c31883 0x311e0c68806988b)) (q (w 0xbe461a8aed0941 0x164444783ed05ea 0x311441687610bba 0x30f444483c30482) (w 0x3086610871a8bbb 0x22241e185dd0e2a 0xbd41ab83ec8bbb 0x131423884a10982))) (q (q (w 0x1404281818d0326 0x14ec31480130446 0x30453785d50b96 0x30f444483c3185a) (w 0x30f657682410bba 0x30f444483c31841 0x30322eec5dd185e 0x30361fe840b05f2)) (q (w 0xd3c184830b0d91 0x2402610c9510f46 0x31264048c3d8602 0xf0c625c8870f7a) (w 0x54c46f4c4d9112 0x25ec03b80550ade 0x63448183ed068a 0xb3c18a88bd0026)))))) (q (q (q (q (q (w 0x90c4808c27071e 0xd8c4438adf1012 0x114461f84a70786 0x23122b7c0c1181a) (w 0x240c1f68c4f86ba 0xc5445e8013031a 0xf0c4438809184e 0x15bc3908c0d187e)) (q (w 0x1c5c3878c4d152a 0x15be2ee8889188a 0x221c4ca87ef12d9 0x240e17a89288bbb) (w 0x90441685dd0ec1 0xf0c2b78715185e 0x2424613456f9112 0x24f45dd45dd8182))) (q (q (w 0xbe44894909916e 0x2f045d8491385ea 0x3f411d899f1253 0x15bc1e18c4b15be) (w 0x9c43fb493d8182 0x24f25ddc48d1206 0x22ac329493d8a32 0x123c1e187a3060e)) (q (w 0x3f44cf86529157 0x22ae1f8825b1156 0xbd417c8aed10e5 0x22ac2c8888f07da) (w 0x63c5da48ab987e 0x194c5dac2fb05ea 0x24242c8888f07da 0x2e92455c3f11156)))) (q (q (q (w 0x13040db89bf13d2 0x244c1f6835706ba 0x22ac6068c3f07e2 0x26fe2b7893d0a32) (w 0x1b4c3298471109d 0x1e8c18383090616 0x221c3f787570e52 0x2d8c278484f8a32)) (q (w 0x19d43298215176a 0x26fc272884f020e 0x24f428c88ab091a 0xfc425383c30ade) (w 0x213e4938c1e8adf 0x22ae4438c490f45 0x1c8c084893d8ec6 0x26fe2b783c31112))) (q (q (w 0x213e53c83c3109d 0x1a0c33081b71379 0xd5c1ae81070982 0x303448983ed127a) (w 0x30fc1e18a79109e 0x26fc2b787630182 0xfb45da8660909f 0x2d8e1ab8c4e927b)) (q (w 0x15bc4df884f127a 0x90438d456f87e2 0x221c4048adf14de 0x1c72427c3c30182) (w 0xf0c6118c410482 0x4c40ee493d8ade 0x62400941f783ee 0x2e925dac277137f))))) (q (q (q (q (w 0x9d2089c1150226 0x8ec18a81131186 0xfc41e18adf0742 0x30461188871012) (w 0x1d72461c56f127a 0x213a461c8c30ade 0xafc2f9493d981a 0x2b7e1e18c308be7)) (q (w 0xd1c02a85f312f5 0x5340608c2711be 0x119c23587190806 0x105c12082e105e2) (w 0x236428083ed08e2 0x144c22584c506ba 0x213c61f8adf117a 0x1f7440487ef0bd6))) (q (q (w 0xf0c1b1893d110e 0x156461856f094e 0x15bc02a851b0e39 0x119e2c4872c80ab) (w 0x109c25e45f38a9a 0x283c02a472d89da 0x1cb41b940559186 0x15bc02a875c8e5b)) (q (w 0x213e60e878a80ab 0x1562b780550f09 0x4a2b7c1011875 0x263445d48c38316) (w 0x1a6a49ec77f0b22 0x221c404889d0db6 0xddc03c8bc8931b 0x18ec29c898d062a)))) (q (q (q (w 0x1ede15787b695bf 0x22743be83930cf5 0x203c5bf8ade983b 0xbd4576893295bf) (w 0x16444ba83ef0536 0x2bb602a89371267 0xf0c5768adf0eb9 0x25742c888ba95bf)) (q (w 0x2024613831512bb 0xfa41f583c3110e 0x1d7456f880f00aa 0x127c1124adf97f2) (w 0x2bb61e188aa893f 0x160407d4c31901e 0xc3e0c6830e8b03 0x2dfc18782611731))) (q (q (w 0xb1a61dca950026 0x2a2620c513031a 0x12f2622c06f0116 0x2024613831509b2) (w 0x261461d8591110e 0x2dfc40780550786 0x13448b4c3b9862 0x2bac11f81fd1196)) (q (w 0x1d5c39481fd8d2a 0x1f52624c7610d62 0x31140218aa9005e 0x4c00e818d0222) (w 0xc1c51b875d0ca6 0x1d84289821715fa 0x1c546178c49130a 0xf0c56f880f1876)))))))))) (q (q (q (w 0x12341634adf80aa 0x25d41f742c788fa 0x25d61fe840b05f2 0x1c52318c29b0c61) (w 0x1d5c358876103fa 0xc041d141fd8e52 0x203c57681fc9877 0x1e44248c2683fb)) (q (w 0x212631d88d70ba6 0x194c3ae818d058d 0xfa41508c310026 0x2b7c02a81fd07d6) (w 0x244c1ab83ee83fb 0x11f41fe8631117a 0x174c36d869c87fb 0x30dc38a4aed8c76))) (q (q (w 0x18c445e831515da 0x203c1e183fd12ea 0xff602a8adf03fa 0xa8425c82610b41) (w 0xfa41f5847d091a 0x1686084871c8973 0x2b7c0fe83fd0972 0x11f462043fd80aa)) (w 0xa8400985a10973 0x2a545bf83eb07d2 0x15456f81fd07fa 0x3fb))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220456510832658),(9,174),(17,6494024117452704669832),(22,7453250304037310570635),(35,37782621509041917975085085),(37,9003105606939157643476),(42,76171292748756839694876731),(43,8117414157133615882380),(48,103366643761299),(52,69289822828894851084498636427669774362),(53,1747442836518903826),(59,15052993570294320398402),(81,8892398125846535667906),(82,626472924476854018960980017339),(83,16712106163),(93,5111781309109910588116394880761920),(97,27203266172774358056132626),(105,107214867234971),(107,119859250954395),(108,122060556427459),(112,117660227911766),(121,122607359090858),(122,856689267492560266759206354970),(133,131951865561121),(135,35737819283481),(137,136352395174045),(142,72844311567401956903420048),(147,117660630597718),(150,1819509227992186914),(153,161635054714919),(157,1040432681274515591),(162,891425031574011810672575840326),(168,297269464196800530),(169,163834346438699),(174,8966104026352293486731),(182,1139547611231649980),(187,8191223666821565898919),(188,74962256289212361784475776),(190,8781708627814328426662),(202,8966135553199758000274),(206,2435231456198285082642),(207,1378164161762451474),(208,513446645296685083),(235,4722884429816101527578),(251,11437526317883373985814),(254,614091709883532988581238276155),(271,30226503189641548605440018),(280,6936818046012461760659),(317,9335124487216131956941),(329,100957333674372041076719688),(341,11806713414681264324640),(345,8781690634858845749382),(346,126457260597382),(349,12685074598),(355,1139543212648112304),(356,8892402597006006100102),(360,139104932823227),(362,6752197464743073595478),(363,213858904277035),(366,8781713157805590659276),(367,8634076146023963771018),(372,183624683593798),(374,869298093920854161),(383,16980476089),(391,1085494517279613073),(393,1135028616763678864),(395,76473450493255290010960048),(396,284756435391235138336974192674),(402,12470404365078758055954),(403,12470512451469814947858),(404,12470512453668838203410),(414,1089990970954121427),(415,981902380739747986),(416,1103514963975757970),(417,1089990970819895442),(424,25942769225120824250132077078459047057749014978586),(426,132504104624303),(431,9150666055327894225062),(432,9003002017000365203609),(434,4722780864068981317664),(439,73752592532275843088703636),(442,1139516821147566234),(446,122060220686486),(451,16712106177),(458,297135835747199956538173702168),(470,986391685037965469),(475,8966117539901095993546),(480,999919527893614667),(490,15052993575241854238749),(494,2515266406971510306941989988876316),(497,1139532216458084546),(504,138553297944732),(505,103916131205270),(515,194620672491619),(516,194621209395299),(518,450386903725047842),(519,16242229475),(520,16242262243),(526,1139547611030438067),(533,128106460790951),(538,70730720759141332610760839),(541,299613227610234533880162254882),(542,13208413748962376736809),(543,31738066351074600693334050),(544,108816532174561988472799270),(549,1121530463741853896),(553,599232500440088165882096926854),(554,203417369329699),(559,136905573720217),(560,9335146994218279608473),(562,15906463915),(563,15385679000908801212475),(571,12550750362),(572,4021867631413578498082),(573,1639378441399263276),(576,450393501734363176),(580,76171477306280565729444016),(581,9298240007917839073450),(589,8892402630545473134762),(591,94909458278090400059498522),(594,9150670557826466250928),(597,940873120095320660024565923891),(601,576524531696025650),(604,76473450479737344772923537),(613,1675405039932162132),(614,931043344366755122988932988984),(615,112443752373287390525800498),(625,1139545409590984898),(627,864793943195303969),(634,139104932995265),(647,1139540462862303411),(648,3539072),(657,213859441066002),(658,1071953480082595975),(659,216058464321554),(660,188022327369750),(661,1747451633954258978),(662,282280554242609088729612304402),(663,222655534088210),(664,224854557343762),(665,1842027226129039394),(666,3449143),(667,3481959),(668,3514655),(669,3547451),(670,136905507086567),(674,15972311079),(675,9187383860203925741713),(676,3514653),(677,3383583),(681,1121496924475826326),(682,2351232),(683,921139219441970303187357958226),(684,8458366497383761163934009743867930),(685,1805998429110075426),(686,1085484072456175761),(687,3187043),(688,1004405532986228875),(689,30225580726320028983771163),(690,3285287),(692,576524531696156754),(693,1612380482799722566),(695,85772108046369),(697,16443203738),(698,34458075451054093767082002),(700,846779546028187787),(701,4575283464423747158050),(702,3383607),(703,4722780858017976107030),(704,2066283055127843782678),(705,3547447),(707,136902151209120),(708,3416379),(710,14020088512500852293692),(712,15705358563),(716,1139547611231772903),(717,3547457),(718,133605361377415),(719,30226244885683271100547090),(720,16107700257),(721,9335151500016058122428),(722,14942313105852063088706),(723,124804368777350),(724,136905506832567),(725,1139547611030438076),(727,7158178974346951868550),(728,576519582752784426),(729,3481935),(730,3514703),(731,3187027),(734,3383639),(735,116010826260627),(737,3514711),(739,4722884455657577725994),(740,80273610948643),(741,3383643),(742,15772475614),(744,3948044635120968810538),(745,3514715),(747,73753441131996094210474075),(748,80273610948675),(750,3394610782212651966506),(751,3514721),(752,80273610948709),(753,3911160127781303812130),(754,1035908187906162790),(755,8191340768109532520602),(757,3449191),(758,122060220710935),(760,1711436585662898236),(761,10589525541744317792315),(763,3416427),(764,16443203754),(765,1094503917638443206),(768,1085494518957662409),(771,1089951383434608754),(772,1288061931168702486),(773,8929296118143069323378),(774,3416435),(775,3449203),(776,35063091961364546388115530),(781,131951194357894),(783,7822338328239730204809),(784,3449209),(785,64383048328715367900954771),(786,702641815480746012),(787,1116972981198831736),(789,576529479028670524),(790,1053922586415644778),(792,121510666248348),(793,7674566194725924208775),(794,71939757254709658328088714),(795,139104933019868),(796,3473536),(797,3506304),(798,80274013634694),(802,16712106137),(819,1139540462862344349),(835,16712106167),(850,1139516820946133137),(865,16712097975),(868,36272091640008665385730114),(871,116006866083914),(872,1950108670390173718),(873,517250467903357363642553964616032482558018),(877,12765561280206010277917),(894,136353804664890),(918,75264635376620354330616018),(931,981902378725490711),(966,133605361377478),(967,38688024574643932191997977),(968,576496490458251296),(969,16644964504),(970,1288079525166710806),(971,102816283074587),(972,1094496769671618707),(973,1121529913046376658),(974,3383424),(975,316949224343213723158590046230),(976,576527280542384184),(977,70374918848544),(978,247613398103517356856353030178),(979,4722884455657577693222),(980,130857723322563),(981,3547423),(982,828762948495417479),(983,131956026343517),(984,576491542320398358),(985,1080949676838461499),(986,108205613165563492789141574),(987,999917328266371207),(988,8965991420966902775942),(989,11437526296992653131814),(990,68725584298016),(991,999917328803635350),(992,1085497268340654256),(993,1139543212648366288),(994,1139547611231568050),(995,9335137999664885547210),(996,7084400972808057208860),(997,136905574195401),(998,963850593868234838),(999,707150362641645626),(1000,2842939),(1001,105565599572026),(1002,981864992377716826),(1003,1134987379708313724),(1004,864771402066083904),(1005,837749804301860922),(1006,3440768),(1007,316932297130984129881297854486),(1008,8892402629995650211985),(1009,16712081609),(1010,2547999),(1011,819735405792378934),(1012,9150548936445525671993),(1013,1040432131183337622),(1014,136353804632118),(1015,3416445),(1016,9187347831406638301320),(1017,14315123807345938333762),(1018,139104933011640),(1019,16712097976),(1020,1139516821147631770),(1021,846779546229497995),(1022,103366643826827),(1023,1062978718233223343),(1024,1085473625686343855),(1025,1139547611231699122),(1026,1094504467595583658),(1027,127005875372207),(1028,3416411),(1029,139104933011688),(1030,1139543212648169648),(1031,16644571265),(1032,136351656714294),(1033,16711655608),(1034,127005875364010),(1035,1134992872366907451),(1036,562985690770702365),(1037,8929061886975671803965),(1038,130857387450534),(1039,95667310641286),(1040,1071959527463968907),(1041,999917329071677587),(1042,9150670558927857172656),(1043,16644964481),(1044,103366643867818),(1045,842274297670213779),(1046,38690238458672697787777056),(1047,130853629116465),(1048,963872585308356635),(1049,12550873242),(1050,132507191918678),(1051,16040878255),(1052,3689646076509257220114),(1053,35738087718941),(1054,9150449851754151936057),(1055,76473745663678469178458306),(1056,3121467),(1057,1711436585663037469),(1058,1071985919098314891),(1059,1139543212648317098),(1060,64987068291450843068588064),(1061,1071985916481241263),(1062,139102985822269),(1063,1135043461646393468),(1064,1116999922856960055),(1065,13651108582383788974135),(1066,8191322758108935299219),(1067,3481963),(1068,16980476124),(1069,139104597278913),(1070,11585073225236054728730),(1071,562985691509047338),(1072,1085498366039531625),(1073,122060489121946),(1074,8929264585249767743689),(1075,13208990254245236981830),(1076,1139544860908855483),(1077,16980582553),(1078,1094495120404332698),(1079,7084252354570109820987),(1080,1071953480082743435),(1081,74962293218737005958660296),(1082,12550758539),(1083,16712114408),(1084,2040040),(1085,8634112159971199967296),(1086,102816619405466),(1087,1071985915675852939),(1088,1914089222441615402),(1089,12953452704),(1090,1094477526070509718),(1091,3408000),(1092,16913006721),(1093,1094477526070411414),(1094,1094496769940316310),(1095,133605831188693),(1096,999919527894032538),(1097,1288077324331466777),(1098,1094498968359362743),(1099,101167351931027),(1100,1292601818639646749),(1101,576511335945879578),(1102,576519582350270546),(1103,68725584314442),(1104,30226503176130749723328530),(1105,1099011915513651410),(1106,122060219768855),(1107,16712106173),(1108,11806479192865420607517),(1109,576511335945691168),(1110,9187564047074940551344),(1111,106115221397657),(1112,3394610777814538125334),(1113,30226503189645946920697890),(1114,1558304301117038621),(1115,76171514199766513923891408),(1116,1558314196654440474),(1117,16309305554),(1118,8486502191235264479426),(1119,563016481593065532),(1120,118211594469399),(1121,16174817457),(1122,136905574211794),(1123,869297544366366874),(1124,1094477526137757862),(1125,70370891874326),(1126,576510782230208534),(1127,85220741349398),(1128,963872585375948886),(1129,10551947485560669921312),(1130,1288059731944095769),(1131,576510784042172438),(1132,576529479565672540),(1133,133606435250386),(1134,9150404801458388541468),(1135,576493191252230170),(1136,106114684551321),(1137,134156727894201),(1138,16175161566),(1139,1121529913986040008),(1140,1288077325875019802),(1141,134156727763091),(1142,139104933011682),(1143,136905574113481),(1144,71939646596776410226426050),(1145,74962256325246109491986630),(1146,136905574195431),(1147,995415927595483293),(1148,71939609680754869359984774),(1149,136902150955161),(1150,1085496715363344529),(1151,139104395952333),(1152,1558296054712582203),(1153,1085498366912733360),(1154,1139544862318362829),(1155,73449401725068866288173190),(1156,623997044398305785206686851290),(1157,16980582584),(1158,8670969634171383144587),(1159,1396163716999209010),(1160,1067475172176052429),(1161,74962293205222907937661128),(1162,1094478076094898330),(1163,576493741612089370),(1164,873796744135131270),(1165,4722776358269995270214),(1166,7158165463548002771082),(1167,106114683740217),(1168,136905573802167),(1169,16644178007),(1170,96718788228419618752167965),(1171,2842752),(1172,12953190433),(1173,139104932954300),(1174,1094503364929478830),(1175,8633918497494601515146),(1176,2629760),(1177,344406966321081348933933532196593521410204),(1178,133605831123122),(1179,16175128798),(1180,1842020080779804695),(1181,123617277192009961460531234),(1182,623995230677485372058953810011),(1183,247614305093047990156351782930),(1184,576519582350270493),(1185,1558314197728321565),(1186,576496490189815840),(1187,100617327788182),(1188,106115489857689),(1189,544971292731113504),(1190,134156727763131),(1191,136905506832571),(1192,68727262109756),(1193,576496490458316832),(1194,1292583676697788442),(1195,4722884447410435317786),(1196,1666466560019808338),(1197,517250467903347457704092858406200857395266),(1198,601709589444465028616947335362),(1199,139104932995303),(1200,12282282134),(1201,1116998822742171768),(1202,139104597278905),(1203,9335151511563212128460),(1204,122060220317779),(1205,139104530170013),(1206,114857139918467956908458041),(1207,562985691509030944),(1208,1558314196654506013),(1209,139104530301116),(1210,5132051339615880605609152222871708),(1211,8781713157805590683853),(1212,901329760961706433388141428779),(1213,282280555275775397087943393298),(1214,116009685147786),(1215,16712106041),(1216,16980344941),(1217,71937543393178543997812768),(1218,1139532215182966941),(1219,11806492703664571342873),(1220,6973711533054328791094),(1221,999917328065290393),(1222,70727916408118140046295099),(1223,4722929499351238410332),(1224,14905419598461042745378),(1225,5030631864864080928439485368787144),(1226,4362567736),(1227,8929224050653896802502),(1228,1121499123901767834),(1229,1540294300318351379),(1230,16712081639),(1231,1085473625686147217),(1232,9335137974920840192145),(1233,58639839069354977142194310),(1234,139104530219186),(1235,1121502421899804825),(1236,34457706651298202059554834),(1237,138553096011869),(1238,1116992773347090489),(1239,128102769434758),(1240,139104126894186),(1241,1058448728716075162),(1242,1085496717980950733),(1243,15973703895),(1244,139104396075228),(1245,1094503917571096746),(1246,1085473625417654417),(1247,12953460881),(1248,16711999689),(1249,114852675792881974466011165),(1250,96718788498638895130804256),(1251,136904768495769),(1252,70428452388231530365247638),(1253,11806479192865622065184),(1254,130853696299051),(1255,94909458282657223753039931),(1256,1842008535437951003),(1257,1639378441399312428),(1258,986394433816969373),(1259,1139540462862295197),(1260,8781699644807752057007),(1261,132502896590993),(1262,1058449279075868826),(1263,16980345011),(1264,8781704123664878059658),(1265,1085498363825406097),(1266,133603280773290),(1267,8670987648018593210506),(1268,12953297049),(1269,1094478076094660755),(1270,3506241),(1271,136905506963643),(1272,614091106047866526267778638024),(1273,6899906535768877908119),(1274,114852675792886373519163437),(1275,999919528229396627),(1276,1094498968963571890),(1277,133605831172311),(1278,102816082509963),(1279,132502963740842),(1280,1040432681274695830),(1281,73450766937270304405881036),(1282,9335151499467107565724),(1283,111829918476942290041921591),(1284,576529477149130781),(1285,11437499272096421175334),(1286,139104060145843),(1287,16712097985),(1288,8781690634855624401031),(1289,13208990287230585815110),(1290,13651113095330943262770),(1291,133055739748507),(1292,15772115115),(1293,1958123),(1294,1925342),(1295,119856968712225),(1296,131953878859803),(1297,1071957328373563527),(1298,563016481593057340),(1299,129205167063215),(1300,9298244511517399384240),(1301,12550873258),(1302,1099011912359174291),(1303,995415378779332754),(1304,138553096110173),(1305,6789108968389319229585),(1306,136349912072220),(1307,136354072821850),(1308,981886983817895994),(1309,1504261105521393734),(1310,1094496769671348371),(1311,968374537145409671),(1312,8486321992267675230262),(1313,30226503189645946853589026),(1314,1139544862251368636),(1315,76473561182700542774075563),(1316,9335133471323024908448),(1317,1071983716652630151),(1318,8781708649256550097071),(1319,995413179554291858),(1320,1071983716719779975),(1321,1071953480082710663),(1322,1139540461117464759),(1323,9335115465721481019580),(1324,8191345281055142944907),(1325,35737886392352),(1326,6936818046012461818031),(1327,16443203723),(1328,7416311777694326096017),(1329,1139531114798727325),(1330,1139516821147680944),(1331,139104932954299),(1332,576524531696156722),(1333,1139544862318485692),(1334,73753441096000287909757084),(1335,1558304301117038618),(1336,100617260572822),(1337,599232500440088165886258208968),(1338,72846525446946367144100034),(1339,139104060145757),(1340,16913465473),(1341,16644751512),(1342,14362542201),(1343,1135035757280059467),(1344,134702523932838),(1345,15503966383),(1346,8597218688323167076546),(1347,128657222991978),(1348,133051108442199),(1349,96768768655403),(1350,15772401839),(1351,129204428857483),(1352,9187478466036227449016),(1353,828750302903738504),(1354,12886081569),(1355,138548935098401),(1356,100617059221639),(1357,37783211921949165929889821),(1358,76473265958251212253388978),(1359,13208386729564038815782),(1360,139101174431920),(1361,139101174423728),(1362,106115490046128),(1363,16175055023),(1364,8781704123664945242247),(1365,130853696299047),(1366,9150621010532305518720),(1367,1135039057962213437),(1368,1121530463808970936),(1369,8117414157133615931532),(1370,1558304301049856026),(1371,9298249001915302977622),(1372,1630361895557619754),(1373,1085496715363352751),(1374,981870491076845706),(1375,103366643605651),(1376,968375087236792473),(1377,13651113095330339184727),(1378,1135040163111444597),(1379,9150566931049000927325),(1380,7121289990348647784615),(1381,8154375214670621786268),(1382,1842008533760188443),(1383,8191345281055143190685),(1384,1094478076094898346),(1385,842270998262898835),(1386,1094477526137757831),(1387,940890953411425507378065145907),(1388,7416487435122425118868),(1389,968375087236792467),(1390,1040432681274720431),(1392,11437499272096421175318),(1393,139100771729562),(1394,1094495120404078731),(1395,1040454121281675399),(1396,9187577559523492561073),(1397,119857236893723),(1399,8486484121854260568154),(1400,4888602985113667842125120987603083),(1401,3948017612971300880406),(1402,1139516821147631786),(1403,1139544861982597307),(1404,8781686107067412504710),(1405,117659959230487),(1406,66526628151328),(1407,133051108499570),(1408,837755298705260571),(1409,589330189346628510163158818983),(1410,133605361377430),(1411,1396163716999208998),(1412,1288061932712206361),(1413,139104530219195),(1414,71939720181062680058085511),(1415,1819518574713471015),(1416,968380582781444234),(1417,136901614035083),(1418,16443244673),(1419,134703195054263),(1420,131956026343451),(1421,134702725046299),(1422,8486470663288422318214),(1423,1053962168162811971),(1424,869298093920878737),(1425,1990851),(1426,1099011913835569335),(1427,27808651491857247890653210),(1428,14942425704639981224002),(1429,1630397080600928330),(1430,15053106169082238533698),(1431,1058470171944280203),(1432,103366643630227),(1433,123617129618052973334986786),(1434,1914089222441812010),(1435,1522279351986053138),(1436,576493741612023834),(1437,1558295504352665629),(1438,562985691509096480),(1439,1751936542890541083),(1440,102816619372694),(1441,16712097849),(1442,130853629149233),(1443,30225543823830730227941410),(1444,74961296409915862293020704),(1445,35738154827808),(1446,1751936542622105623),(1447,806214706070511642),(1448,117660629778465),(1449,247615514018867605335282303003),(1450,130857454854339),(1451,15384998938672699645978),(1452,576510785250131994),(1453,119857237680263),(1454,8080538681735304495137),(1455,851277644942549024),(1456,837769592356388891),(1457,136905506922709),(1458,66196547657538609962229900),(1459,9335043381186522202265),(1460,139104396075101),(1461,14462634693044667080722),(1462,133605092679833),(1463,58639839069355527435075730),(1464,7674566196924947456136),(1465,16712097945),(1466,1612345298024849446),(1467,133603280773274),(1468,111829881506892948957519927),(1469,8854815499535557951528),(1470,1135035763588415581),(1471,12886179873),(1472,981890282352779328),(1473,190222692999197),(1474,8191300230214388465785),(1475,1053948423999258730),(1476,10470162465),(1477,1139544862251368641),(1478,16309305533),(1479,67405547493827958780666004),(1480,16913399937),(1481,106115422748825),(1482,139101174235289),(1483,157234122432534),(1484,1139544312495554748),(1485,8043627195683594010770),(1486,12886147105),(1487,10470228001),(1488,8892199941622528704664),(1489,136351925338170),(1490,16644243600),(1491,16980582583),(1492,138555109343356),(1493,136354408366170),(1494,138552827641980),(1495,869295894964707473),(1496,10201727009),(1497,1085473625686122641),(1498,106115489857681),(1499,1135026965348057115),(1500,1139544310817661106),(1501,616567590700050076572356976801),(1502,1022435325195247754),(1503,76171477058537498595442720),(1504,106113140916257),(1505,8892384591956029939818),(1506,981886977240703003),(1507,916151800548492188690220367922),(1508,10552519480646496944150),(1509,16107880600),(1510,117660227665978),(1511,117658214400028),(1512,122607359090854),(1513,131955757621273),(1514,10551929455767185498137),(1515,134156727894211),(1516,188030850195478),(1517,1892574),(1518,9298240006267967332527),(1519,106115154313373),(1520,1062978719843737770),(1521,869295345208918169),(1522,138552827412601),(1523,106114617442449),(1524,76171477306278366437310639),(1525,14899929283),(1526,106115422945456),(1527,102816686727334),(1528,131954348794031),(1529,136354341593271),(1530,54104042564169333536473117),(1531,131954348662937),(1532,1974494),(1533,16644964566),(1534,968376736571383955),(1535,13355960682153648021546),(1536,1094492919300546707),(1537,56825306493165181198278796),(1538,9335052420824926757018),(1539,126456722931745),(1540,864771402066083873),(1541,104580717454782197068726298),(1542,76171292811814381706494146),(1543,15385679000908801253435),(1544,1094495120404177043),(1545,6862891425685662310458),(1546,842270998598467723),(1547,128108541304966),(1548,999917328870809801),(1549,76473450493254742402875596),(1550,74962034576951023181193298),(1551,104581381609640741120475162),(1552,2596457950549216019802851891445792),(1553,136355549028477),(1554,8781690635407595012271),(1555,1558296054712647739),(1556,576511335945879611),(1557,105563317805120),(1558,128655746220065),(1559,119859653066785),(1561,136902150979741),(1562,16174686353),(1564,864776900563173409),(1565,1558296054712639514),(1566,1558296054712639547),(1567,138553297944777),(1568,8892393615649100128401),(1569,73446855637470453929738272),(1570,7932820613957418115208),(1571,1085494516071653521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2441957,get4 s2441957 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2441957 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xff61ab81bf1409 0x7f426887f50e5a 0x1644471472d80aa 0x13443fa872d15bf) (w 0x2b7a396c05503fa 0x1cb4576c985088e 0x7f426884ed0fea 0x148438e472d80aa)) (q (w 0x1cb650e872c9863 0x30de1b681b70f89 0x238c21383fd06f1 0x30dc26884ed07fb) (w 0x13443fa8adf0fea 0x134427687f515da 0x109e396805503fa 0x1cb6225847d05fd))) (q (q (w 0x13443fa863112ea 0x30c4424875c91c7 0x1124161886b173a 0x13b421388e3130a) (w 0x1541e181fd09a2 0x7f45fc8b8a83fb 0x2f6c45e442780aa 0x1d74413898c9093)) (q (w 0x2fe41e18849062a 0x14743b048498c62 0x1d744138c2891c7 0xf0c4ae831517f2) (w 0x15442483eb09ae 0xde2213ca1d084e 0xd545dc44d7984a 0x144c0c5890307de)))) (q (q (q (w 0x25765cf88aa9093 0x240a424c8490025 0x21240fe48c39186 0x2e52213c42700aa) (w 0x2574455884981fa 0x1541e1875d104e 0x9da213c1fd084e 0x109c12f818b0226)) (q (w 0x44e009805503fa 0x22ae07e8b211761 0x109c089825f1731 0x25ca089c05503fa) (w 0x27a43c9495d88fa 0x44c02a825f12ba 0xe1a089c1fd084e 0x1540fe811309a2))) (q (q (w 0x18c44ba891280ab 0x7f6086869c8227 0x2ec21c3c7b30e39 0x6e44014427933e) (w 0xa5c14c83ec8f67 0x15659180549227 0x257638d89410d19 0x213a2b7c56f1871)) (q (w 0x8a425f484f9846 0x263605c88d492eb 0x2b7e34086a10de6 0x29ba483c579120d) (w 0x174c184897b017e 0x1e8c44e838b071e 0x242438549ed93da 0x129c1e1836313da))))) (q (q (q (q (w 0x1c1437b87011112 0x242602a86f70212 0x196432f865513d9 0xf0c4f6c3630c96) (w 0xc4c45b8889094e 0x22de4168c208627 0x324576c0c5001d 0x2e2c12a89069717)) (q (w 0xc4c5c5c18d14a2 0xc4e1f88909091e 0x24241898b8b1529 0x194a189c3f1091e) (w 0x15418986ff1716 0x27b2189c48f07e2 0xe2c4bd49099112 0xc4e189801293db))) (q (q (w 0x2b4448a802715d9 0x2e5608486f69717 0x30fc1f682f513e1 0xc4c2c8888f0922) (w 0x2f6e44e870493e3 0x19224f8c9f10025 0x1541f68903031a 0x12441898591111e)) (q (w 0x27c4189859113de 0xd5426043138026 0x240c1f6835706ba 0x4c0c5849113e3) (w 0x113c21a43138626 0x3142d34c218272 0x30866108579120e 0x3082484ca951211)))) (q (q (q (w 0x22ea610c70704aa 0x125c5418c211326 0xfc41898c3f0026 0x17443bc499380aa) (w 0x9542018233029a 0xf0c4a783150976 0x4e421b44bb8e0e 0x241a158c4970562)) (q (w 0x27ba483c57915da 0xc4c02a87070976 0xc4c3ae83f11326 0x213c1e18bda8977) (w 0x242408886329327 0x22da319c4a7183a 0x1c7449e8b1f0212 0xf0c31989070476))) (q (q (w 0xc544c9884f094e 0x1541f883131176 0x223c1f682fb05ea 0xbee00984bb0b22) (w 0x20241d080b316ed 0xbec128884f110e 0xfc402a83c31326 0x164445d83150626)) (q (w 0xbee189875d0976 0x1c1a319c155001d 0x1644189805513de 0x108217dc2fb0976) (w 0x24ec13784090282 0x1fcc03b84e90abe 0x9241c5843b12b6 0x2bf41c7882d0612)))))) (q (q (q (q (q (w 0x4243f785930bd6 0x1c0c443879d0fba 0x129c1e186f7181a 0x1c0435482fb08a2) (w 0x1c3438585170df2 0x62c4f8431380aa 0x1c1c17d84950626 0x1ffa189c01300aa)) (q (w 0x2532178c2f905e2 0xbc41f6835706ba 0x22f2189c31305f6 0xc4c009440986ae) (w 0xd5c1ae8b248627 0x157e50e82fa8977 0x11e425081f10555 0x92438386d308e2))) (q (q (w 0x1fbc18383090616 0x221c3d188b70b36 0x1b7437b81090a22 0x1aa438086f90e1a) (w 0xd5c4a742ab9112 0xbc43ffc3ed08f3 0x144c1558013109f 0x114418984e50abe)) (q (w 0xf0c253805505f6 0xc4c5b183ec8557 0xfb4461870687db 0xaac2af851300aa) (w 0x1ffc5dd858687db 0xaac1f688e704a2 0x303461f831307e2 0x1b0c18942ab85f6)))) (q (q (q (w 0x213c36642ab8556 0xaac37f82fb0626 0xc244f642ab80aa 0x29bc02981090802) (w 0x18ec2ed85d3071e 0xd8c385889d0f3a 0x1bdc38287010786 0x16442eb42fb8fa6)) (q (w 0x30dc1fe43138e0a 0x1fd427680131506 0x23bc4c243ed89a2 0xbec268831307da) (w 0xaac25383c30fa6 0x2e0a17dc0550dfe 0x1a2c189c63b0ba6 0x1c2c28e87050dfe))) (q (q (w 0xbb400943ed80aa 0x1541f6825f0c92 0x1c1a1f6c2ab05f6 0xaac17d83ed09ea) (w 0x44c38342fb80aa 0x1c1a089c0550556 0x2ee40dc850908fa 0xaac08983ef06ba)) (q (w 0x1c1a089c05505f6 0xfb602a82fb11ca 0x1c1c32484b90025 0xaac089898507da) (w 0x1fd2089c05505f6 0xfb626886310e5a 0x261427684490e0d 0x44c2cc84d107da))))) (q (q (q (q (w 0xfb6155805505f6 0xfc635089410ef9 0xff648181851295 0x12e61f781ab1771) (w 0x276a1fec48f07fa 0xfbc5dc87b902aa 0x157e0c68a511206 0x25741e183fd07e1)) (q (w 0xaac5bf83c3101e 0x188426643f187da 0x9bc2d285970c2e 0x61421c838f0716) (w 0xbd417c8903093a 0x12e43ab872905c2 0xfc43b0871503ea 0x13dc253848f16fe))) (q (q (w 0xb8640783ed0556 0x221c40488b50d39 0xfc63ae880f0ef2 0x1b02170c3c305c2) (w 0x1bbc24786470abe 0x24cc1f682ab05c2 0xb861e183f10556 0x12e21f8cb4504dd)) (q (w 0xfb400982ab05e2 0x11145cc42e185c2 0x241c09c82b1086a 0xff600982f184b2) (w 0xff421ac5911615 0xfb417082ab130a 0xbc6178843487fb 0x4c12c815713c9)))) (q (q (q (w 0xaac17083ed07fa 0xff641b8b0a85c3 0x4c15583ed0a2a 0x9c448184b8886b) (w 0x24b2138c2531742 0x94c13882770316 0xb841298b990a26 0x9c621a82ab07da)) (q (w 0x94c21ac20f1001 0x9c40098b990973 0xaac1f682e104a6 0x9c4178898484e3) (w 0x9c600982ab07da 0xbc60ab81ab15e9 0x1336585846305fd 0xaac13882f10025))) (q (q (w 0x27ba138c2e107da 0x95c50242e18b22 0x9c41f684d108f2 0x5fc00942f18556) (w 0x112452244798a26 0x157e268825909da 0x157c47684631455 0xfa405289850fea)) (q (w 0xfb413882f107d6 0x9c56840a58556 0xbe452a4271922a 0xaac178c4bb07de) (w 0x57a1f6c0a505f6 0x2e2c5688271147e 0xbec0d883ed04b2 0x29217dc0a50556))))))) (q (q (q (q (q (q (w 0x2b52178c2ab05e2 0x9645c58ad1099a 0xaac17d811305e2 0x1b0c0524113814a) (w 0x23043d840a58226 0x1c44428851f0227 0x3444a87e7050e 0x130c0c980070016)) (q (w 0xaae3a0828d0516 0x44c31e81ef0d49 0x1d0415583ef0a3a 0x12f43f3819309a2) (w 0x1bec48988950986 0xa64005800d052e 0xa34003828b050e 0x29ca02ac055014a))) (q (q (w 0x29602a88bd0812 0x44e11188410b19 0x7b451f8093001d 0x146c49389428447) (w 0x1e0427a8788852f 0xa345eb42ab8a32 0xbee581818085e3 0x2c02069c0d310c5)) (q (w 0x1da1f6c0fb0f2a 0x13c21f7c38d0722 0x2b6a25dc2071502 0xf1c20044cd834a) (w 0x27cc0bd451f8612 0x14c22afc15501a2 0xfdc4fb407b80f6 0x163624788ac8b0f)))) (q (q (q (w 0x197447081890dad 0x1c7c07e81070cfe 0xaac3c345978212 0x6bc56942ab8a3a) (w 0x33c02f82de8b33 0x185e04a87d88baf 0x16ba310c18d0c95 0x16be0f581e9026a)) (q (w 0x203a352c137086d 0x229a366c8891256 0x1b36366880f038e 0xd5c5ad8abd1639) (w 0xa844c28ae30ffa 0x13b457984490dee 0x1c4c1fb871511ea 0x120c5ce807d070a))) (q (q (w 0x30c423e871b0e22 0x84c33681b70d9a 0x148440782070dbe 0x22240df850b0786) (w 0x203c58a84f1162a 0x30405c87c88d9b 0x18de26f86368e5b 0x1c1a3e4c4050ef9)) (q (w 0x123c5aa47d3832e 0x252c32f47ff8886 0x5a4112480f8c96 0x26b441e484182e2) (w 0x213e0cb81de907b 0x13b2444cbeb0e4d 0xcf2456c8f5150a 0x1b345fc433d94e6))))) (q (q (q (q (w 0xc741b446cd9862 0x2f241f686fe916b 0x230e4ca8b80916f 0x1ea623e87a914ad) (w 0x1f7e03e81050fbd 0x10ba3c7c1050f1d 0xb72217c8f10582 0x151421042dd8536)) (q (w 0x416082889291cf 0xe92476c5c306d1 0x20241e783cd16a6 0x246c443889d054a) (w 0x6e426042a585a6 0x297413943cf838e 0x104c2b448ef849e 0x49422e48f18832))) (q (q (w 0x9fc152445d8242 0x117418e891b11e2 0xa9616988870bee 0x11761d2830306d1) (w 0x102478c25105d9 0x40c34948f58036 0x41c33948d191a2 0x3f41278275041e)) (q (w 0x220431c48d191a2 0x19444688b509103 0x18c1da833e8ca3 0x2e3411a84c3126a) (w 0x12541f848d18356 0x45c590490982ae 0x24560de8a449227 0x1422493c6511295)))) (q (q (q (w 0x1b92495c2570bf2 0x55c423492d924e 0x12e625c8a7c908f 0x3843a7892d0e26) (w 0x38425c874e925b 0x10fe0a5843e8973 0x12a42d289910f75 0x11c43d184590612)) (q (w 0x131428585090786 0xe3c21f84eb0716 0x106c39286af0e92 0x215c28885830c3a) (w 0x9ac0b5823b0c72 0x534328879d0b26 0x19443ce859307e2 0x1d3424887510dca))) (q (q (w 0x24b4070874f108e 0x12e43f487130a3a 0x11c418b44a989ca 0xfc411d814d08b2) (w 0x18e42c9885704d6 0x12a43a584050f3a 0x61425c87130fd2 0x1c9c272851d125a)) (q (w 0x1d3424887510ca2 0x12a6070874f108e 0x53422c847114cd 0x215c070849102fe) (w 0x1d3c27a86cd0c72 0x299c0f78ae88973 0x12e40c2826f09be 0x1d2c202879d0b26)))))) (q (q (q (q (q (w 0x1b343a6865101c2 0x257c3a784f50e26 0x1d4442384a90ea6 0x1f7a254c74f01c2) (w 0x28a43668713030a 0x19cc09784910422 0x124421884ef0426 0x1b9443b87530886)) (q (w 0x1d3c3a984430952 0x28ac2fc8ab08973 0x1d3c3a984b902ae 0x2b5c0ec44b981c2) (w 0x164c2ca857d0fde 0x62c38987e904de 0x10c4251812f030a 0x11a423886e50ca2))) (q (q (w 0x1d3c24880e102ae 0x124424c817e8863 0x10c2277c74f0933 0x1d3c2488727085e) (w 0x3840ab846909de 0x145c272874f0922 0x62c4a58712885f 0x1d3c3728651030a)) (q (w 0x13be4ff874e8863 0x142627287e90f41 0x93c40081ef0f41 0x10c451484390a12) (w 0x12e428b8ab7085e 0x1d543a7849101c2 0x55c244442f8952 0x12e60c584e50922)))) (q (q (q (w 0x38425c818b13fd 0x10e428444b98e9e 0x124407081571452 0x5fc3aa85170e9e) (w 0x249a284c74f0922 0x12e43898509030a 0x12e621784a90dca 0x11a451585f915d1)) (q (w 0x73c22045098922 0x24ec25885f5039f 0x1e4429b860f03e2 0x101431c87dd128a) (w 0x194435787490e9a 0x55c28444418e96 0x1d4c3a781850882 0x16562da863a8afb))) (q (q (w 0x18e421c853711cd 0x1d345148441080a 0x1c4c2be84ef02ae 0x3843a886e50d9a) (w 0x12a43aa874f0922 0x110625c842f0e96 0x62c2bec21117d9 0x12e43a984410fbf)) (q (w 0x382220c74f01c2 0x1da25cc74f0fbe 0x11d42398533054e 0x107c21084590262) (w 0x18e421c853710ae 0x55c3a68a29080a 0x1d2407084ef029a 0x124437287250d5e))))) (q (q (q (q (w 0x1b34264874b0e9e 0x1d5426387530972 0x215c27c8458854f 0x1d3420286390f22) (w 0x1d2c328814d02ae 0x13e4240845888e7 0x25143c8885703e2 0x14243a684050c72)) (q (w 0x1c4c153818508e6 0x131c3a984b90d9a 0x1d54217874b0882 0x1b9432887490952) (w 0x1d443a780e1042e 0x5fc2188752854f 0x103c51585f91562 0x10440ab874f0922))) (q (q (w 0xa9e36580e1054e 0x21a42608a2d149d 0x293c260442f95c6 0x10c651681ab16ee) (w 0x142a220c2d31101 0x38415384d90862 0xcfa218c0e104ae 0xcfe1ab83af00c6)) (q (w 0x25d21d7c24f01c1 0x614558817f0b22 0x9ac13681ef0fd2 0xa9c32884511262) (w 0x1d3c21887550a32 0x1c4c07080130476 0x19444c14473875e 0x8ec21887550a32)))) (q (q (q (w 0x1d340ab83af0e26 0x20d4070801308e6 0x23421d7c1c70e9e 0x55c2448a8313b2) (w 0xa9c009849102fe 0x11ce070874f0862 0x4c248884b05c1 0xa9c3a784730886)) (q (w 0x55c2c842e181c2 0x11ce0d589ef0466 0x38415384430d96 0x25121d7c74f075e) (w 0x4c0c587130fd2 0x19441708185075e 0x1d3c21887550a32 0x1b943288b4885c3))) (q (q (w 0x62c0c2853d0e26 0x1c4a1d7c2a70e9e 0x10c43aa851916be 0x12063a7818b0ca2) (w 0xebc24084731691 0x1b94328818b0e26 0x61407082a70e9e 0x124451442a78d96)) (q (w 0x10c41708abb075f 0x38436582a70e9e 0x1bb418e8ab481c3 0x13a450342a78dce) (w 0x17542c1808515c2 0x167a170c5cf0c1e 0x2d6436d804f068e 0x2dc465863b0ba6)))))))) (q (q (q (q (q (q (q (w 0x1da218c7a3057a 0x2822239c37f0702 0x90431544818a32 0x12e647880128953) (w 0x2f4a277c1011249 0x186c0e1878317fa 0x55433e8a450b56 0x4d44148b4102ae)) (q (w 0x68c1f944f984ae 0x4d439c89a287e7 0x32430d450987e6 0x2b1454d459f818a) (w 0x42c38e8a2d0f06 0x81410181c3040e 0x16bc34e878503de 0x186c067875d07a2))) (q (q (w 0x1e1439c81a30ff6 0x167c34e83f309f2 0x8c2085c1350a12 0x68c0f642319592) (w 0x554515410b8216 0x7b41118bd283db 0x7840f187390f06 0x81c102867d0216)) (q (w 0x232a0f1c1e703c3 0x7b6366871d0202 0x4d42cf869d049e 0x1e411c80b303c6) (w 0x6142af41e38216 0x40458c879105be 0xc5412c869d03da 0x1f7430784b5178e)))) (q (q (q (w 0x101411d810b00f2 0x1e0424a87790ee6 0x125c5f9871d0d9a 0x6c411581930a26) (w 0x78c0f2818303c6 0x22520f1c8290216 0x232409b897d0b22 0x19f20f6c15502ae)) (q (w 0x7845f7422b97a6 0x2245fe822a87a3 0x1e0c1e881350c36 0x78c08581e102aa) (w 0x1f742f5886683c7 0x130a115c2a9080a 0x1e040d888c912fa 0x125c41b87730456))) (q (q (w 0xfce0f181e10216 0x2b540f685990c35 0xaca0f6c1e10216 0x8ac3b981371422) (w 0xd8c0f181e10216 0xfcc0f687810822 0x25430d41ed8ef2 0x7b43a7422b8126)) (q (w 0x186a0f6c10b0456 0x12540ab85991446 0x1b340f643f38216 0x71c11841ed87e6) (w 0x246430d81e709e2 0x7840f1810b0e72 0x8c400a8bee8463 0x560f681e10216))))) (q (q (q (q (w 0x204a0f6c6cd110d 0x55411981e303c2 0xf4408581e5002a 0x42e0808818802b) (w 0x1bda0f0c241164d 0x1c1a0f1c70b03ea 0x237a118c75d0182 0x22644c643d1832e)) (q (w 0x13e610188ee87e7 0xca61b483470651 0x12a427f83530995 0xd4e3ce86290482) (w 0x232a265cb4d0a55 0x98c36684cb0ac6 0x9bc11e81f10997 0x1b343ce859304da))) (q (q (w 0x864135450984c6 0x1b340a0814703b2 0x1f446b455f84c6 0x16be0888a608b33) (w 0xb522e7c5f90a15 0x45c02142d5811a 0x175624a8a4c8087 0x207a315c40514d1)) (q (w 0xeac1fc46cb892e 0x1b6e11d89508757 0x1b52372c2a91169 0x28543ad474b802a) (w 0x1fa61ac83428ea7 0x1fee38e8aaf04d9 0x2a523f4c7e909e1 0x2f8240cc0fd0076)))) (q (q (q (w 0x13e4009481f82ae 0x1e8626387a089f3 0x20a628989b700a9 0x223c25e83a70095) (w 0x2a8c4008bf08097 0x2f8a41ac25d0406 0x197c0c48bab022e 0x1db453c8430908f)) (q (w 0x1e2c1e486bd0e7e 0x40c27c870b0d42 0x20d442389630d42 0x9e40c48b88908f) (w 0x2f7c5cf80fd0412 0x1a4a104c01301fa 0x1c9435787490862 0x6e45f882728d5f))) (q (q (w 0x212e1018ac106aa 0x29c2357c3830d5d 0x212c3574867834e 0x20d44238a7913d2) (w 0x45421886628d5f 0x19dc31f81891106 0x29e41c9866f0cca 0x8243578835108e)) (q (w 0x45433042098026 0x8241e48a3117be 0x8260098835072e 0x8245d1884b0df9) (w 0x2a92104c4f90026 0x7a41aa81b917e2 0x62c32d46af8406 0x20c446548358312)))))) (q (q (q (q (q (w 0x211c53c80fd0706 0x2a8c139825b09f2 0x80c3578079106a 0x20d413981c71242) (w 0x8245d544f98406 0x71c27c80911242 0x1abc101883504e6 0x82441a82788413)) (q (w 0x82600982038406 0x13e603c8b4f03d1 0x9e2357c3c906c9 0x1ffc39c48318312) (w 0x277c0718aca906b 0xdd61298af506ea 0x232a423c0b301d1 0x5c44244f989f2))) (q (q (w 0xa2c44a40178032 0x212e55f800f0b4e 0x1c6c38c862b0e3d 0x13742d1462b8d9a) (w 0x63425145a3853a 0xeb612c83ac90ef 0x1b32155c2ab0d99 0xfdc1db48818412)) (q (w 0x221626884bc876f 0x2f52025c8290095 0x81444b40ff81fe 0x225e28d89c4911f) (w 0x212a44cc49714a1 0x1474556427184e2 0x175e00485d69097 0x2a1245acbeb1179)))) (q (q (q (w 0xa7420448bd97d6 0x178e09085e28813 0x29220ac415087d 0xa0c18c40a597d6) (w 0x10fe36687fa8633 0x20b23fdc11115e1 0xa642d145218a42 0x20b6272884a8b47)) (q (w 0x306a204c2990811 0x145c4c7484b891a 0x12a628d84a88a2f 0x1fea28dc3f71405) (w 0x110c27947fb8196 0x10be129842e9193 0x2aca473c0d11829 0x39405448ef8222))) (q (q (w 0x44400d823511de 0x27d2072c08f0ca6 0x8245f948ef8486 0x24865758bc48413) (w 0x5da492c4bb0411 0x4c10184f1038e 0x5de104820b124a 0x80e5d68481179d)) (q (w 0x201453a89df0915 0xac42fd800f02b2 0xce41b5832d097e 0x144c41488a30816) (w 0x29d4245420985e2 0x3c2fd8159100a 0x236c591833906d6 0xac428984db09b2))))) (q (q (q (q (w 0x3ac2b7420b8816 0x1f437342b181fa 0x1f437a436b8cea 0x10c4351456f8d06) (w 0x1d0c35f876f0e1a 0x205c60945fb8ec6 0x2ec290c5fb0a42 0x24965db8c1e9147)) (q (w 0x36c06b802101e1 0x2ac08b801e8043 0x7d44ca40d7815a 0x24b612c8906924f) (w 0x130a498c0c11569 0xac20dac339036a 0x1d8a158c0fd0042 0x3b45bf493394fe))) (q (q (w 0x424390493581fa 0x78e0f186dc9277 0x1bbc38e81f50f05 0x25061e58430927b) (w 0x1d824a1c7bd1755 0xa5c34e4927924e 0x225a14bc7790e3a 0x25763b0894d83ea)) (q (w 0x27fa2fec6d10bf9 0x1c52368c7c108c6 0x2ea23e0c7230f7a 0x1ef42b749439286) (w 0x119c335456f86d6 0x1b6e26286da88cf 0x954483801b0151 0x241e08880730026)))) (q (q (q (w 0x1fac0e1836d0981 0x18da4afc1a715ba 0x6843d849639052 0x25d603e85991196) (w 0x283c4bec85b0f15 0x260e28e85191052 0x263e26a84d90f15 0x260e28c851d1306)) (q (w 0x129c08381f912e9 0x2f9a4c8c7430ec6 0x4c3308993822e 0x216c37a89910d06) (w 0x20a41fb8a0f12fa 0x45c330485b9306 0x13640e382751752 0x216e42d84d50386))) (q (q (w 0x70c0e389bf04e5 0x196a4bec4d5174a 0x25f400981171002 0x9d60e181c704ea) (w 0xfca4bec1170cbd 0x6dc35084c1062a 0x264613b8273022a 0x96c45b85f30e15)) (q (w 0x26fc4c8823b049e 0x1a04083807d0cbe 0x25c22f9c7610de6 0x6dc33184c1062a) (w 0x63c4cf8273022a 0x93c23349718f26 0x221c2e989710476 0x17cc1c986750c76))))))) (q (q (q (q (q (q (w 0x260c1fb8a0f174a 0x194a233c27510b6 0xfdc107875d137a 0x6ac1278a6c8be7) (w 0x3e418088b892e3 0x18ec2e98539116e 0x28c42f989918f46 0xfdc4f4897109ee)) (q (w 0x9d4233885b1306 0x3f45f38b8884eb 0x119c00989e904ea 0x28c45bf899084eb) (w 0xfdc13a86cd09ee 0x6341fb84678eba 0x7145c745f38026 0x142c260885b837e))) (q (q (w 0x17cc3c2882913be 0x1d722f9c013031a 0x28c44c1c5fb1322 0xfdc2f984d9135b) (w 0x63413a8b7f0d9a 0x2c4405545f38026 0x72452f8b23136f 0x216c5cd49bf8386)) (q (w 0x6ac4df84c10672 0x2b22f9c3f70be6 0xce45cd81bf038a 0xfdc0d584c106da) (w 0x26fe1b680ac90b7 0x142c51884670bf5 0x20a41fb83cf08cf 0x271613a8b7f0d9a)))) (q (q (q (w 0x26fc0e2850b1359 0x1b3441483f7138a 0x26b642d827516fe 0x216c4d681bf08cd) (w 0x2dfc366882907ee 0x164c21f446784ea 0xdc23384d90f3a 0x2dfc366818d0be6)) (q (w 0x119e0c2801304ea 0x6ec260836d015d 0x1922058c0b10392 0x17ce320864b1076) (w 0x7145cd483b84ea 0x6ac2608339171e 0x46c0c283f71076 0x26da42dc27508ce))) (q (q (w 0x2c8c2f981c914be 0x119c08d818510b6 0xce45cd45f384ea 0x6fc0db84c11076) (w 0x61423385f30386 0x22c033446787ee 0xb26164865a8be7 0x144c292483b8a26)) (q (w 0x144c05882c90a4b 0x9d408d84670026 0x2a4292883a8593 0x6dc0e084c106da) (w 0x119c00982c90386 0x1c1208dc2750236 0xb263ae85dd0ba2 0xb2451c8aeb1671))))) (q (q (q (q (w 0x3c0a68159120a 0x7400d817f0542 0x100c18a8339137e 0x8ec12b81bf038a) (w 0x142c4d28bb90982 0x20a41fb851313be 0x119c00982750d9a 0x1d72164c2f10236)) (q (w 0x28a40aa85fb052e 0x3c0c0842902fe 0x2dfc36685911132 0x20944c142979462) (w 0x8240bf815708c6 0x9d45bf86cd0a26 0xb2451884670026 0xce4475420987ee))) (q (q (w 0x144c104829688c7 0x119c009827507ee 0x82623182c905e2 0x6c0078a8f1145) (w 0x6ec0db8bbf137e 0x12fc25e81930356 0x9d45bf86cd0412 0xbc408d84670026)) (q (w 0x118c1fb82c91462 0x26443b042098c8a 0x1b3405d85fb0a42 0x22c26b85908177) (w 0x2ec5cd8339036a 0x71c0de84670a26 0xfdc00984d51462 0x9d45bf820909b2)))) (q (q (q (w 0x2b400d8af88177 0x2ec1058a8f1622 0x8240e181c91646 0x144c00984670236) (w 0x22a46158ade8177 0x164c29c8ba9146a 0x20f4366879d0c76 0x2ec13a8b7f146e)) (q (w 0x1cb444d411b87ee 0x20f43668a37132a 0x8ec18a88c30476 0x13644ef850b0982) (w 0xfdc41e811b09ee 0x46e05d82751052 0x22dc1b580f90741 0x2e6c2c9854b0b96))) (q (q (w 0x13c40f781bf04d6 0x2dfc36684c1062a 0x135423180bb04ea 0xfdc08d89631462) (w 0x29e08d84d5014e 0x205c345824b0e19 0x6d40d58b9a836b 0x258c1fb80a70476)) (q (w 0x29e08d84d508c6 0x1c8c1f983151189 0x1b7c38a866d0d1a 0x46c4b180a709aa) (w 0x29e13a83f70176 0x1bfc12084f1124d 0x2ee37387150ec6 0x303c36e411b87ee)))))) (q (q (q (q (q (w 0x82e3dd82098dea 0x1bdc3e083c91879 0x303c38542978e46 0x14d414b820b0f16) (w 0x1b340f687dd1012 0x9d41fb811b09e2 0x64c41480a712d6 0x46e0db81ab037a)) (q (w 0x82e0f68809052d 0xa5e4a58c430e15 0x6dc28984f10a8a 0x6ac105811b037a) (w 0x9d441480a712d6 0x151428442c987ee 0xb243a1876f0e1a 0x82c08d811f0a26))) (q (q (w 0x20a4053896b0356 0x7b4104827507ee 0x29c4b581ab0416 0x46e1fb82751052) (w 0x2ea104c9270dcd 0x25ac13a83f70236 0x6ac0de8829014e 0x8407540bb836e)) (q (w 0x8407e80ba8043 0x6ac0dd81b9035a 0x2ee1fb8829014e 0xc0445c80e506d5) (w 0x3941d1876281cb 0x39646587a30602 0x26ac48383fb1285 0x202407288cb00f2)))) (q (q (q (w 0x1ff4591800f03da 0x95411a80b3018a 0x25ac13a86cd0176 0x3961fb8829014e) (w 0xdac2b783010749 0x84c0f688cb1012 0x13544a7831509e2 0x95411a80b301ca)) (q (w 0x20a44b580bb0d9a 0x3961fb8275014e 0x8ec4c784630041 0x5343f98b39071e) (w 0x5fc5a680730222 0x1a0c4d581850026 0x1c342cc88cb0a12 0x1afc3b78723176e))) (q (q (w 0xf141e386f50e86 0x1b3407285130792 0x20a4053896b04ea 0x2d0c104411b87ee) (w 0x1d8c37f8241112e 0x29c414896b0e2a 0x82607283f704ea 0x8c4324818d0da1)) (q (w 0x309c44d889d0e0a 0xc1c25f84c1062a 0x10ec20a420b8f46 0xa5c1c584eb02de) (w 0x78c385851f09fa 0x1aa436e86f90e1a 0x135461e86cd0dee 0x1e7430e85db098a))))) (q (q (q (q (w 0xa5e36687a3057a 0x46c14b820b0025 0x20243f785930412 0x2ec36681ed0f3a) (w 0x9d4053882912d6 0x2c2072c0e507ee 0x136c0e180310c3e 0x2ec1e784c101e2)) (q (w 0x2c8c0398a9501fa 0x29c13a80e5173a 0x6fc01040b19052 0xce45c789070177) (w 0x1cc59180b106da 0x39407e8a95173a 0x20a41fb8275014e 0x2a3c0c68792814f))) (q (q (w 0x2db40098a3f001e 0x12fc2c883390516 0x69c1b681e90386 0x4a058c0a70d86) (w 0x2e92072c0a712be 0x2db436180e50162 0x2e403440b1814e 0x28d45d58ba31752)) (q (w 0x1a651888b70a9a 0x1a401788cf01dd 0x2dbc03c8bbd174a 0x13645918c0103d2) (w 0x16a426181c30392 0x2e7405883cf0982 0x5dc44081a716da 0x1a61fb8829014e)))) (q (q (q (w 0x81444787ad001d 0x9040cb8788814f 0x1baa058c225044e 0x84455040e5810a) (w 0x5dc070411b8312 0xb6c0ae4127824e 0x82621c856a82bb 0x14aa105c87f001d)) (q (w 0x9ac0a3850302de 0x5942f1427584da 0xaf41a842978442 0xe0c2ce81268593) (w 0x24410689c885e3 0x2bc0e080a886a3 0x2e4060868a8153 0x3ea1b6caeb0dfe))) (q (q (w 0x25d433f43f392aa 0x1056378875f0e76 0x40411f849f04d9 0x406288853b0b36) (w 0x9b646580850c8d 0x1624570891f10b9 0x118e2a785350a9a 0x119e33a81f30e29)) (q (w 0x1b9a24fc9870e3d 0x110432944bd96c2 0x70c4b244bf8cb2 0x220c4be8baa89af) (w 0x2d3403544db872e 0x22dc46a80490696 0x152429c80fd01be 0x8942ee858b1106))))))))) (q (q (q (q (q (q (q (q (w 0x1d8456380f3029a 0x1bcc35e873f09b6 0x2dc3c5823b02ee 0x97400986a10e16) (w 0x1c2c05b81008093 0x1c8436685130d42 0x12413b406b82ee 0x10c43668189022e)) (q (w 0xfdc3b083cb0cbe 0x23544748681024e 0x1af439f806b0de6 0x1a8438580b70eda) (w 0xe041ea40498db2 0x15206fc40100d7 0x1a451e40f390da 0xb8c17584568203))) (q (q (w 0x5b40df87f4844b 0x1a419683768697 0x136e28c88d88863 0x13f638284050e05) (w 0x1f62290ca410dd9 0x26ca292c08b011e 0x25dc425454b8f72 0x2dda2a7c48d08fa)) (q (w 0x93c4f2456b849e 0xc741708c268adf 0x1d44082867e85c3 0x1dac5618748820b) (w 0x162e20c84130eae 0x222a2ccc3c90a2d 0x22540ca806300be 0x14645c341958362)))) (q (q (q (w 0x25420d8c6cd0a3a 0xd7a2d4c95309d2 0x23454c45cb8272 0x177603485148ba3) (w 0x22d2113c14d044d 0x17ee034829d065a 0x1e5230fcc191169 0x1ecc0b6464580fa)) (q (w 0x196624b86a482db 0x103a352c30710c1 0x289c0c5848b0ade 0x1ada245c157092a) (w 0x1ade09081251572 0x18f2368c24f0869 0x122406281810272 0xd5446385790922))) (q (q (w 0x1b4408c84f704a2 0x1e8433f463d8fbe 0x1f446646d98726 0x1b6434086f30d42) (w 0x84453c81c312e2 0x23c407e843902ee 0x220c0f7863d022e 0xebe27b8397075e)) (q (w 0xebc31ec24f1001 0x28c453c87a2875f 0x35a36cc39709ee 0x26341f6866b00f2) (w 0x273c0bb86dd0d16 0x140c31787ab0a76 0xc1c2508aa908e2 0x9e407e823b0db2))))) (q (q (q (q (w 0x28c40e2844514f2 0x12445148be904b6 0xe5c27b8801075e 0x35c22182fa81af) (w 0x12440bb84f71452 0x28fa06bc211075e 0x71609a8095128e 0xc4e3af82ab0625)) (q (w 0x110e0ab84951495 0x231a222c2511765 0xf9c56746d9819a 0x177c28f83ee8e5b) (w 0x13c1d247498c76 0x18ec2e980bf1196 0x254c2a482c88f43 0xb261ed863b0902))) (q (q (w 0x3ec0ed821b0341 0xf6e39d807d03f2 0x55c2ea83751491 0x232c10d81da86eb) (w 0x1526288858300fa 0x4723d9c49113c5 0xeba08ec18113c6 0x84c27943af8316)) (q (w 0x1f7e23887e08f83 0x181e06380cb0c0d 0x2ce20e5c2130395 0x90459c47e18556) (w 0xbb432e47fd8556 0x1f8411d82450d3e 0x1f8636b87fd0e3e 0x20341838b690801)))) (q (q (q (w 0xb1e16387a88ffb 0x1b5c3d4c18d0cb9 0x124439e8316902f 0x181c1de43178dae) (w 0x11c4220875f07ce 0x11f42488aa90ef6 0x16bc32e48258dae 0xd04150806f00be)) (q (w 0x142c1df810506b2 0x1d7c1f3860707ee 0x14e4412873d0882 0x124455484830c76) (w 0x1dec22d82cd0dae 0x206c18b847108fa 0x2ce411d8817042e 0x18e442b87e10f12))) (q (q (w 0x83c2a4867e820b 0x5dc40086f103de 0x2ce411d81050e3e 0x1172082c2ab0dae) (w 0x1e0218bc31f0106 0x1e22082c709020a 0xf0c1e4847113ae 0xc4c53784410d3e)) (q (w 0xc4e15583f70ebe 0x21433f8b410de1 0x1e4189875100fe 0x1dec44388cb1012) (w 0x1b5c0a6810502ae 0x276c3c041058556 0x41608286d70cba 0xc4e289817f0dad)))))) (q (q (q (q (q (w 0x1fec3c487fd02c1 0x184c0b7878106a6 0x1d7c3c88b3f0996 0x1aec38480c10436) (w 0x1c7c36b876b0e76 0x1e742ed811111c2 0xc7e2cb81050556 0x64c18f82550469)) (q (w 0x7740ef81f103ea 0x1b5c0c0812f0166 0xc4c3ee85350a26 0x41408888e10e3e) (w 0x1d7a18fc2ab0b2e 0x304074801d11ee 0x29c384802f0046 0xc7c378807310fa))) (q (q (w 0x41405986d70e7a 0x8e18981110b2e 0x8a189c4710c15 0x19742cb810501f2) (w 0xc7e0d081de8047 0x1f7429a8181025e 0x1d4405386f1010a 0x1d7c38483f71042)) (q (w 0x8c34f80b9016e 0x144c36b873d0e76 0x8e2cb81050556 0x41636b87a90f01) (w 0x2e9c3c340238046 0x43c0ff86f10683 0xd02087c2ab128a 0xfdc20a434195fe)))) (q (q (q (w 0x9941a08a890ea2 0x8c33f8597021e 0xf6c3c3410f8556 0x1c7c0bb811b0de2) (w 0x18ec29a8539021e 0x165c15586d70fba 0x43e32e80230cfe 0x1d7c1fb8a890ea1)) (q (w 0xc4c36943538792 0x2bfc18382bd0612 0x43c3c483530f46 0x1dac39d879d0c52) (w 0x8c2cb82ab0a26 0xbac3644105820a 0x140428182bd071a 0x19fc39d87a315fe))) (q (q (w 0xd4c155879d0c52 0x41401187890b2e 0x1bc408d849e821f 0x2bfc32e83410f0e) (w 0x414087879d0b26 0x8c33f82ab0dae 0x4160db87ea8047 0x21e2087c07b07dd)) (q (w 0x8c28a411b8872 0x8e3c086d70922 0x5ac15e838b0f49 0xaae3ce859304d6) (w 0xc4e09a81371059 0x1ec2163c2c71019 0x1b3446589530436 0xe24390434184c6))))) (q (q (q (q (w 0x2243368353840e 0x56411187d90e26 0x5dc09b8711102a 0x1c4a111cadd0fd6) (w 0x23451f866d06a6 0x5dc3f58add0446 0x1c821a9c1a50447 0x1c4c09b83890976)) (q (w 0xd4c362435982ee 0x4dc388820b02ee 0xd6433685d1092e 0x2582105c1770d8a) (w 0x20540ac81a50c2e 0x82c111813702ee 0x12ea105c1770d8a 0x5dc3628223826e))) (q (q (w 0xd4c310835e86a7 0x104424b81370302 0xd4e0bb86c50416 0x2ae21acc1770c95) (w 0x3cc38a82b10bfa 0x534013802b15ca 0x2ef413886f7102a 0x82c38d8a3f0126)) (q (w 0x8143f580790576 0x4dc1af84030382 0xd4c0d38add040e 0x5dc362818d092e) (w 0xe24389402b86b2 0x81c33687210056 0x1b140d38add040a 0x1b14403835302ee)))) (q (q (q (w 0x165451d402b82ee 0x9044b688968127 0x75c1cd84b28383 0x82e2638197117e) (w 0xe041ff8a430609 0x170c2da82a906d2 0xf240f042718c76 0xf141e387f283c3)) (q (w 0xf941f0851a8563 0xd4e4fc80228577 0x147434084f50cf9 0x3f44cf867c86b3) (w 0x19b412d81090cda 0xd7e5cf8bb10212 0xd6628c83590d05 0x10ba1c4c1c31489))) (q (q (w 0x1774419822f09b2 0xff4129827302fe 0x15bc26c8a468737 0xe6e129839b0316) (w 0xa3614682890ba9 0x277406883f91519 0x110c00743c784a6 0xa341ba840f078e)) (q (w 0x94c522815700c2 0x9b2030c18b0736 0x6240bb80e1104e 0x2cc26f8a4901fa) (w 0x62c12981bd046a 0xeac26b406180c2 0x55c1c48aa71066 0x94c03082731456))))))) (q (q (q (q (q (q (w 0x1b321bac01300c3 0x1474385435986b2 0xeae26180228737 0xdd21e3c51d0e81) (w 0x19121edc6cd0bba 0x1b3403e80c108c6 0xf965aa873087c3 0x1b321fec7c50045)) (q (w 0x161410043ff8422 0x2cc55585808403 0xf8403e839b0ff2 0x238c53d85dd0046) (w 0xf1c0bb881107c6 0x9dc07e81ef0922 0xd6440083550316 0x209c00986cd086a))) (q (q (w 0x1f4458839a878f 0x18c416980e315c6 0x3f40bb881111c6 0x62c16381b104ee) (w 0x10d41ac83550922 0xf0c41380130d9a 0x6c41f381188363 0x62c13b83c7061e)) (q (w 0x209c00986cd086a 0x1b3440081c30a16 0xbea08cc8270026 0x6c6366801302ee) (w 0x4fc529801906f1 0x1244366818b02ee 0x285c071811d0026 0x1841ed87f910d2)))) (q (q (q (w 0x10d40e181190362 0xb1c13b880106aa 0x4c24886cd0316 0x1b341088019904e) (w 0x184485801880c3 0x2a2a00cc6cd04ba 0x6453c4061825e 0x6600c8b9081c7)) (q (w 0x38c1ff881304e5 0x1b3400980190316 0x23a4071c5550033 0x47600c85108233) (w 0x1e42080c1010045 0x1c1c38e838703fa 0x18a425541b18032 0x643ce89171136))) (q (q (w 0x9ce49c847284bb 0x643d188cb0612 0xbee38b870f0d56 0x1e8c1848acd08e5) (w 0x1c5c38786ab05f6 0x2b3403542fb8032 0x1ac13988ca80d7 0x1c4c38b870f0d56)) (q (w 0x2dfc17d801907b2 0x9ce03487130d1a 0x2e7a17dc1090cd9 0x269a1aac0fd1866) (w 0x65407043598312 0x2fc18b4195824e 0xe6e0a68478862f 0x65c14b43c7830a))))) (q (q (q (q (w 0x20140114297828e 0xf86108890a87b7 0x8a19ac3350045 0x6ac01141a7834e) (w 0x6b60d680228357 0x8a1ffc4d50045 0x1304011441589b2 0x102e2058022885f)) (q (w 0x104221ac7b90045 0x12dc0114411894e 0x9be00c826e88bb 0xd0a134c01904d1) (w 0x13440114343894e 0x127e00c84ea88c7 0x8a196c32d0045 0xccc01143318662))) (q (q (w 0xcee19d80228667 0x13fa19cc3390045 0x6420044ab8032 0x12de00c85008803) (w 0x8a260c4d30045 0x6413541b38366 0x130e3fb802284d7 0x103a268c86d0045)) (q (w 0x22ec011440f894e 0x135600c87b089a7 0x246a26cc4a7132d 0x643ce44eb8032) (w 0x1186230802289ff 0x221a280c0190fb9 0x6431d45038032 0x146600c86388a23)))) (q (q (q (w 0x237a28ec0191139 0x6446545498032 0x15be25388648aab 0x8a2c0c0190da5) (w 0x1e6401145858f1a 0x165e36180228b2b 0x8a2fec9fb0045 0x643d3460793de)) (q (w 0x185e4f580228c17 0x8a2b4c0190ad1 0x167401146219006 0x18e600c87a28b3b) (w 0x2b122bfc0190afd 0x2c8c011463b894e 0x19764a780228c8b 0x8a33fcae50045))) (q (q (w 0x6448b469f907e 0x1b0e00c89868d77 0x8a362cb050045 0x156401146cd8fea) (w 0x26ec01145598032 0x171e00c85c68da7 0x256a1b2c01906c9 0x645ac46d78032)) (q (w 0x1c2600c8b388de3 0x75a38fcb8d0045 0x2e6401141d78032 0x1cf62538bc68e77) (w 0x5e23a8c0191385 0x6446b41798032 0x114e25384528ebf 0x1e3a3b5cc110045)))))) (q (q (q (q (q (w 0x154011477b8032 0xede1db802280ab 0x8a1f8c01907e1 0x14f4011478196ee) (w 0x146e28d80228a7b 0x147a3c3c0191135 0x644ab451f8032 0xcf6253833c8f13)) (q (w 0x8a3c6c8850045 0x283c011478f9016 0x13be00c84ee8f23 0xf423ccc8d10045) (w 0x6415243d18032 0x1e7600c879e854b 0x11022d8c0190b61 0xf3c01144418032))) (q (q (w 0x1e7e00c8908879f 0x1aba3d1c0191281 0x12c01146af8032 0x1e9625387e88097) (w 0x18aa27cc01909f1 0x64259462b894e 0x1e9e00c88ee8967 0x8a00bc0170045)) (q (w 0xd2c011479b8f36 0x12fe00c84be8697 0x8a136c01904d9 0x3cc01147a9925a) (w 0x1ec64b5802281e7 0x2c23dcc01912a5 0x1a401140b1894e 0xbc6178802280d3)))) (q (q (q (w 0x8a06fc01901bd 0x6413a415d82ba 0x17762ee802284eb 0x8a0b6c16d0045) (w 0x642d4456b8ad6 0x129e253858a8b53 0x8a2c5c0190e91 0x2234011454b8a96)) (q (w 0x10c621880228e93 0x8a164c0190591 0x643d045fb8bf6 0xaae00c82aa8f43) (w 0x702049c0190125 0x6410541c18032 0x6600c82708417 0x8a138c2bb0045))) (q (q (w 0x2dcc01142bb92e6 0x1f7643380228f8b 0x8a139c2730045 0x236c0114195832a) (w 0xb1e24682c68047 0x1c521c3c3870e0d 0x8da3f0c71917fe 0x18a230bc6170c66)) (q (w 0x1fa626284b709fe 0x13523fac8090a05 0x277c11a47f7832e 0x120c27147f982c2) (w 0x2cd2271c50d0a16 0x11623fec519080a 0x146442b844115de 0x200e0fa8a0a9003))))) (q (q (q (q (w 0x24c2402c4410dd9 0x13fc2c94807862a 0x15c06d80ec9013 0x1b7c0cb862a80af) (w 0x1bbc0f987f681b7 0x1a6a076c71d0cfa 0xe3c07a462b8206 0x4a34dc5110ba6)) (q (w 0x41c334480b8f3e 0x1b7c12f89489023 0x204408186890212 0x40c344481381fa) (w 0x9a64048268902f 0x205a404c1090dbd 0x12a404c80913d2 0x202440848178816))) (q (q (w 0x204629b85189013 0xf8c348810d0801 0x34604410d8786 0x18e2348c0070016) (w 0x26bc056481b860e 0x17d40e784ce904b 0x7c42ad85330c2a 0x156e4948a94839f)) (q (w 0x17d6003800b1811 0x7407e82ff1525 0x185628e8c2c85ff 0xc5418e81ad085d) (w 0xbfc23e85050c2a 0x19441f38c2f0786 0x344c2801d188a 0xbfe5ce80fd152a)))) (q (q (q (w 0x16c107c20f0155 0x2ec4019806f01ce 0xfac17f825f1342 0x10a17fc00901fa) (w 0x63c2ae82a1003a 0x1a2c170842e8087 0x22c02f869306ea 0x2400680051232)) (q (w 0x83a02fc4f50d42 0xf7c34a805f00e2 0xf0c01a804306ba 0x129201ac009001a) (w 0x13d414d848305ea 0x40c01a4043831e 0x3f45c48043173e 0xbfc5bf81771026))) (q (q (w 0x63c4708b9e806b 0x10e07e8b7f1712 0x252202fc07301cd 0x1c6021825f01fa) (w 0x3f4021825f084d 0x3f4020407180e2 0x30d454a8b9d003a 0xa8454a855d152a)) (q (w 0xfa41f580350bea 0x4a01ac0710086 0x2e7c5ce825f1156 0x1044248b7e8083) (w 0x1f9c02d87488083 0xedc1dd80290b3a 0x1bba021c33500d2 0x1fbc3a886f50f86)))))))) (q (q (q (q (q (q (q (w 0x11ac30484710a9a 0x57433f86dd0d12 0xec402d87e7121a 0x167402183c31012) (w 0x187c45e874900f2 0xcd403485fd0816 0xc2429883ee80e3 0x63e2a885b3060a)) (q (w 0x18a4200838d0dad 0x1bd427f820f8bb6 0x1b74304868907ce 0x1ba40c786c10a96) (w 0xf0c40486e10d4e 0x114403c82a30086 0x161420582b5056e 0x22c3348045059a))) (q (q (w 0x10bc26285fd0b4e 0x1c426882db1232 0x167403487490dc6 0x1eac3044071866a) (w 0xf0c40484b70c5e 0x914034874900f2 0xf8c37a88f70d12 0x16142fe8591055a)) (q (w 0x10ba0c7c6e30086 0x1b740c784c517ea 0xcd437086a70dd2 0xf8c37a88f70d12) (w 0x16142fe8591055a 0x10e03886e30086 0x1f9c33f81830d81 0x164421680430bae)))) (q (q (q (w 0x16142ce85fd00e2 0x4a021c0690e92 0x17f40218071906e 0x63e24a86c08087) (w 0x916021853d0fd9 0x284a170c0430fd9 0xb843cd84c10806 0xbfe28085eb0662)) (q (w 0x10e424e830d0c8d 0x26d423f8403083e 0x1b7c0f78896861b 0x112440489c709e6) (w 0xbfc18682a105c2 0x474280859b0bd6 0x1bac57d86e30dea 0x10c0c786ef048a))) (q (q (w 0x118c3e5418f8dba 0x63c3f6847d0d3e 0x63e02186e30dde 0x63c021836701c1) (w 0xfc017800e831f 0x1402122c18d11ea 0x113c1f242e18c1e 0x104217fc513052a)) (q (w 0x207400782b302b2 0x2be00d80ae8567 0x1442186c1f504d5 0x21bc39143b191da) (w 0x7bc27c43b7836a 0xf963dc80b307bf 0xa6012802901d1 0x1e2a1f4c3150761))))) (q (q (q (q (w 0x6d437b43eb97ca 0xdb41d041b5876e 0x1f441d243a19462 0x2dfa1dbc0c110ba) (w 0x112a014c0fd0052 0x2845b843ef88c6 0x109e1a180548807 0x5dc00189e9012d)) (q (w 0xd1c02989a8812f 0x14e2aa82a90762 0x31c19d83cf01d5 0x74e0e98a5a885b) (w 0xa1414089cd0b61 0x11ae0c6864c88c7 0x118e009848f08c6 0x41c38789e90cdd))) (q (q (w 0x96c5d9447f8212 0xfdc5ec44838c9a 0x3042c987290b7a 0x127603e877b0d86) (w 0x8ec12082c70e85 0x63451386f9093a 0x1c3c23187330c9a 0x1844394449d8906)) (q (w 0x143415d83c307ce 0xa04535847d098a 0x3aa15dc283050a 0x782252c8f7018e) (w 0x129439441e18182 0xc3c2ec81e100de 0x5340ac81390222 0x11ac23c81810c9a)))) (q (q (q (w 0x1c3c247827d0502 0x1d0c24e866f0906 0x56623187330576 0x56437c846b144d) (w 0x1be20acc4630e66 0xfe40348255076e 0x8ec1418281072e 0x232439f41e182b2)) (q (w 0x17142cd81bf061a 0xfdc39280850a52 0x56411d81e10e52 0x56623f84830e1e) (w 0x6343048a270df1 0x14a42e2864d0f56 0x2e43c341e1810a 0x1c941fb87290796))) (q (q (w 0x564347810303c2 0x1b1c23187330506 0x225c14b89ca82b3 0x8ec16341e18482) (w 0x7d4137830d030a 0x118c472873284fb 0xa14429415982b2 0x193215dc2e10506)) (q (w 0xc1c21c82c790ee 0x16cc29b8305083e 0x9fc0428bd90b82 0x1cbc39282850502) (w 0x12342ee848d02b2 0xb1a231c2bb076f 0x1be40ab881f0932 0xedc207848d08c6)))))) (q (q (q (q (q (w 0x126c40f42c782b2 0x123415d86f902ae 0xb1c0ac83b7081e 0x1a9422b42bb8d8e) (w 0x16cc42b841f060a 0x9fc28085190bd6 0x56439782850502 0x1b1c24882bb0e66)) (q (w 0x1061f3804082b3 0xa0c140827f09d5 0xb1e17084b48577 0x13b20acc1590e6d) (w 0x276c36342e188ba 0xede33f87370c9a 0x1b8222ec5910bf9 0x118e03481590b2a))) (q (q (w 0x1b842ec80950d89 0xede23183b702b2 0x118e0ac85970dc1 0xede1db83830e49) (w 0xede1db84630e7d 0xedc39482bb0e49 0xaec0348bf88577 0xa1416342bb8e6e)) (q (w 0x1ed2141c2bb0506 0xa0c28081930bd6 0x7bc5f786f88577 0x4245a58a5b0436) (w 0x109409782830e1e 0x1b840bb85010bd6 0x1cbc13f828502b2 0x5342d887328437)))) (q (q (q (w 0x1b1c0c0817b092a 0x1094097821b030a 0x9fc28085550bd6 0x1c3c08482850502) (w 0x1cbc0ac86e102ee 0x9fc39782bb00f2 0x86e0ac86e1050a 0x9fe2cd882f04dd)) (q (w 0x125c39b89e30c99 0x1b84363821b026e 0x124c47c415982b2 0x1ee0ac807a8437) (w 0x1ec07d80bf0a61 0x1c5c3368b9d0b16 0x56408e87ab0d56 0xa0e12a8b308503))) (q (q (w 0x16c2142c2550f01 0xd2a15dc45110f6 0x1a41fc42c780aa 0x109627082a0876f) (w 0xeea231c3090801 0xa82204c32b0812 0xcbc311432b8656 0x160c18f88e888d7)) (q (w 0x5f218fc1590f56 0x7cc59e417d8a26 0x1e0c4a6870688ff 0x120e3c2871d0dde) (w 0x1e12247c0690b99 0xa0c319449b8d9a 0x153c4dc4237846e 0xe7c1fd83048507))))) (q (q (q (q (w 0x13d609f89e0893b 0x47c0928b750d69 0x3c19d84d289f3 0x102c2e582ff165e) (w 0x1ee2282c5130836 0x248c09343df87be 0x191a29ec3f70a53 0x64c47480790aa6)) (q (w 0x195402380b7172e 0x190433086490c86 0x2e241fb812702b2 0x21ac08e87ab0a7a) (w 0x38c07f40478a7a 0x11c31f86490c82 0xd6207fc3f7024e 0x2dc1ef4359822e))) (q (q (w 0xf1c384453d847e 0xf1e11f80b71696 0x27f22a5cb4d0561 0x153e28989e7108a) (w 0xfec15882b90125 0xd1c3f9455182b2 0x1544200851d0616 0x13fc2ed851f169a)) (q (w 0x103c603854f0ee2 0xfdc03480130eb2 0x1ad437580e501c2 0x24fa072c1590eca) (w 0x1f9407d434782b2 0x26cc36a458583b6 0x1a454186d48b7b 0x110c2cf84768b83)))) (q (q (q (w 0x62438e444382ae 0x33c068861a8b8b 0x1766081869c8baf 0x177638e83870f71) (w 0x6c40b281471071 0x1da435c87090bba 0x1c740fe83870e0e 0x1140bb81b182b2)) (q (w 0x7f606380cf0166 0x23a43a783f706ed 0x2cc28885390bb2 0x1bbc063806300b6) (w 0x4643a741fd83fa 0x5600a892e870f 0xff427f820f0f09 0xb7c22881070f26))) (q (q (w 0x13141ae82a1056e 0x22c02e867d085e 0x1da4004800d0d8a 0x7f41dd83c31122) (w 0x2f2c107c1590676 0x196c08885468bbb 0x342aa8a2111ee 0x7f41dd85dd010a)) (q (w 0x1bbc107874f0676 0x1c7400e87f08a8f 0x19f403781090cb6 0x3f42ec810711ee) (w 0x7f41dd800d0a8e 0x83c5fd45478676 0x17761c18782841f 0x1c7421782410fd1))))))) (q (q (q (q (w 0x1e1419d81770366 0x83e2a3820e8c13 0x2fea2a3c6090e0d 0xeec1e1854707fa) (w 0x83c0d981fd0ed6 0x10d42de420f8676 0x7f4107800d000a 0x2a0c49745478012)) (q (w 0x10d42a383ab0b22 0xcec107800d000a 0x18e2107c00903fa 0xffc21745478602) (w 0x83c1fb8bfb0676 0xfdc5fd420f835a 0x1d3c04284d48c13 0x64c304897f07ee))) (q (q (w 0x18240d286ee8c13 0x77c2978b0e834b 0x18260ac8085121e 0x184627f85931015) (w 0x2416f8a8d0da9 0x1960d281fd00ca 0xfdc11a88a717f5 0x520d2c06503fa)) (q (w 0x6c200ac009035e 0x22c1bb41af9442 0x1960de80648363 0x6920dec1fd046a) (w 0x4c4d982df038e 0x6960fe81bd0012 0x116a2dec1fd0b79 0x1034181847502ca)))) (q (w 0x176421f88a9028e 0x93c12a871d0d3a 0x1da435c82570f0a 0x215c27f8593037a) (w 0x2141b487790a32 0xc542de80150dde 0x170c0d283370e9e 0xac1fd0a22))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220456510832658),(9,174),(10,1080984319642976403),(11,896319142465953906),(12,31133529613766840287502358),(16,544759510679549847462585991314),(17,129208120131698),(20,8117481728719608438817),(21,15503646784),(22,7453250304037310570635),(26,139104395960353),(32,139103053766689),(33,986406528108871734),(35,8228234247457905778832),(36,86447346691911527884062752),(37,1099002568859426930),(41,282281462117727562099715211286),(42,121510666362994),(43,544759510679549847462585925770),(47,6936696433977169485964),(48,96768767647783),(50,131956093640851),(52,14967038066),(53,30226576976612893091143707),(56,1958115),(59,15052993570294320398402),(61,224852409786391),(73,58829979648070),(75,869281049879920779),(81,8892398125846535667906),(82,8486502194534336356552),(83,873798944769122442),(84,87971199107208),(87,6789122479188201316487),(88,777502511240898437642916806682),(93,544759510605758367568120414354),(97,27203266172774358056132626),(105,999919526887243932),(107,616566985978696676300460892251),(108,122060556427459),(109,579425458704555253046377447483),(111,1010265461218737063579445624861),(112,14362787926),(113,287),(114,69521462740491997012606999),(118,72542633546340757733335062),(121,995413728706117746),(122,856689267492560266759206354970),(127,1004423125910388880),(128,118207567519858),(130,1040433231030509718),(133,68723839205405),(134,871586260369445617683931988033),(135,3689691124599756103703),(137,309521584070553912365539541018),(140,47832447057946),(141,2039913),(142,432),(147,14362820694),(150,1819509227992186914),(153,161635054714919),(157,1040432681274515591),(162,891425031574011810672575840326),(168,297269464196800530),(169,163834346438699),(172,67),(174,8670956121169920614514),(182,1139547610090799218),(187,1581239),(188,9150666050929243381894),(190,8670974120176542671014),(199,71032472414033342697488407),(202,1017933376915390550),(206,2435231456198285082642),(207,1378164161762451474),(208,513446645296685083),(211,12282388594),(213,12550824050),(214,12013690994),(215,1080969476168712210),(216,999917328870350995),(217,100617327632498),(218,1135012671697158205),(222,1080984319710158995),(224,940931153109499728499986358304),(226,118209782341767),(229,9187577530382474748052),(231,33801217365467661710456948560858443338369357676578),(233,2398324453952643661847),(235,517946946456313882),(240,53175488817531951890484530488921219104),(241,9150449853955188408377),(246,3408064),(251,11437526317883373985814),(254,131956093444243),(256,14757935726111123374104),(257,9298122869241979469856),(260,1612416770911297606),(261,37783396492986988374745143),(263,131956093378674),(269,71032915316043897478955142),(271,30226503189641548605440018),(273,136904701305007),(274,1630361895557537869),(275,1414224295198343194),(277,1080982120351064202),(280,131956026589211),(283,58639839069350577887723654),(290,4888575756175754622763221222834321),(302,37783175028475312430604314),(308,35738154893360),(309,1441187618913452064),(310,819734302857363482),(311,1441187618644951072),(312,8523391177982414659698),(313,1004408280489803840),(314,64475265903537215234865257122017591328),(317,9335124487216131956941),(318,792358098593123057195991621664),(319,130875001411683892525989920),(320,105563317559360),(321,1139543212648317146),(322,102814874550386),(326,129205704024239),(329,100957333674372041076719688),(331,6368961373795883989433495803322417),(338,563013182521303127),(339,856725237389530740534217719834),(341,164713282582744892496115642326224816324640),(344,14315123812294747291714),(345,4827785478651235886601713935761523),(346,126457260597382),(349,69520318695538267999698986),(355,1139547609553887346),(356,20771215838527408125233297973515100186),(360,139104932823227),(362,824242854582894678),(363,213858904277035),(366,8781713157805590659273),(367,8634076146023963771018),(368,1121523865799516274),(372,183624683593798),(374,869298093920854161),(376,986390582036209778),(381,105563317084184),(383,1117024663950090342),(390,11806461178467179749408),(391,1085494517279613073),(393,999899734335611001),(395,1558433493666160659),(396,34760307054594133097775138),(399,1072090531616993042837090336790),(402,12470404365078758055954),(403,12470512451469814947858),(404,846853145309220564801958363154),(405,8080642294216836841666),(406,118211795902578),(408,120410819158130),(409,117112149532786),(410,120410953375858),(412,118211661160562),(413,120410684416114),(414,69521425964111185747443827),(415,121510397894811),(416,2398342472750273396758),(417,981901281160478835),(419,30226355602178709735620626),(421,139104932823154),(424,75264229494202588919685273),(425,1017933926738837618),(426,136902150914081),(428,1121502421832638609),(431,10200817688),(432,9003002017000365203609),(434,414381199336103968),(437,981884784526180375),(438,119859250954267),(439,73752592532275843088703636),(442,139102583791803),(446,122060220686486),(451,1080981562004340762),(452,1139542662825083065),(458,297135835747199956538173702168),(461,14966718507),(464,104581381537565557043978322),(469,124258908258418),(470,1139531114798792861),(471,72846414577305448010981467),(472,47834259308566),(475,14967062642),(480,999919527893614667),(483,1004338454991208477),(487,14094409842),(488,517946396431958042),(490,15052993575241854238749),(493,1062978720179241074),(494,2515266406971510306941989988876316),(495,6751801097942783492122),(496,16980582593),(497,1139532216458084546),(498,6752206424658093236256),(500,116004315774998),(501,138555109851260),(502,10552375365460568571926),(503,9335174029561080381554),(504,96722847007572817363796000),(505,3394610782210772647958),(510,1139547609016713330),(511,16712114290),(512,193520221159456),(513,515031419168469552435939123339),(515,194620672491619),(516,8486502193434623385754),(517,129208120270962),(518,450386903725047842),(519,15436898419),(520,15705333875),(522,16980549746),(526,1139547611030438067),(530,1121531011081502914),(531,8154442783510117376146),(533,128106460790951),(534,66499000473371151367823474),(535,134154512908402),(536,118211795402866),(538,7158178972145177116786),(541,299613227610234533880162254882),(542,13208413748962376736809),(543,96723363809152957745070112),(544,59380809293866),(545,8855495628299160641693),(546,1085473625619013777),(549,1121530463741853896),(553,569519521498012310903213572211),(554,203417369329699),(558,1053968771340492914),(559,136905573720217),(560,9335020892325443477618),(561,193520221134880),(562,15906463915),(563,8043645190834743615543),(565,64987621918987124745617555),(569,1837523629387644994),(571,12550750362),(572,14966718634),(573,1639378441399263276),(575,4611978784842451255321),(576,68724845707293),(577,792357796619945127609552519200),(580,76171477306280565729444016),(581,9298217485518836818095),(583,129208120172658),(588,1085497817961980074),(589,1121528260959633522),(590,12766651151315834060870),(591,1693419988130267192),(594,542278190656160757165270925459),(595,1666451723256750181),(596,563009333223759931),(597,1711436585663037500),(601,63779392602162),(603,1711436585662906428),(604,106115422724241),(605,16711606438),(606,981886985562406939),(607,1053962169236684842),(608,136905641074802),(609,16711614578),(613,2028404388097574244851605074886688),(614,118209849516179),(615,112443752373287390525800498),(616,986406529451376754),(617,15168323698),(618,30790016974870),(619,16980345017),(620,8191336271657536372851),(621,68727262249052),(625,9335137989766931824828),(627,864793943195303969),(629,409875400350056518),(631,1441187618846343197),(634,589330189346628510163091406982),(636,196828017123363),(638,8634112156672665083962),(639,413),(640,420),(641,416),(642,614090803705735662868104601714),(644,247607957531442168561255333920),(647,1139540462862303411),(648,428),(651,563016481593196636),(652,424),(653,8523382168583935721586),(654,58830046847058),(655,193520154026016),(656,8634112154473641828406),(657,213859441066002),(658,7932964726946336424000),(659,216058464321554),(660,136353804664976),(661,1747451633954258978),(662,282280554242609088729612304402),(663,222655534088210),(664,224854557343762),(665,1842027226129039394),(666,3449143),(667,3481959),(668,3514655),(669,3547451),(670,824194469896388637),(674,15972311079),(675,6174629920),(676,32438948806682),(677,247616118740013811984020815895),(679,8670987650769452753071),(680,1747455486003486811),(681,1121496924475826326),(682,2147696662),(683,921139219441970303187357958226),(684,1032495794575179479632694444058),(685,1179681),(686,1085484072456175761),(687,6491138615640113003696900110884896),(688,1004405532986228875),(689,30225580726320028983771163),(690,3285287),(692,63779392733266),(693,106115422699634),(695,8523395681032286576755),(697,16443203738),(698,34458075451054093767082002),(700,846779546028187787),(701,4575283464423747158050),(702,136902151200944),(703,414375148330893334),(704,63140865398124028221031242143631999042),(705,3547447),(706,2066283061724913549334),(707,120410953146515),(708,3416379),(709,15052993574141939679257),(710,1121528813870252208),(712,15705358563),(714,999917327058362482),(715,16711606386),(716,563016481593196635),(717,3547457),(718,120410952753266),(719,1080966725443477638),(720,16107700257),(721,1139547609620979900),(722,14942313105852063088706),(723,124804368777350),(724,4612231004014441365536),(725,1139547611030438076),(727,7416298266895443984529),(728,58830449360938),(729,3481935),(730,3514703),(731,3187027),(735,116010826260627),(736,131956899242098),(737,3514711),(738,1080961229093216320),(739,517972787932512298),(740,80273610948643),(741,74962256325246109491781767),(742,15772475614),(743,1139531664621789354),(744,100617059246215),(745,3514715),(746,1058470170803527855),(747,1080984319642787974),(750,16644964439),(751,3514721),(752,80273610948709),(753,477436539035803688),(754,1035908187906162790),(755,8191340768109532520602),(757,3449191),(758,122060220710935),(760,1711436585662898236),(761,64987511238522682488291475),(762,107215269806113),(763,3416427),(764,16443203754),(765,126458267345010),(766,124259512541298),(768,1085494518957662409),(771,136904365793394),(772,767558188647140692636528295954),(773,517972787932479526),(774,3416435),(775,3449203),(776,1058448721131798560),(779,58639839069350577686233202),(781,131951194357894),(784,1139547610090455154),(786,702641815480746012),(787,1116972981198831736),(789,128653330300961),(790,1053922586415644778),(792,121510666248348),(793,7158178969948368552070),(794,71939757254709658328088714),(795,16980582620),(796,6174670880),(797,1135039055613829235),(798,1085473625619234991),(802,1597554),(808,14362001441),(812,1040455772025577647),(814,136903292051570),(819,1139540462862344349),(831,986406527370879090),(835,16712106167),(840,13087801377),(845,36574249244890032110845978),(855,562999987039330336),(859,199027308847139),(861,32989308665882),(866,120410952876146),(868,36272091640008665385730114),(869,1076487314333581446),(870,139104932528242),(871,116006866083914),(872,1085473625619161241),(873,1058472919582457970),(876,986394433817034909),(877,134702859001947),(882,12618090917005437362198),(888,50032946708506),(894,136353804664890),(900,32989308600346),(911,15168151666),(918,9335052420824390131869),(925,1139542662825082994),(926,916151800548483178192161366066),(931,981902378725490711),(933,16107659447),(937,916146359274931756155043266610),(943,50031738748950),(949,986406528176250994),(963,50583642456090),(964,517964540790104090),(966,1139547610090717298),(967,139104932921458),(968,16711688306),(969,16644964504),(970,1288079525166710806),(971,102816283074587),(972,1017936125695058034),(974,36574286156372784414244886),(975,96722736381154319414001696),(976,50032745381907),(977,30226503095057157787484189),(978,9187460449436949430387),(979,14020088509751536082989),(980,76471716269595242729095282),(981,3547423),(982,828762948495417479),(983,131956026343517),(984,139102986150002),(985,132502896558225),(987,999917328266371207),(988,35738154893344),(989,11437526296992653131814),(990,68725584298016),(991,999917328803635350),(992,16712007833),(994,16711360626),(995,9335137999664885547210),(996,9150638968851158327395),(998,963850593868234838),(999,707150362641645626),(1001,1080966172868272179),(1002,981864992377716826),(1003,1134987379708313724),(1004,864771402066083904),(1005,837749804301860922),(1006,100615582826610),(1007,8892402614600272584813),(1008,896338109720888330699430953002),(1009,16712081609),(1011,819735405792378934),(1013,1040432131183337622),(1014,136353804632118),(1015,3416445),(1017,14315123807345938333762),(1018,347),(1019,517946396499173398),(1020,76473192157747074961719434),(1021,72845861093901949281116299),(1022,517973337956999210),(1023,136905372786883),(1024,8486484121854327742506),(1025,93696215650149293986603046),(1026,8633895941007986835498),(1027,1558361476728315963),(1028,12214255649),(1030,1139543212648169648),(1031,9150449830856921317408),(1032,359),(1034,127005875364010),(1035,9003069580891253350514),(1036,864787894874734625),(1037,14026506272),(1038,130857387450534),(1040,1071959527463968907),(1041,999917329071677587),(1042,70426718083504490834690182),(1045,842274297670213779),(1046,1035949972367917177),(1048,869295894897623185),(1049,12550873242),(1050,16711999683),(1054,1116998272919207993),(1056,1414190210337841178),(1057,1711436585663037469),(1058,1071985919098314891),(1059,8117288054694178029595),(1061,9335137998015014060236),(1062,139102985822269),(1063,11437499272096353927190),(1064,1116999922856960055),(1066,8191322758108935299219),(1067,3481963),(1068,16980476124),(1070,11585073225236054728730),(1071,562985691509047338),(1073,122060489121946),(1077,16980582553),(1080,1071953480082743435),(1081,74962293218737005958660296),(1082,12550758539),(1084,2040040),(1085,8634112159971199967296),(1086,102816619405466),(1089,12953452704),(1092,14899765334),(1095,12282175635),(1096,999919527894032538),(1097,1288077324331466777),(1099,11806479192865622130720),(1100,127005405601927),(1103,68725584314442),(1104,30226503176130749723328530),(1106,122060219768855),(1107,16712106173),(1108,11806479192865420607517),(1109,869298093920813089),(1110,75264635367608206803747010),(1111,106115221397657),(1113,30226503189645946920697890),(1114,1035949974516023496),(1115,10552519497145680920598),(1118,1049465171914449106),(1119,563016481593065532),(1120,118211594469399),(1123,869297544366366874),(1124,136905372786872),(1129,10551947485560669921312),(1134,9150404801458388541468),(1138,16175161566),(1139,986391134678147211),(1140,1288077325875019802),(1144,869297544165040273),(1145,74962256325246109491986630),(1146,7674638256168789745799),(1147,995415927595483293),(1148,71939609680754869359984774),(1149,136902150955161),(1150,1085496715363344529),(1151,139104395952333),(1152,1558296054712582203),(1153,1085498366912733360),(1157,16980582584),(1159,1396163716999209010),(1160,1067475172176052429),(1161,869298093920821393),(1162,1139542662825083059),(1166,7158165463548002771082),(1168,981886983817371675),(1169,16644178007),(1170,104581381609640745281486940),(1173,139104060137642),(1176,1558304301049856059),(1177,1135035763588563019),(1178,8117432186925086769185),(1179,16175128798),(1181,136352327729185),(1182,1117024661869609017),(1189,544971292731113504),(1190,96718677800160054364004384),(1192,68727262109756),(1196,1666466560019808338),(1198,6490985157319089344654892337651744),(1203,9335151511563212128460),(1204,122060220317779),(1207,562985691509030944),(1212,901329760961706433388141428779),(1213,282280555275775397087943393298),(1216,16980344941),(1218,1139532215182966941),(1220,6973711533054328791094),(1221,999917328065290393),(1222,1288079524898250777),(1225,106114617385105),(1228,1121499123901767834),(1229,1540294300318351379),(1230,16712081639),(1231,1085473625686147217),(1233,58639839069354977142194310),(1237,138553096011869),(1240,139104126894186),(1242,1085496717980950733),(1246,1085473625417654417),(1248,16711999689),(1256,1842008535437951003),(1257,1639378441399312428),(1258,986394433816969373),(1263,16980345011),(1265,1085498363825406097),(1267,8670987648018593210506),(1268,12953297049),(1270,299615947582657213401764790290),(1278,102816082509963),(1280,1040432681274695830),(1285,11437499272096421175334),(1286,139104060145843),(1292,15772115115),(1293,1958123),(1295,119856968712225),(1296,131953878859803),(1298,563016481593057340),(1300,9298244511517399384240),(1303,995415378779332754),(1304,138553096110173),(1305,6789108968389319229585),(1308,981886983817895994),(1311,968374537145409671),(1324,8191345281055142944907),(1325,35737886392352),(1329,1139531114798727325),(1330,1139516821147680944),(1331,139104932954299),(1335,1558304301117038618),(1336,100617260572822),(1338,72846525446946367144100034),(1339,139104060145757),(1341,16644751512),(1345,15503966383),(1347,128657222991978),(1349,96768768655403),(1350,15772401839),(1351,129204428857483),(1352,9187478466036227449016),(1353,828750302903738504),(1354,12886081569),(1355,138548935098401),(1356,100617059221639),(1358,76473265958251212253388978),(1359,13208386729564038815782),(1363,16175055023),(1364,8781704123664945242247),(1367,1135039057962213437),(1372,1630361895557619754),(1376,968375087236792473),(1382,1842008533760188443),(1383,8191345281055143190685),(1388,7416487435122425118868),(1389,968375087236792467),(1392,11437499272096421175318),(1393,139100771729562),(1395,1040454121281675399),(1397,119857236893723),(1402,1139516821147631786),(1403,1139544861982597307),(1404,8781686107067412504710),(1405,117659959230487),(1411,1396163716999208998),(1412,1288061932712206361),(1414,71939720181062680058085511),(1416,968380582781444234),(1417,136901614035083),(1419,134703195054263),(1420,131956026343451),(1421,134702725046299),(1428,14942425704639981224002),(1429,1630397080600928330),(1430,15053106169082238533698),(1431,1058470171944280203),(1433,123617129618052973334986786),(1435,1522279351986053138),(1437,1558295504352665629),(1439,1751936542890541083),(1440,102816619372694),(1443,30225543823830730227941410),(1445,35738154827808),(1446,1751936542622105623),(1450,130857454854339),(1451,15384998938672699645978),(1454,8080538681735304495137),(1458,66196547657538609962229900),(1459,9335043381186522202265),(1461,14462634693044667080722),(1464,7674566196924947456136),(1468,111829881506892948957519927),(1469,8854815499535557951528),(1470,1135035763588415581),(1471,12886179873),(1473,190222692999197),(1474,8191300230214388465785),(1475,1053948423999258730),(1476,10470162465),(1481,106115422748825),(1482,105565598990369),(1483,157234122432534),(1486,12886147105),(1487,10470228001),(1490,16644243600),(1491,16980582583),(1492,138555109343356),(1493,136354408366170),(1494,138552827641980),(1495,869295894964707473),(1496,10201727009),(1498,106115489857681),(1499,1135026965348057115),(1504,106113140916257),(1505,8892384591956029939818),(1509,16107880600),(1510,117660227665978),(1511,117658214400028),(1512,122607359090854),(1518,9298240006267967332527),(1525,14899929283),(1531,131954348662937),(1532,1974494),(1533,16644964566),(1535,13355960682153648021546),(1537,56825306493165181198278796),(1538,9335052420824926757018),(1539,126456722931745),(1540,864771402066083873),(1541,104580717454782197068726298),(1547,128108541304966),(1555,1558296054712647739),(1558,128655746220065),(1559,119859653066785),(1562,16174686353),(1565,1558296054712639514),(1568,8892393615649100128401),(1570,7932820613957418115208),(1571,1085494516071653521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2441957 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6f400a822908ed 0x10143bc401583fa 0xaa41748638834b 0x159c23981330612) (w 0x14442da852f0a62 0x22bc38e41bd82b2 0x1a740a181bd0212 0x8a60f78b9703be)) (q (w 0x140426a85390a6a 0x1da435c80450a22 0x5438381971796 0x93e3a78085041e) (w 0x1b543f5855302f1 0x2f2c12786ef0112 0x225a127c065000a 0x1bc3c281ef173a))) (q (q (w 0x6bc0338c0515b6 0x240bb822b0e3a 0xcdc03281fd008a 0x1c1c27f8593049e) (w 0x20c40094067802a 0x1a7432d81ef022a 0x1f458484d501da 0x65c28885390cfa)) (q (w 0x8ec48940ed8dde 0x6bc35d865b0026 0x3b42f9806f1442 0x11403386ef032e) (w 0x83c00a870703fa 0x19e127833700ca 0x3448e820d17f5 0xfdc5e580650012)))) (q (q (q (w 0x8a4570406580ce 0x1943778197010a 0x144428085390a6a 0x19c1fb874f1796) (w 0x1c1c3b486b9008a 0x126a00ac20f002a 0x65c2c240658482 0x2ae2033c7070462)) (q (w 0x7a2076c2d312f2 0x45610280890366 0x2f2c0d9c0690b29 0x23ec34e4115822a) (w 0x41c081871d0cfa 0x45437783870212 0x5642a5411597f6 0x1a40d8879283d3))) (q (q (w 0x25ea0fec1150672 0xfcc2bf854d16ae 0xe341c883c901f6 0xff433e8785020e) (w 0xddc03c805d0116 0xd8c3ae8769008a 0x5408a833900d2 0x564000405d83fa)) (q (w 0x4560ac852e8003 0xf720fec1590a61 0x5642d2420f82b2 0x8ae0ac87f28453) (w 0x148a03bc15900ed 0x564293424f82b2 0xda60ac85808607 0x27421c3c1590d91))))) (q (q (q (q (w 0x5640a843dd82b2 0xfce0ac843a82a3 0x2ca21fec1591599 0x564596443b82b2) (w 0x148e0ac8b4c8937 0xf52293c159167d 0x5640d043d582b2 0x30e0ac80c28343)) (q (w 0x1422265c1590995 0x5641ca450982b2 0x11ce0ac8472872b 0x37a297c1590f45) (w 0x5642c540df82b2 0x152e0ac85628a63 0xb220cec1590339 0x56415542c982b2))) (q (q (w 0xac60ac82b08557 0x1aa087c159021d 0x564029406b82b2 0x19fc0d5823880a7) (w 0x15522a6c5d702b3 0x1a742a68b190206 0x25e03c8009012e 0x5402e88c71631)) (q (w 0x1ce430d843500b6 0x1ebc3c3405b812e 0x1764b4875d1632 0x1b14034809793d2) (w 0x185c009443580b6 0x19f44c6869d04a2 0x1d743778739086a 0x16c36285110a72)))) (q (q (q (w 0x167c02e425182ee 0x16c362806904a2 0x1763c8879280b7 0x16c034808f012d) (w 0x16e02d859d00ba 0x16742eb81590c35 0x9241f9405d802a 0x1e143d486d4812f)) (q (w 0xb4c28e889f0f5e 0x1ce415a848f0ef2 0xdec18a805d0eba 0x14720acc06906ee) (w 0x8ec3bc85790f5e 0x166c18686110026 0x5e408e86ef127a 0x5e63ae871d0f06))) (q (q (w 0x56c23882e108d9 0xb34167877906d2 0x140c44f851d0fde 0xf2427283150ed2) (w 0xb0c0bc834b0f0a 0x186c0ac82b7055a 0x15402d85a10eba 0xdec1bb83150672)) (q (w 0x1ef20acc05d00d2 0xfbc24e87850602 0x16d402d85a10eba 0x56e02e85110ba6) (w 0x18443bc82d30939 0x16d42e9815b127a 0x170400b82af0a22 0xddc151831502b2)))))) (q (q (q (q (q (w 0x1d7438e806906f6 0x5e02d85a100ba 0x1ee20acc05b0b41 0x64c0ac80fb0f2e) (w 0x144426a853902b7 0x1e402d871d127a 0x13520bcc6ef002e 0x1e402d871d02b6)) (q (w 0x56e2888539002e 0xf24128c23b04e9 0x2cc05f8617049e 0x1ce435c876901f6) (w 0x1e43ae805b0e3a 0x14e402a834b0f0a 0x166c28187ef0a22 0x5c047805d023a))) (q (q (w 0x5c0f9867c802f 0x56402d871d02b6 0x1d2c36a81790dde 0x16e0348798802f) (w 0x28ba02ec0dd1241 0x5dc5c24069884e 0x56e24b85ca82b3 0x14ba0bcc3f70811)) (q (w 0xb1401e42ad8206 0x1bdc0eb86de856f 0x1e143fd80a6858b 0xb3e00987450cc2) (w 0xba41c0837f041d 0x83e28c85b30c72 0xf1c35182cf1759 0xb3e1fb81770e46)))) (q (q (q (w 0x20ac00781a311cd 0xb86009820d0f5a 0x5dc3918109059d 0xb3e3a282e10e1a) (w 0x15140ef81970985 0x1c8c1a0850903de 0x1c3435f876f06b2 0x160c3aa86f5010a)) (q (w 0x144c3308bad023a 0xd6439142e187ee 0x41c08486610d06 0xb8600982e105d3) (w 0x84c19cc57309e1 0x2142aa80b306d3 0x4c5d682e90eaa 0xb861fb82e10dea))) (q (q (w 0xfdc17082cf1759 0x45c0df899e859f 0x4bc3d942e1937a 0x1a0c4f4872285d3) (w 0xfbe0838109152e 0xb3e1fb82cf07d5 0x8aa204c3350775 0x16442694427849e)) (q (w 0x11b60848722886b 0x2ae422b816902a1 0x204454f415185a6 0xaa44cd80c2891f) (w 0x7442aa449d8dca 0x1cc60141d18d76 0x14dc30781ce8987 0x140452d8405047a))))) (q (q (q (q (w 0x252c4b78b4b0a32 0x14be35c87690ef2 0x1aec1e8823d0bc5 0x132a2a6c1f1032e) (w 0xf442c985830abe 0x1dcc29784ff023a 0x1c1a265c6b90ed2 0x3ea2a9c23103ae)) (q (w 0x8c407186b90a46 0x38e3b486b90a56 0x1712295c24f0561 0x8340554563831a) (w 0x1e2449d880905aa 0x159e07e88bf03ae 0x1aec28181930ab1 0x2dfc5ce80750ace))) (q (q (w 0x2e54004846d0792 0xccc260842e8ab3 0x49c04584308667 0x6b4199893b0706) (w 0x3dc5704333973a 0xac28088090a6a 0xde405582b503de 0x1e24093808b065e)) (q (w 0x2e542ac82410666 0x2e7403a829d01fa 0x1423683c916fe 0xcce1c1865081ef) (w 0x6a40e585f31276 0x314075835d06ae 0x2dfc5ce807501fa 0x2e5406080f68397)))) (q (q (q (w 0x8ec2528c2f0396 0x1d414e80fd0532 0x24ea07bcb7f173a 0xbc60441cb8706) (w 0x2e7407e803f11ea 0x86a14cca9516fe 0x1914007435d82ae 0xfdc06087d48863)) (q (w 0x1e4042812706fa 0xf44280853503be 0x4bc3ed8197029a 0x125c0078287086e) (w 0x86c0b144a58b4e 0xa1c2d381cd094a 0x124c31a421b801e 0x86c371865902c6))) (q (q (w 0x3c14482870b4e 0x196400941638862 0x86e2d3800f050e 0xa1c3ff835d0b55) (w 0x113c219443184ae 0x55c24987c7027a 0x10ce2d388f2827b 0x206a227c4710881)) (q (w 0x216425083c3006a 0x10cc21b8173089e 0x57c24b862d029a 0xa2410d8431027a) (w 0x169c0078295050e 0x2b8c10b87cf02c6 0xe0c3e6443382c6 0x169c4798aa707ee))))))) (q (q (q (q (q (q (w 0x1d0424b8287052a 0x2b8c21980d50927 0x86c218813d02be 0x3c14a82870512) (w 0x283206ac1630b4e 0x124c3ea814d089e 0x4f4316815f01aa 0xa542d382570862)) (q (w 0x86c0078289050e 0x18f442840d582c6 0x2c1c39c883503de 0x1f3409785010a6a) (w 0x14541fb88f9086e 0x58c00782870b4e 0xbfa09ec21b0fce 0x1f320afc3af0afa))) (q (q (w 0x131c1c1879d1182 0xa1c145874110a2 0x169c02d815f106a 0x6ac1d5415f8836) (w 0xdf403c81de8357 0x16c43e68535095a 0x6ac152851d0a02 0x4bc0b9815f05a6)) (q (w 0x2d5421b862d0872 0x169c0a6835d11f2 0x58c00782870516 0x1f541e4821b0fce) (w 0x1b2c06a87d7027a 0x4c248861a81ab 0x13ac1c0821e827b 0x170c154831d062e)))) (q (q (q (w 0x21a0afc5110ba6 0x7f42a0815f0a62 0xf442a4819b0606 0x55c3ed80c10ebe) (w 0x146442b8bff0e6a 0x3c2f085c9029a 0x1f5406a85e50026 0x2fac23987cc810f)) (q (w 0x18b416987a103fa 0x147c2f085c9051a 0x3c00985110bbe 0xdf43e6415f8faa) (w 0x42bb819f11a6 0x1d7c2a48079009a 0x14e40af87db0182 0x1f542e4814d0a22))) (q (q (w 0x21e04383b7001e 0x57e0bb818915f1 0x35409e81738bea 0x21c327800f0026) (w 0xb245a54087801e 0x11c43fe419f8496 0x8b41178a9d0756 0xa2c0a680d9077e)) (q (w 0x1f7c22d41ab8512 0x43418383010e72 0x215c0cf87450356 0x53428885190bbe) (w 0x17842e48625052a 0x5cc146862d0b4e 0x21c09e80130c9e 0x43600780d50bca))))) (q (q (q (q (w 0xdfc1c08309084d 0xf0c3e686390106 0x1f3c43183bf07ee 0x17842e48555021a) (w 0x85c1cb82890516 0x4c32781730fb2 0x3c06a8087027a 0x14c18085c6821b)) (q (w 0xfdc1e187cd0c72 0x2cc07c8863077e 0xa2414585c9021a 0x5343278173072e) (w 0x4c043828d0c5a 0x3c06a85e5027a 0x4f4009864f02be 0x1522086c00f01aa))) (q (q (w 0xeac029819301f2 0x64c538867082bf 0x152444986e300f2 0x3c0a688e90aaa) (w 0x6ae28885390fb6 0x11cc10dc3090c71 0x6ac05983bf0786 0x17240af899b03fa)) (q (w 0xa2414585a70bc2 0x21c3278173072e 0x534007813d0026 0x14442e1810d0fb6) (w 0x43606a85e50552 0x2cc2aa807906f9 0x4343e683f710c6 0x4c043864f02e6)))) (q (q (q (w 0x21e00780d5027a 0x34e06c83e701a5 0x5f206ac7d30ddd 0x280206cc54f0852) (w 0xe3c2134105820a 0x2cec20082e30636 0xf2c2e985df1202 0x55c23e892a821b)) (q (w 0x9844c284e2827b 0x5ce0fe853082bf 0x1ec2aa80bf03f9 0x5f635386e90a62) (w 0x6ae32a864302e5 0x2fc0d58189175d 0x1f40f985550502 0x7bc04d801302fa))) (q (q (w 0x194c12d82ec83e7 0x7cc37384670026 0x6242be41f38136 0x119c00986530ec2) (w 0xdac37388b703f2 0x7e628885390136 0x1a5c34280bf02e5 0x5f403e898d0aaa)) (q (w 0x144429c81f303f2 0x6ac0c4828082e7 0x4bc0cc818104fe 0x4c03e81dd09aa) (w 0x4742c1809b02fa 0x9fc0c4871482fb 0x4c329812f0302 0x5f41b586e703ba)))))) (q (q (q (q (q (w 0x160c04d851302e6 0x1b404f4173823a 0x149c2a5853f0292 0x268c37f805d017a) (w 0xe3411d816b026a 0x1cac137826b04fe 0x5dc38a86b10eae 0xe4424d406d8166)) (q (w 0x242c11e876304ea 0x1d5c31485930186 0xfdc35881fd049e 0x27c4fe805c813f) (w 0x45409684cd001e 0x2cc35887570e56 0x7fc3b081fb03de 0x164c2a1855500da))) (q (q (w 0x1c54289811d09fe 0x5cc009813502ee 0x1bfa02ec3f7076e 0x2d405e869510fa) (w 0x5cc2aa80b300ba 0x1d8425d83f7076e 0x1554009806d03fe 0x150c2c9811d0a26)) (q (w 0x5cc0bb871509fe 0x1d6202ec3f7076e 0x1d8a036c75b0ffa 0xc2431c83d7174e) (w 0x1ac402e8bab021e 0xedc0b9809b0eae 0x2fc127405d87ee 0x1a1a03dc07b0aaa)))) (q (q (q (w 0x49435e84b1098a 0x14c4115807b0246 0x176c28f85010c1e 0xe441c6839309fe) (w 0x27e3af819c80f7 0x93c1378571030d 0x15a4191809f013a 0x4ac09486b30962)) (q (w 0x164c03d84190826 0x734280860f09fe 0x5cc0bb805d0502 0x17604d83f7076e) (w 0x4a03dc0b901e9 0x21f4335409d8446 0x3d40e086630166 0xf243de830b00f6))) (q (q (w 0x199433b81770cda 0x17fa04fc5110ba6 0x101407687a1049e 0x19f4141867b05a6) (w 0x19d428c88570cca 0x2e9c341410f8d06 0x13fc2c98629013e 0x16fc3d2409f8cea)) (q (w 0x1eb42798c1706f2 0x27c0098091041a 0x1741fb83b7013a 0xdb411384fc813b) (w 0x4445a0817f151e 0x2ac056801f006e 0xd0c007829d06b6 0xa2c18a85bf096a))))) (q (q (q (q (w 0x2b6200fc7ad0a26 0x7c1bc82b50376 0xedc56087ad0326 0x7e048801307ee) (w 0xde38a80c10ded 0x14ec3078205003d 0x41200fc11d0a02 0x7e00f80130122)) (q (w 0x11c41838c4110e5 0xf2428b87bd174a 0x147c289867d021e 0x19d434085110bbe) (w 0x18fa04fc679081e 0xedc04f867d188e 0x17404e801f07ee 0x504155401f8026))) (q (q (w 0x8ec11a819303b2 0x164c0fa830d1296 0x27608e858309fe 0xe541fd84c909b5) (w 0x103c33c8471021e 0x147c33b858d0942 0xc1c33a84ff0bb6 0x30d4340867d0616)) (q (w 0x198c222866d013a 0x2cc06080b90cd6 0x176c28f86650cee 0x19f433a866909fe) (w 0x7a407a409d8c7e 0x27405cc555013f 0x174c33286770616 0x27633a86690a22)))) (q (q (q (w 0x8ac1c786370d01 0x199433b85550a46 0xf0c27f85db0a3e 0xae42954105869a) (w 0x43e05f839d060a 0x1ef431c8683020a 0x199428885b5013a 0x144c33486750cee)) (q (w 0x1a540888b66813b 0x8ac1eb83d90ec6 0x2ba082c34d0786 0x18cc0f781111622) (w 0x11dc0ed869513fa 0x1140cc80b50dfe 0x194c082824f0a4e 0x7c04e801301f2))) (q (q (w 0x160c1b183b700ba 0xfdc39580b3023a 0x18e428885b5021e 0x14242a281de815f) (w 0x2d608e8583032e 0x1c5405a83690dfd 0x1d8407c865306b2 0x2cc08780af071e)) (q (w 0x7c04e80130a26 0xd8c1fb83b700ba 0x2be28885b50c72 0x21ac05581111461) (w 0x84c1fb84f10392 0x1d6c3fe8292820b 0x1e7c17282ef029a 0xe3c0fa807707e2)))))))) (q (q (q (q (q (q (q (w 0x4c28981050ec2 0xedc02e801f013a 0x16d427f859306c6 0x16b431c834d0a22) (w 0x45c5c9410587ee 0x2740828715022f 0xfdc1db805d003e 0x142c3b1410586c6)) (q (w 0x12cc11d84fb098a 0x41437f819710ba 0xedc1b18653064a 0xf0c08e853b07ee) (w 0x20403c8639069a 0x192a082c5bb0aaa 0x26ac4d8864915ee 0x5342b184c507a2))) (q (q (w 0x6040c181d30966 0x108c097854503aa 0xc141cc8557080e 0x15441c782b9057e) (w 0x186408287bd0562 0x2040fe824f0bd2 0x4c28980af0aaa 0x14442da83f7076e)) (q (w 0xd34280860f0bd6 0x11c440240af8c72 0x173c286814d02ae 0x2daa082c3c31312) (w 0x213425941358606 0x4d402683230d76 0x1bd42aa81050dba 0x2bc37387bd021e)))) (q (q (q (w 0xedc02e801f0026 0x14442da836307ee 0x1af2057c6390786 0x7bc27484c509e2) (w 0x49435381d90962 0xfdc1db8123023e 0x1c0409e8766820b 0x65c5bd876f08ae)) (q (w 0x12bc25887bd0732 0x4a414786e90eae 0x104c20b82910256 0xd3408280af0832) (w 0x18e42c1860f10ae 0x4c08e85010a32 0x2be1fb83b7003e 0x136a082c1350f29))) (q (q (w 0x13c437a84c50792 0xfdc373821310d6 0x1bbc28984a108e2 0x20140a68498821f) (w 0x1bcc2cc86f5101a 0x11c425186e7021e 0x274009818d0942 0xd8c1fb83b700ba)) (q (w 0x1bbc18385130c8e 0x1fe2087c01f015e 0x4441a180630c62 0x1224054837904ae) (w 0x103c410854f1622 0xa540bf83f7076e 0x144c009818d053a 0xe8426b80ac8253))))) (q (q (q (q (w 0xc541a180590c62 0xedc05483790222 0x2be202cc29d07ee 0xb2c0948059011e) (w 0x634289844d0586 0x44412240598026 0x1d7c1f686fb0253 0x27400980790116)) (q (w 0xc1c1b1805d003e 0xedc2888539015e 0xcbc1bc412b87ee 0x1ecc0b0842b14ea) (w 0x164094800908f2 0x2bc18385130946 0x4c0c685110ba6 0xedc02e801f013a))) (q (q (w 0x4a6095836307ee 0xe8c0a683d11471 0x174c1b6830108f2 0x4bc40141358a22) (w 0x207438886fb0e82 0x160c09a89e90252 0x6342518059023a 0x2bc18385130026)) (q (w 0x27408785110ba6 0xd8c1fb83b700ba 0x21c23c4129803e 0xe2c115413d801a) (w 0x11043be87670293 0x11423c824f029a 0x208435b813d001e 0x16444c812901b2)))) (q (q (q (w 0x4c289818d0946 0x174c184830b060e 0x11c4288851910ae 0xd8c02e809d015e) (w 0x1661fb83b7003e 0x10140af86010cad 0xb4c5c184570c82 0x198423e89b10822)) (q (w 0x164327865f0b32 0x146442b85110ba6 0x1661fb83b708e2 0x44403983710155) (w 0xbe434e88f309ae 0x1de42438b830536 0x14442e985130822 0x7c1b1805d013a))) (q (q (w 0x1e0c2cc87850cb6 0x1641fb83b708e2 0x8c404f80668253 0x4c4f48443127a) (w 0x43c28885d30616 0x7c1b1805d013a 0x1ae43b483f7076e 0x19e09480af00b2)) (q (w 0x1da434e87af00f5 0x148c0a4407b8d72 0x5ac20681f7013f 0x1c743b9830d1296) (w 0x1ae403d89e900ce 0x27402c87830ed2 0xc2c1b1805d003e 0x13fc2c980af0612)))))) (q (q (q (q (q (w 0x144408e85830ba6 0x1661fb83b7021e 0x7f4033c38b00ed 0x1ae404f8555017e) (w 0xc2418587830ed2 0x6340c5880e80f7 0x16403d84a1030a 0x2bc18380130a26)) (q (w 0x2c6c3204059821e 0x42c07a84f10c92 0x26ac33082130382 0x1954321886b0c96) (w 0x4c0c2818d0316 0x18a42c980af0616 0x16428885d309fe 0xedc02e801f013a))) (q (q (w 0x12fa03dc36307ee 0x28e238864f0146 0x7240958a330269 0x84c27884e10146) (w 0x2740098499029a 0x11241b1805d003e 0x1ec25080590946 0xedc08783070a26)) (q (w 0x136a051c3f7015e 0x28c2a7877f16fa 0x84c43584f1098a 0x103c24c814d1002) (w 0x1284251858d08e2 0xc1c009851300f6 0x7c04e8059015e 0xd8c1fb83b700ba)))) (q (q (q (w 0x174c18580b880f7 0xda411840a38a22 0x1da435c80a30166 0x7c04e805900f6) (w 0x43c057836300ba 0x1b202cc3f7076e 0x103c24c854f029a 0x2cac23c406d88e2)) (q (w 0x1b406c875b0602 0x11c4251851910ae 0x144c329818d0942 0xf42036c75d060e) (w 0x504206407b8736 0xc344a587bb047a 0x1d842c68af88147 0x44438a80a311ea))) (q (q (w 0x65c03d8aeb13d2 0x194c0c6806d0dfe 0x1643ab86b10eba 0x13fc08e85930b06) (w 0x4c0578307021e 0xd8c02e801f013a 0x7e1fb83b70a26 0x16609c8255046d)) (q (w 0x8d202ec23b03ad 0x3f45c981a909ce 0x2a2002c01f000a 0x302400dc08f0036) (w 0x7c07e855b1726 0x2e4c5bf4005800a 0x7c07e80050af2 0x6245e040058026))))) (q (q (q (q (w 0x1ee07e827700db 0x1ec54a818d0b41 0x2aa04ec01f0026 0xf0c1e483ef09ae) (w 0x1cc1fb8c2f01fa 0x4c03d852516fe 0xd8415040a9803e 0x18c05585af0386)) (q (w 0x15c01080eb0062 0x2a5400280fd07ee 0x14943888b7f00e6 0x15e00f801300f6) (w 0x3dc15089030b41 0x261449d83ef0226 0x2ac2d78c090426 0x2a5407e85130036))) (q (q (w 0x3045bf8073013a 0x20240cb8525185e 0xfdc1db8711014e 0x14009807b172a) (w 0x7c08480570152 0x15e45f893a800b 0xbd400e80750541 0xa6440c80e7126a)) (q (w 0x2c004802f10e2 0x2dfc54a809d000a 0x7c07e851300f6 0x98423640058026) (w 0x3f4441400b8792 0x24ea036c01300da 0x6fc27883ef144a 0x30bc11d81c704c2)))) (q (q (q (w 0xedc002806d16fe 0x1a02002c01f07ee 0x82c1f7407b820e 0x23c411d825f0cd6) (w 0x287c5cf83b71156 0x5dc4048bb107ee 0x145ce835500f6 0x7c0838013003e)) (q (w 0x7e083835e800b 0x1ee0e181b7085d 0x179a036c06d003d 0x6c54a409d85b2) (w 0x6e03680fd003e 0x1419b80c70771 0x2a452c8c088153 0x1b45bf801b000a))) (q (q (w 0x88411d84c28153 0x47429d802d029a 0x30240178b95032e 0x2a545ce8b7f0036) (w 0x1efc01e402d80da 0x1401688090122 0x23dc00e802f01fa 0x3cc54a8b9d0bea)) (q (w 0x6c60480cb0152 0x23da016c06d16fe 0x34045806f0b5e 0x2dfc5ce80a9005a) (w 0x1682016c06d152a 0xa8400e803d0aba 0x3f401782d916ca 0x1b454a8b7f173a))))))) (q (q (q (q (q (q (w 0x7462240a98512 0x6e407540af91ee 0x1bc19b85f3015e 0x6c07e80a91812) (w 0x1b454a8b7f173a 0x2dfc0168b5d0512 0x1fda016c01b00da 0x1732054c1d704ce)) (q (w 0xa8c0498c2d000a 0x6c15a8c2f060e 0x24e016806d0582 0x2be002832d06e5) (w 0x2a205cc0051315 0xdcc03c8357108e 0x2bc07e800506f6 0x1a442ae80a980ea))) (q (q (w 0xbc5ce80b91012 0x31e0368a9516fe 0x9a40c2817b0025 0x84074823b004e) (w 0xbc5ce80fd00e6 0x7740978a9516fe 0x202403c893b03ea 0x2a4a06cc11d0b06)) (q (w 0x30b201cc0391626 0x5ec169813f07b6 0xbdc0598027074a 0x74050831101d2) (w 0x2e7407e80390076 0x4c54a8b7f005e 0x30bc28885d301b2 0x30240638b9d0172)))) (q (q (q (w 0xc541bd8b950036 0x1b41b9806909b2 0x2a40168093000a 0x2dfc00d8c09005e) (w 0x2e44048b95152a 0xe60368b9d0126 0x24c01c808b06f5 0xe60368b9d000a)) (q (w 0x1a4454a855d0e39 0x8201dc06d0072 0x3f40028009014a 0x1a6036802d16fe) (w 0x1a4604832f10a9 0xad405c82c50476 0xb401b801b000a 0x2dfc5ce8075053a))) (q (q (w 0xe3c450406980da 0x309c1d1893b0646 0x1b461783c3133a 0xddc04882c48127) (w 0x2e740028c27062a 0x8ec005806d172a 0xdc61780fd0042 0x24c0368b7f005a)) (q (w 0xdc38b86ab172a 0x208c3fa806d005a 0x1d41a2800500d2 0x2e0368b7f173a) (w 0x8423686db06c1 0x154230832d1046 0xa7c03a83110016 0x30bc01c803b053a))))) (q (q (q (q (w 0x3f40028b9d16fe 0x21ca005c02d00da 0x2c2d0848d05ba 0x11b42cc8471081e) (w 0x1b40168c2f1276 0x12c410c89508073 0x17dc616840517fe 0x24ec26381ed0c1a)) (q (w 0x301c236803900da 0x1b45ca802d185e 0xee03685a08073 0x1014169898108ad) (w 0xd447f884b185a 0x7b42fb8c2f081e 0x1b401c803b180e 0x22c0804035805a))) (q (q (w 0xdec15b82b48073 0xbc00580fd000a 0x6c00f80391812 0x1b454a803516fe) (w 0xc541e487868077 0x22d4036846d185e 0x2cc01e801d04c2 0xec20180e901e2)) (q (w 0x1454a8c09005e 0x2dfc005801b01fa 0xe4016805500da 0x13ca00fc01f006a) (w 0x1fdc0f787a5117a 0x114c03c80911012 0xcf201ac01b000a 0x1bc41183770b5e)))) (q (q (q (w 0x2dfc00280350116 0x2e540368b9d152a 0x1f14016801f00da 0x7e00f806d173a) (w 0x2ac03181bf01cd 0x22c07e800506ee 0x34150803100de 0x202201ac0051046)) (q (w 0x16bc01a403983ae 0x1b454a806f0116 0xe201ac06d16fe 0x15c002887906a2) (w 0x9041e18c2f0182 0x15bc4c2846d172a 0xd8c444802d00aa 0x1b45bf801f000a))) (q (q (w 0x1aac34d893a8073 0x168201dc06d0e2e 0xe401b803b133a 0xb461783c300aa) (w 0xdda01cc01f00da 0x1d41a18b710142 0x1d405d80aa8077 0x1404883770686)) (q (w 0xd45bf802d01fa 0x17202bc03900da 0xec07480210166 0x2c01680fd000a) (w 0xd4604802f172a 0x1b454a8b7f0036 0xee02b88090072 0x121202bc36f015d)))))) (q (q (q (q (q (w 0x15c15082fd186a 0x9840e381bf0156 0xf401f86d3003a 0x3a40148021004e) (w 0xd8c444800b01fa 0xbc00f802d000a 0x2dfc00d80351812 0xec01c806d152a)) (q (w 0x2e740368b7f00e6 0x954073400b80da 0x2dfc064801d80e6 0x3f4005806d173a) (w 0x3024062801c803f 0x2c00d80fd003e 0x760368b7f173a 0x16bc15081a908d5))) (q (q (w 0x3024062808b00de 0x1a4400e802f0062 0x1b45ce8b7f152a 0x13ca005c00b0036) (w 0xd3c1c3401b83de 0x17c412e85a90616 0x1bc412083c90f7a 0x30b200ec5030fde)) (q (w 0x41c33d401f93d2 0x1e1a00fc62b003e 0x860028555114a 0x9e3bc800517f1) (w 0x176c3af851f013d 0xd64009402989fe 0xbe1eb8472805b 0x1df410a8bc30ef1)))) (q (q (q (w 0x9e013874d0706 0x2a1a018caa70ef1 0xc6013803107ee 0x1d6c0c580d7170d) (w 0x19ec1c987790efa 0x9e0098031004e 0x29ea018c08303f9 0xd60028bad09be)) (q (w 0x14339831d184d 0xe44198bcc8073 0x1e2428880b30ba6 0x19d453d803509e2) (w 0x2f2a01cc0050ce6 0x19c401c83e30892 0xd431b83c309da 0xe60028a7b175a))) (q (q (w 0x2eb431b83c306c9 0x14339866b14f6 0xf63c882fa8077 0x14419833f0cb9) (w 0xf401d8674807f 0x13c431b8039007e 0x1453d8bad006a 0xec1d3807a8077)) (q (w 0xd427886370072 0xd60028a7b175a 0xbea01cc00507f1 0x20cc4cc403b86aa) (w 0xf7c1ee849a807b 0x5dc33682410382 0x18a42c986650cee 0x50c0de403f89fe))))) (q (q (q (q (w 0x23a457081df017a 0xfc3348afb032e 0x144429c86650cee 0x14339811d0b06) (w 0x81c58b84f0807f 0xfc5e6867100af 0x29ec3398381006a 0xc2403b405d800a)) (q (w 0xf45e7820307fa 0x17433488e90166 0x144429c803f179a 0xdfc332867714f6) (w 0x13dc00286730702 0x1453d803b006a 0xc42db8328807f 0xf5c24d822b068e))) (q (q (w 0x164c31480bd0382 0x144427f83df0b86 0x19dc0bb866d0482 0x19cc1c0837f0cca) (w 0xe401d8397006a 0x19ac0028a7b007e 0x126c10d807680bb 0x17457d855507ba)) (q (w 0xdfc33286770cd6 0xec01a86730702 0x13c201ac00514f6 0x19741ff83b51066) (w 0x1453d8039006a 0x15c0704035807e 0xe140028727024e 0xd601a800514f6)))) (q (q (q (w 0xd2c3c7844707c5 0xfe41983388077 0x15e35880530eb1 0x3a02ec0b3007d) (w 0x7bc2b080639056 0x1a601a851304fe 0x7bc2b0813b00c5 0x4dc5e8818514b6)) (q (w 0x38409387270e26 0xaca031c035000a 0x205409d8a010112 0x14289827f03de) (w 0x4c0158137006a 0x1ac128878a80db 0x1a841278ae3046a 0x3c02c80450352))) (q (q (w 0x1db43a087b30272 0x2fec059865f0d7a 0x1c8405a86fd13fa 0x144c1c1876d0d7a) (w 0x21427f86290b26 0x1b43f688e90166 0x18c2888539023a 0x47202cc013000a)) (q (w 0x21ac01a406380da 0x44447b80ea80d7 0x2d2c4b781b50df6 0x77a036c1850322) (w 0x1b40c0812f01aa 0x13c40e381c90dde 0x160c01a85130426 0xb3c2aa80b3023a))))))))) (q (q (q (q (q (q (q (q (w 0x1c744ce806b1382 0x1554059803f133a 0x2144ce86ee807f 0xfe400280e1007e) (w 0x16400280630026 0x1661328296807f 0xccc01f406395c2 0x1ae01f893b000a)) (q (w 0x802015c1090055 0x77c0a181330aca 0xd404d819715c2 0x139408e85830836) (w 0x4240028651010a 0x2e54066803c80db 0x1ac00283f900da 0xfc5bf802b1012))) (q (q (w 0x49c16a8b408057 0x140708035000a 0xfe0538034807b 0x34144808708dd) (w 0x144c2e8803f001b 0xf2035cb2f006a 0x141fc8b2f1246 0x1b6009802b081e)) (q (w 0x213a037c0050df9 0x4bc3f68075810a 0x4c08e85830f66 0x2cbc01e8077800a) (w 0x1b447e806b00de 0xac207800507f2 0x1ae0028bfb0026 0x1f0427884490849)))) (q (q (q (w 0x19540de406d8426 0x195c32380750262 0x2f42c185eb09f2 0x1be136811d0a02) (w 0x32036c06d0069 0x1b2003c513000e 0x2cbc003806b136a 0x103c00283f90026)) (q (w 0x164284400d8056 0x1da406a86ef121e 0x162409384f90e3a 0x17ac08e85830a06) (w 0x1c1c002802b0a02 0x1c006803f08a2 0x103c00283f9165e 0xb42003c0130056))) (q (q (w 0x1c2ea8bdd0752 0x141fc806b001a 0x1e015840f0026 0xfe01a8741014d) (w 0x16634c87fb0cad 0xfc02487fb0cbd 0x14e40938383006a 0xe400980050a22)) (q (w 0x179429e8058807f 0x12601a87190e06 0x83427982090975 0xaa428085eb006a) (w 0xfc447804900b3 0xd400985d1024e 0xfe0158039000a 0xf40d188e707f1))))) (q (q (q (q (w 0x11da024c013000a 0x1ae313815501a2 0x117c47380870bf1 0xfe41c1806b0346) (w 0x4c5a08089011a 0x1260248005006a 0x1dc037403f807e 0xfc00280e10dfa)) (q (w 0x724412406b8056 0x4fc27884f30f66 0xd4009806b0426 0xfc00480990056) (w 0x13d2004c0050006 0x144c586406d8a26 0x2b4008818280df 0x1b4109807300de))) (q (q (w 0x1ac0bf818d01fe 0xac01a80130a26 0x240b08039007e 0xba43054009800e) (w 0x1dd43be82a91246 0x4600280e10026 0x384375805d11d1 0x17407d406b800a)) (q (w 0x107a02ec5110a72 0xd9c04285210236 0x14042f580e100ba 0xe0c008806b000a) (w 0x14288853901c2 0x2401f80070056 0x239c0f280688013 0xd401e8b410006)))) (q (q (q (w 0x1c4c0028727024e 0x2fea001c11d000a 0xc3b9800500b2 0x14015800907f2) (w 0x21405a40038026 0x1ae43b487070dde 0x1407085130e3a 0x1dd2008c0030012)) (q (w 0x17ba01ec0e500ba 0x1da42028145049e 0xf4154899b0ef2 0x14442e183830702) (w 0x14042f584f90022 0xc07080070012 0x278a001c02b000a 0x2a5400985a10a26))) (q (q (w 0x1944154860b025e 0x30b40158c07000a 0xc00685a0800f 0x782001c003000e) (w 0x140c2c484ff0b26 0x1bd4469870c800f 0x264c02340098ec6 0x460018035001b)) (q (w 0x11a015c9e90069 0xc015803505c2 0xf600180350da2 0xc01a8bf71725) (w 0xe4015803d0022 0x23a415340038006 0xe00180128023 0x4dc10281a703cd)))))) (q (q (q (q (q (w 0x1cea01ec003006a 0x1ec41308415102e 0x12c285403f8006 0x12e001871f082a) (w 0x2b9a02cc0030509 0x1b4c0b1815b031a 0x8c59783b30676 0xe400980030816)) (q (w 0x277c198842e80bb 0x128c1f184150aba 0x1a600185131452 0x1ee40f183c711b9) (w 0x1ae001827316fe 0x10a4025806d836a 0xc3c0c6818100d2 0x4c01e86450a26))) (q (q (w 0xd4023805d0006 0x8ec035404b8072 0x1a439d806c80d3 0x11c001805d0096) (w 0xd4009803d0072 0x11e00180350f8a 0x141407789b50065 0x1c7c59783b5074e)) (q (w 0xc205802300ba 0xd403980390026 0xce00285288047 0x23dc554842d001d) (w 0x4443fd830f031a 0x1cc01c85130066 0xd40098645008e 0x166c24140338006)))) (q (q (q (w 0xcc01f85a1023a 0x11c009803d0046 0x8e00180350f8a 0x1dd2019c085031d) (w 0xf61c186bd00a6 0x1409383970006 0x1f1401a403f8072 0xfc03c87dc808f)) (q (w 0xfe00180350046 0x24ec025c383024d 0x1fb201fc03f000a 0x1a601e805d810a) (w 0xe409383970006 0x72c01f8023000a 0x11a011c005024e 0x8e011803f8006))) (q (q (w 0xc7c09787b30f05 0xc3f683830cbe 0x38408e82170026 0x1740118049000a) (w 0x8c024800501c2 0xc4239403f807e 0x11e2c8805a8063 0xfc5bf80cd00b1)) (q (w 0x4a011c0230072 0x8c01c8035001a 0x8c08b8034801b 0x384015800d1246) (w 0xe60118177000a 0x8541ac88c90cb5 0x8c01a80130072 0x340158022806b))))) (q (q (q (q (w 0xdd401a848a801b 0x340098023000a 0x3401a8003008e 0x1661d86388007) (w 0x1542006c003126d 0x1bcc3be80238a46 0x201c1bb402b8eda 0x1d9a01ac0030dda)) (q (w 0xe62ff841301da 0x93a01fc0031519 0x1bb411582d30f42 0x148c01c40478dd2) (w 0xf141c780470052 0x177c28f80050056 0xae28885550d6e 0x4c01cc003154d))) (q (q (w 0xe3c4f6851c808f 0x1c0438587050706 0x2fc5db851f0792 0xc47240498182) (w 0xa61c7802880b3 0x16e00980031505 0x17618483d70801 0x1452035c03f0025)) (q (w 0x174239406d8006 0x15542ed806f87ba 0x274195407389fe 0x1de00180cb0776) (w 0x19e02e838f00cd 0x2dc11f81d109dd 0xe1a03dc4ff0b26 0x18e425484b705d6)))) (q (q (q (w 0x21e27f86290482 0xbc1c387a70a65 0xe041bf808707ae 0x13fc1a0862903e2) (w 0xf742aa402f810a 0x21c04081fc810f 0x2360e2882c8113 0x14442e980c10055)) (q (w 0x8a41ea84628057 0x1c1a049c12d0a66 0xc0464099808e 0x28a04ec013011b) (w 0x2fec04e86ef01aa 0x13fc2c986b90ed2 0x1e0c02d85010a6a 0x2a2a04ec099008e))) (q (q (w 0x11d422c409f830a 0x11ec2d840a1829e 0x1864267821908b2 0x183c11e85330c0a) (w 0x5bc22c40a38a02 0x50424740a5829e 0x1ee452d80a30296 0x23406d40a3880a)) (q (w 0x1bdc1c184e9024e 0x2cc1de8036814f 0x29c00940a98006 0xaec16680a8814f) (w 0x2ae37b81691082 0x2743908059014d 0x56436f40a780b6 0x13c08a812d087a))))))) (q (q (q (q (q (q (w 0x155425a8079062a 0x1ff410e81670432 0x1c6437b87170d56 0x21ec280860f0bd6) (w 0x180a056c0030e36 0xaf44e9838b0452 0x29dc057c639044a 0x8ec056847102e2)) (q (w 0x7b42fb87230e2e 0x2b82056c71b10f6 0x8ac04686df0a46 0x89415e838b024e) (w 0x1c5c35586390706 0x1bdc00985010a6a 0x2a62046c1ed0bee 0xb142aa882d00f2))) (q (q (w 0xb3404683c30152 0x7b42fb84570026 0x236001871b10f6 0xdc05b83e70d19) (w 0x2a637b88410156 0x2bc1e188590e45 0x2b404684710152 0x47429d87210e2e)) (q (w 0x21ec05381ed0bee 0x1c8c02c871b00b6 0x23604e871d013a 0x2f4053c1fd00cd) (w 0x1c8437b87170d56 0x27427f85db011a 0x108c15180b88153 0x4b459981430dbe)))) (q (q (q (w 0x49c21d849b0cda 0x127c1c1838f0726 0xf5c1e9824307e6 0x1c5c35585170956) (w 0x18a430e84c70dee 0x2ae28085eb09fe 0x1524033819b03f9 0x2ac2388469029a)) (q (w 0x1c5c355840f0152 0x1c8404687190dee 0x16c04e84ff0bb6 0x27438e4067891a) (w 0x634244406780ce 0x13dc009864b0922 0x16c04e808d00ce 0x8c2033c09d0e3a))) (q (q (w 0x11c3c1408d808e 0xc178882c813b 0x17f413e85908153 0x164c054804b0086) (w 0x2a6033805b09fe 0x6c4055c15d001d 0x134c5d482f10b22 0xfac0018863066a)) (q (w 0x2dc05486a30166 0x19c0468099013a 0x301434e40a980b6 0x7aa056c003066a) (w 0x12a057c0030626 0x26404e80b7015a 0x2a4033808d0166 0xf3c012805e8153))))) (q (q (q (q (w 0x134404587d70222 0xbc433083350d8a 0x14a012c3eb1752 0x94351405f81f2) (w 0x26405b809d0152 0x960598067011a 0x1b1400180951059 0x296c04f8548811b)) (q (w 0xc4c51f81ef0326 0x1e4001882d015e 0x27402d80130aaa 0x27402580250132) (w 0x1d7401486ee813f 0x11c04f86b90ed2 0x16ea014c099013a 0x2a6193809d83fa))) (q (q (w 0x1e4056c6c50095 0x1b1409340b58aaa 0x2b403c86f3010a 0x155403c80670052) (w 0x29a012c025013e 0x1ac43ab84ff0bb6 0x243a014c0c1017a 0x1b740f188e90342)) (q (w 0x176c024409f80ce 0x12637f84f709fe 0x1e841d283cd0151 0x14442e982d314de) (w 0x1aa437f87050092 0xd8c033806b004a 0x2a605780128093 0x7bc0ff86750122)))) (q (q (q (w 0x90406087610f72 0x94024824107be 0x30401487608123 0x24437e824107be) (w 0xf240104029804a 0x12f4060895c8043 0x13408286e68123 0x155435d81d10246)) (q (w 0x225c41e809b0122 0x14e41b180490482 0x9427f85930a22 0x1abc37340498052) (w 0x49c04f809111d2 0x164c29c85350092 0xa427f85110a02 0x2343854029804a))) (q (q (w 0x49c1cb805e8093 0x1aa403380290092 0x29a024c05b0e06 0x49c04186a90e02) (w 0x1242aa80790d8a 0x19c01284ff0bb6 0x10d2024c70b0052 0x254046862705b6)) (q (w 0xcd43b586c509a2 0x17c3ba40838166 0x20c09383970d7a 0xf403c80a880bf) (w 0xe5c12087b903de 0xf6041805f024e 0x17e20c84170955 0xa4033805b0079)))))) (q (q (q (q (q (w 0x15d201ec0250092 0x18a4026816500be 0x155435d8709028e 0x7344b784ff0f72) (w 0x19c024803d0482 0x144061403d804a 0x13dc1fa80dd09aa 0x5e403c86dd0d52)) (q (w 0xcd436284091122 0xa41cb802500b6 0x2cc01e81e300ce 0x7dc29640498006) (w 0x135429a824900a2 0x49c04285010f72 0x1c0403380250092 0x16c381870b0d52))) (q (q (w 0x12601e81e30dba 0x1e436240518aaa 0x146014806700a2 0x1240288119024d) (w 0x189a024c03d0dba 0x574362808f0116 0x1ec4a6859111ba 0x9043dc80430bfa)) (q (w 0x14a028c4ff0b26 0x1dd43798083810a 0x14409383970d7a 0x12412087b9107a) (w 0xa402d8025007a 0x25343f6408b80ce 0x14427f85930116 0x12412087b9107a)))) (q (q (q (w 0x19c0128029007a 0x174c002402580b6 0x13c29540298a22 0x1aac6058029071e) (w 0x174c38a875f0e2e 0x1bdc01b87210a22 0x1c8a014c02500d6 0x10240254037814e)) (q (w 0x1a3401b800307ce 0x1aac05980b7017a 0x13fc2ed86f70e2e 0xf62fe8126806f) (w 0xa439080370169 0x424012c02500ce 0x19441c187208053 0x9401480378016))) (q (q (w 0x5a416b85fe804b 0x17dc28f845701da 0xb4c0f685db0b62 0xa627e870509fe) (w 0x49c18086cf1169 0x14442e187bd0dca 0x3d43f180f90006 0x14443de85d30616)) (q (w 0x1aa4381870d0792 0x1d9c29840498e02 0xc5408281fd1262 0x1adc2298377008a) (w 0x14e42e985f700f2 0xd8c28881ed0ebe 0x71438381cd0006 0x11c02d806b0026))))) (q (q (q (q (w 0x1d7c3788030808b 0x129c22a87070182 0x49c18e85010c1e 0x11c3ae8047008a) (w 0x1142cb8024808b 0x12602486fe808b 0x2c40ec818500c1 0x4c0cb854d0a12)) (q (w 0x8437a876f0d7e 0x14ec28085350182 0x1c3b1404b823a 0x49a003c7570dce) (w 0x30400e80090096 0x11441418049000e 0x1e2888539081e 0xf4411e855f01c5))) (q (q (w 0x1da437785530a12 0x14d427f85930d72 0x9406080070a02 0x9400387070eba) (w 0x15a003c04500b6 0x743c2404b8e8e 0x7602a834b0182 0xf0c29c834b0011)) (q (w 0x49c35783650a22 0x1d74383801d0013 0x114012800700b2 0xa427b8048800f) (w 0x154200ec0250dfe 0x15b426781530826 0x148c08a823d0c32 0xf4442e80810112)))) (q (q (q (w 0xd435b8005032e 0x4403c81270042 0x14e427280c10ebe 0x140430785110ba6) (w 0x7b42fb811d0a76 0x22b2002c01d004a 0xa600183150e56 0xa409383210c11)) (q (w 0x2943a984b5098a 0x1d6c2848197080a 0x1d6435887570dce 0x183c29a801d000a) (w 0x940f685f70a02 0x217411e84ca800b 0x14ec28885d3006a 0x1d7c03c80c1023a))) (q (q (w 0x14e40608011024e 0x1c1c3ae85110ba6 0x1c022805b000a 0x1c3459b889e800b) (w 0x49a008c363058e 0x7f42dc801108e6 0x176c3d0851f0002 0x1aa438284ff05a6)) (q (w 0x8c49240118e02 0x1dfc37a876f0d7e 0x14443af80210ba6 0x3042c8805502da) (w 0x2600880090022 0x1d8c23f87c50ce9 0x12c0934011858e 0x2437f86e70022)))))))) (q (q (q (q (w 0x16c0128007000a 0x1bc3c24005808a 0x146a003c6b90ed2 0x92004c29b053a) (w 0x149c2b84011974e 0x2841ef8147030e 0x1014120896f112e 0x164c35c87790f0a)) (q (w 0x2cbc007401d89fe 0x103c0e28011003a 0x1dcc0f685f70b0e 0x1402d80470e0e) (w 0xc24107400f8026 0x1da40d7847301ba 0x14442e182a91336 0x17402f84728023))) (q (q (w 0x266c0fe80110482 0x13fc31485db0552 0x1dcc008c5110b86 0x49c28085eb09f2) (w 0xe5c0238707001e 0x2222007c05b000a 0xc37d86ad0022 0xe5c0078731008e)) (q (w 0x1642007c05b000a 0x2a4200ec78d007e 0x2ac2c88353036e 0x22441fa88f7012a) (w 0x17ec0d983bb0d8a 0xf940018335003a 0x7438387850482 0x3c01c805b066a)))) (q (q (w 0x19200ec025000a 0x1fc1ef867d041a 0x13e43b9805301f2 0x1c1c01285010bd6) (w 0x16c1cb801d024e 0x1ce4002800f0072 0x73a007c0130072 0x7620280a3014a)) (q (w 0x7f418c830901bd 0xe044cd83b1093a 0x1b74154808511d2 0x176c38086a90e06) (w 0x14442e1853909fe 0x47 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,26910933010),(1,223),(2,981890284365815840),(3,106394770366012260272570395),(4,1040451924875878514),(5,1761313),(6,1974503),(7,864793395317973024),(8,326702977488812706527196311680234385850400),(9,174),(10,16107921555),(11,131955825270898),(12,31133529613766840287502358),(13,16712007737),(14,2268364313743466914076732782349059997533626103862699245600),(15,15704342561),(16,968342645468561434),(17,69520097636354957437780000),(18,16644571322),(19,15705055338),(21,896343550477327375839877619744),(22,136902150922385),(23,170161124192865649680833877131573263089696),(24,450407796593410071),(25,71032472414033342697758743),(27,136352327270433),(29,9335174024612539809906),(30,1017933924792156246),(31,1925295),(32,139103053766689),(33,986406528108871734),(35,241),(41,34458186293667913147875350),(42,121510666362994),(43,69521277921717156292329494),(45,231),(46,193522435727392),(47,208915598712892),(49,52178486666293329288804682820804288534),(52,614087780616202638885584035872),(53,235),(54,238),(56,1958115),(57,37782621603617509076107286),(58,11437499287489785290790),(59,66499000721092773460287627),(61,292766415063351325),(65,34458186293667914557177888),(67,1842004685469515798),(73,7139655793883343806518615240605725),(75,2535600813684069037527286506037282),(76,1523770),(78,22750183442),(80,13356005718149585920045),(105,1139532766213857466),(112,14362787926),(134,71282305730284591075288932668103958546),(142,432),(147,14362820694),(168,13355924648408021155858),(182,1139547610090799218),(187,1581239),(202,1017933376915390550),(207,37782621504524573244366874),(210,1080992561147732067),(214,12013690994),(222,30226355403999982683160594),(232,2213875032562933694490),(235,517946946456313882),(246,3408064),(274,1630361895557537869),(280,131956026589211),(312,8523391177982414659698),(317,9335124487216131956941),(342,450409994475814941),(355,1139547609553887346),(367,8634076146023963771018),(374,869298093920854161),(390,11806461178467179749408),(402,12470404365078758055954),(409,14362288161),(421,139104932823154),(428,1121502421832638609),(438,119859250954267),(452,1139542662825083065),(470,1139531114798792861),(480,999919527893614667),(488,517946396431958042),(496,16980582593),(500,116004315774998),(519,15436898419),(526,1139547611030438067),(542,13208413748962376736809),(543,96723363809152957745070112),(549,1121530463741853896),(558,1053968771340492914),(562,15906463915),(566,138551351017505),(571,12550750362),(576,68724845707293),(591,1693419988130267192),(604,106115422724241),(615,112443752373287390525800498),(618,30790016974870),(631,1441187618846343197),(636,196828017123363),(639,413),(640,420),(641,416),(644,30225543832837929415491616),(647,1139540462862303411),(648,428),(652,424),(654,58830046847058),(655,193520154026016),(656,8634112154473641828406),(657,213858702868503),(663,4868357695575204095682181102698528),(666,3449143),(667,3481959),(668,3514655),(669,3547451),(675,6174629920),(677,3689614551311865626651),(682,2147696662),(685,1179681),(692,63779392733266),(693,106115422699634),(701,4575283464423747158050),(705,3547447),(712,15705358563),(717,3547457),(718,120410952753266),(720,16107700257),(721,1139547609620979900),(723,124804368777350),(728,58830449360938),(745,3514715),(750,16644964439),(757,3449191),(758,122060220710935),(763,3416427),(766,124259512541298),(771,136904365793394),(772,767558188647140692636528295954),(775,3449203),(781,131951194357894),(784,1139547610090455154),(797,1135039055613829235),(802,1597554),(808,14362001441),(819,1139540462862344349),(870,139104932528242),(876,986394433817034909),(918,9335052420824390131869),(926,916151800548483178192161366066),(933,16107659447),(966,1139547610090717298),(976,50032745381907),(981,3547423),(987,999917328266371207),(990,68725584298016),(996,9150638968851158327395),(1008,896338109720888330699430953002),(1022,517973337956999210),(1028,12214255649),(1057,1711436585663037469),(1058,1071985919098314891),(1067,3481963),(1071,562985691509047338),(1082,12550758539),(1099,11806479192865622130720),(1107,16712106173),(1108,11806479192865420607517),(1113,30226503189645946920697890),(1114,1035949974516023496),(1140,1288077325875019802),(1159,1396163716999209010),(1160,1067475172176052429),(1162,1139542662825083059),(1177,1135035763588563019),(1181,136352327729185),(1182,1117024661869609017),(1196,1666466560019808338),(1203,9335151511563212128460),(1258,986394433816969373),(1263,16980345011),(1267,8670987648018593210506),(1268,12953297049),(1278,102816082509963),(1285,11437499272096421175334),(1292,15772115115),(1293,1958123),(1296,131953878859803),(1303,995415378779332754),(1329,1139531114798727325),(1330,1139516821147680944),(1331,139104932954299),(1363,16175055023),(1367,1135039057962213437),(1383,8191345281055143190685),(1402,1139516821147631786),(1431,1058470171944280203),(1443,30225543823830730227941410),(1468,111829881506892948957519927),(1469,8854815499535557951528),(1471,12886179873),(1476,10470162465),(1482,105565598990369),(1490,16644243600),(1498,106115489857681),(1518,9298240006267967332527),(1535,13355960682153648021546),(1539,126456722931745),(1558,128655746220065),(1559,119859653066785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2441957 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x18640de8413099d 0x243c04380bd0286 0x65c04288e900ea 0x183c29a85110a72) (w 0x17c03940298a02 0x18a404280290482 0x229c2d1402989fe 0x142201ac2a109ba)) (q (w 0x47c01440398ed2 0xc544ac402980ea 0x11600188b50896 0x186c03182af0bd9) (w 0x14d43b480150a12 0xc08e853b0a02 0x108421c801a8093 0x47c09286b51416))) (q (q (w 0x6e28085eb0a6a 0x2cbc13d80490069 0x114401280d3092a 0x7429740358006) (w 0xd43b987690ef2 0x17ac27b84e50026 0x7b42fb85010c1e 0x141a00ec025081e)) (q (w 0x131418a89671222 0x7201ac4b1096a 0x11c37780990036 0x9402d800f000a) (w 0x1bac35380108037 0x6c09380230052 0x139402d85010a6a 0x3c0028397004a)))) (q (q (q (w 0x11c3774011808e 0x5942a5401b801e 0x225c42f81d703e2 0x1da43c280390482) (w 0x65c27f85930d72 0x11c008801b0132 0x6e02e80308023 0x1b7435386f500e6)) (q (w 0x7627f85db0dd2 0x9c403b859d0b4d 0x1ec00480150d3a 0x10c2fe800d0e0e) (w 0x4400780050c8a 0x1a240f784ee8013 0x7200ac3e70d9a 0x7609386450076))) (q (q (w 0x2142aa80070e0d 0x7401d84ff0bb6 0x19140048127001a 0x94008800f000a) (w 0x1b7400a816c8013 0x3400d86f4801b 0x10c09386a70dd2 0x164427f85db0b26)) (q (w 0x10c09380530066 0x361cb86eb0d4e 0x3f413c81890ab5 0x6e1f38666802b) (w 0x763c280210eb9 0xc92011c1770ddd 0xa625a84b10692 0x18241a4809d0649))))) (q (q (q (q (w 0x101405084b50962 0x65c3b986b90f0a 0x17dc280860f0a6a 0x2f4060805b0a06) (w 0x17f400381268063 0x176c01385910062 0x8c402d802309fe 0xa42028772800f)) (q (w 0xf4409080010b72 0x183c1cb85fd032e 0x74018c1270a02 0x23a42aa81270102) (w 0x14e40138591000e 0x1e02d80230a22 0x6c1de82f3090d 0xc0598a2107ce))) (q (q (w 0x97c17686528037 0x6e060801b06da 0x19e415689e90d31 0x763b286b50eb2) (w 0x133c126810d0051 0x10642c786130b72 0x48425885230002 0x65c1e8840502ce)) (q (w 0x23a4280860f03ae 0x155404085110a72 0x5b4015875c8003 0xc400e800100aa) (w 0x1554093808100fa 0x1c27b801b11d2 0x144428185390bee 0x16440bb82630046)))) (q (q (q (w 0x6009802700b6 0x19f432d83590bb9 0x2c3288013020e 0x84400a40018002) (w 0x4c01f8000800f 0x5600583328003 0x4c0018aa70001 0xd2000c0470e0e)) (q (w 0xf042d8401b8006 0x140430784b5062a 0xc16f401d8006 0xa600187b68047) (w 0x1cb2015c003159d 0x5d400940038006 0xce4fe80128063 0x4a01ac9e70025))) (q (q (w 0x1c009403997ba 0x2e0058650800f 0x2c38b80850031 0x13e404187768027) (w 0x2e5200cc5010bd6 0x4012403b8002 0x1c740008010807f 0x47c30440118002)) (q (w 0x2c08e858300ea 0x140c2fb80a1032e 0x101425a83210962 0x2c0cb85010c1e) (w 0x11b4020801a8087 0x65c5bc8c2f0086 0x30b4603803b080a 0x183c00080110016)))))) (q (q (q (q (q (w 0x1dca00dc06b0a02 0x16c00d403b834a 0x1ac20e86208037 0x1c403640418036) (w 0x22020c03f0082 0x438e40438002 0x17f400c80e08093 0x7340008005072e)) (q (w 0x164402480410036 0xbc01e401980d6 0x74435c87790462 0x64120889700be) (w 0xfc27287070036 0x18a42c985910092 0x124021806b09fe 0x6e08480488033))) (q (q (w 0xd2a00cc0470032 0x11d45bd402f945e 0x14004800c807b 0x6400086df004a) (w 0x40078048800b 0x11c00d8011000a 0x1b2002c2170003 0x94c1c48a650062)) (q (w 0x245457a40098002 0x2600082530012 0x41d683e713bd 0x16c4173857a801b) (w 0x10f43fe830d048e 0x1e0c34e87790076 0x164c37786b90ee6 0x3e28c853709fe)))) (q (q (q (w 0x1c7427b814d001a 0xf9c232850e801b 0x412c8003075a 0x1ac004800c8007) (w 0x340018b7e801b 0x24a001c06b0012 0x10f41c782470716 0x1e0c34e803b061a)) (q (w 0x1bbc35c87690ee6 0x14dc27f85db0b26 0x298c5bf871d0a32 0x1ac00480030002) (w 0x1b640c9873c8007 0x3600085010c1e 0x4624083010b61 0x40c00cc7850076))) (q (q (w 0x534013800d0d3a 0xec31d8568801b 0x1a740668023062a 0x43bc87830032) (w 0x53443a800d0b42 0x2754000400d8002 0x210c1c5803c8037 0x18ec02e838f087a)) (q (w 0x1bbc3b987850076 0x14dc27f86290bb6 0x40c3c180258a32 0x34013801b0d3a) (w 0x2aba018c06b0006 0x16841868477019a 0xc4377871d0f06 0x13fc2c98003001a))))) (q (q (q (q (w 0x72001c00100d6 0x12e40c98657080a 0x9c00080cd0db2 0x4434e400d829a) (w 0xf8400687850076 0x1ac0038027029a 0x11dc000400d8006 0x19f4016865a8023)) (q (w 0x2cc2aa86ef00fa 0xc003800d0022 0x7650c8000801b 0x2016c0d10001) (w 0x3340004031819e 0xfe1198000807b 0x2020c2350001 0x8e4000404384b2))) (q (q (w 0x12e43a80008093 0x2028c22d0001 0xcc00040538c0e 0xd601a80008067) (w 0x202aca670001 0xac000405994c6 0x17625c80008057 0x202fc74b0001)) (q (w 0xe400040618ad6 0x600b80008073 0x1de2002c00502a1 0x11c402a401780d6) (w 0xc0a687730ffa 0xf0c2a34055802e 0xae2d882cd0056 0x1a7421f8b471151)))) (q (q (q (w 0xec3fe84750056 0x1da438e87730f0a 0x13fc2c986ef0d72 0x34035801700aa) (w 0x5e00685a1029a 0x13402785210969 0xa4022402b8102 0x23a403e80e10cfa)) (q (w 0x1554377803b0c36 0x1404307811d0f56 0x44018802d0166 0x1a72014c05916fe) (w 0x1da438e8785033e 0x44059803d0d72 0xc00680170052 0xe00685a100d6))) (q (q (w 0x14c070839700d1 0xc035859108ba 0xf45da8b88801b 0x3407e806100a2) (w 0x2141f440178006 0x301c01e82a90046 0x2c025801716fe 0x5e006806b1012)) (q (w 0x6c08180150d41 0xdc0fa84d48037 0xf402480850326 0x5c00d893b16fe) (w 0x14c00688090016 0x17c03585910006 0x1f243ba4003808e 0x1f84021800e801b))))))) (q (q (q (q (q (w 0x146442b84f70ef2 0x3c48a8040801f 0x103c01a8009029a 0x30ba007c0030066) (w 0x3c00f8c0717fe 0x2428c8857029a 0xc019840f006a 0xc34377400f8022)) (q (w 0xe2c1128096802f 0xec3c287bd093e 0x1dcc3ae863b127a 0x215c27f861d0d72) (w 0x166c3bc80170a32 0x1745d24017823a 0x6400dc69d13d2 0x1e0c00a840f0072))) (q (q (w 0x562078039004e 0x5e3c180170e39 0x53400a871d0212 0xc207800f0072) (w 0x56012801a801f 0x1c72007c00f0021 0x4742cd86ef061a 0x407040118476)) (q (w 0x2a007c00f0bba 0x23a40ca400b8bba 0x1d7200cc6ef0002 0x743bc877317fe) (w 0xc28c8857029a 0x286c42280348037 0x2400a8782803b 0x3c207801d004e)))) (q (q (q (w 0x245401f40098006 0xac00240118022 0x4400687610aaa 0x146442b80b30ef2) (w 0x7400d85010c1e 0x24001800f081e 0x103c00e8009002e 0x62004c00f0006)) (q (w 0x1ac2c8811d0f56 0x3c05980030012 0x143bc40098016 0x3605f800b8076) (w 0x146442b806b0eba 0xac005875c801f 0x1eac035800f01f6 0x183c28c8857023a))) (q (q (w 0xb1c017400b8a02 0x2c310878d035a 0xc004806b0b22 0x10143d080048017) (w 0x1d8c3bb877f1266 0x146442b840f0072 0xe40068020800b 0x3628c8857081e)) (q (w 0x38418e8301073d 0x1d743de83c9001a 0x1628885d3000a 0x147c1e488b30a39) (w 0x1ae43b487850ef2 0x384042838100ae 0x1bbc27f85db0002 0xc005800500d6))))) (w 0x30bc35580128003 0x20240038109180e 0x11c00480030002 0x2d804700be)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h7 h15 h31 h39 h44 h48 h55 h56 h59 h61 h79 h86 h90 h95 h103 h112 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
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
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u108 := (R u44 Z2223 44)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2441957 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z1420 u26 26),(R u48 (R Z2459 u47 47) 48),Z3813⟩,⟨(R u15 Z524 15),(R u34 (R u1 Z1666 1) 34),Z2787,Z3938⟩,⟨(R u15 Z780 15),(R u39 (R u7 Z1962 7) 39),(R Z3200 u61 61),Z4057⟩,⟨(R (R Z1180 u71 71) u95 95),(R u48 (R u44 Z2228 44) 48),Z3578,(R Z4162 u56 56)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1469 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3860⟩,⟨Z593,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z2909 u128 128),Z3959⟩,⟨(R u18 (R u1 Z836 1) 18),Z2080,(R u63 (R u48 Z3274 48) 63),Z4077⟩,⟨(R Z1260 u26 26),(R (R Z2299 u47 47) u61 61),Z3633,(R Z1260 u26 26)⟩⟩,⟨⟨(R Z404 u71 71),Z1504,(R Z2673 u56 56),(R Z3896 u8 8)⟩,⟨(R u15 Z634 15),(R u98 Z1826 98),(R (R Z2961 u123 123) u125 125),(R Z4017 u23 23)⟩,⟨(R u18 Z971 18),Z2114,Z3424,Z4100⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z2328 u125 125),Z3721,(R u90 (R u82 Z1328 82) 90)⟩⟩,⟨⟨(R u65 Z449 65),(R u90 Z1545 90),Z2732,(R Z3917 u8 8)⟩,⟨Z695,Z1905,(R u90 Z3007 90),Z4036⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z2166 u108 108),Z3496,Z4131⟩,⟨Z1370,Z2362,Z3763,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1426,Z2513,Z3830⟩,⟨Z541,(R u98 (R u65 Z1692 65) 98),(R (R Z2804 u86 86) u114 114),Z3944⟩,⟨(R u48 (R u15 Z787 15) 48),(R u48 (R u39 Z2013 39) 48),(R (R Z3225 u125 125) u128 128),Z4062⟩,⟨Z1216,(R u44 Z2233 44),Z3591,Z4166⟩⟩,⟨⟨(R u65 Z238 65),Z1478,Z2624,Z3873⟩,⟨(R Z613 u108 108),(R u39 Z1763 39),Z2921,Z3985⟩,⟨(R u18 Z893 18),Z2089,Z3321,Z4083⟩,⟨(R u90 Z1267 90),Z2304,Z3641,(R u90 Z1267 90)⟩⟩,⟨⟨(R u1 Z415 1),Z1515,Z2690,(R Z3902 u8 8)⟩,⟨Z652,(R u98 Z1838 98),Z2971,(R Z4021 u23 23)⟩,⟨(R u18 Z982 18),(R u34 Z2125 34),Z3456,Z4116⟩,⟨(R u90 (R u82 Z1334 82) 90),(R u48 Z2332 48),Z3730,(R u90 (R u82 Z1334 82) 90)⟩⟩,⟨⟨Z459,(R Z1628 u31 31),(R Z2748 u125 125),Z3923⟩,⟨Z719,(R u34 Z1916 34),(R u44 Z3087 44),Z4042⟩,⟨(R u18 Z1083 18),(R (R Z2196 u47 47) u59 59),Z3517,(R Z4145 u56 56)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2374,Z3774,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u90 Z1433 90),(R (R Z2539 u81 81) u114 114),Z3840⟩,⟨Z548,(R u34 Z1724 34),(R u127 Z2841 127),Z3948⟩,⟨Z814,(R (R Z2058 u103 103) u112 112),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4066⟩,⟨(R (R Z1234 u84 84) u86 86),(R u48 (R u44 Z2241 44) 48),Z3613,(R (R Z1234 u84 84) u86 86)⟩⟩,⟨⟨Z288,(R Z1494 u95 95),(R Z2642 u123 123),Z3880⟩,⟨(R Z617 u108 108),Z1792,(R (R Z2934 u59 59) u61 61),Z3997⟩,⟨Z926,Z2096,Z3327,Z4092⟩,⟨Z1274,Z2311,Z3670,Z1274⟩⟩,⟨⟨(R u1 Z423 1),Z1529,Z2700,(R Z3907 u8 8)⟩,⟨Z664,(R u39 Z1855 39),Z2992,(R Z4028 u23 23)⟩,⟨(R (R Z1044 u5 5) u23 23),(R u44 (R u34 Z2132 34) 44),Z3464,Z4121⟩,⟨Z1344,Z2339,Z3738,Z1344⟩⟩,⟨⟨Z489,Z1649,Z2753,Z3927⟩,⟨Z723,(R u98 Z1936 98),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4047⟩,⟨(R u18 Z1094 18),Z2214,Z3545,Z4153⟩,⟨Z1399,(R Z2378 u112 112),Z3794,Z1399⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1452,(R u34 (R u18 Z2561 18) 34),Z3849⟩,⟨(R Z564 u79 79),(R u98 Z1732 98),Z2898,Z3955⟩,⟨(R (R Z825 u79 79) u112 112),Z2067,(R u63 (R u48 Z3267 48) 63),Z4073⟩,⟨Z1251,Z2281,Z3618,Z1251⟩⟩,⟨⟨Z398,(R (R Z1499 u95 95) u125 125),Z2647,Z3884⟩,⟨(R u15 Z622 15),(R u44 (R u34 Z1801 34) 44),Z2947,(R Z4009 u56 56)⟩,⟨Z962,Z2106,Z3337,(R Z4096 u56 56)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2324,Z3703,(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨(R u65 Z441 65),Z1536,(R (R Z2722 u55 55) u61 61),(R Z3913 u8 8)⟩,⟨(R Z668 u79 79),Z1887,(R u90 Z2998 90),(R Z4032 u23 23)⟩,⟨Z1065,(R u98 Z2151 98),Z3489,Z4127⟩,⟨(R (R Z1363 u31 31) u59 59),(R u48 Z2344 48),Z3756,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z512,(R (R Z1657 u95 95) u128 128),(R Z2776 u56 56),Z3934⟩,⟨(R u15 (R u7 Z735 7) 15),(R u98 Z1948 98),Z3195,Z4051⟩,⟨Z1168,(R (R Z2220 u108 108) u123 123),Z3560,(R Z4158 u56 56)⟩,⟨Z1404,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3806,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u90 Z1421 90),Z2488,Z3816⟩,⟨(R u15 Z525 15),(R u34 (R u1 Z1668 1) 34),Z2793,Z3939⟩,⟨(R u48 (R u15 Z781 15) 48),(R u39 (R u7 Z1971 7) 39),(R Z3201 u61 61),Z4059⟩,⟨(R (R Z1181 u71 71) u95 95),(R u48 (R u44 Z2229 44) 48),Z3579,(R Z4163 u56 56)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1470 u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3861⟩,⟨Z596,Z1746,(R Z2910 u128 128),Z3960⟩,⟨(R u18 (R u1 Z838 1) 18),Z2083,Z3317,Z4078⟩,⟨(R u90 Z1262 90),(R (R Z2300 u47 47) u61 61),Z3635,(R u90 Z1262 90)⟩⟩,⟨⟨Z405,Z1509,Z2678,(R Z3898 u8 8)⟩,⟨(R Z643 u5 5),(R u98 Z1828 98),(R (R Z2964 u123 123) u125 125),(R Z4018 u23 23)⟩,⟨(R u18 Z972 18),Z2115,Z3432,Z4101⟩,⟨(R u90 (R u82 Z1329 82) 90),Z2329,Z3722,(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨(R u65 Z450 65),Z1606,Z2733,Z3918⟩,⟨Z701,(R u34 Z1906 34),(R u90 Z3010 90),Z4037⟩,⟨(R Z1075 u81 81),Z2170,Z3498,Z4132⟩,⟨Z1375,Z2363,Z3764,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1427,Z2525,Z3833⟩,⟨Z542,(R u98 (R u65 Z1694 65) 98),(R (R Z2805 u86 86) u114 114),Z3945⟩,⟨(R u48 Z790 48),(R u48 (R u39 Z2016 39) 48),(R (R Z3226 u125 125) u128 128),Z4063⟩,⟨Z1217,(R u48 (R u44 Z2235 44) 48),Z3595,Z4167⟩⟩,⟨⟨(R u65 Z239 65),Z1479,Z2630,Z3874⟩,⟨(R Z614 u108 108),(R Z1770 u3 3),Z2922,Z3987⟩,⟨(R u18 Z896 18),Z2091,Z3323,Z4084⟩,⟨(R u90 Z1268 90),Z2306,Z3644,(R u90 Z1268 90)⟩⟩,⟨⟨(R u1 Z417 1),Z1516,(R (R Z2696 u84 84) u114 114),(R Z3903 u8 8)⟩,⟨Z653,(R u98 Z1841 98),(R Z2989 u26 26),(R Z4023 u23 23)⟩,⟨(R u18 Z983 18),(R u34 Z2126 34),Z3460,Z4118⟩,⟨(R u90 Z1337 90),(R u48 Z2333 48),Z3733,(R u90 Z1337 90)⟩⟩,⟨⟨(R (R Z483 u2 2) u26 26),(R Z1629 u31 31),(R Z2750 u125 125),Z3924⟩,⟨Z720,(R u34 Z1917 34),(R Z3093 u59 59),Z4044⟩,⟨(R u18 Z1087 18),Z2207,Z3521,Z4147⟩,⟨(R (R Z1392 u95 95) u123 123),Z2375,Z3787,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u90 Z1436 90),(R u34 (R u18 Z2551 18) 34),Z3842⟩,⟨Z554,(R u34 (R Z1729 u2 2) 34),(R u127 Z2843 127),Z3950⟩,⟨Z815,(R (R Z2059 u103 103) u112 112),(R u127 Z3260 127),Z4068⟩,⟨Z1235,(R u48 (R u44 Z2242 44) 48),Z3614,Z1235⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z1495 u95 95) u125 125),Z2643,Z3881⟩,⟨Z618,(R Z1794 u103 103),(R (R Z2935 u59 59) u61 61),Z4001⟩,⟨(R (R Z940 u3 3) u23 23),Z2100,Z3328,Z4093⟩,⟨Z1277,Z2313,Z3684,Z1277⟩⟩,⟨⟨(R u1 Z424 1),Z1530,Z2706,(R Z3908 u8 8)⟩,⟨(R Z665 u79 79),(R u39 Z1866 39),Z2994,(R Z4029 u23 23)⟩,⟨(R (R Z1046 u5 5) u23 23),(R u34 Z2134 34),Z3465,Z4122⟩,⟨Z1349,(R u48 Z2341 48),Z3739,Z1349⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z1654 u95 95) u128 128),Z2761,Z3929⟩,⟨(R u15 Z725 15),(R u98 Z1937 98),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4048⟩,⟨Z1156,(R (R Z2217 u108 108) u123 123),Z3546,(R Z4154 u56 56)⟩,⟨Z1400,(R Z2379 u112 112),Z3799,Z1400⟩⟩⟩,⟨⟨⟨Z172,Z1453,Z2594,Z3854⟩,⟨Z565,(R u98 Z1735 98),Z2901,Z3956⟩,⟨(R (R Z827 u79 79) u112 112),Z2070,(R u63 Z3268 63),Z4074⟩,⟨Z1254,Z2283,Z3619,Z1254⟩⟩,⟨⟨(R Z400 u71 71),Z1500,Z2655,Z3885⟩,⟨Z628,(R u34 Z1802 34),Z2958,Z4011⟩,⟨Z963,Z2109,Z3339,Z4097⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z2325 u125 125),Z3706,(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨(R u65 Z443 65),(R u90 Z1538 90),(R (R Z2724 u55 55) u61 61),(R (R Z3914 u8 8) u56 56)⟩,⟨(R Z670 u79 79),Z1898,(R u90 Z3001 90),(R Z4033 u23 23)⟩,⟨Z1069,(R u98 Z2152 98),Z3491,Z4128⟩,⟨(R (R Z1364 u31 31) u59 59),(R u48 Z2345 48),Z3758,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u15 Z513 15),(R Z1658 u128 128),(R Z2779 u56 56),Z3935⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z1949 98),Z3196,Z4052⟩,⟨(R (R Z1176 u71 71) u95 95),(R (R Z2221 u108 108) u123 123),Z3561,Z4159⟩,⟨Z1411,(R u48 (R u44 Z2446 44) 48),Z3808,Z1411⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u90 Z1423 90),Z2499,Z3817⟩,⟨(R u15 Z531 15),(R u34 (R u1 Z1669 1) 34),(R (R Z2801 u86 86) u114 114),Z3941⟩,⟨(R u15 Z783 15),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3220,Z4060⟩,⟨Z1182,(R u48 (R u44 Z2230 44) 48),Z3585,(R Z4164 u56 56)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1471 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3866⟩,⟨Z597,(R u39 Z1751 39),(R Z2911 u128 128),(R Z3981 u23 23)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2086,Z3318,Z4081⟩,⟨(R u90 Z1264 90),(R (R Z2302 u47 47) u61 61),Z3637,(R u90 Z1264 90)⟩⟩,⟨⟨Z406,Z1510,Z2679,(R (R Z3900 u8 8) u23 23)⟩,⟨Z650,(R u98 Z1829 98),Z2965,(R Z4019 u23 23)⟩,⟨(R u18 Z974 18),Z2117,Z3445,Z4102⟩,⟨(R u90 (R u82 Z1331 82) 90),(R u48 Z2330 48),Z3724,(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨(R u65 Z452 65),Z1617,Z2736,Z3920⟩,⟨Z702,(R u34 Z1910 34),Z3071,Z4039⟩,⟨(R u18 Z1077 18),(R u44 Z2174 44),Z3503,Z4141⟩,⟨Z1381,Z2364,Z3765,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1430,(R (R Z2537 u81 81) u114 114),Z3835⟩,⟨Z546,(R u98 (R u65 Z1695 65) 98),(R u127 Z2834 127),Z3946⟩,⟨(R u48 Z793 48),Z2053,(R (R Z3227 u125 125) u128 128),Z4064⟩,⟨Z1218,(R u48 (R u44 Z2236 44) 48),Z3596,Z1218⟩⟩,⟨⟨(R Z244 u71 71),Z1481,Z2636,Z3875⟩,⟨(R Z615 u108 108),Z1780,Z2932,Z3990⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2093,Z3324,Z4089⟩,⟨(R u90 Z1271 90),Z2307,Z3651,(R u90 Z1271 90)⟩⟩,⟨⟨(R u1 Z420 1),(R Z1526 u26 26),(R (R Z2697 u84 84) u114 114),(R Z3904 u8 8)⟩,⟨Z654,Z1852,(R Z2990 u26 26),(R Z4024 u23 23)⟩,⟨Z1023,(R u44 (R u34 Z2128 34) 44),Z3462,Z4119⟩,⟨Z1341,Z2335,Z3735,Z1341⟩⟩,⟨⟨(R (R Z484 u2 2) u26 26),(R Z1630 u31 31),(R Z2751 u125 125),Z3925⟩,⟨Z721,(R u34 Z1918 34),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4045⟩,⟨(R u18 Z1088 18),Z2209,Z3524,Z4149⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2376 u112 112),Z3789,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1439,(R u34 (R u18 Z2557 18) 34),Z3847⟩,⟨Z558,(R u98 Z1730 98),(R u127 Z2847 127),Z3951⟩,⟨Z817,Z2064,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4069⟩,⟨Z1247,(R u44 Z2247 44),Z3615,Z1247⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z1496 u95 95) u125 125),(R Z2645 u123 123),Z3882⟩,⟨(R u15 Z619 15),(R Z1795 u103 103),(R (R Z2938 u59 59) u61 61),Z4005⟩,⟨Z960,Z2102,Z3333,Z4094⟩,⟨Z1280,Z2315,Z3686,Z1280⟩⟩,⟨⟨(R u1 Z426 1),(R u90 Z1532 90),Z2719,(R Z3910 u8 8)⟩,⟨(R Z666 u79 79),(R Z1877 u5 5),(R u90 Z2995 90),(R (R Z4030 u23 23) u56 56)⟩,⟨Z1063,(R u34 Z2137 34),Z3467,Z4123⟩,⟨Z1355,(R u48 Z2342 48),Z3741,Z1355⟩⟩,⟨⟨Z498,(R (R Z1655 u95 95) u128 128),Z2762,Z3930⟩,⟨(R u15 (R u7 Z726 7) 15),(R u98 Z1942 98),(R (R Z3123 u108 108) u128 128),Z4049⟩,⟨Z1159,(R Z2218 u108 108),Z3553,Z4156⟩,⟨Z1401,(R Z2381 u112 112),Z3800,Z1401⟩⟩⟩,⟨⟨⟨Z185,Z1455,Z2598,Z3858⟩,⟨(R u44 Z575 44),(R u98 Z1736 98),(R Z2906 u128 128),(R Z3957 u56 56)⟩,⟨(R Z829 u112 112),Z2076,(R u63 (R u48 Z3270 48) 63),(R Z4075 u56 56)⟩,⟨(R Z1256 u26 26),Z2285,Z3620,(R Z1256 u26 26)⟩⟩,⟨⟨(R Z401 u71 71),Z1502,Z2656,Z3886⟩,⟨(R u15 Z630 15),(R u44 (R u34 Z1810 34) 44),(R (R Z2959 u123 123) u125 125),Z4013⟩,⟨(R (R Z964 u81 81) u84 84),Z2111,Z3341,Z4098⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z2326 u125 125),Z3716,(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨(R u65 Z446 65),(R u90 Z1539 90),(R (R Z2726 u55 55) u61 61),(R Z3915 u8 8)⟩,⟨Z671,(R Z1900 u103 103),Z3003,Z4034⟩,⟨(R (R Z1070 u81 81) u86 86),(R u98 Z2160 98),Z3493,(R Z4129 u56 56)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2354,Z3759,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u15 Z518 15),Z1659,Z2781,(R Z3936 u56 56)⟩,⟨Z777,Z1955,(R Z3198 u61 61),Z4054⟩,⟨(R Z1177 u95 95),(R Z2222 u123 123),Z3572,Z4160⟩,⟨Z1412,(R u48 (R u44 Z2448 44) 48),Z3809,Z1412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u90 Z1424 90),Z2511,Z3823⟩,⟨(R Z536 u3 3),(R u98 (R u65 Z1689 65) 98),(R (R Z2802 u86 86) u114 114),(R Z3943 u23 23)⟩,⟨(R u48 (R u15 Z784 15) 48),Z2011,(R (R Z3224 u125 125) u128 128),(R Z4061 u56 56)⟩,⟨(R (R (R Z1205 u8 8) u23 23) u56 56),(R u44 Z2231 44),Z3589,Z4165⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1473 u31 31) u61 61),Z2623,Z3868⟩,⟨Z599,(R u39 Z1752 39),Z2912,Z3983⟩,⟨(R u18 Z890 18),Z2088,Z3319,Z4082⟩,⟨(R u90 Z1265 90),Z2303,Z3639,(R u90 Z1265 90)⟩⟩,⟨⟨(R u1 Z408 1),Z1514,Z2681,(R Z3901 u8 8)⟩,⟨Z651,(R u98 Z1837 98),Z2966,(R Z4020 u23 23)⟩,⟨(R u18 Z981 18),(R u44 (R u34 Z2119 34) 44),Z3452,Z4114⟩,⟨(R u90 (R u82 Z1332 82) 90),(R u48 Z2331 48),Z3726,(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨Z455,Z1618,(R Z2747 u125 125),(R Z3922 u23 23)⟩,⟨Z718,(R u34 Z1911 34),(R u44 Z3085 44),Z4040⟩,⟨(R u18 Z1081 18),(R u44 Z2179 44),Z3505,Z4143⟩,⟨(R (R Z1389 u95 95) u123 123),Z2365,Z3773,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u90 Z1432 90),(R (R Z2538 u81 81) u114 114),Z3837⟩,⟨Z547,(R u34 Z1721 34),(R u127 Z2837 127),Z3947⟩,⟨(R u48 Z796 48),Z2056,(R Z3228 u125 125),Z4065⟩,⟨Z1228,(R u48 (R u44 Z2240 44) 48),Z3598,Z1228⟩⟩,⟨⟨Z275,Z1490,(R Z2641 u123 123),Z3879⟩,⟨(R Z616 u108 108),Z1781,(R (R Z2933 u59 59) u61 61),Z3995⟩,⟨Z917,Z2094,Z3325,Z4091⟩,⟨Z1273,Z2309,Z3665,Z1273⟩⟩,⟨⟨(R u1 Z421 1),(R u90 Z1527 90),(R (R Z2699 u84 84) u114 114),(R Z3905 u8 8)⟩,⟨Z663,(R u39 Z1854 39),(R Z2991 u26 26),(R Z4026 u23 23)⟩,⟨Z1032,(R u44 (R u34 Z2131 34) 44),Z3463,(R Z4120 u56 56)⟩,⟨Z1343,Z2337,Z3737,Z1343⟩⟩,⟨⟨Z486,(R Z1631 u31 31),(R Z2752 u125 125),Z3926⟩,⟨Z722,(R u34 Z1922 34),(R (R Z3119 u123 123) u128 128),(R Z4046 u56 56)⟩,⟨(R u18 Z1089 18),Z2211,Z3525,Z4151⟩,⟨Z1394,(R Z2377 u112 112),Z3793,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1447,(R u34 (R u18 Z2560 18) 34),Z3848⟩,⟨(R Z559 u79 79),(R u98 Z1731 98),(R u127 Z2850 127),Z3953⟩,⟨Z820,Z2065,(R u63 Z3265 63),Z4071⟩,⟨Z1248,Z2276,Z3616,Z1248⟩⟩,⟨⟨Z396,(R (R Z1497 u95 95) u125 125),(R Z2646 u123 123),Z3883⟩,⟨(R u15 Z621 15),Z1799,Z2946,Z4007⟩,⟨Z961,Z2103,Z3335,(R Z4095 u56 56)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z2323 u125 125),Z3697,(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨(R u65 Z437 65),(R u90 Z1533 90),(R (R Z2721 u55 55) u61 61),(R Z3912 u8 8)⟩,⟨(R Z667 u79 79),Z1886,Z2997,(R Z4031 u23 23)⟩,⟨Z1064,(R u98 Z2148 98),Z3488,Z4125⟩,⟨(R Z1362 u31 31),(R u48 Z2343 48),Z3745,(R Z1362 u31 31)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z1656 u95 95) u128 128),Z2763,Z3932⟩,⟨(R u15 (R u7 Z729 7) 15),(R u98 Z1943 98),Z3177,Z4050⟩,⟨Z1162,(R (R Z2219 u108 108) u123 123),Z3559,Z4157⟩,⟨Z1403,(R u127 Z2420 127),Z3803,Z1403⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z1464,(R (R Z2615 u55 55) u59 59),Z3859⟩,⟨Z586,(R u98 Z1739 98),(R Z2907 u128 128),Z3958⟩,⟨(R u18 (R u1 Z833 1) 18),Z2077,(R u63 Z3271 63),Z4076⟩,⟨(R Z1259 u26 26),(R (R Z2297 u47 47) u61 61),Z3632,(R Z1259 u26 26)⟩⟩,⟨⟨(R Z403 u71 71),Z1503,(R Z2670 u56 56),(R Z3895 u8 8)⟩,⟨(R u15 Z631 15),(R u44 (R u34 Z1813 34) 44),(R (R Z2960 u123 123) u125 125),Z4015⟩,⟨(R (R Z967 u81 81) u84 84),Z2112,Z3412,Z4099⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z2327 u125 125),Z3719,(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨(R u65 Z447 65),Z1542,Z2727,(R Z3916 u8 8)⟩,⟨Z694,(R Z1901 u103 103),(R u90 Z3004 90),Z4035⟩,⟨(R (R Z1072 u81 81) u86 86),(R u98 Z2163 98),Z3495,Z4130⟩,⟨(R (R Z1367 u31 31) u59 59),Z2361,Z3762,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u15 Z519 15),(R u34 (R u1 Z1663 1) 34),Z2782,Z3937⟩,⟨(R u15 Z778 15),(R u39 Z1959 39),(R Z3199 u61 61),Z4055⟩,⟨(R (R Z1179 u71 71) u95 95),(R u48 (R u44 Z2224 44) 48),Z3575,Z4161⟩,⟨Z1413,(R u48 (R u44 Z2453 44) 48),Z3810,Z1413⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
