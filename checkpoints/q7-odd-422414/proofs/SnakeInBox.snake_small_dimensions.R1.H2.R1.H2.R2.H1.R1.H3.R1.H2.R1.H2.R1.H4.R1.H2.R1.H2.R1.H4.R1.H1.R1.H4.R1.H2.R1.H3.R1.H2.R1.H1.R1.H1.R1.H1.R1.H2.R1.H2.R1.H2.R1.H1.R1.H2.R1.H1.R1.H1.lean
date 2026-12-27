import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2545963 : Store4 := (node (node (node (node (node (lf 155659) (lf 12685090997) (lf 1843297) (lf 3244397)) (node (lf 44533509398543) (lf 1876181) (lf 130307900334251) (lf 15704342552)) (node (lf 1269911) (lf 113813078204559) (lf 139104664330421) (lf 827446)) (node (lf 6862972516324592599178) (lf 52232641372183) (lf 3506487) (lf 15705350250))) (node (node (lf 11208351879) (lf 1414163272303001626) (lf 1053968771944571042) (lf 3449251)) (node (lf 14161207443) (lf 5436416071) (lf 132507057873069) (lf 15369207836)) (node (lf 1368227) (lf 101553901283135817486237712) (lf 139104664527037) (lf 1572931)) (node (lf 1360113478899417102) (lf 15034163400) (lf 3211591) (lf 1360113478899417102))) (node (node (lf 13624254603) (lf 106115557187765) (lf 1612345848116068390) (lf 3506559)) (node (lf 47832446984199) (lf 50033081278475) (lf 132507057660081) (lf 15033172003)) (node (lf 30239724199943) (lf 63228026216531) (lf 3326211) (lf 119860592590926)) (node (lf 11216124826914660876304) (lf 1810525) (lf 3359063) (lf 11216124826914660876304))) (node (node (lf 43433863553039) (lf 9298023808193998979228) (lf 7584161833) (lf 131951059927056)) (node (lf 120409073885339) (lf 7315628109) (lf 134706483716307) (lf 119858445107246)) (node (lf 15637815465) (lf 6241853525) (lf 3522845) (lf 123159932829786)) (node (lf 32439284441139) (lf 121510733455517) (lf 3514795) (lf 32439284441139)))) (node (node (node (lf 1335431) (lf 9002857885867424759956) (lf 1585320401457348696) (lf 3441009)) (node (lf 10035389090457605750792) (lf 56630687899719) (lf 129758144512170) (lf 10469269532)) (node (lf 10335993998) (lf 114363102445710) (lf 1990887) (lf 16107044918)) (node (lf 8633913991695749628042) (lf 12617996333166656798742) (lf 3440955) (lf 16913309820))) (node (node (lf 13356032135) (lf 103916399648923) (lf 860261) (lf 3219847)) (node (lf 7748434236364146507923) (lf 7047028745) (lf 139104396091565) (lf 133051376877596)) (node (lf 10773348927599370633250) (lf 132505178595529) (lf 139104597409980) (lf 15033958496)) (node (lf 97318524510351) (lf 12765570287955625000986) (lf 3342667) (lf 97318524510351))) (node (node (lf 11476885643) (lf 103916399665309) (lf 15638257863) (lf 10939924496)) (node (lf 1261056275853262856) (lf 129207314784459) (lf 132506990543024) (lf 15704342563)) (node (lf 127005338443943) (lf 102158438002440724053245970) (lf 3482023) (lf 131955220676686)) (node (lf 97318524493969) (lf 53332555816989) (lf 3539287) (lf 97318524493969))) (node (node (lf 11745239183) (lf 106115490054320) (lf 132506789159081) (lf 1335320)) (node (lf 14698111115) (lf 15906480331) (lf 16309182643) (lf 126455514972206)) (node (lf 32438747504683) (lf 14832804051) (lf 3309861) (lf 131956025983066)) (node (lf 102816485367955) (lf 139103322218701) (lf 3342691) (lf 102816485367955)))) (node (node (node (lf 89070240874630) (lf 1396146124410372118) (lf 15101305049) (lf 3359091)) (node (lf 5570207763) (lf 98530627489893313900199942) (lf 68727060930667) (lf 102265050841116)) (node (lf 1581201) (lf 62127843434573) (lf 25233883240) (lf 12482953274)) (node (lf 11879686315) (lf 53332287348761) (lf 3350935) (lf 138553901154406))) (node (node (lf 9740205152083657170950) (lf 103366643826842) (lf 1941733) (lf 3441021)) (node (lf 116558702747794) (lf 15638077641) (lf 1974385) (lf 442403)) (node (lf 1876137) (lf 132505178595473) (lf 3129438) (lf 15705047146)) (node (lf 96768768688270) (lf 121510733439131) (lf 3440975) (lf 96768768688270))) (node (node (lf 24740957921293) (lf 139100906021021) (lf 15504007335) (lf 12886081552)) (node (lf 50029725442059) (lf 129207314768011) (lf 64329148424243) (lf 16241680498)) (node (lf 1035920284480454790) (lf 133605361344659) (lf 3326217) (lf 15033172054)) (node (lf 106114751766673) (lf 68725987057741) (lf 3473755) (lf 106114751766673))) (node (node (lf 13892706443) (lf 811075) (lf 59930565173323) (lf 1572888)) (node (lf 8043618171440365453450) (lf 1695823) (lf 8389566579) (lf 138550143057966)) (node (lf 58827026554891) (lf 16443416725) (lf 3440943) (lf 15369764960)) (node (lf 1089970077883973778) (lf 8265136760400524181660) (lf 3457383) (lf 1089970077883973778)))) (node (node (node (lf 4764917767) (lf 1531963) (lf 1859683) (lf 3252619)) (node (lf 5570453523) (lf 127007486173319) (lf 68726792233005) (lf 10469687324)) (node (lf 123158188490896) (lf 62127843434513) (lf 1711436585663037532) (lf 128655343566906)) (node (lf 15906250925) (lf 6510288969) (lf 3227973) (lf 133057014022256))) (node (node (lf 1812062219) (lf 33539064504349) (lf 57731273482279) (lf 3383707)) (node (lf 47830433718291) (lf 1663051) (lf 1657386792527724592) (lf 13825761358)) (node (lf 1026919682631073954) (lf 8265082710607389065360) (lf 3219847) (lf 704579)) (node (lf 26941189365777) (lf 120960977617050) (lf 3162451) (lf 26941189365777))) (node (node (lf 25839664226315) (lf 139100905971869) (lf 7584161895) (lf 123154966773776)) (node (lf 12550643867) (lf 1679437) (lf 1666395090623021106) (lf 12886327342)) (node (lf 12416524455) (lf 133055538421906) (lf 3375385) (lf 15704342614)) (node (lf 132504104607889) (lf 123709890977997) (lf 3408225) (lf 132504104607889))) (node (node (lf 113811198697607) (lf 1745097) (lf 1630362445917470762) (lf 14630469656)) (node (lf 10478164998020038606860) (lf 12322848423038629232654) (lf 8389566517) (lf 13825065014)) (node (lf 102816082649227) (lf 52232775720983) (lf 3359031) (lf 133055940280416)) (node (lf 7852236853) (lf 6510338127) (lf 3359083) (lf 7852236853))))) (node (node (node (node (lf 9518817198302440800262) (lf 16443187381) (lf 53332555800657) (lf 3285391)) (node (lf 44533509398537) (lf 125358554317000) (lf 130307900137643) (lf 16107044888)) (node (lf 1269903) (lf 114363102478534) (lf 1135041812513980596) (lf 1876022)) (node (lf 8633913991695816810658) (lf 12617996333166656897094) (lf 3522871) (lf 16108003440))) (node (node (lf 13355835527) (lf 1414163272302936090) (lf 1089997568963535010) (lf 3473785)) (node (lf 12013756563) (lf 5973286983) (lf 139104127639757) (lf 126454307012636)) (node (lf 1400995) (lf 123709085573325) (lf 139104664395965) (lf 13825998926)) (node (lf 1360113478899384334) (lf 1794139) (lf 3260743) (lf 1360113478899384334))) (node (node (lf 10403045515) (lf 106115557187757) (lf 1612345298024710182) (lf 3539327)) (node (lf 10256777027746147745798) (lf 99740291179273090748661770) (lf 132506789224625) (lf 15033720928)) (node (lf 56628540203047) (lf 50033618214931) (lf 3350935) (lf 123159127523406)) (node (lf 106114751783085) (lf 53332555817045) (lf 3408215) (lf 106114751783085))) (node (node (lf 9731956875) (lf 12953559225) (lf 108807456308923179341512744) (lf 133050571571216)) (node (lf 12550627475) (lf 100344827939109294114947084) (lf 134706483716275) (lf 123156980039726)) (node (lf 15637881001) (lf 7852499029) (lf 3178789) (lf 15369715802)) (node (lf 32439284424723) (lf 139103053766861) (lf 3539297) (lf 32439284424723)))) (node (node (node (lf 1204363) (lf 170427993702438) (lf 1585320401457348688) (lf 3457393)) (node (lf 14027202705) (lf 56630687948871) (lf 129758144315562) (lf 10940022812)) (node (lf 1286289) (lf 113813011087502) (lf 1982694) (lf 16241279030)) (node (lf 1417261) (lf 12617996332616565440534) (lf 3473723) (lf 128658296356966))) (node (node (lf 7305658333200028598407) (lf 103916399583387) (lf 958565) (lf 3375485)) (node (lf 29139004497941) (lf 14027399367) (lf 8855504637150434525356) (lf 138548935098396)) (node (lf 1417379) (lf 114912858284177) (lf 139104597278908) (lf 1572965)) (node (lf 97318524477583) (lf 12765570287955624935450) (lf 3457357) (lf 97318524477583))) (node (node (lf 13624369291) (lf 139100906021045) (lf 15638257831) (lf 95667175669776)) (node (lf 1269787) (lf 129207314800843) (lf 132506722107568) (lf 15704809578)) (node (lf 127005338427527) (lf 102158438020455122562727954) (lf 3514795) (lf 133054732320846)) (node (lf 132503030849705) (lf 68725718605853) (lf 3359067) (lf 132503030849705))) (node (node (lf 13892722831) (lf 581699) (lf 1049465172316979368) (lf 11677319192)) (node (lf 14698373275) (lf 14832771277) (lf 133605898215603) (lf 128654538260526)) (node (lf 58827026571307) (lf 16443416787) (lf 3326245) (lf 133055537627226)) (node (lf 133603213615283) (lf 139103322218653) (lf 3359079) (lf 133603213615283)))) (node (node (node (lf 4764803079) (lf 12886417588) (lf 15101305041) (lf 3391859)) (node (lf 1812127763) (lf 98531217785703672605851654) (lf 62129722712109) (lf 12886179868)) (node (lf 1843345) (lf 62127843434569) (lf 25233883224) (lf 119859250413626)) (node (lf 12684992683) (lf 5973401673) (lf 3547567) (lf 131957099724906))) (node (node (lf 92368641532038) (lf 103366643761306) (lf 2007269) (lf 3473789)) (node (lf 116560313417877) (lf 14027399305) (lf 62129722695761) (lf 1335350)) (node (lf 1482925) (lf 132506252353741) (lf 3162371) (lf 16107700336)) (node (lf 96768768655502) (lf 121510733373595) (lf 3457359) (lf 96768768655502))) (node (node (lf 42333143965709) (lf 139101174472885) (lf 15503777959) (lf 113259361976336)) (node (lf 50031738724379) (lf 981897982156300426) (lf 1666395641519816786) (lf 16912769148)) (node (lf 1035923583015338118) (lf 119860996235410) (lf 3490065) (lf 827478)) (node (lf 132504104607917) (lf 53332555702301) (lf 3490139) (lf 132504104607917))) (node (node (lf 113811198697611) (lf 630857) (lf 59930565173291) (lf 548888)) (node (lf 51129237069845) (lf 12322848423588720623686) (lf 7852679253) (lf 12482723894)) (node (lf 102816082665643) (lf 9003002018649834406036) (lf 3457327) (lf 126458870415456)) (node (lf 1482805) (lf 9298167940976408625308) (lf 3506535) (lf 1482805)))) (node (node (node (lf 4765048839) (lf 33539064487979) (lf 63229100089443) (lf 3375481)) (node (lf 14161191059) (lf 113263121064070) (lf 110016824868412175078228012) (lf 119857237147676)) (node (lf 352291) (lf 53331750395921) (lf 1711436585663037500) (lf 131953878499386)) (node (lf 15906349229) (lf 6510288921) (lf 3293509) (lf 138554572243056))) (node (node (lf 2885804043) (lf 68723570860085) (lf 57731273252903) (lf 3408255)) (node (lf 30238247673863) (lf 50033081294923) (lf 1657386792259289136) (lf 704547)) (node (lf 1368103) (lf 8855446076609772716176) (lf 3260675) (lf 15033172035)) (node (lf 26941189333009) (lf 120960977551514) (lf 3277139) (lf 26941189333009))) (node (node (lf 43431850270731) (lf 139100905906333) (lf 62129454243913) (lf 15369109520)) (node (lf 14698127515) (lf 5436448843) (lf 16443662563) (lf 11677491246)) (node (lf 11342766217) (lf 1744981) (lf 3424537) (lf 16107044950)) (node (lf 8855234388183685070992) (lf 139103322218715) (lf 3440993) (lf 8855234388183685070992))) (node (node (lf 13892968591) (lf 1876169) (lf 1630362445917274154) (lf 15033171992)) (node (lf 14832345243) (lf 114912858300615) (lf 112434676543674628493180980) (lf 704566)) (node (lf 129205167055019) (lf 48934106488855) (lf 3408183) (lf 138553498501216)) (node (lf 12416622771) (lf 6376087639) (lf 3391851) (lf 12416622771))))) (node (node (node (node (lf 1138823) (lf 16443220149) (lf 12986944728738600517712) (lf 3375473)) (node (lf 10035244958226898321416) (lf 1630279) (lf 129207851638955) (lf 16241279000)) (node (lf 1237135) (lf 936862535504150670) (lf 1103514964915290292) (lf 15435874358)) (node (lf 8633859947400709554314) (lf 12617996333166656897046) (lf 3359035) (lf 16241279077))) (node (node (lf 11208417415) (lf 1414162721943142426) (lf 1089999767986790562) (lf 3506553)) (node (lf 14161240211) (lf 7047028807) (lf 139104127639725) (lf 128653330300956)) (node (lf 1466531) (lf 132505178595533) (lf 139104127525053) (lf 1572950)) (node (lf 1360112928808026126) (lf 51133398278219) (lf 3342663) (lf 1360112928808026126))) (node (node (lf 11476787339) (lf 106115557187741) (lf 15638257891) (lf 9663873040)) (node (lf 10134634630) (lf 120410416455883) (lf 132506990739664) (lf 1876131)) (node (lf 56628540137479) (lf 63228026183699) (lf 3416479) (lf 15369617486)) (node (lf 132503030849709) (lf 53332555817037) (lf 3424599) (lf 132503030849709))) (node (node (lf 9731956871) (lf 12953559217) (lf 132506789404873) (lf 138548129792016)) (node (lf 14698111123) (lf 14027432139) (lf 16309313747) (lf 11677769774)) (node (lf 8560118009301034123400) (lf 102762974726248130400632852) (lf 3195173) (lf 126458467762266)) (node (lf 63225878470707) (lf 139103053766813) (lf 3162467) (lf 63225878470707)))) (node (node (node (lf 1335435) (lf 170427993702422) (lf 1585320401457315920) (lf 3482023)) (node (lf 7674638247921714299016) (lf 47834057990151) (lf 129207784521898) (lf 95667980976156)) (node (lf 1581213) (lf 1712209) (lf 7852597337) (lf 16912449590)) (node (lf 4094042157) (lf 5973401685) (lf 3506491) (lf 131956831289446))) (node (node (lf 13745036271623) (lf 102816351084699) (lf 1876195) (lf 3391869)) (node (lf 46731190542357) (lf 15638012103) (lf 9298226494919463764140) (lf 11677319203)) (node (lf 1417385) (lf 132506252353743) (lf 139104060407996) (lf 1876160)) (node (lf 96218744414351) (lf 12765570287405265141786) (lf 3359055) (lf 96218744414351))) (node (node (lf 13624500363) (lf 103916399599773) (lf 128108608413863) (lf 9664118800)) (node (lf 32437539397651) (lf 120410416439435) (lf 1990771) (lf 16107462768)) (node (lf 783718705347707014) (lf 133605361361107) (lf 3547567) (lf 138552290541646)) (node (lf 106114751783057) (lf 68725987057749) (lf 3391835) (lf 106114751783057))) (node (node (lf 113811198713999) (lf 614467) (lf 1080992018976014504) (lf 442392)) (node (lf 120409073868947) (lf 15906513101) (lf 1099011914909499570) (lf 131953073193006)) (node (lf 32438747488267) (lf 16443449557) (lf 3359023) (lf 138553095848026)) (node (lf 133603213598867) (lf 139103053717661) (lf 3408231) (lf 133603213598867)))) (node (node (node (lf 1543626759) (lf 12416614568) (lf 15101272273) (lf 3424627)) (node (lf 3422740499) (lf 127007486189767) (lf 68726792478797) (lf 10469531676)) (node (lf 1843393) (lf 62128917192783) (lf 25233784920) (lf 123157785346106)) (node (lf 15906218155) (lf 5973401625) (lf 3178821) (lf 133056611369066))) (node (node (lf 109962438246537) (lf 102816283967642) (lf 1892455) (lf 3506557)) (node (lf 1237015) (lf 15638143177) (lf 1657386792527921232) (lf 1572899)) (node (lf 1876141) (lf 132506252353737) (lf 3187075) (lf 16241918066)) (node (lf 96218677297294) (lf 120410684874907) (lf 3490127) (lf 96218677297294))) (node (node (lf 918828892453707914) (lf 139101174472877) (lf 1044962122311188646) (lf 9664380944)) (node (lf 50031738707979) (lf 1053955576194228362) (lf 1666395641519816754) (lf 11677384750)) (node (lf 7046766631) (lf 133055135768722) (lf 3277079) (lf 1876054)) (node (lf 132503030833297) (lf 68725987057693) (lf 3318163) (lf 132503030833297))) (node (node (lf 11745222791) (lf 11953940565911115726914) (lf 59930564976683) (lf 13825064984)) (node (lf 51131384569883) (lf 12322848423588720623630) (lf 7852679221) (lf 1572918)) (node (lf 129204361732267) (lf 52232775721043) (lf 3522863) (lf 128657893703776)) (node (lf 4094074931) (lf 6510338139) (lf 3211625) (lf 4094074931)))) (node (node (node (lf 10134560903) (lf 33539064487963) (lf 106993846205060452603936802) (lf 3408249)) (node (lf 10403111059) (lf 126457260597382) (lf 139104396091627) (lf 123155772080156)) (node (lf 417827) (lf 53331750363153) (lf 1711436585662906428) (lf 133053390143546)) (node (lf 1433647) (lf 15034163412) (lf 3342661) (lf 138554706460786))) (node (node (lf 5033287691) (lf 33539064438813) (lf 1612345848116297798) (lf 3441023)) (node (lf 47832447000599) (lf 58829040082955) (lf 132507057856721) (lf 1335382)) (node (lf 30239724216359) (lf 1728595) (lf 3285391) (lf 16241279043)) (node (lf 62125695688745) (lf 990912328639266970) (lf 3293523) (lf 62125695688745))) (node (node (lf 25839664226311) (lf 7084401006900703232156) (lf 7047274569) (lf 126453501706256)) (node (lf 102814874558611) (lf 6241755211) (lf 16443662547) (lf 113261375242286)) (node (lf 15637749927) (lf 5973385299) (lf 3490073) (lf 16241279062)) (node (lf 8855301943827363070096) (lf 123709890977949) (lf 3473761) (lf 8855301943827363070096))) (node (node (lf 7600842263877932630150) (lf 1745101) (lf 1630361895557480490) (lf 1875992)) (node (lf 14832607389) (lf 114912858300559) (lf 139104664576213) (lf 14630469686)) (node (lf 129204361715851) (lf 52232641470487) (lf 3424567) (lf 15436914790)) (node (lf 12685058227) (lf 6376087631) (lf 3441003) (lf 12685058227))))) (node (node (node (node (lf 1204359) (lf 16443154581) (lf 12986944728738600517712) (lf 3408241)) (node (lf 10035389090457605750796) (lf 47834058006599) (lf 129758144512202) (lf 16912449560)) (node (lf 10403111055) (lf 114363102478478) (lf 1135041811574325428) (lf 15704342582)) (node (lf 8633913990596238000266) (lf 12617969311018801217558) (lf 3391803) (lf 16242221170))) (node (node (lf 13355901063) (lf 103916399648939) (lf 827491) (lf 3187075)) (node (lf 14161436819) (lf 7047094345) (lf 139104396091597) (lf 131951865233436)) (node (lf 1859747) (lf 123709085573321) (lf 139104597410012) (lf 14631305306)) (node (lf 97318524510375) (lf 12765570287955625001034) (lf 3162443) (lf 97318524510375))) (node (node (lf 13624270987) (lf 139101174472891) (lf 128108608643239) (lf 85771570872336)) (node (lf 1261056275853262868) (lf 129206509478091) (lf 132506990739632) (lf 15436374118)) (node (lf 96218610196615) (lf 102157552558725185994768402) (lf 3449251) (lf 128656685744206)) (node (lf 106114751783081) (lf 68725987057755) (lf 3490135) (lf 106114751783081))) (node (node (lf 113809185431687) (lf 12953526449) (lf 132506789404841) (lf 10469212184)) (node (lf 12550627467) (lf 14832738507) (lf 16309313715) (lf 15369355310)) (node (lf 1400875) (lf 14564368595) (lf 3227941) (lf 128657491050586)) (node (lf 63225610002451) (lf 139103322218709) (lf 3309923) (lf 63225610002451)))) (node (node (node (lf 1335443) (lf 170427993604118) (lf 1585320401323098192) (lf 3506545)) (node (lf 1204243) (lf 56630687883271) (lf 1941613) (lf 10469425180)) (node (lf 1843357) (lf 53331750412365) (lf 206715971502168) (lf 12886425658)) (node (lf 7315267629) (lf 6510288983) (lf 3522875) (lf 133056342933606))) (node (node (lf 22541666230281) (lf 103366643826858) (lf 1908965) (lf 3416479)) (node (lf 98966516703378) (lf 13490512009) (lf 9298240007367613317292) (lf 11678277678)) (node (lf 1482921) (lf 123709085573265) (lf 1139544861982818492) (lf 15436611686)) (node (lf 96768768688294) (lf 121510733439179) (lf 3408207) (lf 96768768688294))) (node (node (lf 15944059559947) (lf 139100906021037) (lf 15504007367) (lf 102264245534736)) (node (lf 32437539397643) (lf 129206509461643) (lf 64329148555347) (lf 16241279011)) (node (lf 8486285992611741450374) (lf 120410819158163) (lf 3383707) (lf 14630469718)) (node (lf 132504104607919) (lf 53332555767837) (lf 3440987) (lf 132504104607919))) (node (node (lf 11745222795) (lf 680003) (lf 1925227) (lf 12482723864)) (node (lf 120409073868939) (lf 15906611405) (lf 2007157) (lf 133052584837166)) (node (lf 58827831894059) (lf 16443482325) (lf 3408175) (lf 15033213024)) (node (lf 837768498751226002) (lf 139103053652125) (lf 3424615) (lf 837768498751226002)))) (node (node (node (lf 2617434119) (lf 12886417576) (lf 123709823844560) (lf 3309941)) (node (lf 5570224147) (lf 113812943986823) (lf 68726792478765) (lf 113260167282716)) (node (lf 12953297041) (lf 53331750412305) (lf 2072701) (lf 15369453626)) (node (lf 12685025453) (lf 53332287332377) (lf 3195205) (lf 138554169589866))) (node (node (lf 2885787659) (lf 1548349) (lf 57731273482311) (lf 3359103)) (node (lf 30238247673875) (lf 8560262142083443769480) (lf 1657386792527921200) (lf 1573027)) (node (lf 1876149) (lf 132506252353681) (lf 3195139) (lf 16913006716)) (node (lf 1450033) (lf 120960977617098) (lf 3211601) (lf 1450033))) (node (node (lf 1171471) (lf 139101174472861) (lf 1908841) (lf 119856431841296)) (node (lf 10537361555) (lf 1053962173263995018) (lf 1666395641519685682) (lf 102266258800686)) (node (lf 11879653543) (lf 1089990970819895442) (lf 3293463) (lf 15435874390)) (node (lf 132504104607913) (lf 123709890978005) (lf 3375457) (lf 132504104607913))) (node (node (lf 13892706439) (lf 1679561) (lf 1630362445917470794) (lf 704536)) (node (lf 51131384569877) (lf 12322848423588720590862) (lf 8389566549) (lf 548918)) (node (lf 102815948431499) (lf 48934106587159) (lf 3244337) (lf 131956428636256)) (node (lf 7852171315) (lf 6510338135) (lf 3309929) (lf 7852171315)))) (node (node (node (lf 10134610055) (lf 1414163272303001642) (lf 106994141370980030466244642) (lf 3424633)) (node (lf 12013723795) (lf 1646665) (lf 132507057873101) (lf 10469810204)) (node (lf 811043) (lf 62128917192721) (lf 1711436585126035516) (lf 138550948364346)) (node (lf 1360113478899417126) (lf 14564360392) (lf 3162439) (lf 1360113478899417126))) (node (node (lf 5033385995) (lf 68723570860061) (lf 1612345848116297766) (lf 3473791)) (node (lf 47832446984211) (lf 58829979639883) (lf 132507057856689) (lf 14631067738)) (node (lf 56628540153895) (lf 50033618231379) (lf 3293443) (lf 13825130574)) (node (lf 62125695688721) (lf 120410617757850) (lf 3424597) (lf 62125695688721))) (node (node (lf 43431850270727) (lf 9298010295745849426076) (lf 7047274537) (lf 128652524994576)) (node (lf 102814874558603) (lf 6241787981) (lf 16443662515) (lf 11677646894)) (node (lf 12416589993) (lf 7852433491) (lf 3522841) (lf 16912449622)) (node (lf 1466419) (lf 139103053766869) (lf 3490145) (lf 1466419))) (node (node (lf 26939175854089) (lf 1876173) (lf 130307900334283) (lf 15435874328)) (node (lf 8117414155484147122316) (lf 114912858267791) (lf 139104664576181) (lf 15033172022)) (node (lf 129205167022219) (lf 47834326425623) (lf 3473719) (lf 15704342629)) (node (lf 16443154611) (lf 6376054863) (lf 3457387) (lf 16443154611))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e7e32c81bf0dc5 0x1e8632881bf0db1 0x1e8e18a83f905e5 0x1e9618582ab060d) (w 0x17aa3d3c7a10975 0x18842b847a98c72 0x1eb622c87728f57 0x1a0a3d7c39b0cfd)) (q (w 0x1dca3d8c7770736 0x188430f47af8f5e 0x1ed631086088f67 0x18842ed47b78c3e) (w 0x10343ddc61f0f73 0x143a3dfc5130f7b 0x18dc29847c188b2 0x18e430d47c38a9e))) (q (q (w 0x151c30f85128f8b 0x1f2631c86368f8f 0x10343e5c5310bae 0x1ea63d4861a8f9b) (w 0x175c3e7c6390b09 0x1e3418f865c8fa3 0x1f4e2a485f08f1b 0x1f2430d47d58886)) (q (w 0x1f5e3e085310f93 0x15e23ecc61b0a21 0xe6c33b47db8f8a 0x1f7e16583b68fbb) (w 0x18dc3f0c6390c09 0xbf4159802a8fc7 0x166430c86008567 0x154a24dc2750936)))) (q (q (q (w 0x5ec0da45538bc2 0x18060a1819e8b33 0x19ea3f2c1670465 0xf2435347e7872a) (w 0x190429847e98ed2 0x1fb6142830a8fd7 0xb5a3f7c31f0819 0x1d3a3f8c01106a2)) (q (w 0x1d823f9c3f507ee 0x1fd63f9875107f6 0x6823fbc4590f4d 0xe3c3ee47f982de) (w 0x7b400847fb881a 0x113423547fd824a 0x8ec28d444d855a 0x1f842f547ff89f2))) (q (q (w 0x1edc25b4801896a 0x200e24884590a2a 0x20160c981950a51 0x1c9c39483db0e6d) (w 0x202624e84c4900f 0x202e316862f0bb1 0x177a406c6bd0021 0x18342d9480f8bc2)) (q (w 0x204e2f085b49023 0x83c40ac5470af9 0x172e31c85ca902f 0x152c2c648198bae) (w 0x207631785869037 0x1dea40dc81b0ba5 0x4240fc71504a2 0x1b4c00846bf8d7e))))) (q (q (q (q (w 0x208e35b80109043 0x1672412c6c30021 0x209e2b582750a86 0x20a61ec83270505) (w 0xa0a415c63d0a61 0xeea1f4c3e907ce 0x1d02416c3e3058a 0x15ca417c6e100f6)) (q (w 0x1c43a148318a92 0x1c40084833904a 0x20cc1fb86bd0e7e 0xfe41ff8750906b) (w 0x1b8a41ac835106f 0x1c9241cc74300f6 0x1b7a41dc72907ee 0x20e41fb873f00f6))) (q (q (w 0x20fe1918282907b 0x42420c72d0e46 0x3a400846c58d8a 0x1af43a7884381ca) (w 0x15e2422c3fd07fe 0x1f6c10748478c72 0x149a424c6ff0a26 0x1712425c4310866)) (q (w 0x18e42e0484d8c42 0xe24428c61b109f 0x1acc00848538a26 0x2156306863e8d67) (w 0x68c2b9c5310ae6 0x15d62a6857490af 0x21661c4884d0b61 0x1bea42dc3e30505)))) (q (q (q (w 0x217e37f885d871e 0x18b2430c84f0bad 0x1ec08448638c5e 0x219e1eb828290cb) (w 0x6c2434c1c30271 0x1af409c486b80f6 0x165413a486d8eaa 0x10c4219852890df)) (q (w 0x1e24369813890e3 0x4a42a1856a8da7 0x15ae05083b88a87 0x8c2434c1c710d1) (w 0x3ac0844873848e 0x1c541fb871090eb 0x21e6038882290ef 0x3ac07380e30d7d))) (q (q (w 0x21f60bd81ae90f7 0x21fe073806f0211 0x4243cc8790e45 0x9a2440c0e701c6) (w 0x20742bd4883839e 0x221e1088221110b 0x1732444c6390b59 0x1eac2be45cd8c5e)) (q (w 0x1c9c1a087348f57 0x223622c84409117 0x1c9a447c6af0021 0x21e439280e507f6) (w 0x1ae40084845908a 0x22460bc81b08d73 0x11aa0a7c121029d 0x224e26484c70562)))))) (q (q (q (q (q (w 0x182a320c5e10c81 0xe3c36f48958a92 0x1dec1e58760912f 0x119415b48998d3a) (w 0xbb4257489b8652 0x9f419d489d8862 0x13c4289489f84f2 0x14242a387790c3e)) (q (w 0x200c25c87730c12 0x1eb425a48a18922 0x153c3bc86050a12 0x83c424857909e2) (w 0x6cc09d86ff017a 0x12441ca88a1036e 0xffc1fb874300f6 0x228e31c85f89143))) (q (q (w 0x12d4452c7b70a29 0x22a61fb87e6914f 0x85a455c2990611 0x114c0d9815f04ce) (w 0x5640148150915b 0x1dcc40181b70366 0xc3418488ad0d86 0x1ec454867b1142)) (q (w 0x22861ff83f70e86 0x22a60af81cf042d 0x115c25683250995 0x186c28485151126) (w 0x15e4278854f0ef2 0x2f410781331092 0x4ec0ac86ff042a 0x19ec1ca88a90366)))) (q (q (q (w 0x1dd445087770ee2 0xffc3a1807b0ef6 0x5bc11148a187ee 0x36c38a869d047e) (w 0x84a454c0cb01d6 0x1c5411882630402 0x1dcc284877903ca 0x83c106814303be)) (q (w 0x22a408480b50dfe 0x84a454c5790b0a 0x852109c217025e 0x12b410bc12d0266) (w 0x99c26584c7064a 0x14243d687770426 0x144c22b84f10ef2 0x22a42a7861b0a2a))) (q (q (w 0x1d0c3fa867b072a 0x1dd43bd877107fe 0x22a61fb88a10dc6 0x50c27684ef1091) (w 0x1b0c28487730842 0x1c52456c6ff0ee2 0x98c0ef81e50462 0x1bfc05e8213041a)) (q (w 0x186c2a785790cf6 0x1f9c28948af87ee 0x22be1fb84f1115e 0x8fc0b78587043d) (w 0x1ff42bd87150a8a 0x2f4456820f03be 0x43433d869d072a 0xd443b981431076))))) (q (q (q (q (w 0x1bfc45787790a12 0x1fd407283f70eea 0x22a403b883500e2 0x1d0c3bd88a10dc6) (w 0x7c2450c3ff07ee 0x22a611782330146 0x12b2457c6210c29 0x131c0d782ed032a)) (q (w 0x50c3bb86e30996 0x82c22b87ad0276 0x151430d857b0a22 0x135430886130a9e) (w 0x1dd43b9841b0ee2 0xb5a458c77b09e2 0x1d42459c30b05ca 0x73c37148b59142))) (q (q (w 0x1f863f085f8916f 0x123c24884c70eed 0x22ee31c86109173 0x132c26382ed0959) (w 0xb5245ec13102c6 0x22fe1dc83bf05ce 0x11dc460c8a30c55 0x22ee45d86049187)) (q (w 0x1452462c7bb081d 0x1f8423d48c78c36 0xc7c0df87e18972 0x12b4264875b0922) (w 0x1d5415c82c505fa 0x1f3c30d48c98eb2 0x79428987cf843e 0xefc1a8875d09e2)))) (q (q (q (w 0x21dc0b7823f1192 0x1bec10b81850466 0x20f43ac86bd00f6 0xe6c035865507f2) (w 0x43434c88b50cee 0x1fd4072826304ce 0x1c403b88a1101a 0xe6c33a42638426)) (q (w 0x2284131873e9193 0x1cfa131c8b507f2 0x13243ad48cb87f2 0x103c2478491061a) (w 0x233634c83d50a32 0xc3418f84c90f25 0xf5428c840f091e 0x176c46686a50cbe))) (q (q (w 0x187c2a285470c5a 0x11aa466c5130c3a 0x132c21782ad0892 0xc2418f875b117a) (w 0x10c425648cf861a 0x132c263832511a3 0x1d5c284875c91a7 0x124422c88a691ab)) (q (w 0x224c13b84ac914f 0x22f4469842f08d6 0x1d6c453875891a7 0x233c46a843511a6) (w 0x85c46684f10caa 0x232c0888267021a 0x228445a821304c6 0x8c2109c8b50736))))))) (q (q (q (q (q (q (w 0x1872131c1fb0402 0x84c33b48a790c6 0x84e450875f1142 0x4ec0a181b30dc5) (w 0x77c11a87109143 0x694105816702de 0x82a45ac56d0af2 0x23360d288cb8f56)) (q (w 0x23323d5c7ab0349 0x612466c1e502de 0x8c411a88cf8326 0x1d0c075807111a7) (w 0x235e36183ff0fea 0x1c403b888111a5 0x8d402288ce9103 0xff43b048cf8462))) (q (q (w 0x233c44080eb0e86 0x189c29948cf8d86 0x4a4001856311b3 0x5ae0b5817111b7) (w 0x1c5246ec4570a21 0x15c3bc88cd119e 0x144a46fc1df033a 0xaf413a839709e6)) (q (w 0xc061817108fa 0x14f42ca85370aaa 0x16842d185350a72 0xa9400c82910b3e) (w 0x10fc221842904d6 0x17ec2be85ef041e 0x153c2a285470c36 0xfe42b6856f0ae2)))) (q (q (q (w 0x8d20b8c41b07ee 0x21dc0b381df0206 0x23340f38171034a 0xfdc3ae811d00ae) (w 0x220438c417191be 0x1e541fc81e50e8e 0x6740b887750d96 0xe6c289417183be)) (q (w 0x19dc277861b057b 0xd4445a84ed0a9e 0x1c403b801101ca 0x1d5435e873f0842) (w 0x20dc02b83f70eb2 0xde410743978fea 0x151c30d857d0a26 0x15b42b884ef0a9e))) (q (q (w 0x5bc1a881a509da 0x1c403b8715104a 0x1d443a188cf0842 0xe5c36187710eea) (w 0x77c0b888370fea 0x5c60ce843500ae 0x20ca29bc4351161 0x1d0c46781ed00ee)) (q (w 0x14dc3bc853d906e 0x6743ba816f0e2a 0x15c40d181b7034a 0x5c4105857d0a8e) (w 0x7b4388453780ae 0x5bc1cb80710022 0x1d6435e873f00ee 0x132a1cbc3f707f2))))) (q (q (q (q (w 0x115c1df875b05fa 0x195421f833d037e 0x3ac035841b09b2 0x6dc3fa873f0eba) (w 0x17c42bd85450c26 0xfe40d1857f0a92 0x69429b839707ee 0x82c2be85470ae2)) (q (w 0xe5e21a805702e2 0x21da2d0c3f70eb1 0x6942d0816f072e 0x82c2be85470ae2) (w 0x5c629b805702e2 0x20e21cbc62f0c25 0xfe441e4537906e 0x5c60b885378a6e))) (q (q (w 0x5c60b881430a6d 0x15ec28983790419 0x184c2a785450c36 0x1f6c28945378c22) (w 0x135c1be8375041a 0x235c38a43758a6e 0xdd40ef837d83ca 0x1d443a184f100f6)) (q (w 0x1dcc2848779106e 0x220229bc1710ef6 0x1af439f871100f6 0x7942d0c3f707f2) (w 0x168e1fb88d503be 0x684419c1b70991 0xc7c24784730eb6 0xf0417e840f0a32)))) (q (q (q (w 0x135c19e83b9077e 0x184431685db09aa 0x153c2a285470ada 0x144c30d861d0c3e) (w 0x394035865500ae 0x1cfc0388077101a 0x20f43ee83f707f2 0x1d7c3fa83f707f2)) (q (w 0x168c1fb88d50eb2 0x1d7a2d1c1710a6e 0x220646a883989e2 0x5c429b83f70b46) (w 0x153c30884d482e3 0x1bea2d1c1df0a6f 0x5c437f817107ee 0x22c6266850a82e3))) (q (q (w 0x14ce29a85330005 0x1bec0a181e511a9 0x5bc0d2821f0a6b 0x237e155829c919f) (w 0x2386002800b0189 0x14741cd87c70c61 0x612318c75f1102 0x9a438882330322)) (q (w 0x238e35e8237047e 0x614121819104d1 0xe6c20741898312 0x175c473c30d11cb) (w 0x15e4013854f0612 0x77c04f8211018a 0x1bec05a8677046a 0x1d6c47384c891d3)))))) (q (q (q (q (q (w 0x18ac28f848f0922 0x6dc0cf48e78bae 0x151c473857111d7 0x83c2bc857d0a9e) (w 0x624474887702de 0x67447186310286 0x1d7c1ea87590426 0x1d4433b810d0d32)) (q (w 0x1cfc47086fb016a 0x1af40b88109106e 0x940ae815091c7 0x1d6c0e784c70366) (w 0x23a635e848f0922 0x6cc0da81c3030d 0x153c2bc820f0276 0x10d4474851f0c56))) (q (q (w 0x1d6443b823f0c62 0x43434c83d50cee 0x1bec05a87510ebe 0x1af40b8810911c2) (w 0x11e2476c8e30dbe 0x181420d854f0bf2 0x59c18f84b90eba 0x8c4119875b03d6)) (q (w 0x6dc13281cf10d2 0x11ea477c6bd0eaa 0xefc2a782b90bf2 0x23c628f80a10c56) (w 0x940b382370022 0x23bc0d981b104d2 0x23a635e843511d2 0x23be2a785790419)))) (q (q (q (w 0x144c118861b03be 0x2204318839b046e 0x238c36f88ed11d2 0x238408886550df6) (w 0x1d641098109016a 0x43434c83d50cee 0x1d443af81710fea 0x239c2b788ea91c7)) (q (w 0x16142c3854f0a8a 0x239e0b781430446 0x147c474c8630c0d 0x1d6c248831f0972) (w 0x61a475c1b7039e 0x23b60d882690326 0x195447386df11d6 0xf543ac86310222))) (q (q (w 0x3a406586bd0cee 0x1a643af823f01d6 0x3ac43b86fb021a 0x1fd4109875111c6) (w 0x2384084463182e2 0x23c2473c04911c7 0x940ae88251172 0x3ac12081090272)) (q (w 0x59c0c988e7030e 0x1fd40d981b104d2 0x22e63ba87710d86 0x6d4014845302a1) (w 0xc2415c847b02ce 0x181c25c830d060e 0x18b42a785450bf2 0x1ddc248851f0c56))))) (q (q (q (q (w 0x22e40db81c7039e 0x20dc3a187750d86 0xfcc1aa83b88bf3 0xc2c18482c5113e) (w 0x7a40f58825004e 0x8cc118810911ce 0x4440e7886901d6 0x8dc11f82690e2a)) (q (w 0x43434e877b0ee2 0x9c18448b98d86 0xd54412889f11d7 0x4241dc81e903d6) (w 0x61c07582410462 0x146a473c6c311ce 0x1514104862d09de 0x2c4443860703be))) (q (q (w 0xc3444f87150972 0x2f406580eb04ca 0xa437f81090612 0x1fd40868007004a) (w 0x6dc33d88370e86 0x7343b886c310d2 0x4ec1fb81cf0eee 0x3942b581088c0f)) (q (w 0x221e07488e28ad7 0x73c43481c311cd 0x9408881b3036a 0x221c41287710212) (w 0x6d2478c56b0d86 0x1ddc47384910c0e 0x1dc40e788690386 0x15ac41281110eea)))) (q (q (q (w 0x1d0c44385f90782 0xfdc36187f5106e 0xf0447880eb11da 0x1dec10988b90bf2) (w 0xfdc3a186c3110e 0x5c43fa88370c62 0x79427883748bf3 0x21a628487790c0f)) (q (w 0x21a245cc4f109ad 0x994119486987ee 0x205c2b848e781d6 0x21a43b98143033e) (w 0x205e0b783f7017a 0x6dc47387150dfe 0x239e3fa83f70cf6 0x15c4064807f0349))) (q (q (w 0x15f42a785470ab2 0x2f41ca820f0af2 0x21a440b87731142 0x145240bc3f702de) (w 0x115c3edc20f0fb6 0x1dcc0b283951142 0x20942848025003a 0x42404f813903e2)) (q (w 0x3ac11a82430482 0x1bfc05e88170e2a 0x239c13481110cb2 0x221c2fc86e30312) (w 0x1dc43bd87750cf6 0x84c31883f70d86 0xc1a00ec7f502e2 0x61a0b2c30b11be)))))))) (q (q (q (q (q (q (q (w 0x5c60da81b30322 0x1b7a0c4c36907e5 0x20ea109c8d50286 0x48c0da401d803a) (w 0x9a20b8c1710242 0x4b409781d704be 0x1d341fc877a84bf 0x18c607583b88bf3)) (q (w 0x83a3f2c2370fc9 0xca414148178286 0x237e0f2822490d3 0x163a473c1430349) (w 0x123c28f454d8a9a 0x108c1ea823f090e 0xa643aa875f0d32 0x1472476c3f70616))) (q (q (w 0xf5411f88f189e2 0x23b42fcc5f90d2e 0x7407280db0022 0x23b63fa84cd07f2) (w 0x23ce1ea823f0a39 0x1fd416580db0bf1 0xfe400e804911da 0x16142a7862b0246)) (q (w 0x42405a820c8bf3 0x15142bd81e50bf2 0x106424345f98b0e 0x22040ca84d511db) (w 0x6940a182cb0302 0x1fd441e873f033a 0x48c1fb83f9003a 0x15bc0f2821902ce)))) (q (q (q (w 0x151c30a85870a8a 0x17e402280570b12 0x1a64086883a8b13 0x162410f875f047e) (w 0x16260b383f703ca 0x121c181844f0845 0x3f41f982ef05d6 0xda41aa80a70462)) (q (w 0xb2c07583bf0776 0x1fd43aa873f0e22 0x17e61fb83f9003a 0x23161cd88c50579) (w 0x17e247ac0b50211 0x1bec26681230b12 0x1dc41a458987ee 0x12bc1418329060e))) (q (q (w 0x1394243819505de 0xefc1dd8351069a 0x10f247bc01d0596 0x147c286848f11da) (w 0x18ac2f6840f11e6 0x161c2a785450bae 0x88c142830d0b0a 0xf5411f830b060e)) (q (w 0x21dc406869900ee 0x3ac02480e501b6 0x1d7416588f70196 0x743aa875f0e7e) (w 0x162446a816707f2 0x12322c4c7f507ee 0x1e1c36882cb0846 0x50c22148ed8e96))))) (q (q (q (q (w 0x153c0da85eb0dbe 0xc2c31582850052 0x203411f80770a3e 0x3a41e088770d32) (w 0xedc07580e501b6 0x1064272848f077e 0x1cfc165848d0916 0x10d43fa88ed0ebe)) (q (w 0xfe400e88d50df6 0x1462476c58907ee 0x153c1dd862b0782 0x135441a861101ca) (w 0x1bec18581e500ee 0x123c21a844f1102 0x123424584190846 0x1d7c39f85f90596))) (q (q (w 0xfe400e87550d7a 0x23b4266858907ee 0x49c21684228b13 0x18461ea85188bf3) (w 0x232a2c4c5890fe9 0x12c246488183be 0x20dc3a148cb8092 0x13040d948ed8596)) (q (w 0x22760ca8181113a 0x121a479c2cb0615 0x22da44ec48d113a 0xcec22188a10286) (w 0x20ec2a281110bda 0xa1418382230b0e 0x743fa82cb0616 0x17b62c488370e86)))) (q (q (q (w 0x147c0a187d50c65 0x122c0da848f0dc6 0xf0417585ed02ce 0x106421184e5076e) (w 0xa5c14c8773113a 0xc2c18382850052 0x7441b87430596 0x1fd43bd87710d86)) (q (w 0x1dc2c486ff0e2a 0x209411f88370e86 0x36c07487150d3a 0x16243bd80eb01ca) (w 0xce2211c0cb0fea 0x17b626384c90562 0x18ce02280470919 0x8d438a86070dfd))) (q (q (w 0x1de405387510ef6 0x7416583bf06a2 0x1d0c03b88350846 0x181e2c487f5106e) (w 0xbac243844f0605 0x8c407e83f305de 0x13c41ba81e50e2a 0xeec3a8877b0dfe)) (q (w 0xd443bc834f014e 0x1fd400e82cb077e 0x20dc3a18077106a 0x8c23eac4230b12) (w 0xbbc0c083f301fa 0x1f542fc8487032a 0xd44053834f0c0e 0x1c441a83bf0776)))))) (q (q (q (q (q (w 0x1d0c03d80770596 0x1624361801d106e 0x1d0a303c4230fea 0x28441b835511ee) (w 0x181c2c487710212 0x108c1df83bb06d2 0x13941aa47d58fea 0xda43ea80a1091a)) (q (w 0x1fd400e83bf0776 0x23b421186070212 0x7600e85890fea 0x108e3a183f70e7d) (w 0x162641b87f50596 0x231a303c7bb0a29 0x6fc25d47d588b2 0x13bc15e48a1863e))) (q (q (w 0x116428a48b78a52 0x794439871491db 0x127424448f783be 0x23ee277852691f3) (w 0xfc247ec0290365 0x6c247fc52d06de 0x23fc294490182f6 0x2216442820a91ff)) (q (w 0xeea481c49d0a4d 0x121c0c085250092 0x22ec26c4905891a 0x6fc45dc1e50972) (w 0x19543ae86fb0eb6 0x1ddc3cf88ba920f 0x241c1fb86ff0ef2 0x21dc2278303061a)))) (q (q (q (w 0x10642fc848f093a 0x74246848b046a 0x1fd42c483bf067a 0x136447b883a9177) (w 0x6842b785450c26 0x1bfc3bc87770f3e 0x14342694907803a 0x1814309840f1142)) (q (w 0x15bc2a785450bae 0x1d6c0df81a10ada 0x241c1fb86550eba 0x113c181830d0652) (w 0x106421685f90506 0xf041df833d105a 0x742c483bb07be 0x8c40c049078fea))) (q (q (w 0x121c25285251213 0x29c45d8167120e 0x20f441a800f06a2 0x1ec03583bf0776) (w 0x15c081807100ee 0xbc43fa8589003a 0x4447e8180906b 0xeec2b5888701d6)) (q (w 0xa0c19d83df0116 0x10c4252849d0946 0xaac24684870246 0x216a45dc30b060e) (w 0x241e1db885b87be 0x10b4227850b09ca 0xc2c18382ab1176 0x1fd42c4801d106a))))) (q (q (q (q (w 0x20d642183be8b13 0x1624211c8370845 0x20341fb88248b13 0x141440248bb804e) (w 0xdb4282490b8266 0x243e2558528921b 0x23ee269848f11f5 0x14aa485c90b0309)) (q (w 0xaf4488c3c109de 0xe6c2eb861b081e 0x245607683b89227 0xee411983df1215) (w 0x245e30685fe9217 0x237c23e89198b16 0x237e3bc871502de 0x246e29682050a4d))) (q (q (w 0x24760ca81990361 0x247e0c981970361 0x6c2490c91d0a5a 0x940a8492382ae) (w 0x24960d881b502ae 0x249e0b880490369 0x88a494c1e50441 0x17ea495c47b1232)) (q (w 0x2214112492d8c5e 0xf7c1a683b6910b 0xedc26e8526925f 0x24bc14183e305da) (w 0x50c0b788849263 0x79449387570dbe 0x203443b80290532 0xeec06580e901d6)))) (q (q (q (w 0x1d742c487590ad6 0xc2c15587551262 0x743fa8423060e 0x88c48c8478910b) (w 0x221437d491982de 0x1fd400e875510b6 0x108c18583070556 0x1b8c20d8918910b)) (q (w 0x8dc24789270ee6 0x14ac29380290532 0x3ac1b5801110ee 0xeec1aa80cb01d2) (w 0x216c3bc83b70ad6 0x1b0c3b887751262 0xc1c155888507ee 0x1fd42c4801d0616))) (q (q (w 0x237c37f48858846 0x221415c84cd0836 0x249c37180cb0ee6 0x42407585890eea) (w 0x7f40f748df8fea 0x13f448cc52b09da 0xed446f87791263 0x424210828301d6)) (q (w 0x22ec0148299052e 0x1dc41628589003a 0xb34361856b0022 0x237e44287f50846) (w 0xacc1da89310505 0x15ac00882c50212 0x11ea159c309059a 0x149c2a2848f0bf6))))))) (q (q (q (q (q (q (w 0x212410784ef0af6 0xacc05a867b072a 0x5c4371816f0286 0x108c16682b9003a) (w 0x1bfc46f87750fea 0x1b0c2c487710842 0xfdc2848773110a 0xe0422042b390ee)) (q (w 0x153c2bc85eb041e 0x1ddc3d685110c36 0x13bc27e82830652 0x9408483b51232) (w 0xb1400e82b30276 0x1fd4166856b0022 0x1bfc21188df0612 0x1b0c2c487710842))) (q (q (w 0xfdc2848773110a 0xca449084aa8567 0x137414188d30a4e 0x3ac1dc834d09d2) (w 0xb142c4801d0566 0x1b0c3fa8885059a 0xfdc46f83090ee2 0xcc408c42b38846)) (q (w 0x207c12782470956 0xd541b5852b0a4e 0x145c10c80eb0772 0x1bfa198c56b0ee2) (w 0x15242c5821f03ca 0x1b8c0b7847b0bfe 0x61c25584c10362 0x149c11b848f0336)))) (q (q (q (w 0xb1415c801d0a56 0x1b0c3fa8885059a 0xc242c487750ee2 0xe0643b842311be) (w 0xdd240fc36b06a9 0x21dc37f891983ca 0xc24198838109de 0x108c44282c511be)) (q (w 0xacc3bc85890fea 0x1b8a159c3f7003a 0x2124456813b02e2 0x142c26f867b072a) (w 0x2d41d782cd0b12 0xecc211810909de 0xfdc3fa88850566 0x142448c87788663))) (q (q (w 0x21dc1fb86ff0662 0xca4487433189de 0x7bc184813303fa 0xb142c4809f1176) (w 0x743b8885b059a 0x1b0c15983b30212 0x108c3fa888507ee 0x108427643818662)) (q (w 0x6c437148498a12 0x95410f818702de 0x161c3ba823704ca 0x794106857b0a8a) (w 0x2d437f88770ef2 0xc2419582cd0232 0xe04424850b052a 0x4242c483af0662))))) (q (q (q (q (w 0x216c21186c30766 0xf9444283f70ee2 0x22b63fa801d0566 0x12ac25c891d0f3d) (w 0x18144568529091e 0xca4195854f0eee 0x8341848579061a 0x1de428581e5052a)) (q (w 0x21dc19883811092 0x216c1d782c50b12 0x1bfc05a801d0ee2 0x1b0c15983b30212) (w 0xfdc21187f5110a 0x12ac19483088663 0x8cc04f81951176 0xb142c485250462))) (q (q (w 0x1dc442d8423059a 0xecc084801d07ee 0xcc43fa88850566 0xcae19581188703) (w 0x216c04f88bb0612 0xecc08483f70ee2 0x22141668331048e 0x7415983e50846)) (q (w 0x72404648ad8fea 0xcac18482af0232 0x15409c88ad11a6 0x14a4127824b048e) (w 0x108c16682c50b12 0x1dc442d83e50d86 0xacc1d9801d07ee 0xe0419887f5110a)))) (q (q (q (w 0x27c0ff81f080ab 0x154291823109be 0xacc1d981090662 0x1fd400e83f70d86) (w 0x13042554055910a 0xc344778912811b 0x27c45d83090cee 0xb3400e823103be)) (q (w 0x42437d80b50ea2 0x108c3fa888501d6 0x91c41d41c980aa 0x72600e81c9055f) (w 0x4ec0f281710425 0x244a109c20f041a 0x22ec159c309061a 0xb3433b8751003a))) (q (q (w 0x15444287f50846 0x22da195c5790a9e 0x153c30d847b091e 0x15ec2a285fb0af2) (w 0x249414a82b28663 0xcc40b3816f0dbe 0x74195856b10b6 0x16243ac87510572)) (q (w 0x19dc0e488770eaa 0x22143fa84230d7a 0xace2bc854f00aa 0xe6c0cf807f0191) (w 0x87c0f288d50286 0x6c436f816f119e 0x8dc1328255030e 0x15642c385710566)))))) (q (q (q (q (q (w 0x15f42a785450a8e 0x7410985790af6 0x21dc2c487590ea2 0x19dc37d80b50392) (w 0x1fd421182cd0d7a 0x20ec0888655110a 0x123c296421380aa 0x88c23d82370567)) (q (w 0x246a195c5fb0b0e 0x51c1848139011a 0x249c49081b10052 0x1d640b3816f0dbe) (w 0x19da198c6bd0eaa 0x149c1c0c4ef057a 0x15242ff847b091e 0x1d4411b82230b16))) (q (q (w 0xcc419585450c3a 0xb3435e80e50022 0x1fd41d98423058a 0x21dc10981090196) (w 0x162402a87590392 0x156600e88850572 0x18742ac83810a55 0x44198832b0a8a)) (q (w 0x42406580e50766 0x1af40e488770426 0xb3402a87510eb2 0x108c44282b9058a) (w 0x1562c4801d0fea 0x11dc30a86210bf9 0xae419e848f09a6 0x7261dd83b90a5a)))) (q (q (q (w 0x1f3a109c54d043d 0x5bc37d82bd03ca 0xd44053875d0b42 0x1d4441b883d0772) (w 0x4407285890eb2 0x108c03886bd00ee 0x1312198c7f500aa 0xc7c3ad838188ca)) (q (w 0x22d22acc8c5061a 0xaf40a1861b0c72 0x14942ac87570df6 0x8dc19883c110b6) (w 0x20dc41e8057003a 0x19543aa85890eb2 0x1dc00880e500d6 0x15421180710d7a))) (q (q (w 0x1152198c7510fea 0x142414a8465084a 0x22d409d81430eae 0x186c18f854f0eb6) (w 0x20f402b82bd118a 0x3942c48759106e 0x1c435e80770022 0x108c03586550ea2)) (q (w 0x1d5442d83c100aa 0x156637d801d0fea 0x12ac20d889b0ead 0x4bc09981c90066) (w 0x14143ae8283073a 0x14ac1808351069e 0x15641dd83b90a5a 0x1d542c487590662))))) (q (q (q (q (w 0x44072882d00d6 0x15403886bd00ee 0x72621187f5003a 0x1194198c13b08a9) (w 0x168414184ab119a 0x149c053834f0336 0x15c2c483b90a56 0x20b441b8055107a)) (q (w 0x108c3fa801d01ca 0xcc0ad84548ab3 0x5aa0adc89b08ca 0x22d40d0813d0282) (w 0x103c2eb854f0ada 0x56c3ad831f037e 0xf041ef885b073a 0x20f402b801d0ab2))) (q (q (w 0x1ce43a98759106e 0x44072808f0d76 0x19543fa807100ee 0x13bc02a842300d6) (w 0xe6c0e488d509ea 0x1d5428484250ea2 0x1d5c37d86bd0b12 0xa5442d83ba881f)) (q (w 0x743ab840f0602 0x1dc00880e50eaa 0x15421180710d7a 0x14d4221440f8fea) (w 0x151c30985ef09b2 0x6842b785710a8a 0x82409c4535837e 0x1494254826703ae)))) (q (q (q (w 0x14d43ad84c50996 0x15c14282ff055a 0xcf40e484ef0caa 0x106c3aa885b0136) (w 0x46420783510eba 0x1ac00e83bb07ca 0xefc05385a102de 0x1dc00887f501ca)) (q (w 0x1d4421180710d7a 0x15441e85890eb2 0x175c472409b906e 0x6fc0d0856d0a9e) (w 0xc0c18683290eb6 0x216c2d0816f0136 0xefc1dd80a70782 0x20dc41e8057003a))) (q (q (w 0x3943aa85890eb2 0x1c435e80770022 0x1ac32a87510fea 0x46204dc0550846) (w 0x1c441198251048e 0x20f400e816702de 0x1ac2c48759106e 0x1af403b801101ca)) (q (w 0x1fd402a842300e2 0x239c44088488a6b 0x1d7437d83510286 0x20f43fa80570836) (w 0x1d542c48759106e 0x1c435e80770022 0x72427780550846 0x1bea0e4c535081e))))))))) (q (q (q (q (q (q (q (q (w 0x17ec2a2856f11ce 0xae429a81c908fa 0x1d6402b840f0136 0x15441b883d0b12) (w 0x3ac11a409b8cee 0x103e0a1820a8393 0x16e229ac36f0a59 0x16862ca85598c4e)) (q (w 0xde442484ef0a25 0x15f4105820f03be 0x15c42a785470c36 0x21dc0b788e70ada) (w 0x15c285853d06a2 0x6742c487750ee2 0xfdc03b86c30022 0x10d43fa842300e2))) (q (q (w 0xffc02a883d0286 0x189c2d3453d8136 0xfdc29e86fe8b4f 0xdf426c453d8136) (w 0xae41df833d014e 0x6742c4877508fa 0x4407283ff107a 0x108c03880770d86)) (q (w 0x1de437f87f500aa 0xfdc29e87730a12 0xdf630985fb0136 0x235c05382af1215) (w 0x6743b88589003a 0x39428483ff107a 0x1c403b86c30022 0x1dcc3fa80550846)))) (q (q (q (w 0xabe04d83f70a7a 0x216c22b829508a9 0x8dc1bc852b0a2a 0x87c106813b09de) (w 0x21dc0f288cd06ea 0x151c30d857d055e 0x742b685710a9e 0x1dd41ff883d00ae)) (q (w 0x162428484250ef2 0x15421186c30ee2 0x14f43b986ff0fea 0x118a1bcc09b07ee) (w 0x171c28a8387054a 0x153c2a585f50c36 0x15942bc85810a72 0xe5405e8129041a))) (q (q (w 0xdd433d84f5099e 0x6e40df883b11ee 0xde40d281a1027a 0x20f402b801d06fa) (w 0x19643b786c107fe 0x394284877900d6 0x1c403b86c30022 0x1bfc3fa80550846)) (q (w 0x26c1fb853d0ee6 0xabc43b401d8b0e 0x20f42c4877502de 0x26c1fb805507fe) (w 0xa9605e867a80ab 0xabc43b81e5041a 0x15400e85450af6 0x1dcc28486ff0ef2))))) (q (q (q (q (w 0x7604d83f70a7a 0x2f43384055822a 0x1d3204dc57b041a 0x15404d42af89e2) (w 0xdd61eb88288137 0x223a1bcc32d082d 0x19c21bec07700f6 0xefa1c3c01d022a)) (q (w 0x115c28a44238596 0xcb429cc4cb099f 0x6fc0db8769072a 0x7441786570342) (w 0x18742b783fb07fe 0x1c3a29ec06b00ae 0x7408a872701d6 0x4bc29382608a8f))) (q (q (w 0x2341dc81dd103e 0xc241628413065a 0x152e00380270616 0xc2414182950a15) (w 0x15ac20983d707b2 0x8c40bd854b018a 0x6cc0c8870f0e5a 0x44c0878115036a)) (q (w 0xeea2a5c109003a 0x234a2b2c3070826 0x1c3c2b8c2350246 0x23842a585650596) (w 0x7408a81090e4e 0x1124181454b8a8e 0x1cbc399832d0996 0x1e8409188d30596)))) (q (q (q (w 0x1c3c0d08235036e 0x1c429e86d90286 0x151c2a5805700f6 0x83c09d81150226) (w 0xfec00e8387017a 0x77c266857b0ade 0x1c8a04dc09b03ca 0xffc00e809b022a)) (q (w 0xe1e123852a8137 0x6fc22b84cb0e65 0x15602a86f48a7b 0x1522bcc07b0db1) (w 0x4ec10740558136 0x1cbc1ca88ec8137 0x7942a5457d8a12 0x77c09d857d0e6a))) (q (q (w 0x19c405e820d041e 0x7408a83fb0af6 0x8cc0d981848afb 0x4bc09981fd03ba) (w 0x159404f82cb03e2 0x152c2a3870f0212 0x1c9c44386b70226 0x4541ff872307f6)) (q (w 0x124428f4547803a 0x152e1e08807047e 0x8dc23d88c10a3d 0x8d4118849102ce) (w 0x15ac04f83c1100e 0x3ac084801d0802 0xd342a345898e4e 0xc9c20988410772)))))) (q (q (q (q (q (w 0x208c01280270612 0xae416587310b12 0x1c3c07581090aca 0xfec39388870962) (w 0x7408a83ff0e46 0x29407488228a8f 0x12322b2c3b70776 0x29c2fc82611212)) (q (w 0xefc1a8812d025e 0x1c44228879029e 0xc9c14a830700f6 0xf5c1ec83db0506) (w 0x1cb4014856507ba 0x1c8c165883b0d6e 0x1c941fd872707fe 0xc8c4338564829f))) (q (q (w 0xc2c1818077064e 0x20ec39682cb029e 0xfec39383ff0e46 0xc9c181414f8e4a) (w 0x15941eb83d90506 0xffc391883b0e5a 0x162639283fb0e4e 0x16242dcc0770615)) (q (w 0x162639283ff0e46 0x123c24884c50e65 0xa5403d81528beb 0xeec1eb83d90506) (w 0x1adc2c480291086 0x1c8c39683fb0e4e 0xc1c41d872507fe 0xf5c1ec8283064e)))) (q (q (q (w 0x20ec01488430776 0xffc39183fb0e4e 0x1cb435b85890e4a 0x12e424887368b13) (w 0x153c2a286050656 0x5bc0cf856d0ade 0x4e2195c6d90f42 0x2484293852d040a)) (q (w 0x1cb424784910e6e 0x7740d845fd8d6e 0x18742be4613830e 0x13bc28d862d0a8a) (w 0x2bc39b8373047e 0x17f430981331242 0x1ccc19581470dea 0xc9c19684150506))) (q (q (w 0x1adc3968309061a 0xae40a787310276 0xffc39182c5059a 0xecc0658029000e) (w 0x1a4c0898589076a 0x424075870f01b6 0x9439283fb0e4e 0x98411840af9076)) (q (w 0x2494096812f030e 0xc24229815302a2 0x43c1dc83db0826 0x4408480a1013e) (w 0x20ec35b80af1086 0x1c8c2c482cd029e 0x1c941fd872707fe 0x8dc454870e815f))))) (q (q (q (q (w 0x124423d851b02de 0xcae39a86b709e2 0x1cdc20b890d0a4d 0x18ac2fd832b100e) (w 0x15b42b7854f0a8a 0x1ccc25587a10346 0x4bc0ab81850996 0x5342258509025a)) (q (w 0x4ec35b872d02a6 0x53c39883f71076 0x1c9c16282cd0572 0x1dc03d805707f6) (w 0x2bc17e857900d6 0x162439283ff0e46 0x1dc0128108815f 0x54e1da8108829f))) (q (q (w 0x17ba195c4910971 0xc9c42043738c42 0xf6414144158e46 0x16261ec83b68afb) (w 0x21e22fec07b060d 0x16b2309c72300ee 0xee230ac5130f8a 0x4cc0ee46bd85ce)) (q (w 0x1cdc24887e08d87 0x1e84255825d0a5a 0xd4399812d025e 0xac1868327065a) (w 0x5bc057872d0612 0xae38787310db2 0x1314264816108d5 0x123c2488733006b)))) (q (q (q (w 0x162c2a485ff08f6 0x1da6396823f0446 0x14ac24782371255 0xdb43b487370a4e) (w 0xa5c17d8283082e 0x1b640b7802b0532 0xb14387873102e2 0x3ac08986930596)) (q (w 0x32c02588430766 0x42408787230e4e 0x7439283ff07f6 0xae405786b70e5a) (w 0x1c9c1fd87248057 0x1ccc247883285f7 0x15bc2a5851f0342 0x161c2a785450c56))) (q (q (w 0x8fc0b783c10b0a 0x79437a454b900e 0x2cc10388490e6a 0x152c10f81df0152) (w 0x1adc396816f047e 0x2a634988070e62 0x1cca02ac0550e49 0x106c248872f02b6)) (q (w 0x15142fd847d08f6 0x1ac18082b900aa 0x23a425b405580ee 0x115c3d084910a3e) (w 0xcc26482b70e66 0x98409681970336 0x1540b38233046e 0x1ff40f48735084a))))))) (q (q (q (q (q (q (w 0x1adc054870f11a6 0x1cc417e804700ae 0xecc1ee83c10596 0xf6c20083a3100e) (w 0x1ec2bc83d70506 0xebc309807700d6 0x1cb418082fb058a 0x15620882f10056)) (q (w 0xa0c15a84550a15 0xee43f8834f084a 0xc0402380af0d6e 0xbc430980770596) (w 0xbec16284170206 0xac17e80550e5a 0xffc392402b803a 0xae015872300ab))) (q (q (w 0xc2c20a834f0c25 0xedc054c7230606 0x74015872507fe 0x56e20a83028167) (w 0xa0a059c0b305f5 0xf5c0ad420786d2 0xffc1fd87230e4e 0xac05987251076)) (q (w 0x67c21c84788167 0x18142b785ff096e 0x162c2a785450a92 0x124411185850b0e) (w 0x15f20adc16f047e 0x6dc29e42b587ae 0x15b42f581a30882 0x56e3d0815a856f)))) (q (q (q (w 0x8dc11f82310e1d 0x1cc424887328603 0x10462478487098a 0x13c421cc3950a25) (w 0xadc0a186f48a7b 0x104428f862b0a9e 0xa5439785f90602 0xd440538283055a)) (q (w 0xefc1eb83d90d26 0xfec3938807021e 0x1b643288725108a 0x1cb42fe806b0c26) (w 0x15c1e08401050a 0x15439183070046 0x159202ac0b30056 0x1c8c39383070046))) (q (q (w 0x15439283ff07f6 0x1b6202ac0b30056 0x2274398892702b6 0x32c05786b70a2e) (w 0x7740d9415b8e1e 0x974255812f120a 0x1cdc293852b0336 0x1cbc2fc873302b6)) (q (w 0xcbc196836b069a 0x184c14c86930646 0x3ac06d8723082a 0x1c941ff856501d2) (w 0x1cb41db83bb014a 0x2cc01580af0d6e 0x15420982fb00aa 0x23ec23b402b803a))))) (q (q (q (q (w 0x2ce080802a80ab 0x10e20adc8c30a3d 0x1cd430e884909de 0x56c316841b0a8a) (w 0x27c18085f50a3e 0xab414a80110e5e 0xae40828309004e 0xb3433882cb0e62)) (q (w 0x201c1e086b70056 0xf5c141841507ee 0x1cb41ff8723058a 0xee441d83dd0d26) (w 0x1c941fd87270166 0x56e48b847a8167 0x1b643d0816f0fc1 0x12442a3821902e2))) (q (q (w 0xc34197832d0e66 0xae441d80af0612 0x9c30982cb0e62 0xb3405980a1018a) (w 0xfec39383ff0e46 0x12aa057c02b0e4a 0xdac293852b0336 0x2bc20a832d0e6e)) (q (w 0x31430980270612 0xb1405980a1075e 0x20ec015872d0596 0xfec39383ff0e46) (w 0x9c05440af8e4a 0x2bc3938565076e 0x20ec39283ff07f6 0x184c18340a98056)))) (q (q (q (w 0xf5c20a802b0142 0x20ec1fd87270152 0x2bc39283ff0e46 0x41c01383048167) (w 0x2cc1df41079086 0x2a41eb8415020e 0x1c8c41d802b0d6e 0x1c941fd872707fe)) (q (w 0xc9c41f402b815e 0x2be03d830a8153 0x42059c32d0605 0x23642ca41078cd2) (w 0x236a10cc2750006 0x141a15bc1e103c6 0xa0a17dc523040a 0x209c0944301866a))) (q (q (w 0x1b741ff86de860b 0x1d3c0698698864f 0x1b7c1fd86e087b3 0x105621684208823) (w 0x183a210c0a10189 0xb2c18145078bc2 0x15161ed852a8a47 0xefa2a3c52b0de1)) (q (w 0x8fc11145498d7a 0x14c43e485128a97 0x10222b2c4f10a9f 0x173431d456d8f96) (w 0x15e629883a70adf 0x862017c02f0191 0xb522bec2bb0582 0x16161dc83b70096)))))) (q (q (q (q (q (w 0x8c2256c2ef0959 0x121411a458b81d6 0x131a2f5c0eb077e 0x218420645f583ae) (w 0xcfc10c45fb8712 0x115c26545ff8686 0xc0619983008c1f 0x19a60ff8205045d)) (q (w 0x11641cd87bd0a29 0x1af61e383aa8d6f 0xc1a3b4c9230369 0x10223dec04b0086) (w 0x16a23e2c3a91032 0xc16185410b22 0x1f2625184868b53 0x1bc2283c5070bbd))) (q (q (w 0x2f433547cf893a 0x1f3e3e786ec8fc3 0x1ee62e287b90811 0x127420683150dd9) (w 0xf1c31c86f10bae 0x1fc6298856d0c6e 0x1fd62f3841f0879 0xf2c11b80ff0d19)) (q (w 0x171a07fc5190a36 0x14c2320c5310c82 0xf542b6481f8c76 0x1ff40ca8180904f) (w 0x1bc4128868c9053 0x151c417c3c70792 0xf1c2b64547878e 0x151e1e085469067)))) (q (q (q (w 0x18ee316862f0c75 0x20ee28c88378a62 0x10222cec59d04e9 0x20f6316862f0bb2) (w 0x10341e383150f9d 0x1f841c447cf8812 0x20fe3f585e10b8e 0x1232420c3950cd5)) (q (w 0x21542f848458832 0x1bb422c843d0a62 0x187415e866a8be3 0xf1c28c862d0c5e) (w 0x654422461d891e 0x10f43d485148c5b 0x1ea637486ed08b2 0x10f2422c0710211))) (q (q (w 0x178431a48019002 0x101440585189093 0x13bc27e86f1078e 0x1234022882890ab) (w 0x43436c482989ce 0x1b5c11f88678d1a 0x18d428f8237045e 0xf1c20285df0bc2)) (q (w 0x1ac19d849d0de2 0x215441484ed0902 0x123c3578401112e 0xc0c186830b04fa) (w 0x6542464635853a 0x9f427e84db095e 0x188c42085149053 0x182e25a860b0c1a))))) (q (q (q (q (w 0x1b8c05986ed08b2 0xa74181830d0c6a 0x1ba424786df0822 0xff43f840b38dc2) (w 0x116418a88008c47 0x1fc62f085c68c6b 0x18ee298863b0a3d 0x89c0f7800b0301)) (q (w 0x12bc1f4852b03fa 0x2156276848d032a 0x1abc42a84190f51 0x20fa42ac27d0dce) (w 0x1b7c41fc3fd0516 0x1ba437080b30dba 0x153432140b38daa 0x2ca43bc531044a))) (q (q (w 0x1abc41a86df1082 0x1bc4277861c8167 0x1edc25a461d89fa 0x1ba437684590f82) (w 0x16d442480fe8f6f 0xa2c17988cb0082 0x1edc19686dd05a6 0x18743718417061a)) (q (w 0xae4374827d091e 0x104437086df08fe 0xdbc1b8836d09de 0x1b7c42084fd0de2) (w 0x3fe2c985828083 0xdc6298820d0c86 0xdc22c1c1150db1 0x1ede33585b5817a)))) (q (q (q (w 0x104441ac6df0daa 0x104424c4ed03be 0x210a43cc0b308fe 0x8fc31d48438d5e) (w 0x1a3427687fd0dae 0x22061e083e106de 0xc9c44088430771 0xee405184ec9103)) (q (w 0x220437883df09fa 0x21e416582d10022 0x123c35780b308fe 0xc1c01183028167) (w 0x22063e5840490f3 0x227643c8885861a 0x19c18582851001 0x116443c830d0676))) (q (q (w 0x1b74145863480cf 0x19e37186ed00ce 0x1b8231ac8790db9 0x2f4429461d8c3a) (w 0x1b74145866b072a 0x20a430e86e306f2 0x1ba437380410822 0xdb427786df0daa)) (q (w 0x1844346404186de 0x18dc31c80db0c56 0xde6378848f0a62 0xbcc1ca80bd10b1) (w 0x1b8c20b830d0cd6 0x1b74193828b06f2 0xedc1dc82b90596 0xdb427e836f0082)))))))) (q (q (q (q (q (w 0x1b7c36a86e909de 0x12d428384048083 0xc3418a863486f3 0x6540c0854706f2) (w 0x19c22c8419091a 0x1ba424786af0dda 0x1b72283c6e3000a 0x1bc41e3889d0c46)) (q (w 0x104444b8507093a 0x9f405986df0082 0x1eda283c6e10dc6 0x1846276854783be) (w 0x1b7c36a850708fe 0x14c2283c4110082 0x188e306861d8c7e 0xa1414585b90db9))) (q (q (w 0x10436f86e910aa 0x21e22dcc5070166 0x20fc36e4635865a 0x1b5437485b90c6a) (w 0x141c37080b30dbe 0x2122283c6df1082 0x141e020850708fe 0x1b9c033862d095d)) (q (w 0x602033c6e9091e 0x16e6273848d045a 0x8dc11f822f0dad 0x18be317881e8c5b) (w 0x13b4240862d0c75 0x7403384a10b72 0xf841eb86f10d1a 0xefc1db892f0782)))) (q (q (q (w 0x1413e848f0d5e 0x141c05980410dbe 0x13b4193854680cf 0x141c033847f0596) (w 0x142436a86df0082 0x19e035864a8083 0x2ce18188790539 0xf1c44b831506f1)) (q (w 0xe7e1cf841686f3 0x1b7422c83790dc6 0xedc20880b30dc2 0xbbc174848f0dd2) (w 0x1bc424f86ed05da 0x1b9c02082830946 0x175c3e740418a12 0xa2c1c185c10c72))) (q (q (w 0x1f8c29843798dba 0x179431385948a0f 0xc4c27b841f04ea 0x17cc25a87c1087a) (w 0x18e42f086050c36 0x11641c185c10b8e 0x1ed425a45478516 0x151c1c183110b8a)) (q (w 0x151e42084590516 0x16562ed884d0709 0x88c2c3c62f0b0d 0x1b7419385468b73) (w 0x128c17680b30de2 0x1b9435686db05d2 0x1b7c374848f08de 0x1f841c244a38dda))))) (q (q (q (q (w 0x1f5431c85c10a8f 0x1bb436f86d5112e 0xc3430545c78dd2 0x10442e386e3082e) (w 0xa0c1a6836706d2 0x1b9c37684590946 0x10419e848f099a 0xd9e36f85090dd2)) (q (w 0xe9c18682b90165 0x18842eb85cf080a 0x151c2e085c50c72 0xde41e386df0daa) (w 0xde636f86e9112e 0xde4251c5830dc5 0xa0c1a686e10822 0xd9c24e849f0de2))) (q (q (w 0x1b9c020833d0a12 0x15f405f838a8083 0xb1c05940bf8bfe 0x16221b3c2830152) (w 0x17543fa43798592 0xc2ff853f08b6 0xe241608343002a 0x17043d182f70706)) (q (w 0x178431c85f30b5a 0xfdc20285df0bae 0x1e9a2a3c3150516 0x15f408a845b0226) (w 0xe241a1833f002a 0x18dc31c86050706 0xbcc31e86210b8a 0x18fc30685b305ee)))) (w 0x45b8516 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(14,1835103),(21,1572959),(23,10330573020586223779857),(26,8892393619499203035336),(32,8966185102140568354862),(42,7505387898412235848170025041674314),(51,932340789974253584),(70,71637488915328902368731308),(77,170435509936150),(84,1026944424327389391),(87,113813011087535),(89,1035942277397692616),(95,17174763416581768987618842497396911723803186028535691016749062),(127,3547447),(131,80273610948632),(167,113810661916807),(169,986404330495197326),(173,1914089222441615402),(178,1035941727305842822),(181,17780452848007417922643620327522975750),(184,8633913992245169733770),(196,9298167940976341516444),(228,120409074057386),(259,1026942225236984008),(265,1950091627960090666),(267,1515693),(268,2028448957264014187361744988487686),(303,76171218835662161023672476),(305,102816753819802),(338,1008859098928046103),(343,1135020363647705166),(345,139102986403949),(346,1026944424931451080),(347,16616688732438838669006218255830958086),(350,206715971444761),(381,1103507267864133821),(384,1085492869623087313),(386,2028448957264014187371642338213922),(403,113261375381550),(405,13577366650333239574576),(408,1044962122311188519),(435,71032878431577794735104200),(440,51680737902614),(441,3449191),(442,8412728729038447321295),(444,1058469622188753101),(446,932325396812218414),(448,1085497268072218825),(451,1139544860908855483),(459,3416435),(463,1013430876666200264),(492,981870486445580315),(500,1139536065151606984),(519,1396172513025081391),(520,119858445148206),(522,128658297348258),(528,14161207430),(529,1058466323049865370),(540,206715971362841),(550,1049464070858932391),(557,286615179381134361488208417224775968540829516978208802),(589,2515288693821595292415957181939756),(593,11677728814),(598,9298226494919463903404),(615,25234841688),(643,3022942),(657,1058466322915647686),(665,14351864145614343323654),(666,1139545411738575036),(667,1860050425496748082),(668,1693485965002539096),(670,1693422187086274585),(673,15089887040847405711394),(674,1139544861244612796),(675,85315250605123499506184511839931206082456947326992418),(676,120410617782426),(677,11585118260681431556122),(678,3547451),(679,7785398360),(681,3514641),(684,3187027),(690,68727195025496),(693,120960977100942),(694,53332622934104),(695,3137883),(696,8633918497494601515146),(697,2482270),(698,3547439),(700,423388948615282762),(702,16617195854583186365523349078393634822),(705,15100919854),(706,8634067138824709456076),(707,2580574),(709,120409141239986),(714,13023824702788267032598),(716,1058448728514674830),(718,15052993570294320398402),(720,2777413),(721,1860085060180271202),(723,3187019),(724,2150128559605563465806571964022790),(730,423386197420032025),(732,423371354281426970),(741,3383643),(742,3416411),(757,8670992152169519997106),(758,72846488503903778604712080),(760,72541969107740045404061742),(762,1085497268139204777),(764,16242229475),(765,29319919509905216216023062),(766,114363102478511),(767,16617195862012035563948733504382124038),(768,11142297321521979711530),(771,23690281048),(775,132505111232617),(776,4949509650462157502672254718631982),(777,105562915332174),(778,22482419800),(782,3473502),(785,3465310),(792,120960977617083),(793,129207784038539),(794,1085491219147604103),(800,2809950),(820,134702725243050),(857,80273610948662),(859,4169428084752600662041),(860,927821796849270862),(862,104576695519584698008944666),(863,981864992377716826),(865,8855301946026721869968),(866,125903880405126),(873,1135006073687965820),(948,96218677321870),(966,8855473062466563088465),(975,8264925050529462878257),(976,864786795631353905),(977,12322934001327489499206),(978,113813011112078),(980,72544035462831874014494766),(981,1400645325454360590),(982,1035951067181686880),(983,126458870415449),(984,131956428636249),(985,3449209),(988,1544788004811014232),(989,3088737),(990,114363102093451),(991,522470889397878864),(992,1693417239149863000),(993,3383390),(994,29319919527921814285729818),(995,28253782104),(996,1139539913509281994),(997,2891870),(998,53332622901328),(1000,2892091),(1001,3481959),(1002,226506979467352),(1003,522479686094930008),(1004,27649802344),(1005,468422743449452566),(1006,6510288982),(1007,1058466873409683663),(1010,102814672461867),(1011,123151745491031),(1012,8855419025868775497821),(1013,3506270),(1014,113813010628679),(1015,12987016787982040104977),(1016,3514711),(1017,14630527071),(1019,111228259737975696124600400),(1020,11142315338119512449038),(1021,193520556818512),(1022,1094477525801844870),(1023,1711436585125765173),(1025,4612194984016065790000),(1026,139104596893867),(1027,995401079087431770),(1028,1139543212648366288),(1029,3121505),(1030,80273610948694),(1031,3514721),(1032,3481935),(1033,3514703),(1034,3449143),(1035,1396172513025056790),(1036,2892123),(1037,2842939),(1038,3416379),(1039,3407966),(1040,1134987379708313724),(1041,105562915291270),(1042,1008886590141939808),(1043,563003286044213277),(1045,3440734),(1046,1139531116141191322),(1047,57128644842754463595454510),(1048,3481903),(1049,563003286044237912),(1050,95663820259374),(1051,3121246),(1052,138546317779030),(1053,563013732344250460),(1054,1715924790651093080),(1056,95663485018158),(1057,986383986308726830),(1058,113809789468811),(1059,3383607),(1061,16980418780),(1062,3449175),(1063,3383639),(1064,3088727),(1067,423364756406321166),(1069,1139536064883155144),(1070,6510288950),(1071,15033114678),(1072,2892119),(1073,3416445),(1074,113811198787734),(1075,11677319196),(1076,8892357580805304344780),(1077,113811266068650),(1078,98967590600790),(1079,14315123807345938333762),(1080,16980418748),(1081,1139516821147631770),(1082,120409073827982),(1083,423370803921633306),(1084,114363102478471),(1085,102814740168794),(1086,1058448728581857446),(1087,102816082477195),(1088,436900847076180048),(1089,1085473625686343855),(1090,941305654743367768),(1091,14698004619),(1092,3383631),(1093,1089990969476702291),(1094,1612350795918393382),(1095,783706608773414958),(1096,842269899086741643),(1097,8892393619499202773160),(1098,3481969),(1099,95664021905454),(1100,9298167939323382202461),(1101,72846304000434794044899464),(1103,1080987070167130256),(1104,13577312602189237444625),(1105,3383659),(1106,24764022872),(1107,3121529),(1109,1040445877024571527),(1111,3449203),(1112,1884275),(1113,70730204169238078947442826),(1116,1666400589322010674),(1118,76171219020309195453202601),(1119,8634062630277010899082),(1123,27649704024),(1124,113256207949902),(1125,129207784136843),(1128,1135037413930401964),(1130,7651246166),(1133,2028404384168011861222355525255174),(1134,25234841716),(1136,1237131),(1137,10335928459),(1141,936862532081139847),(1142,206715770167384),(1144,1711436585595797564),(1145,1058466322848465038),(1146,10335928343),(1148,1139543212648317098),(1150,896313094615187591),(1151,76473265962754263198695580),(1152,1058448728581857422),(1153,1139544862318485724),(1155,9335079442422691348680),(1160,139100838338653),(1162,990912328639144083),(1163,3481963),(1165,139104060407989),(1166,130303873360014),(1167,103915594293390),(1168,1139531663749259406),(1171,8633913992245169840270),(1172,11585073225236054728730),(1174,3416427)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2545963,get4 s2545963 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2545963 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16261c488610809 0x126a2cdc59b04e9 0xcfc2be418f831e 0xe0c22e80170686) (w 0x170421e844305e6 0x178431c85f30b5a 0x10142c485df0bae 0x168413a40178516)) (q (w 0x174a24dc34b067f 0x3bc1df45898bc2 0x17063eb86ec8b43 0x1ba22e3c5f10dd1) (w 0x19c18445c18b82 0x175c202830d063e 0x14c414286370c72 0x173e1e386ed0b8e))) (q (q (w 0x149a2e9c32d0069 0x1ac19d45f187be 0xb4a2f9c0b30616 0x182e2448487009a) (w 0x18b61e385db0811 0x126a2c3c5870441 0xbcc04b845d061e 0x16cc1c48383087a)) (q (w 0x188430685c50bde 0xc3e145863d0c7e 0xfdc3ef83d70dc5 0x149a208c6df0822) (w 0x18be27e849b87ce 0xf041e385270de1 0x1ab436d80170c77 0x1f2c20540178dca)))) (q (q (q (w 0x182c20c85c68f4f 0x1b74145827d0746 0x77c10f47b58dd2 0x1224276858f02ce) (w 0x171c32184190b26 0x1a3436b823f0a62 0xf5c1dc80db01d6 0x126c37887b50dc2)) (q (w 0x1b7c36e828b0082 0xaec05f449b8dd2 0xbcc22e81450582 0x17bc2d9843d0886) (w 0x18fc310860d0b8a 0x182c20c85310c7a 0x1b9435686db0746 0xa2c1ad827d0daa))) (q (q (w 0x16ca05fc6df0dba 0xae417981458c46 0x2fc37083d7076e 0xa2c24d8035061a) (w 0x1b7c37486e70dba 0x15bc1d440bf8082 0x18e446342c18a62 0x21041ebc5310c6e)) (q (w 0x1ba437684590dbe 0x10437380bf0ba6 0xc5420c8016817f 0x110e1d186dd0c16) (w 0x1b542e784190c21 0x1b8c44b86ed0886 0x1ba436f827d017e 0x89c0c0445d8082))))) (q (q (q (q (w 0x121c276804d100a 0xeaa24dc5290912 0x15be06985310ade 0xae436c82470dae) (w 0x10642e382850be6 0xfb41e0868d0936 0x117437885290a4e 0x10435786ed0886)) (q (w 0x225c13e86df0dd2 0x8c2221c0bf0dc6 0xf1c440445d848a 0x110c3738035061a) (w 0x10405f86e3112e 0x4e426785f48937 0x189436c825504a6 0xf0420285df0bc2))) (q (q (w 0x126c37885290a4e 0x1abc2218035061a 0x1b8c44b80410dce 0xa2c2e34443817e) (w 0x133e37486df0937 0x163e27681df1069 0x2ca267c4cf0832 0x1f7c16583c1110a)) (q (w 0x1b8c44b84cf0dba 0x133e22186e1017e 0x175c1db83c10809 0x18dc18786390572) (w 0x1b9436d84190a62 0x225c370835b099a 0xc3e374858f0dbe 0x16342f5854b0dad)))) (q (q (q (w 0x139c06585df0bc2 0xefc202868d02ce 0xf041f0848b090e 0xc3c36e87df0596) (w 0xd418685f10de2 0x225c22186e1099e 0x10437380bf0dc6 0x189c189886e817f)) (q (w 0x13dc20f85e508b6 0x1b6c29885c10b8e 0x1ba414586e50d5a 0xfa4293430f8dda) (w 0x11bc420830e87c3 0xd2187c6dd05b2 0xde4370830f0602 0x13341b383e10de2))) (q (q (w 0x2fc14186df0082 0x173c378430f8dce 0x121c17584190a4e 0x151c36e82c70166) (w 0x1b9435686db0c76 0x1bb416c86df08de 0x126c36e42d98dd2 0xedc20c82eb0166)) (q (w 0xb6437082c9090e 0x1b8216cc6df0dd2 0x121c1db8419002e 0xc9417282eb0dba) (w 0x225c16c8035061a 0x2fc141830f0dc6 0x1ba402084cd0dce 0x10441b340178dbe)))))) (q (q (q (q (q (w 0x2fe373801d064e 0x1ba419781150fed 0xbca16cc30d0dda 0x182416c86dd0516) (w 0x144430f86210b62 0xdb41b78417061a 0x1ba4376845909de 0xb9c172839e85b3)) (q (w 0x1b7c37382d90506 0x5c26d84870572 0xbca16cc041017e 0x1b7414588410c2a) (w 0xb6401a830d065a 0x13bc36f86e90dce 0x5c26d84870572 0x1e8a16cc041017e))) (q (q (w 0x18b4378430f8516 0xb2c14186e109fa 0x16c418786dd058e 0x1b9c3e0861f0c42) (w 0x1012187c2b909de 0x36c2eb868d07aa 0xee417985ad0c72 0xae436e82d30516)) (q (w 0x1b843e3862c864f 0xdbc37883270596 0xc34172828309fa 0x225c18786ed006a) (w 0x121c02682d90dc6 0x5c27784db0912 0x1b7c37480410dce 0xe0a00bc509017e)))) (q (q (q (w 0x49c20a40bf8c82 0x536090814c85b3 0x1092187c4330a09 0x4940f84327824e) (w 0x606091818083e3 0x61a0c1c1230305 0x48c0c241878246 0x5460908150830b)) (q (w 0x140a1b3c42f0899 0x4940f7436d8866 0xde621884aa83df 0x12ba1cfc42f08d9) (w 0x10bc23543e18862 0xdf6038837c8823 0x118a17dc36f05f5 0x10ac27d44158852))) (q (q (w 0xb0e13682c2882f 0xd1a1a5c26f0695 0x9bc1a4434784de 0xa4e13582928693) (w 0x1072148c26b0521 0x47c20f441d823e 0x107e14a889a823f 0x1af2046c4310119)) (q (w 0x1c4443442587ea 0x110e13685a880e3 0x5aa226c7f30ff5 0xfdc2fd411b8236) (w 0x116e136857c82d7 0x17fa231c3f51065 0xfd43e2446b84de 0x126e29f800288db))))) (q (q (q (q (w 0xa255c5410005 0x158c09440038a76 0x133e2b38128895f 0x9d2094c5690251) (w 0x16ac17142758b2e 0xd962df836485c7 0x156a27dc6430a61 0x18841b244fd8c42)) (q (w 0xb8e30682e286cb 0x157a281c5e10ab9 0x164c2b045058b26 0x14ee31385e48a63) (w 0x9d229fc6270b3d 0x186426742758c52 0xe3018002899f 0x16f22a0c5d50aad))) (q (q (w 0x175424d45478baa 0x152e2ea859a8937 0x12aa2a8c5910aa1 0x48400844ab8b22) (w 0x49e09380108243 0x42091c1230021 0x4ac0084125824a 0x155e36380108257)) (q (w 0x422adc6d10021 0x1a2c008455d8d9a 0x158636580108abf 0x4e2008c6490021) (w 0x3409c40098012 0x3e0078138801b 0x47a09cc2710839 0x109c09c411f84e2)))) (q (q (q (w 0x47e213811e8273 0xd9a138c42d064d 0x10cc17d432782ba 0x236176808c85f7) (w 0xd9e1c9838d0a95 0x4821c6c2850605 0x104426543938052 0x10764688199025a)) (q (w 0x109e00680090249 0x15e22b1c5cd103d 0x1240c24567857e 0x2c05285708ad3) (w 0x15f628384b88af3 0xe122c6c37d0611 0x2ca2c7c51310a2 0x129c01a4591858a))) (q (q (w 0xc0c02382d68b27 0x66446845978612 0xde22cdc4c50996 0x8c22cfc52b0336) (w 0x141c25a45a981b2 0x5160a282f48a0f 0x223a2d5c0450309 0x16b6006800f0012)) (q (w 0x15f22d8c2470a59 0xcf41dc457d8922 0x2f42c745b38196 0x8bc07181f08b1f) (w 0x11c428c45bd8466 0x11c643183a709a6 0x11c002829d0611 0x14aa2e0c2d70b7f))))))) (q (q (q (q (q (q (w 0x6541f045c586d6 0x173e243848d0b8f 0x4822e9c0bd0709 0x163c36a45d58042) (w 0x178607583ba8bbf 0xed43de8879111d 0x125424b83048bcb 0x17c6431851a8bdf)) (q (w 0x173a2cfc59f0a4d 0x128426345cf8596 0x17ee102852c8be7 0x1312102c205061d) (w 0x81429645ff88ae 0xa3410c42058a4e 0x16b637385ac8433 0x14b219fc33f0691))) (q (q (w 0xa0a1a4c3c1105e 0x15b21f6c3ed07de 0xaac26243ef912e 0xac42634603855a) (w 0x76426546098992 0x127423d86ea8c1b 0x129c2c24611891e 0x76436c4615893a)) (q (w 0x20ac3d9864b0a72 0x103444b8317061a 0x14e63f5880f112e 0x1bb430cc3150f99) (w 0xd1a29cc8970a72 0x26626a84d30132 0x134e24f82c9090d 0x12d425d82e1031d)))) (q (q (q (w 0xb7423b418f88b2 0x20f428e42dd85c2 0x187e0ff830e85c3 0x1022310c2470465) (w 0x7f40f845958b2a 0x8d4312c2330c47 0x116430384048c4f 0xf0c452818e880b)) (q (w 0x8ca0c7c459080a 0x2941aa40df81be 0x14e425144058776 0x14e605385788947) (w 0xeea2bcc4a70409 0x2c05282d585aa 0x153a314c58506aa 0xbbc2e3462d89de))) (q (q (w 0x1522e3c487091a 0xee41dd833d0572 0x18de24f848680ab 0x1f22202c405076d) (w 0x93c29646398592 0x96c296463b894a 0x96c2d6463d894a 0x18f4346425984b2)) (q (w 0x13222d6c3c10792 0x66c295463d861a 0x190617582828c7f 0x9a2321c4a90a51) (w 0xb1420246498486 0x169413982928d17 0xfc04984ab0886 0xe0c1d383a90032))))) (q (q (q (q (w 0x6540c04273870a 0x21bc2d382c2874f 0xdbc1b587de8587 0x169e1c885d28b4b) (w 0xa4a2e9c27d0d15 0xa4e1c283830032 0xc1a139c34104e5 0xb3c246868b808a)) (q (w 0x18de16386368d5f 0xeec2f2c0a50bc9 0x1fb235ec2cb0fbe 0xcf4052838306fa) (w 0x1b1e16587df0776 0xfc2365c7bb0811 0x4fc21f46cd84f2 0xfbc37146d188be))) (q (q (w 0x1b5e268820c87df 0xefa05fc285017d 0xa423d1c35101da 0x131200dc43f0036) (w 0xc94434429185d2 0x1076174841c8f6b 0x166a0f7c1fd03dd 0x107401a42918522)) (q (w 0x17d623385f4883b 0x81a0f6c1ed0469 0x1394293848705ce 0x1b9c00b804109ba) (w 0x137c40281848083 0x9ca103c2310466 0x10242eb884f0b96 0x175c42786c684e7)))) (q (q (q (w 0x1af418686e3081a 0x128c36e83ef0782 0x1b1e1a783b88d7b 0x1bc41f783d510cd) (w 0xb3c0c046f18dc6 0x16b41a484870912 0x186c28742cf893a 0x14ac12b86d88693)) (q (w 0xfbc1e4868d0782 0x19aa2d6c6f10dc6 0xd042d684ef0bbe 0x16b637086ef0dbe) (w 0x1ae142806b0611 0x16b22bcc27d0af1 0x16b637186df071e 0x16b437188970d79))) (q (q (w 0x3941be45df8dbe 0x1ede18687cc8cd7 0x19ac42182990612 0xf0419e83b90dc6) (w 0x16b425186dd07de 0x175c3f780668f77 0x128c36e86ed0f86 0x5360ab814c80cf)) (q (w 0xa0c23284550996 0xee41be8077069e 0xb1418486e70cd6 0x1b8c18480670606) (w 0x1b742d683ef0782 0x2fc2ef82710946 0x1b8c3db87bb0dbe 0x1bb2033c6e3112e)))))) (q (q (q (q (q (w 0x10f422b84b3098a 0xc34184848f050a 0xdcc206866b08ee 0x207c41585d7125a) (w 0xae4375841b0f86 0x1b8c1db83b90fbe 0x128c36e83ef0782 0x1bbc03386e90b5a)) (q (w 0x15418685e4817f 0x175c4968397081a 0x1bac20d87c3103e 0x16b435e86de80ab) (w 0xf0437180bf00aa 0x1b742d686f107de 0x1bbc03386e90946 0x143400d843c80ab))) (q (q (w 0x21bc29f85590132 0xe3c36d86e50732 0x24b41cb837305ba 0x1bac20d881f1056) (w 0x128c1d186e30bbe 0x1bbc03386e90b5a 0x6e1f7805506c2 0x5c23483291011)) (q (w 0x240c29684e104b2 0x1a341e082cf093a 0x1ac3d440178792 0xc7c29d864b023e) (w 0xa7c0c7886f061a 0x1bb428480410dd2 0x1b6c372846f002e 0x133428b84a30dba)))) (q (q (q (w 0xf0c1e286f10036 0x5e37183ef0dc2 0xb5a020c5930505 0x2cc02085bf04fa) (w 0xec01b80848083 0x117c308846b0062 0xe9405e80c1036e 0xe2426585150642)) (q (w 0xab42a885b70706 0x167413a82850c06 0x10413b829f0b2e 0x103418688ed0dda) (w 0x1fc440787b3125a 0x1fac415881f0aa6 0x142436a86e90dbe 0x1b6c37286e7002e))) (q (q (w 0x1bc425186dd0d5a 0x1b841e183c50036 0x1b8c44b86e307de 0xc613e8378802f) (w 0xb1441685e5076d 0xee284801a806f 0x7ba01bc2ed006d 0xee427680a30452)) (q (w 0x223c14b858c8083 0x179414183bb059a 0x1b9c020834d06a2 0x14ac25186dd006e) (w 0xf0437187b70a4e 0x6c35e82d907de 0xec00b86df0de2 0x5e37188970c5a))))) (q (q (q (q (w 0xe0a00dc3410709 0x116425d40378682 0x1063fe82308077 0x88a02ac7c30fa9) (w 0x160c00b40679036 0x1ae27f852a802f 0x21628482d909d9 0x14a205fc0a706a9)) (q (w 0xf5417041578332 0x7be06983a8831f 0x8a601280a10241 0x8d212cc3950cd9) (w 0x8fc28f427582f6 0xa7e0bf8234852f 0xefa162c39b0ad9 0x7f411a42cf81d6))) (q (q (w 0x3435942dd8466 0x532170c703001e 0x11b20a6c0210356 0x2417043218792) (w 0xd3e22581ae85c3 0x6d21b0c17b0465 0x14aa1bec76902a2 0x2941db43a583fa)) (q (w 0x1ec18443ef8776 0x8ba234c8b3087b 0x38c359447783d6 0xba416944a381ce) (w 0xe82270c48d0912 0xb821cec39d04f2 0x1b40d942e18e06 0x143622981508743)))) (q (q (q (w 0x6ba29dc0270189 0x90417045518292 0x28c11745838486 0x65c26440a38466) (w 0x13741b5830e8b1b 0x165e42d83b88b27 0x224a2d6c1ff03e1 0x9822dbc12d038a)) (q (w 0x27c09245bf83fa 0xeec1b486408bbf 0x184615585e5877e 0x6d2316c1790c4d) (w 0x7c2320c1230242 0x192e11982350482 0xe9e24683a7090d 0x18461858611060d))) (q (q (w 0x14ac29482ef07e1 0x1a36175833a8cd7 0x67a356c39709ad 0x79410546bd8aea) (w 0x19260e986488db7 0x1e6236ec19b07c1 0x28408446e1863e 0xda41dd46e581ca)) (q (w 0x146a373c5a106aa 0xda41aa46e9914e 0x1bb60a187728dd7 0xc22378c3511019) (w 0x166e194859b055a 0x9e41ef85c50b2d 0x165e186860e87bf 0x8ee0f0823b043d)))))))) (q (q (q (q (q (q (q (w 0xa722e2c0771155 0x45401542ad855a 0x14446d402b803a 0xba4246404f809e) (w 0xa2c17b40518912 0x15ce2b981a48c1f 0x1bfa3d4c14310ad 0xf5420446ed8dda)) (q (w 0x128625084888f6f 0x8ca3ddc31505e9 0x1b7411947c181d6 0x13ea36ec0510912) (w 0x73439a42138426 0x242ad47c58cc6 0x223e3c787001a 0x6ba3e4c1c70386))) (q (q (w 0x3400481230242 0x6bc02185d48f97 0xd0423640438362 0xf2c296870c88db) (w 0x39c11945d58782 0x1f5605180428f9f 0x8ca3e5c00f0f95 0xda41ab47d58faa)) (q (w 0xdbc18743578762 0x14423ebc52d0a52 0x3c41146e98dd2 0x1f863968009001a) (w 0x23423f1c0751045 0xbb626384cb05da 0x144a3f6c06f0fc5 0x39c41145138d96)))) (q (q (q (w 0x29c1df46cb81c6 0x1cbc14587248fe7 0x1fde100822e8feb 0x1fee0af8159035d) (w 0xd4a400c24f0b79 0x14d4187435386d2 0x18fe31f85268a6b 0x206e0da817502e1)) (q (w 0x8ca414c4a90b6d 0x1fda416c173123e 0x14d41b647f783f6 0xc5c18f874886db) (w 0xf1c1e486aa8a6b 0x20ce1cd8666905f 0x132a41ac39b0cf1 0xc7c35b483d8602))) (q (q (w 0x1c541e486908d6f 0x210644482f4907f 0x8ca421c49d098d 0x7c411848498206) (w 0x214e2ef810890a3 0x1db2428c26310a1 0x2156417869b07aa 0x6a157c2af0e95)) (q (w 0xbbc1bc47b98f72 0x14ac294817b05df 0x21660bd84e090af 0x1152433c17b0919) (w 0x1cca434c50904e2 0x215444c48818632 0x14a4177852a910b 0x6bc0bd82ec85df))))) (q (q (q (q (w 0x13b41d88352910f 0xec60a581b286a7 0x223e00f80250365 0xbac1f4885b07e1) (w 0x12821f6c36f07da 0x9f419c44a182ea 0x6cc0228186912f 0x57c0ac812d0ff6)) (q (w 0x12de22c84b682bf 0x240a3fdc24704d1 0x14b22fdc49d0bf6 0x5121f6c52907da) (w 0x98a0a2c3fd057e 0x127429448998ad2 0x227615f83aa9137 0x141a452c0e10771))) (q (q (w 0xe542c745078922 0x229e16583068b1f 0xe7a454c1150dfd 0xe3c3f342b18562) (w 0x1f763ee8750873f 0x1f723f3c4c91101 0xe443bc439f873e 0x1140d747dd8d0a)) (q (w 0x5740d948818366 0x9dc2cd48ad82c2 0x9dc16b87a48b37 0x224603788909167) (w 0x22d607181e90461 0x22de09080e30211 0x22de45b80e70211 0x22ee1e083b91109)))) (q (q (q (w 0x23060eb81d305c1 0x230e0d081670915 0x232280c5010505 0x2941ab408d8332) (w 0x12b621884ac86af 0x109a286c0290a19 0xfec00d4427801e 0x20a609a88288037)) (q (w 0xb0a19fc26f067d 0xa041ef426d84da 0xf7e13b85908587 0x169a139c3f504e5) (w 0xfec01b43f787ee 0xfe61fc87ba806f 0x18b22c8c1350b6d 0xff42b345a78016))) (q (q (w 0x16de03d84688acf 0x17e2316c19506f1 0x187a3ddc45109ce 0xecc16b461f89be) (w 0xf041dc48c58096 0x23361658610918f 0x1bfa467c21704d1 0x44408a864d063e)) (q (w 0x1d3418b866491a3 0x191c18b869691a7 0x23660ca818691af 0x17f40d88483009a) (w 0x220446c48db80f6 0xa2c22048d9835e 0x47e2f4811e91bf 0x23962178431098d)))))) (q (q (q (q (q (w 0x59214ec8b30539 0x44c3284165809a 0x23a6024804291cf 0x1224243804d0301) (w 0x17e02f80888303 0x1d0a044c28908d5 0x23aa235c6590632 0x1441f048ed80f2)) (q (w 0x3c32043e18912 0x71c3e4800d11df 0xb3430848f78386 0x1d8400d875091f7) (w 0xafc1d649058ef2 0x242e08a87789213 0x1f5241cc8390eb9 0xc9c184490d82f6))) (q (q (w 0x9043e5490f8366 0x27411849138486 0x15a62b48230813b 0x190a48cc49d0b61) (w 0x1e22321c4a906da 0x1f1a3c4c78709e2 0x34007882109e2 0x49a3c4c7890012)) (q (w 0x10b4004800d001e 0x248e0b3822e9043 0x23f603c88fd0615 0x1442492c2590df5) (w 0x1fcc118492b88b2 0xb442d047f381da 0xc1627c83048b43 0xbbc3eb8031061d)))) (q (q (q (w 0xc3e18f87be8063 0x24be01881990fad 0x24c61f081990911 0x231a499c2b9077d) (w 0x20dc47848c7867a 0x102440588f0906f 0x23c60e385509017 0x2f43ed493582f6)) (q (w 0x79410647db872a 0x24e61258230926f 0x1582487c07b121d 0x1e04007800d0012) (w 0x3c00481228f03 0x3400486b89277 0x8ba49ec745001e 0x91c294493f848e))) (q (q (w 0x1de416286849283 0x2441242c5803a 0x6c24a1c00d001e 0x25160028021030e) (w 0x250a008c00d0021 0x242ab49438ee2 0x155e3be800d001e 0x13ea3e3c00f0f8d)) (q (w 0x1d40da46bd8d7a 0x25263f88904928f 0x15f23d0c7a10e65 0x19c1d5494b8632) (w 0x253627e85da80cf 0x152a4a7c1470365 0x66c3ea4951879a 0x25561cf851492a7))))) (q (q (q (q (w 0x255e1e883cd0b39 0x25424acc2d10919 0x20e4288495187a2 0x257615f874e92b7) (w 0x20324afc2cb07dd 0xe7c2b647bd8f7a 0x258e165887892c3 0x21b231ac2cb0c69)) (q (w 0x17f24b2c1cb038a 0x16da4b3c2b9061a 0x6d41be80050052 0x2d4065810892d3) (w 0x741cf87cc92d7 0xc3a4b7c75112db 0x1e9a187c751073e 0x743a8831f07aa))) (q (q (w 0x25ce086869892e3 0x13224bac9710eb5 0xc5c3ad873f11b6 0xf543d38971061a) (w 0x743a886550d32 0x236e08a8111021a 0x220a4b8c10d0e49 0x25d24bbc1fd03f6)) (q (w 0x44432a88db039e 0x25c434c8725022a 0x25c6233884291b7 0x7ba10ec21d06e1) (w 0x35443b49758792 0x1d4400e896092f3 0x14ac277830e92c3 0x8f611e84ae861f)))) (q (q (q (w 0x1a363d2868d060d 0x195400e8253061d 0x195418f87a692f7 0x743a8897b0782) (w 0x7340e181c710da 0x1d7c08a81cf0eb6 0x14aa4bdc72511b6 0x210c0af497d8406)) (q (w 0xc3c3ad415f82c6 0x25f4134415f82be 0xc344b7430f84a6 0x240c46c815d0996) (w 0x57646d875f0a4e 0x13bc290863d0f7d 0x1d4400e839f02ba 0x1c94187825510da))) (q (q (w 0x1bc20aec8db0ebe 0x15440d7850b028e 0xba41bc82d10906 0xeec1dc85930a4e) (w 0xb4643680cb07b2 0x23542f1854d1251 0x19dc1cf86b70fde 0x1d4400e81110caa)) (q (w 0x95c11b86fb05a2 0x1c440ae875b04aa 0x236c3af897b061e 0x57c10a415d8e4a) (w 0x57413481110caa 0x236c3af801d061e 0x1c9408a897b0e4a 0x5741e0896082bb))))))) (q (q (q (q (q (q (w 0x57e08a872482bb 0xf243d3415d82ba 0x3a4319861084af 0x1d5a168c2cb074e) (w 0x76432a430f8a12 0xe9e09e820a86f3 0x43434c839f104d 0x1d7c3928751003a)) (q (w 0x84e0b7821287b3 0xadc255811f0da1 0x4541ec411f83c6 0x210c3ad43d98e4a) (w 0x126c0b689788a43 0x13642798097068e 0x151c40f839709aa 0x11ec1f282b28a8f))) (q (q (w 0xfe06a803f0e9e 0x47c0dc81110ca9 0x1aec3a98739002a 0x67c0d2820f0072) (w 0x148206ac1430446 0x11040db845708b2 0x83c00a80190346 0x3540b68169023e)) (q (w 0x1aec3a987390eb2 0x15c4b540198286 0x88c0d2820f01ab 0x79400c411f82de) (w 0x3fc1b9811f081e 0x13ec415881d0aea 0xc3c00cc143103e 0x4e427a84d4823f)))) (q (q (q (w 0x25ca159c5e70252 0x504159849b019a 0xe9c0b681690db6 0x7944948213043e) (w 0xe5c07f811f0eba 0x6440f84fb103a 0x1c4435d87530e72 0xf640ae86df0df6)) (q (w 0x67a00cc725003a 0x70208fc18d02d2 0x133c15b857700b2 0x544aa845908be) (w 0x1aec3a98739041e 0x6940cf81e10286 0x50c08f87b30436 0x20ac2ba80ff0416))) (q (q (w 0x1c440a1801d09f6 0x57436f86fb0032 0x13ec07f86da802b 0x67e15e80c2823f) (w 0x7400a811f11a9 0x1a6208fc7110df6 0xaf201fc0cf007e 0x17a4061854303f2)) (q (w 0xacc2a085470272 0x35404981a1031a 0xe5c35d87530e72 0x1ecc27d8575103e) (w 0x8740f288771056 0x30e0f2887708de 0x155425781f9033d 0x1fe40018533031a))))) (q (q (q (q (w 0x1ce449b80d50126 0x3fc2ba86bb0ea6 0xfc41587b309f6 0x8dc43b80c30eb2) (w 0x1d740f2881f125a 0x17a427a8542807f 0x151c04b813909ae 0xdc440f83970566)) (q (w 0x5b40b482b30936 0x1d740f2803f02de 0x47c0a0813d061e 0x1d4c39c881f072e) (w 0x1b7c37d87110d76 0x1d4400e83d902ba 0x132200ac0150032 0x2941a94019893a))) (q (q (w 0x45400a401d89da 0x66424540158e4a 0x804294403f8322 0x118c37e40938406) (w 0x92412682e08187 0x47e0b982ec81ab 0x98206fc17901bd 0x57611882350326)) (q (w 0xe2a0b4c0790365 0xec20cfc26b04de 0x1e40da41c180f2 0x194c18a866083c3) (w 0xc5c3a041f98a6a 0x102420683c70403 0x30e061870c8437 0x8ba10ec00d1275)))) (q (q (q (w 0x1e1c3e3426b8ad2 0x19941e3865684df 0xf4c1e7859c8567 0x10ac214850e857b) (w 0x24007801086a7 0x8463d582108023 0x8c21d3c14311bd 0x3c2af43b183d6)) (q (w 0x15721ecc00d0012 0x3e0068009001e 0xf96263819b05d9 0x2261c280890711) (w 0x872214c3c90d25 0x190a215c1610322 0x94c41044cf84aa 0x94c17744d784aa))) (q (q (w 0x4cc0ed44f58266 0x18432a4521825e 0x15060e982688a6b 0x3a2a3c49d0be9) (w 0xe6c322400f8f06 0x102420588c9062e 0x157610e893e8aab 0x1a1a008c65b0021)) (q (w 0xe6c337455f8736 0x1a5c1ea874c8ad3 0x10241e388d28aef 0xf1c2af459d881a) (w 0x1ec22cec59d0aaa 0x8ca2f4c8c9062a 0x4cc267461181b2 0x60624e8180899f)))))) (q (q (q (q (q (w 0xacc3b688350435 0x198a10dc5550b3a 0x2102159c74b062e 0x15022cec5d7062e) (w 0x55c177425584aa 0x150641f871282af 0x75c31ec46705d9 0x6640ed4653825a)) (q (w 0x19de22c88a083b7 0xf6235dc1230919 0x6241df43d98d42 0x171c20241898776) (w 0x235a164c27d0592 0x20ca2e3c8d307aa 0x2312368c55f07aa 0x6743d046f185ce))) (q (q (w 0xffe1ff860e8e23 0x272307c3f512e9 0x2394449409d813e 0x190e09986428e27) (w 0x1ee208ec11d056d 0xfec04442b787ea 0xfd61fe889c8113 0xbd2164c4d30591)) (q (w 0x11c37343fb862e 0x1d0613c889687fb 0xd541b4827d05a9 0xf2432342d5917e) (w 0x109c2ae47a18cae 0xc8606983208abb 0x216c29585790a01 0x12443ba4501826e)))) (q (q (q (w 0xff600583fc8a57 0x11c62e6839708e1 0x20da22ec0e108b9 0x1eae3bc877b110a) (w 0x1ee6121824104dd 0x1ce23e3c31907fd 0x34c3b2419f833e 0x157c3bd47658d46)) (q (w 0x1e7e3cf87768ff3 0xc1a41fc8330d39 0xe3c4a148418352 0x48c1f0489390da) (w 0x22761cd8670912f 0x1652450c3c9056d 0xefc1dd833d0782 0x23160be89588b2b))) (q (q (w 0x1c8a214c4290e4d 0x236639887271212 0x190a345c04d0d15 0x236e0c088f90326) (w 0x237e47c81930301 0x242614082790839 0xe9249dc48f0e25 0x1fd439143a583fe)) (q (w 0x25563da83028feb 0x88a4acc2cb0d75 0x80432b47d18fa2 0xb2c2f285228403) (w 0x195e07488448bcb 0x8d24b0c07b0c81 0x3bc373496b82f2 0x39436346e78016))))) (q (q (q (q (w 0x107421782908d8f 0x10bc21884c4883b 0x49c095889692df 0x61c096850c912f) (w 0x5e41be497382e2 0x25e603b810892eb 0x25ee0bd89311201 0xfd23e1c02b0f85)) (q (w 0xac2b1497d8ac6 0x34c11f80668ac7 0x1674205497f8056 0x1676015831700c2) (w 0x15ce01581430ae5 0xac3a1897d0ee9 0x260641a856c92fb 0x1e9a4c1c13f041d))) (q (q (w 0x14ac3bb47a78056 0xac1b886f48a57 0xac4c08760930b 0x261e24e86089303) (w 0x15b2366c2770d99 0x5cc213456d8056 0x4b431e498983d6 0x10606f80408c7b)) (q (w 0x262611989890461 0x8ba4c5c7fd0ae1 0x1043fe80dd0246 0x14ac3bd404181be) (w 0x37e0bc812281bb 0x175a415c02b1055 0xac160498d8f86 0x144e01585128583)))) (q (q (q (w 0x10321c1c02b0705 0xac204440d8056 0x1fbe01587ee8813 0xea21d5c02b0755) (w 0xac20543a98056 0x101e01584068817 0xe2a1c4c02b0711 0xac1c2438b8056)) (q (w 0xeb601583ac870b 0xbda17ac02b05e9 0xac17942f78056 0xbe601582f885e7) (w 0xdc22b2c02b0ac9 0xac2da43718056 0x153e015854e8b6b 0x207a27dc02b09f5))) (q (q (w 0xac3f5481f8056 0x1876015861c8fd7 0x21da2c7c02b0b1d 0xac00b48778056) (w 0xa4e0158292802f 0x1f320c7c02b031d 0xac2b747cd8056 0x7be01581ee8adf)) (q (w 0x1efa283c02b0a0d 0xac35b47bf8056 0x20ee015883a8d6f 0x161a41bc02b106d) (w 0xac03345878056 0x252e015894a80cf 0x15f2109c02b0425 0xac12b457d8056))))))))) (q (q (q (q (q (q (q (q (w 0x1af601586bc84af 0x16e23d4c02b0f51 0xac2aa45b98056 0x15601580548aab) (w 0xfea3d5c02b0f55 0xac3db43fb8056 0x86e015821a8f6f 0x209a1ebc02b07ad)) (q (w 0xac0cf48278056 0x11c60158470833f 0x2362405c02b1015 0xac30c48d98056) (w 0xae01585948c33 0x25fa2cac7f10711 0x50c108497f8796 0x19e06980668423))) (q (q (w 0x5460d8802102a1 0xcce19984bd0c15 0x163225ec39b0d09 0x39c14f458d8952) (w 0x263e431881e853f 0x1da2474c00b11d1 0x5bc43b499182f6 0x206640c83aa9327)) (q (w 0x22fa4cac0bd0de9 0x324cbc0ed0142 0x26660bc882d0ed2 0x22da4cdc1030b31) (w 0x104c18448b78296 0xb061a082c0933b 0xd524cfc3410759 0xb9c16943558dca)))) (q (q (q (w 0x3400488ee9343 0xb5c42081848013 0x592006c1910d16 0x60c0c3800500e6) (w 0x1a2e3fb85bc82cb 0x188a0a8c151035d 0x4bc0ee47f7813e 0x61402686e69083)) (q (w 0x23be4ca86708dcf 0x60a4cac1cb0011 0x216c36341838dce 0x238442242838506) (w 0x1b9e24e83ec8d8f 0x121e24382e50c15 0x12ec305c7c30c09 0x268e3f8838a8977))) (q (q (w 0xea24c7c98f0a35 0x1ab440f43a98782 0x2696408861c8d5b 0x154422385f310d9) (w 0x111e0bd8965035e 0x8ca0adc15b0c39 0xf1c20445f3848a 0x26a623384ca934f)) (q (w 0x238e0c285ab11c5 0x5cc12181c30fa9 0x26b6011829a9357 0x26be120824310d9) (w 0x263a4d8c9170c39 0x66448649b38922 0x3fc27d49b58336 0x26e605381f0936f))))) (q (q (q (q (w 0x1f5a4ddc31f0815 0x82a4dec68b032a 0xf241d549bf936e 0x270e0a581e09383) (w 0x10f24e2c2470b15 0xc7c4b649c78676 0x1d4408886551393 0x7fc01849cb822a)) (q (w 0x272c39249cd85de 0x132c17f84549397 0x119c0a482ff8366 0x324b2c86d12ca) (w 0x23e24e7c1b30982 0x24c3eb49d182f6 0x1f342cb83d68127 0x274e3a8839f0b2f))) (q (q (w 0x15142c282030b25 0xafc3a789d307b6 0x1cfc30e891708f6 0x1f540b389d10eb2) (w 0x9a404984a7091e 0x273a2c9c247039e 0x1ec05780eb08a6 0x98c10183870de2)) (q (w 0x133c4e8859312ca 0x9a404984a70faa 0x1c942858247039e 0x164e00a89cb0eb6) (w 0xfa41f384651079 0x115415589ac87cf 0x119c0a489a90366 0x119645a880c8557)))) (q (q (q (w 0x12fc3ea82370dd1 0x272c3ad801508ae 0xecc48a46e9891e 0x20341698275014a) (w 0x8431982fd03fa 0x1304480887d0faa 0x5ec2448051091a 0x1d6c0e78724814b)) (q (w 0x294265480d9396 0x20342a8886d0dd2 0x54250817b0912 0xbb2052c9cb0eb6) (w 0x1c92374c4c712a6 0x1f542a8883d935e 0x1f6245ac015101a 0xbb422b87d98f86))) (q (q (w 0x29445a8173101a 0x272c3ad80151072 0x29628585930ebe 0x4bc406883d0fa9) (w 0x272c3ad85f9088e 0x54052827102f6 0x104c2f586cc814b 0x111e24e875507da)) (q (w 0x111c2c9c4450989 0x7fc49c835701f6 0x91c2d889410fae 0x9c400a849d0e4a) (w 0xd5e2fc89cb0eb6 0x146411785a30c55 0x111e20c848f0902 0x17e44e585930eb5)))))) (q (q (q (q (q (w 0x1f0408a88848a33 0x120441c8447021a 0xd5c3af82710eba 0xe7c3df4447802a) (w 0x6dc46145938ea2 0xbd422b82b9098e 0x186c2ba88130a22 0x1843e184fb0fd6)) (q (w 0xcb419b873f0caa 0xc3441c8593061a 0x29436f84470a32 0xd5c13889cb0eb6) (w 0x123c41c898e888f 0x111c11b89af0bea 0x17e44e5875b002a 0x1f321abc3570ebe))) (q (q (w 0xd5c3924447861a 0x1d6c19b839e86af 0xcdc3a887cd1396 0x146618689cb0eb6) (w 0x38411880bf0779 0xf543a78699048a 0x1d043d383c1078e 0x105205fc30d0ea2)) (q (w 0x15cc0d085110376 0x17dc24681671072 0xaec15f854b0eb2 0x104c1ad85e10e9e) (w 0x1d4c3af80bf0602 0x186c3ad87550e72 0xae427d85750f86 0x18417b82a305ea)))) (q (q (q (w 0xc343f588130caa 0x25743ac40bf8e7e 0xcd420986e70bc2 0xe7c15c873f0eaa) (w 0xbd43ad80bf048e 0x1fac409865500c2 0x1d5a05fc73f061a 0x15cc0d280e18662)) (q (w 0x1d64246833302ce 0x104c2f0874f057e 0xae439f865500c2 0x1f3405f87248547) (w 0xbdc14282a30ea2 0x146432a806105ea 0x13ec3f585751026 0x1d6c37d80150e7e))) (q (q (w 0xd5c05286df1396 0xcb41cf40bf861a 0xcb43a8830d0f9a 0x2fe4e5875b017e) (w 0x684392806106f1 0x23e400c8167036e 0x1b7c1ab89cb0eb6 0x14d40d042a3814a)) (q (w 0x256a15dc1b703b2 0xcce265833188ae 0x15d43e1861b0576 0x20e43ec433589f6) (w 0xcd4392437988ae 0xa8c4e5875b02ce 0x29436f84fb0aea 0x38219ac0bf0e7e))))) (q (q (q (q (w 0xbe414281a30f52 0x384306853481c3 0x1c9419884cb036e 0xa8c19a848d0572) (w 0x1fac30d85751026 0x1d6c37d87c309f6 0x1cfc05f83571396 0x1d3a070c0a50dbe)) (q (w 0x79c45c83450f82 0x68c09e81410236 0x26bc0b3806103e6 0x75c15d865510da) (w 0x540db81d303b2 0x1d6c37d87390ea6 0x13ec2ba875d1396 0x29436f882b115e))) (q (q (w 0x272c3ad875f0666 0x1f0c30d8759017e 0x8520d1c73f01c2 0x1fec34581631132) (w 0x76612384cf0996 0x3ac1e083f50e9d 0x19a431083870196 0x75c15d886d02ce)) (q (w 0x540d184cf03b2 0x1d6405f89cb0eb6 0x1fac2c484fb0aea 0x29436f873f01c2) (w 0x28c3de40e18e4a 0x21e42d582330347 0x1c940eb89af060e 0x38405280150522)))) (q (q (q (w 0x1d6c26584c50332 0x79e23780bf1396 0x53622a814d0611 0x140400681a30c41) (w 0x142c0a682950532 0xd5c0eb824710da 0x129c00a84cb0332 0x1c944e5875b098a)) (q (w 0x2fc070846f03ce 0x53414c84648347 0x75c43686af0a16 0x20e428d8725046e) (w 0x20243e1875f0c56 0xd5c00a81a30eb2 0x13140cc848f01c2 0x2fc4e5875b0996))) (q (q (w 0x7620a6c37901c3 0x54264814d093a 0x2fc05289cb0eb6 0x13bc4a08838814b) (w 0x5405284bf0fb2 0x272c3ad80e108ae 0x24442a740a58e4a 0x1d441cf80bf8ada)) (q (w 0x38600a8247022a 0x56a0a6c21704a9 0x38439241a3857e 0x1a6430387b681c3) (w 0x4540868751073e 0x77c491857283b3 0x79e0a188150416 0x115c07081d90ebd))))))) (q (q (q (q (q (q (w 0x50c35e41d98e4a 0x8bc0b388d5042f 0x74c4d7886d03d6 0x29426686fb03ae) (w 0x6dc00a89cb0eb6 0x292148c80d0dbe 0xa443924295861e 0x1bec0a189be8523)) (q (w 0x117434c42a383be 0x1e9c1e383d50e9e 0x1d7c39284cb061a 0x544e5875b01c2) (w 0x1d4215dc29103b2 0xa5415182bb02be 0x47e08f86e882bf 0x1ff214ac0e30085))) (q (q (w 0x8414a82751122 0x47c0bd81af0362 0x1d6c05280e103b2 0x57c36f82911396) (w 0x9243e540a5802a 0x222c46c40e1849a 0x57e08a86f4823f 0x76605982e70b81)) (q (w 0xb6401a847f0165 0x15b437f40b3885a 0xa460af885f0782 0x166413a80250bbd) (w 0xaee24185ec8547 0x120c103808d111d 0xa2c37c83090616 0x10242eb884f0712)))) (q (q (q (w 0x1c1429483870782 0x188405a850909be 0x45437f8391004e 0x8c405285df003e) (w 0x55a103c66d048e 0x55e09988e312ee 0x55c151849d0a41 0x7c42d687fb0a52)) (q (w 0x27c310820710a2 0x15b20abc2470462 0xc3e37e82078792 0x44408288e102ad) (w 0x22fc4bb89c682af 0xcc62a4813311c6 0xb2c36a859d0df1 0xfcc13c83310546))) (q (q (w 0xefc2a486310572 0xadc1c286fd067a 0x27c0f8853b014a 0x4443268105016a) (w 0x1edc2eb88e1109e 0x1bfc1ea866d0736 0x1c34086868f022a 0x202a13cc70b02ae)) (q (w 0xf5413c8231046e 0x45437f866d0736 0x1c34385810d0d1e 0x1fdc119427982ae) (w 0x1c1a13cc279046a 0x13e424784890bde 0x8dc28e851f09ee 0x1c0411a823309ce))))) (q (q (q (q (w 0xc1215bc6b10dee 0x125c24a850f06b6 0x18c423d843707e6 0x1c0438382d708fa) (w 0xae438686b10dee 0x4a427c8438860b 0x22402982e30932 0x10941a180d10936)) (q (w 0x59c18282cb0dfa 0xc3417282b9056e 0xa1437c83090616 0xa2c144802f067a) (w 0x1c141c28389051e 0x238413c85090df6 0x172c45188630f66 0x17642ed8505109e))) (q (q (w 0x1edc2f185d70bba 0x1c040ab870d07aa 0x41405a86b10dee 0x43434781110c9a) (w 0x19b408a86ff0736 0x55e1cd84088113 0x19b413cc39b0ad9 0x1bd2144c1150dfe)) (q (w 0xade25188650112 0xb8e26188ad03b9 0x72c08c80d51311 0x2a206ac70302be) (w 0x200c37f870d0c5e 0x249406a87090d6e 0xb8c43487050a16 0xa8c0448707011a)))) (q (q (q (w 0x6dc33688650e06 0x22603d808b0c9a 0xe4420688610035 0xa242ea868e81ab) (w 0x1bf437a810d04ca 0x2240b888f30906 0x23b40f0830b0322 0x21940a78027111e)) (q (w 0xac2044c00500f6 0xa2622a84c3115a 0x14078810d0de9 0x1ec2cc8089000e) (w 0x137427482088547 0x227c1db83550162 0x4543e482670d1a 0x22c37a81cf04ca))) (q (q (w 0xa8c16580db114e 0x22400387030366 0xe1c49840b180f6 0x227c33487bb07e2) (w 0x160c0e787c9045e 0x444078817b1202 0x14381810d022a 0x102a104c147000e)) (q (w 0x32c37f83c91032 0xc2c37e830d0572 0x22406c868f11e6 0x1ec0588029087a) (w 0x25ec273822e84cf 0x4cc31d891f0b7a 0x99c209832d03ba 0x51c0bd89010116)))))) (q (q (q (q (q (w 0x23cc18582c70412 0x2240588029087a 0xe6c3e6420980f6 0xa8e37f82678cda) (w 0xc3410480f1021e 0x2c4014843d11e6 0x1ec0448007000a 0x3c61ea87a68163)) (q (w 0xb844a2808d1235 0x140b881471242 0x8260af86fe828f 0x51c170c70d01e2) (w 0xecc18680db0d1e 0xa4185843d08d2 0x1ec044800502e2 0xfb417041478162))) (q (q (w 0x22cc381830d011a 0x1ec0d980d90d1e 0x16dc01481e10456 0x51c058800501d6) (w 0x107438442e18112 0x174448b847b0922 0x14b42ea83ab0e1a 0xc1c0ec82e90572)) (q (w 0x59c11582e1001a 0xa6401481e10366 0x1bf42db88b30d1e 0x1c1c0a380eb01b2) (w 0x1404480cb0162 0x114c0da400d80f6 0x25ca044c07b06fa 0xc241838089009a)))) (q (q (q (w 0x14ec42240b180f6 0x2244b9800b0092 0x12600682b700f6 0x1acc16b82910ad5) (w 0x51c02586c6828f 0x2c4024830b05ca 0x12600682b700f6 0x19b40ee80d51151)) (q (w 0x1da443280b50116 0xc3405285090e16 0x130448e88f30dfa 0x6d41be84510912) (w 0x1ec044886b087a 0x22a20a3c00d0092 0x22c2eb81dd089a 0x51c06583ad0b96))) (q (q (w 0x1bf448e84c10682 0x29424482b9061a 0xc2c21e88f30e16 0x1da4044850908a2) (w 0x1ec435837d036a 0xa8a044c049001a 0x27020a3c30d02be 0x112415641e181a6)) (q (w 0x269c384870d1012 0x1a3c085864d063e 0x213c2e685d703c2 0x2941c487cd0b86) (w 0xa1437980b510ba 0x8dc47f42918dfa 0xf244bf80670e1a 0x19e37f86fd0d1e))))) (q (q (q (q (w 0x19c06b829110c9 0x59c15b86f30dfe 0xc24006817d0d66 0x120c16382b9114e) (w 0x22403d8147060e 0x1faa006c15f0092 0xd4445f40498b2a 0x22618b826680cf)) (q (w 0x3437c815f0dfe 0x193408886f4801b 0xc5c3e6400d801a 0x20ea0a3c39b01af) (w 0x1484134415f89e2 0xa464d8847c84cf 0xa7e14f817f0c49 0x1ca2151c5b50cf5))) (q (q (w 0x158c1d542ad821a 0xba42d882ad110a 0x32c02586f105ae 0x11ea025c7610572) (w 0x18ac48b851f0fca 0xab444287c30c3a 0x16c401a877b0a56 0x9dc17382e505d2)) (q (w 0x142415c877105ae 0xa8a156c04b0eea 0xab4026823503be 0x1ca43a886ff0096) (w 0x8c417d83b88097 0x12b2026c4df09ba 0x56a156c19b0a4a 0x654402871301ba)))) (q (q (q (w 0x142409681670322 0xae426f87c10eea 0x12e025858b0096 0x14a40adc4ef0a21) (w 0x245c23d82b781ba 0x1eb43e1861d0c36 0x6440ca87130eee 0x142409681670326)) (q (w 0xadc25b42e18eea 0x14243b987770f5a 0x1b8c0b78216856f 0x6dc0cc82b70b22) (w 0x1f0c30d86050dfe 0x85e3ba85090ee6 0x50c15bc2a5041d 0x3fc10b81510dc6))) (q (q (w 0xb8437f812d09f6 0x14243b987150572 0xe408e42e38ea2 0x1af42dc828f037a) (w 0x50c2b98213111a 0x1c4c371877702de 0x8dc0cb819b02a2 0xb8441582e306e6)) (q (w 0x1cec0c5812d0e2a 0x1d4437f82b90ede 0xe63ba85090ee6 0xe402582430e51) (w 0x29c45d88368073 0x8dc3bc82350c46 0x3ac3d5404b8ef6 0x934127804b8096)))))))) (q (q (q (q (q (q (q (w 0x6f60c982370072 0x1bfc147c1e50545 0x6f438a82e38ea2 0x1d420dec0390ef2) (w 0xb9e38a828f851e 0x1bfc09981bd0b7a 0x9a217dc0390ef2 0x23742634305842a)) (q (w 0x186c48b847b0a56 0x59c3ba87c30c3a 0xdb4402877b09e2 0xae409982fb032a) (w 0xbee0de80390ef2 0x15941b883771171 0x1d4437f81e50663 0x16f438a881f072e))) (q (q (w 0x6641b685290ef6 0x6f417d81910ef2 0x1dea01cc1330072 0xdb43a885290662) (w 0x13342de871503ca 0x207c1cb86ff0266 0x8bc0ef820a837b 0x1dcc38a814305f7)) (q (w 0x6f43bc8509042e 0x6640cb84fb01fe 0x66637186ff0322 0x6660cc81c30e51) (w 0x200411b824d0095 0x1c5426681330b7a 0x77c2d4404b85c6 0xd0423888b9110a)))) (q (q (q (w 0xe5c3bd84f10ec2 0x1fcc0f8858a837b 0x207c3ba8751037a 0x64c0ca84cd0fae) (w 0x4cc17187150096 0x1f6c33d404b8072 0x85e3718143037b 0x4fc4c1837b1119)) (q (w 0x3fc1b3823b0252 0xb6c3e98055103a 0x187440f84fb0a0e 0x85c0b9871505c2) (w 0x1b0439d818b02ce 0x1dcc3a886ff0ede 0x1de428487ad0eea 0xe343a1413f8096))) (q (q (w 0x1f4c18683a7111a 0x1b8c0a1861d0a0e 0xe4096813f02a2 0x1dcc3a886ff0332) (w 0x1de428487ad0eea 0x11cc0d2413f8096 0xc2c1868057096a 0x22343a182850606)) (q (w 0x20c43e983a7087e 0x1b8c0a1861d112a 0x201427787d8842f 0x4fc3bd821702a2) (w 0x66401c812d0f5a 0x14243b987510dfe 0x4fe3ba804b0ef2 0x6940b781e70e29))))) (q (q (q (q (w 0x1d0c142830b00ae 0x6960a183a70882 0x254060803d0a65 0x82c2b9847b095e) (w 0x1c540b787ff041e 0x3fc0d2845f05f6 0x18ac49688310fa6 0x207c30e84fb1056)) (q (w 0x54437181430f86 0x123c0cd81950ef6 0x4fc3bb87130952 0x14243b986ff0ea2) (w 0x62c096804b0ef2 0x1dd43b786c10e76 0x1c4a01cc1990072 0x21da01ec12d0952))) (q (q (w 0x120449f404b83ca 0x136c27382d91282 0x5bc35e40958a12 0x240a060c71d0f2a) (w 0xca43da885b0b4a 0x3b429c88be827f 0x75c13740ed8016 0x944308415183a6)) (q (w 0x5fe0bf87ce8317 0xe120cac1c5084d 0x20ac426856d118e 0x7e423587768333) (w 0x6960bd84888337 0x8720f3c31905ed 0xe220fcc15904c6 0x113c059420b817a)))) (q (q (q (w 0x18dc163832512aa 0xfb2059c27704fa 0x85e3d28307011a 0x1bc42d882e90c59) (w 0x23dc0ff8231042e 0x26ac0bd82ef0366 0xb941844217848e 0xcb44b7423b8616)) (q (w 0xb1e1f185d284df 0x102216dc1331001 0xe3c20642e1871e 0x27604e810885c7) (w 0x15e2172c3c10811 0x2c4cb42fb87c6 0x19e00580668607 0xd2192c9b50349))) (q (q (w 0x21c41f6403592de 0xb2631c82c88653 0x2662059c27f0165 0x72c155433181ce) (w 0xa7e005829e8557 0xff2199c24f1379 0x1bc198433581de 0xcce09983328663)) (q (w 0x13b2172c5d705c9 0x1e44a7404d809a 0xb5e17482d68687 0x8c41c380950039) (w 0xe3c289401d848e 0x93c1258820812b 0x3be077896a85d3 0x1572035c25300d5)))))) (q (q (q (q (q (w 0x20ca1a2c24710e2 0xd563e6855f01e2 0x15b21abc9a50f8d 0x26421adc7cd0b8e) (w 0xe9421343678c66 0xd9e1b3885886db 0x13121bbc9310361 0x127c24384c90856)) (q (w 0x944020405180a2 0x1dd406e81a28083 0x652128c7610e86 0xa2c1c141958396) (w 0xeec37583be86f3 0x3a4072882286f7 0xc3444e87cc871b 0xc1c4768152872f))) (q (q (w 0xe5c394415380f6 0x1b944118153072f 0xdd41cb43a780f6 0x53c47681710c62) (w 0x1ec39688650846 0xe5e05e820e829f 0x205409d86710e4a 0x1ec0b886f51056)) (q (w 0x102a1d6c14f01d6 0x1ca411f81670fa2 0xf041ba8737036a 0x1e94483830d0052) (w 0xb2c45388f30fbe 0x32c03d872d075a 0x36c34980eb0e1e 0xdd408c414f829e)))) (q (q (q (w 0x66211fc72d0116 0x2d41d6c7290722 0xe3443287250ce2 0x180c42043b7829e) (w 0xf6c08982b502ba 0xab411f843d076e 0x27448a817301fa 0x1cb40da81710366)) (q (w 0x208c04f842300f6 0x8fe0a7838d10ca 0x57421e812f0a19 0xedc07e83db06ea) (w 0x1ec396809d122a 0xe344328823013e 0x2c211fc23f029e 0x1cb421183b906ea))) (q (q (w 0x1c9411f83ad071a 0xe3443280b50ce2 0x15f439b40b1829e 0xcb41b587330b3e) (w 0xebc39883a70152 0x2bc11d88f3036e 0x1cb44328027111e 0x1b944118153061a)) (q (w 0x173a057c0b100f6 0x4bc2fc825d0a8a 0xc8c0ee834d06d6 0x46439686350152) (w 0x6cc0b8881b0116 0x54c18582990052 0xe3407480b1076a 0x22e03d80eb01b6))))) (q (q (q (q (w 0x1cb404588fb015d 0x38c1c9408b80f6 0x2f433f40af8b32 0x12140d382888163) (w 0xe14058870481b7 0xa141c140b186f2 0x53e1a0858e81d3 0x186c399892b0e5d)) (q (w 0xec39741538f86 0xafc17a403b8e66 0xa2602389a0847f 0xfa2156c72d07d1) (w 0xe0215ac3eb0d42 0x158c08f434d8952 0xdd60eb89a8823f 0x1f3446b83c90401))) (q (q (w 0x1b5c1c242018ada 0x1421bcc84f108e 0xe3c3e6405189a6 0xe0e03d89688703) (w 0x17821c6c16f0c01 0x1ff413a4393900e 0xcbc1968710874f 0xebe12083b0875b)) (q (w 0x20221d8c24108ed 0x1c4419543b58dce 0x1f344a4432b8e66 0x1fc41c243b78fd6) (w 0x7e00f88ea8777 0x1ca432887ef0e65 0x140398974877b 0x9d42df836080e7)))) (q (q (q (w 0x4be09786c2877f 0x175c20384b302bd 0x25c1a3415f8f86 0x7d434788b9041a) (w 0x26cc2be818d0a86 0x3fc45780990272 0x24ac23084fb1056 0x15643e1861b0a22)) (q (w 0x255c4a8886f0bce 0x15941c783990806 0x1a7c41783cd07a2 0x13c428b86950d12) (w 0x57c1a440978d3a 0x1a7404b883f0f86 0x454349409789e2 0xc941f04097812e))) (q (q (w 0x1cdc19587308133 0xddc1d885f88273 0x5ec48081cf11ee 0xb6016805e82bf) (w 0xf5a02fc9ab05d9 0x145c02f8457073e 0x6360de86fe80bf 0x251a04cc17b0131)) (q (w 0x18f448441bd8296 0x44403e82cb05fa 0x15242f987b907e6 0x18843e08631059e) (w 0xf1c16241f5822a 0x18843ce87790ed6 0x2c003815103ea 0x27c08480e3022a))))))) (q (q (q (q (q (q (w 0x5464dc81f101c6 0x4543bc83c90589 0x4343e086a90ed6 0x23520a8c1510482) (w 0x15cc0fac371017a 0x214404f810900ae 0x59c0ef870b0dde 0x5441138685045a)) (q (w 0x1af40a181f485fb 0x9a40db81f58e16 0x59c113868505fa 0x5460ef86ef02a2) (w 0x7c40fd811104cd 0x22ea113c1510c46 0x59c4dd810d0c42 0x44433181bf0342))) (q (q (w 0x1fac27d880f0aea 0x454084877900ae 0x89c071809f014e 0x27e37781510f32) (w 0x1e720a8c1110cc5 0xf241ea876b138a 0x89e08686a8837f 0x4543bc81bf0589)) (q (w 0x27e08686a9013e 0x203c17083c9044d 0x4543bc876b0fd6 0xcfc000826c837f) (w 0xc6c18e856d06ba 0xf242b782570c1e 0x43408886a90cc6 0x63f585890f0a)))) (q (q (q (w 0x15b41ae81e3067d 0x183c18d831d1326 0x198c06983c904ae 0x1e1408681110d52) (w 0x43f585890e16 0x1c7437781bf0ed6 0x608a8779013e 0x1aa412b81110565)) (q (w 0x43bc82f1021a 0x1f32000c76b022a 0x51c34241bf897a 0x51e48581110cc6) (w 0xe5408a802b0ef1 0x2f403b855b01ca 0x113c3ae807111e6 0x1e1c16582d10bf2))) (q (q (w 0x51c3a5809f0e16 0xd7c1a541478002 0x1f741fb85bb0a9e 0x50402c88d50006) (w 0x3040d0838d03c6 0x1c2c39e86cf03ea 0x20ac426871d02de 0x1e543bc861d1062)) (q (w 0x1f3404180c88007 0x13f446a87dd017a 0x87a041c7791056 0x474354822501ea) (w 0x15cc02e8059021a 0xc0dd81b90106 0x1cf4162881f103a 0x5bc1d1870b0f0a))))) (q (q (q (q (w 0x51c08a871d0f2a 0x544000809f0dde 0x1092000c7350d0a 0x72c17f40038572) (w 0x17a02cc4670292 0x1144250405f839e 0x175c1cd87b68107 0xe54105409f8f86)) (q (w 0x4764c386e68183 0x15b20a3c17305b5 0x73c37041518782 0x6e600087350f8a) (w 0xa14229888d0f1d 0x1b41d083090276 0xc5418f874b0cc6 0xf5a0ddc30d0002))) (q (q (w 0x115c34281f58736 0x6fc18681b90996 0x6fc3a583150f32 0x132c0dd87988417) (w 0x1b40d98309064e 0xc3441583730002 0x1b610581bf0372 0x1e640ddc90f0995)) (q (w 0x82c0368663063e 0x40df830d0372 0x1b608e80188003 0x242a08ec4bf08a9) (w 0x20c0d740018002 0x1cd2041c175038a 0x34c34940018002 0x6e62b2868682eb)))) (q (q (q (w 0x26ca0dfc5090001 0x233c176420b89e2 0x21ba10fc1cf07ca 0x1ab2112c3c3078a) (w 0x12e0f2804b0b66 0x85401880590555 0x1f32018c2710666 0x272433d4059863e)) (q (w 0x7343418645022a 0x68c33a4227839e 0x38c33c810711fa 0x1bc448686810b16) (w 0x98c0fd8203070e 0x5e40b38093091e 0x89c134890d0d16 0x26c423c41fb848e))) (q (q (w 0x7ec018867f0836 0x1a2c340848f02ce 0x89c134890d0126 0x21ca049c2470002) (w 0x7ee08180750ffa 0x8b41a284ff0039 0x91c43881f902b2 0x7e40fd81b283f3)) (q (w 0x9a44d587d502f2 0x13fc42b41f9848e 0x71c0e183450762 0x7e612381f9039e) (w 0x19ac44f80af0611 0x219c1d989a10206 0xd8407d88cb022a 0xd8207dc387048e)))))) (q (q (q (w 0x266a0fdc24701ce 0x17e40fd81250296 0x5ec11780a301f6 0x7e412382ef06c2) (w 0xeda07dc1cf039a 0x24c1cf800d017a 0x66c05281f901d6 0x91c0ff8231039a)) (q (w 0x71c1a280fb039e 0x21c410b4093822a 0x6a40d38093048e 0x71c1a280fb0cd2) (w 0x52c3204093839e 0x98c08180e30366 0x1a2c0bd81790062 0x91c0fc809304d2))) (q (q (w 0x7e40a381f90a16 0x91c0c888ce8063 0x16c40ed88ce8127 0x1bfa07dc12d048e) (w 0xf041cf856d0546 0x1fec12a81d101f6 0x77c08a8031014a 0x8541238093045e)) (w 0x49c133025a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1982578),(1,12766061198457352970266),(4,8412526041763293757582),(6,1433654),(7,1080962878159519856),(8,810742502202146832),(10,1523798),(11,1425454),(12,1139543212648169648),(13,12618090910408166268950),(14,9335151513209727836338),(15,114363102060679),(21,66196141802114400809312278),(22,82209907568657337927475207),(23,10330573020586223779857),(24,139101174456495),(26,1085497268005109960),(27,12618090910408166268998),(28,128657894252640),(29,13577884628617521659952),(30,1139543212312363181),(31,129206173704365),(32,9335146978822566682758),(33,792729753094414482),(36,48384350666774),(37,66499000275189672045895722),(38,73450582456313818746601626),(39,16616688715103144019930474951534026758),(40,72846451628441024945823924),(42,7584145496),(44,62128917250065),(47,72846414716920335800066173),(51,8966171582545995710611),(53,1139544311153041589),(54,9335137998015148032176),(56,14698537099),(57,1035941726299480203),(65,1085496718316134573),(66,1099011915446370482),(68,53331615989777),(69,120410416349359),(70,130307833077937),(73,139101174456493),(74,63778184724567),(75,702630269064978460),(76,9298240006267967332527),(77,170435509936150),(78,846779544618819726),(79,68725986533401),(81,103366643761299),(82,86),(84,1026944424327389391),(87,71031734548770148404281482),(88,12618608822715979284559),(89,132506923425997),(95,139100838174808),(96,1540278906014588953),(97,1135026959375073334),(106,34760196392146288641253398),(107,53332220174353),(109,4766938248330156740082952647827598),(110,9298240005718076661856),(111,842269349062525062),(112,68915745429563624255717533),(116,1540340479873966162),(118,8634062628076712738963),(119,986391134678147211),(120,68725986951197),(127,3547447),(131,80273610948632),(141,2170465435547780508135207559380998),(142,72846525428928118129041574),(143,73148646144809542489923610),(144,91819019944070),(145,94018043199622),(146,98416089710726),(147,124804368777350),(148,14905419600110310195234),(149,95117554827398),(151,1080969475833340048),(156,911200040096166707219931988015),(159,76473450479740094760231119),(162,481935193277063182),(166,139104395731117),(167,4280162589091381567513),(168,14831853656),(169,131956831944820),(171,193520556802073),(173,25234940008),(174,76169411027718040785748122),(175,623992812678263218750029684878),(178,8634112168222302503083),(180,932341891634348167),(181,3579064714900986707990),(184,8633913992245169733770),(186,864776896469491739),(191,129205234262155),(192,76473450479738993033724076),(193,8929278094396429271211),(194,1053937981860438154),(195,1053944578930204810),(196,76170591763467142023053466),(197,139100771664029),(198,1008863497578799142),(199,4612208489316382900253),(202,8892357563211104788655),(204,8080367511959618904086),(205,1080987069696835665),(207,22951780374),(209,486447589735653418),(210,1062978719843836079),(220,138546183340056),(221,1085481873298555055),(222,127005338452103),(223,1892466),(224,1040445325188653191),(228,120409074057386),(236,70730646945145091490701512),(240,12765583798203610259485),(243,12322933991431280402446),(246,1094477525197996179),(247,12765561280206010277917),(248,133052988022930),(250,6980116505),(256,8043708243432174264408),(258,1139543762471190740),(259,53332421574685),(260,786486),(261,563013182924087356),(264,31131869222130632009891854),(265,481918149437308975),(268,136127403826747570550662301185919206703114),(269,12987642854858214735969),(270,1026919682631098536),(271,9298244509318241591471),(274,117269494288334069109948482),(276,116009685147786),(285,113813212414094),(286,960671695881713977011655163933),(287,12322906976431257542670),(296,623994323983093688972834766890),(299,53332421509149),(300,5973401654),(303,76171218835662161023672476),(305,102816753819802),(309,8633923006042299809964),(311,132506520920271),(312,16242262243),(313,156547503123621811077211596800599509188642),(314,1058448728716075162),(316,6510313497),(321,9335079442422288679059),(324,995415378242396303),(327,1008869544892522551),(328,58830449360938),(329,846849518089030855946956030024),(330,842269899086971035),(331,14020088505352482938909),(334,579425459663898580501503492230),(335,1090000314990542987),(338,1008859098928046103),(341,8892371099300566261929),(342,1139534415615557824),(343,1135040160829710414),(344,131957033410728),(346,1139534415615557660),(347,11437990184798850048038),(349,4888642614005963576724028493488272),(350,123314123386407213708361757),(352,517964540790104090),(353,1139531116543705242),(355,1139543761330233549),(356,1090000317608321229),(359,120410617757883),(360,71032804635591001771557038),(362,73148646149313139567640714),(363,1067481769178652810),(364,15705358563),(365,1139543759182471338),(366,102816485294234),(368,193520556802135),(369,193520556761168),(370,226514227175512),(371,1008908578830680119),(372,1139535512979595432),(374,9298244509318241452204),(375,9335151511563211866284),(377,1504246261309063238),(378,1504246261309063182),(379,1504246261309030414),(380,1504245711217672206),(381,1139543762806726861),(384,1085492869623087313),(385,8634062628076712550547),(386,869298094256554152),(391,981838050986737693),(400,3579078226249758760989),(404,1139540462124204220),(408,1026923531458699403),(410,1089991518897430667),(417,932341891634372743),(418,9334921798841533825192),(422,9335137995814782705837),(423,1049465718582927530),(425,25233760344),(426,138548934877264),(427,4169428079254035374094),(429,9298086840444423774296),(432,1058449279075868826),(434,127243722573444371188432916),(435,71032730812578761746538665),(438,9335079442970366541992),(440,3691397142),(442,1085494517749522601),(444,124825907931286051821641750),(445,1089991519904153746),(446,1035924132972314758),(448,6510272592),(449,8634112174271025766570),(450,1540279456911474710),(451,1139544860908855483),(452,1540279456911376406),(453,1540278906820018198),(454,91277847448039477437923375),(457,66196141973300667088633946),(459,1396163716931960857),(462,1835225),(463,1835097),(466,139102986346675),(467,73450914353572713774268550),(468,1558366973212639258),(469,1558296054712582170),(470,8301976199303757439023),(471,1094480824873951386),(474,76473450479742294387392700),(477,1932092624492707862),(478,12987588814960281649240),(479,623992811276126011666770133146),(491,852056),(492,810742502202245148),(495,1035948324778795213),(499,76473450461725696653500592),(500,1139536065151606984),(503,120960977551507),(507,12618009843415447429145),(508,12322934001327489499150),(509,12322861933837510909966),(511,12322888959833724805134),(514,1089992070801293514),(515,1585320401323098192),(516,193520556802136),(518,193520556769360),(519,1396172513025081391),(520,128108541313192),(523,13724936101522781667380),(526,76171219020333936612565192),(527,8892371093803075444872),(528,14161207430),(529,1058466323049865370),(532,981890282352812125),(540,206715971362841),(542,114363102445743),(545,262466865186225991416331452422),(547,14026547288),(550,193528677015632),(557,2028466290842674116885172300431366),(561,68725987041368),(564,70730204160225930346872970),(566,34760196396652087829258266),(589,14942159955973048975366),(597,15089733908562725388294),(605,62129386946608),(615,1139543762806513837),(617,1085496717980950733),(619,1139535513248047272),(624,8670987648019868237962),(634,9335151511563211907253),(637,432),(640,76473487400244890865991861),(641,3514649),(643,563012083009781840),(649,63778184724568),(656,1080963428250927248),(657,1058466322915647686),(664,3547421),(665,14351864145614343323654),(667,1860050425496748082),(668,1053958323832209555),(670,1693422187086274585),(671,3187015),(672,8265123232005697019962),(675,9335137998015349399721),(677,14942313105852063088706),(678,3547451),(679,950360),(680,1040428282691272873),(681,3514641),(682,1585380328196546652),(683,1035926881885814886),(687,138546787393625),(688,1053922586415644778),(689,347),(690,8389550168),(691,481935743771099215),(692,102261091672122),(694,6510313560),(696,8633918497494601515146),(697,463901001343385614),(698,3547439),(699,9298086840441269624910),(702,563012083009585200),(706,8634067138824709456076),(707,32989308665882),(708,3514715),(709,120409141239986),(710,1139543210836074669),(711,522465391034163225),(715,132502963101784),(716,1058448728514674830),(717,9298244509316563935374),(719,9335151511563212128460),(720,1058466323049701515),(723,1089973925906169995),(728,1139540462862344379),(730,47832447205401),(731,8634058125027579388042),(734,1089974476467503274),(738,127007553347719),(742,3416411),(752,120960977551547),(754,71032804604059206840533146),(756,8855446074953323716689),(760,1878069771875745852),(764,16242229475),(765,1139543212648267957),(766,114363102478511),(767,132506990542953),(768,11142297321521979711530),(769,132506990485703),(772,132506990485680),(773,369),(777,105562915332174),(778,76473450488742895968469198),(780,62128917250127),(782,424),(783,16443408563),(787,1089973925570625682),(788,73148646153823889913397452),(791,1139544312227045589),(792,120960977617083),(795,1085496717980852429),(797,1139539913106481325),(798,9298244509318174343337),(799,139104597278893),(800,788210208669253766),(801,1139543762806472877),(804,1085473625619234989),(805,8929093429219252453522),(809,9298244509318174482601),(811,120410416005259),(827,13577312601639481630737),(837,1089974476467544234),(854,63779392602162),(857,80273610948662),(859,508963389251461137),(860,927821796849270862),(861,8670987639219748421766),(862,26391433527334),(863,981864992377716826),(866,125903880405126),(867,13892796555),(869,105565666893958),(870,1008927827197239452),(872,1134992874514653273),(873,1135006073687965820),(877,1396179110363324454),(878,76171182131347188388020378),(882,120410684416142),(886,1035951066040360999),(904,1080969473349263407),(946,8486484144393913065499),(948,96218677321870),(960,1053941280395296874),(964,9298248983227028275317),(966,8855473062466563088465),(975,8855446057364291846193),(976,8043483056850581823504),(977,1094495119531794579),(979,6510313552),(980,463901001410535438),(983,126458870415449),(984,131956428636249),(985,3449209),(987,1585335794821431325),(989,15235178663),(992,120409141239978),(993,413),(996,8412584591307564245127),(997,8412526042313250930856),(998,6510280784),(1008,105565197271208),(1009,864787345521631370),(1011,71334298067585675395981329),(1012,8855419025868775497821),(1013,428),(1014,105564861513871),(1015,1585329197751664657),(1016,3514711),(1017,986399381686542483),(1018,126457663193159),(1020,138553498501209),(1021,1139516821147680944),(1022,1094477525801844870),(1031,3514721),(1032,3481935),(1033,3514703),(1034,3449143),(1035,1396172513025056790),(1038,3416379),(1039,416),(1040,124806650757288),(1041,105562915291270),(1042,1008886590141939808),(1043,68725987016733),(1044,1139543212312354989),(1045,420),(1046,842269349196808334),(1048,3481903),(1049,85768417255452),(1050,119853277724761),(1051,68727195009084),(1055,123155772022812),(1057,1139543212648366256),(1060,103366643761295),(1061,16980418780),(1062,3449175),(1063,3383639),(1064,8929070911222122234002),(1065,806229005225246854),(1066,1135026963334570077),(1068,71032730812578761746538634),(1069,1139536064883155144),(1071,15033114678),(1074,113811198787734),(1076,1053969871657287846),(1077,113811266068650),(1078,98967590600790),(1080,16980418748),(1082,120409073827982),(1085,102814740168794),(1086,1058448728581857446),(1087,102816082477195),(1088,96768768655499),(1089,1085473625686343855),(1090,1135030266030686301),(1091,623994626140594960057253593254),(1092,3383631),(1096,102816149790859),(1097,1008905284121591897),(1099,9298240006262598221958),(1101,1139544862318485692),(1104,34760196392146838866862102),(1106,990912328639144093),(1108,12952797238),(1109,1040445877024571527),(1110,128104850071694),(1111,3449203),(1112,1884275),(1113,8634058125027780444298),(1115,8523238031402606968974),(1117,9298167934925336166493),(1118,76171219020309195453202601),(1119,8634062630277010899082),(1120,1085473625149415478),(1122,1058470171944280203),(1124,113256207949902),(1125,129207784136843),(1126,8670996655768945770638),(1128,106110456045622),(1129,9298086833846011830353),(1133,76473487400253688703828142),(1134,25234841716),(1135,76473450479738993235148974),(1136,1237131),(1138,16175112368),(1139,15101067280),(1140,96768768565387),(1143,12885614615),(1144,1040437628540108969),(1145,1058466322848465038),(1146,10335928343),(1147,8412584591307564245134),(1148,1139543212648317098),(1152,1058448728581857422),(1154,103372086810108639601950742),(1161,68915893012529460567990440),(1162,990912328639144083),(1164,9335137998014611202235),(1167,103915594293390),(1170,729142),(1171,8633913992245169840270),(1172,11585073225236054728730),(1174,3416427),(1175,76473487395749536770457777),(1177,120410617364555),(1178,8671010152272834715817),(1179,1396179110363324438),(1180,1139513522210095258),(1181,1085493965846020205),(1182,927840490828922958),(1183,1139516821147631786),(1184,1139544861982597307),(1185,1008905284121591904),(1189,4612194984014454849553),(1190,2892057),(1196,71032730817082908377956486),(1199,1058466873409659027),(1200,932341339932147846),(1201,1058466322915647623),(1203,113811198189643),(1206,15033180240),(1207,16175112400),(1208,9335137998015349260457),(1212,113809789468807),(1214,70730425516595134570651674),(1216,123159932797018),(1218,12885311510),(1219,1139543212648112304),(1220,73450656103665879947215002),(1221,73450877460084016599351430),(1222,353),(1224,1058448728514699406),(1225,481917599077490714),(1226,72846193157824270782791822),(1230,1013431426086387854),(1231,12765664862997775466522),(1232,995415378242396298),(1233,1932092074401251350),(1237,106115422871725),(1243,311),(1244,133055068405939),(1245,1585329197751697425),(1249,1040445325121503367),(1254,76473487395749536770449580)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2545963 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16f434585210ff5 0x7ac00e40fb848e 0x11640c6401d89fe 0x51e37687730eee) (w 0x16c20c6c4df0a15 0x8ec19d84830d9a 0x8bc08183090616 0x91c086823104d6)) (q (w 0x6341c341a78222 0xe7c04981a702a2 0x4540188017028e 0x205c468418d814a) (w 0x69c3f48408834f 0x172442780ff0bae 0xa140b583890f1a 0x5c0a3839f031a))) (q (q (w 0x43405281150062 0xb340c2416b8222 0x3ac3e0802b0596 0xe7c049824702d6) (w 0x4540188017028e 0x29c211416b814a 0x195c4bc8185024a 0x636075858b0f82)) (q (w 0x69e34180bd0e11 0x74632286770cfd 0x2f438286770c99 0x5ac0d3860b03a2) (w 0x4540188017028e 0x1f320b5c111014a 0x51c088816b0336 0x4541cf80a5002e)))) (q (q (q (w 0x4544b641478062 0x634103867882d7 0x199c0b583170cea 0x4541cf80930c8a) (w 0x91c08680b50062 0x634187416b8222 0x1a3c04983170df2 0x1f340188247021a)) (q (w 0xe7c0b580bd0c9a 0x44405a80a5022a 0x5ac15286fe82d7 0x8420b5c115014a) (w 0x77c08d860100fe 0x75c036826b0eea 0xbc285801d068a 0x44434e86590156))) (q (q (w 0xc41238871021a 0x1cec3b787730126 0x4c37f80c9018e 0x3241c483850122) (w 0x20c428187f1018e 0x19ec107857f0b02 0x51c00b86ed0dfe 0xc40528115073e)) (q (w 0xf04203401382d6 0x132c26f830d070e 0x9a4036816304d6 0x142c00e834503ae) (w 0x24c018824710e2 0xe7c0a38013131a 0xb2c0c14013822a 0x1bf407587c10056))))) (q (q (q (q (w 0x1a3c28480011142 0x24c0188247021a 0xae00980a504b2 0x1be2017c9cd04d5) (w 0x1bfa015c8a90056 0x1bf43478115040e 0xac05a818d021a 0x96404982470df2)) (q (w 0xdea015c031014a 0xd9203fc0eb0fe6 0xdfc22d80ad09e6 0x35414682870172) (w 0x403f86fd0792 0x176c38086b1014a 0xbdc28482b9081a 0xfec20685d71112))) (q (q (w 0xc5c20685d71112 0x43408a868f0dfe 0x29412c8013048e 0xc436a80610cda) (w 0xae088864d0056 0x1fc41c4828510d1 0x9ac0ef820d0b02 0x5441b6409192e2)) (q (w 0xde417283868157 0x2462056c54f09de 0x8c413580cb0752 0x3fc2e6820d03be) (w 0x1d842e485c30682 0x91c05280ad120a 0xe7c01580930062 0x2502056c01d0002)))) (q (q (q (w 0x1fc0ff81830906 0x74056858b0f82 0x2b60498031048e 0x119c13481590121) (w 0x294056834503ae 0xac0498031048e 0xdd2048c39f0026 0x2ac13540ad888e)) (q (w 0x11b433c40ab90e2 0x7fc118858b0196 0x2ac48c889b0782 0x2b41a2801d0002) (w 0xe7c04880bd0cf6 0x24c0188247014a 0x19e200ec02b0026 0xe241c58341072a))) (q (q (w 0x7608a801c8123 0x2ae3f787a10811 0x2b633d80bd1209 0x2ae20480ab0fd1) (w 0x1fac3f8880f015a 0x44401580a5021a 0xae00e8115073e 0xb0c241861f0a51)) (q (w 0xac075858b00fe 0xc4123802f01f6 0x142400e81110126 0xf6c1dc40138026) (w 0xae1968306803b 0x2017c4ff09e9 0x29c0e4403189b6 0xcd416a407f917e)))))) (q (q (q (q (q (w 0x2e60f680008127 0x1cdc398820b0e65 0x12442f885ae81ab 0xe6c05f40fb847e) (w 0xe6c2b28665017f 0x403086590c8a 0xabc2bb85128237 0x1d0c4648675017e)) (q (w 0x99408681150236 0x7ac000411b8222 0x5462768000828f 0x9c20acc7fd0001) (w 0x138c0004163899a 0x636275800082d7 0x7c20d3c4e50001 0x13341ac41d1899a))) (q (q (w 0x76e1a8800083af 0x17e20f5c4e90001 0x18bc00041ed899a 0x7e6266820483e3) (w 0x10120fdc4cd0c51 0x1e8c0004203899a 0x81e266864a840b 0x2142108c4cd0b4d)) (q (w 0x13343214217899a 0x8ee2668788844f 0x16f212ac4cd125d 0x13342804259899a) (w 0x9ae26684ce84cf 0x236a136c4cd0591 0x133417d4271899a 0xa364c48000850f)))) (q (q (q (w 0x60a151c98b0001 0x133416a4183899a 0x2160428000854b 0xa7a033c0670001) (w 0x1334163429f899a 0xace2668626855f 0xb6a026c04d0001 0x13341bd42c3899a)) (q (w 0x47e266811e858b 0x2020c0410001 0xebc000406b80d6 0xb261d38000858f) (w 0x2b216ac4cd1371 0xbc00040ad899a 0xbe26680928003 0x25f2049c4cd0235))) (q (q (w 0x66c44289810f4e 0x73c49f80988237 0x39c0218125024e 0xb2216dc17b01c6) (w 0x2084198893503da 0xb6c16e89ab085a 0x263410d42db82f6 0xbde09688bc85cb)) (q (w 0xef217dc07b0671 0xdf217ec7c30bae 0x5f6002806f02fa 0x8c217fc1e506e1) (w 0xc1e0998187074a 0x15b2184c38f0ec1 0x264a185c7150a82 0x34c160430f83ca))))) (q (q (q (q (w 0xc6e30c8708862b 0x82610484010739 0x6c192c84d1055 0xc9e2eb840c8037) (w 0x15b2195c00d0da9 0x74c198c729071e 0x29430483db0782 0x74e09a885b0952)) (q (w 0x65c199c1bf0079 0x74e25481d30a5a 0x71400b80610f51 0x103c3c54335836e) (w 0x3fc38781e50426 0x20a4138801709f6 0x93c11b826b03da 0x5a138c1d3044e))) (q (q (w 0x7943988213069e 0x131c0c9823704d6 0x89c0cb84a904e2 0x93c135870f03a6) (w 0x1222135c1d3044e 0x12a42638193088a 0x89c0cb826b04e2 0xc04264419383a6)) (q (w 0x9ae1c6872e83a7 0xfac39480bf0ce1 0x53412d84a90a5a 0x1e9c156872884b7) (w 0x5d439342718782 0x9c40ad863e82eb 0x131c304830d08ae 0x12a411381970b1a)))) (q (q (q (w 0x56e0a6882b0f66 0x6fc01a42278666 0xfc40ad86cd05d6 0x14b40c9852906de) (w 0x96c2548227032e 0x4d41f3803c844f 0x174221403d844e 0xcd40b6805303c6)) (q (w 0x3e411083ab0f52 0x1cbc328826b0c02 0x1ad4393869302ea 0x15d4298854d0b9a) (w 0x96c0c984fb103e 0x5c0ea81b70782 0xf60a6803d038a 0xf409a834d07d1))) (q (q (w 0x7c409a8301044e 0xf60ad82270952 0xf4296819703a5 0x89c25481f1026a) (w 0x17fc288403d82b6 0x14e277882b0f66 0xf4387824f0a52 0x4d425481f10602)) (q (w 0xf60a6815b044e 0x14a41b7830100a5 0xf411b81350a5a 0xcc405240538952) (w 0x8dc29683c100a6 0xf6254814d007a 0x152029c1cf00d9 0x122c434405d871e))))))) (q (q (q (q (q (q (w 0xbd40b3848f0572 0x204c22b81a10972 0x1fac25d85750c0a 0x1ea439784fb0f86) (w 0x8401180570dea 0x1fb436c84b10e22 0x184c03286510632 0x11d424587308047)) (q (w 0x68425c82f5091e 0x1fac2ba86051026 0x12c438884fb0f86 0x18c32883190db2) (w 0x8c4118047008a 0x8e02b86130fda 0x862023c5251229 0xbe4189831106c6))) (q (q (w 0xafc11f856701a2 0x10642708731023e 0x2941a086ad09b2 0x62c11a869303be) (w 0x15c390872b0d6a 0x8c071808f0016 0x22bc3f5881305e2 0x1ca2005c7271056)) (q (w 0x8fc1fc831911ce 0x1fac4098057057e 0x136420c86dc80c7 0x8d40ef80a50682) (w 0x20ac45780630e62 0x38c25887270016 0xd04149400b8046 0x18e45680088047)))) (q (q (q (w 0x80442680ad0dfd 0xc82032c0a51056 0x14f433d408f8682 0x3e6278858e81a3) (w 0x5363d385e90ad9 0x1bfa0adc3410acd 0x1db20bac6f90636 0x64e05e801b0aca)) (q (w 0x8420e2c0bd126d 0x23243a141d381ce 0x78e1c7865883ab 0x1bfc05e801b0ec1) (w 0x94200dc67b014a 0x2b20a6c885029a 0x2b63f8880f0812 0x38c05181ad0139))) (q (q (w 0x7c412587e083e3 0x5240a581d30242 0x77417488f88433 0xd9c02381a48443) (w 0x1c8c0058732808f 0x7e20d2c2cf0017 0x7e6169828904fa 0x11fc0fc801d0231)) (q (w 0x8840e58047034a 0x38c0518275014e 0x1ec0bd818b03a6 0x72442c401d80d2) (w 0x1ec00e8125024e 0x21f40bd8599037a 0x2a00ec21903a6 0xb7411a872d032a))))) (q (q (q (q (w 0x74c0d487e301c6 0xc343f3400b80f6 0x1cc40d18145091e 0x11e39387230ca2) (w 0x267c2b082bf0d71 0x28e06580e310f6 0x158435c815b0d7d 0x8c418381e90782)) (q (w 0x158c05141198496 0x6bc0b380468147 0x1ec03480570016 0x4c391400b8026) (w 0xae41c9404780f6 0x1ccc18c82f50702 0xe8c30e88110ca2 0x239415587ca828b))) (q (q (w 0x24e40d48047028a 0x22fc01780a700fe 0x1ec03480a30016 0x74c28b805700ea) (w 0x2e0b18013014a 0xe5421c84d101d1 0x18c338898510d2 0x2d43d9884d0e5a)) (q (w 0x92c11581091056 0xbe10c81b5003a 0x11e438899504a9 0x46429480270239) (w 0x27411882a503fe 0x47a074c1630212 0x3a408cc0cb01d6 0x32c08f40e98026)))) (q (q (q (w 0xbbc0ff82310b16 0x74c017804701d2 0x7400581b3036a 0xbe00980a50432) (w 0x115426181610561 0x242023c5c50532 0x22c2db8285064a 0x37c0718109016a)) (q (w 0x6d40d9802f008e 0x86400e81630016 0x4c00b80a503a6 0x1cdc1a080f88017) (w 0x3404587270ce2 0x268c3f5401d814a 0x11e470887e805f 0x73c0bd82b110d1))) (q (q (w 0x270c14c814b038e 0x250a048c1c10b8a 0x8ec36983d9031e 0x90413281b30292) (w 0x45404e839f046e 0x2584071807b021a 0x7600e80470122 0x16640f881bd112d)) (q (w 0x3ac08d409182f6 0xa940a640e98196 0x1c023809101d2 0x31208dc1bd02ce) (w 0x46c0748109013a 0x99408a810d0122 0x2c00e81cd039e 0xc0c0324091808e)))))) (q (q (q (q (q (w 0x434088839f018a 0x24040a588b7022a 0x2c00e80910366 0x18f413187ca80cb) (w 0x2394441810306c2 0x24d43294091839e 0x73c47280911226 0x1dec07c867a8123)) (q (w 0x53445f833d06aa 0x3405281150336 0x24d42a881670456 0x3a61228069008e) (w 0x6b407d807f0ec5 0x38c3c088690476 0x1b1404c83190536 0x44007827b085e))) (q (q (w 0x1f2c49e88210da6 0x15c023801d01d2 0x8dc048806900ea 0x2c03282650482) (w 0x3a616d816280ff 0x85c05388bf0299 0x43408a81030462 0x21240b381a904d2)) (q (w 0x24403f80e90132 0x74023806500ea 0x16d433840658016 0x8c40ef807f814a) (w 0x5ec052800d0146 0x194005801d035e 0x8ca006c06f00ea 0x340d480750d96)))) (q (q (q (w 0xb9400d400d80ca 0x43c07e839f0772 0xb7411a826105aa 0x194005801d0d96) (w 0x6e006806900ea 0x13c444387b311b9 0x8dc39b80d51056 0x3400d817b0352)) (q (w 0xefa006c0650016 0x26414a88e501c2 0x1e0410586d28037 0x28c17682dd001e) (w 0x28a007c2370036 0x3c3e0823310b2 0x1bc03a84510896 0x3e0d581ad0292))) (q (q (w 0x1c9c34983cb106d 0x3c052401b8e6e 0x194005801d001a 0x9d437282a4801b) (w 0x1c9c07580ef0c62 0x1a4c41b83c10796 0x8dc12481fd0e6e 0xaac17e400f803a)) (q (w 0x1f841cf899102c6 0x3c130810f0216 0x6f4090400f803a 0x5ec2cc817f03e2) (w 0x52c0f8812080d3 0x115c1eb4047808e 0x126024828508aa 0xdc40ef81010461))))) (q (q (q (q (w 0x58c0528049124a 0x464084404980d2 0x1bc05a804880df 0x3c0238069014a) (w 0x2c032800d003a 0xf6c425400b802e 0x3e1ca867c801b 0x4d4098823b0a9e)) (q (w 0x1543c1401d826e 0x155c007841312de 0x4dc0988135037e 0x19f2023c755003a) (w 0x743aa4049829e 0x2940078054803b 0x4c400e81bf0aae 0x1f82007c137026a))) (q (q (w 0xffc0308017039e 0xc3409a8131026e 0x2394218842f098a 0x187440887450cb6) (w 0xa1406d8016803b 0xbd4179805700c2 0x80c0fd82b90912 0x10c4140827f085a)) (q (w 0x1960df8745061a 0x8ec03280490ec5 0x204400e877d037e 0x4dc09a81310c3a) (w 0xcdc32d88e5008e 0x9bc218842f098a 0x1d54381800f0f06 0x7600987e0801f)))) (q (q (q (w 0x4dc43683150e2e 0x9ec15a81350262 0x343b1884b0782 0x4d43f04047801e) (w 0x542024c131026e 0x34c19e858703be 0x124009871703de 0x1d8c023881f0b9a)) (q (w 0xad400682370782 0x10b400785291096 0x36218843304f6 0x1e0c4dd81110021) (w 0x1e9c2eb830d12de 0x4d409881370f86 0x212c1e0800d0ee2 0x3c07e825c801f))) (q (q (w 0x10cc2948135026e 0x4c400e884b0862 0x21b2007c135026e 0x4d4098855700ba) (w 0xc344b78783026e 0x153a008c00d0ee2 0x440df823b1126 0x4d4098800f001a)) (q (w 0xe6c33e400f826e 0x3c00687710f9a 0x3e1ee88a4801b 0x572008c3250709) (w 0x234097852703a2 0x2334012816902e2 0x43c08080c511c2 0xdac196832f022a)))))))) (q (q (q (q (q (q (q (w 0x75c03d80a906d2 0xea00ec00d0142 0xee0df87c30c0a 0x3140128169036e) (w 0xc34050801d022a 0xc3401d401d865a 0x7408a8017075a 0x23340eb4025865a)) (q (w 0x40408280250142 0x167c09c4025801a 0xc3401287c30c0a 0xdac191832d065e) (w 0x5c0548369022a 0x108200ec00d003a 0x4200ec01d003e 0x7419e80b5073e))) (q (q (w 0x340284011814a 0x30c37f401d8c6e 0x216a00fc1b90326 0x343e44025801a) (w 0x11e00688f68077 0x1792024c00d0439 0x341464051801a 0x26006800880cb)) (q (w 0x4fa034c00d0505 0x340ca406f801a 0x28600688cc8123 0x57a051c00d0769) (w 0x3416840a7801a 0x1b6006806c8153 0x18a029c00d00a5 0xa3c0df400d801a)))) (q (q (q (w 0x5c0b786bd0dda 0x1bfc3ba81b7039e 0x8e411e40638e2a 0x33c06682130a66) (w 0x4f40a0830f03ca 0x1b0437681bf0187 0x5c37f876f0e76 0x1bfc15b80a4818b)) (q (w 0x20ac40a8775018a 0x314086869c818b 0x11447a809a818b 0x1160c388e91102) (w 0x6bc09d83970149 0xe44158815008a 0x31401cc6ff0cf6 0x11ea022c0630e2a))) (q (q (w 0x6dc0b3857d12ce 0x83c09d81b3036a 0x205449680a5017a 0x1dec06e882b103e) (w 0x1ddc03d867b0dfe 0xbfc00040638eea 0x1c540228039008e 0x1bfc0528013017a)) (q (w 0x112023c07b0cf6 0x1dec031805f80be 0x8a40844047808e 0x22440b38251117e) (w 0x6dc2be40638362 0x3ac128409b8ef6 0x26c0d8806302ce 0x17c0cd87770eea))))) (q (q (q (q (w 0x18e02381110ef6 0x3ac032809d0549 0x9940b3817904a2 0x18c0d981b5038e) (w 0x18e3bd805f008e 0x18c01c81b71295 0x19643ba805f0eee 0x1dec02387430222)) (q (w 0xa1409d886880c7 0x115c3b981e7041e 0x141c1ab8813102a 0x19643ba87eb1056) (w 0x66c05280bd0e86 0x44433d86ff0eee 0x18c02b877b008e 0x21a02bc77b00be))) (q (q (w 0x4a4027849b00b6 0x1b6c05b849302aa 0x401689370972 0x154c40a860503e6) (w 0x20ac3e184bb1286 0x6dc0e381c30fd6 0x11401c87770336 0x1d0c02b80130e2a)) (q (w 0x1a7433d8659008e 0x1cec360810d0222 0x637f87750ede 0x1ce40cf80bd0ce5) (w 0xee2016c7eb0fe2 0x1bda01cc3db03d6 0x4c394402d805a 0x222419340458ef6)))) (q (q (q (w 0xb74004404785ea 0x13e0bd8991105a 0xd541ad831703c5 0x16e1c8840c80af) (w 0x209a02fc865002d 0x50c1cb40638f62 0x21e01684aa80cb 0x9ca04dc02d0a95)) (q (w 0xb415e409d805a 0x3360168224818b 0x13a016c02d0185 0xbdc12f40af815e) (w 0x1c44af86ba8187 0x36e1f78071024e 0xeea023c061008d 0x153c1b887eb09a2))) (q (q (w 0xb2c06d4061817a 0x15a428940db92c6 0x1aac04b86a681bb 0x38637686bc812f) (w 0x197a074c39b0d01 0x1d1c074811101ae 0x16432f40ef80e2 0x1660e781cd0f26)) (q (w 0xee207dc5970f25 0x24dc38c40fd81ca 0x17243cb838701fe 0x163c1fb80f909de) (w 0x3e63838681017a 0x52c0758075124d 0xcf41dc80fd0ac2 0x6fc3ac80ef01f2)))))) (q (q (q (q (q (w 0x2541bc85d681df 0x6fc07783c10812 0x1a043ac80bd01d2 0x17407d40958e0e) (w 0x1d6404a878b00b2 0x73c07d405981d2 0x45c32f831f0f26 0x15b43e683c90d4a)) (q (w 0x16607480590ece 0x88a02ec10d0d49 0x1c6411b80cf02da 0x20740438387017e) (w 0x13bc1e080c50f2e 0x15b4413881f054e 0x1b243e6854f07ae 0xe6c02c80170efe))) (q (q (w 0x1c1c05b80bb00ba 0x7dc1b840598d02 0x21e04d8617082e 0xaa4206894d0191) (w 0xe6c1eb8087054e 0x1dfc383868100b2 0x1741ea83d3079e 0x15b4340839b0a9e)) (q (w 0x1a0204ac6810736 0x3dc494409b84f2 0x140c40e80c701e6 0x2de49b85810af6) (w 0x2dc38c8247017d 0x25404d83d50f2e 0x1a041cd805d00b2 0x5cc00b40598e0e)))) (q (q (q (w 0x256416801680bb 0x5a04dc991002d 0x14fc066404f809e 0x1fc401b82a10046) (w 0x8e3f5856d0f9a 0x165a01bc8850ad9 0xe3c23140b7836e 0x31642f81748177)) (q (w 0x36a063c0c10ce1 0x14b2012c06f004a 0xc3406d40c985ae 0xb8c067c3c1019b) (w 0x107401540db85c2 0x212015c32d0b36 0x1b2042c33d09de 0x237c47c81810322))) (q (q (w 0x3a6000801680db 0x1dd2077c4f101b9 0x2042b9405980b2 0x1e6a040c16f071a) (w 0x3ce33287f90fde 0x9424e86030a45 0x30433d402580de 0x161413b803480df)) (q (w 0x15a418540358c2a 0x175c06d801481ef 0x209c07940db8f86 0x25c3f5880f073e) (w 0x203c1cf80aa81e7 0x3e608681110fd6 0x27207dc1c50cf1 0x3e204ec69b0d12))))) (q (q (q (q (w 0x16d400a40db81b6 0x36c17340f983ca 0x193c2b487ee81b7 0x22ac32040fd8e36) (w 0x1e3400b80e50206 0xcf420d816f0772 0x13bc35684d50096 0x15b418683c10b3e)) (q (w 0x794157839f0f9a 0x203c088805901fa 0x36c41588af0fd6 0x17f400b404b80e2) (w 0xc3418782b901fb 0x20cc12b80d303c2 0x1fac2c480f7106a 0x203c02580ab01a7))) (q (q (w 0x44406d80590fd6 0x43408880f3021a 0x5bc01686bc8097 0x1a7400080170f3e) (w 0x12c3b787150d82 0x36c02c8111021a 0x4440cd896c805b 0xb6173802d0097)) (q (w 0x1f342b680cf0155 0x203c088810d073e 0x1adc35140ab8fd6 0x12a067c6470cce) (w 0x3c42af404b8156 0x11640fa40ab8f9a 0x2ac3c6831f0c8a 0x18c3cd40ab819e)))) (q (q (q (w 0x152031c0ab0d4e 0x6fc3bb8773073e 0x1e32025c02d0096 0x4441cf87cd00aa) (w 0x1fa41ef859e80ab 0x1d24277830d0782 0x35c2a787cd0ada 0x12c02a86610f62)) (q (w 0x434031810d0222 0xb40df40558222 0x38202ac055005b 0x1c5402c816f005a) (w 0x400b81110f3e 0xbea000c0550096 0x261c421800d003a 0x14c0e782530032))) (q (q (w 0xc341c0400d80da 0x226c00a82650032 0xf400681ed0062 0x221200cc1110002) (w 0x10243e683c1019a 0xe7c00ec7eb101e 0xd6c3688554805b 0x4443f5880f005a)) (q (w 0x6600c802d821a 0x1c7c34883d501dd 0xd6c02b81d48063 0x14b436680a28097) (w 0x3426b8445004a 0x9601e849d0a8e 0xa6422786410151 0x624072810311e6))))))) (q (q (q (q (q (q (w 0x14e16580710166 0x2b42c0808f01f5 0xc400a839f013a 0xbc40df843508de) (w 0x64012805310aa 0x960008111021a 0x3742eb81e50a6d 0x226c1e084ef0aaa)) (q (w 0x208426b84190bf6 0x44401e8547001a 0x940008019037e 0x99405f400d805a) (w 0x433785690b2e 0x960e7886a8033 0x136419e89330521 0x19fa016c82b115e))) (q (q (w 0x8dc016841b017e 0x5bc18782130196 0x1c40c38025002e 0x6ea016c1e5007a) (w 0x2043b24031839e 0xc340188017061e 0x34c204840d0f42 0x203c2ba8019005a)) (q (w 0x44402c87eb09f6 0xb60068001021a 0x15d40b780b70c01 0x2f4043405389f6) (w 0x19fc1e7831d0a9e 0xd4c02986a30cba 0x15b43e6861b05be 0x9400b80190f86)))) (q (q (q (w 0xb400a8165073e 0x3402c8517007a 0x9608681110002 0x87c061859b0821) (w 0x209a016c1cf00f6 0x15638f86910ad2 0x30c1ea893b052d 0x14c0db855f1066)) (q (w 0x18ac27d8575071a 0x1e42029c0550f86 0x14c35187af104e 0x402c802d002e) (w 0x960068025021a 0x191c41f80d70d2d 0xfdc0588674805b 0x14c19e803480a7))) (q (q (w 0x1f34100830d002a 0x203c2aa83c1073e 0x3401287eb0fe2 0xd6000810d0222) (w 0xb42af83d50aa9 0xb63f5880f06b6 0x94088810d006a 0xf64133869a804b)) (q (w 0x8dc07a8023083e 0xc3c1098015073a 0xdd40188033002e 0x15b43e6830d0b8a) (w 0x164178839f06a6 0x34088803d086a 0x640f287c30c36 0x401281bf021a))))) (q (q (q (q (w 0x19d418b86448033 0x161419e801507ee 0xe7c10087cd050e 0x203c00c85550782) (w 0x44400687eb0fe2 0x401281bf021a 0x3d403086668033 0x5c1878213002a)) (q (w 0xc340df803103ca 0xe7c02a856d0f9a 0x34012801900b2 0x64016810d0002) (w 0xf5a000c10d0222 0x3041cb800d8876 0x1fc407f8015073e 0x1dcc33d87eb09f6))) (q (q (w 0x1c5407c81be802b 0x6000867b002a 0x5a00ac39500c1 0x1e400b401982f6) (w 0x9603a80168047 0x5a016c19d00f9 0x6740c24031835e 0xf60bc8016806b)) (q (w 0x5a029c1c7002d 0x70c00b405580f6 0x16648f801680af 0x14e2031c769002d) (w 0x16dc00b406d833a 0x1e6108801680eb 0x5a01dc03b002d 0x216400b40438086)))) (q (q (q (w 0x1f62cc801680f7 0x5a040c43d002d 0x21fc00b4087918a 0x2760ce8570811f) (w 0x60a051c19d0545 0x2400b40a9833a 0x2ae1b080168013 0x5a058c275002d)) (q (w 0x67407640b388d2 0x2fe4808016816f 0x5a061c343002d 0x24400b408b8116) (w 0x2be05780168123 0x5a041c083002d 0xb2400b40cd8706 0x1ce0398016819f))) (q (q (w 0x5a04cc099002d 0xefc00b40a7814e 0x35e0b4801681a7 0x5a020c041002d) (w 0x5f400b40db81be 0x37e0de801681bb 0x1be200bc8f1002d 0xf2413c40898112)) (q (w 0x115c46084ca81c3 0x1c24458851500d6 0x10343f783c1061a 0x193437f839b02ae) (w 0x186c2eb866d0222 0x1a2035c0010f86 0xdd43598033083e 0x1fbc18687090b8a)))))) (q (q (q (q (q (w 0xe4402d8071055e 0x3842eb80a50dfa 0x1ac0df82090f86 0x1934086868f0dfe) (w 0xce000866d0222 0xcc02dc09f0e19 0x1bfc336810d0d1e 0x44432680890002)) (q (w 0x608a80010dfe 0x1fa019c7f5018d 0x1a6000870f03ca 0x83c1ca800d0181) (w 0x3fc3f8867111de 0x29439784fb0fd6 0x360008069037e 0x3fc39780650e49))) (q (q (w 0xa74059406989f6 0x3400086f480d7 0x1e416a88be8003 0x3600082dd046a) (w 0x203cc1470001 0x56400040198032 0x226075800080ff 0x204fc0e70001)) (q (w 0x36400040c1845a 0x3660718000818f 0x2070c22f0001 0x8c400040e38466) (w 0x39e11a800081cb 0x202ec05d0001 0x90c000403d807a 0x3b60bb800081d7)))) (q (q (q (w 0x2077c24d0001 0x1b400040f38456 0x3d6102800080db 0x207bc63b0001) (w 0x2e400040f990ea 0x3ee10380008173 0x203dc07b0001 0x254000407d80fa)) (q (w 0x4062d08000812b 0x2081c6490001 0x274000408f811e 0x28e0518000813b) (w 0x2082c2590001 0x2c400040ab8156 0x42e31880008163 0x2087c5e10001))) (q (q (w 0x2dc000409b8136 0x45e14f8000816f 0x208cc2cf0001 0x2fc000411b85d2) (w 0x4761598000817f 0x2026c04d0001 0x2bc000411f8586 0x4861638000815f)) (q (w 0x2067c0cf0001 0x264000407380e6 0x29e05380008133 0x2069c0d30001) (w 0xb7400040138026 0x4be0e480008253 0x2020c0410001 0x3c00040db81b6))))) (q (q (q (q (w 0x2e0058000801f 0x2022c0450001 0x18c0044001809e 0x76c0264009812a) (w 0x14c06180db00fe 0xf402e81210092 0x35c01480b2807b 0x8c00440298046)) (q (w 0x2e409480e7024a 0x8e465807a8013 0x2024c1110435 0x13e06e80cf004a) (w 0x1c4004803d0115 0x224004c04f05b2 0x48c097403d9162 0x3e404781eb004a))) (q (q (w 0x6641e080b50772 0x224033839f0ada 0x22402780a5007a 0x213403740539162) (w 0xa2c37f80a51056 0x14c031c7730e86 0x113201ec0a5007a 0x204186803d131a)) (q (w 0x14e06e8055015e 0x1ca2037c5170089 0x154029806f014e 0xfc4d0852e80a7) (w 0x1e40b58821094a 0x1cda01fc11b01c2 0x1ca4037c7270176 0x9404d803f014e)))) (q (q (q (w 0x10c0298023024e 0x6406e804f01b2 0x8e01e88b1014a 0x22cc07e81d90191) (w 0x234194403f80aa 0x1ac01488b3007e 0xc07e402980aa 0xc342c483090ff2)) (q (w 0x22141c087eb0ada 0xa406380cb014a 0x1ac013805f01e6 0x1cc066807500aa) (w 0x1ca2001c03d0046 0xe011800301d2 0xe7c05a87f50711 0x1fc405280250212))) (q (q (w 0x10a417040238fd6 0x2940118041007f 0x175c009803d1162 0xfa011c0030f86) (w 0x8c06387c30bae 0x18c009803d014a 0x1ba011c003014a 0x1f0c2eb80a50092)) (q (w 0x18c01e80030046 0x1aa001c0a50006 0x17c0008075004e 0x21a011c05500e6) (w 0x3a013c101034e 0x2440698099031a 0x84018803b032e 0x4a401c8027019e))))))))) (q (q (q (q (q (w 0x6400080b10156 0x1fd401740018006 0x23c0128106801f 0x8605a80bd01f2) (w 0x77c026833d001d 0x3fc08a8021041a 0xc195806709f6 0x416c8009014a)) (q (w 0x382000c0891162 0x3dc02c80990f76 0x2044ce832d03ba 0x2bc03e809b017e) (w 0x44c08a80550032 0x54c042802e8013 0x3cc014802b11de 0x1d406682850182))) (q (q (w 0x1cc01181150012 0x22c4052800300aa 0xcc05240018002 0xcac00087eb0fe2) (w 0x352000c003022a 0x2001c0e3046e 0x2c0df4009837e 0x66000805d001f)) (q (w 0x2c02b80eb0609 0x400c80170012 0x4cc00581208013 0x38a004c0010012) (w 0xc200bc05500b2 0x264082819708a2 0x400c800b023e 0x2c08f80090006)))) (q (q (q (w 0x40df80010032 0xc099800e8007 0x37c09540038002 0x36404f800100ba) (w 0x4001800f0013 0x4b410a81028007 0x2a007c0030266 0x3bc00d40198106)) (q (w 0x3408f80e3046e 0x2c02e80170032 0x40058009001e 0x600081bf0006) (w 0xe30e88310341 0x2a2004c0150ce1 0x48c08e400b81da 0x40168852801b))) (q (q (w 0x7440998034801f 0x1c00ac09d023a 0x29400486f4802f 0x6608b800c8013) (w 0x1d3433288d3008d 0xe7c00f401b8ff2 0x6c3bd401f814a 0x46415c88370037)) (q (w 0x39437282371176 0x45c088800f005a 0x64009801f021a 0x32007c0090002) (w 0x2e00080fb0016 0x2c006c013003d 0x7a00cc00f0012 0x3c0098019016e))))) (q (q (q (q (w 0x622007c0090002 0x19ea00cc4d30576 0x6c07880c500c2 0x7c1cf82c50572) (w 0x4c0cd80a5012e 0x6dc04980028037 0x7c16284850032 0x47400d81670026)) (q (w 0x3c0888007021a 0x1c00a80090002 0xe000800f000a 0x2400180890019) (w 0x14422781ec8007 0xb2c0c4827704da 0x2b437f40058026 0xe7c44287eb003a))) (q (q (w 0x4340018005014a 0x41a002c0090026 0x2214412856d0722 0x14009800b021a) (w 0x2400186c7014a 0x15b40688044800f 0x1b445d80a5073e 0x1f0c30d8013021a)) (q (w 0x2400380050002 0x400286c7002e 0xe443db40038006 0x1d843b6869b0cf2) (w 0x22143e182c10bae 0xc0658089018e 0x4540048013014a 0x160df80038012)))) (q (q (q (w 0xc0df80690001 0x264db8064800f 0x1e37a80070ce1 0x3d403b812712b1) (w 0xc04482cb0142 0x243b9400b8d8e 0x44402540098cf6 0x1c0528013021a)) (q (w 0xdc044800b001b 0x2941cf80050012 0x1c08680010026 0xb344bc80a28017) (w 0x43c044800d0022 0x15b41e088850216 0x2941cf80050012 0x434000800b0026))) (q (w 0x1c08a80070006 0x1bfc009805a8003 0x434000868f0cda 0x38115000e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h28 h31 h32 h55 h59 h60 h61 h64 h76 h79 h80 h91 h95 h97 h107 h111 h123 h124 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2545963 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u82 Z1325 82),Z2435,Z3813⟩,⟨Z363,(R u98 Z1742 98),Z2733,(R Z3935 u76 76)⟩,⟨(R u80 (R u79 Z751 79) 80),Z1997,Z3010,(R Z4042 u91 91)⟩,⟨Z1070,Z2188,Z3578,Z4144⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1470 u31 31) u61 61),(R Z2537 u97 97),Z3861⟩,⟨(R u65 Z447 65),(R u34 Z1800 34),Z2783,Z3954⟩,⟨(R u82 (R u65 Z859 65) 82),Z2034,Z3221,(R Z4065 u32 32)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R (R Z2274 u76 76) u107 107) u124 124),Z3644,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z227 65),Z1527,(R (R Z2619 u55 55) u59 59),Z3885⟩,⟨Z532,Z1867,Z2901,Z3999⟩,⟨Z934,Z2076,Z3327,Z4104⟩,⟨(R Z1208 u32 32),Z2329,Z3716,(R Z1208 u32 32)⟩⟩,⟨⟨Z310,Z1552,(R u60 Z2665 60),Z3914⟩,⟨Z654,(R u34 Z1922 34),Z2946,Z4024⟩,⟨(R u82 Z1009 82),(R u34 Z2128 34),Z3458,Z4124⟩,⟨Z1236,Z2362,Z3763,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1337,(R (R Z2458 u16 16) u64 64),Z3828⟩,⟨(R Z378 u16 16),Z1754,(R (R Z2748 u119 119) u125 125),Z3941⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R Z2009 u111 111) u119 119),(R u127 (R u123 Z3055 123) 127),(R Z4046 u91 91)⟩,⟨Z1075,(R Z2195 u59 59),Z3593,Z4152⟩⟩,⟨⟨(R u65 Z130 65),Z1479,(R u34 (R u18 Z2557 18) 34),Z3868⟩,⟨Z455,(R u34 Z1815 34),Z2794,Z3958⟩,⟨(R u18 (R Z900 u2 2) 18),Z2043,(R (R Z3225 u125 125) u128 128),(R Z4070 u32 32)⟩,⟨Z1158,(R Z2299 u61 61),Z3670,Z1158⟩⟩,⟨⟨(R u65 Z237 65),Z1532,(R u123 Z2628 123),Z3899⟩,⟨(R (R Z590 u16 16) u28 28),Z1886,(R (R Z2909 u119 119) u128 128),Z4007⟩,⟨Z950,Z2088,Z3335,Z4110⟩,⟨Z1214,Z2333,Z3724,Z1214⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1654 u95 95) u128 128),Z2692,(R Z3921 u76 76)⟩,⟨(R u79 Z659 79),(R u98 Z1937 98),(R u123 Z2954 123),Z4028⟩,⟨Z1025,(R u98 Z2148 98),Z3495,Z4129⟩,⟨Z1267,Z2369,Z3774,Z1267⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1367 u31 31) u59 59),(R u80 Z2474 80),Z3833⟩,⟨(R u1 Z415 1),Z1768,Z2755,Z3945⟩,⟨(R u80 (R u79 Z811 79) 80),Z2014,(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64),(R Z4054 u107 107)⟩,⟨(R u82 Z1103 82),Z2230,Z3613,Z4157⟩⟩,⟨⟨(R Z165 u2 2),(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3876⟩,⟨(R (R Z507 u66 66) u76 76),(R u98 Z1837 98),Z2859,(R Z3983 u91 91)⟩,⟨(R u82 Z909 82),Z2047,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4074 u32 32)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2309,Z3683,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z261,Z1536,(R u123 Z2635 123),(R Z3903 u32 32)⟩,⟨Z627,Z1898,Z2922,Z4012⟩,⟨(R Z967 u91 91),Z2109,Z3359,(R Z4115 u107 107)⟩,⟨Z1222,Z2343,Z3738,Z1222⟩⟩,⟨⟨(R u79 Z341 79),(R u34 (R u1 Z1669 1) 34),Z2706,(R (R Z3925 u32 32) u76 76)⟩,⟨Z669,Z1958,(R u60 Z2966 60),Z4033⟩,⟨Z1039,(R u98 Z2163 98),Z3539,Z4134⟩,⟨(R Z1285 u91 91),Z2377,Z3789,(R Z1285 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1447,Z2488,Z3854⟩,⟨(R u1 Z426 1),Z1791,Z2773,(R Z3950 u107 107)⟩,⟨(R u80 (R Z829 u76 76) 80),Z2021,(R (R Z3198 u61 61) u64 64),Z4060⟩,⟨(R u82 Z1115 82),(R u60 Z2240 60),Z3635,Z4162⟩⟩,⟨⟨(R u1 Z205 1),Z1506,Z2598,Z3881⟩,⟨Z516,Z1852,(R (R Z2883 u55 55) u64 64),Z3994⟩,⟨(R u82 (R Z916 u66 66) 82),Z2059,Z3320,(R Z4081 u107 107)⟩,⟨Z1185,(R (R Z2325 u111 111) u125 125),Z3697,Z1185⟩⟩,⟨⟨Z303,Z1545,(R u60 Z2652 60),Z3909⟩,⟨(R u79 Z647 79),Z1905,(R (R Z2938 u59 59) u61 61),(R Z4019 u32 32)⟩,⟨(R u82 Z998 82),(R (R Z2116 u97 97) u107 107),Z3432,(R Z4119 u107 107)⟩,⟨Z1228,Z2357,Z3759,Z1228⟩⟩,⟨⟨Z345,(R u98 Z1736 98),(R (R Z2722 u55 55) u61 61),(R Z3930 u76 76)⟩,⟨(R Z695 u16 16),(R Z1984 u55 55),(R u60 Z2978 60),(R Z4038 u91 91)⟩,⟨Z1063,Z2177,Z3572,Z4138⟩,⟨(R u18 Z1306 18),(R u63 Z2390 63),Z3801,(R u18 Z1306 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1329 82),Z2446,Z3823⟩,⟨Z372,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2736,(R Z3936 u76 76)⟩,⟨(R u80 (R u79 Z752 79) 80),(R (R Z2005 u111 111) u119 119),(R Z3013 u124 124),(R Z4043 u91 91)⟩,⟨Z1071,(R Z2191 u59 59),Z3579,Z4146⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1471 u31 31) u61 61),(R Z2538 u97 97),Z3862⟩,⟨(R u65 Z449 65),(R u34 Z1801 34),Z2787,Z3955⟩,⟨(R u82 (R u65 Z862 65) 82),Z2039,Z3222,(R Z4067 u32 32)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2276,Z3647,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z231 65),Z1528,(R (R Z2620 u55 55) u59 59),Z3886⟩,⟨(R Z534 u15 15),Z1875,Z2904,Z4000⟩,⟨Z935,Z2077,Z3328,Z4105⟩,⟨Z1210,Z2330,Z3718,Z1210⟩⟩,⟨⟨(R u79 Z328 79),(R u80 Z1644 80),Z2670,Z3915⟩,⟨(R u79 Z656 79),Z1929,Z2947,Z4025⟩,⟨(R u82 Z1011 82),(R u34 Z2134 34),Z3488,Z4126⟩,⟨Z1247,Z2363,Z3764,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R Z2459 u16 16) u64 64),Z3829⟩,⟨(R u80 Z399 80),Z1763,(R (R Z2750 u119 119) u125 125),Z3942⟩,⟨(R u80 (R u79 Z805 79) 80),(R (R Z2010 u111 111) u119 119),(R (R u123 (R (R Z3068 u91 91) u107 107) 123) u124 124),(R Z4047 u91 91)⟩,⟨Z1076,(R Z2196 u59 59),Z3594,Z4153⟩⟩,⟨⟨Z139,Z1481,(R u34 (R u18 Z2561 18) 34),Z3873⟩,⟨Z471,(R u98 Z1826 98),Z2802,Z3960⟩,⟨(R u82 Z902 82),Z2044,(R (R Z3226 u125 125) u128 128),(R Z4071 u32 32)⟩,⟨Z1161,(R Z2300 u61 61),Z3675,Z1161⟩⟩,⟨⟨(R u65 Z238 65),Z1533,(R u123 Z2629 123),Z3900⟩,⟨Z618,Z1892,(R (R Z2910 u119 119) u128 128),Z4008⟩,⟨Z962,Z2089,Z3337,Z4111⟩,⟨Z1215,Z2339,Z3733,Z1215⟩⟩,⟨⟨(R u79 Z335 79),(R u34 (R u1 Z1663 1) 34),(R Z2697 u124 124),(R Z3922 u76 76)⟩,⟨(R u79 Z660 79),(R u98 Z1942 98),Z2958,Z4029⟩,⟨Z1027,(R u98 Z2151 98),Z3496,Z4130⟩,⟨Z1268,Z2371,Z3784,Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z1443 u76 76) u91 91) u124 124),(R u80 Z2476 80),Z3835⟩,⟨(R u1 Z417 1),Z1769,Z2757,(R Z3946 u32 32)⟩,⟨(R u80 (R u79 Z812 79) 80),Z2017,(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64),Z4055⟩,⟨(R u82 Z1107 82),(R u60 Z2231 60),Z3620,Z4158⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3877⟩,⟨(R (R Z511 u66 66) u76 76),(R u98 Z1838 98),Z2871,(R Z3984 u91 91)⟩,⟨(R u82 Z910 82),Z2051,Z3317,(R Z4075 u32 32)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2311,Z3684,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z262,Z1539,(R u123 Z2640 123),Z3906⟩,⟨Z628,(R Z1900 u97 97),(R (R Z2933 u59 59) u61 61),Z4016⟩,⟨(R Z969 u91 91),(R (R Z2112 u97 97) u107 107),Z3397,(R Z4116 u107 107)⟩,⟨Z1223,Z2344,Z3739,Z1223⟩⟩,⟨⟨Z342,(R u34 Z1719 34),Z2707,(R Z3926 u76 76)⟩,⟨Z678,(R Z1979 u55 55),(R u60 Z2968 60),(R Z4034 u91 91)⟩,⟨Z1051,Z2166,Z3540,Z4135⟩,⟨Z1288,Z2381,Z3791,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1452,Z2499,Z3858⟩,⟨(R u65 Z441 65),(R (R Z1794 u97 97) u107 107),Z2778,Z3951⟩,⟨(R u18 (R u1 Z836 1) 18),Z2026,(R (R Z3199 u61 61) u64 64),Z4061⟩,⟨(R u82 Z1120 82),(R u60 Z2242 60),Z3639,Z4164⟩⟩,⟨⟨(R u1 Z206 1),Z1507,Z2604,Z3882⟩,⟨Z520,Z1854,(R (R Z2884 u55 55) u64 64),(R Z3995 u107 107)⟩,⟨Z917,Z2063,Z3323,Z4085⟩,⟨Z1188,(R (R Z2326 u111 111) u125 125),Z3703,Z1188⟩⟩,⟨⟨Z304,Z1546,Z2653,Z3911⟩,⟨(R u79 Z648 79),(R u34 Z1906 34),(R u123 Z2940 123),Z4020⟩,⟨(R u82 Z999 82),Z2117,Z3434,(R Z4120 u107 107)⟩,⟨Z1231,Z2358,Z3760,Z1231⟩⟩,⟨⟨(R u79 Z346 79),(R u98 Z1737 98),(R (R Z2724 u55 55) u61 61),(R Z3931 u76 76)⟩,⟨(R u80 Z701 80),Z1985,Z2990,(R (R Z4039 u91 91) u107 107)⟩,⟨Z1064,Z2179,Z3574,Z4140⟩,⟨(R u82 Z1316 82),(R u63 Z2394 63),Z3803,(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1332 82),(R Z2456 u64 64),Z3826⟩,⟨(R Z374 u16 16),Z1746,Z2745,(R Z3937 u76 76)⟩,⟨(R u80 (R u79 Z755 79) 80),(R Z2006 u111 111),(R Z3015 u124 124),(R Z4044 u91 91)⟩,⟨Z1072,(R Z2193 u59 59),Z3589,Z4147⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1473 u31 31) u61 61),(R Z2539 u97 97),Z3863⟩,⟨(R u65 Z450 65),(R u34 Z1802 34),Z2788,Z3956⟩,⟨(R u82 (R u65 Z864 65) 82),Z2040,Z3223,(R (R Z4068 u32 32) u107 107)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2281,Z3651,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z232 65),Z1529,(R u123 Z2622 123),(R Z3895 u76 76)⟩,⟨(R (R (R Z562 u76 76) u91 91) u107 107),Z1880,(R (R Z2906 u119 119) u128 128),Z4004⟩,⟨Z937,Z2083,Z3331,Z4107⟩,⟨Z1212,Z2331,Z3719,Z1212⟩⟩,⟨⟨(R u79 Z331 79),(R u80 Z1646 80),Z2679,Z3917⟩,⟨(R u79 Z657 79),(R u98 Z1932 98),(R u123 Z2952 123),Z4026⟩,⟨Z1021,Z2140,Z3489,Z4127⟩,⟨Z1248,Z2365,Z3765,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R Z2460 u16 16) u64 64),Z3830⟩,⟨Z402,Z1764,(R (R Z2752 u119 119) u125 125),Z3943⟩,⟨(R u80 (R u79 Z806 79) 80),Z2011,(R u60 Z3085 60),(R Z4049 u91 91)⟩,⟨(R u18 Z1087 18),(R u60 Z2226 60),Z3595,Z4154⟩⟩,⟨⟨Z146,Z1490,(R u98 (R u82 Z2577 82) 98),Z3874⟩,⟨Z472,(R u98 Z1828 98),Z2804,Z3981⟩,⟨(R u82 Z906 82),Z2045,(R (R Z3227 u125 125) u128 128),(R Z4072 u32 32)⟩,⟨Z1167,(R Z2302 u61 61),Z3680,Z1167⟩⟩,⟨⟨(R u65 Z239 65),Z1534,Z2630,(R Z3901 u91 91)⟩,⟨Z624,Z1893,Z2912,Z4010⟩,⟨(R Z964 u91 91),Z2096,Z3339,Z4113⟩,⟨Z1216,Z2341,Z3735,Z1216⟩⟩,⟨⟨Z336,(R u34 (R u1 Z1666 1) 34),(R Z2699 u124 124),(R (R Z3923 u76 76) u91 91)⟩,⟨Z663,(R u98 Z1943 98),(R Z2963 u125 125),Z4030⟩,⟨Z1037,(R u98 Z2157 98),Z3536,Z4132⟩,⟨Z1280,Z2374,Z3786,Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z1444 u76 76) u91 91) u124 124),(R u80 Z2479 80),Z3837⟩,⟨(R u1 Z420 1),Z1778,Z2761,Z3947⟩,⟨(R u80 (R u79 Z813 79) 80),Z2019,(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64),Z4056⟩,⟨(R u82 Z1109 82),(R u60 Z2233 60),Z3632,Z4159⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),(R (R Z1499 u95 95) u125 125),Z2594,Z3878⟩,⟨Z512,(R u98 Z1839 98),(R (R Z2880 u55 55) u64 64),(R Z3987 u32 32)⟩,⟨(R u82 Z912 82),Z2054,Z3318,(R Z4076 u32 32)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2320,Z3686,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R Z298 u66 66),Z1541,(R Z2643 u119 119),(R Z3907 u107 107)⟩,⟨Z638,(R Z1901 u97 97),(R (R Z2934 u59 59) u61 61),(R Z4017 u91 91)⟩,⟨(R u18 Z974 18),(R (R Z2114 u97 97) u107 107),Z3427,(R Z4117 u107 107)⟩,⟨Z1224,Z2345,Z3756,Z1224⟩⟩,⟨⟨(R u79 Z343 79),(R u34 (R Z1729 u2 2) 34),Z2710,(R Z3928 u76 76)⟩,⟨Z681,(R Z1982 u55 55),(R u60 Z2969 60),(R (R Z4035 u32 32) u91 91)⟩,⟨Z1053,Z2171,Z3543,Z4136⟩,⟨(R u18 Z1293 18),(R u63 Z2385 63),Z3794,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1453,Z2511,Z3859⟩,⟨(R u65 Z443 65),(R (R Z1796 u97 97) u107 107),Z2781,Z3952⟩,⟨(R u18 (R u1 Z838 1) 18),Z2029,(R (R Z3200 u61 61) u64 64),Z4062⟩,⟨Z1129,(R (R (R Z2272 u76 76) u107 107) u124 124),Z3641,Z4166⟩⟩,⟨⟨(R u1 Z207 1),Z1508,(R (R Z2615 u55 55) u59 59),Z3883⟩,⟨Z522,Z1862,Z2897,(R Z3996 u107 107)⟩,⟨Z922,Z2064,Z3324,Z4097⟩,⟨Z1189,(R Z2327 u125 125),Z3704,Z1189⟩⟩,⟨⟨Z306,Z1547,(R u60 Z2655 60),Z3912⟩,⟨Z650,(R u34 Z1910 34),(R u123 Z2941 123),Z4022⟩,⟨(R u82 Z1000 82),(R u34 Z2119 34),Z3437,(R Z4121 u107 107)⟩,⟨Z1234,Z2359,Z3761,Z1234⟩⟩,⟨⟨Z349,(R u98 Z1739 98),(R (R Z2726 u55 55) u61 61),(R Z3933 u76 76)⟩,⟨(R u80 Z713 80),Z1988,Z2997,(R Z4040 u91 91)⟩,⟨Z1065,Z2183,Z3575,Z4142⟩,⟨(R u82 Z1319 82),(R u63 Z2396 63),Z3805,(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1334 82),(R Z2457 u16 16),Z3827⟩,⟨(R Z377 u16 16),Z1751,(R (R Z2747 u119 119) u125 125),(R Z3939 u76 76)⟩,⟨(R u79 Z761 79),(R (R Z2008 u111 111) u119 119),(R Z3017 u124 124),(R Z4045 u91 91)⟩,⟨Z1074,(R Z2194 u59 59),Z3591,Z4148⟩⟩,⟨⟨(R u65 Z129 65),Z1478,(R u34 (R u18 Z2551 18) 34),Z3866⟩,⟨(R u65 Z452 65),(R u34 Z1811 34),Z2793,Z3957⟩,⟨(R u82 (R u65 Z866 65) 82),Z2042,(R (R Z3224 u125 125) u128 128),(R Z4069 u32 32)⟩,⟨Z1156,(R Z2297 u61 61),Z3661,Z1156⟩⟩,⟨⟨(R u65 Z233 65),Z1530,Z2624,Z3896⟩,⟨(R (R Z588 u16 16) u28 28),Z1881,(R (R Z2907 u119 119) u128 128),Z4006⟩,⟨Z949,Z2086,Z3333,Z4109⟩,⟨Z1213,Z2332,Z3722,Z1213⟩⟩,⟨⟨Z333,(R u80 Z1649 80),Z2680,(R Z3918 u76 76)⟩,⟨(R u79 Z658 79),(R u98 Z1936 98),(R u123 Z2953 123),Z4027⟩,⟨Z1023,(R u98 Z2145 98),Z3491,Z4128⟩,⟨Z1251,Z2367,Z3773,Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R Z2461 u16 16) u64 64),Z3831⟩,⟨Z406,Z1766,Z2753,(R Z3944 u91 91)⟩,⟨(R u80 (R u79 Z807 79) 80),Z2013,(R (R u60 (R Z3092 u59 59) 60) u64 64),(R Z4050 u32 32)⟩,⟨(R u18 Z1089 18),(R u60 Z2229 60),Z3596,Z4155⟩⟩,⟨⟨Z158,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3875⟩,⟨(R (R Z506 u66 66) u76 76),(R u98 Z1829 98),Z2805,Z3982⟩,⟨(R u82 Z907 82),Z2046,(R Z3228 u125 125),(R Z4073 u32 32)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2307,Z3682,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z249,Z1535,(R u123 Z2634 123),Z3902⟩,⟨Z626,Z1894,Z2920,Z4011⟩,⟨Z966,Z2097,Z3341,(R Z4114 u107 107)⟩,⟨Z1217,Z2342,Z3737,Z1217⟩⟩,⟨⟨(R u79 Z340 79),(R u34 (R u1 Z1668 1) 34),Z2700,(R Z3924 u76 76)⟩,⟨Z664,(R u98 Z1948 98),Z2965,Z4031⟩,⟨Z1038,(R u98 Z2160 98),Z3538,Z4133⟩,⟨(R Z1282 u91 91),Z2375,Z3787,(R Z1282 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z1445 u76 76) u91 91) u124 124),(R (R Z2482 u111 111) u128 128),Z3848⟩,⟨(R u1 Z421 1),Z1779,Z2762,Z3949⟩,⟨(R u80 Z817 80),Z2020,Z3177,Z4058⟩,⟨(R u82 Z1113 82),Z2236,Z3633,Z4161⟩⟩,⟨⟨(R u1 Z200 1),Z1500,Z2597,Z3880⟩,⟨Z515,Z1850,(R (R Z2881 u55 55) u64 64),(R Z3988 u32 32)⟩,⟨(R u82 Z914 82),Z2057,Z3319,(R Z4078 u32 32)⟩,⟨Z1182,(R (R Z2323 u111 111) u125 125),Z3690,Z1182⟩⟩,⟨⟨Z300,Z1542,Z2647,Z3908⟩,⟨(R u79 Z645 79),(R Z1903 u97 97),(R (R Z2935 u59 59) u61 61),Z4018⟩,⟨(R u82 Z997 82),(R Z2115 u97 97),Z3428,(R Z4118 u107 107)⟩,⟨Z1226,Z2356,Z3758,Z1226⟩⟩,⟨⟨(R u79 Z344 79),(R u98 Z1735 98),(R (R Z2721 u55 55) u61 61),(R (R Z3929 u76 76) u107 107)⟩,⟨Z690,(R Z1983 u55 55),(R u60 Z2977 60),(R Z4036 u91 91)⟩,⟨Z1057,Z2174,Z3547,Z4137⟩,⟨(R u18 Z1297 18),(R u63 Z2388 63),Z3799,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1469 u31 31) u61 61),Z2513,Z3860⟩,⟨(R u65 Z446 65),Z1799,Z2782,Z3953⟩,⟨(R u18 (R u1 Z840 1) 18),Z2031,(R (R Z3201 u61 61) u64 64),Z4064⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R (R Z2273 u76 76) u107 107) u124 124),Z3642,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z212 1),Z1510,(R (R Z2616 u55 55) u59 59),Z3884⟩,⟨Z528,Z1866,Z2898,Z3998⟩,⟨Z926,Z2065,Z3325,(R Z4103 u107 107)⟩,⟨Z1192,(R (R Z2328 u111 111) u125 125),Z3710,Z1192⟩⟩,⟨⟨Z307,Z1551,(R u60 Z2656 60),Z3913⟩,⟨Z652,(R u34 Z1916 34),(R u123 Z2942 123),(R Z4023 u107 107)⟩,⟨(R u82 Z1007 82),(R u34 Z2125 34),Z3439,(R Z4123 u107 107)⟩,⟨Z1235,Z2361,Z3762,Z1235⟩⟩,⟨⟨Z359,(R u98 Z1740 98),Z2732,(R Z3934 u76 76)⟩,⟨Z722,Z1991,Z2998,(R Z4041 u91 91)⟩,⟨Z1069,Z2185,Z3577,Z4143⟩,⟨(R u82 Z1323 82),(R u63 Z2399 63),Z3806,(R u82 Z1323 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
