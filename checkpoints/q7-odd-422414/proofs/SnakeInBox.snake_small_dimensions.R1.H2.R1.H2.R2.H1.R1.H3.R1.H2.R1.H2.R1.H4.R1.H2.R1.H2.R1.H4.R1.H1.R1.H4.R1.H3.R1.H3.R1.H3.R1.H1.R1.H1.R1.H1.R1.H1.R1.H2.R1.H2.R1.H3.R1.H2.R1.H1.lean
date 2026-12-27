import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2500204 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11342766217) (lf 122609573945543) (lf 136905641074869)) (node (lf 43433863553039) (lf 1450033) (lf 7852433429) (lf 3211569)) (node (lf 117110136348821) (lf 16711606425) (lf 6241804315) (lf 3506535)) (node (lf 8117414155484147122316) (lf 118211393151111) (lf 13282196226605859799080) (lf 123155772080156))) (node (node (lf 13355786375) (lf 102816082665643) (lf 62128917192781) (lf 2056415)) (node (lf 783705509597364358) (lf 132503030800529) (lf 1540279456911474710) (lf 3375425)) (node (lf 100615582834835) (lf 103916399648923) (lf 123160135041180) (lf 3473779)) (node (lf 270361) (lf 14027399367) (lf 1630362445917274154) (lf 136351656640566))) (node (node (lf 2885804043) (lf 4094042157) (lf 123709085556881) (lf 3449251)) (node (lf 114910844690577) (lf 102816485367955) (lf 48934106603545) (lf 3359055)) (node (lf 10805780631) (lf 4094074909) (lf 123709890961617) (lf 3441023)) (node (lf 1417385) (lf 12175328513094859710474) (lf 132507057873101) (lf 1687630))) (node (node (lf 86321394720907) (lf 26941189349391) (lf 5839151123) (lf 3440927)) (node (lf 12013707411) (lf 12685058197) (lf 123709622509769) (lf 3391835)) (node (lf 3959644179) (lf 1630279) (lf 1612345848116297766) (lf 1179664)) (node (lf 100617059360903) (lf 13758980237) (lf 132507057856689) (lf 131957099724906)))) (node (node (node (lf 9799024774) (lf 1384585) (lf 122609439662223) (lf 2039929)) (node (lf 3154239495) (lf 7583703087) (lf 14295916693) (lf 3326259)) (node (lf 1237015) (lf 136351657132200) (lf 190221686292506) (lf 3391851)) (node (lf 2214780943) (lf 963883583378350214) (lf 136904835915977) (lf 136349911810076))) (node (node (lf 11208417415) (lf 129205167038635) (lf 101553310987325458780586000) (lf 1056889)) (node (lf 927837190347636870) (lf 1080961229026295952) (lf 119311441748167) (lf 3522881)) (node (lf 118209782161559) (lf 138001260109995) (lf 14967038159) (lf 3342709)) (node (lf 794657) (lf 14564335817) (lf 138004616011947) (lf 123157785346106))) (node (node (lf 5033517067) (lf 12684992683) (lf 132505178546321) (lf 3383707)) (node (lf 7674638256168252850316) (lf 1482805) (lf 66526426882121) (lf 3490127)) (node (lf 14563942553) (lf 103916332548268) (lf 1013431976714698912) (lf 83572547584016)) (node (lf 1368103) (lf 113263389532298) (lf 131957302051020) (lf 131955757547606))) (node (node (lf 95118293082253) (lf 1360113478899417102) (lf 14363033811) (lf 3178789)) (node (lf 14161207443) (lf 170427993702422) (lf 119311441666201) (lf 3178845)) (node (lf 102264984453258) (lf 56630687948871) (lf 128108608413863) (lf 113259898847256)) (node (lf 819750800968704134) (lf 15906611405) (lf 132506990739632) (lf 1966192)))) (node (node (node (lf 1543626759) (lf 32438747504683) (lf 999913480378695822) (lf 1693423836756508760)) (node (lf 81605370723237347941498886) (lf 7583703057) (lf 14832803989) (lf 3506487)) (node (lf 3691192343) (lf 1531963) (lf 6510321749) (lf 3342701)) (node (lf 157232310435854) (lf 5436416071) (lf 1117024664621465768) (lf 1425454))) (node (node (lf 84122371432583) (lf 129205167022219) (lf 114912858316945) (lf 3162371)) (node (lf 88520417992841) (lf 3691421747) (lf 999917878962176198) (lf 3227973)) (node (lf 963853893275631750) (lf 1126003273486450842) (lf 53332555800609) (lf 3449251)) (node (lf 123705863938201) (lf 15638012041) (lf 1126029664987136202) (lf 136351925076026))) (node (node (lf 13624254603) (lf 11879686285) (lf 8855378520966094717072) (lf 3277077)) (node (lf 1543675923) (lf 7852236853) (lf 53332287332377) (lf 3359063)) (node (lf 3959660571) (lf 175930450870304) (lf 7181492323) (lf 102264245534736)) (node (lf 30239724199943) (lf 7315497035) (lf 1974385) (lf 128657893703776))) (node (node (lf 918828891648401546) (lf 97318524510351) (lf 1744981) (lf 3326245)) (node (lf 7748434236364146507923) (lf 12282388631) (lf 136903762026649) (lf 3490145)) (node (lf 121506840682651) (lf 12027664488512367419398) (lf 1044962122311188646) (lf 128653061865496)) (node (lf 1035927981531652230) (lf 44535523139599) (lf 203417436569682) (lf 1035927981531652230)))) (node (node (node (lf 4764917767) (lf 58827026554891) (lf 53331750412361) (lf 136905574121688)) (node (lf 113809185431687) (lf 97318524493969) (lf 48934106587159) (lf 3522875)) (node (lf 5838659603) (lf 1414163272303001626) (lf 123709890928797) (lf 3482023)) (node (lf 2214830097) (lf 7047094345) (lf 1925227) (lf 123157516910646))) (node (node (lf 900812294115631238) (lf 1417261) (lf 132506252353743) (lf 3260675)) (node (lf 114908697043081) (lf 3691405331) (lf 999917328870719638) (lf 3162439)) (node (lf 48929945346069) (lf 1548349) (lf 123710025212113) (lf 3416479)) (node (lf 123156108116120) (lf 7181279307) (lf 1126029114627145898) (lf 126457662455886))) (node (node (lf 11476885643) (lf 15906218125) (lf 5839167571) (lf 3490077)) (node (lf 3422740499) (lf 16443154611) (lf 103972048106303450790821912) (lf 3490135)) (node (lf 221203) (lf 1679561) (lf 1892455) (lf 126453501706256)) (node (lf 100617059377319) (lf 7315628109) (lf 13577380161132188991536) (lf 128658296356966))) (node (node (lf 1140973575) (lf 96768768688294) (lf 7852466261) (lf 3359023)) (node (lf 117108257235091) (lf 12282405017) (lf 136903761928345) (lf 3309923)) (node (lf 6936696433977169445004) (lf 127007486189767) (lf 66528037642343) (lf 100066027552796)) (node (lf 3288670217) (lf 1504246261309030414) (lf 2007157) (lf 3288670217))))) (node (node (node (node (lf 1138823) (lf 15637749927) (lf 114912858267791) (lf 16645005524)) (node (lf 3154239499) (lf 3288719405) (lf 14564368595) (lf 3162419)) (node (lf 810733705035423890) (lf 16711590041) (lf 6241738779) (lf 3178857)) (node (lf 8117414157133615890572) (lf 127007486173319) (lf 136905372803303) (lf 126454307012636))) (node (node (lf 10134610055) (lf 96218878664843) (lf 62128917192777) (lf 2048222)) (node (lf 927820697673220230) (lf 797232803100295312) (lf 1540279456911376406) (lf 3440961)) (node (lf 118207768879251) (lf 138001394393267) (lf 121510263619740) (lf 3506547)) (node (lf 6509830169) (lf 14564270279) (lf 1630361895557480490) (lf 1490998))) (node (node (lf 5033287691) (lf 7315267629) (lf 132505178579089) (lf 3482023)) (node (lf 6493974569610265067656) (lf 102816619585683) (lf 53332287348809) (lf 3408207)) (node (lf 10805780629) (lf 11658617006051033448476) (lf 123709890896033) (lf 3473791)) (node (lf 1482921) (lf 129206509478091) (lf 132507057873069) (lf 123159664394326))) (node (node (lf 95117487743115) (lf 26941189316623) (lf 5839151123) (lf 3473695)) (node (lf 14161191059) (lf 16443220149) (lf 136904298930391) (lf 3440987)) (node (lf 102814874558611) (lf 47834058006599) (lf 1612345848116068390) (lf 85772107743256)) (node (lf 127005875364007) (lf 14832771277) (lf 132507057660081) (lf 136355146301546)))) (node (node (node (lf 1105927) (lf 1908905) (lf 999913480378728646) (lf 13872528070710125199448)) (node (lf 5301723143) (lf 7583703085) (lf 14832836821) (lf 3359031)) (node (lf 1677910035) (lf 136351657132184) (lf 190221686226970) (lf 3457387)) (node (lf 1812127759) (lf 1035941177416278150) (lf 136904835915945) (lf 1277980))) (node (node (lf 13355901063) (lf 102816082649227) (lf 101553901283135817486237712) (lf 8657969249)) (node (lf 1187857) (lf 1080961228892078224) (lf 119311441748119) (lf 3547567)) (node (lf 118209782145171) (lf 138001260044443) (lf 123160269340878) (lf 3252619)) (node (lf 2214830105) (lf 15638077641) (lf 130307900137643) (lf 126456320278586))) (node (node (lf 9597722763) (lf 11611234445) (lf 132506252353681) (lf 3162383)) (node (lf 7674638256168252850312) (lf 4094074931) (lf 48934106505241) (lf 3539279)) (node (lf 14563877001) (lf 103915929829532) (lf 1013431976446263456) (lf 85771570872336)) (node (lf 30239724216359) (lf 128656552321162) (lf 131957302050988) (lf 136353804124246))) (node (node (lf 112710479126669) (lf 1360113478899384334) (lf 117661972979858) (lf 3195173)) (node (lf 12013756563) (lf 170427993604118) (lf 136903762043033) (lf 3244381)) (node (lf 1286173) (lf 47834057990151) (lf 127008828350631) (lf 117657945423896)) (node (lf 1035927981531660455) (lf 14832738445) (lf 132506990543024) (lf 2031736)))) (node (node (node (lf 2617368583) (lf 58827026571307) (lf 999912930287337614) (lf 16712114409)) (node (lf 96216999387275) (lf 91882494582086001678942224) (lf 16443416725) (lf 3522871)) (node (lf 5838675991) (lf 33539064487979) (lf 6510321741) (lf 3285391)) (node (lf 157231907782670) (lf 5973286983) (lf 1080992019110232232) (lf 102266795671606))) (node (node (lf 110510650499207) (lf 837765199746654346) (lf 123709085573321) (lf 3187075)) (node (lf 114908697059465) (lf 3557187603) (lf 999917878962176150) (lf 3260741)) (node (lf 963870386017198226) (lf 1126003273486385306) (lf 12987084341976316444704) (lf 3506553)) (node (lf 123705863938193) (lf 8560262142083443769480) (lf 1126029664987136170) (lf 1523770))) (node (node (lf 10403045515) (lf 15906250925) (lf 8855446076609772716176) (lf 3375385)) (node (lf 1812111379) (lf 1482931) (lf 66526963769417) (lf 3408215)) (node (lf 237595) (lf 1441222253529661472) (lf 194620672491619) (lf 113259361976336)) (node (lf 56628540203047) (lf 6241787981) (lf 62129722695729) (lf 131956428636256))) (node (node (lf 918828892453707914) (lf 97318524477583) (lf 5973385299) (lf 3162407)) (node (lf 10182981059645553156114) (lf 12282290327) (lf 136904298930377) (lf 3514795)) (node (lf 86322065875085) (lf 12027736546106405347334) (lf 127558852591782) (lf 131951596797976)) (node (lf 1384489) (lf 43435743043599) (lf 203417436569650) (lf 1384489)))) (node (node (node (lf 9597689991) (lf 10994520702001000833034) (lf 62128917192783) (lf 16846250171)) (node (lf 113811198713999) (lf 132503030849705) (lf 48934106488855) (lf 3178813)) (node (lf 3691175943) (lf 1414163272302936090) (lf 123709890863261) (lf 3539313)) (node (lf 270365) (lf 5436416009) (lf 59930565173291) (lf 126456051843126))) (node (node (lf 900812294652502150) (lf 3288703019) (lf 123709085573265) (lf 3293443)) (node (lf 114909770817677) (lf 3959840787) (lf 1777753) (lf 3211591)) (node (lf 48930482233367) (lf 4094124085) (lf 123710025179345) (lf 3359103)) (node (lf 123156108116112) (lf 7181295691) (lf 1941613) (lf 128656685744206))) (node (node (lf 13624369291) (lf 8707709976289488486540) (lf 696403) (lf 3522845)) (node (lf 5570224147) (lf 1548469) (lf 123709622509781) (lf 3539287)) (node (lf 3959644171) (lf 1745097) (lf 57731273482279) (lf 128652524994576)) (node (lf 127005338443943) (lf 14027432139) (lf 13577380161132188794928) (lf 131956831289446))) (node (node (lf 43431850270727) (lf 96768768688270) (lf 5973385237) (lf 3457327)) (node (lf 99516339626131) (lf 16711606453) (lf 9150593986187843240136) (lf 3342691)) (node (lf 8117288054694580748428) (lf 113812943986823) (lf 66527500755017) (lf 102265050841116)) (node (lf 7046832169) (lf 1504245711217672206) (lf 8121131093) (lf 7046832169))))) (node (node (node (node (lf 1204359) (lf 1450153) (lf 122609573945487) (lf 16645005492)) (node (lf 5301723147) (lf 3288719401) (lf 14832804051) (lf 3277107)) (node (lf 954862087250813074) (lf 16711491737) (lf 5570650139) (lf 3211625)) (node (lf 2214813719) (lf 127008023044231) (lf 132506789404873) (lf 128653330300956))) (node (node (lf 11208351879) (lf 129204361732267) (lf 53331750363153) (lf 8658034801)) (node (lf 927837190414786698) (lf 1080961229026328744) (lf 1540278906820018198) (lf 3473729)) (node (lf 100615582834823) (lf 138001394393259) (lf 15101321431) (lf 3539315)) (node (lf 270353) (lf 15638012103) (lf 138004616012003) (lf 113262180548666))) (node (node (lf 2885902347) (lf 7315365933) (lf 132506252353737) (lf 3514795)) (node (lf 7674566190327676371080) (lf 100067639189650) (lf 66526963769431) (lf 3440975)) (node (lf 10268876937) (lf 103916399665309) (lf 1013431976714764496) (lf 3506559)) (node (lf 1482925) (lf 113813212455051) (lf 130307900154029) (lf 126458199326806))) (node (node (lf 112709673787531) (lf 25841409253391) (lf 679955) (lf 3490079)) (node (lf 10403111059) (lf 1499191) (lf 123709622509721) (lf 3490139)) (node (lf 102814874558603) (lf 56630151028807) (lf 1612345298024710182) (lf 100065759117336)) (node (lf 127005338427527) (lf 15906513101) (lf 132506789224625) (lf 1917034)))) (node (node (node (lf 1006706695) (lf 15637749897) (lf 936862535504150670) (lf 1693423836756607080)) (node (lf 43433863536647) (lf 3288670225) (lf 16443449557) (lf 3424567)) (node (lf 47830433718291) (lf 136351657033880) (lf 190221015138330) (lf 3178861)) (node (lf 157232310468630) (lf 1035945575462789254) (lf 136905372803273) (lf 100067235512366))) (node (node (lf 13356032135) (lf 129205167055019) (lf 123709085573325) (lf 1056881)) (node (lf 44533509398543) (lf 1466419) (lf 119311441649815) (lf 3178821)) (node (lf 118209782145159) (lf 846779546229620890) (lf 1843297) (lf 3375481)) (node (lf 6509830169) (lf 14027399305) (lf 129207851638955) (lf 128655343566906))) (node (node (lf 10403029131) (lf 15906218155) (lf 8855446076609906966728) (lf 3244303)) (node (lf 7674638256168252833928) (lf 7852171315) (lf 66526426882073) (lf 3211601)) (node (lf 7969714099905612644488) (lf 4094042145) (lf 1013430876934635680) (lf 95667175669776)) (node (lf 56628003282983) (lf 5436448843) (lf 130307833036972) (lf 1753174))) (node (node (lf 112711552868493) (lf 1360112928808026126) (lf 14228807826) (lf 3260709)) (node (lf 14161240211) (lf 1396146124410372118) (lf 136904298930389) (lf 3318163)) (node (lf 85837127663781805736280084) (lf 56630151012359) (lf 127558852821190) (lf 123155503644696)) (node (lf 1035923583082487942) (lf 15906480269) (lf 132506722107568) (lf 1035923583082487942)))) (node (node (node (lf 4764852231) (lf 32438747488267) (lf 1712209) (lf 16712114393)) (node (lf 113809185431691) (lf 97318524526737) (lf 9003002018649834406036) (lf 3391803)) (node (lf 47832447000599) (lf 33539064422427) (lf 6510321693) (lf 3375473)) (node (lf 1318945) (lf 7047028807) (lf 1117020816129196200) (lf 113261912113206))) (node (node (lf 110511187435657) (lf 1053937981860438154) (lf 132505178595529) (lf 3195139)) (node (lf 97317584773263) (lf 32439284424723) (lf 972895731106496662) (lf 3293509)) (node (lf 963870386017198214) (lf 9224218816401005428890) (lf 12987084341976316379168) (lf 3187075)) (node (lf 123705863905425) (lf 1663051) (lf 1062978719843958954) (lf 117661569302606))) (node (node (lf 11476787339) (lf 12684992653) (lf 1728595) (lf 3490073)) (node (lf 3422724115) (lf 12685058227) (lf 53332287234073) (lf 3424599)) (node (lf 3959660571) (lf 175930450772000) (lf 1884387) (lf 117657408552976)) (node (lf 56628003266567) (lf 7315529805) (lf 62129454063665) (lf 136354475212896))) (node (node (lf 1171471) (lf 96218744414351) (lf 7852433491) (lf 3244331)) (node (lf 86321931657363) (lf 100617327796375) (lf 123709622395033) (lf 3539297)) (node (lf 121508719763613) (lf 12027736550504451858438) (lf 127008761233574) (lf 136349643374616)) (node (lf 3288670247) (lf 1504246261309063238) (lf 203417436438578) (lf 3288670247)))) (node (node (node (lf 10134560903) (lf 10994736874783114616842) (lf 53331750412305) (lf 16846241978)) (node (lf 113811198697611) (lf 132503030849681) (lf 47834326425623) (lf 3277117)) (node (lf 5838659591) (lf 1414162721943142426) (lf 123160135106764) (lf 3391859)) (node (lf 6509830173) (lf 7047159881) (lf 1630362445917470794) (lf 128655075131446))) (node (node (lf 1138699) (lf 4094009387) (lf 132505178595473) (lf 3326211)) (node (lf 114910844559501) (lf 11289668611578937106450) (lf 53332287348821) (lf 3342663)) (node (lf 10330573015638421454868) (lf 4094124077) (lf 123710025179297) (lf 3383707)) (node (lf 123156108083344) (lf 5302214667) (lf 1639370194860736556) (lf 131955220676686))) (node (node (lf 13624500363) (lf 1433647) (lf 5704933395) (lf 3359007)) (node (lf 3422773267) (lf 1482901) (lf 136903762043093) (lf 3211609)) (node (lf 221195) (lf 1745101) (lf 56631493189671) (lf 131951059927056)) (node (lf 100616656707719) (lf 14832738507) (lf 13577380161131920359472) (lf 136354877866086))) (node (node (lf 3154255887) (lf 96768768655502) (lf 7852499029) (lf 3522863)) (node (lf 99516339658901) (lf 12282306713) (lf 9150562459341049888920) (lf 3424615)) (node (lf 8117414157133615939732) (lf 127008023060679) (lf 66527500754985) (lf 113260167282716)) (node (lf 11879653543) (lf 122609573945547) (lf 8121131061) (lf 11879653543))))) (node (node (node (node (lf 1204363) (lf 15637815465) (lf 122609439694991) (lf 16443408564)) (node (lf 43433863536651) (lf 3288719377) (lf 16443416787) (lf 3309875)) (node (lf 954862087519273109) (lf 100067639099544) (lf 190221686292554) (lf 3342697)) (node (lf 2214813711) (lf 1035945575865450695) (lf 132506789404841) (lf 131951865233436))) (node (node (lf 13355835527) (lf 102815948431499) (lf 62128917192721) (lf 8658034785)) (node (lf 927837190414786694) (lf 1080961229026328720) (lf 122610110882003) (lf 3506497)) (node (lf 118207768879239) (lf 102816351084699) (lf 15101321423) (lf 3277173)) (node (lf 6509830161) (lf 13490512009) (lf 130307900334251) (lf 117660227125306))) (node (node (lf 5033385995) (lf 11879686315) (lf 123709085524113) (lf 3547567)) (node (lf 7674638247921714299016) (lf 102266662445202) (lf 53332287348761) (lf 3457359)) (node (lf 10805780617) (lf 103916399599773) (lf 1013431976714764448) (lf 3539327)) (node (lf 12081004712) (lf 129206509461643) (lf 132507057627309) (lf 128657222615126))) (node (node (lf 112711552835723) (lf 1360113478899417126) (lf 118211795902611) (lf 3522847)) (node (lf 12013723795) (lf 170427993702438) (lf 136903762043081) (lf 3539291)) (node (lf 85772310036618) (lf 56630687899719) (lf 128108608643239) (lf 102264782405656)) (node (lf 127005875298439) (lf 14027432077) (lf 132506990739664) (lf 136355548954736)))) (node (node (node (lf 2617319431) (lf 1400875) (lf 999913480378728590) (lf 1693423836756607064)) (node (lf 5301985295) (lf 7583703081) (lf 16443482325) (lf 3473719)) (node (lf 1677910023) (lf 136351522816152) (lf 1810525) (lf 3244397)) (node (lf 157232310468622) (lf 1646665) (lf 136905372803241) (lf 131953073193006))) (node (node (lf 7305658333200028598407) (lf 129204361715851) (lf 132505178595533) (lf 1056865)) (node (lf 114908697059469) (lf 32439284441139) (lf 118211661586583) (lf 3195205)) (node (lf 819738705199775878) (lf 1126003273486450858) (lf 53332555800657) (lf 3424633)) (node (lf 88521223381137) (lf 15638143177) (lf 138004481532075) (lf 131953878499386))) (node (node (lf 11476770955) (lf 12685025453) (lf 8265082710607389065360) (lf 3178773)) (node (lf 1204243) (lf 4094074901) (lf 66526963769429) (lf 3244369)) (node (lf 1269787) (lf 175930450870320) (lf 1859683) (lf 100065222246416)) (node (lf 56628540153895) (lf 6241755211) (lf 131957301805228) (lf 126458870415456))) (node (node (lf 112711552966797) (lf 97318524510375) (lf 14363025554) (lf 3309861)) (node (lf 14161436819) (lf 12282388647) (lf 123709622493337) (lf 3375457)) (node (lf 85837127663781805736280076) (lf 56630687883271) (lf 127558852821158) (lf 126454038577176)) (node (lf 1035927981128999046) (lf 1695823) (lf 7852417075) (lf 1035927981128999046)))) (node (node (node (lf 2617434119) (lf 58827831894059) (lf 53331750412365) (lf 16712016089)) (node (lf 96216999387271) (lf 132503030849709) (lf 1761367) (lf 3506491)) (node (lf 3691175955) (lf 32439015923739) (lf 12839366271999003951132) (lf 3457393)) (node (lf 2214830105) (lf 5973352521) (lf 1117024664621220008) (lf 117659958689846))) (node (node (lf 756688309946753158) (lf 1053944578930204810) (lf 114912858284177) (lf 3227907)) (node (lf 114909770817679) (lf 3959873587) (lf 999917878962077846) (lf 3342661)) (node (lf 963870385950048390) (lf 1126002723126591642) (lf 12987084341976047943712) (lf 3219847)) (node (lf 88521156264080) (lf 5302231115) (lf 1126029664986939562) (lf 123159127523406))) (node (node (lf 13624270987) (lf 15906349229) (lf 5839167571) (lf 3522841)) (node (lf 1812127763) (lf 12148170901) (lf 66526963769369) (lf 3473751)) (node (lf 3959644179) (lf 178126521466952) (lf 1917155) (lf 123154966773776)) (node (lf 10847144907794660253702) (lf 5436448781) (lf 13577380161132188991568) (lf 1835104))) (node (node (lf 1140973579) (lf 792729753094504590) (lf 6241853525) (lf 3309867)) (node (lf 99516071190675) (lf 100617260679318) (lf 136904298930329) (lf 3162467)) (node (lf 121506572181645) (lf 118211393167559) (lf 1908841) (lf 1245208)) (node (lf 7046766631) (lf 1504246261309063182) (lf 203416228479026) (lf 7046766631)))) (node (node (node (lf 11208302727) (lf 10994736881380184383498) (lf 62127843434513) (lf 3129472)) (node (lf 113811198697607) (lf 132503030833297) (lf 1540279456911474758) (lf 3350935)) (node (lf 5838921751) (lf 103916399648939) (lf 123160135106716) (lf 3424627)) (node (lf 2214797329) (lf 7047028745) (lf 1630362445917470762) (lf 131953610063926))) (node (node (lf 1812062219) (lf 7315234859) (lf 132506252353741) (lf 3350935)) (node (lf 114910844559497) (lf 102816619602099) (lf 66526426882133) (lf 3342667)) (node (lf 10330573015638421454856) (lf 4094124061) (lf 123710025113761) (lf 3408255)) (node (lf 160532187676712) (lf 7181262859) (lf 1639371844329504812) (lf 136353267253326))) (node (node (lf 7453250302387237781643) (lf 26941189349415) (lf 712787) (lf 3408159)) (node (lf 10403094675) (lf 2007221) (lf 119311441764505) (lf 3359067)) (node (lf 483355) (lf 14228750536) (lf 1612345848116297798) (lf 136349106503696)) (node (lf 127005875314855) (lf 15906480331) (lf 132507057856721) (lf 1884262))) (node (node (lf 5301739535) (lf 96218677297294) (lf 6241820693) (lf 3178801)) (node (lf 117108525703317) (lf 16711606441) (lf 6241804363) (lf 3457383)) (node (lf 8117414157133615939724) (lf 127008023109831) (lf 13282160193960348811304) (lf 117658213859356)) (node (lf 1384615) (lf 114912858300559) (lf 1675405039931916340) (lf 1384615))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d3614882890e99 0x103a3f6c3a906bd 0x19723f7c4130742 0x1fce35087f18e7a) (w 0x15e43ea47f5831a 0x135c3b747f78f9e 0x1fee39e86a08ff3 0x103a3fec15f0319)) (q (w 0x191c35447ff8862 0x1f3a400c3550d53 0x1a9a3fcc7dd0ff2 0x200e33283550c8a) (w 0x1cba402c14f0661 0x201e351872f8e62 0xd7a404c15f0f51 0x1cf433c44e989d2))) (q (q (w 0x182e2bc860a9017 0x1bba406c15f0f55 0x1cec30f480f8fe2 0x1cf439d48118c92) (w 0x187c40ac6ef1027 0x1bfa40cc537102f 0x20762b2881b8c86 0x165a409c8130e59)) (q (w 0x8c208481f8406 0x208e1ed87ec9043 0x1cf438a48258822 0x209e30f85dd0e76) (w 0x20a6218843706bd 0x1c3a415c6470ccd 0xd5c2de86b10e56 0x20b6116827e8b7b)))) (q (q (q (w 0xcca417c1d304cd 0x63c134814f041e 0x1926324865d0cf2 0x1e1a32ec28906a9) (w 0x1d1430f46798a2a 0x187c32387469063 0x1c6433146678cce 0x47c3fe48338cf6)) (q (w 0x1e1a41bc1a9106b 0x57c0c74839867e 0x209641284129077 0x1d5a41ec21704d1) (w 0xd5241fc1a9034a 0x10ec20848418d42 0x1a0e39a86829087 0x21161d285690b29))) (q (q (w 0x211e2f683e50bd1 0xd7a424c01f0075 0x212e1d0838b085e 0x2012426c833031d) (w 0x4440c848058672 0x120c411484f8346 0x214639586b09047 0x15ba429c3570dd6)) (q (w 0x10e42a5485583c6 0x216622f84a490af 0x1a9c378c6f30de1 0x1b1e38c86c690b7) (w 0x11142a5485d8e86 0x1b2637986c890bf 0x14d2320c6410d19 0x1cf436f468d901e))))) (q (q (q (q (w 0x1ce434a46df8dde 0xd5c31f86b68d2b 0xdfc20548618ce2 0x1d063a0861e90c7) (w 0x9e2274c4df09d1 0x216c1a9486583c6 0x21a6321867a90cf 0x1a2a435c42d06bd)) (q (w 0x1cc436a468b8e7a 0x128c436c6610dab 0x1b4639e86d090df 0x1d0a438c6410cc1) (w 0x19ee30f867b0e32 0x191c33e487384d6 0x1b1243ac26b0cfb 0x78c17b48778daa))) (q (q (w 0x21ee15b82ec90f3 0x1e643cb84c50f41 0x21fe36886ee90fb 0xd5a322c6450cc9) (w 0x18fc33848818d5a 0x14c13f463f837e 0x3ac17780090ce3 0x220e1108333065e)) (q (w 0x1bba442c5250c45 0x8b413c480b9016 0x186c11685b6910f 0x222e15b83189113) (w 0x1b02446c5270c45 0x1ce437046c18e7a 0x1424447c6d30e7b 0x1f7c2c187e89123)))) (q (q (q (w 0x225622f85089127 0xfe444bc6c70cc5 0x18bc31487d49133 0x21be43781909137) (w 0x17444ec1e304fd 0x274208840f071a 0x228619f878a913f 0x187c1a987fb0e75)) (q (w 0x1fee2bc85628e77 0xcca401c8030321 0x19c6310822b0ce2 0x1e02451c5510fa1) (w 0x8ac13d48a582a6 0x17b2454c09d114f 0x119c259484b9096 0x1652456c4df1157))) (q (q (w 0x22be2f585e90756 0x19943a2c6f30e89 0x22c633381908ccb 0x22ce1d483af0bd9) (w 0x22d602d85b70aad 0x22de12482570b6d 0x114a45cc3e50b9d 0x1042229c35b06ba)) (q (w 0x70c18548bb8706 0xa1c1aa430b861a 0x1c7e398871e861b 0x30a45ec3db0795) (w 0x1732027c04f00aa 0x22fe2f685e907ca 0x71418448c18416 0x81415148c38382)))))) (q (q (q (q (q (w 0x231e3968610918b 0x232616982db0661 0x19a4465c7350c61 0x864466c1bf0002) (w 0x17ec30748cf8426 0x234e26b860e91a3 0x238ec7390e39 0xe32318c6330c62)) (q (w 0xac20846338742 0x104c319840e91ab 0x235e12382368c67 0xd4246cc2b705d1) (w 0x236e19886a10672 0xc7246ec43506bd 0x191c34c48df856e 0x1a660e985648c8f))) (q (q (w 0x16e2347c6430d1d 0x16e2470c05900b6 0x1a92471c05500ae 0x1c2a321c7170c86) (w 0x93c13d46a58e32 0x7f413d470b8492 0x1a3e34786fe8e2f 0x104237fc7390e11)) (q (w 0x10e42a24709886a 0x1e3c143875c8e33 0x239e12e828911cb 0xe2a3a6c74d11c9) (w 0x239625c84b30746 0x104a37ec7310df9 0xb425c473186fe 0x122c1af48e98052)))) (q (q (q (w 0x23b60e282aa91d7 0x1652411c823096d 0x23be2f385eb040e 0x23c626d84e106bd) (w 0xd7a479c3810971 0xab417b48f589e6 0x23e60e0830e91ef 0x181a47dc48506bd)) (q (w 0xa9a47ec61905be 0xbaa153c2a90382 0x11b2154c5630d1e 0x82c2c9468f890a) (w 0x10cc43548ff8c32 0x240621c840a90d7 0xbdc481c1ff03d9 0x446586ac920b))) (q (q (w 0xad446646ad86ae 0x11141af42af855e 0x232e241846c856b 0x241e01384b9096e) (w 0x24262a583e30a8d 0x242e1ac835d09fa 0x151a430c861037d 0xe22486c5490752)) (q (w 0x219c299490f8746 0x147c1ae852090cf 0x148621385368a3f 0x1d3a488c20b0c31) (w 0x6323c6c78d00fa 0x1ce432f49138226 0x187c409860e8e73 0x245640b85329027))))) (q (q (q (q (w 0x1ab248bc73d0e7d 0x12ca48cc3b7077a 0x21c40c8491b89c6 0x6cc228491d85d2) (w 0xd741ad85450a8e 0x24861f485cc923f 0xc5e2d183170bed 0xea480c5271201)) (q (w 0x248e1048021074e 0x14da492c5830bd9 0x1b82251c4a310fe 0x214436746e18e72) (w 0x1ab2214c42906ae 0xd7a22bc46108ae 0x17b239cc4f509de 0x184414088518aee))) (q (q (w 0x13b447a487f86aa 0xad621f82b491eb 0x249e1dd81530a15 0x17b42f382531241) (w 0x63c40785369253 0x24ae03f841d101f 0x24b63a481990ec5 0x334064801b0075)) (q (w 0x14a41bf84b8925f 0x1c5e38b827e9263 0x24ce02d8053081d 0x1b7e28486df0a65) (w 0x199630f8665031d 0x82401c4935811e 0x18f434f86be926f 0xba21e0c0010782)))) (q (q (q (w 0x21c60c686bf90e2 0x24e6250886d0321 0x24ee0ef85870add 0x1b6249ec4190a6d) (w 0x187a3a2c61f0e8a 0x1adc1ab473f8e7e 0x24fe2ef86188d6f 0x1b624a0c24d0b71)) (q (w 0x191c3a346d98de6 0x251630f831d1287 0x1d1c349c6ab0d25 0x12ca4a3c61f05d2) (w 0x102a4a4c4b10056 0x104a4a5c40f004e 0x10e44a5494d8046 0x254634982ec929f))) (q (q (w 0x254e4a4838b0961 0x2556205894b0719 0x15124abc4e311fd 0x47c0c6495989c6) (w 0xfa41f2854492b7 0x257e2bc855e92bb 0x25862ba802b05ed 0x162c4b1c1ff0add)) (q (w 0x259e0ef856e92cb 0xe22358c6b106ad 0x25a62b6856f005a 0x15d24b5c3830ae9) (w 0x186240fc56d103e 0x57c18e496d8b06 0x25c61e1895492df 0x16f235ac6b506ad))))))) (q (q (q (q (q (q (w 0x7dc2c045bd8486 0x254a0fbc55f0aca 0x1bcc372497389c6 0x250e4a1861e8dcb) (w 0x12524bac0710301 0x1741e4497781fe 0xc624bcc5b30b62 0x205429a49439286)) (q (w 0x245c28448158c3e 0x122c2a549178c3e 0xda41fa497b8a92 0xc7c124823292fb) (w 0xc7e29387188467 0x179a38cc37f0961 0x217430f497f8b06 0x260603f818e90bb))) (q (q (w 0x260e03f8899031d 0x218a424c2011091 0x14944ac48638a52 0x182e312860a92b3) (w 0x23ca456c1231159 0x189c46948f38a52 0x253e293894e91a7 0x247a290c62b0a41)) (q (w 0x18bc433491f8a32 0x2106314884090cf 0x231dc63b0001 0x18d4000463d8c7a) (w 0x18de31b80008c6b 0x6fa000c6390001 0x19ac0df46398cd2 0x19ae33681be8cd3)))) (q (q (q (w 0xd5a0dfc66f037d 0x1acc1ab466d8d5e 0x19be3a3861e86af 0x195230fc7430c3d) (w 0x1bcc32c46558de6 0x195e35586568cb3 0x1bda32dc6ab0cb5 0x1cd435c46ab8e6a)) (q (w 0x192e39a864a8d5f 0x18d2339c7350ce5 0x1cdc33446358e6e 0x19b639b866c8cd3) (w 0x1ac231bc72b0c6d 0x1c4c00046b18e56 0x19ae389866a8003 0x18ea1abc71306ad))) (q (q (w 0x1bb435a463b8dda 0x1a2634f86888d67 0x211231ec69f0c79 0xc44f469f8406) (w 0x1ae602c88b48d6b 0x102a376c1a71255 0x62c1fd46f386c2 0x1b54363850d094a)) (q (w 0x1cfc3a0861f0e7a 0x1c4e1dd897c8def 0x94c0e085950bd9 0x1cd6477872b8b9a) (w 0x244a00fc01f03d9 0xcfc1a8473782be 0x1d1e1f485ea8e87 0x15ee2bd857d10c1))))) (q (q (q (q (w 0x2412422c0590469 0x8d244fc00501d2 0x22d619b83310492 0x256a495c8110d41) (w 0x225c0c7497d82a6 0x102c02b83ca930b 0x94c2e649878822 0x18f24c4c5e70bda)) (q (w 0x6444c5c11d0232 0xdac1b186ac931b 0x264639e873e931f 0x15224c9c92b06a9) (w 0x265628d84410366 0x18424cbc6a106a5 0xfda403c355100e 0x266603f8985930a))) (q (q (w 0x261603f841f1309 0x6324cdc11f1005 0x1b124cec8310c8a 0xfe24cfc5f10e3e) (w 0x246203dc07b06da 0x1b9438049a188ca 0xeec1b4855f0a0e 0x269649583509347)) (q (w 0x15c001838d0821 0x245e22f8916934f 0x26724d4c2b710e1 0x42425b49ab8212) (w 0x26be08a84a0935b 0x12824d8c0250011 0xce44d249b38226 0x26de1b18918936b)))) (q (q (q (w 0x54c33249b986d6 0x19a4382857e9377 0x26f633389808e0b 0x26fe31e86bd06e5) (w 0x256a4e0c14f0319 0x160c4b449c3829e 0x271e22a84b2938b 0x190e1aa86430bb9)) (q (w 0x227a4e4c3690abd 0x37c082489f81de 0xdd24e5c18302fe 0x18fc38849cd8d76) (w 0x27460af850c939f 0x6b41a849d388be 0x12c4074846c835b 0x16142b649d5896e))) (q (q (w 0xb6616c833093af 0x15b24ecc61b0c45 0xe842f349db86fa 0xeac2f449dd874a) (w 0x4a425b49df8bd6 0xf4c1e783f493c3 0x10c008863c93c7 0x3124f2c3f907ea)) (q (w 0xf642de49e787c2 0x16f62bc85d70bba 0xf661ec83cf0b39 0x27a61a8885b0a65) (w 0x15ba4f5c3b507ed 0x6324f6c575074a 0xa0406549ef9056 0xccc16a82c493e3)))))) (q (q (q (q (q (w 0x1a340c649f3866e 0x27d615a85488d1b 0x127a4e8c3bb13a1 0x136c2a349f786d2) (w 0x27524fcc52513ea 0x27524fdc35b0742 0x26221bec35b06fa 0x17724fec3590b0a)) (q (w 0x7a24ffc41f0522 0x28062b7856d005a 0xb1e17b82d3058d 0x4642524a0383ce) (w 0x16341af446388c6 0x139c26e835e940b 0x276e2c489da940f 0x28262b683a312d1))) (q (q (w 0x13c627c84f106bd 0x25b427cc48f11f9 0xf8c3f64a0b8b06 0x163447e47ed8916) (w 0x17042f34a0d86b6 0xccc07582c4941f 0xeac47e4a11865e 0x1c7c2f84a1386b6)) (q (w 0xb0c17b4a158e82 0x28662bb8562942f 0x115425a4a1b8c32 0xd1415f8330943b) (w 0x28860a7899c943f 0x288e2c782050bd1 0x28961ed83dd12b1 0x289e2c981c30c0d)))) (q (q (q (w 0x27da4d0c45b1341 0xad450749f788be 0x1d163a289f6941f 0x30a514c4150bd5) (w 0x6142844a2b80d2 0xdfc2b64a2d8942 0x102c1d18954945f 0x28ce2a8855e9463)) (q (w 0x1a0251ac15f0a11 0x12da334c2930cd2 0x104a340c3811042 0x160c0f64821812a) (w 0xb342ff41ed8b1e 0x17aa51bc5f10bee 0x26ba51cc5c3053e 0xa3c31f49af898e))) (q (q (w 0x28f607383309477 0x128424f801906e5 0x29060af8192947f 0x290e1ad837713a9) (w 0x28ea522c055081d 0x73c2b04a3b8516 0x47c0c841cf8afa 0x29261b0855e948f)) (q (w 0x23aa525c02503d1 0xf1c20748eb87ba 0x1ffe1e187fe949b 0x218c527c3df0bcd) (w 0x102a528c42f0b06 0x10bc46e4a538786 0x25c61ac897091bb 0x13ea52ac2050bd9))))) (q (q (q (q (w 0x1caa27dc35906ba 0x293c4c4472b87be 0x1cae39588ee949f 0xaf247dc3dd11f5) (w 0xe642af4a578d0a 0x296e0f3896a94b3 0x29760f383830ae5 0x1c6252fc8cb1261)) (q (w 0xdfc29484b701d2 0x15b41d7881e94c3 0x1c8e36c872294c7 0xd52532c1fd03d1) (w 0x1a8429b86110baa 0x1d0440886f10e5e 0x117c25045d59062 0x29a622f849e94cf))) (q (q (w 0x29ae089845f1271 0x29b6283888f0949 0xf0c2ab4a6f88be 0xe8c4c34a718816) (w 0xaf434486b694e7 0x29d6247835e8d13 0x6da53bc1111239 0xc6a53cc4b30282)) (q (w 0x1a4c1754a7b8c8e 0xd7c1f485e694fb 0x2a062c1856c94ff 0x181a541c42d11e9) (w 0x554284448d891a 0x2a1e0748008950b 0xe0425b4a898052 0x2a3611583329517)))) (q (q (q (w 0x1e7a547c22d066d 0x120c4124a918522 0x2a4e4798381096e 0x218254ac6f10a41) (w 0xa1431c4a97899e 0x14641af4a998506 0x2a762a28a9b8a36 0x6fa54fc33b06a1)) (q (w 0xcda550c283050a 0x265a551c33305aa 0x29924cbc811067e 0x9f2532c02504e6) (w 0xa7413d4aa5812e 0x186c1168332954f 0x2aae2f1827a9553 0x104a556c29704f5))) (q (q (w 0x7bc13f4aaf813a 0x117c4484ab18e2e 0x10c1e0489194d2 0x9f446b827e9567) (w 0x21be089886e91af 0x2ad62768a0f11e9 0x15ba55bc29d04f9 0x223c24f4ab983b6)) (q (w 0xf7c1e4488f8a1a 0x2af62dc8abb8b66 0x299a55fc43b0a91 0x58c0be4ac18db2) (w 0x2b1631788309587 0x201a561c0fb1585 0x60a403c2890af2 0x24ba563c17f01be)))))))) (q (q (q (q (q (q (q (w 0x2b26066820d0762 0x22565c20303dd 0x2b3e04c8acd812a 0xcba568c1db04f1) (w 0x17aa569c33301d6 0x9540384ad5849e 0x63a56bc17b02fa 0x72413f4ad982a6)) (q (w 0x2b762ab857495b7 0x186256fc6fd0ac1 0x289c47f44f989f2 0x10d42054a2791fa) (w 0x12c454484b695c3 0x70414b88ae95c7 0x2b9e33e826895cb 0xd2a574c3db089d))) (q (q (w 0x104216ac24f05aa 0x208c20848bd917a 0x2bae11589f29047 0x7a2576c24d0bd1) (w 0x2bbe2b685750406 0x12da578c2b705cd 0x2bce1c088f30906 0x1f4c57ac43d0ead)) (q (w 0x15d257bc289050e 0xdfc5774af986fe 0x240e48182c695f7 0x7360ea81cd1199) (w 0x99a57ec5550b69 0xf1c2ab4aff8cfa 0x1cc441189309603 0x12a4412482386fe)))) (q (q (q (w 0xe9425b4b038906 0x95c2e74b05875e 0x940138574960f 0x2c2e10585ec9613) (w 0x1c22586c1d30f9d 0xe94208470986f6 0x15ba587c4351312 0x10544284b118b06)) (q (w 0x2c4e435854a90a3 0x23da58ac38315b9 0xf741e548f78392 0x2c661d2838c962f) (w 0xe3258dc25b038d 0x16342f34b1d8746 0x16cc1ef85b8963f 0x23c03e87529643))) (q (q (w 0x2c961b483f89647 0x1e62593c08f1161 0x47c2504b0d961a 0x2cae0c181669653) (w 0x1e94596c1510ef9 0x1ebc0a88786965f 0x2cce2e185b29663 0xf24001838915dd)) (q (w 0x2cd60a9878695df 0x1fa248ec11f1239 0x106c1fb4b378c5a 0x16cc58383329673) (w 0x18ec33b4b079642 0x26c259ec21b1677 0x26c613d827900a6 0x2259fc2c50659))))) (q (q (q (q (w 0x2b4c4d84b418456 0x2d161108b438666 0xcc25a3c0390299 0xc225a4c3370492) (w 0x2d2e0ff82d305de 0xe225a6c383005d 0xb6c1974b4f93da 0x8140ff827896a3)) (q (w 0x2d561b0857496a7 0x2d5e13f822511ad 0x2d66110870b0665 0x12dc1c5835b08d9) (w 0x2d461698b5096b7 0x2d7620e84270f79 0x22525afc5150f15 0x232c5ad48958e7a))) (q (q (w 0x2c16582859496b7 0xb1a5b0c2b50bd9 0x155c2b74b6383c2 0x1ea428a877a96cb) (w 0x2da61dd83f496cf 0xbda5b5c3bb07ed 0x186c55e4b6d83c2 0x298430b8a2e96df)) (q (w 0x2dce2b4861896e3 0x2dd62fe857b0fbd 0x1e525bbc2c5066d 0x39c59f4b7986d2) (w 0x15443cd4b7b865a 0x32c1f3807296fb 0xedc22b4b7f8186 0xcac13f4b81877a)))) (q (q (q (w 0xc945a94b838c46 0x2e1e1f58070970b 0x16e25b7c22d16dd 0xd6c2914b89845a) (w 0x2d7c3eb4b8b86b2 0x24365c5890c971b 0x2e2e13c822d117d 0x2e3e58481e504f9)) (q (w 0x2d925c8c09704ed 0x111c1af4b658c36 0x8945994b938882 0x2e5e1ae844e972b) (w 0x8da5ccc41b0a69 0x17625cdc27d00aa 0x27f22ecc2890af2 0x17a24fec35b056a))) (q (q (w 0x1b241fb4b9d8b06 0x2e861dd8b9f9062 0x142a5d1c2b50a89 0x11241af4ba58776) (w 0x25ce29289728893 0x11b44ea80050715 0x82c1d78596974f 0x85c2cf4ba98c2e)) (q (w 0x2eb62c5856e9757 0x11ae1c4800508d5 0x16162e0858506bd 0x103a5d7c05b02d1) (w 0x2ec6293843b0136 0x25541c683dd130d 0x18bc3eb4bb38c42 0x2ede3178992976b)))))) (q (q (q (q (q (w 0x20762a8881d0c3d 0x2ee63d884cd0ecd 0x2eee001802d15c5 0x22ba5dec3ab0b2d) (w 0x13343b64bbf84ae 0x131c3ea4bc1898a 0x1daa5e0cbc10eea 0x11425e1c7c309ae)) (q (w 0x14325e2c35b06ba 0x2f0c3e54bc788be 0xeec3f24bc19782 0x2f2602a82789787) (w 0x9f25e5c48708d9 0x1ce442f4bc99792 0x112c591485f86b2 0x1c8c2fb4bcd8872))) (q (q (w 0x9f25e7c45f14ce 0x2c3a5e8c2070406 0xf2c3f74b0f86b2 0x163c45f47ef86b2) (w 0x2f56028807297a7 0x18f25ebc8f10a95 0x1a3a5ecc6b70106 0x14a43984bdb81da)) (q (w 0x1c6629487188e63 0x2c7a561c3451585 0x14a45794b1f886a 0x2f761128aac95e7) (w 0x27ea5b6c12d16d9 0x14a434049fb8752 0x290e2948a428d03 0x17625ccc62b1731)))) (q (q (q (w 0x18bc0d645d98c4a 0x208e2948822835b 0x2dd25e9c1c117a5 0x18a443f4b758bf6) (w 0x29400180a690ff 0x4cc0028134814b 0x4ce2738a42814f 0x197209ac00715d5)) (q (w 0x129c5814aeb8c5a 0x2a4e2948a92894f 0x16f2403c62d100d 0x2041fc45bd8c4a) (w 0x242581c369083a 0x15825efc6370c9a 0x15a45654be18aa2 0x10743b04be3805a))) (q (q (w 0x10743be4be58f82 0xd642e64be78e96 0x2fae1b4856297d3 0x155a5f6c3db0791) (w 0xda43ef4bef844a 0x100c2ba4bf18f82 0x2fa65f4859497e7 0x223a519c81b1465)) (q (w 0x223e2078361076a 0x165a5fac0591361 0x1faa5fbc56f13da 0x15125fcc7df0af2) (w 0xd6c1ae848508a2 0x2ff60e48be097f7 0x22425ffc61d0c45 0x107c3db4c01971a))))) (q (q (q (q (w 0x27c46a4c038eae 0x16cc59085ce91ab 0x1f642bc87e29643 0x2d3e5a78574980b) (w 0x301e00183c70c65 0x1432604ca670f85 0xeec2d14c0b8776 0x303e0028166981b)) (q (w 0x9e2608c0e502cd 0xec401d4c13844a 0x305e1f68072982b 0x276260cc09b018d) (w 0x117c2f84c1b8a4a 0x307e15f81c6983b 0x1a72610c4870c0d 0x16c0b3466b8cd6))) (q (q (w 0x299a34ecad30666 0x15444af4c238226 0x309e2478a26984b 0x2d0a4e4c5511391) (w 0x18f2614c61b045a 0x109c29a4c2b821e 0xccc1a38c1e884f 0xafc1964c2d866e)) (q (w 0x25c13f4c2f868a 0x28ee51d86b69863 0x299a619c61b0b65 0x14c3854c35899a) (w 0x78413f4c37866e 0x30be0b28c2e9873 0x2f2261bcc37065d 0x94c2d94c3b849e)))) (q (q (q (w 0x2fa445f4c3d9642 0x2d445a981c697d3 0x181c2438948987f 0x1b241fd448d891a) (w 0x199c41d49499062 0x28062c18a009883 0x2f22621c3bb0f6d 0x4443b54c4583de)) (q (w 0x74c1544c47823e 0x312631388148553 0x60c0be804d00e1 0x312e3138818809b) (w 0x1dea5ddc6211775 0x313e0af8c4d82a6 0x31463b381130f4d 0x311c3b281130f2d))) (q (q (w 0x1e745b587948ecb 0x67c0d187568f2f 0x9a4419883a988f 0x202e40582689067) (w 0x20ca629c1d315e1 0x2bfc3374c5580fa 0x1e840e987dc95ff 0x316621e85ec98af)) (q (w 0xda462dc08f07f5 0x317e08f82ea98bb 0xd42630c28906a5 0xfb42e74c638342) (w 0x319e093800898cb 0xbec0974c698246 0x31ae00380030606 0x2902636c08f0f6d))))))) (q (q (q (q (q (q (w 0x1a4c46c4a41811e 0x31c60d0876c98df 0x3022639c0830c75 0x1f44014c758db2) (w 0x2cc01c4c77850e 0x12c58d4c79875a 0xeec3ec4b1b80aa 0x31ee1fc83f706d2)) (q (w 0x1ce263ec2050549 0x6843b74c7f8a36 0xcbc17782789903 0x321618281c69907) (w 0x71447c4c878606 0x57c03e818e91f3 0x1a843f8883a9913 0x315610b8c549917))) (q (q (w 0x323614a8299038d 0x25aa49ec4d31279 0xb04198496b83ca 0x5e00b81d6991f) (w 0x75e2b78bd117ed 0x2261bc22b186d 0x8bc13d4c9182c6 0x229a64ac8e31927)) (q (w 0x1a942cf48a78126 0x326604e827a992f 0x9f264dcb09169d 0x327e04f8c9d83c2) (w 0x2eb20adc15b0c61 0x93445f4bad83b6 0x112c2f54ca1973a 0x29ee53d866e9947)))) (q (q (q (w 0xa6c652c297038d 0x32a60d489a4994f 0x32ae293843b0a95 0x152c2a385191725) (w 0x32be4ca8739195b 0x9da658c07504f9 0x46c3184cb38392 0x32de2168738996b)) (q (w 0x28ea65cc3970d59 0x9456544218842 0x2b2e43585449477 0x154a23ac4750bfd) (w 0x112c2a64cbb8df6 0x1a4432287fc997b 0x2e4c2a64cbf91b2 0x27d427685469983))) (q (q (w 0x15242778b929987 0xadc4a14cc58a8e 0x332641587fc998f 0x332e32f86951115) (w 0x1602666c11b0321 0x333e2b08565072a 0x17ac45983e906bd 0x55e0ab815a99a3)) (q (w 0x45c65a415b8c72 0x7440e582ae996b 0x215a0e8c211042a 0x254433742158a4e) (w 0x254647a854a90af 0x334e28c851b10d6 0x15242a5851b11e9 0x3356350834e8a37))))) (q (q (q (q (w 0x11d62f984750bed 0x18fc35587290aa6 0x74c17346ab8c72 0x31ce0448c7299af) (w 0x64a668c48b19a1 0x10e42f64cd98cce 0x33763178ca899b7 0x136633686dd09b1)) (q (w 0x1b7612382530b6d 0x17ac2f685c71409 0x11262218448940b 0xa7c0e34cdf940a) (w 0x18bc4d24ce18542 0x339603480c899c7 0x264a673c5510bed 0x33243374ce98502))) (q (q (w 0x33ae28788149993 0x19724b3c20b12cd 0x273c2df4ced9256 0x33be1e885be939f) (w 0x209a678c2890e75 0x1bfc2d14cf38af2 0x33de2a88cf58e7e 0x20ea667c707199d)) (q (w 0x2bac3e44cf9811e 0x33f647a854699f7 0x146a662c1b51989 0x33267fc519056a) (w 0xb9c3d14d018296 0x27a619c89e89a07 0x27a419882ad1a05 0x1a4c13e81c90c42)))) (q (q (q (w 0x2ca24f4c5330dea 0x1b644ad8d038a02 0x1e8c62f86910c8a 0x27a613e81c913d2) (w 0x1cea682c07f148d 0xab446d4d078522 0x236e523891d0fe2 0xd14684c347038d)) (q (w 0x188446d87a29a17 0x2246dc075176a 0x5940b1852b013e 0x266a46dc49711b6) (w 0x2ed43d1828700fa 0x343622f85f49337 0x30b2687c10914cd 0x344631082a3048e))) (q (q (w 0x53c348864512b5 0x1fc44e14d1398be 0xd5418486a11192 0x270e3108281040a) (w 0x9f44f481c91a25 0x270c4cd879111b6 0x2ed43f587a3098a 0x236e3b081950376)) (q (w 0x71c11083471905 0x2a5435349c38c42 0xa0414b83550fd2 0x34442f649c39386) (w 0x53c2bb87e9082a 0x63c30885210a6e 0x1a9c3f8872f0de2 0x1f41aa86a10d46)))))) (q (q (q (q (q (w 0x71c4e18791050e 0x6ec5da8195098a 0x9fc04f852a8a43 0x1884110888303c2) (w 0x92c0c04883868e 0x63c0a78c2d1387 0x1f41aa86a10fe2 0xd1c4418791050e)) (q (w 0x18840ca8497038e 0xbf40a181bb176a 0x236e3b088db05f2 0xd2a4f4c58718b1) (w 0x188419883370492 0x320e03a88b0952b 0xcca688c63b1541 0x2452689c257049a))) (q (q (w 0x34562628b8d176a 0x205e40b8b8d0a65 0x236c0d78d150fd5 0xbf40e348db832a) (w 0xc343f9818e9a2f 0x236e46d87d69a33 0x1e4268dc6451589 0x7241318d1d84fa)) (q (w 0x103268fc28100ea 0x2b9c3374d2186c2 0x1e443c68ae7850e 0x47c5104d238442) (w 0x349614683549443 0x1afe08f86bf12b5 0x71a44ac8950cbd 0x342419981810496)))) (q (q (q (w 0x270c1994d098c42 0x219e25d88669387 0x256a335c66b0685 0x28843d14d278cce) (w 0x34a625d8a669443 0x3422510c1951441 0x288418183050286 0x1c5a510c8db176a)) (q (w 0xc045104d09813a 0x17142db4a2191b6 0x349e69387788b8b 0x23c695cb590f21) (w 0x8b46184d2d80ea 0x54c44a897c9863 0x95c1278b9c912b 0x1e2c0ca88949a5f))) (q (q (w 0x10642514895971a 0x1e8a251c3630986 0xd2a44aca21112a 0xc0444a434b857e) (w 0x8a42e2489591b6 0x288603f88b091b7 0x1d7a698c09f04fd 0x106c3ae4d33898a)) (q (w 0x2b9a5aecb5d0ea6 0x15ca573c79100fa 0x6bc28f458b8b16 0x5d40b883309a6b) (w 0x1d3269bc51f0c42 0x71c110824d0bd6 0x14d41aa84150502 0x1a4434586f10d42))))) (q (q (q (q (w 0x1a2e156811f05d2 0x1a2c3a78d23038d 0x5d40b88333041e 0x143c31081950376) (w 0xc141818895176a 0x225469b88951a6a 0x14cc03e8d328d17 0x1a4413e86f10f22)) (q (w 0x47c48e82e900ea 0x2e2c5488354923b 0x266c37a87910d52 0x24743a7887d0a66) (w 0x143c0ca8497035e 0xab44618895176a 0xc2410582051696 0x225428f868b05a6))) (q (q (w 0xc04184c8951a6e 0x71c4418ae68d17 0x83c15f84970ebe 0x220c29087609107) (w 0xccc0d782bf176a 0x188444a817102ea 0x147c184868b05fa 0x1f5c44a8d37112a)) (q (w 0x2044350830c82e3 0xc2614a827a82eb 0x23c0c845218442 0x9f2441c1130d17) (w 0x343244ac29903b2 0x299a461c73f0e3a 0x142248ec6610daa 0xf024cdc6e50932)))) (q (q (q (w 0x74c4394a91879e 0x20c65a888090e7 0x142c56c8473079a 0x1cf41cb882b0a12) (w 0x1cfc40a866f122a 0x2b9e0a98515133a 0x11cc1e6808917b1 0x14242858ad908ca)) (q (w 0x245439e83971056 0x145439f88150cde 0x11ce3bf846582a6 0x2f6629481710f99) (w 0x29a2686c6a90619 0x239c4c94d2386c2 0x264c68f88b09a67 0x34de17c81c69a6b))) (q (q (w 0x266c4ce4d3985fa 0x12824cdc9151062 0x24544ce86d90a02 0x5d43ab4d3b9062) (w 0xd441a08aa09a7b 0x46456c8c7306aa 0x20c44ce86a10c8a 0x106c40c4d3f9022)) (q (w 0x202e40585349a83 0x63a6a1c1750ea5 0x18845084d459a36 0x1e54573877c9a8f) (w 0x344e3108d1295cf 0x1d826a4c82b031d 0x63a6a5c6a1061a 0x53c6a58d4d8fe2))))))))) (q (q (q (q (q (q (q (q (w 0x202a6a5c7911646 0x202e3c88b5d11ce 0x277c2f583e3089d 0x91c12581811016) (w 0x352c6898333041e 0x2c8c1a38bb50c42 0x53c4e1480b8f22 0x202c28787611a32)) (q (w 0x2c8c1a38bb50c42 0x2f640ca8d3d0f22 0x6ec0a18bb50f22 0x31c02981668287) (w 0x17ac126825915a6 0xce414084150fd2 0xd4432e83550a6a 0x353431086a10dde))) (q (q (w 0x34b2405c08f029e 0xa0451449c38c42 0x19741aa85350fd2 0x19724efc6a10dde) (w 0x17a42dcb9910b6 0xbc0778009044e 0xfe41da8361096a 0x105405d80b707ee)) (q (w 0xa7c5ce85eb03d6 0x63a05bcd130382 0x1b0442d80b7166a 0x344c4e189df0fe2) (w 0x1f34573880b152a 0x2e340e281950f22 0x50c0d787d7176a 0x2f640a48141028e)))) (q (q (q (w 0xd1416c40b782e2 0x2dc64341438c42 0x5c61c584b4816f 0x6540f5c1750ec1) (w 0x105c54b42d9976a 0x14cc14182850682 0xd541a8893d0a6a 0x2b643f886a10dde)) (q (w 0x1f0404787eb0f16 0x6bc3eb8bb5171a 0x2f640ca80b705b2 0x192435040b78f22) (w 0x2da324c62106aa 0x26d432440b78602 0xa1c3b046c19646 0x226c0ca87910d82))) (q (q (w 0x1e2a360cbd9016e 0x65444d87d708ca 0x1b040d780b70f22 0x1b060af899a816f) (w 0x1d4216cc2d90f21 0x1e3403e811f1992 0x11943bd478d8f22 0x57c28a8d2688cb)) (q (w 0x1e4431784650d82 0x20d419f8cca9017 0x1e643c088a50f52 0x6bc405c7cd1016) (w 0xb6605b819505b2 0x216e5938b2f1339 0x20ea4c6c98d0d6d 0x5d43a849c39a36))))) (q (q (q (q (w 0x28a60ca879113bf 0x65451481af08c9 0x1b02232c0b70f22 0x6540f581af16be) (w 0x20442bb88c69453 0x28a42324a9598b2 0x1e02232c7cd0f22 0x32243ab81af1a7e)) (q (w 0x1ea40af88310c8a 0x1f343c8819508ca 0xc0444d4465816e 0x277a16cc2d908ca) (w 0x350a232c62f032a 0x33e24efc62f0a52 0x9a24efc9df1a36 0x199c67c4315862a))) (q (q (w 0x6544ef84649453 0x119616c80b70f22 0x74418c833b0d55 0x8443cc81d30396) (w 0xd520e5c3010c12 0x1a8413581cb1136 0x20cc34a871d10d2 0x197c33187f118aa)) (q (w 0x1d5c0af8cf9050e 0x2c8c23287a90f6e 0x14a405b8791032a 0x98418d41cb85b2) (w 0x746353869706a6 0x11ec06883d71971 0x5bc3fe85350a66 0x196432286f102da)))) (q (q (q (w 0x1df419f851503a2 0x2240478083165a 0x1ecc4e1862f0a52 0xb6405b8791032a) (w 0x20c2068c1cb035e 0x1edc67c8645176a 0x1e440ca80d10f52 0x2de16c8529016e)) (q (w 0x6a431783390c91 0x3460d4862f0e76 0x1d840d4862f02e9 0x1a4c62f416f8f22) (w 0x746317866f0397 0x71a108c29f19c9 0xdcc42c42d98606 0x18f40e886bd03a6))) (q (q (w 0x1d044ce86d502b2 0x22408f81a90c5e 0x340a0e8c4c30106 0x1d044ce89150daa) (w 0x18bc3c881d1023e 0x18bc08f88b10352 0x29f20e8c7a30352 0x6a4317866f1a6a)) (q (w 0x1cf41e6850a8637 0xf36289873f102a 0xc040e8c1d10f99 0x1196113833287af) (w 0x49404c81e71699 0x188450f447b8062 0x19660b28c908c93 0xa04065843d0fd1)))))) (q (q (q (q (q (w 0x2401883550cba 0x1aa4415818f00ea 0x53c0d4862f0cde 0x22331c16302ca) (w 0x18840e08c2d044e 0xbc20080ca8d2f 0x71a200c0310132 0xbbc17884010d2e)) (q (w 0xce414083310586 0x1aa417e8ca906aa 0x6a431786210cde 0x10063c886630c92) (w 0x11ca324c003181d 0x2d7c0d4862f1336 0x197632e87e888e7 0x344c331c2290b65))) (q (q (w 0x34543c446978c42 0x6a423981530efe 0x7441eb84010f22 0x5be29580b702de) (w 0xd1c199824b02f1 0xd1c23241d18c42 0xfbc29543d78c42 0x5a20b7c16f0803)) (q (w 0x842232c003000a 0x1e346a24473887a 0x96a353c1a90c5e 0x18bc2e48ca90672) (w 0x1e3667581828d57 0x32420a86ab116e 0x6a4317862119d2 0x10c40a286ab80d2)))) (q (q (q (w 0x16467480c90186 0x6a43178169175e 0x1e320a2c47300d2 0x10541fe86ab0492) (w 0x6a43178ce90192 0x3221fec47300d2 0x3d41fe843119d2 0x1a9c0e38069028a)) (q (w 0x1f340a783050606 0x35120a2c62f0352 0x2dc295814500ea 0x5160a7816f0352) (w 0x1a9c1fec15f0f65 0xf7402f80088d4f 0x5e40bf80ff0a3a 0x3240188247049e))) (q (q (w 0x14765678069018a 0x147407a89b502f1 0x147603481a90c5e 0xd7a355cceb02f5) (w 0x10dc21886ab01fe 0x6a4317851d082a 0x57c3c9443180d2 0x1a9c2188c848a3b)) (q (w 0xc0c0b787cd016e 0xc0420081450f82 0x2dc0d4880a816f 0x10aa05bc30102de) (w 0x2eda0a2c6b10d9e 0x2a543f4416f8352 0x13140b782810512 0x6a431781eb0fd6))))) (q (q (q (q (w 0x14ac05b87cd0f22 0x5be29487c0816f 0x23c06841eb816e 0x163c16c44018f22) (w 0x10c62f585ed1a26 0x1a9e40a850307ed 0x53c14084310fd1 0x1b240c786a7082a)) (q (w 0x6a43178ac50c8a 0x10043c88289011e 0x307a0f5c7eb03d6 0xcc417e85eb1a26) (w 0x63c353814f082a 0x188456286450d92 0x1fa2218c1a90c5e 0xb4433546a78512))) (q (q (w 0x1c0a355c62f0c1a 0x74c355857f196a 0x574199820f04da 0x2b640c7893d029e) (w 0x1914378867d0e5a 0xc6c562866f1022 0xc440d4862f0c42 0xa0c1428339011e)) (q (w 0x2dc0b784010512 0x7ae3d181eb0f22 0x337218dc67b04d9 0x10c435341eb83d6) (w 0xce40688281011e 0x6a46718791011e 0x34605b816f03d6 0x1faa0f5c33f0e95)))) (q (q (q (w 0x28a40b744018602 0x3440d4862f0f66 0x71a05bc791016e 0x18a467640d1848e) (w 0x15fe15089e88863 0xd3a05bc0b70fad 0x18b4678467b8512 0x1e361e485b68d57)) (q (w 0x1422405c20b12c5 0x2af2419c50b1342 0x1c3c2df489b8c42 0x130c20c881892c7) (w 0xadc22f85f69337 0x7e100801e9343 0x8062f48257117d 0x270e1a4825502f5))) (q (q (w 0x317a4efc54f12d1 0x7245aa49e983a6 0x25be10b896e943f 0x28b250ec4bb1439) (w 0xefc2864a2988be 0x74c5f043bf82ba 0x29f62a88c0c945b 0x26120a8c151031d)) (q (w 0x5324c2c3bb02a6 0x47c3ca4a958052 0x2af631587e8952f 0x9a2567c83b0f65) (w 0x6644c24ae7811e 0x2cb60af8a7a930b 0x2cd641d8ad90ef5 0x34ea5a6c11f11b1))))))) (q (q (q (q (q (q (w 0x1d8a5aac4c70226 0x1efa0cec1a3033a 0x1ec25d7c76909ae 0x135c3f54bb789ae) (w 0x14b440b4bd98eee 0x2ede5db8766902f 0x2cbe3b48b2f1225 0x1f325f2cbe50a6d)) (q (w 0x2f92607c777098e 0x68c3a44c5597b2 0x131c3b741a7834e 0x5fc248810498b3) (w 0x68c5aa4c8582f2 0x299c43687fc96ab 0x324653184b69913 0x1d42654c063018d))) (q (q (w 0x6440c6807d02be 0x4ac09680089973 0x32461bf8c909997 0x85e3d982170fc9) (w 0x207a410c3c71041 0x298e1bf8a6306fa 0x338e1368045031d 0x227c163802d1205)) (q (w 0x33961bf84b6913f 0x231a675c2310b71 0x57c4d548c79022 0x33c62c388be9357) (w 0x243e01584ad121d 0x77e0ef82070add 0x1e9a34ec69d0b71 0xea681c767098e)))) (q (q (q (w 0xee06180c9075a 0x30521d6c6ef18a9 0x96460b4c15841a 0x315600d8c78982f) (w 0xf5a632c25918c9 0x18b44ff43d782ca 0x236e30d88da93ff 0x32ba5fdc48317f5)) (q (w 0x69463b4c79835e 0x2c1e30d8b0698ef 0x3242657c52719a5 0x14a45314c918a52) (w 0x24f6313893c94c7 0x264a1d4c3a91425 0xa7c66f4a138c52 0x2e5e1ad8b9699a7))) (q (q (w 0x8d266fc24d038d 0x25ec27e4d15848e 0x5543c5497b8a96 0x34665fc88c682ab) (w 0x2b620cfc19f0e95 0x1d843c5807d0332 0x24b40cb819e8333 0x151c27789f4833f)) (q (w 0x152c539897a89df 0x95c590490b9216 0x29ce1618008925b 0x2fda590cd190fd1) (w 0x13143d44d1983c6 0x452b47a78f4e 0x2fa65f488ae94af 0x1f045f8807f10dd))))) (q (q (q (q (w 0x346e3e687610eee 0x1f5c693c4c50f99 0x2efe5df8be89a5b 0x11b20cbc1970f01) (w 0xd844d64bfb97f6 0x2bf4138840e935b 0x271e25d89c69a6b 0x157a5cdcb9b04f1)) (q (w 0x13143e9449b8936 0x1ec269dc7e70f92 0x17f42bd47a78f4e 0x17dc47b85649a7f) (w 0x12cc25b845506c2 0x23de1b0895e8acb 0x15926a2c221038d 0x24c6494d4b8aa2))) (q (q (w 0x35365ec8b209927 0x353e13d824b0075 0x99a6a8cbef04f1 0x10546904d538512) (w 0xb0c09589049a43 0x103c12988b89aab 0xf1c04e827b15fa 0x4a46a54d57845e)) (q (w 0x1f7c69687e51a97 0x1c7425d852d13b2 0x2c843a086fd0e7e 0x3bc1634d599a9a) (w 0x1fec3ef4d5b85ee 0xd843a086fd0ff7 0x12cc6ad81c9096e 0x13143e681290976)))) (q (q (q (w 0x1fa46ac8b211a9a 0x301e04a8c069a9b 0x1eaa6acca730661 0x2545264d5d9992) (w 0x131425987cc949b 0x3940044d5f8976 0x4a43fe8bb69ac3 0x26d46ac4d638212)) (q (w 0x35960d78178936b 0x359e11682c3066d 0x19344cd84250121 0x46431e86370d6e) (w 0x2b41aa44258022 0x2f1a056c8110d42 0x35343f5464d8086 0x353606d850c9337))) (q (q (w 0x2f1a6b4c2c9038d 0x271c2844d6b876a 0x42441886e5122a 0x1bbc5f249c7933a) (w 0x2ccc1a54be59022 0x186c11883370666 0x4641b386ac8697 0x1b645338a69023a)) (q (w 0x1bc429985130a22 0xe443564d6d9062 0x299c534811d0232 0x144c2888c4b0db2) (w 0x1f3441886f10a66 0x35be01e852d1a5a 0x1d8c3c18d4b0f09 0x271c25d84d702a6)))))) (q (q (q (q (q (w 0x1bf438f8b5f122a 0x266c2aa834b0e82 0x174522434b9ade 0x103c1bb872a948b) (w 0x1d8404a83778822 0x1ac410989629a97 0xeec49e859d0b46 0x17442a88d4b0f82)) (q (w 0x1cfc37f88310de2 0x10540ba87e50fbe 0x245462585110a26 0x10f41bb45a38f22) (w 0x2c9c3a48075175e 0x159408481291162 0x1d0438f86fd0aa2 0x135c3f281750976))) (q (q (w 0xd1c242818086ef 0xbf460f846d0912 0x18409489050966 0x5d41bb87f90eb2) (w 0x14b43c885a30976 0xd2c6b780071336 0x15960498aa686ef 0x168e4548d091949)) (q (w 0x8ac2b28c2f17ca 0x9ec0ec8ca48ff3 0x424458807504fe 0xd6c2d1838a92c7) (w 0x258c25984b708da 0x1c4cd87f90976 0xddc1158c2f1ade 0x221a5c9d90696)))) (q (q (q (w 0x17f434443779aaa 0x33c50a85f70722 0x242a8845f093e 0x144c3f287cd0fbe) (w 0x1b6448a8c4b0a22 0x34b43a0871f1062 0x339a2d1c52d05ca 0xc442d1468988be)) (q (w 0xdde1a583770b47 0xd2c1bb861b1369 0x186c6b3800886ef 0x168e1bb834b0b46) (w 0x2dd41aa824106a1 0x231c40986a10a26 0x212a3fcc811122a 0x212e49583550502))) (q (q (w 0x12ec25984b708ce 0x764582812b0ff2 0x168c004812b142e 0xd2e1a5899b06ee) (w 0x1b640038d0f1205 0xd2c3e684c51062 0x1d04397887e86ef 0x10542d1c8110d42)) (q (w 0x26d64cd89639896 0xddc4da8d631205 0xd2c00388310c8a 0x240c4d587b286ef) (w 0x23965ad88e49207 0x20ea481c0071205 0xf46b64425884a 0x26ac21287aa9357))))) (q (q (q (q (w 0x1b64288851314ce 0x20c448a8c4b0c8a 0x1f34262825d007a 0x3124289857a884b) (w 0x29140e384150592 0xa04120827b0446 0x1bf42b18cdd06aa 0x133c40886a10e82)) (q (w 0x3494048457b813a 0xcf419d864b0c7e 0x337400888810d6e 0x35740af883b079a) (w 0x7240ec857b0f56 0x2394163836107de 0x133c2698d63096e 0x191435089630976))) (q (q (w 0xf400388311022 0x266c1a5842504ba 0x2b4567403d86ee 0x20c462586450ec2) (w 0x103c55585b48123 0x2b611783c7013a 0xdde39686a110fd 0x358c25b889f1abd)) (q (w 0x26d425d84c50f9a 0x10961a588310c8a 0x102c1ac83df11dd 0x26c04844d3930e) (w 0x29a41b08bf10822 0x20c440c86d9082a 0xd2c3e68425098a 0x356c34f884a884b)))) (q (q (q (w 0x12ec6af84b708ce 0x1094004812b136a 0xf64cd803d0696 0xd2e14d81d904f1) (w 0x102a212ca8d1ab1 0x58c40b457b91ba 0x59440b464b8012 0x192e01e864b007a)) (q (w 0x349c259812917b1 0x271a325c64b0976 0x11bc004816516be 0xf40a7864b01da) (w 0xeb240bcbff0c97 0x23946b181290fe2 0x212e3258902875b 0x192c42585650121))) (q (q (w 0x24601e899b00b2 0x212c2b280ad0759 0x16404884c50f9a 0x205c2aa803d000e) (w 0x22048c64b1336 0x1fe46b08d5f01da 0x18ca01ec03d0122 0xf22048c05b00a6)) (q (w 0x6a401e40ad87fe 0xeb621e8a4c807b 0xaaa1ffc03d0fd5 0x8c1634565840a) (w 0x79c58a464b804a 0x78404f88d68ff3 0x212e0d08768902f 0x9f413f82051a89)))))))) (q (q (q (q (q (q (q (w 0x1423688f290ff 0x14483489f95e6 0x241e15280c69207 0x1d32270c4e11485) (w 0x6da3a6c28104f6 0xa7c65449638302 0xa8a4d5c095038e 0xe941c549b5845a)) (q (w 0x290e5308008938f 0x9e2526c3c311e1 0x309c47f4a618502 0x2aae15882e6951b) (w 0x1f6a579c1950a95 0x1ca582c79f19ae 0x2c5606280cb04a2 0x1e7a3c7cb050f1d))) (q (q (w 0x27fe3ca874f13fe 0x26d2582c5831411 0x16cc2f38207048e 0x7f45e949b58bd6) (w 0x28042c1856f16b7 0x259430083069403 0x8ac5584b5f92da 0x2ebe1d084b096eb)) (q (w 0x1d2a5f2c6250fd1 0x1d825ffc1a50336 0x1b8451a4c2780fe 0x311c3b64c2f8ffa) (w 0x6a43db41a7834e 0x31260d487d0988f 0x1fd2654c1a10ec5 0xc6a3facc630222)))) (q (q (q (w 0xf8c3a3431b83a6 0x1407381708e8f 0x318e0cd8ca882e3 0x32a622381b50a95) (w 0x1e0266bc1a50ea5 0x1faa3c0c1a90336 0x66c3c546298c52 0x1e2c49387e499cf)) (q (w 0x74c3a749278f82 0x7046784d098eb2 0x2a960f28aa499e3 0x343e03080690469) (w 0x162a693c41b0fc1 0x7942ba458b83b6 0xeec6934385870a 0x71a693c3fb07f2))) (q (q (w 0xce45a14d4587ae 0x254a5a1c3510502 0x9a26a5c4850916 0x6944c04d599646) (w 0x1f6c0e9879e9abb 0x2af655e87d69abf 0x1d426b0c48f11fd 0xa444014d6380fe)) (q (w 0x2d0c1aa4d6780fe 0x35b60d487d49687 0x35be4a98d4b174d 0xbdc5b6812b0011) (w 0x35ce5a881c69ae3 0x35de5a98d758c42 0x19c261cc0231871 0x9ec3c846719876))))) (q (q (q (q (w 0x20603a80811877 0x1dda6bcc6451301 0x35f63d18d7b8602 0x34726bfc11f0226) (w 0x158c03a8bcd0392 0x1054363881b164a 0xc58b4d8186d2 0x12c258bcbb312aa)) (q (w 0x12926c1c90111f6 0xda4252486d90da 0xda436b84a49b0b 0x940f74d819b02) (w 0x2f24051827c9b0f 0x36043ef4d8983de 0x36063b287cd0f82 0x177e21f85df12f1))) (q (q (w 0x28ee13c8a3b04f5 0xfdc1dd8c7b0f8d 0x6343fe8c4c98f7 0x2e8c3a38522989b) (w 0xda442c45238a4a 0x362e03f81908e8f 0x240a34ec22d0d39 0x88412d49038046)) (q (w 0x26b64d683f89b1b 0x363e4b682df1841 0x1ada6c8c06102f5 0xc1a268c4d109aa) (w 0x2d6c5b244d585be 0x2d3a5adc5830c36 0xa54552827917de 0x3656668854a9b27)))) (q (q (q (w 0x6e2455c12b1155 0x2a2a6cbc0c700d2 0xfe2545c529025a 0x144c29a4d99811e) (w 0x1a46c64535882e 0x14a42594d8d868e 0x42c31e417182e2 0xc00381309b37)) (q (w 0x11fc06986ac8263 0x365e6cb80ca88ff 0x36764bf82531249 0x33926cfc5c31739) (w 0x34c0c64ce58a52 0x60a069c10b027a 0x53c0c94da1817a 0x2fd60038bf49b47))) (q (q (w 0x153266ac81119a9 0xf6c0564da58e72 0x369e0f0882c815b 0x226d4c0930a41) (w 0xcda6d5cd31013a 0x30da6d6c2c301ca 0x18843388c3785de 0x22f645e84128ce3)) (q (w 0xcda547c61b151d 0x21dc4fb4daf983e 0x78c2ba4877964a 0x36c621c8d9c93ef) (w 0x41e234810701e1 0x64a4b0c1e712c1 0x15542ef4db390da 0x18845ce85e90bd6)))))) (q (q (q (q (q (w 0x1b245b54db58a4e 0x29562c78a549b6f 0x3326dcc6d914d1 0x12926ddc24f04aa) (w 0x153c1b085f10e46 0x1c8e0ff89650ae6 0x295652a853b1221 0x1e426dec5510fc5)) (q (w 0x1b842864dbf8536 0x268e2a889a28dc3 0x37062c18ab512d9 0x2fc46e1cd7f0949) (w 0x1fa422f85271b82 0x14943e686290c5a 0x2fc42524dc5976a 0xc1417f89650eca))) (q (q (w 0x28341af8601038e 0x16c42e185c111ea 0x37142fc85f10a9e 0x14341da83bb0fca) (w 0x198439e871d0daa 0x149c3e086210cbe 0x18a431687e908be 0x37165da85250f9a)) (q (w 0x66c6e28d7f0319 0x2ed429287cd0f16 0x35fc3e64dc58c52 0x371e5da86290a4a) (w 0x1c7444989df0be1 0x260c32f836917e2 0x112c3b081a51302 0x1f0431687e9082a)))) (q (q (q (w 0x224c2b649df8f9a 0xd841b48bf10a9e 0x1fc38e8db30be2 0x6cc0c687610cbe) (w 0x371c4ef854d032a 0x149c3e08a0d1536 0x18a431687e908be 0x37145da85250f9a)) (q (w 0x185631485f90c2a 0x684089891d1225 0x247625d84f70eee 0x1fc3b081b31979) (w 0x371c54d8bf11b66 0x185448e8a0d12da 0x117c29387c11b8a 0x1f34314862d0fd2))) (q (q (w 0x1f9230acbb50a4a 0x129434b86d71466 0x23245f88555038e 0x18644b685771126) (w 0x1fa4293862114aa 0x1a5e29287cd08be 0x1a2c4efc1a10eed 0x8b40e38791060a)) (q (w 0xcc419b87e5068e 0x17d42f882ad0aa2 0x1b6c369882b0e3a 0x18843ef8bf1094a) (w 0x14fc0e846d38f82 0x160c39181c71b3a 0x50c30384930da6 0x149c6e386970bf2))))) (q (q (q (q (w 0x18a431687e908be 0x1e2c0a785250f9a 0x18540af87b302a6 0xa740644143976a) (w 0x23c3b0879100d6 0x684535807500fe 0x14ec27b88f50eee 0x1e2c0a184bb0a7a)) (q (w 0x1f34314861502a6 0x149c31687e90f82 0x28220a1cbb50a4a 0x346c2c18ab50aae) (w 0x14f627b84e30976 0x103c1b0807510dd 0x206c52446159202 0x154403a86d7104a))) (q (q (w 0x15dc4498a6b14ce 0x18541e187e5149e 0x26540ca81130a7a 0x12ec2e881430a36) (w 0x1ddc27187cd09da 0x18a447a843f09ee 0x247229ecbb5166e 0x1e2c27187cd02a6)) (q (w 0x14f65da86290a7a 0xc7a30ac61b1369 0x18a459b853d09f2 0x35fc5374697976a) (w 0x25541da850f06c2 0x10e43e686970b1a 0x2ed418f8a0b0286 0x1b4e59b86290a7a)))) (q (q (q (w 0x20ec56c89d90ef5 0x654369841100ea 0x269c1e58a9d042a 0x141c373882b07ba) (w 0x50c21c8955076a 0x163422f850f1416 0xc7c31487cd0d2e 0x1a5e29e8b37176a)) (q (w 0x222c25281391af9 0x196c32386d502da 0x2a1444886e70dc6 0x117c450878b02aa) (w 0x27643d941398c52 0x143c2a581950272 0x1f0450587df06d2 0x14f40a185450d2e))) (q (q (w 0x2ed43148b370f9a 0x5b630d8cea82ab 0x15140aa8a0d1535 0x2cdc29e8bb50286) (w 0x268c3f241558c52 0x1f34494857708be 0x1f7c28786970f82 0x2ed40a185451416)) (q (w 0x5543148b370a7a 0x14f427c862882ab 0x1b1436a8dc28cb7 0x18a43ef8369164a) (w 0x105434b87c10f9a 0x9ac3c846d380ea 0x170c2f48281052e 0x15cc0e481ff038e))))))) (q (q (q (q (q (q (w 0x19f436383f906c2 0x153c2f887250e42 0x25b42fc860112d2 0x1f0429e86290da6) (w 0xad422284150d2e 0x1d45da8b3702aa 0x1252369c7cd08be 0xb1c17b861301c2)) (q (w 0x150c08f87a31ab6 0x2cdc15a853d0c52 0x1dda2a1c109176a 0x124409c814d0276) (w 0x150c2a3850f1536 0x186c25287b30212 0x7242ef845f10ee 0x1b1436a86fd0ac6))) (q (q (w 0x155462a8369164a 0x15dc2c1858f0fbe 0x18a40a180750da6 0x1a5c3e087cd0a7a) (w 0x55415a8445082a 0x28d209ccbb5166e 0x360209dc6c30e7a 0x2f740e382fb0606)) (q (w 0x4ec5928b230f22 0x24443d985770bca 0x112c20a861b09f2 0xad4247850f0272) (w 0x1f0429e8a0b0fbe 0x1f340aa845f0d2e 0x4ee5da8629166e 0x155409d85df0cb5)))) (q (q (q (w 0x1a5c29e86291416 0x4ee5da8b3702aa 0x1b6a247c1430c45 0x124608f84a518de) (w 0x20ea2a1cbdd038d 0x2c8c1fc86cb1056 0xbfc17d85430f22 0x1a5c3e084910f46)) (q (w 0x4e40aa844b082a 0x14f409d8547032a 0x117c30d87b30286 0x18a459b87cd091e) (w 0x2c8c43a413b976a 0x17a43c887250502 0x7240ff85430be2 0x17e4300854f0b4a))) (q (q (w 0x160c4b689690ae6 0x4ec1b083690fbe 0x18a409c848f08be 0x1a5c3e087cd0a7a) (w 0x55415a84450896 0x1f7a09ccbb5166e 0x2cdc1b083691502 0x1a5c3e087cd0c52)) (q (w 0xa5c5768aac8277 0x117c4cf8b68891f 0x1f3429e86190bf2 0x154409d84150f82) (w 0x11142ab89c50fbe 0x4e43f2869702aa 0x12465da8629166e 0x157c38086c916d1))))) (q (q (q (q (w 0x10543e084910aee 0x27143ef85510276 0x1a5c0aa84450aae 0x18a459b81390fca) (w 0x2d0430e4139976a 0x9f431180811776 0x50c03a8b230f22 0x10e43e0844b0ec2)) (q (w 0x121c30c85e508ce 0x18a409c8bb5056a 0x2cf2040cb370a7a 0x374166836d039a) (w 0x158418b8045047e 0x16742f885f70abe 0x1c7437e850d181a 0x1b0c362873d0dfe))) (q (q (w 0xfda09dc3bb0aa2 0x16641dd813b0102 0x11543ef87c1082a 0x25cc24386190aee) (w 0x2cdc15a8439141a 0x14f43148139176a 0x1f042258c268103 0x4ee5da8b370872)) (q (w 0x83c18e82bb1231 0xdb428683b515fa 0x260c34a873d06ca 0x4ec41d815f0cbe) (w 0x1f944bc861b0f66 0x1154243893f0102 0x28343ef855512e6 0x1054314853d0272)))) (q (q (q (w 0x1f042258761087e 0x2cdc15a84710872 0x362a040c195176a 0x4241b0807f1132) (w 0x2046c784b30962 0x18a429e8139032a 0x112c3b084150286 0x2ed459b84390f82)) (q (w 0x27e45058d4a8103 0x50c21c82b50102 0x14f45da8139141a 0x305a040cb370c52) (w 0x4ee20780c700a2 0x282c6b786810011 0x2ed459b8a0d0a8a 0x4e4314853d0286))) (q (q (w 0x22ac17d89ab0102 0x360c49184f90b1e 0x5040db8a0b1ade 0x15142a584850966) (w 0x4e45068081153a 0x50c59b86290a7a 0xa7460c4155976a 0x714635879100e6)) (q (w 0x5543d183070552 0x4240a08923036e 0x152c1ae84850966 0x163c2bb87df153a) (w 0x35bc6c1836109f2 0x18a409c8a0d1416 0x2ed40408545166e 0x6da039c53d0286)))))) (q (q (q (q (q (w 0x2820aac0b50606 0x2d40aa81c7052e 0x55618081b68143 0xd7c51280a1081d) (w 0x152c54e80730a46 0x163c5058d6f0d02 0x50c040854509f2 0x14f45da8139141a)) (q (w 0x29e2050cb370c52 0x2d4050800708da 0xd7c2918a25081e 0x2a745058d6f00e6) (w 0x2834040854b0a8a 0x2cdc314853d0272 0x1f22039c143176a 0x25fc4b8408188be))) (q (q (w 0x28658f88dd06be 0x72409cc2790f21 0xaa615b87ae8287 0xc7626588530a2d) (w 0x16fa1b2c27f0f21 0x1c56b44458e1a 0x148e509875e8923 0x2dda29ec1a11105)) (q (w 0x11a22d2c00700ba 0x1b8441d45df974e 0x1cc4c9462982be 0x197e03988b08cb7) (w 0x269234ac45f1429 0x22943fa469780e6 0x1b0e03987990eda 0x1a5a333c6671899)))) (q (q (q (w 0x1cc1a846c58672 0x16c41ed89788d97 0x1b5e14b8b448da7 0x1b8e4b483a10ad9) (w 0xe841c480271059 0x149c3e0456b8ad6 0x1c8654d854c8e03 0x1a406680350296)) (q (w 0x1c8e22f8a3e8297 0x264a392c4cd1365 0x265c3d247f58522 0x326c5e8856e90a7) (w 0x6844ce486f97ee 0xc0403987690226 0x21de039894690eb 0x224608f888b856e))) (q (q (w 0x244a184c2250611 0xd4440288998342 0x68431086a91056 0x247636c84a4900b) (w 0x1df2491c0731061 0x18845a449698336 0x25fe047819292e3 0x14340c983f30949)) (q (w 0x260e2aa8b6e87e7 0x17aa4cbc0730e75 0xc4065499f887a 0x2a6c27749a3812e) (w 0x191449144ef90be 0x5324d3c18d10bf 0x33406581730046 0xa0450941738062))))) (q (q (q (q (w 0x135626a86189357 0x22d24d9cd1f05d5 0x361c13c48b5855a 0x3bc16249b584f6) (w 0x13d627a8ca893f3 0x2d0a504c62d19d9 0x1cc4084a25845a 0x28fe0f28d309467)) (q (w 0x24ae30d892b1449 0x15c2512c0751a91 0x15c613e85ed0806 0x187c35283bb0b41) (w 0x1c160fd870494ab 0xb9a277c1b109dd 0x29942084a678572 0xcc4422832e94f3))) (q (q (w 0x1e7422f8c0a908b 0x1a4c5a64a858f2a 0x130c35b46e78dce 0x21743894aed897a) (w 0x90416788cc966f 0x34c09e81f9001a 0x34e0c8813f06aa 0x103c20883a311d5)) (q (w 0x25642718d6e83f3 0x51c01b42cf8a4a 0x10440ff80b10036 0xde42a583b30ae6) (w 0x6e29384f30b12 0x2f1a01bc19b0f0d 0x2c2444e40b18dca 0x34e0698350828f)))) (q (q (q (w 0x2f2413f80930555 0x13ce17f81c68767 0x1cc39f48cd85f6 0x2d260fc8548968b) (w 0x1b6432d8a290f99 0x1cc39f88310e7a 0x66c3c44b4d8a1e 0x12ec1408b4c8f13)) (q (w 0x149c6628cab09ca 0x2dde0af87ae969b 0x1e425d3c11f05d9 0xadc4a24bb5852e) (w 0x2862e080a09777 0x32d418c833b0c71 0x191c15789470316 0x16e2157c0730cde))) (q (q (w 0xd4218cc3c7045e 0x1cc0fa82e70626 0x279e1ed89e6928f 0x113251ec0e51479) (w 0x59c199444d923e 0x9ec0fe882c923f 0x2b444c141fd845a 0x8b414c809b0126)) (q (w 0xbbc0f44bdd83fa 0x2b2605c02503fe 0x3046d040ad80ae 0x47c4368a468183) (w 0x1f5c59c87c09833 0x32a63f68cd098df 0x9e256fcadf0e81 0x329615f834b194a)))))))))) (q (q (q (q (q (q (w 0x32f6311832904fd 0x1b4a668c8e71ab1 0x1ed2675c6211172 0x346e3dd87b90d12) (w 0x1f3a638c1a918e1 0x6cc67e48a39146 0x2f5267eca9b132a 0x92c11a4bd587c2)) (q (w 0x8ac6524d49818e 0x2cce30d8b329a97 0x1f3444987130fc9 0x224e113825a8e27) (w 0x1e0441f81651b21 0x300c3e94d59832a 0x2c043984b5d96ba 0x44c3b6473195f2))) (q (q (w 0x2c1e4708b069603 0xc031c0630075 0x149c3c08d329807 0x34cc04a80629a67) (w 0x1e443c081b919d2 0x2dc17f81c71a8a 0x149c55e8003057e 0x274177827e80c7)) (q (w 0x18e0318abd8456 0xa044158c030331 0x6e40ccc9930cde 0xafc0e38d450f02) (w 0x149c0398791016e 0x344c56a83329a67 0x34cc1138053080a 0x18c55e82ff038e)))) (q (q (q (w 0x2692031c621057e 0x1cc1808d4518c6 0xccc19c82bf05fe 0x156310805500a6) (w 0x318c55ec2810cb5 0x344c0a7866495ab 0x11bc24a86130bd2 0x23d42928539179a)) (q (w 0x1996039843f056a 0x19c02f83211125 0x300c2278ae90b8e 0xea456a86650372) (w 0x318c0e3822700aa 0x18c3c88d450206 0xafc17f83010586 0x31c0db819880c7))) (q (q (w 0x17b42f58c1504b2 0xc0463180730006 0x35146318063157a 0xc043c88055038e) (w 0x352a02ac2bf05fe 0x35da02ac05505de 0x13ca031c22b0ce2 0x1a8432e4067857e)) (q (w 0x66603981039022 0xc043c883d718c6 0x15602a806300ce 0x1772031c22d1865) (w 0x1e42033c0730512 0x40e0398c630206 0x32a0dcc2950f21 0x23240e342278366))))) (q (q (q (q (w 0x29843c8432183fe 0xc5848b5687af 0x242227c1e3169e 0x2c72048c059113a) (w 0x105441344f3895a 0x19960a7817a8cbb 0x28f2338c09b0821 0x1f6a449cdad0492)) (q (w 0x17b2530c7e10d12 0xd74507458f8b1e 0x6e219801a941f 0x2cca56ac61b1711) (w 0x146aa4ae98452 0x2cce3168c60963b 0x198a213c62b084d 0x189c01e46638c36))) (q (q (w 0x189e0da8b4c807b 0x359a5a6c1c11805 0x16c2d24b898c5a 0x3be07781708b4b) (w 0x5ca0b8c52517ad 0x14c0484173835e 0x18b631686428123 0x1132312c62519e5)) (q (w 0x18bc2ea444d86b6 0x18be0e08d4e8bab 0x16d2321cbe51641 0x15c57e85e90ace) (w 0x89413c85c3155a 0x1cc1a945b5852e 0x13ce01584f286a7 0x2e2201ec6090079)))) (q (q (q (w 0x39c0774afd834a 0x246001809081cf 0x1a72077c62b1a81 0xd74226462b8c36) (w 0x18be14a862e889b 0x190a0a5c1af0295 0xd8425246438c12 0x2c86052802e8d3b)) (q (w 0x317a5c4c11f1b09 0xa046584bd79a3e 0x300e225876097cb 0x1e4260acaad0f21) (w 0x213413541d983b2 0x8a444d484d829e 0x318629f85ea9867 0x2b7a658c0531699))) (q (q (w 0x335a56fc7cf1146 0x303c29b4cf398f6 0x65c3b64d33892e 0x2fb42db4197833a) (w 0x8942da82970bd6 0x173c4bc419d8b86 0x238c61e827a8b6b 0x6540be8c628b9f)) (q (w 0x270e4e1817c9a83 0x2ae655c820715a1 0x1e926a2c5210f21 0x8944da4d4b82be) (w 0xf842d84d4f838e 0x226a6aac62107da 0x5a22e7c6210b9e 0x88c13f4d6780a6)))))) (q (q (q (q (w 0x1c0514d6f91ae 0x2f0c6374d77800a 0x3c2637c7c10fd2 0x22843d94d7d8246) (w 0x35fe6d5827e9143 0x16c62d88cdf0b71 0x2ad400d8a750a89 0x149c21c8a0f1b82)) (q (w 0xab443c4a0f8b06 0x29d62a785550bee 0x29fa6c0c11f0f35 0x35823f6c48b0fda) (w 0x106c3d74a7f8916 0x163e14d858e9ac3 0x127c5948b791b01 0x8bc1d94b798942))) (q (q (w 0x146c2238cfc845f 0x331427a88ea8767 0x23ae2938bb11956 0x10ec5c9844b0899) (w 0x5c64ca817111e2 0x11362c187ed1415 0x2ffc63184f71955 0x1fc0f547ed832a)) (q (w 0x7ae0398cc71882 0x1de43a789850f39 0x57c0f549858f3e 0x7ac6b18b3483d7) (w 0x1cc4c2866f1056 0x7ac429877c83d7 0x65455e41eb80e6 0x141c39e8b4490a7)))) (q (q (q (w 0x245a4cac3bb130b 0x26445d2491780e6 0x2e961b48c249323 0xd52612c2dd0299) (w 0x1d0c3b14cfd8336 0x19bc0898c510d52 0x1f346318073133a 0x1d40478c3a9ac7)) (q (w 0x1e544c0874e9b07 0x2674418811f0c8a 0xdde26683769b0b 0x1d3a6c3c85d18f5) (w 0x3a42374da1834a 0x2f465e887909b57 0x20026d6cc290f21 0x1cc473875d034a))) (q (q (w 0x23c0cd89ba9b67 0x1de26e0c0730f0e 0x1f226e1cad9148e 0x83c5734a6194c2) (w 0x94406282a695cf 0x104402b8a429b8b 0x34da6e3c68110c6 0x14545f34d378e16)) (q (w 0x24925f3c9151032 0x2826e4cb9d07ca 0x95c0e340a186ba 0x15443d54dcb85b6) (w 0x2df43ce4dcd8f5a 0x16fb 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(11,10847144907794660253719),(13,1121523315909451977),(15,126455515504777),(27,131951865233441),(29,435805674616520401644369838214),(30,8486502173637977514081),(38,544755279439118145865691332752),(39,6494024117452704669832),(42,9187482954240879911051),(49,1062978719843836079),(51,1657386792259289135),(57,129),(61,12322888955985366491143),(64,131955757547603),(72,67103279127421206809239691),(80,75264524660122166715080909),(82,113261375783055),(83,117659959230615),(86,14027415695),(88,235851083235354),(91,123160269013145),(96,66498631664601462463430801),(104,98967926169768),(105,6491079259500535909021635657777162),(115,8486475169636828995731),(119,508960090113040416),(129,131953073553560),(131,4340960596166344098156036932944019),(152,117657945956491),(153,136903627759817),(154,9224214310052397531275),(156,96768433111086),(157,4807480784314668964044092661153928),(161,96768432128039),(162,33853022367048455967801360),(163,8523413676186657964167),(165,68009751991586206961049745),(168,1288061931168702478),(170,1121496923335000208),(171,213858971246598),(173,2176950012070290743302),(182,1058470170803527819),(183,14967038030),(184,8302034750494813167761),(185,534852967607865303783185719431),(186,70371898556433),(203,123155772538913),(204,16106512416),(206,9224457533571414220973),(207,85772108693537),(211,123155504037921),(214,175928370495513),(220,97318390079534),(223,222104838832168),(229,238050106335270),(230,31131758528153741401669642),(231,13208413748962376736809),(232,67404514305009850864844948),(235,74962256293718159898493070),(236,100616656707630),(239,1040455771018895529),(245,4868357723081329178405719301816352),(246,9187564044322335940742),(251,891425031574052344718489616454),(252,8191349783555661750414),(254,1058448728514699406),(256,1085496168627544240),(264,72845455256526777952116878),(266,1085491219751624864),(267,128655343083563),(275,68009751991577410062631048),(279,72544219934816898037104779),(281,851278747542053002),(339,131953275027600),(340,1080966172666945587),(343,17833685179344263221166086),(346,132506252378321),(355,837770147146154130),(359,75264118786712700137881800),(362,103915862761628),(364,136900741759129),(388,1058442131310518414),(389,16644489368),(390,1441222252657115153),(394,91276150149420264703877134),(395,916185040805901156987932467227),(396,9224430507025914781835),(397,4722830383870988599310),(398,237712598352011357381414060057),(399,1085491220020134095),(400,1126002722723913882),(421,1085468127255675049),(425,175925887369248),(427,220457719136328),(434,93469629595694),(443,124528251687765581783891993),(446,1040453574210543817),(450,1040455773166362759),(468,16711819465),(470,8892389111500119351435),(473,9187491980680044454033),(479,190222692925451),(480,32039412254177976394006534),(486,576514083785015322),(491,93469628833838),(492,1630361895557636173),(505,856757880894989669439354650646),(510,1523739),(511,74961887318280646809354337),(512,12282175608),(528,34155733450810477590773809),(530,75564800543959785588080774),(531,12987016787981905428497),(532,29017319088589939268976656),(536,66528037167136),(546,1747458235386396716),(548,132505379938449),(550,1121528813870358728),(551,571996610354788220889556443309),(553,1080987070167130256),(555,3210107309380807507974),(561,188022327394323),(562,12483518599),(565,7896161342680993431751),(569,72845418363038630533013646),(570,13726043988679308247090),(573,8523328107792261324935),(575,28110329535413350150782982),(582,1103503968926335111),(583,1085495065290580110),(584,544755278406032920444407013520),(589,108202698242201286385262615),(593,38689205287875036433350678),(595,977399330801049742),(616,1837521980254421017),(617,614091105900292574227858055366),(618,9187523502580377649304),(620,36271058496239748084465688),(624,123709488226505),(628,119311441690777),(631,1085491220153868441),(632,136903761952921),(633,126458401448087),(634,1013431975439179921),(636,136904768725208),(637,1117015867454570701),(653,9187491980683265704093),(654,102266795638811),(655,15034196124),(656,842269349196734606),(657,1116971875646570512),(666,12987084341975443939360),(670,1288077327485755417),(673,8892389088408227872910),(690,131953275011216),(693,4766938253770728806273945974562991),(696,596757225156504630374375481510),(701,8892330559207405863110),(703,1085494517682217105),(706,8892398125847945208020),(709,1121523314097250473),(711,1121528812326477993),(721,8892267462627362013216),(722,9224286370395684503691),(728,9224430507025579278504),(730,75566719221539875076014252),(734,7464226349789387355817909219360840),(738,9224430495480707129514),(743,72544220164528519129718954),(746,544997683829080096),(748,13577348635934797389871),(751,69521425955103986492752072),(773,13872496542763753201752),(778,72846488553454369890590864),(783,3473536),(786,544997684231667760),(787,1013423727491358865),(788,369335855334293518),(789,8670987631525918793884),(790,508963937866612768),(791,52896887902249042893193350),(792,213856219643910),(793,69521425946094037854437510),(794,216055242899462),(795,218254266155014),(796,213308745809960),(797,222652312666118),(798,224851335921670),(799,224853617901608),(800,3449143),(801,131956831363160),(802,3514655),(803,3547451),(804,10470252679),(805,837770145803919495),(806,1558293301570953227),(810,3514649),(811,3547417),(812,102814874558598),(813,393248),(814,941322698448764976),(815,2147663886),(817,1062978719843836077),(818,8117288054694178029595),(819,837755301188075542),(820,33851841631294956146851856),(821,2250764014361208225820),(822,216059672625224),(823,3539072),(824,8191291231262276444305),(825,3186983),(828,1080949679992873053),(829,1441222257086529583),(830,3547439),(832,972895730972352647),(833,3186995),(836,1666390692912095282),(837,1288072927291637782),(838,38689205310393581574504470),(839,14832787602),(841,3547447),(842,70376529608791),(843,491552),(844,13208332681418425950255),(846,1540340479806816278),(847,136355079839911),(850,3481963),(851,16106528815),(852,3547457),(853,62126433886240),(854,3099395317538511470598),(855,3187015),(856,218258695880776),(857,222656742391880),(858,549710062648836114465542234251),(859,224306009833544),(860,1126029664449683595),(863,391843407506702362),(864,4722803382616873984032),(865,67706561215907175256784928),(866,1548320),(867,3481935),(868,3514703),(869,21475328032),(872,3383639),(873,9224435015574619824334),(874,3449175),(875,9224457507731615899821),(876,3514711),(878,1126029113016328365),(879,38689205310397982976507930),(880,157785422118938),(881,8560329705974331482318),(882,3514715),(883,190771106373687),(886,4722803380417313587217),(888,3514721),(889,999913480378728519),(891,4722758341122505392198),(894,3449191),(895,3416427),(896,15101321294),(898,33853797224871843798065196),(900,8892330556458223648903),(901,103915594293390),(905,827019210509030717163248943183),(907,96218677321870),(908,1040450275608510671),(910,3416435),(911,3449203),(912,8302007725051442626717),(913,103375185313602399407554632),(914,1540297598853333017),(917,74962293200719307437859016),(919,3449209),(920,8523364149784292212875),(922,74962293200719307437867208),(923,1288077326143455257),(924,123709622419609),(925,70372771102752),(926,3416411),(927,3408000),(928,3440768),(929,1441222253462421533),(930,576517383058546767),(931,1540287703248658454),(934,1080957378722119729),(946,117659959230487),(960,15033663521),(964,136349911810081),(966,75566571647576290148827274),(967,93700606493217123155705906),(971,100953939941889616323723278),(979,9150593984536695742522),(1014,1121520016166191137),(1015,8634076139426289926282),(1016,3383583),(1017,2629919),(1018,70376327741457),(1019,9150621011627119288416),(1020,1053969320290738311),(1021,13208904651218371526694),(1022,157234122457110),(1023,8670969627573977489550),(1024,238052857741344),(1025,576487142730153998),(1026,130874448063411478065766425),(1027,4464621029226359152672),(1028,123157785346075),(1029,15503999145),(1030,126456320278555),(1031,38689205292379183065022478),(1032,3383424),(1033,70376865300568),(1034,576514084792041504),(1035,70729798237272470224715911),(1036,576514084523606048),(1037,3481959),(1038,576519583088295974),(1039,9150666051479267770566),(1040,8670969627573507727499),(1041,1040449725315334286),(1042,8191331766408306016398),(1043,576522881690370096),(1044,116562259992721),(1045,3547423),(1046,1058448728514674830),(1047,11142297321521979711530),(1048,3506304),(1049,12765561273608269152262),(1050,1288077326143643680),(1051,1288082825580863543),(1052,1080949679992578107),(1053,157234122457102),(1054,11142315338119512449038),(1055,15033565217),(1056,226507515887648),(1057,8302034746099316695182),(1058,75566497648920365718945964),(1059,132506722082992),(1060,109962371203209),(1061,113259898847265),(1062,5718706861473148436494),(1063,1288082823433101326),(1064,132502963167313),(1065,1450145),(1066,1044962122311065775),(1067,576490992228941846),(1068,188022327394326),(1069,62266542601580736218923030),(1070,2744448),(1071,287),(1072,3099395317540793450536),(1073,1040449725382910154),(1074,1040432131049119914),(1075,8006323827735362142240),(1076,3481903),(1077,123709286916303),(1078,1292580927314640918),(1079,614090803558139187331616596134),(1080,247725469443768342),(1081,4722830383871055749134),(1082,9187406390841748078618),(1083,3691397142),(1084,1040432131183337622),(1085,1396148323769171990),(1086,9150593984536427307062),(1087,842272098110193806),(1088,213310893555784),(1089,10551929466763308433433),(1090,16779059415),(1091,1058448728581857446),(1092,1062978718233223343),(1093,3959873558),(1094,16779059407),(1095,4503209977636267161068575451136026),(1096,5838954551),(1097,9224214310602019102867),(1098,824254950418817166),(1099,2744607),(1100,157236001456153),(1101,8670987650768647307402),(1102,1040432130981970062),(1103,118211392749703),(1104,12483526717),(1105,1053968771675086944),(1106,123155772080155),(1107,842269899086766219),(1108,932347939015483531),(1109,8191327264458348617875),(1110,999917329071677587),(1111,9150670557827942449320),(1112,70370891841550),(1113,132505715417264),(1114,75566497644409617655087155),(1115,1126029113016426669),(1116,131957301846188),(1117,8523395675534191083655),(1118,8634076139426088599690),(1119,1085496168627437740),(1120,1085496164869308585),(1121,70376529518642),(1122,97318457409680),(1123,70376865202264),(1124,137451504312474),(1125,14564352146),(1126,16711606444),(1127,32340684347767820887670790),(1128,1693423836756377685),(1129,1693419988130209817),(1130,8191291231260732743815),(1131,8633913992245169733770),(1132,170428262178838),(1133,1058458625931436205),(1134,132505379938511),(1135,1414162722278686746),(1136,1126029114626760843),(1137,1126029114626662539),(1138,69521425950597084236365958),(1139,131951059410991),(1140,999917328870465671),(1141,8301967174510170022033),(1142,1080963428250878096),(1143,9150670557827942711496),(1144,123709622509772),(1145,968389382498336903),(1146,136904298930380),(1147,13208765039629923311714),(1148,16644415640),(1149,121510196502728),(1150,136904768684244),(1151,9187577558973267247304),(1152,1085491219147604166),(1153,122060220260487),(1154,8486326530506415587462),(1155,4868293340527363209823885051658376),(1156,1013431976446238880),(1157,5030617005654268494683872586629272),(1158,1013431975439237276),(1159,119310837670039),(1160,136905573990569),(1161,1288077324331466777),(1162,576514084792107040),(1163,6174728218),(1164,3099408829990284967942),(1165,9187491980683735875734),(1166,1932092074401251350),(1167,75564800543952637487366282),(1168,130307833176236),(1169,428),(1170,1121528813870252208),(1171,1558374127756345436),(1172,1085496168627806416),(1173,1058448728514363424),(1174,75566719230552023475134634),(1175,515043509127709532471063355532),(1176,1040449725517127830),(1177,999913480378343563),(1178,576504186167099418),(1179,109960827576454),(1180,3247018815222586720270),(1181,1085494518957400233),(1182,12987052816778052313120),(1183,9187577559523492823249),(1184,9224439519174247137453),(1185,576493741612089370),(1186,576493191252230170),(1187,792375319070627035314632597536),(1188,576504187979350030),(1189,999913480378728583),(1190,8191286724913869807751),(1191,1085491219147604103),(1192,9187491980683266064544),(1193,69521425955105635693084872),(1194,69521425946094587946287304),(1195,75264635363109005894017224),(1196,1121520017039089872),(1197,1288077325875019802),(1198,1067476821644869837),(1199,13208413754460270772294),(1200,1040455771018903687),(1201,544750442739634438176733528204),(1202,136904701657257),(1203,127008761110697),(1204,113260167282721),(1205,1040455772629491847),(1206,1121530463808970968),(1207,1414189110826254383),(1208,1004405533187612826),(1209,75264118786712700272099528),(1210,4462635249165255837419295248351370),(1211,73752592536779443454320793),(1212,9224435015574619799756),(1213,614086269754220192650973413528),(1214,1288077325875019805),(1215,1288072927291588630),(1216,1288072926284955665),(1217,8671005655820032925834),(1218,6174687306),(1219,8634076139976448901318),(1220,1085496168627699916),(1221,224855966539786),(1222,708127999707209452966299942922),(1223,26297235985448724523532298),(1224,576519582350172186),(1225,8590327840),(1226,58830046773327),(1227,4026925088),(1228,2951834876848168452113),(1229,74962256289212361784426593),(1230,70370891874326),(1231,1085497266461343889),(1232,1666385744035799095),(1233,62870636662092568835793031),(1234,8590426144),(1235,2147696662),(1236,265742616732319766),(1237,11879260192),(1238,827011049595584393299989028878),(1239,12618009843415447429145),(1240,792729753094414482),(1241,1396146124343132175),(1242,8486322025807343861928),(1243,26297235985448174767718406),(1244,3210111814629904146450),(1245,70370891898894),(1246,576504185160417297),(1247,30830486416546749686562822),(1248,157240564908054),(1249,66497783078335928956305556),(1250,75264524642109967228846280),(1251,1049465170840576134),(1252,13208350699117685170255),(1253,544757697290793403921059741836),(1254,14462706768234112671750),(1255,4132561606655254822952),(1256,1558304300445851707),(1257,190221350682683),(1258,999917878962192582),(1259,1085494518957547718),(1260,15772401851),(1261,1121523315976626377),(1262,132506990485703),(1263,1245217),(1264,8191327264457341984921),(1265,1504253408134668358),(1266,123624987840968476690931730),(1267,7564079388915934544008),(1268,1396172515172605999),(1269,1504313881341321230),(1270,127008761258150),(1271,238046415110166),(1272,7674566190327676338225),(1273,9224214310052061986962),(1274,8892344075504718610592),(1275,1040455772025577647),(1276,116010692018355),(1277,122060220801225),(1278,1085496168560730313),(1279,111230030769542853118722102),(1280,75264524655623515695136942),(1281,8523233532199885226119),(1282,9187564032779745624237),(1283,136903762043084),(1284,7583686688),(1285,1121528813870358744),(1286,136905372664009),(1287,9187564045425673248975),(1288,9224218816401273946282),(1289,8120565792),(1290,70376529608786),(1291,842273746773524627),(1292,1612416766616059942),(1293,108208048433055081739894822),(1294,968382781602865235),(1295,127008760193063),(1296,576504185160384529),(1297,136905372827817),(1298,238053864243226),(1299,9187559539076260069576),(1300,12766687180663011598369),(1301,53199119357155448965939336),(1302,13208350699117684908079),(1303,1044962122311327951),(1304,69521425959608685430431946),(1305,413),(1306,190221686292539),(1307,13726043988679308509266),(1308,1085496716772614289),(1309,8597218666330316988586),(1310,1126003273486229651),(1311,1040445325121503367),(1312,1288072928097067030),(1313,8523368657784717525126),(1314,999913480378474635),(1315,1288077325875019790),(1316,1612398074985767010),(1317,819750800968704143),(1318,8670983143871089336523),(1319,1085496168627699915),(1320,9187564043225576104141),(1321,8670969628123868012742),(1322,576520133112619050),(1323,17531416866987303042629638),(1324,13208332681419164295238),(1325,1040455772629557383),(1326,1044962121035997319),(1327,8523373161384344993938),(1328,111834493805477350249201714),(1329,9150666051479267893455),(1330,100067437764751),(1331,170427993604115),(1332,188022394642502),(1333,396364598112100366),(1334,3394592767815082098710),(1335,414378999440523286),(1336,8375821722944515186886),(1337,842273747645841542),(1338,13651613032277540520018),(1339,247725469443760142),(1340,67103057766500569101770919),(1341,576493741612023834),(1342,1630361895893065770),(1343,9187559539076595622088),(1344,1121528813870399686),(1345,1121520016837714127),(1346,104580717400733504317603866),(1347,116008611299462),(1348,116009685147786),(1349,972895730905047175),(1350,9187559539076595646664),(1351,1058448728716075162),(1352,32039965665507386935296006),(1353,968387729405624455),(1354,65288156192370657376403591),(1355,927841584635559959),(1356,213308745850927),(1357,123709890822301),(1358,8302034751047790559389),(1359,1441222253462593568),(1360,222104838873135),(1361,1126002723327918234),(1362,1040428282691068039),(1363,1085463728873414798),(1364,1058449279075868826),(1365,170427993727014),(1366,1085463729074946190),(1367,8191286724913870004363),(1368,8486322025257252274310),(1369,32039412254177976394047494),(1370,9187564045425740357849),(1371,1085463728604979342),(1372,1040455770481967273),(1373,75566534713555746016280714),(1374,1450016),(1375,8302034753246746378385),(1376,235851150450710),(1377,8117409665079062012051),(1378,3506273),(1379,8117414157133615882380),(1380,70427603630808318149271692),(1381,8302034753247350784207),(1382,932325396946477190),(1383,157242645282830),(1384,1040428282691272873),(1385,1126003273486385299),(1386,1058470170803527855),(1387,544755278406032920444406988938),(1388,157232310493198),(1389,96218677100583),(1390,128658364219558),(1391,70730646958606405369331750),(1392,8892330556458291241158),(1393,8191327264457341853834),(1394,9150670557827942441133),(1395,1360181101012058159),(1396,1085496717980688557),(1397,175929444130848),(1398,1837521980254511180),(1399,4685796232026425186603036470329518),(1400,170428262178854),(1401,1013431976446263329),(1402,8892339564757392293904),(1403,8265082711149895884847),(1404,1040455773166624934),(1405,69823804979453883109982342),(1406,62127708749841),(1407,576487143736950822),(1408,1008889885857865751),(1409,100949106403997718168330257),(1410,75264524642109967430238414),(1411,75566719221539873800667275),(1412,127008760782983),(1413,132505111232681),(1414,8486511180284925698087),(1415,8892384607900492439694),(1416,1121528813870399654),(1417,8302034751048059052192),(1418,515044717463179285298995609736),(1419,5091464235976380812002496802840776),(1420,1049465171377447046),(1421,71333560143779537324466315),(1422,8486470650642897944723),(1423,1121528814205788361),(1424,510091144433862215064691474567),(1425,113259361722383),(1426,12322888959833724805134),(1427,576504186167099414),(1428,1540279456911474743),(1429,544750442702745451429784289418),(1430,70372771192874),(1431,708163969013839111175342243872),(1432,1080966175620202523),(1433,1441214007192444960),(1434,1288131758478589966),(1435,4722848424660461813839),(1436,12322934001327489499150),(1437,164378196393990),(1438,17531121683048928624328710),(1439,56826413423925238221193362),(1440,842269349062525062),(1441,96723289783476537747570720),(1442,416),(1443,4381495701185263034733794614706310),(1444,68010268685087100359671950),(1445,16644464807),(1446,53199119357152700186869899),(1447,8523413693231168536710),(1448,137451504312490),(1449,11745444009),(1450,70375254450201),(1451,6862977020473640075402),(1452,9224214306203972616334),(1453,9261387053816064991401),(1454,1080987069696835665),(1455,616566985868164852638689968280),(1456,1085495068646342832),(1457,6863013050369096958087),(1458,1130531065322496166),(1459,1008908581582118970),(1460,1504261104783188038),(1461,1504261104783187982),(1462,968374537145409671),(1463,8670987641421523443850),(1464,9187519004480523329683),(1465,9187577554024525258919),(1466,69520134529876093897367686),(1467,131953878499355),(1468,103371644007166285533864018),(1469,56826413423925238221193367),(1470,1053968768856514614),(1471,435806883542358030672054009992),(1472,3210107311030276784134),(1473,8191196638075767971982),(1474,1130507422869610665),(1475,995390085313699978),(1476,12618036865013211848759),(1477,72846340763301508094984358),(1478,15033663581),(1479,1040455770549117063),(1480,6494042137350181625991),(1481,123709286916241),(1482,9224457533572756398253),(1483,1008923428546789520),(1484,12987016787981905813536),(1485,8633913992795529773222),(1486,1121528814205984944),(1487,576504738070741006),(1488,576519581544865806),(1489,8892344075504718643412),(1490,108203325476540737525571663),(1491,1396163716932059174),(1492,16108036313),(1493,13355929156955920621615),(1494,1121523315976298665),(1495,8191327264458147504329),(1496,1013423729169260689),(1497,5091464235976343886985853390094470),(1498,132503030833198),(1499,9150422813660022513722),(1500,9150422813659485626426),(1501,576493191587774490),(1502,1117024664621293736),(1503,74962293200719306162569384),(1504,1117015867252736089),(1505,15704121419),(1506,1080981022584717456),(1507,190221350682650),(1508,96768768655499),(1509,16443400338),(1510,1085491219280551951),(1511,441401147832811542),(1512,128104447197230),(1513,1121528814071316649),(1514,111611974221965),(1515,1396163716932050959),(1516,136349643186265),(1517,14832787611),(1518,1058448728514699409),(1519,23575750664013640577925126),(1520,1612347497450889254),(1521,128106460790951),(1522,96218407903247),(1523,62265435742893121473282080),(1524,74962293200719305290121384),(1525,13208337187767973437478),(1526,114912791191690),(1527,124806315221163),(1528,126457662332999),(1529,8523413690482456576143),(1530,96768768565387),(1531,9150666051479267508390),(1532,136354877808745),(1533,72543851211626049359200400),(1534,1612380483001057383),(1535,10470162465),(1536,8264843954948099588122),(1537,132506252353552),(1538,9150639029324163661929),(1539,71032878404550149320876171),(1540,12618581870388051640342),(1541,98417968996495),(1542,1630361895557521450),(1543,117657945514073),(1544,85772310077578),(1545,1058442681200779430),(1546,1085462629361762350),(1547,130302598029450),(1548,3210102802481504583694),(1549,129207717519547),(1550,203417436569687),(1551,842273747646120104),(1552,16443400372),(1553,188022394642457),(1554,7969808679346279465096),(1555,9664323599),(1556,1058449279075877039),(1557,1841985993033531402),(1558,75564763632450092364177562),(1559,414376249654509590),(1560,8670811983992216232071),(1561,71032730835096759883374730),(1562,1540297598852866070),(1563,75564763632452841478873227),(1564,824254950485975175),(1565,96768432914478),(1566,9224453029973129044138),(1567,1126002722925281450),(1568,70372703862798),(1569,1008919573410086987),(1570,69519950035413760782459014),(1571,123159127375905),(1572,128657893703713),(1573,544988887132012576),(1574,1288131758478589974),(1575,12483526683),(1576,963872585039691799),(1577,1396172513293557807),(1578,114910240563337),(1579,9150620988537844391975),(1580,8486186877131357364311),(1581,1504245711217672239),(1582,12322888959833657655343),(1583,170430141227046),(1584,8892393616750088159393),(1585,10470228001),(1586,16108069005),(1587,968358042658816138),(1588,118207768879242),(1589,136901345599627),(1590,1008919572671488015),(1591,12323506033806443921422),(1592,15033630753),(1593,222654258888719),(1594,15828315339213513621526),(1595,70371898474513),(1596,1013431972486389905),(1597,100953940049993599566864398),(1598,131953275027628),(1599,1013431426757140633),(1600,126454038577185),(1601,78623671582742),(1602,465519862336850895076083253388),(1603,16711516313),(1604,396364599924097046),(1605,176475575943182),(1606,98967926202513),(1607,9224218816401206624403),(1608,74962256293718162583183510),(1609,1058442681200550027),(1610,9224430507023834407051),(1611,1914089222441812010),(1612,932341891634380939),(1613,8523413693231168536719),(1614,824255500577259655),(1615,932345739992227975),(1616,75264524655624065786445995),(1617,1085497267669303441),(1618,72844680538322124993282214),(1619,132503232192687),(1620,132505983983792),(1621,1013428677307007121),(1622,8302034751044568981649),(1623,9187491980133442781341),(1624,53199119357154349924098187),(1625,792729753094307879),(1626,213858702778378),(1627,1013429227197423769),(1628,10552375358860546015254),(1629,224307486441571),(1630,8191196640275395297422),(1631,32439284269078),(1632,8302025743848803926161),(1633,9187564039927511089312),(1634,1013431976714248337),(1635,576493741612130330),(1636,70372703862806),(1637,118209782145162),(1638,1288059732145324039),(1639,1010267275345448851108805279782),(1640,11142914397690499817514),(1641,1121528812594897041),(1642,8590426160),(1643,113259361976353),(1644,70370489188366),(1645,1085495068646301872),(1646,794684),(1647,130304208887976),(1648,132503232192657),(1649,91284451130204739908780043),(1650,1040450275608486038),(1651,1277985),(1652,11879317536),(1653,72544220164528519331299500),(1654,70376327864352),(1655,1639371844329496620),(1656,1085496168560328873),(1657,6774904233079174241692453397864462),(1658,576519582752784426),(1659,576519583088328746),(1660,1288072928097067040),(1661,11806997188738197872672),(1662,175930450771997),(1663,75264524615086170910752925),(1664,65591900352349801517555852),(1665,7896044216647773003834),(1666,10551929466763845304337),(1667,576522878737186833),(1668,8486322008206566809616),(1669,103916399558813),(1670,1950129010549981201),(1671,8633859946850014077069),(1672,1918682085887265816582),(1673,1067475719784079514),(1674,1053939631262097546),(1675,100617394946201),(1676,74962256293718160435437736),(1677,111834272426525270594928690),(1678,96768164479022),(1679,3288653839),(1680,932356183070220359),(1681,188029843734615),(1682,1441222252254461969),(1683,100954161428872561093558286),(1684,188031051685910),(1685,9224214305103185821742),(1686,123159664599129),(1687,1121528813870096557),(1688,932341341542989959),(1689,106391080512799859534331936),(1690,4787230567801684267853193982386351),(1691,6973693514812562284686),(1692,12282331289),(1693,9150666047630171045977),(1694,8264789933743407489056),(1695,36574323054390371930439724),(1696,8117414153834745462817),(1697,7600707147088655671328),(1698,842268247806033966),(1699,8228094636420958159018),(1700,4746598883509989897574609851596936),(1701,113262180548635),(1702,1558286154745438227),(1703,71032878224387470448255144),(1704,1022413884181815462),(1705,1360149213027319846),(1706,1058470172212961421),(1707,72544220182542367950495883),(1708,8265132239754171080737),(1709,950361788238839958),(1710,157235464585233),(1711,8855473083357954695207),(1712,8855274878243026100282),(1713,963872585308897306),(1714,56825306493165181198278796),(1715,102264984453263),(1716,11544100917),(1717,190229135417370),(1718,136354475212833),(1719,8633913992245639692430),(1720,7932924208295196278922),(1721,1126002722723938472),(1722,1004405532784935080),(1723,113259563843727),(1724,1932087672998936593),(1725,16711606296),(1726,64987511238522682488291475),(1727,932341341542989970),(1728,1035927976699158551),(1729,96768432398351),(1730,62266394973584953698418714),(1731,70730646913570407484874766),(1732,569514684466392652439331405958),(1733,1288072926284922897),(1734,71333523232276441975726225),(1735,1121528813870317779),(1736,66496823744058005491163275),(1737,69823362217046124644319377),(1738,72846082666535204345479328),(1739,554660008236503444125805297800),(1740,1504246261309030447),(1741,1841985993033465862),(1742,1121528813870252205),(1743,9187564045425672847533),(1744,100065222246433),(1745,157240564826126),(1746,8302025739450220544153),(1747,8670811988390866698375),(1748,842269349196734603),(1749,14363025559),(1750,1058449279075876910),(1751,75564763632451192010113178),(1752,9187564043226247192749),(1753,1950190589711351855),(1754,75264524664632913906360496),(1755,1932103069383385102),(1756,235851150450758),(1757,7674696810111240904840),(1758,1117021358502240355),(1759,132503030800430),(1760,1080949679992725551),(1761,10552357351061790654478),(1762,594274089530533616215502471304),(1763,69823657410009292852551878),(1764,1121528813870227632),(1765,15906349224),(1766,1053968769124950074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500204,get4 s2500204 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500204 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2da6e7c4c51031 0x1cc3374dd1936a 0x37561cd847e9ba7 0x87a2c0c7070b01) (w 0x10e447346778cee 0x307c17b47078876 0x197632e854c9baf 0x6943ac88730e9d)) (q (w 0x1d760d2875c9bb3 0x15dc0ca8a9b0cb9 0x2c8c6ec44f789ee 0x162428d83010a4e) (w 0x65403984f70756 0x1d74473883f17fe 0x694277874889ef 0xf1c55745898342))) (q (q (w 0x2a560188a948cbb 0x574289818b1319 0x141c25285310986 0x14c622f8a690a1a) (w 0x29224c6c5f91839 0xbe40684a498aee 0x369e04f8da6983b 0xc3a6ecccf70fbd)) (q (w 0xbdc0188209057e 0x34ec6254ddb805e 0x53269dc7e70fa6 0x34546a44ddd8906) (w 0x377e4ec85569a93 0xebc10a4de194b6 0x151a1d7c5910b2a 0x2ffc1d78617195e)))) (q (q (q (w 0xebe1058195107e 0xd641bd83ab130d 0x2c5c18f45938b26 0x164c31184390b1a) (w 0x3784105861713b2 0xd644ec83ca962f 0x2c5c2c88595129e 0x16461058de10006)) (q (w 0x18540e385ab16a1 0x2b841e5861b15d2 0xc1ac837b086a 0x17ac2e383ca86f7) (w 0x1d5230ac0031296 0x5d43788af71a66 0x5d620a88311326 0x18540ba8c9f0f21))) (q (q (w 0xbec4ec81c719d2 0x1cc1bd85950602 0x37841d7820b0aaa 0x27642c9437b8b22) (w 0xdee6f0820b06f6 0x1d821d7c4c514d1 0x2a0c2a34591834a 0x264a28dc51b195e)) (q (w 0x164603988e70b22 0x34c413e82210ac9 0x16443c8809f03c2 0x1d64344875a8acb) (w 0xed40a78bc68b23 0x164e30d85b90666 0x2f04418881918e9 0x206468687569507))))) (q (q (q (q (w 0x10e441f866f082a 0x34f2570c0730aca 0x34343af4af780e6 0x19bc5708af7098a) (w 0x1cc2b28439107e 0x2b84686875495c3 0x10e441f80730cde 0xc040ba4ae18aca)) (q (w 0x1cc21c883f15c2 0x16245ff41758aca 0x179c12988c48b13 0xdec3c881750bda) (w 0x32f417b41758aca 0x7846d388bd0056 0x5d60018175013e 0x1d543a48b550ead))) (q (q (w 0x1596143865a86f7 0x2dc039837b0f22 0xdee0ba8527107e 0x7842f3cabd04f9) (w 0x149c41f837b013e 0x82c60f417582ea 0x1d5e47c837b85ee 0x23163ea88070fa5)) (q (w 0x34ec3e788070fa9 0x10ec6388bc11032 0x5d40398415087a 0x11f469f4ae18f22) (w 0x6b44c9860f0482 0x1cb433786a90c22 0x206448a83d31022 0x6b45aa87ca835b)))) (q (q (q (w 0x17543b941ad80e6 0x31c446281ad0eea 0x17543e741ad9782 0x2f040d687dd0fb6) (w 0x2bac3ed41ad98e2 0x183c40387e88c1f 0x201e039866f0d52 0x23163e58c230ee9)) (q (w 0xd9c1ea85fb0851 0xa2431285d90c16 0x201c462460b94d2 0x10a2403c9230db2) (w 0xa2431285d907aa 0x1dac3b984c9097e 0xf542668cfa87ab 0x10a457587e68853))) (q (q (w 0x1aa4055860f100e 0xfbc40887150cde 0x5d40d6852d00e6 0x17660d087748853) (w 0x6843b983d50c15 0x10a43e68c810bb2 0x1c5439681ad0a5a 0x1cc49188110db2)) (q (w 0xfbc3c881750156 0x8542938b48835b 0x1d8a1eac19518e2 0x25ec5e381b302a6) (w 0x149c4a78709076a 0x10a63b581750132 0xd9c1e985110289 0x1db45348819122a)))))) (q (q (q (q (q (w 0x1b941ea84291782 0x1dac3b789230db2 0x264055807307de 0x168a055c5d102ea) (w 0x5160398c711782 0x2ba42d582a11b5d 0xf2c324813b0c36 0x25ec01083df0366)) (q (w 0x253c384841111de 0x5d404c80030a4e 0x1f2c5aa87d48277 0x6b4055813b028a) (w 0x2ae2aa807315c2 0x1b9453484bd0a61 0x1f5456286450db2 0x6bc4f8413b8f96))) (q (q (w 0x129445281851002 0x1b941d7845f178e 0x1cc491866f0db2 0x10441b083b50276) (w 0x10f44a58031087a 0x2dc3e681750132 0x279c58a413b8156 0x149c0da894f09de)) (q (w 0x264001843d0276 0x4ee0ba80ab0062 0x10ec0da86270195 0x371417e82a4828b) (w 0x6b604c80310196 0x2ac0ba813b10a6 0x2dc5ea894a8543 0xebe04c8031028a)))) (q (q (q (w 0x1b433183cb1295 0xa840638c17075e 0x155400181ad035e 0xc409d8145016e) (w 0x1b605581750132 0x19bc3548aeb1a75 0x6a43fb41ad80e6 0xa860398289104e)) (q (w 0xa841d7c1a90fa5 0x5140368415035a 0x26405580310276 0x2a0a036c79102ea) (w 0x1cc20a843b18e2 0x79c6ed810908f6 0x5d403683830132 0xab440286da8157))) (q (q (w 0x1dcc3e48bcf186a 0x2704199413b8fce 0x1aac49183390c8a 0x15fc51c8d72828b) (w 0x31c45e081450276 0x188429387f90b5a 0x42405588bb081a 0x11ec52d8ddb0a9e)) (q (w 0x1e4403681e70706 0x1b60ba809900e6 0x2ae1408c711325 0x1b40f0807304fa) (w 0x375a09dc1750132 0x225421d852711aa 0x51604c852103c2 0x307403681750276))))) (q (q (q (q (w 0x784698889504fa 0x1b60ba809900da 0x149c6cb413b8602 0xa861148592835b) (w 0x269453087c90672 0x1b942aa82ad15d6 0x1c7433786a91246 0xeca1c1c0730e7e)) (q (w 0x6546388c630a4e 0xe0e1c1879087ab 0xf2c0d680210819 0x2ba4670835d0c2a) (w 0x15541c1843d19a6 0x4ec1ea80990006 0xbfc17d81c702ea 0x188430a402180da))) (q (q (w 0x93412b85c3065e 0x6b621e829f133e 0xaf406e810d13dd 0x29841658a990d06) (w 0x1c7433789a505ca 0x264c14487c90e7e 0x1dcc3e482a100e6 0x264c37283390512)) (q (w 0x6b42aa8923134a 0x1cc17d81c70042 0xf543c882ff0622 0x860ba806d0276) (w 0x1dcc3e48b550fa5 0x160c6ef852719da 0xf540108a5d14b6 0x4ec036817500e6)))) (q (q (q (w 0x51405540218f22 0x4ec01081e104fa 0x8603981750132 0xc0108b57038d) (w 0x9f4102809f03c2 0x1b617d809f03c2 0x2ae1f183dd1295 0x2ddc06ec8990ee5)) (q (w 0x2a640ab8912821b 0x34a09dc33b0eee 0x340c62888b10106 0x19bc35487670f52) (w 0x2c4d289930276 0x191432a83010f9a 0x1cc03687911246 0x332c44f406d8042))) (q (q (w 0xbec0e3413b8006 0x5d61448826828b 0x244a0d6c00516c5 0x248c322877707fa) (w 0xc041c1c7cd0543 0x65428d8c6287ab 0xf56180852707aa 0xf54206c4e31515)) (q (w 0x1b21eac40d0042 0x1b61ea830118e2 0x2a2c09688cb11e5 0x302036c00500da) (w 0x20a407f814d0916 0x28ac034824f018a 0xc43c082f91a2e 0x4940ca883f0132))))))) (q (q (q (q (q (q (w 0xf562448ddc8133 0x31c2206c003102d 0x2745ba40998132 0x31ec6a144298006) (w 0x1cc30f86c71646 0x88414b827888f7 0x1ae43c6448b83c2 0x146e2e1861b0452)) (q (w 0x3402298caf30f01 0x654298873907d6 0x318c3c086270876 0x1e046318cc517fe) (w 0x291402f43eb97fe 0x25449983c500ca 0x1e0438083ea80bf 0x70c47640658efa))) (q (q (w 0x2c240f281d6878b 0xec410685968a63 0x15fe45089a4841b 0x16ca2c9c1250359) (w 0x32dc2a345a3925a 0x179453c45ab8a92 0x16ce1bf8a2f15f2 0x2bec52580291525)) (q (w 0x138c2a5460b95f2 0x18565d789528c1f 0x1352312cc590f9d 0x9d445e4663921e) (w 0x1eda341caf906fe 0x55a355c7d11322 0x1e60c8818d00f2 0x56a0b8c1b302e1)))) (q (q (q (w 0x30f4614415b953e 0x168e30d822d0b46 0x206428884190d6d 0x1bc429a84d1122a) (w 0x36542a446b99062 0x32ac3138ca88e13 0x1dae29381b5198a 0x1b940ac8d4d1339)) (q (w 0xa6c2b847759062 0x20b22b8c58703b6 0x28422c3c0290046 0x7e42a5477d8c36) (w 0x80c5cd41f98a4e 0x4641f9478d8382 0x101c2dc43f388c2 0x21e2230c62104f6))) (q (q (w 0x17445e47f985a6 0x83c13b48058826 0x13466cd84d0900f 0x218240bc5831941) (w 0x9041cb84cf05a2 0x1cbc1a888c70c1a 0xd4640886a10e82 0xf2429c1e3142d)) (q (w 0x104244fc1e103c6 0x22ee2f6827d17c6 0x24942c184030ad9 0x10b62168a52918b) (w 0x30fa46ac1e51861 0x336c37148ed849e 0x28ea479c583124a 0x23b419745e18bc2))))) (q (q (q (q (w 0x231a476c1e304f2 0x34bc1a448c780e6 0xacc22e85f6921f 0x1c3438786310d62) (w 0x7ec2e985bf139e 0xe5402180150486 0x19f45f0826d15fe 0x1c7430f881b0cde)) (q (w 0x154467a83d10e7e 0xace3c685ec8487 0x371a22ec2870e91 0x174e292843906fe) (w 0x362a387c85d16d1 0x114239fc07f135a 0xf8e1f1852513f6 0x22023c6cb8107e9))) (q (q (w 0x1e52496c5110a26 0x1efa499c74f00fe 0x1dda4a7c75f00fe 0x149430749918222) (w 0x267621c840e8c1f 0x16541d2843509a5 0x26962e18db4886b 0x1f8a4d6c0731905)) (q (w 0x1c3a4e0c0731742 0x19d41b686b114b2 0xeec67a821b167a 0x86e03987410dfa) (w 0x3ec0bc8b871585 0x2ffc0e28163068a 0xdc39d49e7832a 0x1cee03987af1072)))) (q (q (q (w 0x24d21a7c073069d 0x27be3e0893580e6 0x33522e7c2250b9d 0xce45fa87910d4e) (w 0x18407f818302f6 0x1cc29f844b0a72 0x313c673893493e3 0x1b8c0478c7a9497)) (q (w 0x1c5436480670aee 0x149440888311b82 0x149c3808557082a 0x88c6434a5380e6) (w 0x27c4529879104f6 0x294a52ccb930896 0x296e64687910896 0x3fc0c1824f18f9))) (q (q (w 0x14e405e8c8d14b6 0x296e181844b0a7e 0x296452980930f21 0x112c5c98a5b13e2) (w 0x1e44389848e93e3 0x31ec03a8bcd038e 0x174420a85250f82 0x1cc29388310d92)) (q (w 0x8c18081368e27 0x4de6bb8c55029a 0x14942ab89c50e25 0x2f14182830306b6) (w 0x33cc23d4a598a4e 0x29e60d2875894bb 0xc0c52c89a5038d 0x26962938bc5060a)))))) (q (q (q (q (q (w 0x18842aa86d308f5 0x11ee20a85250a4e 0xc1c481e90ae5 0x27142ab86dd0792) (w 0x93c0c18bff08f6 0x18843c882a304a2 0x178c29f85390a4e 0x71a0f4c5250bca)) (q (w 0x124c09b81e9155a 0x179406883010c32 0xc0c5e28305134a 0x1494293835b06ba) (w 0x368209bc53b0a7e 0x1d043208d8518be 0x14ec47e41e980e6 0x7246b745e3826e))) (q (q (w 0x1f346a381e91ace 0x7a60a785270a4a 0x1407280df168d 0x16dc29f853b03d2) (w 0x11441f283db0c42 0x7aa06fc5270756 0x37c0bf833317fe 0xa9c15585b7049e)) (q (w 0x14e4310830301a2 0xf9410382810a7e 0xeac22883e707b6 0x149c09b82b50bc6) (w 0x239c32d40df8602 0x35420f4c79109ee 0x71c0f48b8f03ca 0xad4182830301be)))) (q (q (q (w 0x7a609b853b11fa 0x1c543208c5f13fd 0x7ae0e488110e82 0x14943e685271792) (w 0x7ac13e42a780e6 0x1f3429382a70146 0x36ca0f5c0730a4a 0x1e44473866f104e)) (q (w 0x15dc15a81e903d6 0x4dc29d841511fa 0x37e039830101be 0x37c1d482b5144d) (w 0x7ba06fc53b026e 0x1d463d4137952a 0x7a62928d4f04fa 0x1d405685b118f5))) (q (q (w 0x7ae20a85250c42 0x16c41da8bf107e9 0x149c38084150c42 0x296c0f48790854f) (w 0x4dc1538c7b011e 0x1c0429f8415060a 0x23fc24983030aaa 0x1b2429d8447144e)) (q (w 0x1f3406f844b1062 0x4de18080730a4a 0x1b8c2a780730d29 0x149c2fc861303d3) (w 0xa9e29287cd026e 0x15dc3c881751b81 0x2cb43d9417580e6 0x9ec10780731142))))) (q (q (q (q (w 0x270c05f80b302ea 0x3a40e38971029a 0x125423789f901da 0x14e420a82a70c32) (w 0x37c22587010a7e 0xc04181853b060a 0x2e3c00440b38a4a 0x27c452d8a530f22)) (q (w 0x2cc07c80ff0aae 0x1104225813706be 0x324a05fc0df088e 0x1b4c5f68aef04a6) (w 0x111c29286210b62 0x3e629381c70882 0x3e42b38d9302e9 0x124c30c80bf038e))) (q (q (w 0xc0c1af80b301fe 0x105429285270602 0x112c3808441088e 0x14ec09b830501be) (w 0x2fe039867a8167 0x37e033871b0d52 0x9445f6805b02fd 0x14e429386210dba)) (q (w 0x1cc42d40f98a7e 0x1f840898afc826f 0x36da153c7710eb6 0xa9c3c888311646) (w 0x149c31086d3089e 0x1c0429287cd082a 0x272c0ba444f80e6 0x155c2e288b7044a)))) (q (q (q (w 0xf6c1f381c7089e 0xc1c380845107ca 0x181c10582b511fe 0x1054293862111fa) (w 0x2cc29d853f0a72 0x352c43a41758752 0x17946da871287cb 0x14ec30c896d127e)) (q (w 0x7042938175178a 0x123c5e68790889f 0x1b241f281eb18f6 0x1f3420a85271062) (w 0x1cc2aa81c10a4a 0xf942e186d287cb 0x7a429386210aaa 0xc1c22785f90c26))) (q (q (w 0x14943e680b30382 0x7a62938175178a 0x67c1f2c0730afd 0x71c4888493009a) (w 0x5d41ae81e90692 0x2cc29d853f0a72 0x169c6d1833682eb 0x1cc41886450c42)) (q (w 0x242d2816c83d3 0x7a45af8387005e 0x29c2938621058a 0xbe51185250eca) (w 0x6440c9866518c5 0x1914017800700e2 0x2943c88b231062 0xd745e28b8b17a6)))))))) (q (q (q (q (q (q (q (w 0xbfc47e84930eca 0x7fc10282091222 0x149429381c10416 0x2cc29f853b0a72) (w 0xbe03981750752 0x7b4371851b0aad 0x224c4b88a17120a 0x149c31080050586)) (q (w 0x155a038c43f0a4a 0x2964e28b9d0b86 0x20c457486c914b9 0x1cc59180a50aaa) (w 0x40c1a389ca814b 0x149c5e2845107ce 0xea4059853f0a72 0x1542498b2a82db))) (q (q (w 0x1794199832f0c32 0xad40688251049e 0x1e440b68071014a 0x105429285270c42) (w 0xea429d853f0a72 0x9e461b80a280e3 0x18842458297155a 0x326a052c2210a4e)) (q (w 0x78c44e816d8aae 0x114451383db11b6 0x149c11080a5178a 0x1c41d4853b0a4a) (w 0x5d40178307038e 0x1cc593402f8166 0x2fb40568b4c80e3 0x25c408687c8814b)))) (q (q (q (w 0x15dc6058cb101be 0x326c58487910152 0x1b240f588650dc6 0x14fc20a85250c8a) (w 0x149c0e083070e02 0x92412783390896 0xb1c1a381028153 0x1c2c0028849003a)) (q (w 0x248c054803b0186 0xc1c29f8255049e 0x2a622585570382 0x292a056cc9d0c5d) (w 0x30c515824b065e 0x1c04310884905de 0x37e29f80ad0f22 0x7417b832708c9))) (q (q (w 0x28ac0bf825b0076 0x70429f853900d2 0x14fc05680df0206 0x7622584410b92) (w 0x40c1108c4f1ac5 0x258447f403b8a4a 0x359c19384930012 0x272c563817f0306)) (q (w 0x2bc58d825b0076 0x14ec29f8539003a 0x17242ab81c1060e 0xbc054844b0882) (w 0x1f2200ec0b30752 0x20c4413864501ba 0x124c30c857700e6 0x272c0bf8183029e))))) (q (q (q (q (w 0x14ec29c84150a4a 0xa5408180b30a7e 0x2a400e8281017a 0x2cc017844b0752) (w 0x93c07c8102803b 0xee22580b3052a 0x1c542fb85d70101 0xab45a288110e3a)) (q (w 0x15dc12d832f0b76 0x124c0b486190452 0x2b1c0bf81831962 0x1054292810300d2) (w 0x153c45b844b0a72 0xec05285b11726 0x74293853f0166 0xbc29d81c10c42))) (q (q (w 0x894432408180e6 0x2942d885550102 0x704183801d0076 0x2cc29f85270c42) (w 0x1b246cc401d805e 0xe2455287911062 0x149c2aa857306c2 0x347201dc0730a4a)) (q (w 0x1b2463d8075011e 0xec2da89651062 0x71c10581ff040a 0x112c2208701003a) (w 0x149c31083a9005e 0x7603984150a4a 0x1e4442280670219 0x191440887150c42)))) (q (q (q (w 0x1e8a017c0731062 0x2e3c5a781c905d6 0xbc3f485dd0502 0x20443a087150c82) (w 0x14943b287cd0aae 0x209a017c0730a4e 0xcc4333403b80e6 0x11bc076817d1a82)) (q (w 0x14e43108b93092a 0xb6c16e82d30a7e 0x2cc29282fb0eca 0x1cc29d801d05be) (w 0x159c4d6827c80cf 0xbc0cc8ceb0f22 0x23fc1f38183033e 0x105429383c508a2))) (q (q (w 0xb4c0e2853f0a72 0xbec3b282db05ba 0xeac2bb80b30a4a 0x14ec00e82df0c32) (w 0x36243c8402f80ce 0x11bc23d80050103 0x17940268495033e 0x10fc4b6893f056a)) (q (w 0xbec30c8067005e 0x71416f82dd05b6 0x1494293801d0386 0x2cc29f853b0a72) (w 0xbe4ad8a84803b 0x19e0d281a10e91 0x29603981a50fe9 0x2a608f89330f2d)))))) (q (q (q (q (q (w 0x1242056c9f70f21 0xb8c24a846f01da 0xd740e28101009a 0x20c40d28d78809b) (w 0x1cc3e0876107fa 0x1282059c527015f 0x2f60ac8919097e 0x1b241fc89b707ed)) (q (w 0x47415a883108e2 0x37603984150232 0x56448c84710569 0x1cc1b5836319b2) (w 0x20c436483f701ba 0x129403984150f9a 0x1b240c983f70a0a 0x1d0441886d50c8a))) (q (q (w 0x1f343b0807f01ba 0x37603984150a4a 0x22dc06fc2290ef9 0x334207cc621038a) (w 0x22242db8791041e 0x149c31080f91172 0xed4337867d0166 0x1fc5cf807301ba)) (q (w 0x37603984150ec2 0xedc0c984570179 0x2a41b1836b077a 0x191436483f907ee) (w 0x27043a088310daa 0x1f3420a852701ba 0x1d8403f801d0a4a 0x2f5c4c940a980e6)))) (q (q (q (w 0x1e5408f8cd71162 0x149c3a086410f9a 0x2a605480730a4a 0x2f603989bd0e01) (w 0x14e4292804d1a2d 0x136054853f0a76 0x13206ec0730fe9 0x54c3c580ff03a2)) (q (w 0x1fa415a80bd029e 0x14fc3b081a501ba 0x15ac2ab404d8166 0x149c3ab88550ae6) (w 0x78c059801d0a4a 0x24ac6c340bd8152 0x42451040dd80e6 0x15943c880dd017a))) (q (q (w 0x1c0403380b300fe 0x1cc0268525082a 0x2504675404d8ec2 0xfdc6c383b50da6) (w 0x105429285270c42 0x1cc026844b0e02 0x2f660287e08167 0x94c2d88d8313d5)) (q (w 0x33ac0e281c1049a 0x105429386210da6 0x376026844b0e02 0x14846e689d10fc9) (w 0x7ac047845f0f22 0x7045de86e30166 0x742928527038a 0x20c436480dd0dca))))) (q (q (q (q (w 0x1cc026844b0e02 0x2f45f587d881f3 0x1cc1dd8dd88203 0x40468f803a82eb) (w 0x10540598175017a 0x1fa43a086fd003a 0x1c0441886c901ba 0x2f6039804d0896)) (q (w 0x13c5bf886f1a1d 0xe2401382070186 0x207c2cb820d0d3e 0x149c10780bd0dc6) (w 0x112c00e853f0a4a 0x1b2406e804d088e 0xfe2027c0731062 0x165c1b082071b06))) (q (q (w 0x149429386e3103e 0x1c04223801d082a 0x3012061c04d0896 0xa042ed803b0b36) (w 0x30c05980bd1b06 0x3743f480f9009e 0x204441887150d92 0x112c380801d082a)) (q (w 0x14943e68073009a 0x13e29287cc8077 0xa645de86e30fbd 0x23c10787911b06) (w 0x149c59b8b6b181a 0x1c0400e84150a4a 0x13c01d804d0896 0x3743f2861f0d4a)))) (q (q (q (w 0xee039885d00e6 0x13e0ae83bd0a19 0x22059c15907e5 0x48417e8d93045e) (w 0x112c53a859303c6 0xec2938525009a 0x1e444dc8d98817b 0x26845e387a3017a)) (q (w 0x11c42a787b307fa 0x105402687011726 0xfda05ec03b08be 0x23c6cc80c39372) (w 0x3e60e48c5e81bb 0x2ef447685730f46 0x2f45ee856b045a 0x1c942fb8777055a))) (q (q (w 0x19042a7862108be 0x3743c887eb0e3e 0x1b5432286e50166 0x7441886c90e82) (w 0x2e4c23885270a4a 0x13422587010076 0x157a05ec073082a 0x2f45fc87df17e2)) (q (w 0x1d0437e854f0fd2 0x74026844b0076 0x14943e680730a4e 0x304a00ec03b0aae) (w 0x99442b403b852e 0x1360398bbb056e 0x14da05ec07306a9 0x1cc29940dd80e6))))))) (q (q (q (q (q (q (w 0x5fe03986108203 0x200a0c1c0730c19 0x1cc468419f80e6 0x7ae039891483d3) (w 0x1b7a0f6c0730dd9 0x1cc37b41ff80e6 0x8360398812840f 0x187a114c0730e81)) (q (w 0x1cc4a2422f80e6 0x96e03987448493 0x2072132c0731031 0x1cc50a42c580e6) (w 0xc1e039881485c7 0x250a1a4c0730d19 0x1cc4a4435580e6 0xe1e0398cf686c7))) (q (q (w 0x1b021d5c07315fd 0x1cc18643bd80e6 0xf6e0398872861b 0x29ea1e6c0730799) (w 0x1cc69243e780e6 0x10fe03984a287e7 0x331a220c07318ed 0x1cc620444780e6)) (q (w 0x1146039899a889f 0xffa22bc0731991 0x1cc18d43ff80e6 0x11960398b428637) (w 0x2002238c0730a69 0x1cc5dd447b80e6 0x128e03987428923 0x26ea069c07301a5)))) (q (q (q (w 0x1cc67a44f780e6 0x146e0398a548a0b 0x2b7a290c07319b1 0x1cc407453380e6) (w 0x14de0398d868a6b 0x33f229cc07317cd 0x1cc683453b80e6 0x15ae03986aa8a7f)) (q (w 0x1ae22b9c0731185 0x1cc0ad457f80e6 0x165e039877482b7 0x373a1a8c07306a1) (w 0x1cc121459b80e6 0x1ce039870e8487 0x2a62a380a90a99 0x1a5a2d2c8390f5d))) (q (q (w 0x70446045a7867e 0x16de5ec87d68b6b 0x325a2e2c4bb118d 0x1eec2e4c22f0aa2) (w 0x177c4a945d78f72 0x16a43f245db8c42 0x178e07d81808bbb 0x181e588826f102d)) (q (w 0x2e3449186e5124d 0x16845e187c08c1b 0x83c2dd822f0d4a 0x1e0a2eec5a90bba) (w 0x13dc3c2461195b2 0x206c308855f0aa2 0x279c6e9822f1056 0x24842c78cdf0bc6))))) (q (q (q (q (w 0x26c03a836107da 0x252c192832b0012 0x103c13888bf0aee 0x10bc5228237046a) (w 0x18841ae83df0af6 0x16a42ee824d0b9a 0x157c10584348abf 0xf7c2078271117e)) (q (w 0x17342178a45046a 0x9342d485dd0c42 0x42443c8dc28417 0x157e56c81910efe) (w 0x131443c85450f31 0x29a460c81090976 0x1f34310845f094a 0x279c2af86610daa))) (q (q (w 0x33c43f58cdf0bc6 0x155c10586830c0e 0x2419583250652 0xd8403a809b04e2) (w 0x103c4a58237046a 0xf7c1f68a450af6 0x24842e6835d085e 0x177412685a90c42)) (q (w 0x82e2d4824d0b96 0x2ca21efc57917c1 0x157e22f89230db2 0x12d2210c4230841) (w 0x1b64694457b97b6 0x2b0449145a99246 0x574326818e8b97 0x7ac1c8892d0c62)))) (q (q (q (w 0x172c08c811d1896 0x173649186e50c8a 0x1a82308c1a90f31 0x1de21a7c34f1466) (w 0x5dc66046138336 0x31e430940ff81fe 0x1ac05c8da482ef 0x184201ac0351536)) (q (w 0x184205ccda102ee 0x53205cc0b90a4e 0x3fe035873901fe 0x32b20a6c6c7045d) (w 0x27744eb41778366 0xadc0af86be8c23 0xeae0e983aa8c27 0x187e0e082211369))) (q (q (w 0x18be0cd81531269 0x5e174801705cd 0xb8a332c04d0a41 0x2baa22cc45908fa) (w 0xb442ff447d8d52 0xaec0b085f506aa 0x324030800882c3 0xb9a2fac29d1346)) (q (w 0x1904248820f15b6 0x11a22ffc2b70452 0x8b42ab44698906 0x8144058ad10ccf) (w 0x9f4116816c8cdf 0xb7c0e3416d84f2 0x9e614d829712da 0x26ba33dc8d50011)))))) (q (q (q (q (q (w 0x28243e9468388be 0x1a5648e89228d1b 0x199e51f866712d5 0x1a7e4e28b051419) (w 0x111a355c1130b95 0x103401e46b982be 0x1b0609681ac881b 0x368a210c421060d)) (q (w 0x104a369c0750212 0x2a2c0748acd0a52 0x2c4c41f46df8956 0x42432f8529032a) (w 0x1bb603a86df0956 0x1d437bc1090cbd 0x6540bd8bfe8e1f 0x1b7c029804b0e1e))) (q (q (w 0x2437684850912 0x1b7e2558a8b01d2 0x104a376c07d0cbd 0x1b8236fc5290dbe) (w 0x1d4465c86e182be 0x1a8413080bc8e1f 0x154432f8a330a0a 0x243ac83c70eb6)) (q (w 0x1cc21e3c6ed076a 0x19c1e38a4305e6 0x12ac54581290dbe 0x1ff21e3c10901d2) (w 0xbcc13f46e18dc2 0x12ac545800900ba 0x1b7c1e3879101d2 0xf1c02b8008878f)))) (q (q (q (w 0x1b7c2558a8b01d2 0x12ac5458a8680af 0x1c4e50487ae878f 0x121c47f83ff0d19) (w 0x10dc398879118e2 0x9fc21d8829087a 0x12ac54585290822 0x15c04a82f30252)) (q (w 0x1b7c1e3805d078e 0x16c0bd40579b56 0x1b843d4405180a2 0x15c2578daa878f) (w 0x10de0d78d9080af 0x269a346cd2d0fd5 0x313c1a446df87fa 0x6f456b8b8d078e))) (q (q (w 0x1154084858702d2 0xed40978003034e 0x18a43d9416981d2 0xed4084870f00fa) (w 0x69c25780230826 0x14a40748057025e 0x1e444ec84551b56 0x1a04209841502d2)) (q (w 0x3a402b812f0046 0x2754242848906ba 0x36ac29484ab095e 0x2e34627850882d3) (w 0xd263768760834f 0xd243c8865d0011 0x5a4093883f0a52 0x36ac25780e90212))))) (q (q (q (q (w 0x36ac0748c6682d3 0x276408486de8693 0x31c21e3cdab0a52 0x5a441083c70692) (w 0x5a66d584af0a52 0x16cc04e88051931 0xd262ab852915f6 0x7c404e88051561)) (q (w 0xd262948ae30692 0x7c21e3cc4f134d 0x31ac0e341f195f6 0x10a40ed8da914c6) (w 0xf1a0f8c02903e2 0x16c21b81f10f02 0xd2422980950826 0x2b8c014812f130e))) (q (q (w 0x155c07480570212 0x1214244835d02d2 0x14a425584af13aa 0x201413f41f19b56) (w 0x10dc6264349813a 0x12c20943c79972 0x2d9a025c17b00a2 0x313c0c98509009a)) (q (w 0xf1c0ca87a30096 0x14c02d8412809b 0x248c32286e5009a 0xc09783490f22) (w 0x122407484550212 0x12ac25789d5090a 0x5a46d581f10a52 0x14a44a6404d80ae)))) (q (q (q (w 0x3a402683cb0012 0x12ac25789d506ba 0x1360b48dab0a52 0x42432f80750825) (w 0x12bc4ea835d0796 0x5a46d585290956 0x240938c7080a3 0x1466d580e900a2)) (q (w 0x248c3728b8d0a0d 0x197c03a8413076a 0x14c0a0804a80a7 0x4bc6ac89a7029e) (w 0x121402680510006 0x115408489d50912 0x12ac294805701d2 0x22025cdab095e))) (q (q (w 0x22f4026c0e90046 0x1466d584af0a52 0x12ac294868f0a89 0x14e074804b1b56) (w 0x14a413f85af0c45 0x2f20b4c5290826 0x1a8421d870700ce 0x49c0b487911466)) (q (w 0x1440268411150e 0x36ac25785291512 0x504054404d8096 0x14c21d886b090a) (w 0x4bc0258dab0956 0x3a402b804d0006 0x12b426f88248097 0x149405b404d8a52))))))))) (q (q (q (q (q (q (q (q (w 0x14e346817e80a3 0x171c45785c117d1 0x3f40bc4057915e 0x3a62da8be88153) (w 0x4fa0b4c2951b19 0x5ee1e9813d1baa 0x3392061c0c307f1 0x281c025c7190096)) (q (w 0x47c34a41f194a2 0xf1e40d822e8693 0x9f21e9c42d11e1 0x2f940c843f98536) (w 0x10b6354882b017a 0xdfc02584db1049 0x293443144378a4e 0x11ae254846a88a7))) (q (q (w 0x1226042815d031d 0x323a254c10b1855 0x186c2ab44ab868a 0xfe60ed83f8895b) (w 0xa96497824f0549 0x12be3b68111134d 0x1dc41dd80b11245 0x2c642587cd0342)) (q (w 0x136e3b488990f69 0x1e440f08abd04ed 0x63c03a84db011e 0x8405889230c8a) (w 0x137e14a8b9084ef 0x14263dc8d5d0eb1 0x16be0c787f30179 0x7ba2d9c24f0555)))) (q (q (q (w 0x71a2dac82d03fa 0x8b40fe8b591546 0x318c0b880668b8f 0x115c3d4465d98e2) (w 0xd34210468183d6 0xa2c147866b0a2a 0x6ae0d584a28517 0x18c21a6ca090f79)) (q (w 0x32d2043c08d010e 0x21c1368935008a 0x284c06c82cb1532 0x357c3f382eb05ce) (w 0x19041a68a090f3e 0x1a5c11788690452 0x32d46398ce2810f 0x3641658a991542))) (q (q (w 0x21a4322878f05d6 0x248c34b8a130c82 0x9746af8229045e 0x29c2046c7e70f3e) (w 0xdfc24184e91052 0x32443b9805119ca 0x42408887cd1262 0x19143cf865f148e)) (q (w 0xb2c31c40519246 0x20c17582e7196a 0x239c142805104c6 0x1a5c50986410506) (w 0x1f9c3cf825d0452 0x4244114051811a 0xd3600a89be811b 0x1a54261803f02b2))))) (q (q (q (q (w 0x117c2e5865f134e 0x17ec2fe88608843 0xfc4f186ac8907 0x24641b185070a1a) (w 0x132622f84c9097e 0x1f1228ac6d90e8d 0x32d449646258c4a 0x191420c84890d1f)) (q (w 0x1bb6491826503d6 0x18845b788e10269 0x24b41c980728e0f 0x22540e3452f8a5e) (w 0x18d420c89cc8e1f 0x1b2408d83f707f6 0x291c38cc9230cbe 0x248c322815d02b2))) (q (q (w 0x1d40a785c68e37 0x298a398ca4712b6 0x36623a0c04b09d6 0xd1c06f4743829a) (w 0x7f45ee8d7681bf 0x8c430d8b068e8b 0x191413081508463 0x1ebc491873b07ce)) (q (w 0xf9e01b85a50f0e 0x3fa2d2c5510fc1 0x1b240614035806a 0x16aa061c4151246) (w 0x146443540ff98fe 0x3fc28cc54b0a8e 0x130418e40ff8362 0x1b8436a83cf0942)))) (q (q (q (w 0x4340898661185e 0xc763b987af08be 0x2afa39dc50f122d 0x186c39847578a4e) (w 0x5c629281708e63 0x1dc63d78b771351 0x1b3c24480770855 0x144449686b1196a)) (q (w 0x1dd6292891a8d9f 0x30fa2e3c61b0b8d 0x149c565477d895a 0x16ae29385aa8eff) (w 0x37a3c7ccff1985 0x65c36140df838a 0x1b0e52f804a832f 0x19f40c7831506a5))) (q (q (w 0x248c6e986450d52 0x16262c4883e862b 0x1e045ff88eb18c5 0x21b44ad4795832a) (w 0x24dc1ea4797823e 0x16862d087d887ab 0x1ef632d8d1f10f5 0x106416882410e09)) (q (w 0x8344638cdd0cb6 0x1f5a382c1a90b36 0xae435647c58352 0x31ba0f4c2e903d2) (w 0x14943e246ad829a 0x1f8604f8a928f93 0x30342ce823f1679 0xf1c5f0423f8776)))))) (q (q (q (q (q (w 0xed456a8bc2878f 0x53458183f50f22 0xda42ac841d0aaa 0x1c9c0b0459d8f9a) (w 0x12f424c89e506ae 0x994576871f0986 0xfd41db82290b36 0x10742ce87b3029a)) (q (w 0x1e320b0c7cd06d2 0x10fc0a6869500f6 0x10743e6836902c2 0x78c04d8ab680f7) (w 0x6cc6dd8c84829b 0x14325416180d2 0x6cc01a80c4887f 0x71c14a8dc4897b))) (q (q (w 0xbf417c81b50196 0x2f22cec01d0062 0x192e51986a113be 0xa041448c9d0f21) (w 0x248c322810d0c96 0x4342ce80ae821b 0x149c21f85250f9a 0x16760028a02821b)) (q (w 0x22642ce81250eed 0x14943e689230c8a 0x2ee449c459d82be 0x1fc0d2845f18a2) (w 0xfe42a1875105f2 0x1f340018ab711ae 0x1e940f3810d087e 0xfe6292859d0a4e)))) (q (q (q (w 0x8443a881a50619 0x6c417e82f9038e 0x18bc29e877b0ece 0x1a8432283f90f22) (w 0x16743d28a331246 0x14943e68527003a 0x14220d8c10d087e 0x32c2bb875317d6)) (q (w 0xd44b442118bda 0x2c8c04780c509b6 0xa4108828104d6 0x149400e81c9003e) (w 0x6940ca852704ba 0x49401884bc8053 0x7426d896919ae 0xb1a018c5250a4e))) (q (q (w 0xa40188a410212 0x4340af800513de 0x191429287cd087e 0x8bc40d88691246) (w 0x2ba014c1b10a4e 0xa43c881e1156e 0x1ecc086843f0a4e 0x14f43b340298602)) (q (w 0x68415040318f4a 0xa429287cd0eee 0xcc1528c848053 0x140d9816100d2) (w 0x117c34a4033838a 0x2a641a1834e806b 0x2cc02786310d36 0x191436c86e50bfa))))) (q (q (q (q (w 0x1fac31789230ae6 0xbdc11c82ad0f82 0x2c18081251a72 0x79c01483110a4e) (w 0x217c29e40af88be 0x2bc086c7c10eee 0x2be29287cd0a4e 0x79c015858715b9)) (q (w 0x1b946b587cc82c3 0x155c0a789230dba 0x3441278c9b0666 0xbdc15f8c1f10fe) (w 0x1e440b6866f02c2 0x14942938621015e 0x212a057c1e70052 0x346a0b0c7cd0e8e))) (q (q (w 0x269c345814f116a 0x20ac36c871f02c2 0x1f7c6e989230452 0x1f020b6c25d0c42) (w 0x58464041b18d16 0x248c41586d90362 0x149408481251ba6 0x241a0b0c527015e)) (q (w 0x6c600f81dd004a 0xbf406681b30205 0xbdc63e8c1f0412 0x35544778cd10362) (w 0x74310897906b2 0x19f40b0825d0052 0x155444d820f1ba6 0x3362938003015e)))) (q (q (q (w 0x334463281b31909 0x81417e85ed0206 0xafc60f8233064e 0x1400182f706f6) (w 0x58412e8029003a 0x83c2938dd30cfa 0xa041138b228363 0xc84133826d02ce)) (q (w 0x6c40e4801f004a 0xc44d820f019a 0xa400e8621000a 0x374c33e855504ba) (w 0x2c2066c527015e 0x3a435380bd030a 0x35d410282fd02da 0xa400180cd046a))) (q (q (w 0x149451986a104ba 0x1d82058c527015e 0xccc0b381a50296 0xc1a780bd0672) (w 0xa400e8621000a 0x2c447c8a330d42 0xec40b98b20819b 0x165439c8167074a)) (q (w 0x17ac2f680571a26 0x149c00e80050006 0x2b9c06640578382 0x97401480570d4e) (w 0x2c447c8dd30cfa 0x58417b82ad1a36 0x149c29282290e3e 0x1240e64057815e))))))) (q (q (q (q (q (q (w 0x3174231826904d6 0x15cc1b482d1011e 0x15c140834f0f9a 0x58417b82ad1a36) (w 0x1b643648dd30cfa 0x8e4114871f1246 0x2bc29287df0162 0x6cc06240578a4e)) (q (w 0x9ac1998b2302ce 0xa0468a824f04a2 0x7431080050006 0x374c33e825d0052) (w 0x95448f40c58a4e 0x2c8c066c0c7044e 0xc133826b041e 0xa400e8621000a))) (q (q (w 0x52e2938dd30cfa 0x32c353825918c1 0x149c00e8b23018e 0x1400180cc8197) (w 0x336014801d0c42 0x17ac12b8b4b065d 0x9b410780cd11ce 0x94062814b0196)) (q (w 0x188402b81c9003e 0x19f412e8029003a 0x30cc05880af1ba6 0xa429380030162) (w 0x352202bc0af0aaa 0x7e001801f004a 0xc0419380330205 0x17ac668801f05ee)))) (q (q (q (w 0x741078d15049a 0x374c33e816104ba 0x15c4668c3305fe 0x149c01480af0aaa) (w 0x6cc0b3401f8006 0x17b468982591592 0x14001829f0bd6 0x53c13b4025803a)) (q (w 0xce12e8103185a 0x15943a481130ea9 0x5b4019802500ce 0xbfc29286210602) (w 0x155402b88cd1866 0xc2938029015e 0x16443e6401f803e 0xbdc63d82ad083e))) (q (q (w 0x9fc61c84df00ea 0x122c11087010fd2 0x1b2400f879103c2 0xa4114871f1246) (w 0xa9a012c0af0a4a 0xbdc69c82ad0d12 0xce0f087470212 0x42404b88951bad)) (q (w 0x1c043e687470066 0x1f7c00f879103c2 0x8a438f89230db2 0xa401280af0a4a) (w 0x15e04b8ab68067 0x19c084814f134d 0xb6c17c82f70662 0x9f414d81c7183e))))) (q (q (q (q (w 0x25e0f080570c42 0xbdc07482bf194d 0x233401980970046 0x7840578029004a) (w 0x1e444c1801f0f22 0x149c01480af003e 0x964ec801f8006 0x1d1a014c1130e91)) (q (w 0xce3d287ab18a2 0x8c012c0250359 0x4944ef81e10bce 0x4b45494023804a) (w 0x25e59883e6804b 0x1dca057ccb50c71 0x6a40d087d318f2 0x1f3201bc0370eba))) (q (q (w 0x1dc435f81091046 0x2c65bb87af056e 0xe6c006851308fd 0x4fc09e810101ba) (w 0xfc34886550de2 0x68c53b82e910e2 0x5740bd40c58222 0x213c08080dd001a)) (q (w 0x1914378813f031a 0x3608881a30caa 0x57428985ef03fd 0x193c328863106ae) (w 0x3c06a848101e6 0x68c09f813d073e 0xe640f4400f859a 0x3740ae80130a26)))) (q (q (q (w 0x1bd40c6884f0202 0x3c32986570fe2 0x1a44469817f05d6 0x444062800d0e66) (w 0x10aa006c4d70346 0x18c43668077010a 0x1444289892d0cda 0x31623480f0801f)) (q (w 0x1722065c4470f45 0xaa43cf40cd8486 0x5c2ad85f281ab 0x25b200bc2b105ce) (w 0x221a06ecdc9140e 0x3252074c7070ace 0xb7c06e40f38c42 0x91c12783328207))) (q (q (w 0x1d42d741258c42 0x122449e868e825b 0x119209ec6450de2 0x307c6b8413f8442) (w 0x21940f182210456 0x5860a789708297 0x269c04581590c79 0x12242bf84a90cbe)) (q (w 0xc1a0b3c9230c8a 0x1b2420b83f7079e 0x59c0b7416d9246 0x5ee045883282cf) (w 0x63a0d1c15315b2 0xb2c365417b82f6 0xdb41fd41b1857a 0x59c6bd41cd8116)))))) (q (q (q (q (q (w 0x360c0798d2683bb 0x241118abd0bda 0xd8449186c9038e 0x7a609f8d3883cf) (w 0x349a0f3c2f903cd 0x1b2455e85ed1b06 0x1d820ffc3611246 0x349c03a807f018e)) (q (w 0x7fc123824b0bda 0x1c0e383c90b62 0xd641d083a703ce 0x2dc31089c70716) (w 0xbe449186c90aaa 0x9c43f40c786c2 0x2dc06381ad03c2 0x4fc0e3402785f2))) (q (q (w 0x4a405b8621035a 0x28cc350852505fa 0x4fe31081e8818f 0x1ec42f885fb0435) (w 0x57c3d58dcd0f5a 0x1c7c49186450912 0x5b40c780d70452 0x6b649186450cbe)) (q (w 0x38c0d38d650ec1 0x92c111800901da 0x1d403f8d831a6e 0x248c372825d035a) (w 0x71c55e823908aa 0x3cc55d40e3816e 0x2af407185b1044a 0x12d4063813f038e)))) (q (q (q (w 0x28cc35082f9004e 0x5bc29486210aaa 0x4a429280b703ba 0x3ac6b2402785fa) (w 0xb1c05188a101ea 0x9f45e4824b0b26 0xa0419c88650296 0x78c294865b0d2e)) (q (w 0x1fe417e8879038e 0x9c29280b70252 0x1a414a8d00804f 0x2dc5c68761035e) (w 0x105420e82f9038e 0x9c25d826503d6 0x9e0b7852505fa 0x9e01381670eed))) (q (q (w 0x269c0c786cf02f5 0xe4c318892c80d3 0x140c1fa83f7002a 0x1ef2063c48902b2) (w 0x5ba071cdd30d26 0x19141328307018e 0x196a079c9230d92 0x28dc2a985631a3e)) (q (w 0xe4c1ce83f509fe 0x1ca4496852f127a 0x21431e86310df6 0x269c0c7811b022e) (w 0x28cc377816f01e6 0x1bf449186c90c8a 0xc1c23b82290e3e 0x3ce01387a304ca))))) (q (q (q (q (w 0x2f0a094c0270f45 0x63c3d7871b033a 0x37446c18559089e 0x93412b82531422) (w 0x2dc31081c50382 0x5a09fc9230c8a 0xd44241867f0ce6 0x284c12086690526)) (q (w 0x1f9c0e381f30d96 0x28cc35080b704ba 0x8a438f8dd30d26 0x105414d8b0a802f) (w 0x106405b8017038e 0x106c09f841d082e 0x15543838be8802f 0x2dc14e81c30a52))) (q (q (w 0x11540d3414b8a4a 0x149461284b5035e 0x49c6228c6882f7 0xe941d8814b02f6) (w 0xa740e185951166 0x17d2093c525016e 0x197c6268075035e 0x1ddc05b81090246)) (q (w 0x1914079841502ce 0x17d2091c5251246 0x24e0d780090126 0x161427484670969) (w 0x32411b8be300d6 0x2b3c03a8d83156e 0x19140d78093000e 0x10542f68127154a)))) (q (q (q (w 0x3cc20d813f002e 0xa7409489230dca 0x59c0138777016e 0x48c292852902de) (w 0x83c2488b66800f 0x2cd41f88d830a16 0x248c3728645189e 0x3cc05b829d000e)) (q (w 0x5bc0b387770252 0x12ac3c240078a4a 0x63c38c814f0776 0x248c322848909ee) (w 0x133c0f5406b819e 0x1f8c00788810127 0x360c318820f0a36 0x24067806b0116))) (q (q (w 0x2a9400380e9114e 0xa742f681270ab2 0x106420a80b70c42 0x191424486e5082e) (w 0x106c09f85bb1246 0x1ddc0798129002e 0x5bc013849702ce 0x10743b085290a4a)) (q (w 0x1fa2003c16f01e6 0x1c0b780f30836 0x1e1c33c81a2800f 0x1bb42678880802f) (w 0x248c3228489196a 0x3c04986b680d7 0x269c04581590c7a 0x106c3f3806b0cbe)))))))) (q (q (q (q (q (q (w 0x191424484170832 0xa74291400f9246 0x1c00785eb0502 0x10540b38777016e) (w 0x4a40b780f3083a 0xa5c16c40078a4a 0x1ddc0038305016e 0x1962007c52502ce)) (q (w 0xc0c66f406b82e6 0x17ac2f689250bc2 0x105405b8305001e 0x9c3bb800701e6) (w 0x71a007c52502ce 0x3d4255830503a2 0x1884453806b0012 0x2dc0d789a309d6))) (q (q (w 0x106c03440278a4a 0x1b9432284170832 0x2af401340699246 0x2d7400b806916ee) (w 0x59c3bb8007001e 0x3cc20c841b082a 0x248c372864502de 0x1f5c29285290252)) (q (w 0x44403840078a4a 0x1e3e48006801f 0x18d435d40179206 0x1a64fd8a9a804f) (w 0x136411804d0095 0x1ea2035c1a90f9d 0x81406840938352 0x151a064c27d04fe)))) (q (q (q (w 0x1a600388f100d2 0x1dea068c8971b31 0x1c25c40e98336 0x48e00389e081e7) (w 0x1e42093c09b0f21 0xe2c2bd4129853a 0x24240348ce6827f 0x1c32e84e50a96)) (q (w 0xdca034c7c5032a 0x231a0a5c8810d5e 0xba20b3c26510a2 0x5644d3416f8d26) (w 0x4c00a82c482e7 0x11402385048027 0x1c607876c82f7 0x15602a8a72833b))) (q (q (w 0x1e420d1c6211191 0x1c3e641a78442 0x6be2458790835b 0x70e0ce84c70359) (w 0x6720e8c0070a55 0x1f0c49186450e6e 0x22620eec0070386 0xbec02a81c702c2)) (q (w 0x7743d481d100da 0x6745e089230c8a 0x5860e180070f86 0x53c4b881a3038d) (w 0x21dc3d482ad095e 0x5843cc811503ba 0x1c0e187c3033a 0x1a542ae82ea82c3))))) (q (q (q (q (w 0x1e644b281150c4a 0xb8c34982ff0a9e 0x1f0c0ce845f1ba6 0x58448885f90386) (w 0x31c425d80071782 0x53c03a8d2a82c3 0x18844d3865f00e2 0x1bac0d58516833b)) (q (w 0x1fc41e786a10d62 0x44c37087fd185e 0x1c1c1411398e2 0x6b426687ea8357) (w 0x77617d81c38eee 0x25c20cec19d038d 0x244c0a781c700aa 0xbfc4918645003e))) (q (q (w 0x6b40e181dd0356 0x244a02ac77702c2 0x1c3e689230c8a 0x6742c5879083bb) (w 0x1f043d18bf1001e 0xd8400387cd0a4e 0x1c3e6845f0d2a 0x6ac0ee814f0346)) (q (w 0x1c02a87650386 0x1ddc0d0877702c2 0x15609285ea801f 0x1e42092c2810179) (w 0x171c3c841618a62 0x2b142e68db8833b 0x3c35581ac8357 0x12842808680801f)))) (q (q (q (w 0x70e49186d9134e 0x2b5420381fd038d 0x1c8c357892c83bb 0x99436c8a690722) (w 0x1e420f3c92303d6 0xefc31841e98b1e 0x1dda0ffc92d03fb 0x78c216400f801e)) (q (w 0x82600780b7040b 0x29d4064840913ed 0x117c10481090ff2 0x82600780b703c6) (w 0x5cc01f83930699 0x47c523895b0d2a 0x374c2ac820910fa 0x1c74491864507de))) (q (q (w 0x6b422f8007168a 0x196a01fc0070a56 0x291c6e9869317ae 0x8263cc89230c8a) (w 0xa044fb8bef10c9 0x3240e3865b0812 0x2dc0f182fd0ff2 0x79c1044211801e)) (q (w 0xfbc2e581090422 0xfc2ac81ad03a2 0x846180800e807f 0x2d640e3421b807e) (w 0x10843e641a38346 0x18840d14223800e 0x68c11188088347 0x269c32f814f00ea)))))) (q (q (q (w 0xfc1828559016e 0xfe0e883ef001e 0x1f3401f811f0f45 0x9f201fc0070436) (w 0x78c44e8895183a 0x2b7210dc09b001e 0x1e9c0e48361105a 0x2ca462f88d90d2a)) (q (w 0x1b6410d80b9023e 0x26c6e986931246 0x117c41f800f016e 0x1c01f87cd03a2) (w 0x68c33386588437 0x21dc15b83050126 0x86c10880b9023e 0x3c05b809b0f02))) (q (q (w 0xfc3e681d1107e 0x259c68c403f800e 0x1f3408f8c888173 0x88e61e84608437) (w 0x3a113cd39001d 0x34143ac4233990e 0x38c52342358f36 0x248c322879b1b02)) (q (w 0x8e626281aa81c7 0x1554121cb95044d 0x188400780b7007e 0x1a3410d87a28497) (w 0x86e12580070f66 0x86a125c8910f45 0xfc2aa8b950466 0x86e310800f016e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(3,1827031),(6,544988884916994073),(7,1826968),(9,58830784421895),(11,14429577351),(13,1121523315909451977),(14,15101321425),(15,123710024900743),(16,963884132261617799),(17,1058469619772547207),(18,968387731620216967),(19,179771359182854),(20,684626314036174864),(23,856740954015589664296890794010),(24,86445796998757453740326959),(25,846820508001962256544255631418),(26,5839044630),(27,131956294418465),(29,1085496714558021798),(30,8486502173637977514081),(31,15503982815),(37,127008090284239),(38,1040449725315358862),(39,190221015179275),(40,74962256185607575356956704),(41,13873068559296835297384),(42,72846488499401277348094106),(43,1085463728604979335),(47,8191291231262745960587),(49,1062978719843836079),(50,85767141728284),(51,10201727009),(52,1761313),(53,126458870415393),(54,136903090692231),(56,43433863675926),(57,58829241442374),(60,14352854951277199802385),(61,7895670387640923062289),(64,569514684466392648589430013998),(67,74962256289203565623631904),(70,1040449725315268631),(72,67103279127421206809239691),(73,123157785034785),(75,1080966175620202543),(76,1008920128266493985),(80,75264524660122166715080909),(82,925713),(83,117659959230615),(84,56826191963904516446953612),(85,999920627204333703),(86,1040455772025577518),(87,2029376059480614297610),(88,594281041960855070905706405920),(89,12766687287315572318227),(91,123160269013145),(92,9150666051479267631279),(94,21475229728),(95,175929444237359),(96,66498631664601462463430801),(97,7711130882162963922958),(98,65592121722282586550730899),(99,6775032938642011780032444294758427),(100,98967791911054),(101,100059585142810),(102,3948067141571280453670),(104,1292577078822617135),(105,792368073669318837559852449802),(106,1080966177365033011),(110,9187577559523090161840),(111,1058448728984494237),(113,8486321985119507144736),(115,8486475169636828995731),(116,102265050841121),(119,508960090113040416),(121,118211594469526),(124,170435510198327),(127,1013431975841865881),(128,1585320401323098144),(129,9187564043225575891120),(131,4340960596166344098156036932944019),(134,113259898921007),(137,4543636114007346713135132784943129),(145,972895730301067417),(146,21476286496),(147,113809185431598),(148,132503030603822),(150,78618302873626),(152,117657945956491),(153,136903627759817),(154,9224214310052397531275),(155,7600896313664087523350),(156,96768433111086),(157,118211393020039),(158,1062189127291986846895382462487),(159,4665501443627175622582528554221702),(161,96768432128039),(162,136901479989416),(163,8523413676186657964167),(165,30830707804499984368852998),(166,8892371088853662294161),(168,1288061931168702478),(170,1121496923335000208),(171,213858971246598),(173,96716242483151407688146950),(176,9150666051479267237934),(179,8892123343589384847392),(180,8707705472140105195665),(182,436892599731879950),(183,238047958810646),(184,123709487816849),(185,2147663891),(186,126451018489898),(187,1013431976445845649),(189,58830448975883),(191,206716307046488),(193,206716307144808),(203,8264961085926168854588),(204,16106512416),(206,1058448727105191982),(207,26390426730510),(209,8228090126223321284750),(211,102815948431406),(213,544988887132069920),(214,1826902),(215,8892172917275247042606),(216,96725355237781912846336018),(220,97318390079534),(223,222104838832168),(225,8264979062936920391702),(229,238050106335270),(230,1504258905692782599),(231,13208413748962376736809),(232,15034212558),(235,74962256293718159898493070),(236,100616656707630),(238,581900131001117160564703223980),(239,1040455771018895529),(243,3763572688584954200096),(244,1121528812326428718),(245,53332488683552),(246,436897547668373521),(248,1121528813870309583),(251,891425031574052344718489616454),(252,8302030243050049241230),(254,14353125193646476509190),(255,856686849530245071710424547334),(256,1085496168627544240),(258,15975920799963452538902),(259,391858252860178502),(260,1008906378532282400),(261,16846266539),(262,8121122904),(264,16711934135),(266,1085491219751624864),(267,128655343083563),(269,8892389112600705056800),(273,619042563862854665968758939818),(275,14966775980),(276,420),(279,424),(280,1080993118353318027),(282,708171222421128775677394935840),(284,66526963752992),(287,7342497225311909192203862630547462),(289,75566756115028023635796143),(292,32438948806682),(293,12214526011),(301,56630755123279),(306,53332220182560),(316,9187564043225642967215),(325,34155733450799481534971953),(343,17833685179344263221166086),(345,72846414644858892733243561),(346,132506252378321),(354,58830784872486),(359,75264118786712700137881800),(362,103915862761628),(369,7785431122),(387,53332488618016),(388,1058442131310518414),(389,16644489368),(394,265738769448304654),(395,916185040805901156987932467227),(396,9224430507025914781835),(397,463901001343385614),(398,594267439515909266556569518108),(399,1085491220020134095),(420,47834259308599),(421,1085468127255675049),(423,491568),(425,175925887369248),(426,32989308665882),(433,43435675926542),(434,93469629595694),(443,124528251687765581783891993),(445,8597025012095827361942),(446,1040453574210543817),(450,1040455773166362759),(451,58830784905258),(468,16711819465),(469,463901001410535466),(470,8892389111500119351435),(471,131956428636193),(473,9187491980680044454033),(478,436899747228770336),(479,190222692925451),(480,32039412254177976394006534),(482,131953543487632),(483,58830852251686),(486,53331481591834),(489,71032693937111062030180550),(490,527426234951974958342899630214),(491,93469628833838),(492,1630361895557636173),(493,463901001410535438),(495,13208413754460539248678),(497,72543851207124648956903568),(498,12483526688),(501,122059683495969),(505,175924612169745),(510,1523739),(511,9150621010532305518689),(512,12282175608),(518,4746653366775582932558693098528865),(528,3763572688034594029590),(530,75564800543959785588080774),(531,12987016787981905428497),(532,8486434621845811880075),(534,1950154857059188758),(536,66528037167136),(538,614091105900306089425726202024),(539,1040455223410811022),(544,3154296849),(546,1747458235386396716),(547,32989308706842),(548,132505379938449),(550,1121528813870358728),(551,3959685134),(552,9150666050929243381857),(553,71032915311550745426919631),(555,3959685142),(556,53882311598165),(558,684626311486234648),(565,8006841807123250741447),(568,1585320400450592800),(569,72845418363038630533013646),(570,13726043988679308247090),(573,29058531360),(574,238051851100192),(580,157235464634379),(582,1103503968926335111),(583,1085495065290580110),(584,32439284351002),(589,108202698242201286385262615),(593,175925820129309),(595,977399330801049742),(598,16846184635),(612,7018540703383010556353637383290886),(616,29319734988387194905903110),(617,614091105900292574227858055366),(618,9187523502580377649304),(620,36271058496239748084465688),(621,10552501493742019657754),(624,123709488226505),(631,1085491220153868441),(632,136903761952921),(633,126458401448087),(634,1013431975439179921),(635,2147721230),(636,136904768725208),(637,1117015867454570701),(642,58830449360938),(650,1932100870829891606),(652,8302034751047723122845),(653,59380809195562),(654,102266795638811),(655,15034196124),(656,1745010702),(663,14315155339691296497743),(665,8634112177562647789606),(666,3579064711049474424846),(667,8634112172063478898702),(668,7600761199081552543776),(669,21475229725),(671,62126433763345),(673,8892389088408227872910),(687,5906292791),(690,3154378769),(693,8634085146068742012954),(696,8892371099300633370793),(697,7785340978),(704,15053083657681976754216),(708,132506050494497),(715,4966318099),(717,544988887064903712),(720,109416420787237731149889578),(721,1080993118353318063),(722,1080992560946405475),(723,3959685149),(724,14563336214),(725,1013430876330262681),(727,26390426763278),(729,1080967826297389200),(730,71032878246906568029356166),(731,136354475475033),(734,7464226349789387355817909219360840),(738,14563614824),(740,59380809392170),(741,5906292758),(743,72544220164528519129718957),(745,8892371098751481864399),(746,544997683829080096),(747,8634112167667311427626),(748,136349643374625),(749,75868581655987618347335880),(750,138004615774379),(751,69521425955103986492752072),(753,66497856869814173953056908),(767,788208004075282458),(771,75264524655623515695079595),(773,69823804979453883109982376),(774,128657894523036),(775,1121520016703488160),(776,1085497268072366281),(777,47832715681824),(778,69521425955105635693109454),(783,8486344547104082747565),(787,1013423727491358865),(788,369335855334293518),(789,8670987631525918793884),(790,508963937866612768),(792,213856219643910),(793,69521425946094037854437510),(795,218254266155014),(796,213308745809960),(797,222652312666118),(798,224851335921670),(799,224853617901608),(800,3449143),(801,131956831363160),(802,3514655),(803,3547451),(804,10470252679),(806,1558293301570953227),(810,3514649),(812,102814874558598),(813,393248),(815,2147663886),(817,616564264862611900152912478359),(818,265742617738952726),(820,33851841631294956146851856),(821,2250764014361208225820),(824,8191291231262276444305),(827,14905446625006609326090),(829,71032915140390865211629706),(830,3547439),(833,1540284404713578521),(836,1666390692912095282),(837,1288072927291637782),(838,136354475982937),(841,3547447),(842,47834259308566),(843,491552),(844,13208332681418425950255),(846,1540340479806816278),(847,9187564043226314358990),(850,3481963),(851,16106528815),(852,3547457),(854,1080992568463441934),(857,222656742391880),(858,549710062648836114465542234251),(859,224306009833544),(860,4027015223),(864,968376186748395655),(865,1040449725315334290),(866,1548320),(867,3481935),(868,3514703),(869,21475328032),(872,3383639),(873,157240565883023),(874,3449175),(875,9224457507731615899821),(876,3514711),(879,12482510870),(881,8560329705974331482318),(882,3514715),(883,190771106373687),(888,3514721),(889,999913480378728519),(891,10133700622),(894,3449191),(895,3416427),(896,15101321294),(898,36574138573435537686454351),(900,8892344075503913009312),(901,103915594293390),(903,6752319075129433923726),(905,1080966169043001376),(907,96218677321870),(910,3416435),(911,3449203),(912,8302007725051442626717),(914,1540297598853333017),(917,74962293200719307437859016),(919,3449209),(920,86446866914429972905386016),(922,74962293200719307437867208),(925,14831771674),(926,3416411),(927,6775032976425482109485291602706449),(928,8855477611153751400601),(929,43985767284783),(930,8670897558982810214547),(931,1540287703248658454),(934,1080957378722119729),(939,1013430876330262673),(946,117659959230487),(949,1085491219147202705),(954,1121520016703504534),(958,1022419931495760042),(959,1013430876934668495),(960,15033663521),(964,136349911810081),(967,9187564039927510597789),(970,113811198804001),(971,3210102802481504583706),(994,1835041),(1008,968387731083411591),(1014,1121520016166191137),(1015,8634076139426289926282),(1019,9150621011627119288416),(1020,1040432131384664214),(1021,13208904651218371526694),(1023,8670969627573977489550),(1026,8634076139426088837262),(1027,792729752825872427),(1028,123157785346075),(1030,126456320278555),(1037,3481959),(1039,9150666051479267770566),(1041,1040449725315334286),(1044,116562259992721),(1045,3547423),(1046,1058448728514674830),(1047,11142297321521979711530),(1050,1288077326143643680),(1051,1288082825580863543),(1053,157234122457102),(1054,11142315338119512449038),(1055,15033565217),(1056,226507515887648),(1057,8302034746099316695182),(1059,132506722082992),(1061,113259898847265),(1062,5718706861473148436494),(1063,1288082823433101326),(1064,132502963167313),(1065,8523238035801190350995),(1066,1044962122311065775),(1068,188022327394326),(1075,8006323827735362142240),(1076,3481903),(1077,123709286916303),(1083,3691397142),(1084,1040432131183337622),(1086,9150593984536427307062),(1088,213310893555784),(1089,10551929466763308433433),(1090,16779059415),(1093,3959873558),(1094,16779059407),(1095,4503209977636267161068575451136026),(1096,5838954551),(1098,824254950418817166),(1102,1040432130981970062),(1103,8191178623677325320289),(1104,12483526717),(1105,1053968771675086944),(1106,123155772080155),(1107,842269899086766219),(1108,932347939015483531),(1109,8191327264458348617875),(1110,999917329071677587),(1117,596754201993319784273983955086),(1118,8634076139426088599690),(1119,1085496168627437740),(1122,75264524642109966758838415),(1123,8121024600),(1124,137451504312474),(1125,14564352146),(1127,32340684347767820887670790),(1131,8633913992245169733770),(1132,170428262178838),(1134,132505379938511),(1135,1414162722278686746),(1136,1126029114626760843),(1137,1126029114626662539),(1138,69521425950597084236365958),(1140,999917328870465671),(1143,9150670557827942711496),(1144,123709622509772),(1145,75264524642109967967109296),(1146,136904298930380),(1147,13208765039629923311714),(1149,121510196502728),(1150,136904768684244),(1152,1085491219147604166),(1154,8486326530506415587462),(1157,5030617005654268494683872586629272),(1158,1013431975439237276),(1159,9187564043223831101620),(1160,136905573990569),(1163,6174728218),(1164,3099408829990284967942),(1169,428),(1170,1121528813870252208),(1172,1085496168627806416),(1174,213311766110280),(1176,1040449725517127830),(1177,927841588460568591),(1178,43433863675930),(1181,1085494518957400233),(1182,12987052816778052313120),(1187,792375319070627035314632597536),(1189,999913480378728583),(1191,1117005966950203407),(1192,9187491980683266064544),(1194,69521425946094587946287304),(1195,75264635363109005894017224),(1196,1121520017039089872),(1197,1288077325875019802),(1198,1067476821644869837),(1199,13208413754460270772294),(1201,544750442739634438176733528204),(1204,113260167282721),(1205,1040455772629491847),(1206,1121530463808970968),(1207,1414189110826254383),(1209,75264118786712700272099528),(1210,4462635249165255837419295248351370),(1211,73752592536779443454320793),(1213,614086269754220192650973413528),(1214,1288077325875019805),(1215,1288072927291588630),(1216,1288072926284955665),(1218,6174687306),(1219,8634076139976448901318),(1220,1085496168627699916),(1221,224855966539786),(1222,203426093613143),(1223,26297235985448724523532298),(1224,10200997911),(1226,58830046773327),(1227,4026925088),(1228,2951834876848168452113),(1230,8892344075503846113422),(1231,1085497266461343889),(1232,1666385744035799095),(1235,2147696662),(1237,11879260192),(1240,792729753094414482),(1241,1396146124343132175),(1242,8486322025807343861928),(1243,26297235985448174767718406),(1249,66497783078335928956305556),(1250,75264524642109967228846280),(1252,13208350699117685170255),(1255,4132561606655254822952),(1256,1558304300445851707),(1257,190221350682683),(1258,999917878962192582),(1260,15772401851),(1261,1121523315976626377),(1268,1396172515172605999),(1270,127008761258150),(1271,113252852039706),(1273,9224214310052061986962),(1274,8892344075504718610592),(1276,116010692018355),(1277,122060220801225),(1278,1085496168560730313),(1280,75264524655623515695136942),(1282,9187564032779745624237),(1283,136903762043084),(1284,7583686688),(1285,1121528813870358744),(1286,136905372664009),(1287,9187564045425673248975),(1288,9224218816401273946282),(1289,8120565792),(1291,842273746773524627),(1292,1612416766616059942),(1293,108208048433055081739894822),(1294,968382781602865235),(1295,127008760193063),(1298,238053864243226),(1299,9187559539076260069576),(1300,12766687180663011598369),(1302,13208350699117684908079),(1303,1044962122311327951),(1304,69521425959608685430431946),(1305,413),(1306,190221686292539),(1308,1085496716772614289),(1309,8597218666330316988586),(1310,1126003273486229651),(1311,1040445325121503367),(1312,1288072928097067030),(1315,1288077325875019790),(1316,1612416773058781282),(1319,1085496168627699915),(1323,17531416866987303042629638),(1328,111834493805477350249201714),(1329,9150666051479267893455),(1330,100067437764751),(1331,170427993604115),(1332,188022394642502),(1333,396364598112100366),(1334,3394592767815082098710),(1335,414378999440523286),(1337,842273747645841542),(1338,13651613032277540520018),(1340,126453501706273),(1342,1630361895893065770),(1343,9187559539076595622088),(1344,1121528813870399686),(1350,9187559539076595646664),(1351,1058448728716075162),(1352,32039965665507386935296006),(1354,65288156192370657376477319),(1355,927841584635559959),(1356,213308745850927),(1357,123709890822301),(1358,8302034751047790559389),(1360,222104838873135),(1361,1126002723327918234),(1363,1085463728873414798),(1364,1058449279075868826),(1365,170427993727014),(1366,1085463729074946190),(1367,8191286724913870004363),(1368,8486322025257252274310),(1369,32039412254177976394047494),(1370,9187564045425740357849),(1372,1040455770481967273),(1374,1450016),(1383,157242645282830),(1385,1126003273486385299),(1393,8191327264457341853834),(1394,9150670557827942441133),(1396,1085496717980688557),(1398,1837521980254511180),(1400,170428262178854),(1402,8892339564757392293904),(1404,1040455773166624934),(1408,1008889885857865751),(1412,127008760782983),(1414,8486511180284925698087),(1415,8892384607900492439694),(1416,1121528813870399654),(1420,1049465171377447046),(1422,8486470650642897944723),(1423,1121528814205788361),(1425,113259361722383),(1426,12322888959833724805134),(1428,1540279456911474743),(1431,708163969013839111175342243872),(1433,1441214007192444960),(1434,1288131758478589966),(1436,12322934001327489499150),(1437,164378196393990),(1438,17531121683048928624328710),(1439,56826413423925238221193362),(1440,842269349062525062),(1442,416),(1445,16644464807),(1447,8523413693231168536710),(1448,137451504312490),(1449,11745444009),(1453,9261387053816064991401),(1454,1080987069696835665),(1455,616566985868164852638689968280),(1456,1085495068646342832),(1458,1130531065322496166),(1462,968374537145409671),(1463,8670987641421523443850),(1464,9187519004480523329683),(1465,9187577554024525258919),(1467,131953878499355),(1468,103371644007166285533864018),(1469,56826413423925238221193367),(1470,1053968768856514614),(1473,8191196638075767971982),(1474,1130507422869610665),(1476,12618036865013211848759),(1477,72846340763301508094984358),(1478,15033663581),(1482,9224457533572756398253),(1483,1008923428546789520),(1484,12987016787981905813536),(1489,8892344075504718643412),(1490,108203325476540737525571663),(1491,1396163716932059174),(1492,16108036313),(1493,13355929156955920621615),(1494,1121523315976298665),(1496,1013423729169260689),(1497,5091464235976343886985853390094470),(1498,132503030833198),(1499,9150422813660022513722),(1503,74962293200719306162569384),(1505,15704121419),(1507,190221350682650),(1509,16443400338),(1510,1085491219280551951),(1512,128104447197230),(1513,1121528814071316649),(1516,136349643186265),(1517,14832787611),(1519,23575750664013640577925126),(1524,74962293200719305290121384),(1528,126457662332999),(1529,8523413690482456576143),(1531,9150666051479267508390),(1532,136354877808745),(1533,72543851211626049359200400),(1534,1612380483001057383),(1535,10470162465),(1536,8264843954948099588122),(1537,132506252353552),(1539,71032878404550149320876171),(1540,12618581870388051640342),(1543,117657945514073),(1544,85772310077578),(1546,1085462629361762350),(1549,129207717519547),(1551,842273747646120104),(1552,16443400372),(1554,7969808679346279465096),(1555,9664323599),(1558,75564763632450092364177562),(1565,96768432914478),(1569,1008919573410086987),(1571,123159127375905),(1572,128657893703713),(1574,1288131758478589974),(1575,12483526683),(1576,963872585039691799),(1577,1396172513293557807),(1579,9150620988537844391975),(1581,1504245711217672239),(1582,12322888959833657655343),(1583,170430141227046),(1585,10470228001),(1590,1008919572671488015),(1592,15033630753),(1593,222654258888719),(1596,1013431972486389905),(1600,126454038577185),(1602,465519862336850895076083253388),(1603,16711516313),(1605,176475575943182),(1606,98967926202513),(1617,1085497267669303441),(1618,72844680538322124993282214),(1619,132503232192687),(1623,9187491980133442781341),(1625,792729753094307879),(1626,213858702778378),(1629,224307486441571),(1631,32439284269078),(1633,9187564039927511089312),(1634,1013431976714248337),(1638,1288059732145324039),(1639,1010267275345448851108805279782),(1643,113259361976353),(1645,1085495068646301872),(1646,794684),(1647,130304208887976),(1651,1277985),(1655,1639371844329496620),(1660,1288072928097067040),(1668,8486322008206566809616),(1669,103916399558813),(1672,1918682085887265816582),(1673,1067475719784079514),(1677,111834272426525270594928690),(1678,96768164479022),(1679,3288653839),(1680,932356183070220359),(1681,188029843734615),(1683,100954161428872561093558286),(1686,123159664599129),(1687,1121528813870096557),(1688,932341341542989959),(1690,4787230567801684267853193982386351),(1692,12282331289),(1698,842268247806033966),(1701,113262180548635),(1705,1360149213027319846),(1707,72544220182542367950495883),(1709,950361788238839958),(1711,8855473083357954695207),(1712,8855274878243026100282),(1716,11544100917),(1718,136354475212833),(1719,8633913992245639692430),(1720,7932924208295196278922),(1725,16711606296),(1726,64987511238522682488291475),(1727,932341341542989970),(1728,1035927976699158551),(1733,1288072926284922897),(1735,1121528813870317779),(1742,1121528813870252205),(1743,9187564045425672847533),(1750,1058449279075876910),(1752,9187564043226247192749),(1753,1950190589711351855),(1758,1117021358502240355),(1759,132503030800430),(1764,1121528813870227632),(1765,15906349224),(1768,569520126145240954462455267481),(1769,432)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2500204 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ce3d486130f31 0x86c1168b5103b9 0x3c05b81d1172a 0x86e01f85550c42) (w 0x88a129c2fd001d 0x71a111c621044a 0x109a129c2f904a6 0x5743188bdf125a)) (q (w 0x5cc32f839306de 0x1b6425285cb134e 0x28cc491811f0dde 0x9743d787ab0f26) (w 0x5ce22f800f016e 0x88c0d682270495 0xfc2aa81d10436 0xfbc0b9800f016e))) (q (q (w 0x86c1118227035a 0x2dc01f855503a2 0x89c0d68233001e 0x15540e8821b0446) (w 0x168c00780b7007e 0x155400780b70436 0x21442b1421b807e 0x123a119c369164a)) (q (w 0x8cc2b180750aee 0x2bb2119c29706d2 0x79c21083cd1316 0x2ab403a8ace83cf) (w 0x3c05b8ae5049a 0x84401f89230c8a 0x10142f54211844e 0x88436b827b04ae)))) (q (q (q (w 0x13142004221852e 0x744110822684ab 0x88600780b70c42 0x3c05b81090859) (w 0x846110821084af 0x1c3e680e30f55 0x88614d82b281c7 0x1f343d9883710f9)) (q (w 0x248c3228c87000e 0x29a212cc211001e 0x17412c82651a42 0x2dc001809d1562) (w 0x1b6410887cd001e 0x744003803f1246 0x88455e89b480bb 0x84412c8265082a))) (q (q (w 0x86c02e8237007e 0x1eea02ec00f016e 0x248c3648233078e 0x197a110c2290dfa) (w 0x9f403a8b25152e 0x1f3407182210392 0x17a42bb89230d92 0x374412685eb082a)) (q (w 0x2dc02e81c1052e 0x1c01f821b001e 0x2ff46c040e38422 0x10143f286df1ade) (w 0x17a42f5857701c6 0x70414b8dd1049a 0x2dc114805d0dfa 0x1f3410d803f001e))))) (q (q (q (q (w 0x268202ec0070422 0x1e644518b450e3a 0x86c01f805d0f52 0x17600382110f9a) (w 0x197c0a780750345 0x38e4918645031a 0x10820d1c2970c3d 0xb2452b41c19b02)) (q (w 0x1e740e38689077e 0x126408f8119023a 0x2dc3f5830501c6 0xc4400387cd001e) (w 0x2d1438e89230dca 0x88600387cd098a 0x2ca408c81ff0f39 0x127437286d90f9a))) (q (q (w 0x7ac534836706de 0x70411081eb8b96 0x68c3e681d107de 0x174108800f016e) (w 0x1c01f89230db2 0x1c3e682090436 0x3bc3ed405d8422 0x4740fe41ff8f72)) (q (w 0x10020fec92d0232 0x95400741ab8356 0x6ae00781ad0356 0x1fda108c25705ed) (w 0x8440e485330602 0x1f3c3e98689055a 0x3c0d587c30fa2 0x1745a2871d1ba6)))) (q (q (q (w 0x6ae10d8007007e 0x2d1438e80d514c1 0x1e7441b87ac81ab 0xef40fe84568423) (w 0x1c3e6845f02e6 0x248c37286450422 0x6ac0e883ef0f9a 0x1c01f821b00ba)) (q (w 0x130c211826482e7 0xfc02e80d502e6 0x1c0d587cd0436 0x228c4d087a880bb) (w 0x2d1438e805d0f32 0x6ac3e6821b007e 0xc14071405d800e 0x38a06ac00f023e))) (q (q (w 0x186448885770936 0x263425d82290dfa 0x2dc3f580d516fa 0x1f345a2871d001e) (w 0x70402e84c5000e 0x86c1f780070f9a 0x7ac01f81ab03a2 0x1b640e883ef0382)) (q (w 0x1f3410d803f1246 0x1f3410480070356 0x88a02ec0070356 0x18840e88227172a) (w 0xfc2aa800f016e 0x5ce0d4805c81ab 0x3246b681c907bd 0x2dc3e982f90602)))))) (q (q (q (q (q (w 0xfc3e7805d001e 0x3560b980d50fa2 0x26c06a8473044d 0x2dc3c0883f03a2) (w 0x1bf402e8195001e 0x20242ff40d58452 0x5cc06a87a30126 0x3c05b81d10136)) (q (w 0x2a520d5c05d107e 0x20b42da81dd01fa 0x3f604d800f0612 0x22041dc83d90a0d) (w 0xb8c15c863108f2 0x1f444518689077e 0xd9c1b781ab01fa 0x302422f84bb0d2a))) (q (q (w 0x1e0441f811f03a2 0x6542aa800f016e 0x17406a87a30f9a 0x1b9436c81730f9e) (w 0x2d1438e86ff1246 0x81201fc007007e 0x78c5a78a750212 0x374c0038527003e)) (q (w 0x6b422f8b450e3a 0x2c8c567405d807e 0x34e42e18054816f 0x2dc0078935029e) (w 0x1e444918645003a 0x15601f852700ba 0x149c02a85650ea5 0x15601f805d0f22)))) (q (q (q (w 0x3c02a8a391a71 0x1fa202ac03f003a 0x374c02e879108fa 0x1884121405580aa) (w 0x246202ec0550aaa 0x96c2b9839708f2 0x6b462e811d164a 0x42406b8905055a)) (q (w 0x1f7c49a868b011e 0x248c3648645003e 0x1743c88055007e 0x17601f85270f82) (w 0x149c00785cf04a5 0x35623e8b76816f 0x241406a823114e5 0x374c49a868b0212))) (q (q (w 0x2dc3c889230c8a 0x1542aa805d0e02 0x34e202ac03f003e 0x17ac1fe800f1a26) (w 0x23c0a7826b0502 0x374c33e8791126a 0x2d3c0e481e30e02 0x7c293801d000e)) (q (w 0x17602a8557007e 0xda45e1845f040d 0x6b405bc0550fbe 0x17601f805d0e02) (w 0x19f404786a704d5 0x7240f187911ba6 0x7c2938007169e 0x17438080550aae))))) (q (q (q (q (w 0x2dc3e6401f807e 0xfc3808007003e 0x1565048790803f 0x23c02eca470f45) (w 0x1e8c41a87b2816f 0x291c4d98a1281ab 0x1c3e687a3023e 0x374c34989230c8a)) (q (w 0x1e8c08f874681fb 0x1c05b87cc82e7 0x1e8c39880d4816f 0x191438080b70f22) (w 0x7c00387cd1246 0x2eb407141ab807e 0x35407e811f0fd6 0x1c0405b87910f46))) (q (q (w 0x1c3e689230c8a 0x6ac2ab803f003e 0x248c36c81730fbe 0x1c04003801f0f9a) (w 0x1cec2a6401f807e 0x29a434a84bb030a 0x117c49186d9032a 0x2f1c1e78516816f)) (q (w 0x1fac0af8a350bf6 0x17c41668301057a 0x1be434385530bee 0xdac318863b0dd2) (w 0x5ac02780b706d2 0x1f04673845f0166 0x1b9436c86450a5a 0xb945a2871d1246)))) (q (q (q (w 0x149c00e800f0b32 0xfc003801f0f9a 0x6142d4854c801f 0x117c2838bc70a1e) (w 0x1b940ca87c11786 0x1f3400780e39246 0x74293801f000e 0x11e44db400f807e)) (q (w 0x143c2a985070be2 0x12ec31d854d0df2 0x172c059804f06d6 0x1f040b9845f016e) (w 0x1b9436c8645032a 0x47c5a2871d1246 0x1f3400785990f46 0x74293801f000e))) (q (q (w 0x38c3e6400f807e 0x3c00e8527000e 0x113a003c03f003e 0x1e4c28e81e70c9a) (w 0x3e49186e50f32 0x47c4ad84211011 0x1f344918645001e 0x7607589c2801f)) (q (w 0x32200fc58d1535 0x142a01fc1e30ff2 0xfa071c30707e2 0x269c0c7810900ea) (w 0xff4075c9230c8a 0x1fac09e87a281fb 0x19140c789a701c6 0xff43eb80e39246))))))) (q (q (q (q (q (q (w 0x4f607e8b450e7a 0x4f20b9c4bb0e7d 0x641b1413d8f8a 0x248c3228ace8357) (w 0x1f1409e8791011e 0x1e8c2778990827b 0xfc22b83e5000e 0x24d408480750f22)) (q (w 0x1ecc0af8457089e 0x12ec51441ad827a 0x152c39e86d90a1e 0x112c5a289230a92) (w 0x65403487cd0b12 0x4f6003813d035a 0x6b622581b30e11 0x2f1a046c0750119))) (q (q (w 0x1f3448b81191522 0x1d404180891046 0x115c22786e50212 0x103a0e0c15f1246) (w 0x2f1c1da81e715ea 0x20c03e88230f9a 0x113c39e810900ea 0x57c2ac8b4508ae)) (q (w 0x27bc3c841d1800e 0x77609e8d4b01d6 0x3f43c881d10f65 0x174a0f5c1dd027a) (w 0x1d9a0fec43908a6 0x159439287510ed6 0x70449186d90f62 0x1f3422f80fd0f22)))) (q (q (q (w 0x4f42cc81eb03fa 0x22340f540fd83ba 0x3f60ee80fd0c3a 0x23622b808d089d) (w 0x3543e641c18f66 0x248c32287c10382 0x102a06ac13d01fa 0xed420a86d51a46)) (q (w 0x20ec31485350cc2 0x3f6003845f02be 0x706003888f0821 0x212c62384ef12d1) (w 0x13bc3bb41dd800e 0x7741f581a10f8a 0x35600380d5027a 0x1b243c880c701d5))) (q (q (w 0x248c50483070c8a 0x1ea43d7841b01de 0x57c07540c78f4a 0x24d20eec055027b) (w 0x57c4f741eb82be 0x7f409e879083fb 0x2ba063c0c7027b 0xcf419d8041051e)) (q (w 0x92432d844f08ae 0x1f9c0fec2b706aa 0x38a102c15f0f42 0x1f040af89230dca) (w 0x82614782ae81c7 0x1fa209ec13d0f65 0x824509421181aa 0x22c065833d0f46))))) (q (q (q (q (w 0x814108844f010a 0x35409e87b302be 0xa4442040cb8f82 0x1d9c5db80d2827b) (w 0x108403a87cd009a 0x19541f785590cbe 0x374c35489230c8a 0x1e4404d803e809b)) (q (w 0x57402681091412 0x1ec4519813d0ea2 0x208c0f387cc809b 0x1e4408480750106) (w 0x13407589a7031e 0xfbc2ac89230c8a 0x1d42026c7af0f52 0x2272069c7af014a))) (q (q (w 0x2e404d85570b5a 0x1ebc06980551762 0x13606580d5009a 0x1fa202ac1b30ead) (w 0x13606a804d03ba 0x2c4069c075089d 0x32c06a879f0f5e 0x17543d440b1809a)) (q (w 0x12c25d808d0f62 0x32c1f78559001e 0xf4a007c0b1009a 0x236003804b06fe) (w 0x29b4627850f00a9 0x1f3422f811f0f2e 0x104421b83b506c2 0x1d4421d809b1762)))) (q (q (q (w 0x1e4c2188791014a 0x13400780b10fd6 0x1e8a02ac0070196 0x1d421b87cd106a) (w 0x1546e9844f1056 0x3e007804d0196 0x1164084898f0d29 0x1f3405c854f14ea)) (q (w 0x32ec2fb404d80d2 0x9a408e83130c7a 0x31b4144897f017e 0x1f342ac804d0f22) (w 0x20ac33e86a90352 0xedc12580691ba6 0x2cc28689d1009e 0x20ac36c86e50e3a))) (q (q (w 0x374c4918b45122e 0x311c049880908be 0x1a40d487cd01aa 0x145a02ac211001e) (w 0x1ba437d855308b2 0x474058c6310c7a 0x13c02687911482 0x156466b80b313a2)) (q (w 0x1c7436c8dd31056 0x1b9428683cf168a 0x1f3448b845f1246 0x1762026c15f00d2) (w 0x13e003878918f2 0x1ba400a80430c61 0x145c15d86950326 0x29d422c85f70212)))))) (q (q (q (q (q (w 0x374c41580b90a9e 0x248c372850d079e 0x2fe0af891708be 0xe4c00a84bf0295) (w 0x25fc34a85cb0326 0x14341e78dd31056 0x245c22f89230dca 0x20f402480b0802b)) (q (w 0x62408e811904d2 0x2fc3c88289002a 0x14341e7804d009e 0x245c33e86e50e3a) (w 0x3546e98923168a 0x57c22f819b0352 0x1f3410880550f66 0x1362ac800f00d2))) (q (q (w 0x1f3408f888b0f65 0x3c02687a300d2 0x9a402483c0809b 0x62408e8119107a) (w 0xf3c3c88289002a 0x1b9438e850d017e 0x248c5a289170cfa 0x66c0d485591ba6)) (q (w 0x12603487cd08be 0x1f4c6b6809307de 0x1a74209404f8352 0x1e441da86d90136) (w 0x2364332850d0d22 0x13c3d1811f0dce 0x24c41f880908be 0x1a40d487cd01aa)))) (q (q (q (w 0x13e003804d001e 0x1d7c21d86f3016d 0x1b9428683b50092 0x1f3422f83ef1246) (w 0x1fa43d9815f00d2 0x3c0d2804d009e 0x1d9a024c00701aa 0x156003875118f2)) (q (w 0x104425d83790e41 0x1d8421d809b0382 0x1540af86650f22 0x1243d1811f00ca) (w 0x6943e6819508be 0x3c03481a10336 0x1c027804d07de 0x4c416d80a8801f))) (q (q (w 0xfc646805900c2 0x78c13e88d7113a 0x2cec10e40498136 0x20ac3648172809b) (w 0x1c6e9892304ca 0x1560038622809f 0x13a02cc0b90f21 0x92c3e6404f883a)) (q (w 0x2c8a030c0690126 0x19140c8813702e2 0x1d5c03340659246 0x2a6003819501fe) (w 0x175a058c6c10079 0x201c3c840b98a36 0x113c4b7849100ea 0x374c32382b702be))))) (q (q (q (q (w 0x1c012803c817f 0x356003840c8197 0x2c2075ccb30f21 0xf3c55940b1800e) (w 0x4448b89d30232 0x24f426785bc826f 0x52e20d80ef1732 0x1e420b9c0070ce1)) (q (w 0x227c13e41c191ae 0x1d46138791053a 0x248c322844f19f2 0x1ecc3f587c1000e) (w 0x38e3eb87b301c6 0x2c402b807b0ec1 0x1ee003803d113e 0xcf40208947015d))) (q (q (w 0x1e8c36588df0676 0x1d43e680cb1426 0xff456784570472 0x248c3228a330d42) (w 0x374c32382290c82 0x3c3f587b30163 0x1f02065c0e30fae 0x1bbc38a814b0162)) (q (w 0x1f7c3f587e91466 0x32c00787b30b32 0x1ec3e040b18fae 0x16fa03dc7df01aa) (w 0x55c18a870d0506 0x252a065c935011e 0xed406587c1087a 0x2eac282876107a2)))) (q (q (q (w 0x1ec3c882170aca 0x15442e8803d0016 0x2d1437f87df0fca 0x72405f407b800e) (w 0x1e8c5098af10502 0x1f946e9869300f6 0x3c05887b30fd6 0x1a3409185b680f7)) (q (w 0x2fe43f5817f0976 0x14c0848a1c817f 0xadc43b85f70baa 0x257c1b080bf0f46) (w 0x1f943f4855117f2 0x28cc39687df0fd6 0x1ec114871f0dfa 0x1f5c058800f0f66))) (q (q (w 0x167c677850480f7 0x1c4439484750626 0x1c7c19d833d0c7e 0x7d41e340b18452) (w 0x1a5c32d80b103f6 0x13bc3b740b18aa2 0x63a05fc0070f06 0x42c0ad863b00ee)) (q (w 0x18e43348079021e 0x12ec0bb4077837e 0xa3446380798ec2 0x1d82065c0070afa) (w 0x32c03b8565035a 0x13bc3bb865b0502 0x1744450833b067a 0x191451986a10f66)))))))) (q (q (q (q (q (q (q (w 0x1f7c34b80071246 0x1de3f5807b001e 0x228432180a500f1 0x1ec34b80070fd2) (w 0x1de03b800f0fd6 0x104203cc00709dd 0x1f3a03dc00711ba 0x1f843c840bf817e)) (q (w 0x1c395899c8197 0x3560038439161e 0x1322071c29d133d 0xda40598747023a) (w 0x1b64364864504b6 0x72085c9230dca 0x3d4090890505f2 0x301c31980090136))) (q (q (w 0x1e046388069032a 0x760038099107e 0x18c4009811d0325 0x116415d85170dd2) (w 0x1f444518689077e 0xf3c0858c47003a 0x1c7c2878bc7076a 0x8a448b86450dca)) (q (w 0x1ac0cd80611246 0x6a46b687a9001e 0x1dc03487cd08be 0x7603b81a91012) (w 0x6146a587471019 0x1a449186d90f9a 0x11dc0c480c280c3 0x1d1c059825b016e)))) (q (q (q (w 0x1f743df8369122e 0x1b9436c86450f9a 0x3202059c0691246 0x66c53c878318f2) (w 0x1c0078077003a 0x2cc03487cd0216 0x3c03b801d00c2 0x2a463140618f82)) (q (w 0x245c28781950b56 0x1841fe80690f9a 0x162200ec01d00ee 0xda030c0070ed6) (w 0xff40f64037800e 0x12ec3eb87c10ec2 0x1de2c18b9711fa 0x1dc059cabd1249))) (q (q (w 0x2ec0c04077803a 0x3134487814f1386 0x42416f8493134e 0x13746c784b312da) (w 0x113422489230c8a 0x2ee003801d0752 0x8a438f898d12d9 0x70c1328b008187)) (q (w 0x153c06184bb09e2 0x110c05d87cd0dc6 0x160c03b80b3082a 0x78c0644077803a) (w 0xa3c05e40b385f6 0x1e8c1fe81fc8177 0x1dc06387e90f66 0x30e6b087a480ef))))) (q (q (q (q (w 0x150a063c08b1999 0x188c44a861d05f6 0x24d403a8c270f22 0x1ecc0af87c1089e) (w 0xe2a07ac01d000e 0x134425b84d9071e 0x12ec28881090022 0x115c22783cd0912)) (q (w 0x106c3228265060e 0x182436087e91246 0x1e44003815f092e 0x43e3e087b303d6) (w 0xdb42cb84890c61 0xc1c1dd86450a5e 0x1eb4491826500e6 0x1ce3d587a50186))) (q (q (w 0x3d400e8077021d 0x18f45768a688187 0x4408c8137131e 0x113c1e685110086) (w 0x57c1de89d308ae 0x1b9436c85990f66 0xd9c534410f9246 0x18f435b8aed03fe)) (q (w 0x144402180110232 0x274c22b844f079a 0x43c039815f077a 0x1f3449186d90dca) (w 0x10e07a80770186 0x1f5a039c3090e1d 0x82c2f540438086 0xa041078cb28187)))) (q (q (q (w 0xadc32d88df05ce 0x1d44f787a30f22 0x8a4320844f02be 0x10c3d98dd30c8e) (w 0x11342738a0a8087 0x281c61084b281eb 0x3760038dc901ba 0x2832087c577078d)) (q (w 0xd8401a411989ce 0x1a444887cc806b 0x3fe00380fe823b 0x48e2878c4f122d) (w 0x45c020823d0099 0x4600884470922 0x26c45d404d831e 0xdc204dc007087a))) (q (q (w 0x47c08d8117004e 0xae415888ce8297 0x190432f82ed0112 0x18ec33b415b8452) (w 0xc6c1ed80450476 0x11608b811b0316 0x2140c780471671 0x131407787e8808f)) (q (w 0x1dda042c7c10fd6 0x1c25b40ef8d06 0x5de00384b082bf 0x15120bfc0070a95) (w 0x1c2084189800e 0x6b600385468327 0x104a0e1c0070a91 0x1c20741dd800e)))))) (q (q (q (q (q (w 0x7ae00384b283cf 0x1ad20f6c0071159 0x1c47441f5800e 0x7fe003895483fb) (w 0xdf2102c00713a9 0x1c4fa4209800e 0x85e00389fa8423 0x28c210dc00712b9)) (q (w 0x1c4c3421d800e 0x88e0038a9c8443 0x2b8a113c00713b1 0x1c5d14231800e) (w 0x8de0038b828467 0x2c3a121c0071219 0x1c3f74249800e 0x93600386328497))) (q (q (w 0x1ffa129c0070919 0x1c6624255800e 0x9660038c7884af 0x242a12dc00712f5) (w 0x1c69a4267800e 0xf6003803c84ef 0x134a13dc00708a1 0x1c557427d800e)) (q (w 0xa360038d5684ff 0xffa149c00711c9 0x1c1d64295800e 0xa6e00384f4852f) (w 0x177a14ec0071179 0x1c45542a1800e 0x2460038090854b 0x282153c0070765)))) (q (q (q (w 0x1c05540a1800e 0xaa600386148157 0x17a158c00707d5 0x1c661405f800e) (w 0xaee00384348567 0x1c2215ec0071009 0x1c4a842c7800e 0xb36003899c8597)) (q (w 0x1cfa16cc0070f1d 0x1c44f42df800e 0xba60038bfa85c7 0x1622182c0070a31) (w 0x1c4214307800e 0xc261f181ac800f 0x28621c80a10595 0x1e42186c0ff0f15))) (q (q (w 0x8b43c84225844a 0x7860f08790845b 0x1e4204fc09f0f21 0x97415141e583ca) (w 0x8ae11587908547 0x1e420f1c1e30f21 0x9cc3c8427584ea 0x27604e879084e7)) (q (w 0x1e42138c2710f21 0xa643c841db83b6 0x9be13787908533 0x1e42189c8a90f21) (w 0x1c2c3c841f583ea 0xc9e38b87908643 0x2412198cab10f21 0x4d43c8433384ba))))) (q (q (q (q (w 0x8de11b8790826b 0x1e421a1cb8b0f21 0x2d4c3c8434d9362 0xd565b7879086a3) (w 0x1e421abcb6d0f21 0x2a9c3c84367970a 0xdbe44e879086d7 0x1e421b9c8550f21)) (q (w 0x34c43c8437d8efa 0x9de13b87908707 0x1e421c5c25d1639 0xd2c3c8427f84fe) (w 0xa3614687908697 0x28021c7c4250f21 0x2eb43c8439384ba 0xe161c28790872f))) (q (q (w 0x1e421cccd710f21 0x28ec3c8439b8a86 0xe7e3158790873b 0x1e421d0caa90f21) (w 0x21e43c843a7951e 0x18e0318790875b 0x1e4218cc3190f21 0x26d43c84147828e)) (q (w 0xece51f87908763 0x1e42048c0910f21 0x229c3c843b7994a 0xefe6bf8790877b) (w 0x1e421e0cca70f21 0x97430543c99572 0xf362b8879084bb 0x1e421e7c4290f21)))) (q (q (q (w 0x214c3c843d38b46 0xee01d879087b3 0x1e42171c2e30f21 0x75c3c843e39682) (w 0x9e613c879083af 0x1e421f2c96b0f21 0x19ec3c841a38346 0xfae303879087cf)) (q (w 0x1e420b4c1690f21 0x1d143c843f1885a 0xfe63ca879087eb 0x1e420a6c14d0f21) (w 0x15c3c840c98192 0x8e011879080af 0x1e4204dc09b0f21 0x2cc3c8407380e6))) (q (q (w 0xfe01f87908167 0x1e420b9c1730f21 0x38c3c843fb8d82 0x126024879081c7) (w 0x1521ffc0690f99 0xa0468e44018c3a 0x7e60fc81c2880b 0x46c31c81570099)) (q (w 0x196c65f82410676 0x2ec6e9882b19ba 0x28cc35087d70fd2 0xaba026c7b30b32) (w 0xcf456780830112 0x28cc3508b330176 0x1c4c3f48dd31056 0x1f14026c04d02af))))))) (q (q (q (q (q (q (w 0x6ce0d982a6855f 0x183c0d683a91519 0x444d3433b89c6 0x374c4158acf07fa) (w 0x255c2438a268023 0x1664008433d8eea 0x1d42203c7b30023 0x65407481a5054e)) (q (w 0x65465780a881d3 0x47608e80e88813 0x101c205c01d055e 0x102e205815782ae) (w 0x1f7a206c11107e1 0x1a4c3d9801118a6 0x9dc2f540119ba6 0x9de2e0842f0786))) (q (q (w 0x5ba0eec3b503b9 0x3bc3bb86db022a 0x26e094809a81df 0x135208ac7c50021) (w 0x28200fc1b7003e 0x1d42050c19500d2 0xb3c20a844b05be 0x5be3d284e30232)) (q (w 0x454074c0e90039 0x228435c43c38022 0x440ca82d90786 0x46205801d022a) (w 0x3bc3eb400f801e 0x1ecc3e682b7190e 0x4400782af03e2 0x3bc03b801081df)))) (q (q (q (w 0x3be18184d480ef 0x3c03b8c8718e1 0x13455e8d9e80ef 0x13603b8011001e) (w 0x13203bc1271875 0x10241fc404d8f8a 0x101c2b28760822b 0x2ad427c81890896)) (q (w 0x55c007804d0b06 0x47402640118022 0x1f6a007c011001e 0x45400e40118b4a) (w 0x3a60748092809b 0x339c0d282a70ec1 0x29fc0d6411d832a 0x1d845e1899882af))) (q (q (w 0xde41af41ad8f82 0xade5da8a04855f 0x30e0f480c30761 0x79c1b08a19149d) (w 0xb1a03dc8dd00f6 0xb1a16cc44b0252 0xec614082871806 0x372007c00f0801)) (q (w 0x138c0818b5f0282 0x40e2c188f316c2 0x24945278a6503cd 0x9e408141418b06) (w 0x113434f82b309c6 0x1e8a081c9fd0aae 0x1d3432d43c3801e 0xbec03981c7044a))))) (q (q (q (q (w 0xbfc3d980d3044b 0x2f1a203c3c3003a 0x1c7c49186e5062e 0x117c5a286ff0452) (w 0x101e2038400862f 0x4246288d5b1261 0x1ebc3a88291033e 0x70418081308817)) (q (w 0x78c2ab8af9007e 0x49c17c8072807f 0x1e8c039c83f18e2 0xc5a098c00f080e) (w 0x49c2a8824d076a 0x264034883f00d6 0x4c404ccc4907fe 0x3c20387a30126))) (q (q (w 0x20fc02487808127 0x1e8c0398069032a 0x1262038093001e 0x24e1e182ff0449) (w 0x138c09982a5144d 0x24e049801c8263 0x4c462880ff0ef5 0x34c004865f09ee)) (q (w 0x8c146809300ea 0x13402483c3003a 0x187444640238092 0xe32011c0230092) (w 0xc72049c29d0496 0x128c05e87610522 0x49c180840b1916 0x14b400e80b300ea)))) (q (q (q (w 0x78c024808d0f9a 0x162046c0230786 0x23401183c30aae 0x88c0db817e8167) (w 0x49c20183010c2e 0x155c01f80ad06e6 0x2cc00d83c3011a 0x12200dc0230092)) (q (w 0xe6a00dc01b009a 0xa941af402385f6 0x2401fc119140e 0x6c04e806d0093) (w 0x131c6bd404d8786 0x9dc02687cd01fa 0x7417f802300ea 0x2363d9801b0786))) (q (q (w 0x29ac26584c10225 0xc043e6876d08be 0x9dc3d9808d009a 0x7417f802300ea) (w 0x552026c01b0786 0xb2c506808d8446 0x49c026843911ea 0x7413b82ff0046)) (q (w 0x512011c3c30036 0x5443b1404d982a 0x8e01184008167 0x71c2ab8bb51b3d) (w 0xbec17f80d39622 0x8c0f1801b003a 0x10e40fc40238786 0x1ce050807281fb)))))) (q (q (q (q (q (w 0x1cc07481150131 0x8c3d1801d0036 0xbec0694023801e 0x7417f802303c6) (w 0x6e00787a30036 0xc0463840238332 0x2661e1801d00e7 0x10243f640a18046)) (q (w 0x7401180a101a7 0x64c02f82ae8047 0x1243e6405f9052 0x1d409b829704aa) (w 0x1594227873d0ec2 0xfbc1fe8457168a 0x6c2cc83c300da 0x1263d9801d0046))) (q (q (w 0x7430480b10fbd 0x2d1437f87b30fca 0x12602480230ba2 0x6c3d983ef03a1) (w 0x79a050c0230092 0x2d415140b1949e 0x155c0ef82cd0566 0x283c4928a4f1252)) (q (w 0xf0c02485831b62 0x28421c801d0036 0x2c7c0ff401b8046 0x17241c385bb076a) (w 0x34c04c801a8047 0x10c00dc01d0036 0x206c5d287c08087 0x169c3bc4049845e)))) (q (q (q (w 0x2866c5875a8133 0x36ca05aca09080d 0x2d46e980970366 0x25e0218407003a) (w 0x2d627183090c1d 0x2ce441808f0165 0x3a6153830118c5 0x1e8c00e830100cd)) (q (w 0x1e8a089c00f012e 0x74007809700e6 0x740ca811301d2 0x1ce00780970f46) (w 0x15e01e82e300ad 0xc0400780990f25 0x74021807300f2 0x25e00d87c0801f))) (q (q (w 0x2564167858d09f1 0x26627180730036 0x1d4422b81090525 0xad416f82a507f6) (w 0x6c0d98099082a 0x374c41584e300e6 0x5ba074c22f0d8e 0x10c00e80730036)) (q (w 0x4a466f8ca28227 0xcfc3a5836b05f6 0x2cd434b898100ea 0x374c4158113189e) (w 0x1cc17f822f0d8e 0x10c1e1809701d2 0x352c26d40e9803a 0x374c41581138036))))) (q (q (q (q (w 0x1f3400d80328233 0xa601484568067 0xdac09485dd1945 0x20ec03a807f0052) (w 0x1b6400d81190066 0x374c41580551246 0x10c00780730f9a 0x105404c402981d2)) (q (w 0x57c1b080970e86 0xa400d80650212 0xce00e804309c6 0x220c18a81b308b9) (w 0x248c322808f0166 0x1914018811300cb 0xa4007801d1246 0xcc3e680430036))) (q (q (w 0x15940d98752801f 0x19140188065165e 0xa600e801b1246 0xbfc2ab803b038d) (w 0xf0c1b982fb03c6 0x1f32018c0730b06 0x3443a940298052 0x4241b084410322)) (q (w 0x112c5e6877502ee 0x138c4ac8d8f082a 0x10c018801b01ea 0xa4039801d001e) (w 0x7401883c30602 0x1f14007c043001e 0xacc0d981228037 0x7403983070036)))) (q (q (q (w 0x3e00783ff032a 0x1eec3ad841d0b35 0x1acc550401b8fc6 0x1da43a3876e803b) (w 0x1f945f882c48053 0xc4400740318fbe 0xee15f800e8067 0x3a021c2c1001d)) (q (w 0x186c0074065868a 0x25e116800e80e7 0x3a04cc165001d 0x58c00740b38656) (w 0x3a6197800e81a3 0x3a07ac335001d 0xcb40074113866e 0x48e019821e8233))) (q (q (w 0x3a09bc325001d 0x8ac0074151834e 0x58e194800e82ab 0x3a0b2c2c3001d) (w 0xd1c007416f8646 0x69e189800e82ff 0x3a0e0c227001d 0x4d400741d195a6)) (q (w 0x77e0198b3c826b 0x3a10fc237001d 0x2dec00742258686 0x8ae59f800e844f) (w 0x3a116c355001d 0x23240074237942e 0x9565b2800e849b 0x3a13bc367001d))))))))) (q (q (q (q (q (q (q (q (w 0x30b4007428d983e 0xa5e60d800e8523 0x19aa151c37d001d 0x351400742a78066) (w 0xace32c800e855f 0x3a15ac38b001d 0x284400742bf871e 0xb0e1cf800e8583)) (q (w 0x3a165c3a1001d 0x2d6c00742cd874e 0xb8e685800e85bf 0x3a031c063001d) (w 0x28f400742f99b5a 0xc461db800e8613 0x3a189c9f3001d 0xef4007431595d2))) (q (q (w 0xc761bd800e862f 0x3a191c3cf001d 0x84007432587a6 0x6be0d7800e8043) (w 0x3a194c3d9001d 0xf8c007432b9546 0x68e0d1800e865b 0x3a197c3e7001d)) (q (w 0x29cc007416982d2 0xcde256800e866b 0xa2a0cec19d001d 0x37c007428b8066) (w 0x3e1fa800e81bf 0x6c211fc033047d 0xcc02241b18066 0x11619381c68067)))) (q (q (q (w 0xc9e3cf853f0e9d 0x36406d8b7d0bed 0x1d407540d9822e 0x20ac08f8a4705da) (w 0x27c01240db8d26 0x28946e940258042 0x1f745c487be81d7 0x1f345bc887d098a)) (q (w 0xcfe6de87dc85db 0x7f21a1c02d0539 0x347401682311196 0x1e6a00bc005002e) (w 0x1f7a0fec3df05ce 0x34740e4834587be 0x26ac09e8761024e 0x28cc3f287eb0fd2))) (q (q (w 0x1554192822f1036 0x1fac2628642827b 0x4f63eb813d07fe 0x1f021a3ca7d0fbd) (w 0x117c176417582ea 0x5d60ba87e485db 0x1554192820f027a 0x7241eb8840827b)) (q (w 0xce408c82ad03fa 0x1aa451986cb0fd2 0x1fac40d8dd30d26 0xc940fec7e5045e) (w 0x4f43eb81a90aaa 0x154447b829c86ab 0x20ac0c787df00ea 0xc8c117881b1ba6))))) (q (q (q (q (w 0xd9e059805486bf 0x142c0b9850f0181 0x241e282d7005a 0x3a40e882c1077e) (w 0x1b1437282f90586 0x16e41da83231246 0xb60a780730aaa 0xb43f2835f0fd1)) (q (w 0x4f43f58355029e 0x1e8c2af83fe805b 0xb43f583ff098a 0x1cc470822c805b) (w 0x4f611e83528183 0x10406c81df0476 0x5d44d3818f0236 0x20ac38f80c10f46))) (q (q (w 0x15546e982290d52 0x5ce0168355029e 0xffc49186d905d9 0x1f5c016817300d2) (w 0x197c08f8326805b 0x1d401a829c82e7 0x374c415811f148e 0x30409a822c806b)) (q (w 0x13ac0f68a26826b 0x32c0bac7770012 0x20ac32f884f0212 0x140c21341d19ba6) (w 0x1544009850517be 0x83c51986ef0fca 0x1d414e83810662 0xc9419183ef03a2)))) (q (q (q (w 0x5740ac81330aaa 0x7da009c7df0f46 0x56665a814b0e06 0x5d2009c0130fd1) (w 0x4243d180cb0222 0xc8c0998013031a 0x1e8a009cdd31056 0xc8c00987cd006a)) (q (w 0x4e0168555064a 0x31c016c597047d 0x1f045e18551008e 0xc943f487df0fca) (w 0x1b246e9882b0aaa 0x1e8c11786a51246 0xc92009c1a90026 0x4c3eb40358aaa))) (q (q (w 0x1cc2aa81348027 0x32e27b82a6808f 0x7cc0c1807505a2 0x22fc5f4857717a2) (w 0x284c36582810482 0x28cc3968dd30d52 0x22fa09ac7eb0346 0x4a0aec1a3073a)) (q (w 0x35a209ac1c1026a 0x91414089cf17a6 0xee42e88cdd0cb6 0x1f942a885c90a0a) (w 0x5d66e986a907e6 0x5d41078abd02b9 0x26c0d187df0ec2 0x1f5c00981c1026a)))))) (q (q (q (q (q (w 0x4e009809b107e 0x1f945e185510059 0x122411786a50fbe 0x31c016cdd31056) (w 0x1e8c6e9882b0f82 0x145209ac1c10026 0x1ac6238923023e 0x4c09a83ff0f46)) (q (w 0x4d601282948027 0x3a401a834b1b95 0x4c0128319066a 0x1554031809700e6) (w 0x304471819c80c7 0x1cc2aa8063045a 0x4c09a87d680c7 0x6e00d87c681d3))) (q (q (w 0x265209ac2390f69 0x18c435b892d08b6 0x122449e85970c7a 0x6c09a83bb08e2) (w 0x28cc3778dd31056 0x5c6df828c8037 0xe0d7800306ae 0xf402b800b0036)) (q (w 0x9ec3f58057107e 0x6e07480630026 0x8fc045836d06c5 0x42c1ff85970912) (w 0x1f544518c430f6e 0x1a9400d87cf0fa2 0x3a46e9822f1056 0xabc0a2401b80c6)))) (q (q (q (w 0x7043f24057824e 0x15e17f805680c7 0x15c074c0a50ec1 0x4d616d811880af) (w 0x24c14681550122 0xbfc09382af038e 0x15c3f4409180da 0x5d609382ae80af)) (q (w 0x60e0348091107d 0x49c071820b1875 0xadc0e340e38252 0x63617f82fb054a) (w 0x13604e82ff0099 0x51617f81510289 0x6760588a490325 0xfc196804d0011))) (q (q (w 0x80201fc06d085e 0x4640c682730c2e 0x4240a7800905ee 0x374c415865f031e) (w 0x27419a814500ea 0x15440ce404d80da 0xfc02687df031b 0x15c0e0822f1036)) (q (w 0x9941808c0e807f 0x9cc0878200809b 0x53c17b81190392 0x20ac32f818f0212) (w 0x27419a80751ba6 0x1054011818d041e 0x15c03681c1009a 0x1f7c01f822f1036))))) (q (q (q (q (w 0x6c0e0818300c6 0x8fa009c7d70026 0x1f7c1dd8551039a 0x12243f283bb0b2e) (w 0x1b246e9882b0f82 0x6e11786a51246 0x81a011c0130382 0x311c1b4845f0776)) (q (w 0x8c1ff8c4900d6 0x336a009c1c10026 0xcac19283c1073a 0x15540398097008e) (w 0x1dfc47d81e68047 0xfe23384a710d6 0x136117881b0689 0x1340e484051425))) (q (q (w 0x2642026c7e50fd6 0x1d40c884f7061a 0x248c32287a3009a 0x13da026c0130fd2) (w 0x8c026405780ea 0x1d9442c404d8026 0x284c3f540638f9a 0x82c442406d8502)) (q (w 0x9c411285eb1632 0x35413e809f04ea 0x4c011804d0872 0x26443bc404d82a2) (w 0x1f041a387e4821f 0x13411786a5041e 0x3472026c0130046 0x60e45f8be90406)))) (q (q (q (w 0x19140c884f7021d 0xd0c1c1410f9246 0x8c02681fc831b 0x26ac0ae419d8026) (w 0x8c02687eb033a 0x1743e640238026 0x8a026c9230c8a 0xe040c9405d86ce)) (q (w 0x3b45e5409f813e 0xa6c324813e833b 0x4fe272817104ae 0x636191818d0661) (w 0x8c0a781c101d6 0xba40f540eb80ba 0x253c3a68a12835f 0x4244c88075027e))) (q (q (w 0x1e8c4d3818f0f9a 0x8c0a78013005e 0x248c372864500ba 0x192209fc0eb008e) (w 0x36fc4c881ef00f2 0xdac1b28c3b1266 0x4c4d3818f00ea 0x4fc4918645029e)) (q (w 0x8e011805d01d6 0x53c02ec95b0f45 0x191402e40eb8f9a 0xa8a02ec7cd1246) (w 0xd8414e413f82fe 0x16a418241cd894a 0x49c07487e883a3 0x1b642528361057a))))))) (q (q (q (q (q (q (w 0xffc491811f08be 0x9c407e40e98f46 0x6540748439058e 0x3a600980230382) (w 0x2ffc07ec0ff00cd 0x8c074818d024e 0x99a074c1c10026 0x2a418280ff0a82)) (q (w 0xc1a054c069032a 0x1f7a0efc19505b2 0xffc3f280370092 0x77c3f580e90382) (w 0x132011c0130046 0x1d40e6403780ea 0x1e8c22f804d023e 0x1f3419189230db2))) (q (q (w 0x10ec4ba81b68093 0x121c4ac832d1afa 0x1804249825306ba 0xcec4ab8a27151a) (w 0x4dc02484e30266 0x2234191815102c6 0x3a60098023006a 0x138c09981090679)) (q (w 0x63403a804d0cbe 0xd4011801301d2 0x85c15082a881d3 0x7342438956839b) (w 0x73627182170552 0xd6c27c83a50409 0x138c0e682cf12b2 0x1f043a387de839b)))) (q (q (q (w 0x1b643d1811f03df 0x3a40e687cd1246 0x5da074c0130046 0x6744ac818d0806) (w 0x22344ab8a8d0166 0x191407584e30266 0x73402e40b39246 0xd4074814f0166)) (q (w 0x35f201ac0230026 0xcb40b180f7007e 0x71a059c271038e 0x121423680e7026a) (w 0x63403a86f703d6 0x2ce0e080130166 0x2cc5ed8c110ee9 0x221400f82230186))) (q (q (w 0x4cc4ac860f013e 0x26c19181a309c6 0x8c009843903d2 0x2ac1e5401f806a) (w 0x283418f8bb303fe 0x7c024409f8872 0x55400b401f8382 0x24442f2839d0102)) (q (w 0x176c22584870c32 0x283444282cf12e6 0xc0c014401789c6 0x36fc13781c7081a) (w 0x179407781c68053 0x1260d1815d1b7e 0x12401480f91a39 0x1a4c49186d90346))))) (q (q (q (q (w 0x11c2e584bb1ba6 0x8d44e480a08053 0x13e409487c10aee 0x191401481890186) (w 0x1e8c117881b1246 0x62c2e584bb00ea 0x1f34023804d00ba 0x4c0118035002e)) (q (w 0x8c08e8055003e 0x2f0c5e340178026 0xfc07d80f0803f 0x13840ec8275061e) (w 0x4c07f83990256 0x5c012832d02aa 0x64408482368047 0x8c049807504ea))) (q (q (w 0x19140aa8163065a 0x70436282bf1246 0x69a011c017004a 0x464014c335024a) (w 0x1aa401286c50046 0x4a011c0171ba6 0xb740e34035911a 0xe6401f81d901e2)) (q (w 0x269c049824b0212 0xcb427b815300ea 0x4c0a8815502c6 0xd43c581c1004a) (w 0x462011c0170046 0x8c01480358d8a 0x5c0128dd30d52 0xa60a280168047)))) (q (q (q (w 0x5dc17984030191 0x2f2c4ac86010eea 0x4cc4ab8a8d144e 0x55a01fc4e30262) (w 0xbec121810709da 0x42418081b70012 0x9404980750322 0x46417189230c8a)) (q (w 0x4c01f80910052 0x5c01182ff0382 0x11c2d981a6808f 0x24401482ff0232) (w 0x8c0e08013007e 0xbbc1df403f802e 0x8c014803f02ca 0x2a41584023802e))) (q (q (w 0x7040098023022a 0xe6413a80d48047 0x940aa83350026 0x9c42f6403f802e) (w 0x55401f80931632 0x10e413e8017004a 0x13cc17b403f8026 0x24a406a831f04e6)) (q (w 0xaec2f68bb5051a 0x5c13e803f0696 0x183a01fc0130872 0x10e42718133011a) (w 0x5c009805501c6 0x87430b8a4e808f 0x4c02a8439013e 0x27412481f48093)))))) (q (q (q (q (q (w 0x10e401f80470092 0x70400b80130046 0x6145e1850c8047 0x1b641ff81ef08be) (w 0xfe3e089230dca 0x11e03f841f0a6d 0xfc2016c1c10059 0x32a024c2f70212)) (q (w 0x904147802d0116 0x374c3548697017a 0x784004407f8592 0x76403f81c68103) (w 0x374c3e081510092 0x5c01187e9007e 0x2c016407f8382 0x1f0401f807f066a))) (q (q (w 0x5c0e0802302aa 0x78417a82928017 0x59432d82810272 0x1e2a016c069006a) (w 0xa041718c3b00ae 0xce4024899703b2 0x5fc13b81c6807f 0xfc0cd878b00ca)) (q (w 0xfe6e981130232 0xa32018c0310f99 0xcd202bc2990372 0x15c18b813903c2) (w 0x346c023876100af 0x1c7c016803f055a 0x704011800b0452 0x4a005c0170fd2)))) (q (q (q (w 0x9bc5f4402d823a 0x374a01fc15103b2 0x42c3e340478092 0x17ac2dd80b90fb2) (w 0x1fac68d8537082a 0xcd40c1800300ea 0x11c156803b0782 0x83c0a88155007e)) (q (w 0x2c114871f03be 0x70401180170026 0x265c1408bbe8007 0xa4c018403f8672) (w 0xc440e481e105ea 0xd2c01f811902ca 0x77c0e080230006 0xe00b80130016))) (q (q (w 0xa400981df0069 0xc42011c00b0006 0xc014802305de 0xd9c001c0170016) (w 0xbdc369821e8017 0x9fc1b087fa8047 0x943f4800900b6 0x960e487eb002e)) (q (w 0x63c03a81251875 0x2c001814f0053 0x374c35489230c8a 0x26404080228063) (w 0xc40cd878b01a2 0x5c49186450006 0xc01283be8047 0x594117881b0016))))) (q (q (q (q (w 0x6c00bc0170046 0x7c68d401b8382 0x5c00d806907fe 0x1b9438f8023055a) (w 0xc0a789230452 0x191401440178382 0x53c6e986a91246 0x5c0ef80030037)) (q (w 0xc2001c0130016 0xd22001c003005a 0x29a443e800b88be 0x4e49186d90f9a) (w 0xd8415e82750ae9 0xb342ab8a630026 0x25f43d140138006 0x287c17540178f16))) (q (q (w 0x1e8c07f876500c6 0x191436c8693002e 0x298c3e689231ba6 0x4c16685570006) (w 0x5c05483f8802f 0xcb2009c2cd0026 0xb342ab800302c2 0x1d469387c0802f)) (q (w 0xa2a011c00303ae 0x8c0ed81c70592 0x133c104881f06c2 0x155c00185d50976) (w 0x1fa450989230d92 0x2143e686970fd6 0xb3400981510fae 0x6fc244863a8047)))) (q (q (q (w 0x1e2c3e08341018e 0x294120876102e2 0x2ec49186451426 0x2d3a012cdd30d52) (w 0x943e6802981f2 0x1fa43d186970fd6 0x1a4c2ab80030046 0x1416680131ba6)) (q (w 0x1e8a011c017019e 0x8c03483ff0052 0x374c3498017000a 0xb3400980030aae) (w 0x1a5c1718ce6800b 0x46419b83390792 0x1600180050226 0x4e002816300a9))) (q (q (w 0x155c0018b4b17ed 0x4c1a881c1000a 0x2be413a82bc800b 0xaf2009c09706fe) (w 0x5e04b8d1d0ad2 0x17ac00b827517e5 0x8e0a88097117e 0x29bc0848c250ec9)) (q (w 0x1f3427d81bb171a 0x8cc0a484fc804b 0xf742f1802503f2 0xed41e583e106ba) (w 0x9541b085e503ce 0x8c138826f057a 0x4dc30880130072 0x26c0aa80550416)))))))) (q (q (q (q (q (q (w 0xcb40a883cd038e 0x1404b855707ca 0x1e418540258006 0x17ac0f684488053) (w 0x13c55e87770ec2 0xcb43e087d7001a 0x25c2ab8003070a 0x154105802902d6)) (q (w 0x1e8c3f58025000a 0x25c012860d001b 0x10540a981ac8053 0x2af42f58ca30f16) (w 0x1402a800d0416 0x360148097004a 0x132012c2390fad 0x284c3498c5f1a3e))) (q (q (w 0x1f343f587a31ba6 0x77c3e2400d801a 0x36002800d0053 0x50c173402d806a) (w 0x374c50986930502 0xb415687a30fd6 0x160028029001a 0x3b4079400d86ce)) (q (w 0x298c02e402981ca 0x155c002814f0006 0x14ec3c5402d8382 0xe1461d82810566) (w 0xbc0c787cd00ea 0x34002814f0006 0x248c37286450aae 0x7040168dd30d52)))) (q (q (q (w 0x59c47887d6805b 0x7ac2b484bb108e 0x3b407281390052 0x1fac02e8003069a) (w 0xb40068005029e 0x189c03b402980da 0xacc3c08c6317fe 0x3400280030766)) (q (w 0x4fc160402d8052 0x3041a6832f078a 0x1cc00180d10132 0xa4006800519ce) (w 0x7c3e0402f805a 0x1b941ff814f003f 0xbc014802d1246 0x77c41f402d800a))) (q (q (w 0x4a4068834c805f 0xb40ef802f0f02 0x1600680050052 0x164006c33700a9) (w 0x1f2a014c003000a 0x216427e823300a6 0x1b44397835d07ba 0x79c35086a30796)) (q (w 0xa0413885e5017a 0x534105802f0046 0x4245a783090242 0xac16d80090732) (w 0xa342bb831d06c2 0x15bc05689ed038e 0x5440aa85571276 0x1401481e3012e))))) (q (q (q (q (w 0x4240cf40238006 0xa0409483ad005e 0xdbc09c831100ea 0x1401481e30046) (w 0x31426a40058006 0x5c64382dd014e 0x5441cb81c70086 0x155c00180050026)) (q (w 0x321c3b24017812e 0x4c00b80750cbe 0x54400180970aae 0x72c3d14013800a) (w 0x2ea40af40179ba6 0x11ac47e40238ada 0x3c423380230ad2 0x2ea4118402393b6))) (q (q (w 0x15a433140298ada 0x5c3e680230052 0x5540e48c8705ba 0x155c1cb81c70086) (w 0x140a88003012e 0x349c3b440178026 0x191436487a3109e 0x6cc04b89230fae)) (q (w 0x1d40518c87021e 0x5c2ba8d1d06c2 0x155c19681550026 0x5440018005012e) (w 0x2c3d14013957a 0xe142ba87cd06c2 0x25c2ab800303ca 0x4541818c708017)))) (q (q (q (w 0x4743eb4017800a 0x1400580130352 0x1d04097400b86ce 0x27400440138d86) (w 0xf2411581c70642 0xc0058313066e 0xa616981188047 0xc4c19b83c905c6)) (q (w 0x65c43384948057 0x1252016c33905c2 0xb408c82d70b52 0x18043e6851f171a) (w 0x23d45b9402d8eca 0x1804181802d000e 0xac155805f06ba 0x69c04e828106ca))) (q (q (w 0x11bc01181c50012 0xc4c19b83c90026 0x1e0058003000a 0x4e6e980db0f45) (w 0x155c0018b710009 0xae19c81728047 0xac08c82ad0025 0x5d455e8c3b00ea)) (q (w 0xf240e380230f9a 0x4e001800b0aae 0x4a011c0371875 0x4d2009c0070382) (w 0x2c00380130086 0xc4c00781c6800f 0x8aa007c07301be 0x5a40de401385c6)))))) (q (q (q (q (q (w 0x1bc0bc818107d2 0x7ac2758a0709c6 0x1e8a015c17f000a 0x374c349802d974e) (w 0xac3e68b4f0392 0x89c15689f901c2 0x4c0e3817f0232 0xc00785570792)) (q (w 0x1ab2007c0070016 0x4e0e3832100ea 0x12ec08088a50ad5 0x46411389f903d6) (w 0xf240078b8d0026 0x1bc400580030aae 0x3e00381c11246 0x46411389f90ee9))) (q (q (w 0x2c002800f0d8a 0x4641278022801f 0x155c1e4800f038e 0x4e00580030382) (w 0x4c011c2ad0059 0x1a4c3e68b4f0392 0x7042ab8dd3001e 0xa2003c0070006)) (q (w 0x6c005800705b6 0x3458440078016 0x112006c1e506ca 0x20fa007c175024e) (w 0x3e002800f022a 0xb8c009c0230231 0xffc6e986930392 0xf240078b4f19ce)))) (q (q (q (w 0x1c03481c10aae 0x6e001800b001a 0x3c49186e5003d 0xffc00d814f0382) (w 0xc005800d000e 0xffc0328012801f 0x1a400b8b4f0392 0x1a4c67380030aae)) (q (w 0x34003800f1ba6 0x4e0e080030016 0x4c159830318c5 0x2c0068007001e) (w 0xd32003c003000a 0x271406e822701ca 0x2ed460a83a9118a 0xb7c0e38d9d1a5e))) (q (q (w 0x70402a855707d6 0x30043e6400b8006 0x360f881410872 0x20fc5c685390ad5) (w 0x53c159800d0206 0x4a425d82d30232 0x71416d88bf04f2 0xfac1b081e50016)) (q (w 0x1542ab8a8104aa 0x1400385830382 0xa4416a40078006 0x2e03982cd0596) (w 0x32141c481af0379 0x15c0b783bf04a2 0xc0419482f7063a 0x185c4f680ad028e))))) (w 0x2c2ab837300aa 0xbec0a282ff0272 0x1c001800503c6 0x1b)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(1,1884206),(2,2031662),(3,1490990),(5,71031144207921045518368814),(6,1080950232567693358),(8,1080992568865325155),(10,4464571480831613419542),(14,3099395317540793491503),(16,117661637206151),(18,123153423196192),(19,179771359182854),(25,3911173644627768205335),(29,12282405043),(30,1035928528602734689),(37,127008090284239),(40,74962256185607575356956704),(41,13873068559296835297384),(42,250),(43,824257149509181486),(48,1085491219147202593),(50,12685058205),(51,10201727009),(52,1761313),(53,126458870415393),(56,43433863675926),(57,2056427),(61,886437914542995161661605470246),(67,74962256289203565623631904),(86,1040455772025577518),(87,2029376059480614297610),(88,8892384613398117736590),(90,75264487721594174194319504),(91,1013424271206694945),(95,8892366527523834789912),(100,98967187734574),(102,3948067141571280453670),(105,136904298848289),(106,74962293200719308578742414),(108,13651644583313924087827),(110,75264524642103917632946326),(122,1126003272882405530),(126,1013423726149107745),(133,66527366406223),(134,113259898921007),(140,103366039781530),(145,1342130966025822218),(150,78618302873626),(156,96768433111086),(157,118211393020039),(158,1441178272057876512),(162,136901479981102),(163,8523413676186322133038),(165,2878016373708214689802),(172,59485386977857125768589656700469043210),(173,264935792871278699685022531606),(175,118761685827734),(182,436892599731879950),(183,16845873331),(189,58830448975883),(201,114363102445710),(204,16106512416),(207,26390426730510),(213,355825054036115463),(216,11807294338350325170194),(217,136904298438801),(224,235),(225,123709823778976),(231,13208413748962376736809),(232,8301967166263630946326),(238,113812742193227),(241,127005875298350),(243,114363102478478),(245,118761685926038),(256,1085496168627544240),(262,8121122904),(264,1085491220020101280),(266,1085491219751624864),(269,130307229155533),(272,1053956675907190982),(276,420),(279,424),(294,16778698906),(300,123705595469969),(301,74961702814824861019668632),(302,69823804979453883109933103),(318,74962293200719307437891782),(331,15772426455),(345,10537361542),(346,1035946124077326383),(354,58830784872486),(369,12684951709),(386,1013428677307007133),(387,16174415905),(394,132506923581613),(397,463901001343385614),(404,1040432129304059950),(409,8486326530504804843567),(415,1117021365884354659),(423,491568),(441,1044962122311065646),(443,124528251687765581783891993),(457,75264524655623515695136815),(469,463901001410535466),(471,131956428636193),(472,1085491215992234031),(479,932338592495321134),(483,58830852251686),(490,527426234951974958342899630214),(493,463901001410535438),(511,704545),(546,1747458235386396716),(573,29058531360),(580,157235464634379),(624,123709488226505),(633,126458401448087),(642,58830449360938),(656,1745010702),(690,3154378769),(704,15053083657681976754216),(720,109416420787237731149889578),(727,26390426763278),(738,14563614824),(740,59380809392170),(790,508963937866612768),(792,213856219643910),(795,218254266155014),(798,224851335921670),(800,3449143),(802,3514655),(813,393248),(815,2147663886),(830,3547439),(841,3547447),(842,47834259308566),(844,13208332681418425950255),(847,9187564043226314358990),(852,3547457),(868,3514703),(876,3514711),(882,3514715),(888,3514721),(894,3449191),(895,3416427),(898,36574138573435537686454351),(911,3449203),(922,74962293200719307437867208),(939,1013430876330262673),(949,1085491219147202705),(994,1835041),(1037,3481959),(1039,9150666051479267770566),(1047,11142297321521979711530),(1062,5718706861473148436494),(1076,3481903),(1077,123709286916303),(1083,3691397142),(1127,32340684347767820887670790),(1143,9150670557827942711496),(1152,1085491219147604166),(1169,428),(1178,43433863675930),(1182,12987052816778052313120),(1201,544750442739634438176733528204),(1211,73752592536779443454320793),(1218,6174687306),(1220,1085496168627699916),(1235,2147696662),(1268,1396172515172605999),(1270,127008761258150),(1283,136903762043084),(1284,7583686688),(1289,8120565792),(1293,108208048433055081739894822),(1300,12766687180663011598369),(1302,13208350699117684908079),(1303,1044962122311327951),(1305,413),(1315,1288077325875019790),(1331,170427993604115),(1356,213308745850927),(1357,123709890822301),(1360,222104838873135),(1365,170427993727014),(1404,1040455773166624934),(1414,8486511180284925698087),(1416,1121528813870399654),(1420,1049465171377447046),(1425,113259361722383),(1442,416),(1454,1080987069696835665),(1498,132503030833198),(1505,15704121419),(1516,136349643186265),(1532,136354877808745),(1552,16443400372),(1579,9150620988537844391975),(1581,1504245711217672239),(1583,170430141227046),(1585,10470228001),(1592,15033630753),(1593,222654258888719),(1626,213858702778378),(1639,1010267275345448851108805279782),(1651,1277985),(1668,8486322008206566809616),(1672,1918682085887265816582),(1686,123159664599129),(1687,1121528813870096557),(1705,1360149213027319846),(1711,8855473083357954695207),(1718,136354475212833),(1728,1035927976699158551),(1769,432)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2500204 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x3417882e30231 0x1c002814505fe 0x18b405a8b5c801b 0x15c1df81b70712) (w 0x67c084832905ee 0x27b42bb800d18c6 0x155c0a380ad06e6 0x1d418082ff0016)) (q (w 0x3240a281390502 0xc0f1800505f6 0x19a005c0070fd2 0xc040968c710366) (w 0x53c0a281390502 0x1417d80c90016 0x36001800703c6 0x53c0068c630b5d))) (q (q (w 0xa0403a83010016 0xbec06481450272 0xc00381e3000a 0x2c5da81c68017) (w 0xbfc17d81450272 0xc002800703c6 0x1f945fc8a2c8007 0x317a002c7a30fbe)) (q (w 0x282402840079abe 0x61c00a400b810e 0x9a44178c571b02 0x8bc43482891aa6) (w 0x1c00187a307fe 0x190400583ff0f46 0x3610780030452 0x3e32f8033031d)))) (q (q (q (w 0x3d2005c00b0005 0xd3c43b8339055a 0xa243d183ff023e 0x1e8c003800500e6) (w 0x206c320800b07fe 0xc006822f0452 0x1e0cc8002800b 0x8a43208c5f07fd)) (q (w 0x6cc3c1400b83a6 0xc0e98d09161a 0x6a40cd81a518be 0x8a432087a307fe) (w 0x31ca002c005000e 0x17ca006c2e70572 0x42fe86850362 0x10f40c94001919e))) (q (q (w 0xf4431884448027 0x9b42e4850503aa 0x3a00ac22f10d2 0xbaa007c9230c8a) (w 0x2aac5098a99196a 0x5e04182290c82 0x86410980af02b5 0x154416281cf019a)) (q (w 0x2aac117881b0fca 0x6e114864103a6 0x333a00fc43d0ec1 0x46c0fd82190c7a) (w 0x197c1ed831b01b2 0x74c2b082290e3e 0x1efa011c22f1036 0xd8403a808f0026))))) (q (q (q (q (w 0x159434c80230ebe 0x174400d833f0fc6 0x1f7c009c22f1036 0x80408c401b8006) (w 0x70400d87a28053 0x317c1b8402b800a 0x74c34c8561072a 0x30841b08a1a805b)) (q (w 0x1f3450381eb02be 0xc0e98109023e 0x3c2a88022805f 0xd7401782ea801f) (w 0x1904117881b00f6 0xc03a81d30452 0xe540ac82ea8047 0x1eec2a88a2d058a))) (q (q (w 0x3c04780830046 0x206c30485d103a6 0xc1148641045e 0xac0e087df0047) (w 0x18f42c0402b800a 0x9ac00c839503f6 0x1e8a00cc2c5078e 0x68405f402b8056)) (q (w 0x1e8a017c1a90336 0x8a432083ff13d2 0xac002802f0006 0xae181876e800b) (w 0xaa017c3950295 0x32015c65f0222 0x196c550802b04c6 0x1c00282c90036)))) (q (q (q (w 0x70400182290c82 0x154409e8122801b 0x18f433a86bd005a 0x299c044808f0c6e) (w 0xf6c015c04103a6 0x206c51986a10756 0x341148641045e 0x20c688402d8006)) (q (w 0xb24533800f0112 0x74c11486410ba2 0x6c304802d001f 0x340e08007000a) (w 0x1f7a002c7a30006 0xc00287a30016 0x1a640178560800b 0x74c117881b0022))) (q (q (w 0x3c01583aa8017 0x1a8400986090046 0x1904117881b1466 0x248c32287df031e) (w 0xc0e08229029e 0x2824005400d800a 0x63c04187df001a 0x140a78935134e)) (q (w 0xc0e089230c8a 0x98c509400b8f46 0x3604787bf002e 0x196c349826305d5) (w 0x9c1ba400f9ba6 0x316c1fb84890722 0x1b242ac80119786 0x46c08b8003148e)))))) (q (q (q (q (q (w 0x1f0449186450cbe 0x2c0038393001a 0x360e080030aae 0x2be4517820304b9) (w 0x47c007865e8027 0x7042ab80130f9a 0x1e8c001800b001a 0x2c8c42681188017)) (q (w 0x374140829f048e 0x71c69782f305de 0xbfc34f81c905f6 0x2c0e085571622) (w 0x62006c003000e 0x15440bd801504be 0x3e6e9867d01ae 0x1c430482830fca))) (q (q (w 0x1f7c047865b126a 0x343e081c10ba2 0x42006c0070006 0x460478bc30356) (w 0x248c36486450ab2 0xc038893501ae 0x1c12009c1c1092e 0x1f5c3f587cd1a5a)) (q (w 0x156400685d10026 0x6d40864013800e 0x15643b083b10022 0x35c49186c90c8a) (w 0x196c1438071126a 0x1c00180130382 0x17ec00e40118f82 0xbf45ec40138bfa)))) (q (q (q (w 0x934009820d038e 0x53c378893d0cb6 0x1cc49a892302da 0xc04787eb062a) (w 0x1f32009c7d70aaa 0x1f7c00982970216 0x1c00587c10fd6 0x3a009c011001a)) (q (w 0x1f8c3ee847b0506 0x374c047893500e2 0xb141b68000802f 0xa140bd801504be) (w 0x1f9423d85510506 0x24d406b80170fbe 0x1744172808f00e2 0x8a438f8dd30d52))) (q (q (w 0x2c00987c10006 0x60068011000e 0xa0410782ef0051 0x63c23d826d029e) (w 0x2c440e485830cfa 0x7c058400d8aae 0x160c006807500fa 0x374c0e08003000e)) (q (w 0x2c00089230c8a 0x1f9400787de801b 0x197c0c7847b0506 0x248c32286090006) (w 0x1682007c5d11ba6 0x9842f585630b76 0xed432d828104c6 0x64c0f3857706c2))))) (q (q (q (q (w 0x1d403e801f0162 0x1bfc0068007001e 0xc1148b450dfa 0x1faa006c1c10002) (w 0x1714025400f804a 0x155c51785770fd6 0x3c3e640118382 0xddc3b58776801f)) (q (w 0x3c21c87cd0ec2 0x28cc00887eb0aca 0x4003800d0006 0x1fac01e87d68023) (w 0x25408289628027 0xccc004803b02de 0x84427984e5029e 0xfa41f6821b031e))) (q (q (w 0x9f4477807506ba 0x35427080550e6a 0xad409d80130872 0x248c32280070006) (w 0x2c000800d0022 0xd644c440098382 0x10e413e8b19071a 0x7040048021001e)) (q (w 0x400580070022 0x1e6738001801a 0xffc08682590ec1 0xc3e28007034a) (w 0x1d40ee40038002 0x248c37285210a1a 0x2e3e280008013 0x1e8c08f819503a1)))) (q (q (q (w 0x1c000800307fe 0xf544bb400d8016 0x12ec21d886b00ce 0x127c05b8a9b0212) (w 0x6541b083790d2a 0x117c49186d90006 0x5f2007c00107fe 0x180c302849300ca)) (q (w 0x6541bc800f1536 0x3e000800301a6 0x207c1ac84330441 0x44159800e8023) (w 0x1c06981c10aae 0x1a400180210016 0x22006c00d0002 0x47c0a7869506c2))) (q (q (w 0x3400187a3000a 0xc0400083ff08be 0x14a002c00118e2 0xebc0028d6d0af2) (w 0x1a4519872d00d6 0x1d5a002c001001a 0xc1425d8a290a1e 0x248c37286d9032a)) (q (w 0x1400380fd07fe 0x2612002c0010006 0xe8c480845f076a 0x34c0e1825b0a1e) (w 0x10f40058061042a 0xffc0348195060e 0x180050002 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h32 h45 h55 h57 h59 h61 h62 h79 h92 h95 h96 h97 h109 h119 h123 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have good : Claims4 f s2500204 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z999 82),Z1989,Z3007⟩,⟨Z310,Z1182,(R u34 Z2137 34),Z3546⟩,⟨Z504,(R u92 Z1430 92),(R u45 Z2283 45),Z3791⟩,⟨Z722,Z1790,(R Z2673 u50 50),Z3952⟩⟩,⟨⟨(R u65 Z118 65),Z1051,Z2025,(R u127 Z3255 127)⟩,⟨(R Z347 u79 79),Z1227,(R (R Z2193 u47 47) u59 59),Z3614⟩,⟨Z541,Z1479,(R (R Z2379 u109 109) u126 126),Z3839⟩,⟨(R u32 (R u15 Z783 15) 32),(R u98 Z1826 98),(R (R Z2724 u55 55) u61 61),Z4048⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1087 18),Z2052,Z3333⟩,⟨Z399,Z1267,Z2227,Z3680⟩,⟨(R u92 Z597 92),(R u32 Z1512 32),Z2472,Z3883⟩,⟨(R u82 Z906 82),(R Z1875 u33 33),Z2782,(R (R Z4113 u62 62) u126 126)⟩⟩,⟨⟨Z275,Z1132,(R u45 Z2077 45),Z3463⟩,⟨(R u65 Z440 65),(R u82 Z1331 82),Z2254,Z3735⟩,⟨(R u45 Z637 45),Z1746,(R (R Z2616 u55 55) u59 59),(R (R Z3917 u62 62) u126 126)⟩,⟨Z960,(R u98 Z1938 98),Z2898,Z4158⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u92 (R u82 Z1010 82) 92),Z2002,Z3071⟩,⟨(R u15 Z317 15),(R u32 Z1191 32),(R u98 Z2152 98),Z3561⟩,⟨Z512,(R (R u92 Z1442 92) u96 96),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3803⟩,⟨(R u15 Z729 15),(R Z1794 u97 97),Z2681,Z3959⟩⟩,⟨⟨(R u65 Z128 65),Z1058,Z2033,(R u63 (R u32 Z3271 32) 63)⟩,⟨(R Z352 u79 79),(R Z1233 u96 96),Z2198,Z3619⟩,⟨Z548,Z1491,(R u127 Z2425 127),Z3849⟩,⟨(R u32 (R u15 Z787 15) 32),(R u98 Z1836 98),Z2735,Z4056⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1107 82),Z2056,Z3341⟩,⟨Z403,Z1288,Z2231,Z3686⟩,⟨(R u92 Z610 92),(R (R Z1548 u96 96) u126 126),(R Z2485 u128 128),Z3895⟩,⟨Z917,(R (R Z1900 u97 97) u109 109),(R (R Z2800 u114 114) u126 126),Z4120⟩⟩,⟨⟨Z287,(R (R Z1153 u31 31) u55 55),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3488⟩,⟨(R u65 Z447 65),(R (R (R Z1364 u28 28) u31 31) u59 59),Z2258,Z3742⟩,⟨(R (R Z670 u79 79) u109 109),Z1763,Z2630,Z3928⟩,⟨(R Z964 u81 81),(R u98 Z1948 98),(R (R Z2907 u119 119) u128 128),(R (R Z4164 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1025,(R Z2009 u119 119),(R (R Z3096 u28 28) u59 59)⟩,⟨Z323,(R u32 Z1202 32),(R u98 Z2161 98),Z3578⟩,⟨(R u15 Z518 15),Z1447,(R u45 Z2330 45),Z3817⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u34 Z1800 34),(R Z2695 u114 114),(R (R Z4033 u62 62) u126 126)⟩⟩,⟨⟨Z172,Z1069,Z2041,Z3317⟩,⟨Z384,(R u57 Z1239 57),(R Z2217 u123 123),Z3635⟩,⟨(R Z560 u79 79),(R Z1496 u95 95),Z2448,Z3861⟩,⟨Z816,(R u98 Z1841 98),(R Z2747 u119 119),Z4063⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1114 82),Z2060,Z3417⟩,⟨(R u1 Z408 1),(R u18 Z1306 18),Z2236,Z3716⟩,⟨(R u15 Z621 15),(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u57 Z2499 57),Z3902⟩,⟨Z934,(R u34 Z1911 34),Z2859,Z4136⟩⟩,⟨⟨(R Z296 u66 66),Z1158,Z2117,Z3496⟩,⟨Z455,(R u92 Z1370 92),Z2265,Z3762⟩,⟨Z701,(R Z1768 u33 33),(R Z2643 u119 119),Z3935⟩,⟨(R Z969 u81 81),Z1962,(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z969 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1039,Z2016,(R (R Z3118 u123 123) u128 128)⟩,⟨Z333,Z1214,Z2174,Z3596⟩,⟨(R u15 Z525 15),(R (R Z1470 u31 31) u61 61),Z2368,Z3830⟩,⟨(R u15 Z779 15),(R u34 Z1811 34),Z2700,Z4041⟩⟩,⟨⟨(R Z190 u66 66),Z1076,Z2045,Z3323⟩,⟨Z392,(R u57 Z1251 57),(R Z2222 u123 123),Z3642⟩,⟨Z569,Z1500,Z2463,Z3875⟩,⟨(R (R Z826 u79 79) u96 96),(R u45 Z1860 45),(R Z2752 u119 119),Z4108⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1121 82),(R u57 Z2067 57),Z3456⟩,⟨(R u1 Z420 1),(R u82 Z1323 82),Z2247,Z3722⟩,⟨(R u45 (R u15 Z631 15) 45),(R u98 Z1735 98),Z2594,Z3912⟩,⟨Z948,(R u34 Z1922 34),(R Z2881 u55 55),Z4153⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z1177 u95 95) u119 119),(R u34 Z2131 34),Z3536⟩,⟨Z489,(R u92 Z1423 92),Z2269,Z3773⟩,⟨Z718,Z1778,Z2652,Z3944⟩,⟨(R u18 Z982 18),(R (R Z1983 u47 47) u55 55),Z2965,(R u18 Z982 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1000 82),Z1991,(R (R (R Z3012 u114 114) u121 121) u126 126)⟩,⟨(R u15 Z314 15),(R u32 Z1184 32),(R u98 Z2145 98),Z3553⟩,⟨(R Z506 u66 66),(R u92 Z1436 92),(R u45 Z2285 45),Z3793⟩,⟨Z723,Z1791,Z2678,Z3955⟩⟩,⟨⟨(R u65 Z125 65),Z1052,Z2028,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨(R Z348 u79 79),(R Z1229 u96 96),(R (R Z2195 u47 47) u59 59),Z3616⟩,⟨Z542,Z1480,(R (R Z2380 u109 109) u126 126),Z3840⟩,⟨(R u15 Z784 15),(R u98 Z1827 98),(R (R Z2726 u55 55) u61 61),(R (R Z4049 u62 62) u126 126)⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1089 18),Z2053,Z3335⟩,⟨Z400,Z1273,Z2228,Z3682⟩,⟨(R u92 Z603 92),(R Z1525 u62 62),Z2476,Z3884⟩,⟨(R u82 Z907 82),Z1881,Z2783,Z4115⟩⟩,⟨⟨Z276,Z1135,(R u57 Z2080 57),Z3464⟩,⟨(R u65 Z441 65),(R u82 Z1332 82),Z2255,Z3737⟩,⟨Z650,Z1751,(R (R Z2619 u55 55) u59 59),Z3918⟩,⟨Z961,(R u98 Z1942 98),Z2901,Z4160⟩⟩⟩,⟨⟨⟨Z88,(R u92 (R u82 Z1011 82) 92),(R Z2005 u119 119),(R Z3092 u59 59)⟩,⟨(R u15 Z318 15),(R u32 Z1197 32),(R u98 Z2154 98),Z3572⟩,⟨(R u15 Z513 15),(R (R u92 Z1443 92) u96 96),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3806⟩,⟨(R u15 Z735 15),(R Z1795 u97 97),Z2682,(R (R Z3960 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z129 65),Z1063,Z2034,(R u63 Z3272 63)⟩,⟨Z353,(R Z1234 u96 96),Z2200,Z3620⟩,⟨Z554,Z1493,(R (R Z2430 u79 79) u109 109),Z3854⟩,⟨(R u32 Z789 32),(R u98 Z1837 98),Z2736,Z4059⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1108 82),Z2057,Z3382⟩,⟨Z404,(R u18 Z1293 18),Z2232,Z3688⟩,⟨(R u92 Z611 92),(R (R Z1552 u96 96) u126 126),(R Z2486 u128 128),Z3896⟩,⟨Z922,(R (R Z1903 u97 97) u109 109),(R (R Z2801 u114 114) u126 126),Z4122⟩⟩,⟨⟨Z288,(R (R Z1154 u31 31) u55 55),(R (R Z2112 u97 97) u109 109),Z3489⟩,⟨(R u65 Z449 65),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2259,Z3745⟩,⟨Z671,Z1764,Z2636,Z3929⟩,⟨(R Z965 u81 81),(R u98 Z1949 98),(R (R Z2909 u119 119) u128 128),(R (R Z4167 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1027,(R Z2010 u119 119),(R u92 Z3112 92)⟩,⟨Z329,Z1205,(R u98 Z2163 98),Z3579⟩,⟨(R u15 Z519 15),Z1452,(R u45 Z2331 45),Z3823⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 Z1801 34),(R Z2696 u114 114),Z4034⟩⟩,⟨⟨Z174,(R Z1070 u81 81),Z2042,Z3318⟩,⟨Z386,(R u57 Z1245 57),(R Z2219 u123 123),Z3637⟩,⟨(R Z561 u79 79),(R Z1497 u95 95),(R Z2458 u47 47),Z3863⟩,⟨Z818,Z1850,(R Z2748 u119 119),(R (R Z4064 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1115 82),Z2063,Z3432⟩,⟨(R u1 Z411 1),(R u92 (R u82 Z1316 82) 92),Z2240,Z3718⟩,⟨(R u45 (R u15 Z622 15) 45),(R u32 (R Z1630 u31 31) 32),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3906⟩,⟨Z935,(R u34 Z1916 34),Z2872,Z4137⟩⟩,⟨⟨(R Z298 u66 66),Z1161,(R u34 Z2119 34),Z3498⟩,⟨(R Z484 u2 2),(R u92 Z1375 92),Z2266,Z3763⟩,⟨Z702,(R Z1769 u33 33),(R (R Z2645 u119 119) u123 123),Z3936⟩,⟨Z970,Z1971,(R (R (R u57 Z2934 57) u59 59) u61 61),Z970⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1044 u17 17),Z2019,(R u127 Z3165 127)⟩,⟨Z336,Z1215,Z2179,Z3598⟩,⟨(R u15 Z529 15),(R (R Z1471 u31 31) u61 61),Z2370,Z3832⟩,⟨(R u32 (R u15 Z780 15) 32),(R u34 Z1812 34),Z2707,Z4044⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1077 18),Z2046,Z3325⟩,⟨Z394,(R u57 Z1254 57),Z2223,Z3644⟩,⟨Z572,(R u32 Z1501 32),Z2466,Z3880⟩,⟨(R (R Z827 u79 79) u96 96),(R u45 Z1866 45),Z2753,Z4109⟩⟩,⟨⟨(R u65 Z238 65),Z1126,(R u57 (R u45 Z2070 45) 57),Z3458⟩,⟨(R u1 Z421 1),(R u92 (R u82 Z1325 82) 92),Z2250,Z3724⟩,⟨(R u15 Z632 15),(R u98 Z1736 98),Z2598,Z3913⟩,⟨Z950,(R u98 Z1932 98),(R Z2883 u55 55),Z4154⟩⟩,⟨⟨Z307,(R (R Z1179 u95 95) u119 119),(R u34 Z2132 34),Z3540⟩,⟨Z491,(R u92 Z1424 92),Z2270,Z3774⟩,⟨Z719,Z1779,Z2655,Z3945⟩,⟨(R u18 Z983 18),(R (R Z1984 u47 47) u55 55),(R u57 Z2968 57),(R u18 Z983 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u92 (R u82 Z1007 82) 92),Z1993,(R (R (R Z3013 u114 114) u121 121) u126 126)⟩,⟨(R u15 Z315 15),(R u32 Z1187 32),(R u98 Z2148 98),Z3559⟩,⟨(R Z509 u66 66),(R u92 Z1440 92),(R u45 Z2294 45),Z3794⟩,⟨(R u15 Z725 15),Z1792,Z2679,Z3956⟩⟩,⟨⟨(R u65 Z126 65),Z1053,Z2029,(R u63 Z3269 63)⟩,⟨(R Z350 u79 79),(R Z1230 u96 96),(R (R Z2196 u47 47) u59 59),Z3617⟩,⟨Z546,Z1482,(R u127 Z2414 127),Z3841⟩,⟨(R u32 (R u15 Z785 15) 32),(R u98 Z1828 98),Z2731,Z4053⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1094 18),Z2054,Z3337⟩,⟨Z401,(R (R Z1285 u81 81) u121 121),Z2229,Z3683⟩,⟨(R u92 Z605 92),Z1532,(R Z2482 u128 128),Z3885⟩,⟨(R u82 Z910 82),Z1882,Z2789,Z4118⟩⟩,⟨⟨Z277,Z1141,(R u57 (R u45 Z2083 45) 57),Z3465⟩,⟨(R u65 Z443 65),Z1341,Z2256,Z3739⟩,⟨Z652,Z1752,(R (R Z2620 u55 55) u59 59),Z3923⟩,⟨Z962,(R u98 Z1943 98),Z2904,(R (R Z4161 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1012 82),(R Z2007 u119 119),(R (R Z3093 u28 28) u59 59)⟩,⟨Z319,(R u32 Z1199 32),(R u98 Z2157 98),Z3575⟩,⟨Z516,(R (R u92 Z1445 92) u96 96),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3810⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R Z1796 u97 97),Z2690,Z4017⟩⟩,⟨⟨(R u65 Z130 65),Z1064,Z2039,(R u63 (R u32 Z3273 32) 63)⟩,⟨Z363,Z1235,Z2205,Z3632⟩,⟨Z558,(R Z1494 u95 95),Z2435,Z3858⟩,⟨(R u32 Z796 32),(R u98 Z1838 98),Z2745,Z4060⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1109 82),Z2058,Z3385⟩,⟨Z405,(R u18 Z1297 18),Z2233,Z3690⟩,⟨Z613,(R u32 Z1620 32),(R Z2487 u128 128),Z3900⟩,⟨Z924,(R u34 Z1906 34),(R (R Z2804 u114 114) u126 126),(R (R Z4123 u62 62) u126 126)⟩⟩,⟨⟨Z289,(R (R Z1155 u31 31) u55 55),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3493⟩,⟨(R u65 Z450 65),(R (R Z1367 u31 31) u59 59),Z2261,Z3756⟩,⟨Z694,Z1765,(R (R Z2641 u119 119) u123 123),Z3931⟩,⟨(R Z966 u81 81),(R u98 Z1950 98),(R (R Z2910 u119 119) u128 128),(R Z966 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1037,Z2011,(R u92 Z3113 92)⟩,⟨Z330,Z1211,Z2166,Z3591⟩,⟨Z522,Z1455,(R u45 Z2333 45),Z3826⟩,⟨Z777,(R u34 Z1802 34),(R Z2697 u114 114),Z4038⟩⟩,⟨⟨Z185,(R Z1072 u81 81),Z2043,Z3319⟩,⟨Z387,Z1247,(R Z2220 u123 123),Z3639⟩,⟨(R Z563 u79 79),Z1498,(R Z2459 u47 47),Z3866⟩,⟨Z821,Z1852,(R Z2749 u119 119),Z4103⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1119 82),Z2064,Z3437⟩,⟨(R u1 Z414 1),(R u82 Z1319 82),Z2241,Z3719⟩,⟨(R u45 Z628 45),(R u32 (R (R Z1631 u28 28) u31 31) 32),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3907⟩,⟨Z936,(R u34 Z1917 34),Z2878,Z4139⟩⟩,⟨⟨Z300,Z1167,(R u34 Z2125 34),Z3521⟩,⟨Z486,Z1381,Z2267,Z3764⟩,⟨Z713,(R Z1770 u33 33),(R (R Z2646 u119 119) u123 123),Z3938⟩,⟨(R u18 Z971 18),(R (R Z1979 u47 47) u55 55),(R (R (R u57 Z2935 57) u59 59) u61 61),(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1046 u17 17),Z2020,(R (R (R Z3175 u109 109) u121 121) u126 126)⟩,⟨Z342,Z1218,Z2185,Z3602⟩,⟨(R u15 Z530 15),(R (R Z1473 u31 31) u61 61),(R (R Z2376 u109 109) u126 126),Z3835⟩,⟨(R u15 Z781 15),(R u34 Z1813 34),(R (R Z2721 u55 55) u61 61),Z4045⟩⟩,⟨⟨Z194,(R u18 Z1081 18),Z2047,Z3327⟩,⟨Z395,(R Z1256 u17 17),Z2224,Z3651⟩,⟨(R Z588 u28 28),(R u32 Z1502 32),Z2468,Z3881⟩,⟨(R (R Z828 u79 79) u96 96),(R u45 Z1867 45),(R (R Z2778 u50 50) u62 62),Z4110⟩⟩,⟨⟨(R u65 Z239 65),Z1129,(R u57 Z2074 57),Z3460⟩,⟨(R u1 Z423 1),(R u92 (R u82 Z1328 82) 92),Z2252,Z3726⟩,⟨(R u45 (R u15 Z633 15) 45),(R u98 Z1739 98),Z2610,Z3914⟩,⟨Z951,(R u98 Z1936 98),(R Z2884 u55 55),Z4156⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1180 u95 95) u119 119),(R u34 Z2134 34),Z3543⟩,⟨Z497,(R u92 Z1428 92),Z2273,Z3787⟩,⟨Z720,Z1780,Z2656,Z3949⟩,⟨(R u82 Z997 82),Z1986,(R u57 Z2969 57),(R u82 Z997 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1009 82),Z1999,(R (R (R Z3016 u114 114) u121 121) u126 126)⟩,⟨Z316,(R u32 Z1190 32),(R u98 Z2151 98),Z3560⟩,⟨(R Z511 u66 66),(R (R u92 Z1441 92) u96 96),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3800⟩,⟨(R u15 Z726 15),(R Z1793 u97 97),Z2680,Z3957⟩⟩,⟨⟨(R u65 Z127 65),Z1057,Z2031,(R u63 Z3270 63)⟩,⟨(R Z351 u79 79),(R Z1232 u96 96),Z2197,Z3618⟩,⟨Z547,Z1490,(R u127 Z2416 127),Z3847⟩,⟨(R u15 Z786 15),(R u98 Z1829 98),Z2733,Z4054⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1103 82),Z2055,Z3339⟩,⟨Z402,(R (R Z1286 u81 81) u121 121),Z2230,Z3684⟩,⟨(R u92 Z608 92),Z1534,(R Z2484 u128 128),Z3886⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1894,Z2795,Z4119⟩⟩,⟨⟨Z283,(R (R Z1151 u31 31) u55 55),Z2094,Z3467⟩,⟨(R u65 Z446 65),(R (R (R Z1363 u28 28) u31 31) u59 59),Z2257,Z3741⟩,⟨(R (R Z666 u79 79) u109 109),Z1754,Z2624,Z3924⟩,⟨Z963,(R u98 Z1944 98),(R (R Z2906 u119 119) u128 128),Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1023,(R Z2008 u119 119),(R (R Z3094 u28 28) u59 59)⟩,⟨(R u15 Z320 15),(R u32 Z1200 32),(R u98 Z2160 98),Z3577⟩,⟨(R u15 Z517 15),(R (R u92 Z1446 92) u96 96),Z2329,Z3813⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1799,Z2691,Z4030⟩⟩,⟨⟨Z139,Z1065,Z2040,(R u63 (R u32 Z3274 32) 63)⟩,⟨Z383,Z1236,Z2211,Z3633⟩,⟨(R Z559 u79 79),(R Z1495 u95 95),Z2446,Z3860⟩,⟨Z814,(R u98 Z1839 98),Z2746,Z4061⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1113 82),Z2059,Z3412⟩,⟨Z406,(R u18 Z1305 18),Z2235,Z3691⟩,⟨Z618,(R u32 (R (R Z1628 u28 28) u31 31) 32),Z2488,Z3901⟩,⟨Z926,(R u34 Z1910 34),(R (R Z2805 u114 114) u126 126),Z4135⟩⟩,⟨⟨Z293,Z1156,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3495⟩,⟨(R u65 Z452 65),(R u92 Z1369 92),Z2262,Z3758⟩,⟨Z695,Z1766,(R (R Z2642 u119 119) u123 123),Z3934⟩,⟨(R Z967 u81 81),Z1958,(R u57 Z2922 57),(R Z967 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1038,Z2013,(R u92 Z3117 92)⟩,⟨Z332,Z1212,Z2170,Z3595⟩,⟨(R u15 Z524 15),Z1464,(R Z2355 u62 62),Z3829⟩,⟨(R u15 Z778 15),(R u34 Z1810 34),(R Z2699 u114 114),Z4039⟩⟩,⟨⟨(R Z188 u66 66),(R Z1074 u81 81),Z2044,Z3321⟩,⟨Z388,(R u57 Z1248 57),(R Z2221 u123 123),Z3641⟩,⟨(R Z564 u79 79),(R Z1499 u95 95),(R Z2460 u47 47),Z3868⟩,⟨(R (R Z824 u79 79) u96 96),(R u45 Z1854 45),(R Z2750 u119 119),Z4105⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1120 82),(R u45 Z2065 45),Z3439⟩,⟨(R u1 Z417 1),(R u82 Z1322 82),Z2242,Z3721⟩,⟨(R u15 Z630 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3909⟩,⟨(R Z940 u17 17),(R u34 Z1918 34),(R Z2880 u55 55),(R (R Z4140 u62 62) u126 126)⟩⟩,⟨⟨(R u15 Z302 15),(R Z1176 u95 95),(R u34 Z2128 34),Z3524⟩,⟨Z488,(R (R Z1393 u95 95) u123 123),Z2268,Z3765⟩,⟨Z715,Z1777,Z2647,(R (R Z3939 u62 62) u126 126)⟩,⟨(R u18 Z974 18),(R (R Z1982 u47 47) u55 55),(R (R (R u57 Z2938 57) u59 59) u61 61),(R u18 Z974 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1048 u17 17),Z2021,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z345,Z1224,(R (R Z2191 u47 47) u59 59),Z3613⟩,⟨(R u15 Z531 15),Z1478,(R (R Z2378 u109 109) u126 126),Z3837⟩,⟨(R u15 Z782 15),(R u34 Z1815 34),(R (R Z2722 u55 55) u61 61),Z4046⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1083 18),Z2051,Z3328⟩,⟨Z398,Z1262,Z2226,Z3670⟩,⟨(R Z590 u28 28),(R u32 Z1503 32),Z2470,Z3882⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u45 Z1872 45),(R (R Z2779 u50 50) u62 62),Z4112⟩⟩,⟨⟨Z244,Z1130,(R u57 (R u45 Z2076 45) 57),Z3462⟩,⟨(R u65 Z437 65),(R u92 (R u82 Z1329 82) 92),Z2253,Z3733⟩,⟨(R u45 (R u15 Z634 15) 45),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2615 u55 55) u59 59),Z3916⟩,⟨Z952,(R u98 Z1937 98),Z2897,(R (R Z4157 u62 62) u126 126)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1181 u95 95) u119 119),(R u34 Z2135 34),Z3545⟩,⟨Z498,(R u92 Z1429 92),(R u45 Z2281 45),Z3789⟩,⟨Z721,Z1789,(R Z2670 u50 50),Z3950⟩,⟨(R u92 (R u82 Z998 82) 92),Z1988,(R (R Z2991 u50 50) u62 62),(R u92 (R u82 Z998 82) 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
