import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s2517968 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 113261912113206) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637815465) (lf 5839151123) (lf 1056863)) (node (lf 25840603750411) (lf 11289650596080848748562) (lf 123709622509721) (lf 3309875)) (node (lf 30238247673863) (lf 68723570810909) (lf 128658163130530) (lf 3457387)) (node (lf 10671546511) (lf 12175328511995280900106) (lf 15906513073) (lf 126454038577176))) (node (node (node (lf 11208302727) (lf 117661569302606) (lf 11208302727) (lf 11208302727)) (lf 1417261) (lf 16443449557) (lf 3326211)) (node (lf 96217938911367) (lf 12416622741) (lf 14161633435) (lf 3227973)) (node (lf 100615985488019) (lf 1876169) (lf 1612345298024710182) (lf 3375481)) (node (lf 319523) (lf 7315628109) (lf 8121131061) (lf 128653330300956))) (node (node (node (lf 900812294652502150) (lf 15369764960) (lf 900812294652502150) (lf 900812294652502150)) (lf 11142112670088899674126) (lf 12617996333166656897046) (lf 3375385)) (node (lf 14026940559) (lf 12416639143) (lf 16980353237) (lf 3490127)) (node (lf 7969822186296669536392) (lf 113812943986823) (lf 16712016041) (lf 3441023)) (node (lf 1482925) (lf 12322848423588720623630) (lf 1892535) (lf 138549069316126))) (node (node (node (lf 13624500363) (lf 138554169589866) (lf 13624500363) (lf 13624500363)) (lf 11879702701) (lf 53332287348809) (lf 3260709)) (node (lf 14161240211) (lf 12416639145) (lf 1843297) (lf 3490145)) (node (lf 1269907) (lf 7047159881) (lf 129207784521898) (lf 126453501706256)) (node (lf 6715398561535624495238) (lf 53331750412305) (lf 136905641238745) (lf 16643981347)))) (node (node (node (node (lf 1204363) (lf 15369420854) (lf 1204363) (lf 1204363)) (lf 25841543503883) (lf 14430134419) (lf 8658067577)) (node (lf 43433863667727) (lf 819754100241744018) (lf 123709622493337) (lf 3473719)) (node (lf 47830836371475) (lf 4228309023) (lf 958565) (lf 3309933)) (node (lf 10671562897) (lf 15772278987) (lf 15839396016) (lf 86871887822876))) (node (node (node (lf 13355835527) (lf 126457662455886) (lf 13355835527) (lf 13355835527)) (lf 7315267629) (lf 9003002018649834406036) (lf 3482023)) (node (lf 6420178585566483398790) (lf 1499191) (lf 14765605018) (lf 3162439)) (node (lf 118209782210711) (lf 125358554317000) (lf 128108608413863) (lf 3506553)) (node (lf 1368227) (lf 15906480331) (lf 139104933028053) (lf 10940039198))) (node (node (node (lf 2885804043) (lf 138553498501216) (lf 2885804043) (lf 2885804043)) (lf 97318524510351) (lf 14564384979) (lf 3277083)) (node (lf 1812127763) (lf 1515577) (lf 139103322218709) (lf 3342675)) (node (lf 1270031589404983306) (lf 118211393151111) (lf 59930565173291) (lf 3277185)) (node (lf 1368103) (lf 114912858300559) (lf 66528306077785) (lf 12215148598))) (node (node (lf 918828891648401546) (lf 1450159) (lf 48934106505241) (lf 3309863)) (node (lf 29139004497941) (lf 12416622745) (lf 12987084341976450695256) (lf 3359079)) (node (lf 14832345243) (lf 13490512009) (lf 59930564993069) (lf 85772107743256)) (node (lf 1384489) (lf 123709085573321) (lf 70926889558077) (lf 100067235512366)))) (node (node (node (node (lf 1105927) (lf 138550679928886) (lf 1105927) (lf 1105927)) (lf 10994736873683535806474) (lf 6241820755) (lf 3162371)) (node (lf 96216999387271) (lf 3557187605) (lf 136904298930329) (lf 3211577)) (node (lf 84023517438318590189256710) (lf 1507504) (lf 2007269) (lf 3359091)) (node (lf 1843359) (lf 1053955576194228362) (lf 6644457523) (lf 100066027552796))) (node (node (node (lf 7305658333200028598407) (lf 123159664394326) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218155) (lf 48934106587159) (lf 3326217)) (node (lf 7600842271574581174406) (lf 30239992635415) (lf 68725987057749) (lf 3342663)) (node (lf 7896026205551489900678) (lf 56630687948871) (lf 66527500755017) (lf 3375485)) (node (lf 368681) (lf 15906611405) (lf 1135043461982748884) (lf 113260301500446))) (node (node (node (lf 5033517067) (lf 16643981413) (lf 5033517067) (lf 5033517067)) (lf 96768768688294) (lf 118211661586583) (lf 3408159)) (node (lf 5570256915) (lf 66524279136297) (lf 9298167940976408625308) (lf 3473751)) (node (lf 10537361547) (lf 1035941177416278150) (lf 1630361895557480490) (lf 9663963152)) (node (lf 30239724199943) (lf 936862535504150670) (lf 13872528070710125199416) (lf 14362632278))) (node (node (lf 25839664226315) (lf 11879653521) (lf 66526426865689) (lf 3309867)) (node (lf 954862087519248530) (lf 16711622809) (lf 15101305049) (lf 3539303)) (node (lf 17044242358287) (lf 15638143177) (lf 15906726093) (lf 95667712540696)) (node (lf 7046832169) (lf 15101206733) (lf 14020102025498824900668) (lf 123156980039726)))) (node (node (node (node (lf 4764852231) (lf 15435874371) (lf 4764852231) (lf 4764852231)) (lf 11745452171) (lf 14832804051) (lf 3227907)) (node (lf 113811198713999) (lf 7852171285) (lf 9150562459341049888920) (lf 3350935)) (node (lf 100615985504407) (lf 811075) (lf 57731273252903) (lf 3506547)) (node (lf 1253521) (lf 7315497035) (lf 203416228479026) (lf 123155772080156))) (node (node (node (lf 9740205152083657170950) (lf 128657222615126) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 26941189316623) (lf 52232641470487) (lf 3424531)) (node (lf 10035244958226898321416) (lf 11437260579116744491030) (lf 15101305045) (lf 3359055)) (node (lf 48929945346057) (lf 98530627489893313900199942) (lf 16712016103) (lf 3539325)) (node (lf 1482915) (lf 44535523139599) (lf 2040039) (lf 15369224222))) (node (node (node (lf 11476787339) (lf 128658296356966) (lf 11476787339) (lf 11476787339)) (lf 1450033) (lf 1777753) (lf 3522847)) (node (lf 10403111059) (lf 11511025036863824265240) (lf 6376054863) (lf 3318163)) (node (lf 10671579283) (lf 5973286983) (lf 129758144512202) (lf 113259361976336)) (node (lf 96218610196615) (lf 1712209) (lf 16712114409) (lf 15435874339))) (node (node (lf 43431850270727) (lf 1466419) (lf 123709622509781) (lf 3457327)) (node (lf 47830433718291) (lf 1458346) (lf 1859683) (lf 3342697)) (node (lf 10551960982613777399822) (lf 58829174317131) (lf 16980484269) (lf 117657945423896)) (node (lf 12416524455) (lf 8265082710607389065360) (lf 139104597410012) (lf 128654538260526))))) (node (node (node (node (node (lf 1138823) (lf 117659958689846) (lf 1138823) (lf 1138823)) (lf 15637881001) (lf 12470386349580669698066) (lf 1056831)) (node (lf 43432789794827) (lf 12282405043) (lf 136903762043081) (lf 3359031)) (node (lf 47830433718279) (lf 68723570745373) (lf 827491) (lf 3539307)) (node (lf 87421577519247) (lf 13893214411) (lf 15638077617) (lf 128653061865496))) (node (node (node (lf 13355786375) (lf 123159127523406) (lf 13355786375) (lf 13355786375)) (lf 3288703019) (lf 14564368533) (lf 3350935)) (node (lf 113810124955783) (lf 16443187381) (lf 14765670602) (lf 3260741)) (node (lf 118208171532435) (lf 1745101) (lf 15638257891) (lf 3408249)) (node (lf 352291) (lf 100344827939109294114947084) (lf 8389566549) (lf 136349911810076))) (node (node (node (lf 900812294652559497) (lf 126458870415456) (lf 900812294652559497) (lf 900812294652559497)) (lf 11142112670088899641358) (lf 12617996333166656798742) (lf 3424537)) (node (lf 7674638247921714299016) (lf 12416639127) (lf 14832803997) (lf 3539279)) (node (lf 1269787) (lf 118210990497927) (lf 15638012073) (lf 3473791)) (node (lf 1876141) (lf 12322848423588720590862) (lf 1761463) (lf 11677319203))) (node (node (node (lf 15944059559947) (lf 138555109113976) (lf 15944059559947) (lf 15944059559947)) (lf 11879702697) (lf 66526963769431) (lf 3309861)) (node (lf 14161436819) (lf 12416639129) (lf 53332690051161) (lf 3514795)) (node (lf 1269899) (lf 14027399367) (lf 1941613) (lf 128652524994576)) (node (lf 8486322024707362447522) (lf 53331750395921) (lf 1121530463204868280) (lf 16644333688)))) (node (node (node (node (lf 1335435) (lf 126456051843126) (lf 1335435) (lf 1335435)) (lf 58827026571307) (lf 117661972979858) (lf 8658067553)) (node (lf 96216999387275) (lf 1482805) (lf 136903762026649) (lf 3506487)) (node (lf 30238650327047) (lf 4228243487) (lf 1876195) (lf 3342701)) (node (lf 1302681) (lf 13893197963) (lf 15570960560) (lf 10469269532))) (node (node (node (lf 11208417415) (lf 128656685744206) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 1761367) (lf 3514795)) (node (lf 7600770206283894702214) (lf 31339772796967) (lf 120960373571738) (lf 3211591)) (node (lf 6715326495144419672198) (lf 1630279) (lf 15504007367) (lf 3539321)) (node (lf 1400995) (lf 13758980237) (lf 139104933028021) (lf 95668115193886))) (node (node (node (lf 5033287691) (lf 15435874405) (lf 5033287691) (lf 5033287691)) (lf 97318524477583) (lf 14564384967) (lf 3391773)) (node (lf 3422740499) (lf 31339772813337) (lf 139103322218701) (lf 3359063)) (node (lf 10671595675) (lf 127007486173319) (lf 1630362445917470794) (lf 83572547584016)) (node (lf 30239724216359) (lf 114912858267791) (lf 66528305946681) (lf 13825064995))) (node (node (lf 918828892453707914) (lf 11879702673) (lf 66526426882073) (lf 3162411)) (node (lf 46731190542357) (lf 16711622837) (lf 12987084341976450695248) (lf 3408231)) (node (lf 14832345237) (lf 14564335817) (lf 13429720636300764741676) (lf 86871619387416)) (node (lf 3825541159) (lf 14027448521) (lf 68727329366109) (lf 11677491246)))) (node (node (node (node (lf 4764803079) (lf 13825065027) (lf 4764803079) (lf 4764803079)) (lf 11745468587) (lf 5704933397) (lf 3187075)) (node (lf 113809185431687) (lf 7852171315) (lf 136903761928345) (lf 3326265)) (node (lf 87421443301523) (lf 581699) (lf 1892455) (lf 3391859)) (node (lf 1286297) (lf 1679437) (lf 203417436569682) (lf 10469531676))) (node (node (node (lf 13745036271623) (lf 14362124374) (lf 13745036271623) (lf 13745036271623)) (lf 15906250925) (lf 52232775720983) (lf 3391755)) (node (lf 1187857) (lf 11437260579666835947558) (lf 68725987057741) (lf 3244363)) (node (lf 7896026205551422750854) (lf 47834057990151) (lf 66527500754985) (lf 3391869)) (node (lf 434221) (lf 15906480269) (lf 1135043461982748852) (lf 117658348077086))) (node (node (node (lf 80396297311661228071944203) (lf 16644874360) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 96768768688270) (lf 14430134423) (lf 3440927)) (node (lf 5570453523) (lf 66524279136281) (lf 6510338135) (lf 3490135)) (node (lf 10537361547) (lf 1035945575462789254) (lf 130307900334251) (lf 95667175669776)) (node (lf 56628540203047) (lf 114363102478478) (lf 13872528070710125068344) (lf 15033172003))) (node (node (lf 43431850270731) (lf 1450153) (lf 66526963769417) (lf 3359023)) (node (lf 1237015) (lf 9150418326558640242840) (lf 15101305041) (lf 3178857)) (node (lf 10551816850382935736334) (lf 15638012041) (lf 15906726061) (lf 100065759117336)) (node (lf 7046897705) (lf 15101206729) (lf 14020102025498824769596) (lf 11677769774)))) (node (node (node (node (lf 4764917767) (lf 15704342595) (lf 4764917767) (lf 4764917767)) (lf 15772016811) (lf 16443416787) (lf 3260675)) (node (lf 96217938911371) (lf 12416622771) (lf 14832787659) (lf 3547567)) (node (lf 118208171548823) (lf 11953940565911115726914) (lf 1612345848116297798) (lf 3539315)) (node (lf 1843353) (lf 5167996941) (lf 2007157) (lf 10469810204))) (node (node (node (lf 110510650499207) (lf 136353804124246) (lf 110510650499207) (lf 110510650499207)) (lf 25841409253391) (lf 47834326425623) (lf 3178773)) (node (lf 10035389073414974177288) (lf 101717107957927) (lf 15101305037) (lf 3408207)) (node (lf 10330573028832560988180) (lf 98531217785703672605851654) (lf 15638257865) (lf 3359103)) (node (lf 1417385) (lf 44535523106831) (lf 2040023) (lf 126454441230366))) (node (node (node (lf 13624270987) (lf 136354877866086) (lf 13624270987) (lf 13624270987)) (lf 26941189365777) (lf 53332287348821) (lf 3178789)) (node (lf 12013723795) (lf 11511308765289616048152) (lf 6376054815) (lf 3375457)) (node (lf 10671579275) (lf 7047028807) (lf 129758144512170) (lf 117657408552976)) (node (lf 127005338443943) (lf 53331750412365) (lf 16712114361) (lf 15436374118))) (node (node (lf 25840603766799) (lf 3691421747) (lf 119311441764505) (lf 3506479)) (node (lf 17044108140551) (lf 1458330) (lf 7181492323) (lf 3359083)) (node (lf 10551960982613777367054) (lf 43435877294091) (lf 9298226494919463764140) (lf 123155503644696)) (node (lf 11342766217) (lf 1728595) (lf 16980541676) (lf 136351119769646))))) (node (node (node (node (node (lf 1204359) (lf 123157516910646) (lf 1204359) (lf 1204359)) (lf 15637749897) (lf 14430150867) (lf 778303)) (node (lf 25840603750407) (lf 12148170899) (lf 119311441666201) (lf 3408183)) (node (lf 47832447000599) (lf 1423205656064065580) (lf 860261) (lf 3178861)) (node (lf 87421510402190) (lf 129206509478091) (lf 15839592656) (lf 136349643374616))) (node (node (node (lf 10134610055) (lf 13825253454) (lf 10134610055) (lf 10134610055)) (lf 4094009387) (lf 16443482325) (lf 3416479)) (node (lf 113811198697607) (lf 16443154581) (lf 120960373571738) (lf 3293509)) (node (lf 100615985488007) (lf 1876173) (lf 15638257863) (lf 3424633)) (node (lf 417827) (lf 14027432139) (lf 8389566517) (lf 138548935098396))) (node (node (node (lf 1138699) (lf 128657893703776) (lf 1138699) (lf 1138699)) (lf 11142112669538808283150) (lf 12617996332616565440534) (lf 3490073)) (node (lf 1204243) (lf 12282388631) (lf 16980353229) (lf 3162451)) (node (lf 17044376608787) (lf 127007083520135) (lf 9150634525732254580904) (lf 3506559)) (node (lf 1876149) (lf 12322848423038629232654) (lf 136354878636214) (lf 11678277678))) (node (node (lf 24740957921293) (lf 97318524493969) (lf 53332287348761) (lf 3326245)) (node (lf 7748434236364146507923) (lf 16711622839) (lf 53332690051153) (lf 3539297)) (node (lf 10478164998020038606868) (lf 14564270279) (lf 68726792478797) (lf 136349106503696)) (node (lf 8486285992611741450374) (lf 123709085573325) (lf 2072701) (lf 16912449571)))) (node (node (node (node (lf 1335443) (lf 128655075131446) (lf 1335443) (lf 1335443)) (lf 58827026554891) (lf 1744981) (lf 8658034785)) (node (lf 113809185431691) (lf 3825639475) (lf 136904298930377) (lf 3522871)) (node (lf 47830836371463) (lf 1432179319744348190) (lf 1908965) (lf 3285391)) (node (lf 15100797081) (lf 129206509461643) (lf 129757943038128) (lf 10940022812))) (node (node (node (lf 13355901063) (lf 136353267253326) (lf 13355901063) (lf 13355901063)) (lf 11879686315) (lf 52232775721043) (lf 3547567)) (node (lf 7600842263877932630150) (lf 31339772796951) (lf 14094516378) (lf 3260743)) (node (lf 7896026205551489900690) (lf 47834058006599) (lf 1044962122311188646) (lf 3187075)) (node (lf 1466531) (lf 14832771277) (lf 136905641074869) (lf 100066161770526))) (node (node (node (lf 2885902347) (lf 15436914790) (lf 2885902347) (lf 2885902347)) (lf 96218744414351) (lf 14564384919) (lf 3522845)) (node (lf 5570224147) (lf 66524279136309) (lf 139103053717661) (lf 3408215)) (node (lf 10537361555) (lf 1035945575865450695) (lf 1630362445917470762) (lf 85771570872336)) (node (lf 56628003282983) (lf 113813078204559) (lf 66527500640313) (lf 13825761358))) (node (node (lf 1171471) (lf 1450157) (lf 66526963769429) (lf 3244331)) (node (lf 10182981059645553156114) (lf 12416524441) (lf 12987084341976450662480) (lf 3424615)) (node (lf 990878240020267148) (lf 15638077641) (lf 13429788191944442740780) (lf 10200834072)) (node (lf 2751782921) (lf 15101206735) (lf 68727329366077) (lf 113261375242286)))) (node (node (node (node (lf 1543626759) (lf 14362001475) (lf 1543626759) (lf 1543626759)) (lf 11611234443) (lf 6241853525) (lf 3195139)) (node (lf 96217938927759) (lf 4094107701) (lf 9150593986187843240136) (lf 3244349)) (node (lf 118207768879251) (lf 614467) (lf 57731273482311) (lf 3424627)) (node (lf 1286289) (lf 5436448843) (lf 203417436569650) (lf 113260167282716))) (node (node (node (lf 22541666230281) (lf 15369683030) (lf 22541666230281) (lf 22541666230281)) (lf 15906218125) (lf 48934106488855) (lf 3375377)) (node (lf 44533509398541) (lf 11437260579666835947542) (lf 68725987057693) (lf 3342667)) (node (lf 1253401) (lf 56630151012359) (lf 13282128667113555558440) (lf 3416479)) (node (lf 10773348927599370633250) (lf 1695823) (lf 1117027413064843444) (lf 123155906297886))) (node (node (node (lf 13624254603) (lf 16912449637) (lf 13624254603) (lf 13624254603)) (lf 96768768655502) (lf 14430036119) (lf 3473695)) (node (lf 82814444134824463330082835) (lf 66524279119897) (lf 6510338127) (lf 3539287)) (node (lf 1286299) (lf 1646665) (lf 130307900137643) (lf 100065222246416)) (node (lf 56628003266567) (lf 114363102445710) (lf 13872496542763149099064) (lf 15033720928))) (node (node (lf 17043571204103) (lf 11879653521) (lf 66526963769369) (lf 3408175)) (node (lf 17044108140563) (lf 12013887643) (lf 15101272273) (lf 3211625)) (node (lf 10551960965571011592206) (lf 8560262142083443769480) (lf 139104127639757) (lf 10201096216)) (node (lf 7046766601) (lf 14027399313) (lf 14020088509751603462204) (lf 15369355310)))) (node (node (node (node (lf 4765048839) (lf 16643981379) (lf 4765048839) (lf 4765048839)) (lf 15771984011) (lf 14295916693) (lf 3285391)) (node (lf 113810124955787) (lf 12148170901) (lf 14832787611) (lf 3178821)) (node (lf 100615582834823) (lf 1679561) (lf 1612345848116297766) (lf 3309941)) (node (lf 1843345) (lf 6241787981) (lf 8389599349) (lf 15369207836))) (node (node (node (lf 756688309946753158) (lf 138552827412566) (lf 756688309946753158) (lf 756688309946753158)) (lf 11142112670088899674150) (lf 52232641372183) (lf 3277077)) (node (lf 82209907429028706310520840) (lf 12416639155) (lf 16980386013) (lf 3440975)) (node (lf 10330573028832560988168) (lf 118211393167559) (lf 15638257833) (lf 3383707)) (node (lf 1482921) (lf 12322848423588720623686) (lf 2039991) (lf 128653464518686))) (node (node (node (lf 11476885643) (lf 138553901154406) (lf 11476885643) (lf 11476885643)) (lf 26941189333009) (lf 66526426882133) (lf 3195173)) (node (lf 14161207443) (lf 12416639157) (lf 6375989279) (lf 3408225)) (node (lf 10671579275) (lf 5973352521) (lf 1062978719843958954) (lf 123154966773776)) (node (lf 100617059360903) (lf 44535523155985) (lf 16712016089) (lf 15704342563))) (node (node (lf 43432789811215) (lf 3557187603) (lf 123709622509769) (lf 3522863)) (node (lf 30238650343447) (lf 1392794) (lf 106993846205060452603936802) (lf 3391851)) (node (lf 10671579287) (lf 58829040082955) (lf 15906709713) (lf 10201374744)) (node (lf 15637749927) (lf 5839167571) (lf 16980541660) (lf 138550143057966))))) (node (node (node (node (node (lf 1335431) (lf 12214640694) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 14295916691) (lf 210015311609918)) (node (lf 43432789794823) (lf 12282388627) (lf 136904298930389) (lf 3424567)) (node (lf 30238650327059) (lf 4228309039) (lf 893029) (lf 3244397)) (node (lf 1302685) (lf 15772262603) (lf 15839592624) (lf 138548666662936))) (node (node (node (lf 11208351879) (lf 15369617486) (lf 11208351879) (lf 11208351879)) (lf 7315234859) (lf 14832803989) (lf 3449251)) (node (lf 113811198828687) (lf 1098979476296319124) (lf 14765670554) (lf 3342661)) (node (lf 118208171532423) (lf 1876181) (lf 15638257831) (lf 3449251)) (node (lf 811043) (lf 14832738507) (lf 112434676557187076642734132) (lf 10603487262))) (node (node (node (lf 1812062219) (lf 136354475212896) (lf 1812062219) (lf 1812062219)) (lf 97318524510375) (lf 119311441748167) (lf 3522841)) (node (lf 1812111379) (lf 828762948696850582) (lf 16980353181) (lf 3277139)) (node (lf 17044376608779) (lf 127008023109831) (lf 1925227) (lf 3539327)) (node (lf 1026919682631073954) (lf 114912858300615) (lf 2039929) (lf 12214255651))) (node (node (lf 42333143965709) (lf 11879702697) (lf 66526426882121) (lf 3162407)) (node (lf 15944596496403) (lf 101717107875993) (lf 12986944728738600517712) (lf 3342691)) (node (lf 10478164998020038606860) (lf 15638012103) (lf 68726792478765) (lf 138548129792016)) (node (lf 8486322021408760414342) (lf 14027448525) (lf 70926889558109) (lf 16912769148)))) (node (node (node (node (lf 89070240874630) (lf 136351656640566) (lf 89070240874630) (lf 89070240874630)) (lf 10994466657705893576714) (lf 5973385299) (lf 1729453183732744288)) (node (lf 87420906365063) (lf 4094074931) (lf 123709622395033) (lf 3178809)) (node (lf 47832447049751) (lf 1515697) (lf 1941733) (lf 3482023)) (node (lf 1302673) (lf 15772246155) (lf 7852417075) (lf 95667980976156))) (node (node (node (lf 13356032135) (lf 138552290541646) (lf 13356032135) (lf 13356032135)) (lf 11611234445) (lf 48934106587207) (lf 3383707)) (node (lf 7600842271574581174410) (lf 31339772698647) (lf 1810525) (lf 3293511)) (node (lf 7896026202252887867526) (lf 56630687899719) (lf 1908841) (lf 3219847)) (node (lf 1859747) (lf 15906513101) (lf 139104664330421) (lf 10603749406))) (node (node (node (lf 5033385995) (lf 15704342629) (lf 5033385995) (lf 5033385995)) (lf 792729753094504590) (lf 14430134471) (lf 3359007)) (node (lf 3422773267) (lf 31339772715033) (lf 139103053652125) (lf 3424599)) (node (lf 10537361555) (lf 963883583378350214) (lf 1630362445917274154) (lf 86871082516496)) (node (lf 56628540153895) (lf 114363102478534) (lf 13872528070710125199448) (lf 14362001443))) (node (node (lf 17043571204107) (lf 11879686289) (lf 53332287332377) (lf 3260715)) (node (lf 954848893111279762) (lf 16711622825) (lf 12987084341976316444752) (lf 3457383)) (node (lf 1302559) (lf 14027399305) (lf 16980484331) (lf 10939990040)) (node (lf 7046766631) (lf 14027448465) (lf 14020102025498824900700) (lf 117659421818926)))) (node (node (node (node (lf 2617368583) (lf 15033172035) (lf 2617368583) (lf 2617368583)) (lf 15772000427) (lf 14564368595) (lf 3219847)) (node (lf 113810124972175) (lf 7852204085) (lf 9150593986187843240088) (lf 3162431)) (node (lf 87421443301511) (lf 680003) (lf 57731273482279) (lf 3473779)) (node (lf 1843357) (lf 6241755211) (lf 203417436438578) (lf 117658213859356))) (node (node (node (lf 40133852274697) (lf 126458199326806) (lf 40133852274697) (lf 40133852274697)) (lf 1433647) (lf 52232641470535) (lf 3490065)) (node (lf 44533509398537) (lf 11437260579666835849238) (lf 68725718491165) (lf 3391821)) (node (lf 31337759301641) (lf 56630687883271) (lf 13282196222757233557544) (lf 3441021)) (node (lf 1384611) (lf 44535523139655) (lf 1135041811574325428) (lf 10604027934))) (node (node (node (lf 10403045515) (lf 16913309820) (lf 10403045515) (lf 10403045515)) (lf 96218677297294) (lf 972895731106496662) (lf 3490079)) (node (lf 12013707411) (lf 66524279021593) (lf 6510338079) (lf 3293535)) (node (lf 10671579283) (lf 5436416071) (lf 129207851638955) (lf 9664225296)) (node (lf 88859811084653856798556166) (lf 113813011087502) (lf 13872528070709319761976) (lf 1876131))) (node (node (lf 25839664226311) (lf 1450129) (lf 66526426767385) (lf 3440943)) (node (lf 30238247673875) (lf 11946770586) (lf 123709823844560) (lf 3309929)) (node (lf 10551960982613777399830) (lf 1663051) (lf 16980484301) (lf 113259898847256)) (node (lf 11879653543) (lf 15101206673) (lf 139104664527069) (lf 126455514972206)))) (node (node (node (node (lf 9597689991) (lf 16912449603) (lf 9597689991) (lf 9597689991)) (lf 8633859947400709554314) (lf 14832836821) (lf 3293443)) (node (lf 113811198697611) (lf 16443154611) (lf 14832722075) (lf 3195205)) (node (lf 118207768879239) (lf 1745097) (lf 1612345848116068390) (lf 3252619)) (node (lf 1008893188419813520) (lf 7315529805) (lf 8121131093) (lf 126454307012636))) (node (node (node (lf 900812294115631238) (lf 15033213024) (lf 900812294115631238) (lf 900812294115631238)) (lf 11142049619144025096206) (lf 12617996333166656897094) (lf 3277079)) (node (lf 11879456911) (lf 101717107859607) (lf 15101304989) (lf 3457359)) (node (lf 10330573028832560971784) (lf 127007486189767) (lf 16712016073) (lf 3408255)) (node (lf 1876137) (lf 12322785372643846045710) (lf 1892567) (lf 136350046027806))) (node (node (node (lf 13624369291) (lf 136355146301546) (lf 13624369291) (lf 13624369291)) (lf 11879702701) (lf 48934106603545) (lf 3227941)) (node (lf 12013756563) (lf 101717107974297) (lf 12913153249393488019486) (lf 3440993)) (node (lf 1302683) (lf 7047094345) (lf 129758144315562) (lf 15369109520)) (node (lf 127005338427527) (lf 53331750412361) (lf 16712016057) (lf 15704809578))) (node (node (lf 43433863553039) (lf 3691405331) (lf 136904298930391) (lf 3277107)) (node (lf 47830836387863) (lf 11946770586) (lf 126459139874978) (lf 3441003)) (node (lf 10671579279) (lf 58829174300683) (lf 15906709681) (lf 15369175064)) (node (lf 12416589993) (lf 5704933395) (lf 16980476124) (lf 12214362166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ba2432c36b0651 0x1cf432748678e7a 0x21ae393867690d3 0x11d43c0486d8dda) (w 0x21c602c80a890df 0x21be42d886f1085 0xca2439c7270e49 0x1c9c36f4485890a)) (q (w 0x21de27688758e4a 0x21a436d48798ba6 0x18bc39d860690f7 0x21fe39e872090fb) (w 0x1b6c39dc73d0e75 0x220e27688818c0e 0x1484442c6290ddd 0x1cee39d8720910f))) (q (q (w 0x1a0a444c7210ba1 0xe24251487f90fe 0x223610d82f89117 0x223e012805b001d) (w 0xc2448c8750ba5 0x1962449c3c906de 0x1b8c31b48958c5a 0x225e10d82568c6f)) (q (w 0xbf244cc1d30479 0x1d14303489b840e 0x181c3168746913b 0x1c3c32a46598cb2) (w 0xcac1eb489f8cf2 0x228e19583d49143 0x612452c21b0f55 0x14a42a241298252)))) (q (q (q (w 0xf9c19448a786ce 0x5e2454c36306a2 0x3f40bd48ab913e 0x8c42fd48ad8612) (w 0x22c62b78584915f 0x71a459c56f0ab1 0x1cd436e48b585d2 0x1f4400748b78e66)) (q (w 0x1fa405388009173 0x22f637186e09177 0x1b0235fc70f0d7d 0x22fe33d86c18dc6) (w 0x13aa460c6270d0d 0x54c007487b90f6 0x1f9c007414f829e 0x230e3ea800e82a7))) (q (q (w 0x199418d86230d4d 0x231e1f48328918b 0x231a1a3c347079d 0x102400748c78976) (w 0x1d063a086069193 0x132e26584c90651 0x12a245ac2ed1169 0x1212465c4c50706)) (q (w 0x18a433c447b88f6 0x230c04e8822890b 0x208404e800e919b 0x233e46684d30fa2) (w 0x234626a84d91061 0x29c3f848cf919e 0x232425648d39046 0x208405387ee9193))))) (q (q (q (q (w 0xca246ac8d309a6 0x136c41e48d787ca 0x136c41048d98f82 0x13643d948db8f62) (w 0x3a46dc8db09ba 0x1a0a3ebc3290fae 0x21fc15b48dd8e7a 0x237e42388050ba6)) (q (w 0x195c15b862b0d15 0x143c28885f891c3 0x1b3e39386ce91c7 0x239e22188e58ca6) (w 0x1c84365c73d0d95 0x23ae460865291d3 0x3a476c0d90265 0x1c3c3a148ef8f92))) (q (q (w 0x90c33cc6070cf2 0x18b6316867c91e3 0x1af233ec6d50486 0x23ce1e184430d9e) (w 0x1b6a47ac4c50651 0x23e622188f78d96 0x195a47dc7350e65 0x29c0c246578c56)) (q (w 0x18ac37084ea91fb 0x1b8625c83288c57 0x5d247fc0a704a5 0x1f440e3490191ce) (w 0x1a7418d4903906a 0x6ac0d682f8920b 0x143c28885fa920f 0x241e48388b51213)))) (q (q (q (w 0x242e42b87e7038d 0x243617482ed120e 0x188e0da86230cc9 0x199631287130b2d) (w 0x1ed2487c0dd094d 0xbe2488c4db09a6 0x612489c311045a 0x26c3f6491582be)) (q (w 0x86c1284917813a 0x56c04d81849233 0x247636784429237 0x3a48fc2690621) (w 0x224427749218716 0x1ae639e86b89123 0x24961e189238db6 0x1f02493c3f30995))) (q (q (w 0x23ac0b949298c12 0x1ee449387c09257 0x24b61f6882e924f 0xf0c497c6bf0ca9) (w 0x182c30488469263 0x1ed430687be9267 0x2014306880e926b 0x21ae4358686926f)) (q (w 0x1eac3f6893102f5 0x1eac26d87ee9263 0xf3c02d80a89273 0x136c41a493b87aa) (w 0x239c0bd493d8f72 0x24fe3d587ef11cf 0x23ce3d988f30f61 0x25063f684dd0f55)))))) (q (q (q (q (q (w 0x9424a1c38b0945 0xfb413085890462 0x1efc26e882c928b 0x1efc26d883a928f) (w 0x252e3e2800e9293 0x1eca4a6c7cd001d 0x253e488883109ae 0x254642184d70f75)) (q (w 0x21124a9c4fb0f79 0x254c26b895589f6 0x1f0425a84ee92af 0x3c24acc7b50f12) (w 0x135c42040f1853a 0x135c3d4495b8f72 0x183442d495d8faa 0x864129495f9086))) (q (q (w 0x5ea4b1c09f12c3 0x25961858243113e 0x792454c8a90b15 0xdb42a241e58352) (w 0x1d124b3c5890b0e 0x19640bd47458dc6 0x25ae14182f892d3 0x25b61b583710b15)) (q (w 0x25be3f784630ff5 0x25c61f5853b06e9 0x1c944b9c59d0ba5 0x1cf437d49758c4e) (w 0x25e60c5877a92ef 0xd2c1ea497b88d6 0x25fe13c82fa92fb 0xb0c4028981856a)))) (q (q (q (w 0x1a0c0af818501e6 0xbca161c2c90c0a 0x25ca4c1c1bb0382 0x11ac161862f0e42) (w 0xb24300818b0ef6 0x134c42488471222 0xb2408289808587 0x18bc3418979100a)) (q (w 0x134c48886050e42 0x25e64bd85d292e7 0xb24300859d12e6 0x56426988471222) (w 0xaf417d49739222 0x233c0ac897312f7 0x208c42482c30146 0x10ac26c891109a6))) (q (q (w 0xbf406f82888587 0x8c44b3497385f2 0x260642087d512e6 0x22d24c2c7270e29) (w 0x1f5417682e91302 0x15ea4c0c30f1082 0x161c12883af0462 0x7240e987f10b16)) (q (w 0x1a142e882b30a5e 0x1c4c31786250e42 0x181430085950e22 0x211442184fb1082) (w 0x261e42388490b3a 0x26040af8155033d 0x116422b49818166 0x72401584a111be))))) (q (q (q (q (w 0x2641a4825507ae 0x58410f88231186 0x1dec4c180fd09ba 0x1d740c781990f6a) (w 0xbec17c805d1302 0x1804187898704f2 0x16fc3ea82c90c0a 0x20c42ce85c3100a)) (q (w 0x260642388490586 0x26260e982690fe1 0x1c4c31286850566 0x13ec3028595130e) (w 0x21242ce88451086 0x158c2c3498b908e 0x1cf639e8710931b 0x138c297898d0bdd))) (q (q (w 0x1c8430085d30ba2 0xebc2bd498f8e62 0x6fc101858b0b0e 0x264e1d383909323) (w 0x29c4cac4a7095a 0x12b422783d6932f 0x266626b84d50f62 0x78a4cdc59d0be5)) (q (w 0x11ec22b41e383f2 0x4542568383079a 0xfac194499d8812 0xf5422b8405133f) (w 0x268623d8349023e 0x81c13c815505fd 0x1bec38885510b2a 0x11d42e987210c5e)))) (q (q (q (w 0xddc1c189a10ed6 0x1ec4300834907ae 0x268e26b859d09aa 0xcf44d2c3eb07a9) (w 0x129c26189a78652 0xe2c1c1800f0812 0x256c4d1814f1332 0x253c26a87b112ba)) (q (w 0x9e417f499989ae 0x15442ca82071347 0x1c8431786fb0e22 0x26743b584750ba6) (w 0x18041bb838b001e 0x26a626b84d50f62 0x24ea4d5c3ad133d 0x23404f89ab089e))) (q (q (w 0x12a42048405001e 0x1ec40a789a9095a 0x23626b859d09aa 0x12a41e784051355) (w 0x158c2c449ab895a 0x1bec121854b04b2 0xca24d6c6050ce6 0x14bc22b8375080a)) (q (w 0x1c842e985d108b2 0xe0c1e489ad0c5e 0xdd6036860106ee 0x26b638987350d09) (w 0x74c1ba81551355 0x29400f80250f56 0x256c4cc808d0692 0x1eb426a87b112ba))))))) (q (q (q (q (q (q (w 0x16742df89510b86 0xbe2046c4d7129e 0x26be103899984f2 0x19d434282450566) (w 0x26c630287130c4a 0x128c20f83ad09a1 0x26c42c983fb08ae 0x2a41a48025079e)) (q (w 0x25440e9806d00ae 0x12b24d8c94f0b7e 0x1eaa4d5c9ab089e 0x3c05280931362) (w 0x1eb40b0895d00ae 0xf5a4d8c94f0b86 0x58c00789b38692 0x256c4d581611362))) (q (q (w 0x1f044a7859d12ba 0x26d643a84ee9363 0x1dac1ec84751121 0x18041a489a107aa) (w 0x135c2ce84d50f62 0x36c17d4891896a 0x134420f89a188ae 0x3c0b08409094e)) (q (w 0xe2c4ad83831122 0x257426a87b11362 0xb243de808d0f12 0x16fc4a889530f7e) (w 0x260426b87c1129e 0x14bc2b18584936f 0x1cc42e885ef1373 0x1654388862f0e42)))) (q (q (q (w 0x11541e380e504f2 0x129c2688427136e 0x2244007840902c2 0x16744ae895b0c02) (w 0x12d44d883830716 0x254c3e0808d0f12 0x1ef44a785bf12a2 0x13543d882c90f7e)) (q (w 0x26a2213c98109ae 0xdd24d4c00502c2 0x29400f87ab03a6 0xf344d4800f111e) (w 0x2344d8838b084e 0x1eb44a889530b3a 0x1ef43d885c30b7e 0x253c4ad895d0f82))) (q (q (w 0x135c26a82c90f7e 0x62c17943759302 0x27400781b70372 0x109e2e183750146) (w 0x1344447c41f08ad 0x12b42538383079a 0x48c0ac89b78812 0x26f610f82f89377)) (q (w 0x61c1ba89bb084d 0x1c842eb442786ea 0x270610f82fc937f 0x62c3e880a71306) (w 0xb0c21388b902b2 0x25ec1ba809d0146 0x28c21388b902b2 0x109e1ba82c3013a))))) (q (q (q (q (w 0x12b425380591325 0x9e41fd815f05fe 0x263a4c9c5950b26 0x11d43bb88b504da) (w 0x1c4431787210ba6 0x20a42ce84fb1326 0x2084413882b0b7e 0xb2430084270f9a)) (q (w 0xdd44c084d50586 0x22d60af82fa884f 0x1c442ca898f84f2 0x11d42e987210c5e) (w 0x167427d818b0eee 0x208441585bf1052 0x264e26a82c90c02 0x270e0938123001d))) (q (q (w 0x271625681850716 0x27124e3c3d907a9 0x27262c983fb02be 0x272e2b183d90b11) (w 0x12d44e6c5ef09de 0x2746300879f139f 0x274e30089cf0f2d 0x16fc4e884fb1391)) (q (w 0x273c3d049c993a6 0x1ccc36f89c90c02 0x18bc31286270e22 0x174c39087230e4a) (w 0x143c2bd49c98c02 0x162c2c383e7139f 0x259c18e857a93a3 0x274428689d38a8a)))) (q (q (q (w 0x16744e449d19322 0x264c18781870592 0xdd41618981084e 0xbca213c98108ea) (w 0x6dc0dc87d10b86 0x6e614d82fa836f 0x27264c1830f13a1 0x109c3bc85c30b7e)) (q (w 0xb0c4c08993036e 0x6de1ba818b06ea 0x20bc213c18b1391 0x264e2df85c309aa) (w 0x20f24e4c1871375 0x260416181b71326 0x272400741b786ea 0x27124c9c09d0146))) (q (q (w 0x109a4e2c18508a6 0x20b441d85c30b7e 0x260426a8375036e 0x9a42c341b78586) (w 0x161c11889728587 0x16f43e88903061e 0xbbc17585bb0bbe 0x9543f84375836e)) (q (w 0x2282213c1c903a6 0x1bbc2a5852106ee 0x1a2431286290dfa 0x263421382b70d0a) (w 0x13ec082830f0c0a 0x201442188230ef6 0xbc41ba84d3108a 0x177c2dc85bd0592)))))) (q (q (q (q (q (w 0xdd60db85bb11a2 0x9e4122886b0565 0x18144b982fb040e 0x28c007815905d6) (w 0x208440181d3013a 0x16f416488370fa2 0x234446a806d0b72 0x14824c0c5bb129e)) (q (w 0x1c4c3778599086e 0x1a1434486250c52 0x272630282b3131b 0x28c461815912fe) (w 0x208c27d81d3013a 0x134c42288051086 0x253c1ba88d51302 0x16f42dc85bb11a2))) (q (q (w 0x24420dbc2c9036e 0x1cb43084375916a 0x6d4000865b1223 0x2746105820d1303) (w 0x15c4dec9131379 0x8dc0db87d505f6 0x167c2e949d584f2 0x2766282853693af)) (q (w 0x168c2c98413027d 0x27640d881f50ada 0xdf418d846f13ae 0x444106854d0aa2) (w 0x1c1430a863f0002 0x185c30e869d0de6 0x1aa435586ad0c26 0xc4c1ad801b0672)))) (q (q (q (w 0xadc28e85210a0a 0x1bf438986870dda 0x189431386410e42 0x19cc33a86770c5e) (w 0x134c26a86050c02 0x3a088c4fb09ae 0x1ec43a781610126 0xbfc02b815f12ba)) (q (w 0x2742049c4d709aa 0x8dc3d780a90022 0x69417f805702be 0x1eda09fc20704f2) (w 0x2cc12e813f116a 0x91412182070126 0x181413f827b0222 0x135c13c81a500da))) (q (q (w 0x22d43de409393aa 0x9e4049884509ae 0x44623a85d28127 0x13ec2dd89c91061) (w 0x9644228513130e 0x1a1c31386770486 0x181403680930566 0x6c61e4858a827f)) (q (w 0x81c1bec15f05f9 0x189c33b824508df 0x181404982b30d0e 0x16743df45a380da) (w 0x254c2dd85950c2f 0x135c2d1894f0f82 0x1a143128713027e 0x24e30280930566))))) (q (q (q (q (w 0x167400789a91361 0x1efc052809f011a 0x1ec43e087bd0f56 0x25744ad84d509ae) (w 0x268209fc94f0b76 0xf3407e88df08b2 0x5844ce84ad0ef6 0x167415486050c02)) (q (w 0x137441185bb108e 0x1cd438945a38812 0x27c2d188c28c3b 0x1ed426e8823014a) (w 0x255c09f88490fe2 0x168e049894f12b6 0x56431fc4091329 0x234404d80a11186))) (q (q (w 0x1ab646987f1076a 0x25340ac8409132d 0x234e48b87ed0142 0x9e42e9887f0565) (w 0x5ac3b880e508ea 0x10244dd899d094e 0x3c2ce81590246 0x1fd43e287fd0ff6)) (q (w 0x16ec46980a70146 0x1ab426a88d5122e 0x181430080930b46 0x165439e87208127) (w 0x11d413c85d30b47 0x129c0b5877101ca 0x48c20489bb133a 0x3c27d859d02b2)))) (q (q (q (w 0x1fd43e287fd0ff6 0x234c05380a30ff2 0x135446a89170b76 0xad20b5c6010d5a) (w 0x261e3028595135a 0x26743bd80fd12fe 0x16ec423859d12b6 0x27c05288c31092)) (q (w 0x1fc43da84dd1046 0x5ac4a78957027e 0x230c0b0809303a6 0x137441180a5013e) (w 0x255c09f87f10f6a 0x24e04981d302d6 0x1a142e984330569 0x1c4c31786250e42))) (q (q (w 0x4fe30286010e22 0x10b415a887f0ba5 0x180409f85970872 0x9e41ba413f8c0a) (w 0x211c2ce813f02d7 0x210c2df85b91062 0x253a09fc0931092 0x22d44a8442d916a)) (q (w 0x10ce13c842d0b7e 0x20a43ed899312a1 0x162243fc4d50b7e 0x158c2a4824104b2) (w 0x12b425783c90bde 0x16542cb83fb094e 0x189433987110e66 0x174c39087230c5e)))))))) (q (q (q (q (q (q (q (w 0x56403686050c02 0x208404e80a31172 0x1de24d0c4d309aa 0x26c623a89a98316) (w 0x134c26a88d51342 0x16e441d883d129e 0x134c43f8839106e 0x10ce049813f0866)) (q (w 0x167443fc5b91075 0x21724d0c83d106e 0x16ec2df885b0b3a 0x4fc26984331342) (w 0x264c3d640938126 0x4fe2e187c91002 0x10ce26b84d50126 0x180439089b10ba5))) (q (q (w 0x10b24d0c94f09a6 0x18bc388859504f2 0x20dc2ce84fb1342 0x200c2de85c11076) (w 0x134c2198839107a 0x72429044338126 0x164c13c8437058e 0x10de37487110b2a)) (q (w 0x10dc317872112f1 0x27405188c30242 0x20c42ce84fb1046 0x211c42188d1129e) (w 0x20142de85c10b86 0x24c2198849108a 0x22d2049c1b70c02 0x230c2e28433850e)))) (q (q (q (w 0x2344411809d0146 0x10de2e38513129e 0x62c374c2d30ef5 0x16544d682b88e23) (w 0x5ac41849798c0a 0x1894375852082d7 0x16544bc8713087a 0x20140e984fb02d6)) (q (w 0x211421b88470b7a 0x253c46888d51062 0x1c4c39a86ea886f 0x10e421e85990a42) (w 0x10e44c682b88873 0x5ac40281d30873 0x13ec2ce88470b7a 0x235441888450c0a))) (q (q (w 0x211a21ec94f11a2 0x1c4640286eb8e22 0x1c4221bc43d086d 0x10dc42185c10b72) (w 0x195c0b94437929e 0x444e882450cf6 0x9fc1568161001e 0x205c3e9806d0c0a)) (q (w 0x15c0a187d5107e 0x274433a8244887b 0x41c08587118c4a 0x10f42ca89790e26) (w 0x205c3e9806d0c0a 0x584461443d907e 0x1fc40e9843c931b 0x13ec02b898d014a))))) (q (q (q (q (w 0xc4221ec4dd1046 0x19d44d0c24304b2 0x26c630287130c4a 0x26c44e4c97f0b29) (w 0x13ec03687f103a6 0x27c46149b1908a 0x10f44ce89b1014a 0x62c3da84dd1046)) (q (w 0xb4416682d30ef6 0x201442388430b3a 0x10dc2e185bb0b7e 0x6dc4208849108a) (w 0x267400744378126 0x27c4ad895d0ed6 0x234c3d8443d814e 0x26c60b0800e91a7))) (q (q (w 0x29404f895d087a 0x135411b88d3014e 0x664054443d89ae 0x27560bf80570ed6) (w 0x1c4c2ca82791379 0x96412186750c4a 0x57c3d581d30622 0x6dc30289d5000e)) (q (w 0x171421e84d700da 0xb4c15485c70a26 0x10f602b84370126 0x62c0c389bb0eed) (w 0x264c0c5876e9377 0x62c3bb49bd929a 0x26ec4de809d13ab 0x26ac4ce89209377)))) (q (q (q (w 0x256c4ae87b10ed6 0x3c417d49219376 0x115c0a084050326 0x1dac4d5838308f6) (w 0x135c26a895b0f62 0xaa42e385130b8a 0x3c405189d481e3 0x14014801f004a)) (q (w 0x13540db843d1242 0x24c169843709ae 0x171c28985c509f6 0x264c41e401f8552) (w 0x20a2078c82f0fce 0x26a42df87db1326 0x253c2df8950887b 0x24c169801f087a))) (q (q (w 0x7e21b84d309aa 0x10f642d85bf1075 0x10f42dc85bb106d 0x1c4c0808710887b) (w 0x10b413c859512f2 0x62c3bc82cb059e 0x2740e988b9018a 0x208446a87cf0146)) (q (w 0x18144a78833102a 0x13ec26a809300da 0x10dc269801f087a 0x20b43f189928127) (w 0x24c2dd87bf0203 0x7c21b84d709aa 0x20ac4c987bc803f 0x3c2049c7df1072)))))) (q (q (q (q (q (w 0x40608080f18b3a 0x20ea30bc6170f81 0x3c630b80f10202 0x162c136857b0b09) (w 0x13bc1ec83cf0706 0xcac29785e308b2 0x1b6c37685210a3a 0x19cc33b862f0c4e)) (q (w 0x20d42e3843d0c02 0x134c26a85bb1042 0x6dc30289a08203 0x253c26a88d500da) (w 0x152a388c4370b76 0x17ac37e84a906ee 0x19d40808625095e 0x20f42cd81b70e22))) (q (q (w 0x27405188b902b2 0x10dc26984d51042 0x13ec0e985bb129e 0x16ec21e894f11aa) (w 0x24c00f80f10b8e 0x10dc26a84d309ae 0x27421988b8803f 0x253c41088030146)) (q (w 0x134c26b801f027e 0x200fc43709aa 0xd4a049c6130c22 0xf4c2e080f186c6) (w 0x241c5812f07ae 0x48400741018006 0x8b410f413f824a 0xc4221bc31105fa)))) (q (q (q (w 0x184e10f8611845a 0x4040db8237086d 0x61446888210316 0x10de4a787d1003e) (w 0x1c4631786fb0a99 0x6dc21b891f0fdd 0x1c4e134858a886f 0x10de4a7815f086d)) (q (w 0xf52080c1010309 0x243c0c247df805a 0x57408047e782b2 0x243e0db891e8203) (w 0xdf2490c59d0b2d 0x62c080890f0c26 0x7c4a788d11046 0x6dc21b84d30faa))) (q (q (w 0xf5c07883d2836f 0x10de27d855081e3 0x4fa487c2570fe1 0x134208cc1190202) (w 0x6b417f413f8832 0x7c4e289798356 0x20024c9c15f036e 0x20b24cec80509aa)) (q (w 0x21224d0c84709aa 0x129a4d5c82f09aa 0x95c3f649bb82be 0x12b40e481d300c2) (w 0x48c22982b7129a 0x61434180f3024e 0x174c390815f0c5e 0x20a43bb82d308ea))))) (q (q (q (q (w 0x16fc302860109aa 0x18425649bd8b3a 0x48c22988c313af 0x57c17f8185024e) (w 0x1dec169898b04f2 0x26844d5818b137a 0x170c00f8993133a 0x262e0db85bf0b76)) (q (w 0x189c37f889b0aa1 0xbec13c85950e2a 0x267a38ac4ad06ee 0x10141eb83d50706) (w 0x1ba42e94993889e 0x1fc2374c45908f6 0xac0b9825700f6 0x72448749bd81e6))) (q (q (w 0xb4c0b988df00f6 0x116423d877b01fa 0x181430089bd08ae 0x16ec42385c3100a) (w 0x237e26e88230692 0xb4c3f881d3056d 0x47c015877b04ae 0x1a1c374845701e6)) (q (w 0x194c31786270e42 0xfbc3ae88df0c9e 0x18143008551040e 0x211c2ce85c3100a) (w 0xf5c1bb83d50b76 0x193e26e88230692 0xb4c15b8989084d 0x115c079811f0ef6)))) (q (q (q (w 0x189439086850dd2 0x193c37d86fd0c5e 0x230c1a483d70706 0x1c540a1816102c6) (w 0x170c40286050c02 0x264c2dd88470b3a 0xf5a213c4dd1046 0x109c3da464f8706)) (q (w 0x256c00f8849108a 0x16fc4c5895112ae 0x1b7c2774427836e 0x1c943c48627096a) (w 0x1dac16985d3011a 0xf541c183d908f6 0x180422c844b07ae 0x1eb426a87b112b6))) (q (q (w 0x16ec3df859d0b86 0xb4c3b5408d89ae 0x115c1c1811f1122 0x3c3c4834907ae) (w 0x1c540b0815502c6 0x13543d8895d12b6 0x1efc2ce85c30f5a 0x264c04684d70b76)) (q (w 0x135c3d887c10f7a 0x25444ab842709aa 0x6dc2df898b12b6 0x5544ac401f803e) (w 0x12bc27284e30952 0x180436d87310bde 0x1f042dd87bf0b3a 0x1ec41c485590ac6))))))) (q (q (q (q (q (q (w 0x257426b84ff09aa 0x7c4a785bf12b6 0xec44cf83ce811b 0x12b4254844f080a) (w 0x9406c800e836f 0x112e0e98244884f 0x2343178673114a 0x170c3d6860500da)) (q (w 0x13fc2b0820712a2 0x7c1c485bf12ba 0x256c26b84d50f62 0xd244d8408d929e) (w 0x6dc046805d07ae 0xe2427f85590ac2 0x256c4ae87b10b7e 0x135c26a801f129e))) (q (q (w 0x1e544e28796811b 0xe2405188c889c7 0x446169811089cb 0x3a277c1870f29) (w 0x102a37dc45313ae 0x38c17d471581ba 0x12a420c840b0e4b 0xe24448c15f095a)) (q (w 0x134c26a801f1042 0x63c05648a5811a 0x614272821b1193 0x7c00280090246) (w 0x237e04681ab114a 0x1c84487c11113a9 0x74c12286730c5e 0x20a4050859d0fda)))) (q (q (q (w 0x139400789ab105a 0x18040c2806d00b2 0x81c26a801f0c0a 0x6ac45285bf0b76) (w 0x1bea4a8c8df011a 0x229446f8951024e 0x2340af808d0356 0x11d44da81108df7)) (q (w 0x15640af81b691bf 0x202440084ff0712 0x22940d585c30b7e 0x23426a801f0df6) (w 0x25460e985208df7 0x255e0d7850b09fd 0x1ccc3128723121d 0x13ba487c4d50c02))) (q (q (w 0x180448785ef096a 0x170c4ce855b0ac6 0x13542dd882d0b3a 0x255c2b083891356) (w 0x1bec04688a50b7e 0x12d42f7408d803e 0x17402f856089df 0x22961c483d68df7)) (q (w 0x243e2dd859d108d 0x208c37d83491319 0x2344ab87b509ba 0x7c0af894f0b7e) (w 0x101444784a292b3 0x109c1d783eb0652 0x15644ac83d7079e 0x255c41186fb0712))))) (q (q (q (q (w 0x253c3da85bf09ba 0x21043ea801f02be 0x6dc2ac4427811a 0x6de2df89570712) (w 0xec4447c18709a1 0x12b42548559080a 0x13743da85bf12ae 0x210421381b71046)) (q (w 0x223a4acc08d003e 0x115c0148351063e 0x1ccc31287230dd2 0x1804257849b0bde) (w 0x211c424890f0b7e 0x20142dd87d51386 0x208c26e87b50b86 0x2344208427036e))) (q (q (w 0x1ba600f8959070e 0x268c15989ad0b2d 0x230c05087f103a6 0x1ba425383fb0812) (w 0x243c30285630aaa 0x1bac2df88431092 0x1ed42e188050b76 0x109c0db882309ba)) (q (w 0x2564046801f1082 0x1fc412485868dd3 0x19dc2e882450a5e 0x1a1c31786270e42) (w 0x1b430286010d06 0xaca447c207108e 0x243c302888f12fe 0x20142dd86eb1092)))) (q (q (q (w 0x208c26e87b50b86 0x156c4208427036e 0x2344ab801f0dd2 0xdb41fc488f8b7e) (w 0x1fc2487c5870b12 0x156c44781d30436 0x210c2e188050dd2 0x23400f85bf12ae)) (q (w 0x16402d85608dd3 0x16fc4ab86e9111f 0x1c9425646e9803e 0x233c00f838912b3) (w 0x23446888230146 0x1ba6374894f084e 0x208a38ac4530e29 0x253c3da81b709ba))) (q (q (w 0x109c0468841003e 0x12a420c87149313 0x1ba44c48185095a 0x23444114715884e) (w 0x1c541c783891386 0x109c3748989030a 0x7e00f808d0faa 0x23641184d31041)) (q (w 0x156a213c8d10712 0x21d42eb46e98ade 0x254124890e8e2b 0x166c08848c99192) (w 0x1c840c587770bf6 0x74c12286730c5e 0x155446480a10fda 0x61403686e9040e)))))) (q (q (q (q (q (w 0x13543e688291386 0x255c00f86050c02 0x26741c3838f0b7e 0xe242dd89a10b86) (w 0x81c3744673884e 0x189c33b82450f9b 0x1fc40e982b30d0e 0x156a313c01f0c0a)) (q (w 0x23262b786878436 0x109c2df8957003e 0x210c4ab897f0c4e 0x1bac0c2806d0b7e) (w 0x16ec1c787d51386 0x109c2e18389133a 0x135c3d844278ce6 0x13743da462789aa))) (q (q (w 0xe24313c6271046 0x26262cd85f88ce7 0x109e339815f084d 0x1392339c21b04a5) (w 0x200a272c9c5013a 0x13fa4c5c5bd0b76 0x170427f498d8b72 0x26ae0d784fe9327)) (q (w 0x13944ab81ab0ac1 0x1c9446744e58b7e 0x5fc05184ad09ca 0x57c2544725884e) (w 0x15d419484c1119f 0xf4c1b185590a1e 0x130447a457587ae 0x264c29585c491eb)))) (q (q (q (w 0x15d40d7850b131a 0x13143eb457587ae 0x128c0ae81590982 0x15d422784e50692) (w 0x1c941eb83d306c6 0x12b2272c427003e 0x2344046457582be 0x16fc4ab88b2811b)) (q (w 0x109c00f84e5011a 0x1c9620484ac89cb 0x181422547d782c2 0x256c4d588b28897) (w 0x7c213894f0b7e 0x134c461442789ca 0x115622a802d1172 0x22ba272c95d001d))) (q (q (w 0x12b24d5c1c10b6a 0x10842da49ad82c2 0x36c4b684569363 0x26ac10f824905f6) (w 0x58425384c10652 0x7c4d68383079a 0x189c4ae895b084e 0x26b64a784090b76)) (q (w 0x26b44dac16105f9 0x53c25349ad89ca 0x24ac15a414f898e 0x115a495c2d301fa) (w 0x21924dec47b022a 0x128c1e784c1098a 0xa240e089c09387 0x2574213849f05f6))))) (q (q (q (q (w 0x17f24e0c94f0b86 0xbe44b989d5853e 0x25cc118821e92e7 0x257421389d78bfe) (w 0xd244e189c10b86 0x189c052801f12b6 0x253c22489ad000a 0x164c2b189889383)) (q (w 0x270e4d5821e9313 0x270c4b9849d05f9 0x944e08457080a 0x7c4d68349014a) (w 0x189c4ae895b084e 0x26b64a785bb0b86 0x15c4e0c05905f9 0x270c4b949ad935a))) (q (q (w 0x10141eb838b0936 0x25ce2dd85c3089e 0x12bc4edc59b0bf9 0x277e0b084a693bb) (w 0xd2419484e50982 0xf4c1ea8383067a 0x189c4ad894f003e 0xd2427249e1935a)) (q (w 0x253c25683d702c2 0x270a4f1c9ad0c4e 0x279625382fd0982 0x278c4f2849f13ad) (w 0x26b44b985bb0b86 0x253c4ad895d0c4e 0x12b24ebc01f084e 0x25cc4eb81630716)))) (q (q (q (w 0x256c4a78427003e 0x25764d6862712ba 0x113c19e88f51285 0x23d24b9c38b07ae) (w 0x275e1eb84a3067a 0xf52380c70f0e01 0xe0c2278405133e 0x278e2ff801e8e1f)) (q (w 0xac2fe842108ad 0x160412a816109ca 0x129c4b983c713c6 0x189c1c189a70e1e) (w 0x26b44ae894f12b6 0x7dc12944e5803e 0x25cc27289e092bb 0x256c31389ad0e1e))) (q (q (w 0x79a272c01f129e 0x94c12b81f70056 0x25ce14f85b48e1f 0xe0c27284c1134d) (w 0x253c4ad8627135a 0x113c4eb44e5803e 0x189c4d684e507ae 0x139600f894f12b6)) (q (w 0x27144ce462782be 0x1f262e184e50f92 0x39c0fa801313a1 0x175c2a885210532) (w 0x1bbc09d813d0222 0x18a432087210dfa 0x1a14344862f0c4a 0xb4c0e982b70d06))))))))) (q (q (q (q (q (q (q (q (w 0x1ddc3f684fb08ea 0x1f2c40988251052 0x53c27189a11056 0x181430084d5138a) (w 0x16ec2158427003e 0x46c22980f306ee 0x3c030870f0f92 0x189c0c281270246)) (q (w 0x4e2e185bf09ca 0x1bf42a585630bf5 0x261c342859b0c4a 0x268c37584fb056a) (w 0x18400988451086 0x109c00f8605001e 0x3cc1bb85bf0b76 0x13940c281270246))) (q (q (w 0x1bf2009c6270f92 0x25e400941118e6a 0x114c25640138c4e 0x4c0af811b830a) (w 0xb4c4d4401389ca 0x7d647a88ce829f 0xd8c272801f106a 0x4c04683d707a6)) (q (w 0x134c42081f48533 0xf5c1e983630532 0x4c04684e5003e 0xa6620d85fc83eb) (w 0x1f9c0af84a70816 0x189e20d840a89c7 0x7a314c2e10621 0x138e00984e509c6)))) (q (q (q (w 0xbec06d84551349 0x210447a808d0716 0x127c0c2801f09a6 0x139400981f509c6) (w 0x17ec2c0825489c7 0xa240e0829f043e 0x3c22a802b07aa 0x7c17d82fd01b6)) (q (w 0x61408c838b084e 0x13940fa87d102be 0x4e00984e3011a 0x129c08cc0e30859) (w 0x10b6219880283eb 0x7d222ac1c90a59 0x14b20fac4e502b2 0x25c429d803d03f6))) (q (q (w 0x7d426088f5092e 0x274051800f003e 0x4c0468097026a 0x20d428085b909ca) (w 0xf641b87d1084e 0xf3419f88f50951 0x20d400f8837007a 0x1f44051800f02b2)) (q (w 0x1394009808d013a 0x56408c84ac807b 0x2743e880a3001e 0x25e2728013011a) (w 0x28c00781591135 0x4c046809d0fa2 0x13ec41c411989ca 0x10b20fac03d084e))))) (q (q (q (q (w 0x1bf431286750896 0xddc08c81f50aa2 0x20e4036803d012e 0x3c46888d5084e) (w 0x23404e87d10146 0x13944d484e50026 0x25e0af82fe807b 0x17fa08cc37d09c9)) (q (w 0x8c44d581f5884a 0x26d410f81c3115e 0x109c00f8009001a 0x7ee11b803d0b76) (w 0x57c17d81c10511 0x170c0d58059043e 0x109c11b81fb0232 0x46601e801309ca))) (q (q (w 0x1a740fdc72d0d89 0x56420489e4885b 0x29c3e2894b0fea 0x135446989170146) (w 0xf42dd81190d5a 0x13940b78427003e 0x13ec21c403d8026 0x235430281d302d6)) (q (w 0x139426c80130856 0x109c01e84d3108a 0x46421988048233 0x134c05187d5001e) (w 0x10ac009808d013a 0x279208cc4e5007a 0x109c00f837501c6 0x136446a82371082)))) (q (q (q (w 0x1f5400781590b72 0x4c046809d0146 0x139408c88430856 0x20ba009c03d09a6) (w 0x12e4463401f8b3a 0x2361f684f6807b 0x29c4a54119897a 0xe24256416b8146)) (q (w 0x28c015818486eb 0x11f41c18328884f 0x1c9c376443988f2 0x135625d8328892f) (w 0xf3a271c4bb0945 0x5640c244e5867a 0x162410085448c4b 0x11f419442018b0a))) (q (q (w 0x21ac11e462f88f2 0x1a0e1f685888c83 0x115a246c48d0651 0xe9c24d86ad8c5e) (w 0x1b1625d862e874f 0x174a26ac4b909a9 0x152a376c59d08d6 0xe241e746ef9312)) (q (w 0xfa61f488d68dfb 0x3a387c3ed079d 0x244434e476f8ede 0xcc34ec31b0002) (w 0x4f407580e7006e 0xfcc19440eb8276 0x1f2646281b48f8b 0x17e23e8c40b0959)))))) (q (q (q (q (q (w 0x190415c47d58842 0x1f9e25e85fc8c83 0x1fa4435c07b0ea9 0x136c07f8176918b) (w 0x181c39d85d2918f 0x13a2468c59d0e77 0xb5c09e48819102 0x16fc27f48d3806a)) (q (w 0x128c02f839089ff 0x23ac0bd48d5894e 0xec42bd48d7856a 0xc2c45a87ac8af7) (w 0x12b42ab82fe9223 0x9cc2c3491782be 0x110c47b84ec929f 0x123c244832892b7))) (q (q (w 0x25c6297858a891f 0x1f12246c4870919 0x8cc2bd47c587e2 0xbe24bcc58b0b0a) (w 0x21dc2eb4987853e 0x257412b487788ea 0x17c02b83d292bb 0x23ae47582b480bf)) (q (w 0x239622088e502f5 0x13a24c4c3df09d9 0x7dc0f2499d88ea 0x181c3a286d29343) (w 0x268e39f86068e8b 0x1cfa4d3c4b51101 0x1cce30387330e6a 0x1a9c18d473f8bde)))) (q (q (q (w 0x26a618487e88d4f 0x1a32369c6e30da5 0xad43a3868d8d36 0xa41e749ab8c0e) (w 0x27161f689ad87a6 0xd4a4f0c2730621 0x13da4f1c3cf135a 0x43c0bb49e588fe)) (q (w 0xec41d784f693cf 0x27ae0af87aa93d3 0xc244f6c1910f55 0x1b7c367844093df) (w 0x1a86350831a93e3 0x1fa4169819b0ee1 0x27ae18489ea93e7 0xc6a271c38709c5))) (q (q (w 0x21d42e746a58d4a 0x14840f7853693eb 0x10b418d41ef8a36 0x14de49284ec885b) (w 0x12b2492c2770ea5 0x43c15a49f782c6 0x26a64d487aa93f3 0x222a4fdc10f0fd1)) (q (w 0x80c18849fd8972 0x1f40ce875293ff 0x280e03e81789403 0xf0c502c07d0ea5) (w 0x782503c3d907ee 0x14442d841e18352 0x16d628885b48b63 0x14022dbc5110b6d))))) (q (q (q (q (w 0x6b41444501835e 0x87e0d5821e8513 0x229a0f3c1a903cd 0x14442d948a78a1a) (w 0x151628685448b67 0x78a0b5c09d02d5 0x14444d841e38352 0x26360d7898c9363)) (q (w 0x25ca4c9c1af1325 0x6bc27f49738a22 0x13fe18389ea835f 0xe0229ac5050a69) (w 0x68c1084381862a 0x169e28485a68423 0x15b2140c1a50501 0x141c2b5456d8a0e))) (q (q (w 0x100e18b84028ad7 0x75a107c1a3041d 0xc4c19d41d78342 0xce618983388677) (w 0x22b227ec1a709f9 0xd0444944d789ae 0x53e0a7883a9127 0x402309c1ab0c25)) (q (w 0xc244f34101813a 0x237e30688de915b 0x2742495c3091255 0xc2446b49d18346) (w 0x256e269895a91af 0x23ca4e1c1ab1385 0x250449848f391b6 0x24fe49c893e9263)))) (q (q (q (w 0x230fc61f0001 0x185400046218c42 0x186630c80008c2b 0x14a000c61b0001) (w 0x18e406a40538c66 0x186e32d81b481ab 0x6d2319c65d0369 0x19840da46398cbe)) (q (w 0x6d633181b48cb7 0xc6a186c6970619 0x1a8c18d465d8d3e 0xe8e35b83a28637) (w 0x181a26fc6d709bd 0x1d0c303465f8e8e 0x183e3a4860e8c0f 0x14a325c7350c95))) (q (q (w 0x1cd41d140538e6a 0x190e39386428747 0x191206ac72701a9 0x1a6c32346458dc6) (w 0x193634d864c8c8f 0x199a330c72d0d51 0x1cb433546638e5a 0xc36396830c8ccf)) (q (w 0x18ca30ac72f0c29 0x1cbc32e46338e5e 0x186638f86188cbb 0x1a8231cc71f0c71) (w 0x1c34337466b8e3e 0x638680008cdf 0xc6a32dc70d0cb5 0x1b64357431b8e1a))))))) (q (q (q (q (q (q (w 0x187e36c861e8d2f 0x137a34dc6d90d49 0x1a6431844df8db2 0x1a4e34c86928c63) (w 0x3a310c6990c41 0x6ac00741a98352 0x6b60d6800e8357 0x3a34cc7a9001d)) (q (w 0x1e34007469f8fb6 0x3e3f1800e8d43 0x71a003c007038d 0x340e3400b8016) (w 0x140c18c84fc801b 0x13f62858500838f 0x25ca280c1fd114d 0x136c45646a38836))) (q (q (w 0x1aa618389108d4b 0x162a357c9ef0fd1 0x273c11981bb0a8a 0x6b236bc2010d6f) (w 0x1f2236cc00b000e 0x87a371c5310a66 0x38417d470d80ba 0x174c47484408e3f)) (q (w 0x1cb61c189e28e4f 0x5e2397c5770401 0x1eaa39ac3c5125e 0x8cc4e7474382f2) (w 0x18823a3c5850b16 0x1d260bd810d0212 0xf641fb8a050781 0x1ea602c821e8f1b)))) (q (q (q (w 0x2c00680071295 0x1f8e1c183d28fb7 0x11040a183fb094d 0xe961d284a2914f) (w 0x22b644e865702ed 0x1f6a393c1050e4d 0x23a63fa82eb05de 0x23a418785730b11)) (q (w 0x1b863fa86e09223 0xc424f3c5630ab1 0x41422049eb8592 0x281601381a893df) (w 0x2392393c2d30e4d 0x164a472c46b01fe 0x1a6c3844a098c3a 0x5ea505c22b0ad6))) (q (q (w 0x1bd429a4a0d80fa 0x3fc48e4a0f8c66 0x57c1de87ab0d7a 0x1af625184a706ee) (w 0x281c1bb88cf0f55 0x10fc36886bf077a 0x11ac19886bd07f6 0xf643b885c30fde)) (q (w 0x23427b87ed0336 0x1af635785c10fee 0x2406198807d1201 0x5d4221806d1145) (w 0x1c0c37f88950d9e 0x1fe42b184fb0a96 0x24043f6888b0402 0x6443a987ab01fe))))) (q (q (q (q (w 0xddc0a1819d09ea 0x1fbc25184a70ee2 0x116423c84170912 0x1abc2e087f70d7a) (w 0x1fec37087f50652 0x247646389ec8d7b 0x128402f89ad1295 0xad42c785d2940f)) (q (w 0x21cc2e087e913e6 0x239432987f71182 0x3fc03e88c71202 0x6443b887ab08d6) (w 0x1afc3c649018336 0x24023c6ca030caa 0x2343f684a70286 0x1b8427b83f70ea6))) (q (q (w 0x1eac03e88e49203 0x27ce0cd81910ee2 0x1fb44808a1187f6 0x13dc1fb8753011a) (w 0x1e343a949018dc2 0xddc0a189ed07ee 0x1fbc20284a3094e 0x23427b87ed1202)) (q (w 0x1fec37087f50652 0x225448e478d8d7a 0x1dc425381430cbe 0x11e420b84890fde) (w 0x1fd419486bd0f1a 0x6444a044898dc2 0x47c4a546bd811a 0x64449c478d937a)))) (q (q (q (w 0x122435e84791203 0x122637087f50652 0x165235ec59d0ff9 0x5644a5491d84f2) (w 0x16f435749bd82ba 0x3fc4b44a138912 0x1884358833a942b 0x28662d485fc942f)) (q (w 0x12a250dc143094d 0x17e250ec3770286 0xddc25145f98b52 0x1b0422283bd07f6) (w 0x4143a0889d0d9e 0x1fb4198819b0ee2 0x1fdc24384f707b2 0x1fbc2de87e90b72))) (q (q (w 0x1b84509808d0b76 0x1fd41948489090e 0x284e2b985868dc3 0x122437085bb1201) (w 0x1b860a1897e8913 0x1a723edc7f50fb5 0x7cc29a4901810e 0x1cec510c5cf143f)) (q (w 0x133426783289447 0x1c2e311870a899f 0x17ba3eac41f0fa9 0x8ac2b54a2591f6) (w 0x1612115c5ef0be6 0x161a2b5c36706c6 0x162a513c58906da 0x541e24a2984ee)))))) (q (q (q (q (q (w 0x2352515c3330886 0xed4516c56f0aee 0x1dc407f87aa945f 0x12d43c78193030e) (w 0xfec2578a2f0ffa 0x1d04367843f0886 0xe5c1de4a2f8662 0x24942c64a31873a)) (q (w 0x18822c6c3d907c2 0xf0c1de804b002a 0x110c21f80cd0b1a 0x1f0c3f7833112de) (w 0x14bc29886a70fd6 0x17fc3fe859d0b9e 0x10fc2088a2f1462 0x227436788730d82))) (q (q (w 0x1fac3f983310e82 0x25bc3f784af0ff6 0x14bc4ed85ce802b 0x1d4c25782770b16) (w 0x16361ec874110e6 0x1bd42ce8a2111a1 0x16343fe84b10cba 0x1fcc1ef83db07c2)) (q (w 0x544b787fb0fd6 0x25bc276874110e6 0xe4200ac89d117a 0x21cc511458d8752) (w 0x262432e86f50e82 0x52c25349258b3a 0x173c50f85d29313 0xab61568280943f)))) (q (q (q (w 0x287e32e86f5143d 0x16542c980d30805 0x15c41c385589443 0x1fac3f989249447) (w 0x1fec289889d117a 0x1d4a492c4b10966 0x12d43c783e1032a 0xef40258380945f)) (q (w 0x145427d83818786 0x1acc0fd8a2f1442 0x173c298866b120a 0x26143f587f30b3a) (w 0x2274360874110e6 0x24943fb84b10966 0x1ace00a842b0ff6 0x23c1a1803b0061))) (q (q (w 0x7243d589bd024e 0xee43a9852102f2 0x50c27683e1076e 0x13ec2a583770952) (w 0x101419485bf0fee 0x15bc2bb87f911aa 0xed43fa85ff0ac6 0x197c44a8015095e)) (q (w 0x268c0888741092e 0x1acc3fe889d117a 0x11d40c987708077 0x1fda359c4b50f1e) (w 0x17fa492c0150b7e 0x1ff42578a2f8ade 0x7ec4ed8a209467 0x13ec3f587f3120a))))) (q (q (q (q (w 0xe841cb854a93b7 0x28d62e187e8872f 0x1d044c2842b13b5 0x1fe427d83970ff2) (w 0x268c08889251466 0x5425786b30ffa 0x1fec01d846d08e6 0x1be201dc881002b)) (q (w 0x22dc27446b38c46 0x1c2411548b78be6 0xf6c275422b8d36 0x1fac3f985470456) (w 0x8ae2ce846d08e6 0x1594384c42d1441 0x17bc11587f909f6 0x22744c288fb117a))) (q (q (w 0x16fc3fb87411346 0x11cc3f587f30b3a 0x25bc00a846d08c6 0x115a00ac7fb0076) (w 0x17fc47a856b0f1a 0x126c2ff422b8fea 0x15641c3838f0456 0x8ae2b785bf12ae)) (q (w 0x186c1bc85690a95 0x15a4024820e870f 0xde41e0854b0aa2 0x1b1c337831b07b6) (w 0xc6e3f587f31442 0x24a1c3c3871209 0x26ac4a5827f008a 0x1fac0798115023e)))) (q (q (q (w 0x12742ff41158f86 0x270c2a582ff0ac6 0x9fc049804506fe 0xfec202859904f2) (w 0x73c1c3811508ae 0x146c28e832b066a 0xc6c2e485cb0b42 0x1fdc27d85c30fd2)) (q (w 0x261408886c10b7e 0x1d044d1889d092e 0x1fcc3fa822b0ff2 0x11cc22c87c30fd6) (w 0x1dc44b7846d08c6 0x1ff43fd803b08ea 0x18ac44e4015802a 0x58c1c784a88077))) (q (q (w 0x4561bb83c0808b 0x13a208fc49f05f5 0x55417d422b93e2 0xe1e25a84e88637) (w 0x22c22e5c0830d39 0x102a315c36b06e2 0x1d1a337c4a901c2 0x3fc50646c786e2)) (q (w 0x6743d587710ea6 0x1fc43f781910336 0x1e3632f8895002a 0x13da38fc0e30e3d) (w 0x14ec3a3492587e6 0x3f451a49db863a 0x1dc43a9807d12d2 0x6440cd819d0f56)))))))) (q (q (q (q (q (q (w 0x5600a87f10f1a 0x3843c6c3910951 0x27c646a840b0012 0x10fc3c783fb1311) (w 0x1d0444086cf096a 0x62c3b849898662 0x16e43fb898908ca 0x1fc400a87fd0f56)) (q (w 0xf840c487529313 0x22f423284eb0ee2 0x12bc3d5889d1102 0x520c4c7f11312) (w 0x6260c487ef0b76 0x1fba4c4c5b90029 0x14fc4584a0d8b76 0x227445e84eb07b2))) (q (q (w 0x62451784af11ea 0x6263f880150fea 0x1d4a519c5eb0a95 0x164a51ac3e1031e) (w 0x12a41fd83771466 0x12d43c7814b094e 0x28ce51a84ea8297 0x261408888bd0296)) (q (w 0x13ec3a089a3113a 0x1fe43d589890fee 0x52e0c487f10ffa 0x12a41fd83770ddd) (w 0x4440af86ef894e 0x13ec3a089a3130a 0x52c3fc89890fee 0x28ca0a5c1890f56)))) (q (q (q (w 0x12bc3d5889d117a 0x128a0a5c7f10296 0x424222418987f6 0xf6c2e54a338802) (w 0xef41e283fd07be 0xcc45158a33087e 0x124c24583288b97 0xfec50d86a48917)) (q (w 0x16f43f4810f088a 0x1d0436780150662 0x54506889d0cae 0x28364c487f70296) (w 0xf1422d80831201 0xf7c1988a330b96 0xeb4432408387b6 0xee44b443db883e))) (q (q (w 0x1fa43f7810f0106 0x1fac3f985bd0b76 0x1d0436780150f86 0x26243fb86070d7e) (w 0x227445e84af09d6 0x20e0a58a0d0fe2 0x17f20a5c66f0945 0x1ac06143b98b56)) (q (w 0xbf406f82888b97 0x16e43fb466f85f2 0x24064f6808290cb 0x1fbc0878a0112d1) (w 0x24042de85bb0fd2 0x164a00ac0150106 0x27c2041c741130a 0x14bc28f49018b76))))) (q (q (q (q (w 0x27b62d587da9313 0x27c618f83230911 0x28063b881050fd1 0x5da506c3d90b15) (w 0xeb41944a1b81fa 0x28d62bc85fa9457 0x52a51bc1870f55 0x1fc251cc88b082e)) (q (w 0x278a51dc4591102 0x222a51ec3cf06ca 0x5ac3a14a3f882e 0xe0c0a54a4180da) (w 0x50c4de87429487 0x1b421f83fb095a 0xf3c1e989ad0656 0x28962b18a248e87))) (q (q (w 0x164c2cc82930b4d 0x169e2d483288527 0xca24f7c46513dd 0x17e41944a199432) (w 0xf6427545f991ea 0x5e40a38748948b 0x55c14f82fa8e93 0x9cc05485e30fb6)) (q (w 0x22a44a58a2911d2 0xc7c29f857300b2 0x15841e783d3135a 0x291e3fa89e30ab2) (w 0x252c4acc16112b1 0x15841e989ad00b2 0xf6401d4a498712 0x293647485e29497)))) (q (q (q (w 0x543f68a4b1491 0x29263f887f5131a 0x1d1c2fb82331499 0x14fc2b5814b1152) (w 0xf3c4d6831d063e 0x16522b5c7f513c6 0x6d4525c5a504f6 0x10343fe85650d36)) (q (w 0xca42fc81cf065e 0x14bc29f851d0a36 0x15442b182270b0a 0x15ac1bb83830a96) (w 0x1f0c3f587f30fea 0x13ec3f780150fda 0x4443a08985092e 0x29143fc87f71346))) (q (q (w 0x1fa4524887d0db6 0x28ec2dc85bd0b76 0x1641e942278fe2 0x1252197c38d0ac2) (w 0xe362b7862b0faa 0x252a24ac41f147d 0xe2419789ad0fae 0x15ae0708a068acb)) (q (w 0x17e61c4888b0952 0x38421f8a411141 0x222c25483fb0286 0x21d427447d58712) (w 0x13ac1ec856490eb 0x543f6887d0db6 0x15963f887f5035e 0x73e29981cf0a39)))))) (q (q (q (q (q (w 0x228628e82ab0ba1 0x1534503c20705f1 0x13ac1ec85850ac6 0x165413c88a10a5e) (w 0x268c08887210db6 0x21f43a08985092e 0x1fa42df87f709f6 0x2f43a948a18b86)) (q (w 0xf3c1eb83ef00da 0xddc1ca839b0446 0x15a401c854b0a9a 0x1ac432e86330c62) (w 0xcac00e83390d56 0x16842e4851b0a3a 0x11b423a81cf1142 0x125c088888108e6))) (q (q (w 0x21f43a089a30c6a 0x1fdc2b287f909f6 0x10ac2e185bf0fd2 0x1fb43e187eb0fe6) (w 0x89c3fd87f1002a 0x2f6087817a8073 0x89c01c896f1101 0x58452040398fe2)) (q (w 0x7419c42278286 0xea42c243958a3a 0x15961f3899e8737 0xca41f5853f0e8d) (w 0x13961f584e48ad3 0x1ada2d0c0cf0125 0xe6c3a346318752 0x18c631882008737)))) (q (q (q (w 0x17f235bc53d129d 0x19fc14044cd899a 0x267e23184ec9143 0xe0c28d852f0e8d) (w 0x28ee1ea83d30656 0xf6403687e30e8d 0x1f8e215895b127e 0x13b4036832b138d)) (q (w 0x1b2c45e817b0886 0x1cac3908729112a 0x14bc1ad87e2938f 0x1fcc4e38a1f0b9e) (w 0x5bc00a87ed0fd6 0xe240aa84a88fc7 0x225436587d4938f 0x1fc427686e50db6))) (q (q (w 0xe425785f907b2 0x271a3eac0150fda 0xe425a878f095e 0x271e00a87ed0fe2) (w 0x129c1c184050ad1 0x1b40bc81430952 0xd7c2164a1f9476 0x1fec2ce85cf1442)) (q (w 0x125c27683d9143e 0x1b6c39086570c3a 0x21f444e89a30e82 0x1fd42df87f709f6) (w 0x12c425787eb0fe6 0x1ff43f880390966 0x543f687ef0ff2 0x16742398708885b))))) (q (q (q (q (w 0x268c30e85bb0ff6 0x10b42df87f709f6 0x12c43f587f30fde 0x1ff43f880390966) (w 0x27ec3f1442d8ff2 0x16e43fd859d0b82 0xe425984b10a26 0x1ff44e3842d0fe2)) (q (w 0x24c1af89048e13 0x43421d80490a36 0x129c0a188ad02f2 0x16542c980d307f6) (w 0xddc2a8854b0bd6 0x125c27683d90e86 0x195c36981110c3a 0x22744d187410db6))) (q (q (w 0x1c243fb84fb10fa 0x12bc3e187eb0fe6 0x1fc401c84b30962 0x10b43fc80150fda) (w 0x1682024c7fd138e 0x16644b488ad008e 0x7bc2178435066e 0x268c3a0861d092e)) (q (w 0x1bdc2dc87f709f6 0x25bc23089050d36 0x10b4215804908c6 0x1fac3f989c70ff2) (w 0xe425984b10f86 0x1e3c51b87fd0fe2 0x1fc43fe8039096a 0xcde4fa84ec8093)))) (q (q (q (w 0xd7e1958745087d 0x25ba216c5770bfd 0x1fc43ea84358b72 0x220a2d0c5bf0fde) (w 0xd2c1ea870987b2 0x1a9411387ab137a 0x1fc42e087e90cb2 0x129c0a185bf0fde)) (q (w 0x1fb401c84af07f6 0x7dc0f04743802a 0x14ec296858b0e8b 0x5ac05184070652) (w 0x89c25380bd0f56 0xe0c1ea806d0fea 0x170432c87e9079e 0x543f68039095e))) (q (q (w 0x168427e85bf0fde 0x1d0c2df87ef06be 0x16fc21a87f10e12 0x14bc2c2435f8fe2) (w 0xf542b1832b0a36 0x13b4113854b07b2 0x1b6c32b8111092e 0x21f444e89a30e82)) (w 0x222c1bb87f909f6 0x12bc3f884a3094e 0x1fdc00a87ed0072 0x43586be))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1116972981198831736),(9,1835103),(10,6420043450085575999534),(15,1135020363916157006),(28,67706265941869320231960622),(29,4722803383716721328190),(30,1026944424931369167),(34,15772385419),(36,76170591560763370100998190),(41,126033247002113479417102347),(47,114363102093451),(65,4722888954308798857278),(70,123709823844559),(73,14351864145614343323654),(75,11946770591),(94,86441664482179099520131086),(106,127242468005662085500534803),(117,3122240455364105195389349438561857214248787978),(120,8486466158039661658246),(128,963884130382315659),(136,3416427),(138,12323339323644752551950),(140,139103322177743),(141,968384981230633102),(143,14832722098),(148,968374535870169230),(159,9298167940976341516444),(165,120960642089162),(167,9150548918297141125175),(169,1134987379708313724),(181,932332543839166510),(196,14765604947),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,15302680791),(216,1044948926627971215),(218,14905419600110310195234),(219,1058471271187734682),(220,12416622746),(227,194620672491619),(231,13208413748962376736809),(235,10847144907794660253702),(240,819750800968704134),(241,1035929631336022183),(242,1035923583082487942),(243,1035927981128999046),(247,891425031574011810672575840326),(250,139104664518869),(253,3187027),(256,9150648036531136757960),(263,1342097980676988938),(264,1342130966025822218),(271,1053937981860438154),(275,708164270802567648516646617134),(277,316941969976585270539126980630),(320,1378131176279400466),(324,100067639189650),(329,112443752373287389384835154),(332,139102986608851),(342,11289664106879730769938),(353,15839592623),(390,1751934893287653406),(397,1458333),(407,1058470171206344843),(411,316949224343213745701196070992),(412,12027664488512367419398),(413,12027736546106405347334),(419,1040449725382910154),(431,69823731007786566933790766),(442,129206710821018),(446,1392799),(448,827043686533885356516693344326),(451,106390195055573523063570461),(454,9335169523212271427798),(458,7261909806448783860371940616765511),(459,1630361895557636173),(461,1135035764528775371),(465,126034501605920164077453324),(466,120960373629133),(467,68917073748280761030066326),(476,139104932823221),(493,125359158403281),(500,1026944424327389391),(513,1522263958689046546),(531,932336942758183047),(534,16980345037),(537,12282224787),(538,554660612625423581272659705902),(539,1630361895893024810),(540,8412728726839155613899),(542,8053899350),(549,91277699838055891182370830),(554,1044962122311188519),(567,1302571),(573,1026940026482163865),(578,3481903),(580,8301953677456122576942),(581,1121521666105114777),(582,1121521666642092236),(583,1026944424662892697),(586,129207180632271),(587,3449191),(613,1139536065151606984),(614,139104597221533),(615,1139536064882999453),(618,125359426871496),(619,10551974489564368805902),(623,14942295097501538697246),(625,129207717478605),(626,118211393175753),(631,114852675792886373586575389),(638,1917155),(639,95667914006583),(640,136355079839911),(666,1621353597059530792),(667,316941969976567251742034018318),(674,1117020816129196200),(690,125358554357967),(692,76171514168238016722231500),(693,7785462861639055532078),(694,1639378441399271468),(698,14094516383),(701,9298226494919463903404),(710,1067481768373346442),(721,207265727266866),(723,9335174032309725266120),(728,138555110105300),(729,138555110105268),(730,136355885252788),(731,138554908508340),(741,4219246330294658328979492876402824),(764,8670960620924613017646),(771,233105055793214),(775,1801510777770672224),(776,12349448363),(777,1053943479552794762),(778,14499438098204019736582),(779,1135043456143368222),(780,14647012050793696149510),(781,14315123789751604543522),(782,3416435),(783,14942159955973048975366),(784,15089733908562725388294),(785,15089887040847405711394),(786,87421241942158),(787,134704537428114),(788,12282364073),(789,139103993274569),(790,3547439),(791,1026944424662982860),(792,623996741834759945326641635528),(793,14499591230488700059682),(795,3514641),(796,14647165183078376472610),(799,8634044613675988443274),(800,153521189446297461233054695446),(801,3449113),(802,3514649),(803,3547417),(805,3416349),(806,3547421),(807,113813212414094),(811,3514655),(812,157788509290558),(813,14794739135668052885538),(814,14499591248083033849922),(815,237503102304318),(816,3187015),(817,3186983),(818,229255959691314),(819,3186987),(821,14647165200672710262850),(823,12215287978),(825,129204428857486),(828,166584602312766),(830,12654745684133082873870),(833,129757473267888),(835,129758144512175),(838,3547447),(841,3350841),(843,3318087),(844,711649014735487006),(845,14942313105852063088706),(846,2028448957264014187361744988487686),(847,1035908187906162790),(848,702641815480746012),(849,136355885244595),(850,1288077325875011610),(851,15052993570294320398402),(852,100067504021551),(854,68917073721256414553882774),(855,1013409983393947694),(857,13318999609771288756258),(859,15839584425),(860,3383631),(862,1135002771730112558),(863,3481935),(864,3514703),(866,1026944424931434711),(867,9298212974773390639305),(869,3383639),(871,3449175),(873,3514711),(875,623996741834759945326641643720),(876,8412526043962317013138),(880,417819),(881,20106703344301110340738612848971055138),(884,139103993348266),(885,9150593954294085918775),(886,113643749973274491781316633),(887,111838994896594226715123810),(893,129207784136843),(894,129206576603334),(896,3481963),(901,13466573562360965169186),(902,1053937981860438171),(903,123708951314630),(904,1860046026913366058),(905,15570960559),(906,13023977843318680387640),(911,1728659),(914,118211057238163),(915,2596448045819238029366478682644505),(918,8486466158589753532616),(919,76473708711639127818870984),(921,209465555796030),(922,232756606401022289577106423822),(925,38690090862203211029659704),(926,3383667),(927,38690238436163497690366014),(928,230906032537662),(930,819752450638798982),(931,1135035764528775372),(932,67962582286409492337425954336621699086),(951,684627416971264024),(966,8634067131677480796298),(980,1053937981860438159),(994,125359426797777),(996,2028448957264014187371642338213922),(998,139103993348139),(1000,963886882047082642),(1002,4766920906588738343096746928226350),(1003,14430060691),(1005,810743601982406702),(1007,936862532081139847),(1011,16980541665),(1074,136900875436078),(1075,3383655),(1076,3383583),(1077,6715263390866586460175),(1078,2941231),(1079,9150621011629736509529),(1080,6420237140058287759494),(1081,3449209),(1082,13909421545661928276056),(1083,316949223900460361084568010777),(1084,316949224343182218854134317112),(1085,10589007612394208985168),(1086,227057741840446),(1087,127007955288150),(1088,4722803383716721393726),(1089,4722803383716452892734),(1090,3481959),(1091,1914086473058533414),(1092,15200693644017212915768),(1093,129207381934287),(1094,15772041391),(1095,129207784038539),(1096,14362951839),(1097,63174011941252126548869255),(1098,3547423),(1099,129204361674894),(1100,91277699689437103546294314),(1101,1261611),(1102,235304079048766),(1103,2482463),(1104,1801469541252227090),(1105,114363101986887),(1106,129206509420686),(1107,103371274567829975963230230),(1108,70126184066859675155824774),(1109,11179150281119902154766),(1110,4722789855321559089174),(1111,139104596893867),(1112,139103993397456),(1113,139103993348298),(1114,1458335),(1115,316950433269001833483577524284),(1116,963850593868234838),(1117,6715330993791345016878),(1118,3514721),(1119,2744623),(1120,3449143),(1121,1008886590141939808),(1122,6715398548333900587023),(1123,10551929457416385806361),(1124,139103993348271),(1125,139102114128026),(1126,67705712620638843091812430),(1127,14765605023),(1128,38690238458673798842925112),(1129,84629271881429188815798289),(1130,1053963273178300620),(1131,28411823044005510452002830),(1132,1135024764445753439),(1133,117661569892447),(1134,3383607),(1135,36574286124867379909812249),(1136,10588710352276196474902),(1137,16980418780),(1138,299609902473925768393041059854),(1139,232759326963731768409197821966),(1140,1121498023719174190),(1141,10588710352276196573206),(1142,7896026205551691227270),(1143,819735405792378934),(1144,38689094494803559316766734),(1145,4340945734233459909459250606424078),(1146,139103523545288),(1147,2892119),(1148,13023824702788266934294),(1149,3416445),(1150,932341340804694166),(1151,932341891634380959),(1152,9187532511980669223116),(1153,963869287847886934),(1154,14315123807345938333762),(1155,139100637462681),(1156,2072805),(1157,1135006073687965820),(1158,101716369547388),(1159,8707872122370828664976),(1160,9187537008981414625326),(1161,12349489325),(1162,10671538318),(1163,1058470721096138911),(1164,129204428857510),(1165,96217938968715),(1166,203421664575586),(1167,1507503),(1168,1666400589724663858),(1169,2892111),(1170,123709823844553),(1171,8302030243596516425758),(1172,1134993976173994014),(1173,36572035410387666129330190),(1174,1135030815182258254),(1175,2744607),(1176,4178607229241437088784506452885518),(1177,136354475286653),(1178,1117015863494451230),(1179,1117015865105063990),(1180,963865988372881454),(1181,62871780463815627174445190),(1182,125908443971679),(1183,4340866506070945600081263815999502),(1184,927837191353917486),(1185,120960373612683),(1186,1013423727357304998),(1187,1117005967889727583),(1188,1117010365936238687),(1189,783706608773414958),(1190,927821796849270862),(1191,15839592617),(1192,13208332681418425950255),(1193,1053929181136314398),(1194,1053965465020031072),(1195,1884387),(1196,1654931),(1197,38689205292383034577305622),(1198,96218677321870),(1199,1117019166458519654),(1200,96768768458891),(1201,113811266068619),(1202,28411527860064937010446350),(1203,9150648036531136495784),(1204,4722789855321559056398),(1205,12282405034),(1206,14564270256),(1207,9150548926544216793134),(1208,13960085609),(1209,136355885252787),(1210,15532735039543343513656),(1211,3383659),(1212,9298212983021070164176),(1213,12416639130),(1214,1040445877024571527),(1215,1261619),(1216,2028404384168011861222355525255174),(1217,1116994424628682904),(1218,3449203),(1219,16443154602),(1220,1612416766616059942),(1221,16710811702),(1222,16711975139),(1223,1302579),(1224,9298212957179056849065),(1225,15302680759),(1226,1053957775351300234),(1227,70729908868184121032171658),(1228,1392691),(1229,14020102025499160313916),(1230,106390195037559124554121241),(1231,106390195037559124554080336),(1232,1035925232752582790),(1233,228707009282110),(1234,113812943978638),(1235,38690238350587407786033181),(1236,819750800296763438),(1237,38689094494807957900247062),(1238,114363102478471),(1239,417835),(1240,136355885293748),(1241,968387732895285383),(1242,1392787),(1243,5111721882245221256176910359224463),(1244,13959536745),(1245,14765670559),(1246,783713756739846190),(1247,15200693644016407478328),(1248,10335936651),(1249,626472621913321689878810157194),(1250,123708951314567),(1252,203419986853986),(1253,11812053073),(1254,7708187212372750661353769410461784),(1255,1135037413930401964),(1256,2170465435547780508135207559380998),(1257,5111781309110464161598483094405288),(1258,139102986346675),(1259,76472970774312289354465422),(1260,1621361843598065704),(1261,1135035764461666505),(1262,16979501149),(1263,14765670547),(1264,1507497),(1265,8486466158589753508040),(1266,1121520017039089872),(1267,129207784521837),(1268,130307229155533),(1269,1441849),(1270,76473745672651580418359342),(1271,103366736668787293322403865),(1272,1013427025824710702),(1273,37388066820331696789999118133078900753),(1275,14094516363),(1276,93694961032856553415655455),(1278,1058469621786099919),(1279,15637807273),(1280,6715398552734161813527),(1281,86441664446150300890513425),(1282,91819019985034),(1283,1458219),(1284,229255959822418),(1285,269902968788159846498022473789),(1286,15570698321),(1287,259998239548003133278107533346),(1288,37388817400716836573614447097683492881),(1289,129208186962093),(1290,38689094607401245508575246),(1291,2068998919981883390543564107759622),(1292,9335174022963339559112),(1293,86441664369585258934517785),(1294,14764564507),(1296,13652112894997371207764),(1297,15772434637),(1298,15385651980962586591324),(1299,15839338672),(1300,15570960529),(1301,1026942225304133832),(1302,1139541012618297550),(1303,16980467932),(1304,12322848430735546228806),(1305,12617996332615759814675),(1306,16980541613),(1308,8670960625872885375178),(1309,886441239088981087493326430306),(1310,8486479672687237652682),(1313,990909579994456269),(1315,338960288191144714540819250242617699844142),(1317,1666400588180938805),(1318,75264635327072508870754350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2517968,get4 s2517968 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2517968 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13b437783d90ad5 0x268c36d81110c3a 0x16863fc84fb10fa 0x1b941eb8895044d) (w 0x12a43f784ed089e 0x17e41c487d507b2 0x1fb401c84af0fe2 0x10d42d08435002a)) (q (w 0x12401c84af0fe2 0xd7c3fb80150fda 0x1fb41c488b2886b 0xd7c4ab8049002a) (w 0x152c4dc851a8b43 0xf4c1ea83770656 0x44427d80150fda 0x1fdc3a084971346))) (q (q (w 0x17241ca851a8e13 0x241433081fb1442 0x1fbc2dd87fb08e6 0x28621cac7eb0fe6) (w 0xe0c0e481171126 0x1eac2518521137a 0xa4c35283fb085e 0x1dc42de871d0fd2)) (q (w 0x1184232896f0d36 0x1c241ca842b08c6 0xe5c3778143044e 0x195c088861d092e) (w 0x13ec44e89a30e82 0x1fcc3fa85a10ff2 0x179425787f10fd6 0x1fdc02480150fda)))) (q (q (q (w 0xe421a841506be 0x232c2b584a28073 0xcac49f40498706 0xe0c3f783cf01fe) (w 0x11643fa848d08fe 0x196411341178f56 0xf3c1e98447094a 0xfa431784bb0706)) (q (w 0x543f6803913e2 0x64408b42278fea 0xe0c3b883d300da 0x1d1a08bc48d0922) (w 0x12241b883650dfa 0xa4e3fa89f107d2 0xa4c1afc4bb1485 0x1fb401c89f1044e))) (q (q (w 0x25a43d54227802a 0xe9c03680f30302 0xfa419e83d5079e 0x1fd400a87ed13e2) (w 0xa4e01c84bb0912 0x15a44ab8389148d 0x21c21cac7f50b72 0x162c2b080bf0322)) (q (w 0xf4c19f836712ae 0xfa41c489ad079e 0x173a1cbc7f513e2 0x21cc28d8593085e) (w 0x13ec3a08497130a 0x276c4bc87f70a5e 0x1fec2ce83970ff2 0x122414987ef072a))))) (q (q (q (q (w 0xfa411384f70976 0x543f6803913e2 0x5ea113c7fd0fea 0xa4e0c887ab01fe) (w 0x1eaa1cac0ff127d 0x1dc431787ef142a 0xd941ea806d091e 0x12f427b80490912)) (q (w 0x1fd44f883e9044e 0x64401c80150fda 0x166c3f340158072 0x15bc2f085fa8073) (w 0x17842fe42279162 0x9cc1dc87da872f 0xe5c2c2858b0af2 0xca41d885fa872f))) (q (q (w 0x107c3fa83710bc2 0x17f42bb85a6874f 0xee63fa853f0bfe 0x23a43ed85ab0bc5) (w 0x16142c5857904e6 0x17ec13689ec882b 0xc4221ac589085f 0x10d42bc857f11d2)) (q (w 0xca220ac4150a82 0xee41d685fb084a 0xdb63fa836d0afa 0xee62c3894f085d) (w 0x2932217c0fd11ad 0x282436644358bee 0x129634682b68913 0x15ae19483b10b09)))) (q (q (q (w 0x139c198810511f1 0x16f41f087f70fd2 0x116451487530b72 0x124c3b884830fde) (w 0x23d41d3860d0ff6 0x1fec3fa8397095e 0x120e30587fd0c1a 0x15bc194841711a9)) (q (w 0xdb41dc84938aee 0x1ff4241836b07b6 0x1fd4306860b0ff6 0x2192241c7ed002a) (w 0x1f407f893f0662 0x1dc43a981910f56 0x11fc248819d0fde 0x139e22c86090ff6))) (q (q (w 0x1fbc3d5807d0729 0x1686071840a872b 0x121c0a583a90bfd 0x12f43fa848d08fe) (w 0x543f684e70ffa 0x17fa243c4830fe2 0x124e25e87f50926 0x18ac46a8a110fdd)) (q (w 0x1d4c249831d08fa 0x12f424387fb033a 0x120c3f884e70ffa 0x1fc2241c0150fda) (w 0x45e3fa860b022e 0x121e24f821f05f9 0xf541e7823300b6 0xe9c1b2896d0b0a)))))) (q (q (q (q (q (w 0x1fd4113839711ea 0x120c00a81170ffa 0x89e1f2848c822f 0xf9c19484210bf9) (w 0x89c3f8860b0ffa 0x1fd408b836b07b6 0x1f9a08bc483002a 0xfb402483290842)) (q (w 0x261a024c7f5097a 0xe2c3ed87e70c26 0x1c3c1198273061e 0xdc41b2896d0b0a) (w 0x12f41f685f90092 0x183430487f10ffa 0x5424181170ff6 0x1fec20a87fc8093))) (q (q (w 0x235a08bc60d0c16 0x7bc3118591059e 0x17d422286f50606 0x1b3c24b865d0d4e) (w 0x166c14583dd11f6 0x24c4328865308be 0xa4c1ca85e30fb6 0x15cc2b1827301fe)) (q (w 0x1fbc3f483311222 0x1fdc4bc85850b16 0x1fd42dc85bb0b7a 0x12bc3e187eb0fe6) (w 0x18243fd853f06aa 0x1eac03e819b0ee2 0x6743a987ed0322 0x5408b87f10ffa)))) (q (q (q (w 0x12fc25d83290f1e 0x1fc427b84bd0972 0x12400a87f5022e 0x3fc1988930844f) (w 0x1fbc43287ab0fda 0x1eac3b8807d0b76 0xfdc3a981910336 0x543fe860b0fe2)) (q (w 0xd5611383d90fda 0x17fc2bb856f1201 0x10d21cac5fd0b52 0xdb41ca83b90af2) (w 0xd561aa82270092 0x195425186bf0229 0xf644f9829307f6 0x1eac03e819b0ee2))) (q (q (w 0x18243fe84bd0322 0x89c1fb87530fda 0xd543fd860d0fe2 0x28bc46a4115802a) (w 0xfc408a87ef080a 0x1fc43fe84bd0f8a 0xd543fd860d0c12 0x45600a87f5044e)) (q (w 0xf9c1f588f51431 0x1fd430581170ffa 0x255c2dd8a46822f 0x12ec2b485b90712) (w 0x1fd427b84bd0972 0x1fc41f681170fe2 0x4643fe4117822e 0x1fec30686090fe2))))) (q (q (q (q (w 0x540248115022e 0x12625a88b6802b 0x45627489750dbd 0x26a208bc3ab00d1) (w 0x6a208cc18b05c6 0x842113c02b01ba 0xbf2149c61b0cce 0x72411f43558432)) (q (w 0xe5610d82fe86db 0x203a1cbc21d05fd 0x2c47743a78b3a 0x164a1d5c809001a) (w 0xf843aa43b98b3a 0x9c1258744882b 0x117e1348250886b 0x9521d5c0070755))) (q (q (w 0x9ac12944838122 0x12fe10d82fc8927 0x94a273c58304a9 0x44c0c245a784c2) (w 0x149c273411382b2 0x25740f3825689cf 0x12a407084a28a4f 0x16a607f88e681c3)) (q (w 0x27322e4c26b04a9 0x1c8c39488fb117a 0x107c20b84a68bc3 0x18ae1bb83c48bf3) (w 0x19660ad815711dd 0xeaa32ec9230781 0x262c40743ab9012 0x1512333c47508ca)))) (q (q (q (w 0x14941b389e30b76 0x1bbe0fe81e68d9b 0x1b405283c11001 0x25420a47098c0a) (w 0x16d220ac7e91176 0x9a42c4441b8836 0x1d0e47a84a68e3b 0x1532363c6c70c61)) (q (w 0xa7c14447458ac6 0x6ec13089668fab 0x219617780068fc7 0x1892449c62d0481) (w 0x36c0d646258246 0x12a420c8a2a916f 0x232e1b188bb895a 0x239e0d581a904ad))) (q (q (w 0x232e1eb88cb07a5 0x2602474c3890ac1 0x164a0e6c1d5039a 0x255c2ae48f989f6) (w 0x2406316823c8abb 0x612488c26d0621 0x4ba0acc15901ba 0x24c600180090316)) (q (w 0x12a449fc4190815 0x4ba4bac9f712bb 0x24fa4c5c0030012 0x24fe25684a902b2) (w 0x210a4aec95d0959 0xd044d249b983a6 0x26961b383d48683 0x1d0a4dec3eb0e8e))))))) (q (q (q (q (q (q (w 0xa6618f84c10532 0x167423a85e10ba5 0x17861ec89708983 0xd4a4b8c28905f1) (w 0xd941a949c786ce 0x18c032898086a7 0x273627d859480cb 0x278e03f80890e9d)) (q (w 0x278c3d8807b0eb1 0x27ce4a0801493db 0x1eb24fac3310785 0x20124fbc30b060e) (w 0x197427649b99372 0x27ee08784408cbb 0x19c2504c5730ab5 0x17fa107c20f0c3e))) (q (q (w 0x6a41284a11895e 0x286600580070356 0x2c129809b0f71 0x62c3dc4a1f8432) (w 0x25a515c0071443 0x287c34c81ab035a 0x25e1d583091456 0xc2404b8a210019)) (q (w 0x84c33740978756 0x94402b8a04943f 0x287c04b4a0584a6 0x25e17682e905c6) (w 0xb8c0c589f70231 0xa2417d4097812e 0x26a64fb89a88233 0x25a4fbc28905ed)))) (q (q (q (w 0x8640d54097861e 0x28864da8a04943f 0xbf250cc00d1431 0x28de1098a2b9442) (w 0x1e2251fc7b91432 0x2c34c4a4182aa 0x1ee400687b9000e 0x17ec21285b49487)) (q (w 0x168c2e84a458bfe 0x180c13c89530c2e 0x98450245a38f7e 0x162c1d789ce948f) (w 0x21d42e94a498b0e 0x293e07184ac949b 0x85c528c2bd05f1 0x7fc0fc825094a7))) (q (q (w 0x7d60fa85b494ab 0x1f8a52bc8af0462 0x2840c247e38af2 0x296e14d82f894b3) (w 0x259a0fac1f50b65 0x1da22d9c1c30ae6 0x162a52ec7a308ea 0xf8429b4a5f8f8a)) (q (w 0x1b6a29bc6050c06 0x1ae41e047118e22 0x298e2b7858694c3 0x94405081f903cd) (w 0x49c52c4a6584a6 0x10244cb862494b3 0x8640af8a590356 0x11d408a46258436))))) (q (q (q (q (w 0xf8425a88de822b 0x21961758864932f 0x18942e18a5b12e1 0x25c431289b492e3) (w 0x29661d4862e92e3 0x299e45b80ad0309 0x4a408cc1b90231 0x57c1be81ab00b2)) (q (w 0x1ff426087fa8253 0x25c16486030ee2 0x1fc418388048983 0x87c1018a6294d3) (w 0xbec143898305e6 0x2404b81b905fa 0x204425a811494d7 0xc1c3b98791101e))) (q (q (w 0x25c16486050c06 0x1ff425a84c0822b 0x29a408a84c18f1e 0x4a40ab8a6b0866) (w 0xc3c0c385bb12e2 0x16743b341158322 0x18143018a4c8253 0x57c2e1811892e3)) (q (w 0x1fba08ac115000a 0x462535c803060e 0x27da536c2fb01b6 0x29b2537c2f701b6) (w 0x177c2c54a6d82fa 0x1453384c10792 0x61417d80590232 0x61c0af837d095a)))) (q (q (q (w 0xfec536818f061e 0x13a436d86cb13de 0x45453584650c06 0xc1c3b8819114d2) (w 0x22ba260c605012e 0xe244e1821f0bb6 0x46402c800514ce 0x12b414c818505f6)) (q (w 0x29b40c7815f06fa 0x1b2c4f783fb0fea 0x119430184e90db6 0x644534811514d6) (w 0x181404b83070ee2 0x38c31344c18982 0x129c2fe82fb115f 0x12bc25a87fd02be))) (q (q (w 0x61c183878f0982 0x130608a819114d2 0x1aa425388af0bf9 0x12bc25a881102be) (w 0x13ec40546a98fd2 0x260c2a885b9115f 0xe241bb821f101a 0x140718a67095a)) (q (w 0x1b6c4bb818f0232 0x61c3c886a909d2 0x13043b984650c06 0xbec302819114d2) (w 0x29ac17e8059040e 0x29b40c28097022a 0x1814301822a8983 0x1d4c18387548d53)))))) (q (q (q (q (q (w 0x299e06e89949387 0x1a62536c3310a6d 0xeaa538c8ef0612 0x1582539ca430612) (w 0x13f42964a758436 0x29e629685c494ef 0xc244024a7b89fa 0x5840dc4a7d8f6a)) (q (w 0x94410d8a4894ff 0x2a0e0ef82549503 0x290c542c1d90905 0x2a1e10982190356) (w 0x944048808b0351 0x952543ca8704a6 0x17fa544c0250056 0x70451f4a8b91ea))) (q (q (w 0xc8c1fc4a8d8376 0xa3406582ac951f 0xc7c3e289da855b 0x2a4629c858693b7) (w 0x15e4136831d121d 0x2a2c1fa83eb07e6 0x6e2549c5790f72 0xbbc1884a958e1a)) (q (w 0x2a663e284f6952f 0x67a54dc56f0bf5 0x1c4c10f4a9d87de 0x15bc17c82fb00ba) (w 0x247c4d44a9f8bf6 0x23d2550c2830536 0x2a8e0b4819f07ea 0x17f42f28927153d)))) (q (q (q (w 0x2a945518a9e954b 0x2a7e2fe87b905f6 0x90a551c155094d 0x11ac3934aa5917e) (w 0x2a4e54985888e4f 0xd601b80350f91 0x218a3e4c38907a5 0x24ce49988490c1a)) (q (w 0x221e27d88870c0d 0x1de24b7c96f0fe1 0x1dca553c7730b86 0x1dea554c80f08d6) (w 0x211a555c46308d6 0x2ab6555878508ca 0x2abe41884750ef1 0x20ea558c4750ed5))) (q (q (w 0x2082559caad155e 0x1e0a55ac77708ca 0x94255bc84508ca 0xf6427b4ab980b2) (w 0x1efc23187b29577 0x95255ec5bd0b86 0x9b45214ab99572 0xfdc4f64abf84e6)) (q (w 0xbac5214ac187da 0xc744de4ac385de 0x2b162a08a48937b 0x256a4b0c09b12c1) (w 0x55c0d44ac78662 0x129a564c18502b6 0x9b41d54acb895e 0x2244004acd84e6))))) (q (q (q (q (w 0x16be2d78328959f 0x264a4c6c50b1319 0x142c0d749938a16 0x2b460c88012835f) (w 0x15ea08bc055022d 0x2aac557457b8a1e 0x1b6600686d89557 0x27ea4cdc6091335)) (q (w 0x70c3f149fb89b6 0x280e26e8a028fc7 0x2f2519c4db1465 0x68c10740bd89b6) (w 0xa661938298841f 0x2b122d9c1bb0b65 0x18244684aaf8376 0x1cb618e872c91a3))) (q (q (w 0x122472c4db11c9 0x6840e640498c16 0x1b8e28286e2839b 0xcda2d4c4db0b51) (w 0xc05843378c1a 0x1409840af815e 0x134c4f740b1825a 0x2f618480bc825b)) (q (w 0x91c1d582a30621 0x4c60ed89b50426 0xf0a4f7c9830621 0x1e630280790666) (w 0x232a562c4fb0a39 0x63c3aa4ad38712 0xbc29486ee95ab 0x20bc1f087668a53)))) (q (q (q (w 0x1d341f0879495af 0x2b6e16e831095b3 0xb7450c4add9432 0xc744e74adf85c2) (w 0x1b40e4825495c3 0x2b962978a4895c7 0x1f6a573c5c112cd 0x161a574c2e105ba)) (q (w 0x2172575c50d0a1e 0x1512576c82f0662 0x1840784ae195c2 0x2bc602e8a0495df) (w 0x2b1a579c3770959 0x6743a74ac78c06 0x12f42ff4af58f6a 0x2be605287de95ef))) (q (q (w 0x17f257dc5c10f75 0x340074afd89e6 0x2bfe42980070016 0x2b1a580c59d1079) (w 0x127c2ac4b0387c2 0x1562582ca2f0ade 0xb8451f4b078b02 0x247c584c26905ba)) (q (w 0x2c3610d8a2a9617 0x29241018a7f147d 0x9a458689b50426 0x1a6410c8a2a961f) (w 0x25c2587c269161e 0x291c4fb4b1188ea 0x291e00281c10426 0x22f427484b51481)))))))) (q (q (q (q (q (q (q (w 0x28fc2eb81b90e52 0x1efc297820308ea 0x2c3c5238ac31492 0xb2430286030f82) (w 0x9a458680970ed6 0x21d42eb4a4194fa 0x2a7c2fe852f095e 0xb2430286030546)) (q (w 0x21d604b876b08ea 0xf642fe859b10f1 0x80c0cf858b02d2 0xbd443a82f3150e) (w 0x11d416486050c06 0x25c3b58a7d0f7e 0x166c26385fc953f 0x162c1ec8b0f90f2))) (q (q (w 0xbcc5438203033e 0x1efc23a8a9f0372 0x145238a2b1586 0x1dac16486050c06) (w 0x290453e8269012e 0xfac267816c950f 0x3040558069033e 0x161c2c582550aee)) (q (w 0x29c410181f901ae 0x6e417d821905e6 0x1a604b8aeb05fa 0x2a7c060814d033d) (w 0x7e452a858b04aa 0x21d206bc0970406 0x1a406b8a3f1542 0x29f41348ac30f7e)))) (q (q (q (w 0x2a4a06bca871482 0x9a452080d70af2 0x1ecc0c4872681af 0x13cc1c885bf0c2e) (w 0x16244b383f107da 0x9a457586050c06 0x11244f441898f7e 0xea419184a30296)) (q (w 0x8640c489cf0af6 0x29241018a1914b6 0x2c343b587ad15d6 0x25c06b8a8d1586) (w 0x62648f82691616 0x14ec1b384570b89 0x13c4264849d0652 0x286415181b90bfa))) (q (q (w 0xfc61348aeb0406 0x133e151841b11a9 0x162c49383ed0bfa 0x2b0c586857707e2) (w 0x9a458580d7151a 0x21d60c485e5123e 0x21d42ff89270b11 0x247c06b81890bca)) (q (w 0x2aa0c4c2691616 0x7e412a8ab9004a 0x17f404682a305e6 0x2c4134844d097a) (w 0x24942a248759586 0x259a226c5bf089a 0x80c2df844d0af6 0x2bac56188751492))))) (q (q (q (q (w 0x67404b81890162 0x2c2406b8269161a 0x29bc06c812a81af 0x35c0e08213148e) (w 0x247c0c480971612 0x36c06c82fa81af 0x113604b891e8313 0x2b7c15f821304a1)) (q (w 0x10215fc26915d6 0xafc48f404186e6 0xafc226812a857f 0x4ae1348a890312) (w 0x17f420d86ad14f5 0x162c1d78aeb09e6 0x11d458742bf8b0e 0xf6415f8805033e))) (q (q (w 0x80c407858b1502 0xa448f82c910ca 0x94412a821b0122 0x180c0de81bb03b2) (w 0x4ac1348aeb0c0a 0x35c184844d0ee6 0x1ab60b4819e857f 0x2a042fe81b909e6)) (q (w 0x21da43ac2a30b16 0x21de302860307c2 0x259c3f389e9139d 0x116455488030b7e) (w 0x249617982a315d6 0x3fc40185bf13a5 0xde41bf80eb0fce 0x201c3e387ff15d6)))) (q (q (q (w 0x272c38440eb901a 0x1ae44bb80eb0a9e 0x175c39587210c8e 0x29f40cb8791124a) (w 0x1d5443a852f10ee 0x81c10d8091101a 0x1dcc301825104aa 0xbcc151880f0592)) (q (w 0x9a45758a4710ca 0xc2415f891f089a 0xfc44e740eb81ae 0x2bac4b38545063a) (w 0x2bf452443f184d2 0x247c13483f10b16 0xfd447a85fc8c8f 0x1c26575858b1492))) (q (q (w 0x15142be831d0b95 0x2bac4b3819f0e12 0x13b428a87108b97 0xf8430286030a6e) (w 0x1d5403e887708ea 0x191c40285cb032a 0x158c103821b101a 0x84405896704a6)) (q (w 0x4ac07581df004e 0x203c16480030ee6 0x291c43282f30546 0x247c226826915d6) (w 0x8606b8309057e 0x162c52484cd0ac9 0xd042a240eb95d6 0x162c0758a9c899b)))))) (q (q (q (q (q (w 0x77c10d8647099a 0x2004052825504a6 0x219417982a30042 0x2bac15f891f148e) (w 0x4ac06b830904d2 0xfb40cf4021889a 0xecc03540eb87de 0x26604c80c280d7)) (q (w 0xafe12a850107a9 0x11040a183fb01c9 0x1c8444a86cb02ea 0x2aa407f85d70e56) (w 0xafc03685bf1006 0x1ac04c819f07e2 0x162c2c4852f0082 0x4ac302860301d6))) (q (q (w 0xa84550844d0ee6 0x34175880f0592 0x864538826915d6 0xc2448f82130042) (w 0x53417d404181ae 0x2bac0068aa10082 0x864538821304d2 0x1a452440418042)) (q (w 0x53448f820305de 0x29c41098269032e 0x247a04cc0210432 0x3ac2c580e58406) (w 0x113413480410132 0x80c53f800c8083 0x29c41348aeb123e 0x101c255412b8042)))) (q (q (q (w 0xfd42fb832902c2 0xebc575819f0e12 0xafe52485870b16 0x9540fc813103cd) (w 0x67427980ab0bfa 0xebc1888391057e 0x4ac2c3858b1492 0x29c4109844d04d2)) (q (w 0xc2402080210432 0x2b9443b412b81ae 0xb24175880f00d2 0x247c3aa8805001a) (w 0x6540cb814d0132 0x29c402088010256 0x9a457582190426 0x35c184844d0ee6))) (q (q (w 0x2a8417b40418042 0x1a6004805713ee 0x1a404cc9b514e1 0x10413482530042) (w 0x94c02b83548083 0x264020821b04d2 0x8601080410436 0x247c020c2bb05f1)) (q (w 0x84134805784a2 0x84c56f891e80d3 0x841348aeb00d2 0x2afc18587da8043) (w 0x842de89a880d3 0x35e18586988133 0x7044b5870d05f5 0x35e06b894a8257))))) (q (q (q (q (w 0x1406c81e5058d 0x2af453687b08263 0x1eec3a787b50f66 0x170c2e0830b13da) (w 0x1fb403e8a6c83cb 0x1fdc3a987f10fde 0x22940f2896f0f56 0x4741638027005e)) (q (w 0xc4413b80990336 0x4c406b812b0b86 0x1740de82dd0b82 0x26a44b58aa105f6) (w 0x15bc57b411d8042 0x18b41b682c683cb 0xf0447986c301e6 0xafe1ec846b0662))) (q (q (w 0x1efc3d987b106ee 0x128c27b87bb0ed6 0x10844fe830b13da 0x16c431389f10972) (w 0xdb64d486050c06 0x1ec41bb89ed057d 0x1eec3b587bf0f66 0xc2c251888b09ee)) (q (w 0x27c425c8423083a 0x7941b682a701de 0x18143018155033e 0xc4413b82590132) (w 0x25ac103812b0b86 0x2a842e082fb0262 0x844d481bd05ba 0x9cc31440ef823a)))) (q (q (q (w 0x9b41398068823b 0x290a034c0ef0042 0x844d48ae90616 0xc2c3fb42bf81de) (w 0xc2c3fe436d8f76 0x66c3b543b38f82 0x101e0cd87b487e3 0x28d2226c0690621)) (q (w 0xbda0fac57903ea 0x16240aa8231057a 0x25c41ec84b50f12 0x7d41d9861710f2) (w 0x3bc302860308ea 0xb8415f82c900d2 0x2643df80211352 0x3be22680970ed6))) (q (q (w 0x133615e823105f1 0x1b8a280c3ed0b12 0x17c41bc84710602 0x1c84398854b0ba6) (w 0x165438b873d0e02 0x9e42d189530c2e 0x180c2b1823105f2 0x1efc3d387af0442)) (q (w 0xb241d989670f7a 0x1e2404b876b0386 0xdb404c85b3032e 0xafc28087b10b82) (w 0x26a4034844d05c2 0xc2c07787b50042 0x168c2bc8af68b47 0xafc18580ef0f6a))))))) (q (q (q (q (q (q (w 0x844d4844d05c2 0x70c0348ae681df 0x26a422682e1057e 0x25c22d1c0990042) (w 0x83a2d8c475096a 0x15342a580f500a2 0x1c5c44a870102ea 0x13ec03e85950e36)) (q (w 0x1704280836d0fda 0x16c43f8819d0ea6 0x35c3c7859d0022 0x50c0aa816304f2) (w 0xbe44da87f90766 0x8c42b9857905fa 0x1fec3b885a30ac6 0x88407787ab0fd6))) (q (q (w 0xb2404b82e1057e 0x26a404c8069089a 0x6d2010c6050042 0x167442b40698606) (w 0x16740a9409790a6 0x1c005800d001e 0x1041274097812e 0x84c16082508083)) (q (w 0xa0c36c409984be 0x1e24184879081af 0x54e131831081df 0x13d451e417585de) (w 0x39c0748064841f 0x19220b2c16702ca 0x18820a4c1490002 0xbda127c147028a)))) (q (q (q (w 0x53417f42638506 0x180c4ce42bf850e 0x12742fe436d8c0a 0x296c33743b38d46) (w 0x168e5708a48889b 0x266a2d9c3fb1595 0x1a0a2e5c6090e66 0xf2405545f784e6)) (q (w 0x1ec2323c561111e 0x22dc17d46498662 0x2c006876e8d07 0x1c263bf80070efe) (w 0x6aa388c2131369 0x253238bc00d000e 0x209c006800b000e 0x20a40e988008e67))) (q (q (w 0x2403087d08edf 0x67c1be815f043e 0x12342fe84c7083e 0x15fc2f185bb0916) (w 0x17ec287856f0aee 0xc441368277123e 0x1c0d582f88f57 0x1b643e8c00d0016)) (q (w 0x1eac28885ab0fb7 0x16ae188826d13c2 0xbac28785790fb5 0x176c2fd85ab05de) (w 0x3f43bc45ab8b56 0x1c46145db821e 0x220a3d5c00b001a 0x3fc40148658c1a))))) (q (q (q (q (w 0x1e0243ac5db0ee6 0x1eaa43bc1d301fa 0x1c34f47ab9082 0x222e426800b001a) (w 0x22fe12088bf0781 0x216a479c9010cbd 0x162a480c80f03a6 0x137439a492587de)) (q (w 0xcc404483c48e6b 0x252e08782b6924f 0x124a4b5c07f0eb9 0x76412a4493812a) (w 0x25be03d817883b3 0x17424b8c07b0f65 0x12c4353499b9602 0x1b43e444b18966))) (q (q (w 0x2676380854c8967 0x26b24e5c05f1171 0xe244e249d38712 0x2a441188a4893d3) (w 0x27de1fb858893e3 0x27f613382611205 0xea51ac38911b5 0x28f63cb84b507c2)) (q (w 0xd7a1f2c3e50e59 0x42c049435f8646 0x290614d891e947f 0x1bba523c53d14c5) (w 0x14fc52f4a63804e 0x4c559873a94db 0x14841ad89d894df 0xec41944a718a3a)))) (q (q (q (w 0x1f1253dc58912da 0x9dc3ad4a7d8972 0x2a1e13b892494ff 0x2a3616881cb0565) (w 0x187a51fc107147d 0x1622548c0850102 0x21d43d94a938ade 0x29ee20f8a7a953b)) (q (w 0x90254fc3ed0b15 0x8cc2af4aa1913e 0xa8c2fd4ab9845a 0x283612c8a0c95bf) (w 0x15b2570c4af1101 0xfd42c5470b8e16 0x4442a843f58a76 0x29c2572c4fb1346))) (q (q (w 0x150c1944ae78df2 0x2bf61098a4895d3 0x13ac23183e11059 0x227c1224b0989d2) (w 0x29412a489f82f6 0x2c3e000863c9617 0x2542541c0a51505 0xf7c4ad4b138662)) (q (w 0x25a21efc32d08c2 0x29412b4b1580fa 0x13a42318764962f 0x2b644cf4b099612) (w 0x2b5c4cf4b198f46 0x2c2458c84b510c6 0x150413a858a933f 0x2b3c3d6427587de)))))) (q (q (q (q (q (w 0x21d4082876a959f 0x2240bd4b098856 0x1c5e00587169633 0x26d2478c1d311e1) (w 0x2c6e1448009043e 0x1a9a58ec2af0485 0x15542c64b1f8e92 0xa22590c0610b1b)) (q (w 0x2a944fa4b238382 0x14142e74aa583a6 0xe7c5054b258a12 0x1b621cfc5ef0be6) (w 0x19e41224a0b853e 0x1c00686a08cf3 0x9e415c400b8016 0xff434e400d85f2))) (q (q (w 0x2c9e11687168d43 0x14bc594c1d31589 0x242413986d89657 0x1d6c51e883c965b) (w 0x21842d5885e947b 0x28f651e8820965f 0x1d6a598c18b1351 0x8400a4b3380fe)) (q (w 0xc4413b819e966b 0x1ddc23a882c966f 0x1d9423a874a9673 0x13a42758b3907c2) (w 0x242406b87d09677 0x1e1c23a8862967b 0x2d0625a87a2967f 0x2d0e3ca84b5105d)))) (q (q (q (w 0x2d163c384651079 0x1d2a5a0cb4110c5 0x231e0bc88c700f6 0x25be3ad896f0f65) (w 0x1e025a3c0eb0b11 0x2c042f94b4988ca 0x229a5a5c83d1076 0x3fc3a088ad0d9e)) (q (w 0x2d3601088d0914f 0x229e2328ae1114d 0x229a0fac1c103e9 0x5a459b48a78042) (w 0x1c5c16e812b145e 0x7d406b82f905f6 0x1682570c9090b56 0x131c55182fb0532))) (q (q (w 0x6543cb4b4f82aa 0x16f441d4b51896a 0x2d5623a8b538b86 0x35a095c2830255) (w 0x55418882fb04e6 0xb2425a89110f2e 0x20d4580873b1102 0x842e18b53107a)) (q (w 0xf845304b57914e 0x2d545ab4a618db6 0x21f44df48a7914e 0x2b8608e8ae0937f) (w 0x229c09a84e1046e 0x2d5629e8a48914f 0x2afa5abc1bb04e6 0x55418882fb0506))))) (q (q (q (q (w 0x2af444084b50f12 0x229c3e08abd8042 0x1efc1648b4c96b3 0x1efc23a87c105ca) (w 0x2b844538b5905ca 0x229e11b84e1026a 0x1d92537c5c314dd 0x16f43c24ae18332)) (q (w 0xf8c58f4b4d914e 0x2d4c22d8ae100f6 0xec44e835d0cae 0x21445a087a31102) (w 0x64c2de881d0fc2 0x1c221aecb4d0042 0x81c488827304c6 0x18b40bc82410286))) (q (q (w 0x1ec44e865f0cae 0xc440ca82590e96 0x2a9a131c8a70042 0x1da425a8881155a) (w 0x8427082a904c6 0xd7445387870b8e 0x13842ce8a6e84c7 0x1e1c1ae85c70042)) (q (w 0x98e45382630592 0x21f436d899f1479 0x26b40d58560947b 0xf641c4804501c2) (w 0x1164408883095e 0x20f41c489e709dd 0x11423187971602 0x171c43e8731147a)))) (q (q (q (w 0x3864558240808b 0x255c0c980210089 0x6642e1835d0b82 0x1e74005404584c6) (w 0x240c2318881096a 0x2444022812b1216 0xb8c0c98021046e 0x27842e1835d04c6)) (q (w 0x12b2005c26305c6 0x4aa022c4a9027e 0xbe417d8717160a 0x4fe484891101ae) (w 0x8dc2e0826392ae 0xd7618882730016 0x1c24277c4cd1489 0xb7417182e505c2))) (q (q (w 0x2e453800b06ba 0x2c3b582e31579 0xd7600587c1114e 0xc442e0827304c5) (w 0x1dac171835d04c7 0x2e11b88a70016 0xd7656b84b515b1 0x1e5a384cab71071)) (q (w 0x20b2453c76908ca 0x612455c76500fe 0x8d403549e1813a 0x8d61548b0880d7) (w 0x27d24edc32113b5 0x16ac0fa49e789b2 0x286e1848a1a93eb 0x259a26cc4d9124d))))))))) (q (q (q (q (q (q (q (q (w 0x37c098492795d6 0x259e18f8a6c8263 0x1c2a478c30711e1 0x2bac45445078a0e) (w 0x21e630688788e17 0xbf2260c4c11351 0x136c3a448a9893e 0x134e269899e8e93)) (q (w 0x2a324a5c3091295 0xc244fc499f860e 0x28f65758a7a93f3 0x25d2536c3071549) (w 0xb1417d4a6f80c2 0x2d0a53dc00b02fa 0xddc1c4835d0cba 0x213232ec4af0952))) (q (q (w 0x165411f85cf0a2e 0x81c57f80970e2e 0x96413982790506 0x244418882fb05fa) (w 0x1b6c39e86e50c5a 0xf0236fc6df10e6 0x170436f4a8d87c2 0x614036865d09d2)) (q (w 0x61c0c7815f14f6 0x62c27085bd1566 0xf844f3465d8016 0x2a9602d89748dbf) (w 0x61432e87a905f9 0x29ec005823702be 0xc7c547465d9222 0x19764bd865c94f7)))) (q (q (q (w 0x2bac15e8a530fa1 0x2c0af865c857b 0xc8c3c6465d8b86 0x1e364ca840b0832) (w 0xbec11682831659 0x2c0af865d05fa 0x8c438b422d8622 0xb94522837d0fa3)) (q (w 0x2c11682e105ba 0x16ba005c65d1212 0x71447a85fd085a 0x1226244843e845b) (w 0xfec4ca80091549 0x29bc17f44898912 0x49409082c51186 0x28c46145af82fa))) (q (q (w 0x1222080c1010866 0x245408088230662 0x211427d85af02be 0x210c424859d1062) (w 0xe5c46141018b82 0x5f40928121058a 0x28c4ac88cc8243 0x1aea092c3b50712)) (q (w 0x29ec1e28201144a 0x12b42688377063e 0x18aa162cacb094e 0x106436884a90d7e) (w 0xb141fd840b087e 0x208c0568331000a 0x288c036888f024a 0x404090815f122a))))) (q (q (q (q (w 0x2ab4420818f030e 0x21242ce88310316 0x17044218993108e 0x40600582370322) (w 0x7d4095811d0f55 0x291414188b48243 0x64411b81210ade 0x1eaa080c1010016)) (q (w 0x24440958a4904e6 0x14bc39d82c9046e 0x21f4390859d0b9e 0x912092c00b1092) (w 0x6cc2ca82110a2e 0x19b433f82d9055a 0x185430c80010d22 0x1dec0c98799028e))) (q (q (w 0x5e4084810d01fe 0x12143e9881712d2 0x261432f88950c0e 0x1d720d9c1f30e82) (w 0x22403d8823150e 0x14bc09285470366 0x1674154873b0b9e 0x2c424887d0e42)) (q (w 0x6ce1808280824b 0x42cb85cb0cfe 0x4342188147096e 0x25a40bc86a70212) (w 0x1d743cc807b0e92 0x117423381990326 0x22544c281251566 0x1704421865f0e82)))) (q (q (q (w 0x20c43da88490b3a 0x205c42387d3107e 0x404010800b0552 0x1ec50a87868213) (w 0x8430b81290b3a 0x4a603d8a14824b 0x1e02156c74d0ed2 0x20ea162c7610252)) (q (w 0x1efc3b287850252 0x4ac55f8a488253 0xb6629782371222 0xcc43d883ed0df9) (w 0x2ea1cbc4430656 0x27b205dc0b9141a 0x10660368ac10f92 0x40c09b80650176))) (q (q (w 0x1eec16c839701f2 0x1e243a782d50b82 0x18d43d387af0ed6 0xb2459287410d9e) (w 0x1c842e781f30a5e 0x3e6010873b10fa 0x4548810d12d1 0xa34140867f0d02)) (q (w 0x20c2ca8317034a 0x842081c741130a 0x914121867104b6 0x3fc0b8861f0e96) (w 0x145428b8443021a 0x40c0d3831909f6 0x5140a385c1058a 0x173c07c82ad118e)))))) (q (q (q (q (q (w 0x121444a86cf0e76 0x197c3a081250e42 0x84154887d0c0e 0x165c37088c681f3) (w 0x1d042188657130a 0x1ec2ce8969113a 0x1dac3c3846b0e96 0x3e601080f908d6)) (q (w 0x25bc12d81471301 0x18dc32b80650172 0xb5c07d80f5026e 0x23444b4889d05aa) (w 0x205441987cf0042 0x2e63d9875b00f6 0x12dc2cb81b31695 0x1b2435386810806))) (q (q (w 0x25bc0a3824f0c3e 0x1cc44c2847108ee 0x2e407d80f50cae 0x25a444e887d0e82) (w 0x1e5c3d9875b00f6 0x1f3c41988151602 0xaa407c8779107a 0x6740cd81290042)) (q (w 0x4040108109032e 0x3e632487ba8173 0xbe413c80390b29 0x2bea01cc54d040e) (w 0x29142b1803912a6 0x1c043de82370256 0x843a089850c0e 0x40400587b50172)))) (q (q (q (w 0xb7418782bc8073 0x3ee11b826305c2 0x48201cc0b90072 0x18a2005c00b046e) (w 0xbec3e88231165a 0x40e522890905fa 0x227432b88c712dd 0x8dc09581030286)) (q (w 0xe4005819b033a 0x2e08080210172 0xbf201ccb4f033d 0x2a080c2070286) (w 0x2e2de80b901f6 0x28417b82870359 0x106020809b02fe 0x16c2000c0011141))) (q (q (w 0x1fc42ce861b05ae 0xc0418187f30f86 0x286411880408173 0x9a416e892715d6) (w 0x2e2020c11d123e 0x16740248015061a 0x1ff43f887710f1e 0x126154816f0082)) (q (w 0x249c57584cd1431 0x2cd459b826905ba 0x2acc08e800b0092 0x1b6c010887c8173) (w 0x1fec5a084e90082 0x2c55980b9108e 0x62c48f8b348173 0x1243fd40fb85c6))))) (q (q (q (q (w 0x10607d81870082 0xaec15f8a0505ed 0x286411882510172 0x9a416e892715d6) (w 0x4740208b35123e 0x170400580fb1566 0x1262d189268083 0x247c56d80991431)) (q (w 0x2661348aeb023a 0x20bc576807d0b51 0x20f43e087670f0e 0x26400a40b988d6) (w 0x2c02081910042 0x29743cc400b8b86 0x2cf416e813e8083 0x3ee08e895703ea))) (q (q (w 0x1f8c56e41038016 0x40c084c11d04d2 0x128a005c00b1212 0x17040054103897a) (w 0x43610987168017 0x12a41fd84af0455 0xe240784121895a 0x4960b0800e81e3)) (q (w 0x4a60ab815b001d 0xf9c09bc72f0651 0xda40a0413f8646 0x15941e741a786ca) (w 0x7f44d0858a8367 0x36406f8131058e 0x8ae20086a08263 0x98e3de84db1071)))) (q (q (q (w 0xa061c488bb0df9 0x140207dc5bd01f5 0x1c48882ad84da 0x1b5c1cd85430256) (w 0x24f44e283ed01f6 0x236c2e083e50b7a 0x1a07dc01315a2 0x99c36b82bb845a)) (q (w 0x95410983ed0682 0x3ec0ee80a5162e 0x16f400985c107ca 0x27a456888db127a) (w 0x3ee0098ad111b6 0x7763dc84dd104d 0xaf63dd84dd1051 0x43215fc01f1399))) (q (q (w 0x7fe12a825703fe 0xb163b584dd0eed 0xb5600983e91359 0x278207dc5c301f5) (w 0x29c473415d82ba 0x1a6426e894c85af 0x1f0426e882e85b3 0x16e02d83d485c7)) (q (w 0xbde45c84db0d31 0xc0e004816312e9 0x12b425484b90815 0x116455d430d8026) (w 0x1ef426e882a86d3 0xf961fd88f8872f 0xf9e0e089b10fcd 0xea619183a90295))))))) (q (q (q (q (q (q (w 0xbdc1c5805f0619 0xc3600983ed01f6 0x15142fc82030261 0x2fc492896d026e) (w 0xd4c08483d51276 0x3ec25e808d091a 0x4c1f6872d127a 0x28d43634109861a)) (q (w 0x1cb449e848d041e 0x2a2098c01307da 0x12e419489bd033a 0xfb43968131011a) (w 0x297a09bc93d0026 0x1bf405489c7017e 0xfb407d813701e2 0x12e41868009127a))) (q (q (w 0x4c0848131011a 0x111c25140998132 0xe6a078c0130e1e 0x1b5a07dc6310a1a) (w 0x262084c7470a1a 0x26600981910b86 0x4de286850f0b09 0x4c04c819111b5)) (q (w 0x12a204cc5c10b86 0x277a02fc38b00be 0x13743a7420f8812 0xe3c251430d8eb2) (w 0x1374400435391aa 0x128a1c7c0990f5a 0x1cf447c83fb01f6 0xb8c2ce85d30e42)))) (q (q (q (w 0x11f422c8601085a 0xb1416981dd0c5e 0x27944a384f70902 0xe5c1c788db0026) (w 0xe9446a4431857a 0x10ce103855e874b 0x4c169819b0589 0x16fc2184447871e)) (q (w 0x10143e2443191b6 0x4c21883a508bb 0x138a1d2c8db03ba 0x115a218c62f0892) (w 0x236c1a882d901b2 0x1a2435f83be81b3 0x181449582b30f62 0x111c1958999071e))) (q (q (w 0xb66009819b058a 0x1e2418084b70dc5 0x174412d81a30f5e 0x112c0b985f10bde) (w 0x195c47d87210486 0x1a2c34288dd090a 0x115c07982b70d12 0x250456081d305b2)) (q (w 0x158c2c085551442 0xe3c46d86050c02 0xddc0a1844707b2 0x1f1420683f7061a) (w 0x1e2216cc1dd0026 0x9ec05d87af00ca 0x14cc07e80f7034a 0xb1409c85050a5e))))) (q (q (q (q (w 0x174c2e882b70566 0x21cc46086370336 0x74c22586770cf6 0x81c10d89411582) (w 0x4455182d90ab6 0xfcc1fb830d01b2 0xaf41c786050c02 0x129c2ce844709ee)) (q (w 0x4c27183530946 0x13dc0ee88db08ba 0x28bc17140d98026 0x4c0ee843101b2) (w 0x6bc2df85bb128e 0xfc206cc3a511b6 0x4dc21c413985a6 0x13dc06c801301e2))) (q (q (w 0x136c40140f18026 0x137a162c0990f5a 0x6d420080cd02e6 0x24844cf828b13a2) (w 0x140c17c82790512 0x68c10382250632 0x18042f8854f0a96 0x26400984e10c0a)) (q (w 0x152448e41738b3a 0xc3c120861305f2 0x5cc2b1858904b2 0x1a344bb873d11f6) (w 0x1c84391862d112a 0x18042ce85cf0e56 0x1b405289390c0a 0x4c43a3897d0a5e)))) (q (q (q (w 0x236422c82c5076a 0x252417b801104c6 0x3c449e835f091a 0x50c06c89430026) (w 0x277c2518377094e 0x105c38f840a8263 0x28e2098c0f10262 0xaea0b9c0d9146a)) (q (w 0x9c296853b0a7a 0x2642e2897d0696 0x5cc09883e709fa 0x24f4009835f091a) (w 0xbda098c0d901e2 0x3c402f813113be 0x10d453c405f81b2 0xdc41b2896d07aa))) (q (q (w 0x13f402f84170932 0x264247848d02e6 0x364078835f127a 0xfb400984f70026) (w 0x18ba02fc0d90026 0x15c431740d9870a 0x11f406c83470402 0x25dc2a540d9811a)) (q (w 0x4c611a8a9c81e3 0x111c0b9c5bb128d 0x90c0ce89ec846b 0x158c38e89f284c7) (w 0x23ec28e85ef03a6 0x1744390872310ce 0x181430089790a5e 0xe3c0ee805f095e)))))) (q (q (q (q (q (w 0x16fc15e84fb05c6 0xe5c25e82e30b3a 0x8d40b9801300be 0x1ce431682628577) (w 0x161412c85630bde 0x4c30286010b16 0x1292131c05f095e 0x174422b872b01e6)) (q (w 0x74c131852f06ce 0xb161c786050c02 0x1a3415a82791119 0x174422b872b01e6) (w 0x27cc389852f06ce 0xe3c3028601058a 0x1c4c4f942c58b3a 0x174428b852f04c6))) (q (q (w 0x1cdc39e88730b26 0x15642b185ef0e62 0x180416283fb0936 0x12e419484af0c0a) (w 0x167425d81dd0c5e 0x17c00984bd05c6 0xaec0d785bf057a 0x1b120b9c173046a)) (q (w 0x247c05441dd826e 0x66c3bf4235833a 0x17c0ee801284c7 0x260c187804883bb) (w 0x4c25e8099046a 0x16fc2dd819b00be 0x12f437e839b0a86 0x126c22b83d5004a)))) (q (q (q (w 0x13941c581dd067a 0x12e425d81370652 0x13cc0b9801300be 0x276a0b9c05f0026) (w 0x2642e2833f0dfa 0xca446d803d097a 0x17c25c84bb127a 0x2a204cc1730026)) (q (w 0x158405f80a98492 0xe243e482d5065e 0xf425e856912ce 0x2644c684b90652) (w 0x24f446d805f0976 0x1582009c01302e6 0xf4202fc32f0152 0x2b4400940998936))) (q (q (w 0x2a64c581848027 0x4ec09e80e90069 0x2fe13d8980806b 0x612074c2190a4d) (w 0x77609381738146 0x22da11ac01310f9 0x298427542bb824e 0xaf600983e100fe)) (q (w 0xb1600981d30cf1 0x4c1f0887b1405 0xeb41d8820085ab 0x4c470817685b3) (w 0x9ae13583f485c7 0x20b217bc56f144d 0x2bfa180c8230c1a 0x1d52186c7ab0c1a))))) (q (q (q (q (w 0x2d521a8c76103a6 0x77c24143538376 0x5340d58a0486e3 0x182c417414d82a2) (w 0x238458c41519046 0x28dc483438f8026 0x2c9a1cbc91f04d2 0x15bc54543a584e6)) (q (w 0x7e00f882c875b 0x5da1d8c0131499 0x4c0bd41778026 0xefe009843e82f7) (w 0x13a21e8c01309d9 0x4c0bc43e78026 0xfc600984ea82f3 0x1112205c0130885))) (q (q (w 0x4c22044178026 0xf0600983c08863 0xef21e1c0130785 0x4c1e243bd8026) (w 0x10fe0098968878b 0x235a220c01312c9 0x4c44044438026 0x111e00988d0888b)) (q (w 0x1cea225c0131355 0x4c32f445d8026 0x11c6009874088cf 0x227223bc0131345) (w 0x4c30344818026 0xe0600983808907 0x22b2244c0130e4d 0x4c518448f8026)))) (q (q (q (w 0x5600980148933 0x221a24dc0131105 0x4c04144a58026 0xcde00983368107) (w 0xea25bc01310f1 0x4c50d403b8026 0x136e00988be899b 0x172a26ec0130e7d)) (q (w 0x4c43244df8026 0x13a60098ae489c7 0x23c2275c01311e5 0x4c53644ed8026) (w 0x14560098b148a03 0x10ba28bc0131675 0x4c070442f8026 0x14ce009889e81c3))) (q (q (w 0xe1a2a1c0131519 0x4c4df43878026 0x153e00989a68a93 0x2c62005c0130015) (w 0x4c09045978026 0x4860e984408027 0x1eb22d1c6d30815 0x102a098c8750262)) (q (w 0x180c08281d30cfa 0x15cc55c85888b5f 0x1ccc28089028ae7 0x27b41ec8acd1116) (w 0x2a6404684f70b5a 0x16b6136827304b2 0x19542428a070481 0x172e30187bb02f6)))))))) (q (q (q (q (q (q (q (w 0x136411280510399 0x201c2fa8a330482 0x121435f88110ffe 0x19540e988fb0d9e) (w 0x5ec22086510ca6 0x2c4a26cc3310c06 0x125c15c84170b22 0x90c33b88c10d9e)) (q (w 0xcc426c87ad03a6 0x11043d844d98c06 0x4843d945d38ede 0x172c2e984d91006) (w 0x271402f412193da 0x158c09083890f92 0x16144bc828b053e 0x12bc25c84f30b6e))) (q (q (w 0x16ac2f1859b0b5a 0x9640ce85b9131a 0x180c48f80150622 0x66c2dd81910262) (w 0x135427b41218b7a 0xc44090853f0b06 0x16141d4848c8243 0x4842ee84f509e2)) (q (w 0x9c0f341218b76 0x6b222fc45f04a6 0xbf44da82f902c6 0x117c05781e30062) (w 0x2a7c02187d1069a 0xc3c05889670b0e 0x16ec2de8191033a 0xbac17882ef0b72)))) (q (q (q (w 0x1402021c1210bbe 0x1d7c00a882700fe 0x9dc13483d907da 0x4dc41a880904b2) (w 0x16e4021884d15d6 0x10e30185bd0b76 0x2be198807f0b5d 0x48617782eb1431)) (q (w 0x78e1288a6304a5 0x19ba1a6c9710eb5 0x19ba246c31105d6 0x242408644d98382) (w 0xc4454b848d05d6 0x123603e817a821b 0x13c62f485e702c9 0xf0a1c1c383068d))) (q (q (w 0x24bc1e145018112 0x16b6550817a8a7f 0x34434e45af80f6 0x248c1f845cb8822) (w 0x4ec06381768ba7 0x225423340c781ea 0x17760048af081eb 0xd961b583650df9)) (q (w 0x2b222f3c16114cd 0x13ec3a245e983be 0x13ec42f45f58b0e 0x1b0c44a81788bf3) (w 0x1f429f848c8c03 0x154035453f8c06 0x2bba02ac3d30186 0x1ae10f87a90006))))) (q (q (q (q (w 0x30e10f80610605 0x238a181c0ff0a7d 0x18041e04605897a 0x128c3a183770286) (w 0xc0e19883028947 0x105a300c07b02f1 0x43c24746078da6 0x18a633284768c33)) (q (w 0x1d343b480ff0919 0x20f2315c19d0336 0x902318c60913ea 0xfbc2c444338866) (w 0x192641a84d48c6b 0x19763d9834d02f1 0x2a232fc53d0b15 0x28aa054c21f0f52))) (q (q (w 0xd3a12fc21304be 0xbac188434f8052 0x19b638084828ccb 0x90410f825913dd) (w 0xbec242820700ba 0x5ec13c865505f2 0x1de409882d3085e 0x1ecc3f7883b1006)) (q (w 0x19f607182888cf3 0x4c233fca570899 0x77c58b46818332 0x1a4614f88b48d0b) (w 0x14b234cc2ed0621 0x1a7612a858b0796 0x240c4fe853d03b6 0x1aee4c385fa8d43)))) (q (q (q (w 0x1712362cadf1489 0x25643c646c78b8e 0x15dc1c8802102be 0x23242e383110d8a) (w 0x1b261348a2b0432 0x2aac24d85e10a91 0x133c3f345499062 0x23243648549097a)) (q (w 0x1b142bb82c9072e 0x17862e382690622 0x1b26265853b153d 0x1b242a4815f0041) (w 0x1a840dc82a30bfa 0xe5c4fa88350bc2 0x1b1c13483110592 0x178615185fc8a93))) (q (q (w 0xc4441a86a10d92 0x189c51646a184d2 0xbec0b087e7097a 0x208403e842f04f2) (w 0xb241cb87790d42 0x1ecc0ce875b0622 0x1b142e282690322 0x18c413488310622)) (q (w 0x15242e388030c1a 0x132429d8a5e872f 0x7c450745498996 0x14b41b1834e8c63) (w 0x14f40ed865f04aa 0xe5c2d5883a869f 0xe5e289843c86c7 0x28aa350c57f1455)))))) (q (q (q (q (q (w 0x86c2ad86c98b02 0x156c13486a10b16 0x9a451546a18436 0x1b5e11a88888da3) (w 0x5fc0be85e904a9 0x174439082350042 0x290448f82fb0592 0xd4c52489030a5e)) (q (w 0x1a84368821304d2 0x20f41cb86091602 0xd8e363817d86c6 0xe5e10981210621) (w 0x117a2f4c269106a 0x20ec13485e902ea 0x1b420bac17d06c6 0x5d60ba84fd0436))) (q (q (w 0x245c30682d50f65 0x13cc2b288311042 0x16120bec4af106a 0x12740be82d58a46) (w 0x9dc17d875b0286 0x29142128311053e 0x17fc2fd883b0d8a 0x5d4535856f0b56)) (q (w 0x11720bec95709fa 0xb544ab436385a6 0x17a61be865c85ab 0x2c042ca871b112a) (w 0x50c13c82771076 0xbf417c83110b72 0x1fbc5358553089a 0x13f44ab84f902ea)))) (q (q (q (w 0xb4c25b46a182fa 0x1e5c0c987791566 0x1b162e38831096a 0xddc2c382590865) (w 0x1b042e883c10a5e 0x119c24087210c5a 0x1d6c03f82d3046a 0x66c1fb88210ef2)) (q (w 0x1972219c3d907da 0x62c17d86c78286 0x1cf40cc859504f2 0x1b9436d8779112a) (w 0x20c436283f111be 0x20f458086090866 0x1a8416a887f07b2 0x5d43f78a6b1006))) (q (q (w 0x5f44ab84fd09f2 0xb561ec849a82fb 0x16ac4fa89071565 0x2d4441e44338622) (w 0xec24d82770866 0xf6453583f71062 0x168425546a182ea 0x12d43cb815505f6)) (q (w 0x20c453d803b095e 0x233c36344ab87b2 0xfce1f986490952 0x119c44a883d0956) (w 0x1d6c03f83c106ee 0x20841ec84810d82 0xfce1bb83f28957 0x10cc01d85811421))))) (q (q (q (q (w 0x225425583f31062 0x1d6c03f83c108ce 0x20841ec84810d82 0x115622a88368867) (w 0xfcc41884330935 0x1a843ad807f0782 0x119c24088950d82 0x5d43f78a6b1042)) (q (w 0x1b1c45d43f387b2 0x1972219c835119e 0x19ba255c14302be 0x5b408b81c1045e) (w 0x20f420e84b50f2e 0x10cc2558299094e 0x119c01d8895095e 0xf640ba87ef14d6))) (q (q (w 0xfbc1f588350aca 0x45e1f983ed1062 0x964120807f14fd 0x1ba4549820702db) (w 0x5d43f7817d14d6 0xbac4cd883a845f 0x27fc48183110592 0x5b42c582998a5e)) (q (w 0x119c31682350e42 0x18b41178207042e 0x5d43f78a6b08ce 0xa621f5c1171042) (w 0x13b422a42998afe 0xfce1e2832b0486 0x9641f98a291665 0x156c1bb82990b16)))) (q (q (q (w 0x8bc1f58a090ac2 0x1204390862d0d82 0x29ac401823508ce 0x1fbc410811702fa) (w 0x3442f4422f82ea 0x16e413f883b1242 0x72c0e8883713a2 0x1fc145824309da)) (q (w 0x5b43ad8903040e 0x964136827704e6 0x18b440188151066 0x11c44c28467112a) (w 0x3460ba87ef14d6 0xa640e082310cdd 0x20f4068858b0b12 0x8d43908839022e))) (q (q (w 0x5d44108a6b045e 0x80c54a82f281a3 0x162c1888907089a 0xbf214cc9f50b56) (w 0x9dc0b682070956 0x18b408b80d10532 0x29ac1178467112a 0x3460ba87ef1042)) (q (w 0x1ea417e89b51395 0x5d41cd83d3135a 0x162c2c2823301a2 0xf520b6c547022e) (w 0x8b2117c52d086a 0x240c2e2822f067e 0x8cc0be82730b56 0x3440b685850b16))))))) (q (q (w 0x12cc276416d822e 0x1fbc40185b9106e 0x20e42c5825901a2 0xcfe0ba811702da) (w 0x15540ab805f07a5 0x22e414289b505f6 0xcbc2e2822f0696 0xcfc54382731206)) (q (w 0x3440be816d1072 0x45c2c585850466 0x29ac58086d680bf 0x14e441d852f02ea) (w 0x5b602f83110592 0x16240b6856f0531 0xb6c11702ea 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,163424407602926079720237907974),(3,1026919682631073927),(5,16644497536),(6,11437746971725126746134),(7,1116972981198831736),(9,61056436064227560388222998),(10,11677450286),(15,1135043459364593742),(16,1294399),(26,25577393810344079191474197003519500690074068238353),(28,9335061425271912726672),(29,576514084792041534),(30,1026944424931369167),(32,9150593952648576835612),(33,16711950465),(34,9298167931629888307354),(36,76171477274750966398550184),(41,126033247002113479417102347),(42,586846450401634976841080094856),(43,100617126535338),(45,936862535571259531),(47,1044952773508989014),(50,16616688715103144019930474951534026758),(52,1000293334364073782189368819741),(53,70730646913613844503167147),(60,100948516031621766676881415),(65,576524530555174974),(70,123709823844559),(73,14351864145614343323654),(75,9298276004824792498293),(76,8154411254464099434638),(84,4746613740603850056077746822660248),(87,21435890738124688538264389997746659345),(88,963870386419859607),(92,2810206990353453234079735559823031657971564569),(93,10036073620558334492680),(94,1288077325875011598),(95,16616688722534109170631126697411428358),(97,1053959972227219627),(99,708186330525516752222712700947),(104,963883582169808982),(106,127242468005662085500534803),(107,1026921332368310440),(108,614089292290179704302402666703),(112,18740121303150102636085262),(114,15637799081),(116,8486322025255373201542),(117,941366132178387096),(119,819742004069523484),(120,1860046026913366090),(122,19261292606),(124,8486430102296889712670),(125,76171477274750968546287816),(128,352283),(129,139103322128586),(132,76171477274750968546296008),(134,1139547607137648815),(136,3416427),(137,87421443268750),(138,118209916428351),(139,963885231437250646),(140,101717040644242),(141,968384981230633102),(142,1499305),(143,14832722098),(144,9187505471139035340972),(146,1116977929001156728),(148,1116980129165262968),(149,128655142854830),(150,12618009843415447429145),(152,963870386419859479),(155,1876176),(156,8301746468434701901854),(159,76473708711639127751762120),(164,19948530537361227068293126),(165,120960642089162),(166,792729752221999238),(167,9150548918297141125175),(168,1135030265225158734),(169,12349464745),(172,116009148244110),(174,113810125013131),(178,3166841946425577600608726120151796729356886022),(181,932332543839166510),(182,8523359632441440469078),(185,932332544376094855),(186,117659959418966),(187,1288063580369010710),(188,1288063580369010702),(189,1288063580368977934),(190,124808932540502),(196,1237139),(211,7416487435122425118868),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,1859799),(216,1044948926627971215),(217,1026937277166207174),(218,14905419600110310195234),(219,1058471271187734682),(220,12416622746),(227,194620672491619),(230,2089335797133173826439968242941962),(231,13208413748962376736809),(235,10847144907794660253702),(236,792729753027199111),(238,968387730009702535),(240,819750800968704134),(241,8597218666330316988586),(242,16980467937),(243,1035927981128999046),(247,891425031574011810672575840326),(250,16980574381),(253,3187027),(255,8412548562510410989710),(256,9150648036531136757960),(263,14765711507),(264,1342130966025822218),(271,1053937981860438154),(275,116009685147786),(277,2028456387020017684960776139390982),(278,16980181173),(282,27717009470),(295,123615100178952994481725446),(303,1433773),(305,15369773080),(309,127007083323537),(314,136903090577553),(320,8670996649171406602394),(324,100067639189650),(329,262473513392650549699564290058),(342,1013423728028475565),(349,968372336846889098),(350,38689205310393034637434897),(351,916151798998420677817390448690),(353,15839592623),(354,38689426536200734379425806),(362,941322697374892094),(363,7637740263871517638790),(364,9150621013833391120584),(369,18740416487081879984619542),(379,139103993143472),(384,1117015866715676750),(385,319419663185576987853664231441),(390,9150593965844059193473),(397,1458333),(411,4464634540575601393744),(412,12027664488512367419398),(413,12027736546106405347334),(416,113812943519879),(419,1040449725382910154),(422,7895918111459421577231),(423,69823804974949733324153001),(424,8486322008206566809616),(425,1135035764461404329),(426,11745312907),(430,76169927396920719559073873),(431,123709421117645),(433,38690090862199910749888537),(434,129207180583113),(436,123709822804049),(438,12987052816778924646425),(440,1040428282691068039),(442,129206710821018),(446,1392799),(448,100957481266335730660638790),(449,1040449725382910157),(451,12987084357369814777885),(454,9335169523212271427798),(455,195613266623577170262318374934),(458,129204563075226),(459,1121521663353413803),(461,1135035764528775371),(463,517250467903347457704092858406200857395266),(465,126034501605920164077453324),(466,125356406612139),(467,1116992771535577142),(468,130306893594829),(469,819754099772031030),(470,139103993364680),(472,38690090862204860565749816),(473,1139547059328016539),(476,1666400589724794962),(478,1504246261309063238),(479,1540279456911474758),(480,1504246261309063182),(481,1504246261309030414),(482,1504245711217672206),(488,1585337444088873040),(493,125359158403281),(495,4722803379867558158358),(498,1666447868389318759),(499,1585337444088905816),(500,1026944424327389391),(504,1585337444088905808),(506,127007083331729),(513,1522263958689046546),(515,86871687036958),(517,1540279456911376406),(522,55011991501149145550733358),(523,1540278906820018198),(524,8670983111430730276879),(525,136355885244596),(531,932336942758183047),(534,16980345037),(535,2066283061724846432270),(536,1540279456911474710),(538,100067437764751),(539,1630361895893024810),(540,8412728726839155613899),(542,8053899350),(543,576494839244439566),(544,1771099121151404851214),(545,2066283061724846407694),(546,576514084792107070),(547,563016479780880440),(549,4722645736836559159318),(550,12416630954),(558,4722911482202137542712),(559,8486322025807343861928),(563,28992077886),(567,1302571),(568,28186771518),(571,27918336062),(573,1026940026482163865),(576,28723642430),(577,28455206974),(578,3481903),(579,8634071633625827606666),(580,38690090862199362336251929),(581,1121521666105114777),(582,10551893428619366809617),(583,576494839244472342),(585,96218677239953),(586,129207180632271),(587,3449191),(588,1504253408134668358),(589,576514084523606078),(593,42041460300844690331594608130826428430),(594,4722848424659320815654),(600,123315045737123898500644930),(603,4464634536726706651192),(607,15772016794),(608,833265998299873343),(613,1139536065151606984),(614,1288059732078313497),(615,74962440774666399421923513),(617,7140032177226189398194074076061783),(618,125359426871496),(619,10551974489564368805902),(620,12215230634),(621,198094285300995605387404460046),(622,4722929496601989447742),(623,563016480049315900),(625,544988887132012606),(626,118211393175753),(627,1049465720797520014),(628,4722848424659589251114),(629,4722645732437975711782),(630,4722830383871055749134),(631,9335169495721728966829),(632,25943092630849457471620001501736549265350976479238),(638,1917155),(639,95667914006583),(640,12322785372643577421855),(643,37480722140563735033741346),(650,4722722301327148498961),(651,871584748658467005222938746972),(659,8486322025257252274310),(660,128106460790951),(665,18740084387141758056841230),(666,1621353597059530792),(667,29319698108434588064948238),(671,38990809517446439962329105),(673,12322861933837510909966),(674,1117020816129196200),(676,9335092958170382573744),(679,4722929486155286560797),(686,1062978720112394410),(690,125358554357967),(692,76171514168238016722231500),(693,8560316192426536075464),(694,1639378441399271468),(697,129206576562349),(698,14094516383),(701,1135037413930541228),(710,1067466375008968842),(715,10551893428620440625174),(721,1932092624492609558),(723,96218878656654),(724,26599578080276728162492430),(725,2072825),(726,18740121303150102636052494),(727,18740121303150102636052497),(728,309521584107469920160161439769),(729,10335526995),(730,136355885252788),(731,138554908508340),(740,96218408689806),(741,16617236416925606785221221818539524102),(745,1508776250423607376),(749,963853886832238615),(750,96768768565387),(752,139102986379445),(755,1053955572636999818),(762,13356487641243470061610),(763,129757473267881),(764,1117021358502240355),(768,10551816859179364335633),(770,16980418785),(771,1932092074401251350),(775,1801510777770672224),(776,12349448363),(777,1053943479552794762),(778,14499438098204019736582),(779,1135043456143368222),(780,4722758330125778149402),(781,14315123789751604543522),(782,3416435),(783,14942159955973048975366),(784,15089733908562725388294),(785,15089887040847405711394),(786,118209245438111),(787,134704537428114),(788,576524529481269298),(789,708169710304366847733207916572),(790,3547439),(791,1026944424662982860),(792,259998239548003133278443110434),(793,14499591230488700059682),(794,129756265054353),(795,3514641),(796,14647165183078376472610),(799,8634044613675988443274),(800,153521189446297461233054695446),(801,3449113),(802,3514649),(803,581900130484441677369288286342),(805,3416349),(806,3547421),(807,113813212414094),(811,3514655),(812,819742553758810166),(813,14794739135668052885538),(815,127007553093801),(816,3187015),(817,3186983),(818,16711590064),(819,819708464468508697),(821,14647165200672710262850),(822,24361566270),(823,12215287978),(825,129204428857486),(828,41210814483072995910011035770469990414),(830,116010692018355),(831,9335169495721661857965),(832,963870386419802135),(833,84672529907846),(834,1040445325121503367),(835,129758144512175),(838,3547447),(840,16443154591),(841,3350841),(843,3318087),(844,11812544665),(845,14942313105852063088706),(846,70126220951337872997605542),(847,1035908187906162790),(849,136355885244595),(850,1288077325875011610),(851,15052993570294320398402),(852,29319845722928921511976982),(854,8265136727411349717136),(855,1013409983393947694),(857,13318999609771288756258),(859,15839584425),(860,3383631),(861,139104060088490),(862,1135002771730112558),(863,3481935),(864,3514703),(868,130306155077802),(869,3383639),(870,8597119600884155211944),(871,3449175),(873,3514711),(876,1026919683100868776),(879,100949106403997718168084494),(881,2454431560583041301546289728946210),(885,9150593954294085918775),(886,113643749973274491781316633),(887,1049465169229701254),(893,129207784136843),(894,129206576603334),(896,3481963),(900,8634085150470546735193),(901,8560325194677115814022),(902,1053937981860438171),(903,123708951314630),(904,11745468563),(905,15570960559),(906,13023977843318680387640),(907,1026919682631098536),(911,1728659),(914,118211057238163),(918,1035945575999725773),(921,927840490828922958),(922,23879015370797896071069710),(926,3383667),(931,1135035764528775372),(951,8486430115490425069607),(966,8634040110076361064586),(981,1008905284121591904),(994,125359426797777),(996,129206576603278),(998,139103993348139),(1000,1067478468093370536),(1002,134702389682322),(1003,14430060691),(1005,125356406571176),(1007,936862532081139847),(1011,16980541665),(1076,3383583),(1077,6715263390866586460175),(1078,2941231),(1079,9150621011629736509529),(1080,6420237140058287759494),(1081,3449209),(1082,963870386016215063),(1083,69518842685763405895426071),(1090,3481959),(1093,1035926881885814886),(1096,14362951839),(1097,15975159617400802197518),(1098,3547423),(1099,129204361674894),(1100,91277699689437103546294314),(1101,1261611),(1105,114363101986887),(1106,129206509420686),(1107,7895909108658951888924),(1108,14832722090),(1109,9150512881256066572303),(1111,1035927977034801206),(1112,139103993397456),(1113,139103993348298),(1114,1458335),(1115,98416425255046),(1117,1026935627563204762),(1118,3514721),(1120,3449143),(1121,1008886590141939808),(1122,6715398548333900587023),(1125,1026934528051200142),(1127,14765605023),(1129,84629271881429188815798289),(1130,1053963273178300620),(1134,3383607),(1136,10588710352276196474902),(1137,16980418780),(1138,36573216146140614382264334),(1139,788210208669253766),(1140,129207784562858),(1141,10588710352276196573206),(1142,7896026205551691227270),(1143,819735405792378934),(1146,139103523545288),(1147,2892119),(1149,3416445),(1150,932341340804694166),(1151,932341891634380959),(1152,9150620988537844391975),(1153,963869287847886934),(1154,14315123807345938333762),(1155,139100637462681),(1156,2072805),(1157,1135006073687965820),(1158,101716369547388),(1159,8707872122370828664976),(1160,1507501),(1161,12349489325),(1162,10671538318),(1164,129204428857510),(1165,96217938968715),(1167,1507503),(1171,1117022465396441256),(1172,1134993976173994014),(1174,1135030815182258254),(1176,963870386486960267),(1177,138555109933185),(1178,1117015863494451230),(1179,1117015865105063990),(1181,62871780463815627174445190),(1183,963881381603262606),(1186,1013423727357304998),(1189,11437373169657520111647),(1190,927821796849270862),(1191,15839592617),(1192,13208332681418425950255),(1193,1053929181136314398),(1194,1053965465020031072),(1195,1884387),(1196,1654931),(1197,38689205292383034577305622),(1198,117661301424274),(1199,1117019166458519654),(1200,96768768598155),(1201,113811266068619),(1205,8264789916150080593935),(1206,14564270256),(1209,136355885252787),(1211,3383659),(1212,9298212983021070164176),(1215,1261619),(1217,1116994424628682904),(1218,3449203),(1219,16443154602),(1220,1612416766616059942),(1221,963870386017198219),(1222,2040035),(1223,1302579),(1224,9298212957179056849065),(1226,1053957775351300234),(1227,2535600817008393658009086796701713),(1228,1392691),(1230,1914089222441812010),(1234,1049453076279795854),(1236,100067236364351),(1239,417835),(1240,136355885293748),(1241,968387732895285383),(1242,1392787),(1243,5111721882245221256176910359224463),(1244,8486511180284925698087),(1245,14765670559),(1246,1135035762850996366),(1248,10335936651),(1249,819750799357239312),(1252,203419986853986),(1254,1666395640982986802),(1255,1135037413930401964),(1256,2170465435547780508135207559380998),(1257,129206576603271),(1258,139102986346675),(1259,76472970774312289354465422),(1260,1621361843598065704),(1261,1135035764461805769),(1262,16979501149),(1263,14765670547),(1264,932332544376094859),(1265,711647911263723535),(1267,12322888959833724805134),(1268,129207717453959),(1269,1441849),(1270,927828394320977935),(1271,1116992774958588056),(1272,76171514168240217020301483),(1274,2072749),(1275,129757473013905),(1276,11437373169657520209951),(1277,12617969311018801094687),(1280,6715398552734161813527),(1281,10551893428619366842385),(1282,792729753094414482),(1284,129207784284330),(1285,1103507265045233832),(1289,129208186962093),(1291,2068998919981883390543564107759622),(1292,8412526042313250930856),(1294,14764564507),(1295,96218744242310),(1296,96768768688283),(1297,15772434637),(1299,15839338672),(1300,15570960529),(1301,11812593834),(1302,1139541012618297550),(1303,16980467932),(1307,11812593837),(1309,886441239088981087493326430306),(1310,121510599196848),(1311,117570471175457090184601610),(1312,12148170927),(1313,810742502202261534),(1314,139104865845428),(1315,1139539913844588713),(1316,1135035764528513196),(1317,1666400588180938805),(1319,111062688153747),(1320,12416639146),(1322,101716571013289),(1324,8744783635362990448843),(1325,12416622762),(1327,1044960472976752816),(1330,69520060742900351029821599),(1332,1008906383766847551),(1333,963870387493060671),(1336,108816532174561988472799270),(1337,6715425585332479049791),(1338,129207784521903),(1339,1053969871657287846),(1341,1008923428546789520),(1342,125359426871505),(1344,9298203945031932674214),(1345,1040445325188653191),(1346,792729753027223687),(1347,15570952337),(1348,96768768532615),(1349,139104060473544),(1352,122406174417886809864421391),(1355,16711549097),(1356,1026944424864317652),(1357,16980541675),(1359,127558450012336),(1361,14765670557),(1364,9150404799260976144438),(1367,1135044010999939241),(1368,5829855740962542395422),(1369,1117015867252736089),(1370,7896134288640320413774),(1375,98967926063134),(1376,1013424825727049743),(1377,1121498023584841758),(1378,1612347497450889254),(1379,255044967790932805512935759894),(1381,14094123101),(1382,100067639173174),(1383,7600878300365559554063),(1385,1058471270650429582),(1386,100066228879376),(1391,139104060121269),(1393,96768767614991),(1395,123323642009937538569273382),(1396,1049464071731642537),(1397,1876144),(1401,14094123083),(1402,86867861291024),(1403,16980476129),(1404,936862533691826311),(1406,9298212983017580126379),(1407,1116991675178483832),(1408,1135024761962668118),(1409,255044967790932804962105868305),(1410,139103993348251),(1411,1058470171273412785),(1413,932341891634348167),(1414,15772025007),(1415,10219793473103403761670),(1416,36574286124867378768969753),(1419,932341341542989959),(1421,8633895980596311998636),(1422,747734524181750261565106610190),(1424,130305953980587),(1425,100067572031634),(1428,13208350699117684908079),(1429,13208918154320001032239),(1431,128651182932074),(1432,100067236323391),(1436,9150512885652569923662),(1439,9298275989428407902297),(1440,9298275991627162722397),(1441,9298086840441269624910),(1442,9298122867041077305433),(1443,8707795544681401778328),(1444,8486186877131357364311),(1449,12281905238),(1451,138554170466473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2517968 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ecc1a68b1d02f5 0x18b444a85d1029e 0x20ec11a84670e42 0x166c2fd8b00829f) (w 0x9642bf8277029e 0x1fbc535880302da 0x14e441d852f02ea 0x125c238414f80be)) (q (w 0x1bf20b6c8391652 0x120c442851f0656 0x17c297816d01a2 0x53c41b880303a6) (w 0x5d453587ef022e 0x273c2bd83a880bf 0x20ec021883081a3 0x1c3208bc6090c16))) (q (q (w 0x2b7c52d81b90ade 0x19e43e685ae829f 0x1d6c3d9834d0262 0xc440ce82590322) (w 0x1fbc535819b029e 0x20c44fa817d02ea 0x20f42d5883b0c1a 0x4620b6c05f022e)) (q (w 0x87c188800900ba 0x240c337856f04e6 0x16ac4fa816d148a 0x5d402f8117107a) (w 0xbec38682f880bf 0x5b638a8386822f 0x28aa0bac3770781 0x55c055417d95fa)))) (q (q (q (w 0x2ae12985dd140a 0x247a117c9290f7d 0x794408423385d2 0x204425e89368533) (w 0x45a197c80f0c12 0xca44b9896d04d2 0x24dc404808d0842 0xcbc2fe85770af2)) (q (w 0xcfe40786091022 0x2b3413489d5022d 0x133c188434d8af2 0xcbc2fe833f069a) (w 0x203c30488110aee 0x1824408893715ee 0x203c3048299101e 0x11843534299926e))) (q (q (w 0xac45b432f88b6 0x243a19fc897072a 0x2904054434d8aaa 0x17ec2b780a98382) (w 0xbf415d82890faa 0x262a1d4c2fb01b6 0xbf41d480610236 0x2032030c18b0302)) (q (w 0xbec10e8279139a 0x16ec40583a705fa 0x200208dc98b0b7e 0xcfc1c487e9057a) (w 0xfec25683770152 0xa2415d805f0862 0x1d540c080f301b6 0x1cf408d86cb031e))))) (q (q (q (q (w 0x1dcc33383870db6 0x64440284b50c16 0x18440881870f22 0x18617e82fb0316) (w 0xa64054c5ab1021 0x3d40bc40db8c16 0x48c1aa88ee81eb 0x18447e411b824e)) (q (w 0x182c25a803a8303 0x6060af8180857b 0xcfe00280030f19 0x12021d4c26703b1) (w 0xfce19883eb8b46 0xddc036815f127d 0x10ac35c83bd13ce 0x62c3b9441d8662))) (q (q (w 0x10860c888050cce 0xcda219c15f097d 0x188429786a70b3e 0x9341bc837f0a5a) (w 0xbfc2a1832b065a 0xfec071806d077e 0x13f44ca80c502b2 0x1e4219880d0f1a)) (q (w 0x201c0af8355046a 0x1ae421587c70ffe 0x202c2dc880f0d96 0x10841e886db083a) (w 0x64440280db07c2 0x1e656a81811002 0x1e402f81271229 0x10244dd40c58142)))) (q (q (q (w 0xddc392441d895e 0xfc436d86b90a86 0x105404a8755083a 0x46c477818500da) (w 0x17c062865906aa 0x604400823700f2 0x1e60c8880501b6 0xbea062c59d09b9)) (q (w 0x12f42fe84a70d46 0x46e2de800a81b7 0x19b42a841818c06 0x87610e82fc882b) (w 0x1d921a2c3450a59 0x206a20ec74b05a6 0x108618a83190a96 0x584215c71f1329))) (q (q (w 0x81c26d44338012 0x12ae4c6855a88ab 0x1102259c6bb1489 0xf6c51e44cf80f6) (w 0x147e13086d889b7 0x10c22a8c9551085 0x11c436784450b66 0x16861348aea8b3f)) (q (w 0x54618085ab02a1 0x94a180c60b0f81 0x2a240d44397872e 0x9a4053825512c6) (w 0x8405389150312 0x2924297816c8353 0xdb20b6c603105e 0xa8c45e85fd095e)))))) (q (q (q (q (q (w 0x80c2eb87330e52 0x4a1b6c6030a5e 0xdb42c3858d02be 0x17c082816d1456) (w 0xb4c48f81151306 0x1e54301882d1672 0x1ddc0c88823030e 0x9a44b082a90316)) (q (w 0x2534388812082db 0x5b41cb80a1123e 0x2c341348961104e 0x5b601081a904d2) (w 0xc440d4c15f0981 0xfec2ba436d8552 0x1b2c5988771025a 0x61c3c783870db6))) (q (q (w 0xaa418381910fe2 0x1af42d845758c06 0x16ec3fd858d85a6 0x1ff41548b310ee2) (w 0xe242ba45a3860e 0x1fc42d1805f0ffa 0xaa40c3878f0322 0x168c02f8465060e)) (q (w 0x61c3c78b310ee2 0xc1c15481910fe2 0x166c1698b108aeb 0x16ac54d84af0ff6) (w 0x2cc43b88575145e 0xc1c15481910fe2 0x2cc42c687708aeb 0x6443f881870f1e)))) (q (q (q (w 0x163618387fd0552 0x9b42dd806b06f9 0x1fec1b685750b72 0xc1c3f683070b1a) (w 0x29ac2dd87fa80d7 0x2cc43b8846508ea 0x19ba1b6c1910fe2 0xddc078458d874a)) (q (w 0xf9c27d83d30db6 0x12bc3fb85630b02 0x27542df816b0bf6 0x70408b8285053e) (w 0x1fc43fa86030b1a 0xc441b687f90322 0x130430840f1822a 0x3c427f837d0186))) (q (q (w 0x5b43f6857500d6 0x1ae01082a9060e 0x3c603581810fd1 0x256208ac61305f9) (w 0x1ac0c088010712 0x60400484c1022a 0x23bc03089e0822b 0x1ac0c08801022a)) (q (w 0x1840c241158042 0x1ac40081150146 0x840af80210302 0x1ac03c802080c3) (w 0x2752030c18100c2 0x242a035c2f91152 0x46a08acaff0c12 0x17042a2411b9266))))) (q (q (q (q (w 0x24ea0b5c3d506ce 0x5b61e6819d0322 0x5ac0b686cd0e1d 0x2a7c2c48579000e) (w 0xb741f681370b56 0x20b20b5c30f05c2 0x606005816d8c12 0xb8450c82c11289)) (q (w 0xb061348aeb05ba 0x286416081f51265 0xb7417282e10016 0x184a0fac26915d6) (w 0x17416e891f160a 0x35c17c82fb0e2e 0x27d408e890912ae 0x16f402ec11b0b82))) (q (q (w 0x81c20c80e08237 0xbec17c82590286 0x4da160c0150622 0x35c39982e587da) (w 0x8bc08e82c10506 0x6742de800b03ca 0x184488811b0322 0x2d1c2e180d08507)) (q (w 0x66c2de818101a3 0x9cc08d8191032e 0xc3c068882e861f 0x16f4005811504e6) (w 0x46c0c881970336 0x242406b811681a3 0xa0c09580d1023a 0x20ba068c91f1222)))) (q (q (q (w 0x7d40c0873309de 0x7d617082dd0b7a 0x46c4fa816b0e65 0x3440fa82e105ba) (w 0xb74156811482d7 0x20ba0fac00b05c2 0x3440b581f50302 0xa22068c5bd0236)) (q (w 0x2ba452f411b93aa 0x12f43178a9882d7 0x7d6591821e8303 0x612141c46307a1) (w 0xb2448f42ad8312 0xc3e28787d085c3 0x52078c0f10029 0x85c50443678d5e))) (q (q (w 0xe1e3058386842f 0x10b220cc30b0b2d 0xc1c44c44c1898a 0x13be29b8060898b) (w 0x179a27fc6090dd9 0x16f433745378012 0x136e57584da8aeb 0x25e21b6c36d1351)) (q (w 0x4dc100458d826e 0x165e4848a8a8403 0x3822d1cac700c1 0xc2c29940e18616) (w 0x3661f680d88a67 0xec2171c30905c5 0xc7416c43b18c1a 0x16be18585ae85b3))))))) (q (q (q (q (q (q (w 0x18c2185c30b0b59 0x7040a745ad8a0a 0x16c60108892829f 0xe3a2a7c60b0a9d) (w 0xc5c2e5438f8612 0xd3e133834e8b67 0x128a115c3170455 0xdb400a44a391ea)) (q (w 0xb1618382c486db 0x31216cc32505b1 0x70433f40c58c12 0x175e05281d88b97) (w 0x1ed22eec9831225 0x17a64f185e7833a 0x20f20c0c4050301 0x8c449340b98172))) (q (q (w 0x180c05c461194a2 0x170c05cc6090f0e 0xed40cd8191033a 0x17425e800b01a2) (w 0x182442b832913b6 0x2c25e84bb0972 0x9b4308461380ba 0x4ac08e81151222)) (q (w 0x12e4429832913b6 0x2c25e86130976 0x8c402b412b80ba 0x5ac4ed8a270092) (w 0x2bac25d84b909aa 0x17425e812b04d2 0x6440cd80b880af 0x170406883b5033a)))) (q (q (q (w 0x2c25e80b98b86 0xb74160412b80ba 0x47410d80d715fe 0xf141bb85730ac2) (w 0x3fc0bd86550d7e 0x1e14117876500fa 0xcc40cd8191033a 0x214c42d8b530f8a)) (q (w 0x15c2e089570256 0x180c06884b9097a 0x16a202bc05d0016 0x180c198830306d2) (w 0x170442d8b5300fa 0x66c3c2805701a2 0x1d940058191045e 0x2c05c805d033a))) (q (q (w 0x604313400b80ba 0x3441da8577145a 0x15c2ff85fd11c6 0x2c02e80db02c2) (w 0x1d9c30487648017 0x17648487da80af 0x126c5a282bd114d 0x1f040c787668173)) (q (w 0x2a068c08900fe 0xd74222400b8b7a 0x275436c40d78936 0x5040cc803e81b7) (w 0x4ae18087b4823b 0x54e0dd890d02a5 0x147a0b5c0fd071d 0xa5403442c184ce))))) (q (q (q (q (w 0x107c1ed856a80d3 0x159402d84e485bb 0x4e43d6405b867a 0x280c3aa41398f7e) (w 0x120408786571002 0x9cc32f4301891e 0xd760c880208607 0x75c104825b0481)) (q (w 0x18f433180930cb6 0x104c14880ed0c76 0x34c09d88d3056e 0x230424283310666) (w 0x16a421788e50c86 0x18ac03e86530caa 0x3bc3c5879b0f26 0x1e2407e819d0e9a))) (q (q (w 0x1e44169846b0322 0x198431d43698016 0xa4401b80ed0676 0x190c09d813d0826) (w 0x5ec472865301a6 0xfb41ea438f88d6 0x741c783db80da 0x3f40ce874d01de)) (q (w 0x1e4416981910f12 0xda43ca832b0016 0x1bc58780ec871f 0x10c420982910066) (w 0x1b4c09d813d017a 0x1a2c06786450cae 0x1e4c1c782b705c6 0x6743a680ef0f16)))) (q (q (q (w 0x11ac0c8878901fa 0x3b6005879105a6 0x4f40638037142d 0x1d403786450cae) (w 0x3b415a84430d16 0x1d34077878b0f26 0x6443c480fd033a 0x2c3c882d308d6)) (q (w 0xf6c221406f86d2 0x31e3c882d301fa 0x3b61b483db0f29 0xadc28c858f0ba9) (w 0x239432988731182 0x3bc06380ed02f6 0x11ac0c8878901fa 0x1e54005879105a6))) (q (q (w 0x1be037832b06d2 0x724063c26904a9 0x1ec3468367056e 0x102c2d486d500da) (w 0x3bc23582d300de 0x1e2407e819d0e9a 0x1be00587910322 0x3b60f981eb0a39)) (q (w 0xca2077c8af1019 0x158209dc49506ca 0x1be44ec4291835e 0x846338821085c7) (w 0xf4a1b2c3e10935 0xa0c421436781f6 0x10c2141c83710b6 0x943ef43698da6)))))) (q (q (q (q (q (w 0x18343058b2e871f 0xc04f80e887b7 0x104e51f841881d3 0x1aa220fcb491085) (w 0x286224ac465020a 0x3a25ccaeb0466 0xb4c0b544bb813e 0x15ae07e85ae8a3f)) (q (w 0x23aa2b9c463070d 0x133607e84cd05a6 0x23a4308c52b12ad 0x27a438787c910e2) (w 0x1062309c38907da 0x174c1e0462b81fa 0x12b42538377095e 0x76c133869c895b))) (q (q (w 0xbdc1d641db8a7a 0x174e257844485ef 0xf52318c53913e1 0x162c294c2550a52) (w 0x9c37781b08c77 0x6c648c867314ea 0x2a621cac2790729 0x15fc0f1463d897a)) (q (w 0x9f41ff85988c8b 0x1c1438380930cd6 0x8a40f8856d0a0e 0x13ac1ad804b0032) (w 0x119c3168ac5048a 0x11dc30e8483110a 0x9f627d84150732 0x153414a82250dc5)))) (q (q (q (w 0x1cc438085cf0be2 0x8d424184110e42 0x182422380c50106 0x8043c385630b3a) (w 0x1dfc3ba876d027e 0x1e0427d87850726 0x18bc23f847d08b2 0x1dfc3bb83e900c2)) (q (w 0xfa41c1878308f2 0x1dfc317877708f2 0xd1c16c80d8827f 0x1ddc1f4813f070a) (w 0x11e43bf862f08fe 0x11f4265842c827f 0x13b2112c77f0c5e 0x964134877100fe))) (q (q (w 0x1d2c188800b0ee6 0xd7422e82c9033a 0x16fc3c0813f08b2 0x1e1411287870c12) (w 0x8943c3859d08fe 0x1e1209fc47f0f0a 0x104c30d42258b3a 0x64412d820d0ed6)) (q (w 0x1db403f84ed058a 0x2c3b9877d0eea 0x139214ac19d0e96 0x80418f805b090e) (w 0x1ddc04683ed0af6 0x4fc3bf8771052a 0x18241ae8467112a 0xb443c087830f0e))))) (q (q (q (q (w 0x2c3b98785059a 0xb2448f82c91222 0x9a44f78a4880b7 0x177408b42958016) (w 0x1dc40e982b304f2 0x16c2e8852f052a 0x119c11a868d0e42 0x1824005877306ba)) (q (w 0x1e1c11287810f0a 0x12bc36484f680b7 0x1a1c2ce856309ba 0x182409f821b035e) (w 0xa42112c35d0f0e 0xb141e0820706ee 0xf641fb874b00fe 0x1dfc06c84f70eee))) (q (q (w 0xd7424186bf027e 0x96453e858881b3 0x158c2ad8207098a 0x1cc406c84af0bde) (w 0x6bc23382350c5a 0x1e143c386090efe 0x1dc42e1877306ba 0x1e1c2ce8785044a)) (q (w 0x16ec3c0805b0f0a 0x1dfc31e805b8b7e 0x101425140d9827e 0x1dfc010876b00fa) (w 0x2343bb83d9063e 0x132427b83f70e96 0x23609f805b01b2 0x36426484051375)))) (q (q (q (w 0xd5202dc08d00b6 0x16ac3c2408d82b6 0x182c3c380d98c1a 0x50c44d8240827f) (w 0xd3a0adc60100f6 0x13f417981db0b7e 0x8427187b483b7 0x24242a442258f7e)) (q (w 0xfd411642918bfa 0x77c47342d9833e 0xb640bf815704aa 0xa8c2fe81690522) (w 0x243410c81db0372 0x434226821b0bca 0x171413483110016 0x4360058269021a))) (q (q (w 0x2c086821309b1 0x4fe09f877a821b 0x1ed2148c2eb054d 0x110a153c75d0b5e) (w 0x171216cc30b135e 0x32185c00b0b56 0x14cc32982071182 0xdd2006c1d302f6)) (q (w 0x5cc10f81ad01c6 0x57c45a837d02ba 0x1fdc183880a82bb 0x1fc50085a282e7) (w 0xcc44e184ef07c2 0x845348173031e 0x1721bac00b00c2 0x2a1c1888203029e)))))))) (q (q (q (q (q (q (q (w 0xe24061438384ee 0x4340af837d0026 0x183402f8aa913ea 0xe162d5800b101e) (w 0x28bc18180db022d 0xf9c1e884af07b2 0x23140bd88690db6 0x43448483850f5a)) (q (w 0x17c554830b13ea 0x203c306880100c2 0x20041c185ab0016 0xe0e005810d13ea) (w 0x1c3c37e80c300d5 0x17446285a90656 0xfb40c883030f5a 0x17c55489f5021a))) (q (q (w 0x201418580610ee6 0x16ac00588010706 0x2c1c18805033a 0x3cc0ae81308707) (w 0x4344fa88010706 0xddc44843838016 0x1b6c35c83858a86 0x201449b83e107a2)) (q (w 0x16ac02f8aa90322 0x43400587e900fe 0x18341e843938706 0xfd4081880487eb) (w 0x40e1fd8377076e 0x18c02982090369 0x8ac145869b028e 0x1bc181805d07fa)))) (q (q (q (w 0x20141ec83dd032e 0x234c08185430782 0xccc32186bf0db6 0x194c32a8869065a) (w 0x12342d488e50ca2 0xe4c4d481310f5a 0x1ffc3e3830b13ea 0x203c02f8aa9100e)) (q (w 0x1fa403f87730b56 0x1d541c1810d0016 0xc0c02e40638016 0xf4418883d9029e) (w 0x106443486db04ee 0x201449b81310f5a 0xe0c031819d031e 0x2c02f8aa90fd2))) (q (q (w 0xc2c2d589f5021a 0x1be1958a7680c7 0xad434586d30816 0x40e523811704f2) (w 0xc4416481f90406 0x82600589a904e2 0x36a035c55500d5 0xa7c08f42718ba6)) (q (w 0x1ae03585ff0bf6 0x17413b814f0621 0x63c55981310412 0x27d4086805f033a) (w 0x18c185800b0b56 0x15542fd40398072 0xdf4448829f0186 0x27d40868039116a))))) (q (q (q (q (w 0x29a4037895a8073 0xb240fc81030c06 0x14f4523831107b2 0xe402e82730606) (w 0x2c4fa810d00be 0x16ac559830b00c6 0x36416a83028073 0x2424138811680df)) (q (w 0x40c3488a9a8207 0x364183806f00ba 0x4c4082877b0ee2 0x43402f8ab30072) (w 0xc2c00585ab13ea 0x18e0f2803980c6 0x1a3405e81390569 0x12f406d406f912a))) (q (q (w 0xe448481bd01b3 0x4344fa8063022e 0x2c03181171636 0x24d201cc9f5021a) (w 0x195c241806382f2 0x40e121867b090a 0x4e62b7806b0ab1 0x8b41a089ed0205)) (q (w 0x7dc02e81e10b56 0x2cc400a81c9086a 0x66c18882590016 0x27d4483818b0332) (w 0x40e0a18039021a 0x4720a7c3450459 0x53c47681a705ba 0xa7435d857f0a5a)))) (q (q (q (w 0x4e408b82f513aa 0x16ac139805d0b8a 0x62c18889090016 0x4344fa89070206) (w 0x38449a41038072 0x50407982a707e2 0x16c41b783d90dca 0xe341d688b113da)) (q (w 0xa9403581b3040e 0x29142578425130e 0x5448485ff0bf6 0xc4412c800b1662) (w 0x241c0c581990336 0x15bc01c810d13ea 0x26344ab85230a56 0x1ae0a1810309fa))) (q (q (w 0xe9414f8a9b0185 0xc4403582fd05f6 0x4344fa8039120e 0x13343de406b9212) (w 0x50c0cd81910f06 0xbe417e8b2f04f2 0x2c40686030bca 0x217a070c3db108a)) (q (w 0x38443086090086 0x3861ed8845040e 0x40e0e281bf0229 0x15d208ec16d105d) (w 0x9ec4e841398382 0xad40e581d104fe 0x242a0a7c603056e 0x16a0b6c7ab0c16)))))) (q (q (q (q (q (w 0x13ec53841b381fa 0x23040a780e083c3 0x180c03d817b0ca6 0x24040f0885a83ef) (w 0x100421e41e18016 0x2744073814501aa 0x96422081d10556 0x1e8c0f085130622)) (q (w 0x194c24b8933032e 0xb4c301807b02f6 0xb2c31186f90592 0x7dc16780e10416) (w 0x1ab406d40d58346 0xc44307827309c2 0x3542f282f905fa 0x2cc0b7820710a6))) (q (q (w 0xb2448882d3026a 0x38410582cb0cb6 0x3560fb82cf0346 0x39e421860b10b9) (w 0x96422081d30b72 0x3542d580430622 0x35603d81f70592 0x10c40f860b102d)) (q (w 0x12cc40f41e18b56 0x158c0f0881d0c12 0x194408882070842 0xb4c4cc842e83ef) (w 0x2154305883e8413 0x21442d5804304e3 0x7dc10380d50412 0x356301807b02f6)))) (q (q (q (w 0x82637a828d0c65 0x26e40768a710572 0x53c2dc88430aa2 0x82c0d1800b0c06) (w 0x171c24b88c101c2 0xa962d5804304e2 0xae40f9820914e1 0x21740e98b2909f6)) (q (w 0x68c301814f0b72 0x9c42e380e10416 0x182c104c5ab0086 0xa9624b88c1054a) (w 0xa9e3c386090f09 0x16a155c9330336 0x16fc4af405b8336 0x1ac006805b059f))) (q (q (w 0x7dc06a82a50556 0x180c03d817b0ca6 0x66c306875c81ab 0xc4413b841d0eca) (w 0x194c46082b50592 0x16ac13c814302ee 0x7de30182f905fa 0x9dc152c60b0eb9)) (q (w 0x23040f083110412 0x3540fb8933092e 0xb240a74209840e 0x9c407088c10412) (w 0x3540fb893303c2 0xa943b340e1840e 0x194c0808176829f 0x15a070c60301c2))))) (q (q (q (q (w 0x7dc070819d0086 0xa6206ac20701aa 0x2a2070c00b0086 0x38440289370c16) (w 0x16ec49940a98016 0x69c011803e81c3 0x67c23d84570282 0x1aec14e81690aee)) (q (w 0x9dc02e80db0766 0xbe4488831104e6 0x113448485ab05fa 0x3cc0b7805b01c2) (w 0x354087805f01fa 0x8e00582070152 0x36201fc00b0899 0xfc488831104e6))) (q (q (w 0x10c3dc822f05f2 0xfe01182070322 0xfc011846f1269 0x35622683108153) (w 0x2a42d5846f0255 0x2112011c03f0046 0x21b4594403f87b6 0x182c40840a9898a)) (q (w 0x17a06cc00b100a 0x166429085bb0876 0x19d430e800b09f6 0x19dc46082b9092e) (w 0x36e0e98603098a 0x4ac080c18b027d 0x50606c810f020a 0x16e407380db01b1)))) (q (q (q (w 0x36e12c82791266 0x16fc2a684fb12bd 0x4442d585fb0ac6 0x964301823d0cea) (w 0x4440e982ce8223 0xfc06d85ab126e 0x44614f800b0046 0x43c08281011269)) (q (w 0x44402f800b126e 0x36c2d5830d0016 0x9cc1368023007e 0x44630186408203) (w 0x8c01f806b01b5 0x4440e9895f0b7e 0x36c2d589370202 0x9e4011800b007e))) (q (q (w 0xf544f640db84b2 0x1444505410180da 0x69c3f380da834f 0x203a0fbc27304da) (w 0x3f4104c8110c12 0xaac11780570b5e 0x8f600581910086 0x8c13b80db03ee)) (q (w 0x172c58d40db84b2 0xc442d5829b0016 0x8220fbc0db046e 0x15c155807b085e) (w 0x6740c8800b045e 0x2caa14ec0430533 0x74c1598689110a 0x17d416482790c06))))))) (q (q (q (q (q (q (w 0x74c15986890e02 0xfc06c860301ce 0x36c18882c9053a 0x16e40fb802304f2) (w 0xc44164829d1266 0x36e13c81f701b6 0x8ba0fbc00b0411 0x38402f42098322)) (q (w 0x24cc1398aae81c3 0x70406d8116853b 0x69405f429f846e 0xacc03b807101ee) (w 0x18b43468245056e 0x2a4594825d0de2 0x7840c582c9027e 0x9b40c78311029e))) (q (q (w 0x39c0b681d30442 0x180c29785390a82 0x9c4499803f0046 0x1132038c29f01b2) (w 0x9b41888587061e 0xa7c038829d02da 0xc3c2ba40718016 0xbac2ef858700ef)) (q (w 0x2a64998aaf0622 0x38205fc07b029d 0x1ec06c800b017a 0x195c038812b029e) (w 0x96413b84c50cf6 0x39c06c80230152 0x216a038c9330b72 0x45a054c85d0c12)))) (q (q (q (w 0xc440cd80431306 0x1c406d82370016 0x3de1f683d281c3 0x786430860910bd) (w 0x38412c82770479 0x1aa011c02300e2 0x27d408b40718b7e 0x36c08bc23701c3)) (q (w 0x289c2cb40238046 0xc440cd82f281b7 0x15ac02b425d8016 0x9c60fb825904ee) (w 0x15c14ec0fd099d 0xa7e0fb825904ee 0x2304152c9eb056d 0x3f414f817b0ca6))) (q (q (w 0x64402b822f00f6 0x180c0fb82a7033a 0x794011429f8086 0x156214fc29f03cb) (w 0x1afc1e083770a46 0xf64496862b0caa 0x6442c48587045e 0xa9c0fb86090046)) (q (w 0x26bc11e42ab8086 0xb4c15582590532 0x67402182a703ee 0x8ec11c823c8557) (w 0x74c15580a8856b 0x27da155c04303ee 0xad415542cf84ee 0x67411e42ab859e))))) (q (q (q (q (w 0xc4211dc23b0472 0xcac296855314b6 0x1604496857d0a02 0x16b215ac02307b2) (w 0x163c2ea82d904b6 0x4f402f803711ca 0xad427b84590c5e 0x195443986430d7e)) (q (w 0x8bc158817b0ca6 0x6740c8829900ae 0x724145800b0c06 0xb4c0e980a90342) (w 0x15c402182a703ee 0x182411d80230556 0x1a5418242ab838a 0x50c12d81650c72))) (q (q (w 0x7dc14582fb05b2 0x192c13c8855103e 0xac4301817b0ca2 0xa6402b87a5045e) (w 0x6840ce81970322 0x12bc0fb81d10396 0x1824169823b0556 0x10c14f81f7054e)) (q (w 0xcac39a416583ca 0x13e42b0852d06ee 0x184c08e84f10b2a 0x187417e89990286) (w 0x3f40bd86510c96 0x64402b87a3045e 0x8dc301819d032e 0xa9c01181a10392)))) (q (q (q (w 0x74c05481d10396 0x794431829f03ee 0x10c0b28851103a 0x8ee0f2829f0476) (w 0x2c11d857f01a9 0x1a9c234803481ab 0x474029837b07fa 0x184c032861f0b26)) (q (w 0xa640a1827f09e2 0x71c21e82c90372 0x192c30e86430622 0x6d432886530dce) (w 0x96c07e817b0c46 0x1e8c11782590472 0x65c0c8823d00ae 0x151c11b8603033a))) (q (q (w 0xa9c0d0828b0046 0x7dc0e981d10396 0x10c428881d10c6 0xa7c06a8035840e) (w 0x156a029c16503ca 0x2a42918023006a 0xd602181f703a6 0x15642ad837708a9)) (q (w 0x9c4448822e80cb 0x16fc15382070aae 0x7dc0e980230152 0x1bc36140d58086) (w 0x26641bb83c10322 0x41403280d50abe 0xfb408e88ab087a 0x161c2c2825907b2)))))) (q (q (q (q (q (w 0x59402982cf006a 0x7940fb82a703a6 0x8c021800b0c06 0x9b417b4035853e) (w 0xd4011805d0386 0x14c488811480a7 0x10c005803505e6 0x1afc0ba855c806b)) (q (w 0x12342998655040e 0x2a402b83d903a6 0xb3c2c4811d13da 0x8c30185f70d6e) (w 0x8bc07e803504e6 0x14e02182a703ee 0x1f8412d80510525 0xa7429982cb10a2))) (q (q (w 0x8c2a3816b0a3e 0x1824428405181fa 0x154c337406590aa 0xcac02881c90a5a) (w 0xfb408e853f0782 0x6f432f853d07b2 0x195435f805303d2 0x180c0fb80fd02f6)) (q (w 0x644117807b0016 0xd4139819d00ae 0x1460118043054e 0x14405481d30549) (w 0x3f40bd86531182 0x8bc301807b03ee 0x67402b82a70322 0x146021803504e6)))) (q (q (q (w 0x1440df827305ed 0xd60cd8023006a 0x284a028c1c30205 0xbac0b6405384da) (w 0x22d4095406f85de 0x9cc0a781a7099e 0xc440a0825904ee 0x74c00585bb00be)) (q (w 0x14c03785b901ce 0x16ac06c80230bb2 0x9e414840a9806a 0xca40a084230222) (w 0x9641b58207038a 0x161c2c284ab02da 0x16e407381d3129e 0x2c02f85e301b2))) (q (q (w 0x1bc2dd898d1446 0x8c01a85ab0152 0x40e09d815081ab 0x1bc06a85810621) (w 0x40a08ac0350b56 0x28a412c814f015e 0x122c09f81150b16 0x17c51180d50a1e)) (q (w 0x178c22c85bb131a 0x16e407380230016 0x16ac06c80a900de 0x9dc05f40a9806a) (w 0x3643018311001a 0xd4095803501ce 0x81c4c78110801b 0xc4412c857f0956))))) (q (q (q (q (w 0x16ec02f8141001a 0x16e407381d30152 0x364011800b00de 0x2444006c0350b56) (w 0x8c00680530bbe 0x340388932801b 0x69c08f4053806a 0xbdc54d826d04e6)) (q (w 0x22cc2b789090bfe 0x8c01a800d1266 0x36a006c05312ae 0x180c006801504d2) (w 0x9a457588f48047 0xd6301800d002a 0x9ac26388b5033d 0xc341198a41006a))) (q (q (w 0x3400a80230af2 0x247c15185fd0c06 0x540118579061a 0x115a01ac603001a) (w 0x2c0f38a89005e 0x180c006801504d2 0x1b40bf8062805f 0x1c0c44a802f018e)) (q (w 0x127426d84fb0a9a 0x43417d85fd0286 0xd44af845f040e 0x2c1868a410546) (w 0x2bac17b803f123e 0x180c006801504d2 0xbe01185790ac6 0xd60b4817f033d)))) (q (q (q (w 0x115c38583cb14f5 0xbec00281890cfa 0x2c26d80350232 0x162c060810d123e) (w 0x180c006801504d2 0xbec0a6819e806b 0x29ec13c80a71616 0x17f42cd85b50b2a)) (q (w 0x153437f8985006a 0x76c060895f09f6 0x7e42c5820703fe 0x6f40a9820314aa) (w 0xfc0118563005e 0x9a448f8aeb05ee 0x180c00680150016 0xfb446a40238bca))) (q (q (w 0x246420d832309ee 0x9740fc85b51362 0xc4401185fd0546 0x12f4301800d002a) (w 0x3400a82690046 0x6cc2ed40238c06 0xd62dd805e805f 0x5ea011c5ab0045)) (q (w 0x644499403f91c2 0xe5415c40538046 0x86c0e480270156 0xa545408a9f0ce6) (w 0xbc32988c10376 0x9a40cd8053045e 0x7dc301800d002a 0x3940118933033a))))))))) (q (q (q (q (q (q (q (q (w 0x14e301800d002a 0x8bc036802f02f5 0xfb454f81910a52 0x24cc0cd81f70016) (w 0x3400a802304d2 0x1232031c0530c06 0x64402b822f005e 0x24cc0cd81f7033a)) (q (w 0x18c08e80530c06 0xfb431d40538046 0x2c036807d023a 0x5401182691266) (w 0xd1a031c603001a 0xcec2d4805f14b2 0x144c0eb86690d2e 0x15140f680370066))) (q (q (w 0x2c22c896d027a 0x190c153805300a2 0x4745a38a9f07da 0x54134816f032e) (w 0x194c46082b7001a 0x67402b806302f6 0x8c0fb8933005e 0x1b341e740338c06)) (q (w 0xcc27b857b0aaa 0x14c15b81c904a2 0x18c0bd86531182 0x7dc017819d00ae) (w 0xfb40b78197168e 0x541348933153e 0x8c08e8603001a 0x5413481c113d6)))) (q (q (q (w 0x9a412e8603001a 0x14c301800d002a 0x24ca019c0231266 0x54011826904ba) (w 0xde0298603001a 0x15ec19185bf0295 0x2c8410d8049139e 0xb2415b81c904a2)) (q (w 0x9a401b81c1123e 0x2304029800d002a 0x15c031817b0ca6 0x7dc499802f033a) (w 0xcc1da86030046 0x17c1968904806f 0x9fc00e84050126 0x10bc15b8429034a))) (q (q (w 0xa8c150837f06f2 0x286448f81e10592 0x19400582130436 0x14c32988c1054e) (w 0x1afc1e084f309ea 0x1034031817b0caa 0x14fc18980510f8a 0x9a401b858907b2)) (q (w 0x15c301800d002a 0x7dc499802f033a 0xada00ec0330046 0x7412881c905c2) (w 0x18c0bd86531182 0x24cc017819d00ae 0x54011826903ee 0x24cc0cd8603001a))))) (q (q (q (q (w 0x8c49982090046 0x341348014803b 0x16e400e402f8c06 0xfe44b685e28067) (w 0x6f453d83af0b6e 0x117c532858b0b0e 0x63c47f803303c6 0x2c01780430256)) (q (w 0x8c301800d002a 0x2634323402f803a 0x117c2c58aaf0182 0x74011800b03c6) (w 0x944013802f02de 0x3400a826904a6 0x84c00e85b90c06 0x9e301800d002a))) (q (q (w 0x8c013806f0621 0x180c006801504d2 0x217a006c01d0086 0x216c103821b09d2) (w 0xf5c1bb83b500c2 0x760068349014a 0x7400282691409 0x16fc0748124803b)) (q (w 0x1a140b1800e8047 0x57c30c87be804f 0x341da80610286 0x7441d800b101e) (w 0x9c293868505fa 0x584502800b0496 0x12ec12b401d85fa 0xbf40b0801d162e)))) (q (q (q (w 0x9e04a8184803b 0x2c344298a410581 0x4a2017c21b05f2 0x2d0424a40338142) (w 0xfec204883b00d6 0x62c4238785132a 0x2c407835d030e 0x3c0108061076a)) (q (w 0x84050809b0066 0x6444234037805e 0x1ac05c404387c2 0x6440c58409108e) (w 0x1d940218995030e 0x254019882d001e 0xbc05380a10136 0x10fa019c00d006e))) (q (q (w 0x203c204883b021e 0x244ca800d0016 0x1efc01b806d02c2 0x3a021c02f0066) (w 0x1452028c0910116 0x2c407883b021e 0x3f402d4053801a 0x14c005880f0a2a)) (q (w 0x20b402180510eca 0x3401b80330f7e 0x150c50e8a0280a7 0x120425786bf0cae) (w 0x211c1f0803b0906 0x1efc01b806d00a6 0x10c0288765105a 0x1c5a021c00d0066)))))) (q (q (q (q (q (w 0xa1c16382e705be 0x43c07f880f0f0a 0xbea028c0f310a6 0x14441d85c30046) (w 0x84c04f80a5001e 0x7412680330f7e 0x10541bb8a4f0086 0x8c2df885b09f6)) (q (w 0x217c028883b0b86 0x81c01987bf006e 0x3c00e824d0426 0xbc021809f014a) (w 0xcc3df843f001a 0x3e006806d006e 0x76006808901e9 0x1372011c00d0901))) (q (q (w 0x1ad41c084990732 0xf0c02580870c42 0x3424086c1077a 0xd4403f876e805f) (w 0x153c2dd8ab48067 0x61c3ca882f00c2 0xde4f6818b0b56 0x1d2c2a784650069)) (q (w 0x1fc06889c30e9a 0x61c0058237006e 0xde4f6818b0b56 0x64401b896b1045) (w 0x111201bc27713da 0x3423a836313ba 0x11d422387670087 0x1d543ae841d0e96)))) (q (q (q (w 0x2c11b807f1386 0x7c5a183b080a3 0x2ce43bb82d30086 0x14403088011046) (w 0x22ac0c3818b0322 0x7e01b800b13da 0x7a01bcab10f7d 0x341e8401f84ee)) (q (w 0x14e00683e680a3 0x174202bc00d0b9d 0x342f8405b801a 0x19600683f080c7) (w 0x10fa037c00d0be5 0x344ad407d801a 0x22e0068444810f 0x8d204ac00d0895))) (q (q (w 0x3422e409f801a 0x2ae00684668153 0x120a057c00d08e1 0x3424440b9801a) (w 0x306006848e817f 0x1292068c00d0935 0x3404140d5801a 0xee006803a8107)) (q (w 0x13aa06cc00d09d1 0x3427640e5801a 0x3a6006839e81cf 0x145207ac00d07bd) (w 0x3426940ff801a 0x44600685168207 0xb12009c00d0025 0x341f94115801a))))) (q (q (q (q (w 0x47600684148233 0xfaa08fc00d0b3d 0x3406b4125801a 0x4a6006862881af) (w 0xd8a095c00d0601 0x34141413b801a 0x4fe00684ac827b 0x9f20a0c00d06c9)) (q (w 0x6ec4c8400d801a 0x57c31282fc8297 0x2e427d899c829b 0x54624e8456829f) (w 0x2e20a9c6db00a1 0x16fc09841658d7e 0x5ae2f5803a82d3 0x117a0b6c07f01cd))) (q (q (w 0x1aa0bac1bb0426 0x81c0a7417b829a 0x69e2ce8996832f 0x6ce3bd84ff108d) (w 0xfd205fc59d017d 0xab43c641bb91ee 0x181c01141d182be 0x76e498891a83af)) (q (w 0xab20f0c2691505 0x78416b8157014e 0x4ba0abc00b03b6 0x77c48a818b0a6e) (w 0x19cc0ab800b04aa 0x6e450c415784d2 0x247c0bf84bf06a6 0xc420f0c26915d6)))) (q (q (q (w 0x7840ab41e38536 0x30c17e415780d6 0x27220f0c15702be 0x59c1d181c70bda) (w 0x18840a480670dce 0xccc1e080730456 0x100432686b90e7a 0x1b6c36e808706ee)) (q (w 0xf8400984950dca 0x119407a84b5070e 0x1fc43c78753020a 0xd740c3818f0ee2) (w 0x151c00587e91662 0x1fcc3fe815f03c2 0x3c43f787eb0f86 0x5bc0358157002a))) (q (q (w 0x168400a40138a26 0x2ac34682b703a6 0x70c0df81c51116 0x1dfc08282c90b72) (w 0x144428685e305e2 0x20242dd805f00cf 0x209a039c35d0b7a 0x1dfc082811905ca)) (q (w 0xd7403984590922 0x16f4445805f1012 0x6fc0e285b90b76 0x11ac13140738386) (w 0x98a043c07310a6 0x2c40480870276 0x1cc04b807310a6 0x21e0e281c3037e))))))) (q (q (q (q (q (q (w 0x209c134816d0029 0xfdc17282590ebe 0x2024445820115d6 0x21c41a85c30b7e) (w 0x6fc039850f0642 0x18141ae81c50386 0x34422c806680e7 0x16ec48180731082)) (q (w 0x20240df81c50386 0xf6409b40678b7a 0x1dfa033c067010f 0x3443ce84750326) (w 0x21040338853057a 0x21c484890b00e6 0x19e0e281bf0386 0x5340ed8391119d))) (q (q (w 0x61c3fa84d10d0e 0x1744048a73060e 0x6fc28581c50016 0x143c19383250386) (w 0x19c03083b500e6 0x22dc0d582fe80bb 0x19e06e8025013a 0x2c2039c09909ed)) (q (w 0xc42043c00b0336 0x122c17885e30b06 0x193c1c786270162 0x374099802d004a) (w 0xbea04bc05d0016 0x10c204cc2fd03ea 0x217c42284630376 0x4f444d80d8813b)))) (q (q (q (w 0x25c04f86db013a 0xfec07983b500c2 0xf6404388a500be 0xf5c2508377071e) (w 0x3740998025005a 0x139c04c40878016 0xf5c250808714ee 0x22940158003071e)) (q (w 0x3740998025005a 0x1ca012c4530016 0xb602e840507d2 0x262039c05d15a5) (w 0x28c015898b018e 0x9406e800b025e 0xbea015c3890942 0x941c584a10576))) (q (q (w 0xae012818b0056 0x94033805d1196 0x60c01583d680cf 0x17a012c067004a) (w 0x94195845103ae 0xfec07983b500c2 0x74c06a40258016 0x2ac01988928057)) (q (w 0x1740db403381ca 0x21e02e89d680cf 0x1a04bc05d0f89 0x1742b4400780ba) (w 0x27602e88ba8133 0x2a62051c05d1195 0x17401e40b180ba 0x34602e8564807b))))) (q (q (q (q (w 0xa0206cc05d0e2d 0x17421c40dd80ba 0x3d602e84d481e3 0x48208cc05d0749) (w 0x1741cb412180ba 0x4ce02e8180825f 0xbda09bc05d0581 0x139c377405d80ba)) (q (w 0x84c0af8a49084e 0x9a4063863b11fe 0x31e00580a702f6 0x57c4ca82270309) (w 0x91c1be413d92c2 0x74209ec0c7027a 0x53409e82570432 0x38c45a413d818e))) (q (q (w 0x2840bf88c3132a 0x26e063813d0136 0x94403681c9007d 0x3f40ba86310b4e) (w 0xb2409082f10ef6 0x1ed400588050042 0x247c2d582690136 0x2862df810c807f)) (q (w 0x5840cf8371143d 0x12e414d81b90636 0x26c51b8a2b0f56 0x247c13480a10296) (w 0x31e0a580488143 0x36c5158563032d 0x2844218175018e 0x2114134803f123e)))) (q (q (q (w 0xfe005809b0042 0x26e12f8ac3123d 0x28618b83190771 0xc5c189810f03ad) (w 0x16fc40a40db8612 0x63440b40db81b6 0x1dd436983bf08c6 0x207c05080bf0e32)) (q (w 0x16fc40e881500e2 0x1ebc18b83130b72 0x191438940a181b6 0x255c154821b0d0e) (w 0x5941de40bf8142 0x1a1c2c081b11026 0xf644ab83150626 0x2fe05082a9017e))) (q (q (w 0x74c29088850171 0xc6418980bf0fd6 0xf1205fc0a11032 0x125c35f852115c6) (w 0xc5418980af0172 0x119458140db8632 0x205c3ab8775020a 0x86c249818b102a)) (q (w 0xc1c3f5814d06ba 0x206405f80610042 0x12d424a40bf8142 0x205440f87750f26) (w 0x5ec0c58187102e 0xc5c010835d029a 0x9a4050881901b6 0x14bc2b182c281b7)))))) (q (q (q (q (q (w 0x125c380851b0a96 0x36c03080af0172 0x206c18c83150626 0x36e0508819017e) (w 0x36c3f583070055 0x28440c80bf1036 0x2c3ff402b8626 0x1ac424402b8056)) (q (w 0x49c04781848143 0xf0435c8152811f 0xf5c2278086817f 0x16fc02f40878712) (w 0x146c1ac805681b7 0x55c06340578a62 0x31e586814d1306 0x31c09082130271))) (q (q (w 0x9a40c5817b123e 0x82063c0210016 0x43600580c70352 0x4c35c807f0709) (w 0xed408185c50db6 0x63c4e1818700c2 0x434488819114d2 0x2c02f8021018e)) (q (w 0x1dc418387728273 0x16e409c413d9662 0x2cc402f846506ea 0x31c09e819114d2) (w 0xcda09cc0210016 0x20441d384ef0a32 0xc1c03f823f101e 0xf8402886e50c5a)))) (q (q (q (w 0x69c3fd414980c2 0x5243f4878f0ffa 0xbf4188820704b2 0x1842dd85bf02e6) (w 0x29a40c789c3030e 0x57c09e810d0322 0x4e4010800b018e 0x199c18387fa821b)) (q (w 0x4e408684750b76 0x4f4010819114d2 0x4fa086c00b018e 0x9e42cc815f07f6) (w 0x22cc39e80e101de 0x2fc1fa83770db6 0xc1c03f880f0cce 0x29a40c789c307c2))) (q (q (w 0x16ac09e80610322 0xe401081af00e2 0xe600580c71662 0x158c27d846f0a99) (w 0x25dc54d85fb0ff2 0x14425b86db0b36 0x1fa41b687fb05a6 0xf8403881730072)) (q (w 0x644534818f1386 0x31c2d5813d00c2 0x8608680210016 0x20da01ccb210bfd) (w 0x840114061883e 0x1fe01080aa8047 0x14204fc021013d 0x8404a405188ca))))) (q (q (q (q (w 0x2ae01082bc812b 0x8406a82b1082d 0x1f6010807c817f 0x90a045c0210115) (w 0x8412040c78042 0x436010824481c3 0x5e209cc02102ed 0x8415b413d8042)) (q (w 0x52601082b2827f 0x27420a5c0210571 0x8422341538056 0x2a601080a882af) (w 0x2e2057c021015d 0xac30f40b98042 0x59e015862082cb 0x24a0b6c02b0d35))) (q (q (w 0xac30a40938056 0x30601080c082df 0x73200ac0210029 0x8406a41738056) (w 0x20e010808281ab 0x93a01dc0210075 0x8426f41778056 0x5ee01584b082f3)) (q (w 0x28fa0bfc02b1521 0x8407241818056 0x3a601580e881cb 0x153a07fc02101fd) (w 0x8406241838042 0x636015832e818b 0x47a08ec0210239 0x84092411f8042)))) (q (q (q (w 0x35e01080d6824b 0x4aa094c0210251 0x8409d412b8042 0x65e01086008277) (w 0x502000c02b0001 0x840ad41418042 0xac010800c82b7 0x76010801c801b)) (q (w 0xae0158021005d 0xca017c0210085 0x840eb40338042 0x53e010814e8087) (w 0x2b32010c02102d5 0xe2c051416b8016 0xee1ec803a833f 0x1f020cfc9c1033d))) (q (q (w 0x69e3da87890156 0x3020cfc163033d 0x221405c41a9821e 0x163c1b441af958a) (w 0x41409d80950046 0xe742d941b185a6 0x22c023801906ae 0x1b6c26b86a500a2)) (q (w 0x4142188657013e 0x1722028c0230da6 0xb4c3bb40918122 0x24c30d41b7905a) (w 0x6fe43980ae8377 0x4ea006c00d029d 0x5fc0da41c38b3a 0x5be0b786aa838b)))))))) (q (q (q (q (q (q (w 0x2520e3c0f3027d 0x64c3d0409584f2 0x11cc23680e88393 0x16740c180ab096a) (w 0x72404f8731109e 0xc42074c85f10c2 0x19bc11889070232 0x520e6c00b148a)) (q (w 0x1d8c0ad81d184d2 0xba4188819904b2 0x18b40c587bd039a 0x16ec074807f112a) (w 0x56e0cc876281d3 0x1ef407481a91071 0x6a6005880d0316 0x56a037c29700dd))) (q (q (w 0x5c0a541cd87c6 0x43c43488dd017a 0xb6c034806e83af 0x43c4fc814b03d6) (w 0x1be03a815a80d3 0x734460816d00d1 0x1b6c05e80650ca6 0x25fc0eb873100de)) (q (w 0x11840c987a102ee 0x213c3ee845b08c6 0x1ef409a800b101a 0x1ac43088390316) (w 0x1a4c0d4814301d2 0x100400c816680eb 0x2f44fd840b008e 0x1b9436d88950d96)))) (q (q (q (w 0x1f7403a810f00a6 0x62c3de800b101a 0x11e0d480e91072 0x3a441c84630115) (w 0x1a3c4bf806880a7 0x2f4037809302ca 0x1b7444a868d11f6 0x6340e680650dca)) (q (w 0x1e840a381450116 0x1f7402380530326 0x4d4005880d109e 0x218441c818b0f7a) (w 0x6a40a180e900d6 0x11c25a81c8808f 0x11e074806b10c2 0x217c27085bb0e11))) (q (q (w 0x14e023878308ea 0x47c028815f0f79 0x14c42787dd024a 0x20340238783020a) (w 0x1462dd88390016 0xc6a029c5fd10c1 0x14442f82d3012a 0x2c40680470f06)) (q (w 0x61c3de40658f42 0x20343d0806501fa 0x19602387830016 0x60c2cd84af00a5) (w 0x217c23a813b0116 0x2c406806500a2 0x352023c0470f06 0x47200bc0170032))))) (q (q (q (q (w 0x52027c04d009e 0x84c00a405184be 0x19625f801480a7 0x5d2034ca750029) (w 0x684086406f84c2 0x60430d40758346 0x3040a1811e8127 0x3a60a18072812b)) (q (w 0x130425e813311a9 0x49606883d4820b 0xfb44de80fb01ed 0xfe01f801481ef) (w 0x211204ac4630129 0x6643ac4047808e 0x5bc19c40fb8eee 0x4ce087810b020e))) (q (q (w 0x21413f827b02a5 0x2bc460807d0296 0x88c0b28210826b 0x5c408a80e7009a) (w 0x52026c1070216 0xafc416413b923e 0x96401941459052 0x56e2df886e828f)) (q (w 0x1dac3df80370385 0xfec579811c806f 0x5b605789850b32 0x64c3a783e1034d) (w 0x5043ca416f8332 0x442020c74d0082 0x35c0208b3f096a 0x4460ad8ab28083)))) (q (q (q (w 0x520a0c46b0361 0x29400a415b8436 0x5c60ef8014814b 0x52056c2370159) (w 0x99c00a417584aa 0x60e11b821e82ef 0x520c6c2190029 0x92400a40a7814e)) (q (w 0x6a613280148343 0x520d8c2470029 0x149c00a41c389ce 0x7361aa80148393) (w 0x520ebc8fd0029 0x2be400a41db9512 0x7660ec801483bf 0x520f0ca210029))) (q (q (w 0x8dc06141e59482 0x48609080148187 0x520f3c2330029 0xd3c00a407980f2) (w 0x5f60be801483d3 0x520f5c3a90029 0x175c00a412f825e 0x4de09b801483db)) (q (w 0x520faca850029 0x9c00a400f801e 0x7de31d8014804f 0x520aec23702b9) (w 0x1bc00a41f9943e 0x7fe16b801480df 0x520a6c14d0029 0x26c00a408d811a)))))) (q (q (q (q (w 0x5604880148137 0x24628485030b29 0x2762100c38912b9 0x26241cd42098d66) (w 0x34409283d30656 0x3443968098824b 0x1d2c36f87808133 0x255c03440d18eee)) (q (w 0x3bc2cc40698712 0x32e08380cb019a 0x203c40885730f21 0x41e0d481f4819b) (w 0x26c09c86810255 0x26e03f889500be 0x164a095c17703d9 0x4e60778811074e))) (q (q (w 0x8b40d4c1d10091 0x2940958341000e 0x5442f0400780de 0x74409d81db12da) (w 0x5840d5822d0686 0x1ef2095c5c5031a 0x1b409e87bb029e 0x36452281eb0ac6)) (q (w 0x2254103806f0256 0x6340b081ab00fe 0x1ef2095c15b0286 0x115c3dd861707ca) (w 0xa402f8459027a 0x76c08180d700da 0x1b6c0bb810703b2 0x261403f8895013e)))) (w 0x1bc09581a9015e 0x6340b081ab000e 0xfc0ad814302aa 0x3c15b05f6)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16322417255883433553510406),(3,614087780985137555549583556654),(5,183),(6,2515283741154743727621145616498722),(7,136349039394862),(9,1040449173210783790),(10,91269196996654),(11,58830784421895),(14,43433863667738),(15,113261576314895),(16,563014282167197776),(17,428),(18,14161666199),(19,716157013214765102),(21,2535588434585059065879505416740882),(22,68010047315152665858064526),(23,1139477232688226329),(25,69520835506133846121111594),(26,16711598166),(27,74959230671850170397155358),(28,1139531665829879979),(29,14026547292),(30,123709890896079),(31,128657893621806),(32,7140032177226853706167307669209185),(33,47834259308566),(34,9298167931629888307354),(35,15705309290),(36,76171477274750966398550184),(38,262474420197709230964178378775),(39,58830448975883),(40,1417262),(41,11611234350),(42,586846450401634976841080094856),(43,113652235457531251960594505),(45,1693419988130267192),(46,16980467888),(47,14362787926),(48,8486511197880870289497),(49,1711436585663037500),(50,15771844654),(51,129207046365338),(52,129208052998190),(53,2072790),(55,126456052424750),(56,2072807),(57,129206509060238),(58,166029410197518),(59,136905103933608),(60,100066228879406),(62,2080555022),(63,432),(65,7785431122),(67,1139539912771100814),(69,6510313560),(70,10671448110),(71,968361341395017863),(72,24831107122),(73,2028377149487147582856308617043978),(74,544988887064502294),(75,15101231313),(76,76171514168239116368117967),(77,75263528405315803213578266),(78,114912522731674),(79,413),(80,123159664623712),(81,113813010727054),(82,113809051148334),(83,113810124955694),(84,66528238829624),(85,68725986951197),(86,7600707155339020124207),(87,420),(88,123709823844564),(92,424),(93,10036073620558334492680),(94,1288077325875011598),(95,846783329437295936797848035379),(96,2080587798),(97,1053959972092993583),(98,68727597793372),(99,1360113478899384334),(101,111834272426507666664382483),(102,871585959133948236627526213686),(104,6774894322303017365448324221698062),(106,58830784872486),(108,98967590625448),(109,15503638614),(110,1058459725308936346),(112,1360113478899417102),(114,26391433527334),(115,463901001410535438),(116,129206508961819),(117,941366132178387096),(118,1612345298024603689),(119,1053968768856514614),(120,1013429227600077003),(122,15101305032),(123,76171477274750969687171214),(124,8486430102296889712670),(125,113254932348944),(127,43432789852177),(128,7674737334260475486223),(130,1139539363686441166),(132,76171477274750968546296008),(134,1360112928808026126),(136,1117015863091576921),(137,87421443268750),(138,463901001343385614),(139,139103925846063),(140,12081045675),(141,1139531664219070610),(142,58830449360938),(143,693607674835296278),(144,1121498023853391918),(146,886441239088999101891835912230),(148,7785300018),(150,12618009843415447429145),(151,136901009981486),(152,963870386419859479),(153,193140409412957761349448032266),(154,2170465432223050018738192322387990),(155,98968060436526),(156,916151800548456154392152391734),(157,1507374),(158,157232243359758),(159,1396146674501730326),(160,66526292402201),(162,916151800548438126794470178866),(163,69520835506151994505420842),(164,1396146674501828646),(165,1396146124410372118),(166,14429708334),(167,59380809392170),(169,264949393471234821048244518918),(171,68727597629496),(172,116009148244110),(173,15771983918),(174,932339691537219631),(178,1823976541990764550),(179,1841990940500246534),(180,1040431580085157911),(181,12081045558),(182,693613173064220714),(183,76170591488719520159883294),(184,127004801294382),(185,255045873156951779398740230154),(186,96768164479022),(188,68727597662268),(189,15053106169082507141192),(190,1135035764528513070),(191,14942074387581001416719),(192,14351814606019314769930),(193,1053936882281431087),(196,1237139),(198,11476754478),(203,1288055334031802385),(207,1695883),(208,97318255845422),(211,9298167906338033238046),(213,94018043199622),(214,98416089710726),(215,58830852251686),(216,97318256042030),(217,931005871208248034624132538424),(218,14905419600110310195234),(219,9150512885651294593079),(220,12416622746),(221,247603725516224686323537100806),(223,377),(225,1049465720797249582),(226,2028369720335754596056372753874959),(227,1396198901371297830),(228,8486322022506594091054),(230,10335903790),(231,13208413748962376736809),(232,1450030),(235,932332544376094766),(238,968387730009702535),(239,936862532081082414),(240,96768433020974),(241,12148170928),(242,12148170798),(243,12147957806),(244,8523413693231168561198),(247,891425031574011810672575840326),(251,7674777879853409615918),(252,94018043166766),(253,3187027),(255,7637668199130117226542),(256,1058463574069035154),(260,297137347420929252496962289698),(263,14765711507),(267,15772434605),(270,15771844747),(274,9150593953743793422366),(278,16980181173),(314,136903090577553),(324,100067639189650),(369,1837534625711849512),(412,12027664488512367419398),(415,1053959974374555783),(418,8560329705973458714759),(422,581899525911004552740933558416),(431,123709421117645),(435,623996741834759934331458224270),(467,1116992771535577142),(469,819754099772031030),(513,1522263958689046546),(515,86871687036958),(533,1053955572838326410),(537,15705161875),(539,1630361895893024810),(542,8053899350),(550,12416630954),(578,3481903),(587,3449191),(621,14832836784),(638,1917155),(666,1621353597059530792),(667,128656686112915),(674,1117020816129196200),(680,1053968771675086944),(697,12987070844371909402653),(701,1135037413930541228),(710,1135035764528881872),(725,2072825),(729,2028471242300489109506482273075206),(755,86871150166046),(756,5829603516290309537807),(764,1117021358502240355),(776,1859783),(779,1135043456143368222),(790,3547439),(794,129756265054353),(795,3514641),(799,8634044613675988443274),(811,3514655),(818,16711590064),(823,12215287978),(833,84672529907846),(838,3547447),(844,11812544665),(847,1035908187906162790),(850,1288077325875011610),(861,139104060088490),(864,3514703),(873,3514711),(885,9150593954294085918775),(893,129207784136843),(896,3481963),(900,8634085150470546735193),(911,1728659),(931,1135035764528775372),(966,8634040110076361064586),(1002,134702389682322),(1003,14430060691),(1077,6715263390866586460175),(1082,963870386016215063),(1083,69518842685763405895426071),(1090,3481959),(1093,1035926881885814886),(1098,3547423),(1101,1261611),(1105,114363101986887),(1115,98416425255046),(1118,3514721),(1120,3449143),(1140,129207784562858),(1160,1507501),(1171,1117022465396441256),(1176,963870386486960267),(1189,11437373169657520111647),(1192,13208332681418425950255),(1193,1053929181136314398),(1195,1884387),(1196,1654931),(1198,117661301424274),(1215,1261619),(1218,3449203),(1226,1053957775351300234),(1234,1049453076279795854),(1241,968387732895285383),(1242,1392787),(1243,5111721882245221256176910359224463),(1244,8486511180284925698087),(1246,1135035762850996366),(1252,203419986853986),(1255,1135037413930401964),(1257,129206576603271),(1263,14765670547),(1264,932332544376094859),(1265,711647911263723535),(1269,1441849),(1270,927828394320977935),(1274,2072749),(1297,15772434637),(1299,15839338672),(1309,886441239088981087493326430306),(1313,810742502202261534),(1316,1135035764528513196),(1317,1666400588180938805),(1325,12416622762),(1336,108816532174561988472799270),(1347,15570952337),(1355,16711549097),(1359,127558450012336),(1361,14765670557),(1375,98967926063134),(1376,1013424825727049743),(1381,14094123101),(1383,7600878300365559554063),(1395,123323642009937538569273382),(1402,86867861291024),(1411,1058470171273412785),(1428,13208350699117684908079),(1442,9298122867041077305433),(1451,138554170466473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2517968 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x115c1e683c703ed 0x265409b85c509b6 0x38c142895913be 0xbd40c681f9116e) (w 0x216a014c15b000e 0x79414440d78bf2 0x1e0038029000a 0xbf4014c1d103c1)) (q (w 0x192003c00701c7 0x4ba081c15b0052 0x7442c4809d0792 0x26418f8323139e) (w 0x40c2dd806f0b56 0x2940974099800e 0x67c00381ab03a2 0x264014809902c2))) (q (q (w 0x734215878c8133 0x40c04c80070b76 0x2740a1809a813b 0x2c04c80070b76) (w 0x4cc37981ee800f 0x48409d40998302 0x13ec51d409b83a2 0x1c0a685c4813b)) (q (w 0x10dc03041038016 0x2e408f87010e12 0x7fc103811300be 0x1a40cf814d0392) (w 0x29c051837701e6 0x29e003815f03ae 0x12bc053803b03bd 0x57c0eb8025094e)))) (q (q (q (w 0x57c0324025800e 0x62c068403b800e 0x9c0368079025a 0x265429b83fb02b2) (w 0x17c17e808d03f2 0x8c36986c102be 0x9401d8007029a 0x534012803b067e)) (q (w 0xfa012c00702be 0xfec05f402780d2 0x234103816d132a 0x20140af82fd0aa2) (w 0x17c4118331108a 0x53401186d31086 0x9400380270076 0x115a003c1030b7a))) (q (q (w 0x3c407a833d0312 0x1c20487d7041e 0x9617e81f90b8a 0xf54016803d094d) (w 0x171405180f10692 0x960038025014a 0xbf40ad863f03f1 0x9e01285c5039a)) (q (w 0xb625e80390951 0xdcc0d081b10061 0x3d42bd858d144e 0x112422780970162) (w 0x1014016805308a6 0x7340ad878d132a 0x94013800505fa 0x7f40ba4025800e))))) (q (q (q (q (w 0xa22013ca490092 0xd241ea402d83c6 0x5840fc4031814a 0x1c1f685c50062) (w 0x7440134031804a 0x8c32b813d00da 0x9ec1bf81ba804f 0x4740e7856701a6)) (q (w 0x254c0a780830b2a 0x1ef43e086170f62 0x1edc3dd87ad0f7e 0x171408280270f4e) (w 0x1c0b081f90022 0x9402982070286 0x2bc4c280b9110a 0x92008c15b0062))) (q (q (w 0x26a008c0110052 0x1a008c01100de 0x1e00580110322 0x460b081630d3d) (w 0x2d5c06c81e505f5 0x56c029800700e2 0x14b40e183d4804b 0x9e0b8834b014a)) (q (w 0xf52014c0cd1009 0x3fc3b340318a4a 0xd1201cc7c1105e 0x9417e403b8a76) (w 0x16740df805a804b 0x4c4297800f0072 0x79c0be81750592 0x8b400a81d10276)))) (q (q (q (w 0x9c2df81e901b2 0x7e40b8803b00a6 0x56c27e802502c2 0x1c2e080e3000e) (w 0x4a007c0070b72 0x1c007814d00a2 0x1f4026813c800f 0x1740048182801f)) (q (w 0xbec4fa81190512 0x152009c00705fa 0x3f409f4015840a 0x27b40cc8777036e) (w 0x1b403980258112 0x74c05788c1022a 0xe240124027800e 0x68c103800f0ac2))) (q (q (w 0x151c00381d3004e 0x2bc46080230cae 0x2d405b80ba804b 0x1e7c3b0852f0156) (w 0x64c0cc805b1086 0x43443b82af0336 0x8c31b807d01c2 0x2e4242809f0e42)) (q (w 0x2240398828804f 0x9a01cc00700da 0x21742ce80391136 0x255c003802510b6) (w 0x162c1ec802a804b 0x9e2a3852f0a32 0x1f1c01389eb00b5 0x2004064809f0e42)))))) (q (q (q (q (q (w 0x1f409e8067021a 0x195c40883a7101e 0x9e05c84850046 0x9c0368073159d) (w 0x202c0b582fd040e 0x17140098007004a 0x66401b8af4804b 0x45403389ed0166)) (q (w 0x1eb43e082fd040e 0x1c2e280250f76 0x1d400740258026 0x2e424280230cae) (w 0x9ec1668148801f 0x82c0498134804f 0x3540e7800d041a 0x1f9442a886109f6))) (q (q (w 0x74c01380b9110a 0x6d2006c0af1182 0x2ca40b281cf0a0a 0x42c106820b09f6) (w 0x1d408a800f0196 0x2e4442848500fa 0x23040e98027130a 0x13ec4e4402b815e)) (q (w 0x2bc4c280f7008e 0x8a43e581c48073 0x73c0a9814f01ca 0x51441284fb04fe) (w 0x21404480391056 0x342ce802b00da 0x230405c8885004e 0x1c0e980af130a)))) (q (q (q (w 0x8340b38ae6801b 0x454065810b03e2 0x2bc4c2807d01ce 0x2e444281d30a3a) (w 0x20b454387648057 0x14bc015808900f6 0x1f8406b885f0a3a 0x2e444281d3001a)) (q (w 0x7ec201400d800e 0x103c1b085350de6 0xac40ab805b0252 0x27c39081cb055e) (w 0x7c402d40398b3a 0x31c086815305a2 0x32c0858039004e 0x8c32b807d017a))) (q (q (w 0x2e4242809f0e42 0x212c05789851182 0xd9a01cc59d10b2 0x20a43b089bd07de) (w 0xe4036808900f6 0x1c006885b10ba 0xe61f788a2801b 0x5c2b3804b0375)) (q (w 0x5e08a814f023a 0x17342c583d90449 0x1ec409f8259153e 0x6419a801b01ce) (w 0x14bc13f801702a6 0x73c4a88595004e 0x1f044a981d31652 0x1eec30b87bf0f7a))))) (q (q (q (q (w 0x221400687a70f6e 0x2bc4c288c10172 0xe842d9400d800e 0x4147817900c6) (w 0x6c06a401981a6 0x4f4027801903aa 0x1cc4011865700fa 0x15c05789850b2a)) (q (w 0x27c39080b9110a 0xa3c0bd81788033 0x3dc0008167100a 0x1b40428081159e) (w 0x165402b80d30032 0x3bc40783a7101a 0x202c3d681391022 0x261400687c7100e))) (q (q (w 0x2e40578721110a 0x4c0038025013e 0x43c4bf814a8003 0x23040e985bb00be) (w 0x43c01a400d815e 0x23040e9814b0033 0x252a012c007015e 0x29c41ad833903e6)) (q (w 0x9e0e989510a3a 0x1a01dc0430069 0x2f401a400d801a 0x1d8201ec0230cae) (w 0x22403d882904ea 0x34445803d007f 0x255c0008217000e 0xbbc55f8310801b)))) (q (q (q (w 0x10e10b8a43007b 0x364ab8001001a 0x1d400784fb0055 0xea007c0b9090a) (w 0x13ec2c887630072 0x59c37b86b1004e 0x940d2827f02fe 0x2e444285c70032)) (q (w 0x21403680af1182 0x1c03d80810112 0x3b40a980168033 0x4fc0a580cf051a) (w 0x3541ad80990182 0x20943e584fb1652 0x20400c882b105e 0x74c00780850112))) (q (q (w 0x230405c88850b8e 0x10f2007c007015e 0x8c32b85c7017a 0x1dc2c44017801e) (w 0x1d8444583ef04de 0x22403d803f1052 0x5e003800f002e 0x4540f8820b0411)) (q (w 0xfec041401981ce 0x152c2618021094e 0x2b041bb87b5034e 0x49404e83d707b2) (w 0x1c05c8701110a 0x1eec4a987c10f7a 0x3e401a402180da 0xd6c52580190042))))))) (q (q (q (q (q (q (w 0x74c59489510656 0x1eec3de87c112a6 0x261400b87a70f6e 0x3405c80af110a) (w 0x42e38013000e 0xeac0b58a96801b 0x2722010c217002f 0x201c11081730b4a)) (q (w 0xb8a012c0af130a 0x6c1ad81f102ce 0x9e06a81af018e 0x13c0138025002d) (w 0x171c03e813d0196 0x8c32b88110f8e 0x2bc4c280b9090a 0x5e40680ef1016))) (q (q (w 0x2b3c43583ef0139 0x84406801700da 0x202c3d680b9110a 0x1c0098001001a) (w 0xd6c099400192ae 0x4e0e980e4801b 0x5e05c848501c1 0x802010c0670b89)) (q (w 0x9dc01980210b76 0x81c142802d04b2 0x400382fd05f6 0xfbc2aa83d28043) (w 0x21ac07040258c6a 0x6e4103831104ee 0x2e424287ad05fa 0xae0dc8310804f)))) (q (q (q (w 0x72c049403384b2 0x31c03e820b041a 0xd605c8485002e 0xaa01cc2770cc9) (w 0xd403d876104ee 0xcc42587d90516 0x8400087bb10b2 0x226c0094021800e)) (q (w 0x1c00080210066 0x8401980268043 0x274a000c001000e 0x860088389160e) (w 0x274c18882e901d5 0x20a40aa80110042 0x255c00387bb003a 0x7a010c0010286))) (q (q (w 0x81c52d831111d2 0x1c4ab801301ce 0x1ddc012874a8027 0x1b400e807b01fa) (w 0x116456084f6804b 0x31405487b5095e 0x1f043df8617006e 0x4fc1038115004a)) (q (w 0xb2422682e90ac6 0x9641888665124e 0x74c05788c10026 0x40a180070042) (w 0x26942a24013837a 0x1b4543803907de 0x195c0cb813d0eaa 0x1eb400e80231002))))) (q (q (q (q (w 0x40a180070026 0x3ac4e94013837a 0xc4417681550022 0x222c00e882904e6) (w 0x40a180070f76 0x464ab8013042e 0x46406c86990049 0x255c00982170cde)) (q (w 0x8c32b813d0182 0x860008143000e 0x6541f780150c69 0x5ac4008755150e) (w 0x4f403680210756 0x40a1801d032e 0x195c0098957042e 0x1ed200ac0070046))) (q (q (w 0xbb41018037153e 0x2afc3d6803d0622 0x45401b85e88043 0x19bc188820705da) (w 0x843d880430f5a 0x545218abf0f82 0x4c10b80070022 0x6643c0401192ae)) (q (w 0x21c02f40138ec2 0x4f403680c1021e 0x40a180230cae 0x26cc0d540158022) (w 0x1bec0b0838911d2 0x65c00a80fa8043 0x8c060865701fa 0x40a18007003a)))) (q (q (q (w 0x81c01682f8802b 0x96063810d04b2 0x45401282071369 0x255c010402583a6) (w 0x1efa010c06b0002 0x1dac2f3802f0b56 0x1b401089ed0332 0x1eec05c8485004a)) (q (w 0x560088007002a 0x195c09e806d0041 0x50c00e80231002 0x400880070f5a) (w 0x65c0094011802a 0x8c32b80c101fa 0x4ca009c143000e 0x3543a887650a62))) (q (q (w 0x42402383ef1652 0x3c4de81d301ee 0x2e444281250646 0x65c00e800703a6) (w 0x4f4040806d0182 0x4c0a180230cae 0x3e00380010022 0x1f2c594800d01a9)) (q (w 0x4c0e9800f1056 0x30400e80b9110a 0x8c32b813d0102 0x1c00081430022) (w 0x165413f8152801b 0x45400c859d039e 0xd6c05789851496 0x221459481d301aa)))))) (q (q (q (q (q (w 0xb24488400f8172 0x96400d8a49027e 0x2bc46080e7001e 0x2ca429781d301aa) (w 0x69a009c0b9110a 0xfb424f84a11546 0x1b408083d707b2 0x1edc3d38a870026)) (q (w 0x2ca429787c112a6 0x35419580b9110a 0x4400081d30f7a 0x56003800d0f76) (w 0x179c0ca80ab0f11 0x1e9c00789e30776 0x74c06a83350f6e 0x254c00a87b1000e))) (q (q (w 0x1eec00887bd0f82 0xf4c00f400d801a 0xb435d849f0b02 0x37c17a82890236) (w 0x4f4007c06d022e 0x1fc44a8143002b 0x3c0124019800e 0x400680190f76)) (q (w 0x44003807f0c5a 0x1fc44a8014801b 0x50c003800d0f5a 0x28ea007c0110002) (w 0x2004036800f07de 0x65c00e813d0eaa 0x3407787ad1016 0x1fc0578895092e)))) (q (q (q (w 0x1c00080110286 0x225435280da8003 0x1c4000400d80fe 0x1f408780da801f) (w 0x200ac0010023 0x5bc3da40198b72 0x1ecc0a0876b0336 0x1ec400c87bf0b7e)) (q (w 0x560078001002a 0x504411819b0eed 0x16fc3ca805f0ae6 0x40118195117a) (w 0x20b4007882f13da 0x5400380890032 0x1ecc2b985e68037 0x1efc0ca85bf0f12))) (q (q (w 0x1f0401188bd0032 0x1c00a89ed0036 0x3200ac00f0002 0x54008806d01d2) (w 0xc4543400d8002 0x2543ae401187de 0x1b403d80110eca 0x40403e401180fa)) (q (w 0xd7c3a3819d0a4a 0x3c2dc801107da 0x342df805f021e 0x360038001002a) (w 0x101c2b981930f11 0x16e43df81410ed6 0x16fc04f87b30db6 0x3c000800d0f82))))) (q (q (q (q (w 0x2540c98168801b 0x1eb42dc880f0052 0x16fc02f8023117a 0x21d403e4011900a) (w 0x440ce819b10d6 0x16fc00787ad000e 0x6005800d0002 0xbf2006c2150185)) (q (w 0x22dc0c2400f8356 0x60a008c007015a 0xbec17e82890382 0x1a0a00cc005002b) (w 0x4417d401b833e 0x46000821d031e 0xb4103818f028d 0x4003811705fa))) (q (q (w 0x1bac0e3401d8016 0x1040c288051372 0xbf40c3800f00b2 0x1a3401188bd0002) (w 0x16ec003800b00fe 0x442df801d031e 0x2b200ec0010316 0x240918185031e)) (q (w 0x260008007003a 0x1c17e800d001d 0x10cc0088009001b 0x1f542fd40098022) (w 0x3e005856f05f6 0x46511834d0089 0x18b402089b90219 0x3c011807f117a)))) (q (q (q (w 0x81c03685bf0b76 0x61c17e8015030a 0x1c0c58127011e 0x14001800b0002) (w 0x7c00b400f8012 0x25742ab801104b2 0x61c17e820700d6 0x240c7800f000a)) (q (w 0x1400a8001000e 0x2c00380090006 0x572001c00102be 0x4003801b13ea) (w 0x26dc0c240058006 0x6c0c382fb035a 0x77400281dd033e 0x40af80030002))) (q (q (w 0x288c30880dc800b 0x1ac1c48045063a 0x40c38003000a 0x2c49889e08013) (w 0x14004800c801f 0x1bac0d980a0801b 0x16e408880290116 0x2c02f806b0a26)) (q (w 0x1dcc27d80128023 0x22c5a2846500c2 0x1fc316807500d6 0x56005805f008e) (w 0x201442185510025 0x1d400880150142 0x9e4565806d0122 0x61c17d871f030a)))))))) (q (q (w 0x1c8436d806b0036 0x261403f862d013e 0x240038047015e 0x62c00180050016) (w 0x3c00c8001001a 0x2c00080070012 0x40af80050006 0xc0c880008007)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h80 h93 h94 h95 h96 h97 h109 h111 h119 h120 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u56 := (R u120 Z2859 120)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2517968 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4038,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1009 82),(R u57 Z2080 57),(R u63 Z3235 63)⟩,⟨Z314,(R Z1256 u29 29),Z2256,Z3560⟩,⟨Z520,Z1519,(R (R Z2539 u97 97) u121 121),Z3806⟩,⟨(R u80 Z755 80),(R Z1877 u45 45),(R u120 Z2901 120),Z3934⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4103,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1076,(R u98 Z2157 98),Z3327⟩,⟨Z343,(R u82 Z1328 82),(R u109 Z2320 109),Z3635⟩,⟨Z550,(R u98 Z1737 98),(R (R Z2620 u55 55) u59 59),Z3858⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1922 34),(R u57 Z2969 57),Z3956⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4134,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1153 u55 55),(R Z2193 u59 59),Z3432⟩,⟨(R u80 Z388 80),(R u123 Z1376 123),(R u109 Z2361 109),Z3686⟩,⟨Z615,Z1779,(R u120 Z2691 120),Z3883⟩,⟨(R u82 Z910 82),(R Z1982 u55 55),(R u127 (R u123 Z3062 123) 127),Z3980⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4161,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u120 Z1212 120),Z2228,Z3493⟩,⟨(R u65 Z450 65),(R u96 Z1425 96),Z2435,Z3762⟩,⟨(R u109 (R u93 Z663 93) 109),(R u34 Z1813 34),(R (R Z2752 u119 119) u125 125),Z3912⟩,⟨Z964,Z2020,Z3111,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4043,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1026,(R u109 Z2103 109),(R u63 Z3265 63)⟩,⟨Z320,(R Z1285 u121 121),Z2262,Z3577⟩,⟨Z525,(R u63 Z1572 63),(R u34 (R u18 Z2561 18) 34),Z3816⟩,⟨(R u80 Z808 80),(R u109 Z1892 109),(R (R u120 (R Z2909 u119 119) 120) u128 128),Z3940⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4108,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1089 18),Z2166,Z3335⟩,⟨Z347,Z1341,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3642⟩,⟨Z557,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2630,Z3863⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1937 98),Z3003,Z3962⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4140,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1158,(R u123 Z2199 123),Z3446⟩,⟨(R u1 Z417 1),Z1394,Z2367,Z3706⟩,⟨(R (R Z644 u29 29) u45 45),Z1790,Z2707,Z3890⟩,⟨Z917,Z1988,Z3085,Z3984⟩⟩,⟨⟨(R Z296 u66 66),(R u120 (R u96 Z1217 96) 120),Z2232,Z3505⟩,⟨Z471,(R u96 Z1432 96),(R Z2458 u16 16),Z3784⟩,⟨(R u80 Z701 80),(R u98 Z1829 98),Z2763,Z3918⟩,⟨Z970,Z2042,Z3190,Z4017⟩⟩⟩,⟨⟨⟨⟨Z88,Z4049,Z88,Z88⟩,(R Z1048 u29 29),(R u34 Z2122 34),Z3317⟩,⟨Z332,(R u18 Z1296 18),Z2268,Z3582⟩,⟨Z534,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R u98 (R u82 Z2587 82) 98),Z3833⟩,⟨(R u96 (R u80 Z813 80) 96),(R Z1901 u97 97),(R u57 Z2932 57),Z3944⟩⟩,⟨⟨⟨Z139,Z4115,Z139,Z139⟩,(R u82 Z1109 82),Z2174,Z3359⟩,⟨Z351,Z1355,Z2341,Z3651⟩,⟨Z563,Z1763,Z2655,Z3873⟩,⟨(R u18 Z890 18),(R u98 Z1948 98),(R Z3012 u121 121),Z3969⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4149,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1177 u95 95) u119 119),Z2211,Z3462⟩,⟨(R u1 Z424 1),Z1403,Z2381,Z3721⟩,⟨(R u93 Z652 93),(R Z1795 u97 97),(R (R Z2726 u55 55) u61 61),Z3898⟩,⟨Z934,(R Z2006 u111 111),(R Z3093 u59 59),Z3996⟩⟩,⟨⟨Z303,(R u96 Z1225 96),Z2239,Z3524⟩,⟨(R Z510 u66 66),(R u96 Z1439 96),(R u80 Z2474 80),Z3792⟩,⟨Z735,(R u98 Z1839 98),(R u120 Z2782 120),Z3922⟩,⟨(R u18 Z983 18),(R u120 Z2051 120),(R Z3199 u61 61),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4091,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u93 Z1063 93),(R u98 Z2148 98),Z3321⟩,⟨Z336,(R u18 Z1308 18),Z2273,Z3613⟩,⟨Z544,(R u34 (R u1 Z1669 1) 34),Z2604,Z3840⟩,⟨(R u96 (R u80 Z820 80) 96),(R u34 Z1911 34),(R (R (R u57 Z2938 57) u59 59) u61 61),Z3952⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4119,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1135,Z2183,Z3405⟩,⟨(R Z374 u16 16),(R Z1367 u59 59),(R u109 Z2356 109),Z3680⟩,⟨Z574,Z1768,(R u120 Z2678 120),Z3879⟩,⟨(R u82 Z903 82),Z1962,(R u127 (R u123 Z3049 123) 127),Z3974⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4153,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1182,Z2223,Z3467⟩,⟨(R u65 Z443 65),(R Z1415 u32 32),(R u63 Z2399 63),Z3756⟩,⟨(R u109 Z657 109),(R u34 Z1801 34),(R (R Z2747 u119 119) u125 125),Z3906⟩,⟨Z949,Z2011,(R u123 Z3099 123),Z4005⟩⟩,⟨⟨Z307,Z1235,Z2250,Z3540⟩,⟨Z516,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z2488,Z3800⟩,⟨(R Z748 u16 16),Z1855,(R u120 Z2794 120),Z3929⟩,⟨(R u82 Z998 82),Z2059,(R (R Z3224 u125 125) u128 128),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4039,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1011 82),(R Z2086 u45 45),(R u63 Z3236 63)⟩,⟨Z315,(R u93 Z1262 93),Z2257,Z3572⟩,⟨Z521,Z1520,(R u34 (R u18 Z2551 18) 34),Z3809⟩,⟨Z761,(R u109 Z1880 109),(R u120 Z2904 120),Z3935⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4105,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1077 18),(R u98 Z2158 98),Z3328⟩,⟨Z344,(R u82 Z1329 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3637⟩,⟨Z551,(R u98 Z1739 98),(R u123 Z2622 123),Z3859⟩,⟨(R u18 (R u1 Z836 1) 18),Z1929,(R u57 Z2971 57),Z3959⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4135,(R Z193 u66 66),(R Z193 u66 66)⟩,(R Z1154 u55 55),(R Z2195 u59 59),Z3434⟩,⟨Z402,(R u123 Z1377 123),(R u109 Z2362 109),Z3688⟩,⟨Z618,Z1781,(R u120 Z2692 120),Z3884⟩,⟨(R u82 Z912 82),(R Z1983 u55 55),(R u127 (R u123 Z3063 123) 127),Z3981⟩⟩,⟨⟨⟨Z249,Z4167,Z249,Z249⟩,(R u96 Z1213 96),Z2229,Z3495⟩,⟨(R u65 Z452 65),(R u96 Z1426 96),Z2436,Z3763⟩,⟨(R u109 (R u93 Z664 93) 109),(R u98 Z1826 98),Z2753,Z3913⟩,⟨Z965,Z2026,(R Z3123 u128 128),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4044,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1027,(R (R Z2114 u97 97) u121 121),(R u63 Z3267 63)⟩,⟨Z329,Z1288,Z2265,Z3578⟩,⟨Z529,(R u63 Z1573 63),(R u98 (R u82 Z2577 82) 98),Z3817⟩,⟨(R u96 (R u80 Z809 80) 96),(R u109 Z1893 109),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z3941⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4109,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1094 18),Z2170,Z3337⟩,⟨Z348,Z1343,(R (R u109 Z2327 109) u125 125),Z3644⟩,⟨Z559,Z1746,(R u123 Z2634 123),Z3864⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1938 98),Z3004,Z3963⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4141,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1161,(R u123 Z2204 123),Z3452⟩,⟨(R u1 Z420 1),Z1397,Z2369,Z3716⟩,⟨(R u109 Z648 109),Z1791,(R (R Z2721 u55 55) u61 61),Z3895⟩,⟨Z922,Z1991,Z3087,Z3993⟩⟩,⟨⟨(R Z298 u66 66),(R u120 Z1218 120),Z2233,Z3517⟩,⟨Z472,(R u96 Z1433 96),(R Z2459 u16 16),Z3786⟩,⟨(R u80 Z710 80),(R u98 Z1836 98),(R Z2776 u56 56),Z3919⟩,⟨(R u18 Z972 18),(R u120 Z2043 120),Z3194,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4079,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u93 Z1051 93),(R u34 Z2126 34),Z3318⟩,⟨Z333,(R u18 Z1297 18),Z2269,Z3587⟩,⟨Z539,(R u34 (R u1 Z1663 1) 34),Z2594,Z3835⟩,⟨(R u96 (R u80 Z815 80) 96),Z1905,(R (R (R u57 Z2933 57) u59 59) u61 61),Z3947⟩⟩,⟨⟨⟨Z146,Z4116,Z146,Z146⟩,(R u82 Z1115 82),Z2177,Z3363⟩,⟨Z353,(R Z1363 u59 59),Z2343,Z3665⟩,⟨Z564,Z1764,Z2656,Z3874⟩,⟨(R u18 Z894 18),(R u98 Z1950 98),(R Z3013 u121 121),Z3970⟩⟩,⟨⟨⟨Z218,Z4150,Z218,Z218⟩,(R (R Z1179 u95 95) u119 119),(R u123 Z2212 123),Z3463⟩,⟨(R u1 Z426 1),Z1404,(R u63 Z2388 63),Z3722⟩,⟨(R u109 Z653 109),(R Z1796 u97 97),Z2733,Z3900⟩,⟨Z935,(R (R Z2008 u111 111) u119 119),(R Z3094 u59 59),Z3999⟩⟩,⟨⟨Z304,(R u120 (R u96 Z1226 96) 120),Z2240,Z3536⟩,⟨Z512,Z1444,(R u80 Z2476 80),Z3793⟩,⟨(R Z745 u16 16),(R u98 Z1841 98),(R u120 Z2783 120),Z3923⟩,⟨(R u18 Z985 18),(R u120 Z2054 120),(R Z3200 u61 61),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4093,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u93 Z1064 93),(R u98 Z2151 98),Z3323⟩,⟨Z340,(R u82 Z1316 82),(R u109 Z2307 109),Z3620⟩,⟨Z545,(R u34 (R Z1729 u2 2) 34),(R (R Z2615 u55 55) u59 59),Z3841⟩,⟨(R u96 (R u80 Z822 80) 96),(R u34 Z1912 34),Z2965,Z3953⟩⟩,⟨⟨⟨Z174,Z4122,Z174,Z174⟩,Z1141,Z2185,Z3412⟩,⟨(R Z375 u16 16),Z1369,(R u109 Z2357 109),Z3682⟩,⟨(R Z588 u16 16),Z1769,(R u120 Z2679 120),Z3880⟩,⟨(R u82 Z906 82),Z1965,(R u127 (R u123 Z3050 123) 127),Z3975⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4156,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1185,Z2224,Z3488⟩,⟨(R u65 Z446 65),(R Z1420 u32 32),(R u63 Z2401 63),Z3758⟩,⟨(R u93 Z658 93),(R u34 Z1802 34),(R (R Z2748 u119 119) u125 125),Z3907⟩,⟨Z950,Z2013,(R u123 Z3101 123),Z4006⟩⟩,⟨⟨Z308,(R u57 Z1239 57),Z2253,Z3542⟩,⟨Z517,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R u57 Z2499 57),Z3801⟩,⟨(R Z749 u16 16),Z1856,Z2804,Z3931⟩,⟨(R u82 Z999 82),Z2064,(R (R (R Z3225 u94 94) u125 125) u128 128),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4041,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1012 82),(R u109 Z2091 109),(R u63 Z3246 63)⟩,⟨Z317,(R u93 Z1267 93),Z2258,Z3574⟩,⟨Z522,(R (R Z1522 u29 29) u32 32),(R u34 (R u18 Z2557 18) 34),Z3810⟩,⟨(R (R Z776 u95 95) u111 111),Z1881,(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3938⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4106,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1081 18),(R u98 Z2160 98),Z3331⟩,⟨Z345,(R u82 Z1334 82),(R (R u109 Z2324 109) u111 111),Z3639⟩,⟨Z555,(R u98 Z1740 98),(R u123 Z2628 123),Z3860⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1932 98),(R u57 Z2972 57),Z3960⟩⟩,⟨⟨⟨Z194,Z4136,Z194,Z194⟩,(R Z1155 u55 55),(R Z2196 u59 59),Z3437⟩,⟨Z406,(R u123 Z1383 123),(R u109 Z2363 109),Z3697⟩,⟨Z619,Z1782,Z2697,Z3885⟩,⟨(R u82 Z914 82),(R Z1984 u55 55),(R u123 (R Z3068 u121 121) 123),Z3982⟩⟩,⟨⟨Z261,Z1214,Z2230,Z3496⟩,⟨Z455,(R u96 Z1427 96),Z2437,Z3764⟩,⟨(R Z694 u16 16),(R u98 Z1827 98),Z2761,Z3916⟩,⟨Z966,Z2039,Z3177,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4045,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1039,Z2117,(R u63 Z3270 63)⟩,⟨Z330,(R u18 Z1290 18),Z2266,Z3579⟩,⟨Z530,(R (R Z1574 u29 29) u32 32),(R u98 (R u82 Z2583 82) 98),Z3823⟩,⟨(R u80 Z810 80),Z1894,(R (R u120 Z2911 120) u128 128),Z3942⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4112,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1103 82),Z2171,Z3339⟩,⟨Z349,Z1344,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3647⟩,⟨Z561,Z1751,(R Z2643 u119 119),Z3866⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1942 98),Z3007,Z3964⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4142,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1167,(R u123 Z2206 123),Z3458⟩,⟨(R u1 Z421 1),Z1398,Z2374,Z3718⟩,⟨(R u93 Z650 93),(R Z1793 u97 97),(R (R Z2722 u55 55) u61 61),Z3896⟩,⟨Z924,Z1997,Z3091,Z3994⟩⟩,⟨⟨Z300,(R u120 (R u96 Z1223 96) 120),Z2235,Z3521⟩,⟨(R Z484 u2 2),(R u96 Z1437 96),(R Z2460 u16 16),Z3787⟩,⟨(R Z722 u94 94),(R u98 Z1837 98),(R Z2779 u56 56),Z3920⟩,⟨(R u18 Z973 18),(R u120 Z2045 120),Z3195,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4081,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u93 Z1057 93),(R u34 Z2128 34),Z3319⟩,⟨Z334,(R u18 Z1299 18),Z2270,Z3601⟩,⟨Z542,(R u34 (R u1 Z1666 1) 34),Z2597,Z3837⟩,⟨(R u96 (R u80 Z817 80) 96),(R u34 Z1906 34),(R (R (R u57 Z2934 57) u59 59) u61 61),Z3949⟩⟩,⟨⟨⟨Z158,Z4117,Z158,Z158⟩,(R u82 Z1121 82),Z2179,Z3392⟩,⟨Z369,(R Z1364 u59 59),Z2345,Z3670⟩,⟨Z565,Z1765,(R Z2670 u56 56),Z3875⟩,⟨(R u18 (R Z900 u2 2) 18),Z1958,(R Z3015 u121 121),Z3972⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4151,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1180 u95 95) u119 119),(R u123 Z2216 123),Z3464⟩,⟨Z429,Z1410,(R u63 Z2390 63),Z3724⟩,⟨(R u109 (R u93 Z654 93) 109),Z1799,Z2736,Z3901⟩,⟨Z936,(R (R Z2009 u111 111) u119 119),(R Z3095 u59 59),Z4000⟩⟩,⟨⟨Z305,(R u120 Z1227 120),Z2242,Z3538⟩,⟨Z513,(R u93 Z1490 93),(R u80 Z2479 80),Z3794⟩,⟨(R Z746 u16 16),Z1850,Z2787,Z3926⟩,⟨(R u18 Z986 18),(R u120 Z2056 120),(R Z3202 u61 61),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4099,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u93 Z1069 93),(R u98 Z2152 98),Z3324⟩,⟨Z341,(R u82 Z1322 82),(R u109 Z2309 109),Z3632⟩,⟨Z546,(R u98 Z1735 98),(R (R Z2616 u55 55) u59 59),Z3848⟩,⟨(R u96 (R u80 Z823 80) 96),(R u34 Z1916 34),(R u57 Z2966 57),Z3954⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4123,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1151 u55 55),Z2188,Z3417⟩,⟨Z376,(R u123 Z1371 123),(R u109 Z2358 109),Z3683⟩,⟨(R Z590 u16 16),Z1777,(R u120 Z2680 120),Z3881⟩,⟨(R u82 Z907 82),(R Z1979 u55 55),(R u127 (R u123 Z3051 123) 127),Z3976⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4157,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1188,Z2226,Z3489⟩,⟨(R u65 Z447 65),(R u96 Z1421 96),(R u63 Z2402 63),Z3759⟩,⟨(R u109 Z659 109),(R u34 Z1810 34),(R Z2749 u119 119),Z3909⟩,⟨Z960,Z2015,(R u123 Z3105 123),Z4007⟩⟩,⟨⟨Z309,(R u57 Z1245 57),Z2254,Z3543⟩,⟨Z518,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z2511,Z3803⟩,⟨(R u80 Z751 80),Z1862,(R u120 Z2897 120),Z3932⟩,⟨(R u82 Z1000 82),(R u57 Z2067 57),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4042,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1023,(R u109 Z2097 109),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z318,(R u93 Z1273 93),Z2261,Z3575⟩,⟨Z524,(R u63 Z1571 63),(R u34 (R u18 Z2560 18) 34),Z3813⟩,⟨(R u96 (R u80 Z806 80) 96),(R u109 Z1886 109),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z3939⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4107,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1083 18),(R u98 Z2161 98),Z3333⟩,⟨Z346,(R Z1337 u94 94),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3641⟩,⟨Z556,(R u98 Z1742 98),(R u123 Z2629 123),Z3861⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1936 98),Z2991,Z3961⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4139,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1156,Z2198,Z3439⟩,⟨(R u1 Z411 1),(R Z1388 u95 95),(R u109 Z2365 109),Z3703⟩,⟨Z620,Z1789,Z2700,Z3886⟩,⟨(R u82 (R Z916 u66 66) 82),Z1985,Z3071,Z3983⟩⟩,⟨⟨Z262,(R u120 Z1215 120),Z2231,Z3498⟩,⟨Z460,Z1428,(R Z2457 u16 16),Z3774⟩,⟨(R Z695 u16 16),(R u98 Z1828 98),Z2762,Z3917⟩,⟨Z967,(R u120 Z2040 120),Z3189,Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4048,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z1044 u29 29),(R u34 Z2119 34),(R (R Z3290 u32 32) u56 56)⟩,⟨Z331,(R u18 Z1293 18),Z2267,Z3581⟩,⟨Z531,(R u96 (R u80 Z1649 80) 96),(R u98 (R u82 Z2586 82) 98),Z3830⟩,⟨(R u96 (R u80 Z811 80) 96),(R u109 Z1898 109),(R u57 Z2922 57),Z3943⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4113,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1108 82),Z2172,Z3341⟩,⟨Z350,Z1349,Z2329,Z3649⟩,⟨Z562,Z1754,Z2647,Z3868⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1943 98),Z3010,Z3967⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4143,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1176 u95 95),(R u123 Z2210 123),Z3460⟩,⟨(R u1 Z423 1),Z1402,Z2375,Z3719⟩,⟨(R u109 Z651 109),(R Z1794 u97 97),(R (R Z2724 u55 55) u61 61),Z3897⟩,⟨Z926,(R (R Z2005 u111 111) u119 119),(R Z3092 u59 59),Z3995⟩⟩,⟨⟨Z302,(R u120 Z1224 120),Z2236,Z3522⟩,⟨(R Z507 u66 66),(R u96 Z1438 96),(R Z2461 u16 16),Z3789⟩,⟨Z724,(R u98 Z1838 98),(R u120 Z2781 120),Z3921⟩,⟨(R u18 Z974 18),(R u120 Z2047 120),(R Z3198 u61 61),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4085,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u93 Z1058 93),(R u98 Z2145 98),Z3320⟩,⟨Z335,(R u18 Z1303 18),Z2272,Z3606⟩,⟨Z543,(R u34 (R u1 Z1668 1) 34),Z2598,Z3839⟩,⟨(R u96 (R u80 Z819 80) 96),(R u34 Z1910 34),(R (R (R u57 Z2935 57) u59 59) u61 61),Z3950⟩⟩,⟨⟨⟨Z159,Z4118,Z159,Z159⟩,Z1129,Z2181,Z3397⟩,⟨Z372,(R Z1366 u59 59),Z2349,Z3672⟩,⟨Z573,Z1766,(R Z2673 u56 56),Z3876⟩,⟨(R u82 Z901 82),Z1959,(R Z3016 u121 121),Z3973⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4152,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1181 u95 95) u119 119),(R Z2218 u111 111),Z3465⟩,⟨(R u65 Z440 65),Z1414,(R u63 Z2392 63),Z3755⟩,⟨(R u93 Z656 93),(R u34 Z1800 34),Z2745,Z3904⟩,⟨Z940,(R (R Z2010 u111 111) u119 119),(R Z3096 u59 59),Z4004⟩⟩,⟨⟨Z306,(R u120 (R u96 Z1228 96) 120),Z2243,Z3539⟩,⟨Z515,(R (R (R u93 Z1494 93) u94 94) u95 95),(R (R Z2482 u111 111) u128 128),Z3799⟩,⟨(R Z747 u16 16),Z1852,(R u120 Z2793 120),Z3928⟩,⟨(R u82 Z997 82),(R u120 Z2057 120),Z3220,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4101,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1072,(R u98 Z2154 98),Z3325⟩,⟨Z342,(R u82 Z1323 82),(R u109 Z2311 109),Z3633⟩,⟨Z547,(R u98 Z1736 98),(R (R Z2619 u55 55) u59 59),Z3854⟩,⟨(R u80 Z825 80),(R u34 Z1917 34),(R u57 Z2968 57),Z3955⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4133,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1152 u55 55),(R Z2191 u59 59),Z3427⟩,⟨(R u80 Z387 80),Z1375,(R u109 Z2359 109),Z3684⟩,⟨(R Z591 u16 16),Z1778,(R u120 Z2690 120),Z3882⟩,⟨(R u82 Z909 82),(R Z1981 u55 55),(R u127 (R u123 Z3061 123) 127),Z3979⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4160,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 Z1210 96),Z2227,Z3491⟩,⟨(R u65 Z449 65),Z1423,(R Z2404 u45 45),Z3760⟩,⟨(R u109 (R u93 Z660 93) 109),(R u34 Z1811 34),(R (R Z2750 u119 119) u125 125),Z3911⟩,⟨Z962,Z2016,(R u123 Z3106 123),Z4008⟩⟩,⟨⟨Z310,(R u57 Z1251 57),Z2255,Z3559⟩,⟨Z519,(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R Z2538 u97 97) u121 121),Z3805⟩,⟨(R u80 Z752 80),Z1868,(R u120 Z2898 120),Z3933⟩,⟨(R u82 Z1007 82),(R u57 Z2074 57),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4036⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
