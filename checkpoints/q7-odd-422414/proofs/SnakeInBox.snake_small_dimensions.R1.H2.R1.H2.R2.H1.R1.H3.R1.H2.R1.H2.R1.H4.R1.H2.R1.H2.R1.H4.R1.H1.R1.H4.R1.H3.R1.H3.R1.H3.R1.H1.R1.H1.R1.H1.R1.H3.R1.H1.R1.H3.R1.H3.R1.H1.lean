import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2501441 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3440993) (lf 90119) (lf 90119)) (lf 1417385) (lf 1630279) (lf 1941733)) (node (node (lf 112710479126669) (lf 126453501706256) (lf 112710479126669) (lf 112710479126669)) (lf 4094009387) (lf 15906513101) (lf 1925295)) (node (node (lf 954862087519248530) (lf 13825761358) (lf 954862087519248530) (lf 954862087519248530)) (lf 4094074931) (lf 14564368595) (lf 139104597410012)) (node (node (lf 85837127663781805736280076) (lf 117661569302606) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1414163272302936090) (lf 14161633435) (lf 3178801))) (node (node (node (lf 2617434119) (lf 3457387) (lf 2617434119) (lf 2617434119)) (lf 88859811084653856798556166) (lf 963883583378350214) (lf 13282128667113555558440)) (node (node (lf 43433863536647) (lf 10201374744) (lf 43433863536647) (lf 43433863536647)) (lf 1433647) (lf 14027448523) (lf 203417436569682)) (node (node (lf 84023517546404981246148614) (lf 16912449571) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 16443154581) (lf 12617996333166656798742) (lf 3195139)) (node (node (lf 52228882915351) (lf 138552827412566) (lf 52228882915351) (lf 52228882915351)) (lf 8389107771) (lf 16980386013) (lf 3391803))) (node (node (node (lf 110511187370119) (lf 3252619) (lf 110511187370119) (lf 110511187370119)) (lf 7046832169) (lf 14027399305) (lf 1630362445917470794)) (node (node (lf 114910844690577) (lf 10469810204) (lf 114910844690577) (lf 114910844690577)) (lf 3288702993) (lf 114912858284177) (lf 1117027413064843444)) (node (node (lf 84122774184073) (lf 12214362166) (lf 84122774184073) (lf 84122774184073)) (lf 828762948696850582) (lf 66526426882121) (lf 3424537)) (node (node (lf 53328528793617) (lf 16912449637) (lf 53328528793617) (lf 53328528793617)) (lf 139100905971869) (lf 6510338127) (lf 3260741))) (node (node (node (lf 11476770955) (lf 3506559) (lf 11476770955) (lf 11476770955)) (lf 32438747488267) (lf 15772246155) (lf 139104127639757)) (node (node (lf 10403094675) (lf 827422) (lf 10403094675) (lf 10403094675)) (lf 3959857203) (lf 5839167571) (lf 136905573990584)) (node (node (lf 17044376608779) (lf 15369453626) (lf 17044376608779) (lf 17044376608779)) (lf 101717107974297) (lf 136903762043033) (lf 3260709)) (node (lf 123156108116120) (lf 1441222253529661472) (lf 123709823844512) (lf 3260753)))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 1138823) (lf 1138823)) (lf 1876141) (lf 56630687948871) (lf 57731273482279)) (node (node (lf 1171471) (lf 138548129792016) (lf 1171471) (lf 1171471)) (lf 7315267629) (lf 15906480269) (lf 1080992568866095278)) (node (node (lf 30238650343447) (lf 15033720928) (lf 30238650343447) (lf 30238650343447)) (lf 7852204085) (lf 14832836821) (lf 1139544861982818492)) (node (node (lf 121508719730837) (lf 126457662455886) (lf 121508719730837) (lf 121508719730837)) (lf 103916399583387) (lf 14765605018) (lf 3195187))) (node (node (node (lf 11208302727) (lf 3309933) (lf 11208302727) (lf 11208302727)) (lf 127005875314855) (lf 5436416071) (lf 136904835915945)) (node (node (lf 96216999387271) (lf 16107372568) (lf 96216999387271) (lf 96216999387271)) (lf 25841409253391) (lf 1712209) (lf 2007157)) (node (node (lf 118207768879239) (lf 11677491246) (lf 118207768879239) (lf 118207768879239)) (lf 31339772698647) (lf 119311441649815) (lf 3326211)) (node (node (lf 10551960966121102983182) (lf 128657893703776) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 68723570860061) (lf 16980353229) (lf 3277117))) (node (node (node (lf 110512261243017) (lf 3539321) (lf 110512261243017) (lf 110512261243017)) (lf 12416524455) (lf 8560262142083443769480) (lf 15906726091)) (node (node (lf 7674638256168252850316) (lf 16107405340) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318524493969) (lf 132506252353741) (lf 66528306077753)) (node (node (lf 119307817394327) (lf 12214640694) (lf 119307817394327) (lf 119307817394327)) (lf 3825655861) (lf 53332287332377) (lf 3326235)) (node (node (lf 2214830097) (lf 136354877866086) (lf 2214830097) (lf 2214830097)) (lf 1135011022027194524) (lf 6375989279) (lf 3211591))) (node (node (node (lf 13624270987) (lf 9663922192) (lf 13624270987) (lf 13624270987)) (lf 90068884478223274941366282) (lf 6241755211) (lf 132507057627309)) (node (node (lf 12013723795) (lf 1966110) (lf 12013723795) (lf 12013723795)) (lf 3691405331) (lf 14430150867) (lf 2072701)) (node (node (lf 10404098780955983101962) (lf 136351925076026) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 136901614297241) (lf 136904298930377) (lf 3211559)) (node (lf 352291) (lf 680003) (lf 1859683) (lf 3342675)))) (node (node (node (node (lf 1335435) (lf 3539303) (lf 1335435) (lf 1335435)) (lf 30239724216359) (lf 98530627489893313900199942) (lf 1612345848116068390)) (node (node (lf 25840603766799) (lf 10939990040) (lf 25840603766799) (lf 25840603766799)) (lf 11611234445) (lf 44535523139599) (lf 16175145169)) (node (node (lf 47830836371475) (lf 15435874339) (lf 47830836371475) (lf 47830836371475)) (lf 12685058227) (lf 14832803989) (lf 8658067577)) (node (node (lf 8117414157133615939732) (lf 138552290541646) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103366643826842) (lf 68725987057749) (lf 3359031))) (node (node (node (lf 13355835527) (lf 3359091) (lf 13355835527) (lf 13355835527)) (lf 6715398561535624495238) (lf 7047094345) (lf 136904835670185)) (node (node (lf 927837190347636870) (lf 10469269532) (lf 927837190347636870) (lf 927837190347636870)) (lf 1360112928808026126) (lf 53331750395921) (lf 8389566549)) (node (node (lf 819738705199775878) (lf 11677769774) (lf 819738705199775878) (lf 819738705199775878)) (lf 1396146674501730326) (lf 118761685827734) (lf 3482023)) (node (node (lf 18144022470681) (lf 15435874405) (lf 18144022470681) (lf 18144022470681)) (lf 8389107757) (lf 123709890928797) (lf 3440961))) (node (node (node (lf 1138699) (lf 3391869) (lf 1138699) (lf 1138699)) (lf 15637815465) (lf 12175202411205714526218) (lf 1941613)) (node (node (lf 1812111379) (lf 1335326) (lf 1812111379) (lf 1812111379)) (lf 132503030800529) (lf 123709085524113) (lf 13872528070710125068344)) (node (node (lf 6789122479188201341064) (lf 16107618358) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136297) (lf 123709622509781) (lf 3408159)) (node (node (lf 53328528744465) (lf 138554169589866) (lf 53328528744465) (lf 53328528744465)) (lf 4094042145) (lf 53332555735073) (lf 3342667))) (node (node (node (lf 7453250302387237781643) (lf 100065222246416) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 129205167038635) (lf 7315529805) (lf 9298226494919463764140)) (node (node (lf 14161436819) (lf 11678277678) (lf 14161436819) (lf 14161436819)) (lf 100617462112403) (lf 117661972979858) (lf 14020102025498824900700)) (node (node (lf 102814874558603) (lf 15033172035) (lf 102814874558603) (lf 102814874558603)) (lf 1116994424494424216) (lf 9150593986187843240136) (lf 3244331)) (node (lf 1400995) (lf 11953940565911115726914) (lf 128658163130530) (lf 3473751)))) (node (node (node (node (lf 1006706695) (lf 3342697) (lf 1006706695) (lf 1006706695)) (lf 56628540203047) (lf 127008023060679) (lf 1044962122311188646)) (node (node (lf 43432789794827) (lf 10201096216) (lf 43432789794827) (lf 43432789794827)) (lf 15906250925) (lf 12322848423588720623686) (lf 1085497268139327664)) (node (node (lf 47832447049751) (lf 1966115) (lf 47832447049751) (lf 47832447049751)) (lf 12416622741) (lf 48934106587159) (lf 1056889)) (node (node (lf 18144022454295) (lf 126458199326806) (lf 18144022454295) (lf 18144022454295)) (lf 1548349) (lf 68725987057693) (lf 3506487))) (node (node (node (lf 7305658333200028598407) (lf 3539315) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3825541159) (lf 15638012103) (lf 9150666052578913616040)) (node (node (lf 97316511015053) (lf 102265050841116) (lf 97316511015053) (lf 97316511015053)) (lf 1450033) (lf 123709085573325) (lf 139104933028053)) (node (node (lf 963870385950048390) (lf 16107552814) (lf 963870385950048390) (lf 963870385950048390)) (lf 100617327796375) (lf 66526426882133) (lf 3490065)) (node (node (lf 18144022437905) (lf 1966181) (lf 18144022437905) (lf 18144022437905)) (lf 139100906021045) (lf 139103053717661) (lf 3547567))) (node (node (node (lf 2885902347) (lf 3383707) (lf 2885902347) (lf 2885902347)) (lf 1400875) (lf 15772262603) (lf 13429720636300764741676)) (node (node (lf 3422773267) (lf 548894) (lf 3422773267) (lf 3422773267)) (lf 1080961229026295952) (lf 8265082710607389065360) (lf 136905641107641)) (node (node (lf 7969822190145161576584) (lf 113262180548666) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825541145) (lf 136904298930391) (lf 3522847)) (node (lf 123705863938201) (lf 8657510433) (lf 123709890961617) (lf 3490127))) (node (node (node (lf 95118293049483) (lf 117657408552976) (lf 95118293049483) (lf 95118293049483)) (lf 6862972516324592599178) (lf 14832738507) (lf 1974479)) (node (node (lf 117108257235091) (lf 12483584058) (lf 117108257235091) (lf 117108257235091)) (lf 819754100241744018) (lf 7852433491) (lf 139104664527069)) (node (node (lf 12550627467) (lf 15704342595) (lf 12550627467) (lf 12550627467)) (lf 33539064422427) (lf 9150593986187843141784) (lf 3440943)) (node (lf 10773348927599370633250) (lf 1745101) (lf 893029) (lf 3277149))))) (node (node (node (node (node (lf 548871) (lf 3490145) (lf 548871) (lf 548871)) (lf 1482921) (lf 47834058006599) (lf 2007269)) (node (node (lf 112711552868493) (lf 128652524994576) (lf 112711552868493) (lf 112711552868493)) (lf 7315234859) (lf 14027432077) (lf 1892559)) (node (node (lf 1237015) (lf 14362001443) (lf 1237015) (lf 1237015)) (lf 7852171315) (lf 14832804051) (lf 139104597409980)) (node (node (lf 103914654638235) (lf 123159127523406) (lf 103914654638235) (lf 103914654638235)) (lf 1414162721943142426) (lf 14765670602) (lf 3211569))) (node (node (node (lf 4764917767) (lf 3539307) (lf 4764917767) (lf 4764917767)) (lf 88859811120682653817520134) (lf 1035941177416278150) (lf 13282196222757233557544)) (node (node (lf 43433863667727) (lf 15369175064) (lf 43433863667727) (lf 43433863667727)) (lf 26941189349415) (lf 13893198023) (lf 203417436569650)) (node (node (lf 100615582834835) (lf 16912769148) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 12617996332616565440534) (lf 3227907)) (node (node (lf 52228882915343) (lf 15033213024) (lf 52228882915343) (lf 52228882915343)) (lf 33539064504349) (lf 15101304989) (lf 3473723))) (node (node (node (lf 92919001391241) (lf 3375481) (lf 92919001391241) (lf 92919001391241)) (lf 3825541129) (lf 15638143177) (lf 1630362445917470762)) (node (node (lf 6493974569610265067656) (lf 15369207836) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288670225) (lf 132506252353743) (lf 1135041811574325428)) (node (node (lf 119307280507029) (lf 113261912113206) (lf 119307280507029) (lf 119307280507029)) (lf 101167352037526) (lf 48934106505241) (lf 3490073)) (node (node (lf 6509830175) (lf 16913309820) (lf 6509830175) (lf 6509830175)) (lf 139100905906333) (lf 6510338079) (lf 3293509))) (node (node (node (lf 13624254603) (lf 3539327) (lf 13624254603) (lf 13624254603)) (lf 58827831894059) (lf 1053955576194228362) (lf 139104127639725)) (node (node (lf 12013707411) (lf 1875998) (lf 12013707411) (lf 12013707411)) (lf 3557187603) (lf 5704933395) (lf 1121530463204868280)) (node (node (lf 32437673631771) (lf 126456320278586) (lf 32437673631771) (lf 32437673631771)) (lf 136901614297269) (lf 136904298930389) (lf 3309861)) (node (lf 123156108116112) (lf 1441222253261226016) (lf 123709823778976) (lf 3162451)))) (node (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (lf 1876149) (lf 47834057990151) (lf 56631493189671)) (node (node (lf 17043571204107) (lf 85772107743256) (lf 17043571204107) (lf 17043571204107)) (lf 7315365933) (lf 8707854109071898132620) (lf 16175177961)) (node (node (lf 47830836387863) (lf 1876003) (lf 47830836387863) (lf 47830836387863)) (lf 4094074901) (lf 16443449557) (lf 1139544861982818492)) (node (node (lf 121508719730829) (lf 128656685744206) (lf 121508719730829) (lf 121508719730829)) (lf 102816351084699) (lf 120960373571738) (lf 3277107))) (node (node (node (lf 13355786375) (lf 3342701) (lf 13355786375) (lf 13355786375)) (lf 100617059360903) (lf 5973286983) (lf 136905372803273)) (node (node (lf 113809185431687) (lf 136349643374616) (lf 113809185431687) (lf 113809185431687)) (lf 1360113478899417126) (lf 53331750412365) (lf 8389599349)) (node (node (lf 118209782161559) (lf 113261375242286) (lf 118209782161559) (lf 118209782161559)) (lf 30239992635415) (lf 118211661586583) (lf 3350935)) (node (node (lf 10551960966121102950414) (lf 16107962464) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 4094074909) (lf 14832738461) (lf 3350935))) (node (node (node (lf 900803498022609030) (lf 3187075) (lf 900803498022609030) (lf 900803498022609030)) (lf 11342766217) (lf 1663051) (lf 130307900137643)) (node (node (lf 7674638256168252850312) (lf 136349911810076) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030849705) (lf 123709085556881) (lf 66528305946681)) (node (node (lf 119307280507017) (lf 15369420854) (lf 119307280507017) (lf 119307280507017)) (lf 3825655849) (lf 66526963769417) (lf 3391773)) (node (node (lf 53328528777233) (lf 138553901154406) (lf 53328528777233) (lf 53328528777233)) (lf 4094107697) (lf 1843297) (lf 3342663))) (node (node (node (lf 11476885643) (lf 9663963152) (lf 11476885643) (lf 11476885643)) (lf 90068884532266470469812234) (lf 7315497035) (lf 139104127393965)) (node (node (lf 14161207443) (lf 16643981342) (lf 14161207443) (lf 14161207443)) (lf 3959840787) (lf 118211795902611) (lf 68727329366109)) (node (node (lf 10404224881745549475850) (lf 138550948364346) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 136901614280857) (lf 123709622395033) (lf 3309863)) (node (lf 417827) (lf 811075) (lf 7181492323) (lf 3359063)))) (node (node (node (node (lf 1335443) (lf 3178857) (lf 1335443) (lf 1335443)) (lf 56628003282983) (lf 98531217821732469624815622) (lf 1612345298024710182)) (node (node (lf 43432789811215) (lf 95667712540696) (lf 43432789811215) (lf 43432789811215)) (lf 15906218155) (lf 44535523106831) (lf 16175145137)) (node (node (lf 47832446984211) (lf 15436374118) (lf 47832446984211) (lf 47832446984211)) (lf 12148170901) (lf 16443416725) (lf 8658067553)) (node (node (lf 8117414157133615939724) (lf 123159664394326) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103366643761306) (lf 53332555767837) (lf 3408183))) (node (node (node (lf 11208417415) (lf 3391859) (lf 11208417415) (lf 11208417415)) (lf 8486285992611741450374) (lf 7047159881) (lf 9150666052579048063144)) (node (node (lf 1187857) (lf 10940022812) (lf 1187857) (lf 1187857)) (lf 11879702699) (lf 53331750363153) (lf 8389566517)) (node (node (lf 963853893275631750) (lf 15369355310) (lf 963853893275631750) (lf 963853893275631750)) (lf 1396146124410372118) (lf 118211594469526) (lf 3514795)) (node (node (lf 18144022470673) (lf 15436914790) (lf 18144022470673) (lf 18144022470673)) (lf 8389107741) (lf 139103322218701) (lf 3473729))) (node (node (node (lf 1812062219) (lf 3416479) (lf 1812062219) (lf 1812062219)) (lf 15637881001) (lf 12175328511995280900106) (lf 68726792478797)) (node (node (lf 1812127763) (lf 11677319198) (lf 1812127763) (lf 1812127763)) (lf 797232803100295312) (lf 132505178546321) (lf 13872528070709319761976)) (node (node (lf 7969714099905612644488) (lf 136351656640566) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279136281) (lf 136903762043093) (lf 3440927)) (node (node (lf 6509830169) (lf 16644964472) (lf 6509830169) (lf 6509830169)) (lf 8657543201) (lf 106390194929471084095537184) (lf 3359055))) (node (node (node (lf 86321394720907) (lf 102264245534736) (lf 86321394720907) (lf 86321394720907)) (lf 102816082649227) (lf 5436448781) (lf 9298240007367613317292)) (node (node (lf 7748434236364146507923) (lf 12214255651) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816485367955) (lf 1744981) (lf 14020102025498824900668)) (node (node (lf 10537361547) (lf 827459) (lf 10537361547) (lf 10537361547)) (lf 1531963) (lf 8265118743802991411352) (lf 3309867)) (node (lf 1466531) (lf 1679561) (lf 1876069) (lf 3490135)))) (node (node (node (node (lf 1543626759) (lf 3359083) (lf 1543626759) (lf 1543626759)) (lf 56628003266567) (lf 118210990497927) (lf 1908841)) (node (node (lf 43433863536651) (lf 113259898847256) (lf 43433863536651) (lf 43433863536651)) (lf 12684992653) (lf 12322848423588720623630) (lf 7852548179)) (node (node (lf 47832446984199) (lf 1966243) (lf 47832446984199) (lf 47832446984199)) (lf 16443187381) (lf 48934106488855) (lf 1056865)) (node (node (lf 18144022454287) (lf 128657222615126) (lf 18144022454287) (lf 18144022454287)) (lf 4094124085) (lf 12839492372788570325020) (lf 3522871))) (node (node (node (lf 84122371432583) (lf 3277173) (lf 84122371432583) (lf 84122371432583)) (lf 7046766631) (lf 13490512009) (lf 1925227)) (node (node (lf 114908697059469) (lf 113260167282716) (lf 114908697059469) (lf 114908697059469)) (lf 3288719405) (lf 114912858316945) (lf 139104933028021)) (node (node (lf 1253401) (lf 136351119769646) (lf 1253401) (lf 1253401)) (lf 828762948696850582) (lf 53332287348809) (lf 3211543)) (node (node (lf 2214846489) (lf 1966309) (lf 2214846489) (lf 2214846489)) (lf 103916399599773) (lf 139103053652125) (lf 3178821))) (node (node (node (lf 5033385995) (lf 3408255) (lf 5033385995) (lf 5033385995)) (lf 32438747504683) (lf 13758980235) (lf 13429788191944442740780)) (node (node (lf 5570256915) (lf 13825064990) (lf 5570256915) (lf 5570256915)) (lf 1466419) (lf 8855378520966094717072) (lf 136904835801273)) (node (node (lf 7969822190145161560200) (lf 117660227125306) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8120639529) (lf 123709622509721) (lf 3178789)) (node (lf 123705863938193) (lf 1441184869865881632) (lf 123709890896033) (lf 3539279))) (node (node (node (lf 112710479093899) (lf 123154966773776) (lf 112710479093899) (lf 112710479093899)) (lf 8633859947400709554314) (lf 15906480331) (lf 1974447)) (node (node (lf 99516339658901) (lf 548899) (lf 99516339658901) (lf 99516339658901)) (lf 837768498751226002) (lf 6241853525) (lf 139104664527037)) (node (node (lf 837755303000948874) (lf 1966147) (lf 837755303000948874) (lf 837755303000948874)) (lf 32439015923739) (lf 14832787659) (lf 3457327)) (node (lf 1384611) (lf 1876173) (lf 958565) (lf 3342685))))) (node (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (lf 1876137) (lf 56630151028807) (lf 1892455)) (node (node (lf 918828891648401546) (lf 16107307024) (lf 918828891648401546) (lf 918828891648401546)) (lf 4094042157) (lf 15906611405) (lf 1892527)) (node (node (lf 17044108140563) (lf 14362632278) (lf 17044108140563) (lf 17044108140563)) (lf 4094107701) (lf 16443416787) (lf 139104597278908)) (node (node (lf 86322065875085) (lf 13825253454) (lf 86322065875085) (lf 86322065875085)) (lf 103916399648939) (lf 120960373571738) (lf 3244337))) (node (node (node (lf 9597689991) (lf 3178861) (lf 9597689991) (lf 9597689991)) (lf 100617059377319) (lf 1035945575462789254) (lf 136905372803303)) (node (node (lf 96216999387275) (lf 126454038577176) (lf 96216999387275) (lf 96216999387275)) (lf 26941189349391) (lf 13893165199) (lf 203417436438578)) (node (node (lf 118207768879251) (lf 100067235512366) (lf 118207768879251) (lf 118207768879251)) (lf 31339772796967) (lf 119311441748167) (lf 3260675)) (node (node (lf 10551681742394114621454) (lf 15369764960) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 68723570860085) (lf 16980353237) (lf 3506491))) (node (node (node (lf 110511187435657) (lf 3424633) (lf 110511187435657) (lf 110511187435657)) (lf 7046897705) (lf 14564270217) (lf 1630362445917274154)) (node (node (lf 7674566190327676371080) (lf 126454307012636) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11215841098488869093392) (lf 123709085573265) (lf 2039929)) (node (node (lf 88520954929289) (lf 117659958689846) (lf 88520954929289) (lf 88520954929289)) (lf 100617260679318) (lf 66526426882073) (lf 3244315)) (node (node (lf 2214830105) (lf 128658296356966) (lf 2214830105) (lf 2214830105)) (lf 851282596235411612) (lf 6376054863) (lf 3342661))) (node (node (node (lf 10403045515) (lf 83572547584016) (lf 10403045515) (lf 10403045515)) (lf 58827026554891) (lf 1679437) (lf 139104396091597)) (node (node (lf 14161191059) (lf 15435874334) (lf 14161191059) (lf 14161191059)) (lf 32439284424723) (lf 5839151123) (lf 136904768684216)) (node (node (lf 32437673615379) (lf 128655343566906) (lf 32437673615379) (lf 32437673615379)) (lf 101717107875993) (lf 123709622493337) (lf 3326245)) (node (lf 1335331) (lf 581699) (lf 123709555343520) (lf 3277139)))) (node (node (node (node (lf 1335431) (lf 3424615) (lf 1335431) (lf 1335431)) (lf 1026919682631073954) (lf 56630151012359) (lf 1612345848116297798)) (node (node (lf 17043571204103) (lf 10200793112) (lf 17043571204103) (lf 17043571204103)) (lf 11879686315) (lf 1695823) (lf 16175177937)) (node (node (lf 47832447000599) (lf 1335397) (lf 47832447000599) (lf 47832447000599)) (lf 7852236853) (lf 14564368533) (lf 1056863)) (node (node (lf 6936696433977169445004) (lf 16107814990) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 846779546229620890) (lf 14094516378) (lf 3309875))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (lf 127005875364007) (lf 7047028807) (lf 136905372803241)) (node (node (lf 113811198697611) (lf 138548666662936) (lf 113811198697611) (lf 113811198697611)) (lf 1360113478899417102) (lf 53331750412361) (lf 8121131093)) (node (node (lf 118209782145171) (lf 117659421818926) (lf 118209782145171) (lf 118209782145171)) (lf 1396146674501828646) (lf 118761685926086) (lf 3416479)) (node (node (lf 10551960965571011592206) (lf 136354475212896) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 8389107765) (lf 16980353181) (lf 3375425))) (node (node (node (lf 900812294115631238) (lf 3219847) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637749927) (lf 58829174317131) (lf 15772246187)) (node (node (lf 7674638256168252833928) (lf 138548935098396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849681) (lf 132505178579089) (lf 13872528070710125199448)) (node (node (lf 119307280490633) (lf 126456051843126) (lf 119307280490633) (lf 119307280490633)) (lf 3825655833) (lf 53332287234073) (lf 3490077)) (node (node (lf 6509830173) (lf 16108044394) (lf 6509830173) (lf 6509830173)) (lf 4094107681) (lf 53332555800657) (lf 3195211))) (node (node (node (lf 13624369291) (lf 10939924496) (lf 13624369291) (lf 13624369291)) (lf 102816082665643) (lf 5167996941) (lf 9298240007368016167116)) (node (node (lf 12013756563) (lf 16912449566) (lf 12013756563) (lf 12013756563)) (lf 92484965266054652776169490) (lf 14295916691) (lf 68727329366077)) (node (node (lf 102814874558611) (lf 13825065027) (lf 102814874558611) (lf 102814874558611)) (lf 136901614182553) (lf 136904298930329) (lf 3326247)) (node (lf 811043) (lf 696397) (lf 106993846205060452603936802) (lf 3408215)))) (node (node (node (node (lf 89070240874630) (lf 3211625) (lf 89070240874630) (lf 89070240874630)) (lf 56628540153895) (lf 118211393167559) (lf 15638257831)) (node (node (lf 43433863553039) (lf 100065759117336) (lf 43433863553039) (lf 43433863553039)) (lf 12685025453) (lf 52232104534087) (lf 132507057856721)) (node (node (lf 30238650327047) (lf 15704342563) (lf 30238650327047) (lf 30238650327047)) (lf 16443154611) (lf 9003002018649834406036) (lf 1056893)) (node (node (lf 8117414155484147122316) (lf 14362124374) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 846779546229620890) (lf 68725987057741) (lf 3424567))) (node (node (node (lf 13355901063) (lf 3424627) (lf 13355901063) (lf 13355901063)) (lf 1384489) (lf 14027399367) (lf 8855486620552901755048)) (node (node (lf 82209907429036952849055752) (lf 95667980976156) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11745452199) (lf 12396576851988690042896) (lf 66528305913909)) (node (node (lf 963870386017198226) (lf 126455514972206) (lf 963870386017198226) (lf 963870386017198226)) (lf 101717107957911) (lf 1777753) (lf 3547567)) (node (node (lf 2214846493) (lf 15704342629) (lf 2214846493) (lf 2214846493)) (lf 95509714816837451367415836) (lf 123709890863261) (lf 3506497))) (node (node (node (lf 2885804043) (lf 3539325) (lf 2885804043) (lf 2885804043)) (lf 15637749897) (lf 13893214411) (lf 68726792478765)) (node (node (lf 3422740499) (lf 12214255646) (lf 3422740499) (lf 3422740499)) (lf 1080961229026328744) (lf 132506252353681) (lf 136905641238745)) (node (node (lf 7969822190145161576596) (lf 138550679928886) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3825639449) (lf 119311441764505) (lf 3473695)) (node (node (lf 6509830161) (lf 16913399932) (lf 6509830161) (lf 6509830161)) (lf 3825606689) (lf 106390194929471084095471648) (lf 3440975))) (node (node (node (lf 95117487743115) (lf 9664225296) (lf 95117487743115) (lf 95117487743115)) (lf 129205167055019) (lf 7315628109) (lf 1974507)) (node (node (lf 29139004497941) (lf 12215148598) (lf 29139004497941) (lf 29139004497941)) (lf 102816619585683) (lf 5973385299) (lf 14020102025498824769596)) (node (node (lf 12550643867) (lf 1876035) (lf 12550643867) (lf 12550643867)) (lf 33539064487979) (lf 9150593986187843240088) (lf 3359023)) (node (lf 1859747) (lf 1745097) (lf 827491) (lf 3539287)))) (node (node (node (node (lf 2617368583) (lf 3391851) (lf 2617368583) (lf 2617368583)) (lf 56628540137479) (lf 118211393151111) (lf 66527500755017)) (node (node (lf 25840603750407) (lf 117657945423896) (lf 25840603750407) (lf 25840603750407)) (lf 15906349229) (lf 12322848423588720590862) (lf 7852548147)) (node (node (lf 84022336846697872777953286) (lf 16643981347) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12685058197) (lf 12617996333166656897094) (lf 3162371)) (node (node (lf 18144022421519) (lf 16107880534) (lf 18144022421519) (lf 18144022421519)) (lf 4094124077) (lf 15101305045) (lf 3211577))) (node (node (node (lf 110510650499207) (lf 3309941) (lf 110510650499207) (lf 110510650499207)) (lf 3825606697) (lf 14564335817) (lf 59930564976683)) (node (node (lf 114910844559503) (lf 117658213859356) (lf 114910844559503) (lf 114910844559503)) (lf 3288719401) (lf 123709085573321) (lf 136905641074869)) (node (node (lf 84628054252200188107210772) (lf 138550143057966) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101167352135846) (lf 66526963769431) (lf 3277079)) (node (node (lf 53328528793625) (lf 16643981413) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021037) (lf 9298167940976408625308) (lf 3195205))) (node (node (node (lf 9597722763) (lf 3441023) (lf 9597722763) (lf 9597722763)) (lf 58827026571307) (lf 15772278987) (lf 139104396091627)) (node (node (lf 5570453523) (lf 14362001438) (lf 5570453523) (lf 5570453523)) (lf 32439284441139) (lf 8855446076609772716176) (lf 136905574121688)) (node (node (lf 1269787) (lf 123157785346106) (lf 1269787) (lf 1269787)) (lf 8120639513) (lf 136903762043081) (lf 3195173)) (node (lf 123705863905425) (lf 1441222253529727024) (lf 123709823844560) (lf 3178833))) (node (node (node (lf 112711552835723) (lf 9664503824) (lf 112711552835723) (lf 112711552835723)) (lf 1417261) (lf 13758980237) (lf 1925351)) (node (node (lf 117108525703317) (lf 1335363) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 5973385237) (lf 139104664395965)) (node (node (lf 1286173) (lf 16643981379) (lf 1286173) (lf 1286173)) (lf 1414163272303001642) (lf 14832787611) (lf 3506479)) (node (lf 1417379) (lf 1876181) (lf 1876195) (lf 3318163))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3539297) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482925) (lf 56630687899719) (lf 57731273482311)) (node (node (lf 918828892453707914) (lf 136349106503696) (lf 918828892453707914) (lf 918828892453707914)) (lf 3288702989) (lf 14832738445) (lf 1695919)) (node (node (lf 17044108140551) (lf 15033172003) (lf 17044108140551) (lf 17044108140551)) (lf 3825639445) (lf 14295916693) (lf 139104060407996)) (node (node (lf 121508719763613) (lf 15369617486) (lf 121508719763613) (lf 121508719763613)) (lf 103916399648923) (lf 14765670554) (lf 3162419))) (node (node (node (lf 10134560903) (lf 3244397) (lf 10134560903) (lf 10134560903)) (lf 100616656707719) (lf 1646665) (lf 136904835915977)) (node (node (lf 113809185431691) (lf 128653061865496) (lf 113809185431691) (lf 113809185431691)) (lf 26941189316623) (lf 936862535504150670) (lf 203416228479026)) (node (node (lf 100615582834823) (lf 102266258800686) (lf 100615582834823) (lf 100615582834823)) (lf 31339772796951) (lf 119311441748119) (lf 3293443)) (node (node (lf 10551960966121102983190) (lf 126458870415456) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 68723570860077) (lf 14832803997) (lf 3522875))) (node (node (node (lf 110512261177481) (lf 3449251) (lf 110512261177481) (lf 110512261177481)) (lf 11879653543) (lf 15638012041) (lf 1630361895557480490)) (node (node (lf 7674638247921714299016) (lf 128653330300956) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524526737) (lf 132505178595473) (lf 66528306077785)) (node (node (lf 101715631349911) (lf 123157516910646) (lf 101715631349911) (lf 101715631349911)) (lf 1515577) (lf 66526963769429) (lf 3293467)) (node (node (lf 53328528777241) (lf 16108011622) (lf 53328528777241) (lf 53328528777241)) (lf 1135011022429913260) (lf 6376054815) (lf 3162439))) (node (node (node (lf 11476787339) (lf 85771570872336) (lf 11476787339) (lf 11476787339)) (lf 58827831861259) (lf 5436448843) (lf 139104396091565)) (node (node (lf 10403111059) (lf 15704342558) (lf 10403111059) (lf 10403111059)) (lf 3959873587) (lf 12470386349580669698066) (lf 1121530463204868280)) (node (node (lf 32437673615371) (lf 16107651130) (lf 32437673615371) (lf 32437673615371)) (lf 136901614297257) (lf 136903762026649) (lf 3162407)) (node (lf 319523) (lf 614467) (lf 1013430876934635680) (lf 3293523)))) (node (node (node (node (lf 1204363) (lf 3457383) (lf 1204363) (lf 1204363)) (lf 1368103) (lf 56630687883271) (lf 1612345848116297766)) (node (node (lf 43431850270727) (lf 10200834072) (lf 43431850270727) (lf 43431850270727)) (lf 12684992683) (lf 44535523139655) (lf 16175177905)) (node (node (lf 30238650327059) (lf 1876131) (lf 30238650327059) (lf 30238650327059)) (lf 12416622771) (lf 16443482325) (lf 25636634718)) (node (node (lf 8117288054694580748428) (lf 136353267253326) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 103366643826858) (lf 1810525) (lf 3326259))) (node (node (node (lf 11208351879) (lf 3482023) (lf 11208351879) (lf 11208351879)) (lf 127005875298439) (lf 5973352521) (lf 132506789159081)) (node (node (lf 783705509597364358) (lf 10469228572) (lf 783705509597364358) (lf 783705509597364358)) (lf 1360113478899384334) (lf 53331750412305) (lf 8121131061)) (node (node (lf 118209782145159) (lf 123156980039726) (lf 118209782145159) (lf 118209782145159)) (lf 1396146674501828630) (lf 118761685926038) (lf 3449251)) (node (node (lf 1318945) (lf 138553498501216) (lf 1318945) (lf 1318945)) (lf 4094009373) (lf 139103322218709) (lf 3408193))) (node (node (node (lf 900812294652502150) (lf 3375485) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416589993) (lf 58829174300683) (lf 1062978719843958954)) (node (node (lf 1204243) (lf 286750) (lf 1204243) (lf 1204243)) (lf 132503030833297) (lf 132506252353737) (lf 13872528070710125199416)) (node (node (lf 119309428007061) (lf 128655075131446) (lf 119309428007061) (lf 119309428007061)) (lf 8120639543) (lf 66526963769369) (lf 3359007)) (node (node (lf 2214797329) (lf 136355146301546) (lf 2214797329) (lf 2214797329)) (lf 8657543225) (lf 53332555800609) (lf 3244363))) (node (node (node (lf 13624500363) (lf 95667175669776) (lf 13624500363) (lf 13624500363)) (lf 102815948431499) (lf 6241787981) (lf 8855504637150434525356)) (node (node (lf 14161240211) (lf 11677319203) (lf 14161240211) (lf 14161240211)) (lf 102816619602099) (lf 14430134419) (lf 68727329235005)) (node (node (lf 10537361555) (lf 14362001475) (lf 10537361555) (lf 10537361555)) (lf 833265998702641304) (lf 136903761928345) (lf 3162411)) (node (lf 1368227) (lf 827477) (lf 126459139874978) (lf 3424599)))) (node (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (lf 30239724199943) (lf 113812943986823) (lf 128108608413863)) (node (node (lf 25840603750411) (lf 102264782405656) (lf 25840603750411) (lf 25840603750411)) (lf 11879686285) (lf 43435743043599) (lf 132507057856689)) (node (node (lf 47830836371463) (lf 15704809578) (lf 47830836371463) (lf 47830836371463)) (lf 12685090997) (lf 1761367) (lf 8658034785)) (node (node (lf 8117414157133615890572) (lf 15369683030) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 102816283967642) (lf 53332555702301) (lf 3473719))) (node (node (node (lf 13356032135) (lf 3473779) (lf 13356032135) (lf 13356032135)) (lf 3288670247) (lf 14564270279) (lf 9150634525732254580904)) (node (node (lf 79724190736521) (lf 100066027552796) (lf 79724190736521) (lf 79724190736521)) (lf 792729753094504590) (lf 12396644407632368042000) (lf 112434676557187076642734132)) (node (node (lf 963870386017198214) (lf 128654538260526) (lf 963870386017198214) (lf 963870386017198214)) (lf 101717107859607) (lf 53332287348821) (lf 3383707)) (node (node (lf 53328528793629) (lf 15705350250) (lf 53328528793629) (lf 53328528793629)) (lf 103916399665309) (lf 139103322218653) (lf 3522881))) (node (node (node (lf 5033287691) (lf 3359103) (lf 5033287691) (lf 5033287691)) (lf 8560118009301034123400) (lf 113813212455051) (lf 59930564993069)) (node (node (lf 5570224147) (lf 12482723870) (lf 5570224147) (lf 5570224147)) (lf 1080961229026328720) (lf 8855446076609906966728) (lf 136905641238713)) (node (node (lf 7969822186296669536392) (lf 12482797626) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8120639541) (lf 123709622509769) (lf 3490079)) (node (node (lf 88521223381137) (lf 138555109113976) (lf 88521223381137) (lf 88521223381137)) (lf 8657510449) (lf 106390194929471083827036192) (lf 3457359))) (node (node (node (lf 112709673787531) (lf 113259361976336) (lf 112709673787531) (lf 112709673787531)) (lf 129205167022219) (lf 14027432139) (lf 1974503)) (node (node (lf 86321931657363) (lf 12482723875) (lf 86321931657363) (lf 86321931657363)) (lf 837769598330101922) (lf 6241820755) (lf 14020102025498287898684)) (node (node (lf 12550627475) (lf 15435874371) (lf 12550627475) (lf 12550627475)) (lf 33539064487963) (lf 9150562459341049888920) (lf 3408175)) (node (lf 827445) (lf 1876169) (lf 860261) (lf 3244381)))) (node (node (node (node (lf 4764852231) (lf 3441003) (lf 4764852231) (lf 4764852231)) (lf 88858040197222780681601030) (lf 127008023044231) (lf 66527500754985)) (node (node (lf 43432789794823) (lf 123155503644696) (lf 43432789794823) (lf 43432789794823)) (lf 8707709976289488486540) (lf 12322848423038629232654) (lf 6644457523)) (node (node (lf 84023517438318590189256710) (lf 16644333688) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16443220149) (lf 12617996333166656897046) (lf 3187075)) (node (node (lf 17044242358287) (lf 136353804124246) (lf 17044242358287) (lf 17044242358287)) (lf 4094124061) (lf 15101305037) (lf 3359035))) (node (node (node (lf 92919001325703) (lf 3342709) (lf 92919001325703) (lf 92919001325703)) (lf 3288670217) (lf 15638077641) (lf 58830516477995)) (node (node (lf 114910844559501) (lf 123155772080156) (lf 114910844559501) (lf 114910844559501)) (lf 3288719377) (lf 132505178595529) (lf 1135043461982748852)) (node (node (lf 84628054252200188107210760) (lf 102266795671606) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101167352135830) (lf 53332287348761) (lf 3293463)) (node (node (lf 2214846481) (lf 16644874360) (lf 2214846481) (lf 2214846481)) (lf 139100906021021) (lf 6510338135) (lf 3227973))) (node (node (node (lf 10403029131) (lf 3473791) (lf 10403029131) (lf 10403029131)) (lf 58827831877675) (lf 13893197963) (lf 132507057873101)) (node (node (lf 10134659219) (lf 15033171998) (lf 10134659219) (lf 10134659219)) (lf 3691421747) (lf 1728595) (lf 136905574121656)) (node (node (lf 17044376608787) (lf 12483076154) (lf 17044376608787) (lf 17044376608787)) (lf 94300641405253634983526424) (lf 119311441666201) (lf 3227941)) (node (lf 88521156264080) (lf 1441222253529727008) (lf 1013430876934635680) (lf 3211601))) (node (node (node (lf 95118293082253) (lf 15369109520) (lf 95118293082253) (lf 95118293082253)) (lf 3288703019) (lf 14832771277) (lf 1925327)) (node (node (lf 954862087250813074) (lf 13825064995) (lf 954862087250813074) (lf 954862087250813074)) (lf 3825639475) (lf 7852499029) (lf 139104127525053)) (node (node (lf 85837127663781805736280084) (lf 16912449603) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1414163272303001626) (lf 14832722075) (lf 3522863)) (node (lf 1482915) (lf 125358554317000) (lf 1908965) (lf 3375457))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27661f283eb0c19 0x202a4edc43d07fd 0x21643a7480b90b2 0x22924eec7ad0e9f) (w 0x21643d649df8a9e 0x26ac2a788a893c3 0x19c05749e393a6 0x1ede39a87b693cb)) (q (w 0x277c4d349e787c6 0x1ccc3da49df9392 0x21124f4c75707c6 0x27b63d889eb908e) (w 0x1dd24f7c55f07fd 0x211c40049f190b2 0x170c2eb4845908a 0x1d3c3ff49f38386))) (q (q (w 0x1cdc42b870e93eb 0x27e642c885693ef 0x175c4fdc70f0ffe 0x1e7e42c879e93fb) (w 0x184c4ffc731101d 0x27e64fc88429403 0x160a3bac9e10ee9 0x11dc4ed4a0388ba)) (q (w 0x12ec26083fe940b 0x281e39a87588977 0xaaa39cc8050e71 0x5741c94a098432) (w 0x2836430870e9417 0x1d64387873510c5 0x1dec41787548eb3 0x28461cf88c8941f)))) (q (q (q (w 0x284e309820f0689 0x254250ac1290a61 0xab250bc9c70452 0x234c46b8a1984c6) (w 0x70c0df887a9437 0x1e1e4258786943b 0xf7250fc34f0659 0xa40274a218742)) (q (w 0x10d421e85309447 0x289e50781a8944b 0x28a614782930e05 0x17842f185011409) (w 0x1b92515c5890b0e 0x241400a4a2d8ac2 0x1cde39b884e945f 0x200a518c36502a1))) (q (q (w 0x28ce3da8803900a 0x179251ac82f0fad 0x1c6c46f4a37899e 0x28ee38d889e9473) (w 0x1df43ecc8050fb1 0x1e563978794947b 0x1eba51fc9f50ba9 0x1e823d7c85110a6)) (q (w 0x29063a887a190a6 0x26ba521c71b12b9 0x248c00a4a458e2a 0x24264848014948f) (w 0x1f1247cc8f90029 0x29263b283f10e56 0x16bc525c4bd07fd 0x29362f085e50b66))))) (q (q (q (q (w 0x1c3a525c59f1495 0x12e42f1485d90ba 0x15ac2b283ff0b66 0x16bc1ff4a4f949a) (w 0x11542c44a518b66 0x15544f74a538b52 0x2956398877a93df 0xffa3d9c7b3055e)) (q (w 0x171c4c04a578972 0x171446e4a5991b6 0x5252cca590b92 0x1e42487c3ff121e) (w 0x27b4368479190b2 0x29763c887ac94b7 0x297e2fa85f90c81 0x1d5c19887330f31))) (q (q (w 0x1804301870094c3 0x1fbe42387ee94c7 0x299e2908a658ea6 0x1d4a3f5c8590fd5) (w 0x23d400a4a698f2a 0x1dec417885e91eb 0x29ae157877b8e1e 0x267a3bfc7350efd)) (q (w 0xd12536c945069e 0x16a41ff4a6f845a 0x29ce173833294e3 0x214253ac7eb0ffd) (w 0x1ccc3ab4a7790a6 0x1d5e2b086e08e67 0x29e64a3834f1359 0x7e43ce884d0eb9)))) (q (q (q (w 0x29ee2ce83fe8f3b 0x24164cb89050419 0x1c0a53ec7bb07e1 0x83253fc6010c06) (w 0x1d92491c9c31246 0x1f14395c1f90e56 0x1a92183c3f1060e 0x16223b2c72d1066)) (q (w 0x5e41c94a8188be 0x14ba542c26f1507 0x7cc1a24a8789de 0x1e843c94a8983de) (w 0x2a36173837e9517 0x161a547c7b307c1 0x21643e94a918b42 0x133c52847d38ffe))) (q (q (w 0x2a4e47188ed11d2 0x177254ac71911d5 0x18ac52883ff0992 0x2a5e37086e50d72) (w 0x127454cca350ea9 0x237c38b88ea9537 0x1c6c38c89ac953b 0x14440c48100953f)) (q (w 0x171c4964189863a 0x299c0d54aa191a6 0x2a96469892d1547 0x234a3eac8470fa9) (w 0x160a553c92b0b92 0xe7c4664aa988be 0x278442b4aab8742 0xecc42bc70f07c2)))))) (q (q (q (q (q (w 0x22d41d9893c93c3 0x23ac2e4898e955b 0x27a64f481aa955f 0xd7e4de879d06bd) (w 0x523cec8f10029 0x240400a4a899512 0x2ac62f588e69203 0x402559c5eb1351)) (q (w 0x16ac0c74ab58626 0xabc50781aa956f 0x8ce0f782329573 0x258c47281631189) (w 0x218640288609577 0x1b7a55ec7590355 0xcfa55fc5ff0c06 0x24ea560c12305ea))) (q (q (w 0x1372561c92d0a7a 0x1b4226ec3f507f2 0x216440d4ac58d56 0xea413183809037) (w 0x2b2615f83e2958f 0x1c3415f87b307c5 0x112c26f858c8f67 0x2b3642388349597)) (q (w 0x2b3e03080670185 0x118a42cc8591061 0x2b462c3858d08f2 0xb4a569c6ab0de9) (w 0x1ebc1ef42d3849e 0x13a41ff47af8dea 0x20cc429879295ab 0x1cde39b883095af)))) (q (q (q (w 0x94c22448318dea 0x2b6e42186d295b3 0xe4256ec6010ce1 0xf7a56fc30f062e) (w 0xa3c13d4ae18f5a 0x1c72571c391072e 0x1c3ad8ae59096 0x9741328ae783f2)) (q (w 0x2bae35686d095d3 0x20ca576c6ab11d5 0x13bc5684aef90a6 0x2bce42c884295e3) (w 0xac257ac2b907c5 0x1eb45644af784c6 0x2bee222804c95f3 0x23b257ec34f139d))) (q (q (w 0x1dd41f04aed95da 0xafc1d08775855a 0x1a57fc2630e1a 0x1bca38ec71f0e3a) (w 0x1aac352471f8d52 0x2c0e2f586469603 0x16f2582c8530eed 0xb9c19745bd8a06)) (q (w 0x2c261cc83de960f 0x2c2e1a6834f1155 0x2c364b482631275 0x1e9a587c2190561) (w 0xd3c4c747358e6a 0x2c4610c86128f4f 0x17be0fa85fd0bdd 0x1e5a589c2bf055d))))) (q (q (q (q (w 0x172446f47318e62 0xd3c1f14b159306 0x17042e188da962f 0x1aa43804b15962a) (w 0x1aa41cc87049633 0x2c76545832c9637 0xf8a58fc65d0e01 0x16945384b218f5a)) (q (w 0x1632592c5831647 0x1b02593c17709de 0x212c3ad4b298a16 0x20ca595c1f90fc6) (w 0x194458c4833960a 0x5dc2c34b058d42 0x2cb622f858c9633 0x2082545ca8b06f9))) (q (q (w 0xc7c3804821905e 0xc543604b2f8e0e 0x1cc6398880e9663 0x1e4c407c8531039) (w 0x2cd628284f09667 0x207a59bc6510e0d 0xdf241ac835108e 0x143c3834b398e6a)) (q (w 0x1f8e42587e29677 0x292a59ec6ab1321 0x130c2ee4a4b8b3a 0x2d0622e858c967f) (w 0x2b8e1cb81f115c5 0x24e45a1c2bf1109 0x155c22a83fe968b 0x15441ff4b478aa2)))) (q (q (q (w 0x13bc299852f082a 0x14bc21b84229693 0x10542984b4b8a66 0x12543094b4d8aae) (w 0x1cbc40e880d0c8e 0xac43bb87790e5a 0x203224ac5eb04c6 0x167c1ff472d908e)) (q (w 0x20762cf85828e5f 0x129a5a7c50907fd 0x161a5a8c02f006e 0x142c1ff4b5388f2) (w 0x142c22283fe96ab 0x15442ab83fe96af 0x2d6e14a83c496b3 0xffa5aec41d0a65))) (q (q (w 0x17742988477086a 0x2d862b483fe96bf 0xd12579caf30da1 0x8041b84b6385b6) (w 0x2d9e33e85ee96cb 0x167c5ac4b698c9e 0x1b9418d86c296d7 0x16743974b6d8dba)) (q (w 0xb6410082d696df 0xb6622a84a685af 0x1b725b8cb050c81 0x1b925b9c61b0d52) (w 0x94c31a4b758c36 0x295a5bbc6dd0dc2 0x29541564a57897a 0x2dee124823296f3))))))) (q (q (q (q (q (q (w 0x525bec345067e 0x2b943dd48919122 0x2b9a3ddc3f1000e 0x1782572c2dd05ca) (w 0x525bfc52f0a06 0x133c1ff41fb83f6 0x1b743018b6c9703 0x179423f85e09707)) (q (w 0x178c50285e0970b 0x292652481f8970f 0x17825c4c2b90d31 0x1c025c5c5e3087a) (w 0x1a341ff8b8d8a16 0x14042c14b8f8992 0x2e4e28084f09723 0x2e5649585c51259))) (q (q (w 0x19e443b82bf1255 0x18c436e4b97968a 0x81402383fe9733 0x108621b8420808f) (w 0x2e6e2d484590b11 0x1c125cec9ef1429 0x94c3704b9f8b42 0x29741f14ba18dba)) (q (w 0x2444384ba3865e 0x121c0634ba5924a 0x2d4c2c64ba788fe 0x171c08581a696a7) (w 0x1c3c4fc86d09753 0x174a5d5c6ab13f3 0x15642974bad93f6 0x2ec614e8700975f)))) (q (q (q (w 0x161c2c1806d08c5 0xcbc53481aa9767 0x1c541d983de976b 0x1c6452d83de976f) (w 0x17840ed84da94b7 0x2ee61fc83f50bba 0x1a9a338c4850ce1 0x13a5ddc64706f6)) (q (w 0x175a015c02b0876 0xffa21dc52114ea 0x2d8253ac56b0aca 0x13245c04b618ac6) (w 0xc5418f838e9703 0x2efe0b181a6977b 0x3340648025009d 0x2f060d783de804b))) (q (q (w 0x29a60d38a69065d 0x1c2533ca67034d 0x12b42eb4bc380e6 0x2f1e0de8892978b) (w 0x148438788610fe5 0x2f2642d870e90c3 0xd0a5e5c5991759 0x216a5e6c22706ca)) (q (w 0x2146387885110a6 0x1f141f8485b8de2 0x2f3e34a86dc8f8b 0x21823f9c8050fe5) (w 0x77426d48618232 0x2f4633a85dd0bc2 0xe0c5e9c73510c5 0x1ee43cd4bd58e1e))))) (q (q (q (q (w 0x1c3c19788630f37 0x14b401a852e8f73 0x2f660e98bac97af 0x14b25edc1af0bc5) (w 0x2dda5eecbd70846 0x15642ee4bdf8ab2 0xcfc019823297c3 0xda44494be3867a)) (q (w 0x2f9e08c81a697cb 0x2fa624284810bb9 0xffc5b0850516ed 0x2fb65e785dc97d7) (w 0xcfa5f7c24f0685 0x2f944924bf181d6 0x1efe3df83f097cb 0x1b725f9c6250db9))) (q (q (w 0x2f1c4694bf58a0a 0x23c400a8125178f 0x207622c881c91e3 0x1bd2126c24d0c69) (w 0x1f0c1f84bf78d52 0x184c11d86228f87 0x70c4694bf98c1a 0x14bc092889297f7)) (q (w 0x16325fec5350a9e 0x2f4c3874bff82f2 0x300608c832e97a7 0x20325e9cbd306fd) (w 0x24c0d447d58faa 0x1f5c200849c901b 0x217c081882f0a62 0x1f5e049870f157a)))) (q (q (q (w 0x20be0498a9b0351 0x288a54dc09310dd 0x38c55a4a238496 0xbee0f982fa956b) (w 0x1b02118c1ef0461 0x180c36146c18c06 0x7d60fa85f08d87 0x9e217cc1f305f1)) (q (w 0x7c413d427983e2 0x17c630186be84f7 0x19ba17bc1f305ed 0x17fc319466f8c02) (w 0x18d62ff86348c67 0x19ca31cc5ff0c71 0x180433646738c02 0x18de2ff86368cdb))) (q (q (w 0x2ca235fc60316ad 0x180c5984b298c06 0x9a60f482689663 0x27ca310c5f70c41) (w 0xf9420949f38e36 0x114e1f384528827 0x9aa228c3e708a1 0x17dc311426b83d2)) (q (w 0x1ade2fd86b68c47 0x87a176c1eb05d9 0x17e432d421f83ce 0x19662fc86588cb7) (w 0x88a273c3e909cd 0x79c110422383ce 0x10461f284108443 0x2f322f6c1ed0bd9)))))) (q (q (q (q (q (w 0x24741af4b57824e 0x2ee62d88bb886bf 0x10ea574c1e915d1 0x17645c7443b8b7e) (w 0x20be2e4882e8b7f 0x278254bcabf152d 0x2a8455249e18e2a 0x1c9e3938006954b)) (q (w 0x1a394c729000d 0x1c8c00347218e42 0x1e39280068e47 0x7e2392c75b03f1) (w 0x1d7c0fc475b8eba 0x1d7e3b081f88ebb 0xfc20fcc76303f1 0x1f041f847618f7a))) (q (q (w 0x1d8e431870e87e3 0x1d2a387c85f0e1d 0x211c3a0474b90a6 0x1d0e40287428e83) (w 0x20223a6c8050e99 0x212c3e347bd9096 0x1d9e42587668f83 0x1e223b7c84b0edd)) (q (w 0x21343e64789909a 0x1c8642687208f8f 0x1d823adc84d0eb5 0x21043914761909a) (w 0x1d76420875c8e47 0x1f823dfc8410f7d 0x20b400347cd905a 0x1d7e416875e800f)))) (q (q (q (w 0x1cfa1f8c82d07e1 0x1ff43a3473f8ffa 0x1f863fe87e68e8f 0x1f0a393c7fd0e4d) (w 0x1eac3a447c38ffa 0x1db63d5876c8e93 0x1ca23c7c7ab0f1d 0x7bc00a47298f56)) (q (w 0x7fe0ff801483df 0x520f2c1e50029 0x7cc00a41f183e2 0x7f60fe801483e7) (w 0x523d5c8fd0029 0x234400a47e7921a 0x201648980148ffb 0x52404c91b0029))) (q (q (w 0x247c00a482d9166 0x211e48b80149083 0x83200ac86d0029 0x44106400d801a) (w 0x4e009820c8023 0x8362fa83eb0bd9 0x2cc20fac5fd03e9 0x1c5451045ed8a0a)) (q (w 0x212e2e38be68bfb 0x21822dfc4cf0b7d 0x340f9484d8b8e 0xe7c1ef48538022) (w 0x187430f8a4890bf 0x218e035827a90c3 0x21b600580eb16f9 0x22ce00780ef15c5))))) (q (q (q (q (w 0x234a468c9f70f59 0xa7433748fd8352 0x1ca2489c705121b 0x245e0d581170222) (w 0x126a48dc3b10e55 0x247e25484d51536 0x178a510c8d107c5 0x16d42658a9b83b6)) (q (w 0x2e3e120872a9663 0xf825e6c7ad07c1 0x1ca43f44be78572 0x4c006879c8fd3) (w 0x5d44934c038022 0x2edc1ef88b50742 0x30160dd88d2924f 0xcf2493c35d124e))) (q (q (w 0x137c2c34c07848e 0x69a604c51f02ba 0x1272605ca0d0e66 0x1bd2047c08f081a) (w 0x23441ef4c0d90a2 0x29ee4998a7a981f 0x1c12608c2db0d49 0xb9c5344c138a0a)) (q (w 0x30561df870494d3 0x147a60bc1030a61 0xd745d54c19821a 0x307635486a09837) (w 0x206260fc7c3102d 0x2bbc3504c218e52 0x19643e188289847 0x205431048298516)))) (q (q (q (w 0x23444934c258eb6 0x2f5c073879c924f 0x161c0368c278a5e 0x234a614c4e90b06) (w 0x5740d78759101a 0x28343ec891e9857 0x1624225892b11a6 0x178459f892b1856)) (q (w 0x29ec2ee84d510de 0x3014607491f9272 0x249c49e8b9f0732 0x2ea2493c58706ba) (w 0x249c4494c058372 0x247c28085650a16 0x24ec53d893307fe 0x160c2508aa6923f))) (q (q (w 0x13a455049278bba 0x15445504927924e 0x24cc1ff891f124e 0xb6c351491f94f6) (w 0x158c53d85e0924f 0x2a8649983ff123e 0x2fd65d9869117e9 0x1a0c2508beb0b05)) (q (w 0x244e48987009857 0x5742c34c2d8d72 0x234c5f58a071752 0x19d433e87631126) (w 0x24b455081af17a2 0x29ec48f85631852 0x1622550c93307fe 0x1a4449c4bd182ba)))))))) (q (q (q (q (q (q (q (w 0x158c36e8a7b0bba 0x141449983ff123e 0xffc53d8aa11766 0x212c5f24aa19266) (w 0x2cfc61585dc97cb 0x1c025f5c3ff0ac6 0x2fac5504c2b8d72 0x2a8648f893314f6)) (q (w 0x30be26f844b0b05 0x14ba618c15d1095 0x1aa43704c3389be 0x215a61ac6f5068e) (w 0x30a45ca4c378742 0x2fac49983ff0ac6 0x29ec48f8aa11266 0x21b6078886c923f))) (q (q (w 0xe4253dc31f0d81 0x38407f4aa185b6 0x14ca5cac1970326 0x29ec3834beb8062) (w 0x1f242094a7b8e02 0x300e4998c029873 0x1eea209c01f0825 0x9143104c3b813e)) (q (w 0x30fe4fc86cd187b 0x16e62dc85bb07fd 0x20aa620c7b70fb5 0x14245c64c438e56) (w 0x104a622ca7b171b 0x1d8424d84990f92 0xf7a209c54b0b9a 0x209c32c4c4783a6)))) (q (q (q (w 0x312623287c28cb3 0x127a50ac41f1429 0x312e20585210036 0x313632e86651765) (w 0xec40fc4c4f891a 0x91430e83050f86 0x1aac5d586cd0de6 0x1944627893d0b2a)) (q (w 0x163c47789291262 0x137c5e48a7713d6 0x21743f7851d09ee 0x11a424c4c4f8812) (w 0x19d45d94c5188de 0x315653d83f918a7 0xd3c625821f0c25 0x160c49b844b0bd6))) (q (q (w 0x147426f893b0cea 0x1da449684091586 0x1b34122861d0ec2 0x315449e86ab1756) (w 0x137c27b8c4f18a2 0x1cb44f587d90a3a 0x102442e8a0d0fde 0x24ec24689291262)) (q (w 0x313e561892d0b1e 0x313e62786771269 0x30fa62bc47b08c5 0x29ea61fc85d13d6) (w 0x315662a87010a0a 0x30fe3b08815187d 0x30f63668c3d0da1 0x166a62cc32705d9))))) (q (q (q (q (w 0x24e23fbc7bf0fee 0x3742734c4f989e 0x309a62dc6a30d42 0x161c230845913de) (w 0x1e72613c9330b06 0x160c2c484ef02e6 0x12b45fd85d698bb 0x24a449886ab187e)) (q (w 0x24ec3028a0d1006 0xf8261fc5910b2a 0x7e41d886f30512 0x23bc49885d106ae) (w 0x126402b84528ba3 0x181c2f58c5f893a 0x1f3c3f185d118b6 0x18743df87c314fa))) (q (q (w 0x2eac35586cd0c3e 0x1d8c3db89291262 0x29dc42e89eb159a 0x165450687d91792) (w 0x11f406245d18b22 0x30fc2e889348c0f 0x174662785171276 0x7342eb849111f9)) (q (w 0x11342c487f702ba 0x1a8432086ad0896 0x109c33b89350bd6 0x2ecc26f84e907fe) (w 0x194432e8665126e 0x24a4498893318aa 0x313c2c7893b091a 0x21745668763140e)))) (q (q (q (w 0x28344018bc9101e 0x174649c85d1127a 0x23c64788129178d 0x104c2258a1518b9) (w 0x145c4948931126a 0x14d42a788930a8e 0x13bc3ce44138b1e 0x11644998c27173a)) (q (w 0x4a462e48fd88c2 0x317c200853111fa 0x173420985eb126e 0x24a449887bf0f9e) (w 0x153c449854b0a8e 0x22d42ca858f0a6a 0x2b343ec8c5b0b32 0x29f43f1885d141a))) (q (q (w 0x24a449885950d56 0x104e2a3854b0a2e 0x24d447ec6771271 0x2f1e33a8938942b) (w 0x1c12613c4010a61 0x316c35486cb1612 0x24a44988a7d0fc6 0x11a43204c3f8bd6)) (q (w 0x30fc49d4c5588ea 0x2b343b187b70a2e 0x17ac62a893710ba 0x203c50a8bc7126e) (w 0x163c209893d1792 0x173c2a3854b189e 0x2062209c93b0ba2 0x2fec5d645cf8e56)))))) (q (q (q (q (q (w 0x28cc2e944138826 0x3743f445d187be 0x87435086a318b6 0x183430980510d8e) (w 0x4ac200879d124a 0x2ff4297852d17ae 0x14f429a88ef1252 0x1fa62a788930a8e)) (q (w 0x1c9422686570c81 0x144394871d0f8a 0x24943ce82e9042a 0x1034298812b0252) (w 0x1abc306860f0802 0x13bc35086a70d8e 0x24a449887e909be 0x151c2a5853511de))) (q (q (w 0x24d42f5854f1126 0x1cb4566880f0cee 0x19d449b885d1792 0x24e449d84131586) (w 0x5e423085888827 0x1fa655a81568caf 0x24961cb83bd04f5 0x1eea50ac1750721)) (q (w 0x107c2984ac38132 0xe4c18882f897f7 0x106c1ff4bfd872e 0x313e51f81a6987f) (w 0x9dc630c1710725 0x162407784f098c7 0x167c22c881d18cb 0x306c449481d87f2)))) (q (q (q (w 0x177429a856b1837 0x24bc49d89331702 0x178a633c3f50826 0x194434c4c699702) (w 0xf2c15c86f318d7 0x76430d88b513c2 0x14d42bb86cd13f2 0x24cc63485dd035e)) (q (w 0x13241fc893b0d56 0x29dc42e89eb123e 0x24bc48f859f1792 0x2ab437a45778826) (w 0x1aac633858f0b46 0x15dc209892f1276 0x15de5e48a77127a 0x24e2633c6cb0de9))) (q (q (w 0x3c445945778aee 0x1782636c4f11167 0x306a637cc690aa2 0x247a60dc5350ab6) (w 0x24e42ee84cf0992 0x24bc2bb8c1b18e3 0x15de49d893d0826 0x163c2d18aad1819)) (q (w 0x1aac209892f0aee 0x31aa2bbc93b127a 0x40c6194aad8c36 0x306e26f86a4981b) (w 0xb6c60d4c338b0e 0x31ce225858898d7 0x247c24083f914f5 0x15dc2d08b8b0bc6))))) (q (q (q (q (w 0x24e263ac413125e 0x15dc53d8c778cca 0x104c497891f07f2 0x104c638892e98f3) (w 0x31f6231858898f7 0x2ecc278800f01de 0x1aa41cc8b9e98ff 0x1edc1ae89f907be)) (q (w 0x104c497893b0ec6 0x15ac44981af0aee 0x104c4978c7b0a6a 0x15dc2d08c7918ea) (w 0x402209c413125e 0x37e0ac815b01be 0x15de4fc8b1b07bd 0xffa58dc34707bd))) (q (q (w 0x9a263ac5ab0b4e 0x175263cc75d0ee2 0x106c29849fb93f6 0x1bae375864098f7) (w 0x2dc2640c6650e01 0x161c2c484df0896 0x320e1a3885e96e3 0xd141a1830f05f5)) (q (w 0x10642ae8530990b 0xd1c29a86e0990f 0x1a62644c3df175a 0x1be41a38af595ea) (w 0x24e431586dd0dca 0x17545d684a90a6a 0x283440184130b1e 0x148a645c7630f6e)))) (q (q (q (w 0x2b0a646c4e50222 0x127c27084ad0956 0x312c646851d0932 0x154c1ff4ac38812) (w 0x1ac13c4c4b8aba 0x9e60978bfa80d7 0x2fee2b7856707fd 0x127c29b80991875)) (q (w 0x12b42048c8d1586 0x143c5b64ac38956 0x142423f89da9877 0xfd43158b6c93b7) (w 0x31966328582991f 0x16b445a81b71915 0xe841ef4c8b9646 0x14c430b83429923))) (q (q (w 0x161a649c12b0dca 0x116c3ce84ef02de 0xf823cec8b518ba 0x14146294c5d8742) (w 0x2db436e83f9192b 0x26438e4c979266 0x326655e8c0b01b2 0x23c40db80090f39)) (q (w 0x11943588a7d1932 0xffc08186a10d4e 0x14b4614853109be 0x10242068405125a) (w 0x325c30d860d0802 0x24a44988933191e 0x24f4209848d11de 0x2174566872d0bd6))))))) (q (q (q (q (q (q (w 0x24dc49788fd126a 0x123c3758c5a8f3b 0x1f8c375cbf90812 0x16443e18a7d102e) (w 0x175c5d684ad0956 0x1cb44fb87ff0bd6 0x2f24407885d159a 0x24e43ce85350386)) (q (w 0x24c449e88fd126a 0x24bc20986c51252 0x1e765e3893711a6 0x1fcc3ec8ac30931) (w 0x2ea45f248f18812 0x23c4225858b02ba 0x1b7435486a109be 0x1024306861b0dca))) (q (q (w 0x1ccc47789291262 0x1a845b9860c8b17 0x14bc29884df0802 0x2dc40ae8c0b0206) (w 0x2834209858b125a 0x203c42e8acd0e5a 0x24d40e185eb1792 0xcdc118458b8cee)) (q (w 0x14c430c80330492 0x1e742c589388463 0x24bc4698bc7126e 0x2b0e1758ae68b17) (w 0x2dce35d83630dbd 0x8410f87270ed5 0x2134290844f0476 0x23c43068613191a)))) (q (q (q (w 0x23bc49489310812 0x1f12426c7f30bd6 0x1a84256872909ee 0x2eb408381050132) (w 0x302c0d486a90bae 0x24a449887010386 0x1ccc4fb87ff11de 0x31dc42e8acd141a)) (q (w 0x2dc4232889302ba 0x21344968c4b0ac2 0x2f243968acd101e 0x24d42f58a0d10ba) (w 0x1e742c5853511fa 0x234c49784131266 0x2fe22c5cbc7126e 0x14dc3e1879d902e))) (q (q (w 0x23c4426844d0a76 0x23bc49489310812 0x40c64c484d8bd6 0x29f4200840d0a62) (w 0x186c23284ad0c1a 0x2db41ff85d50d62 0x140c0db86a10d4e 0x31d45ee88b509be)) (q (w 0x2b34426892d191e 0x283442e87ff0e5a 0x24d42f5893913ee 0x24a4498893311fa) (w 0x104c362848d11de 0x1ac649e858f126e 0x213444985611259 0x21745d6872d037a))))) (q (q (q (q (w 0x14d447e8935141a 0x24dc20986c50d62 0x8c437246b18b1e 0x322c358484d8832) (w 0x24bc4998bc70b16 0xef4383458b91a6 0xee438246b18cc6 0xe2432748b58d76)) (q (w 0x11645cd86610e0e 0xe4c07682f891df 0x2d9c47748f1871e 0x24c633e893491fb) (w 0x2d9e1fa843f16d9 0x12641fa844b18c9 0x24b440e8409123e 0x2f96638858a978f))) (q (q (w 0x26404f87290fa1 0x1024646849d18be 0x247c64789389853 0x104c2c58be50b3e) (w 0x1f5c4694be59266 0x2074265886f0faf 0x177425485e1035e 0x317e2c58be50b42)) (q (w 0x28343ec8bc71261 0x2f942d085dd0952 0x134443787d70b16 0x17840d78c5f123e) (w 0x2f942d085dd0952 0x1f5c63249318b16 0xfe4265847710de 0x177425485e1035e)))) (q (q (q (w 0x1f5e2c58be50b42 0x2f1e42e8acd0d41 0x8c449a8c5f8bd6 0x31fc36e86e50d52) (w 0xfd421f843509be 0x7d43eb891f1766 0x16842ee8931126e 0x162c209848d17ca)) (q (w 0x57426f8b528463 0x234c08581a70a3e 0x319450285e3035e 0x224c2cf85630a6a) (w 0x28343f987330ada 0x1564496893316c2 0x8c62c584130462 0x1b0a209c2f50689))) (q (q (w 0xf0c383431f863e 0xd9c372458b8cc6 0x5623ebc6290cc7 0x11e45f0491f8086) (w 0x80c361493188ee 0xb3c34c49378c6a 0x160a638c66917cb 0xffa63bc48508f6)) (q (w 0xda4370447f88fe 0x325e03f80c29917 0x280a64cc6670e05 0x11546324a038a02) (w 0xb143ad87829937 0xfd435c8b768f07 0x306629f8c18993b 0x326a616cc2d07fd)))))) (q (q (q (q (q (w 0x19e449c4c9f87f2 0x8c6118892b1943 0x30ae5918c2b07fd 0x328e0d48161122d) (w 0x1a8a652cc750b11 0x29ea653c6b305be 0x280a654c3ff0cc2 0x17b43844a038a12)) (q (w 0x3e607c80f28e13 0x183a422c8450ba5 0x6aa655c61f042a 0x10043064cad8232) (w 0x1c9406c871c995f 0xfcc1fc85709963 0x32d63c582ec9967 0x191a65bc2db0d4d))) (q (q (w 0x1aa4352426784ce 0xfe43328a7a9973 0x32f625489fc9977 0x1c1438084811219) (w 0x32fe1ab872a921b 0x296a660c3f90cdd 0x167c64d4cc38d56 0x331608683309937)) (q (w 0x32a2552c10b1549 0xb6c19e4ca994a2 0x332635d86e0998f 0x2942665c50f07fd) (w 0x33362f285e30ad2 0x2eca667c7350701 0x19741ff8cd18a02 0x1c6c1184cd38cca)))) (q (q (q (w 0x234c0498aa499ab 0x3c42784aa5925a 0xb44552886e99af 0x24d414a84091806) (w 0x1b5449c86770d32 0x11ec38387010d76 0x158c4968c651126 0x24cc5b085590ada)) (q (w 0x16842f181af0a6a 0x8c44958715127a 0x3112437ccd5125e 0x24d62d0893319a6) (w 0x21bc552c7191275 0x11dc632486f8462 0x300e5b085590ac6 0x10f460189351271))) (q (q (w 0x1c5449e85a110de 0x8c44998cd5125e 0x12e45b0486f9942 0x300e38d892e926b) (w 0x24f611887151279 0x1c6c49785dd0b42 0x8c2497c86f0462 0x2f3c6154c039806)) (q (w 0x2f3e26484cf0d72 0x24f460189391702 0x2a94497886f1266 0x142c36142318462) (w 0x18e2497c6df10df 0x212499c44304a2 0x1074298493d88fa 0x300e1398392954b))))) (q (q (q (q (w 0xa1c23984fd060d 0x5fe0c0817f047a 0x254a0c0c55b0a61 0x9d41cb428786ba) (w 0x11ce3558952860f 0x13f62a7835d0ba1 0x17460b281670e51 0x32861ab83ad07bd)) (q (w 0xeb41ef83090de9 0xaec15e872499a7 0x16d42d883fe99ab 0x336e238865a99b3) (w 0x33761cd835507bd 0x337e15d82bd03f1 0x33861c98311072d 0x2f364fb839f1799))) (q (q (w 0x252c009801111e9 0x33962d7870699c7 0xe4a673c6ab0d41 0x346714ce982ea) (w 0x33ae188870499c7 0x160a397c5090e5d 0x2a8a676c58901de 0x9d42314aa38216)) (q (w 0x33be1cb8b530b1a 0x15d62ba83f50af1 0x29d22bcc94b19c5 0x5b40c84ce39662) (w 0x1c6c5064cf1877e 0x954223802499e7 0x3b41c74cf5819a 0xa6c0424cf78726)))) (q (q (q (w 0x23a267cc18f0322 0x33f658a8cfb8cf2 0x33fe20e80ab094d 0xaba680cb230b0d) (w 0x30ec36e4d03841e 0x341617386a29877 0x24de5b6893716ed 0x340a5b6c6a90dc5)) (q (w 0x2b5c1984d038efe 0x341e284858695af 0x1cc619887310c25 0x2c54684c6791355) (w 0x136258accfd0b86 0x341c1ff4cfd88ee 0x342e18883c89a0f 0xce41cb4d0d852a))) (q (q (w 0x2e8e1a68ba29a1f 0x11fa688c0e903e5 0x11fe2c685890a06 0x2d2a689c6550de5) (w 0xa045734d1589de 0x34661398bfc9a2f 0x341a5d1c70d1745 0x8b41a14d0796a6)) (q (w 0x3476173832c9a37 0x14c268fc2630555 0x348620e8b5d0a02 0x19ca58ecb1d06fd) (w 0x137c3534673890a 0x92417d833e9a47 0x92664282330406 0x349610d821315cd))))))))) (q (q (q (q (q (q (q (q (w 0x26fa693c5eb0d41 0x1dfc1554d29957e 0xfac2fa8ae69a57 0x110c21c85309a5b) (w 0x34c637e831e9a5f 0x3212565cacb0d4d 0x341a699c249005e 0x341e299852f0832)) (q (w 0x275269ac2bf18b9 0x221449c89cd15fe 0x16b42c44aff92ce 0x162428184f09a6f) (w 0xe4269dcbff1a73 0x34e42c64925924a 0xdf41078cc69a73 0x331e3bf87350556))) (q (q (w 0x330a69ec219134d 0x304c6804cc38766 0x1b7a609c3f50b4a 0xe941be4d3f8a16) (w 0x295c2f242dd85ba 0x350e33587069a83 0x33326a2c5eb0c85 0x83c5b14d47926a)) (q (w 0x352618882fa96c7 0x1a8a6a5c4370849 0x28c4344d4d8bd6 0x24443b4d4f812a) (w 0x29626a7cd4f11b6 0x12726a8cb150ab2 0x28c55e4d538812 0x34f669e89469aab)))) (q (q (q (w 0x16226abc1190a3d 0x356e22c8d598b3e 0x256446d81631175 0x23a40b188c89abb) (w 0x58c45f4d5f92ce 0x358e12786de9ac3 0x127a6b2c1191769 0x359e4c689c70812)) (q (w 0xe8459ccb390ec5 0x4400688f89ad3 0xe326b5c01312c2 0x9cc0f8438d85f2) (w 0x3400887fc9adb 0x35be471801311c6 0x1c1c381850f0d81 0x211642286d09ae3))) (q (q (w 0x23c26b9c317071d 0x2cec3604d75877a 0x121433d866e9677 0x28a4382870304f6) (w 0x186433e81f49453 0x35ce1878d729aef 0x26322f8cb3b0be1 0x153c4454b3b895e)) (q (w 0x34bc31b4d799196 0x35ee07882fa8c6f 0x2e7a6bec22b1909 0x8ac1a24d7f862e) (w 0x360e68883969b03 0x250a6c2c6ab1111 0x17ac4a64d878812 0x1c14242866e9b13))))) (q (q (q (q (w 0x14d42f04d8b8e06 0x363e368858f1b1b 0x36462978bd70261 0x364e26584d107fd) (w 0x237c4768ce51701 0x3396471871b0e2a 0x9326cacb230e0d 0x365e36f86e10886)) (q (w 0x142c1fa824d0dc9 0x16226cccd970d86 0x36762308d9b82e6 0x35ba6cfc40917f1) (w 0x54a6d0c2cf05a2 0xefc6744da3808a 0xbfc06a8c5899d3 0x2c5451c89fa98b3))) (q (q (w 0x237c43488af0396 0x199c383858f0b5a 0x369626984cf0952 0x353c15f82630ee9) (w 0x19d438d88d311ce 0x235c45781cb0cf6 0x36941cc83bd0786 0x21a426788df097e)) (q (w 0x19d447341cb89a6 0x36963ba8263097f 0x235c1cc88df0e36 0xf0c45781c9077a) (w 0x365443482bf1a9e 0x369e47186670396 0x1c0435c8a951b49 0xafc6d38a511702)))) (q (q (q (w 0xef446b83991a9e 0xf0c45788690392 0x238c33381cb1b2a 0x369433d88d29b4b) (w 0x32543804da58cf2 0x131c26683ff0b4a 0x199c47181cb1b4a 0x1aec1dc87028397)) (q (w 0x35cc4318ade992b 0x2c8a6d2c67b0dbe 0x1aec4718da50c56 0x369664a865d116a) (w 0x2c545ecc71b17b1 0x93c34c4da78b96 0x15a45cc86e50df2 0x1ba44718a511526))) (q (q (w 0x12a44fd4a938c5a 0x223434c8ce503a6 0x1be437e836d049e 0x163c3168ba10dca) (w 0x339654988df162a 0x237410c879b1989 0x312c46988e5100e 0x199433d86770ba6)) (q (w 0x235434c871b03a6 0xdb41b3824f111a 0x2c542c7862d068e 0x276c29a8a9311be) (w 0x1c6c4fe4cc591c6 0x21a40ea84af1b53 0x1a6433c8da111b6 0x276c66286df0df2)))))) (q (q (q (q (q (w 0x18b44718ce50a6a 0x331654988df162a 0x1772672c3bf03bd 0x19e45d94dab9702) (w 0x1fac60c84df1b5b 0x1c6c0e983df0f5a 0x312c44688d511ba 0xd1c1b683670732)) (q (w 0x2c7c36f87050cca 0x2c5431688e30e02 0x2c5446847eb8b96 0x32f434c4c198b96) (w 0x22bc0e683e10572 0x2c543838399077e 0x31fa65ec71b0b96 0x36be3328c4b0cf2))) (q (q (w 0x36c666288e30cba 0x14d46d88c191979 0x33143f586b90e36 0x77c66647eb8c5a) (w 0x1a643838da1077e 0x2d842b684c90cca 0x18b447187eb11be 0x14b446e47eb998a)) (q (w 0x1a84200840909be 0x2bbc55882190c26 0x234c46d88e513fe 0x19e433b870f1792) (w 0x237c60cc71b0cf6 0xd9c46a8dab162a 0x2e8437286a90d72 0x18b466287eb0cea)))) (q (q (q (w 0x1fae4718da51ade 0x19d45d086a91831 0x198c46a85cb162a 0x1ae45d04c198c5a) (w 0x237c54988e31b56 0x1aec36e4a939832 0x29445f6870a9833 0xb9c691851497db)) (q (w 0x217455883ff159a 0x238c58f870b0cca 0x2c5446f871b1646 0xc641b188d517da) (w 0x2fcc47288e3062e 0x1c0228ac62b0d76 0x145437046958d2a 0x2a4c6b786bb1832))) (q (q (w 0x320228ac7eb11ae 0x2a4e4718b6114a2 0x97c1ac84071491 0x27fc32183df0c1a) (w 0x2eb4237880f0f5a 0x27f45e489f70e1e 0x2ac445781c50e36 0x13cc38283990782)) (q (w 0x2fec1ff88dd111a 0x1c0432886651896 0x238446c88cf11c6 0x2c5417e861b0a6a) (w 0x239c3158a9311be 0x189447286d5163e 0x18b43158d6f1646 0x14543f588d711c6))))) (q (q (q (q (w 0x2fb618b86de9527 0x369c46f4bf38d76 0x163c29a866516c2 0x1b7c1b5888d11c6) (w 0x1aec5f987030d76 0x2fcc6628d6e97e7 0x303a5f9ca930a2a 0x1b7c1a3871b03a6)) (q (w 0x2d844468b1511be 0x1c041cc866517f6 0x1a6260cc8e30e0a 0x32f633a88e31b5e) (w 0xb6c173833d11a9 0xab43bb87a106fa 0x91c3838d4f0732 0x32f415c868f1b42))) (q (q (w 0x19ec33c88d304c6 0x1ae446b867511ce 0x36a2469cc190db2 0x31942b0888d03a2) (w 0x28141ff84cd10d2 0x1a345c68d5111be 0x12a421e86790b7e 0x1fac4718d6f11a6)) (q (w 0x2fcc54985150a6a 0x1aec5f687048a2b 0x14565498bf30a2a 0xffa3f5cab111c9) (w 0xae44f348d389a6 0x2a4e0ba858693cf 0x18e23eac7d50c19 0x18e636d82530886)))) (q (q (q (w 0xaba36dc2630c85 0x1c6c5224a3d947a 0x16e41e1870a948b 0x19e4341863497db) (w 0x1c6c1a68a2097e7 0x28043874c1983a6 0x151444f4a018bd6 0x14fc4d64cbd8a7a)) (q (w 0x227265eccbd1156 0x2232662c9930a9e 0x10fc6654d238a9e 0x332e2f28b850bc2) (w 0x267a6a8c3151af5 0xcf265eccbd198a 0x1cdc3794cc5862a 0x14b421c8bdc9b4b))) (q (q (w 0xcf407482fa9b53 0x19bc3854daf8686 0x1326d8c3f90b5e 0x4ac46e4db38882) (w 0xfcc53a8a369b6b 0x130c26a8d4e9b6f 0x17fc2b986dc9b73 0x36ee1fb860307fa)) (q (w 0x237a6dec58f0b0d 0x287650e886903aa 0x28aa6dfc063010d 0x2d642f24dc18b46) (w 0x371607d815a9b87 0x37126e3c0a31285 0x1c1a6e4cbfb06d6 0x372e2448081078a))))))) (q (q (q (q (q (q (w 0x24f2698c50f1a61 0x1804338493d80c6 0x9362ff824c8ce3 0x31c262ec71518b9) (w 0x4c4294c71899a 0x2b4e3888ad290a7 0x36026abc5c71aad 0x17244064d81825e)) (q (w 0x323e1fb8c8e901b 0x3282646c5c71919 0x171c6564ca18e22 0x33ce2e18cf2995b) (w 0x311a696c1ed1a59 0xff464e4c478e36 0x304e1fe8c12993b 0x365a665c5ff1995))) (q (q (w 0x8245f64d97957e 0x37261058dc897db 0x1eba5d5c7111755 0x1c5c27e47af8e2a) (w 0x334e38a8cd289fb 0x2182692c1e71a49 0x171c55148618bee 0x245e2e389169547)) (q (w 0x30a2041c0831b95 0x2c09b4c298b92 0x16a44774135826a 0x23be38a8d34826f) (w 0x13f268cc00f1a31 0x1c5461b44fd83a6 0x34d638a8d68986f 0x20a47ec5a911f9)))) (q (q (q (w 0xa4c3374083890e 0x35ae4b08d6a9ad3 0x5ea5f5c02d17d5 0x1eba6e5c0090016) (w 0x183a6e6c96b0766 0x2c1194dcf8bd6 0x10244e54dd185f6 0xc4419f4dd39322)) (q (w 0x375e1168d969bab 0xd0c19e80e91a91 0x35262258d3881d3 0x34526ecc44b0b19) (w 0x8a46d74d15825a 0x4400988409bb7 0x26826eec9bf001a 0x16b43824ddf8d56))) (q (q (w 0x378e355896a9bc3 0xcfa6f2c61b1b9d 0x36d44464de78256 0x37a633387069b6b) (w 0x17c633385f11931 0x270a6f5c4c90d31 0x291a6f6c9bf0d56 0x4400988410d56)) (q (w 0x214a420cded001a 0x14143614def85de 0x37ce35589d49be3 0x17723d4c75f0f51) (w 0x37de22a8df596c2 0x31926fcc50f126d 0x57c3944dfb8ac6 0x41c3944dfd82c2))))) (q (q (q (q (w 0x38060ba85889bff 0x380e390873b0239 0xe5c6f783bb0725 0x381e07383969c0b) (w 0xcc1138def067d 0x17b42be87049c13 0x14cc21b8b4e9c17 0x330436044378a5e)) (q (w 0xc6c660cd8b1ae2 0x1424370431b9b16 0x1fac3514e0d8d72 0xbc01683428fd7) (w 0x10fc21e86e49c1f 0x15642b681329c23 0x385617786c29c27 0x35c270bc12b1119))) (q (q (w 0xcfa70cccc10532 0x137c6de4e1b825a 0xd0c1148dee9c3b 0x21445694e1f867e) (w 0x102446d48518e22 0x36966d286a29c43 0x21bc361850517ad 0x388e1dc83908d87)) (q (w 0x2232712c0a703bd 0x2242713c89b0b92 0x3445180110026 0x2ec43824e299146) (w 0x4c00681f09763 0x4400689009c57 0x250a716c9870026 0xcf2717c9890432)))) (q (q (q (w 0x20d43514e3185e2 0xb9c41ac5eb0db6 0x1a8c41982aa9c67 0x1a8c56687529067) (w 0x1b742ec87009c6b 0x180c35c8b809c6f 0x178271bc6991c6e 0x2ccc1964e3994a2)) (q (w 0xb9c2f582190db6 0x11ac27c8c1e9667 0x1a8c21682410c46 0x183c30986470d4e) (w 0x17ac1318b330556 0x1e5c41089ff14aa 0xb9c196879315de 0x1b5c64c4b338432))) (q (q (w 0x464084889c983f 0x24fc131894e9c77 0x38fe38b89fa9c7b 0x44009800d1211) (w 0x390e38b89fc9c83 0x38ec44a810b1289 0x6e40de887a9c8b 0x392600880149c8f)) (q (w 0x2012720c9a51c81 0x26cc0088013001a 0x393610c8d1c9c97 0x2722695cd2b0ec5) (w 0x127a727c9530432 0xcc2728c4090146 0x15468b4e538232 0xf7a72ac2af0556)))))) (q (q (q (q (q (w 0xcca72bc34d0376 0xc240fc42e585ca 0x2a7a72cc5fb0472 0x260a72dca450d76) (w 0x28c55c4e5d8146 0x397e21986209573 0x37864d08de11179 0x15b43708ccb0dc9)) (q (w 0x29640b18bd29997 0x17fc36e4e6191ba 0x8644e24e638c06 0x39961578a19129e) (w 0xb52733c5fd13a1 0x1c644e94e69849e 0x28861a78a209cd7 0x193c09b868100d5))) (q (q (w 0x2d961038b6480d7 0x29a64a28e4514d1 0x1f0a736c09111b9 0xd746234e6f8b22) (w 0x246e1d6891a9ce3 0x39ce2ca85910f89 0x39ba5e2c54b1789 0x49c1a14e6f8b2a)) (q (w 0x1b3273bc22f1ceb 0x3f42784e798862 0xab400e82229cf7 0xbcc1c84e7d8556) (w 0x3a0601082209cff 0x28ba741c0a311b9 0x1cc0c64e8582da 0x1c943b38e7c9d0f)))) (q (q (q (w 0x38c67188dae9cfb 0x33b2744c8210c85 0x2cac2734e8b88ba 0x3a360b3871c9657) (w 0x2b4a747c6250dbd 0x267c5368ddf1b1e 0x1b826c7c7150dd2 0x1d7432c4e918ada)) (q (w 0x3a4e0818abc8cb3 0x1c545368bc11b1d 0x333e66787629783 0x303a6c7c1d91455) (w 0x267274ac5c30386 0x6841bf4e978cf6 0x13142f241a1960e 0x364a671cce31d33))) (q (q (w 0x17942f08e9b8b62 0x21e274ecb3114ea 0x3a7445e4e9f9d32 0x6641ef4ea190f2) (w 0x27dc5e987b90f5a 0x1e443cf81a09d47 0x15b474f41a185ce 0x2f0444e81af037e)) (q (w 0x210c4278e5707be 0x3a8c52c81a10f5a 0xe8438a8e951326 0x2f064a282e711ba) (w 0x179443c8e9b1179 0x6fc0da856d0bc2 0x395c1ef889d035e 0x3a844c94e9b932e))))) (q (q (q (q (w 0x6bc0e181bf036a 0xc9c6054e9f932e 0x3a7c44e4ea197a6 0x39bc0fc4e9f8376) (w 0x326e1fc8c9a9d4b 0x2c544cf8cbd1c85 0x45438e4ea79326 0x3aae25c8a749d53)) (q (w 0x1ee2756c0f70271 0x29d2757cc0b06ee 0x295c2ee4eb18902 0x3ad63328b609d67) (w 0x391475788d11cad 0x23464a2889d069a 0x1c9235bc4f90d6d 0x2cfc4ce4eaf8ece))) (q (q (w 0xf7c58a8a6d0ada 0x1eb43d08bc91cc2 0x23740b1837f0f3e 0x1e7e1cf894505ce) (w 0x2c5260dc6a91835 0x158c2f04e618b42 0x14340cb4eb798d2 0x178c2b28d928a1b)) (q (w 0xb9c5e94eb98bc2 0x3af637c86dc9d77 0x1c7404e81150355 0x3354399816502ce) (w 0x3a5442b8cf31d42 0xd2474a4cf38386 0x25bc58a899319e6 0x24b44a28903132a)))) (q (q (q (w 0x23744d083a10e2a 0x2f065368bc099e7 0x1354750c1dd0bc9 0xafc2b6899d10f2) (w 0x234638a8c3711a2 0x234238fc6510e3d 0x26845e088dd1d3e 0x3a5c4ad8cf3125a)) (q (w 0x2f0633c899c91a3 0x23464688cf394b2 0x32263b187b71911 0x183c309842d0c45) (w 0x2a2e545832c9d7f 0xd461a882110659 0x3b06158819f0665 0x3b0e10b82111a59))) (q (q (w 0x3a32762c2631335 0x3b1e3928e8d82ca 0x3b041d382170422 0x1dfc5ea837d05ba) (w 0xb763b187350f36 0x2ce2754c10f1d51 0x2d8451b4b3984c6 0x17942da8b609d93)) (q (w 0x1e6c7264ecb8bc6 0x19d44ce4e4d8ec6 0xb9c59c899b1d9b 0x25144c9871b162a) (w 0x3b3e74b892d12b6 0x1a9a768c1c311b9 0x83435bc6a30d6e 0x1c9439587bd107e)))))))) (q (q (q (q (q (q (q (w 0x3932769c34b0692 0x35c2734e4d8e36 0x2bbc35186a70d5a 0x191276ac7e11792) (w 0x74c02d8ea719b6 0x34c08f87270276 0x8341318bd51d1a 0x1cfc3de882b1daa)) (q (w 0x85c0fc87250e56 0x203c3cd8d1d06a2 0xb9c5e487630f72 0x240c4ca896f1c9a) (w 0x1ba474b892d128a 0x264c38d8b1511a2 0x256c767839b073a 0x378208fca6d133e))) (q (q (w 0x35c1a8c6a50d52 0xabc130801b0e4e 0xd2c1e581f90556 0x1e6c1738d1d0666) (w 0x2f243b18aef0efe 0x240c4ca896f0432 0x264c38d8b150dd2 0xe7c1cd839d0732)) (q (w 0xf2c68f8ed28e7f 0x336e173839d065a 0x16c32285ad166d 0x1c9c06d8350966f) (w 0x8341318bd5166e 0x1cac3de883f0d6e 0x85c10881f90e4a 0x2bbc3bf879b19b6)))) (q (q (q (w 0xb9c5e48763101e 0x240c4ca896f0e7e 0x264c38d8b150dd2 0x22f41cd839d0732) (w 0x3b3c08f86c5073e 0x3a5c496894512b6 0x13e4595411f91a2 0x27404b8726841b)) (q (w 0x1cfe12d82aa86a3 0xb9c5458ecd1d89 0x76c63447bd8432 0x265c15f899d10f2) (w 0x1c1c32e899c9517 0x2cae26a85e28cbb 0xe0c58781a311b9 0x1d8c32e899b04c6))) (q (q (w 0x1e4c3cd8a550f42 0x16dc1738a1f0f2e 0x1ef41cc839f117a 0x26720d1c7190432) (w 0x68c4cc865d8cee 0x234408f899f14da 0x256c4a28e97125a 0x1e4e26a8a9a8347)) (q (w 0x6b23dece4511b9 0x1d6646e8a590eb2 0x266a587cea90e49 0xe0c1318b378cea) (w 0x3ac46224cdb8f42 0x347e2d085e30bc2 0x1d64130825b161d 0x240c4ca896f17aa))))) (q (q (q (q (w 0x260446e80a314b2 0x6843d68e9a8eb3 0x17820d0c2e71d46 0x2c3e2db856d03b2) (w 0x2e8c54586b9173d 0x227472281bb0f72 0xe7c45e85b7161e 0xb9c46e81a10732)) (q (w 0x16dc6c741a1928a 0x265c0ae8163117a 0x86433b89989517 0x26741738a8b163a) (w 0x76c2db8a2a961f 0x5740b18879117a 0x6ec5da8a690122 0xb9c4cb889d1c8a))) (q (q (w 0x36e42f34a2b928a 0x1d442db81d90352 0xe7c1e98cdb117a 0x28ac2b68a8b161e) (w 0x23740d0870d133a 0x2f4a0d0c94505ce 0x22f41cf879f1cc2 0x1d645278e9f03b2)) (q (w 0x2a2c4a282e7132e 0x96c0fc43d391ba 0xca408782ab06a2 0x295439981a70352) (w 0xf5c54687a30f4a 0xf4c38683d9079e 0xd241a6889d1516 0x25bc46e81a10696)))) (q (q (q (w 0x25144ad8903132a 0x47c4688e97125a 0x16842f0411f8346 0x68e5028c648343) (w 0x3a521e7ca0f0559 0x264c46e83d38e36 0xf664ad89a10742 0x27f23acce6f19bd)) (q (w 0x1cac739854b1cf2 0x210c42786f30512 0x1c6c42889f7186e 0x26544b781c30742) (w 0x256c4c98b151206 0xd5c6ef88dd133e 0x26844cf83d906b6 0xd8c1b3890487b3))) (q (q (w 0x234626688d28f3f 0x1c7e36f871f0d31 0x2412469c26306f9 0x3222502c2d1059e) (w 0x1262507c71b17ee 0x1f142298405095a 0x39bc40b4a2b8fa2 0x28043078ebf085a)) (q (w 0xd1c74a4a4f8bd6 0x283a534c3a10e36 0xe8438d89f7109e 0x293c02d8d24941f) (w 0x203c39683810c8e 0xb8439a82bd0576 0x30dc5e4885d05d6 0x283c1318b390ec6)))))) (q (q (q (q (q (w 0x19d44cc899b0bd6 0x26544b7899d0cee 0xe844c9871b162a 0x256c74b892d0d8a) (w 0x36621ecc3d91342 0xf62507cd97062a 0x1c1a1ecc9931da2 0x17ac3534a4f8b5a)) (q (w 0x2c3e2c78bac9517 0x1b8258ec123145d 0x2dcc35d86350886 0x2fde02281569747) (w 0x196a621cc430cb5 0x20ac32d4c8988d6 0x191c3958cdb88d6 0x15bc3724d8f8db6))) (q (q (w 0x191a6f0c3690c4e 0x39362f58bc9101e 0x1b6a730ce971259 0x17ac726872b19b6) (w 0xaf415d880f05c2 0x266459c88571792 0x98c38d8903132a 0x1976730865d12b6)) (q (w 0x336e4ad8e831431 0x6a455e80211d19 0x283439980a30562 0x335446e870f14aa) (w 0x19e44c08cdb1cf3 0x25bc387899d14aa 0x1c6c58a8903132a 0x256c131839b1326)))) (q (q (q (w 0x266c374865d1cc2 0x197658a89931d9a 0xf62730c2251b5d 0x206475f43d98cba) (w 0xf6274ac72b0cbb 0x2a6a1ecc9931da2 0x29d42ee4a9b8b46 0x3a8e1a88cde9d37)) (q (w 0x199c5b0879f152d 0x1b823cfc9970cca 0x163c6394ea7966a 0xe04428815d1c9a) (w 0x266c3b182630e6a 0x19dc33a892d1332 0x256c1d087150cf6 0x2962758c99d133e))) (q (q (w 0x33cc7584ec58cf2 0x2d842f04eb19342 0x1c5474187749d9f 0x1c544fb4e838742) (w 0x83c08183429da3 0x295439982b10356 0xb6c1be87a30f4a 0xd1c38f862d17c6)) (q (w 0x3b443d6884f07be 0x237443c80a309aa 0x98c74182b9057e 0x19dc33a892d1336) (w 0x1c541ec811f0cf6 0x2f044c08eb10742 0x33cc4ce895b1342 0x1d8c3bf8cda8e3f))))) (q (q (q (q (w 0x19e433a89811336 0x24b44ce899f0e32 0x77475c47a39d2e 0x227466e8e788f4b) (w 0x27dc3d289810f5a 0x266c43c867904c6 0x24b476682bf133a 0x267c38c87a31d2e)) (q (w 0x240c4cb899512de 0x1c7c1ec85a112b6 0x331c41186468f47 0x36ac63286d90896) (w 0x98c1cc86b90bd6 0x26644cd87070e02 0x19dc33a879f125a 0x47c4ad89970cf6))) (q (q (w 0x19246324bc18b42 0x2f044ce4cc78d72 0x2f063d1871f07b2 0x1c0434886d50bb9) (w 0xae44ce879f1c6e 0x47c2d087a31782 0xf66679871f07b2 0x1c7e2d88b811d95)) (q (w 0xf643cfce9f11b9 0x1e8e35588cc87b3 0x32b25e0c34f116d 0xafc58b4cdb8126) (w 0x31861398c60962f 0x3812679c1711c09 0x330c4574e3782ea 0xe5c14783c89987)))) (q (q (q (w 0x1d140b54e798722 0x3a0e06c87458e46 0x31a74fc72719bd 0x18b44a84be797ce) (w 0xfa42914eb18af2 0x11c43784eb987ca 0x3b4616183e29d9b 0x2c421dac7a90769)) (q (w 0x10c0ab47a98812 0x3b561a487249da7 0x3b5e04c809f0e89 0xffc76cc6310dc9) (w 0x14ec256843a9db7 0x14f4443443b8806 0x111e223804c9dbb 0x3b7259dcb3b1109))) (q (q (w 0x143c70a4edd8122 0x2be64fb8af88a1f 0x1b7c28484430ae5 0x2041ff4edf8dc2) (w 0x371e6e388d49dc3 0xa1e58582871129 0x145c722810d1119 0x3b8e05181aa9617)) (q (w 0x447154ee58216 0x1aec1b586e09c57 0x3ba631883fe9dcf 0x3902775c6650e0d) (w 0x29aa776c3bd0772 0xb444294a6b8432 0x10245004eef859e 0xef46f44ef18432))))))) (q (q (q (q (q (q (w 0x221c1a788709de7 0x303e1a78c0e9deb 0x315e037864b18ad 0x40277bc1ef0679) (w 0xbe2070c0e10a26 0x144c55a4ef9840e 0x23241d989d49df7 0x165c2c987c49dfb)) (q (w 0x3c061d5872a9dff 0x303e46a8c0f11d5 0xd0a781c71b1325 0xd1c3724d039a06) (w 0x86451e8d529e0b 0x35546ae8c0a947b 0x1d8c0818d029e0f 0x12b477f4d03957a))) (q (q (w 0x200c65189f30ba6 0xf0c6f44f098e66 0x3c2e33a898a9bd3 0x17dc3664f0d931a) (w 0x32fc1ef4f0f8bf6 0x2eb425687ad1dfe 0xd0a65fc9fd13ee 0xabc1f1820f068e)) (q (w 0x3c4e31286e49e23 0x1bc437a84711051 0x3c561378e049053 0x3a1278bc26f0725) (w 0x1fc0c94e8582e2 0x3c6e77e83de9e33 0x388e0088def1c45 0x392278ec91b1ce5)))) (q (q (q (w 0x56a724c00d0026 0xe6414f4f1f9df6 0x3c8e040818e9e43 0x63a78cc3c31e31) (w 0x542792c5a701fa 0xf040c84f2781f6 0x7cc77b4f2981f6 0x3cae12583429def)) (q (w 0x247a586cb0d139d 0x1cec090491f86ca 0x1dee3bd82b08e77 0x88a796c0fb02a9) (w 0x312797ccd50ece 0x38543704f3180e6 0x7340ea88669e67 0x3cd609187fc83ab))) (q (q (w 0x1c9a79bc4090c25 0x276c0c74f3980aa 0x3cf61db89049e77 0x250a5e0cbc11195) (w 0xd3c6ee47a78f4e 0x7345e645798af2 0x340098808979b 0x73445d4f3f8022)) (q (w 0x2f3638d8bcc9e83 0x24644dc897b1491 0xf1c14d818e9e87 0x3cae79581589e8b) (w 0x1eea76dcc9d1db5 0x12b410d8f4789c2 0x280428e844f089a 0x14f47288d53191a))))) (q (q (q (q (w 0x1fbc3878a350812 0x35c7014f4990ba 0x38aa701c5210a3a 0x8646e74f4b851a) (w 0x23ac0b18ac69e9b 0x3d3e4b489d71196 0x27327a8c71313a9 0x379a7a9c96704c6)) (q (w 0x235a3f4c12b0fd2 0x2efa7aac9590146 0x6cc45f4f57836e 0x70c0e9888c8367) (w 0x3cfe4dd8f3e83a7 0x25a27acc409138d 0xd8c6644f5b8a9e 0x392643f8e489993))) (q (q (w 0x3d76456854f13ad 0x2ea27adcf5b112d 0x23227afc89b1aba 0x283a7b0c9d50b32) (w 0x7444464f639c3e 0x6f443241d18382 0x3fa0e8c1d110d2 0x3d960c681930a22)) (q (w 0x217460587ef1811 0xe446098cd69813 0x304e0ba85ad1526 0xd0c29980371695) (w 0x335e31682568a67 0x35e67ad8f571af1 0x273a03cc0790329 0x2eac4ea4f4f9e9e)))) (q (q (q (w 0x25ac13189d09ecf 0x3dae6aa898c9ed3 0x21b464280370491 0x376a7b6c52f0a62) (w 0x2cf44fc4ddb8406 0x3d9c4e94f6f9aaa 0x214c0068b7c9ee3 0x2b6e4fb8ada9ee7)) (q (w 0x108601a85290841 0x366655f8d991b5d 0x36ba7bac0370465 0x35326e8cbe31ba2) (w 0x324a7bbc9cd1be6 0x17ac5b84c938ac2 0x340e0488d0296e3 0x1632513ca270559))) (q (q (w 0x3bda2dec5890b7a 0x13bc17d4f7988be 0x22a429f899c9ef7 0x225c29f895a9efb) (w 0x219429f88789eff 0x324220804e9f03 0xc84070404f8186 0xc860f38e5881c3)) (q (w 0x354a585c3231615 0x170c7ab4d538b8a 0x39462e28e509cb3 0x2f1255cc5c91571) (w 0xfdc5b34bc58b82 0x375618b8dd496cf 0x35922f8c2070be1 0x17e432c4d658b8e)))))) (q (q (q (q (q (w 0x338e0eb8ce28cb3 0x3b9274ec1d71d39 0x17e46214ee58b8a 0x170e2e18c4e9887) (w 0x3552572c1eb15c9 0x17147784c4f8b92 0x304e1df8c128b8b 0x283a6aac57f0725)) (q (w 0x171c6514a0f957e 0x36de1fb8db69947 0x2d9a5e2c7171789 0x1c6458b4b67887a) (w 0x288638c8a20962f 0x28aa035c66100d5 0x3ddc4e345c18b82 0xfe463e4a2b93a6))) (q (q (w 0x31f656884f10a06 0x1622524c6ad1491 0xa3413d4ef19ef2 0xcfc6bd85329eaf) (w 0x3dde30d86989af7 0x195427082e110c1 0x1b6c5e386a30ca6 0x1c3c41086ab0bd6)) (q (w 0x23927c1c85d159a 0x15144324e219c42 0x1a7c3234f85910e 0x3e262d085dc9f0f) (w 0x17827c5c10b177d 0x2332286c5b10a1a 0x23222d8c8ed0362 0x2a4a7c6c8e90362)))) (q (q (q (w 0x68c2f14f8f89be 0x3e4609381508347 0x3e4e2f0856518d1 0x178a75cceb912dd) (w 0xbd40f94f958b42 0x256c29e895c9f2f 0x32d60038cb492b7 0x26446e980931545)) (q (w 0x26844768889115a 0x21ec0d988de9f33 0x36cc0ad41b383aa 0x2f2c45c41d58bca) (w 0x26826d9c96b12ba 0x22a27cdc9af0a7a 0x168c2f04f8d9f1a 0x1aac2f58da49f3b))) (q (q (w 0x3e7e1c385889b4b 0x374260bc401182d 0x11427d0cdaf048e 0x39827d1c75d0f9e) (w 0xdc0c04e618406 0xd0c12382331c82 0x5744064fa58256 0x3ea60b1837e9f4f)) (q (w 0x2d645bf43a98752 0x28625bfc4cb1b26 0x286c4734fab8efe 0x301e6038be29437) (w 0x26aa7afcf5f11b5 0x274c4ce8fad8a7a 0x3ec64ad89689f5f 0x10043538b630c25))))) (q (q (q (q (w 0x3ece297853109be 0x3eca7dac2f51c35 0x278c7b34fb78bd6 0x2a1e0968a869f73) (w 0x22a2119c24b0465 0x3ee67dc824b86ba 0x3eee230845f0d11 0x2df27dcc5cb1f71)) (q (w 0x104a7dec2f5025a 0x104e0918ac116f6 0x163c0b88fbb0b11 0x2dee5e58bad1192) (w 0x2dec7ddc1c311d1 0x3ee4209880913aa 0x246c66f885696f7 0x3efe5d68e731cde))) (q (q (w 0x3f06366861d1f76 0x163c4648f8f178d 0x27345d68bcb0bd6 0x37cc3408fbb138e) (w 0x2df25bdcb7b13aa 0x31ae095852f18d6 0x3eba7c7c12b1511 0x2f245778df318d6)) (q (w 0x2dec29a8fb90b96 0x3ede0958fb698d7 0x14bc4e684df18bd 0x37cc7d786810256) (w 0x2dec29a8c6b138e 0x3f025bdcfb90b96 0x25ec4ea89c71be6 0x3c3c1ad83571232)))) (q (q (q (w 0x27dc42182311ece 0xf640958f6c98bf 0x3ee462f85350a7a 0x14841ec4c5f96f6) (w 0x215a635c1030256 0x1bcc43082891f76 0xd5c2ca85910d9a 0x3d9c4288843109e)) (q (w 0x271c4bd891913ee 0x259c4ea83a11be6 0x3c46424f6796f6 0x1a044e64f6d868a) (w 0x83c4e38a011f83 0x14bc29884011eda 0x14d429e83d90256 0x2dec7dc8c5f1ece))) (q (q (w 0x317e0b98ca496f7 0x3d9e1c983bd1c45 0x3ee60378b0f0b11 0x16244f7818902ad) (w 0x3b4a0c4c45f14a6 0x9bc7114ed386ca 0x294c1ff4e239ece 0x7c46c14f67882a)) (q (w 0xbd40f84d838246 0x1fa27e1c3930722 0x388c59183650092 0x3cac76981e28093) (w 0x4ac58e41e386ca 0x2c760b888ae8fd3 0x1bc2c4858f17b1 0xe4c1cc83d297b3)))))))))) (q (q (q (q (q (w 0x22a41ae88e917b2 0x3daa5ecc5cb13c6 0x4ac4748d3b08be 0x3b4e00782310206) (w 0x27344c680a31e91 0x267469d846108be 0x3c4dc897b1232 0x2a3c15d8cbe9e57)) (q (w 0x23240c4898d0146 0x3ee41c98ce90732 0x3c4dc897b1232 0xd0c119820f046a) (w 0xd9411889c71e56 0x27320c4c9bb1c46 0x2ad450083bf18c6 0x14c40ab84e90802))) (q (q (w 0x6245be85350a5e 0x3cac1a1820f0466 0x2f641b28ed311d2 0x26ec5bd82311c46) (w 0x192c3804189938e 0x296c2c786a90b12 0x22a2119c35d09fa 0x3ebc1cc82330826)) (q (w 0x3ef47e18925072e 0x172c0c4880905ea 0x5dc404418996f6 0x62427ec1790467) (w 0x75c0a841899f76 0xf04009464b81ee 0x1142dc8f190322 0xf6252dc0f70086)))) (q (q (q (w 0x2f6629a853d0a5e 0x32fe07387e91121 0x127a769c51f07b1 0x191c05182b10c16) (w 0x117c4e68f53131a 0x333a305c44b08c2 0x6a41cf8bcd054a 0x16b46af8f2b9192)) (q (w 0x203c474860b0b12 0x2f2439987d90efe 0x259c1188a0d0ec6 0x182e4e3818916f6) (w 0x1ccc0b98f2b11d1 0x5744b38231141a 0x3932305c1890c16 0x263433f89cd1ea6))) (q (q (w 0x112c27783d91ca2 0x2eb42c785890b0e 0x2f62795ca0d0fb2 0x278c7d787e909de) (w 0x23a479587e98a7a 0x4824f1c8090b96 0x18341ae869b0a3a 0x18742148adb0d9a)) (q (w 0x1c3ee873d096a 0x28c04e80970e3a 0x23a460581a90122 0x1ccc3f9872d08de) (w 0x21747218bad1086 0x25ec48c89f7141a 0x3bc5ec815d019e 0x182c40489e301ce))))) (q (q (q (w 0x271c0c482310646 0x35e444641219f76 0x2eea0c4c1030256 0x118426f88a70bd6) (w 0x302c2c485870896 0x6244468f5b0b5a 0x283439981030256 0x6265e48aef101e)) (q (w 0x182e0818c0b1b69 0x27e23eecf8f1121 0x4ec1b849e386ba 0x1f7477b81fb03fe) (w 0x7340e188ae83ff 0x35e60e187fc8fbb 0xc4c0d78e870fb9 0x236a6dac2fb0622))) (q (q (w 0x16b42c34e878386 0x3cae0e188e49def 0x2bee0aa8afb02a1 0xadc1a180891d25) (w 0xf4c42b83470572 0xe4c7118399044a 0x278c4544e9384e6 0x124c3fb8c6b09fe)) (q (w 0x25ec5d68e4308de 0x2f1450687f31372 0x3eba4f1c9f70ffe 0x26344f1854f0312) (w 0x357c2d6858908be 0x40c0d38bbf0356 0x1ccc47486e90b96 0x4f1c967141a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(18,515043509127709532471063355532),(21,109412682498185),(35,954875282531164297),(36,2821354641857060639693933569970859773944602763),(39,435805674616520401644369838214),(53,76473229078266168074403995),(60,66497856833785376934101131),(65,9334975841487306236045),(71,100949106390483070995275783),(111,534854176828936409132123234440),(112,134700644655253),(116,851282596503937190),(124,64383048328715367900954771),(143,117660227911766),(144,41210936217145001308512552325196030046),(154,117659959230615),(155,1139539913509281979),(191,212523165492200682788326650029407069528578917757329434),(192,1013428126947156118),(196,1551071082629183723437343621909460695493151704173292814360),(208,139103322177696),(209,68917073743778261652635808),(217,123155772473377),(229,1139543210903052318),(232,83572548182049),(233,10201341985),(234,4564077006535383658608659358941318),(241,554662426346379078217139142804),(242,80273610948643),(247,91819019944070),(248,94018043199622),(249,98416089710726),(250,1917155),(252,14905419600110310195234),(253,92918531571846),(254,95117554827398),(255,9150553435094935224454),(262,2373289537630070031098943830769682),(271,10846928735012546469894),(272,10847144907794660253702),(273,10847144912192706764806),(280,11677712430),(281,1080966725309120646),(292,69520097640890996886749318),(293,131951596871737),(294,1080992019110232231),(307,13355924648406880313355),(308,10994736874783114616842),(309,10994736881380184383498),(316,1040450275608289415),(317,1053937981860438154),(323,136351656902713),(361,833263249520951440),(363,131953275027600),(364,936862535705477262),(366,1427417850506677007530128195947216313386287135),(370,11437247068317056942099),(374,11289668611578937106450),(379,102266796671155),(380,100067639189650),(381,102266662445202),(387,1058448728716075162),(397,76473708756678421285118124),(399,138554908508349),(400,1819518574713471015),(424,122406174417886809864421391),(431,614054529363309102598229131288),(454,56826413423925238221193362),(468,11585118260681968443421),(474,2515266397298923014271456770277404),(487,1292559484488859662),(489,53330340937759),(492,14362820694),(504,14794739153262386675778),(520,12027664488512367419398),(521,69520134534379144507187334),(528,119310837670039),(539,8412710711340798935190),(541,38689205287875036433350678),(547,1049431081818857606),(552,1486230763086635018),(553,1486246156249423882),(569,1116992771535577142),(575,1026935627563204762),(586,264950301752163646343785791502),(605,1026937277300465809),(607,16174104606),(622,1080987070167130256),(627,1522263958689046546),(638,131953945960582),(646,8301994203254759858316),(647,9298262516566905512115),(650,1139547611097038878),(665,69521167673662056447795350),(698,1117015867454570648),(699,6490997537324055928356931486810144),(700,9150404814659709632569),(709,1139539913106366621),(728,1134992876326101017),(732,1139536064882999453),(734,9298167931629888307354),(735,9335137994166656245969),(736,555396320233986056471815483610283811291146),(737,316941969902744220258676195350),(738,38689574294818503111663663),(743,13318999609771288756258),(744,123615100291544634567647238),(758,136355885244595),(759,1884387),(760,1139547061341356205),(766,1441220604195176496),(771,62871706699349633019265160),(773,453131696050929501380190355480),(784,1621353597059530792),(785,1621361843598065704),(793,1117024664621465768),(794,1080992019110232232),(795,9150634525731381903510),(796,131957033476281),(805,55616380669045303061651592),(811,129207381745803),(812,32947139636544433371283490),(813,1639378441399271468),(814,123323642009937538569273382),(817,1121523865061089449),(822,1135039063399416012),(823,1080994218401956012),(824,1135037413930541228),(825,1135039063399309484),(842,9335151512112900833489),(856,1139539913106481325),(859,112443752373287389384572978),(863,134704738697353),(864,136355885252788),(865,1135041810701648007),(877,13355929156955920621615),(885,18582440459704435528984244091014191852229916998587746464948296),(900,76473708738656327737770163),(903,28455207006),(910,14351864145614343323654),(911,75264524628598619060306077),(912,14499438098204019736582),(913,14647012050793696149510),(914,14315123789751604543522),(915,14942159955973048975366),(916,15089733908562725388294),(917,15089887040847405711394),(918,3449191),(919,1026944424931434696),(920,31133455732197912253612054),(921,3514655),(922,3547451),(923,3121523),(924,3514641),(925,118477903405421912725274630),(927,11142099159290017587238),(928,3449113),(929,3514649),(930,163425615864559321056148537350),(931,3318043),(932,3350811),(933,3416349),(934,3514653),(935,3383583),(939,1121530462063755417),(940,20771215915288153484462606280923930658),(941,14499591230488700059682),(942,14647165183078376472610),(943,14794739135668052885538),(944,14499591248083033849922),(945,28992077918),(946,229255959691314),(947,3186983),(950,3350823),(951,3186987),(954,38687840053155602192662542),(957,4722789847075960176654),(959,3547439),(961,247603725700719154157431570448),(963,3186995),(964,3219763),(967,3350835),(968,3383607),(969,1085491220019650705),(970,3449143),(973,3547447),(974,1000363755031125274863698772038),(975,14362001441),(976,3416379),(977,1134992876125462556),(978,1026944424863801489),(979,1117005969499996217),(980,108202661326189092844003375),(981,80273610948675),(983,4612208486565724749856),(985,28714054462873773724016654),(987,3547457),(988,4722789852024635015190),(989,2028448957264014187361744988487686),(990,963870386016665623),(991,14647165200672710262850),(992,3187015),(993,14942313105852063088706),(994,15052993570294320398402),(995,3219787),(998,3285329),(1001,2892111),(1002,1508763056686776390),(1003,1121523315305275561),(1004,3514703),(1006,10469777441),(1008,3318099),(1009,3187027),(1011,80273610948709),(1012,337599989369164823458223272907948566519897),(1013,13651644583309495123998),(1015,3449175),(1017,3514711),(1019,307039356319737415769300418588),(1022,80273610948638),(1025,3514721),(1026,1035908187906162790),(1028,131951194357894),(1029,3383655),(1030,10551893412126692425745),(1031,3416427),(1037,3383659),(1038,129207717511373),(1040,3481963),(1044,517250467903347457704092858406200857395266),(1046,702641815480746012),(1047,24181431293125797785845777),(1048,13688060632172052840508),(1049,35062464555869065940647974),(1050,35062833747485956266934319),(1056,9298276004824792498293),(1058,2596448045819348736855267885908000),(1059,1053922586415644778),(1061,10551929453568162258970),(1062,616564265785070719723181252782),(1064,563016480183779388),(1065,1026919683100868776),(1067,576512433376854048),(1068,3383667),(1069,4722929496601989464156),(1070,28186771550),(1071,11806492700365767835677),(1072,2454431560583041301546289728946210),(1073,1053937981860438171),(1078,1035943925054292115),(1079,138554908549300),(1096,684627416971264024),(1113,1053958323832209555),(1114,1139547609687875765),(1128,1085492868750647441),(1129,11585037196439035723823),(1143,11806479189566281744401),(1144,846779546498138282),(1146,819735405792378934),(1148,837749804301860922),(1150,139103993176251),(1152,927821796849270862),(1154,963869287847886934),(1156,1008886590141939808),(1158,9335151511563212128465),(1159,7822338331537795268742),(1161,9335151511563212128460),(1163,8296213655892576140887563882840074),(1165,15089999657227509891106),(1167,65288746528717261354746001),(1169,1135006073687965820),(1170,76473192009122789901680778),(1171,203421664575586),(1175,9298280537014742220980),(1176,1121520016703463627),(1177,1117024664621359281),(1178,9187505493132019638479),(1179,623997044287575777868986876104),(1182,111611974123661),(1197,8265105217604838694970),(1260,196819561537603),(1261,125359158403281),(1262,2629919),(1263,9150621011629736509529),(1264,563001633689305117),(1265,189339732045017093721542899365566192294488980992016416),(1266,783720353071489158),(1267,1950155954020876320),(1268,316941061880069820791631560718),(1269,3449209),(1270,3088705),(1271,1026940026482163865),(1272,3383599),(1273,1585320401054597151),(1274,2892063),(1275,27717009502),(1276,4722911482202540408888),(1277,4722803383716721328160),(1278,4722803383716452892704),(1279,3481959),(1280,4722848424660931493926),(1281,129207180632271),(1282,8892294512816187121750),(1283,3547423),(1284,11142297321521979711530),(1285,103366643761179),(1286,28723642462),(1287,76171514195260712118804647),(1288,131951864815675),(1289,108205613165563492789141574),(1290,103366643826845),(1291,1080956830509482038),(1292,11142315338119512449038),(1293,91282533294896190184472590),(1294,15033565217),(1295,1396182408629731366),(1296,544987235649716256),(1297,109962371203209),(1298,118211527385238),(1299,232747236229669978938445873166),(1300,9335151508261589835914),(1301,111834936590391012962910258),(1302,1121523864993988761),(1303,963850593868234838),(1304,55314591967526261657600136),(1305,2892097),(1306,3481935),(1307,1085491219751575712),(1308,15033442334),(1309,123155503915032),(1310,2089320948200596116642836349575182),(1311,86745150360733360006496288),(1312,2580767),(1313,123157785616442),(1314,16913268865),(1315,1134987379708313724),(1316,20106946725781459927386829329122263074),(1317,1026944424931369167),(1318,9335079445721628926112),(1319,139104060145821),(1320,1139536065151606984),(1321,139102114128026),(1322,3481903),(1323,1026944424327389391),(1324,14362984543),(1325,5132014178744612506526785484234889),(1326,2629943),(1327,199018786103370),(1328,1292563883072208918),(1329,16980418780),(1330,2810143),(1331,232759326963731751916523438102),(1332,833234657050320927),(1333,38689426680315922522431502),(1334,1117010367546572857),(1335,1040432131183337622),(1336,1139536064883097800),(1337,1396148323769171990),(1338,1026944424662892697),(1339,3416445),(1340,1117015865104793657),(1341,1139547061006074068),(1342,14315123807345938333762),(1343,16980418748),(1344,120960171851915),(1345,103366643761291),(1346,103366643785867),(1347,118761685704851),(1348,824241204979908742),(1349,1666390692912054322),(1350,1414163272303042586),(1351,38687840053155601924227086),(1352,139103322128538),(1353,120960373448861),(1354,16644055070),(1355,9335174030110500782264),(1356,2744607),(1357,123709018054801),(1358,136354475286558),(1359,16644833409),(1360,103366643630131),(1361,26599578080260235488075790),(1362,972895730904776839),(1363,113261375381550),(1364,120960373612683),(1365,138548934582331),(1366,1085481871217631337),(1367,136353267253343),(1368,128649773473822),(1369,1053965465020031072),(1370,116560246309013),(1371,7563885732483294199948),(1372,23878056036510077672480790),(1373,1035930179346415643),(1374,4722789838828884639758),(1375,16711983288),(1376,842274297670213779),(1377,16616688732437931974641507283949928454),(1378,13872528072909483868216),(1379,94905289007684416478355482),(1380,11806492698715896414225),(1381,1666416531099705394),(1382,3449203),(1383,6494024117452704669832),(1384,1053957775351300234),(1385,1711436585998450748),(1386,1026938926702100680),(1387,1670866251771330582),(1388,65289669010057027776749704),(1389,4722911475605470642232),(1390,1135037413930401964),(1391,102816753819802),(1392,1855553419247812640),(1393,8633918497494601515146),(1394,2028404386284037923462673126735878),(1395,2028404384168011861222355525255174),(1396,2170465435547780508135207559380998),(1397,13872528070708245995576),(1398,138555109056542),(1399,3416435),(1400,8634044613675988443274),(1401,13688060629973029552184),(1402,792354471631183309605473550368),(1403,11142315338119445266446),(1404,4722789852024097996817),(1405,455612715245090992391564951686),(1406,1117021357562339383),(1407,5111761502068101349323391952486414),(1408,1666400589724663858),(1409,1630361895893024810),(1410,13651730146204387655762),(1411,1396148323836420118),(1412,1441255793197776928),(1413,83568722632727),(1414,9150639005139001606187),(1415,8154037394664548139040),(1416,13208332681418425950255),(1417,1360112928539418638),(1418,1835103),(1419,11806461172968749006865),(1420,120960373448851),(1421,1441253594174554144),(1422,842258351797813276),(1423,1139544862318485724),(1424,1855553418979311648),(1425,139103523545288),(1426,1139536064144818376),(1427,118211057508499),(1428,136355885293748),(1429,1085491220019675281),(1430,115462613713035),(1431,139104060407989),(1432,123708816728209),(1433,2434154102740137023413956483932207),(1434,134704537428114),(1435,132505513312342),(1436,38689574254271261716135983),(1437,1080977169931051089),(1438,1135020363916157006),(1439,1085491220020134095),(1440,129206710821018),(1441,131951059410991),(1442,131953073455153),(1443,8412728726839155613899),(1444,68917073721254765286047891),(1445,8486470663288824971398),(1446,1013428127551529110),(1447,1026942225639637192),(1448,936862535503896711),(1449,14094540954),(1450,1103507267595632840),(1451,100616656593031),(1452,1026944424662982860),(1453,851282596235452572),(1454,968389382498336903),(1455,564568668109027016408521334934),(1456,1121521666642092236),(1457,100615380688935),(1458,136351858401432),(1459,138555176919241),(1460,129758144315562),(1461,1026944424931434711),(1462,1121523865061097589),(1463,125359426871496),(1464,111838994896594226715123815),(1465,1139547610493149365),(1466,136903694680169),(1467,75264635363109006095352008),(1468,1914056233065988110),(1469,41875712499087294454457318150903701598),(1470,8486326530506415587462),(1471,68917073721255861844885649),(1472,1085492869623087313),(1473,1135044010866049236),(1474,123709555318944),(1475,8412728728488221696160),(1476,1085497268139327537),(1477,123709823721632),(1478,139104060383445),(1479,123616539322239865447612450),(1480,120960843423946),(1481,119311374639250),(1482,544757697290793403921059741836),(1483,95667175931953),(1484,1121530462131003561),(1485,139103993176218),(1486,8412683683694915035271),(1487,139104597319868),(1488,136905573990569),(1489,626472924366146514227314466984),(1490,6715398548333900587023),(1491,8154384215269987958920),(1492,10551929440923711389721),(1493,563016480183746616),(1494,4722803383716721393696),(1495,1121520016703504534),(1496,139104597278893),(1497,1053963273178300620),(1498,232749654376493142173167042574),(1499,1441220603993653277),(1500,8855450584058294812829),(1501,916185040805901156987932467227),(1502,134702725243050),(1503,86441664356061815668711446),(1504,1116992773615460380),(1505,61057026490673648194666635),(1506,12987052816778052313120),(1507,576524530555273298),(1508,27918336094),(1509,38690238350587407785787421),(1510,436900844861259805),(1511,626472924403031017717682053329),(1512,14765604891),(1513,4722789854223926706202),(1514,4722789853673566847002),(1515,118761685926023),(1516,7748470262960195641433),(1517,123709823778849),(1518,8486475169637500305608),(1519,616567892894588977933727752392),(1520,1121520017039089872),(1521,8486331036855090659496),(1522,8892393620597372199057),(1523,6490886100053677720783442755944480),(1524,130307229155533),(1525,118211594018951),(1526,9335151509361906786461),(1527,824256049930616982),(1528,950360688727310483),(1529,128106997809320),(1530,5050916749138479476598237398941900),(1531,65289410679054060817121425),(1532,891425031574011810672575840326),(1533,1121521666105114777),(1534,842273197286178962),(1535,115462278439051),(1536,11437373169657520209951),(1537,846779546028163211),(1538,10551929440373620023313),(1539,8486331036855090684078),(1540,544732306380179239544713109526),(1541,4722789838828884672534),(1542,118761684885527),(1543,74960116007462272485294110),(1544,203421664575570),(1545,139102583742621),(1546,1139544860908806301),(1547,118761684787223),(1548,436900844592824345),(1549,203426094538802),(1550,203426093613138),(1551,76473745654669618575777965),(1552,13318846477486608433158),(1553,229255959822418),(1554,259998239548003133278107533346),(1555,118761685434439),(1556,465561775366858298187848461682597985271839),(1557,9335174027361922941128),(1558,626472924366164552817562976456),(1559,14764630091),(1560,10552235715936553009183),(1561,1666452818741854258),(1562,940909693458729988909940834361),(1563,563001634427633696),(1564,14462706768234112671750),(1565,9298280537015480721624),(1566,931039717589282765552942252104),(1567,8412683688093364576391),(1568,2744641),(1569,37480722140563735033741346),(1570,1139547061006074073),(1571,1441205211099496473),(1572,14942785992609566883906),(1573,1121521666105204940),(1574,9335137999114122969294),(1575,4722722293080878473238),(1576,12322848430735546228806),(1577,1085488470569894092),(1578,1630361895557636173),(1579,130305953980587),(1580,1378133375638200343),(1581,13652112894997371207764),(1582,1441220604195110944),(1583,1026931779137937547),(1584,846779546028187787),(1585,1058449279075721355),(1586,120960642089162),(1587,940873120095347681622732800057),(1588,8892357587952868163744),(1590,8634040113378721489070),(1591,8892357587952868188320),(1592,1085495067303846033),(1593,14765211723),(1594,125359158263965),(1595,15906521293),(1596,2150183021712667094620374800023562),(1597,972895730502123655),(1598,8634040110076361064586),(1599,8634067136076064604364),(1600,1139544862318362829),(1601,11806749443477880438813),(1602,837770147146154130),(1603,1121523315238314134),(1604,1639378441399263276),(1605,1121530462130856089),(1606,1540278906014392339),(1607,1135044011470029001),(1608,11806492736649853075488),(1609,9187518998431128805529),(1610,1139547610761617589),(1611,53199119357155448965939336),(1612,1139544862318100653),(1613,123709421117645),(1614,9335174029561080512725),(1615,120960642048205),(1616,1441220608355901472),(1617,8296213655892576140887563882962958),(1618,1026931779137937562),(1619,1666400588180938805),(1620,76473708734157127096631496),(1621,13208413748962376736809),(1622,10551929453568162258958),(1623,1612398074985767010),(1624,16616688715106468934918845048620662790),(1625,1117015867454570701),(1626,1338782651207984607975840436797446),(1627,203421664428114),(1628,203426093482034),(1629,1139547061341618381),(1630,1117015867252736089),(1631,55314075418151553732362264),(1632,76473708756678421285077164),(1633,47152719195972902383255582),(1634,1103483076057931942),(1635,76473745672686219262918870),(1636,1139547609419407541),(1637,1121520014622720153),(1638,9335174022963675136160),(1639,4722789854223926640666),(1640,8634067137725399154892),(1641,14020966716625668972576),(1642,14315123789751940145186),(1643,75264524430413293931511944),(1644,1026944424931295389),(1645,86441406191729420733243409),(1646,11806492700365566509081),(1647,14905419600110645796898),(1648,102816485294234),(1649,8412728721337704718481),(1650,9334903784441749110928),(1651,1666400589724794962),(1652,139100771664029),(1653,1139544860908757171),(1654,14765605011),(1655,63476206430597398605807754),(1656,76472675500278829288685715),(1657,68915671624569631903293579),(1658,70427603630808318149271692),(1659,103366643761299),(1660,544755278406032920444406988938),(1661,1695774),(1662,8265082710607321956496),(1663,7933036814230610911367),(1664,1139536064144801946),(1665,3732416491815380238939521087168529),(1666,1666395640378646583),(1667,8523422700980447428758),(1668,15034081376),(1669,1135011021960085660),(1670,1135011021960126620),(1671,6899906535768877908119),(1672,98416425255046),(1673,114852675792886373519163437),(1674,8486470661088258187398),(1675,16616688737389691836617105506075492358),(1676,842273197621723275),(1677,1040432681274695830),(1678,1396148323836420134),(1679,9335169519364047372441),(1680,968391031765778567),(1681,684613670324084766),(1682,2089335797133173826439968242941962),(1683,1666395640982986834),(1684,15369437304),(1685,4722789847626051567654),(1686,29922832695026112912244742),(1687,128107534688406),(1688,16443482301),(1689,69520097640890996886749327),(1690,563001634427650090),(1691,139101778190490),(1692,117661301424274),(1693,7896116293487090090123),(1694,8486511180284925698087),(1695,1121523865128444088),(1696,8412728726289198473376),(1697,1139531665762648237),(1698,1630362445917511722),(1699,76473745596118427319787680),(1700,117658080133195),(1701,1035947225669755014),(1702,1666395640982986802),(1703,113259361722383),(1704,134704335896755),(1705,12322888959833724805134),(1706,995407130697097386),(1707,12617969311018801094687),(1708,123708817096858),(1709,129207717437594),(1710,927843788289327131),(1711,131953878859803),(1712,8264843959344266731547),(1713,1121530463204548777),(1714,26296202859679909463449614),(1715,827016490278240968495615000590),(1716,1080994218401956011),(1717,837768498281513018),(1718,842269349062525062),(1719,98967590600734),(1720,1139547061005811892),(1721,102816753819818),(1722,9334894774494990540970),(1723,127558852591782),(1724,657601420891791393),(1725,569517405434975541838115930262),(1726,6863013050369096958087),(1727,1139544861244334261),(1728,968374537145409671),(1729,56524034268953357002555526),(1730,1134986279055695888),(1731,7600878270131204579382),(1732,1035927977034801206),(1733,9335151511563211866284),(1734,123709823385689),(1735,4036603678768488501333539082732380446903304226),(1736,7969961829223346929810),(1737,1026944424327389329),(1738,1139540463399272636),(1739,9187577558973266985127),(1740,623997044287575754777094971572),(1741,120959836332171),(1742,129207381500043),(1743,7302553858654304753029742290657352),(1744,1085466478122246174),(1745,65289410570967669760229521),(1746,316950433453518820964137664562),(1747,53332488683545),(1748,8597218685024632193230),(1749,8892357587952868196564),(1750,1085496167822409932),(1751,837770698043064486),(1752,626471413208890032881357258924),(1753,5111721873478627369941551391653920),(1754,460567799726843996890102243361),(1755,1085491218744606873),(1756,1085491219280551951),(1757,1121522216330772632),(1758,14094123101),(1759,918845935957803149),(1760,1026944420837302426),(1761,8412728725739174199456),(1762,65288783476248604570755208),(1763,927841582420713487),(1764,75263159357832243644145800),(1765,102265051635847),(1766,623977999130502726961712070685),(1767,1612347497450889254),(1768,69520097645399546329940136),(1769,9298194954321929101383),(1770,103916131229846),(1771,75264635363083714307678375),(1772,14094123083),(1773,1040433780853498025),(1774,1116991675178483832),(1775,1135024761962668118),(1776,1121523314298642585),(1777,1135009368799879226),(1778,1612416766884765734),(1779,968375087236792473),(1780,1139543211641249949),(1781,8892393620598513311920),(1782,138555109974133),(1783,8412557571359201657000),(1784,138554908500148),(1785,138554572218485),(1786,9187505493132220956876),(1787,75264044999739154078752971),(1788,5111783788315346990716298077077704),(1789,9187491979584358498506),(1790,123615100178952994481725446),(1791,1012654900665982928595003260938),(1792,120959836577949),(1793,3813555389741971526666017119122403945823158278),(1794,68915671624569631903293594),(1795,842270998262898835),(1796,68915671629080378624761991),(1797,9335169510015715664027),(1798,1139547609755197624),(1799,101167351849095),(1800,136903225057464),(1801,9187491977930661314694),(1802,9298262511619103187123),(1803,968374535332282392),(1804,76473708756678421285077169),(1805,968375087236792467),(1806,10335526995),(1807,69823878640316744065187990),(1808,1035941169831927838),(1809,76472970648196653763477643),(1810,7637677211827869704331),(1811,113259898986520),(1812,810742502202212376),(1813,1026919682631098536),(1814,927840490828922958),(1815,8486430115490425069607),(1816,837770698042949779),(1817,35062833747485956266975279),(1818,157787704016946),(1819,8412557571358597644445),(1820,9335079445721628868768),(1821,963853886832238615),(1822,8633913996085943459883),(1823,4464548966684787605536),(1824,1008905284121591904),(1825,4464548966684519170080),(1826,963870386016215063),(1827,1008885483583037465),(1828,810742502202146832),(1829,1035926881885814886),(1830,4722848424660931526698),(1831,9150620988537844391975),(1832,100949106358957323512569887),(1833,11437373169657520111647),(1834,3367548648892260790728930442054176270729756678),(1835,11806492700915456532505),(1836,10551974491763392094230),(1837,134705208270977),(1838,8265069139324829949967),(1839,1621353597059670056),(1840,837770698043023529),(1841,16711983320),(1842,747786514375139103323181146126),(1843,96723363782084074471358512),(1844,1080965627274182828),(1845,16644964481),(1846,963817602411536399),(1847,122408351372412926619615298),(1848,1441218407722090521),(1849,123315045737123898500644930),(1850,828762947891437703),(1851,1040432681274515591),(1852,9298001285247925452954),(1853,7896156809390994923666),(1854,411078048925814595148352666896638757109794),(1855,846779546430816403),(1856,10847144907794660253719),(1857,163425616491775641710397308934),(1858,7896048723000072126550),(1859,113256207859745),(1860,1914089222441812010),(1861,129207381909651),(1862,117570471193471488694116358),(1863,1121530463808970936),(1864,1121530462734844057),(1865,2821354636207172239038386266655693898254647327),(1866,59485386955573298366970991795922845730),(1867,14362730582),(1868,1013428677307007121),(1869,8412728728487953268889),(1870,1026944420635943057),(1871,2028404384168196360188290012364806),(1872,1013428677374058641),(1873,2028404384168196360188290884845583),(1874,20771215915288153484462606280588328994),(1875,9187451443888774381714),(1876,117570471175457090184601610),(1877,8412728726838752960665),(1878,64684246671374755394920582),(1879,10884029392041627942946),(1880,9187527987488173162550),(1881,8412728728488490205391),(1882,76473745654671820283715801),(1883,9187564041576979857568),(1884,1540348726613663766),(1885,4722789854223926747162),(1886,9335174027911947329752),(1887,108816532174561988472799270),(1888,6288294709540321106910483858055195),(1889,245128752427198072621331791882),(1890,16174989407),(1891,16616688732437931716369072554770653190),(1892,75264524628598617919791264),(1893,9187505493131415257245),(1894,114852675792886372512702541),(1895,9187505493132220924064),(1896,11806492698715493761041),(1897,103371053621235555769139222),(1898,117269494108169190139822114),(1899,1602473784304346536324238242103311),(1900,1121515067961442473),(1901,5132066196407472442726687203328169),(1902,614061784394123961498654203919),(1903,75264635291046463315312792),(1904,8412670170694258139277),(1905,86441664446142054620454934),(1906,86441406191725022686732313),(1907,1139547609419391129),(1908,9187528012779088347305),(1909,1139543211641512124),(1910,9335061411529963667552),(1911,8892357563211104788625),(1912,66498557859614067449282694),(1913,1139543211641364653),(1914,1116992772810154000),(1915,139102315061402),(1916,100067572031634),(1917,134702188167317),(1918,138554572505149),(1919,123314123386407213708361757),(1920,123616354679154344234074141),(1921,123159664664662),(1922,136904768684089),(1923,4178636939199688023613009341702166),(1924,321027604764726116506059094759065975279599906338349070),(1925,132504976441422),(1926,13825294414),(1927,1693423836756484184),(1928,6491118844266153752427700827717646),(1929,1121528813870317752),(1930,564557181948487935350663233675),(1931,846779545893945483),(1932,76472675437228434505547921),(1933,96723363809133164656787488),(1934,2535548817784198423396314847182882),(1935,606655908033303576105819775112),(1936,8707655931444491026493),(1937,66498483964537087903039633),(1938,7859033637662647066764),(1939,55617266144289887205113992),(1940,76472675473257231524511897),(1941,126450683093025),(1942,65288783476248604570755222),(1943,16949685320931284633034605010952142854),(1944,62870046285209169762017416),(1945,623997043402050974995499638963),(1946,6752197464743073595422),(1947,13208332681419566997542),(1948,122406174399872410482499590),(1949,564566249851307184059699069068),(1950,64684505060910222651138134),(1951,131953476337832),(1952,927827291655487521),(1953,72538648572195291275821096),(1954,5111711970866114490478215791067284),(1955,16617114722467984875198678134427828230),(1957,1026919682966642856),(1958,13208350699117684908079),(1959,777502516148493539412450148399),(1960,138554572284001),(1961,1080992565912002603),(1962,927843781712404495),(1963,1053939631262097546),(1964,1080990360245231687),(1965,9150422813660022513722),(1966,9298275989428407902297),(1967,708163969013839111175342243872),(1968,1135039057962475613),(1969,343046002946017638736012063498856568250518),(1970,465519862336850895076083253388),(1971,76472970774313388866068634),(1972,9298212957725321977899),(1974,950361788238839958),(1975,343038856073645471924733393742976619110422),(1976,9298276037804906184760),(1977,569521333595312034896233693334),(1978,1035937327380496551),(1979,1085497266528452713),(1980,7637866378407462453382),(1981,968389930845110451),(1982,1080981568514433113),(1983,7896044216647773003834),(1984,7895891089862395895824),(1985,1427417853996164264363002521323324906001522722),(1986,9150269686874108518416),(1987,13355924640160543039530),(1988,139103322177744),(1989,708130115437997659825648148505),(1990,131951865561121),(1992,55617339931263982684405895),(1993,8892357587952867737753),(1994,139103322112160),(1995,842273747645841542),(1996,5111736737223424314328506623000608),(1997,9298167937122211668057),(1998,123709554950301),(1999,990902981381021875),(2000,69520097645399546329964718),(2001,2028434101983653380217992707850250),(2002,38219666052498365910018011428245676128),(2003,10552235711536962986001),(2004,11584825526706189361181),(2005,15975362285431414972430),(2006,1080987063992131671),(2007,1117024664017354841),(2008,9150593984536695742522),(2009,916183835901998727114280198242),(2010,968376736571383955),(2011,916183835901998727114481557607),(2013,16106922017),(2014,69521167570066619963170950),(2015,11693407031351197074164504087702310586655271305248),(2016,16107561066),(2017,6936818045460759527558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2501441,get4 s2501441 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2501441 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29f400d80d50e39 0x39642c981a917a6 0x24644648d5f073e 0x1ccc47489b912f6) (w 0x312635c967141a 0xd7445481d7008a 0x13cc27f83ff13f2 0x2f14635817d0fee)) (q (w 0x18c22d898d1676 0x11bc2c4806908be 0x2eb4721858f0952 0x1444dd89b912f6) (w 0x3f02635c9f70ffe 0x14d47d78fb30bd6 0x1cb474989e318d6 0x172c5e4885d15de))) (q (q (w 0x23a44e389bb0dd2 0x22a46c1833a93c7 0x3cfc1a3835d044a 0xe641dc83bd07a6) (w 0x4845bd8fc305ea 0x2632635c80911d2 0x267428e84090d0e 0x163c2c384df09de)) (q (w 0x1fa450687f3175a 0x278c63588090b96 0x4864e3812116f6 0x9fc57347e982f2) (w 0x333c1ab835b01aa 0xe7c5e683d317a6 0x6a400d81731192 0x259c5068c0b0e66)))) (q (q (q (w 0x25ec48c80510fd2 0x4840ae88e91372 0x278e1cc8b1a8fd3 0x2c6e0fc801b1e71) (w 0xd5c1ad827f0352 0x2f341e98ccf0e66 0x23241cf8a0d1816 0x33c0bb896702de)) (q (w 0x25ec48c87e91012 0x4840ae88e91372 0x23aa090c9d31f76 0x144c0ca47e98386) (w 0x3ecc33a8ab096f7 0x14d42a7888d0256 0x21745d6872d159a 0x1a9a635c8e50242))) (q (q (w 0x340a6c1c1eb03da 0x340e15f8af9068e 0x7fa72cc043018d 0x18747df4e939f7a) (w 0x2eac65086cd06b6 0x1eb442e89eb0d56 0xd6c7684f3993ee 0x1bcc14488609da3)) (q (w 0xe8461b8ca10d9a 0x210c3d685910d56 0x2eb423789f7109e 0x152c3ac4f4993fa) (w 0x3ce461b8ca110a2 0x3dae4fb87ad0742 0x15de4fb87ad0aed 0x3e3e037800f1a75))))) (q (q (q (q (w 0x2682601cc031f85 0x3ae44cc89031e72 0x2b345804fb98a3e 0x374c28e4fbf90ba) (w 0xe5c16d8fbf1342 0x28343f9845f00de 0x1eac79c8a469f83 0x22cc7e0880503ca)) (q (w 0x161c2c48f0f09be 0x2eb44fb858f1086 0x19ec0904fc18462 0x3e3c1c94fc19f82) (w 0x1eac79c4f8f9f86 0x1f9e3f3880503ca 0x3f0609086751f81 0x3efc4e58a8b13a1))) (q (q (w 0x137c037839705b6 0x163c56685870b12 0x3f047498bad10ba 0x48433a81210cf6) (w 0x1bd43ac88569517 0x26546ef8ca10732 0x3e6c7c7890312de 0x1eb42a5853d0b96)) (q (w 0x39627cdc9f7109e 0x21046c28f5d05a2 0x12a468186a51602 0x137c2c789fb18d6) (w 0xb6c177858d0b12 0x9bc037806100ce 0x2b3409083930722 0x31ae5458f9b10ba)))) (q (q (q (w 0x137c0378c11072d 0x1bd42c785870b12 0x27dc42e8acd109e 0x27447db8f5c9823) (w 0xf7c3658c111396 0x3e6c7498c6b0732 0x21743d6872d159a 0x2a2c29a823113ee)) (q (w 0x48433a81210cf6 0x1cac2e08f0c9517 0x1a9c0f683eb0bd6 0x23140518f089823) (w 0x25dc4cc898911ca 0xe5c16d8c111222 0x1f64028845f00de 0x31ae0f989249823))) (q (q (w 0x137c27884f31821 0x2922279c06f19d2 0x1a9c35281ed07d6 0x13cc27483ff084e) (w 0xe6416d88570576 0x31ac0378393072e 0x137c459835706b6 0x32ec53185771e1e)) (q (w 0x210c56685870b12 0x283442e858f08de 0x8c45d689fd13ee 0x48433a81211516) (w 0x316c2f58b3689e7 0x1b2c1ab8cd50fc6 0x21743d68acd07be 0x26541cc885713ee)))))) (q (q (q (q (q (w 0x14f47c789991206 0x4ac0f147e38a8e 0x37bc35385eb114e 0x17c453f82db156a) (w 0x379c45341e38722 0x2f1c35285eb05b6 0xe641ef83470d96 0x27dc3d6853503c6)) (q (w 0x277a0f1c85d159a 0x16b40f189b30092 0x16342c484df0a06 0x19d42a785350b96) (w 0x78e25486988093 0x15ec37f89fb1b52 0xae43658c330b1e 0xe6416d885707be))) (q (q (w 0x1240378393072e 0x27dc42e87ad159a 0x8c43f18e930cf2 0x48454584f30a6a) (w 0x922024c1210cf6 0x28343f98fb90206 0x8c44fb88431e1e 0x1bbc47644f389be)) (q (w 0xd7473889f91ede 0x1bbe4fb87ad175a 0x229444c888f1ed5 0x4ac3778897115a) (w 0x27dc4218f0f0206 0x3c22f84f30492 0x3ce2279c0490462 0x2742377cb0103d6)))) (q (q (q (w 0x1f8e3778f691c9a 0x272c62e8ca10eb1 0x1f8c3acc91112c6 0xf6428e83e50852) (w 0x1fcc3d689fd175a 0x3c3c42e8acd141a 0x291a3f1c9f71086 0x1f8c27787e78fce)) (q (w 0x162426f844b09e6 0x8c45d6858f0b0e 0x1bbc3ac44f38092 0x14746e983e50852) (w 0x161c2c484df08ba 0x1fcc566858f1e1e 0x2eb44fe87ad1086 0xf644fb8a0d10ba))) (q (q (w 0x11843f3445d8462 0x2c3c2c3858909de 0x12411884f308ba 0x258c693896488bb) (w 0x13ce35586f50742 0x2f1c29886c7195d 0x274445685eb0256 0x137c2c784f31396)) (q (w 0x213c29a858d0b12 0x2174566872d13ee 0x17ac7b589648ddf 0x1a840f583eb0bea) (w 0x17d43ac47e39602 0x13cc35087e307d6 0x213c3d6854b0d56 0x13ce42e8acd13ee))))) (q (q (q (q (w 0x272c7b48b0313a1 0x21441d08f5a8eb3 0x161c5ec858f0256 0x112c3ac84f309be) (w 0x153c5e4880f0dde 0x117433a853d07b2 0x117609080490462 0x1172377c0f117e1)) (q (w 0x229a22ec1210cf6 0x3b4a3f1c8a516e2 0x9223f3c1030256 0xc546754a4990da) (w 0x1f8c3f38a489517 0x161c2bb84df06ba 0x28343f98bad0b1e 0x2f24407885d159a))) (q (q (w 0x124090845d0cea 0x4ac0c489de8fc7 0x2a1c2e581ff0492 0x14f42a783d90a6a) (w 0x19ec22e80490fc6 0x11c22440498242 0x166442840478c5e 0x5e44168a470766)) (q (w 0x231a0c4c17502ee 0x333c1318f691796 0x11762e58db31556 0x11743f1c67b0461) (w 0x1f9e0ae817308bb 0x1eac40281e51e91 0x11720f2c8f9148e 0x5743f381e502de)))) (q (q (q (w 0x2aac66741e58312 0x1f8c279896b1ed2 0x5743058bd909be 0x11760b9853d0a9e) (w 0x291c3fe8a690681 0x32fc0f981ef11f2 0x153c1ec8a8708ba 0x6240f285350a7a)) (q (w 0x48433a80490242 0x7960ff8a2e8313 0x7cc0f783470675 0x2eb4081858f0aee) (w 0x1ff40f2853d1816 0x1240ae817702f2 0x279c40341e58312 0x137c5548bb283df))) (q (q (w 0x1fcc604851f0ffa 0x19ec12441f3941a 0x32ec0f9810303ff 0x6240908bad0b1e) (w 0x36b20f9c1e507b2 0x3bc5d6858f1976 0x624090804903e6 0x182c1ae857681df)) (q (w 0x19ec28b815d0492 0xd0618b83c483e7 0x7cc07680e716f9 0x7940248bad0b1e) (w 0x4840c480ef0cf6 0x19ec305824881db 0x14f42a783d9150e 0x1240ae80ed0a6a))))))) (q (q (q (q (q (q (w 0x48433a81e50242 0x27bc22d8ca48093 0x3c547b940ed8abe 0x2df417780ed123e) (w 0x214447640ed8256 0x2a4c1cc83bf0b1e 0x238c07684f11f1e 0x35e40398f250386)) (q (w 0x6bc0e985cb143a 0x4ac5be40ed8fba 0x62633c88da81df 0x1a6c36841e58812) (w 0x86c157861307aa 0x148428e8e030036 0x2364028853d03ca 0xf620f2c1c3119e))) (q (q (w 0x1cb43bf81e501de 0x21743b188430fde 0x35e40768db513ee 0x172c50e81210646) (w 0x8c479581d30276 0x104c0e940ed8092 0x1b347c184be81df 0x233c46c8aed11da)) (q (w 0x235c11889f71086 0x2dc447341e58a7a 0x16120f9c5ad0cea 0x163c5a5841388aa) (w 0x21442778a8713de 0x23b40f283a107b2 0x2f24566880f03e6 0x70c47188d710ba)))) (q (q (q (w 0x484076812301de 0x12479587dd03a6 0x5cc0b78d7881db 0x12602487dd01da) (w 0x122076c1c311c5 0x3d1a024c1210cf6 0x156413c40ef89ca 0x1a0c52c41e5962a)) (q (w 0x171c4ce41e583ca 0x117633c81f391d2 0x2fa46ca44bf94b2 0x2c546d583ff126e) (w 0x171e0058c8489e7 0x13cc2e383870689 0x13a401b841b1cc6 0x156429785310afa))) (q (q (w 0x79458a84bf025e 0x79622a8b60806f 0x106c1ff89311ab1 0x14bc2988e6309d2) (w 0x2c5425f812f0ab2 0x2e4c2c34037806e 0x115469984a689e7 0x182e4dd8b588b8f)) (q (w 0x12e42e347ab962a 0x14c458a800b0f56 0x1a1c25f812f083a 0x238c2e489868b8f) (w 0x14c42748c3e8fc7 0x1f9e58a8b5917ae 0x24c647485c91319 0x24de47285c91311))))) (q (q (q (q (w 0x277e47481bf1109 0x24c24f3c1bb1135 0x33fc0ef45c78b8e 0x36041c38e0a948f) (w 0x16240ba8a470d12 0x120423d855b0bc6 0xfe453d8c7717d2 0x2c542d08a630fce)) (q (w 0x171c25f812f006e 0x37cc5798a2a8b8f 0xd1c16d89d30e1a 0x129c5a88e0f068a) (w 0xdc3d584b908aa 0x14c429a8b150b8e 0x24c425f812f083a 0x27ac56287588b8f))) (q (q (w 0xf8c3d687b11036 0x112c23d86990572 0x1d6658a84c90e1a 0x220c439849510ed) (w 0x372c0ed8d4f0f66 0x14d449b87590b12 0x167c63481af1b56 0xd7458a87e307f2)) (q (w 0x156c7138cbb155e 0x1f9c2cf83f91b56 0x171c33c8b150fc6 0x32141138637041e) (w 0x12fc01b812f0016 0x12562e38679154e 0x36923acccc311d9 0x262c4c888bb0766)))) (q (q (q (w 0x16240ba87590b92 0x93c34c865108f6 0xb6c177837104a6 0x132438683450686) (w 0xd7458a859f1976 0x6523accaaf1c4e 0x77c14a829702ea 0x19a463880ff0d32)) (q (w 0x2c19f8e0905de 0x35ca3d9c3f9025e 0x1ecc5b2837104f6 0x12543ac82270c6e) (w 0x132449b80370012 0x6bc6d5855b0a6a 0x1f9c1fc859f18d2 0x19e43f184bf025e))) (q (q (w 0x171c33d85c7162a 0x19dc31c8342806f 0x9e420f81f50c32 0x12fc0978037045e) (w 0xdc33f8930806f 0x22e201bc0370cea 0x172448042799b9a 0x17244c843718ffa)) (q (w 0x2aac3d7441f91da 0xbd4492427984f2 0x3c0bc8d3a892b 0x171e3438248897f) (w 0x3aca31bc59d09e1 0x2c542c184e90a4e 0x1d6601b88088c73 0x1ece22a89bb1691)))))) (q (q (q (q (q (w 0x1ecc676859f0f55 0x4b42778a871696 0x7cc01b8b150eb2 0x5cc1e180788eb3) (w 0x198c0ef80ff0022 0x18e203cc00f16e6 0x16240bc85c71376 0x117c00781f3006e)) (q (w 0x389425345c78eb2 0xffc5ac85e5082a 0x4ac3ac8b1514ae 0x1d6422f89bb03e6) (w 0x171c2d1859d0b3e 0x15647314639962a 0x1ece4dd83fe8eb3 0x167c2ce8639169a))) (q (q (w 0x171e0f98b150b8e 0x2d6431cc45b0b05 0x262a3f3cb150a4e 0x2f72480c8e70b92) (w 0x1cdc6934a4789d2 0x24c2378c70d0de2 0xd7413c45c78b8e 0xfe423d8c6484f3)) (q (w 0x29a65b384da8e6f 0x31fa55ac6790b8d 0x2962562cbb30a02 0x5e42c44af3956a) (w 0x2d641248b0388b6 0x1f8c58a85dd0fce 0x19ec01b8d1506e2 0x1f9e5798ab50b8e)))) (q (q (q (w 0x7fc09582791c4d 0x1aac0d780371a2a 0x2ad457985c7083e 0xe644188d4c83ff) (w 0x1c341cb839305b6 0xb4c7d281de84f3 0x214c317869905a2 0x2b4c1cc839105de)) (q (w 0x137c6938859109e 0x1bc137858d0ce2 0x1aac0ff817904f2 0xffc2f28c8f155e) (w 0x16742d1841f16b2 0x1f9c2c785a10b3e 0x172c33a867b1202 0x24dc3f18b150b8e))) (q (q (w 0x2ad45798d1506e2 0x10e42114037806e 0x2e045ac8a4683ff 0x133c5798ab50fc6) (w 0x2c542e380370992 0x2c6213cc683006f 0x2c0c1b885c789de 0x9e613c89308c5f)) (q (w 0x1f9e4ac85c911ad 0xda31cc6391765 0x160a01bc2790cee 0x311213ccbb308c2) (w 0x20c62ac8b590902 0x250a523c4e914ad 0x172601b88d50b92 0x2a9a55ac6771261))))) (q (q (q (q (w 0x191c33d85f915d2 0x18bc22580170c82 0x137c1f487e70b06 0x349c16f82e705d2) (w 0x206c42c8cab1a9a 0x1aac36888431016 0x14d43868cbb083e 0x389c1a987e316b2)) (q (w 0x2f8455785dd0ab6 0x17ac2e48a59162a 0x2ad449889371202 0x1f9e33a89308c5f) (w 0x2e04498462f8c5e 0x296458a85511017 0xdc240dc62f0fc6 0x14bc2c3827901ce))) (q (q (w 0x13245c084e917ae 0x39e3f18a59162a 0x24c213cc34f0b91 0x39e317881b01ce) (w 0x2b5a1b8c4550f55 0x86435083530212 0x37cc47488a90bd6 0xdc4e389cd12a2)) (q (w 0x137c343893913a6 0x1a0c2ad83710b06 0x39c33c8b1517c2 0x24e4719895086e3) (w 0x2e7c35489c7139a 0xdc1b9817b0306 0x5d40ef417b962a 0x18bc67f88088c5f)))) (q (q (q (w 0x1a1c032817b12ce 0x160c2c48525094e 0x178c5a3865119da 0x1a0c1b88a63188a) (w 0x19e458a855b17c2 0x1774073867f01ce 0x5ee073845d162a 0x39c0bd84a10b05)) (q (w 0x13a44dd8a5686e3 0x2c540bd84c306e2 0x117c25f437181ce 0x5ec26181f288bb) (w 0x39e1b880e7162a 0x24c20bdcb0b0f79 0x9e41b8caaf191e 0x19ec10c8aa684f3))) (q (q (w 0x14b408184010e62 0x1f8c5ac85c9086e 0x24dc58a80e70b3e 0x1b3c30d8af48b93) (w 0x216432887b71086 0x137c69386f11072 0x163c38689310b92 0x1f8c5ac85e5035e)) (q (w 0x168420f86ab0b3e 0x24dc2f580e7162a 0x9e41b88ab51202 0x1f8c5ac859d07fe) (w 0x39c58a85a10b3e 0xd3c4a842798fce 0xdc613c80370cf2 0x15642ab89bf07fd)))))))) (q (q (q (q (q (q (q (w 0xecc7278a8e883f 0x1c344eb88cb1276 0xe4c57f45c9806e 0x2e5c2e486e1063e) (w 0xb409881dd13ca 0x1a0c34384a70112 0x14b4277857b0afa 0xffc20a8b4d0cfe)) (q (w 0x168401b86791a52 0x6bc13c848d0b46 0x167c2ce841f0bca 0xdc418fcb1501ce) (w 0x167c3054371868e 0x9e433c8b1501ce 0x1e8c0b18de2883f 0xe5c50d86cf034a))) (q (q (w 0xbe43a789f113d6 0xf8c10187ad0f62 0x2e5c362861b0c66 0x5144f2831f0892) (w 0xb409881dd028e 0x15f434384a70112 0x14b408184ef0af6 0x26ec1ff8415169a)) (q (w 0x1c3433c86830cfe 0x16742cf85a1006e 0x6bc1b8848d0b46 0x39c13c841f0bca) (w 0x16744054037962a 0xdc3f18b1501ce 0x130c4dd8a4a8263 0x39c0988b15028b)))) (q (q (q (w 0x39e7628037806e 0xde073803703e5 0x2dda073c57b094d 0x86450f41319bf2) (w 0x15445318ca8834b 0x9e616f8a1e83e7 0xc7e4a881a5138d 0x32c1b8c297010d)) (q (w 0xc7c49c441f818a 0x15462bf84a6863f 0x1b741a386a90f5d 0x3d409e45c98dca) (w 0x8141b78abe81eb 0x2b1c49f460b8416 0x14b2317c94f116e 0x11dc2314633886a))) (q (q (w 0x1c3607280fe8de3 0x14c2398c03713ed 0x77a3d1c031005a 0x6d443347ab8256) (w 0x391c46f47af837e 0x260a0e8c1d1113e 0x70c4d447b19d0e 0x6ec44547bd91ce)) (q (w 0xf4c53b8c668fc7 0x1f9e01b8bc9175a 0x1dee01b82190ef5 0xdc2578a3f1019) (w 0x206e31686629017 0x2dda42cc3691bcd 0x6d43f149019cc6 0x24c62688ea08fc7))))) (q (q (q (q (w 0x2e7249bc719131d 0x6d446f493b8836 0x54a4f2c7dd117e 0x31ea4fbc0f7024a) (w 0x2946bc4a1b825e 0x29662ab8a50947f 0x2a9e38a871913ad 0x1f8c44681c5115d)) (q (w 0x2abe0da88cc8fc7 0x21c255ac0a30ef5 0x9ea563c8810432 0x1792569c07300fe) (w 0x1c544ea4ad78ab6 0x140c2848bdc95e7 0x271c10c895095eb 0x254455a88e895ff))) (q (q (w 0x3d444d54ab5938e 0xdc5308ee29617 0x2c3e0e4886894c3 0x3d044c14b15915e) (w 0x23240e689aa966f 0x1fa63f489ac968f 0x2d264a381c311a9 0x263a3d7c7af1629)) (q (w 0xdc4224b15967a 0x360409681f0908b 0xdc0d341f1868a 0x6ae01b81aa834f) (w 0x175a28ec0370a39 0xdc2e945d7806e 0x6a601b81a88ba7 0x17520d6c0370359)))) (q (q (q (w 0xdc29045d5806e 0x148e01b85228a43 0x126a28fc0370a3d 0xdc24e449b806e) (w 0x126601b8498893b 0x2af224fc037093d 0xdc4f44abd806e 0x278601b89e093d3)) (q (w 0x2eb259ec0371769 0xdc5d54b71806e 0x2e4e01b8bbe96ef 0x27e23dcc0370f71) (w 0xdc3b149f9806e 0x217601b885c8ec7 0x28325d5c0371791 0xdc3874a0d806e))) (q (q (w 0x2eb601b8bd48e1f 0x23a5dac0371815 0xdc628408f806e 0x8c601b8230977f) (w 0x30da5e4c0371acd 0xdc4fe4bd5806e 0x2f5e01b8d3493fb 0x2f1a500c0371401)) (q (w 0xdc60c4bc7806e 0x27ee01b89fa97b3 0x214242dc03710b5 0xdc5e94851806e) (w 0x288601b8a2097a7 0x38fa5f8c0371c85 0xdc59c4c09806e 0x215e01b88569673)))))) (q (q (q (q (q (w 0x393216ec03705b9 0xdc6954c0b806e 0x303e01b8c0e9823 0x28f2535c03714d5) (w 0xdc6674a3d806e 0x2f3601b8bcc9833 0x289a619c0371d75 0xdc7b84a27806e)) (q (w 0x30fe01b8f8a986f 0x3c1a56dc03715b5 0xdc5e54c51806e 0x319e01b8eb89797) (w 0x2be2024c0370091 0xdc0904af9806e 0x299e01b8a668243 0x15da635c0371dc5))) (q (q (w 0x42c5334037806e 0x36ac75a86988aef 0x1fcc2904c7b9702 0x39140bd88d4995f) (w 0x32fe38a89a082f7 0x270a661c7151159 0x28c5514ccf8e2a 0x26446e988ed1547)) (q (w 0x10243ea849e99d7 0x340e20485228fab 0x26644728d651299 0x34ae6478b6e9a53) (w 0x36ac2ee83f917e9 0x2fd633a86791cc6 0x28d40d5849f11b5 0x14843fa87f1140e)))) (q (q (q (w 0x34d65b785dc8fe3 0x21e269dc15d105d 0x83c75f4d4d9cda 0x359604981aa9ab3) (w 0x3592611cc230ea1 0x305c24e4d67940e 0x27d64fa85d4982f 0x1f126c0c073031d)) (q (w 0x8c22a4c5490a9a 0x3314370454d8d0a 0x4bc5524cc586c6 0x3616051849c954b) (w 0x9cc0bc8d0f056d 0x127654c849c9a1f 0x1ca254cc1630351 0xf3c0d54da5820a))) (q (q (w 0x4ca6d6c091079f 0x1eea6d9c009001e 0xaaa3ddc4f701b6 0x8e468b4db58472) (w 0xab406980590042 0x1dfc0d581a9055e 0x1ca268bc305140e 0xab4069802100b2)) (q (w 0x27c463581a9055e 0x17524f8c0a30e9e 0x21b45a547d38fa6 0x36d473e4dcd8016) (w 0xf8c68b83e09b6b 0x3440d34d178f6e 0x3c42068c105027a 0xd0a6f1c7b70efe))))) (q (q (q (q (w 0x14c43728439049a 0x3126fcc56106d2 0x380e0a080fd11a2 0x382e0a989db0199) (w 0x1d8a05fc0bf032d 0x389e0d68e25940e 0x33271fc0a71e61 0x536040818f029a)) (q (w 0x174a5d6c2631759 0x40c5334e438a9e 0x381e17a8e0694cf 0x1aec37083170e09) (w 0x393628a88ea9c8f 0x3e6272cc5eb139d 0x15b42ac85350cee 0x3b2c59881af0cf2))) (q (q (w 0x333c5538b610992 0x2bca736ca4515e6 0x33ac1184e718cf2 0x23340e285350cf6) (w 0x19dc2b68cc31cda 0x2a9c2ac8cbf15e6 0x32fe38a8e71148a 0x330e3ed8a070351)) (q (w 0x1fcc24c8c2f0a45 0x12663cb8799146a 0x32fc6678c3b17e9 0x1e5e5228aa715e6) (w 0x323c3cb86911a69 0x29145538af3199e 0x12746b24797997e 0x1c6c720449d8126)))) (q (q (q (w 0x291636e8e5b0f33 0x3e22553c71b1355 0x2a9c7358e6314ae 0x3272579c6790f2e) (w 0x32fe73587970d06 0x269c4d48b33128d 0x333e38d89a312e2 0x2bce5798679197d)) (q (w 0x2bcc2ac8679154d 0x8141048798997f 0xef43cc4ceb8416 0x34d63cb8c950e06) (w 0x32fe65f86791cd5 0xc5c5d0828f1c55 0x18b469a4e418dc2 0x39c638d89a69cdb))) (q (q (w 0x39c273ec71b1351 0x290c73e82631a8a 0x3a1e38d89469a8b 0x259a749c3bd0725) (w 0x15a45534ea185ce 0x1c646ee4eb39cd6 0x28740d48a389bbb 0x16845318b609d6b)) (q (w 0x115433c8e6b154e 0x37ea75cc79715e6 0x32fc7358aa70b42 0x19e475c879715e6) (w 0xd9c1b1879895e7 0x1c6c4c14cbf999e 0x209432d4dfb95e6 0x3aee38d89a29d73))))))) (q (q (q (q (q (q (w 0x79c1f484e51841 0x14745fc809b003a 0x1fbc3968a190556 0x3514411881f0efe) (w 0x3aec54f86c504c6 0x102473e85eb06e6 0x12fa40fcdfb1ce2 0x308613d882380de)) (q (w 0x1e626a2c6f918fd 0xd1c65f4ec586ce 0x19dc54f86c50dbe 0x2a9c33d82310cea) (w 0x208c5144cbf9486 0x35cc76288f09047 0x199c63f86ff1046 0x2a7c55386751a8a))) (q (q (w 0x1b7c65f879715e6 0x2bcc3cb86671a8a 0x1bfe5538675153e 0x208e54f8d631a69) (w 0x1f8c0ae8a670685 0x30841c988f11472 0x19ec33a8201048e 0x19dc7388f030812)) (q (w 0x1e5c6098dfb154e 0x57471a81a89453 0x1f8c6a78a6785b6 0xa341c783931472) (w 0x1bf45148799059e 0x1b6463f8c130bd6 0x1e5c64a88230d52 0x39c454f853515e6)))) (q (q (q (w 0x8c433a8e7d0cee 0x28a637f8aa70cf6 0x290a610c295197d 0x1a6415c8a29103e) (w 0x110c2ae8f030dfe 0xfcc1fa84270ade 0x19d433b8a9f0a6a 0x109e553867b0462)) (q (w 0x1c045d8868b197d 0x33ac55387971646 0xb6c6038e868d17 0x199471988350d32) (w 0x1ae436a86d907fe 0x1e5c521868b0d52 0x19dc7388ceb153e 0x19ec11886751cfa))) (q (q (w 0x2ba2345c427154e 0x7ec6a78a27002e 0x8d41688a3913ca 0xefc776815d02ee) (w 0x2c8c581870715c6 0xba416f871b12e2 0x39f475d8ceb15e6 0xae43cb86650cea)) (q (w 0x1bfe553867b0462 0xabc30984970c81 0x20dc3bf89ff1042 0x86437f86a31072) (w 0x8c46fd8c071d0e 0x19dc73885eb0cf6 0xae455386751cfa 0x2c8c7cf87068dff))))) (q (q (q (q (w 0x20dc41086410896 0x1a6437f82db0d46 0x1b641ff86650bd6 0x1e5c35486b90daa) (w 0x19dc7388ceb153e 0x109c55386751cfa 0x1a3c41146ff8d16 0x1a6240fcaa70d26)) (q (w 0x208e5538a9f1cda 0x19941ff850919a1 0x1a2c37f881f1046 0x33ac5798797084e) (w 0x1c02213caa70cea 0x1a6436a844314e2 0x2e345538ceb153e 0x1a2e3cb84270ca2))) (q (q (w 0x1e5c40f8c210e05 0x20ca37fcaa70d26 0x3a1a40fc21905ce 0x290c131881f1f42) (w 0x39c42f582b90462 0x208e38d887a903f 0x1dfc1568833812a 0xb6c77786a31072)) (q (w 0xae46fd8ceb154e 0x3c0c2ae8b24906b 0x1a843d4844b09be 0x203c577872d0c8e) (w 0x86415587770ef2 0x33ac41a8c071d0e 0xae433d82311bf6 0x17ac36c86bb0d52)))) (q (q (q (w 0x109c328868b0dfe 0x19dc7388a9f0f2e 0x20d655386751cfa 0x2846258a3d1e05) (w 0x310c574846508e2 0x1a8c1f480dd05be 0x37ec67586e90d42 0x39c42f582b91d76)) (q (w 0x3a1c118825d03d2 0x9646ba8799046a 0x1aa436c881f106a 0x19dc33d86751cfa) (w 0x1a2c37f86bb154e 0x1e5c54f84270ca2 0x1dfc41982ae9453 0x1e641688a291072))) (q (q (w 0x37ec7438d750432 0x207c15c82311ce2 0x1e5c54f86bb0db2 0x109c32886ff0d52) (w 0x19ec33a8e7d0d16 0x20d412c8aa70cee 0x20ce4198dfa903f 0x40c51c8a1d18d5)) (q (w 0x20cc157820f0686 0x1a8c41c877f140e 0x207c60382db1dde 0x1aa435d86d90bd6) (w 0x194434582b90dfe 0x39c473e8231084e 0x1e5c33b86750cf6 0x37ec6758aa7153e)))))) (q (q (q (q (q (w 0x1a2e2808c52884f 0x2a9c57988d1099a 0x1bfe675842713b6 0x1a8441c8a071d69) (w 0x137c0ae86a90bd6 0x160c23f87011cfa 0x120467e8ceb0cea 0x1e5c5538af309b2)) (q (w 0x1bfc33b8e7109b3 0x10f467589db154e 0x1bfc4194427884e 0x19ec1184427884e) (w 0x109e55384270dff 0x13242ec8af318a5 0x2e04213481f884e 0x28a65318796906b))) (q (q (w 0x28a441a8501103d 0x1a2a2ecc4270bb2 0x207e57983f90a12 0xa0e14582830701) (w 0x2d6441ac5a118fd 0x28a657984270f2e 0x82c10282091bb9 0x29c62d98cba947b)) (q (w 0x28f453886751451 0x28a6213881f0f2e 0x207c57988350f2d 0x2e362138a290ab2) (w 0x31b4610c38716a5 0x301c429824701d2 0x1e5a074c29507f6 0x5ec3f84c0799ca)))) (q (q (q (w 0x8c4632844b1a9e 0x15b466681af01d2 0x1b641fd86d518f6 0x1c1c2ec867b1902) (w 0x19dc33285b3165e 0x28a42ac8b8d0f2e 0x2bcc29a881f084e 0x14545518e288fe3)) (q (w 0x14d420487f105a2 0x33340d78b2f0ada 0xa542ec867b0462 0xfec64086d518f6) (w 0x16cc383881f1452 0x1e5c5c68665084e 0x301c59989588fe3 0x226c4a182d1069a))) (q (q (w 0x26144b6898b1c5a 0x2a8e14a823115e6 0x2cce1ec8a05180d 0x1b1407487f11545) (w 0x31ec33b86d91666 0x1c1c33d8c810daa 0xfec6668665165e 0x1e5c5c685b30bb2)) (q (w 0x109c51485590ada 0xd3469440e9903e 0x36bc4b1894d05ce 0x91c4408c07012a) (w 0x262472588a505a2 0x8c463d829501d2 0x19ec36a86d9035e 0x32046668b2f0e0e))))) (q (q (q (q (w 0xfec33b85b30cca 0x17645798797171a 0x28a42b68559103e 0x3b92074c675084e) (w 0x29940d345d98376 0x162426f815d0a3e 0x271a36cc47b18ee 0x1a8411885eb0d0a)) (q (w 0x1fb45038aef1dca 0x1aa426f851f0fea 0x42c0dd86d90e02 0x2674474856d1152) (w 0x1ecc2d985350ab2 0x1e5c2138eb30ac6 0x337a3f6c0e91cd6 0x2ae43e183d701ea))) (q (q (w 0x1a1410784e10462 0x1d043f786190a3e 0x10242018753138e 0x15dc0d388c90802) (w 0x1fb45a9815d0306 0x1c1c0fa81a30daa 0x42c0dd86d90e02 0x24644bd89b911d2)) (q (w 0x22a42ac899d0a6a 0x16cc23283fb0ada 0x3acc73585630f66 0x1e5c074863b084e) (w 0xf5e579898c81eb 0x1ecc2ac881d1399 0x109c7598e6b0ac6 0x3a607483d701ea)))) (q (q (q (w 0x3d62db81db0bc1 0x259c38282e71971 0x3a42f08e010306 0x1e5c2c184df154e) (w 0x109e085849c8307 0x1c1424ec3bd1e7d 0x15de7358797116a 0x20245d886d700f1)) (q (w 0x1e5c1b1812f1e7e 0x17744dd8d931cd6 0x2a9c07485e1028e 0x1b6635d8d7e80f3) (w 0x16240ae882f11d1 0x1e42988b5f0802 0x17840d784a9150e 0x17744dd8d93110a))) (q (q (w 0x162203ccaa701d2 0x6045af84011a76 0x1e41b7814711d2 0x22142f081af0952) (w 0x3a42ee89bb1b26 0x1e5c7358aa70db2 0xf6c6208d5280f3 0x8c45a289c7012a)) (q (w 0x259c1cf86810cfa 0x31fc2c586b11192 0x1e44ce8c6508ee 0x2bcc1a386d91e7e) (w 0x17840d784a91cd6 0x26ec6c988850f2e 0x1e655380e90bba 0x1e840958a8d12a1))))))))) (q (q (q (q (q (q (q (q (w 0x2034026875102ae 0x259c47481df1b96 0xf0c1de815d01c2 0x1c1c2c48c650732) (w 0x136c79f8be908ee 0x1e43708e110d76 0x17840d78e6b15e6 0x26ec6c988850f2e)) (q (w 0x13655380e90bba 0x2c0c0ab812903f5 0x33b463283c501c2 0x2fa423b87070b12) (w 0x1b94708825509b6 0x177457981d906da 0x8041018aa70bc2 0x39ac3cb80e91742))) (q (q (w 0x1e40ef85e080f3 0x3a42ee89bb1b26 0x359c3ed4181954e 0x112c5af849b0206) (w 0x60c4a8436f8126 0x1d442988aef025e 0x20bc40681fb0802 0x1624676815d02e6)) (q (w 0x12a40c088e906de 0x364c44285e1035e 0x13455385dd1376 0x864118418181d2) (w 0x102424c83310d02 0x254433e810d138e 0x10fc7088663068e 0x319423b87b318fe)))) (q (q (q (w 0x1e44548181133a 0x39ac5798d93009a 0x3a42ee84a91376 0x15dc1a0404d954e) (w 0x2e7c5d886e11742 0x1e5c0268bb90d72 0x2a9c73580e915e6 0x1363cb8aa70b42)) (q (w 0x298a03cca371c71 0x20cc26c410d8b42 0x39c434c867b0462 0x31c43838677052a) (w 0x6063cb83f30b52 0x3e220c1c6fd0db9 0x1c64443434189aa 0xf6e661849a86df))) (q (q (w 0x160c680844b02ba 0x141434687008933 0x12a40d78a950932 0x3a403c85db099e) (w 0x28f40268b810f2e 0x3a454f8f89153e 0xd041b744d98f2e 0x2a7c54a84d90126)) (q (w 0xd0602680e90f2e 0x1bfa1b7c5a117e9 0x1e5c1b78a390146 0xdbe1a0804d01d2) (w 0x291226ccebd0d31 0x18ac26c82cf05a2 0x33ac2d485a507fe 0x3a402683410b42))))) (q (q (q (q (w 0xb4c37244db8f2e 0x16941ff862b09b2 0xd042d08ceb0b52 0x136c3cb80e9009a) (w 0x23c46678a4285a7 0x222a2bbc3410d8a 0x1ccc7d988bd0bb2 0x40c0b18aef0e5a)) (q (w 0x289c3bb87790efa 0x3a41318a191b5a 0xe4a2edc5eb06de 0x176c521838f14ce) (w 0x1b941a3857706d2 0x60c1468c990d52 0x39c42f582d3040e 0x28e41b782310cee))) (q (q (w 0x19d473e85ad13ca 0xffc31584d90572 0xd0467585a90b4a 0x136c41180e9009a) (w 0x13433d87970b42 0x4645128f028307 0x28e410c8a610206 0xb4e1a08e11068e)) (q (w 0x3592213c409084d 0x14b408184df1846 0x28ec2138f030a62 0x17ac1698e8706d2) (w 0x39f433d8e710462 0x10d451c86750cee 0x208c36e86a91c22 0x13431584a909a6)))) (q (q (q (w 0x60c169c0e90682 0x169467589e507fe 0x1e5c2d085a90b5a 0xfd433a8c7e8307) (w 0x1340c18af307e6 0x199c0c083fe884f 0x2dcc36e87990d72 0x206c3cb818314c6)) (q (w 0x60602680e90682 0x28d42918c2f093d 0x4643a987550fde 0x5740d444db995a) (w 0x112c4088589140e 0x39f42f587d50c1a 0x109c0c0861b0cea 0x39c420484db1d0e))) (q (q (w 0xdbc02685170cee 0x3742213ca390306 0x2cbc36b8799077a 0xffc3328c810e0e) (w 0x6043128da909d2 0x206c0c18a6315e6 0xd04026867b01d2 0xb4c34c41818f2e)) (q (w 0x1e643338707052a 0x206c0c0862b16e6 0x1e5c1a0804d01d2 0x6062138f030306) (w 0x1624200844b093d 0x6a4081815d0a62 0x20dc5038a350356 0x2e843cc42d39072)))))) (q (q (q (q (q (w 0x136e07487971762 0x39c42f586751cf9 0x13435085778cee 0x1b8418b84da8bb7) (w 0x136e07487970e0a 0x1a922bbc5770099 0x3642312cb3d181a 0x1a841b684df1632)) (q (w 0x290c1de85770f32 0x3a1c1a3862505ce 0xdbc51c82d30302 0x136c35d86a901d2) (w 0x1e5c0c184271e06 0x349c73e41818682 0x36a4738867509be 0x13457986e51e26))) (q (q (w 0x3a41b78a3905a6 0x109c78184db0d52 0x176a2bbc3410306 0x6043838c4d09be) (w 0xb4c26d86a90aee 0x3a457984271e06 0x60c1b78341009a 0x28ea0c0ca390f2e)) (q (w 0x3ab2169ca390376 0x95c0ad81590066 0xb441b68043145a 0x1c121b7c62d1036) (w 0xdbc3cc8e5b0782 0x28744f28de905a6 0x1340748181035e 0x6060c187970682)))) (q (q (q (w 0x6042ee8bcf1b55 0x3a43cb818314c6 0x126a026c341009a 0x1a5437341818952) (w 0x13242678c2a8307 0x3a43cb89870bba 0xf5c57989371bf6 0x37ec2ee868d009a)) (q (w 0x3a6074804d07ae 0x13407485a11bf5 0x1cc4590404d8f2e 0xb4e04881a881d3) (w 0x39944b18a6b127d 0xdbe0448abc8683 0x2ed21ebc04d1579 0x2b82213c58702ba))) (q (q (w 0x136e02684cf8e62 0x133a2bbc1cf15f1 0x22ec0e28c990732 0xd1c1b48bed1136) (w 0x199c36e86e10c56 0x176e40d8cc91c5a 0x310c15e82131821 0x98c36d864708d6)) (q (w 0x24aa312cbab101e 0x1896312868d8cf6 0x262c2f586a305c2 0x1ba442e8acd0cea) (w 0x2f8a34ac27d11fe 0x1a8c26c82db0dae 0x21dc56682cf11a2 0x262c2f5857710ba))))) (q (q (q (q (w 0x199c38389870cea 0x25641de867b1256 0x176c35486b90d2a 0x206c6648e2d1312) (w 0x38b43338d948aef 0x18ac4c3881b1992 0x19dc2bb83470dca 0x256234ac679009a)) (q (w 0x17ac34a83bd0c4a 0x15dc1aa86751316 0x9f44c488ff0dd2 0x206c6648e2d009a) (w 0x21722bbc6770cf2 0xb6c312c6a3159a 0x262c2f5867b17c6 0x15dc44d83690cea))) (q (q (w 0x176c354881b1312 0x15de33c804d0cee 0x1b9a2edcc4d0e01 0x18ac45d8b371906) (w 0x176c59185a10b5a 0x1a8c35386a909be 0x2174566898705ce 0x15dc4a187310f5a)) (q (w 0x215a2edc04d0cf2 0x2cdc31684771712 0x2fd471685831766 0x1c1c1cc83bd077e) (w 0x176c4ac863b189a 0x1aa45e384df0d76 0x3a7a34ac679009a 0xaac500801f00ae)))) (q (q (q (w 0x964717877b0c8e 0x1bf433d88f11256 0x1a8c17482df0d2a 0x25b44c286a90d76) (w 0x2174566898911fe 0x1c3c52a8bab101e 0x19dc2bb8943009a 0x176e33c85db12b2)) (q (w 0x186c3078e2f0d19 0x1cb44c485db0dba 0x19e433b857710ba 0x19e44c485eb009a) (w 0x176e33c8f0b0cee 0x69a346c58f0ba9 0x1a560da80971d52 0x147a36cc4070c19))) (q (q (w 0x2ea23a0c5450216 0x1fcc29147778376 0x1df61de8d428ef3 0x22ea3cbc04d1419) (w 0x1d945d54799836a 0x7a40f686468ecb 0x1f6e05181ac8fab 0x397a3f6c04d10ad)) (q (w 0x246c5bb86cf1032 0x240c4ca89a11bbe 0x35340d447f1809a 0xec06547f591ba) (w 0x3a1473f48118152 0x16d4791481d945e 0x36dc66c8f92903f 0xfc0938a309047))))))) (q (q (q (q (q (q (w 0x20be0ba83d8807f 0x20ce4ce8a050199 0x3cf241bc9dd034d 0x265c74e48398776) (w 0x24de0ba811e9257 0x1f1205dc0bb1e75 0x152c2a386ab1d9a 0x1cac2c785d30baa)) (q (w 0xc041428191076a 0x1eb43ff83df0732 0x27a43a8874f14ee 0x40c4cf81ab167a) (w 0x56c0a9834706da 0x1e7c4b78903132a 0x8d40be8373128a 0x22446e811f009a))) (q (q (w 0x27a6468899c93bb 0x1cc1278a29819a 0x265c09c81fb02b2 0x24dc4ee80f701fa) (w 0x75c49589930086 0x3342248ee09463 0x564127825313d2 0x3f4518802d0062)) (q (w 0x264c0eb899713ba 0x277649b80431256 0x1eb427f89f10f89 0x267c53683e30da2) (w 0x2674502814d17f6 0x12a425684ab0b1e 0x201c42485d70ba6 0x25bc48189951a2e)))) (q (q (q (w 0x264c0eb879f132e 0x24dc02682031256 0xefc56e414d8a6a 0x1a640a786750322) (w 0x15c2424c20104ae 0x94c221815101fa 0x19d4569839284a7 0x2ec06688490316)) (q (w 0x32cc1298257029e 0x335a0a7c04303ae 0xae44ce814f06da 0xbc4968981029a) (w 0x265c05480ab005a 0x24dc08f80431256 0x1334066414f8112 0x19ec058418b8102))) (q (q (w 0x94e33c80cd00ba 0x75c05d80fd11a1 0x10c0eb899704a6 0x23744ee814f126e) (w 0x3dc0c740bb933a 0x38fc2c781fb04a7 0x53440389810ba6 0x2e405e892d1a2e)) (q (w 0x53c05d82b90592 0x265404489dd0a6a 0x75c3cf896f1206 0x134021892b1326) (w 0x2c2205cc8dd126e 0x276c5fd819114da 0x2ee026879f132e 0x54c0818c6b0dfd))))) (q (q (q (q (w 0x201c3db8a070176 0x131c4f980fd1302 0x62c06584a911a2 0x1e7c4cb899d140a) (w 0x80c495899303ae 0x2e446e89370086 0x14c1808cb08177 0x6ac1978331003a)) (q (w 0x170c4038a070f36 0xa140c8858f0baa 0x2f61f183df0732 0xcc400e80531d05) (w 0x1e440d581a7065e 0x12a405e87ad0e9e 0xd1c12781030196 0x240c4ca815b02a6))) (q (q (w 0xdcc4a2879f12de 0x24ac4c981d702fa 0x47c0268043046a 0x14d405c88dd126e) (w 0x265c4f440bd8176 0x11220a6c0bd01fa 0x5640fd83ff006a 0x93c12880730102)) (q (w 0x3dc0a680cb018a 0x2ec29a80bd01fa 0x10c0eb89970172 0x3dc78b8a2e8173) (w 0x2e441c807f031a 0x2ee0eb882f023e 0x276c2e981ef0195 0x207205ec58f0a6a)))) (q (q (q (w 0x241407d818d00e6 0x2e441c81d7105e 0x241205dc0bb023e 0x20bc0c6807f15be) (w 0x47c05c883903ae 0x371453680bc829b 0x37244cf8717029a 0x634243807f120a)) (q (w 0x264c3cf89970322 0x20bc08f80b91072 0x2ec01d81d71256 0x1fc701899c829b) (w 0x265c0a680fb120a 0x3120a6c1d70172 0x3ec482807f13d2 0x53e0eb899701fa))) (q (q (w 0x2fec4cf87170179 0x5440a98487068e 0x5340a78191031a 0x1e7c4cb80bb0076) (w 0x47c05c88391326 0x2ee0eb892b105e 0x1ba416282190fe1 0x8dc3ae83b50f0a)) (q (w 0xf8c1ef8331050a 0x3724026899f14da 0x1fc05b890505fa 0x1eb40c8818d090e) (w 0x1d3c07b89eb0f2a 0x6ac74281390ea6 0x240c4ca8103005a 0xdcc4a280b30f3e)))))) (q (q (q (q (q (w 0x20e446e81d702fa 0x2ec044811f0172 0x90435583b48167 0xf8c1ef86d3050a) (w 0x201c40087b713d6 0x267c02685d3108a 0xbf46e48535068e 0x2dc482815302a2)) (q (w 0x6342c7848700fe 0x1e7c48189950322 0x264c0eb817d06e6 0x47c05c88391256) (w 0x20ca059c0b30176 0xae451440b78952 0x2dc2ea88071a2e 0x265401d80a9125a))) (q (q (w 0x1e7c4cb896f1206 0x19c1c640b78112 0x163c02680b7145e 0x3ec482807f0326) (w 0x24dc05980fd01ee 0x2e441c88dd0176 0x47c0eb892b1326 0x2de28881008167)) (q (w 0x1c3a05cc0b31139 0x1cc43ff40bb9042 0x4060b08ea8817b 0x2e20a6c04d14d5) (w 0x3a405cc8bd069a 0x53e4a2879f13c2 0x1ae46168a030dc1 0x7be2d283f907ea)))) (q (q (q (w 0x24c20fdc0f105f1 0x1e9452884878ad6 0x170e02687308a23 0x177438286b914ad) (w 0x7642db85e08ea7 0x1e160d488dc8ebb 0x1aee10386bb1b15 0x1c0a3c2c15d0f09)) (q (w 0x30923c8c3b9177a 0x76441147f18482 0x20761928ebe9003 0x208e747886f1e25) (w 0xf841f183b30171 0x311a05cc9450f3e 0x22741a685491236 0x16542cc88bd0166))) (q (q (w 0x25144b78903132a 0x1c144f18182905f 0x3c0477f41838d72 0x2f141ef80b3117a) (w 0x60c4cf8a6d197a 0xaf415d882f1342 0x1e7c4b78903132a 0x264c4cb88d1125a)) (q (w 0x14d42c7899d09aa 0x26840c1899e8167 0x2514059814f1442 0x234439887ff0f5a) (w 0x14d44fd858f132e 0x267426a899313fa 0x2ce74b84a90f3e 0x266c7a6872d10b9))))) (q (q (q (q (w 0x2b743388736829f 0x81c14e88f08307 0x194432182590306 0x26644cd85eb023e) (w 0x19d438788210cee 0x2e443c4183933a 0x1a6415c8a6b012a 0x19e44c089a10306)) (q (w 0x19dc4cc814f0c36 0x1cc43d68945125a 0x2e674b899d0cea 0x96443c87911409) (w 0x1a3c53582ab012a 0x86433c89810572 0x16220c1c6771332 0x264a155c79f0f0a))) (q (q (w 0xaac2c785a113f6 0x19042258497091e 0x2e40c186990ca2 0x19e44c0879f023e) (w 0x8644cd8a010bd6 0x19dc4cc814f0c36 0x281c3bf8945125a 0x19d438788210ec6)) (q (w 0x2c4a05cce97133a 0x2e40598879012a 0x260410c87630efe 0x251433b86791332) (w 0x13474b892d133a 0x6ac08a8dfc812b 0x218c1c740b38352 0x234434c40b98722)))) (q (q (q (w 0x53e7a982b0823f 0x2b9a0c1c46708a1 0xe0402a801b04be 0x28343998bb50352) (w 0x1f12155cbab0f42 0x6a2247c5370a76 0x16644fd46719c4a 0x32bc506468f8e26)) (q (w 0x1e5a3c8c4090f0b 0x1344fe482f8fe6 0xa141858ae69067 0x34409e823f0032) (w 0x660d5813f07c6 0x271a068c6ab10b5 0x155c0f9413d8bd6 0x7ce5b78be0827f))) (q (q (w 0x202211fc1b510bd 0x8ac6018cf702f2 0xc2c13982328617 0x1272119c22b1806) (w 0x894119830b8772 0x3cfc18b833e8467 0xc5e11289bb1bde 0xcfc16d8a0f1455)) (q (w 0x1edc1ef83471073 0xe6442e8763159a 0x23240da88e8908b 0x13434088451093) (w 0x8cc11683170776 0x8b41158c02845b 0x5b40b88808845b 0x8ac27e822c8467)))))))) (q (q (q (q (q (w 0x221218bc343045b 0xae40df82b7014a 0x1eb402683dd07be 0x13f61cc83470e62) (w 0x9cc116804d11d2 0x5e46014845862e 0x2116422885b8012 0x386442e8acd1455)) (q (w 0x218e15c80e890bf 0xf7a43cc46b1885 0x2d5c1cc83bf1f1a 0xbbc4dd8def1982) (w 0xd1c42282f51012 0x28ac39887ad062e 0x1a14026885d159a 0x6a244ec2db0d02))) (q (q (w 0x2a444288e9037e 0x217c0ae82b70112 0x227413683bd0726 0x21743998acd1456) (w 0x8b43428681141a 0xbd440482ef05b6 0x23a244ec04d108a 0x2a41c988851f4e)) (q (w 0xae41ef82b70732 0x1ccc343898d01d2 0x22f63b187b7141a 0x13445e81bb11d1) (w 0x9b41b488a9068e 0xc5c44e83671e7e 0x211417a880905de 0xd9479f4317845a)))) (q (q (q (w 0xc5c1a2484586c2 0x641ef422d845a 0x1d0c39987ad0033 0x28343988bb500a6) (w 0x25ec47481bb157a 0xc5e02689b91232 0x267415b827303e1 0x6ec55e85450112)) (q (w 0xd1c08188e9062e 0x93c1168335066e 0x3cfc45489d3009a 0x9cc6b9489d908a) (w 0x26742a28316917b 0x227445e8d7303e2 0xcdc1a3810313a6 0x2114454822d066a))) (q (q (w 0xd8c1b38f3e83e3 0x20dc1ef41f183e2 0x23a41cc815d0376 0xd1c081838f072e) (w 0x7c4136822d066a 0xc5e1b488a9009a 0x2d9409384fd1011 0x381c18b88e9009a)) (q (w 0xcd40f8826d071e 0xcf40f8c22d066e 0x1340da8bb4862f 0x8cc19bc8c911d2) (w 0xe5c0ae83170456 0x343a115c22d0206 0x2af456882b90112 0xefc46481b510ae))))) (q (q (q (q (w 0x2b343538a2b09be 0x8b408188e910ba 0x271c2f586870732 0x1a140268681139a) (w 0x8ce115838705b6 0xe4c0ae8c61066d 0xadc026885e862f 0x1a0418b8d11005a)) (q (w 0xb6c17783390d0a 0x8b40818233071e 0xe2c0978c7c8467 0xad419e82f51a22) (w 0x8cc13a82730d0e 0x1832119c1f1045a 0x1e44396853516ea 0xad620485eb10ba))) (q (q (w 0x1a1c342898d138e 0x8cc0f8822d0206 0x13f649786e4866f 0x202219bc3371399) (w 0x267241bc12d025e 0x1341168837066e 0x1345d543378d02 0x1a8c44ecaef10bf)) (q (w 0x1a044e685eb117b 0xcf416d8903938e 0x2af2495c1f10d52 0x2214474804d037e) (w 0x94415b8089014a 0x40c342892b0dbe 0x8cc19b8273045a 0x6d41b7423383e2)))) (q (q (q (w 0xa54464804d056e 0xe1c1198def1c0a 0x9cc11681031376 0x7c419e88e9066e) (w 0x7c4139831683e3 0x7c619b822d0206 0xce419b82730455 0x27820f8c1f1045a)) (q (w 0x2ec323422b836a 0x8b61a789688177 0x1cba119c04d01d1 0xc5e74c87a5090e) (w 0xcde50381ab11d1 0x3242397ca410751 0x6a2495cb0714ba 0xd241a5839d1d8e))) (q (q (w 0x3a442b8a07022a 0x24b60268763157a 0x3aa41bf839b0e49 0x3a3476a492f833e) (w 0x2b944978bb50f72 0x27c02687630e6a 0x24b41ce834b0132 0x1cc43d683e107c6)) (w 0x11dc303492d809a 0x5dc4598ad08c0f 0x92f801e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(12,239478555724340992991440336948495579431605964978176010),(18,515043509127709532471063355532),(21,109412682498185),(27,76472675234545006165819424),(31,6752269527285920596103),(35,4888595568657767060404891605606545),(36,74961887142613322904313953),(38,129),(39,435805674616520401644369838214),(53,76473229078266168074403995),(60,9335137994166656237728),(65,9334975841487306236045),(71,12322888955985366491143),(74,14362787926),(89,8296213649545309759541139105619982),(91,995394484165582994),(92,8633923006042299809964),(93,576519582752784426),(94,2891904),(95,544756790596415182150296567953),(104,576529479901216860),(111,534854176828936409132123234440),(112,134700644655253),(115,8154411254464099434638),(116,70372502667296),(118,15368724513),(119,2028456387020017684960776139390982),(122,1139534415279661201),(124,64383048328715367900954771),(128,963137299869344482792659181591),(134,16980418785),(143,72846488539944670788452497),(144,74962256289190918019350625),(152,623997044287575777869322453192),(154,117659959230615),(155,1139539913509281979),(158,131956831248483),(159,76473708734155477493686487),(162,123709890896079),(166,463901001410535438),(167,91282754872004453815599118),(189,117659959230487),(191,212523165492200682788326650029407069528578917757329434),(192,1504317179809054734),(193,1486232412488294410),(196,16173875230),(197,72845344589573134576918664),(208,139103322177696),(209,68917073743778261652635808),(210,11437526317883374059567),(211,1288047087694594070),(212,1288047087694594062),(213,1288047087694561294),(214,1288046537603203086),(217,123155772473377),(229,1139543210903052318),(232,123155504037921),(233,10201341985),(234,4564077006535383658608659358941318),(241,1085497268139065425),(242,9187505493132019622091),(247,76473745650163271847239864),(248,131953946189999),(249,9187505493131885412552),(250,1917155),(252,14905419600110310195234),(253,116010692018355),(254,95117554827398),(255,1049465170840576134),(262,2373289537630070031098943830769682),(271,10846928735012546469894),(272,10847144907794660253702),(273,10847144912192706764806),(277,68722698215453),(278,1116994966062047287),(280,1425454),(281,3758489632),(287,11806492700365767827485),(292,69520097640890996886749318),(293,131951596871737),(294,1080992019110232231),(297,66496823744058005826723980),(307,13355924648406880313355),(308,10994736874783114616842),(309,10994736881380184383498),(316,1396182408629755942),(317,1053937981860438154),(321,1414190210337841178),(323,136351656902713),(341,11693206324639258850398830625206598190873434079250),(346,616549754874670074502262153238),(361,10551749296938616569873),(363,131953275027600),(364,936862535705477262),(366,174245343079359018887799839951105105870879),(370,11437247068317056942099),(374,11289668611578937106450),(379,102266796671155),(380,100067639189650),(381,102266662445202),(387,1058448728716075162),(389,1139542659805175976),(395,8412728721337906045073),(397,76473708756678421285118124),(399,93700606493217123155779634),(400,1819518574713471015),(411,1950190582194421774),(416,6125867125761287662362824324538382),(424,122406174417886809864421391),(431,614054529363309102598229131288),(439,644085117605896214),(440,918831641232777354),(454,56826413423925238221193362),(468,11585118260681968443421),(474,2515266397298923014271456770277404),(487,14508844018487257410486286),(489,53330340937759),(491,17594266599438),(492,14362820694),(493,24181431311140196295327758),(504,14794739153262386675778),(520,12027664488512367419398),(521,990907380635639962),(527,515044717463179285298995609736),(528,119310837670039),(531,8117513218724842430486),(539,8412710711340798935190),(541,38689205287875036433350678),(547,1049431081818857606),(552,1486230763086635018),(553,1486246156249423882),(558,117661637238923),(569,1116992771535577142),(575,1026935627563204762),(579,123708548259985),(583,123314123386405015691821122),(586,626468388938756412872705859722),(588,42041460300844690331594608128813162510),(589,1504246261309063182),(590,9335133469124001693864),(591,1504245711217672206),(605,1026937277300465809),(607,117661301694603),(615,70372771168288),(620,626472924403049029917168238768),(621,4026990624),(622,1080987070167130256),(627,1522263958689046546),(633,990911229395681426),(638,1135044010865787060),(646,8301994203254759858316),(647,9298262516566905512115),(648,1139536065151049873),(650,1139547611097038878),(654,1540279456911474758),(655,1540279456911474710),(656,1540279456911376406),(657,1540278906820018198),(665,69521167673662056447795350),(676,123314123386405014953541657),(678,1892398),(680,8154397743114857177230),(698,1117015867454570648),(699,9335174030109896532046),(700,9150404814659709632569),(709,1139539913106366621),(728,1134992876326101017),(732,1139536064882999453),(734,9298167931629888307354),(735,9335137994166656245969),(736,555396320233986056471815483610283811291146),(737,413),(738,38689574294818503111663663),(739,120960708993171),(740,75264192533107112520679456),(743,13318999609771288756258),(744,123615100291544634567647238),(745,12987084341976316444704),(746,12987084341976316379168),(747,12987084341976047943712),(748,10551929466763308425241),(749,1139547611097399374),(758,136355885244595),(759,1884387),(760,1139547061341356205),(766,1441220604195176496),(771,7564079388915934544008),(773,136904567079064),(784,1621353597059530792),(785,1621361843598065704),(786,70376529608754),(791,6369256027706776000641441565368346),(793,972895731106586825),(794,1080992019110232232),(795,1013431426556256402),(796,1053963273178300555),(805,55616380669045303061651592),(811,129207381745803),(812,32947139636544433371283490),(813,1639378441399271468),(814,123323642009937538569273382),(817,1121523865061089449),(822,1135039063399416012),(823,1080994218401956012),(824,576478346570055694),(825,1135039063399309484),(837,8892321554757332877516),(838,12987503193784427610144),(839,563003285104230429),(842,64639512227612888347525847018241212431),(856,1139539913106481325),(859,112443752373287389384572978),(861,9335174029561348718773),(863,134704738697353),(864,136355885252788),(865,1135041810701648007),(876,13208337187768711700553),(877,13355929156955920621615),(885,18582440459704435528984244091014191852229916998587746464948296),(887,116010826260627),(888,1053957225595887754),(895,1974318),(900,76473708738656327737770163),(902,954879131560116373),(903,3473536),(910,14351864145614343323654),(911,75264524628598619060306077),(912,14499438098204019736582),(913,14647012050793696149510),(914,14315123789751604543522),(915,14942159955973048975366),(916,15089733908562725388294),(917,15089887040847405711394),(918,3449191),(919,10588994080701652656157),(920,3383424),(921,3514655),(922,3547451),(923,130306893594829),(924,3514641),(925,118477903405421912725274630),(927,11142099159290017587238),(928,12618117929806504124441),(929,3514649),(930,163425615864559321056148537350),(931,3318043),(932,3350811),(933,3416349),(934,3514653),(935,3383583),(937,626472923923402158253572481212),(939,1121530462063755417),(940,136904567431383),(941,14499591230488700059682),(942,1139534415279661209),(943,14794739135668052885538),(944,14499591248083033849922),(945,3539072),(946,70376529477682),(947,3186983),(950,3350823),(951,3186987),(954,38687840053155602192662542),(955,1288077324264357913),(956,1932092074401251350),(957,4722830383870988599310),(958,1139531665762640045),(959,3547439),(961,247603725700719154157431570448),(962,576509136654090262),(963,3186995),(964,3219763),(967,3350835),(968,4722830402015615115286),(969,1085491220019650705),(970,3449143),(971,428),(972,927827290380050463),(973,3547447),(974,1000363755031125274863698772038),(975,14362001441),(976,3416379),(977,118761685377159),(978,1026944424863801489),(979,1117005969499996217),(980,108202661326189092844003375),(981,7932924198948072251536),(983,10470162465),(984,123159127375905),(985,131955624083656),(987,3547457),(988,576491542320398358),(989,16617236416925606785221221818539524102),(990,128657893703713),(991,14647165200672710262850),(992,3187015),(993,14942313105852063088706),(994,15052993570294320398402),(995,3219787),(998,3285329),(1001,12359895043470191624224),(1002,199018785882147),(1003,1121523315305275561),(1004,3514703),(1005,10551893420373029634070),(1006,10469777441),(1008,3318099),(1009,10470228001),(1011,316950433453469273119013470239),(1012,136354475212833),(1013,13651644583309495123998),(1014,4026925088),(1015,3449175),(1016,259998239548003133278443110434),(1017,3514711),(1018,86446091957475162175307802),(1019,307039356319737415769300418588),(1022,80273610948638),(1024,1085492869622636697),(1025,3514721),(1026,1035908187906162790),(1028,131951194357894),(1029,316941969902739716659048824849),(1030,10551893412126692425745),(1031,3416427),(1032,62870636662092568835793031),(1037,1121528812863414441),(1038,7302553858654304744000000899833896),(1039,68009641239055374371422353),(1040,3481963),(1041,9298280541963484070068),(1044,517250467903347457704092858406200857395266),(1046,702641815480746012),(1047,343),(1048,76472970819353783857504465),(1049,53332220182560),(1050,76473192180279369501622476),(1051,1080982120351064202),(1052,7505115547675101177552360334221462),(1056,9298276004824792498293),(1058,1080965627676819609),(1059,1053922586415644778),(1060,16107405345),(1061,10551929453568162258970),(1062,616564265785070719723181252782),(1064,68727597662268),(1065,1026919683100868776),(1067,70372771102752),(1068,1121514516997619865),(1069,846779546565206155),(1070,3440768),(1071,416),(1072,2454431560583041301546289728946210),(1073,97315369451552),(1078,1035943925054292115),(1079,138554908549300),(1084,37480722136060135406370850),(1096,684627416971264024),(1102,371),(1113,1053958323832209555),(1114,1139547609687875765),(1118,7785431090),(1128,1085492868750647441),(1129,11585037196439035723823),(1143,11806479189566281744401),(1144,846779546498138282),(1146,819735405792378934),(1148,837749804301860922),(1150,139103993176251),(1152,9187577558973267247304),(1153,1080990366151114802),(1154,963869287847886934),(1156,1008886590141939808),(1158,9335151511563212128465),(1159,7822338331537795268742),(1161,9335151511563212128460),(1163,8296213655892576140887563882840074),(1165,15089999657227509891106),(1167,65288746528717261354746001),(1169,1135006073687965820),(1170,76473192009122789901680778),(1171,203421664575586),(1173,38690238179429729010188310),(1174,2028436574840827119644608366379039),(1175,1053955575053140115),(1177,1117024664621359281),(1178,9187505493132019638479),(1181,8412683683695116361863),(1182,111611974123661),(1197,8265105217604838694970),(1260,196819561537603),(1261,125359158403281),(1263,16107307041),(1266,15033663521),(1267,927825091356794911),(1269,3449209),(1270,3088705),(1271,1026940026482163865),(1272,8377647825138995449960361045000223),(1273,1585320401054597151),(1274,10589007612394074669088),(1275,65289927079803932852248712),(1276,576527280542253112),(1277,576514084792041504),(1278,576514084523606048),(1279,3481959),(1280,576519583088295974),(1283,3547423),(1284,11142297321521979711530),(1285,103366643761179),(1286,3506304),(1288,131951864815675),(1289,108205613165563492789141574),(1290,103366643826845),(1291,1080956830509482038),(1292,11142315338119512449038),(1293,972895730502393991),(1294,15033565217),(1295,1396182408629731366),(1296,66524144861216),(1297,109962371203209),(1298,118211527385238),(1299,14508844018487257410519054),(1301,111834936590391012962910258),(1302,1121523864993988761),(1303,963850593868234838),(1305,2892097),(1306,3481935),(1307,1085491219751575712),(1311,52895891710510119625957409),(1312,2580767),(1315,8412728725739375567055),(1316,69521019991610430659412102),(1317,1026944424931369167),(1318,9335079445721628926112),(1319,139104060145821),(1320,1139536065151606984),(1321,139102114128026),(1322,3481903),(1323,1026944424327389391),(1324,9335079445721964552407),(1325,5132014178744612506526785484234889),(1327,199018786103370),(1329,16980418780),(1332,76171514195249168723312784),(1335,1040432131183337622),(1336,1139547061341659341),(1337,1396148323769171990),(1338,1026944424662892697),(1339,3416445),(1340,1117015865104793657),(1341,1139547061006074068),(1342,14315123807345938333762),(1343,16980418748),(1344,120960171851915),(1345,103366643761291),(1346,103366643785867),(1348,824241204979908742),(1349,139102986346675),(1350,1414163272303042586),(1351,38687840053155601924227086),(1352,139103322128538),(1353,120960373448861),(1355,9335174030110500782264),(1356,10551803340134145040398),(1357,123709018054801),(1358,136354475286558),(1360,103366643630131),(1362,972895730905047175),(1364,120960373612683),(1365,138548934582331),(1366,1085481871217631337),(1367,1134992876326101023),(1368,128649773473822),(1369,1053965465020031072),(1370,72544035498877163103707178),(1371,7563885732483294199948),(1373,1035930179346415643),(1374,576478346570022926),(1375,16711983288),(1376,842274297670213779),(1377,16616688732437931974641507283949928454),(1378,8634067137725466263756),(1379,8486322008206566809616),(1380,11806492698715896414225),(1381,1666416531099705394),(1382,3449203),(1383,6494024117452704669832),(1384,1053957775351300234),(1386,1026938926702100680),(1387,1013428127618302105),(1388,65289669010057027776749704),(1389,576527279736946744),(1393,8633918497494601515146),(1396,2170465435547780508135207559380998),(1397,13872528070708245995576),(1398,138555109056542),(1399,3416435),(1400,8634044613675988443274),(1402,8486497687635838484680),(1403,11142315338119445266446),(1404,576491541783379985),(1405,455612715245090992391564951686),(1406,1117021357562339383),(1407,1080990366620311591),(1408,1666400589724663858),(1409,120960037904523),(1410,13651730146204387655762),(1411,1396148323836420118),(1413,138554573062273),(1414,9150639005139001606187),(1415,79167052038173),(1416,13208332681418425950255),(1418,1135043459364593742),(1419,11806461172968749006865),(1420,120960373448851),(1421,16616688715104353277841031299877453839),(1422,842258351797813276),(1423,1139544862318485724),(1425,139103523545288),(1426,1139536064144818376),(1427,118211057508499),(1428,136355885293748),(1429,1085491220019675281),(1430,115462613713035),(1431,139104060407989),(1432,123708816728209),(1434,134704537428114),(1436,4722848401019082522671),(1437,1080977169931051089),(1439,1085491220020134095),(1440,129206710821018),(1441,131951059410991),(1442,131953073455153),(1443,131956428996641),(1444,123157516566561),(1445,8486470663288824971398),(1446,1013428127551529110),(1447,1026942225639637192),(1448,936862535503896711),(1449,14094540954),(1450,1103507267595632840),(1452,1026944424662982860),(1453,851282596235452572),(1454,968389382498336903),(1456,1121521666642092236),(1457,100615380688935),(1459,138555176919241),(1460,129758144315562),(1461,1026944424931434711),(1462,1121523865061097589),(1463,125359426871496),(1464,576514084792107040),(1465,1139547610493149365),(1467,68727597629496),(1468,1914056233065988110),(1469,74054823978158554413744268),(1470,8486326530506415587462),(1471,68917073721255861844885649),(1472,1085492869623087313),(1473,1135044010866049236),(1474,123709555318944),(1475,8412728728488221696160),(1476,1085497268139327537),(1477,123709823721632),(1479,123616539322239865447612450),(1480,120960843423946),(1481,10551803340134145040406),(1482,544757697290793403921059741836),(1483,95667175931953),(1484,1121530462131003561),(1485,139103993176218),(1486,8412683683694915035271),(1487,139104597319868),(1489,626472924366146514227314466984),(1490,6715398548333900587023),(1491,8154384215269987958920),(1492,10551929440923711389721),(1493,3408000),(1494,4722848400468722704410),(1495,1121520016703504534),(1496,139104597278893),(1497,1053963273178300620),(1498,576478346570055702),(1499,1441220603993653277),(1500,8855450584058294812829),(1501,916185040805901156987932467227),(1503,1504253408134668358),(1504,1116992773615460380),(1505,61057026490673648194666635),(1506,12987052816778052313120),(1507,70376529608786),(1508,100954161410918086504693774),(1509,4722929486155286315037),(1510,53330273763357),(1512,14765604891),(1513,576493741612089370),(1514,68723436552224),(1515,68723436568618),(1516,53330005327897),(1517,123709823778849),(1518,8486475169637500305608),(1519,616567892894588977933727752392),(1520,1121520017039089872),(1521,8486331036855090659496),(1522,8892393620597372199057),(1523,6490886100053677720783442755944480),(1524,130307229155533),(1525,118211594018951),(1527,824256049930616982),(1528,544988887132012576),(1529,128106997809320),(1530,1121528813467697368),(1531,65289410679054060817121425),(1532,891425031574011810672575840326),(1533,1121521666105114777),(1534,842273197286178962),(1535,115462278439051),(1536,11437373169657520209951),(1537,6936818045462168944774),(1538,10551929440373620023313),(1540,544988887400448032),(1541,576519583088328746),(1543,9150404786064890003486),(1544,576487143736950822),(1545,139102583742621),(1546,1139544860908806301),(1547,100953275899579284265820174),(1548,576493741612023834),(1549,203426094538802),(1550,203426093613138),(1551,76473745654669618575777965),(1552,945868634374758579),(1555,118761685434439),(1556,465561775366858298187848461682597985271839),(1558,626472924366164552817562976456),(1560,10552235715936553009183),(1561,576493741612130330),(1562,940909693458729988909940834361),(1563,1135043461646057528),(1564,14462706768234112671750),(1565,9298280537015480721624),(1566,931039717589282765552942252104),(1567,86441406101644783734988825),(1569,37480722140563735033741346),(1570,1139547061006074073),(1572,14942785992609566883906),(1573,1121521666105204940),(1575,4722722293080878473238),(1576,510087516992149391105417535510),(1578,1630361895557636173),(1579,130305953980587),(1580,1378133375638200343),(1581,13652112894997371207764),(1582,1441220604195110944),(1583,1026931779137937547),(1585,1058449279075721355),(1586,120960642089162),(1587,188030850195478),(1588,8892357587952868163744),(1589,10551893420373096783894),(1590,8634040113378721489070),(1591,8892357587952868188320),(1593,14765211723),(1594,125359158263965),(1595,15906521293),(1596,2150183021712667094620374800023562),(1598,8634040110076361064586),(1600,1139544862318362829),(1602,837770147146154130),(1603,1121523315238314134),(1604,1639378441399263276),(1605,1121530462130856089),(1606,1540278906014392339),(1607,1135044011470029001),(1608,11806492736649853075488),(1609,9187518998431128805529),(1610,1139547610761617589),(1611,53199119357155448965939336),(1612,1139544862318100653),(1613,123709421117645),(1614,9335174029561080512725),(1615,120960642048205),(1616,1441220608355901472),(1617,8296213655892576140887563882962958),(1618,1026931779137937562),(1619,1666400588180938805),(1620,76473708734157127096631496),(1621,13208413748962376736809),(1622,10551929453568162258958),(1625,1117015867454570701),(1626,1338782651207984607975840436797446),(1627,203421664428114),(1629,1139547061341618381),(1630,1117015867252736089),(1632,76473708756678421285077164),(1634,1121515066753458342),(1635,76473745672686219262918870),(1637,1121520014622720153),(1638,9335174022963675136160),(1641,14020966716625668972576),(1642,14315123789751940145186),(1644,1026944424931295389),(1645,86441406191729420733243409),(1646,11806492700365566509081),(1647,14905419600110645796898),(1648,102816485294234),(1649,8412728721337704718481),(1651,1666400589724794962),(1652,139100771664029),(1654,14765605011),(1655,63476206430597398605807754),(1656,76472675500278829288685715),(1657,68915671624569631903293579),(1658,70427603630808318149271692),(1659,103366643761299),(1660,544755278406032920444406988938),(1661,1695774),(1663,7933036814230610911367),(1664,1139536064144801946),(1665,12618036865013211848726),(1666,1666395640378646583),(1667,8523422700980447428758),(1668,15034081376),(1669,1135011021960085660),(1670,1135011021960126620),(1671,56524034368044643432644747),(1672,98416425255046),(1673,114852675792886373519163437),(1674,8486470661088258187398),(1675,71947061667895795938931637699494535182),(1676,842273197621723275),(1677,1040432681274695830),(1678,1396148323836420134),(1679,9335169519364047372441),(1680,968391031765778567),(1681,684613670324084766),(1682,2089335797133173826439968242941962),(1685,76171514199763214986354904),(1686,29922832695026112912244742),(1687,128107534688406),(1688,16443482301),(1689,69520097640890996886749327),(1691,139101778190490),(1692,117661301424274),(1694,8486511180284925698087),(1695,1121523865128444088),(1696,8412728726289198473376),(1697,1139531665762648237),(1699,76473745596118427319787680),(1700,117658080133195),(1701,1035947225669755014),(1702,963849490866233359),(1703,113259361722383),(1704,134704335896755),(1705,12322888959833724805134),(1706,995407130697097386),(1707,12617969311018801094687),(1708,108816532386240517144068136),(1709,129207717437594),(1710,927843788289327131),(1711,131953878859803),(1712,8264843959344266731547),(1714,10551893412126692392977),(1716,1080994218401956011),(1717,837768498281513018),(1718,842269349062525062),(1719,98967590600734),(1720,1139547061005811892),(1722,9334894774494990540970),(1723,127558852591782),(1724,657601420891791393),(1725,569517405434975541838115930262),(1726,6863013050369096958087),(1728,66496823744058005491163275),(1729,24830951459),(1730,12322785372643577421855),(1731,7600878270131204579382),(1732,1035927977034801206),(1733,9335151511563211866284),(1734,123709823385689),(1735,4036603678768488501333539082732380446903304226),(1737,1026944424327389329),(1738,1139540463399272636),(1739,9187577558973266985127),(1740,623997044287575754777094971572),(1741,120959836332171),(1742,129207381500043),(1743,7302553858654304753029742290657352),(1744,1085466478122246174),(1745,65289410570967669760229521),(1746,1012654900665982928595003195398),(1747,53332488683545),(1748,8597218685024632193230),(1749,8892357587952868196564),(1751,837770698043064486),(1752,626471413208890032881357258924),(1753,117657945956491),(1754,411078048925822023393198867443441444667426),(1755,1085491218744606873),(1756,1085491219280551951),(1757,1121522216330772632),(1758,14094123101),(1759,918845935957803149),(1760,1026944420837302426),(1761,8412728725739174199456),(1763,927841582420713487),(1765,102265051635847),(1766,69521167655635012883234963),(1767,1612347497450889254),(1768,69520097645399546329940136),(1769,9298194954321929101383),(1770,103916131229846),(1771,75264635363083714307678375),(1772,14094123083),(1773,1040433780853498025),(1776,1121523314298642585),(1777,1072111387911986396603986739214),(1778,1612416766884765734),(1779,968375087236792473),(1780,1139543211641249949),(1781,8892393620598513311920),(1782,138555109974133),(1784,138554908500148),(1785,138554572218485),(1786,9187505493132220956876),(1787,75264044999739154078752971),(1788,75264487744112170787610774),(1790,123615100178952994481725446),(1791,1012654900665982928595003260938),(1792,120959836577949),(1794,68915671624569631903293594),(1796,68915671629080378624761991),(1797,37887480728195765903539943364824760456),(1798,1139547609755197624),(1799,101167351849095),(1800,136903225057464),(1801,9187491977930661314694),(1802,9298262511619103187123),(1803,968374535332282392),(1805,968375087236792467),(1806,10335526995),(1807,69823878640316744065187990),(1808,1035941169831927838),(1809,76472970648196653763477643),(1811,576477796478664718),(1813,1026919682631098536),(1814,927840490828922958),(1815,8486430115490425069607),(1816,837770698042949779),(1819,8412557571358597644445),(1821,963853886832238615),(1822,8633913996085943459883),(1824,9187577552375257735339),(1825,106390195037559124419411993),(1826,963870386016215063),(1827,1139547609688113333),(1828,810742502202146832),(1829,1035926881885814886),(1830,1139543208419590174),(1831,9150620988537844391975),(1832,100949106358957323512569887),(1833,11437373169657520111647),(1834,3367548648892260790728930442054176270729756678),(1835,11806492700915456532505),(1836,1117021358502240355),(1838,8265069139324829949967),(1840,837770698043023529),(1841,16711983320),(1843,96723363782084074471358512),(1844,1080965627274182828),(1847,122408351372412926619615298),(1849,123315045737123898500644930),(1850,828762947891437703),(1851,1040432681274515591),(1852,9298001285247925452954),(1853,7896156809390994923666),(1856,10847144907794660253719),(1860,1914089222441812010),(1861,129207381909651),(1862,117570471193471488694116358),(1864,1121530462734844057),(1865,1139513521673158810),(1866,59485386955573298366970991795922845730),(1869,8412728728487953268889),(1870,1026944420635943057),(1872,131953878032435),(1873,2028404384168196360188290884845583),(1874,20771215915288153484462606280588328994),(1875,9187451443888774381714),(1876,117570471175457090184601610),(1877,8412728726838752960665),(1879,10884029392041627942946),(1880,9187527987488173162550),(1883,9187564041576979857568),(1884,1747464832456163372),(1887,108816532174561988472799270),(1888,6288294709540321106910483858055195),(1889,245128752427198072621331791882),(1891,16616688732437931716369072554770653190),(1892,75264524628598617919791264),(1893,9187505493131415257245),(1895,9187505493132220924064),(1896,11806492734449621663761),(1899,1602473784304346536324238242103311),(1900,1121515067961442473),(1901,5132066196407472442726687203328169),(1902,614061784394123961498654203919),(1903,75264635291046463315312792),(1906,86441406191725022686732313),(1907,1139547609419391129),(1908,9187528012779088347305),(1909,1139543211641512124),(1911,8892357563211104788625),(1912,66498557859614067449282694),(1913,1139543211641364653),(1914,1116992772810154000),(1915,139102315061402),(1916,100067572031634),(1917,134702188167317),(1918,138554572505149),(1919,123314123386407213708361757),(1922,136904768684089),(1925,132504976441422),(1927,1693423836756484184),(1932,76472675437228434505547921),(1933,96723363809133164656787488),(1934,2535548817784198423396314847182882),(1935,606655908033303576105819775112),(1936,8707655931444491026493),(1938,7859033637662647066764),(1939,55617266144289887205113992),(1940,76472675473257231524511897),(1941,126450683093025),(1942,65288783476248604570755222),(1943,16949685320931284633034605010952142854),(1945,623997043402050974995499638963),(1946,6752197464743073595422),(1947,13208332681419566997542),(1951,131953476337832),(1953,72538648572195291275821096),(1954,5111711970866114490478215791067284),(1957,1026919682966642856),(1958,13208350699117684908079),(1959,777502516148493539412450148399),(1961,1080992565912002603),(1962,927843781712404495),(1963,1053939631262097546),(1964,1080990360245231687),(1967,708163969013839111175342243872),(1968,1135039057962475613),(1969,343046002946017638736012063498856568250518),(1970,465519862336850895076083253388),(1971,76472970774313388866068634),(1972,9298212957725321977899),(1974,950361788238839958),(1978,1035937327380496551),(1979,1085497266528452713),(1980,7637866378407462453382),(1981,968389930845110451),(1982,1080981568514433113),(1983,7896044216647773003834),(1984,7895891089862395895824),(1986,9150269686874108518416),(1987,13355924640160543039530),(1988,139103322177744),(1991,7896053243094253125766),(1992,55617339931263982684405895),(1994,139103322112160),(1995,842273747645841542),(1998,123709554950301),(2001,2028434101983653380217992707850250),(2004,11584825526706189361181),(2005,15975362285431414972430),(2006,1080987063992131671),(2007,1117024664017354841),(2008,9150593984536695742522),(2010,968376736571383955),(2013,16106922017),(2014,69521167570066619963170950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2501441 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x135a498c1d71b45 0xefc52744d79772 0x16dc0ec85e2926f 0x5542228b4e928b) (w 0x5b40c6499382a2 0x15942b58ca8932b 0x2fe06080be8acb 0x2da2060c0a3093d)) (q (w 0x149c098456b88b2 0x15647488132932f 0x342c3188ca4933f 0xcd41778c0309fa) (w 0x8040328069005a 0x110c79949a1840a 0xbbc27e863507ea 0x1a1433d833513bb))) (q (q (w 0x17ac31249a19342 0xcde19b87628c4b 0x2bbc3f549e19a9e 0x1fae026885f176a) (w 0x237447282b511cd 0x13462782b5809a 0x227c0dd88de93c7 0x2acc4d349e983a6)) (q (w 0x28162878ede9407 0x283e46f8c4f1305 0x37c427885010dc1 0x22bc29f8bca9453) (w 0x2ed444688dd11da 0x2a4c4f481031616 0xbbc514858702ba 0x49c0978a0505ea)))) (q (q (q (w 0x236a29fc3351f2e 0x19d44f1804d176a 0x57429f86790cee 0xbd45028a290b0e) (w 0x27a4097810305de 0x14fe19a8f97024e 0x2ed415ac2b511b5 0x31f402689e382ba)) (q (w 0x281633c86770cea 0x174c7ab80cb1f01 0x3b7c37e8d550942 0x2442c3858d0b1e) (w 0x2ed455e880302ba 0x1a240f784f1141a 0x7840268abf0542 0x19243804a319826))) (q (q (w 0x19262c38589166a 0x13c41c9864d0b19 0x19247068edf0dfa 0x1be42bf8b688c93) (w 0x331c382457f9dbe 0xe1c1c5857f0e0e 0x1cdc383457f8c92 0x31f45918387185a)) (q (w 0x7d430c86830c4e 0x192451888e88c93 0x27a429f8a050afe 0xce408182f5157e) (w 0x4bc09383351c1e 0x14fe7cb8035004e 0x1fbc5b88e1d0a3d 0x34244c1457f90ba))))) (q (q (q (q (w 0x40c02681bb189e 0x14fc093889f11be 0x278c63e453f9f2e 0xbd44f486870d0a) (w 0x13409781270206 0x3e5c29f82310d02 0x76c767453f866a 0x23a2324ccd91662)) (q (w 0x57432487e3176a 0x189c34282d70726 0x344ee8f4b052a 0x2afc093810304a2) (w 0x14fc27e8f97009a 0x1f8a16bc2ef066a 0x36fa37cc1af1d96 0x129c10081db08fa))) (q (q (w 0x13144ee80c70196 0x2444c688850d06 0x22a40dd8abd189e 0x383c08181f11272) (w 0xd40138127066a 0x24e67cb804d0a7e 0x278e063829104f5 0xb5e47482d71271)) (q (w 0x3272502cd471499 0x37da49aca57126a 0x1a2449a84a70b42 0x1df46164a31957e) (w 0x18a4313800d14a2 0x16cc3be4a399aee 0x2ed41598a0a8efb 0x333436a81af04ae)))) (q (q (q (w 0x362c383848117d2 0x2b42505c77d0b66 0x1df44298a0b070e 0x282e02683f909e2) (w 0x282c5b08c9d1069 0x28e45188687056a 0x40c17782f505ae 0x9c0978e0f0672)) (q (w 0xcd429f8abf006a 0x38447c442d79f2e 0x2afc5b08c9d07fe 0x11f45f381de9417) (w 0x2da43f18477170e 0xe641c283bf0f6e 0x16cc33087070ec6 0x13455f8a0b07f2))) (q (q (w 0x277412889388b67 0x9c33e85b309fa 0xb5c17783351c1e 0x23a47cb81270a7e) (w 0x2ed40ae8c7c85af 0x19e434886f9009a 0xbbc17a84fd157e 0xcd409781270206)) (q (w 0x14fc16b86751f2e 0x1a6416881de8b67 0x1c1c36a8853077e 0x1994640877d199a) (w 0x15a45b085bf14a2 0xad20efcabf152e 0x77c41185b30cf2 0x4bc29f82d70cea)))))) (q (q (q (q (q (w 0x40c1778f97024e 0x31240fc41df866a 0x84c2968c4b080a 0x108c27c86b309be) (w 0x183430782b511b6 0x2ac433c86a30d4e 0x1c3c57789ff0cea 0x19ec026823110be)) (q (w 0x18b4472885304fa 0x208c476861b0c56 0x40c17782db09fa 0xcd455f81df0012) (w 0x84e47088d9119e 0xa7c3f582cf161d 0x2c7402f86a916d2 0x19dc381815d00da))) (q (q (w 0x199c1de826f1c46 0xb6c10985150402 0xcd455f81df0206 0x1f8c2b681d48427) (w 0x1345da81af13ca 0x5c4070829f059e 0x388c381815d00be 0x80433383bd04de)) (q (w 0x3332070cabf0012 0x7560d78a1d1702 0x24444186251101 0x13416881d507ae) (w 0x1994266869883ab 0x11140a586bf0096 0x754118404b84ae 0x142c354804b0596)))) (q (q (q (w 0x214c316881b0dbe 0x40c17782db01c2 0x2afc0ef80090672 0x19d433b8213066a) (w 0x312c5fd81328097 0x33d46a78abc81c3 0x8c4026810303c2 0x36f45b8414b93ca)) (q (w 0x52c0958a29141e 0x40c1c383bb13ca 0x14d4118804d0426 0x214c03e886f133e) (w 0x1a4c34886790c5a 0x2455f867b01c2 0x12c27e82f503be 0xa7a0a5c2ef066a))) (q (q (w 0x1f4349814b0cd2 0x9bc00482f501c2 0x12c27e862d10a6 0x77c1778335157e) (w 0x279434885e680fb 0x40c213414b835e 0x143c679814b009a 0x84c03e86e11be2)) (q (w 0x13f4316885304de 0xcd455f82ef0096 0x2dec70a404b83be 0x3df44d5407d8a1e) (w 0x1bf42938b988297 0x16245ff8e231646 0x2460180691342 0x2c0a0eac1df02f2))))) (q (q (q (q (w 0x1b9436f80e11a62 0x343c14a885304a2 0xbd40bc8c0303aa 0x2afc0ef800905de) (w 0x77c0048133066a 0x77a0eac23105ea 0x2772109c23110b6 0x268434282b704a2)) (q (w 0xce419a82ef09fa 0x95e0ef82730096 0x1b7c0708b351841 0x2417a82510dca) (w 0xe1c71181d50256 0x84c0ef8335157e 0xada14fc23104ae 0x1a0415a829f06de))) (q (q (w 0x84c1df89e50d0a 0x4ac19a83390206 0x77c139804d03aa 0x340214fc23104ae) (w 0x77c1c38e230c62 0x2cd41188257157e 0x1b9417a812b1d22 0xcd40ea829f0ada)) (q (w 0x5e471141d58426 0x84e19a8abf03be 0x1ae4372825501bd 0x6bc3f18e910ada) (w 0xe4c2448d6881bf 0x16dc0b887070326 0xbbc10980df18c6 0xcd40d7804b03be)))) (q (q (q (w 0x38453485e68427 0x33640c9807b00e6 0x3c7a03dc00902e2 0x1ec3f18e910ada) (w 0x6bc55f863104aa 0xa7e28785e084af 0x1ec3f18e910ada 0x13f412b89dd0c4e)) (q (w 0x77c17782f50426 0xcd40d7804b157e 0x4ac0b88f8e80f7 0x2403d89e913ca) (w 0x3b642dc407b83be 0x6340c98f650286 0x35dc3444213957e 0x1c1c36a866104af))) (q (q (w 0x38421085a90e0a 0x1f5c34442b58012 0x2afc177866b10a6 0xcd402581d50542) (w 0x189c0ae87ea8597 0xb2c6b483ff0726 0x1aa403d810305b6 0xad437286e10d72)) (q (w 0x12c55f81d50542 0xcd417a833903be 0x198477488528597 0x1b9438382cb0d62) (w 0xbbc15a86e10d72 0x12c55f81d50542 0xcd417a833903be 0xb5e54181de8597))))))) (q (q (q (q (q (q (w 0xffc5d3804d13c1 0x388c128863104aa 0xb2c16b80670716 0xad437086e50d72) (w 0x77c19c810305ea 0x7541508335157e 0x2ffa03dc07b0096 0x18a434442b58a4e)) (q (w 0x13f402581d50542 0x1ee03d82ef066a 0xbbc03d8a8510a5 0x1ee19a8abf03be) (w 0x77c03d82771505 0xb2e77e83e080f7 0x38423c82b5097d 0x2afc0048d310dc2))) (q (q (w 0x1b847118df0856b 0x161c34480e10fae 0x2afc0048b030cae 0x1ec1c382b505de) (w 0x77c02581d50542 0x1b8203dc2f5066a 0x5c46c041d5933e 0xad60d789e5143a)) (q (w 0x30a16bc0ed1349 0x3814039825504a2 0x6bc4f28a1d02e2 0x2cec4d543398bfe) (w 0x6bc0618a1c86df 0x29c5a188568847 0x754709829e884f 0x954128842303ab)))) (q (q (q (w 0x6bc00482f509fa 0x9bc429806100ce 0xbbc19a8abf03be 0x37e06f89e4853f) (w 0x184429829f0426 0xbbc17a838b04de 0xcd40d78abf03be 0x5c450289e480c3)) (q (w 0x752109c1af0726 0x77c004833505ea 0x6340a186e083ab 0x28740b8807300fa) (w 0x84c0ea89e913ca 0x2afc03d81df00c2 0xce2030c1af066a 0x13f40ea8a1d014e))) (q (q (w 0x1ec0ef833505de 0x1f60308385035e 0x1f41df80df1c45 0xcd455f81df05de) (w 0x388a030c061070e 0x384431884390aa2 0x2ed446f407d957e 0x2afc03e8b2281bf)) (q (w 0x2ac445e407d8dca 0x5e477841d591ca 0xcd403e82138012 0x1f617a81df00f6) (w 0x365214fc5290849 0x115c14f84a70902 0x1a0c03e80e107e6 0x77c03d8abf0012))))) (q (q (q (q (w 0x129a03ec2f5066a 0x115c14f80710906 0x1c600480e107e6 0x1c43708d310425) (w 0xe141c38abf0d06 0xcd40ef807b00fa 0xe64213407185ea 0x19c05683930462)) (q (w 0x12c0ef807100ca 0x186026806100f6 0x3de45ff89970b11 0x2afc004817908ba) (w 0x77c17a89dd0c62 0x1ec177833509fa 0x1ec341804b00c2 0x2403a804e8097))) (q (q (w 0xd9c31684fc80c3 0x1c47b1834280e3 0x12c177885306ce 0x2afc1b48dba80e3) (w 0x1ee28384f080eb 0x40c19f82db17a5 0x13144c383fe80fb 0x69c47440ad89a2)) (q (w 0x15b437240e1940e 0x19dc4a841df86d2 0xa7e5b086e48427 0x374219ac72f1725) (w 0x3e146a643398d06 0x130c7ca43858122 0x1f603e8bb4870f 0x1472025c04b0685)))) (q (q (q (w 0x279c46d438b89be 0x22a45d4899c8847 0x1f8a212ca0711d2 0x1343b1842502ea) (w 0x2b2c605442582ba 0x2b344e689c70bd6 0x19e416d804d10ba 0xe4c12c86830cfe)) (q (w 0x10961b48679084a 0x20d2213c03d018d 0x10e62d08b610ea6 0x35d222bc5a9193d) (w 0x2d646d54479840e 0x120e0f080cc8903 0x19ba240c5a10901 0x9ea23ccd6908f2))) (q (q (w 0x14f42e944899df2 0x12e025833c897f 0xafc4e6811f1105 0xfd42748d00823f) (w 0xe2e204838a89f3 0x49c11383650675 0xffc6258a1a8677 0x89c1b3804a8a1f)) (q (w 0x142c41881a28a53 0x7820d1c5e11f2a 0x142e06480c70076 0x285229fcef713c9) (w 0x49c79a45b3877e 0x2b626580ac8bcf 0x3ef20d8c1b1187d 0x16a465d44cb8016)))))) (q (q (q (q (q (w 0x19a60058d148c4b 0x207a348c7151921 0x1c5c024469383b6 0x121624287368093) (w 0x24ea31ccaa90c71 0x3c24a46bf87e6 0xc5e0ee8316892b 0x18237cc7191da1)) (q (w 0xff427c40618402 0x1c5e7318c3a89f3 0x202a035c45900d5 0xfd457a472f8382) (w 0x1d4e0f48c788e6f 0x1fd23ebc5f70fe1 0x1c5449547eb8f3e 0x15962b685648e2b))) (q (q (w 0x2f2a23cc4790cd9 0xfd4023466d8e26 0x1c4e1f487ba808f 0x135a077c3e901dd) (w 0x13416544d787ea 0x4c673181308597 0x1f9a08fc2b9023d 0x1c6401b471b8e36)) (q (w 0x12665918498806f 0x1eb438cc04d07c1 0x198a3ddc1ab0e9e 0xd9c1a186190842) (w 0x108631482290d06 0x1afa024c6c50091 0x398c720461987ee 0x34638880d08c53)))) (q (q (q (w 0x11a35fc3631745 0x156409f404789a6 0x1f9e0968dcc827f 0x37e226bc3f909ad) (w 0x26dc08f47f18256 0x1a5634a81a8823f 0x1fd63a280531959 0x340a405c34f11a9)) (q (w 0xe9c689481f8232 0x12062748480874f 0x298c63484c90d15 0x1bbc27844c99f2a) (w 0x2a7472188ea8d17 0x2a2c42946ef91be 0x20c67a281909047 0x216e44b835d12d1))) (q (q (w 0x27ea437c24717dd 0x23aa45ec1c1095e 0x8b449f492b9016 0x25441a789d2845b) (w 0x24ee3db8f1a9273 0x265e6a78b43144d 0x192a4cfc34f0d21 0x27bc4fb49a1824a)) (q (w 0x278672e88de93bb 0x279e47480a31319 0x3ca05ec04d0179 0xecc4b549f7824a) (w 0x1472502caab1172 0x1f044094a0b8812 0x285622f8c5e8f83 0x32406381d70055))))) (q (q (q (q (w 0x289e7ac898c8057 0x28a64a6811911c9 0x28a20feca1b03f9 0x147c28e8d571b0e) (w 0x215a514c51d1c42 0x12b47394a31968a 0x1c9251cc5d30bae 0x8f437b8cd30512)) (q (w 0x1d4a37bc3e107be 0xdfc1be805904fe 0x22341ae88ea8ea7 0x28f61a38de71477) (w 0x37020bfc42f02fd 0x19ec474442f82ea 0x1e942438b6e9487 0x1922526c8e3148b))) (q (q (w 0x178a527cecb09a2 0x265252ec48716de 0x135426b499581ee 0x2e2c5aa44d79b26) (w 0x135a530c5b701ea 0x2cc46e18b59098a 0x29964718b6e89af 0x54a533c3691d21)) (q (w 0x294218cc1590632 0x22ea534c5b71186 0x98c60c4a6b873e 0x2a0e0df887094db) (w 0x2d0c44281bf1a2d 0x24644dc897b009a 0xfd43608912950b 0x2d840fe46c187e6)))) (q (q (q (w 0x1ae40bc8439185a 0x1ac45d8877d0412 0xa4c1c98cf70cce 0x2eca0fec3bd0e0e) (w 0x1ac43be85830942 0x1c1c149838f0bda 0x7f459485dd077a 0x7f62d082071762)) (q (w 0xa4e47585451119 0x174a21cc3691ced 0xf841ef85d502fe 0x1d3c3a587ad0ffe) (w 0x3bfa358c39f0ea2 0x1d2e2ea89f30a76 0xd2c66a873f0e49 0x26c3bd473f8692))) (q (q (w 0x44c172477d84c2 0x119c238864085cb 0x91411c860e88e3 0x6bc2f18a1c950f) (w 0x1eb419285fc952b 0x98c3988b391822 0x17ac4b143258742 0x36244a74a9d92ca)) (q (w 0x2a8e29e89fc953f 0x1d8a553c2631411 0x20643114aa9809a 0x2ace3ec849e9557) (w 0x11ec337867908c5 0x9aa55cc7011762 0x6bc2e44abd8ee6 0xecc4e38a370c56)))))))) (q (q (q (q (q (q (q (w 0x2dbc4e588c516c2 0x26cc2d085a30b3e 0x95422345c98b1e 0x111e54188d484ab) (w 0x26ce432887f1001 0x2dda541c1bb037e 0x168c3d74acb868e 0x11ac1458fa295a7)) (q (w 0xebc4624add8bf2 0x190c2fa85eb1b6a 0x15c0f3823915ba 0x1d8c3bf82ad1822) (w 0x2b76182870f1042 0x1144440846d0169 0x1f4454382430306 0x17ec272872915d2))) (q (q (w 0xe3c16d86a30d4e 0x7a412c863f04ca 0x2bbc38789ff15ba 0xe6407483051756) (w 0x345a05ac3e710ae 0x1ebc05a41838122 0xe3c2728cb6816b 0x302c543825915d2)) (q (w 0x2bbc38789ff0bd6 0x60c47242439756 0x3a418287630486 0x20843ea88570732) (w 0xb4c46c438f8e1e 0x90c44042d3871e 0xc143f582d310ea 0x297c42b839901d2)))) (q (q (q (w 0x5d43f587af016a 0x2d6387882102ba 0x17e41f582431b69 0x191405d827d1a9a) (w 0xe4c12c827b055a 0x3a442b83050732 0x1d8c3bf82310646 0x13438788210faa)) (q (w 0x161c03d8cf88487 0x6bc50e87af0b46 0x34e422584550486 0x5c0268323016a) (w 0x1a0c3cb87330e72 0x2e5c24686870462 0x60a03dc48d0d0e 0x239c0df80b5857e))) (q (q (w 0x25e44da89151106 0x8c4026876300f6 0x2fc203dc67f0d0e 0x60e4e989ab1f5e) (w 0xda40ab85130dc5 0x18d40a581270076 0x175c0c185350a52 0x13040268a0d1006)) (q (w 0x131c26289bb0976 0x8c20c1c6830952 0x14040a942438d0e 0xec54980fd04f7) (w 0x6bc4f489e5024e 0x26ac4dd84bb0306 0x27ea0c1c4c7098a 0x60c2c78c7513ca))))) (q (q (q (q (w 0x130426289bb1356 0x60e02684a9098e 0x32c1778eef11d1 0x5d401d8a4315c6) (w 0x3b43ee81d30386 0x13cc2ef40ed835e 0xb444d542d38b46 0x302c06582591c6e)) (q (w 0x26944d489a70076 0x34e422582d313d2 0x1a0c055804d02ea 0x107a1c7c1af0cfe) (w 0x27943f18c9b0076 0x2ac0d780ed071e 0x3b603d81830cfe 0xd0c3b183471275))) (q (q (w 0xf451180270cf2 0x278a1c7c04d0076 0x2d441a1446d9eae 0x42c15281aa898f) (w 0x26744e688a91816 0x112c16588e9138e 0xd1c5068733098e 0x1a0c3b187b71e36)) (q (w 0xb6c51544f3809a 0xcc025833d0bbf 0x1343418bab15de 0x1b8e41c80388c6b) (w 0x3c6c1a3863509e5 0xe3c20f81dd0462 0x1343b187b70156 0x76c16944f38d0e)))) (q (q (q (w 0x326c33c84f302ea 0x3b403d81830cfe 0x1a1c2ef8ae285a7 0x1343418bab15de) (w 0x1fc7ab80c889e7 0x1d457180711c0a 0x2ac27985290d0e 0xf4511804a8bbf)) (q (w 0x38141dd846d084a 0x1a1c03a8ae300e2 0x75c27980ab0a52 0x19fc0ba86790bbe) (w 0xf6169807b0306 0x1d64e583b31189 0x10962538035098d 0x2ac0c183470946))) (q (q (w 0x128e004800b00f6 0x168455c8b290bb9 0x9c177841f03c2 0x241a1833d024e) (w 0x7f4531882289e7 0x2ca40ab45df8b42 0x298c48983ff0a26 0x12746aa45138d82)) (q (w 0xbbc2ef81e10a26 0xa45f1846d083e 0x2427982270066 0x1a1c21284550d06) (w 0x55a24ec0ab0cf2 0x3bec1ff81e10ade 0x365c0f785df083e 0x2afc5f180330052)))))) (q (q (q (q (q (w 0x304c24e85290096 0x1a1c22a86830cfe 0x60c1a384250cf2 0x24005807b0156) (w 0x78409386e28053 0xb4c01e838f083e 0x2eac577802901da 0x109422a84a30cf2)) (q (w 0x1a0c33f804d068e 0x2c03d80ab0306 0x24ec3b140298012 0x134076803d0cf2) (w 0xce00580090052 0x4440d483ab1d45 0x2464474899d1192 0x574070897b1372))) (q (q (w 0xa4434383930462 0xae41cc850b010e 0x2ac4f280e9099e 0x115c00481830052) (w 0x1d8c50687330066 0x35a449b4029809a 0x115c33f802919d2 0x19ba014c6790066)) (q (w 0x298c5b08c450cf2 0xa42d081fd0bba 0xcc22b867f0306 0xa6005800900f6) (w 0xce212802d098d 0xf6442809111d1 0x1ee1a38b4501d1 0x38610483fb010d)))) (q (q (q (w 0x3b647481c31355 0x39d205ac0b50ec5 0xc5419c418386d2 0x19e419f8d9703df) (w 0xda40c1822f044e 0x60e3438029024e 0x2f8c01481ef0dc1 0x34fa148c6830d0e)) (q (w 0x1b7a169c57317e6 0xa44169844303de 0x1a0c343802917c6 0x3a343bb41ef8306) (w 0x259c66e8cd511d2 0x22a44bd89b91232 0x1d8c07487330f6e 0x8c400b804d0f2e))) (q (q (w 0xf640f78291868e 0x27a433c86870052 0x2f5c4ea41ef8306 0x89c1b38dae85a7) (w 0x7be01481ef0406 0x2a9218ac00b1af9 0x1a1c5a243398ab2 0x1f8c55f8a5c871f)) (q (w 0xf741f08347035e 0x298c6fa441f809a 0x107c50285a114a6 0x131454d84c51b96) (w 0x2afc0f28032883f 0x2a542ee80e9068e 0x1343b187b7083e 0x3662212c3390052))))) (q (q (q (q (w 0x6bc35e80e9068e 0xffc49a85e11202 0x12e425e804d16c2 0xd1c0df83e28887) (w 0x127655f88e310fe 0xf82221ca4b0885 0x16842d18a050f5e 0x107c24e8443084a)) (q (w 0x13434187630f6e 0x275220fc3390052 0xd1c37086a90dea 0x213c2f281af099e) (w 0x28142c7804d0e62 0xce401485a30b42 0x25840d888c2884b 0x15b45b08a651146))) (q (q (w 0x167c2d184250ad2 0x134506873307b2 0x620d8c3390052 0xd1c085877702ce) (w 0x258455f88e31146 0x662f9890b12ea 0x79401986870521 0x6bc29a856d0032)) (q (w 0xf640d885e30bba 0x1edc50687330e86 0xce4014804d0ec6 0x64262838e8033) (w 0x1eca00cc679083e 0x3484254803308aa 0x7bc552855d025e 0x1344fe86790032)))) (q (q (q (w 0x640f78aa50a6a 0x19e4150804d00f6 0x12a416c87b28067 0x348429a855d13fa) (w 0x134552812f083a 0x7bc01980ab0cf2 0xae479040338032 0x33fa03dc3e307be)) (q (w 0x4bc69084bb08aa 0xcc4d28aa51896 0x6c600c86870462 0x6c443d80b511bd) (w 0x241c4d18971009a 0x1a1c11880190066 0x2a92019c01903de 0xcc4f481830ac2))) (q (q (w 0x181c67f40198032 0x2ac20e8b9d0976 0x34840d782d70076 0xd847934033824e) (w 0x54c28480be8307 0xa5406284bb01fa 0x15c205fcc9700fe 0x247c01c80fd082e)) (q (w 0x2fc0068227007e 0xcc4f282d70306 0x6bc50e80ab0076 0x9ea019c1270032) (w 0x10422440398a0e 0x4bc5ae403f882e 0xce01989e88083 0x230a055cf750a61))))))) (q (q (q (q (q (q (w 0x2dfc53280bf836a 0x6bc24385e50bc2 0x27943f1855b0f5e 0x2fe05f88e28363) (w 0x27920f7c1b51059 0x2fc3d787e3062e 0x178c75585e0844f 0xa463198bdc84f7)) (q (w 0x6ac0d3808d1d19 0xb660ed84d6811b 0x29541c18b630561 0x6a43a887550f42) (w 0x143403f8db0862f 0x178c5988d9314c2 0x337476343398b6e 0x167c7648b6e86c3))) (q (q (w 0x42463543839d6e 0x105e2d68e00871f 0x10763338c1f0d31 0x3a615e835901d1) (w 0x1c9434a815f0e39 0x1f4c24d415f8696 0x16342c3844b0b1e 0x1ffc3468582883f)) (q (w 0x6a41ed874f0896 0x5fa1edc41f02ba 0x19b434784cf0e9a 0x1c1a0bfc599141a) (w 0xddc197441f98ae 0x1d8c3cd8109176a 0xea45208a98884b 0x110e1b4833e8753)))) (q (q (q (w 0x1522243c259056d 0x151c5b8449d9b4a 0x12c40fc8e6f0f86 0x328437c82c10966) (w 0x3362251c7310f5a 0xddc3dc44b1946e 0x12ce0268bb5099e 0xda25cc5a11b55)) (q (w 0x133a263c35d0a8a 0x2b6a267c04d0d92 0x6e46b244d7809a 0x16242258bba89e7) (w 0x142677b85ad09be 0x138c353450b82ba 0x209c38e87bf05c6 0x90432d8c43104a))) (q (q (w 0x10b402b801f0512 0x1dfc6e782b11822 0x2bbc38789ff0ec6 0x17ac05d846b1756) (w 0x69e3fa81a685c7 0x138e44d86791151 0x22a2286c6751151 0x294465d45138cee)) (q (w 0x15645ac85570ae7 0xaba2ccc8a31152 0x313c051820f07aa 0x14cc51e833d0206) (w 0x2f1c35184df05b6 0x1dfc56683470bd6 0x224c3b1885d13f2 0x1c4445388a5091a))))) (q (q (q (q (w 0x14ce33d88ab115a 0x1c44299828713f1 0x138c29a88ab115a 0x166428688a90a26) (w 0x166445686ab0ab2 0x22aa271c5591156 0x13a4148450d8d56 0x14ce15f88648a27)) (q (w 0x17740d784d507c2 0x138c37a858f0bc2 0x6bc05a888c87c3 0x16664508899111e) (w 0x21942cc84b118dd 0xf841d9888b05b2 0x224c39887ad109e 0x143433d84e31146))) (q (q (w 0xf8645688ab0e22 0x228c5f085131b55 0x228c69583e109c6 0x19dc33c83e109c6) (w 0x138c45184b907c3 0x24c27484988963 0x228c03c81af111a 0x2cfc44d84a907ea)) (q (w 0x16bc2ee84d510ca 0xf8627183e10962 0x1a420d0c1af0341 0x22a224cc3a1186a) (w 0x305c6b243e187c2 0xa8c1be44b18126 0xf5425cc2e71a3a 0x98c16e44e387a2)))) (q (q (q (w 0x21c4049894285bb 0x23ac5f888de8a1b 0x1e452c8c6e8a27 0x1e42d084c88b33) (w 0x204c75f4079870e 0x16be08483e08993 0xdfa2efcd510a5d 0x2e6a1d1c3a305c2)) (q (w 0x312c76d406b80d6 0x16bc71d4607957e 0x284442488568b5f 0x1e92319c04d12ce) (w 0x19c231acdb714ca 0x1962337c04d0146 0x6ec43246718512 0x6fc446468d90d2))) (q (q (w 0x1d4a0e7c68d039e 0x1a3611e82e70692 0x13425789f51ac9 0x1af60528bc28d2b) (w 0xf8a360cd2311d5 0x1341ee43e3809a 0x175e02685d687bb 0x1b422e9c04d0ba5)) (q (w 0x13436946d1809a 0x1b3602686cc8da7 0x1bca367c04d0d9d 0x1342ea46e3809a) (w 0x1bce02686f48bab 0x2baa1efc04d07bd 0x1345b846f5809a 0x1c4602687b88df3)))))) (q (q (q (q (q (w 0x30f2398c04d13f1 0x13442e4739809a 0x1c3e026870e8e87 0x33723a6c04d1769) (w 0x1343ba4751809a 0x1d560268a008ea7 0x27ea3b1c04d178d 0x1345e94775809a)) (q (w 0x1ee60268e568f67 0x302a3dfc04d1671 0x13460847d1809a 0x1f560268c0e8fa7) (w 0x2b223f5c04d1e1d 0x13441447f5809a 0x209e0268c4e9047 0x10ea414c04d1831))) (q (q (w 0x1342e2443b809a 0x20b60268a8e8b8b 0x314241cc04d1865 0x13457c4857809a) (w 0x486026812090bb 0x1dea397c04d0e5d 0x13455a477b809a 0x21fe0268d1690eb)) (q (w 0xd02449c04d1bc5 0x13411f4341809a 0xaae02682aa847f 0x2ea3c8c04d0f21) (w 0x13425f40bb809a 0x15fe026857e897f 0x37a44cc04d1c4d 0x1343c240df809a)))) (q (q (q (w 0x24d60268a0e8f0b 0xcda03ec04d00f9 0x1343b24337809a 0x24de0268f1a8ecb) (w 0x28c21d3c04d074d 0x1345d6493b809a 0x27d60268a3893c7 0x1ac23a5c04d0e95)) (q (w 0x13437b46b1809a 0x1df6026877c8def 0x3a2431c04d10c5 0x13405a40e9809a) (w 0x27e60268a6c816b 0xd8245ec04d1179 0x13403d4361809a 0xc96026832480f7))) (q (q (w 0x10920bfc04d02fd 0x1341ed4425809a 0x128e02684a287b7 0xb8a4fdc04d1545) (w 0x13424c42e3809a 0x13602682dc8933 0x2fda16eca1112cd 0x75c55b49fd8ade)) (q (w 0xda464987f09403 0x4ac2b085de941b 0x177e1b4875710b2 0x42507c34d09b5) (w 0x1c42163c2c9058e 0x17ac74442c985ce 0x26244c58a118e1e 0x239c55886da9447))))) (q (q (q (q (w 0xc343b24a2b91ca 0x2aa439a82e111a6 0x1afe10186be9463 0x25944b18f4d127d) (w 0x28e62c786f8946f 0xb2251ec83b0d6d 0x29064548951069a 0x6b2521c2e713c5)) (q (w 0x71c37c4a51813e 0x15842ac8895128e 0x297e336895494bb 0x22dc29a858f14b9) (w 0x2986340823094bb 0x29644a385351471 0x29644a381cd1296 0xecc4284a599296))) (q (q (w 0x29744a98a5912aa 0x251a52cc8b70b1e 0x2ddc33682870ab6 0x29764a988b70a6a) (w 0x2542532c287006d 0x19ac05c4a6d8cf6 0x22d42e382f90e0e 0x171e4a58c4b11fa)) (q (w 0x254247ec66512a1 0x20cc3f684a91712 0xe6447e87010daa 0x15644a385350b8e) (w 0x29b452c894b1896 0x22542ac8947038e 0x71c52f88b70ac2 0x15842ac8895128e)))) (q (q (q (w 0x1be20e3c8b70a6a 0x1a0c4a145c78a6a 0x25442b9895491fb 0x7142ab81c714ba) (w 0x252c5ac855b07c2 0x27bc5324557916e 0x15ce4a985351296 0x25542b98cbb12a1)) (q (w 0x155c4a381cd14ba 0x71e45b8a59038e 0x310a2abc62512a1 0x3a450883550576) (w 0x19dc4a684db179a 0x119449f839f11e6 0x8c471e81cd129e 0x155c2b0889512a2))) (q (q (w 0x15ce0e38955116e 0x15cc4a385590aad 0x1564654455792aa 0x15aa2b9c3f907e6) (w 0x2cbc38383c5051e 0x251c0e68a390cc2 0x14d44a585570ae6 0x29b44aa81c7116e)) (q (w 0xa1c0e684da851f 0x2d6462589ef128e 0x24fc45b839f1296 0x73433641c7838e) (w 0x71c14788b70a6a 0xf840e28a5c8aaf 0x155c4a385590ab6 0x71e45b81c7051e))))))))) (q (q (q (q (q (q (q (q (w 0x2b12147cb9118c9 0x71c65986750cf2 0x367a2abc58f0b96 0x1cb433b894d153e) (w 0x71c04a89490e86 0x205c4a186c512a2 0x19e44a184ad0f86 0x164c2cb89411292)) (q (w 0x175c4a885570cea 0x73405e88b70a6a 0x73437c40bd916e 0x2f605e88b70a6a) (w 0xfe422c85a918c9 0x121453a88948aaf 0x252c4a98c45098e 0x251c2d081c7012a))) (q (q (w 0x15b40bd456b817a 0x71c05e89470ae7 0x22dc0e2856a8b2f 0x31142428a75112a) (w 0x2f44a381c70b42 0x165e2cb856b9296 0x8c4132809b0561 0x35dc0778685041e)) (q (w 0x100420584030a3e 0x1e144a687f30efe 0x1e4436a87971552 0x155c4a18701129e) (w 0x2d840f28465090a 0x168414785970ad6 0x23cc4a480bd128e 0x71c04a85351296)))) (q (q (q (w 0x5743a688d483cb 0x147c26f85870807 0x167c2b68895038a 0x1e5c3f9894b16c2) (w 0x22dc0e380950a6a 0x19b40db88d48817 0x14d420581b7928e 0x102e0f28955116e)) (q (w 0x255445b8535036d 0x71c0f2840b0ae6 0x19446f58950836f 0xecc11586e30572) (w 0x2dda0e3ca750c36 0x6dc115c953050e 0x71c29a81e512aa 0x1b3405e894711aa))) (q (q (w 0x213c0db895308e6 0x7944aa85c31086 0x2f629a894b116e 0x2f44a5880112a1) (w 0x14d43628b77050e 0x5742098942836f 0x19244388c0509e6 0x1ccc3f9851f09be)) (q (w 0x39142da88950f2e 0x2d842b4856d012a 0x252c0db89530ab2 0x6de46a80bd0a6a) (w 0x23541eb84570a19 0x15a44a5864916c2 0x156405e81b712aa 0x192472288710372))))) (q (q (q (q (w 0x23544a585590ad2 0x1dda0e3c895017a 0x1d0426f858702ba 0x2543cb87330fe6) (w 0x254c44a85b711aa 0x2f40db8955038e 0x16dc29a8a6483cb 0x21c40dc81c712a6)) (q (w 0x25544a581e505b2 0x225446a80bd036e 0x15b40ec8d1e838f 0x252c0db8955038e) (w 0xc4c1c841b7817a 0x5d40c880e501fe 0x8aa07fc501017a 0x39142bf41c78a6a))) (q (q (w 0x11f462541e5812a 0x2554386818f038e 0x140407f83bf076e 0x5d44a58e011526) (w 0x6f40f28a39017a 0x6dc4a38535112a 0x3dda07fc0bd02ea 0x1fb436689510572)) (q (w 0xefc4aa84730386 0x170c0c988430732 0x254c23b847b08fa 0x157c2b085ab194a) (w 0x251c29a894b13de 0x3fc05e8175036e 0x544565895483cb 0x15c407b844519e2)))) (q (q (q (w 0x40c549850109e2 0x14d437c857f0b1e 0x2f40ba81b7128e 0x251c0e18953012a) (w 0x8ae0f280ff036e 0x3294278847d04a5 0x15bc2b38b530b56 0x3fc0f2822b17f6)) (q (w 0x235405e894b02ea 0x6dc2e3894681ff 0x6dc4a381c30b1e 0x1a7428541e591aa) (w 0x97c1ce882906fa 0x1d7c3fc859a8457 0x254458f894f0456 0x1aa435686ab12aa))) (q (q (w 0x1b4c366835706b6 0x2f40be88f31292 0x2b344218953127e 0x208455487350e86) (w 0x27cc37c846f0e1e 0x70c2e187ff0a6a 0x8ae0db894711aa 0x1f141ce8b8f0465)) (q (w 0x1ab435784cf0d92 0x1d8c33a8a9e84a7 0x1f1439c84f70c0a 0x25243ad872b102a) (w 0x210c29a894111e6 0xaec37f43138b86 0x2544189839d0e32 0x94c398835706b6)))))) (q (q (q (q (q (w 0x1be4237822b0862 0x1eb43ff81c313e6 0x23cc4a489530b86 0x6dc4a385351282) (w 0x79407f893f11aa 0xf742e187ac81ff 0x714522889483cb 0x7344a381c910e2)) (q (w 0x2d220e4c94b116e 0x7260e4894b1d3a 0x111a115c69314e9 0x28d438741c98392) (w 0x7240dd889484a7 0xd1c03d431391aa 0x1a647a582970dca 0x80410387750952))) (q (q (w 0x2aa43db862b0412 0x1a64782886280f7 0x1fd21eec62b0cce 0x19ec3728231068e) (w 0x1ec1ee88d110f6 0x1684591862b0b4a 0x1edc33382090b1e 0xd34431407b9552)) (q (w 0x2fec2e98699113e 0x16a403d853513b6 0x163c2d08b230c56 0x170c3ff82090cce) (w 0xf762698be480f7 0x18ac1ee81b300f5 0x168433382091646 0x137c680407b8b5a)))) (q (q (q (w 0xb9c41c86a502ba 0x18ac33d8231146e 0x1aa410483230c36 0x19d43a18acd0e5a) (w 0x1c1c1cc8bb10cee 0x102e03d8ef30cce 0xb9c38c87bf023d 0x21cc15f87ec823f)) (q (w 0x19ec0d98231023e 0x102c34c88d11702 0x1ae433a8aa90f6e 0x3bcc5d88399052a) (w 0x82403d87071bd2 0x1e44ae407b8cce 0x8b426d81af039a 0x6944e2411f9172))) (q (q (w 0xb9c1be87bf161a 0x2aa43cd8735023e 0xc8c33d86750462 0xf0c1de83990412) (w 0x1ee33b807b0be2 0xf7208fca690e15 0x16e46f441a58c56 0x6963338209034a)) (q (w 0x1ada1eec39f1071 0x1cac41d8819103a 0x102e1a4834b0ebe 0xf7a209c2bd1d29) (w 0x111e1a786cf13da 0xcbe1978e810659 0x115e167807f0199 0x71645181c51185))))) (q (q (q (q (w 0x14fa23bc5a113c9 0x19e44a8447b9522 0x1e42242c94308fb 0x14d404a894d02f6) (w 0x252c5fd8c4b0cee 0x1d8a0bdc48512a2 0x1b62267c4e109fe 0xe9c17644d38862)) (q (w 0x1b3417f84e510c2 0x2ddc3c687630d46 0x134c3fb87c308e6 0x25244a68a9f099e) (w 0x2f40be894111e6 0xc4c41986f908de 0x27ac0db89470a6a 0x29dc3a18acd0e5a))) (q (q (w 0x134e4a7895310be 0x10c43e188170e71 0x25242c884730d9a 0x6dc4a385351282) (w 0x1fda270c95308de 0xa1c37a84d70862 0x5f44a08949038e 0x11bc3a189eb017a)) (q (w 0x6dc4a386f91066 0x27bc4a983130a6a 0x3fa0e3c17b1296 0x19fc26940ff82f6) (w 0x21c4257894311fa 0x2542ba80ff03ae 0xc4c41980bd038e 0x5ec0db89470a6a)))) (q (q (q (w 0x5ee1098a9e81ff 0x17a40bd858b00d5 0x1fdc27f84f70d42 0x11940be89411292) (w 0x255407f80bd0b76 0x14d40db89470df2 0x71e3a18acd0626 0x1212143c6791285)) (q (w 0x14d441981c7095a 0x71e0db89470626 0x1f9462d85eb09c1 0x27ac366843107e2) (w 0x11944a4883312a6 0x16443a18acd1282 0x14d44a384730df2 0x3fc65985170626))) (q (q (w 0x19d44a84431836e 0x10c60e38431129e 0x5ee4a8867502f5 0x253c10986eb1299) (w 0x2b3439684310d8a 0x5ec42f880f0e86 0xfc43f28e6f102e 0x20cc23e8943095a)) (q (w 0x14d437c85911292 0x71c0db89470626 0x5ee4a080ff08ca 0x5ec22c865f0915) (w 0x250c25788710102 0x163c254895108fa 0xc4c29a86f91066 0x3fc0db8947017a))))))) (q (q (q (q (q (q (w 0x3fe18882f6817b 0x376a0bdc1031125 0xf7a0dbc2290096 0x1de43cb41c7869e) (w 0x7ee0fd8ad08427 0x82410585ad0789 0x298c30086030e06 0x71c51984be8453)) (q (w 0xe7c08f89c2878b 0x180c1fb83990742 0xd1c0f2411f8c02 0x1a6426a8e4887e3) (w 0x81410582b9057e 0x26ec30085ff0412 0x2b5a23ec6ff0863 0x6ec54188a309aa))) (q (q (w 0x8146b781af017e 0x15e2269c20b0412 0x8141058347157e 0x15b473144e18412) (w 0x134c51044f38c16 0x13cc4df894b08fa 0x258408f84da89a7 0x161c7bd8de689e7)) (q (w 0xd1c1ae858f1146 0x1d644df84db10a2 0x4344918961023e 0x142e1058209040a) (w 0x57403ec34700f9 0x47c6b7850b09b6 0x824105820512c2 0x11f623e89ba8a17)))) (q (q (q (w 0xb6c3b2450d8fda 0x5d4549839109be 0xe641d988c30b46 0x43449188410a1a) (w 0x82410582050a16 0x134c4dd450b8eb2 0x138427944d38a16 0x2a8438844f38646)) (q (w 0x230c0ba8d6f0232 0x248c26d83990766 0xc8c27084f3021a 0x82c10484d3120a) (w 0x11f411944f3840a 0x142e1fe868a88fb 0x143229fc5a31525 0x142c29f88c30766))) (q (q (w 0x434491847d068e 0x814105820909a6 0x143223ec4f31296 0x11f623e8961023e) (w 0x1b32269c67b1375 0x1a0c23144f38a6a 0xcc2285c3fb0cfa 0x392c10c814d033a)) (q (w 0x64c6b780630a16 0x230c0ba85a30b12 0xe6408f83b312c2 0x13843a181e50f2a) (w 0x248c23e81af1296 0x134c1188431021a 0x796104820b040a 0x156c09580ab0689))))) (q (q (q (q (w 0x21b458084f105b6 0x138626f83fd040a 0x248c23e81bb1146 0x82c10284d3021a) (w 0x161c3a18acd03ca 0x142e4df88e30412 0x241429a8a0b0159 0x142c3ac8e630bc6)) (q (w 0x11f40d783fd127a 0x82c10282091c96 0x137c2c487430fde 0x1c340c740ad8b0e) (w 0x6bc1fe820b038a 0x77c27089be8a17 0x248c23e85ff0a16 0x82c1048205021a))) (q (q (w 0x7942698587015a 0x3e42056c743159a 0x17f445183470076 0x35bc4b0890f0376) (w 0x614042817502de 0x8141fb820b01c2 0x6bc1fe83fb0412 0x98412d8ac2810b)) (q (w 0x20a400b82ff06b6 0x243c08f85fd0f66 0xfdc0ba816f12c2 0x242c2f983fd07f6) (w 0x814086892312ea 0x574218820b0412 0x8c423e89bf017e 0x3862e187ad09a6)))) (q (q (q (w 0x7145ca8175078d 0x180c04280e114ce 0x248c23e81af07fa 0x134c1188431021a) (w 0x794104820b040a 0x2fa042c5c30f5a 0x11f4056808502e6 0x2b605f847c810b)) (q (w 0x21605685a30109 0x21604286771375 0x96432384970ef5 0x2e41e4817517fa) (w 0xc8c10c82f90eaa 0x17ac11882090416 0x2b642f880f136e 0xe641a382d709b5))) (q (q (w 0x82410280b917c6 0x369c45140bf810a 0x2e0c1b4858f0a6a 0x137c6f68bb309fa) (w 0x2fc16d86a70d46 0x1d0c56680ad1296 0x392c4c3892f0bd6 0x19ec33b8679136e)) (q (w 0x17fc1fe83fb0cea 0x8241028085134a 0xfc46e840ad8416 0xc944a5820b040a) (w 0x2fe11889610742 0x5f457b809f02d1 0x16f469287470e4e 0x574225805b19be)))))) (q (q (q (q (q (w 0x2ec3bf80d905c2 0x17ac55487bf13f2 0x261c13180bf0576 0x19dc33c89b71c96) (w 0xe8433d82310cea 0xfec49180ad12c2 0x8144ba890b0be6 0x2b604282090416)) (q (w 0x78a05fc3730452 0x17fc3f687750572 0x298c2c783990c02 0x29fc1df88c3039a) (w 0x269405680bf12c2 0x4bc18a4085810a 0x21604289ba815b 0x144205fc3691459))) (q (q (w 0x76c7ce40e1810a 0x47e6bc8908821b 0x147a0b4ca1d014e 0x23ac29e8185905e) (w 0x12ec25341c591ba 0x4844d541df814e 0x1304282890103c7 0x129c34184c50976)) (q (w 0x7960428aa50cf2 0x29c44881bb07ad 0x3ac08181e50112 0x7960958527154a) (w 0x2140d78d411439 0x794293810307ae 0xf5a102c08919f6 0x8260448cfb0206)))) (q (q (q (w 0x8240d7818f0f5d 0x33ec0f2806500ba 0x17610285030a0e 0x2a9402e8687015d) (w 0x17667d81e50a4e 0x2be0e7809107ad 0x93419e804b1aa1 0x221c3708e110dca)) (q (w 0xd1c057886506ba 0x40c0e782330d06 0x2d0c095852719f6 0x19e425386870462) (w 0x17667d81e500ba 0x17422f8679106d 0x3ac093880880bb 0x39e07385dc815f))) (q (q (w 0x14d41c28cbd098a 0xf5c3a187ef0a3e 0x64014802d07b2 0x19e411880af0266) (w 0x33ec26f81030d0e 0x2a6a057c05d01d6 0x27a43f181cf098a 0x242467180148267)) (q (w 0x6fc099812703de 0x33ec07580af0386 0x168c13d4015810a 0x130423f40af810a) (w 0x2bc0b48a1d094e 0x2422f822702e6 0x63a099c085035e 0x77a031c06300da))))) (q (q (q (q (w 0x2f443a6406d810a 0x40c278850303bf 0x117c67d8db30266 0x5602e80eb002a) (w 0x40c22e821307b1 0x54295840109be 0x137c1098a2e80bb 0x14ac01a805d0802)) (q (w 0x5608180eb002a 0x17840ae81af0e99 0x12f45258eab08fe 0x3a6a02ec0850942) (w 0x174253857b08aa 0xb401a81350206 0x21400a80eb0272 0x1224571405d99f6))) (q (q (w 0x140c67c413397fa 0x7be27881e587f2 0x13c2102c0eb1cf5 0x1604253820989ba) (w 0x4d40d9820503de 0xd433c805d0012 0x540758139005a 0x14f469e41b3835e)) (q (w 0x1e6c28f83311c9e 0xd1c3cb8aa90fe6 0x141c282815b1202 0x137c25d84c10a02) (w 0x39a40ad41ef810a 0x82e2808507040b 0x8140c2c5350309 0x6bc04a84df0206)))) (q (q (q (w 0x3ac09c8135004e 0x34128803e844f 0x89c07d8143007f 0xdc414b820b07fe) (w 0x129c06280cb08aa 0x6bc0e481b303de 0x2409a80950206 0x4e40168035004e)) (q (w 0x8c433c805d01d6 0x21400a86830d0e 0xffc07d803e8367 0x32c22a8371052e) (w 0x50c25d84a7018a 0x9c01a80090a0e 0x81201fc085005a 0x32e06280cb052e))) (q (q (w 0x13040f7840308fd 0x8c433c86830942 0x32a0a1c0850d0e 0x40c01f8143030a) (w 0x9c09a809509be 0x1740758139005a 0x6cc00a86790d0e 0x342c14d80c6807f)) (q (w 0x31e1cb83931a1a 0x31e0638fad1e9d 0x14f47d88b931195 0x17b44d58ae3038a) (w 0x11b411880c71226 0x147c55487350e66 0x25426f87970fe6 0x16042bd84551d4e)))))))) (q (q (q (q (q (q (w 0x19e433f8009094e 0x71406f40c78d0e 0x11fc480815d03be 0x12ec26085050a06) (w 0x51c0eb80c70942 0x137c081803f0292 0xb401a8027026a 0x19e402e80eb0272)) (q (w 0x2140d980150d06 0x31e33c8208807f 0x1b842bf8edd07ad 0x160447489ab166a) (w 0x5240a380c7094e 0xd409a80950206 0x1740758139005a 0x5434382310cf2))) (q (q (w 0x3d3a01ac03f0366 0x2e9409981e51442 0xf5c48085810e6a 0x140c48981df1552) (w 0xfd41fc85010a0e 0x8c45a184f1166a 0x19e4343867f0012 0xfc01a88e90d06)) (q (w 0x4e408186790366 0x6aa01ac01501d6 0xb43fe89091af2 0xb607581030112) (w 0x26ac0ef858f0ee9 0x202409481d111d2 0xb425384a90976 0x3ac08187970e66)))) (q (q (q (w 0xd429584e90cf2 0x7040d5402d810a 0xf644289ab007a 0x8c43cb873311d2) (w 0x19e4016806d0d0e 0xd4274852b0206 0x40c01e8230805b 0x32d201ec7970e66)) (q (w 0x2eec029830301b2 0xf5c3a687630d4e 0xc4c4a78a9f002e 0x2b34479894111ea) (w 0xfe42f880f0e86 0xf633c86870079 0x23e42f58bbb1485 0x393a02ec847100a))) (q (q (w 0x1aa445286e106a6 0xccc35283470432 0x186c51b82e7160e 0x17401381290892) (w 0x203c34381330462 0xfc3cd872d159a 0x12ec554874310be 0x3ac26f8103007a)) (q (w 0x1604225852b0a4e 0x1a0c274845507fe 0x5433f802d08be 0x235a013c085006a) (w 0x191c173825917fa 0x2ac4566880f0d4e 0x239c472874310be 0x1604341802711aa))))) (q (q (q (q (w 0x3ac26f802d0896 0x279200ac67f002a 0x39a013c1af00c6 0xb604284e914ae) (w 0x40c0168089066d 0x149c2958679002a 0x542f281af006a 0xd452380350a4e)) (q (w 0x291a00ac085002a 0x8643aa402d810a 0xf604282d8806b 0xffa01fc62d1459) (w 0x2144f7405d810a 0x31e0428b2280c7 0x2d62065c0850b7d 0x21456a40df810a))) (q (q (w 0x4ce0428b8081cf 0x2d8209ac08517bd 0x2140094139810a 0x4604280108027) (w 0x312a006c0850019 0x2146164143810a 0x52604289da828f 0x32a20c2c08518e9)) (q (w 0x2145fd41b3810a 0x716042847e8383 0x2c920e4c08510a5 0x21468041d1810a) (w 0x7960428d0683bf 0x36aa0f7c0851b25 0x2147044205810a 0x82e04284368413)))) (q (q (q (w 0x347a113c0851c3d 0x2143d24229810a 0x9ee0428e9c84a3 0x329214bc0851c55) (w 0x214711429b810a 0xb660428f6685af 0x336218ac08516dd 0x2144684337810a)) (q (w 0xd4e0428e0a867b 0x20021b8c0851c6d 0x2146e04385810a 0x7ce04281f2878f) (w 0x12ea1f8c0851325 0x21403843f7810a 0x68e04281a280e3 0x12021fdc0850ac9))) (q (q (w 0x21428743fd810a 0x100e042842e87ff 0x293a14fc085053d 0x21450a442f810a) (w 0xce604283388863 0x3ada1c1c0850705 0x2142cc4437810a 0x11560428a448893)) (q (w 0x1e2236c0850c69 0x21438f4079810a 0xb1e04282c688fb 0x8aa23fc08514b5) (w 0x2144ee422b810a 0x2160428b6a8903 0x81c1b182090095 0xd8e2928d4a8413)))))) (q (q (q (q (q (w 0x339a244c3290465 0x1d0c56683e907d6 0x1f6406088d88943 0x12ee1f383e50f2e) (w 0x12f60c2816f0321 0xe84348868d18b9 0xf9412980c08983 0x24a2262c96d07ce)) (q (w 0x19d44bc867b006a 0x25ec1f2867712ee 0x134e2d68476806b 0x51a26ec89d0d4d) (w 0x6bc26d44e18b4a 0xfa41f584dc8a0b 0x142e33b897a89bb 0x255a286c39f1f51))) (q (q (w 0x8cc1bb83470096 0x25c446c81c30fda 0x1cb4309820f09ba 0xfac01a89410e86) (w 0x25e2287c97707ca 0xadc34082590176 0x143c15c82a71252 0x4bc107804912fa)) (q (w 0x1cb4044896f0c26 0x1d0c1eb874d0426 0xfa41f583e707ca 0xd44a088d90386) (w 0xf9e081897712e2 0x1d0c16d872d1425 0xf944bb83e709ba 0xf9e01a894107d6)))) (q (q (q (w 0x131646c84c50d06 0xf9c26286851251 0x131633c897a87cf 0x13144b684bb1251) (w 0xe7428284488977 0x1e243ad896f05da 0x1b1c4bd87690a3a 0x276411d821f0d92)) (q (w 0xc0c396897f0c26 0x1d8c3a184a10fe6 0xfac1f2879709ba 0x1400188fb12e6) (w 0xa841f3803507d2 0x142c4be89770976 0x40c2ac8c668007 0x83c30d83450dba))) (q (q (w 0x1aa4396861313b2 0x1d8c3a187f305b6 0x142c4bb879709ba 0xf9c1f483eb07ca) (w 0xe01a89410006 0x1600181051bfd 0x96012829505a9 0x260201ac5290019)) (q (w 0x1f5a10fc89b0eee 0x8ee36986d10d5e 0x1caa16ac4ab0ba9 0x7921f2c2bb057a) (w 0x4b63f384ef025a 0xf9e27487370b0d 0x1f8c1f4c03d039d 0x3e2224c9e907d7))))) (q (q (q (w 0x1bbc44640f989d6 0x12ee2a786f88943 0x131614482bd1885 0x6e44d7803d1111) (w 0x6e647685b1037a 0x25444e9899f12cd 0x24e426d41bd93aa 0x12244a4887e89bb)) (q (w 0x209c05182af03ce 0xc3878a551552 0x28404d871c89d7 0x16475440a18006) (w 0x23a4282c0030cde 0xc0466a80a10562 0xcc41968a2101aa 0x254457f89d31272))) (w 0x1e544c689b91232 0x13743878a550e86 0x143 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,67),(2,15089589791725851959306),(3,14794586003383372562438),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,14161666199),(12,136903090692231),(18,39881059109978179613914924384286548108),(19,8265132248550264102945),(20,963884132261617799),(21,515043206896254627164032450700),(22,1013428127820030159),(25,1008920128266493985),(26,9187320822455069933703),(27,9335043359741414146080),(28,7859263322892843270280),(30,123709487816849),(31,9187564034427402395801),(32,968389382498607239),(35,72845750544066088493457553),(36,1035928528602734689),(37,1121499123901980838),(38,20771357899574858552920570202153041951),(39,435805674616520401644369838214),(46,14228750536),(48,53199119357152700186869899),(49,119311441690777),(53,1139539913509281964),(54,7822351843439678726283),(56,9298280512273448853676),(58,1135033560404377661),(60,139104395993248),(61,139104395567159),(62,55310570122401846132989978),(65,9334975841487306236045),(66,123709890961623),(70,7890565457472423925014783756255249),(71,12322888955985366491143),(74,14362787926),(80,74962256289203565623631904),(85,69521204589650608743833750),(86,968376186748395655),(87,1013423726350540953),(89,8296213649545309759541139105619982),(90,30225580672271335360290833),(91,995394484165582994),(92,8633923006042299809964),(93,58830449360938),(94,14564114486),(95,1121523864993980569),(96,12322780866295170981919),(99,16980353224),(101,1139543211977154769),(104,68727597793372),(111,123709622509772),(112,139103321661585),(115,118211661627592),(116,25841274978329),(118,16107962401),(119,247614305056154502556540813318),(122,1139534415279661201),(124,64987621918987124745617555),(127,103916332564659),(128,963137299869344482792659181591),(134,123709554925713),(143,1008886590141939745),(144,9150666050926625734753),(150,7933027793835337662611),(152,76171514195260714602135752),(153,132506252378321),(154,75264635363109005894017224),(155,1139539913509281979),(156,136904298930380),(158,131956831248483),(159,9335110970919289037015),(161,136903762043084),(162,123709890896079),(163,76473745650166570851860680),(164,14832836817),(165,1080987070233772121),(166,463901001410535438),(167,91282754872004453815599118),(175,214019742878874279332306560795213228750975539196542982),(180,8265073670418691309601),(189,130872971697813208642543630),(191,20771215915279992792381778674554478618),(192,1504317179809054734),(193,55315034689386229911437448),(194,14832697501),(196,16173875230),(197,72845344589573134576918664),(208,139103322177569),(209,1139545411000434848),(210,9335174030107010637969),(211,3189124992620875076991142087282901425968005126),(212,1288047087694594062),(213,1288047087694561294),(214,1288046537603203086),(216,118207970197537),(217,9335169523212338495688),(219,1121523313157791913),(220,1135025311919120409),(222,96723363845208145057464352),(224,136903761952921),(226,114912522731674),(227,1441218405239021600),(228,98968060395688),(229,1139543210903052318),(231,10201727009),(232,139102315430088),(233,10201341985),(234,1053968764426928158),(239,139102315413658),(241,9150666050929377599622),(242,1040449725516693654),(247,123709286916241),(248,131953946189999),(249,1121520016703488200),(250,1917155),(252,14905419600110310195234),(253,70729761325768275297255562),(254,1139534413333717165),(255,1049465170840576134),(258,1085491220020134100),(260,1121499123834855559),(261,995413729243398294),(262,2373289537630070031098943830769682),(265,47834259308566),(271,86446092236734625036361754),(272,10847144907794660253702),(273,10847144912192706764806),(275,8523238036351483216022),(276,1139547060267384985),(277,68010083947400695183999121),(278,1116994974383554617),(280,1425454),(281,3758489632),(285,7626485623293390492850671692644386),(287,1441184320109928477),(289,1695790),(292,69520097640890996886749318),(293,131951596871737),(294,1080992019110232231),(296,123709823328401),(297,335),(298,128102769434758),(299,72544183298052623089123494),(307,13355924648406880313355),(308,10994736874783114616842),(309,10994736881380184383498),(316,1396182408629755942),(317,123705595469969),(321,1414190210337841178),(323,132503365599286),(327,120960843432138),(328,8486475169637500330190),(329,1116976276444995614),(331,98967590625448),(333,111064097464474),(335,1121523865665241272),(341,1193225992035504769351963476334033625973735442),(346,8265132239754171080737),(355,810745251450986635),(356,32439351566358),(357,11807051246232075108384),(361,1135039051452530730),(362,12986944727638216384544),(363,9334894775043940892811),(364,9335020891779043483802),(366,131953878859837),(369,168798166894700920821188868643951332343842),(370,11437373171306787553299),(374,11289668611578937106450),(379,102266796671155),(380,100067639189650),(381,102266662445202),(387,1058448728716075162),(389,1139542659805175976),(393,12214255649),(394,15101305032),(395,3712052357313431324092304363569166),(396,7969808679346279465096),(397,76473708756678421285118124),(399,93700606493217123155779634),(400,1819518574713471015),(402,4612167936026800947247),(407,767611684168065468537604784168),(410,37781108803955435071840278),(411,123709890822301),(412,626470204061668936626499461265),(413,824256599686324359),(414,132505379938449),(416,747786514375157185341655736334),(424,122406174417886809864421391),(425,4482848325663525781442146834940040),(431,614054529363309102598229131288),(432,3568255355678995814374085643310471410817900550),(433,1035947225468428422),(439,1080987069696835665),(440,842273747042107549),(449,136905372737696),(450,132506251927705),(451,1139543211977072800),(453,12618523262569463603279),(454,56826413423925238221193362),(455,86441110935733452277014553),(465,1414162722144362522),(467,14020088509751536082989),(468,37781108803955435071840270),(474,2515266397298923014271456770277404),(482,36573585126071830688751648),(483,123705796829338),(487,14508844018487257410486286),(489,53330340937759),(491,17594266599438),(492,14362820694),(493,63472184558449734371762190),(494,32439284244506),(495,175925887434784),(496,123709487775768),(497,175925618933792),(498,15089887040847741313058),(499,1035946126091075738),(500,1013428124195684385),(501,123709487775777),(504,66800678634040638034854036),(507,116562259992721),(509,1139539913442271385),(510,9335137992516717666508),(511,9187446939189165613191),(513,123707608793245),(517,503677388511116228506872133475945861709858),(520,12027664488512367419398),(521,487304289940056460222226387314046782455842),(523,139101778436253),(526,626472924402940925382088851629),(527,9335043406478376927403),(528,1121523315976364201),(529,113259898847265),(530,18438295717155610491609113),(531,62871559003791606865297543),(535,1121520013012082833),(536,113812876533899),(539,1121528813467697312),(540,1121523313090437255),(541,3579060206902842753046),(545,1121496924475826326),(547,4464634540573118095392),(548,14429650977),(552,1486230763086635018),(553,1486246156249423882),(554,15100747921),(555,72845455256526777952116872),(558,117661637238923),(566,8892344041415361306654),(568,1630361895557537869),(569,1116992771535577142),(571,139103053250593),(572,8855504637148823773366),(573,139102315036705),(574,9187564039927443488925),(575,626446022704158281875865084041),(576,64987289796530653948436616),(577,554660008236426882932139982984),(578,12214452278),(579,792729752825872427),(580,247724370401951767),(583,123314123386405015691821122),(586,76473192009125538680750227),(588,940931153109909574209830871072),(589,1504246261309063182),(590,136129065463146919049809389030130734678022),(591,1504245711217672206),(592,106394622720037812900724766),(593,20771641853318679663114797128268120081),(600,6775032974612055878588697816588305),(601,2176968032515577339926),(604,777520038636113978410867761199),(605,544988887400054809),(606,7379544394185233825939),(607,12987052816778924843040),(608,6491148537296048777568947217481760),(610,37480722140563735369343010),(611,9335043359741346840601),(612,117279012911864392695742502),(613,8486470650642897944723),(615,53882311598165),(617,16980353057),(619,66527433523256),(620,626472924403049029917168238768),(621,4026990624),(622,1117024661197520928),(624,76473745650166570382098632),(625,94912114086816708009779233),(627,1522263958689046546),(629,6714970653592272502815),(633,1693472765024043112),(636,139102651064474),(638,1135044010865787060),(642,7890052946971171092316472484290583),(644,7505387898409911734057123105431579),(646,1414162721943052317),(649,9150593915260349186078),(650,1139547611097038878),(655,1540279456911474710),(656,1540279456911376406),(657,1540278906820018198),(660,1121499123834757255),(665,684626311486234648),(671,123709152518301),(676,123314123386405014953541657),(678,1892398),(680,8154397743114857177230),(683,139103993249997),(699,9335174030109896532046),(709,1139539913106366621),(727,1013393482733314071),(729,139100771729565),(736,555396320233986056471815483610283811291146),(737,413),(738,3948067150369521066031),(740,1121522766153752678),(743,13318999609771288756258),(744,123615100291544634567647238),(745,1585320401323098144),(746,1585320401323032608),(748,10551929466763308425241),(749,1139547611097399374),(751,1121514517198987417),(755,824242854582894622),(758,136355885244595),(759,1884387),(760,1139547061341356205),(766,1441220604195176496),(771,626472924366146531271154008233),(780,118210990121095),(784,1621353597059530792),(785,1621361843598065704),(786,139104865886413),(788,1121530462130905259),(791,6369256027706776000641441565368346),(793,131953878859824),(795,1013431426556256402),(796,128657626120331),(805,55616380669045303061651592),(811,129207381745803),(812,32947139636544433371283490),(813,1639378441399271468),(814,123323642009937538569273382),(817,1121523865061089449),(820,1035946125621125267),(823,355810211233259546),(824,32947139636544433706827810),(825,1135039063399309484),(839,563003285104230429),(840,1441220604195176480),(842,29319845682366284872990737),(856,47688082829932397457917331615655370778),(859,112443752373287389384572978),(861,9335174029561348718773),(862,61057211016662830317445259),(863,9335174029561080242357),(864,1116976276981882910),(865,1135041810701648007),(870,1693419988130267224),(871,1693419988130267192),(872,1693419988130136120),(877,13355929156955920621615),(881,1711436585663037500),(888,1053957225595887754),(889,1711436585662906428),(890,1693419986251063352),(891,7870515857365382719099762496520224),(892,53332488683552),(895,1974318),(900,76473708738656327737770163),(902,954879131560116373),(903,424),(904,30790016974870),(905,2028471242300489109506482273075206),(906,4611951761595419590678),(907,1135044010866090200),(908,175925887369248),(909,37783396411922744837668895),(910,14351864145614343323654),(912,14499438098204019736582),(913,14647012050793696149510),(914,14315123789751604543522),(915,14942159955973048975366),(916,15089733908562725388294),(917,15089887040847405711394),(918,3449191),(919,3579082724898160984081),(920,66528238829624),(921,3514655),(922,3547451),(925,118477903405421912725274630),(927,7870322672225898957079418149060642),(929,420),(930,163425615864559321056148537350),(931,3318043),(932,3350811),(933,67797767440828522424378892325744795677),(934,17594266632214),(935,3383583),(936,1441184319908610073),(937,2213825487468602064910),(938,58830784872486),(939,1121530462063755417),(941,14499591230488700059682),(942,1139534415279661209),(943,14794739135668052885538),(944,14499591248083033849922),(945,7785431122),(946,7785300018),(947,3186983),(950,3350823),(951,3186987),(954,53332488618016),(957,463901001343385614),(958,3800385095994014294027),(959,3547439),(961,247603725700719154157431570448),(962,48384350666774),(963,3186995),(967,3350835),(968,463919145969901590),(969,1085491220019650705),(970,3449143),(971,428),(972,927827290380050463),(973,3547447),(974,1000363755031125274863698772038),(975,14362001441),(976,3416379),(977,118761685377159),(979,1117005969499996217),(980,108202661326189092844003375),(981,7932924198948072251536),(983,10470162465),(984,123159127375905),(985,32989308665882),(987,3547457),(988,1441184869798633497),(989,2213825479221526577166),(990,128657893703713),(991,481918149437308975),(992,2957639),(993,14942313105852063088706),(994,15052993570294320398402),(995,3219787),(998,3285329),(1000,58830784905258),(1001,26391433527334),(1002,1116992767172804638),(1003,31738066224962816346259490),(1004,3514703),(1005,10551893420373029634070),(1006,10469777441),(1008,3318099),(1009,10470228001),(1012,136354475212833),(1013,206716307021912),(1014,4026925088),(1015,3449175),(1016,9187559539076192723097),(1017,3514711),(1019,307039356319737415769300418588),(1022,80273610948638),(1025,3514721),(1028,131951194357894),(1029,100063678767134),(1030,10551893412126692425745),(1031,3416427),(1032,62870636662092568835793031),(1037,1121528812863414441),(1039,103366957998188231465033759),(1040,3481963),(1041,63140865388218089759925032312006836290),(1043,355810211233259542),(1044,32989308600346),(1046,2213825487468333629454),(1048,623988277582909994478114914452),(1049,53332220182560),(1050,76473192180279369501622476),(1051,1080982120351064202),(1052,32989308706842),(1058,1080965627676819609),(1060,16107405345),(1061,10551929453568162258970),(1062,616564265785070719723181252782),(1064,68727597662268),(1067,62266542601536204991356950),(1068,1121514516997619865),(1069,1116994972370288697),(1070,30789479956497),(1071,416),(1072,2454431560583041301546289728946210),(1078,1035943925054292115),(1079,100617193595030),(1082,8855473083355740102698),(1084,37480722136060135406370850),(1087,8782530966338077492384473463119886),(1097,130872972157180921396854798),(1100,17044175241230),(1113,1053958323832209555),(1114,1139547609687875765),(1118,436899746691670033),(1129,11585037196439035723823),(1143,11806479189566281744401),(1144,846779546498138282),(1152,9187577558973267247304),(1153,1080990366151114802),(1158,9335151511563212128465),(1161,9335151511563212128460),(1163,8296213655892576140887563882840074),(1165,15089999657227509891106),(1167,65288746528717261354746001),(1170,76473192009122789901680778),(1171,203421664575586),(1173,136351656124446),(1174,2028436574840827119644608366379039),(1175,1053955575053140115),(1176,65289410557456870878118033),(1177,1117024664621359281),(1178,8265069139324829958166),(1179,11807051246232075173920),(1180,136355549462585),(1181,1080959577744703520),(1186,1139534414742790297),(1197,8265105217604838694970),(1226,56826413324833400894414988),(1227,594273483849566670856806195226),(1232,64986551913254707258335368),(1241,8892344039765488893968),(1263,16107307041),(1264,1008919572671488015),(1265,481917599077490714),(1266,15033663521),(1267,131955220144143),(1268,15033630753),(1272,8377647825138995449960361045000223),(1273,1585320401054597151),(1274,8276094665860160089353458796740640),(1275,64987511238522682488291475),(1276,481918149437284378),(1277,544988887064903712),(1278,75263048690874751508447377),(1279,3481959),(1280,61963241226527355190780044),(1281,1053968771675086944),(1282,138550948626493),(1283,3547423),(1284,11142297321521979711530),(1285,12618036865563303231567),(1286,1121528263040491673),(1287,32989040082969),(1288,59380809392170),(1291,1080956830509482038),(1292,11142315338119512449038),(1293,972895730502393991),(1294,15033565217),(1295,1396182408629731366),(1296,66524144861216),(1297,8634112167667311427626),(1298,118211527385238),(1299,1080990368231252039),(1300,103371644007166285533864018),(1301,109416420787237728263987230),(1302,1121523864993988761),(1304,481930244065239087),(1306,3481935),(1309,136349642858526),(1310,120906233110589793607516210),(1311,52895891710510119625957409),(1312,1080963976328077334),(1313,481917599413035034),(1316,69521019991610430659412102),(1318,123705326968862),(1320,10551893411576601034759),(1321,139102114128026),(1322,3481903),(1328,1925166),(1333,927827290380279867),(1335,1040432131183337622),(1336,1139547061341659341),(1337,1396148323769171990),(1340,1117015865104793657),(1341,1139547061006074068),(1342,14315123807345938333762),(1344,120960171851915),(1345,8892344039765488967711),(1346,15975961310911032188942),(1347,1612345298024603689),(1348,824241204979908742),(1349,139102986346675),(1350,1414163272303042586),(1352,139103322128538),(1353,120960373448861),(1355,9335174030110500782264),(1356,10551803340134145040398),(1357,123709018054801),(1358,1053968769124950074),(1359,1053968768856514614),(1362,972895730905047175),(1363,91277847448039477437923375),(1364,432),(1365,1837534625711849512),(1366,1085481871217631337),(1367,1134992876326101023),(1368,128649773473822),(1369,1932087675817869326),(1373,1035930179346415643),(1374,14905446625006609326090),(1376,842274297670213779),(1379,8486322008206566809616),(1382,3449203),(1383,6494024117452704669832),(1384,1053957775351300234),(1385,123709890363425),(1387,1013428127618302105),(1388,65289669010057027776749704),(1393,8633918497494601515146),(1396,2170465435547780508135207559380998),(1398,138555109056542),(1399,3416435),(1400,8634044613675988443274),(1403,11142315338119445266446),(1405,455612715245090992391564951686),(1406,1117021357562339383),(1407,1080990366620311591),(1408,1666400589724663858),(1410,13651730146204387655762),(1414,9150639005139001606187),(1416,13208332681418425950255),(1418,1135043459364593742),(1419,11806461172968749006865),(1420,120960373448851),(1421,16616688715104353277841031299877453839),(1427,118211057508499),(1429,1085491220019675281),(1430,115462613713035),(1432,123708816728209),(1440,129206710821018),(1441,131951059410991),(1443,131956428996641),(1445,8486470663288824971398),(1446,1013428127551529110),(1449,14094540954),(1453,851282596235452572),(1459,138555176919241),(1460,129758144315562),(1462,1121523865061097589),(1465,1139547610493149365),(1467,68727597629496),(1468,1914056233065988110),(1470,8486326530506415587462),(1473,1135044010866049236),(1474,123709555318944),(1481,10551803340134145040406),(1484,1121530462131003561),(1485,139103993176218),(1487,139104597319868),(1495,1121520016703504534),(1496,139104597278893),(1497,1053963273178300620),(1499,1441220603993653277),(1503,1504253408134668358),(1504,1116992773615460380),(1506,12987052816778052313120),(1508,100954161410918086504693774),(1510,53330273763357),(1514,68723436552224),(1515,68723436568618),(1516,53330005327897),(1517,123709823778849),(1518,8486475169637500305608),(1520,1121520017039089872),(1521,8486331036855090659496),(1524,130307229155533),(1525,118211594018951),(1530,1121528813467697368),(1532,891425031574011810672575840326),(1534,842273197286178962),(1535,115462278439051),(1536,11437373169657520209951),(1540,544988887400448032),(1546,1139544860908806301),(1549,203426094538802),(1550,203426093613138),(1555,118761685434439),(1556,465561775366858298187848461682597985271839),(1560,10552235715936553009183),(1563,1135043461646057528),(1564,14462706768234112671750),(1569,37480722140563735033741346),(1578,1630361895557636173),(1579,130305953980587),(1580,1378133375638200343),(1586,120960642089162),(1589,10551893420373096783894),(1590,8634040113378721489070),(1593,14765211723),(1595,15906521293),(1598,8634040110076361064586),(1600,1139544862318362829),(1602,837770147146154130),(1603,1121523315238314134),(1604,1639378441399263276),(1605,1121530462130856089),(1606,1540278906014392339),(1607,1135044011470029001),(1610,1139547610761617589),(1611,53199119357155448965939336),(1612,1139544862318100653),(1616,1441220608355901472),(1617,8296213655892576140887563882962958),(1619,1666400588180938805),(1621,13208413748962376736809),(1622,10551929453568162258958),(1626,1338782651207984607975840436797446),(1632,76473708756678421285077164),(1634,1121515066753458342),(1637,1121520014622720153),(1641,14020966716625668972576),(1642,14315123789751940145186),(1645,86441406191729420733243409),(1647,14905419600110645796898),(1648,102816485294234),(1652,139100771664029),(1654,14765605011),(1655,63476206430597398605807754),(1658,70427603630808318149271692),(1663,7933036814230610911367),(1666,1666395640378646583),(1672,98416425255046),(1676,842273197621723275),(1677,1040432681274695830),(1678,1396148323836420134),(1682,2089335797133173826439968242941962),(1686,29922832695026112912244742),(1687,128107534688406),(1688,16443482301),(1689,69520097640890996886749327),(1691,139101778190490),(1692,117661301424274),(1694,8486511180284925698087),(1697,1139531665762648237),(1700,117658080133195),(1703,113259361722383),(1705,12322888959833724805134),(1708,108816532386240517144068136),(1709,129207717437594),(1710,927843788289327131),(1711,131953878859803),(1712,8264843959344266731547),(1714,10551893412126692392977),(1717,837768498281513018),(1718,842269349062525062),(1720,1139547061005811892),(1723,127558852591782),(1724,657601420891791393),(1725,569517405434975541838115930262),(1729,24830951459),(1730,12322785372643577421855),(1734,123709823385689),(1735,4036603678768488501333539082732380446903304226),(1739,9187577558973266985127),(1741,120959836332171),(1742,129207381500043),(1744,1085466478122246174),(1747,53332488683545),(1748,8597218685024632193230),(1751,837770698043064486),(1756,1085491219280551951),(1763,927841582420713487),(1767,1612347497450889254),(1769,9298194954321929101383),(1770,103916131229846),(1771,75264635363083714307678375),(1772,14094123083),(1776,1121523314298642585),(1778,1612416766884765734),(1784,138554908500148),(1785,138554572218485),(1790,123615100178952994481725446),(1792,120959836577949),(1803,968374535332282392),(1805,968375087236792467),(1808,1035941169831927838),(1814,927840490828922958),(1815,8486430115490425069607),(1816,837770698042949779),(1822,8633913996085943459883),(1827,1139547609688113333),(1829,1035926881885814886),(1830,1139543208419590174),(1831,9150620988537844391975),(1832,100949106358957323512569887),(1833,11437373169657520111647),(1834,3367548648892260790728930442054176270729756678),(1836,1117021358502240355),(1840,837770698043023529),(1843,96723363782084074471358512),(1847,122408351372412926619615298),(1852,9298001285247925452954),(1861,129207381909651),(1862,117570471193471488694116358),(1865,1139513521673158810),(1866,59485386955573298366970991795922845730),(1872,131953878032435),(1873,2028404384168196360188290884845583),(1874,20771215915288153484462606280588328994),(1876,117570471175457090184601610),(1879,10884029392041627942946),(1880,9187527987488173162550),(1884,1747464832456163372),(1887,108816532174561988472799270),(1888,6288294709540321106910483858055195),(1889,245128752427198072621331791882),(1899,1602473784304346536324238242103311),(1906,86441406191725022686732313),(1907,1139547609419391129),(1909,1139543211641512124),(1913,1139543211641364653),(1914,1116992772810154000),(1915,139102315061402),(1918,138554572505149),(1919,123314123386407213708361757),(1925,132504976441422),(1932,76472675437228434505547921),(1934,2535548817784198423396314847182882),(1938,7859033637662647066764),(1940,76472675473257231524511897),(1941,126450683093025),(1942,65288783476248604570755222),(1943,16949685320931284633034605010952142854),(1947,13208332681419566997542),(1951,131953476337832),(1953,72538648572195291275821096),(1958,13208350699117684908079),(1961,1080992565912002603),(1962,927843781712404495),(1967,708163969013839111175342243872),(1968,1135039057962475613),(1972,9298212957725321977899),(1974,950361788238839958),(1983,7896044216647773003834),(1987,13355924640160543039530),(1994,139103322112160),(1995,842273747645841542),(1998,123709554950301),(2005,15975362285431414972430),(2007,1117024664017354841),(2010,968376736571383955),(2013,16106922017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2501441 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd4415880590351 0x335466f88e91d52 0xc7c19880d50602 0x28843ca8a550e66) (w 0x1d0c387879709ba 0x24644dc82a115fe 0xc49c89d312a2 0x183421586cc863f)) (q (w 0xd9c730442b8c3a 0xd610480348a17 0x1832287cc5714f5 0x2442288c5f70bea) (w 0x14760f381ed1e6e 0x127c39084ad1871 0xf5c3ec81150936 0x26aa292c0030f2e))) (q (q (w 0x14ae2c785a1097e 0x277c0e1827b1355 0x94c6c2427b91d2 0x153e16e84da84a7) (w 0x1ccc2b2c2a51531 0x23a43cb86331052 0x212416e88c912ce 0x8f458d8a988acf)) (q (w 0x18cc39982e104fe 0x1d343d988290a9e 0x23a44dc89190f2e 0x212416e88c912ce) (w 0x574067854f8006 0x2b8a2b4c16f02ee 0x3bdc4ea456b83e2 0xf1477b82dc8adf)))) (q (q (q (w 0x201c3db8951037a 0x18821e2c9d3097e 0x124c41944bf9032 0xf5c0a585718f0a) (w 0x70c4ce88a90216 0x357c3d945739356 0x4822bac96705ba 0x168c1b489ab0d0a)) (q (w 0x75c41885ab07e2 0x2c0078d1101c6 0x3c42b48ef705e2 0x2bec0ec836e8af3) (w 0x136c3ec83471aa6 0x1a144c689c70f2e 0x3c68880e30402 0x8941a1457b8016))) (q (q (w 0x24c2bd8f3f108a 0xe842bc888513be 0x15a42ba8ef713aa 0x2c0078d1105b6) (w 0x26744c6896701e2 0x274a2bac8e905e2 0x16ac1f8885106d2 0x275441883a10b1e)) (q (w 0x14344648ef703ae 0x217c55487a1150a 0x23a42ba823113ce 0x344407182db0ad2) (w 0x259c078800b001e 0x163c39742f185e2 0x275454885871356 0x23a46af80930752))))) (q (q (q (q (w 0x22144c689671192 0xb0c75243a9835e 0x1eec21d86950582 0x26ac08c80930742) (w 0x3bdc0ec88e913aa 0x221457d81af0752 0x15a44dc89190016 0xc4a8898d12ce)) (q (w 0x75c19a88c88583 0x212419a43a9835e 0x54402284bd1192 0x344407182db0752) (w 0xcd6474800b001e 0x21244d5858f0789 0x3bdc070858713fa 0x46419a89d503be))) (q (q (w 0xb6c2b482c111d2 0x2c0078d1101c6 0x3fc4a8896701e2 0xbdc18782fd0406) (w 0x2b4207fc99d05e2 0x3c400785690d02 0x1ccc2ec88e88583 0x22a416082310f2e)) (q (w 0x3fe4c6899d01fe 0x15a400581e51695 0x2c0078d1101fe 0x82c2c340ff81e2) (w 0x2c0078d1116a6 0x1c9a160c0f10ad2 0x30041998321043a 0x90a178c0030232)))) (q (q (q (w 0x27344e387d11ea6 0x3c42c6844b1682 0x3fe07f86830ad2 0x22a217bcd5f0a9d) (w 0x14fc4d5430f8376 0xc8647488490386 0x6a41eb81011191 0x337c1f88351030e)) (q (w 0x1fb437b83471152 0x33c1cc84db0f72 0x213c66989b91232 0xc2c785c30f5a) (w 0x57c14587ec8203 0xa9c0d386450692 0xccc04e80970552 0x208408c8c01195a))) (q (q (w 0xc3a187950e1e 0xdcc4dc891911d2 0x26720afc7970e66 0x8c4190815f0416) (w 0x33c5a089cd0d0e 0x2c0078d1105b6 0xbd44a88b531632 0x3c407f858d0896)) (q (w 0x4641eb415f8ad2 0x23c408088e8830f 0x61a080c23112a2 0x4020c3c8e913ce) (w 0x38c34087970e66 0xbd45a982f31632 0x57c19089d515a2 0x3c68880f101fe)))))) (q (q (q (q (q (w 0x8c2071c5690016 0x38c13a8101830e 0x2b4417a89510642 0x15a4078800f02be) (w 0x38e160899d01fe 0x267417a810112a1 0x1a0446489ab039a 0x2b440718ef71522)) (q (w 0x15a4078800f02be 0x952071c2c101fe 0xd1c0ab86e713fa 0x174c26d85350296) (w 0x170c3ff89ab168e 0xe2c4ce40ff8732 0x263429a8b270b1a 0xe5c33f86290c9a))) (q (q (w 0x1e5c3f989c70722 0x4062b480e30cfa 0x148a0a5c67f13cd 0x289a0abc7550656) (w 0x137c35381570d0e 0x112c593858d133a 0x217c05d87f315de 0x1a144e385eb0f2e)) (q (w 0x27342b58ae312a2 0xe5c12c800f0202 0x15aa080c56901c6 0x38c20abc00f05ea) (w 0x1bcc1a386a91bae 0x26ac1d083d30242 0xbdc77b85a313aa 0x2ec7a9823111d2)))) (q (q (q (w 0x271c2e185eb109e 0x27342c780cf0016 0x1a0c4b385691682 0x1634225858702ae) (w 0x22ca0d3c5691682 0x29220e6c6870cfe 0x956075800b0d06 0x295457b8ea30fa5)) (q (w 0x952145c0030e1e 0x1a9a12ac1cd0d0e 0x25441738683027a 0x273442f8aef04aa) (w 0x19fc0e6896709be 0x15ba0d3c1a7027b 0x24644748d5f009a 0x290c00189671372))) (q (q (w 0x8c40d3895105ce 0x15a409e8b41139a 0x6ec38a41a792ce 0x1b420e6c34d0212) (w 0x9564e98faf1be6 0x69a160c52b13a5 0x9ec18741a78d0e 0x69c09e832084f7)) (q (w 0x40449c42f589b6 0xe441cc8d3105ea 0x4f45a081571632 0x4060af81a70ad2) (w 0x4f62b480e30721 0x4b41cb825910e9 0x4044c6856903ca 0xb0458c412d8542))))) (q (q (q (q (w 0x22a422180f71cf2 0x267408c8ee512a2 0x40c079831d025a 0x1ffc09e88e9104e) (w 0x26343cb87330b86 0x4b619085690202 0x3c0968cef0461 0x2f22096c5690202)) (q (w 0x26742c4867d0896 0x8c44f387970fb2 0x2124656415f860e 0x8ac12a41a792a2) (w 0x192c0a9834706da 0x80c2b483c903ae 0x274a0f2c0430402 0x34c4063852b01fe))) (q (q (w 0x57c07088490b1e 0x3ac00581e5077e 0x170c42187ff01ca 0x17644548aa9150a) (w 0x8c4474813d13ce 0x4b4277899d060e 0x4044c687970e66 0xedc0d340ff8ad2)) (q (w 0x2674075813d1baa 0x1e5c399812d09de 0x40411889e711d2 0x3cfc138839682bf) (w 0x15a418380ff02be 0x81c1dd8e7881ff 0x195413f8644834f 0x359411e8783092e)))) (q (q (q (w 0xb2c1508bb707ae 0xedc0af88c91092 0x27540d38f3f05fa 0x4f44dc89190616) (w 0x208439985c30f5a 0x46429189cd0e1e 0x23a407f815712a2 0x4b4277899d09be)) (q (w 0x4044c687970fe6 0x61c2a6415f8ad2 0x7943dc88a8830f 0x61c42489df077e) (w 0x4642918a2702be 0x23a407f815712a2 0x3ac26f813d0732 0x4b4277899d01ca))) (q (q (w 0x1fcc2e188430f5a 0x38c2b481010f2e 0x3ae2f589cc81cb 0x209c11886851205) (w 0x2634454810b0376 0x1c9c3ce40ff933a 0x59c04f869f025b 0x84c2a1854513fe)) (q (w 0x1e44387874d07ae 0x26e448c89c7144e 0x4f6001810b131a 0x59c04f869b0259) (w 0x3fc2a1854513fe 0x1c3c3a683d70426 0x271c513813d0f22 0x26344dc8919019e))))))) (q (q (q (q (q (q (w 0x42c07289670202 0x23a445481bb133a 0x209c11886850006 0x2634454810b0376) (w 0x3fe4ce88e90202 0x33c17b81d9078d 0x3fe07f80e50ad2 0x4b647485731319)) (q (w 0x12ac2048bbf0ee9 0x1ca43b5848f0442 0x59c04f85710e4e 0x1f64413874d07ae) (w 0x70c09ec0030f2e 0x1c443ca83330472 0x26e448c80cf0e86 0x40407f89ab131a))) (q (q (w 0x464072896705ce 0x21120abc8e9133a 0x11432582b9192e 0x279c542887f03ae) (w 0x3c00582310162 0x48c47489b91232 0x110c09040b18006 0x204500415f94de)) (q (w 0x2c402e89e7150a 0x3cc0af84ed0462 0x70c55482f701ee 0x4b40ab89510246) (w 0x33c00580ff1356 0x23a407281010ad2 0x112434840b181c6 0x386c07b89d5068e)))) (q (q (q (w 0x20dc17b80f31dee 0x38c2b480cf001e 0x170c3d680b109de 0x2902079c0e512ce) (w 0x254447488a90212 0x27dc07b82f681ff 0x15a406780f301fe 0x13bc07180e512ce)) (q (w 0x76405740b18162 0xc05a8230815f 0x38e0018ae8819f 0x1a079c0030e45) (w 0xc39340078006 0x406001872881ff 0x1fda0abc003122d 0xc3e1415f8006))) (q (q (w 0x69e0018a7c830f 0x1d820f2c0030f89 0xc38e42038006 0x8ae00187208443) (w 0x174212ac0031851 0xc69242c18006 0xc1e001886085eb 0x39ba187c0031bf9)) (q (w 0xc72a431d8006 0xcae00185c08643 0x3aa219ac00306a1 0xc74643518006) (w 0xea60018efe8717 0x208a1e2c0030e89 0xc65143c98006 0x10ee0018ed687e3))))) (q (q (q (q (w 0x1522224c00310fd 0xc4f844bd8006 0xaae00182aa8a57 0x24b2059c0030165) (w 0xc247453f8006 0x150e00189f4891f 0x1ac22a2c0030e95 0xc05a45498006)) (q (w 0xd860018360816b 0x5fa2a7c0031969 0xc046417f8006 0xb8e00182e2811b) (w 0x3c72251c0030945 0xc24e45698006 0xe001804c893b 0x2bfc554879b0661))) (q (q (w 0x6a2026c9510462 0x21409f456b8922 0x10de23e8436827f 0x11f64dc8919019d) (w 0x219c46088b10169 0xde61bc82ac8adf 0x1dfc0d485738e32 0x1e5c55487330f6e)) (q (w 0x287454187ae8aeb 0x15ee33c85668af3 0x15fe343823102ba 0x34e22cbc1631051) (w 0x9222ccc45f001e 0x3c004858d002a 0x16c634185a588be 0x16922bfc6870afe)))) (q (q (q (w 0x2240a745a582e6 0x1a1c34185a4829f 0x11f4474457f8afe 0x169650e893a88fb) (w 0x237c48389a3019d 0x1c4067c12110f6 0x16941cc839304de 0x78a2d2c009143a)) (q (w 0x1b420a83630262 0x540048b7d0b4a 0x2d3418a41e38d06 0x13a433c81e28b4b) (w 0x16245ff80150b4a 0x15fc22e817908be 0x50c06741e38d0e 0x1a1c33c806d0a62))) (q (q (w 0x11dc16c86830b42 0x294c27c8589002a 0x11740bc8bff082e 0x33e0f1845f0012) (w 0x10f429641e38b62 0x15f406384150aa2 0x5740b9857a85b3 0x1a1c067823103c6)) (q (w 0x2aa43db82ca819f 0x16242d085a30f5e 0x8c422f86791686 0x11f444241e38d0e) (w 0x19e434381e3143a 0x19e40c2884883c7 0x137223bc45f0b12 0x1b41b18131140a)))))) (q (q (q (q (q (w 0x140c0c280c70d06 0x117c00484771502 0x2cb40f18679019e 0x4c40d8831e88ef) (w 0x1a0c06384a706c6 0x11742c48431038a 0x24596801508ee 0x19e411880cf08be)) (q (w 0x105469c41318d0e 0x3c09883f500da 0x5a2036c1e308be 0x4c6036800f0012) (w 0x2b4c2c2802d0bc5 0x117c0d785990262 0x2a02016c06d014e 0x117c2c6800f0c6e))) (q (q (w 0x163400a85a4814f 0x29e22f8a81014e 0x14d40a786f91a79 0x19e4252853117fa) (w 0x2aa43bf8067001e 0x16242c786830cfe 0x1b43438231019e 0x5422f80a7005a)) (q (w 0x3c69c845f0b1a 0x4644a8401588be 0xe6416c8706805b 0x1b6c1c089550ca2) (w 0x253c71e862f127e 0x1940b9815d153e 0x217c4078aa90e6a 0x19fc067801502f2)))) (q (q (q (w 0x259a033c6870462 0xf74463406d9486 0x254033806d12ca 0x5cc0ae874d005a) (w 0x19fc33c86870462 0xb6067801502f2 0x23544738a4311ad 0x1b6174833280cf)) (q (w 0x19e403388490059 0x1a1c11880cf0cfe 0x540bc817302ba 0xaac4e840158d06) (w 0x57a016c9211382 0x27cc5df853b0a6e 0x1ffc3878a350eea 0x40c0d540678b86))) (q (q (w 0xc3414287d6814f 0x135c1e98233095a 0x33e0e189fb0e62 0x4c647681c3135d) (w 0x6e4456855b1709 0x26ba0a7c1af0262 0x23b455781c3021a 0x53c0dc88ad00c6)) (q (w 0x53c0df8888829f 0x27fc387414f91da 0xe6426d415f9b9e 0x10a4237871282d3) (w 0x6e62b883d68363 0x8cc1d8835b0e49 0x170c3d68ca10fda 0x235c2ec8896838b))))) (q (q (q (q (w 0x323421d41e392b2 0x357c2b342d98812 0x99e2278266861b 0xd8e06a82e105e9) (w 0x1efc069839b05e9 0x28421b1c36313c6 0xe061d0839b098a 0x13ec36d86f30cb5)) (q (w 0x1ad436787310c12 0xbd441281a706ae 0x1efc4fc80d90442 0x1c3c41085c3109e) (w 0x1c941a888e887bb 0x24644dc89670736 0xdf402c837e882b 0x9ee13d884886ff))) (q (q (w 0xec404442991d2 0x75c0aa815901ee 0x1ecc193874c82ab 0x27fc566840a864f) (w 0x1d0c11985eb073a 0x28845ea87ed0e1e 0x10c648c89b9139a 0x28fa21dc2210e49)) (q (w 0x70c46b445d8152 0x1fc1e1819688bf 0xdb40e0815a832f 0x20440398d7882b7) (w 0x1f740e981af0192 0xcf42e58a1d08ba 0x2842064c5cb143a 0x1f7c25b41d385c6)))) (q (q (q (w 0x5fc3f6445d8406 0x2acc3cb417f8766 0x1e6c55443b38812 0x11de750895088df) (w 0xda23eca2d1119 0x11a43ba44a58b1e 0x1e5c3ec84ab0936 0x126e18083de88d3)) (q (w 0x3fa253c2ed06aa 0x16c08044b7820a 0x140e115873a89f7 0xe6c1ce82370f05) (w 0x14b60e38a21143e 0x209a2a8c4491551 0xec18c45678212 0x21443f445718252))) (q (q (w 0x32616680c88af7 0x21ca166c46f1a39 0x8ac3e4446f8592 0x16662ad8f9c8aff) (w 0x4a2d2c3511131 0xb320cbc0f7032e 0x158477342cd8432 0x1c941c585a48b63)) (q (w 0x98412d8211042e 0x2aa43bf82ad055e 0xa6e22d829a84b7 0x26a44ae8fab1551) (w 0x279430c81848b4b 0x2142f245b593d2 0x2f6c042c1af0b6a 0xd040c1800c8b6b)))))))) (q (q (q (q (q (q (q (w 0x35dc214867505a2 0xa64018802f0252 0x1dfc5f585810916 0x2a411881751552) (w 0x21406280890572 0x27940318081019a 0x28744f4803b035e 0x1a5c499402f8b6a)) (q (w 0x2fac2c0848b005e 0x3140668561010a 0x6bc4f280630102 0x16d450e89e90076) (w 0x2a616880ec805f 0x64c07d8295001a 0x204066802f1402 0x279404281af00c6))) (q (q (w 0x16d44f48a1d0076 0x3420d8ad8805f 0x216040807f00ba 0x3f404287a30189) (w 0xbc2b8815302b2 0x279450e81290076 0xbe0d785b513d2 0x2572042cf2b134d)) (q (w 0xcdc2f0429588be 0x73c50e87af0ab6 0xcde0178441035e 0xec4f4803d0fc5) (w 0x16641f54337866e 0x2dc2f04341835e 0x156c18c81530682 0x2c0d783eb0252)))) (q (q (q (w 0xcf421440b7866e 0x4a40a980fd0633 0xbc4f289e9066e 0x4a605b81af143a) (w 0xc620a9c67d0f79 0x27a450e81290aaa 0x1612017c02f016e 0x47a05bc4ef02de)) (q (w 0x279401780b71b36 0xf5412d8230816f 0x1bcc16486bd0612 0x213c0cd819904b2) (w 0xb9c2e187b317ae 0x241c4d188df0742 0x4a650e829513ca 0x53450c81530109))) (q (q (w 0x33411880890572 0x6bc19e80c9018a 0x2794017811f00e6 0x3eec50e89e9008a) (w 0xa540948aa90efe 0x8c2064c02f023e 0xae45b481210b4a 0xa6422b8089014a)) (q (w 0xda406280cd051a 0x56451280110832 0x4ac0c1891f0a62 0x163c0d780c90626) (w 0x1cc2d580630b4e 0x28744f48185008a 0xbc08f8173016e 0x18c49840a593ca))))) (q (q (q (q (w 0x29409280f7030a 0x27944f480b70b56 0x11ec0a740a5943a 0x2de4f284ef02de) (w 0x47c0b98d370261 0x279401780a5016e 0xb1c1238256814b 0x30c19e843f086a)) (q (w 0x1740088045018a 0x116c07d80fd1e32 0x540b9846100d2 0x47c2d68073004e) (w 0xbc0d780b70262 0x29450e89e513d2 0x11418c80c4804f 0x1a422d8f2500ba))) (q (q (w 0x27944f481af00e6 0x1142404069943a 0x20c2022c5ab030a 0x27dc02281910622) (w 0x1a408f80f709de 0x27944f4802f035e 0x47a022c6e9143a 0x9c022817302de)) (q (w 0x9e01789e5014a 0x168c0d7855b0bc1 0x11601383e9004e 0x1a63f184550f5d) (w 0x2022013c027008a 0xf3416440458162 0xf0400840a59072 0x6bc56b40b78786)))) (q (q (q (w 0x32639581e48187 0xb1c044814d0461 0x50406680c50572 0x562062c07301f6) (w 0x4a602180cd049e 0x3ee07d83b70319 0x5c413783710719 0x1fc1dd8995023e)) (q (w 0xbc0d782070402 0x28744f289e9004e 0x21bc0a480cc8283 0x64c1c6812b123e) (w 0x10c0d7802701f6 0x526168818a819b 0x5c42af829b00c5 0x53e4f2802713d2))) (q (q (w 0x27a4021814901d9 0x279450e81410022 0x4ac48f4149835e 0x56c2c7857a82a7) (w 0x27a402181af056a 0x3140424159943a 0xc4c21a84190252 0x54c0ac80fd00ba)) (q (w 0xefc0a781490262 0x50400880cd0732 0x5c407d8a1d001e 0x6bc01389e913ca) (w 0x31402380ec818b 0x5240ac80fd00ba 0xe641df8131029e 0x440078a1d019a)))))) (q (q (q (q (q (w 0x27a44f2817101f6 0x3e0a081af004e 0x10c00780a9159d 0x6bc0b880fb0022) (w 0x28744f289e9004e 0x93c1a9400f8282 0x63c00980431342 0x5b409280f701f6)) (q (w 0xbc0d7800f023e 0x28744f289e9004e 0xbcc07c400f8282 0x24c4021805d0026) (w 0x12040b6812501ee 0x1cc040811f00c6 0x279450e8141001e 0x9c01781af13d2))) (q (q (w 0x3c09d83ea801f 0x4c06183e08027 0x134418a402f801e 0xf84128800f005e) (w 0x1eba009c00f0026 0x9c00780130806 0x6fc495400f835e 0x28b445440139dea)) (q (w 0x10944744027868e 0xbe1a68a0f12ce 0x114a021c5cb0f79 0xb02023c0f30f9e) (w 0x7c3aa4063813e 0x16c05d401d803a 0x9b411840a980b2 0x3160bc82d68187)))) (q (q (q (w 0x1be2066c34709b5 0x16b445f40f9894a 0x261447f81b081f7 0x7c0dc86f91066) (w 0x147c3a683d700a6 0x260c29087970fe6 0x7e3cb87910fe6 0x7c4c481b9134d)) (q (w 0x14c710878480a7 0x6a402d83b280a7 0x12b450580ef0132 0x281c3f78a35177e) (w 0x1c3c37c8833022e 0x10243c88aa90e86 0x4961b58f2c81fb 0x256c4af88f701f9))) (q (q (w 0x29ca094c96912b2 0x26e407e41418232 0x1cb428e8faf138e 0x336c44041498e86) (w 0x4a446b414f929a 0x3f44a1412987b2 0x4644a4811911e6 0x884409405380a6)) (q (w 0x56605a887682a7 0x11220adccd50389 0x5b655482311686 0x1e842e187ad0981) (w 0x79c158417190be 0x3abc197418b83d2 0x63e6508cd4831b 0x26f20d8c3a113f1))))) (q (q (q (q (w 0x151c0f242478fd6 0xe6c2238222849f 0x33543b486210d5a 0x884115881903ca) (w 0x95e15e80210202 0x254c4eb83a11519 0x9b61ad823284b7 0x25a41168b7712d5)) (q (w 0xa362c7885084df 0x108c3d883850f31 0x4c40d887bc8533 0x19bc2a641b18462) (w 0xbce1a88724856b 0xc4625585950ba9 0x1cac18cc4bd0a85 0x20b2197c31106aa))) (q (q (w 0xd641aa822319be 0xc4424e8542866f 0xcdc34887b51006 0x1411580ff0ed2) (w 0xd7a19bc3a1020e 0x2f521a0c2e1065e 0x23fc4c8838b031e 0x63e051809d130a)) (q (w 0x1dca1a9c3510119 0x12c2134c26901fe 0x20cc50387d90a6a 0x123a1b5caa90f2e) (w 0x27c3ff82c10622 0xf5c0dc85c30e9a 0xe3620082528373 0xb221e0c0e110cd)))) (q (q (q (w 0xfa61898a790232 0xfae0d78b2b0af1 0x4e189801308dd 0x5cc2c3829b01cd) (w 0x1ffc197869081cf 0x123c2a1429b8f5a 0x1432211c1570837 0x25a44a988cb05ce)) (q (w 0xdae257836a886b 0x2bda21fc35b0f05 0x5944dc89cd04ae 0x15d40c5846902ce) (w 0x28c15a8827178a 0x1ffc554877f0c0a 0x259c4d5898d0b86 0x19f4342823113a6))) (q (q (w 0xfa43cf42578cee 0x26aa1f4c00f052a 0x95c0e184418cee 0x7942a3854284af) (w 0xdf2223c311178a 0x1dac111445384be 0x1fb404e83350642 0x3cbc14544578aea)) (q (w 0x98c1ad835708ae 0x95e341825688af 0x5742258f8713c5 0x137c13181df03a2) (w 0xe7c193823e83a3 0x77e2e187ad02c6 0x1d32193c1150355 0x402031c3d700c6))))))) (q (q (q (q (q (q (w 0x117e0318115021e 0x353a237cdb90dfd 0x1ccc0d58857007a 0x26140ac403d8f2e) (w 0x13a41298d8303de 0x14c4297840109be 0x1d0c56685dd0952 0xd741f041598b42)) (q (w 0x56429a855b006e 0x5662d0803d0206 0x6ac42b810d1a9d 0x2632086c7970e66) (w 0x12a4086851b04a6 0x43612b85350bba 0x209c6a782511135 0xe2c66a42538356))) (q (q (w 0x6a42b9818b08f7 0x28c128821e8903 0x45c2408d4f033e 0x91c01b835704a6) (w 0x5641ec84c7021a 0x170c42187ad0b42 0x2aa43bf87970e66 0x1a14118896713a6)) (q (w 0x1d32086c2570cee 0x170c3d681ab031e 0x2bda0acc7970e66 0x273434884570042) (w 0x62c0b289d51372 0x4340ac89e70352 0x1a1411889d312ce 0x1eb4399877f0cee)))) (q (q (q (w 0x18142e187971552 0x3e520acc67d0646 0x168403c81a3121a 0xa3c0b986f0831f) (w 0x168c2f185e1078e 0x3c0da88c90347 0x95c33e8677035e 0x6f20acc68302b2)) (q (w 0x19dc2e187ad021a 0x354155410d82b2 0x2e4c4a488f305fe 0x8f40b181df0a1a) (w 0x281426d87ed1782 0x2aa439a87970e66 0x436341810c837b 0x4c1648455112d))) (q (q (w 0x6fc0dd83131272 0xc4c007879f0232 0x95c086867702b2 0x19bc53589f88027) (w 0x5661cf8596821b 0x1624281858f0975 0x19bc0ae80a901a6 0x118c33d8231104e)) (q (w 0x4a400480170a2e 0x24fc4b18a9d0092 0x25644b4895d12ca 0x86c1ee412991ee) (w 0x98c57b8bc50702 0x231c46588c10576 0x59c234818b0aea 0x19bc0518abb02c6))))) (q (q (q (q (w 0x170c42187ff0026 0x432128caa90efe 0x3582086c98b1aba 0x436086866f04a2) (w 0x189433a81290dfe 0x28c466a42518026 0x12411089bd139e 0x118c06080090046)) (q (w 0x5942ba85890896 0x19bc051815d02ce 0x360c3cb87d9104e 0x2842129c743159a) (w 0x262413185eb160a 0x1d0c56682531316 0x1202129cbb309be 0x27845188af70436))) (q (q (w 0x94c4d489a3134e 0x2ecc26f867b0462 0x170c3d682510b5a 0x2aa43bf87970e66) (w 0x4c31286750252 0x9fc406843e84a3 0x58c11f83a302b2 0x1eb445b810d179a)) (q (w 0x1cd43cb87330b86 0x25244a189471552 0xaaa086c8f312a6 0xf4c508835b06f6) (w 0x1c1438083990ca2 0x1a8417582e10d52 0x16b45d984df0d4e 0x23cc4a78a9f021a)))) (q (q (q (w 0x25344a3894912a6 0x1d0c566812904a2 0x43600986250cea 0x1cac0c383a905a9) (w 0x1a8a094c3ab03f2 0x4a41da86af0602 0x3e465582850a8e 0x2a7451081c7178a)) (q (w 0x25a44ae822d12c6 0x1ba44af88f712b2 0x170c3ff87ad0646 0x8b63a18acd0e5a) (w 0x874133810f0875 0x12cc1cd839d042a 0x2f040e38a1f0bd6 0x231446388b11182))) (q (q (w 0x170c3d68323086a 0x2aa439a87430f2a 0x272210ec1df05ce 0x136c0e38afd0bd6) (w 0x1a9435487050732 0x1eb45d984df0d4e 0x9463a18acd0b86 0x9442d6821d1175)) (q (w 0x189411682e703be 0x43433a885f101e 0x8c2086c6790026 0x142445f421d890e) (w 0x122116c15d02c6 0x2640d44251815a 0x95e086896684a7 0x140a0a4c14907b1)))))) (q (q (q (q (q (w 0x12040b381650ea2 0x8c441389e70cde 0xc8c024801704a2 0x1e5c39985c30f5a) (w 0x24644c68aa90efe 0x1052128c5171372 0xe7410a880d02ce 0x71c2598d1d0a5a)) (q (w 0x2844a8893908ee 0x26e44e3814904a2 0x170c3d6898d1232 0x1d0c3ca87970e66) (w 0x4344e980a18026 0x85633f814984ae 0x85610a810d1355 0x310a128c2eb05e9))) (q (q (w 0x28c414184c504da 0x160c2c484df02ba 0x2ec321844b08d6 0xc347a985eb0b5a) (w 0x1ba448c89c7139a 0x217c4078aa90e6a 0x1a1c118896713a6 0x43410a81490026)) (q (w 0x1b8a086c10d1356 0xe2c39241498ce2 0x274c33f80a0842b 0x19d44d5867512ce) (w 0x194c25184b48143 0x111c0e280d10eea 0x1e3c3c387cd063a 0x1dd212bc78b0f1a)))) (q (q (q (w 0x15a42a3830708e2 0x32ac13786cf0762 0xbb4191834f038e 0x10ac35180dd04ae) (w 0x1cb4566880f1942 0x217c3db88031086 0x1e5c3b185c30e86 0x258c54e8aa90d56)) (q (w 0x23dc4b4896512d6 0xaec32d425792be 0x28c1c58575104a 0x19e44c8426d8cde) (w 0x1b6c05d846b04da 0x5c33d82311ed2 0x27442f589210092 0x9be42f880f1396))) (q (q (w 0xe6c1ce810f0419 0x1c4460086a70d46 0xb9c1a781c71956 0x1cb4566826f12aa) (w 0x17ac3a187b70f36 0x270449089d11552 0x28412b89cb13ae 0x1a8a106c013021a)) (q (w 0x24744de83a70682 0x97c32a864284df 0xcbc359835e8507 0x9be48e89bd04de) (w 0x59417082f50515 0x2c344fc87bf02ce 0x273c48e89bd0462 0x9bc343898e8517))))) (q (q (q (q (w 0x8f43a18acd0646 0x9be5ea83a109b6 0x59c39283530f05 0x9bc4a9825b0692) (w 0x8f4141828b0542 0x200c4278735101e 0x217c5ea84db0e66 0x1e5c2e185eb1552)) (q (w 0x26f448e89c9139e 0x28412b820d0742 0x52212dc013021a 0x213c2ca835706b6) (w 0x170c5ea871b09b6 0x10ea0a4c9150742 0x1efc0b3816503d6 0x52433d823113f2))) (q (q (w 0xd6c37185f90512 0x2f5426d884f06ae 0xe8402480170b86 0x23cc21580c884df) (w 0xe9c54f894d1292 0x16441a7835706b6 0x210c427872d0b2a 0x1d0c38d84db0292)) (q (w 0x9bc35583a10b86 0x95c106825b0d56 0x526009810d0142 0x271c7a185eb0855) (w 0x16542c88289139a 0x1aac650871b0dc6 0x2f54348823d13a6 0x213c39689d50742)))) (q (q (q (w 0x170c3a187ad1086 0x43400982570292 0x13dc06441498142 0x10ac1d3823d18aa) (w 0x203c26d88511942 0x1eb4421884f0e5a 0x217c1d08bd50ec6 0x26bc35585c30e86)) (q (w 0x241c4d189ad134e 0x52450189a912ba 0x286009810d0142 0xdd43218c890175) (w 0x1cac415883f0d6e 0x1d0c566839b073a 0x5260ae8a90821b 0x83612f82890c85))) (q (q (w 0x1fb4106867b0515 0x24744de8a87021a 0x1cb44e489cf0bd6 0x95e4b486750e86) (w 0x434120823702bd 0x96e2f584db0466 0x273c42f880f04ae 0x272448e89bd0cea)) (q (w 0x95e4e989690026 0x97e46283851149 0xd8407f808b0351 0x1e0c0468107020a) (w 0x1bfa045c1f90e4a 0x257c0708873016a 0xff45d9408d91ee 0xf64137c6250b42))))))))) (q (q (q (q (q (q (q (q (w 0x19ec118867903c6 0x2843cb8733011a 0x76c1c3408d8cea 0xa3e445889b10ca) (w 0x24414789450781 0x8c42ba80a31b72 0x2841ae83cb0cf6 0x98c6c74091873e)) (q (w 0x22c4460828f8bd6 0xa3a164c8c7118a 0x220c440886b10fa 0xaf416485b70f26) (w 0x8cc33d8231057e 0xe7c1cd839d0122 0x203c33a82570142 0x246046801310be))) (q (q (w 0xaec164856502b1 0x1e5c399867b0462 0x136c1ad83570fda 0x8c415f89b2851f) (w 0xa3c2db87930cf6 0x24426d87ed06ba 0x4c42f880f011a 0x23633a82570142)) (q (w 0x3a436d88790c8d 0x19ec45682311ed2 0x28141cd839d070a 0x203c4e8892112d6) (w 0xbac016409190be 0xe1446681630a1a 0xd5c1ae835b115a 0x2aa439a809109b6)))) (q (q (q (w 0x25ac4e589d10bd6 0x2840098675011a 0x2364b3802d84ae 0xb74048c3fb0eb9) (w 0x2d0c045428f8496 0x24644dc88a90c3e 0x1aa429a86cf01ea 0xb742db8705006e)) (q (w 0x170c42187ad138e 0xe6c1cc87970e66 0xda07ac233073a 0xb742db81d91b1a) (w 0x9a201bc28f01ea 0x9fc02a801b05d6 0x2a6428681e9054a 0x1e5c39981591726))) (q (q (w 0x232200dcaa90e6a 0x1fb4125801b0122 0x95c31d803709b6 0x2340508013005a) (w 0xde0ec818e8037 0xd74454809185ba 0x5660ed833881eb 0x2d0c44282c30115)) (q (w 0x24644dc88a902b2 0x1ccc2e187ad05ba 0xe741cd83990f2e 0x24604880f50466) (w 0x232428682eb05ed 0x22a401b8aa90e6a 0x6c04884db06ba 0xb412b80a1011a))))) (q (q (q (q (w 0x22a00dc02d13aa 0xd7a016c23d06aa 0x232c19181630746 0xb44558385037a) (w 0x203c106828b0542 0x8f439987ad0e6a 0x17ac554885f09b6 0xe845ea87970b86)) (q (w 0x24744e48969139e 0x1ba40508013137a 0x1d7a01bc6750036 0x28143c586e30caa) (w 0xd3c1ad838505da 0x23dc4af86e910b6 0x194c62a80d08117 0x1b3c1d884f5060e))) (q (q (w 0x37404584db16ee 0x2b344078ca10d46 0x1d8c3d68843109e 0x2a742e1874310be) (w 0x1aac47b896312ca 0x10ac26781e48117 0xf842f5872b07b2 0x210c453888f114a)) (q (w 0x2363a1872d0b86 0x1a642ee861b09e5 0x354c04785028123 0x22c445d886702ce) (w 0x2a640d480d304be 0x1ccc009846f07ae 0x130c25487970fb2 0x234048838509aa)))) (q (q (q (w 0x19442fc84750512 0xd5c1ae858f0dc6 0x213c15c823d069e 0x2f5426d88511086) (w 0x22c1d086ab0b86 0x4c0508675006e 0x246432c40378036 0x11d426d8357047a)) (q (w 0x213c371828910a2 0x274c35583a10b86 0x13dc7a1408b97aa 0x271c2f587630856) (w 0x1b8c23a82890116 0x213c396823d06ae 0x2f5426d88511086 0xe8435585c30e86))) (q (q (w 0x4c01b89d312ce 0x41c25b401b8036 0x35417082aa806f 0x872045c74d0f66) (w 0x97c4d3408d8572 0x2462d080fa811f 0x269c45280e11101 0x1f603e84da8143)) (q (w 0xcd41108cdf0389 0x170c3d68ca1012e 0x119c02d804681eb 0x45c023cd53093e) (w 0x17ec2fc86e281f7 0x6f62a481a882b3 0x21cc44b80e112d5 0x14e4233845c838b)))))) (q (q (q (q (q (w 0x1e446a983b30a82 0x1e5c3ec800f0f3e 0x76433c87b083b3 0x2144d181990336) (w 0x26ac3f481bf0386 0x1f6c37f41998386 0xec08f41bf8e66 0x33b42c1803902e6)) (q (w 0xecc2258c650b12 0x6bc0df8103033a 0x28744f289e90f2e 0x260c0da80910332) (w 0x1e7c00980850386 0x70c4d5801b001e 0xd940cb40398036 0x11fc0918f2902a2))) (q (q (w 0xcc08f816f01ee 0x28744f289e9035e 0x24401c83e9002a 0x6c0e181b50262) (w 0x2642a080ee8073 0x6b43c88a510a46 0x193c3de40918812 0x6741d9844b0c7a)) (q (w 0x1b8c23a86510122 0x1e7c2f786ab10a2 0x1ccc2e1884f001e 0x96404287970fe6) (w 0x20a40e189a3120e 0x19ec4d540918742 0x163c08f8e8b0362 0x1ba41f488510066)))) (q (q (q (w 0x2443d880150742 0x25743f481990072 0x4e00d80130386 0x1a42d183eb0851) (w 0x4e00d80130073 0x6e3bf818b0891 0x22a048c09f064d 0x203c12d8a87021a)) (q (w 0x1d0c42f85eb0e5a 0x26244c288ff1316 0xbd208fc0130d8a 0x259a091c16702ca) (w 0x78467a41518cee 0xf3c07380770572 0x18546428103106e 0x12a41b780b11ea6))) (q (q (w 0x1a1411880a3141a 0x4c31380c7028e 0x17c027899680ef 0x16246af81e100ca) (w 0x3d4c404845b01ce 0x1b5c5d88f3e809f 0x32142938cc51b5e 0x1dc1ed84ef0c2a)) (q (w 0x8c40518627018e 0x19f40fa84210d0a 0x232202fc0130cee 0x1de6af8065837a) (w 0x26e448c858f0b5a 0xf0c0f0802482df 0x51c041866b0e0e 0x20e2ae884c804b))))) (q (q (q (q (w 0x12a41b780251e7d 0x13c0978316804b 0x1c1c1e18b5b1abe 0x8c47a98f3f0cd6) (w 0x31c0a38b730842 0x13bc00986850106 0x20c063802507b6 0x7d4210805f16e6)) (q (w 0x8c450680a30cfa 0x19dc0a880130d0a 0x163c0c28076804b 0x192027c9b91232) (w 0x26e448c8d5f1ec2 0x20dc1178c8480bf 0xcda032c0b1008a 0x39c0324077820a))) (q (q (w 0x4c313804f00be 0x9434282310146 0xa6a027c1510cee 0xaf415d8c6b0e9e) (w 0xe84028875300ee 0x3d4c4ea80651152 0x181419189191372 0x1a1411880bf0146)) (q (w 0x4c012867d009e 0x552012c67702a2 0x5bc1b481c11b3a 0x40c5a188a9061a) (w 0x28c41385731dca 0x1eb42ab86810462 0x1dfc3cb87330b86 0x13e00983d91552)))) (q (q (q (w 0x70468d815502d9 0x11642308103033e 0x357c69c81b906d2 0x24644dc89d5025a) (w 0xf6415a815d0162 0x19dc0a8804f0026 0x51a027c025056a 0x31f46f085ad08b6)) (q (w 0x2c40968d5f1a72 0x106a02fc2b502ba 0x6e418881170582 0x17c48c89b913aa) (w 0xf6415a85c30ffe 0x5440098025009e 0x9633b898d0cee 0x31c2ae862b09b1))) (q (q (w 0x19041818c42809f 0x137c22586a10d4e 0x2a7402785870b12 0xf9c19e867512ca) (w 0x1ba43a18acd11ee 0x45c27d848e80bf 0x17c1ec80fd1ca2 0x21cc15c82bd0576)) (q (w 0x1124234815d01a6 0x3d543378827016a 0x23dc4af867b0462 0x258c3cb87d91552) (w 0x83c002865c80cb 0x2a42ef8c85112e 0xaf433a8965153a 0x19bc41384490206))))))) (q (q (q (q (q (q (w 0x19a433d82311eaa 0x2aa447b895f0d8a 0x1de4b187430e5a 0x17ac12a85cd0791) (w 0x322c40a86a917f2 0x14dc7bf853b0406 0xf6407e84090a6a 0x1944b5831100ee)) (q (w 0x1f643f9872d101e 0x1d0c42f87ff109e 0x23dc4b185c30f2e 0x19600986c512be) (w 0xaf415d839b0591 0x15d426d823f101e 0xd1c2e187ad10be 0x31c2ae862b0dca))) (q (q (w 0x19d411886e90b5a 0x166a03bc0130cf6 0x1fec1b08da707de 0x14c408085030a6a) (w 0x112c06084010046 0xaf415d818b0b12 0x58c0b381650206 0x1eb43ec877f02ba)) (q (w 0x19bc413857508d2 0x1dc2e187971552 0x1ba403283230a2e 0x1de33d82310146) (w 0x16b437c88c1091d 0x88c57b41058b1e 0x162422583b3138a 0x55c1158769020a)))) (q (q (q (w 0x59408b82bd0a3a 0x1dfc0ae816302ce 0x15d423487330e5a 0x1d0c554866f104e) (w 0x19d403b83d90f2e 0xc8c33d82310146 0x154c5ee407780ca 0x1574647410589d2)) (q (w 0x2bdc4da8360825f 0x321400b820f0a06 0xaf415d818b0492 0x1dfc0b381650206) (w 0x19bc41385750f5a 0x8c405185c31552 0x145c334867b0cea 0x51e01280650646))) (q (q (w 0x14d424784991381 0x170c42787ad0df2 0x26c420d89ca82a3 0x83c7b6858482ab) (w 0xecc02387550896 0x5442c781550812 0x44408b815d0582 0x11a41eb81a90206)) (q (w 0x1f6439985c30ffe 0x1d0c396851d0f2e 0x54464681008223 0x1fcc3ba84ab0926) (w 0x54604c809f0f2e 0xe840dc819f00f9 0x1cb428e89b11396 0x123c07e41978e86))))) (q (q (q (q (w 0x3234080851101fb 0x5440cb8409177e 0x1f64088809f0132 0x1cb428e87970fe6) (w 0x1dc0a383d90e86 0x196012801300ca 0x1bc05b8225056d 0x5cc0398589032a)) (q (w 0x1ce274870d03c2 0x17ac5d885ad118d 0xddc3b286a70d52 0x4426f834709b6) (w 0x40c5448b4b1af6 0x19a41eb81a91532 0x1d0c56687970e66 0x46340850b015a))) (q (q (w 0x11479f82b900c1 0x16b431981e1110a 0x184039863880ef 0x22140228f3f058e) (w 0x2164008808900ee 0x19a435f868105f6 0x1944b389c706d6 0x4c28580ad004a)) (q (w 0x14d461387548023 0x3d0a030c6f9139a 0x1a8420282410612 0x2f5434885910506) (w 0x27542f5875502be 0x2b342e187ad139a 0x137c10780610e86 0x40c5a58c850d02)))) (q (q (q (w 0x2b4334846907ae 0xb141c5878080c3 0x1a44141807d047a 0x27542f583a117aa) (w 0x170c3d68919139a 0x27c340836b00e7 0x203c150801100c2 0x1944b389c710be)) (q (w 0x41c1b04011804a 0xaf415d89b91152 0x19bc413818b0aea 0x4411887f10146) (w 0x170c55487ad0efe 0x9403289670026 0xb044dc80fc8023 0x11a41eb81a9022e))) (q (q (w 0x19a030c7970e66 0xbdc07e817d0956 0x1fcc2048c8d1372 0x56407e40678f2e) (w 0x40403383a10622 0x3234030809f0132 0x170c42787ff0812 0x271c030c7970fe6)) (q (w 0xf643a1872d0a3a 0x9403289670022 0x262c1b18af68023 0x1dfc4ac89850cea) (w 0x48a032c2311552 0x192033caf705c2 0x15d40d482bb02ce 0x1e5c399895907ae)))))) (q (q (q (q (q (w 0x1964c4867b0462 0x32042f581d11839 0x15740a1898b018e 0x8c44ac85db0cea) (w 0x20a4170847a80ef 0xe845ea82a517ae 0x27403b807d9322 0x262433d823100ca)) (q (w 0x2b3447f8959130a 0x4c42f880f0e86 0x20646ac834280cb 0x1ccc1eb81570206) (w 0x2de3a1872d0f2e 0xb841cd88d31e15 0x25641eb81170902 0x1cd43bf87970e66))) (q (q (w 0x7a07ec9851552 0x19d429a811f033e 0x262400986e90bb6 0x3f404e807d12b2) (w 0x1941ec867b0462 0x170c3d688ff130a 0x33419f401f92b2 0x137c35382db06ee)) (q (w 0xf5c0d481031696 0x1d0c56687970e66 0x4400f898c80cb 0x7e2208011804a) (w 0x19bc4d48a030459 0x257433d82310cea 0x227a012c743159a 0x2574150802d0bbe)))) (q (q (q (w 0x234a016c9a3120e 0xb411889e100ce 0x26a4501808b0506 0x2f54348823d0cea) (w 0x241c01289af0742 0x170c3d689831346 0x1dfc3cb873312ba 0x26ac4d38aa90e6a)) (q (w 0x4400f885f101e 0xb84469402d8026 0x19bc08b8481008e 0x19ec11889e1126a) (w 0x241c01289af0742 0x25742e187ad1346 0x1cd43bf87d90e66 0x1e5c3f98c8d1552))) (q (q (w 0x269c4c183d90812 0x217c407802d1356 0x35aa008c011003e 0x225c1a385b1007e) (w 0x17a00fcbd90466 0xaf415d846902ba 0xae41188f550cde 0x1ec439801f0cf6)) (q (w 0x7e4ac893f06d6 0x17ac12d820d0815 0x2b1c57b8882804b 0x229c1cc88d2805b) (w 0x50c77582e7071e 0x100429880bd0ac2 0x13c2c4844b0182 0x40c1f3802d067a))))) (q (q (q (q (w 0x209c05182b902ba 0x1ccc1b584eb0cde 0x1cd43bf87970fb2 0x1dc4c440479552) (w 0x19ec1188675008e 0x7e3a18acd003e 0x40407784ab0a89 0x3234109809905b2)) (q (w 0x32b442580910a76 0x24fc02984090232 0x257c47b896312b2 0x1fcc39985c30ffe) (w 0x17d435b40478f2e 0x8e41a4883f027a 0x504600806302ca 0x1ccc17381191096))) (q (q (w 0x1d0c56687950f2e 0x176c29a8052809f 0x45c136405f9312 0x2a7c41384690db6) (w 0x8c433a8dc7129e 0x17c28e867b009e 0x1ba400f83d9008e 0x203c3a1872d0d8a)) (q (w 0x4c008867710be 0xaf428284c8803f 0x8643bd84eb104e 0x2a7433d82311eaa) (w 0x258c4ac893f0cea 0x1d0c39686c511ee 0x26d40b889d080bf 0x7fc018802a80c7)))) (q (q (q (w 0x2e0c29880810c5a 0x1bda015c0bd116e 0x274419583a10b22 0x272a018c9c5136a) (w 0x98c3bd806797ae 0xb9c22f83510062 0x62c016833d0056 0xae40b181670206)) (q (w 0x13ac33788270146 0x1eb41b5867b0462 0x1e5c3ec85c3109e 0x119402f8aa90efe) (w 0x4bc082805d0cea 0xd1c35487568057 0x73434886a31136 0x250c4c885eb05ce))) (q (q (w 0x19d4015898b1312 0x2b342e187ad00be 0x5640dc402b8e86 0x213c08c804f0742) (w 0x94c080402d8b86 0x123c64681170582 0x14c20483110372 0xb44a6894912aa)) (q (w 0x1ccc2e187ff0a3a 0x1d0c39687970fe6 0x83c717808c8063 0x5045ea8bd70112) (w 0x250c4c882e7195a 0xac1ec80470062 0x1d0c3998795003e 0x4c36286770f2e)))))))) (q (q (q (q (w 0xae4b3801f8022 0x1492018c9b90a7d 0x5940b7818b18e6 0x19bc051815d02ce) (w 0x145c30286850462 0x25444c68aa90efe 0x13e00f80110056 0x5040f3802d1319)) (q (w 0x1e544a88967005b 0x1b1402783d90e86 0x13e00f80110026 0x2404029c4df1839) (w 0x186c013405f97ba 0x244468e860f069a 0x1cb43ca81e703da 0x1cfc68e40278e86))) (q (q (w 0x19bc1c589b915fe 0x2aa43bf87430f2a 0x1de3cb87330122 0x26e44e680250861) (w 0x1dc1188681138e 0x2b3439686e90d8a 0x4c42f880f0e86 0x136c212889a804b)) (q (w 0x38b4303834706da 0x162c03581431c8e 0x1ae0ef88bb0b5a 0x137c4898c770e01) (w 0x1de35186a70d52 0x16b4035898b0bd6 0x9c01289891176 0x254401581df05ce)))) (q (q (q (w 0x443a18acd003e 0x96009804f0bde 0x25344a188f300c1 0x941ec8047005a) (w 0x1b1402787430f2a 0x9600f80110026 0x9e008801f12a1 0xd2413f81650875)) (q (w 0x2f5c41c837f0696 0x275401883a10d22 0x170c3d689191372 0x1ccc0488aa90e6a) (w 0xac016c2e70f2e 0x263400f8025004e 0xb44b3401f803e 0x31ca013c98d12a2))) (q (w 0x100420c80c1018e 0x286402185a48057 0xc60cd8378805b 0x1f42021c4d51535) (w 0xe943df40478896 0x15fc208404f85c2 0x18608c8115021e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,2535566149850188328264132368547871),(2,15089589791725851959306),(3,1805962143481282566),(6,98967590600839),(7,1761313),(8,8265069188811980013599),(9,16644522015),(10,1695883),(12,136903090692231),(13,130869909538296972857040910),(14,58830784421895),(15,8265069188806208651295),(18,76472823159814101508816927),(19,76171182000720808625045535),(20,963884132261617799),(21,6774951275102935403015004376915999),(22,6125867123947898378954145863573518),(23,1080966168841551897),(24,747734222024050808454564274203),(25,1008920128266493985),(26,1121499123834781831),(27,14942015839136175546378),(28,15099764767),(30,557138005042121663762443526166),(31,9187564034427402395801),(32,968389382498607239),(33,132506251927697),(34,16107257990),(35,111607611711530),(36,1035928528602734689),(37,1121499123901980838),(38,8855473083362115518486),(39,563008781253255215),(41,203426094538850),(46,14228750536),(47,7505108120034717828284770453880930),(48,193140409412957761349448032266),(49,76170960189362133862301728),(50,38219666106967725941118441140651286542),(51,9298194897142962077738),(52,15100772385),(54,1396146123604934675),(56,9298280512273448853676),(57,4036777925441485505101053162174301309331701766),(58,1135033560404377661),(59,111834973447847063887560754),(60,139104395993248),(61,139104395567159),(65,75264192600716640523985070),(66,126458870415393),(71,8892366527523834789912),(72,10551893424771143294983),(74,14362787926),(80,9335088385292863995920),(82,265742616799428630),(83,1288112508703596558),(84,58830448975883),(85,69521204589650608743833750),(86,968376186748395655),(87,123708950945945),(88,1966227),(89,1012721392360838498943123038222),(90,3689560502618242146321),(91,2051917664897912723601998799310879727108079626),(92,8633923006042299809964),(93,58830449360938),(94,14564114486),(95,1121523864993980569),(96,12322780866295170981919),(97,102815948431406),(98,1139513522344231051),(99,16980353224),(100,247613398103517349159771635746),(101,1139543211977154769),(103,2454424131129564483342029243564063),(104,68727597793372),(111,123709622509772),(112,139103321661585),(113,264949393471234821048244518918),(114,16107659411),(115,990910128944554123),(116,25841274978329),(117,131957099651171),(118,16107962401),(119,247614305056154502556540813318),(121,1787947744971800582),(122,20771641853303566356222539050877313030),(124,9334597490184164933664),(125,3724368744993763753526966644780789643459313678),(126,53174008402198629414997982650904600590),(127,1823976541990764550),(128,1841990940500246534),(130,9187514494833447780552),(134,60150082125196247939985997287515291682),(144,9150666050926625734753),(146,75263602079690012673384598),(148,3925067284006751415210772587647460635234795549),(150,1080987070234214552),(151,1135044011470020809),(152,138553498501153),(153,132506252378321),(154,75264635363109005894017224),(155,1139539913509281979),(156,136904298930380),(159,1139539913442271447),(160,11437373171306787553311),(161,136903762043084),(162,123709890896079),(164,139103322128411),(165,131957166301199),(166,463901001410535438),(167,5801338654073886930349219314401311),(169,1625818158386462726),(170,67797767817202491704115577268115963936),(171,1012721393541430119660534218762),(173,960679253881880504874335223840),(175,58830852251686),(180,12684034080),(182,594263812443248440205612670990),(189,130872971697813208642543630),(191,37782621648639761320222746),(192,1504317179809054734),(193,55315034689386229911437448),(194,14832697501),(195,1824012830304206920),(196,16173875230),(197,166029410197518),(198,421967084667289578646179748031015021772834),(199,139103926231200),(208,139103322177569),(209,8634089654073798426781),(210,9335174030107010637969),(211,1747451636638908488),(212,1288047087694594062),(213,1288047087694561294),(217,9335169523212338495688),(219,1121523313157791913),(226,8301872570873602572304),(227,1441218405239021600),(228,98968060395688),(229,1139543210903052318),(231,10201727009),(233,2515283741154743727621145616498722),(234,1053968764426928158),(239,265742616732360733),(241,86445796998757453740326959),(247,123709286916241),(248,131953946189999),(249,1121520016703488200),(250,1917155),(252,14905419600110310195234),(253,70729761325768275297255562),(254,1139534413333717165),(258,1085491220020134100),(260,1121499123834855559),(261,995413729243398294),(266,2028387053007461865898507810070534),(271,86446092236734625036361754),(272,1751918947952836614),(273,10847144912192706764806),(275,8523238036351483216022),(276,1139547060267384985),(280,1425454),(281,3758489632),(285,7626485623293390492850671692644386),(289,1695790),(291,206724829847640),(293,131951596871737),(294,1080992019110232231),(295,123314898163171308555829320),(296,2089335795017553660130415299846154),(301,60150082125196248050675467829314338848),(307,13355924648407215857675),(309,10994736881380184383498),(311,76473708761182023395762382),(316,1396182408629755942),(317,16106397727),(321,13356005718149585920045),(323,132503365599286),(326,121504424468540),(328,8486475169637500330190),(329,1116976276444995614),(330,123157785034785),(331,98967590625448),(332,1085480765128712223),(335,1121523865665241272),(346,1040374946779619354),(357,11807051246232075108384),(358,463903200970727471),(361,1135039051452530730),(363,9334894775043940892811),(369,20605244982263295998680271371192549410),(370,11437373171306787553299),(374,11289668611578937106450),(376,421969577030705656456758333513648002187274),(377,2028377149487147582856308617043978),(378,255045873156951779398740230154),(379,131953878859794),(380,100067639189650),(381,102266662445202),(387,299613227610234533879222730786),(389,1139542659805175976),(390,131953878859823),(391,15089589791726120427526),(392,12987070831176561827872),(393,12214255649),(394,15101305032),(396,8276094665860160089348510792810521),(397,76473708756678421285118124),(399,9150666050926557913120),(400,411077715827796721407849408258558233034758),(402,4612167936026800947247),(405,67797402372312751034157163526645973002),(407,479138343840596640478122039811007288967193),(410,14942074387581001416719),(413,824256599686324359),(424,14351814606019314769930),(440,842273747042107549),(447,1414163272303001611),(449,136905372737696),(450,132506251927705),(454,896260311613825055),(468,15052993577442286829597),(473,463918595677175822),(474,2515266397298923014271456770277404),(482,17530678889124769464139782),(489,53330340937759),(491,17594266599438),(492,14362820694),(495,175925887434784),(497,175925618933792),(498,15089887040847741313058),(499,1035946126091075738),(504,1012721393541430119660534341646),(507,116562259992721),(511,9187446939189165613191),(513,123707608793245),(517,503677388511116228506872133475945861709858),(520,12027664488512367419398),(521,487304289940056460222226387314046782455842),(523,139101778436253),(526,626472924402940925382088851629),(527,9335043406478376927403),(528,1121523315976364201),(529,32156225198001054857616006107706499371090952962058),(531,62871559003791606865297543),(532,1966113),(533,113652235457531251960594505),(535,1121520013012082833),(536,72544182717007447456088096),(539,1121528813467205789),(540,1121523313090437255),(541,247603725516224686323537100806),(545,1121496924475826326),(547,1010265462141227400649450840096),(548,1072086298937728802744458010638),(552,1486230763086635018),(553,11585037196439035723821),(554,15100747921),(564,436892599731879950),(566,8892344041415361306654),(569,1116992771535577142),(571,131953879072819),(572,8855504637148823773366),(574,9187523502030754922520),(576,435611613816658866293130945919305459548166),(577,554660008236426882932139982984),(578,12214452278),(580,247724370401951767),(583,15052993577442018517068),(586,76473192009125538680750227),(589,1441182670641324064),(590,16617317561419300461217300369379508230),(592,106394622720037812900724766),(595,792374110107909430037184716818),(604,777520038636113978410867761199),(606,15052993577442018426905),(607,1837526379173314600),(610,37480722140563735369343010),(611,9335043359741346840601),(613,8486470650642897944723),(617,16980353057),(619,66527433523256),(621,4026990624),(622,1117024661197520928),(624,76473745650166570382098632),(625,94912114086816708009779233),(627,1522263958689046546),(629,6714970653592272502815),(636,139102651064474),(638,1135044010865787060),(641,212942008510136900825406062598),(647,76473708666594335317909675),(649,9150593915260349186078),(650,1139547611097038878),(660,1121499123834757255),(661,1022662088029581465168818470943),(665,684626311486234648),(673,1010265462141132823407404638240),(678,1892398),(679,143617366974359995321851920390),(680,30224916589484681816432654),(691,2914833287466285522969),(693,86441184830811531334901786),(695,5756032695184392445980),(698,2176931999320511864846),(699,9335174030109896532046),(727,1013393482733314071),(729,139100771729565),(737,413),(738,3948067150369521066031),(740,1121522766153752678),(743,13318999609771288756258),(749,1139547611097399374),(755,824242854582894622),(758,136355885244595),(759,1884387),(760,1139547061341356205),(766,1441220604195176496),(780,118210990121095),(784,1621353597059530792),(785,1621361843598065704),(786,139104865886413),(811,129207381745803),(812,32947139636544433371283490),(814,123323642009937538569273382),(817,1121523865061089449),(823,355810211233259546),(825,1135039063399309484),(839,563003285104230429),(840,1441220604195176480),(859,112443752373287389384572978),(861,9335174029561348718773),(863,9335174029561080242357),(864,1116976276981882910),(865,1135041810701648007),(870,1693419988130267224),(871,1693419988130267192),(872,1693419988130136120),(877,13355929156955920621615),(881,1711436585663037500),(888,1053957225595887754),(889,1711436585662906428),(890,1693419986251063352),(892,53332488683552),(895,1974318),(900,76473708738656327737770163),(902,954879131560116373),(903,424),(905,2028471242300489109506482273075206),(907,1135044010866090200),(908,175925887369248),(914,14315123789751604543522),(917,15089887040847405711394),(918,3449191),(920,66528238829624),(921,3514655),(922,3547451),(927,7870322672225898957079418149060642),(929,420),(931,3318043),(932,3350811),(934,17594266632214),(935,3383583),(938,58830784872486),(941,14499591230488700059682),(943,14794739135668052885538),(945,7785431122),(946,7785300018),(947,3186983),(950,3350823),(951,3186987),(954,53332488618016),(957,463901001343385614),(958,3800385095994014294027),(959,3547439),(961,247603725700719154157431570448),(963,3186995),(968,463919145969901590),(970,3449143),(971,428),(972,927827290380050463),(973,3547447),(975,14362001441),(979,1117005969499996217),(980,108202661326189092844003375),(981,7932924198948072251536),(983,10470162465),(984,123159127375905),(987,3547457),(990,128657893703713),(991,481918149437308975),(992,2957639),(995,3219787),(1001,26391433527334),(1002,1116992767172804638),(1004,3514703),(1008,3318099),(1009,10470228001),(1014,4026925088),(1016,9187559539076192723097),(1017,3514711),(1022,80273610948638),(1025,3514721),(1028,131951194357894),(1029,100063678767134),(1030,10551893412126692425745),(1031,3416427),(1037,1121528812863414441),(1039,103366957998188231465033759),(1040,3481963),(1043,355810211233259542),(1044,32989308600346),(1049,53332220182560),(1050,76473192180279369501622476),(1052,32989308706842),(1061,10551929453568162258970),(1064,68727597662268),(1070,30789479956497),(1071,416),(1078,1035943925054292115),(1082,8855473083355740102698),(1097,130872972157180921396854798),(1100,17044175241230),(1114,1139547609687875765),(1118,436899746691670033),(1143,11806479189566281744401),(1161,9335151511563212128460),(1165,15089999657227509891106),(1170,76473192009122789901680778),(1171,203421664575586),(1173,136351656124446),(1175,1053955575053140115),(1179,11807051246232075173920),(1180,136355549462585),(1264,1008919572671488015),(1265,481917599077490714),(1266,15033663521),(1267,131955220144143),(1268,15033630753),(1279,3481959),(1281,1053968771675086944),(1282,138550948626493),(1283,3547423),(1284,11142297321521979711530),(1285,12618036865563303231567),(1288,59380809392170),(1291,1080956830509482038),(1293,972895730502393991),(1294,15033565217),(1295,1396182408629731366),(1296,66524144861216),(1297,8634112167667311427626),(1298,118211527385238),(1299,1080990368231252039),(1300,103371644007166285533864018),(1301,109416420787237728263987230),(1309,136349642858526),(1310,120906233110589793607516210),(1313,481917599413035034),(1318,123705326968862),(1321,139102114128026),(1322,3481903),(1328,1925166),(1336,1139547061341659341),(1341,1139547061006074068),(1346,15975961310911032188942),(1347,1612345298024603689),(1349,139102986346675),(1352,139103322128538),(1353,120960373448861),(1355,9335174030110500782264),(1356,10551803340134145040398),(1358,1053968769124950074),(1359,1053968768856514614),(1362,972895730905047175),(1363,91277847448039477437923375),(1364,432),(1365,1837534625711849512),(1366,1085481871217631337),(1368,128649773473822),(1374,14905446625006609326090),(1376,842274297670213779),(1382,3449203),(1384,1053957775351300234),(1393,8633918497494601515146),(1398,138555109056542),(1399,3416435),(1400,8634044613675988443274),(1407,1080990366620311591),(1408,1666400589724663858),(1416,13208332681418425950255),(1418,1135043459364593742),(1419,11806461172968749006865),(1427,118211057508499),(1432,123708816728209),(1441,131951059410991),(1459,138555176919241),(1460,129758144315562),(1462,1121523865061097589),(1467,68727597629496),(1468,1914056233065988110),(1470,8486326530506415587462),(1484,1121530462131003561),(1485,139103993176218),(1487,139104597319868),(1495,1121520016703504534),(1497,1053963273178300620),(1499,1441220603993653277),(1506,12987052816778052313120),(1508,100954161410918086504693774),(1514,68723436552224),(1520,1121520017039089872),(1521,8486331036855090659496),(1524,130307229155533),(1530,1121528813467697368),(1532,891425031574011810672575840326),(1534,842273197286178962),(1536,11437373169657520209951),(1540,544988887400448032),(1546,1139544860908806301),(1549,203426094538802),(1560,10552235715936553009183),(1563,1135043461646057528),(1569,37480722140563735033741346),(1579,130305953980587),(1580,1378133375638200343),(1590,8634040113378721489070),(1598,8634040110076361064586),(1602,837770147146154130),(1603,1121523315238314134),(1606,1540278906014392339),(1607,1135044011470029001),(1610,1139547610761617589),(1611,53199119357155448965939336),(1612,1139544862318100653),(1616,1441220608355901472),(1619,1666400588180938805),(1621,13208413748962376736809),(1622,10551929453568162258958),(1632,76473708756678421285077164),(1637,1121520014622720153),(1641,14020966716625668972576),(1642,14315123789751940145186),(1647,14905419600110645796898),(1648,102816485294234),(1652,139100771664029),(1663,7933036814230610911367),(1666,1666395640378646583),(1676,842273197621723275),(1678,1396148323836420134),(1686,29922832695026112912244742),(1687,128107534688406),(1689,69520097640890996886749327),(1692,117661301424274),(1697,1139531665762648237),(1700,117658080133195),(1703,113259361722383),(1705,12322888959833724805134),(1708,108816532386240517144068136),(1709,129207717437594),(1714,10551893412126692392977),(1718,842269349062525062),(1720,1139547061005811892),(1723,127558852591782),(1739,9187577558973266985127),(1744,1085466478122246174),(1748,8597218685024632193230),(1763,927841582420713487),(1767,1612347497450889254),(1769,9298194954321929101383),(1772,14094123083),(1778,1612416766884765734),(1784,138554908500148),(1785,138554572218485),(1792,120959836577949),(1803,968374535332282392),(1808,1035941169831927838),(1814,927840490828922958),(1815,8486430115490425069607),(1829,1035926881885814886),(1830,1139543208419590174),(1831,9150620988537844391975),(1833,11437373169657520111647),(1836,1117021358502240355),(1843,96723363782084074471358512),(1865,1139513521673158810),(1866,59485386955573298366970991795922845730),(1880,9187527987488173162550),(1884,1747464832456163372),(1887,108816532174561988472799270),(1888,6288294709540321106910483858055195),(1889,245128752427198072621331791882),(1906,86441406191725022686732313),(1913,1139543211641364653),(1915,139102315061402),(1918,138554572505149),(1941,126450683093025),(1951,131953476337832),(1958,13208350699117684908079),(1961,1080992565912002603),(1967,708163969013839111175342243872),(1968,1135039057962475613),(1995,842273747645841542),(2007,1117024664017354841),(2010,968376736571383955)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2501441 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27417482df01c5 0x1d0c3ca83d70666 0x9fc07f8abc80d7 0x67c3bd814d00b2) (w 0x19ba03ec10f022a 0x2064a188b702c6 0x17ac10c82e31621 0x1d0c39688e51456)) (q (w 0x233c470885f101e 0x376405d408b84c6 0x1d0c56686a709be 0x2ac45768d04811b) (w 0x8c204cc8d711ca 0x9cc11840cd84ea 0x47e15086888223 0x21b2091c2b30461))) (q (q (w 0x3464118413d8542 0x5461508924828f 0x2f8a0acc2a11a65 0xa845be41638542) (w 0x5c615084ca82df 0x31b20b9c2a115c5 0xa8424a41978542 0x2e615080b88333)) (q (w 0x24ba0cdc1f10461 0xa84055419d8542 0x67e6b682308157 0x5b2026c2a10099) (w 0xa84041416d8542 0x2b605682308107 0x29820d6c00f0f3d 0x235c472892b059a)))) (q (q (q (w 0x36a20d8c0130646 0x6e637286e11836 0xb940f4811b0641 0xdd410c8a090666) (w 0x17ec2fa86a2837b 0x6e62b081b8837f 0x254172811b0441 0xd1c1a688a90372)) (q (w 0x3474199873f0efa 0x259c57f898d08ee 0xc8c48c89b9138e 0x2b34554879b0efe) (w 0x6c4530867f0e86 0x73c59887e28363 0x4e60d0856d0272 0x235c01780b50389))) (q (q (w 0x2db2017c8f712be 0x137c30887650c36 0x40c298852f0802 0x1cb4554879b0666) (w 0x2540d0c5610e86 0x7060ed842e8373 0x6c20e2c1ef0f5d 0xd2c0de41b18cea)) (q (w 0x1fb41198a09060a 0x6f6554879b0efe 0x50c647810500b9 0x5561888154820b) (w 0x7364b187a912b1 0x6320d8c67d0361 0xe741cd823703ce 0x1e6c26d82331a3a))))) (q (q (q (q (w 0x1d0c56681bf1552 0x12e42fe418d85ce 0xe843db879b0e6a 0x46c10b833283a3) (w 0x257400f88d683b3 0x79622a887283c3 0x13820f6c01311d1 0xc8c01341f187ea)) (q (w 0x7c4d5402791d2 0x80e12181ff91d2 0x79c17881670149 0x2aa43cd81190282) (w 0xa0c47482e7035a 0x1394351885f101e 0x1d0c56685eb0d4e 0x1da052c1ad05ce))) (q (q (w 0xb9c052813109a6 0x1ef404282950bd6 0x6c43a18acd0406 0x3ae07589c6814b) (w 0x1d0c56685a100ee 0x259c17380a50362 0x229405788c48263 0x634472834d03be)) (q (w 0x5c10a8838815f 0x1a4414186b3047a 0x23a421880450742 0x17ac351891913aa) (w 0x203c2e187ad015e 0xb9c0df80a510be 0x18c00a8743159a 0x18e4b381b10262)))) (q (q (q (w 0x9e0318131004d 0x1d0c56680130131 0x9e214802680c7 0x38c3af82e91479) (w 0x2960d889cc8133 0x86455383cb1a39 0x271c057c2e70f7e 0x1e6c3bf8967014a)) (q (w 0x19a013c0271552 0x19e1738263015e 0x296013868303c1 0xa52098c54d004d) (w 0x920c6c1af031e 0x9c4d588e90d06 0x275400189cc804b 0x23a40df89190007))) (q (q (w 0x2b3401280a505ce 0x960d881310e86 0x9e012802f0261 0xe6c1ce8ec300ed) (w 0x16dc760816702ca 0x3d4c4748a430f7e 0x9c17389cd061a 0x1d0c566879b0dd2)) (q (w 0x6c4554877f004a 0x6fc00140258262 0x944b382e711d2 0x4c43a18acd1232) (w 0x3dc27840038362 0x16b477b81910a0e 0x6c40c68002804b 0xf4401888e8804f)))))) (q (q (q (q (q (w 0xb9c4e68a430f7e 0x4c4554877f004e 0xb4a013c0030362 0x9c00187bd04c6) (w 0x259c17381310362 0xd3466588a6805f 0xc8c73383471272 0x6bc0d885c30f5a)) (q (w 0xbc4b380270006 0xc9401888ec805f 0xc0178a430f7e 0xb9c554877f004e) (w 0x259c271813112ce 0x2aa43cd87350006 0x13fc18340038262 0xbe37f8002804f))) (q (q (w 0x235c37486770115 0x6c4009800311ce 0xb7c1da4031805e 0x22e2e7862280ef) (w 0xcb414282bd00ed 0x2aa43cd84db0466 0x97415d8a0880ef 0x1dc1d58412814b)) (q (w 0x2a7420584db0466 0x257c47b86c50dd2 0x1d0c566872d0432 0xc4554877f014a) (w 0x19dc0d8896512c6 0x102a07bc003005e 0x1cd42f5810d08a6 0x217c407872d1552)))) (q (q (q (w 0x1d0c56682e7037e 0x120428a41318696 0x8cc10b839b054e 0x1eb403d8d1d09b6) (w 0x1e6c503877f0b86 0x2b3417381bf1552 0x3dc001802f0e86 0x6e4453418d8062)) (q (w 0xc8c10c80af0282 0xb9c554879b0efe 0x2444696810c8283 0x59c760839d042e) (w 0x98c4f187bf02ca 0x1dfc3628141138a 0x217c4078aa90f36 0x1d0c56682e7037e))) (q (q (w 0x8841e5837e8283 0x25408d82e5037a 0x2454453873f0342 0xc8c10c80af0666) (w 0x2aa439a879b0efe 0x1d0c56682e7037e 0x1452057c34d068e 0xd241a6834b0282)) (q (w 0x1ba40d8818d068e 0xc400180f700f6 0x3de0018677005e 0x300428a411b852a) (w 0x2aa43cd800300f6 0xb9c07b81ad0062 0x4c404241418236 0x5041e6837d03d2))))) (q (q (q (q (w 0x2aa439a811b05ce 0x1ef401886c50dd2 0xc03c80f70362 0xc33b80f7035e) (w 0x18e0d880630063 0xf7c11983ad0825 0x1d0c39685c30f5a 0x3de1a58e9480f3)) (q (w 0x86405280790692 0x259454e896312d6 0x2aa43bf88f712be 0x6c401887430e5a) (w 0x271405781d08237 0xbc08d806713a2 0x1dfc3cd80630d8a 0x18e0d880311552))) (q (q (w 0xc54e86790399 0xbc0d887430e5a 0x882057c063035a 0x86439f837f05ca) (w 0x27444e281d10742 0x6fc0ec8067122a 0x18c0d680af05ce 0x1e6c39a8acd005e)) (q (w 0xc455487430efe 0x246c25f402f8362 0xc33b802e8063 0xbe1fc81f08007) (w 0x7b2031ca991115 0xc4a840678cf2 0x20f435b40af8cf2 0x27404b83350a9e)))) (q (q (q (w 0x19c00c80448237 0x112033c015015e 0x19e403340af802a 0x7e00f894680cf) (w 0x7fa041c6270105 0x14c489413180ce 0xfcc2ee8b670522 0x1d0c566855900be)) (q (w 0x24c2d0807280a7 0x2b40328053013e 0x271c4c688e912ce 0x3ac033870f1042) (w 0x7b4001895114c2 0x40c6b240538262 0x83c0e08c85110a 0x289c646875505ee))) (q (q (w 0x29844e6805307b2 0x263409880b111d2 0x281c0018951138e 0x19c3cb87f31552) (w 0x15d4474405383da 0x7045a18d4f12ce 0x19c0f680530262 0x14e2a68053061a)) (q (w 0x279c18681c11509 0x7b40338aa911d2 0x18a029c13100a6 0x3522031cee50146) (w 0x10a4029406582ba 0x340ac8c9680a7 0xbec0298da10676 0xec09381830016))))))) (q (q (q (q (q (q (w 0x12437f800311aa 0xe1446f800311aa 0x3600988eb00a6 0x3401dc67700a5) (w 0x1ce0218052801b 0xaec1cd84ab004d 0x144c37c873109ae 0x233c475823309b6)) (q (w 0x1b04013c6ff11be 0x14c472807311be 0x28ec03388db11ae 0x14c33b8013001a) (w 0x14c01388e4801b 0x28ec03388db11ae 0x4c0ed88df0d82 0x3601d800d03ae))) (q (q (w 0x322013c6ff00a5 0xd6c1ce854b0a8e 0x11a43f6851306ae 0x238446788eb10ba) (w 0x236c46f84af057e 0x235c03388691a9e 0x28ec42e40738026 0x14c0138073070a)) (q (w 0x36009800d10d2 0x93a039c1dd08d9 0xea460486f90956 0x1cac03988df178a) (w 0xd6c15f82bb10d2 0x136c3f6880306ae 0x233c47580530f2e 0x236c46b839f11c2)))) (q (q (q (w 0xea2049c0670026 0x24c457409f8e56 0x28ec26d40938026 0x22bc1cf80270126) (w 0x3600988d7001a 0xecc1e8805b1051 0x1c130809b055a 0x282c06b811d0e7a)) (q (w 0x2aa43c887f30efe 0x5c0d680030f2e 0x23ac46f80490a7a 0x233c46b800311aa) (w 0x340d6806711b6 0x4ec00988e5004e 0xe1403987ae8127 0x3400980530126))) (q (q (w 0x73c02187e28027 0x34029801313d2 0x7a006c0530cee 0x4603380030022) (w 0x158401f80ab0685 0x20449f401386d2 0x14c1c280670006 0x19c22a8876803f)) (q (w 0x2a6422a856e8087 0xafc0f280430146 0x281455487ed140e 0x15b400f8369152e) (w 0x340138011070a 0x18ac38b401f80a6 0x4cc10281f30b42 0x2ebc2ac805309d2))))) (q (q (q (q (w 0x9c006803d0206 0x353a01ec01100ce 0x19c7af80fd0382 0x1ccc2e187ad00a6) (w 0x14ca021c00d0f2e 0x18c77285750382 0x10c3cb87330146 0x343cb873303c6)) (q (w 0x440338027003e 0x310a008c03d07b2 0x43422687bf05fe 0x98c12d8a870c8e) (w 0x9f44738ab11456 0x14c37485150cea 0x238446788d70d8a 0x217c40788e511b6))) (q (q (w 0x7e033870f13fe 0xf64468e170025 0x2f5434882bb065d 0x10c00f88ec8087) (w 0x170c07488030f5a 0x238446788d70f2e 0x9c01e806711b6 0x34008800311aa)) (q (w 0xe00888df00a6 0x23bc0f984d510d1 0x7c3d688ed025e 0xc46b80530b86) (w 0xe0068011004e 0x1d5401ec26704a1 0x239c558804f0f7e 0xe845ea82bb0cea)))) (q (q (q (w 0x235c029801f11da 0x9c42f880f11c2 0x19c46d800d1c42 0x4400183d911ca) (w 0x19d402940038076 0xae4556860c8023 0x1ef401685eb0db6 0x12a4008829500a6)) (q (w 0x1f6404284091aa6 0x27fc42f880f0f2e 0x6b4554877f0e1e 0x14c00182990146) (w 0x14c1c18067004e 0x7e00181af001a 0x1efa016c1a50a29 0x1d540278283007a))) (q (q (w 0xe8400887bd1562 0x279450e802d11da 0x236c47088d700a6 0x217c4078e2111ca) (w 0xc0d68067003e 0x14c1c18027001a 0x19dc00181af001a 0xd5c262400380a6)) (q (w 0x460c38cde801b 0x7e2c6813d1a71 0x272c4e88dd30ea9 0xb61b98002804f) (w 0x16cc2d68a8b1981 0x310a01dc003077e 0xebc05d846b0756 0x3ac6558a11038e)))))) (q (q (q (q (q (w 0x271c4e988c9139a 0x170c3d689511232 0x1c2a01ec70f13fe 0x3bdc52985ed08f2) (w 0x5d41df85b30b5a 0xec01e40438006 0x1c2201dc6e904b2 0x16cc2d68ef718ae)) (q (w 0xc0ba83bf082e 0x30c530803a807b 0x10c01e403b8006 0xee530803b13ca) (w 0x3e41d785470251 0x3ac0e38cab178a 0x271c4e988c91272 0x254448c89b9131a))) (q (q (w 0x170c3ff87ad1356 0x33a44f2870f13fe 0x298401d82430006 0x2ec24880b28077) (w 0x275407584470d1e 0x24644dc898d11d2 0x281c2e187ff12a2 0x37cc3b140439552)) (q (w 0x5d456884df01d6 0x27344e980431192 0x90c4d584290006 0x10e00182590222) (w 0x71c5fe81751df9 0x254407289d30852 0x170c3d6803b0086 0x7ea01dc00314c2)))) (q (q (q (w 0xc6708397028e 0x271c0238d388087 0x272a023c00301ca 0xbbc001404f8bd6) (w 0x18e1dc800280a7 0xa033c3b70005 0x9dc001407384e2 0x24e06680028103)) (q (w 0xa04dc1790005 0x5d400140ab82ee 0x2ce1c98002815b 0xa064c3950005) (w 0xefc00140cd8722 0x3f61cb800281cb 0xbb2086c02d04d5 0xb40b54111805a))) (q (q (w 0x30e0618002823b 0xa093c3bd0005 0xe2400141298776 0x4ce56080028263) (w 0xa09dc6570005 0x22d40014137826e 0x5060a38002827b 0x31620a3c1510005)) (q (w 0x32540014151805a 0x596549800282b3 0xa0b3cce90005 0xb41da416b844e) (w 0x5de01683c482eb 0xa0b8c1710005 0x3ed4001417985ae 0x5ce0b980028307))))) (q (q (q (q (w 0xa0c3c1970005 0xdc4001418d9c02 0x6460cc8002831f 0xa05cc0b90005) (w 0x67400141978336 0x1c603880028333 0xa0cdc5290005 0x2ff4001404b8096)) (q (w 0x6860fe8002833b 0xa0d2c4030005 0xb42a741b1982a 0x6f677980028373) (w 0xa014c0290005 0x67c00141cd99c2 0x73e1048002833f 0xa0e8cf970005))) (q (q (w 0x2c9c0014035806a 0x76e20b800283b3 0xa0eece930005 0xb425341df8616) (w 0xe062800283c3 0x1da03ec02d00f9 0xb408d4077805a 0x31653089cc805b)) (q (w 0x3940ed85ad083d 0x1bf40a18b988237 0x162406685a9018e 0x16a42be820a83b7) (w 0x4c43a687070206 0x76417c81db02ba 0x30c4023413182b2 0x56414b8131012a)))) (q (q (q (w 0x284405d86510896 0x25444e388e901d6 0x298412c8aa9140e 0x4c606280c30076) (w 0xba43ba81770ad5 0x2b40c6808d0b1e 0x2aa4503809102fa 0x24605d844f0896)) (q (w 0x334c45e834b0f05 0x23247b082cb176e 0x3ac50886550122 0x26e44c689c713aa) (w 0x213c3d689511232 0x4c44d588e90b86 0x90c12c8a61018a 0x2a7c35340918852))) (q (q (w 0x31608780d501ae 0x22a42b0861900bd 0x20244258109012a 0x281c3a6895101d6) (w 0x5743a18acd1552 0x90c02180ab0136 0x17e474816713ca 0x26ac4ea817f1191)) (q (w 0x57405689191372 0x24402f82430086 0x65c2148a610076 0x11cc350403b8dfe) (w 0x272202fca9f12aa 0x71c4a840919cb2 0x4c651088d48157 0xd44030881317f1)))))))) (q (q (q (q (q (q (q (w 0x5fe187881882fb 0xa5a08dc11b02cd 0x19e0c780670252 0x4a60498af1033d) (w 0x4a40c6ca610085 0x2fa453d41d98282 0x274a0edc5a1106a 0x76c02f86ff038e)) (q (w 0x28a406685350732 0x13b43d687f3159a 0x1e5c3a184df01e2 0x24c0cf8ad10b86) (w 0x90c0ec80950282 0x3c6121818d0076 0x6362d0850f0b11 0xb6c0468b01009d))) (q (q (w 0x274c0558399019a 0x2b342e187ad139a 0x13a40c686ff0e86 0x24c5688c7d09be) (w 0x3c4005819d04b2 0x2e01d81410486 0x13e2c486f10bb9 0x2212046c13111d5)) (q (w 0x1d3440685af08aa 0x263447487970e66 0xec37f809392a2 0x2e121800b02ba) (w 0x6bc0d181c50bc9 0x28a429a80ab801e 0x31f456884df09da 0x6b4007803b0282)))) (q (q (q (w 0x90c3cb87f30016 0x2b403440cd94c2 0x2e005803b019a 0x53a066c6190251) (w 0x26340668095103e 0x1154027831512a2 0x1e5c3f987330ada 0x10c0a08ad109be)) (q (w 0x252066c03b14c2 0x3c629a85591452 0x48e0948123084d 0x7bc09180b118f9) (w 0x6ac6b28089110a 0xc5439980cd0b5e 0x21c4c689510b3a 0x167c02180c30b46))) (q (q (w 0x2b4426f80f1009e 0x29840a087970fe6 0x23a401d800b0486 0x57404940438dfe) (w 0x1bfc01d80430486 0x167453080aa8087 0x6bc2f285e1028a 0x13c2b687e2809f)) (q (w 0x2c02181af034a 0x2e37f81970076 0x2ca01dcaed03a9 0x153400540438732) (w 0x2bfc49c8e528017 0x21d44c6404f91d2 0x22612c800b0cfe 0xc7c00780471399))))) (q (q (q (q (w 0x11e12c80890016 0x1f61eb807d0351 0x10e023804309b9 0xc4a023c2db0191) (w 0x1e5402181ad009e 0x1f2021c00b0e86 0x1e5c399804f8296 0x271c4a888e91232)) (q (w 0x38a044c63b0016 0xaf406281150756 0x1dc119804d09b6 0x27fc0e980a50816) (w 0x1c3c3aa8aef14aa 0x22407589cd10be 0x23a44a889c715fe 0x2c37489191372))) (q (q (w 0xcb2026c0430d8a 0x13a03bc2df0692 0x13e47489190c76 0x273405280f700f1) (w 0x1e5403b804f01d6 0x1d0c3998a5513fe 0x275457f87970e1e 0x24644dc8951138e)) (q (w 0x10c362800b009a 0x9607280248087 0x6bc4f4800f13ca 0x10a4021404d8272) (w 0x1b3a044c675009f 0x152c40986af0c42 0x16c07c83511a5a 0x42432186450142)))) (q (q (q (w 0xf5c0d48651018a 0xaec15382a31ae2 0x71c51089c50732 0x85c108834f162e) (w 0x1ccc0f38e4f0432 0x170c42187ad0f2e 0x1d0c566870f1042 0xba419a405b8016)) (q (w 0x273c4da8cdf143e 0x19e447f4093922a 0x2ae2fb81d30143 0x28c049875502be) (w 0x1c3c52a877b1412 0x24e3a1879500ee 0xaf40af85f701c5 0x53403e80c5022a))) (q (q (w 0x2b343cb873307ae 0x7a43a1879500ee 0x26f4048840a8187 0x8cc3f68a210502) (w 0x24c0f480c3054a 0x1d0c566870f13fe 0x38c19a82b08127 0xcc41748cdf022a)) (q (w 0xd3c50f8a21046a 0x26c44e489c51c96 0x16c03b80931222 0x1c3c52a86e900f6) (w 0x16e00587430f2a 0xe643f6800d07bd 0x2ec328846b1ae2 0x170c3d686e91422)))))) (q (q (q (q (q (w 0xaa4151801a801b 0x1e2c0f086a2819b 0x38c00385030d5e 0x314011840901e3) (w 0xa9433c83d71286 0x1d0c56685c30f5a 0x184c4a7826511e6 0x2524066860f0c3e)) (q (w 0x1c3c4ff8a9f1552 0x13ac14340f7929a 0x254c4a7800d01ee 0x16c479894d153e) (w 0x964023405b8016 0x864006832d0732 0x239c40587d51562 0x233c47288d511d6))) (q (q (w 0x2243a1879500b6 0x262a023c00b009e 0x2ac3aa405b8cf2 0x1dec051805b1e9a) (w 0x17dc20540ab8432 0x8cc2f58f4d014a 0x30c05182a500b6 0x1b1410c80ab03d2)) (q (w 0x2b3438789ff14aa 0xdb401f405b8e86 0x46401fc8a5012a 0x19e44c488270ace) (w 0x1ba403d805b1c96 0x11ac1108eb880b7 0xac450880bb0436 0x54a055c70f14aa)))) (q (q (q (w 0xa8c3aa8ebf081a 0x2a415e82bb0156 0x209c05184eb01a6 0x2a7c4a785db0cde) (w 0x16c479894d017a 0x1c3c4ff86c50dd2 0x235403d8e4c80b7 0x11c362867500b6)) (q (w 0x1f2023c04f0016 0x29543cb87330316 0x10cc018405b8e1e 0x210c0e38b770d9e) (w 0x1aa018c34f0f5a 0x74c132825d05e6 0x27442f587551956 0x1c3c4ff89211382))) (q (q (w 0x1d0c3ca821904f2 0x32ac2fb81f880d7 0x9742f58f4d01fe 0x16c062811504ca) (w 0x29541eb818b0ef6 0x9e4566870f13fe 0x1ee3a187950432 0x90413281010cb9)) (q (w 0x5343bd80c5022a 0x183c3a18acd07ae 0x1f638789ff0432 0xd3c07a85f70d9d) (w 0x2b342e18843018a 0x1ec04e86ab0e86 0xd3c198832d03d6 0x8643a1879500d6))))) (q (q (q (q (w 0x28c33c898e80d7 0x247404889cf00fa 0xaf4018406b80d6 0x27244e586ab1442) (w 0x170c03589111362 0x15c21d407b8016 0x284405d801d0caa 0x10340c440578ef6)) (q (w 0x9e4174805701c6 0x8646558b110d46 0x23ac47388ed1562 0x233c47088e515da) (w 0x1e5438789ff00f6 0x1ee0058743159a 0x214437184750e25 0x30e06e81b90602))) (q (q (w 0x30c10d80230ea9 0x1ccc1eb81a90152 0x2b34351884f0f2e 0x1c3c4ff842b0e86) (w 0x371a061c5c31086 0x253c06180f78cf2 0x255454f895308e6 0x25244a688d500be)) (q (w 0x1d0c566807b11e6 0x11c027800b0112 0x10441228e5281f3 0x2c443078ebf085a) (w 0x42401f41238432 0x1e5c39983d7195a 0x28c33c8988807f 0x16c2f5807c8253)))) (q (q (q (w 0x16e3878a550316 0xbfc54380e300ad 0x1d34198833301b2 0x3d343aa842d02fa) (w 0x26444c288ff0bd6 0x28c04b86791316 0x1b1410c805b013a 0x1d0c3ca870f13fe)) (q (w 0x6140c940578016 0xe6403a81d700fe 0xd1c05a84db1102 0x15842978df10dc2) (w 0x42404a88a5025e 0xf5c6568e4b0206 0x2c3cb8733007e 0x4a402b89b11222))) (q (q (w 0x22a01fc00b00ae 0x5343bd824104ba 0x1a64266810480eb 0x125c04a86410ca2) (w 0x353c46d8e211b42 0x10b465380750cf2 0x2ac47a68b110c36 0x238447288e711da)) (q (w 0x2084566803f119e 0x224387874313fe 0x3e436280470016 0x54424d403f809e) (w 0x9f417a86b30d46 0x2b342e187ad1292 0x86c003878b0e86 0x404555400791e6))))))) (q (q (q (q (q (q (w 0xabc011842d0482 0x136a03ec75502be 0xd1c00d8cdf075a 0x1c07f8eb10dca) (w 0x314054807d0436 0x23cc36283d70352 0x2aa405e89551292 0x1c3c52a87970e66)) (q (w 0x2a7c4a68743159a 0x235433a80f7129e 0x2c02380f9007e 0xf540a64007809e) (w 0x6d40dd808e807f 0x19e414c40479e56 0x864198803f0146 0x1e540d683130232))) (q (q (w 0x13c023800b0e86 0x2ddc0e9403f800e 0xcc4089851b01c6 0x233c13c8cab1016) (w 0x1e5438789ff11c2 0x8643aa840f0e86 0x239c2e281888113 0xc4c01f88e50cea)) (q (w 0x13c0058007035a 0xfe12c81cc800f 0x1f4a027c42d00c1 0x2de438740618432) (w 0x1b6087806c8117 0x10a01fc03f00c1 0x844179408f8cea 0xabc1eb825d04ca)))) (q (q (q (w 0x4a43878a550116 0x244417e800b017b 0x75c09240f99362 0x22940b08561118a) (w 0x40c0848351012a 0x1ccc1eb8cad0352 0xcd2082c9110f2e 0x414089c2a700da)) (q (w 0x2d466f8cd51102 0x1c17e807b01f2 0x2c3a187950086 0x271447289b11222) (w 0xbf405e40f9811e 0x71a05ec9b11222 0xd444e4816102ea 0x44c1eb81a9020a))) (q (q (w 0x335415e82bb1102 0x1ba405e80b519be 0x26c447289c501f2 0x10c00382fd1222) (w 0x170c3d687970e66 0x2c04787430f2a 0x4341408718817b 0x1f2c40c81230bd6)) (q (w 0x28c07981010ee2 0x1b1410c806d013a 0x11f202ac05503d2 0x3ce1198347069a) (w 0x186c33c8e21012a 0x1544738f4d0eaa 0x170c3d68061029a 0x1d0c3ca870f13fe))))) (q (q (q (q (w 0x1ec00580bd0432 0x88207cc043011e 0x34b475f88130142 0x28c04b82bd0576) (w 0xbf4036805b013a 0x1d0c3ca870f13fe 0xaec74a406d8432 0x233c4708ab1057a)) (q (w 0x1ec36280f900da 0x27fc021800705fa 0x2f410c808f0e1e 0x15428a406d8016) (w 0x24c4954055840e 0x32416d832d00aa 0x1eb4030814d04b2 0x1e5438789ff0b86))) (q (q (w 0x18c37482190e86 0xa9433c8a2280ab 0x56402d80a30ca2 0x81c00586c50a2a) (w 0xba401180e280b7 0x1d5450f833103a6 0x23844738e4d1256 0x16c15e8093119e)) (q (w 0x86403686e900aa 0x1c17e8207017a 0x23c3a187950086 0x31417a40558016) (w 0xabc1eb826504ba 0x2b343878a550116 0xaec17a405b8e86 0x23cc17e86c500fa)))) (q (q (q (w 0x11cc06140619292 0x2a4030895300be 0xf5c0d4805b018a 0x1ccc17e895501ee) (w 0x2b343878a550f2e 0x25344a488f30e86 0x17e4a78a9f11aa 0x252417e80f700b5)) (q (w 0x16e4a788d5129a 0x3fc17a80230c25 0xf5c0d480c50152 0x1c3c4ff87970e66) (w 0x184a030c743159a 0x18415382a503a6 0x1ba402d82bb19be 0x235454f894f00be))) (q (q (w 0x1544798949129a 0x10c047870f13fe 0x10e00382fd0016 0x11a02ac03f11c9) (w 0x2c02a800b007e 0x15600380430626 0x1e5402dc3d51ca5 0x2c02382190e86)) (q (w 0x2242094047835a 0x239c5588219014a 0x11c46788e111ca 0x19d43878a5513fe) (w 0x1c17e800b00aa 0x11e0218313035a 0xfc1894055938e 0x15400580070086)))))) (q (q (q (q (q (w 0xc4c02d81ac800f 0x1c47487430f2a 0x10c18980550432 0xc2003c00b008e) (w 0x52c0d440318d56 0x2c33a87970e66 0x23a201fc00702ba 0x183a01fc03f0cea)) (q (w 0x24640758b11009e 0x10e10c870f13fe 0x23fc7a6804f0ea9 0x19e44e340479316) (w 0x2c337804f9312 0x15c035405582ba 0x1c005803f00aa 0x6a404b80550086))) (q (q (w 0x1c0ae866f0e9a 0x2c01f87970e66 0x1a8c17480e280ab 0x1dec03a86ab1956) (w 0x10b43a18acd194e 0x27fc7a682190eaa 0x8c19840578e1e 0x1e5403a80571016)) (q (w 0x2b3465388e1119e 0x8643aa842d0e86 0x15e38789ff1e9a 0x191c15280f30119) (w 0x236c7108497012a 0x2ac441080570cf2 0x27fc7a6861b11da 0x86447387550e1e)))) (q (q (q (w 0xfc02a88e911ca 0x74c3aa40558016 0x11e10c804680af 0x13c02386790085) (w 0x1d3433781a9012e 0x1cb45548a0702ba 0x262021c00b0e86 0xa945108233048a)) (q (w 0x1cb47a68acd003a 0x1dc02b825d0e86 0x76554879b0432 0xcc4174802301fd) (w 0x337c03a834f143e 0x1dfc03b801d055e 0x15c1328aa90f36 0x1d0c3968f4d085a))) (q (q (w 0x239c55882190eaa 0x10c47288cf11c2 0x2c00380550dd2 0x19bc242401d807e) (w 0x2354005800702ba 0x1a0c4c6401d803a 0x19dc005801d0146 0x26e466f403f803a)) (q (w 0xabc13280ff00ee 0x454087879b0562 0x2aa43bf818b07ae 0xac00540438016) (w 0x158426b89d28057 0x35dc298861b0a6a 0xca44c688a90056 0x1e5c3ec8043041e))))) (q (q (q (q (w 0x6a40ae81090206 0x2543418aa9140e 0x10e4e683d70232 0x10a023c489055d) (w 0x23a400e803f0cee 0x10e33b801c807f 0xb6c05c403f807e 0x10e0218950809f)) (q (w 0x2045b4403f807e 0x19f401f405588c2 0x19f400e403f803a 0x26e401889d280b7) (w 0x13ac4ea82bd1232 0x2eda018c98d0b86 0xd440bb8cd50692 0x14c420080c1089e))) (q (q (w 0x26e44e688a90ac2 0x43c081818b008e 0x1edc3ec81150212 0x32b404a89d50352) (w 0x1dfc1eb87970e66 0x2c01f805b1552 0x11e00589e7131a 0x11c00586050061)) (q (w 0xac2018c03f003a 0x19dc018403f81c6 0x7433b88e9003a 0x76021801d0d06) (w 0x19ca018c03d02cd 0x20402a80b3053a 0x6da01ec13b0136 0x5ec413404386ce)))) (q (q (q (w 0xa023c0a31552 0xffc69780450cc6 0x4dc27c814300ba 0xf5c337810302ba) (w 0x19f42f789e7131a 0xc6202ac00b003a 0xcbc1e9805b9236 0x1e5c07482bb1006)) (q (w 0x26ac4548469008e 0x24644f3898d13aa 0x19f43f880551372 0x120a02ac01d0016) (w 0x286c21e84450c32 0x13e45cd805d010e 0x77202fc0090062 0xae40ae805f00e6))) (q (q (w 0x1544337816d0242 0x24644f3898d1356 0x154005801d1372 0xf94223405f8cfa) (w 0x274c2a880619942 0x279c4c689d51356 0x200c3db89191372 0x15402f87971552)) (q (w 0x18c412640558016 0x17e1b386630096 0x17c35f81a11e7d 0x1b0c09a405f8ab2) (w 0x20242ac81cf1436 0x2c0b8805f007a 0x7bc3d58a2480bf 0x178414884e90366))))))))) (q (q (q (q (q (q (q (w 0xc409f85a10bba 0x19f400e805500be 0x37c50d805c80bf 0x6a40ae8d5b07ce) (w 0x1ccc01e89e7008a 0x19f402a805f0f2e 0xf7a01ec00b003a 0x6a202ac3570756)) (q (w 0x26740588bc900ca 0x1e5c39987d913ce 0x23a433e803d0016 0x1146a183fe807b) (w 0x3cfc001802f018e 0x108404181df0d76 0xbe0fa800b023e 0xda409981791011))) (q (q (w 0xad4096815d0872 0x7408f8421005e 0x2634005803d03ea 0xd5c04f88c8805f) (w 0x14d437c823b0236 0x210c3ec802b0a62 0x154415e82bb0b86 0xf5c08189191372)) (q (w 0x200c5e2866f02ba 0x18144c6800b0f2e 0xd0c50b80028057 0x3ebc067834718fa) (w 0xc8c302802b133a 0x40c4e989ab1232 0x19bc0ae819107ae 0x1bd2001c00b131a)))) (q (q (q (w 0x1c940d383570a8e 0x48405480170442 0x34c5e2800301d6 0x200c42182bb057a) (w 0x154423483d70cde 0xbc4e987970b86 0x279c4c689ab139a 0x2c00e89b91232)) (q (w 0x185c0254003807a 0x22a42988369017e 0x26e42a184bd0a6a 0x10e438640179356) (w 0x1fc2748045032a 0x3d840b280e700ce 0x1acc79f86f30b1e 0x321c00b872b05fa))) (q (q (w 0x6ac0d4810302ba 0x26e41ef87ad0e9e 0xaec5a180431232 0xc4442a800b057a) (w 0xae4ea89ab100e 0x12f400b812b1151 0x26ac18889b90a86 0x5c48d802a802f)) (q (w 0x275448c89b9100e 0xac2015c00b057a 0x47412c80010446 0x1d9c000c323031e) (w 0x34c66f8cd50e8e 0x24dc0d581a9075a 0x1dfc5038bb707be 0x24644dc802b0f6e))))) (q (q (q (q (w 0x10c30289d5131a 0x14c2015c00b057a 0x158405f812b0c2e 0x281c01b81aa805f) (w 0xd541978cdf100e 0x2024028802f1152 0xd1c0258183045e 0x2c15d82bd0056)) (q (w 0x27544c689191372 0xbc454402b9356 0x246c1a383590096 0x14ac3d6871907c6) (w 0xac00d8807002e 0x263448c89b90016 0x144211401793aa 0x664399815d18fa))) (q (q (w 0x1e5c234866f0ffe 0x24644dc899d0b86 0x6e4ea898d13ce 0x200c05480050631) (w 0x11a41eb866f1152 0x5c07587f10f2e 0x263448c89b90016 0x164e689ab13aa)) (q (w 0x15443db880300c1 0x144e98aa90f2e 0x26344ea89ab0036 0xc4dc891913ce) (w 0xe01e800b003a 0x1650380a71125 0x6840ef86bb1e7d 0x185402984fc802f)))) (q (q (q (w 0x24dc1a3804b067e 0x5b43db81030382 0x26e40058aa907ae 0x5e02180171232) (w 0x5ac1a381690635 0x92c61b401b8342 0x274c29785350ab6 0x2b4402880fe8057)) (q (w 0x137c015899d022e 0x33543c381111602 0x6c4ea8ca119be 0x2b34081815d01a6) (w 0x15441eb866f0f6e 0x5c4e98aa90e86 0x24644dc800b0646 0x30c3b14017931a))) (q (q (w 0x279c00b811e8037 0xf4005801d0006 0x5e33b800391d2 0x127419585930df1) (w 0x46c4638161061e 0x229c4e28469020e 0x1e5c3ec89b51352 0x1be425683a88057)) (q (w 0xc3c24e802f9066 0x41c08d88c502c2 0xde4d388a508d2 0x2a405582a300f9) (w 0x1dfc0c580d30bd6 0x26c401b403d9552 0x1b14009802b007a 0x209c081866f0dd2)))))) (q (q (q (q (q (w 0x19d4554877f0316 0x102407d402b8146 0x1f644cd89c5006f 0x2312021c0d30f2e) (w 0x55c072848f005e 0xac412c82650166 0x22941b4804b041e 0x269c4cc84691dca)) (q (w 0x1ba43628043007a 0x5743cb8733104e 0x2aa43bf818b0cde 0xf44da402f8146) (w 0xaec015802f1362 0x1b1402388270cde 0x5c05186e90cea 0xae005801d0006))) (q (q (w 0x1aa437d804f0d45 0x18b416886df0d32 0x6f409e8e2d06ce 0x1be443b84a90b1e) (w 0x17ac05a8acd1066 0x260c4c587430a6a 0x15dc4c4898511fe 0xc00e86750056)) (q (w 0x1a62015c0170016 0x206c14f80cb0cca 0x14c0e483670c5a 0x209c15c810302de) (w 0x68401a800b008e 0x87c0c38148805f 0x15dc2ac856d0ac6 0xac3cb8733005e)))) (q (q (q (w 0x2c001801d0cea 0x16c26d402b802e 0x1e5c4018311065e 0xfc400088c4805f) (w 0x55410087490eda 0x4c221899900e2 0x272c4d3802f114a 0x1e5c40187331362)) (q (w 0x19bc41380d30206 0x62c02382bd0576 0x60518aa90efe 0x27444d4802f114d) (w 0x1e405482f4805f 0xbc01e85eb075a 0x62c15e82bb01a6 0xd626d8aa90efe))) (q (q (w 0x228405481070371 0x17d40fb89b5037e 0x1160698743159a 0x2a4025820f00f9) (w 0xbc01a85eb068e 0x34c3628323008a 0xaf415d866f104e 0x2aa43bf818b008e)) (q (w 0x3794021402f8146 0x12c029820f09fa 0xbc00983690886 0x1cb4081818b0002) (w 0x1d0c413866f0efe 0x605186751552 0x33543b38223007d 0x1f042084013857a))))) (q (q (q (q (w 0x1d546e78ebf085a 0xbe2f5809d054e 0xbd41a286b3124d 0x34c054807d041e) (w 0xbc1eb81a90206 0x1ccc2f582bb057a 0x1cb4554877f0f2e 0x3562017c743159a)) (q (w 0x2a1c3ad804b102a 0x8cc1d883ad068e 0x1d0c39686c50fda 0x226c1b480b6806b) (w 0xf5c0d4810b0152 0x1e5c39988ff0d8a 0x11443e38814807f 0x284405d8ebf0ca6))) (q (q (w 0xfc04b82a5054e 0x1cb401a82bd005e 0x262c4c887430bd6 0x44c4898511fe) (w 0x61a000c6750d8a 0x2fd45f085870ac6 0x19d444084d50b92 0x12a41c640438016)) (q (w 0x4bc2ac81f30a62 0x1f6401b899a808b 0x209c33780d30f2e 0x28c554877f0316) (w 0x1bb450840378016 0xb6c35182a309b6 0x83c0258345068e 0x17ac01e80a900fa)))) (q (q (q (w 0x62c0218045006e 0x57406982bb057e 0x11c3bf8acd0206 0x2aa43a188270cde) (w 0x2c33a80a30d8a 0x3afc0bf821e806f 0xfc04e82a708aa 0xaf401788bb0a2e)) (q (w 0x1cb443b80350382 0x1d0c05a85eb0e66 0x23fc4c589910f2e 0x401b8989130a) (w 0x1b1433a80170056 0x6001801d0016 0x304158863f0d45 0x1e1c01180210222))) (q (q (w 0xac2009ccd50026 0x1f640094021821a 0x62c3a18acd0f2e 0x4e0518aa90efe) (w 0x3d406d80d91601 0x2b343a683d7013a 0x35c3b2402b8e86 0x27407a403781aa)) (q (w 0x1abc3568010807f 0x10e33a80028023 0x272422482bb0079 0x19bc41389bd139e) (w 0x2aa43bf80a30316 0x1d940088046808b 0x2b4416d84df037e 0x11a45e28009028e))))))) (q (q (q (q (q (q (w 0x2b343cb88030092 0x1dfc051818b0e86 0x11e337815d1552 0xbd4071840d0ea9) (w 0x15415d82bd0156 0x280c45f84490152 0x11c4d189a9134e 0x28c0c587b70062)) (q (w 0x19bc0698aa90efe 0x1772023c045104e 0x34e4280844b0302 0x9bc54885a1106a) (w 0x1f640c8804714e2 0x19bc0ae80a30f2e 0x103407840478016 0x2ac1518755004e))) (q (q (w 0x17ac15d82bd0152 0x272c4e089d10892 0x62c0698045008e 0xc8c05188270cde) (w 0x2b34554877f0f6e 0x38a013c00b0e86 0xb6c01186a30d5e 0x96415180fd0eaa)) (q (w 0x2a415d82bd0156 0x6a4224815d01a6 0x1e5c3998aa907ae 0x8e2f58743159a) (w 0x11615282a700ad 0x3436480cd1b9d 0x2e416d80530d46 0x1fb411983990be2)))) (q (q (q (w 0x262c2f58023008a 0x261447f898f1322 0x1cb456680271312 0x740218aa90e86) (w 0x400b800b0006 0x13dc32c80d08047 0x44458084e707da 0x337c66a87e10f0e)) (q (w 0x62c22482bb057a 0x9e3db8ca10efe 0x335417a876f0041 0x1dfc0c584490576) (w 0x146430486cc8043 0xac40888b010d46 0x335402c8787004e 0x1ccc0d484490042))) (q (q (w 0x170c421877f0f2e 0x1edc6508743159a 0x8601580371552 0x1e34351815109b5) (w 0xbd407f86b3075a 0x2a415d807d0436 0x273c4e480910892 0x62c3a18acd137a)) (q (w 0x34c554877f0146 0x1122013c8270cde 0x62c4d889c50026 0x34c554877f0146) (w 0x6a009c8270cde 0x1dfc0c580210bd6 0x6e200dc6ab1552 0x6fc6e780a90436))))) (q (q (q (q (w 0x6c2fb85f5136a 0x9c3558ca10026 0x209c337818b01a6 0x2aa43bf87b70146) (w 0x4e3a18acd0e5a 0x6c0158037007d 0x261447f898f162a 0x1ba433a80131312)) (q (w 0x2c00080170046 0x6001801d0646 0x21a40b182cf0839 0x1dd40ea84af05b6) (w 0x326446f858f0d52 0x72c0d081bd024e 0x4e33a85150402 0x2b442c6806f01f9))) (q (q (w 0x2edc1a381628037 0x2b43fe88af0336 0x137c0cc801b0136 0x1edc0ea876305b6) (w 0x2ac400988ed1552 0x19d446d801711ca 0x400e800b0006 0xd1c37684da8043)) (q (w 0x83c151804b1422 0x1acc3ad88151d7e 0xaec3a1872d0d8a 0x84011c035057a) (w 0x239c558801311da 0x238446780030cea 0x239400588db003a 0x224a009c001002e)))) (q (q (q (w 0x1e1c2508cd50bce 0x44404d858f0b42 0x137c06e801b1766 0xc8c0ea876305b6) (w 0x200c55888e1119e 0x22bc02a88e50f2e 0x23ac55487b70062 0x2f1423480108037)) (q (w 0x223426388dc8023 0x237c070826f0b42 0x233c15f88690022 0x1e5c40188eb11c2) (w 0xc312801b11b6 0x400b80130086 0x237a008c00b003a 0x1c145cf858f0df2))) (q (q (w 0x1fb411983990d96 0x189400d86a90022 0x23ac00b800b003a 0xc02180010026) (w 0x1b241548dce8023 0xb6c02981d5001a 0x8cc1cc85f10172 0x23b400880450fda)) (q (w 0x7447088cf0006 0x2ac4473801311d6 0x2c02187430e5a 0xe000801711ca) (w 0x374088878702b5 0x1aac650803b0ec6 0x2ac43db80030dd2 0x4c47580431552)))))) (q (q (q (q (q (w 0x233c470801711ca 0x74191800b0002 0x2732001c67f0003 0x1415d89c7007a) (w 0x2aa436283d70352 0x1d8a002c7970e66 0x1aa401686a301ba 0xd1c0258d97060a)) (q (w 0x3ac02287ed0466 0x144dc89c7139a 0x1ba433c86831232 0xc36283230016) (w 0x740008743159a 0x463418000801b 0x3ac0b78023124d 0x1408189cd138e))) (q (q (w 0x24643a18acd07ae 0x194c07740059372 0x1d8c3aa8a11080e 0x8c15382a5005e) (w 0x27344e380eb006a 0x1404b809d13aa 0x123400589191372 0x4433c80190d8a)) (q (w 0xc00e8001001a 0x540e881728007 0x2bc00040058016 0xb6c2c08146801b) (w 0x1d8c3538cff1be6 0x274c44280eb07ee 0x140429a8247016a 0xa40208aa509be)))) (q (q (q (w 0x246433f800d0012 0x170c3a18843159a 0x74000800b0022 0x23a400086790006) (w 0x2792000c0010cf2 0xe09c804d015a 0x1f8a004c0ad0049 0x40d78229034a)) (q (w 0x279400489e8801b 0x400781af001a 0x2001c0010006 0x3633b80098852) (w 0x1e6472981c10f4d 0x353c05189e11c5e 0x70c55488990f36 0x40d683130232))) (q (q (w 0x34003815d0016 0x4613d8000801b 0x42009c3690095 0x112c00f40118cee) (w 0x1ec405680a30766 0x6b4007808513ca 0x40068069001f 0x3c0d2800b0022)) (q (w 0x440068001035e 0xcc002400b8016 0x2b400880070cfe 0x16005800113ca) (w 0x1600280390001 0x6c2005c0ed0001 0x1b4447686a909a6 0x170c421800d96ee))))) (q (q (q (w 0x4633b800a801f 0x19d4107875511cd 0xa340b240138026 0xf3400184df11da) (w 0x23ac29e800d1416 0x388405680070026 0x27a44f288df11b6 0x210c3cb87f30016)) (q (w 0x1400888e50b86 0x2c33c8001035a 0x1f8c52687ae8007 0x28ec149800e800f) (w 0x1c21b838511d6 0x6b40d780030012 0x50002 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h31 h32 h55 h56 h57 h59 h61 h79 h95 h96 h97 h109 h111 h119 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2501441 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3760,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z906 82),Z1746,(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z288,Z3912,Z288,Z288⟩,(R u18 Z1081 18),(R u98 Z1943 98),(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨(R Z510 u66 66),Z3994,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1293 18),(R u98 Z2145 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z695,Z4103,Z695,Z695⟩,(R (R Z1471 u31 31) u61 61),(R u109 Z2320 109),Z3545⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3806,(R u1 Z102 1),(R u1 Z102 1)⟩,Z940,(R Z1794 u97 97),(R Z2670 u56 56)⟩,⟨⟨Z319,Z3932,Z319,Z319⟩,Z1129,(R u119 Z1987 119),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨Z536,Z4015,Z536,Z536⟩,(R u82 Z1334 82),(R Z2195 u59 59),Z3319⟩,⟨⟨Z737,Z4123,Z737,Z737⟩,(R u32 Z1504 32),(R u109 Z2358 109),Z3591⟩⟩,⟨⟨⟨Z176,Z3854,Z176,Z176⟩,(R u18 Z983 18),(R u98 Z1838 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z399,Z3953,Z399,Z399⟩,(R u32 Z1196 32),Z2044,(R Z3015 u121 121)⟩,⟨⟨Z593,Z4036,Z593,Z593⟩,(R Z1391 u123 123),Z2231,Z3434⟩,⟨⟨Z786,Z4151,Z786,Z786⟩,Z1545,(R u63 Z2390 63),Z3637⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3885,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1037,(R u109 Z1898 109),Z2787⟩,⟨⟨(R u65 Z437 65),(R Z3973 u79 79),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1242 57),(R u57 Z2067 57),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z620,Z4058,Z620,Z620⟩,Z1423,Z2259,Z3493⟩,⟨(R (R Z826 u79 79) u96 96),(R u32 (R Z1630 u31 31) 32),(R (R Z2484 u111 111) u128 128),Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z912 82),Z1763,Z2598⟩,⟨⟨Z300,Z3917,Z300,Z300⟩,(R u18 Z1089 18),(R u98 Z1950 98),(R u119 Z2855 119)⟩,⟨⟨Z518,Z4000,Z518,Z518⟩,(R u18 Z1303 18),(R u98 Z2154 98),(R Z3228 u125 125)⟩,⟨⟨Z716,Z4108,Z716,Z716⟩,Z1481,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3555⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R u65 Z117 65),(R u65 Z117 65)⟩,Z952,(R u34 Z1800 34),Z2682⟩,⟨⟨Z332,(R Z3936 u56 56),Z332,Z332⟩,Z1141,Z2011,Z2965⟩,⟨⟨Z547,Z4020,Z547,Z547⟩,Z1349,Z2205,Z3327⟩,⟨⟨(R Z748 u31 31),Z4136,(R Z748 u31 31),(R Z748 u31 31)⟩,Z1510,(R u109 Z2363 109),Z3602⟩⟩,⟨⟨⟨Z187,Z3864,Z187,Z187⟩,(R u82 Z998 82),Z1850,(R u119 Z2729 119)⟩,⟨⟨Z403,(R Z3957 u56 56),Z403,Z403⟩,Z1214,Z2051,Z3086⟩,⟨⟨Z598,Z4042,Z598,Z598⟩,(R u32 Z1395 32),Z2236,Z3449⟩,⟨⟨(R u32 Z791 32),Z4156,(R u32 Z791 32),(R u32 Z791 32)⟩,(R Z1552 u96 96),(R u63 Z2402 63),Z3644⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3897 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1046,(R u34 Z1910 34),Z2795⟩,⟨⟨(R u65 Z446 65),(R (R Z3977 u56 56) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 Z1251 57),(R u109 Z2091 109),Z3177⟩,⟨⟨(R Z640 u45 45),Z4063,(R Z640 u45 45),(R Z640 u45 45)⟩,Z1430,Z2266,Z3500⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1668 1) 34),Z2488,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3792,(R u65 Z29 65),(R u65 Z29 65)⟩,Z922,Z1768,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z308,Z3921,Z308,Z308⟩,(R u82 Z1108 82),Z1962,(R u119 Z2891 119)⟩,⟨⟨Z525,Z4005,Z525,Z525⟩,(R u82 Z1319 82),(R u98 Z2161 98),(R u63 Z3265 63)⟩,⟨⟨Z720,Z4113,Z720,Z720⟩,(R (R Z1496 u95 95) u125 125),Z2341,Z3572⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3833,(R u65 Z127 65),(R u65 Z127 65)⟩,Z964,(R u34 Z1811 34),Z2693⟩,⟨⟨(R Z352 u79 79),Z3941,(R Z352 u79 79),(R Z352 u79 79)⟩,(R (R Z1155 u31 31) u55 55),Z2026,(R u57 Z2971 57)⟩,⟨⟨(R Z559 u79 79),Z4026,(R Z559 u79 79),(R Z559 u79 79)⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2221 u111 111) u123 123),Z3335⟩,⟨⟨Z778,Z4141,Z778,Z778⟩,(R u32 Z1515 32),Z2368,Z3616⟩⟩,⟨⟨⟨Z194,Z3874,Z194,Z194⟩,(R u82 Z1009 82),(R Z1874 u45 45),Z2753⟩,⟨⟨(R u1 Z411 1),(R Z3962 u79 79),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1227,Z2055,(R Z3094 u59 59)⟩,⟨⟨Z612,(R Z4046 u56 56),Z612,Z612⟩,Z1403,Z2250,Z3462⟩,⟨⟨Z795,Z4161,Z795,Z795⟩,(R u32 Z1620 32),Z2450,Z3670⟩⟩,⟨⟨⟨Z244,Z3901,Z244,Z244⟩,Z1058,(R u34 Z1917 34),Z2804⟩,⟨⟨(R u65 Z452 65),Z3982,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1264,(R (R Z2114 u97 97) u121 121),(R Z3198 u61 61)⟩,⟨⟨Z652,Z4085,Z652,Z652⟩,(R Z1446 u96 96),Z2270,Z3521⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R Z1729 u2 2) 34),(R (R Z2539 u97 97) u121 121),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3800,(R u1 Z89 1),(R u1 Z89 1)⟩,Z935,Z1780,(R Z2644 u123 123)⟩,⟨⟨Z315,Z3926,Z315,Z315⟩,(R u82 Z1115 82),(R Z1979 u55 55),(R Z2911 u128 128)⟩,⟨⟨Z531,(R Z4009 u56 56),Z531,Z531⟩,(R u82 Z1328 82),Z2174,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z725,Z4118,Z725,Z725⟩,Z1500,Z2345,Z3578⟩⟩,⟨⟨⟨Z139,Z3841,Z139,Z139⟩,(R u18 Z972 18),(R u98 Z1828 98),Z2699⟩,⟨⟨Z382,Z3945,Z382,Z382⟩,Z1182,Z2039,Z3003⟩,⟨⟨(R Z564 u79 79),(R Z4030 u56 56),(R Z564 u79 79),(R Z564 u79 79)⟩,Z1381,Z2226,Z3397⟩,⟨⟨Z782,(R Z4145 u56 56),Z782,Z782⟩,Z1533,Z2374,Z3620⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3881,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1023,(R u109 Z1886 109),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z423 1),(R Z3967 u79 79),(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1233 u96 96),Z2059,Z3113⟩,⟨⟨Z616,Z4053,Z616,Z616⟩,(R u32 Z1411 32),Z2255,Z3467⟩,⟨Z816,(R u32 Z1625 32),Z2472,Z3686⟩⟩,⟨⟨⟨Z281,Z3907,Z281,Z281⟩,Z1070,(R u98 Z1936 98),(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨Z489,Z3986,Z489,Z489⟩,(R Z1285 u121 121),(R u34 Z2125 34),Z3220⟩,⟨⟨(R u109 Z664 109),Z4093,(R u109 Z664 109),(R u109 Z664 109)⟩,Z1455,Z2274,Z3539⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1739 98),(R u34 (R u18 Z2560 18) 34),Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3762,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z907 82),Z1751,(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z289,Z3913,Z289,Z289⟩,(R u18 Z1083 18),(R u98 Z1944 98),(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨Z512,Z3995,Z512,Z512⟩,(R u18 Z1297 18),(R u98 Z2148 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z700,Z4105,Z700,Z700⟩,(R (R Z1473 u31 31) u61 61),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3546⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3809,(R u1 Z103 1),(R u1 Z103 1)⟩,Z941,(R Z1795 u97 97),(R Z2673 u56 56)⟩,⟨⟨Z320,Z3933,Z320,Z320⟩,Z1130,(R u119 Z1996 119),(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨Z541,Z4016,Z541,Z541⟩,Z1341,(R Z2196 u59 59),Z3321⟩,⟨⟨Z739,Z4133,Z739,Z739⟩,Z1506,(R u109 Z2359 109),Z3594⟩⟩,⟨⟨⟨Z184,Z3858,Z184,Z184⟩,(R u18 Z984 18),(R u98 Z1839 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z400,Z3954,Z400,Z400⟩,(R u32 Z1199 32),Z2045,(R Z3016 u121 121)⟩,⟨⟨Z595,Z4038,Z595,Z595⟩,(R (R Z1392 u95 95) u123 123),Z2232,Z3437⟩,⟨⟨(R u32 Z787 32),Z4152,(R u32 Z787 32),(R u32 Z787 32)⟩,Z1546,(R u63 Z2392 63),Z3639⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3886,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1038,(R Z1901 u97 97),Z2788⟩,⟨⟨(R u65 Z440 65),(R Z3974 u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 Z1245 57),(R u57 Z2074 57),(R Z3121 u123 123)⟩,⟨⟨Z621,Z4059,Z621,Z621⟩,Z1424,Z2261,Z3495⟩,⟨(R (R Z827 u79 79) u96 96),(R u32 (R Z1631 u31 31) 32),(R (R Z2485 u111 111) u128 128),Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z914 82),Z1764,Z2610⟩,⟨⟨Z302,Z3918,Z302,Z302⟩,(R u18 Z1094 18),Z1955,(R u119 Z2886 119)⟩,⟨⟨Z519,Z4002,Z519,Z519⟩,(R u18 Z1305 18),(R u98 Z2157 98),(R Z3229 u128 128)⟩,⟨⟨Z717,Z4109,Z717,Z717⟩,Z1490,(R (R u109 Z2327 109) u125 125),Z3559⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R u65 Z118 65),(R u65 Z118 65)⟩,Z960,(R u34 Z1801 34),Z2690⟩,⟨⟨Z333,Z3938,Z333,Z333⟩,(R (R Z1151 u31 31) u55 55),Z2013,(R u57 Z2966 57)⟩,⟨⟨Z548,Z4022,Z548,Z548⟩,Z1355,Z2211,Z3328⟩,⟨⟨(R Z749 u31 31),(R Z4137 u56 56),(R Z749 u31 31),(R Z749 u31 31)⟩,(R u32 Z1512 32),(R u109 Z2364 109),Z3613⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3866,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z999 82),Z1852,Z2736⟩,⟨⟨Z404,Z3959,Z404,Z404⟩,Z1215,Z2052,Z3087⟩,⟨⟨Z600,Z4043,Z600,Z600⟩,(R u32 Z1399 32),Z2240,Z3452⟩,⟨⟨Z792,Z4157,Z792,Z792⟩,(R u32 Z1617 32),Z2435,Z3651⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3898,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1048,(R u34 Z1911 34),Z2799⟩,⟨⟨(R u65 Z447 65),(R Z3979 u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1254 57),Z2094,Z3194⟩,⟨⟨(R Z643 u45 45),Z4064,(R Z643 u45 45),(R Z643 u45 45)⟩,Z1436,Z2267,Z3505⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1669 1) 34),(R u57 Z2499 57),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3793,(R u65 Z31 65),(R u65 Z31 65)⟩,Z924,Z1770,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z309,Z3922,Z309,Z309⟩,(R u82 Z1109 82),Z1965,(R u119 Z2892 119)⟩,⟨⟨Z528,Z4006,Z528,Z528⟩,(R u82 Z1322 82),(R u98 Z2163 98),(R u63 Z3267 63)⟩,⟨⟨Z721,Z4115,Z721,Z721⟩,(R (R Z1497 u95 95) u125 125),Z2342,Z3574⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3835,(R u65 Z128 65),(R u65 Z128 65)⟩,Z966,(R u34 Z1813 34),Z2695⟩,⟨⟨Z353,Z3942,Z353,Z353⟩,(R u119 Z1159 119),Z2029,(R u57 Z2972 57)⟩,⟨⟨(R Z560 u79 79),Z4027,(R Z560 u79 79),(R Z560 u79 79)⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2222 u111 111) u123 123),Z3337⟩,⟨⟨Z779,Z4142,Z779,Z779⟩,(R u32 Z1516 32),Z2369,Z3617⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3875,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1011 82),(R Z1877 u45 45),Z2761⟩,⟨⟨(R u1 Z417 1),(R Z3963 u79 79),(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1229 u96 96),Z2056,(R Z3096 u59 59)⟩,⟨⟨Z613,Z4048,Z613,Z613⟩,Z1404,Z2252,Z3463⟩,⟨⟨(R u32 Z796 32),(R Z4163 u56 56),(R u32 Z796 32),(R u32 Z796 32)⟩,(R u32 Z1622 32),Z2458,Z3680⟩⟩,⟨⟨⟨Z275,Z3902,Z275,Z275⟩,Z1063,(R u34 Z1918 34),Z2805⟩,⟨⟨Z455,Z3983,Z455,Z455⟩,Z1267,Z2117,(R Z3199 u61 61)⟩,⟨⟨(R u109 Z653 109),Z4087,(R u109 Z653 109),(R u109 Z653 109)⟩,Z1447,Z2271,Z3524⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1735 98),Z2541,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3801,(R u1 Z99 1),(R u1 Z99 1)⟩,Z936,Z1781,Z2647⟩,⟨⟨Z316,Z3928,Z316,Z316⟩,(R u82 Z1119 82),(R Z1982 u55 55),(R u57 Z2920 57)⟩,⟨⟨Z532,(R Z4010 u56 56),Z532,Z532⟩,(R u82 Z1329 82),Z2179,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z726,Z4119,Z726,Z726⟩,(R u32 Z1501 32),(R Z2354 u45 45),Z3579⟩⟩,⟨⟨⟨Z172,Z3847,Z172,Z172⟩,(R u18 Z974 18),(R u98 Z1829 98),Z2700⟩,⟨⟨Z383,Z3949,Z383,Z383⟩,(R u32 Z1184 32),Z2041,Z3004⟩,⟨⟨Z565,Z4032,Z565,Z565⟩,(R Z1388 u95 95),Z2228,Z3424⟩,⟨⟨(R u32 Z783 32),(R Z4146 u56 56),(R u32 Z783 32),(R u32 Z783 32)⟩,Z1534,Z2375,Z3632⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3882,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1025,(R u109 Z1887 109),(R Z2779 u56 56)⟩,⟨⟨(R u1 Z424 1),(R Z3969 u79 79),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1235,Z2060,Z3117⟩,⟨⟨Z617,Z4054,Z617,Z617⟩,(R u32 Z1412 32),Z2256,Z3488⟩,⟨Z818,(R u32 (R Z1627 u31 31) 32),Z2476,Z3688⟩⟩,⟨⟨⟨Z282,Z3909,Z282,Z282⟩,Z1072,(R u98 Z1937 98),(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨Z497,Z3989,Z497,Z497⟩,(R Z1286 u121 121),(R u34 Z2128 34),Z3221⟩,⟨⟨(R Z665 u79 79),(R Z4095 u56 56),(R Z665 u79 79),(R Z665 u79 79)⟩,Z1464,(R u109 Z2307 109),Z3540⟩,⟨(R u82 Z901 82),(R u98 Z1740 98),(R u34 (R u18 Z2561 18) 34),Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u82 Z909 82),Z1752,Z2594⟩,⟨⟨(R Z296 u66 66),(R Z3914 u56 56),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1087 18),(R u98 Z1948 98),(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z513,Z3996,Z513,Z513⟩,(R u18 Z1299 18),(R u98 Z2151 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z702,Z4106,Z702,Z702⟩,Z1478,(R (R u109 Z2324 109) u111 111),Z3547⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3810,(R u65 Z115 65),(R u65 Z115 65)⟩,Z948,(R Z1796 u97 97),Z2678⟩,⟨⟨Z329,Z3934,Z329,Z329⟩,Z1132,(R u119 Z2003 119),(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨Z542,Z4017,Z542,Z542⟩,Z1343,Z2198,Z3323⟩,⟨⟨(R Z745 u31 31),Z4134,(R Z745 u31 31),(R Z745 u31 31)⟩,Z1507,(R u109 Z2361 109),Z3595⟩⟩,⟨⟨⟨Z185,Z3860,Z185,Z185⟩,(R u18 Z985 18),(R u98 Z1840 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z401,Z3955,Z401,Z401⟩,(R Z1205 u56 56),Z2046,Z3071⟩,⟨⟨Z596,Z4039,Z596,Z596⟩,(R (R Z1393 u95 95) u123 123),Z2233,Z3445⟩,⟨⟨(R u32 Z789 32),Z4153,(R u32 Z789 32),(R u32 Z789 32)⟩,(R Z1547 u96 96),(R u63 Z2399 63),Z3641⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3895,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1039,Z1905,Z2793⟩,⟨⟨(R u65 Z441 65),(R Z3975 u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1247,(R u57 Z2080 57),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z630,Z4060,Z630,Z630⟩,Z1428,Z2262,Z3496⟩,⟨Z830,(R u34 (R u1 Z1663 1) 34),(R (R Z2486 u111 111) u128 128),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3787,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 (R Z916 u66 66) 82),Z1765,(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z305,(R Z3919 u79 79),Z305,Z305⟩,(R u82 Z1103 82),Z1958,(R u119 Z2888 119)⟩,⟨⟨Z522,Z4003,Z522,Z522⟩,(R u18 Z1306 18),(R u98 Z2158 98),(R u63 Z3235 63)⟩,⟨⟨Z718,(R Z4110 u56 56),Z718,Z718⟩,(R Z1494 u95 95),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3560⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,Z961,(R u34 Z1802 34),Z2691⟩,⟨⟨Z342,Z3939,Z342,Z342⟩,(R (R Z1153 u31 31) u55 55),Z2016,(R u57 Z2968 57)⟩,⟨⟨Z554,Z4023,Z554,Z554⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2217 u111 111) u123 123),Z3331⟩,⟨⟨(R Z750 u31 31),Z4139,(R Z750 u31 31),(R Z750 u31 31)⟩,(R u32 Z1513 32),(R u109 Z2365 109),Z3614⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3868,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1000 82),Z1855,(R u119 Z2742 119)⟩,⟨⟨Z405,Z3960,Z405,Z405⟩,Z1218,Z2053,(R Z3092 u59 59)⟩,⟨⟨Z606,Z4044,Z606,Z606⟩,(R u32 Z1400 32),Z2241,Z3456⟩,⟨⟨(R u32 Z793 32),(R Z4158 u56 56),(R u32 Z793 32),(R u32 Z793 32)⟩,(R u32 Z1618 32),Z2446,Z3663⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3899,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1051,(R u34 Z1912 34),Z2800⟩,⟨⟨(R u65 Z449 65),(R Z3980 u79 79),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1256,(R u109 Z2097 109),Z3195⟩,⟨⟨Z650,Z4079,Z650,Z650⟩,Z1440,Z2268,Z3506⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1723 34),Z2511,Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3794,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z926,Z1777,(R u119 Z2627 119)⟩,⟨⟨Z310,Z3923,Z310,Z310⟩,(R u82 Z1113 82),Z1969,Z2897⟩,⟨⟨Z529,Z4007,Z529,Z529⟩,(R u82 Z1323 82),Z2166,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z722,Z4116,Z722,Z722⟩,(R Z1498 u125 125),Z2343,Z3575⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3837,(R u65 Z129 65),(R u65 Z129 65)⟩,Z970,(R u98 Z1826 98),Z2696⟩,⟨⟨Z379,Z3943,Z379,Z379⟩,(R u119 Z1168 119),(R Z2034 u56 56),Z2981⟩,⟨⟨(R Z561 u79 79),Z4028,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1370,Z2223,Z3339⟩,⟨⟨(R u32 Z780 32),Z4143,(R u32 Z780 32),(R u32 Z780 32)⟩,Z1525,Z2370,Z3618⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3879,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1012 82),(R u109 Z1880 109),Z2762⟩,⟨⟨(R u1 Z420 1),(R Z3964 u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1230 u96 96),Z2057,Z3111⟩,⟨⟨Z614,Z4049,Z614,Z614⟩,(R u32 Z1406 32),Z2253,Z3464⟩,⟨⟨(R u32 Z797 32),(R Z4164 u56 56),(R u32 Z797 32),(R u32 Z797 32)⟩,(R u32 Z1623 32),Z2459,Z3683⟩⟩,⟨⟨⟨Z276,Z3904,Z276,Z276⟩,Z1064,(R u34 Z1922 34),(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨Z471,Z3984,Z471,Z471⟩,Z1273,(R u34 Z2119 34),(R Z3200 u61 61)⟩,⟨⟨(R u109 Z654 109),Z4088,(R u109 Z654 109),(R u109 Z654 109)⟩,Z1452,Z2272,Z3536⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1736 98),(R u34 (R u18 Z2551 18) 34),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3803,(R u1 Z100 1),(R u1 Z100 1)⟩,Z937,Z1790,Z2655⟩,⟨⟨Z317,Z3929,Z317,Z317⟩,(R u82 Z1120 82),(R Z1983 u55 55),(R u57 Z2921 57)⟩,⟨⟨Z533,Z4013,Z533,Z533⟩,(R u82 Z1331 82),(R Z2191 u59 59),Z3317⟩,⟨⟨Z729,(R Z4120 u56 56),Z729,Z729⟩,(R u32 Z1502 32),(R u109 Z2356 109),Z3582⟩⟩,⟨⟨⟨Z174,Z3848,Z174,Z174⟩,(R u18 Z981 18),(R u98 Z1836 98),Z2710⟩,⟨⟨Z389,Z3950,Z389,Z389⟩,(R u32 Z1187 32),Z2042,Z3007⟩,⟨⟨Z588,Z4033,Z588,Z588⟩,(R (R Z1389 u95 95) u123 123),Z2229,Z3427⟩,⟨⟨Z784,Z4149,Z784,Z784⟩,Z1535,Z2381,Z3633⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3883,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1027,(R u109 Z1892 109),Z2781⟩,⟨⟨(R u1 Z426 1),(R Z3970 u79 79),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1236,Z2063,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z618,Z4056,Z618,Z618⟩,(R u32 Z1413 32),Z2257,Z3489⟩,⟨Z821,(R u32 (R Z1628 u31 31) 32),(R (R Z2482 u111 111) u128 128),Z3689⟩⟩,⟨⟨⟨Z283,Z3910,Z283,Z283⟩,Z1076,(R u98 Z1938 98),(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨Z498,Z3991,Z498,Z498⟩,Z1288,(R u34 Z2132 34),Z3222⟩,⟨⟨Z671,Z4099,Z671,Z671⟩,(R (R Z1469 u31 31) u61 61),(R u109 Z2309 109),Z3542⟩,⟨(R u82 Z902 82),(R u98 Z1742 98),(R u98 (R u82 Z2577 82) 98),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3764,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z910 82),Z1754,Z2597⟩,⟨⟨(R Z298 u66 66),Z3916,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1088 18),(R u98 Z1949 98),(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z517,Z3999,Z517,Z517⟩,(R u18 Z1302 18),(R u98 Z2152 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z713,Z4107,Z713,Z713⟩,Z1479,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3553⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,(R u65 Z116 65),(R u65 Z116 65)⟩,Z951,Z1799,Z2681⟩,⟨⟨Z330,Z3935,Z330,Z330⟩,Z1135,(R Z2006 u111 111),(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z546,Z4018,Z546,Z546⟩,Z1344,Z2200,Z3325⟩,⟨⟨(R Z747 u31 31),Z4135,(R Z747 u31 31),(R Z747 u31 31)⟩,Z1509,(R u109 Z2362 109),Z3596⟩⟩,⟨⟨⟨Z186,Z3861,Z186,Z186⟩,(R u82 Z997 82),(R u98 Z1841 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z402,Z3956,Z402,Z402⟩,Z1211,Z2047,Z3085⟩,⟨⟨Z597,Z4041,Z597,Z597⟩,Z1394,Z2235,Z3447⟩,⟨⟨Z790,(R Z4154 u56 56),Z790,Z790⟩,(R Z1548 u96 96),(R u63 Z2401 63),Z3642⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3896,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1043,(R u34 Z1906 34),Z2794⟩,⟨⟨(R u65 Z443 65),(R Z3976 u79 79),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1248 57),(R Z2086 u45 45),(R Z3123 u128 128)⟩,⟨⟨Z632,(R Z4061 u56 56),Z632,Z632⟩,Z1429,Z2265,Z3498⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1666 1) 34),(R Z2487 u128 128),Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3789,(R u65 Z28 65),(R u65 Z28 65)⟩,Z917,Z1766,(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z307,Z3920,Z307,Z307⟩,(R u82 Z1107 82),Z1959,(R u119 Z2889 119)⟩,⟨⟨Z524,Z4004,Z524,Z524⟩,(R u82 Z1316 82),(R u98 Z2160 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z719,Z4112,Z719,Z719⟩,(R (R Z1495 u95 95) u125 125),Z2329,Z3561⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R u65 Z126 65),(R u65 Z126 65)⟩,Z963,(R u34 Z1810 34),Z2692⟩,⟨⟨(R Z347 u79 79),(R Z3940 u79 79),(R Z347 u79 79),(R Z347 u79 79)⟩,(R (R Z1154 u31 31) u55 55),Z2020,(R u57 Z2969 57)⟩,⟨⟨Z558,Z4025,Z558,Z558⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2219 u111 111) u123 123),Z3333⟩,⟨⟨Z777,Z4140,Z777,Z777⟩,(R u32 Z1514 32),Z2367,Z3615⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3873,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1007 82),Z1868,(R Z2751 u125 125)⟩,⟨⟨Z406,(R Z3961 u79 79),Z406,Z406⟩,Z1224,Z2054,(R Z3093 u59 59)⟩,⟨⟨Z607,Z4045,Z607,Z607⟩,(R u32 Z1401 32),Z2242,Z3460⟩,⟨⟨(R u32 Z794 32),Z4160,(R u32 Z794 32),(R u32 Z794 32)⟩,(R u32 Z1619 32),Z2448,Z3665⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3900,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1057,(R u34 Z1916 34),Z2802⟩,⟨⟨(R u65 Z450 65),Z3981,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1262,(R u109 Z2103 109),Z3196⟩,⟨⟨(R u109 Z651 109),Z4081,(R u109 Z651 109),(R u109 Z651 109)⟩,(R Z1441 u96 96),Z2269,Z3517⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1726 34),(R (R Z2538 u97 97) u121 121),Z3719⟩⟩⟩,⟨⟨⟨⟨Z88,Z3799,Z88,Z88⟩,Z934,Z1779,Z2630⟩,⟨⟨Z314,Z3924,Z314,Z314⟩,(R u82 Z1114 82),Z1971,Z2898⟩,⟨⟨Z530,Z4008,Z530,Z530⟩,(R u82 Z1325 82),Z2170,(R u63 Z3270 63)⟩,⟨⟨Z723,Z4117,Z723,Z723⟩,(R (R Z1499 u95 95) u125 125),Z2344,Z3577⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3839,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z971 18),(R u98 Z1827 98),Z2697⟩,⟨⟨Z380,Z3944,Z380,Z380⟩,(R Z1176 u95 95),(R Z2037 u56 56),Z2991⟩,⟨⟨(R Z563 u79 79),Z4029,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1375,Z2224,Z3341⟩,⟨⟨Z781,Z4144,Z781,Z781⟩,Z1532,Z2371,Z3619⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3880,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1021,Z1882,Z2763⟩,⟨⟨(R u1 Z421 1),(R Z3965 u79 79),(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1232 u96 96),Z2058,Z3112⟩,⟨⟨Z615,Z4051,Z615,Z615⟩,(R u32 Z1407 32),Z2254,Z3465⟩,⟨⟨Z814,Z4167,Z814,Z814⟩,(R u32 Z1624 32),Z2460,Z3684⟩⟩,⟨⟨⟨Z277,Z3906,Z277,Z277⟩,Z1069,(R u98 Z1932 98),(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨Z486,Z3985,Z486,Z486⟩,(R Z1283 u121 121),(R u34 Z2122 34),(R Z3201 u61 61)⟩,⟨⟨(R u109 Z663 109),Z4091,(R u109 Z663 109),(R u109 Z663 109)⟩,Z1453,Z2273,Z3538⟩,⟨(R u18 Z898 18),(R u98 Z1737 98),(R u34 (R u18 Z2557 18) 34),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3805,(R u1 Z101 1),(R u1 Z101 1)⟩,Z938,Z1792,Z2656⟩,⟨⟨Z318,Z3931,Z318,Z318⟩,Z1126,(R Z1984 u55 55),(R u57 Z2932 57)⟩,⟨⟨Z534,Z4014,Z534,Z534⟩,(R u82 Z1332 82),(R Z2193 u59 59),Z3318⟩,⟨⟨Z735,Z4122,Z735,Z735⟩,(R u32 Z1503 32),(R u109 Z2357 109),Z3589⟩⟩,⟨⟨⟨Z175,Z3849,Z175,Z175⟩,(R u18 Z982 18),(R u98 Z1837 98),Z2719⟩,⟨⟨Z395,Z3952,Z395,Z395⟩,(R u32 Z1190 32),Z2043,(R Z3013 u121 121)⟩,⟨⟨Z590,Z4034,Z590,Z590⟩,(R (R Z1390 u95 95) u123 123),Z2230,Z3428⟩,⟨⟨(R u32 Z785 32),Z4150,(R u32 Z785 32),(R u32 Z785 32)⟩,Z1536,(R u63 Z2388 63),Z3635⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3884,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1032,(R u109 Z1893 109),Z2782⟩,⟨⟨(R u65 Z434 65),(R Z3972 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1239 57),Z2064,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z619,Z4057,Z619,Z619⟩,Z1418,Z2258,Z3491⟩,⟨(R (R Z824 u79 79) u96 96),(R u32 (R Z1629 u31 31) 32),(R Z2483 u111 111),Z3690⟩⟩,⟨⟨⟨Z287,Z3911,Z287,Z287⟩,(R u18 Z1077 18),(R u98 Z1942 98),(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨(R Z509 u66 66),Z3993,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1290 18),(R u34 Z2134 34),Z3223⟩,⟨⟨Z694,Z4101,Z694,Z694⟩,(R (R Z1470 u31 31) u61 61),(R u109 Z2311 109),Z3543⟩,⟨(R u82 Z903 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R u82 Z2583 82) 98),Z3758⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
