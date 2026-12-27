import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s2394387 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 62126769446953) (lf 1663131) (lf 1294366)) (node (lf 1204243) (lf 66524279136281) (lf 132507057660081) (lf 1204243)) (node (lf 2080612379) (lf 1745097) (lf 3408159) (lf 2080612379)) (node (lf 126456052383911) (lf 62127843434569) (lf 3342697) (lf 126456052383911))) (node (node (lf 11476787339) (lf 132504104607913) (lf 15571148998) (lf 117660629778496)) (node (lf 99516339658901) (lf 136901614297241) (lf 958517) (lf 99516339658901)) (node (lf 990878240020267148) (lf 7047028807) (lf 3522863) (lf 990878240020267148)) (node (lf 15637881001) (lf 1522263958689046546) (lf 3375481) (lf 15637881001))) (node (node (lf 25840603766799) (lf 7852171315) (lf 132506789404873) (lf 25840603766799)) (node (lf 47830836371463) (lf 172626681348122) (lf 136905573990584) (lf 47830836371463)) (node (lf 10671571086) (lf 5302214667) (lf 3375425) (lf 10671571086)) (node (lf 15906218155) (lf 14832803989) (lf 3539327) (lf 15906218155))) (node (node (lf 113811198697611) (lf 1396146674501828646) (lf 1941613) (lf 113811198697611)) (node (lf 1253401) (lf 35738221944865) (lf 3162371) (lf 1253401)) (node (lf 1482925) (lf 15906611405) (lf 3342675) (lf 1482925)) (node (lf 97318524477583) (lf 1777753) (lf 117657945423896) (lf 97318524477583)))) (node (node (node (lf 2617368583) (lf 97318524526737) (lf 1567303803253391388) (lf 105564793733166)) (node (lf 5570453523) (lf 66524816023593) (lf 132506990543024) (lf 5570453523)) (node (lf 87421711769747) (lf 56630687948871) (lf 3522847) (lf 87421711769747)) (node (lf 7046766631) (lf 114912858316945) (lf 3457387) (lf 7046766631))) (node (node (lf 13624500363) (lf 8855301943827363070096) (lf 1908841) (lf 136352327729216)) (node (lf 810733705035423890) (lf 106115288604825) (lf 16645005524) (lf 810733705035423890)) (node (lf 1302559) (lf 14564270279) (lf 3408183) (lf 1302559)) (node (lf 3154485291) (lf 14430134419) (lf 3219847) (lf 3154485291))) (node (node (lf 43432789794827) (lf 12416622771) (lf 128108608430249) (lf 43432789794827)) (node (lf 100615582834835) (lf 4362575901) (lf 7852630077) (lf 100615582834835)) (node (lf 18144022470673) (lf 13893197963) (lf 3178821) (lf 18144022470673)) (node (lf 12684992653) (lf 12617996333166656897094) (lf 95667175669776) (lf 12684992653))) (node (node (lf 927837191354318991) (lf 100617327796375) (lf 892973) (lf 927837191354318991)) (node (lf 101715094462613) (lf 11806492703664571351072) (lf 3326211) (lf 101715094462613)) (node (lf 56628003282983) (lf 12322848423588720590862) (lf 3244381) (lf 56628003282983)) (node (lf 96768768655502) (lf 136903762043093) (lf 86871887822876) (lf 96768768655502)))) (node (node (node (lf 109962438246537) (lf 132503030849705) (lf 6376054815) (lf 105565330604086)) (node (lf 12013756563) (lf 94300641436780481642561560) (lf 7852548147) (lf 12013756563)) (node (lf 10537361547) (lf 127007486189767) (lf 3309861) (lf 10537361547)) (node (lf 11879653543) (lf 132505178579089) (lf 3457393) (lf 11879653543))) (node (node (lf 112710479093899) (lf 3691405331) (lf 66527500755017) (lf 136353267253326)) (node (lf 17044108140551) (lf 9150418326558640242840) (lf 13872528070710125199448) (lf 17044108140551)) (node (lf 17044242358287) (lf 15638077641) (lf 3211577) (lf 17044242358287)) (node (lf 352267) (lf 7852433491) (lf 3473789) (lf 352267))) (node (node (lf 87420906365067) (lf 12416622741) (lf 1117020816129196200) (lf 87420906365067)) (node (lf 118209782161559) (lf 499741) (lf 1056863) (lf 118209782161559)) (node (lf 35736342749201) (lf 7315497035) (lf 3342663) (lf 35736342749201)) (node (lf 26941189316623) (lf 119311441748167) (lf 1179664) (lf 26941189316623))) (node (node (lf 79724190736521) (lf 100617260679318) (lf 15906472108) (lf 79724190736521)) (node (lf 119309428007061) (lf 106115490054320) (lf 3482023) (lf 119309428007061)) (node (lf 56628540137479) (lf 113813078204559) (lf 3514795) (lf 56628540137479)) (node (lf 26941189365777) (lf 136903762043033) (lf 126454307012636) (lf 26941189365777)))) (node (node (node (lf 2885902347) (lf 106114751766673) (lf 1612345848116297798) (lf 126456051843126)) (node (lf 1220629) (lf 106115288719529) (lf 203416228479026) (lf 1220629)) (node (lf 103914386186389) (lf 126457663258823) (lf 3359023) (lf 103914386186389)) (node (lf 12416589993) (lf 1080978823225868432) (lf 3391859) (lf 12416589993))) (node (node (lf 918828892453732493) (lf 12081062034) (lf 13282160193960348811304) (lf 2031736)) (node (lf 30238650327059) (lf 3422904347) (lf 136905641238713) (lf 30238650327059)) (node (lf 10551960966121102950414) (lf 15638012041) (lf 3473723) (lf 10551960966121102950414)) (node (lf 1417261) (lf 14295916693) (lf 3408255) (lf 1417261))) (node (node (lf 113810124972175) (lf 16443154581) (lf 199018853187658) (lf 113810124972175)) (node (lf 118209782210711) (lf 105565801316524) (lf 1056833) (lf 118209782210711)) (node (lf 35736342700049) (lf 15906480331) (lf 3359055) (lf 35736342700049)) (node (lf 1360113478899384334) (lf 118761685926086) (lf 85772107743256) (lf 1360113478899384334))) (node (node (lf 792713258540826760) (lf 35737953558569) (lf 13577380161132188991568) (lf 792713258540826760)) (node (lf 7969822186296669536392) (lf 630857) (lf 3457297) (lf 7969822186296669536392)) (node (lf 127005875314855) (lf 114363102445710) (lf 3457383) (lf 127005875314855)) (node (lf 35737416622097) (lf 1117012018828214424) (lf 100066161770526) (lf 35737416622097))))) (node (node (node (node (lf 1204363) (lf 62126769446929) (lf 120960373571738) (lf 126454441230366)) (node (lf 1812127763) (lf 35737953542169) (lf 132506789224625) (lf 1812127763)) (node (lf 2080595987) (lf 1745101) (lf 3440927) (lf 2080595987)) (node (lf 126456052433063) (lf 62127843434513) (lf 3359083) (lf 126456052433063))) (node (node (lf 13624270987) (lf 132503030800529) (lf 15571148966) (lf 1572928)) (node (lf 117108525703317) (lf 106115288703129) (lf 8121131093) (lf 117108525703317)) (node (lf 990895282651873428) (lf 7047094345) (lf 3211569) (lf 990895282651873428)) (node (lf 15637749897) (lf 14430150867) (lf 3424633) (lf 15637749897))) (node (node (lf 43432789811215) (lf 4094107701) (lf 132506789404841) (lf 43432789811215)) (node (lf 47832447049751) (lf 1548349) (lf 1121530463204868280) (lf 47832447049751)) (node (lf 10671538318) (lf 1486230763086635018) (lf 3440961) (lf 10671538318)) (node (lf 12685025453) (lf 9003002018649834406036) (lf 83572547584016) (lf 12685025453))) (node (node (lf 113811198828687) (lf 1396146674501828630) (lf 925805) (lf 113811198828687)) (node (lf 31338296188951) (lf 35737953509409) (lf 3187075) (lf 31338296188951)) (node (lf 12081004712) (lf 8707854109071898132620) (lf 3424599) (lf 12081004712)) (node (lf 792729753094504590) (lf 66526426882133) (lf 1245208) (lf 792729753094504590)))) (node (node (node (lf 2617434119) (lf 132503030849709) (lf 14832803997) (lf 1425454)) (node (lf 10403111059) (lf 66524816023577) (lf 132506722107568) (lf 10403111059)) (node (lf 87421711769739) (lf 12027664488512367419398) (lf 3178789) (lf 87421711769739)) (node (lf 3825606697) (lf 132505178595529) (lf 3539307) (lf 3825606697))) (node (node (lf 7453250302387237781643) (lf 1466419) (lf 66528037642343) (lf 1687630)) (node (lf 954862087519248530) (lf 136902151184553) (lf 16443408564) (lf 954862087519248530)) (node (lf 18144022454295) (lf 15638012103) (lf 3424567) (lf 18144022454295)) (node (lf 368683) (lf 117661972979858) (lf 3375485) (lf 368683))) (node (node (lf 25840603750407) (lf 12685058227) (lf 136905372803273) (lf 25840603750407)) (node (lf 118207768879251) (lf 532541) (lf 1711438234930479164) (lf 118207768879251)) (node (lf 35736342749213) (lf 113263389532298) (lf 3227973) (lf 35736342749213)) (node (lf 15906349229) (lf 12617996333166656897046) (lf 100065222246416) (lf 15906349229))) (node (node (lf 44532435656719) (lf 101167352135846) (lf 7584194637) (lf 44532435656719)) (node (lf 119307280507029) (lf 11806492703664571285536) (lf 3350935) (lf 119307280507029)) (node (lf 30239724199943) (lf 12322848423038629232654) (lf 3293533) (lf 30239724199943)) (node (lf 96218677297294) (lf 119311441764505) (lf 100066027552796) (lf 96218677297294)))) (node (node (node (lf 109962438312073) (lf 106114751783057) (lf 6375989279) (lf 113261912113206)) (node (lf 14161240211) (lf 106115288719541) (lf 203417436569682) (lf 14161240211)) (node (lf 10671579283) (lf 127008023060679) (lf 3326245) (lf 10671579283)) (node (lf 12416524455) (lf 132505178546321) (lf 3482023) (lf 12416524455))) (node (node (lf 95118293082253) (lf 450611) (lf 66527500754985) (lf 1753174)) (node (lf 30238650343447) (lf 4094058539) (lf 13872528070710125199416) (lf 30238650343447)) (node (lf 10551681742394114621454) (lf 14027399305) (lf 3359035) (lf 10551681742394114621454)) (node (lf 96218878664843) (lf 7852499029) (lf 3539325) (lf 96218878664843))) (node (node (lf 96216999387275) (lf 16443187381) (lf 1117024664621220008) (lf 96216999387275)) (node (lf 100615985488019) (lf 4362575925) (lf 25636634718) (lf 100615985488019)) (node (lf 18143888220177) (lf 6241787981) (lf 3162443) (lf 18143888220177)) (node (lf 25841409253391) (lf 119311441748119) (lf 126453501706256) (lf 25841409253391))) (node (node (lf 97316510998665) (lf 1515577) (lf 1974385) (lf 97316510998665)) (node (lf 828746454143238280) (lf 12953551032) (lf 3514795) (lf 828746454143238280)) (node (lf 10847144907794660253702) (lf 114363102478534) (lf 3359079) (lf 10847144907794660253702)) (node (lf 35737416622121) (lf 136903762026649) (lf 131951865233436) (lf 35737416622121)))) (node (node (node (lf 9597722763) (lf 132504104607917) (lf 1612345848116297766) (lf 131953610063926)) (node (lf 86321931657363) (lf 106115288719513) (lf 2007157) (lf 86321931657363)) (node (lf 103914386137229) (lf 126458200129735) (lf 3408175) (lf 103914386137229)) (node (lf 11879653513) (lf 1728595) (lf 3424627) (lf 11879653513))) (node (node (lf 1171471) (lf 12215279762) (lf 13282196222757367775272) (lf 131956831289446)) (node (lf 47830836371475) (lf 172627352502314) (lf 136904835801273) (lf 47830836371475)) (node (lf 10551960965571011592206) (lf 8560262142083443769480) (lf 3506491) (lf 10551960965571011592206)) (node (lf 4094009387) (lf 14832836821) (lf 3441023) (lf 4094009387))) (node (node (lf 113811198713999) (lf 9002857885867424759956) (lf 199018853187626) (lf 113811198713999)) (node (lf 819742003801809042) (lf 103915929829532) (lf 8658034801) (lf 819742003801809042)) (node (lf 160532187676712) (lf 14832771277) (lf 3457359) (lf 160532187676712)) (node (lf 1360112928808026126) (lf 118761685926038) (lf 86871619387416) (lf 1360112928808026126))) (node (node (lf 936828446616682632) (lf 35737953558553) (lf 13577380161132188991536) (lf 936828446616682632)) (node (lf 972878684850667656) (lf 696393) (lf 3277083) (lf 972878684850667656)) (node (lf 127005875364007) (lf 113813011087502) (lf 3539303) (lf 127005875364007)) (node (lf 62126769446959) (lf 1810643) (lf 105563719991326) (lf 62126769446959))))) (node (node (node (node (lf 1196170) (lf 91882494582086001678942224) (lf 1810525) (lf 131951999451166)) (node (lf 3422740499) (lf 66524816023605) (lf 132506990739664) (lf 3422740499)) (node (lf 2080595979) (lf 14228750536) (lf 3473695) (lf 2080595979)) (node (lf 3288670247) (lf 62127843418129) (lf 3391851) (lf 3288670247))) (node (node (lf 11476885643) (lf 132504104607889) (lf 127558852591782) (lf 126456722931776)) (node (lf 117110136316053) (lf 136902151184565) (lf 8121131061) (lf 117110136316053)) (node (lf 990895282651873420) (lf 7047159881) (lf 3424565) (lf 990895282651873420)) (node (lf 8560118009301034123400) (lf 118211795902611) (lf 3449251) (lf 8560118009301034123400))) (node (node (lf 43433863553039) (lf 7852204085) (lf 136904835915977) (lf 43433863553039)) (node (lf 47832446984199) (lf 4362575925) (lf 136904768684216) (lf 47832446984199)) (node (lf 87421510402190) (lf 13893214411) (lf 3522881) (lf 87421510402190)) (node (lf 11879686285) (lf 1761367) (lf 85771570872336) (lf 11879686285))) (node (node (lf 783713206245908618) (lf 1396146674501730326) (lf 7584194637) (lf 783713206245908618)) (node (lf 31337759301641) (lf 70922862534705) (lf 3260675) (lf 31337759301641)) (node (lf 1368103) (lf 1695823) (lf 3490135) (lf 1368103)) (node (lf 96768768688294) (lf 66526426882121) (lf 131951596797976) (lf 96768768688294)))) (node (node (node (lf 110511187435657) (lf 106114751783081) (lf 14832738461) (lf 131953073193006)) (node (lf 12013723795) (lf 94298575369917379513745432) (lf 1085497268139327664) (lf 12013723795)) (node (lf 10671595675) (lf 12027736546106405347334) (lf 3195173) (lf 10671595675)) (node (lf 7046832169) (lf 114912858284177) (lf 3285391) (lf 7046832169))) (node (node (lf 86321394720907) (lf 3691421747) (lf 62129454243913) (lf 126457662455886)) (node (lf 1237015) (lf 136902151184537) (lf 2039929) (lf 1237015)) (node (lf 18144022454287) (lf 13490512009) (lf 3473719) (lf 18144022454287)) (node (lf 3154468875) (lf 1744981) (lf 3391869) (lf 3154468875))) (node (node (lf 43432789794823) (lf 16443154611) (lf 136905372803241) (lf 43432789794823)) (node (lf 100615985504407) (lf 499765) (lf 1711438234930348092) (lf 100615985504407)) (node (lf 18144022437905) (lf 1679437) (lf 3293509) (lf 18144022437905)) (node (lf 1433647) (lf 12617996333166656798742) (lf 105562780467216) (lf 1433647))) (node (node (lf 44533509529617) (lf 101167352135830) (lf 7584194605) (lf 44533509529617)) (node (lf 101715094462601) (lf 11806492703664302850080) (lf 3416479) (lf 101715094462601)) (node (lf 56628540203047) (lf 114912858300615) (lf 3342685) (lf 56628540203047)) (node (lf 1450033) (lf 136903762043081) (lf 105563585773596) (lf 1450033)))) (node (node (node (lf 1138699) (lf 132504104607919) (lf 843875) (lf 117659958689846)) (node (lf 14161436819) (lf 101717107974297) (lf 203417436569650) (lf 14161436819)) (node (lf 10671579275) (lf 127008023109831) (lf 3162407) (lf 10671579275)) (node (lf 11342766217) (lf 1080978823360118928) (lf 3539313) (lf 11342766217))) (node (node (lf 112710479126669) (lf 417811) (lf 66528037642313) (lf 1884262)) (node (lf 47830836387863) (lf 4094058523) (lf 13872528070710125068344) (lf 47830836387863)) (node (lf 10551960966121102983190) (lf 15638143177) (lf 3391803) (lf 10551960966121102983190)) (node (lf 11678351531) (lf 14564368595) (lf 3359103) (lf 11678351531))) (node (node (lf 113809185431691) (lf 12685058197) (lf 7315480619) (lf 113809185431691)) (node (lf 118208171532435) (lf 106115557138589) (lf 1056889) (lf 118208171532435)) (node (lf 35736342732825) (lf 7315628109) (lf 3244363) (lf 35736342732825)) (node (lf 1360113478899417126) (lf 119311441649815) (lf 131951059927056) (lf 1360113478899417126))) (node (node (lf 114910844559501) (lf 35737953558581) (lf 62129722695729) (lf 114910844559501)) (node (lf 972861642219094152) (lf 12953551024) (lf 3547567) (lf 972861642219094152)) (node (lf 100617059377319) (lf 936862535504150670) (lf 3408231) (lf 100617059377319)) (node (lf 26941189333009) (lf 136903761928345) (lf 136349911810076) (lf 26941189333009)))) (node (node (node (lf 11476770955) (lf 132503030833297) (lf 1612345298024710182) (lf 136351656640566)) (node (lf 117108257235091) (lf 136902151184567) (lf 991349) (lf 117108257235091)) (node (lf 121508719730837) (lf 1646665) (lf 3440943) (lf 121508719730837)) (node (lf 15637815465) (lf 5839167571) (lf 3539315) (lf 15637815465))) (node (node (lf 17043571204107) (lf 1482805) (lf 13282196226605859799080) (lf 136354877866086)) (node (lf 47832446984211) (lf 172627352502298) (lf 136905574121688) (lf 47832446984211)) (node (lf 87421510402190) (lf 1663051) (lf 3522875) (lf 87421510402190)) (node (lf 11879686315) (lf 16443449557) (lf 3473791) (lf 11879686315))) (node (node (lf 96217938911371) (lf 1499191) (lf 199018852991018) (lf 96217938911371)) (node (lf 963857191877664914) (lf 1581121) (lf 8658034753) (lf 963857191877664914)) (node (lf 1417385) (lf 15906513101) (lf 3490127) (lf 1417385)) (node (lf 97318524510375) (lf 118761685827734) (lf 100065759117336) (lf 97318524510375))) (node (node (lf 936845489248256140) (lf 66524816023607) (lf 13577380161132188794928) (lf 936845489248256140)) (node (lf 972878684850651272) (lf 178126521466952) (lf 3293467) (lf 972878684850651272)) (node (lf 100067236446375) (lf 1712209) (lf 3211625) (lf 100067236446375)) (node (lf 62125695688721) (lf 1810635) (lf 113260301500446) (lf 62125695688721))))) (node (node (node (node (lf 1543626759) (lf 106114751783085) (lf 6241820701) (lf 136350046027806)) (node (lf 5570256915) (lf 66524279119897) (lf 132506990739632) (lf 5570256915)) (node (lf 10404098780955983101962) (lf 1630279) (lf 3490079) (lf 10404098780955983101962)) (node (lf 3825541159) (lf 132505178595533) (lf 3441003) (lf 3825541159))) (node (node (lf 13624369291) (lf 8855234388183685070992) (lf 15503769766) (lf 131954281152576)) (node (lf 117110136348821) (lf 136901614280857) (lf 136905641074869) (lf 117110136348821)) (node (lf 990895282651824268) (lf 14027399367) (lf 3359031) (lf 990895282651824268)) (node (lf 1400875) (lf 14295916691) (lf 3187075) (lf 1400875))) (node (node (lf 25840603750411) (lf 93091568025198314593337364) (lf 136904835915945) (lf 25840603750411)) (node (lf 87421443301523) (lf 4362575917) (lf 1121530463204868280) (lf 87421443301523)) (node (lf 18144022470681) (lf 13758980235) (lf 3547567) (lf 18144022470681)) (node (lf 15906250925) (lf 52232641470535) (lf 86871082516496) (lf 15906250925))) (node (node (lf 927837190414786698) (lf 1396146124410372118) (lf 7584194605) (lf 927837190414786698)) (node (lf 84122774184073) (lf 11806492703664571351088) (lf 3293443) (lf 84122774184073)) (node (lf 30239724216359) (lf 12322848423588720623686) (lf 3539287) (lf 30239724216359)) (node (lf 96768768688270) (lf 66526426882073) (lf 136349643374616) (lf 96768768688270)))) (node (node (node (lf 110512261243017) (lf 97318524493969) (lf 6376054863) (lf 136351119769646)) (node (lf 14161207443) (lf 94300641405253634983526424) (lf 7852548179) (lf 14161207443)) (node (lf 10537361555) (lf 118211393167559) (lf 3227941) (lf 10537361555)) (node (lf 7046897705) (lf 132505178595473) (lf 3375473) (lf 7046897705))) (node (node (lf 95118293049483) (lf 434227) (lf 62129454243881) (lf 131955220676686)) (node (lf 17044108140563) (lf 136901614182553) (lf 66528306077753) (lf 17044108140563)) (node (lf 18144022421519) (lf 14564335817) (lf 3522871) (lf 18144022421519)) (node (lf 385067) (lf 6241820755) (lf 3416479) (lf 385067))) (node (node (lf 43433863667727) (lf 12685090997) (lf 1080992019110232232) (lf 43433863667727)) (node (lf 118208171548823) (lf 499757) (lf 1711438234393477180) (lf 118208171548823)) (node (lf 35736342749209) (lf 6241755211) (lf 3342661) (lf 35736342749209)) (node (lf 26941189349415) (lf 12617996332616565440534) (lf 113259361976336) (lf 26941189349415))) (node (node (lf 82209907429036952849072136) (lf 101167352037526) (lf 132507057627309) (lf 82209907429036952849072136)) (node (lf 101715094446217) (lf 106115490054320) (lf 3449251) (lf 101715094446217)) (node (lf 56628003266567) (lf 114912858267791) (lf 3318163) (lf 56628003266567)) (node (lf 35737416622125) (lf 119311441666201) (lf 1277980) (lf 35737416622125)))) (node (node (node (lf 2885804043) (lf 132503030849681) (lf 1892455) (lf 1490998)) (node (lf 7748434236364146507923) (lf 136901614297269) (lf 203417436438578) (lf 7748434236364146507923)) (node (lf 1286173) (lf 117661570236615) (lf 3309863) (lf 1286173)) (node (lf 15637749927) (lf 1080978823360086160) (lf 3359091) (lf 15637749927))) (node (node (lf 918828891648401546) (lf 100617462112403) (lf 66528037642281) (lf 1966192)) (node (lf 47832447000599) (lf 4093992987) (lf 13872528070709319761976) (lf 47832447000599)) (node (lf 10551960966121102983182) (lf 14564270217) (lf 3440955) (lf 10551960966121102983182)) (node (lf 11544125578) (lf 16443416787) (lf 3383707) (lf 11544125578))) (node (node (lf 96217938927759) (lf 16443220149) (lf 6644391979) (lf 96217938927759)) (node (lf 118209782145171) (lf 106115557073053) (lf 1056881) (lf 118209782145171)) (node (lf 35736342732817) (lf 14027432139) (lf 3342667) (lf 35736342732817)) (node (lf 1360113478899417102) (lf 118211661586583) (lf 136349106503696) (lf 1360113478899417102))) (node (node (lf 114910844559497) (lf 66524279136309) (lf 62129454063665) (lf 114910844559497)) (node (lf 972878684850667668) (lf 12953518256) (lf 3383707) (lf 972878684850667668)) (node (lf 127005338443943) (lf 114363102478478) (lf 3424615) (lf 127005338443943)) (node (lf 62125695688745) (lf 977398781112287384) (lf 95668115193886) (lf 62125695688745)))) (node (node (node (lf 10403045515) (lf 106114751733905) (lf 128108608413863) (lf 113262583201856)) (node (lf 117108525670547) (lf 136901614297257) (lf 958549) (lf 117108525670547)) (node (lf 846763051944411276) (lf 5973286983) (lf 3457327) (lf 846763051944411276)) (node (lf 12416524425) (lf 5839151123) (lf 3252619) (lf 12416524425))) (node (node (lf 17043571204103) (lf 3825639475) (lf 136905372803303) (lf 136355548954736)) (node (lf 30238650327047) (lf 172627352436762) (lf 136905574121656) (lf 30238650327047)) (node (lf 10671571094) (lf 5302231115) (lf 3350935) (lf 10671571094)) (node (lf 12684992683) (lf 16443482325) (lf 3506559) (lf 12684992683))) (node (node (lf 113810124955787) (lf 31339772796951) (lf 199018181902378) (lf 113810124955787)) (node (lf 963870386419851410) (lf 35738222010401) (lf 8657969217) (lf 963870386419851410)) (node (lf 1482921) (lf 14027432077) (lf 3162451) (lf 1482921)) (node (lf 97318524510351) (lf 118211594469526) (lf 105563317338136) (lf 97318524510351))) (node (node (lf 936845489248239752) (lf 31339772715033) (lf 13577380161131920359472) (lf 936845489248239752)) (node (lf 1269787) (lf 1679561) (lf 3359007) (lf 1269787)) (node (lf 126455515512999) (lf 62127843434573) (lf 3309929) (lf 126455515512999)) (node (lf 62126769446957) (lf 1728715) (lf 117658348077086) (lf 62126769446957))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19062e881fd0c15 0x190e0fe82030c11 0x190c2e481fb0b99 0x190e19783048b93) (w 0x19161bd832706ed 0x15ca323c04103ad 0x16dc27f46498b6e 0x169428e44ff8a82)) (q (w 0x18e2326c5770c97 0x1502327c6350856 0xe241bb46518b6e 0x13d42a2465380b6) (w 0x168e2d285a28a8b 0x80c17645438a86 0x195e1f783048cab 0x12c232cc5b70a31))) (q (q (w 0x16d4269465b8856 0x16dc2d044f789ee 0x197e2db85b48cbb 0x196c20c86490b41) (w 0x16dc29946618856 0x15e627885788a67 0x197c2d04663883a 0x1462332c4d30cbf)) (q (w 0x197429345198ca2 0x199e0cb84528cbb 0xd5e1bc83570c85 0x16d4334c5b70b1d) (w 0xe241c683048cd7 0x19be27a85088cdb 0x163a338c16d03a9 0x16fc26946738cb2)))) (q (q (q (w 0x134c27a85c08b7f 0x164c28245098a12 0xd5c1bd45058a3e 0x19d60d781d686af) (w 0x5442e845f78bee 0x19e606c81448cef 0x132a33dc2cb05cd 0x19f626a84a5059a)) (q (w 0x19fe245835d090d 0xc122b9c6690ae5 0x10fc2434681870e 0x15a42cf854a8d07) (w 0x108a2a5c40905fa 0x189421f856982f6 0x18a431386090c22 0x1a1e067813e8d0b))) (q (q (w 0x502344c0cf0285 0x164c2ad468b80c6 0x1a3611082f68ab7 0x14aa2aec5710ab9) (w 0x16bc29a468f89de 0xb6a280c5010a6b 0x13ac2a746918386 0xdca349c51305fa)) (q (w 0x16ec2694695862a 0x195e1f586568b77 0x18aa34bc4f10a3d 0x18ca34cc00500be) (w 0x18c305469b881e 0x99234fc62b0d3b 0x45400246a184e6 0x149a352c1130d47))))) (q (q (q (q (w 0x150c25a45278b6e 0x1aa629385408d4f 0x140c2b1c5a50ac5 0x13d42ca4503879a) (w 0x164c2de46ab88fe 0x147e0ec84d30a3e 0x79a356c4f50a41 0x81c17a46af8366)) (q (w 0x1ace0bd82708d63 0x16b235ac23304cd 0x13cc28346b78b5e 0x141e1f884c089e7) (w 0x188c35cc27d0c71 0x16a428646bb8c2e 0x51235ec15b0a62 0x17c0a046bf80c6))) (q (q (w 0x1b0e10381628d83 0xbf2362c06303cd 0x13ac28946c78a92 0x166424b44eb82b6) (w 0x1740a0451389da 0x1b2e063813e8d93 0x1b0a366c4110c01 0xea41ed46c3841a)) (q (w 0x1b4602e81448d9f 0x14a2369c21505e1 0x8cc15e46d58a6a 0x1b66089813e8daf) (w 0x135431c46db81a6 0x14ae325852a8dbb 0x2aa325c21b05e9 0x2ae12a83c1023a)))) (q (q (q (w 0xde41b9802300c9 0xf062818138823b 0xa4281c17b03d5 0x1841bc83770636) (w 0xbac32885b48dbf 0x1af414745b589a6 0x19463668632851f 0x4e2370c40d0241)) (q (w 0xf6a282c1d90a0a 0x1b8e1f583a5874a 0x1224243833108a1 0x1b9e12682388dcb) (w 0x122a284c5090271 0x1642374c32f066a 0xc0c1cc44f189e2 0x127425a45918602))) (q (q (w 0x160e2db85828dd7 0x1bb616881af057d 0x166a377c67308f5 0x8403c459b8b4a) (w 0x16dc2cb46f1803a 0x121c1ae84708b2f 0x127426645b78916 0x1bd61d183048de7)) (q (w 0x1bde2cc85af0a51 0xf1e24c83c70839 0x142c37cc5a709c1 0x181a37dc15b0002) (w 0x16bc2cc46fd893a 0x125437b82628dff 0x1c060f684888def 0x15d2381c1af03b5)))))) (q (q (q (q (q (w 0x42382c5990b5e 0x14641754707866e 0x13440fc82cb03ae 0x138c27080008a33) (w 0x138e193831a89c3 0x125a384c10d0281 0x44c0024497893a 0x99432e84b68e17)) (q (w 0xdec27183768e1b 0x1c3e0de81b689c7 0x98a388c5af0a35 0x9f42f347138466) (w 0x6bc307471584f6 0x1c5e1c583048c1f 0x14f238cc16d03b5 0x127431c44f589ea))) (q (q (w 0x1c6e21584b68a7b 0x18022acc6690ab1 0x982334c62b0826 0x9f42fd471d8daa) (w 0x1c8634d862a8e3f 0x182c32086ef03ad 0x169c28546ef89a2 0x16622afc15b0abe)) (q (w 0x164c2c447238e22 0x79a392c5390b13 0x16bc2c247278322 0x116a395c5290e53) (w 0xaea392c2bf0e4a 0x19cc0eb472d89ea 0x75c38885848ce7 0x15dc1e3458588be)))) (q (q (q (w 0x147427684ef0b32 0x10621e3c1db0a36 0x169c2a944ed8852 0x1476268865489df) (w 0x154e30681f90ba9 0x154a2ccc1cd03f6 0x134438d45538b92 0x195623184ce8c1b)) (q (w 0x4fa388c2810c51 0xca418c471b81a6 0x11f218cc3df07b6 0x16942bb472f88c6) (w 0x1cc618a837a8aef 0xc12399c2d10bd9 0xc3c1b947358776 0x1ce608981448e6f))) (q (q (w 0x1214244819d08a1 0x1cf629581d48e77 0x12aa39fc22b04e1 0x1d0625e84c504a6) (w 0x18923a1c1150281 0x1b541314745882a 0x68422746d58576 0xdea3a3c4bd0982)) (q (w 0x1aac290474980c6 0x9b40c9817e8a43 0x7b417b46ab84e2 0xbdc12782f48e97) (w 0x437c85488e9b 0x8c437d454985fa 0xb5c08f4231845a 0x1440a0402f805e))))) (q (q (q (q (w 0x1d3e0d787248df3 0xbca349c69302b5 0x99a3a8c2f70386 0xc5a39ec16d0e7a) (w 0x68426047538652 0x1aa41764755897a 0xa4c36146a984c6 0x1d6611b826c8eaf)) (q (w 0x12d23adc6c30eae 0x127432fc4d30cbe 0xcc419384248ebb 0x137435382e88ebf) (w 0x1d861b084708d4f 0x122a3b1c46308b1 0x71c3b04765887e 0x58a3b0c48b090a))) (q (q (w 0x1d9e0bb80050366 0x1ba4243846f0609 0x1dae08081348ed3 0x7aa3b6c31507bd) (w 0x7c1bb47278e4e 0x67c008476f804e 0x1dc6016802a833f 0x5fa3b9c21f05ed)) (q (w 0x16e426947758322 0x16b42d785b88eef 0x153c17e45ad89a6 0x16be2d584ca8a9f) (w 0x15ce23c85730831 0x17022b2c5710ac9 0x134c160857189ea 0x14be2a3852e8583)))) (q (q (q (w 0x151e26982630b82 0x99a2dcc27305ed 0xc6c1b947798a5e 0x196e332865a8ef7) (w 0x4d23bec17f04d5 0x19ac269477f8186 0x1e0621584188cd7 0x108a3c1c08f04d9)) (q (w 0x1e1e223878582f2 0x109a3c4c3170841 0x12f2333c4210cce 0x65c227478b887e) (w 0xbf62a682fc8f1b 0x134a2a6c3f30981 0x30c13145718ae2 0x15c62b882bc8f1f))) (q (q (w 0x12123c8c31507b1 0xa2c3534793887e 0x154e16e85528f2b 0x1b8a3cbc69f0ca1) (w 0x136c33046e38196 0x139e27380008cc3 0x2274c4e90001 0x142c0ad400189ca)) (q (w 0x142e286815a89cb 0x56a286c50f02b5 0x1494123415b8a22 0x143e2e084d2848f) (w 0x91a269c5bd09a5 0x164c27c42478b4a 0x14462d3851489f3 0x1432285c5a90a15))))))) (q (q (q (q (q (q (w 0x1634000450d8b3e 0x13f62b784fc8003 0x139a28ac56f0ad5 0x15bc17e44e78ade) (w 0x13a629f84e885fb 0x19ea292c69b0f2d 0x10443bf453f89b2 0xf941f182fc8ad7)) (q (w 0x574228848a87c7 0x1cec2b7c471038e 0x164e16482e88b1b 0x167e21884330d25) (w 0x15022d2c08f0d55 0x19ac23e45a789ee 0x16a61a2877a88fb 0x121424581c708e1))) (q (q (w 0x30405d84e88b7b 0xb5c17a40bb8272 0x169e2d382ec8183 0x11f22e0c1ab0d25) (w 0xd141bb447d88c6 0x16fc27981348cf7 0x1dfe16182f48d37 0x16e23cbc6b70ae9)) (q (w 0xbf42bf45b983da 0xbdc0f6806e8aff 0x1a4a037c27301ca 0x89a072c46d08d6) (w 0x11ae17b82f30386 0x11e2236c2c305e5 0x154418647998cd6 0x10fc3c4430d89d2)))) (q (q (q (w 0x1e7624d84c08f37 0x13123cfc2cb0b69 0x2542d247a1853a 0x1e8e21484848b4b) (w 0x10820c7c18f0871 0x12d221cc3130882 0xe820c7c4b1031e 0x22624a84930112)) (q (w 0xbda3d2c2d502c5 0xd3c22c47a7844a 0x13ac2c0434f86aa 0x109c19584228f53) (w 0x1e8e3d184188f57 0x9b23d6c54105d9 0x118424647af8122 0xa2410082e6891b))) (q (q (w 0x133425284a301ca 0x10a424644a3899e 0xbfc22085bc891b 0x103420583048f63) (w 0x1ed614e82f08f67 0x8e23dbc17d0845 0x1ee6138826f0492 0xc123ddc44b0609)) (q (w 0x10823dec3ed07d2 0xca43c447bf888a 0xfcc18247c18842 0xefc3a047c387ea) (w 0xeec1ad86428f8b 0xc0422587408c87 0x1f2615684c48f8f 0xbaa3e5c2cb05d1))))) (q (q (q (q (w 0x166c24947cd8596 0x95c25547cf8b76 0x1f4e14f84c48fa3 0x1f56227815f0955) (w 0x4d23ebc37d0911 0xa8426047d98166 0x1f7618a84208fb7 0x816102850b0a45)) (q (w 0x148e24d82730985 0xdda263c49b098d 0x80427547df8042 0x30c09c47e183fe) (w 0x1f9614e82f28fc7 0x1c5a3f3c03b06ed 0x112c2de4717870e 0x1cda3f4c3050716))) (q (q (w 0xd642b747378716 0x1fae0e582f48adf 0x16f22b7c56f0e75 0xc1c1a284190852) (w 0x117a39dc37906ee 0x22c3b647ed8362 0xcd433340938126 0xabc26246678842)) (q (w 0xc443df42af888e 0x1fbe215847e8f7f 0x9aa3f8c3ab0805 0x13d415f47f38456) (w 0xc141b084848feb 0x1fe621f84208fef 0x12aa3a1c0510e85 0x1ff625f87fb877a)))) (q (q (q (w 0x50a3ffc257097d 0x1640a14801819a 0x201604780049007 0x1872403c1090009) (w 0x9400248098516 0x203616884ce9017 0x39621a843701c9 0x13a221bc10b100d)) (q (w 0xba2403c103020a 0x1392142c28505a6 0xba2169c1ef03e6 0x56a407c2c50506) (w 0x79a0f9c1ef03e6 0x1841bd4811842e 0x1c9c0c081ea9027 0x7a438781ea902b))) (q (q (w 0xf0605a83c08e1f 0xbda40bc1770845 0x206e10f88198552 0xb5440ec2a305e5) (w 0x208610c80c0903f 0x1e92411c2d505e5 0x65c0c0482585ae 0x20a60bb81e4904f)) (q (w 0x48409181c9006d 0x20ae0f6872e806f 0x20b615182a902c5 0x178a417c3110609) (w 0x20c613d86bb07e2 0x14ec27987e70265 0x8cc3f3c669057a 0x20d60b281ea9067)))))) (q (q (q (q (q (w 0x7c00248378c16 0x1cfe39f86169073 0x1241dc2710c2d 0x1d3a045c4030116) (w 0x15e43d1474f85a2 0x1bb43a7853908c2 0x35c00247a3882a 0x7c201483d8ca2)) (q (w 0xd241b9837b0c86 0x22e321808a907f 0xda3e2c7c50979 0x1f543a34037813e) (w 0x8cc41d409f8e82 0x106c24c81650456 0x11e42c786490b2e 0x127c349447989a2))) (q (q (w 0x184002449f8942 0x90428685548fab 0x5a423284670686 0x116c22f84930932) (w 0x1ab42c1859703aa 0x109a120c5950b1e 0x5943864465862a 0xa0421084270852)) (q (w 0xfac1f485e30c72 0x185c1f080ad09a2 0xc543c8883f107a 0x119e33486510eda) (w 0xc141a2808b0d29 0x20fc2338421066a 0x194418a876d0f22 0x22c1b944678cd2)))) (q (q (q (w 0x19441ec883f07be 0x2b4389408b8cd2 0x1ef431c82810b07 0xf7c41f883d0c2e) (w 0x22c1a286570bc6 0x165632883d90cd2 0x134429385a10dd5 0x18e4140859507c2)) (q (w 0x20fc41e86170f7a 0xd1432b85e307be 0x194433483d90116 0x146403786228117) (w 0x168c02084b50266 0x14dc2e884f909e6 0xdf41c785390a76 0x17bc3d181470dda))) (q (q (w 0x19a426880ff021e 0x1be30081af0bc6 0x79a099c36d0add 0xdb623884810382) (w 0x12060ae820b0dc9 0x1d6c13986a70c45 0x6dc40a81e704da 0x16341b7836d0902)) (q (w 0x17bc305814705a2 0x100c048810f00de 0x127433086370266 0xf843de83bb0c72) (w 0xc0c187830707b6 0x178c2338635082a 0x19a404580050dc6 0x1bda037c6010ca2))))) (q (q (q (q (w 0x13b2099c49d0502 0x126c29684bd0af2 0x12521b6c6f704c6 0x10a424d84190e0a) (w 0xdb413984c50982 0x185c11981330c72 0x1bc05683d5107a 0xc1c00286e30bc6)) (q (w 0x18d420a86510116 0xb442f7406f88ce 0x101420584cd0267 0x5fc24181e686db) (w 0x1dbc13581970f1a 0xdb4201801f004a 0x125411582330c2e 0xc3c037834909a2))) (q (q (w 0x1adc37f86510cd2 0x105421484190aea 0x119c31a808b060e 0x19441f484c50f3a) (w 0x12d60f3860a8903 0x17ba276c1a7035e 0x3fc08084030816 0x116c26482be89f3)) (q (w 0x15d4394857b09ea 0xddc24184ec8a4f 0x149c0d7860b00c2 0x18d421484190e8e) (w 0x13b624d86690692 0x182c278882b03cd 0x118c265874f0b62 0x1072293c2d109a2)))) (q (q (q (w 0x13d432486ed106e 0x146229dc5b30b56 0x182c31181af0082 0x6640b1820b0436) (w 0x14ec2658461090e 0x18dc1c785d10292 0x17bc1be82d10a4e 0x7c01281110ede)) (q (w 0x1f1424d84a70806 0x105418384d1097a 0x13e41f484670c6a 0x19a404583490902) (w 0x12f603786010ca2 0x44412880e90151 0x1adc1b684030786 0x12e427684190aea))) (q (q (w 0x120427c84bd0852 0x18d420a830709a2 0x1bc1a4800308ce 0x1804334808b061e) (w 0x2a632883e907b6 0x6ac11784330abd 0xafc15e84190112 0xb4427a86490b2e)) (q (w 0xdb42f785b30b56 0xeb436684d10816 0x1042c24089893a 0x13bc3058343035e) (w 0x121c36381eb03da 0x1074214843102ca 0x180433483650832 0x7b43e6862286db)))))))) (q (q (q (q (q (q (q (w 0x1bb430581e7042a 0xdb42bd854509ea 0x1334265835508c2 0xe3c2e881490a76) (w 0xdf416885270c6e 0x94088876f0bde 0x12740448403003e 0xd2427c80a90c72)) (q (w 0x134420a806f002a 0x22c18384670c6a 0x1be1d686010cd2 0x1834311829d0c71) (w 0x19242a285a10a3a 0x594139841d0af6 0x1952044c27104da 0x100c29984050b56))) (q (q (w 0x13441158091057a 0xfc432784188153 0x2cc29c85e30af2 0x185c11987e7057a) (w 0x18400280a90112 0x18d420a830706ee 0xb441ed83e108ce 0xd1432985d10292)) (q (w 0x22c187806f060a 0x22630086690ca2 0x149c217842d093d 0x2241be836f0ae6) (w 0xb4439281a70356 0x10541a6830709a2 0x1bc18284630c6a 0x119c328808b061e)))) (q (q (q (w 0x43c00240898cd2 0x1ecc20180a98222 0xc3c0378305068a 0xdb633486510116) (w 0x127420c87970995 0xf5404f86390c9e 0x118c3a7860b0112 0x105418384d10c6e)) (q (w 0xb4408084670c6a 0xc3c037836d0bde 0x180432886690116 0x20f441986168113) (w 0x12521d6c601015a 0x178c2cd83f10a7a 0x1f9c15e80b30a6e 0xf0e30086510466))) (q (q (w 0x1d8413880910805 0x106420e842902ca 0x19fc25d845087d3 0x9c4136817503c2) (w 0x15ec27a82bd0456 0xf6c1e1861707d2 0x17440028149075a 0x1e8c305865300c2)) (q (w 0xb44044838706ee 0x10541b685ef0202 0xc3c0378305068a 0x19a4328808b060e) (w 0x1be23386350c02 0x1344044c52103b1 0x182a045c1cd0c82 0xdf4045836d80c2))))) (q (q (q (q (w 0x141a283730712 0x199c21481650f7a 0xd5c01d8421084e 0xf441d183a90cd2) (w 0x22e239806f0ca2 0xea433487d506ad 0x1bc32883d10746 0x1cbc0d78240875b)) (q (w 0x1541b9864106fa 0xd9426880150692 0x182c1e8839b0cd2 0x22c31a8415075a) (w 0xea4002865100de 0x19a41ab865100de 0x1bc32883d10746 0x9061ff806e8117))) (q (q (w 0x9041b987370d01 0x19a41e8808b0c6e 0x22e328806f0746 0x190439781af0ce5) (w 0xec00280610c16 0x1bc1d484d106f6 0x18dc1c4837d0ca2 0x11e21c4c669070e)) (q (w 0xe6c04f864f08c6 0x18dc328806f0746 0xf5c31a84150c6a 0xdf41c38389062a) (w 0xe8c182808b0cd2 0x1cfa1c4c65100de 0x76c38c849902ca 0x162c2c386ad0b36)))) (q (q (q (w 0x105423081af08b6 0x18400d860b06c6 0x141eb86350076 0xe241b9869506ee) (w 0xea41cd8669060a 0xd8e328806f0746 0x193c23181af0ddd 0x18430587410fba)) (q (w 0xec198838d000a 0x1cdc1bd83730c6e 0xea43348363061e 0x22c328806f0746) (w 0x1be03783fb0482 0x14045c0d50db1 0x73402e85250483 0x35439c436380de))) (q (q (w 0x1bc39086a30713 0x1ecc099438d86c6 0x1bc1c681408267 0x9ec354436386c6) (w 0xeb60468004871b 0xf0e0f580250e1d 0x5021f4c4690995 0x1c8403783890d46)) (q (w 0x10ce1d483188713 0xe320ddc1bb0df5 0x1a94037438d89a2 0xeec1a5840288cf) (w 0x9ba1a5c3f90606 0x1a2c1b143f982f6 0xd8e03786a500de 0x1084213819702f9)))))) (q (q (q (q (q (w 0x1206119826088f3 0x127e164815705d5 0x174225cc8310c2d 0x7ec0fc8637071e) (w 0x13b63528140897b 0xd9438d86990281 0x13be03786a500de 0xbb42a086590ce9)) (q (w 0x31c2f1827b02b2 0x13bc30b84d1027e 0x7e41b286990076 0x182c03780590ba2) (w 0x1a94037814106c6 0x1c7415e44d180de 0x564119838c89f3 0x1402885d103f2))) (q (q (w 0x33c06a86170bc6 0x119c09f80ad01b2 0x1bc26887210712 0x100a1c6c3630c16) (w 0xf5c18982bb0266 0x18d428d84790a6a 0xd8c305873d03ae 0x1bc06c8617015a)) (q (w 0x9cc36a41338e42 0x7b417a82f70586 0x8c11981af0266 0x36406a8617000a) (w 0xd8c305813f015a 0x188c1c4803b0e42 0x4ce233806f071a 0xf1a1c4c4ed00dd)))) (q (q (q (w 0x98a1e3c16d082a 0x1a5c34781d70b72 0xb4415d85390a6e 0xc4420187b30bde) (w 0xf1c31a847906e2 0xd8c30581af0466 0x2b401d84ef0c2e 0x4fc06a8633011e)) (q (w 0x141c686230d4a 0x1bc099838900be 0x4ce06a813e80df 0x9b21b1c31508f1) (w 0x5fc0af81930472 0x5a437d43718f72 0xd6c1cc416982de 0xe2635681d482df))) (q (q (w 0xd5e1da83d106ad 0xe3619a832b07b9 0x1f321e3c04503b1 0x1244265446783f2) (w 0xaec0b287f288f3 0x134635684f503aa 0x13be13783ad04d5 0xde228cc16d0c69)) (q (w 0x14761c585bd0656 0xaea290c43f0845 0xc6a292c22d059a 0x92c11c432b8656) (w 0x14ce194831a8a4f 0x121229dc10b0281 0x13c2e3444b8896 0x1042e74485808a))))) (q (q (q (q (w 0xda2242c4850bfa 0xe0c23f453d8612 0x15be02785088abf 0x17ba28cc5190c2d) (w 0x1cb428745738202 0x17ea2bdc2cb0aeb 0x1b2a2c2c61f009e 0x20e40f345878226)) (q (w 0x163602e80048b17 0x1c6a2cac7ab062d 0x18822cbc2710122 0x7922d8c6250612) (w 0x109a2d9c1990326 0x5ec03345958b2a 0xe3422845bd8632 0xf7c194834a871b))) (q (q (w 0x25411c434b8752 0x173e1d4876c88a3 0x12099c1090265 0x105430c460d80a2) (w 0x192615582f68c33 0x12fc26083350f19 0xc043c684c48ca3 0x196632884ab077a)) (q (w 0xe561ca82ff072d 0x16cc0f48021036d 0xe5e0cc819302ba 0x3d22d9c42b08f5) (w 0xe4c1824661801a 0x135c23187988727 0x68419a84528cd3 0x6bc22d46738976)))) (q (q (q (w 0x1a0626c86228cff 0x134a34cc29d04d5 0x114a331c4150cc6 0xf9c2f143318662) (w 0xbda353c6390d47 0x1b1e10686a98532 0x11422cbc0d30b2d 0x1a9c3194451849a)) (q (w 0x1b56126826a8d9b 0x8e236cc02103c9 0x8e6137826b011a 0x58a36cc6d903d1) (w 0x7a2371c2ab054a 0x1472375c19d032e 0x11342db451d85fe 0x1bde0a387d88ddf))) (q (q (w 0x1233bc6770c01 0x19dc3114705818e 0x1a8e35186328cef 0x1cba386c4d90f99) (w 0xe2c225471989ae 0x112e26a86f28717 0xa1232ac4d70ca9 0x10443f1428589aa)) (q (w 0x12e616e84b88de7 0x196a377c15d0ddd 0x13543ae465b89b6 0x16a617f85a88e3b) (w 0x2ea1e0c4110781 0x136423340bb8822 0x119e26c879e8823 0x121a2bdc4d90af5))))))) (q (q (q (q (q (q (w 0x105420d47218976 0x1cb620f88268e4b 0x79436c81c1036d 0x1ce60bf82388e5f) (w 0xa7417b473d8496 0x1d3e0df82f48e7f 0x1d6e0bd81750dc9 0x19423aec1090e35)) (q (w 0x234293476d82f6 0x162a046c26f04d6 0x1eac229458b804a 0x14c414644538846) (w 0x1ebc38d428d8a16 0x17429d453181a6 0x10ce06b84328f1b 0x8e23cbc0cd027d))) (q (q (w 0x1ea421d479982f2 0x1e7621f84be8877 0x18aa3cfc0d30009 0x50a3d1c5d10706) (w 0x8dc13547a980ae 0x12fc126826c8f5f 0x1f660bd84528f9b 0x8a23f1c29302c5)) (q (w 0x34c0a247878f0e 0x1e863fe87a08fcf 0x12aa3f9c0d104d9 0x10543c043b7876e) (w 0xefe1df809e8f03 0x12a23fec42b0965 0x128427544a9877a 0xca439a44eb8a9e)))) (q (q (q (w 0x171a194c3db07be 0x35c13643df83fa 0x20c60bd826a9057 0x16b626a85ad0895) (w 0x20ce20a842b0835 0x131241bc3090bf9 0x111c3fdc4bf0ff6 0x3641fc483b8556)) (q (w 0x18b40b68612907b 0x18b621f87b68c27 0x1c8e24a872303a9 0x9823dbc3910609) (w 0x10540b6867f0e56 0xec42bf472b8466 0xc840c6843d06a2 0x107422f8499092a))) (q (q (w 0x6bc39581d50836 0x16242bc8697082a 0x98429486ff0a5a 0x7920c6c16d0466) (w 0x17821a8c165034e 0x18521d8c0c30166 0xec61d885dd016a 0x1202294c14d0ba1)) (q (w 0x6bc0b681d50a56 0x1172295c6170c6a 0xe24287452d867a 0x15fe1c7848a8713) (w 0x9922f0c4d709a5 0x40437b46158186 0x1cae0fd82ea8def 0x20fe0c3824502b5))))) (q (q (q (q (w 0x15ea420c04f0c55 0x172431348438466 0x118c33f45998b32 0x169e13e85a68b93) (w 0x13ba422c21305e9 0x15c40848478db2 0x135c1c1847c9093 0x199633284b29097)) (q (w 0x2136231849d0995 0x114a427c00b02e5 0x132a428c4230dd6 0x1b2a257c47b095e) (w 0x15c0a041098212 0x1ebe3d782388d97 0x79a429c58908b5 0x42c37c485580c2))) (q (q (w 0x215e1a488048df3 0x216602a834906ed 0x108a42dc10509c1 0x214c2f0485d8852) (w 0x1fd4287485f88c6 0xe2e1c5877a8feb 0x99a3bdc2030abd 0x4fa430c0ad02ca)) (q (w 0x792431c0ad01fe 0xe5c412486582ca 0x208a433c2f505ee 0x18c2764869854a) (w 0x138605f84e089db 0x3ca435c1c5023d 0x954383c0f70e0e 0x14442724255849e)))) (q (q (q (w 0x1bc366865e90db 0x21be03784f68cbf 0x8cc2b848718a82 0x19140b7837690e7) (w 0x1ff626d87fc82df 0x16dc26283bd0ed1 0x7ec23347698f3a 0x210e0d7884290eb)) (q (w 0x106c20e83210879 0x210e0378842887b 0x122437483610609 0x21de112857e86c3) (w 0x21e60ed813104cd 0x139442dc10310b5 0xb3c0b5816710f7 0xb0415d852510f2))) (q (q (w 0x143c27a852f0d5a 0x2e605c84e08a4b 0x15d2270c2a505e5 0x43409f4575835e) (w 0x21f6056813e90f3 0x139a43fc1ed03b1 0x17fa440c04b008e 0xeec1b045ff8762)) (q (w 0x122c23787ba86c3 0xe441c9446f8912 0xe4e0d782ba8723 0xeb2019c03300f9) (w 0x5ec1fc826b0db2 0x220e20a885e8f77 0x1962233c06f08cd 0x792442c651049a)))))) (q (q (q (q (q (w 0x6843c2475b8eb6 0x11141fa84c48f0b 0x1ca422f43f58542 0x8e2222c4150eee) (w 0x93c135488782ea 0x22040f948898496 0x9560af82549117 0xa7421f82150ef9)) (q (w 0x223e139871c911b 0x744448c1e90c15 0x7460f6803b02ca 0x1a0a449c27509c9) (w 0x142244ac1cb0386 0xce400848978086 0x226626b86368673 0xe3c22682230915))) (q (q (w 0x1c5440485dc8447 0x1c5438885de8917 0xec405b85da8bbb 0x13c09c4711878a) (w 0x5d40f44809816a 0x7ec2da4175841e 0x147e0b6851e9137 0x22762eb827d0b95)) (q (w 0x227e30f80450b99 0x13122c2c1fb0b09 0x87401948a1887e 0x1fe1be807e8067) (w 0x87620580a30241 0x169a205c1970471 0x226a451c4dd03f6 0xc2420e489b89be)))) (q (q (q (w 0xfcc05180f6914b 0xb640e48120914f 0x13e611984f88393 0x1522148c6bd0521) (w 0x72c2434549873a 0x1af60de8162890f 0x1812392c16d0e49 0x58411343df87be)) (q (w 0x5242f7422782be 0x22ae14c868c9153 0x21aa456c21905dd 0xb5c456486b85ae) (w 0x86c24382f0915b 0x22be3d282f2890f 0x199c1ee48ad915a 0x22ce08884029163))) (q (q (w 0x1a52458c3151161 0x199c198879110ae 0x18fa333c3150fba 0x215e31e860f1106) (w 0x1e62441c5a506e1 0x22d614c879982be 0xbc218ac31507b9 0xf76135877d0322)) (q (w 0x57411084430b6d 0x110e1ea875282bb 0x1d623a9c2570fc9 0x95c3da47598192) (w 0x19ac2af4227844e 0x196411c48b783fa 0x22ee125877c9173 0x192a45ec84d0c75))))) (q (q (q (q (w 0x1274332464b85ae 0x22fe1a480048ccb 0x12fa085c10b0d81 0x50a113c7a1044e) (w 0x50a360c60d01b2 0x1d74066813f1072 0x7c29880048f43 0x33441cc13f0286)) (q (w 0xbdc12a86909183 0x1a4606687a105e6 0x7c03380930009 0x230e0bf85968127) (w 0x1e403e83330025 0x4fc04981428027 0x230c1b8409381b2 0x114318433381b2))) (q (q (w 0x17c0a248c38bae 0x16660e68598918b 0x14f2388c25d0e21 0x137c3bd453d881e) (w 0x1f3614b87cc8ef7 0x223241dc15f1075 0x136c2d9488d889a 0x103e207880889b7)) (q (w 0x128a209c4130add 0x13742d344a389be 0x11f626b847c89bb 0x102a2b7c21f0d51) (w 0xe361c6815f0532 0xccc1b882990a61 0x36441c433381b2 0x12c407284ca8817)))) (q (q (q (w 0xa1c2d186b7080e 0x1c742dd87770b5a 0x16da072c49d05a2 0x134421481ed090e) (w 0x143c2d082730962 0x12740d784f70e3a 0x11c1cf830c850f 0x4e41e583cd0096)) (q (w 0x12c405a840f086a 0x18e435385e30cb6 0x143c33784f70b42 0x1742023c5bb0ac6) (w 0x13c020862b10ee 0xf2e41b8602861b 0x101e231866b09b5 0x1b34207c29b0d21))) (q (q (w 0x18dc31c849d0cb6 0x9cc3cc846a886b 0x18d431c849d0cbe 0x230221ac1cd086a) (w 0x183221ac4350536 0x12243c1410e36 0x1a9424345318df2 0xbcc1618286890f)) (q (w 0x10d420786cd111e 0x100a143c639090e 0xa640b1440f876a 0x18140a385f2886b) (w 0xbcc3cc87a48ac7 0x9cc31a85291042 0x1c7432d80470bde 0x1b342f1849d01ca))))))))) (q (q (q (q (q (q (q (q (w 0x18e431986010c6e 0x51c3b54047850e 0x16ac42686368b4f 0xbcc16185b389ee) (w 0x11e31c80470536 0x169c0e187a50bdd 0x9cc27982f305ee 0x178c38e80b50b7e)) (q (w 0x18e431986010d9a 0x196e02382871156 0x2b427981490ed5 0xb5412a85bf0bde) (w 0x22ac30085d102c6 0xbcc17b81c30f4e 0x11c32d865f8536 0x6bc2684047850e))) (q (q (w 0xbdc0f682c30a1e 0x11c3f2829d050f 0x95c44684be808f 0x136a268c29d0496) (w 0xe0c29e44db88c6 0x175c31e88c30c62 0x178c07285ee8cb7 0x39631c86cd0c6e)) (q (w 0x18042f784f30ed5 0x22a4300466b8b7e 0x33433586918ba2 0xbcc16d8255015a) (w 0x84c10380e50536 0x1b3438e863881cb 0x39417b82730536 0x3943ab88ae81cb)))) (q (q (q (w 0x10d212ac207041a 0x1d3417a82f705ae 0x11c30580e504aa 0x9563a6816281cb) (w 0xa6e455860b042a 0x182c0e581bf0eb5 0x39414d821b05ea 0xb5c3584047808e)) (q (w 0x18d4203863881cb 0x158c2f244078c6e 0x158e0a385ee886b 0x179630288330c05) (w 0x19ae11c81910e71 0xbcc335815f1175 0x1544185466b85ee 0xfc403841b0642))) (q (q (w 0x175420a8663112e 0x14242dd85770c76 0x179426d84350d36 0x22f41368165015a) (w 0xb0c12582d51112 0x16ac2bb840b05e6 0x1b0c27b85bb0b1e 0x19ac10981ed078a)) (q (w 0x15541a1430b808e 0x6ac0d8842f0a1a 0x162423d8459070a 0x212c11e885f0b1e) (w 0x13dc2f0846308fa 0x18f40b185d7082a 0x84c103830b0c7e 0xc2e33581ed041a))))) (q (q (q (q (w 0x1fcc0b1824b1039 0xbdc10682070616 0x101a185c0470cd6 0x10ac332438583da) (w 0x18d431b830b04e6 0xd3c1d984ea880f 0x102e168880d0996 0x10b420580c10be9)) (q (w 0x6e420a8463085e 0x17842c484f70b56 0x6e4432841a8373 0x15e42c4845b034e) (w 0x58c2f08463082a 0x101c31f863d10ae 0xc2c1498299070a 0xc2e0af88868373))) (q (q (w 0x119445881970ccd 0xb442d941978fba 0x40415e43858bde 0x44c360440785a2) (w 0x24e06c813f0126 0x18dc2e886411095 0x6e402381970c56 0x1f8c14382f28817)) (q (w 0x182c0dc88b5050f 0xe161c2840b1042 0xa6614c820d0f75 0x18e41c281b90fb2) (w 0x2b41c6830c8373 0x4042d38147026e 0x58c1498822861b 0x178c18685ef0c96)))) (q (q (q (w 0x18042df865f09e6 0xccc0dc88ab008e 0x1fd2186c60b008e 0x17bc1688101035e) (w 0xc34049860b0c02 0x192c1434047808e 0x6e418688b5008e 0x1fac14d40478c16)) (q (w 0x8540e686c70dca 0x58a049c1b9008e 0xa643dd82930e9e 0x854049817b03ca) (w 0xbda023c1b9008e 0x5943874093841a 0xa1e06b86ce8373 0x76e0ea858503b5))) (q (q (w 0x9c613880950f71 0x3ca028c0510289 0xe1c01c41458136 0xa4e01487de8073) (w 0x189214cc0531021 0x2543c1429b8cc6 0xc362d8861e812b 0x138a199c71706e5)) (q (w 0x2042013c027003e 0x343db438580b6 0x14c378821d00fa 0x1f610b8299005a) (w 0x216214cc39f0a91 0xb2c1c9438d871e 0x106e08a88c48817 0x10be36186af02c5)))))) (q (q (q (q (q (w 0x1c4a21ac7850f31 0x17fa22cc0ad04e6 0xefc3a344db8e22 0x13ae0ab85c2877f) (w 0x13de0aa81590b89 0x17aa275c4eb0bb1 0x10fc3e0450d8dda 0x108c0c886ee8a93)) (q (w 0x13aa2a8c62d087e 0x177430844eb89ee 0x15560e2822889ef 0x135626a84d70c7d) (w 0x16160a8814b0b89 0x14a62f185290c01 0x17b42ef81470bf5 0x16c60a785d88b4f))) (q (q (w 0x16ce2f181590ba1 0x58a2e1c2210c91 0x17162e1864b10d2 0x1fca226c44d0fa5) (w 0x118c30245dd8542 0x16c60a585b08bcb 0x24a2f5c4630c6d 0x52c30040938552)) (q (w 0x188a2ffc6230bde 0x5542f4462d8b66 0x169e2d385b10bb6 0x16c62e9816d0b95) (w 0x18ee31d816d0c35 0x16142f481570b8d 0x4d603781348b0b 0xf2209cc06f0271)))) (q (q (q (w 0x1bc09b43c980de 0x4ee037813a826f 0xf3a1e6c06f0799 0x1bc1b443cf80de) (w 0xd9e037836686d3 0x14221b5c06f06d5 0x1bc282450980de 0x151e03785468a0b)) (q (w 0x16ea287c06f0a1d 0x1bc3bb45bb80de 0x16fe03785be8bd3 0xb02269c06f09a5) (w 0x1bc34d42c180de 0x15ee037857a8c93 0x198a32fc06f0cd1 0x1bc3e7466380de))) (q (q (w 0x16b603785ac8ccb 0x1bda2b8c06f0ae1 0x1bc26e466780de 0x19a6037884a89bb) (w 0x15d22f0c06f0bc1 0x1bc23e457580de 0x19ae037887488fb 0x14922dac06f0b69)) (q (w 0x1bc222452580de 0xe260378388888b 0x1fd228fc06f0a3d 0x1bc44b469b80de) (w 0x1abe03788a28d53 0x21ca358c06f1135 0x1bc45b46c180de 0x11e03780468d87))))) (q (q (q (q (w 0xf32037c06f0535 0x136c2fc429b8aca 0x5341e043b18762 0x136e0a685cc8783) (w 0x10f2366c73d0ef9 0x10c09c443d82ca 0x228412983b68087 0xb409042538f16)) (q (w 0x7b43dd860a8d9f 0xbac39582e904e6 0x6f60de87868dcb 0x1b5614b86d50981) (w 0x5ec36c81bd0a05 0x127c27f8136837b 0x1541bc449f8202 0x1bb611b882a89ff))) (q (q (w 0x8a21d2c0d70749 0xf54262407580ea 0x1316080813687ab 0x372378c1990615) (w 0x61c0dd40dd8006 0x75c04180190016 0x1ab409c813703b2 0x1d920ddc2430cde)) (q (w 0xc620e3c793038e 0x6ec17542438b4a 0xb9a0ddc54505da 0x139c0ad8275058a) (w 0x59c0b581a9035a 0x151435681d903ae 0x1696337850e85cf 0x16ac25146f78276)))) (q (q (q (w 0xb2c287886f0a8a 0x1adc2f444a389b2 0x162e001858a8e23 0xb0238ec56d0811) (w 0x7f4323472b835e 0x78e3b681e28c8f 0xe61bb80390055 0x58a39ec17b084d)) (q (w 0x13041278755037e 0xa4c030802a8e8f 0x1c8a3a7c3490ede 0x13da391c16d0466) (w 0x21bc3d6448b8916 0x188c2c985ee89ef 0x21c417447558d02 0x12542cd85ba8eaf))) (q (q (w 0x11fc437858e8eb7 0x1e24193842088ff 0x1dae0a68508864f 0x17a23b7c565079d) (w 0xc1c21245138a26 0x1dde1c78488884b 0x134a127c24f0ffd 0x21bc2d747838b12)) (q (w 0x79226bc46309ae 0xd1441745af8302 0x1e16336837706f2 0x1bea267c711099d) (w 0xafc00b80070356 0x16fc2798649026e 0x153a00bc5e90a6a 0x1af215fc38106fe))))))) (q (q (q (q (q (q (w 0xbd417981998332 0xe062d2813686ff 0xc2414dc29b0b7d 0x133e16584ce8b4b) (w 0x17a22c9c14b0b25 0x1d4c3b647118d02 0x1e0c22f476d9172 0x1de63bc850e8f07)) (q (w 0x101a160c2330581 0x140611986670a02 0x113a1ccc32f0731 0x21ec09b4335866a) (w 0x2fc13a8279058e 0x142427b85b50cde 0x113e16e86810a1e 0x2e415e82c509c9))) (q (q (w 0x216c44941318262 0x8c409886490a8e 0xb74340850f09ea 0x8c6024804d0263) (w 0xbb422782c704f2 0x1a04437854105d6 0xacc174444f85ba 0x1a040c2818b04c2)) (q (w 0x118c29642b385ba 0x1126224833a8a5b 0x3cc07b83370e69 0x14160208504866f) (w 0x58a1b0c64306c1 0x10543ad46678416 0x18040a786228e6b 0x105431a414f8bc6)))) (q (q (q (w 0x1804209862a8eb7 0x18142f2847a8827 0x1e1e34085be8bcb 0x18da3c4c6b10c09) (w 0x192430047938f46 0x1e9e10c82f68f33 0x174432085290a09 0x8ac2b845058252)) (q (w 0xda23d6c0ad04da 0x1ba41fb43838706 0xef63ce88a1077a 0x182c0ad88810a11) (w 0x2d4172823f0316 0x8fc3dd8616847f 0x8fe13d827303da 0x1eec30e83bd0c35))) (q (q (w 0x8fc0ff81ef0c16 0x3841e2828b04f6 0x114a11fc27303da 0x6f60bd8435037a) (w 0x11c14e817b0ed9 0xef604687e485cb 0xb96023829d05ca 0x6440b181c30fc9)) (q (w 0x1cfc02343f7808e 0xa741fb82f68dd3 0xdf423f43f7808e 0x7b4214841f06f2) (w 0x11c3f2874d049e 0xfdc0af817f0c6e 0xfde14e88b882ff 0x107e14e817908d5))))) (q (q (q (q (w 0xf74328825707ed 0x9a6134829d083e 0x18042f781470a11 0xb5400280c90bc6) (w 0x15402c803b015a 0x11c0bf82690fca 0xbdc0e1816282ff 0x1f940bf83dd8ade)) (q (w 0x5fe023829d04d2 0x11c134c29d0779 0x70c374417f82fe 0x92c442817902c6) (w 0xa74136826f0fca 0xb94315817f008e 0x86c0b1417f9132 0xef644a816285cb))) (q (q (w 0x1ed40b188950d99 0xbda1fbc2e5053a 0xa741fb87e509a2 0x11e36e804687ef) (w 0x5fc455817f07ee 0x107e3d6864887ef 0x11fe17b829d008d 0x5fe0bf83f7042a)) (q (w 0xfde34087350c49 0xbba08ec4ff0239 0x173227fc21f0552 0x16142f685fb0292) (w 0xa5614a87588293 0x1a022b7c4d90f95 0x52c24f45858dc6 0x127e26f86e48297)))) (q (q (q (w 0xbae16e868105d5 0x1ba26fc58509a9 0x1364267406f8d02 0x90e06b8242899f) (w 0x16da03ec11100f9 0x1c7c2fc44d9887e 0xfa616783e88bf3 0xf1a113c429044d)) (q (w 0x1df21e3c5d10c82 0x1b36023829d110a 0xa74366815f0cb1 0x1b360238269008e) (w 0x1b96023829d09dd 0x178434b87a7078d 0x18dc0bf823702c6 0x11c14e81650c16))) (q (q (w 0x17bc16a83dc846f 0x11c14e81470fca 0x178c30085050826 0x9b405680c901a6) (w 0x5940bc8005046e 0x182c31b86cd0dca 0x11c14e817f06ca 0xeb41fc41479132)) (q (w 0x11c14e82379062 0x1b5419a84be85ab 0xa7445c86c7049a 0x11c34c814705aa) (w 0x19443a98658866b 0xcd402382d5053a 0x9a40234147828e 0x64412b842e85ab)))))) (q (q (q (q (q (w 0x9a4328877503c2 0x11c14e87e505ee 0x89c0444147828e 0x19042e887a3008a) (w 0x594023829d06ca 0x5ec305863702fe 0x22644c814705aa 0x1adc1c984790b91)) (q (w 0x5fe16885350e52 0x5fc28d874b03a9 0x22b42f785eb035e 0x594023829d0112) (w 0x5ec305863702f2 0x22644c814705aa 0x1f920a3c89509b1 0x86c110816309a2))) (q (q (w 0x11e23f80470112 0x100a044c1f90ba1 0x158c2f14179880a 0xa04059854682ff) (w 0x64630085e30c72 0x20a20e4c1c90245 0x185a0eac817033a 0x17e430341918322)) (q (w 0x189c13e863e83c3 0x9f42b742278c36 0x181410185c684d3 0x51216ac5fb053b) (w 0x210430043358196 0xf1e0658096875b 0x1a421eec2110ccd 0x190c3fb4413903e)))) (q (q (q (w 0x55c2e843bb8776 0xdaa217c5ef0c46 0x24c33b44798076 0x13462a985b488ff) (w 0x135a23fc47f0a51 0xd542a544d9893a 0xa7614e85b48a0b 0x189c31287ef0c51)) (q (w 0xc243c0451b8d02 0x3ec12880f48aa7 0x17260d7869a8ac7 0xa76340829d0bf5) (w 0xd76341835d0ec9 0x19c20aac1550bdd 0x31c40545f9835e 0x19463d486cb1092))) (q (q (w 0x19da1b5c55d06d5 0xce2333c42f0e12 0x10543b141a38346 0xed407a43398c4a) (w 0x18dc3ad87628d07 0x19ae33586368d33 0x1e52341c3b90d05 0x209c36c46a38d46)) (q (w 0x6fc0db86b78b6e 0x1b4c10a86ef0b5e 0x1b3602385fe8d8f 0x68621181a108a5) (w 0x157a372c17b0b29 0x12442bd45598ab2 0x17842c4846308b6 0x98a248c2cb09ae))))) (q (q (q (q (w 0x8b42b785710256 0x143c297854504ea 0x101c20446e98596 0x13d43f0856d0466) (w 0x1ba426783530a1e 0x124419185c0880f 0x11f423d827906a6 0x15142f084f10a7e)) (q (w 0xb2c26b83b30a1e 0x18ca191c463099e 0xd9c1e48631032e 0x15942ae8457091e) (w 0xda400383cc86a7 0x21c1a183a109ce 0x18f41a984990ec6 0x153c1908325085a))) (q (q (w 0x16242df85650aba 0x13542f486ff0bc2 0xb2c26b83b308e6 0x155c0d88463099e) (w 0x105421d40078ac2 0x11dc00382f9069e 0x1f8426785e10b12 0x8040ff815b08c6)) (q (w 0x181c3628630800f 0x1c32f8407057e 0x182c0d382330dae 0x7b40fd84910fc2) (w 0x135428784f50646 0xb2c26b83b308e6 0x181a003c463099e 0x1ba4131857110c6)))) (q (q (q (w 0x14bc0038275045a 0xb2c23984d50a1e 0x59443e8266800f 0x18740f680ff03ca) (w 0xac2043c50f0a5e 0xbdc3a683970b0e 0x69c0f3805d000a 0x19a431f41b18c1e)) (q (w 0x1a2c31881ed042a 0x11c30781b101fe 0xac636585d68363 0x183c30380ff0362) (w 0x181c07f82b08363 0x31c2f342b18c1e 0x142da813f02b2 0x7b40acc14100ba))) (q (q (w 0x1c6c00242bf8c0e 0x5640f3808700ba 0x1a0431482b1057e 0x183c0d386070362) (w 0x21e15b82b901fe 0x4e409a803f10b5 0x4d6407887a807f 0x1a1a0acc4e106fd)) (q (w 0x7742db41b1821a 0xade12486b28563 0x1d9421f836f0841 0x1d5c15a85468573) (w 0xafe16e86810c92 0x122216ec14d0271 0x5ec0d0873d06de 0x1f5c1b442f98f76)))))))) (q (q (q (q (q (q (q (w 0xbe430f84d30ab6 0xc1c0bd86810342 0x18243dd803b0e7a 0xa1c2ca42f9808e) (w 0xc86023860902f6 0x17ec31080b505b9 0x16c03184650b9a 0x177c287866f0642)) (q (w 0x1a0417c82a10976 0x1eec01d856902f6 0x1cbc00280470c12 0x18240bd81df0042) (w 0x110c36a4021808e 0x1b520efc73d02f6 0x1194310829b07c2 0x1cf4183868103be))) (q (q (w 0x2b4023860902f6 0x177c0a6804283bf 0x19e4068866f0bf6 0x1d3c30f85950a1e) (w 0x114c10b84830b9a 0x743dc80ad03be 0x1c3c35e8003004a 0x1a0421a802103d2)) (q (w 0x11c304856902f6 0x142402d84da8043 0x1aa406885288087 0x17430f85950bf6) (w 0x2b4281868100c2 0x75422982170b9a 0x18240bd802103ca 0xf9c1e0414d808e)))) (q (q (q (w 0x34c31085df0bf6 0x53400280d70192 0x18a422982170b9a 0x5ec0f2873d060e) (w 0x84281803b03aa 0x17ea0a6c0470c12 0x34c2ca85df0086 0x11c34080d70192)) (q (w 0x10e056803b02f6 0x17340efc5590705 0x1403080530c3e 0x53425686850086) (w 0x10a420b868104ba 0xec39e83070ad2 0x840f281ed0a06 0x10e023860902f6))) (q (q (w 0x17ec31080b50ed5 0x77c30f806308ca 0x6842e682a10bbe 0x58c1ee82090c4e) (w 0x10c1fc86b30492 0x7940ea803b03da 0x10a418380210a06 0x5ec34085690e7a)) (q (w 0x119a010c0470c12 0xaea021c20302a2 0x14bc27a848106a2 0x85c2bf414d8466) (w 0x12040e782ba82a3 0x6bc29241a18466 0x77e023855083ab 0x926338864d0e49))))) (q (q (q (q (w 0xa6e34080470c2d 0xef216ec45107b5 0x57636e868102ba 0x1a3c33885b90901) (w 0xaec29c85370d2e 0x6bc0b686810466 0x57217cc2c30536 0xbe431a843f049e)) (q (w 0x126c391415d8dba 0x77c31a8415097e 0xa9417881ed039a 0xa6c340815d0dba) (w 0x10a412442f9835e 0x7b40ef863505f2 0x6bc0e682a505e2 0x574340829b0dba))) (q (q (w 0xbc4139818c83bf 0x15440b186350436 0x11cc0e680470b86 0x1a0436e84ad0536) (w 0x57644c81df02ba 0x1b720c6c2151131 0x1a0417982570982 0x5740c6860a83bf)) (q (w 0x22542d742498d02 0xbdc17a85c30dc6 0x92436e8681008e 0x9260ae860b1132) (w 0xbdc10681df0d79 0x57430581bf09be 0x9220efc2490d02 0x1a0436e81df02b2)))) (q (q (q (w 0xbd40df86e282b3 0x85412486dd05ee 0x5640ae860b0d02 0x70439086d282b3) (w 0x5743058681037e 0x5660ac82490dba 0x1b1a0e0c2f70d01 0x16141788047028e)) (q (w 0x1a040ae860b02b2 0x6fc1bf41478dba 0x51c0e084df054a 0x63412486dd0d02) (w 0x51e340815d0c16 0xe020acc4a904b5 0x17ea0aec147009e 0x51c2df418d8a7e))) (q (q (w 0x14e02987708383 0x77e1a487b31165 0xb0411981d30ef1 0x51c1764249828e) (w 0x96e0a384b684af 0x12ca14dc1470961 0x51c23d42ed828e 0xbe60a384ca85e3)) (q (w 0xba2190c1470999 0x51c28442e9828e 0xd460a38546864b 0x63a1a9c14710dd) (w 0x51c287418f828e 0xdfe0a385ba86cf 0x134a1c0c1470bd1 0x51c32443a1828e)))))) (q (q (q (q (q (w 0xf060a38662877b 0x157a1e4c1470cc9 0x51c2b843cd828e 0x101e0a3857487bb) (w 0x149221dc1470b69 0x51c2224443828e 0xe260a38388888b 0x1a6a228c1470a3d)) (q (w 0x51c3604457828e 0x123e0a386c288f7 0x6ea248c1471019 0x51c27b41bb828e) (w 0xb9e0a382e68953 0x52a258c1470b25 0x51c160414b828e 0x5e0a380168583))) (q (q (w 0x1e0a259c1470b49 0x51c37b44b7828e 0x12fe0a387988977 0x179220fc147083d) (w 0x51c28944cb828e 0xfa60a383e8899b 0x1d5a268c14709a1 0x51c39544d3828e)) (q (w 0x6460a3819089ab 0xc8a26dc1470b91 0x51c09a4323828e 0x12be0a384ae826b) (w 0x188a0a3c14703a9 0x121438141d58cd6 0x3441f882dc89bf 0xb7615085070bba)))) (q (q (q (w 0xf02270c64f0ef5 0x5942de86330612 0xfe413780950c6a 0x34c0e6869f00c6) (w 0x50a031c05d000a 0xb2c269409581a6 0x16cc139862301a7 0x25402b80630542)) (q (w 0xdfa031c0470c46 0x9ec26940958d1e 0x130e1f084c289ef 0x58a04ac09504cd) (w 0x11ea107c20f0412 0x1b44002450985a2 0x144e11983508a1f 0x147e1d0841510a5))) (q (q (w 0x149602382150d6d 0x108a29bc6ad06cd 0xf042f842b18562 0x180c20a867e8a73) (w 0x7b417a85988a8f 0x156611986188a9f 0x157e308823307ed 0x158631287250c21)) (q (w 0x4ea2b6c23309a9 0x141417c4571809a 0xb62282c49d0896 0x1c1443c41c38386) (w 0x11c41ac83748aeb 0xe3c2bf87770e5a 0xaea1acc05b03d2 0x40423d4087810e))))) (q (q (q (q (w 0x1616020845088e3 0xba22c9c1b310a9 0x9822a1c2ed0a86 0x12ea131c263109e) (w 0x3fc08f42498492 0x16ce06a80048b4b 0x5562f181550c45 0x7622dac7430481)) (q (w 0x2e4272816703ee 0x55c2fa41f7825e 0xecc1e441578bae 0x1bac0b1439d873a) (w 0x69c41a82608767 0x1a3c36b82c105be 0x8cc1c0853506fe 0x185c05b871284c3))) (q (q (w 0x14d613e82e8816f 0x1f1a2dcc76f0381 0x1cca2a4c79b0a92 0x118c28f45bb8596) (w 0x49416184d88b7b 0x7f60fe85848b7f 0x19dc2c2c0550009 0x15433683748b83)) (q (w 0x23c2c2837a86eb 0x2b433b83248b0b 0xec3008585008e 0x161604788bf06f6) (w 0xe6c05685b90c65 0x16162c283d7060e 0x170e2c2808f01bd 0x17262e587250ba5)))) (q (q (q (w 0x10a41e484c70bad 0x7f42e484151066 0x1a840b6837f0aee 0x185c1b3852f02da) (w 0xd8c30086370c6a 0x20141ba88130c16 0x16141cd80ad0666 0x170c1d183d707a6)) (q (w 0x1bc4114416d87fe 0xf5c1e7863283fb 0xdd61cd80ad060e 0xdd41bd805f0009) (w 0x5b404781c10aca 0xfbc1ec408f87fe 0x37c04781df061e 0x1b820b6c04701b6))) (q (q (w 0x3ac08886570062 0xc602380db01be 0x3f4075c19b05ed 0x36c07680ea8337) (w 0x20941794375808e 0x36c076837507a7 0xbc41640ed808e 0x11c06d80ed01fa)) (q (w 0x14dc33a402f8062 0xaa1bac60b01db 0x7b41ba41b5836a 0xbbc0508163041a) (w 0x184c0ec437581d2 0xd9c2ae86ad06d2 0x12141ba43698382 0x58c27f820d0c16))))))) (q (q (q (q (q (q (w 0x3a40b682ef0ea2 0x11c06d802f0142 0xcec183836885df 0x67602381ed033a) (w 0xcee31d81cf0c8d 0x137c33a86010b92 0x1ab41bf8577090a 0x6740d2842906ce)) (q (w 0x121441280470306 0x60e3c983950c16 0x20940c183130891 0xd1c0da4183872a) (w 0xb5c0348183060a 0xc40b680df0126 0x36c05180e701d2 0xbbc08d8825008e))) (q (q (w 0xbbc4128773005e 0x11c06d802f01d2 0x464416819a805f 0x144a034c2d7104a) (w 0xbcc051c0ad04e6 0x36c018802f00d2 0xbe0238617008e 0x20b2018c2a90d19)) (q (w 0xbc01883d30c96 0x58a017c04701b6 0x1274176403181ca 0x36e050811e80d3) (w 0xb44073c233080d 0x50a074c0470c2e 0x17ba051c8230146 0x75c01d80a301d2)))) (q (q (q (w 0x58c0d783670d5a 0x854110821b0c16 0x28e023861703da 0x182c17a82c301cd) (w 0x58a073c0470c2e 0x192c3a682f7072e 0x185c0a6836681d3 0x9cc07382d1008e)) (q (w 0x28c07380e90bde 0x18ca051c0a305ee 0x161c04585e3016e 0xdfc347805d000a) (w 0x185c2c1814280bb 0x1741bf868f008e 0xb0c257405d808e 0x9cc17b82f303da))) (q (q (w 0x17ac1a9858f0b56 0x28c02e86390c6e 0x58c21487fe816f 0x7b4106820705e2) (w 0x163c05b82f705e6 0x28c31b85eb06a6 0x1e9202ec05d04e6 0x39417b82f3041a)) (q (w 0x39428085ee8147 0xab415585e302c6 0x2de0238617054a 0x28c16184710bdd) (w 0x11c30b80b705e6 0x18d2051c05d0c02 0x59424e87fd08a6 0xdfc2d1868f04ca))))) (q (q (q (q (w 0x185c15185e30166 0x11c31b805d0c02 0x2de13980a30c72 0x58c103877f09b1) (w 0x28c31c8637016e 0x39e1198190816f 0x17405b82a90146 0x136205bc0470c2e)) (q (w 0x28c31c80b708da 0x40427c40a38c6e 0x11c30b80310bde 0x9cc161805d0c02) (w 0x58c0df81e502ca 0xbd43a682f7072e 0xbaa018c0a3042a 0x14ca02ec5fb05aa))) (q (q (w 0x23c18a40a387a2 0x8440f440b78f22 0x2dc321869481d3 0x3a60bb80e88233) (w 0x14c208dc745096d 0xe44244414d8eba 0x60e37a832882db 0x18042e880430c6d)) (q (w 0x35c2e740438c46 0x186c134863e81af 0xc7c14d41918c4e 0xc2a0cdc4310832) (w 0x13cc0e0419d853e 0x188c1458754834b 0xf6402a8398836b 0x139a0dfc37b06e6)))) (q (q (q (w 0x1e3c133883f02e2 0x222c1c441e58186 0x8361d086970e06 0xba108c0cb07b5) (w 0x5fc300402f8006 0x86e09486cc82ff 0x6962f681a50989 0xdda14fc1f908cd)) (q (w 0x1842b486d90906 0x104431142a582f6 0x11c33383670a8a 0x19f414642ab871a) (w 0xa6c176846107ce 0xdbc214849d0912 0x109c21186290c66 0x7d40b282b908ca))) (q (q (w 0x1c0c0f681f903e2 0x974155803b03ae 0x1ab430581af008e 0xd4c2d585a106ce) (w 0xe342e88349054a 0x170409c860083e3 0x704279803b008e 0x17c0308371015a)) (q (w 0xd2400183c509c6 0x171c0fc85f683eb 0xdc20fcc60b0bf6 0x7e433b8139015a) (w 0x7041b384f30d5a 0xc01d805f00c2 0x7e60f8838d008e 0xfac31c81b50bc5)))))) (q (q (q (q (q (w 0x15cc25f41b58f7a 0x2b406c828d8c02 0xd9c2a281b507b6 0x77c21780470746) (w 0xddc38b83870746 0x18cc39b838d008e 0x7e41a481f103ea 0x7c63c485fa836b)) (q (w 0x7b40b2843b00dd 0x140c2c581eb060e 0x9402383491026 0x136c30541f5803e) (w 0x3fc02385bb03ea 0x7d602381150bfe 0x7e602381410bfd 0x7e402a805f0291))) (q (q (w 0x16ec0f84149808e 0x11c35881a483e3 0x17cc0a585d4834b 0x16640f881a50c4e) (w 0x15402f80610c16 0x7d40a481b50076 0x11f20a5c0470b76 0x11c2cc837706fa)) (q (w 0x6f602381bc834b 0xf520f8c04703f9 0x115a0fcc7cd052e 0x59429c829d0202) (w 0x69c0d981f10db2 0x21520fec307008e 0x7f401587270aaa 0x204c0de84e30cf2)))) (q (q (q (w 0x189a0dec0470692 0x6f430581a509a2 0x16ec0a481b50692 0x6960fa814b008e) (w 0x182c023814903a9 0x138a0dec1f5036a 0x2b414641fd8692 0xe8c2018329051b)) (q (w 0xc141a481fd0cf2 0x1b640f6843a8537 0x191414d802102f6 0x6940de81cd0ca6) (w 0x16ec0fa81490296 0x10a0a4c0470692 0x5ec0fe83a30cda 0x77c04782710836))) (q (q (w 0xd24030864506ee 0x52e0a481b5008e 0x77c17f830f037d 0x23c44141a58692) (w 0x170409c41bd834a 0x1ab42cc80ad0bee 0x15402f837109e6 0x7f40e083670076)) (q (w 0x182c0238003037a 0xdcc1988420837b 0x1c0a0dfc3110f7e 0x1b3c2c841f58076) (w 0xee40b281f506ee 0x1ecc04783ab04e2 0xd9c35681bf03be 0x4441a48003086a))))) (q (q (q (q (w 0x5240a581bd0c16 0x149c09241bf836a 0x23c3ee867304da 0x2dc08c81a50036) (w 0x52c0de81bf0e62 0xd2400181490222 0x11ec3084149836a 0x9440a414b8876)) (q (w 0x1841a487310292 0x1f142d68638834b 0x100c2dd84050c86 0x120c29283a303be) (w 0x6cc1bb86450e2e 0x1cc40a481a5102a 0x10ea0dac0610692 0x146c0a085ff0b76))) (q (q (w 0x190c0b783bf0426 0xddc1be86450f66 0xd4c2c781ed0692 0x1c640c841bd80c2) (w 0x19b404f80310cee 0x23c1d180a30d7e 0x15142c781bd0806 0x204c0da836706a6)) (q (w 0x1cc41bb837d0c8a 0x1841a481a50292 0x1e42c840a383da 0x6040ca801d06ee) (w 0x204c36c872d0b6e 0x1cc405188150366 0x6560a480610692 0x10ec17482031139)))) (q (q (q (w 0x1bc16583670a8a 0xbdc1b385450322 0x100c04786bf08fe 0x654182866d06b6) (w 0x64c0af85b70cb2 0x1b640b281810e5a 0x69440a81b30146 0xddc40983070c8a)) (q (w 0x52403083490e62 0x1a0c0cf80f680df 0x52a051c3b50772 0x44407f85ff0b76) (w 0x162c0f68149022a 0x219c16d414b8062 0x57e10988450e9a 0xc2c8816f0fe1))) (q (q (w 0x1bc1a4806106ee 0x164c0af416f8296 0x16da0afc16f0426 0x1b642c981918e5a) (w 0x204c0a4815f042a 0x64436c415f8692 0x63430a86108323 0x6362a2852f04ae)) (q (w 0x30c11984970c0d 0x159c2ce83cf0c2e 0x3e424541938c66 0x94c0c9818d04e6) (w 0xe6c04783b50d7e 0xe40b281df014e 0x7b424182b10846 0x204c18381630322)))))))))) (q (q (q (w 0xddc38b81490c66 0x1bc27180e90022 0xe340af86670c8a 0x4603083490296) (w 0x46008820b0b25 0xe60d981c50055 0xe4015872700e9 0x190c207407580c2)) (q (w 0x16ec21d862281d3 0x158c128811f0b4e 0x37c07487470982 0x19b403b84a70282) (w 0x214422383b30452 0x1d400e81dd0846 0xddc00181ed0072 0xd240a4806f09c6))) (w 0x440af80610296 0x4c10e85fe8073 0x758282 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(3,1116958685869383735),(8,132505044115595),(9,6494010602255776071820),(11,18135805935764682775412754),(16,127005874454574),(19,1035945575932190859),(23,869281600038428811),(24,1581231),(25,8892267487368790024334),(27,544758000112440531846423511178),(28,113811333177483),(31,14352854936433725718545),(33,131954281529488),(35,1581239),(40,716157013214765195),(41,61057211016662830317445259),(46,792354167776081625900378226718),(49,1121496924274548883),(52,206716307046456),(55,118211392954507),(58,4320628667751826249012842622713889),(62,8892118859784725340299),(63,792713258406576209),(67,94909826965273894141018139),(68,79169199677487),(69,14429708435),(70,103916198355110),(71,14161666199),(73,106114617516185),(74,30239925518358),(79,9187559539076260069576),(81,7859263344883075825808),(84,1286299),(85,121508719665298),(91,127008090284239),(92,1751930493697449994),(93,123623216985036756824997898),(96,106114684657821),(105,4362534944),(107,1040449725315604627),(109,6936791009569344266380),(110,963857191877664907),(114,106114617548957),(115,1116992773750456375),(116,977398231155163290),(117,106115221495945),(118,3221610510),(132,87421711753363),(133,113810125070475),(140,1040453024387555530),(141,1035933472378060842),(142,7674777888649368551563),(152,1318492810941339868805859435954182),(153,118208171581587),(154,6490532018673301534517907301801990),(155,1288047087694594062),(156,1288047087694561294),(157,1288046537603203086),(162,6789108968389319221384),(163,30239925592095),(164,13893034123),(165,113811198795915),(166,100615985537169),(167,105563720712225),(168,1085495067438080145),(170,105563586494497),(171,9150287701274698194977),(172,74961407549812895940755604),(173,222104838832168),(174,355810211233259546),(175,113812406919307),(180,31131758528153741401669642),(182,1085497266796888209),(183,1080977721767624843),(186,824254950418817166),(188,115462278168669),(191,86871888822305),(193,995413728840712342),(199,931039717331005828323848421448),(203,1117024664487125199),(204,101716906614955),(205,113652235457531251960594505),(206,136901480013993),(208,94912114091320857795633199),(209,15637545097),(216,118208171581593),(220,96216798019623),(221,130868618266211813188427790),(224,428),(225,105565801316529),(227,1121528813870252205),(228,8117432182527241699476),(232,3288653839),(234,131954280620064),(237,747778050492341194612722188326),(239,945869734624338059),(240,9150449851754554531870),(241,5050924178590775604089392517693582),(242,51509958133631061579194132508788801546),(248,8855261411430918094992),(249,1819489987075645487),(250,166035852746790),(251,50180648889354908932115562439477747722),(252,9187523502031762809013),(258,33851841631294956146851856),(262,19646963241813664663330834),(263,98967926202513),(264,972895731106128019),(269,100615783194655),(270,959353042628714636),(273,1121528812259319953),(275,9150666030035837517881),(280,195614173280998849642185875471),(283,1040432681274695818),(284,101167352152230),(287,38383223108874397707241845973464588306),(288,14429708426),(289,8486470661088258408595),(291,127243722429311588778786836),(292,247723820109217814),(295,136904768463029),(298,106114684649640),(299,1441187618644951072),(301,1693419987324829752),(304,6456999972683248836634),(305,767611684168065468537604784168),(308,1441218405574565920),(312,116010759012502),(322,1441218405574549536),(323,118761685704851),(326,86871888814112),(327,36269877760486248263516184),(328,36270136028414079079350296),(329,114363102224523),(330,100617461899411),(332,3210107309380807507974),(335,35737282281489),(343,1121523315305160857),(345,792375319291987964199147216928),(347,8523229028602338467990),(351,2398328961400091959318),(352,3691331610),(361,1747432393037717551),(366,136903627563161),(370,1085473625149415592),(371,130868618297737561342361614),(380,208914994790460),(382,222656742391880),(390,8486466157489234174016),(396,1035946125889749142),(400,208914994659388),(401,508942495712182320),(402,17594266599438),(403,1044962121505972430),(404,995413729243398294),(405,128108541427911),(409,1085484072322023622),(410,7932928700348475007112),(411,8154379716068944035988),(412,13356478642840710758464),(413,6125881981041610913950252172304401),(421,5030574912670027676660826580869258),(423,199018182058061),(424,30790016974870),(425,413),(427,977399330801049742),(428,72845418403579824480551057),(430,1121528813870227632),(432,132505983983792),(433,1040449725315596462),(435,432),(437,1932087675817869326),(438,113809051181102),(440,1035928531287326866),(447,420),(448,416),(449,12322933991431280402446),(450,1085481321395208337),(452,26391433527334),(453,616566986052650306674447999178),(454,132505043869835),(456,132505379938449),(457,172627352502319),(462,53882311598165),(464,424),(466,972895731307700371),(470,113260301246479),(472,963870386419859479),(475,16443400372),(477,1085495068377948360),(478,17594266632214),(480,6912786470),(481,96218408771726),(483,64987511238522682488291475),(484,7785431122),(485,8486430102296889712670),(486,13577312602188029493265),(487,1540278906820018198),(494,4026941466),(495,8855148803289835233310),(497,1824024375511933004),(500,25502318637),(506,1121523314298642585),(507,1035933475196633138),(508,1040432681274695830),(515,4026941487),(517,172627688046639),(520,1441187618040840209),(521,7121258450856128413729),(527,6789226010844420366362),(530,127558852329543),(535,105563586428961),(537,1035946125621125267),(538,15503646889),(539,10671595675),(540,132506655056073),(541,35738154827808),(542,891425033308082321392344514600),(545,247725470450532383),(546,6912819242),(549,208915330203708),(550,1121528812863414441),(551,2914878327861679489055),(552,463901001410535438),(555,4026875930),(556,170436718682167),(562,127008023109798),(563,4362469408),(565,8855306451275415355536),(567,9187564032779745624237),(572,1504280895925338182),(573,4026982426),(574,7583957040),(576,170428060852262),(579,12282224785),(581,1116998272919207993),(582,1085481871217631337),(583,508963937799495697),(584,208914457788445),(591,96722588789153246367678496),(593,544997683493404737),(596,35737886392352),(600,1441187618644811805),(601,463919145969901590),(602,96768432914478),(604,977399328853729337),(605,17044175241230),(606,941366125936386095),(609,1121530463204606041),(610,1288047087694618638),(613,13577884589029197217822),(614,7785300018),(615,7248511041),(617,35738154893344),(618,3355828250),(619,7785553980),(620,8121098300),(621,4026916890),(622,544971292731113504),(624,111230326025496486014885905),(625,1035945575932575886),(626,213308745809960),(627,222652312666118),(628,224851335921670),(629,702645114417717281),(630,13892968607),(631,101167352037514),(632,3481969),(633,3514655),(634,3547451),(635,292766964819165209),(638,3318043),(641,1040432130981970062),(642,14020070477758491754524),(643,1121530462063755417),(644,3691225114),(645,216057524879400),(646,11585375019187311075354),(647,788217356300238994),(648,3186983),(649,3758546966),(650,3318109),(652,126456051392551),(654,132505044328590),(655,7248601130),(656,136905372786854),(657,1121523865060548665),(660,86871620321313),(661,1035927973611831343),(662,199025228652586),(663,3547447),(664,87421711696017),(665,126458401571015),(666,11806461178467179749408),(669,87421711663243),(670,12322888959833724805134),(671,175926222979120),(673,36574286156377732552261664),(674,3547457),(675,13356478624148677320734),(676,1121528813870301390),(677,418880949934686236),(678,1121530461929537689),(679,1080967274326007855),(680,1121528813870039214),(681,13208413754460270682191),(684,126456051818547),(685,3481935),(686,3514703),(687,1035933479626244160),(688,108207347222574408523055151),(690,3514711),(692,127558852468911),(693,10551929453568162258970),(694,3691372570),(695,175926222979104),(696,10551893411576601034759),(698,87421711753354),(699,3449191),(700,3481959),(701,4362485802),(703,1085495067438088337),(708,3481963),(710,96217938935951),(714,127007955992742),(715,100616455315603),(716,1080969473349263407),(717,3449203),(719,36573880323514957748928556),(722,846763051541692443),(724,1035945575999725773),(726,8120926268),(727,8486322025807343861928),(728,8486322008206566809616),(729,118208171532426),(730,14429708433),(732,47834259308566),(733,12886179901),(734,7584145450),(735,8117274542245491449969),(736,7637816824515427164193),(738,136905372475549),(743,1040449725315334291),(757,1966189),(764,1360143716006101039),(767,105563720744993),(774,87420973490319),(790,105563317993505),(800,95667176218673),(802,113813011112078),(803,11142342353119804121105),(807,136354877808745),(808,1085463728135282833),(809,932357836364963985),(810,208914793332796),(811,119311441690777),(813,6774938895399978805198602399047727),(814,3088695),(815,7584153680),(816,7969898747490334834833),(821,131945757794336),(822,116562259992721),(823,3547423),(826,166029477404686),(827,105563720646689),(828,968374535870169230),(829,114363102503054),(831,199018853187631),(835,118208171557017),(836,118208171548814),(837,113811198828698),(839,3449143),(840,86871888756769),(841,3099395317540793450536),(843,3481903),(844,199027712639050),(846,113810124955694),(849,529884280459922632698105167897),(850,1302683),(851,136349643120727),(853,1035928531555958934),(854,3547439),(855,4464621008333423632416),(858,170427993604118),(860,136343804387383),(861,136352328237113),(862,98967926169768),(863,932341340804694166),(868,96217939001483),(869,96217939001489),(871,8117274542246028517515),(876,96768768655499),(877,12282224787),(879,64685206127272410331078795),(882,1040449175492681903),(883,16443138194),(886,968375087236817043),(887,136905372336297),(889,10551929453568162258958),(892,87421711687819),(893,1918659564040838266886),(894,136350046003230),(896,132506990542897),(897,166029410222094),(899,6789158507985220305040),(901,10671579274),(902,175926222913568),(903,96218408665226),(904,3408064),(905,170428060852246),(906,1116976274834137143),(907,132505379938511),(910,1837519780895621148),(916,3416427),(920,1040449725315760270),(923,1085485721589465289),(924,8486331036855224877224),(925,108207753123015370616922210),(926,127006882062511),(928,136904768684244),(929,10671497355),(930,126456722907200),(932,932356186829086879),(936,12953518253),(941,1884259),(942,100615985537171),(943,127007620407462),(944,132506722214096),(946,1121528813870252208),(947,8523206506205483950226),(948,9187564043776405471408),(958,8486331036855090659496),(962,1040448076047851662),(963,3506368),(965,1121530463808970968),(966,96217939026059),(967,11437373169657520209951),(969,131955220938833),(971,100615985512601),(974,1121530463808970936),(975,100615985488010),(976,100615985537177),(980,96217938968721),(981,15503794342),(983,101167352037523),(984,132506654998729),(985,14832697501),(988,100616455241874),(989,1040432681274704047),(990,136903762043084),(991,136904701501641),(993,136903761952921),(995,136905372664009),(996,1121523865061171353),(1000,16443408573),(1002,113811198722191),(1004,9150666051476381884584),(1005,1121530462130856089),(1006,127558852731087),(1011,824246153319178382),(1012,1121528812595175628),(1014,199018181902347),(1020,136905372786886),(1021,136904768422068),(1024,100615985504398),(1025,113810125013137),(1027,224852208476166),(1036,106114684625049),(1037,106114214731921),(1040,106114483200145),(1042,106115557032093),(1046,106115288629401),(1049,1612355194636263462),(1053,136904701386921),(1054,8523364137141049614495),(1055,1819518574713471015),(1057,4362526767),(1059,828762948562706598),(1069,213857092198406),(1070,15503507561),(1072,1396207703839662130),(1077,7121240444704224657556),(1078,162181455118376),(1086,10671570967),(1087,1360184397399375886),(1088,1823983689688825871),(1092,103916131229862),(1096,96768164479022),(1103,7600923328665922953231),(1104,1121528813870317752),(1106,13208332681419566997542),(1107,9187437916593593720982),(1116,9187559539074112348340),(1119,13893197970),(1120,101167351980185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394387,get4 s2394387 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394387 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x29e3d980a70d9d 0x37c00980a501ed 0x188c26982730d92 0x3a403a80a70b76) (w 0x57c1bb86450cda 0x1b643b381770292 0x7403784e30006 0xd240a5803903ce)) (q (w 0x46008816f00c2 0x1bf424e86470c7d 0x4c24e85d68027 0x124c2ac84cc8027) (w 0x166c01581a70026 0xdfc04f835f0d5a 0xd5c38b830506ce 0x4430587310746))) (q (q (w 0x5241a4864506ee 0x28c1d840138736 0xeac319839b0b72 0xc1c001808f0026) (w 0x5241a4864506f6 0x180402086f28027 0x70427986170ba2 0x1a4414681830c66)) (q (w 0x4c20181df06b6 0x19141bb80110c16 0x4e0a081490692 0x12442f7401d8e86) (w 0x10141a985ab0bd6 0xe341a4840303be 0x30c300402b8026 0x19b41d18633079e)))) (q (q (q (w 0x15941bd8377060e 0x5241a486170382 0xac1cd801d0026 0xeaa009c3490c8a) (w 0x7618d83010006 0x2ac3b0854f01d9 0x14a400e80f50806 0xc6c1958533065a)) (q (w 0x44305834906de 0xc06f80550076 0x76009805f0292 0x20b416b854f0a55) (w 0x37c30580fb04e6 0xccc00185c10292 0x1542948691043a 0xd24009801b00be))) (q (q (w 0xbca015c011003a 0x3c412811f01de 0xc1d581de801f 0xac197811c8073) (w 0x1a4410e8039001e 0x4400185c10a52 0x4c02f801b00aa 0x5f43af401d803a)) (q (w 0x3c19780fb0552 0x87401c831106e6 0x742e085290d22 0x5241a4800301be) (w 0x17c00d80550022 0x5241b140038026 0xb5c416400f8022 0x1ab428c81f48037))))) (q (q (q (q (w 0x44305800f06ce 0xe0a480030026 0x13a42ab834308b9 0x20c38181cf0016) (w 0x13cc2a38325026e 0x19d41c087290382 0x16c2007c3670d5a 0x1540fa83df0676)) (q (w 0xd34007401d80be 0x1cdc244830508c2 0x19d40f6801d0e2e 0xe8c1b183670d5a) (w 0x182c0a4801506ca 0x4c02f803b0022 0x151a007c3490006 0x2b4244813908c2))) (q (q (w 0xd841ec83db06de 0x1ca433a81ed003a 0xd9c1c084f30d5a 0x3c20181190382) (w 0x4430581490692 0xc009805f0076 0x18043798616801f 0x17c01d81c109e6)) (q (w 0x3c31980030026 0x3fc28640038292 0xc1b384f50222 0x15b4008860b0292) (w 0xc008860b01fe 0x3e11580968007 0xaf2008c3410fd9 0xef2009c2bb0032)))) (q (q (q (w 0x70200ac3dd04be 0x186a00cc30906d6 0x1ef43c5401d8466 0x10fc3b4402b86ba) (w 0x15615b83f88073 0x19da02fc1bb06cd 0x99a030c209040e 0x14bc119848101c6)) (q (w 0x7da03ac36700df 0xb0435682cd035a 0x185c124836708f6 0xb3c23d4083808e) (w 0x20e02386170106 0x1d2047c1330a61 0x182c02386170a32 0x171441d846a80eb))) (q (q (w 0x144c13982810c72 0x178c023861700ea 0x16cc3c680ad011e 0x174203ac10d027e) (w 0x1d42f781530b6a 0x208412a40758bc6 0x25e02380e6811f 0x8cc41d85190129)) (q (w 0x2cc018860b012e 0x185c2f180750c02 0x1392047c08f008e 0x20c221885b0352) (w 0x20e02386170466 0x20c1b3816b00dd 0x178c023861704fe 0x182c31b80750c02)))))) (q (q (q (q (q (w 0x2cc289823d0062 0x87c10c860102c6 0x11c30b808f044a 0x1d40bf80750bc6) (w 0x12037c0750a52 0x2e425d4075805e 0x23e40d806e8107 0x256047882505e9)) (q (w 0xfc408f809102b1 0x32c19a80f700e6 0x8ec0ac40738142 0x1401780f707e2) (w 0x11c15180a100e6 0x864047806f02c6 0xbe0478825012a 0x185c2f781010a11))) (q (q (w 0xbe300802f008e 0x5ac272885b0105 0x7640d681a902ce 0x1ce1b386ad03ae) (w 0x20e037802f0825 0x1a4403780cb00e9 0x6c348408f805e 0x24605486908037)) (q (w 0x6c38380eb01e5 0x256017806f011e 0x1a4404a80910245 0x21ac4164095805e) (w 0x24419b801b05ea 0x1a44037840d011e 0xb9200dc095005e 0x20640b1408f8442)))) (q (q (q (w 0x304041806f011e 0xbc3488083011e 0x1d40d180fa811f 0x26c1f882ad0f92) (w 0xbc348806f0036 0x2463a8816280eb 0x8b425282cd048d 0x1804039837f04ee)) (q (w 0x2460418090812b 0x18042e880410129 0x182c17b863903da 0x26402386170126) (w 0x6c037802f00ea 0x1b6400240758122 0x394320847c8123 0x20c15481630c6e))) (q (q (w 0x1d40178691011e 0x184048409380de 0x18d40c084510c16 0x1e4c035806d016e) (w 0x58c2e880470c2e 0x23c041809b0552 0x1d4078802f0d22 0x6e049806f0036)) (q (w 0x1a2400f80050116 0x6e037801b0d0e 0x7aa017c70f0c15 0x16fa035c1e90332) (w 0x19dc2ff802d0222 0xea4087840280db 0x3bc03f865e80df 0xfc43a085070852))))) (q (q (q (q (w 0x5b431b806d0c72 0x1f440e182d90396 0x1b3c10e81250142 0x1bc002802d0222) (w 0x6c33b85ff029e 0xb8c039860a80db 0xc842898053048a 0x16ac096812b034e)) (q (w 0x8cc1a983dd0af6 0x17fc30086230596 0x14e002801b0cee 0x185c06883fb0651) (w 0x53c206840500a6 0x17fc002811100da 0x195c33040538036 0x1be065809b0f66))) (q (q (w 0x53c036840d00a6 0x14e00d86770bfe 0xe440f6847d0c6d 0x3403d807906fa) (w 0x8c1a3821d060a 0x19dc2ff814f005a 0x1034037400d8036 0x48c12581c88047)) (q (w 0x26c1d483c70046 0x17fc0a7800d000a 0x14c054801b0cee 0x904006c01b0bfe) (w 0x6c43a1862c8047 0x8e006801b0046 0x10bc067860d0279 0x22c00d802302aa)))) (q (q (q (w 0x3600686a5001a 0xdda00dc5bb08f5 0xb2c2d640238cda 0x11ec16f851280a7) (w 0x1be02d860a80db 0x1c4a02fc1fb00bd 0x3541ed40738186 0x6e413340758752)) (q (w 0xd9c192852f0076 0x1ee105860a80f3 0x13da03fc27309a5 0x59413240838596) (w 0x5cc27385168117 0x24621a87d8811f 0x10a412d865d0901 0x25621f81508127))) (q (q (w 0xfe204bc0c30d69 0x21b4131406b80d6 0x27e14282d28133 0x1aa051c2cb09b5) (w 0xec02ac17b00aa 0x13cc1de8137015a 0x9a430b406b8382 0xde40b281f4814f)) (q (w 0x59404940a9884e 0x2dc23287dd07c2 0x28e051860a8127 0x16c10b803306b1) (w 0x2e42724033871e 0x37444480da8157 0x1541078025005a 0x5ec0f4870f0a06))))))) (q (q (q (q (q (q (w 0x27c233402580b6 0x182a025c04b10b6 0x80404c405b8122 0x8c204fc2c7058a) (w 0x113c19281ff0402 0x1014165844a8173 0x1ecc18e84a28183 0x144a065c5ff080a)) (q (w 0x33e30b86bb0186 0xd4c2a080a70c71 0x346335860a814f 0x14e20280530c71) (w 0x1c3a06ac3d704e1 0xc92014c5030052 0x216c106800b8016 0x115c16982350096))) (q (q (w 0xb2c23382850af6 0x12e1a98541035e 0x100c19e84790051 0x3fc18380d50c56) (w 0x182c035873d02f6 0x157402986390096 0xc5c39e40298382 0xa431c804b0c16)) (q (w 0x110419387b08053 0xa605380290872 0x182c31b83ad00bd 0x12e01481290122) (w 0x1e30e80070c7d 0x144442d815d04c5 0xb1405f818509ca 0x14d415f8481058e)))) (q (q (q (w 0x186c113801d09ba 0x1a3c1a985410c5e 0x27c29a401d86fe 0x1aec35784dd0466) (w 0x1a3c003801d0c2e 0x12c1a9837f0a82 0x1a2003c4170052 0x1c0c171816510ba)) (q (w 0x1b94305804f01da 0xd9c35683530b42 0x33c319401d801a 0x74025c00d0053) (w 0x188c00386390c56 0x8bc11f828e800f 0x1eec305840703de 0x15bc0f682730316))) (q (q (w 0xd4c2a082cb08ce 0x1404080d70c66 0x1200ec00304ba 0x59413380ad0b9e) (w 0x14e30e800308ca 0x4c416381ab0575 0x1e3c082800904f2 0x18cc04b856b0de6)) (q (w 0x13cc34784f500a6 0x7041bf83670466 0x1200ec01d0c3a 0x63a029c00301ae) (w 0x15f4080840905f6 0x142c00b851507c6 0xbe4144835502b6 0x15bc14285ad07d2))))) (q (q (q (q (w 0x1404082cb093a 0xc20b80530c66 0x16841b3854508e6 0x1c00e83530b56) (w 0x185c13e809280a7 0x1c00e80530052 0x7404880d0803b 0x185c35d80728053)) (q (w 0x18cc1bf868f0052 0x76003801d032e 0xc1420383a7001d 0x48418882c3006a) (w 0x1ab406080a90246 0x182c1a983670b56 0x26c00680250192 0xe3c002810f029e))) (q (q (w 0x12c2ff80030cee 0x740948639000e 0xb0c09684da801f 0x43c0fd81230cea) (w 0x94002860b0136 0xd9c02580cb0d5a 0x17fc33b800f0c6e 0x74006814f0c72)) (q (w 0x1e00380030252 0x188a007c1470c15 0x542584007800e 0xd4c2a081010592) (w 0x7605f8138802b 0x5a2014c04f00bd 0x11a422d404b846a 0xebc34940538356)))) (q (q (q (w 0x66c1f4818b069e 0x1ca426985ad050a 0x15042d085ab0aee 0x1c4416584670792) (w 0x18d424e835306fe 0x17e003875b0c72 0x4d4273803d026d 0x81401f80b1015e)) (q (w 0x62c141815b09ca 0x2141178016807b 0x141200bc3bd07ba 0x40415a85ad075e) (w 0x17e02f8622807f 0x12410081ff0261 0x9cc20f4069889e 0x66c01f406b89a6))) (q (q (w 0x12743ad83c9092a 0x15dc1a985ab0b42 0x18e431a837f0b36 0x1241f28298807f) (w 0x4ec2598571079e 0x115400c40498612 0xbe41aa8049025e 0x34319849d0b5a)) (q (w 0x159427983530b56 0xb2c22b86350382 0x28c1c285ea8033 0xd4c2d5849d05f2) (w 0xb2c22b81a70cee 0x18e401f80190c56 0x188c094805f000e 0x9e410082568033)))))) (q (q (q (q (q (w 0x76026801c807f 0x5a2024c2970dd9 0x148a026c1050206 0x197c26b856f0852) (w 0xedc1ed405f8596 0xae1ae802b0f7a 0x15bc0f682730071 0xe61a985410e1a)) (q (w 0x1f1a039c2cb093d 0x8bc026408587da 0x10f4137404d8e06 0xc9405d80ad0b02) (w 0xdfc2bb81c109e6 0xad403f826c8123 0xc641cd84990456 0x13cc1928137015a))) (q (q (w 0x1fe1bf859b0382 0x150401c80730c6d 0x178a039c01906a6 0x11cc0e6803d05ba) (w 0xeb40268392807b 0x5c029803d0c16 0x119c2b7818b0eb6 0xd4c2a081290596)) (q (w 0x13d435681c109e6 0x78a00bc63506ce 0x7b413981a70936 0x119c2b785bd05f2) (w 0x1fc01d85eb0596 0x18dc014860b0eb6 0x16ac2a0862b002e 0x18d4388872906a6)))) (q (q (q (w 0x24200bc01900e6 0x1d6c08283c103a2 0x11cc31a84ad00d6 0x119c2b782730316) (w 0xc241a985410596 0xa631a862b0c66 0xcfc1ce842d0a95 0x1d6c34c86550832)) (q (w 0x18dc165806b0202 0x5c31983090052 0xdfc38885770e52 0x1cc31a83530b56) (w 0x4da00bc62b0032 0x13cc00e8069100e 0x61c047401d8382 0x8cc018800e8053))) (q (q (w 0x40c0148266801f 0x19fa014c2330e26 0x3c30b403d8bd6 0x10a4212400f808e) (w 0x7641e6838302ca 0x1a61cd8178809b 0x101a039c33d0889 0x1a2a03fc22f059a)) (q (w 0x1164179408f8e16 0xe4c07f82c3027e 0x842048c2330ada 0x24430540938752) (w 0x14bc27a86010062 0x11c30b800f06ce 0xc60e68066801f 0x182a023c1cd00c9))))) (q (q (q (q (w 0x15c305406582f6 0x19e0d9860a80af 0x182a048c6df0c15 0x194c305409f8e92) (w 0x29e0e683708147 0x182a054c1cd0d55 0x1f5430540af8db2 0x2ee35f860a8163)) (q (w 0x182a05fc5030c15 0x15a430540c18f52 0x33e41e860a8197 0x1df2068c8470c15) (w 0x5d430540d5839a 0x36e0e6873881af 0x182a06fc6c90c15 0x7342a8407d80fa))) (q (q (w 0x396365860a81c7 0x182a073c1cd0485 0x16bc30540e98d16 0x3be276860a81d7) (w 0x182a078c6e50c15 0x1e3430540f38ca2 0x3de287860a81eb 0x182a07dc2610c15)) (q (w 0x1634305406380c6 0x4461e1860a8207 0x182a08cc1f10c15 0x1e43054095812a) (w 0x186030860a80f3 0x182a08ec19d0c15 0x8dc305405580aa 0x23e047860a823f)))) (q (q (q (w 0x182a019c0330c15 0x343194025804a 0x426084842e8247 0x1a7407480ff01f5) (w 0x31e063810281f7 0x314083800109f5 0xd441ee8013017a 0x17ea000c36709ea)) (q (w 0x3d42ba412581de 0x174410184a88257 0xb140c28098825b 0x134c2548481058e) (w 0x26611983670a5e 0xb0417081d305cd 0x120409f80ff07ba 0xd4429780ad017a))) (q (q (w 0x2f6119812306ce 0x14bc27a81a10a7d 0x4be1b382cb0a8a 0x58a05dc1130175) (w 0x1f0c45082af054e 0x3c00c86008227 0x24e1f880928267 0x1e2041c0830bc5)) (q (w 0x20c2ef81250166 0x3c11980050126 0x1392041c0030266 0x1e3c42d84a1030e) (w 0x157c029856b012e 0x19bc12e81250e8a 0xe0439483670a5e 0x105402940938466)))))))) (q (q (q (q (q (q (q (w 0x15ac08280290262 0x14bc33780c30de6 0x2ce1c0872906ce 0xd4c2a0803f0c02) (w 0x15ec15980b2807f 0x24c01f860508ce 0xd9c29783530a82 0x1e4301403f8466)) (q (w 0xfc062826702e2 0xc04186330466 0xfe1b3852f001e 0x126419f83af0e39) (w 0x1d6c34c84cf003a 0x542f586370c56 0x166c11983810e52 0x3c311860106fe))) (q (q (w 0x4140364015807e 0x1e3c0c381e50522 0xd9c29780c3012e 0x200ec2330246) (w 0x1814165832305c6 0x14c250801d0bf6 0x12541c08729093a 0x166c20a8499073e)) (q (w 0x384091823306fe 0x18d42ff814f022e 0x6a00ac00f002a 0x6e00780ff021a) (w 0x133c24c833d00d1 0x188c2f5875b0d32 0xdfc2cd800f0036 0x8cc00a83810e52)))) (q (q (q (w 0x4fc063862c802b 0xfe00d80e50282 0x1a600780190df9 0x11ea02ec2cb00b9) (w 0xd4c2a08535010e 0x1b6119836709ea 0xe7c0c481710df5 0x126425083c10832)) (q (w 0x157c18680530022 0x974312861f0e8a 0x8cc1c087290aee 0x21f203cc37f0b36) (w 0x11d433f40838036 0x189c3a285610bf2 0x1ab4007825d0c4a 0x1ca41bf857706ce))) (q (q (w 0x5442180150702 0x4140048028802b 0x25c06186f30ad6 0xb2409585f48013) (w 0x1c036871503c2 0x26413e825d001e 0x12e405b4007882e 0x40c084862c8053)) (q (w 0x3c311408780ae 0x7fc00980aa8127 0x18ac19182cb0172 0x8cc1b384f50c6e) (w 0x4e13c82750c02 0xbe43c2849b0a99 0x1814165846300de 0x18cc004805d0bb6))))) (q (q (q (q (w 0x97400780130052 0x19bc1a985ab0a82 0x9ec13983670a5e 0x24c00384170132) (w 0x15c2e84007802a 0x7b410181a7096a 0x18dc11984670af6 0x1e003800f0c46)) (q (w 0xc8c171878f0001 0x14bc09184d70942 0xb2c2ff811706ce 0x3c04986370466) (w 0x3c01f4009800e 0x4fc43085948027 0x3c119801b024a 0xd9c297800d002a))) (q (q (w 0x6e00380090252 0x16540b2808304cd 0x2400d823301f6 0x3400a83670a5e) (w 0x102c0494007800e 0x1c1b384f50466 0x2b40458110800f 0x3c04381430282)) (q (w 0x56079842e8013 0x2f411982df080d 0x18a424e83f68037 0xfe165806c8053) (w 0x3c00c82330052 0x69c37780ea8053 0x24c233857b03da 0xa4003825d0466)))) (q (q (q (w 0x101c264867e8053 0xe0439483f70e8a 0xa402ec8430466 0x13f40834029801e) (w 0x41e0847b107e 0x4418482cb003a 0x1e424e84a1073e 0x14c24a84990c56)) (q (w 0x105408b803301c2 0x18d42ff8677029e 0x1c12e800f0026 0x166c0148123001a) (w 0x8cc1c0872906fe 0x11ba000c00f00ba 0x16a43f4401d80f6 0x1ae400440298e2e))) (q (q (w 0x3c00c803e8067 0x4ac00a403f8126 0x1c12e80090916 0x14bc00780190bf6) (w 0x4ca004c03f06ce 0xd9c29780090066 0x9f40974009807e 0x181a00ac0930012)) (q (w 0x3c00c80150036 0x260498009007e 0x400380390125 0x25433b40158012) (w 0x5400680130a92 0x1c0048001001e 0x974000800701c6 0x1e30b80018012)))))) (q (q (q (q (q (w 0xc1c0178349013d 0x193c419841902ca 0x18dc31a86390eb6 0xdfc2bb81330d3a) (w 0x402d86168013 0x28c02140098012 0x1414387bd068a 0x1c004800f0006)) (q (w 0x5603780428027 0x12d40db81611171 0x119c2b781ed04e6 0x18dc19c83530a82) (w 0xe04394800f0006 0x2400384e3067a 0x4e00780150026 0xc3cf80bb0009))) (q (q (w 0x3f2009c0070026 0xa84052807707e6 0x37435e81190cda 0xbc44880670526) (w 0x119408e8055017e 0x9cc069401580ca 0x8400a836d023e 0x260048013000e)) (q (w 0x19400ac11101d1 0x4c004869d000e 0x6404786008013 0x9c06f4013801e) (w 0x3400981330037 0xa5403081628027 0x11140d388bf096a 0x18d403784e3067a)))) (q (q (q (w 0x9e0068677029e 0x6e006801b011d 0x19dc03780d7004d 0x6e30b800f0036) (w 0x17fa013c0010012 0x185c0068677004a 0x52012c00f0002 0x9c0328025010e)) (q (w 0x400780090c2e 0x1ef41d283048013 0x27407c4015810a 0x3243fd84ab0346) (w 0xa843e187db052a 0x188c080806a804f 0xdc2dd86010bde 0xff42008379071e))) (q (q (w 0x1fa400a84e30636 0xc002851d001e 0xce00380090266 0x2401983870cf5) (w 0x43c3d980368067 0x13142ec40378602 0x70419284f3016a 0x5431980370c02)) (q (w 0x9e00187e9004e 0xa400e804902c5 0x2c40138303070e 0x474019803b00de) (w 0x3bc00380090266 0xb2c1398542803b 0x840018069023e 0x7400380cb0852))))) (q (q (q (q (w 0x6600780190c0e 0x9e05784830121 0x9c017869d0031 0x2406584650f56) (w 0x1484003801d00ca 0x1c00e80650012 0x92009c0130033 0x32c3d58027011e)) (q (w 0x34004801300ca 0x4e00080190c2e 0x66000801b0031 0x4c00c80650a41) (w 0x2600086170012 0x2a407f822b09a9 0x138a009c0d90cf2 0x18d40d7801300e6))) (q (q (w 0x6604480ec8027 0x174200dc03b00b2 0x143f3841100b2 0xd9c2a280030d4a) (w 0x4cc004800f0c46 0x334401401d800e 0x12012c42f02aa 0x185c012875d0216)) (q (w 0x3c099801d004b 0x19ac004401d8002 0x105401e40278126 0x3c00487110e52) (w 0x48403880228053 0x26c08788a7028a 0xc3d980050192 0x8e0a782a10cee)))) (q (q (q (w 0x1efc011852d0c6d 0x1c4439480290c6a 0x6bc003821b003a 0x8e00780270012) (w 0x132a014c0290c69 0x59401484230852 0x7ec1a983890b1e 0x6bc00785fb0c0a)) (q (w 0x138a011c0230012 0xe3c1c38047002a 0xec0f681d6802b 0x118400a873b0912) (w 0x46c002851f067a 0x1ab400186250e8a 0xa61bf857706ce 0xcf422284110ba5))) (q (q (w 0x6bc1c78005002a 0x2204005885a802b 0x7cc10682d309b6 0x20403f84670596) (w 0x3c0d78029000a 0x2400e8023000e 0x15fc2e6400b8006 0x1c0c1c4804103da)) (q (w 0x1ab4004800f035e 0x14840b2803906ce 0x8c005801d087e 0x5438084668017) (w 0x11841a985410006 0x7401180070a3e 0x6bc301800f0bf6 0x17ea001c00b0012))))))) (q (q (q (q (q (q (w 0x3c00580030072 0xe2a001c023003a 0x147c2228461067a 0xe3c0068635035e) (w 0x93c093400b8cee 0x44c0b18259006a 0xfd4450879d0776 0x88c005843f038e)) (q (w 0x17fc33b82a1071e 0x24003800f029e 0xe001801d0046 0x1c001801b0025) (w 0x2e004800f0c46 0x4e0f684bd0ec9 0x4c29081650711 0x9c31181af0016))) (q (q (w 0x9400e8009001e 0xe000800f0006 0xc04980170c01 0x3da004c007001e) (w 0x2e06c84330d4a 0x33406040138006 0x1ee4032800a802b 0x10ca005c00301b2)) (q (w 0x5e00086170006 0x15413980570259 0x3640058017019e 0x3c31180010c2e) (w 0x178c145825a802f 0x193c2e880150d4e 0x185c02d863909c2 0x18ac00786230002)))) (q (q (q (w 0x18cc1a985a10b1e 0xc0048637002e 0x119c23b805e802b 0x1ee405684b307c2) (w 0x1d6c1e0841902ca 0x3c31186350612 0xd4c2a080030c56 0x430b837f0aee)) (q (w 0x18cc00a806301e2 0x430b8637002e 0x3c0ea80090006 0x5e0818054802b) (w 0x154a00dc11500a1 0x189431483a10af2 0x18cc001800f0c3e 0x1d7407a8004803b))) (q (q (w 0x121c24785cc8047 0x187c31286290856 0x96001800f0c4e 0x9e2e6889f0099) (w 0x4cc00084870c2d 0x401286168053 0x136421b8156804b 0x8c275402f8f2e)) (q (w 0x3400e82cb005e 0x4cc00080150c2e 0xb2c26c401d8052 0x48c1d0855b0cb6) (w 0x7401280150006 0x1200ec1330052 0x33400b40258db6 0x84011859709d6))))) (q (q (q (q (w 0x7c018401780ca 0x5c00187971002 0x430b8133003a 0x187a00fc029002a) (w 0x86001800f004e 0x1429d803b0ce9 0x156c01084eb0eba 0x16641d084f10d2e)) (q (w 0x185c099801d002e 0x3c01480150002 0x12ca00bc637003e 0x10a405686e70986) (w 0x1064137826b0f5e 0xa841e0841502ca 0x15e43158309029e 0x48c00786350742))) (q (q (w 0x5430b80170006 0x3c33b401d8002 0xc078401f802a 0x5430b801d001a) (w 0x169426a401d8002 0x284002822b005a 0x23411c826b0f5e 0x7c0d781db02ca)) (q (w 0x185c0a782a10bfe 0xe8434b801d0002 0x3c00a86370006 0xa84460401d802e) (w 0x7c0a68154803f 0x10bc3d0862c803f 0x185c007801f0043 0x5c00e801f8002)))) (q (q (q (w 0x3c0a74015802a 0x46008804a802f 0x5421f80cb000d 0x1f40b284ee803b) (w 0x17fc31a83090782 0x430b80170542 0x18ac33b81230266 0x5400780090006)) (q (w 0x7b42468418802f 0x5433a84150cfe 0x18d4184853d06fa 0x1c4439487870aba) (w 0xd9c35683a10af2 0x24315804f0246 0x9e0018017001e 0x1fc0298011080d))) (q (q (w 0x17ec16584150782 0x1ca41e586030bfa 0x3c00180270e22 0x4600b80090246) (w 0x2400680030a91 0x2600a80110266 0x178c165849d0d45 0x3600786230c72)) (q (w 0xd3c1ce859f0831 0xa14184844b00a6 0x18e431a875b0596 0x4c31986230c56) (w 0x16ac2a08007001e 0xe842c4857906a6 0xbf2008c0090006 0x124c0cd81f3075e)))))) (q (q (q (q (w 0x127423382cb0642 0x6bc22f833f00fe 0x18ac31c86350eb6 0x16ac2d0800f0c46) (w 0xe842c4857906a6 0x44001837f0b36 0x3c42cb800a8023 0x24001800700ca)) (q (w 0x6c012400b8022 0xd2c03a4011819a 0x364352801b000a 0x3400480110006) (w 0x3600480070022 0x34311829f0ba1 0x29a005c00b001e 0x3c010400d81b2))) (q (q (w 0x240008617029a 0x4421740178016 0x430b800902aa 0x600b800f0016) (w 0x2e0048023000d 0x1be42e880450031 0x3c311862b000a 0x2400380030eba)) (q (w 0x1d6c20e40058016 0x7b413980d102ca 0xe8421d84d30af2 0x18d431982c90612) (w 0x4c311862b0bde 0x1c001800f003e 0x740048001000a 0x93406d400b8002)))) (q (q (q (w 0x5422684c101aa 0x1c073800c8023 0x36001800b0012 0x4e31a875b1149) (w 0x9bc05684b30c69 0x594009401784e6 0x441f0862b002e 0x18cc2dd84d304e6)) (q (w 0xe842bc800f001a 0x2c00380930006 0x2400f8001000a 0xec43f40058002) (w 0x36435686790056 0xd9c0b286a503f2 0xc29087f90a92 0x14000843f0016))) (w 0x380150012 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h29 h31 h48 h55 h57 h59 h61 h62 h67 h80 h95 h97 h109 h111 h112 h125 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have u53 := (R (R (R Z4136 u48 48) u112 112) u117 117)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2394387 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1200,(R u125 (R u109 Z2322 109) 125),(R (R Z3972 u48 48) u112 112)⟩,⟨Z406,Z1404,Z2901,Z406⟩,⟨(R u29 Z621 29),(R u98 Z1736 98),Z3462,(R u29 Z621 29)⟩,⟨(R (R Z967 u67 67) u81 81),Z2017,Z3800,(R (R Z967 u67 67) u81 81)⟩⟩,⟨⟨(R u65 Z232 65),Z1226,(R (R (R Z2641 u113 113) u119 119) u123 123),Z4068⟩,⟨Z497,Z1430,(R u62 (R u57 Z2972 57) 62),Z497⟩,⟨(R Z719 u80 80),(R u34 Z1802 34),Z3543,(R Z719 u80 80)⟩,⟨(R u82 Z1011 82),(R (R Z2086 u33 33) u45 45),Z3858,(R u82 Z1011 82)⟩⟩,⟨⟨Z308,(R u18 Z1297 18),Z2679,Z308⟩,⟨Z530,(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R Z3120 u123 123) u128 128),Z530⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u53 Z1868 53),Z3614,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1109 82),(R u98 Z2161 98),Z3886,(R u82 Z1109 82)⟩⟩,⟨⟨Z342,(R (R Z1363 u31 31) u59 59),Z2753,Z342⟩,⟨Z565,Z1620,Z3317,Z565⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),Z3706,(R u82 Z910 82)⟩,⟨Z1161,Z2223,Z3929,Z1161⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1211,(R (R Z2351 u45 45) u48 48),Z4019⟩,⟨(R u1 Z426 1),Z1412,(R (R Z2909 u119 119) u128 128),(R u1 Z426 1)⟩,⟨Z645,Z1763,Z3467,Z645⟩,⟨(R u18 Z974 18),Z2041,Z3806,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1234,Z2647,Z4077⟩,⟨(R Z506 u66 66),Z1437,(R (R (R Z3012 u114 114) u121 121) u126 126),(R Z506 u66 66)⟩,⟨Z724,(R u98 Z1827 98),Z3574,Z724⟩,⟨(R u29 Z1025 29),(R u109 Z2103 109),Z3868,(R u29 Z1025 29)⟩⟩,⟨⟨Z315,(R u82 Z1316 82),Z2683,Z315⟩,⟨Z541,(R u29 Z1503 29),(R u62 Z3195 62),Z541⟩,⟨Z779,(R u109 Z1893 109),Z3632,Z779⟩,⟨(R u82 Z1119 82),(R Z2191 u59 59),Z3900,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z351 u67 67),Z1381,(R u62 (R u53 Z2762 53) 62),(R Z351 u67 67)⟩,⟨Z594,(R Z1629 u31 31),Z3327,Z594⟩,⟨Z924,(R Z1983 u55 55),Z3745,Z924⟩,⟨(R (R Z1180 u95 95) u119 119),Z2252,Z3940,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1215,(R u63 Z2401 63),Z4035⟩,⟨(R u65 Z449 65),Z1420,(R u57 Z2921 57),(R u65 Z449 65)⟩,⟨(R u109 Z653 109),Z1778,Z3495,(R u109 Z653 109)⟩,⟨(R u82 Z997 82),Z2053,Z3829,(R u82 Z997 82)⟩⟩,⟨⟨Z282,(R u29 Z1247 29),Z2655,Z4112⟩,⟨Z517,Z1444,(R Z3092 u59 59),Z517⟩,⟨Z735,(R u98 Z1837 98),Z3582,Z735⟩,⟨(R u53 (R u29 Z1043 29) 53),(R u34 Z2125 34),Z3877,(R u53 (R u29 Z1043 29) 53)⟩⟩,⟨⟨Z328,(R u82 Z1328 82),(R Z2697 u114 114),Z328⟩,⟨Z548,(R u62 (R u29 Z1510 29) 62),(R u63 Z3235 63),Z548⟩,⟨Z785,(R u34 Z1911 34),Z3651,Z785⟩,⟨Z1135,Z2198,(R (R Z3909 u48 48) u112 112),Z1135⟩⟩,⟨⟨Z380,(R (R Z1393 u95 95) u123 123),(R (R (R Z2804 u114 114) u117 117) u126 126),Z380⟩,⟨Z607,(R (R Z1654 u95 95) u128 128),Z3335,Z607⟩,⟨Z937,Z1997,Z3763,Z937⟩,⟨Z1185,Z2259,Z3955,Z1185⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1222,(R (R Z2615 u55 55) u59 59),Z4044⟩,⟨Z459,Z1425,(R (R (R u57 Z2938 57) u59 59) u61 61),Z459⟩,⟨Z703,(R (R Z1795 u67 67) u97 97),Z3536,Z703⟩,⟨(R u82 Z1007 82),(R Z2063 u112 112),Z3835,(R u82 Z1007 82)⟩⟩,⟨⟨(R Z299 u66 66),(R (R (R Z1286 u81 81) u93 93) u121 121),(R Z2670 u50 50),(R (R Z4139 u48 48) u112 112)⟩,⟨Z524,(R u29 Z1464 29),Z3112,Z524⟩,⟨(R Z749 u31 31),(R u98 Z1841 98),Z3594,(R Z749 u31 31)⟩,⟨Z1076,(R u98 Z2152 98),Z3882,Z1076⟩⟩,⟨⟨Z335,(R u82 Z1334 82),(R (R (R u53 Z2721 53) u55 55) u61 61),Z335⟩,⟨Z557,(R (R Z1548 u93 93) u126 126),(R u63 (R u62 Z3268 62) 63),Z557⟩,⟨Z794,(R u98 Z1937 98),Z3680,Z794⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2217 u111 111) u123 123),Z3918,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R Z400 u80 80),Z1399,(R Z2880 u55 55),(R Z400 u80 80)⟩,⟨Z615,(R u34 Z1719 34),Z3395,Z615⟩,⟨Z952,(R (R Z2009 u111 111) u119 119),Z3789,Z952⟩,⟨Z1190,(R Z2275 u112 112),Z3964,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1202,(R (R u109 Z2324 109) u111 111),Z3975⟩,⟨(R u1 Z417 1),Z1406,Z2904,(R u1 Z417 1)⟩,⟨(R u29 Z630 29),(R u98 Z1739 98),Z3463,(R u29 Z630 29)⟩,⟨(R (R Z969 u67 67) u81 81),Z2021,Z3801,(R (R Z969 u67 67) u81 81)⟩⟩,⟨⟨(R u65 Z233 65),Z1227,(R (R (R Z2642 u113 113) u119 119) u123 123),(R (R Z4070 u48 48) u112 112)⟩,⟨Z498,Z1432,(R u62 Z2977 62),Z498⟩,⟨(R Z720 u80 80),(R u34 Z1811 34),Z3546,(R Z720 u80 80)⟩,⟨(R u82 Z1012 82),(R u109 Z2091 109),Z3860,(R u82 Z1012 82)⟩⟩,⟨⟨Z309,(R u18 Z1299 18),Z2680,Z309⟩,⟨Z531,Z1500,(R Z3121 u123 123),Z531⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R (R Z1874 u33 33) u45 45),Z3616,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1113 82),Z2166,Z3895,(R u82 Z1113 82)⟩⟩,⟨⟨Z346,(R (R Z1364 u31 31) u59 59),(R u62 (R u53 Z2755 53) 62),Z346⟩,⟨Z571,Z1623,Z3318,Z571⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1955,Z3719,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1176 u95 95),Z2226,(R (R Z3931 u48 48) u112 112),(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1212,(R u109 Z2362 109),(R (R Z4025 u48 48) u112 112)⟩,⟨(R u65 Z443 65),Z1413,(R (R Z2910 u119 119) u128 128),(R u65 Z443 65)⟩,⟨Z646,(R Z1768 u33 33),Z3488,Z646⟩,⟨(R u18 Z981 18),Z2043,Z3809,(R u18 Z981 18)⟩⟩,⟨⟨Z244,Z1235,Z2652,(R (R Z4105 u48 48) u112 112)⟩,⟨(R Z510 u66 66),Z1438,(R (R (R Z3016 u114 114) u121 121) u126 126),(R Z510 u66 66)⟩,⟨Z725,(R u98 Z1828 98),Z3575,Z725⟩,⟨(R u53 (R u29 Z1032 29) 53),(R (R Z2114 u97 97) u121 121),Z3873,(R u53 (R u29 Z1032 29) 53)⟩⟩,⟨⟨Z317,(R u82 Z1319 82),Z2690,Z317⟩,⟨Z542,(R u62 (R u29 Z1504 29) 62),(R u62 (R Z3199 u61 61) 62),Z542⟩,⟨Z780,(R (R Z1901 u97 97) u117 117),Z3635,Z780⟩,⟨(R u82 Z1120 82),(R Z2193 u59 59),Z3901,(R u82 Z1120 82)⟩⟩,⟨⟨Z362,(R (R Z1389 u95 95) u123 123),(R u62 Z2767 62),Z362⟩,⟨Z595,(R Z1630 u31 31),Z3328,Z595⟩,⟨Z934,(R Z1984 u55 55),Z3747,Z934⟩,⟨(R (R Z1181 u95 95) u119 119),Z2253,Z3944,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1216,(R u63 Z2402 63),Z4038⟩,⟨(R u65 Z450 65),Z1421,(R (R (R u57 Z2933 57) u59 59) u61 61),(R u65 Z450 65)⟩,⟨(R u109 Z657 109),Z1780,Z3496,(R u109 Z657 109)⟩,⟨(R u82 Z998 82),Z2056,Z3830,(R u82 Z998 82)⟩⟩,⟨⟨Z287,(R u57 (R u29 Z1248 29) 57),Z2656,(R (R Z4115 u48 48) u112 112)⟩,⟨Z518,(R u29 Z1452 29),(R Z3093 u59 59),Z518⟩,⟨(R Z745 u31 31),(R u98 Z1838 98),Z3589,(R Z745 u31 31)⟩,⟨Z1052,(R u34 Z2134 34),Z3879,Z1052⟩⟩,⟨⟨Z329,(R u82 Z1329 82),(R Z2699 u114 114),Z329⟩,⟨Z550,(R u62 Z1513 62),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z550⟩,⟨Z788,(R u34 Z1916 34),Z3661,Z788⟩,⟨Z1141,Z2200,Z3912,Z1141⟩⟩,⟨⟨Z391,Z1394,Z2859,Z391⟩,⟨(R Z612 u80 80),(R (R (R Z1655 u80 80) u95 95) u128 128),Z3337,(R Z612 u80 80)⟩,⟨(R Z940 u17 17),(R (R Z2005 u111 111) u119 119),Z3784,(R Z940 u17 17)⟩,⟨Z1187,Z2265,Z3957,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z1223,(R (R Z2616 u55 55) u59 59),Z4046⟩,⟨Z486,Z1426,Z2965,Z486⟩,⟨Z714,(R (R Z1796 u67 67) u97 97),Z3538,Z714⟩,⟨(R u82 Z1008 82),Z2064,Z3837,(R u82 Z1008 82)⟩⟩,⟨⟨Z300,(R (R (R Z1287 u81 81) u93 93) u121 121),(R Z2671 u50 50),Z4154⟩,⟨Z525,(R (R (R u29 Z1469 29) u31 31) u61 61),Z3117,Z525⟩,⟨(R Z750 u31 31),Z1850,Z3595,(R Z750 u31 31)⟩,⟨(R u18 Z1081 18),(R u98 Z2154 98),Z3883,(R u18 Z1081 18)⟩⟩,⟨⟨Z336,Z1337,(R (R (R u53 Z2722 53) u55 55) u61 61),Z336⟩,⟨(R Z559 u67 67),(R (R Z1551 u93 93) u126 126),(R u63 Z3269 63),(R Z559 u67 67)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1942 98),Z3684,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2219 u111 111) u123 123),Z3919,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R Z401 u80 80),Z1400,(R Z2881 u55 55),(R Z401 u80 80)⟩,⟨(R Z616 u80 80),(R u34 Z1720 34),Z3446,(R Z616 u80 80)⟩,⟨Z961,(R (R Z2010 u111 111) u119 119),Z3792,Z961⟩,⟨Z1191,(R u125 (R u109 Z2308 109) 125),Z3966,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z1205,Z2329,Z3977⟩,⟨(R u1 Z420 1),Z1407,(R (R Z2906 u119 119) u128 128),(R u1 Z420 1)⟩,⟨(R u29 Z632 29),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3464,(R u29 Z632 29)⟩,⟨(R u18 Z971 18),Z2027,Z3803,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1228,(R (R Z2645 u119 119) u123 123),Z4073⟩,⟨Z501,Z1433,(R u62 Z2978 62),Z501⟩,⟨(R Z721 u80 80),(R u34 Z1813 34),Z3566,(R Z721 u80 80)⟩,⟨Z1021,Z2094,Z3861,Z1021⟩⟩,⟨⟨Z310,(R u18 Z1303 18),Z2681,Z310⟩,⟨Z532,(R u29 Z1501 29),(R (R Z3122 u123 123) u128 128),Z532⟩,⟨(R (R Z776 u95 95) u111 111),(R u109 Z1880 109),Z3619,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1114 82),Z2170,Z3896,(R u82 Z1114 82)⟩⟩,⟨⟨(R Z347 u67 67),(R (R Z1366 u31 31) u59 59),(R u53 Z2756 53),(R Z347 u67 67)⟩,⟨Z573,Z1624,Z3323,Z573⟩,⟨Z917,Z1958,Z3722,Z917⟩,⟨(R (R Z1177 u95 95) u119 119),Z2231,Z3936,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z185,Z1213,(R u109 Z2364 109),Z4030⟩,⟨(R u65 Z446 65),Z1415,(R Z2911 u128 128),(R u65 Z446 65)⟩,⟨(R u109 Z648 109),(R Z1769 u33 33),Z3489,(R u109 Z648 109)⟩,⟨(R u18 Z983 18),Z2044,Z3823,(R u18 Z983 18)⟩⟩,⟨⟨Z275,(R u29 Z1236 29),Z2653,Z4108⟩,⟨Z512,Z1439,Z3071,Z512⟩,⟨Z726,(R u98 Z1829 98),Z3577,Z726⟩,⟨(R u29 Z1037 29),Z2117,Z3874,(R u29 Z1037 29)⟩⟩,⟨⟨Z318,(R u82 Z1323 82),Z2691,Z318⟩,⟨Z544,(R u62 (R u29 Z1507 29) 62),(R u62 (R Z3200 u61 61) 62),Z544⟩,⟨Z782,Z1905,Z3639,Z782⟩,⟨Z1129,(R Z2195 u59 59),Z3903,Z1129⟩⟩,⟨⟨Z373,(R (R Z1390 u95 95) u123 123),(R u62 Z2768 62),Z373⟩,⟨Z599,(R Z1631 u31 31),Z3331,Z599⟩,⟨Z935,Z1985,Z3749,Z935⟩,⟨Z1182,Z2257,Z3946,Z1182⟩⟩⟩,⟨⟨⟨Z194,Z1217,(R u57 (R u53 Z2499 53) 57),Z4039⟩,⟨(R u65 Z452 65),Z1423,(R (R (R u57 Z2934 57) u59 59) u61 61),(R u65 Z452 65)⟩,⟨(R u109 Z659 109),Z1789,Z3498,(R u109 Z659 109)⟩,⟨(R u82 Z999 82),(R Z2061 u112 112),Z3832,(R u82 Z999 82)⟩⟩,⟨⟨Z288,(R u57 (R u29 Z1254 29) 57),Z2664,(R (R Z4135 u48 48) u112 112)⟩,⟨Z519,(R u29 Z1453 29),(R Z3094 u59 59),Z519⟩,⟨(R Z747 u31 31),(R u98 Z1839 98),Z3591,(R Z747 u31 31)⟩,⟨(R (R (R Z1071 u81 81) u93 93) u117 117),(R u98 Z2145 98),Z3880,(R (R (R Z1071 u81 81) u93 93) u117 117)⟩⟩,⟨⟨Z330,(R u82 Z1331 82),(R u53 Z2710 53),Z330⟩,⟨Z551,Z1538,(R u63 (R u62 Z3265 62) 63),Z551⟩,⟨Z789,(R u34 Z1922 34),Z3665,Z789⟩,⟨(R (R Z1151 u31 31) u55 55),Z2205,Z3914,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z395,Z1395,Z2872,Z395⟩,⟨(R Z613 u80 80),(R (R (R Z1656 u80 80) u95 95) u128 128),Z3339,(R Z613 u80 80)⟩,⟨Z948,(R Z2006 u111 111),Z3786,Z948⟩,⟨Z1188,Z2269,Z3959,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z1224,(R (R Z2620 u55 55) u59 59),Z4048⟩,⟨Z489,Z1427,(R u62 (R u57 Z2966 57) 62),Z489⟩,⟨Z716,Z1799,Z3539,Z716⟩,⟨(R u82 Z1009 82),(R u57 Z2067 57),Z3841,(R u82 Z1009 82)⟩⟩,⟨⟨Z302,Z1288,(R Z2673 u50 50),Z4156⟩,⟨Z528,(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R Z3118 u123 123) u128 128),Z528⟩,⟨(R (R Z772 u80 80) u111 111),Z1852,Z3596,(R (R Z772 u80 80) u111 111)⟩,⟨(R u82 Z1103 82),(R u98 Z2157 98),Z3884,(R u82 Z1103 82)⟩⟩,⟨⟨Z340,Z1341,(R (R (R u53 Z2724 53) u55 55) u61 61),Z340⟩,⟨(R Z560 u67 67),Z1606,(R u63 Z3271 63),(R Z560 u67 67)⟩,⟨(R u82 Z906 82),(R u98 Z1943 98),Z3686,(R u82 Z906 82)⟩,⟨Z1156,(R (R Z2221 u111 111) u123 123),Z3923,Z1156⟩⟩,⟨⟨(R Z403 u80 80),Z1401,(R Z2883 u55 55),(R Z403 u80 80)⟩,⟨(R Z617 u80 80),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3447,(R Z617 u80 80)⟩,⟨(R (R Z964 u67 67) u81 81),Z2011,Z3794,(R (R Z964 u67 67) u81 81)⟩,⟨Z1192,(R u125 (R u109 Z2310 109) 125),Z3969,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1210,(R u62 Z2348 62),Z3979⟩,⟨(R u1 Z424 1),Z1410,(R (R Z2907 u119 119) u128 128),(R u1 Z424 1)⟩,⟨(R Z640 u45 45),Z1746,Z3465,(R Z640 u45 45)⟩,⟨(R u18 Z972 18),Z2040,Z3805,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1231,(R (R (R Z2646 u113 113) u119 119) u123 123),Z4075⟩,⟨Z504,Z1436,Z3007,Z504⟩,⟨(R Z723 u80 80),(R u98 Z1826 98),Z3572,(R Z723 u80 80)⟩,⟨Z1023,(R u109 Z2097 109),Z3866,Z1023⟩⟩,⟨⟨Z314,Z1311,Z2682,Z314⟩,⟨Z539,(R u29 Z1502 29),(R Z3123 u128 128),Z539⟩,⟨Z778,(R u109 Z1887 109),Z3620,Z778⟩,⟨(R u82 Z1115 82),Z2181,Z3897,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z349 u67 67),(R (R Z1367 u31 31) u59 59),(R u53 Z2757 53),(R Z349 u67 67)⟩,⟨Z593,(R Z1628 u31 31),Z3325,Z593⟩,⟨Z922,(R Z1979 u55 55),Z3724,Z922⟩,⟨(R (R Z1179 u95 95) u119 119),Z2233,Z3938,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z187,Z1214,(R u63 Z2399 63),Z4032⟩,⟨(R u65 Z447 65),Z1418,(R u57 Z2920 57),(R u65 Z447 65)⟩,⟨(R u109 Z651 109),Z1777,Z3491,(R u109 Z651 109)⟩,⟨(R u18 Z985 18),Z2047,Z3826,(R u18 Z985 18)⟩⟩,⟨⟨Z281,(R u57 (R u29 Z1242 29) 57),Z2654,Z4110⟩,⟨Z513,Z1440,Z3086,Z513⟩,⟨Z729,(R u98 Z1836 98),Z3579,Z729⟩,⟨(R u53 (R u29 Z1038 29) 53),(R u34 Z2122 34),Z3875,(R u53 (R u29 Z1038 29) 53)⟩⟩,⟨⟨Z320,(R u82 Z1325 82),(R Z2696 u114 114),Z320⟩,⟨Z545,(R u62 (R u29 Z1509 29) 62),(R u62 (R Z3201 u61 61) 62),Z545⟩,⟨Z783,(R u34 Z1910 34),Z3641,Z783⟩,⟨Z1130,(R Z2196 u59 59),Z3906,Z1130⟩⟩,⟨⟨Z378,(R (R Z1392 u95 95) u123 123),Z2795,Z378⟩,⟨Z605,(R (R Z1653 u80 80) u95 95),Z3333,Z605⟩,⟨Z936,Z1991,Z3756,Z936⟩,⟨Z1184,Z2258,(R (R Z3952 u48 48) u112 112),Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1218,Z2594,(R (R Z4041 u48 48) u112 112)⟩,⟨Z455,Z1424,(R (R (R u57 Z2935 57) u59 59) u61 61),Z455⟩,⟨Z671,(R (R Z1794 u67 67) u97 97),Z3505,Z671⟩,⟨(R u82 Z1000 82),(R Z2062 u112 112),Z3833,(R u82 Z1000 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1264,Z2665,(R (R Z4137 u48 48) u112 112)⟩,⟨Z522,(R u29 Z1455 29),(R Z3096 u59 59),Z522⟩,⟨(R Z748 u31 31),(R u98 Z1840 98),Z3593,(R Z748 u31 31)⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),(R u98 Z2151 98),Z3881,(R (R (R Z1074 u81 81) u93 93) u117 117)⟩⟩,⟨⟨Z334,(R u82 Z1332 82),(R u53 Z2719 53),Z334⟩,⟨Z554,Z1540,(R u63 (R u62 Z3266 62) 63),Z554⟩,⟨Z791,(R u98 Z1932 98),Z3670,Z791⟩,⟨(R (R Z1153 u31 31) u55 55),Z2211,Z3916,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z398,Z1398,Z2878,Z398⟩,⟨(R Z614 u80 80),(R (R (R Z1657 u80 80) u95 95) u128 128),Z3341,(R Z614 u80 80)⟩,⟨Z950,(R (R Z2008 u111 111) u119 119),Z3787,Z950⟩,⟨Z1189,(R Z2271 u112 112),Z3963,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z1225,Z2630,Z4067⟩,⟨Z492,Z1429,(R u62 (R u57 Z2971 57) 62),Z492⟩,⟨(R Z718 u80 80),(R u34 Z1801 34),Z3540,(R Z718 u80 80)⟩,⟨(R u82 Z1010 82),(R u57 Z2080 57),Z3854,(R u82 Z1010 82)⟩⟩,⟨⟨Z305,(R u18 Z1290 18),Z2678,Z4163⟩,⟨Z529,(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R Z3119 u123 123) u128 128),Z529⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u53 Z1855 53),Z3613,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1107 82),(R u98 Z2160 98),Z3885,(R u82 Z1107 82)⟩⟩,⟨⟨Z341,Z1344,(R (R (R u53 Z2726 53) u55 55) u61 61),Z341⟩,⟨(R Z564 u67 67),Z1618,(R u63 Z3273 63),(R Z564 u67 67)⟩,⟨(R u82 Z907 82),(R u98 Z1944 98),Z3697,(R u82 Z907 82)⟩,⟨Z1158,(R (R Z2222 u111 111) u123 123),Z3925,Z1158⟩⟩,⟨⟨(R Z405 u80 80),Z1402,(R Z2884 u55 55),(R Z405 u80 80)⟩,⟨Z618,(R u98 Z1735 98),Z3460,Z618⟩,⟨(R (R Z966 u67 67) u81 81),Z2014,Z3799,(R (R Z966 u67 67) u81 81)⟩,⟨Z1197,(R u125 (R u109 Z2319 109) 125),Z3970,Z1197⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
