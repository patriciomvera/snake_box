import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2500260 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136353267253326) (lf 90119) (lf 90119)) (lf 1053937981793255562) (lf 14832804051) (lf 3162371)) (node (lf 113809185431687) (lf 30239992635415) (lf 68725718556701) (lf 3359055)) (node (lf 48930482233367) (lf 614467) (lf 132506789404873) (lf 3539325)) (node (lf 10805780625) (lf 14027432139) (lf 132506990543024) (lf 13825064995))) (node (node (node (lf 9597689991) (lf 16644874360) (lf 9597689991) (lf 9597689991)) (lf 97318524510351) (lf 122610110882003) (lf 3424537)) (node (lf 7674638256168252850312) (lf 1482905) (lf 14966988961) (lf 3277145)) (node (lf 221203) (lf 98530627489893313900199942) (lf 58830516477995) (lf 102264245534736)) (node (lf 1482921) (lf 1504245711217672206) (lf 139104933028021) (lf 16912769148))) (node (node (lf 2885804043) (lf 11879702673) (lf 66526426882073) (lf 3309867)) (node (lf 15944596496403) (lf 138001394393259) (lf 827491) (lf 3178857)) (node (lf 51131384569883) (lf 7047028807) (lf 1126029114627145898) (lf 10201096216)) (node (lf 127005338443943) (lf 62127843385361) (lf 16980599019) (lf 117659958689846))) (node (node (lf 85771571798154) (lf 102816619602099) (lf 16711884953) (lf 3473723)) (node (lf 5838675991) (lf 12685107357) (lf 127558852821190) (lf 3359091)) (node (lf 1288047087359016974) (lf 7181279307) (lf 1135039063399366860) (lf 113260167282716)) (node (lf 1384585) (lf 8855378520966094717072) (lf 139105067049149) (lf 136351925076026)))) (node (node (node (node (lf 1138823) (lf 126458199326806) (lf 1138823) (lf 1138823)) (lf 7315267629) (lf 14564368533) (lf 3260675)) (node (lf 783705509597364358) (lf 1396146124410372118) (lf 16980353229) (lf 3490127)) (node (lf 10330573015638421454856) (lf 1679561) (lf 136905372803273) (lf 3441023)) (node (lf 1335331) (lf 15906513101) (lf 6644457523) (lf 1876003))) (node (node (node (lf 13355835527) (lf 131956831289446) (lf 13355835527) (lf 13355835527)) (lf 96768768688294) (lf 118211661586583) (lf 3408159)) (node (lf 3422740499) (lf 2039977) (lf 14564335777) (lf 3473755)) (node (lf 3959644179) (lf 118211393167559) (lf 1630361895557480490) (lf 15369109520)) (node (lf 1368103) (lf 122609573945487) (lf 9298276040562678857908) (lf 113261375242286))) (node (node (lf 10403029131) (lf 16174686377) (lf 14564384981) (lf 3506479)) (node (lf 99516071190675) (lf 1126003273486450858) (lf 1876195) (lf 3441003)) (node (lf 85837127663781805736280084) (lf 99135754527527676485877768) (lf 68726792478797) (lf 15369175064)) (node (lf 6715398561535624495238) (lf 132505178595533) (lf 2072701) (lf 128655075131446))) (node (node (lf 1140973579) (lf 819754100241744018) (lf 6241738779) (lf 3350935)) (node (lf 5838659603) (lf 139100906021021) (lf 127008761233574) (lf 3277173)) (node (lf 157231907782670) (lf 129206509478091) (lf 62129454063665) (lf 126454307012636)) (node (lf 32438747504683) (lf 712787) (lf 1139548161054703836) (lf 1876035)))) (node (node (node (node (lf 1335435) (lf 138552827412566) (lf 1335435) (lf 1335435)) (lf 26941189349391) (lf 9003002018649834406036) (lf 3416479)) (node (lf 44533509398537) (lf 12282405017) (lf 1827031) (lf 3244369)) (node (lf 10805780617) (lf 1876173) (lf 9150666052579048063144) (lf 3277185)) (node (lf 811043) (lf 15906480269) (lf 203416228479026) (lf 15436374118))) (node (node (node (lf 13745036271623) (lf 136355146301546) (lf 13745036271623) (lf 13745036271623)) (lf 1450033) (lf 972895731106496662) (lf 3522847)) (node (lf 5570453523) (lf 33539064487963) (lf 122060287901856) (lf 3318163)) (node (lf 102265051635858) (lf 118211393151111) (lf 138004616011947) (lf 136349106503696)) (node (lf 56628540203047) (lf 936862535504150670) (lf 1693423836756607064) (lf 126455514972206))) (node (node (lf 13624270987) (lf 1466419) (lf 16711885015) (lf 3408183)) (node (lf 99516339658901) (lf 1548349) (lf 1892455) (lf 3178861)) (node (lf 8117414157133615939732) (lf 14564335817) (lf 110016824881924623227781164) (lf 136349643374616)) (node (lf 2751782921) (lf 16174948559) (lf 14020102025498824900700) (lf 12482797626))) (node (node (lf 5301739535) (lf 1482931) (lf 190221686226970) (lf 3227973)) (node (lf 118207768879251) (lf 139100905971869) (lf 62129454243881) (lf 3424633)) (node (lf 2214797329) (lf 128656686538890) (lf 13577380161132188794928) (lf 138548935098396)) (node (lf 58827026554891) (lf 14228807826) (lf 1139544861982818492) (lf 16643981379)))) (node (node (node (node (lf 2617368583) (lf 15705350250) (lf 2617368583) (lf 2617368583)) (lf 1360113478899417102) (lf 1540279456911474758) (lf 3547567)) (node (lf 97317584773263) (lf 2039991) (lf 14967087313) (lf 3424599)) (node (lf 3959660571) (lf 47834058006599) (lf 1925227) (lf 9663963152)) (node (lf 1859747) (lf 43435743043599) (lf 8121131061) (lf 16107462768))) (node (node (node (lf 900812294115631238) (lf 138555109113976) (lf 900812294115631238) (lf 900812294115631238)) (lf 62125695688721) (lf 66526426882133) (lf 3326245)) (node (lf 12013756563) (lf 1414162721943142426) (lf 106993846205060452603936802) (lf 3408231)) (node (lf 33537319477275) (lf 1035945575462789254) (lf 1126029664987136202) (lf 10939990040)) (node (lf 88859811084653856798556166) (lf 1712209) (lf 16712114409) (lf 138550143057966))) (node (node (lf 15944059559947) (lf 3959873587) (lf 16711885013) (lf 3522871)) (node (lf 1677910035) (lf 68723570860077) (lf 1612345848116297766) (lf 3408241)) (node (lf 2214813719) (lf 15638012041) (lf 139104396091597) (lf 95667980976156)) (node (lf 1384615) (lf 14027432081) (lf 139105067245805) (lf 15369453626))) (node (node (lf 5301723143) (lf 1482901) (lf 6241820701) (lf 3211591)) (node (lf 819738705199775878) (lf 12685025441) (lf 66528037642281) (lf 3375485)) (node (lf 10805813401) (lf 7315497035) (lf 132507057660081) (lf 12215148598)) (node (lf 129205167055019) (lf 7852433491) (lf 8658067577) (lf 15369617486))))) (node (node (node (node (node (lf 286727) (lf 138552290541646) (lf 286727) (lf 286727)) (lf 1053944578863022218) (lf 16443416787) (lf 3187075)) (node (lf 113811198713999) (lf 170427993702438) (lf 12839492372788570325020) (lf 3408207)) (node (lf 48929945346057) (lf 680003) (lf 132506789404841) (lf 3359103)) (node (lf 10805780625) (lf 14832738507) (lf 132506722107568) (lf 13825761358))) (node (node (node (lf 13355786375) (lf 16912449637) (lf 13355786375) (lf 13355786375)) (lf 97318524477583) (lf 119311441748167) (lf 3522841)) (node (lf 7674638256168252833928) (lf 2039989) (lf 14832836817) (lf 3359067)) (node (lf 3959644171) (lf 98531217785703672605851654) (lf 1630362445917470794) (lf 113259361976336)) (node (lf 1876137) (lf 122609573945547) (lf 1135043461982748852) (lf 100067235512366))) (node (node (lf 5033287691) (lf 16174686383) (lf 66526426865689) (lf 3408175)) (node (lf 29139004497941) (lf 138001260109995) (lf 860261) (lf 3309929)) (node (lf 51131384602653) (lf 5973352521) (lf 1941613) (lf 113259898847256)) (node (lf 127005875314855) (lf 12396716465226540220488) (lf 16980598971) (lf 12214640694))) (node (node (lf 112159850864778) (lf 102816485367955) (lf 9150562459341049888920) (lf 3506491)) (node (lf 30238247673863) (lf 16980091067) (lf 127558852821158) (lf 3391859)) (node (lf 157232310468630) (lf 7181295691) (lf 1974385) (lf 117658213859356)) (node (lf 1908905) (lf 1728595) (lf 139104664527069) (lf 138550948364346)))) (node (node (node (node (lf 1204359) (lf 128657222615126) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 16443482325) (lf 3293443)) (node (lf 927820697673220230) (lf 12282290327) (lf 14832738461) (lf 3539279)) (node (lf 10805780631) (lf 1745097) (lf 136905372803241) (lf 3473791)) (node (lf 319523) (lf 14027432077) (lf 203417436569682) (lf 1335397))) (node (node (node (lf 11208417415) (lf 136354877866086) (lf 11208417415) (lf 11208417415)) (lf 96768768688270) (lf 999917878962176198) (lf 3440927)) (node (lf 5570224147) (lf 2039961) (lf 122060556402896) (lf 3490139)) (node (lf 102814874558611) (lf 127007486189767) (lf 138004616012003) (lf 126453501706256)) (node (lf 30239724216359) (lf 122609439695047) (lf 2039929) (lf 117659421818926))) (node (node (lf 11476770955) (lf 132503030800529) (lf 136903762043093) (lf 3522863)) (node (lf 99516339626131) (lf 1126003273486450842) (lf 1908965) (lf 3457387)) (node (lf 85837127663781805736280076) (lf 14027399367) (lf 68726792478765) (lf 126454038577176)) (node (lf 8486322024707362447522) (lf 114912858316945) (lf 70926889361469) (lf 131953610063926))) (node (node (lf 1140973575) (lf 1482805) (lf 5570650139) (lf 3547567)) (node (lf 3691175943) (lf 12685058205) (lf 1908841) (lf 3252619)) (node (lf 1318945) (lf 113813212455051) (lf 70926083956785) (lf 128653330300956)) (node (lf 58827026571307) (lf 5839151123) (lf 1139548161054703804) (lf 15435874371)))) (node (node (node (node (lf 1335443) (lf 15435874405) (lf 1335443) (lf 1335443)) (lf 26941189316623) (lf 1761367) (lf 3449251)) (node (lf 82209907429036952849072140) (lf 16711606453) (lf 1827023) (lf 3293521)) (node (lf 7969714099905612644488) (lf 1876181) (lf 8855486620552901755048) (lf 3309953)) (node (lf 1368227) (lf 8707854109071898132620) (lf 2007157) (lf 15704342563))) (node (node (node (lf 40133852274697) (lf 138554169589866) (lf 40133852274697) (lf 40133852274697)) (lf 26941189365777) (lf 999917878962077846) (lf 3178789)) (node (lf 10403111059) (lf 1414163272303001642) (lf 120960776274080) (lf 3514795)) (node (lf 102265051635850) (lf 127007486173319) (lf 138004481728715) (lf 138548129792016)) (node (lf 56628003266567) (lf 999913480378728590) (lf 1693419988130267224) (lf 128654538260526))) (node (node (lf 11476885643) (lf 32439284441139) (lf 14564384921) (lf 3424567)) (node (lf 117108525703317) (lf 33539064504349) (lf 57731273482311) (lf 3342701)) (node (lf 8117414157133615939724) (lf 15638077641) (lf 139104396091627) (lf 138548666662936)) (node (lf 7046766631) (lf 14027448465) (lf 14020102025498824900668) (lf 113262180548666))) (node (node (lf 43433863553039) (lf 12685058227) (lf 190221015138330) (lf 3260741)) (node (lf 118207768879239) (lf 1135011022429913244) (lf 66527500755017) (lf 3449251)) (node (lf 18143888220177) (lf 1679437) (lf 13577380161131920359472) (lf 11677319203)) (node (lf 90067113590792198824411146) (lf 14363025554) (lf 3129472) (lf 16912449603)))) (node (node (node (node (lf 4764852231) (lf 16107044965) (lf 4764852231) (lf 4764852231)) (lf 1360113478899384334) (lf 1540279456911474710) (lf 3383707)) (node (lf 114910844559501) (lf 12282306713) (lf 14967087265) (lf 3473751)) (node (lf 237595) (lf 56630687948871) (lf 59930565173323) (lf 10939924496)) (node (lf 10773348927599370633250) (lf 1504246261309063238) (lf 8389566549) (lf 16643981347))) (node (node (lf 900812294652502150) (lf 11879702697) (lf 48934106603545) (lf 3211559)) (node (lf 14161240211) (lf 103916399648923) (lf 126459139874978) (lf 3424615)) (node (lf 51129505521691) (lf 1646665) (lf 1126029664987136170) (lf 95667712540696)) (node (lf 88859811120682653817520134) (lf 44535523155985) (lf 16712114393) (lf 102266795671606))) (node (node (lf 24740957921293) (lf 3691405331) (lf 14564368537) (lf 3359035)) (node (lf 30238247673875) (lf 68723570860061) (lf 1612345848116068390) (lf 3457393)) (node (lf 2214813711) (lf 8560262142083443769480) (lf 1135039063399416036) (lf 100066027552796)) (node (lf 15637749927) (lf 16174948553) (lf 139105067245789) (lf 126456320278586))) (node (node (lf 5301985295) (lf 2007221) (lf 8389369933) (lf 3293511)) (node (lf 963853893275631750) (lf 1450145) (lf 108807456308923179341512744) (lf 3391869)) (node (lf 10805813393) (lf 6241787981) (lf 132506789224625) (lf 12482723875)) (node (lf 129205167022219) (lf 6241853525) (lf 8658067569) (lf 126457662455886))))) (node (node (node (node (node (lf 548871) (lf 14362124374) (lf 548871) (lf 548871)) (lf 3288703019) (lf 14832836821) (lf 3195139)) (node (lf 113811198697611) (lf 170427993702422) (lf 16980353237) (lf 3440975)) (node (lf 84628054144109948558278664) (lf 811075) (lf 136904835915977) (lf 3383707)) (node (lf 1319065) (lf 15906480331) (lf 1085497268139327664) (lf 14362001443))) (node (node (node (lf 10134610055) (lf 16913309820) (lf 10134610055) (lf 10134610055)) (lf 96218744414351) (lf 119311441748119) (lf 3391773)) (node (lf 1204243) (lf 16711590041) (lf 14832836769) (lf 3391835)) (node (lf 221195) (lf 98531217821732469624815622) (lf 1630362445917470762) (lf 117657408552976)) (node (lf 1876149) (lf 114912858300559) (lf 1117027413064843444) (lf 102266258800686))) (node (node (lf 2885902347) (lf 132503030849681) (lf 66526426767385) (lf 3440943)) (node (lf 46731190542357) (lf 138001260044443) (lf 893029) (lf 3342697)) (node (lf 85835946946058649289785356) (lf 7047094345) (lf 68727060930667) (lf 117657945423896)) (node (lf 127005875364007) (lf 12396716465226405969936) (lf 16846250171) (lf 15369420854))) (node (node (lf 112160656171146) (lf 102816619585683) (lf 6241804363) (lf 3522875)) (node (lf 47832447000599) (lf 103916399665309) (lf 1044962122311188646) (lf 3424627)) (node (lf 157232310468622) (lf 5302214667) (lf 70926084186217) (lf 10469810204)) (node (lf 15637749897) (lf 5839167571) (lf 139104664395965) (lf 13825065027)))) (node (node (node (node (lf 1335431) (lf 131955757547606) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 14832803989) (lf 3326211)) (node (lf 1187857) (lf 100617260679318) (lf 16980353181) (lf 3178833)) (node (lf 10268893321) (lf 1876169) (lf 132506789159081) (lf 3506559)) (node (lf 352291) (lf 15906611405) (lf 203417436569650) (lf 1876131))) (node (node (node (lf 13355901063) (lf 138553901154406) (lf 13355901063) (lf 13355901063)) (lf 96768768655502) (lf 8191327264458147414166) (lf 3473695)) (node (lf 3422773267) (lf 1116992775226982552) (lf 122060556402848) (lf 3539291)) (node (lf 102814874558603) (lf 127008023060679) (lf 130307900334283) (lf 128652524994576)) (node (lf 56628540153895) (lf 113813078204559) (lf 13872528070710125199448) (lf 11677769774))) (node (node (lf 10403045515) (lf 16174686353) (lf 119311441764505) (lf 3277107)) (node (lf 117108525670547) (lf 1126003273486385306) (lf 1941733) (lf 3506539)) (node (lf 6936696433977169445004) (lf 14564270279) (lf 68727060930637) (lf 128653061865496)) (node (lf 8486285992611741450374) (lf 14027448521) (lf 68727329366109) (lf 136351656640566))) (node (node (lf 43431850270727) (lf 4094074931) (lf 190221686292554) (lf 3178821)) (node (lf 5838659591) (lf 16980091061) (lf 66528037642343) (lf 3375481)) (node (lf 2214830105) (lf 113263389532298) (lf 13577380161132188991568) (lf 131951865233436)) (node (lf 32438747488267) (lf 679955) (lf 1139548161054572732) (lf 15704342595)))) (node (node (node (node (lf 89070240874630) (lf 15436914790) (lf 89070240874630) (lf 89070240874630)) (lf 25841409253391) (lf 48934106587207) (lf 3482023)) (node (lf 82209907429036952849072136) (lf 1499305) (lf 14967038159) (lf 3359063)) (node (lf 1269787) (lf 125358554317000) (lf 9150634525732254580904) (lf 83572547584016)) (node (lf 1400995) (lf 1695823) (lf 8389599349) (lf 15704809578))) (node (node (node (lf 110511187435657) (lf 136355548954736) (lf 110511187435657) (lf 110511187435657)) (lf 62125695688749) (lf 999917328870719638) (lf 3227941)) (node (lf 12013723795) (lf 1414163272303001626) (lf 1859683) (lf 3309923)) (node (lf 102264984453258) (lf 963883583378350214) (lf 138004481728683) (lf 85772107743256)) (node (lf 56628540137479) (lf 999913480378695822) (lf 1693423836756508760) (lf 131953073193006))) (node (node (lf 13624369291) (lf 3691421747) (lf 136903762043081) (lf 3473719)) (node (lf 954862087519248530) (lf 68723570860085) (lf 57731273482279) (lf 3285391)) (node (lf 8117414155484147122316) (lf 14027399305) (lf 132507057873101) (lf 10469269532)) (node (lf 7046832169) (lf 132505178595473) (lf 14020102025498824769596) (lf 117660227125306))) (node (node (lf 3154239499) (lf 16443154611) (lf 1810525) (lf 3293509)) (node (lf 118209782145171) (lf 1548465) (lf 66527500754985) (lf 3187075)) (node (lf 88521223381137) (lf 5436448843) (lf 132507057856721) (lf 11678277678)) (node (lf 90068884532266470469812234) (lf 1744981) (lf 2056415) (lf 117661569302606)))) (node (node (node (node (lf 4764917767) (lf 16108003440) (lf 4764917767) (lf 4764917767)) (lf 1360112928808026126) (lf 1540279456911376406) (lf 3522833)) (node (lf 6493974569610265067656) (lf 16711606441) (lf 14967054545) (lf 3490135)) (node (lf 3959660571) (lf 47834057990151) (lf 59930565173291) (lf 95667175669776)) (node (lf 1384611) (lf 1504246261309063182) (lf 112434676557187076642734132) (lf 16644333688))) (node (node (lf 1138699) (lf 97318524493969) (lf 66526426882121) (lf 3309863)) (node (lf 14161436819) (lf 138001394393267) (lf 128658163130530) (lf 3457383)) (node (lf 33537051025421) (lf 5436416071) (lf 1062978719843958954) (lf 100065759117336)) (node (lf 100617059377319) (lf 44535523123217) (lf 16712016089) (lf 12214362166))) (node (node (lf 86321394720907) (lf 3959840787) (lf 16711885001) (lf 3391803)) (node (lf 1677910023) (lf 11658900734477227950124) (lf 1612345298024710182) (lf 3482023)) (node (lf 2214780943) (lf 1663051) (lf 1080994218402152652) (lf 102265050841116)) (node (lf 1450153) (lf 14027399313) (lf 139105067180253) (lf 128655343566906))) (node (node (lf 96216999387275) (lf 16443220149) (lf 6241755165) (lf 3342663)) (node (lf 963870385950048390) (lf 12617908384) (lf 108807751488355205353373736) (lf 3416479)) (node (lf 10805813393) (lf 7315529805) (lf 132506990739664) (lf 12483584058)) (node (lf 837765199679471754) (lf 7852499029) (lf 8658034801) (lf 128656685744206))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15369683030) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315234859) (lf 16443449557) (lf 3227907)) (node (lf 113811198697607) (lf 170427993604118) (lf 14832803997) (lf 3457359)) (node (lf 10330573015638421454868) (lf 11953940565911115726914) (lf 136904835915945) (lf 3408255)) (node (lf 1319057) (lf 14832771277) (lf 7852417075) (lf 14362632278))) (node (node (node (lf 11208351879) (lf 128658296356966) (lf 11208351879) (lf 11208351879)) (lf 792729753094504590) (lf 119311441649815) (lf 3522845)) (node (lf 1812127763) (lf 1384601) (lf 14832771233) (lf 3440987)) (node (lf 483355) (lf 98531217821735768159698950) (lf 1630362445917274154) (lf 9664503824)) (node (lf 125356406538402) (lf 114912858267791) (lf 1135041811574325428) (lf 11677491246))) (node (node (lf 5033385995) (lf 11879653521) (lf 12691900403601495457864) (lf 3457327)) (node (lf 86321931657363) (lf 846779546229620890) (lf 958565) (lf 3391851)) (node (lf 85837127537679366701088780) (lf 7047159881) (lf 62129722712141) (lf 10201374744)) (node (lf 127005338427527) (lf 14027448525) (lf 138555311341754) (lf 126456051843126))) (node (node (lf 1171471) (lf 837769598330101922) (lf 6241804315) (lf 3244349)) (node (lf 3691175955) (lf 139100906021045) (lf 127558852591782) (lf 3506547)) (node (lf 157232310435854) (lf 7181262859) (lf 70926084153393) (lf 15369207836)) (node (lf 1400875) (lf 696403) (lf 139104127525053) (lf 14362001475)))) (node (node (node (node (lf 1204363) (lf 136353804124246) (lf 1204363) (lf 1204363)) (lf 26941189349415) (lf 16443416725) (lf 3350935)) (node (lf 44531361882121) (lf 1499317) (lf 1135028616360984732) (lf 3211601)) (node (lf 14563877013) (lf 1745101) (lf 136904835670185) (lf 3539327)) (node (lf 417827) (lf 14832738445) (lf 203417436438578) (lf 15435874339))) (node (node (node (lf 13356032135) (lf 131957099724906) (lf 13356032135) (lf 13356032135)) (lf 96218677297294) (lf 999917878962176150) (lf 3490079)) (node (lf 5570256915) (lf 1531963) (lf 122060556337312) (lf 3244381)) (node (lf 85772310036618) (lf 127008023109831) (lf 130307900334251) (lf 131951059927056)) (node (lf 30239724199943) (lf 999913480378728646) (lf 1693423836756607080) (lf 15369355310))) (node (node (lf 11476787339) (lf 1080961229026295952) (lf 14564384969) (lf 3359031)) (node (lf 117110136283283) (lf 1126002723126591642) (lf 2007269) (lf 3539307)) (node (lf 8117288054694580748428) (lf 15638012103) (lf 68727060930605) (lf 131951596797976)) (node (lf 8486322021408760414342) (lf 132505178595529) (lf 68727329235005) (lf 138550679928886))) (node (node (lf 3154255887) (lf 7852171315) (lf 190221686292506) (lf 3195205)) (node (lf 5838921751) (lf 16980091037) (lf 62129454243913) (lf 3408249)) (node (lf 2214830097) (lf 128656552321162) (lf 13577380161132188991536) (lf 136349911810076)) (node (lf 58827831894059) (lf 118211795902611) (lf 1139548160517701820) (lf 16107044931)))) (node (node (node (node (lf 1543626759) (lf 15704342629) (lf 1543626759) (lf 1543626759)) (lf 1360113478899417126) (lf 47834326425623) (lf 3514795)) (node (lf 88520417992841) (lf 1499289) (lf 14967087321) (lf 3408215)) (node (lf 1946378251) (lf 1630279) (lf 9150666052578913616040) (lf 85771570872336)) (node (lf 1466531) (lf 44535523139655) (lf 8121131093) (lf 16107044899))) (node (node (node (lf 756688309946753158) (lf 138554572243056) (lf 756688309946753158) (lf 756688309946753158)) (lf 62125695688745) (lf 1777753) (lf 3309861)) (node (lf 14161207443) (lf 1414163272302936090) (lf 7181492323) (lf 3342691)) (node (lf 1286173) (lf 1035941177416278150) (lf 138004481532075) (lf 10200834072)) (node (lf 88858040197222780681601030) (lf 999912930287337614) (lf 136905641238745) (lf 136351119769646))) (node (node (lf 13624500363) (lf 32439284424723) (lf 136903762043033) (lf 3506487)) (node (lf 1237015) (lf 33539064438813) (lf 1612345848116297798) (lf 3375473)) (node (lf 8117414157133615890572) (lf 15638143177) (lf 139104127639757) (lf 10940022812)) (node (lf 11879653543) (lf 16174948557) (lf 14020102025498287898684) (lf 12483076154))) (node (node (lf 3154239495) (lf 1548469) (lf 8389369941) (lf 3342661)) (node (lf 118209782145159) (lf 1548449) (lf 66528037642313) (lf 3219847)) (node (lf 10805813401) (lf 6241755211) (lf 132507057856689) (lf 12214255651)) (node (lf 102816082649227) (lf 6241820755) (lf 2048222) (lf 13825253454)))) (node (node (node (node (lf 4765048839) (lf 16643981413) (lf 4765048839) (lf 4765048839)) (lf 97318524510375) (lf 1540278906820018198) (lf 3375385)) (node (lf 7674638256168252850316) (lf 16711606425) (lf 14967054497) (lf 3539287)) (node (lf 3959644179) (lf 56630151012359) (lf 59930564976683) (lf 100065222246416)) (node (lf 1482915) (lf 1504246261309030414) (lf 139104933028053) (lf 16912449571))) (node (node (lf 1812062219) (lf 132503030849705) (lf 48934106505241) (lf 3244331)) (node (lf 7748434236364146507923) (lf 103916399583387) (lf 1876069) (lf 3539303)) (node (lf 51129237069837) (lf 5973286983) (lf 1126029664986939562) (lf 102264782405656)) (node (lf 96218610196615) (lf 62127843434513) (lf 136905574121688) (lf 113261912113206))) (node (node (lf 112710479126669) (lf 92484965266054652776169490) (lf 14564270233) (lf 3440955)) (node (lf 3691192343) (lf 12685107381) (lf 128108608413863) (lf 3539313)) (node (lf 1812127759) (lf 5302231115) (lf 1135037413930598604) (lf 10469531676)) (node (lf 15637815465) (lf 16174948497) (lf 139105067180221) (lf 131953878499386))) (node (node (lf 96216999387271) (lf 1499191) (lf 8389369885) (lf 3424585)) (node (lf 48929945346069) (lf 581699) (lf 136905372803303) (lf 3441021)) (node (lf 1319069) (lf 7315628109) (lf 132506990739632) (lf 1335363)) (node (lf 1053944579064422562) (lf 14564368595) (lf 1729453183732744304) (lf 131955220676686))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xeca41dc3510629 0x86241ec3b70696 0x1bcc322483f80de 0x58a421c6bb1083) (w 0xf2c1d94845824e 0x212608a82ca908f 0x16b2378c6f30de1 0x49c3ed484b89da)) (q (w 0x186c38185f2909b 0x213e38287028c37 0x1af232dc7050cb5 0x214e26e88518c2a) (w 0x17cc427c84f0dd9 0x215e0ed851690ab 0x20ea42cc0250769 0x21761da885b8702))) (q (q (w 0x1c0e38187050dad 0x18c242fc5f30ae6 0x7e411748618c32 0x21960d8821690c7) (w 0x1c3a433c70d0be5 0x18c4434c5f30c32 0x191c36e862c8c63 0x21b6077884490d7)) (q (w 0xeda437c12702c9 0x7bc10c485d90ba 0xd3c26f851490e3 0x160c1c4857e90e7) (w 0x8dc27c856e90eb 0xd2c1a88432846f 0x21e6435816490ef 0x15f2424c2d11091)))) (q (q (q (w 0xf442be487b8aa6 0x216e1ff885a90fb 0x1f8a43fc1c509c5 0xa840d3488185c2) (w 0x220617788809107 0x107a442c3d10961 0x1e1c00a488787d2 0x222e36e86869113)) (q (w 0x17cc1cf888d8e16 0x22461558820911f 0x1a22449c3db0961 0x225632486898d66) (w 0x1a8a309c6130ca5 0x185c33146a38e0a 0x226637e865c912f 0x225c355489b8c52))) (q (q (w 0x227635186f8912f 0x5244fc7a10029 0x183c33b477d8efa 0xc52450c639060e) (w 0x12c42448485079a 0xcbc1d748a3895a 0x1c2638485f2914b 0xc5424483c7095d)) (q (w 0x124c451845f08b6 0x21a64348658914f 0x22a624484850629 0x191a441c2a71105) (w 0x3c09848ab8c2a 0xf1c18a41318266 0xc543c680148267 0x193e382864e8f1b))))) (q (q (q (q (w 0xa1c456c6170cad 0x133c2f448af8c5e 0x1bcc34c48b1899a 0x1074459c62b0d33) (w 0x1bb43828694916b 0x22de309862a8d2b 0x1c2a3bcc7790029 0x17cc32388b98dba)) (q (w 0x192a45ec21b1177 0x1a64342464b8c32 0x23060e2828c917f 0x18ba461c6fd0df5) (w 0x8ec0d346178c2e 0x201c3c387ab05be 0x229c3e748c58faa 0x220a463c7c50f7e))) (q (q (w 0x232617188250f42 0x1e8641287a1034d 0x1e1e4038787034d 0xb22465c66d060d) (w 0x17aa466c195032e 0x220c467c4cd099e 0x1e84441c5c3119a 0x18e2466c2a1054e)) (q (w 0x163a307c19b0c1e 0x17da31cc6110dc6 0x12442fb48d18b86 0x235617182ca91a7) (w 0x235e16580530591 0x236617185c30599 0x236e2e281f90a7d 0xad446ec8990ca1)))) (q (q (q (w 0x96415a48df8512 0x238e24985f691c3 0x22a2340c7050d01 0x1bf435248e587b6) (w 0x11bc474c69711cf 0x23b619783b491d7 0x11ba477c3290769 0xf4441b48f187d2)) (q (w 0x1fe445448f39006 0x18b247ac3d107b6 0x23e61cf88f79116 0x23ee40684ff1011) (w 0x194a34dc8510d35 0x17ec3a746539082 0x18b40b348418ea6 0x222323c6470c2a))) (q (q (w 0x23f61da83af00a2 0x12bc1d783830629 0x240645a816691ff 0x8ba47fc3c711fd) (w 0x13b426d4903838a 0x1dd63ba8014920b 0x8aa3c1c7830029 0x191c10d490783ee)) (q (w 0x11341f7842e9213 0x7360c981cc889b 0x16042bf83530a29 0x6f411d822c9217) (w 0x243608c8768837b 0x1acc386490f8fb6 0x59a317c62f0e1b 0xd5c2c149118c62)))))) (q (q (q (q (q (w 0x185436d491386a2 0x13341c485608db7 0x245e19983b4922b 0xdba48cc6f30dc9) (w 0x13c04e491b8702 0x1c14370491d8096 0x15fc1c4855e8dc3 0x1c160d181e30b06)) (q (w 0x72a48fc5950ba9 0x94416441cb83b2 0x9dc179492183ce 0x248e37685b485e7) (w 0xb2a492c4cd0abd 0x1bba493c27104ee 0x194c14149299186 0x194e329821c9257))) (q (q (w 0x18cc37ac6f50c01 0x7c4496c19b000e 0x1bf4371492f83d6 0x24c60f7821c8dc7) (w 0x18063018601000d 0x1ae2301c34b0671 0x230c36c49339132 0x24d62ca858e8db3)) (q (w 0x180e1db86030765 0x197449bc6fd0c85 0x24ee12c82849273 0x24f63f081ef0f6d) (w 0xae249fc3cf0629 0x1864332494184b2 0x19960d884dc8c33 0x12ee0cc84c90975)))) (q (q (q (w 0x195232dc65b0df1 0x1542a046158c2a 0x1442a0494380a6 0x154c29d4945809e) (w 0x25262c9858c928f 0x17b232ec65d1281 0xa0a4a0c59305a2 0x154c2f4494b91ba)) (q (w 0x253e12c8590929b 0xaca4a8c4070b49 0x1b74365495391ba 0x25560eb822a8d97) (w 0x149a30ac6150d79 0x1bf4363495783de 0x15724adc65112b3 0x1bcc364495d8af2))) (q (q (w 0x1b262c585230dca 0x1392372c5010af9 0x24dc363495f8352 0x24de11885828d8f) (w 0x17ba308c6110cb9 0x6c4495465d8816 0x25862ca88029257 0x17b24b1c3d10955)) (q (w 0x8c42b8496585c6 0x25a62a285d692cf 0x10bc19484490629 0xd3419b496b886a) (w 0x25be21a842f12db 0x25c622783290865 0x15c24b9c27b0be1 0x1bcc35d49758a8a))))) (q (q (q (q (w 0x25de19783b68d77 0x25e6015802f0869 0x10ca4bdc4050629 0x77c28a485b90b6) (w 0xc524bec57d0b02 0x113c18a497f880e 0xcc421a49818892 0x26161e885809307)) (q (w 0xa324c3c45d0629 0x2604219498984a2 0x263620083149317 0x263e2df827b0b4d) (w 0x26462ca84410b61 0xa1a4c9c251059d 0x10041f846158c2a 0x16fc0f18512932b))) (q (q (w 0x4ce1e68132932f 0x14e24ccc3d1075d 0x7640e6499b8b8a 0x1ce400a41cd851a) (w 0x267613b82fc8e73 0xc1c00386f50cd9 0x30401980310cdb 0x5cc0838109018a)) (q (w 0x94c12b892c820f 0x179413e85a88deb 0xb8c170848e8b53 0x10bc20084ac933f) (w 0x6760ce80149343 0x268e17e81dd0559 0x263a4d2c3db0629 0xfc24d3c5bf099e)))) (q (q (q (w 0x10d421989a987fe 0x12b24d6c0291357 0x118c4d7c4b1070e 0x66a4d8c309061e) (w 0xd4425648a19142 0x101c2f449b3895e 0x26de08e8762936b 0x1c7a4dcc1e30b7d)) (q (w 0x26f63d189bb80de 0x18a24dfc0e102c5 0x226c0b249c18dfa 0x61c1ec84ae9387) (w 0x17cc42785b0938b 0x1c1a4e3c595109f 0x17cc23689c991ce 0xd7c1b2866c9397))) (q (q (w 0xd4c1a584e6939b 0x26fc44d82b6939f 0x22dc0b349d18232 0xf824eac28513a7) (w 0xc2c25584ad02fa 0xe342af49d7861e 0x2766124857e8abf 0x26624edc5450a45)) (q (w 0x13fc2c149998926 0x27064e086a493bb 0x277e0938471108a 0xf961f583e50cd9) (w 0x278622f845b0629 0x26924c3c459130d 0x46c23849a587ae 0x157c2be49e386c6))))))) (q (q (q (q (q (q (w 0x9d413e82c893cb 0x27a608c816293cf 0x27ae38a816f0e69 0x28c04f80210075) (w 0x125419784348077 0x25564aa822e813f 0x27b61da802711f9 0x27be02a804d0765)) (q (w 0x18be2f9862f02c9 0x78401c49f180f6 0x22b6456869c93e7 0x22dc14249f5850a) (w 0x1ee24fcc16313ef 0x17f42fc87b50aa6 0x106c459816693f7 0x22d645a816293fb))) (q (q (w 0x1c3434e49ff81de 0x280620e870d8be6 0x1d62501c7070be5 0x1bf43834a0585d2) (w 0x1c1e2f986fb8df6 0x19dc1834a078ba2 0x17cc45c86bc8cef 0x1ed427684d70d7b)) (q (w 0x28260c288a69173 0x280234ec6b30d39 0x18643874a0b81de 0x283e2f982b9141b) (w 0x1c3c32cc66b0cb1 0x394508c5f3050a 0x10ac016842e9427 0xecc01483ae805b)))) (q (q (q (w 0xcc401283b6942b 0x1bec2e94a179306 0xb6c15a46fb8be6 0x286e1e88a149433) (w 0x10aa50ec6590511 0xce250fc02d066e 0x265a510c3af142a 0x11442554a2388a2)) (q (w 0x212e42a884a944b 0x12aa513c0ef02c5 0x17ca514c38d0712 0x13b426b47038e06) (w 0x28b634c841a9457 0x141c517c1d909c5 0x70e0e184e29463 0xcd2338c671060d))) (q (q (w 0x28ce27084e3005e 0x215e270885709d1 0xae251ac4ff0b7d 0xda45104a37824e) (w 0x28ee070873a9473 0xc1a51ec12708e1 0x74c27e46758cea 0x1e9251fc4d709ba)) (q (w 0x2816093811b140a 0x17ca355c6b30d55 0x3bc14246b3941a 0x290642587b4941b) (w 0x1ec245cc8b90f61 0x15c1b64a419482 0xad2521c53b0a72 0x28ac3da46b38d66))))) (q (q (q (q (w 0x17a43dc4a458f62 0x17cc4e4846e948f 0x12bc20284b09393 0x292e17082ca9493) (w 0x258a526c31b0735 0xcbc21549638926 0x294627f857c949f 0x1c72446c88d0be5)) (q (w 0x18a40b28071030e 0x46c23786a50dfa 0x592352c16b0eb2 0x295608d8a5380e2) (w 0x10cc3438317073d 0x244438580d70dba 0x592343c0710be6 0x1c7236ec07111f2))) (q (q (w 0x64c0e44a5780e2 0x169626785a48393 0x12f22d3c4cf0b4d 0x65c13444bd8332) (w 0x7f60ca81fc84d3 0x80a0ffc19503fd 0x6541004203832a 0x73e0c981ce8403)) (q (w 0x168a439c4cb10e5 0x65c13345a3899e 0x1576266855c84cf 0x144a288c4cb0a21) (w 0x132c28b45138996 0x158626685608a2f 0x14522adc4cd0ab5 0x125445245158996)))) (q (q (q (w 0x72e0c981ca914b 0x16a24a8c4cf12a1 0x124451245a98816 0x13ee26184fa944b) (w 0xc9a192c2ff0649 0x6340fa432785fe 0x13f626184fc83eb 0x97a2cec4c70b39)) (q (w 0x62c0db425f831e 0x15462628550836f 0x6ea0f9c18d03e5 0x62c0dc41bb8316) (w 0xc8e17f83228373 0x12e2190c2ff0641 0x3c422644b98322 0x260e24a8982889b))) (q (q (w 0x25724b8c49112e1 0x124c50d495d899a 0x8de2fe82369437 0x228a464c8c91199) (w 0x121c4eb48a38926 0x24be0c6892e919b 0xf924e6c3011399 0xc2447f43e58606)) (q (w 0x275e0b8884491ff 0x1a305c60b000d 0x1814003460d8c1a 0x181e30380068c0b) (w 0x66a003c609000d 0x18d40cd46098c66 0x66e31b819a8c67 0xc1a31ac66f060d)))))) (q (q (q (q (q (w 0x19fc1a443078ce6 0x18de38785f28693 0x17fa2f9c70b0be5 0x1c4c2ff466f8e22) (w 0x189637e86248bff 0xd22310c6f30c41 0x19ac30e43498de6 0x188e33586228c3b)) (q (w 0x1812313c66b0c4d 0x1bdc31a46058dee 0x181e37586068c6b 0x19c2319c6eb0c65) (w 0x1b54003466b8dd6 0xc1e36a8306800f 0x1a4a338c6b10cf5 0x1ac430546738d62))) (q (q (w 0x19d635886748c17 0x52306c6690c19 0x67c00a41938326 0x6660cc8014833f) (w 0x520c4c1890029 0x65c00a4195832a 0x19a63bf8014832f 0x5233dc78b0029)) (q (w 0x1e6400a467f8f22 0x1ac63ab80148d27 0x5236ac79d0029 0x1c6c00a46eb8f2a) (w 0x3600681a6802b 0x69a008c011034d 0xc1425c40138026 0x132425e41a78982)))) (q (q (q (w 0x12f60ed88728973 0x25722d4c4cf0b51 0xb8c44146f38712 0x1bf6248896a8def) (w 0x23fa385c16d13a1 0x1a6c26b470f8622 0x10f421c86748e23 0x12aa38dc4190e27)) (q (w 0x10dc2da47578706 0x1dfe18b83ae8b6b 0x11cc20f815f0741 0x17cc47386991116) (w 0x29323c5ca030e12 0x239c341479186c6 0xf443c887a88f2b 0x47450c47998772))) (q (q (w 0x186c37685ae8f3b 0x44006819690e7 0x23fe1c685809107 0x7324aec0530401) (w 0xb3a4b5c00b016e 0x212423749d18402 0x1be447388498baa 0x15c250cc61b1406)) (q (w 0x27040b24a4d8e06 0x106a52dc07114b3 0x289a34ac5b10d2a 0x15644be4a5d8236) (w 0x23de47b816494bf 0x1aac4f14a618742 0x1441b74a6390ce 0x299e1da83af14cb))))) (q (q (q (q (w 0x15f2094c12903e5 0x4a43004a69924a 0xdfc33a88cb0c82 0x10418e8319040e) (w 0x148c294846d08e6 0x1b2c355839d0736 0x1eb42f988671116 0x4a61b187730f4e)) (q (w 0x59c07680e90c19 0xc7418c866c94d7 0x29be27b88a094db 0xee41ef8a570739) (w 0x29c623f89e294af 0xf64539c17d095d 0x13c1004a758916 0x270e4e182b694ef))) (q (q (w 0x44009800d0ee9 0x1ebc15382a10eeb 0x23de47b839c94f3 0x23da53dca0500e2) (w 0x59253ec071077e 0x46c4df4a7f80ce 0x5fc39d87591503 0x29f2541c16b030a)) (q (w 0x11045164a8582e2 0x25642914a2d8c56 0x29362a28a4c950f 0x58a544c631137d) (w 0x1752545c8670c2e 0xfb44e64a8d8e0e 0x2a462a18a06951f 0xfa43cc879508d9)))) (q (q (q (w 0x1e661e887a906c6 0x106a44ec89d08dd 0x2a562378a9391d2 0x2a5e1f4844101c2) (w 0x290a54cc11b1391 0x162c2e884b50a86 0x1a9c35189190df2 0x39434a4a9b88de)) (q (w 0x2a661f48a988d2b 0x17dc2488a9d8f56 0xc54243875908ea 0x2a1c3414a9f8f5e) (w 0x12dc2a2879106c6 0x2a1e3d48a430f66 0x1dd2550c8d30f55 0x2a8e3d782a30552))) (q (q (w 0x46c4df89c108dd 0x2a960b581850e76 0x2a363d282db1519 0xb6c08e889d0ba9) (w 0x1ecc2e287a4954f 0x2aae2a28a069553 0x174416d85451551 0x1ed43838aa98baa)) (q (w 0x1d6423a87b70b2a 0x12143dc8a9f090e 0x1742556c7af062a 0x25f448c85430dfe) (w 0x1ecc25b87990b16 0xfa455387a50b8a 0x1ec43db85950f5e 0x2abe2af897c8f33)))))))) (q (q (q (q (q (q (q (w 0x2abc2e288450f49 0x5ac2e8870110c2 0x35c4be84b10a86 0x1eac50f86fd07a2) (w 0x100420284750f32 0x2a7c2fa84870eb2 0x12143dc87b70b2a 0x1bf655687af062a)) (q (w 0x11d41e88a630f51 0x162c28d85d08e03 0x1a8c37088c308da 0x146e2ca86ed0dde) (w 0x16b422081850e75 0x12c453484eb0a36 0x1e942e287b30e02 0x11d43d583e9154e))) (q (q (w 0x17d42438759080a 0x1ee43db8595153e 0x2ab43d78315090a 0x1a8e2ca8a8c8a37) (w 0x1ecc50188e714e1 0x293c3d486a30b8a 0x101423a86fd0a36 0x17d424387590802)) (q (w 0x12143dc87b7153e 0x272228dc7af062a 0x161c23746a3823a 0x239c370c5d50f3a) (w 0x186c50186f91132 0x1e94377c11d05b6 0x1c062c385d48dfb 0x163a28dcaa30a35)))) (q (q (q (w 0x2864371879984a2 0x49c3d28a199406 0xfa42fb84931536 0x15845214a638b2a) (w 0xc5c38d4a8d8976 0x12d40d388570d6a 0x219c371869d0b16 0x124c54684d11406)) (q (w 0x11ec3ac817f095a 0x1ee42ca8a6308fe 0x146c3d387ad0f5e 0x1c6e1f485190f6e) (w 0x542531c3e91391 0x46c2f68759081e 0x259a207c115140a 0xb8c2f782fd0a86))) (q (q (w 0x273421e841892cf 0x59407480ed0732 0x219c34e86171516 0x281650188e708e6) (w 0xad412c82970f45 0x5b439d89670f4a 0xc6420c49678286 0x120c357866b087a)) (q (w 0x11cc502896706be 0x1b5c44c88e70d3a 0x298c30d8a0310ce 0x1eb425983b9081e) (w 0xfa41fa87730f4e 0x22cc0b044838b92 0x1d6408d8a0482c3 0x120c0b586af82fe))))) (q (q (q (q (w 0x1c6c2fb84930f52 0xc541fa87730f5a 0x1ed43db851b0f5e 0x9644fc448387d2) (w 0x259e06b8a8a8e37 0x120c5504a8d885e 0x2a7e42b87b08907 0x4a43c584b7062e)) (q (w 0x1eac3d483e906c6 0x12cc24884930772 0x1ebc18a83f5095a 0x120c25c87b30a36) (w 0x120e06b84328253 0x1aba556c11b0eb1 0x124c3d587a907d2 0x4a40b585f70922))) (q (q (w 0xc541fa87730f5a 0x28b2094c7b70f5e 0x1cec1f48a8301c2 0x9c0c946af830a) (w 0x2abe34e841a945b 0x10dc558c0e110ce 0x1eac1f4845b0e76 0x1ebc18a8ab38892)) (q (w 0x38420d41298252 0x2ade18c89cc956b 0x164c2c54ab9863a 0x19d43614abb896a) (w 0x3840b889fc957b 0x29e439d4abf8882 0x1ea40388abf14f3 0xf7c38e83e912c6)))) (q (q (q (w 0x12b424887ab0966 0x2acc09487b70a36 0x290a094c7af062a 0x46c3174ac18aa6) (w 0x1d64562c0711587 0x2a863578aa0958f 0x2b1e0b5817f158d 0x4a2564c6af0f55)) (q (w 0x2a7a094c7b71542 0x2a7e3d783170636 0x295a550c4b70f61 0x295e529862d1116) (w 0x294a565c071157d 0x295c38e4acd8c62 0x5c44df4a5787be 0x1d6408d8a8c959f))) (q (q (w 0x1eac2fa816b02fe 0x2a362fa84ad0d5e 0x2b462fa86af0959 0x5ac0c386870e39) (w 0x17d425583b9095a 0x1edc0948ad10f56 0x2aa2343c7a90a36 0x22762ca847f113a)) (q (w 0xc5c1978aa11489 0x2a2c35d80d70866 0x1ee42e087b30e12 0x5fc3ac811b113a) (w 0x258c3da816b0bea 0xf8c56887ab0d0e 0x17d425687b7151a 0x294a094c1290a36)))))) (q (q (q (q (q (w 0x11fc553451b8232 0x227625a8a9e8d0f 0x1ebc18a8ab30251 0x153c2a688a08253) (w 0x223e18d888e948b 0x15b2094caa30251 0x2a362a187038e06 0x1dd2550c3e90f55)) (q (w 0x167c4dc85ed04ee 0x3844884aa78f5e 0x2ace27f8a329553 0x1b82568c3e3085d) (w 0x29e2370c47f023a 0x122c3ac811b152e 0x11ba53cc12908ea 0x291a54bc11b08fe))) (q (q (w 0xe7a523c5930b2a 0x2464344858b113a 0x1c4523870910ce 0xf641c483d70e3a) (w 0xfa453c84b30772 0x26bc2fa84910f56 0x22763db87a90252 0x25ae1f880bd12d5)) (q (w 0x2184523ca550e39 0x1d640b58637030e 0x29e613e85ee94ab 0x1cea52ac17f14a9) (w 0x5f40bc871d1596 0x1d6423f86a49597 0x239c23c846e8d4b 0x11e608d8a03140a)))) (q (q (q (w 0x1d62502c27d0b49 0x1ea223ccacb08f2 0xb2a44ec89d14aa 0x1a9a569c11504a2) (w 0x10dc4e34ad59232 0x13ac42a85ac95af 0x2b662ca85550afa 0x272a56dcad70f6d)) (q (w 0x2a7c20c4add86c6 0x156425c87090d32 0x17ba54fc1290aae 0x2a7a502c5e9140a) (w 0x12bc24887ab07d2 0x2a7e09484890712 0x215c3d884ed1245 0x186c344839b062e))) (q (q (w 0xf5c1b187b510ce 0x12bc3d984b90772 0x2a7c50285f50b82 0x12243db830f0f5e) (w 0x1ea456d87b90252 0x14e254fc89d086e 0x1ebc3ba4adb8706 0x1b4e30786d28eeb)) (q (w 0x28144dac4051369 0x2b86093847295bf 0x16ba571c595140d 0x15142e84ae589f2) (w 0x10ac05b83f095cf 0x17142fb4ae98866 0x2bb612682fc95d7 0x2bbe1a7834b0af9))))) (q (q (q (q (w 0x2bc62c083530afd 0x69a579c24d0b05 0x16545734af58d6a 0x13a41a784e295cf) (w 0x2be6139826895ef 0x21ea57dc2cf059a 0x1dd257ec35106ae 0x10dc56c4aff83b2)) (q (w 0x1edc1ca83d7113a 0x26942574ad98252 0x117c558873a9603 0x3b420f4b03886e) (w 0x69c12e89cd0636 0x239c2c5858f08e6 0x1c2450186991232 0x11ec23b86750d6a))) (q (q (w 0xc2419d81271536 0x1dcc3d387ad153e 0x1d645658519072a 0xfa43dc85950d0e) (w 0x175212ec7b70f56 0x230c2c7846f0562 0x1c24501891911ce 0xd8c57042b188ea)) (q (w 0x280c47383e91537 0x1eac12e87b315c3 0x2a7c15889b284bb 0xfa434387591596) (w 0xe542ca825d0bea 0x1e943d587b90f6e 0x12ac21b884e84bb 0x4a41eb87b70b2a)))) (q (q (q (w 0x11d41f48adc8563 0x1eac56c87b30562 0x1ebc3578b008563 0x2862343c30b0f6e) (w 0xfa43438ad988ea 0x1edc2ca87ab0b8a 0x2c163dc825d0562 0xfa456e84750d0d)) (q (w 0x1ee41588b050f66 0x127c44e42b18f56 0x2b2c3524687953e 0x1a963d583e90f6e) (w 0x2c0c3528ad90965 0x17d41f4868707b6 0x1edc1ca85950562 0xac612e87ab0f72))) (q (q (w 0x2a7a565c31b0831 0x2b663dc83950d4a 0xb4408a85c50595 0x2b9c2ea846f0f66) (w 0x94435289b308ea 0x1eac56c83e90b1e 0x239c384891904ba 0xac43da8a031186)) (q (w 0x1a963db87b90b2a 0x11d42ca83e91431 0x138454387b09433 0xee41a9834b122a) (w 0x162c56b84b50966 0x1ed43dc859507d2 0x1edc18487091232 0x1a1c2fa82b10f56))))))) (q (q (q (q (q (q (w 0x1edc50c86a5072a 0x17d412e87ab0f72 0x18dc4308a830d4a 0x15844cd425d8f56) (w 0x2c0422484ac8563 0xd2c57446a58922 0xcb45744a198616 0x28642584a878616)) (q (w 0xc242808a6895af 0x2c0e06b8ad095b3 0x271438e8ac7153d 0x4a412e8491072a) (w 0x2a7c252889c958f 0x1d6244ec395158e 0x5ac0bf8187148e 0x185c12e84911366))) (q (q (w 0x2b5a523c89d10ce 0x113c523848f02fe 0x124444e83090616 0x26cc54f425d84ba) (w 0x1eac2278ad6913b 0x22a424687591532 0xe543d7889d08ea 0x1bc42da489d84ba)) (q (w 0x295444e45b58e12 0x290c28084ba913b 0x291e2e0855310f6 0x12cc3d8835709c1) (w 0x1e2c23a83170636 0x1ecc25c836315ba 0x1a1c18483db148e 0x1eac1f4839504ba)))) (q (q (q (w 0x2bfa52ac89d0922 0x1ec417e89cf04ee 0x15b42b884ed0462 0x28ec20d4a9f8772) (w 0x2a7a51dc43708be 0x1edc50284b30a86 0x2ab42374a9f8616 0x28ec54f8475091a)) (q (w 0x17cc34e86ab0db6 0x17d452a87b510ce 0xfa41ca825d0d0e 0x97644e84910f56) (w 0x11e2343ca470f65 0x1eac1f4825d02d6 0x1dcc3d6889d0922 0xe342b0425d8f6e))) (q (q (w 0xbc0e444798a72 0xc523b9c4e309c2 0x28ca44ec4550896 0x263a51dc4e1069a) (w 0x13fc51a8a558816 0x10141c3883a953f 0xc2c284898e9077 0x2b1e2aa857c955b)) (q (w 0x25604a810302cd 0x40e2d082e70bd9 0xb2416680b904d1 0xc2c1a9898e95af) (w 0x1c2448c858a95ff 0x2732583c4b7160b 0x9941464b098242 0x13ac26d4b0b81ea))))) (q (q (q (q (w 0xb2a587c5bf161b 0x169a588c2e504c2 0x17042fb427d84fa 0x976551825c9627) (w 0x2c56185830f0251 0x169a58bc1270db9 0x21ea289c5130342 0x12445744b19934a)) (q (w 0x2a3e1f38a8e9637 0x2c761b18b130f65 0x2b1a565c3e91595 0x1c345654ac7934a) (w 0x2c8648c8708963f 0x1eac39d83e91561 0x58a558c45108c2 0xbec2c24b2381be))) (q (q (w 0x1b8616d86e0964b 0x2882593c32f09c1 0x135a594c3af069a 0xc5c3d88b2b896e) (w 0x2caa596c3af114a 0x49c2374b2b862e 0x10ca598c3e3165f 0x265a42cc33110b2)) (q (w 0x2a9a599c30b0b3e 0x293c1978ae90802 0x9bc2ce4aa78b82 0x5a22cec58b0b22) (w 0x155c5024b35824e 0x2ba259bc5c1062a 0x2cee1858b398652 0x19e259ec04f0765)))) (q (q (q (w 0xbb43ba4b3f8c6a 0x13d40d684d89683 0x2d1607781669687 0x135a5a3c35d0765) (w 0x9c0e44b49862e 0x25ea5a6c2991697 0xda44234b4f8706 0x2d461c2857c908f)) (q (w 0x24fa5a9c369075d 0xc2451c493f8792 0x2bf44da83149473 0x7742c14b558aa6) (w 0x229453283b496af 0xe144924a65865e 0x2d465a88a6896b3 0x27625accb5912f9))) (q (q (w 0x27040b44b5b8a06 0x26325aec12708e2 0x193412f4b5f8706 0xd161a284d684bf) (w 0x293a326c9a9013d 0xcbc24a8433016e 0x2ec059809e9353 0x13841ab885696c3)) (q (w 0x1b9e34e86e696c7 0x281618785591409 0x15725b2c1d70391 0xfa420d4b67861e) (w 0xcbc550847296d3 0x2a861d983b506ba 0x11b25b5c3e90831 0x59c31488e707d2)))))) (q (q (q (q (q (w 0x29025b6c7ab01c2 0x14cc5b18b6f8b2a 0x124c1d787b7086e 0x9743d48b150266) (w 0x238c3d445338f5e 0x299c579853304ba 0x4a44c38357069a 0x4cc24984b114ea)) (q (w 0x1ebc12e87a9162a 0x27f2299c17d0f72 0x12ba4fec0e107d2 0x4cc2498b7182fe) (w 0x1ebc12e87a9162a 0x1cec23a8b6c96e7 0xed4033898113c2 0x12c41a683af06ba))) (q (q (w 0x124c5b9848b0252 0x9743d48b150266 0x278439d81710f5e 0x2c5409984930962) (w 0x1c743d7825d0f52 0x2db65b9848b0a66 0x11b45bac8e9083d 0xca43d580e107d2)) (q (w 0xecc1da835d062e 0x1ea458a81330926 0x1cec09487af04ba 0x941f8842c96ef) (w 0x2de619488fd0016 0x124c5bc8aa90f55 0x9743d48b150266 0x1cec5bb80670f5e)))) (q (q (q (w 0x2db40b584a502f2 0x2dcc23a848b0252 0x1c345b545338a66 0xebc1b484b896db) (w 0x2dba5b9c30910ae 0x114419787b712fa 0x9743d48b150266 0x1eaa5b7c4370f5e)) (q (w 0xe3418b8b6f16da 0x10dc24783090e1e 0x4cc24984b1095e 0x1ebc12e87a9162a) (w 0x2dca5b6c5330f72 0x4cc2498a41065e 0x1ebc12e87a9162a 0x2644f64a418f6e))) (q (q (w 0x12e42c0809989d2 0xebc1b4838516b2 0x2a445b74b73876a 0x1edc2ca8a4116e6) (w 0x124c228844f1302 0x9743d48b150266 0x1d643dc847f0f5e 0x290621b8b6d0a66)) (q (w 0x1eac548c3e91549 0x1ee423f8a41154b 0x29065b685330eb2 0x2cb43db84eb131d) (w 0x230c4cd87b315ce 0x1c2450187a50d76 0x1ee423f87b50dde 0x229425d8a290eb2))))) (q (q (q (q (w 0x12ac299848f0706 0x1ebc58a81331482 0x1bbe12e87a90926 0x12ec23f899b0df9) (w 0x1ebc58a8133114a 0x2cb237ec25d0f52 0x13ac37e87b30d7a 0x1ee43ac86ef0afa)) (q (w 0x14cc24783831452 0x2c540998a410956 0x9743d484930f5e 0x1bf644b82b68ddf) (w 0x11fc5b686ef1549 0x14ce3dc85330eb2 0x2cda377c4371561 0x5ac4fe47a59152))) (q (q (w 0x117c39d8437095e 0xed4033844f0f56 0x2c540998493069a 0x29063d7825d0f52) (w 0xd7452084751395 0xd343d583af07d2 0x4cc24987a5089e 0x1ebc12e87a9162a)) (q (w 0x22e24e5c6ef0a66 0x2a8418b87b1096e 0x2c540998493076a 0x19c3d7825d0f52) (w 0x5fc3ac811b02ca 0x124c45484af02d6 0x9743d48b150266 0x18dc43085330f5e)))) (q (q (q (w 0x1bbc3db88670d56 0x22e61a68a668ddf 0x272c3d986ef0612 0x1ea458a81330926) (w 0x17c2377c7af04ba 0x15f40ef85b71682 0x261c45485590b02 0x1ebc58a813308ba)) (q (w 0x272e12e87a90a66 0x124c19780990769 0x1ebc58a81330b02 0x12bc25c897d1592) (w 0x4a445487a50ab2 0x1ebc58a81330926 0x1edc12e87a90a66 0x2bf453340999396))) (q (q (w 0x264094c309069a 0x2c5409984930dde 0x14cc3d7825d0f52 0x11d459d8a9c8133) (w 0x12ac24687591152 0x1ebc58a81330132 0x14cc12e87a90926 0x97655187b68133)) (q (w 0x14ce2f789d91681 0x1ee404c85f904b9 0x1c7408d8a8484bb 0x5fc0c3873b0eb2) (w 0x117445446ef830a 0x17a24e5c4b1095e 0x261c2db84a50aae 0x2c7437744a58b82))))))))) (q (q (q (q (q (q (q (q (w 0x1ea43d789cb0b6f 0x2642fe87b704ba 0x2b2c45f87909483 0x1ecc25c8a330f62) (w 0x2a163d587a90b82 0xd4422885bd0bee 0x12b254ec3b9086e 0x1ea43d788a90b6e)) (q (w 0x1ed42fe87b7153a 0x1bbc25645b78132 0x16fc3d985db06c6 0x2642fe87b70b82) (w 0x1bbe06f89d48bb7 0x16dc1a985db0bed 0x17f43db8a41153a 0x97404c87a90f6a))) (q (q (w 0x2b2c25b87108b6f 0x12943d887b30636 0x1eac2be84eb09fe 0x10dc4c384510ab2) (w 0x178c2df44a58f5e 0x12ac45485090afa 0x1ea43d789cb094a 0x17c42c985b2894b)) (q (w 0x160431582f90de2 0x260408d855914a6 0x61c3d587590e3a 0x12bc0b586af02fe) (w 0x1ebc27583571152 0x12ba284c4370f6e 0x2a4c23645b38d5e 0xa3c3d180e507d2)))) (q (q (q (w 0x1eac39d85b308ea 0xd8c4c089e10eea 0x160c3d985590492 0x10dc284887b0afa) (w 0x1a1a284c7b70f5e 0x294c31488e713c6 0x12243ac871d0236 0x5fc0c384751152)) (q (w 0x142425884ab02d6 0x9743d487af094a 0x78c5a044a58b6e 0x16ce2ba85f10a13) (w 0x1d641b1817314f5 0x17b45aa82ef0f66 0x116c39d85b3150a 0x1ea421b84070892))) (q (q (w 0x269424283d70772 0xf6c1ef871d0f5e 0x1ecc1b18a7a8b67 0x15d42f885e90b82) (w 0xf7c38e83b90f52 0x167c24284ad02d6 0x1b322edc7af134a 0x176c2df46878d12)) (q (w 0x176e3d789a50b3e 0x14cc5a085030975 0x27ec2e085ef1486 0x46c52b83630f66) (w 0x176c3db817f0eb2 0x12142d984ad02d6 0x16dc25289a507ae 0x2643d487af04ba))))) (q (q (q (q (w 0x46c52c8a70894b 0x46c52c89e28b67 0x176e30c82b68b6f 0x15f2366c659050d) (w 0x1d62388c315071a 0x2ad23d1c17f1522 0x1ec6541862b0d32 0x1eac39d84af07d2)) (q (w 0x114423088a9078e 0x12943d7845d130e 0x13a2520c43704ba 0x12e44be832f13da) (w 0x11244c087a50ab2 0x9743d786af0f56 0x1ed41e884af030e 0x29043db84a50bfa))) (q (q (w 0xf4409488a90132 0x29043db85fd0f6a 0x97425280990f5e 0x2cec3d187aa93db) (w 0x11d425289ed1146 0x12ac3d7825d1152 0xac07c4a4193da 0xa6425c843309d2)) (q (w 0x2ccc55389a9065e 0x2d342744a598f5e 0x12d42cf8b331372 0xc5c37483b70b3a) (w 0x11cc20f830706ba 0x239c3718699087e 0x18a4315847d0f62 0x2a0c3d180e107d2)))) (q (q (q (w 0x1e9c3d68a590f56 0x17f43db83f50b92 0x46c0c2873b0266 0xf443da817f0eb2) (w 0x27b445180991482 0x976252825d0f5e 0xbf2252c3c7130d 0x2b7c2bb85098a12)) (q (w 0x1ba613d85ec8b3b 0x160c1248b410eea 0x17f43dc87b50b3a 0x127455187b70bf2) (w 0x17d404c8497093e 0x15ec284449f84ba 0x124456445098966 0x167612e8aa30f6e))) (q (q (w 0x1dd43d1c27b0bd5 0x14345a082fd0aee 0x1ebc2ce85091152 0x1ee424f825d0bea) (w 0x1edc2fe87b50bf2 0x1d62284c0991546 0xbf452b82ef02de 0xf7c2bc840f0e3a)) (q (w 0x127c3d784b3134a 0x14cc4fd87b306c6 0x17e43dc85f50a12 0x124c3d485fd0f6a) (w 0x97404c8aa30f6e 0x1edc24887ab0d5e 0x278a207c25d1546 0x1c7408d816f14b6)))))) (q (q (q (q (q (w 0x21ec57987590f66 0x103c23a8499091a 0x1ed424987a90a12 0x1edc2fc85fd0f72) (w 0x26604c825d1546 0x9761ab81df0a2d 0x64a207c11d08dd 0x10ca24fc02b016e)) (q (w 0x7e4167450988a6 0x1676120822c8a67 0xf2e1db83cb06dd 0xcc421983ff10b9) (w 0x13e452246af9306 0x16543e6475989ee 0x484092860a8f53 0x122c24383148f5b))) (q (q (w 0x15423d8c4ab0f5f 0x9cc16747b386fa 0x443bc47b9859a 0x17ba4c1c7c50026) (w 0x16542c549ed890a 0x9c1118b6493f7 0x260e00689829483 0x8aa52bc07f0459)) (q (w 0x7e41664245848a 0xeda52dc5c514b3 0x73c1174a7b810a 0x9cc2f64a8392aa) (w 0x2dac1f488ea950b 0x2a46017822e91d7 0x17ba549c203045d 0x3844804a9d8b86)))) (q (q (q (w 0x116456389869203 0x2a960e084e29543 0x2a9e2c085310bed 0x150429d838506d9) (w 0x260e3e289829563 0x2da2563c3d3095d 0x5b43ad4ac98d3a 0x32c09581509597)) (q (w 0x7941ac803a962b 0x76c0e7403b8146 0x2cb60e08228963b 0xb2259bc2df1305) (w 0x53a5a0c2cd0172 0xa9c4c14b4d80c6 0x46c0b24b558542 0x2db625c84e896cb))) (q (q (w 0x163252aca550b7d 0x144c4cb4b6f84b2 0xf3c1d74513931e 0x10ac24f8432931f) (w 0x2dde05a819696e7 0xed248dc91b0769 0x7dc57d485b90b6 0x6540c9822e96f3)) (q (w 0x13a40ed81c896f7 0x9641414b7d89c2 0xad64a582b496ff 0x149a49cc9390565) (w 0x13a24a5c2190d8e 0xcbc5be4b81865e 0x2e1612c87c89707 0x163a5c3c2390e41))))) (q (q (q (q (w 0x79c4c94b8984b2 0x14f24c9c2170512 0x2cfc190453d8976 0x192c10b4b3f85fe) (w 0x132c59388149717 0x216c04f4b8d8992 0x217242dc32f12ee 0x24b2211c3ff0846)) (q (w 0x10ca4bbc3050982 0x1ae25c7c357069e 0x179413e4b9192b2 0x10bc014896c84fb) (w 0x24e410e45e5886a 0x9c01484e89273 0x2e4e0f1858292db 0xed2494c9290ba5))) (q (q (w 0xf3e1e78a69069e 0xaca5cac4ff09c5 0x4ca129c25305aa 0xf0a5cbc4b1090e) (w 0x272a5ccc6350d1e 0x12e43b94b9b894a 0x26260d48988973b 0x6ea5cfc34f0671)) (q (w 0x24b20ddc6050c76 0x238a02dc05900b6 0x12dc2c6463b8b82 0x14ec1c28540925b) (w 0x1ec03787229743 0x2e9618d839e9747 0x106a5d3c07b1221 0x4643b04ba981de)))) (q (q (q (w 0x4643b64bab8fa6 0x46c3b64bad8fbe 0x2e842b0853a975f 0x7cc30586409763) (w 0x2ed611d800c9767 0x1f64008800d0ef9 0x1e563ca839c8efb 0x340ca81930451)) (q (w 0x1345164bb78022 0x1df2516c22b0452 0x9a4165477d8026 0x2eee13482c69773) (w 0x28b25dec1f70329 0x4c5db4bbf9682 0x2efe5df82cc976f 0x17bc2f5840b0b49))) (q (q (w 0x24a649485ae9783 0x15fc2c183891249 0x2f1657b83349787 0x8a25e3c2770591) (w 0x13a25e4c1dd03b2 0x19742d24bcb862e 0x2f361388bc68cbb 0x23c22d1c65d0b45)) (q (w 0x2e3c28a465d91ce 0x2f3e4d28582971f 0x15fa5e8c4b909c5 0x7640e74bd38aa6) (w 0x38e071810697ab 0xe725ebc3630735 0xe2c0ab4bd986c6 0x325edc48b095e))))))) (q (q (q (q (q (q (w 0x2ac25eec2a30552 0xe144c04bdf8b8a 0x2ee64938bb897c3 0x123a5f1c5950e65) (w 0x1efa5f2c4ad135e 0x2d45dd4be78636 0x12dc3e34be9858e 0x2841c5806497d7)) (q (w 0x10142474bed813a 0xd941af83e497df 0x2fce1c6855c97e3 0x4c16f8263058d) (w 0x8b25fac2210476 0xe3c0314bf783b2 0x2f7e0fc8bde97f3 0x15025fdc5f51799))) (q (q (w 0x2f245db4bfd83f2 0x132c5194bff85be 0x123a600c4c9061a 0x26cc601c3090616) (w 0x2fce5f985ec980b 0x10dc2564c078bd6 0x7e45e14c0988ea 0x71c1164c0b8452)) (q (w 0x6fc52b4c0d92da 0x295e2e28bd0837f 0x2f461ec83dd0629 0x80a607c3b90961) (w 0x2f24608c22d009e 0x15ba609c1dd03b2 0xd40894c1589da 0x269456c40358302)))) (q (q (q (w 0x12442844ad98616 0x154c53c894c8a13 0x29e645485ee929b 0x305e43386890739) (w 0x19c1154c1986c6 0x30764ae89269837 0x17aa60fc9a50955 0xd8c2384c218aa6)) (q (w 0x2ba400583369847 0x15143814c2587e2 0xd5c28b47038bf6 0x30a60f78524984f) (w 0x86a615c50709c5 0x110434a4c2d912a 0xf4c04183b28d2b 0x214c2f94c2f8926))) (q (q (w 0x110439f4853896e 0x110439e4c318fc2 0xd4c28b4c338f9a 0xc2c18783e0986b) (w 0x30e61f48472986f 0x17c261dc3631065 0xc3c2428c3d8aba 0xc244f08892987f)) (q (w 0xf441ef8ba29883 0x2da437385909887 0x76c1164c4587d2 0xc241e74c4783be) (w 0xc241b7883c879f 0x31262858bc2907b 0x1baa591c16d1645 0x20645ee80110026))))) (q (q (q (q (w 0x260a625c2a90546 0x13b43e34c4d8492 0x12bc2248132989f 0x314e4c084b098a3) (w 0x31564d28bd1049d 0x1cf262bc07b0f7d 0x102c13e4c5981c2 0x157e266855e84fb)) (q (w 0x2d52081c5c30205 0x12545274b55852e 0x25d62fd8974949f 0x220a58ac2e51629) (w 0x17e448f48838026 0x25a62fd8968923f 0x285a4a6c5c11299 0xd4450c4a17892a))) (q (q (w 0x216624a88589433 0x2cea556c30d1559 0x5b45404b3b892a 0x4a61a881289503) (w 0x26aa4bbc19112ed 0xc3c38749ab8bea 0x2cce1898b328e1f 0x216a532c49514c9)) (q (w 0x6345d9485b892a 0x212e2fe884a9767 0x2b924e3c5f9138d 0x13145224ae58bfa) (w 0x1d662618758948b 0x2cea62dc5fd1245 0x124c387445588aa 0x2b9e2fe8ae68e1f)))) (q (q (q (w 0x108a5bcc00f16f1 0xc2452344218842 0x291e1218aa28847 0x1df2357c4950d5d) (w 0x11fc48f477d8fb2 0x317e25b84d898bb 0x2c72450c5471141 0x1dd2630c02f09be)) (q (w 0x318e2c184cb176e 0x2eda608cc110451 0x319e14a8c65851e 0x136a634c3091249) (w 0xe041b64c6b8636 0x31be2668a4298db 0x31ce2648c718622 0x31d614a828f0ee9))) (q (q (w 0x31de26584cd0afd 0x31e6401831b1059 0x180a634cc690a29 0x14c5164c7b80ae) (w 0x138c57b851698fb 0x20b4276883895ef 0x10041f084aa98ff 0x25a2640c30b061e)) (q (w 0x15c0fe4c8388fe 0x17aa642c53b0a72 0xb6c48f4c8785ea 0x209c27688309913) (w 0x32360098b7a9917 0x323e11d8bb50022 0x3400880130da9 0x2f142744c919042)))))) (q (q (q (q (q (w 0x324e1b18472978b 0x14a264ac5951021 0x100c2174c9786c6 0x326e005812e9933) (w 0x15fa64ec2df176d 0x12445754c9f8a5e 0x2f062e18bc09943 0x2602651c3e90b15)) (q (w 0x16544124ca58916 0x165444f4ca79042 0x3400880130daa 0x4c0cc4ca9994e) (w 0x32ae264800d0022 0x64a130c2611105 0x100c2d34cad8026 0x32be2ca88368b4f))) (q (q (w 0x11c2658c47f0edd 0x3845b44cb386ba 0x32de61987c0996b 0x16ba289c40b0a25) (w 0x7e45df4cb989da 0x11ac2c84cbb8b8a 0x304061805a997b 0x25d202dc14b0292)) (q (w 0x17aa061c9690db2 0x171429d414b8b86 0x168e2d1814a8db3 0x10bc21a834d12f5) (w 0x32fe2208b6892f7 0x2b5a5f9cbf30295 0x170c5f94cc1979a 0x168c5b385a497e7)))) (q (q (q (w 0x9ec2d1cbf30b86 0x2fce6348bc296cf 0x1c1e2fc8707123d 0x2cb2634c2491309) (w 0x33160fc8cc38476 0x29143ac843d0b59 0x2f24655443d8bf2 0xb9c1654a45979a)) (q (w 0x1a241d04cc78b86 0x4c39c4cc990ce 0x1d2400687490022 0x4400686ea8e73) (w 0x21ba665c8190026 0x340ca4ccd8c62 0x343c14ccf8026 0x33463fc80130022))) (q (q (w 0x334e3fd81b10f7d 0x6c426c8b911851 0x31660778c589723 0xb224a3c5c1128d) (w 0x13fc3b94cd58b86 0x2a8c5c8877c99af 0x150c17b8bb719aa 0x13ac14c8983032a)) (q (w 0x13fc33f84b70aee 0x220c0088013001a 0xa8c2a98ccb099a 0x256c1414aa38552) (w 0x9644adc1b11852 0x150c171877d18c6 0x15d42bb82991306 0x3427f867f096e))))) (q (q (q (q (w 0x332c26680110026 0x2e4615482a30aa6 0x2e442bb8aa305f9 0x1dd452382289547) (w 0x4400681950326 0xaa415184cd0026 0x96425b895a948f 0x2e461718cd492b7)) (q (w 0x1dcc33f895b0efa 0x6545518a47041a 0x220c009800d1996 0x154c4c18cab0022) (w 0xa6415184cd0a86 0xfe455e4a478552 0xd040ea84fd06f2 0x137429485910b1a))) (q (q (w 0x7bc4ad821709b2 0x1b2c42888ab096e 0xa0c32886e30caa 0x312a1bcc1b104b2) (w 0x1df44adc379128e 0x19ec334867f1722 0x16ac2b18197032a 0xaa465582991306)) (q (w 0x7f44ad4aa38546 0x260c2d58563055e 0xa8c1548cab0532 0xb8c0a5495b841a) (w 0x20544ad87d9157b 0x3426784bf0fd2 0x291c15482a31546 0x17046438bd292b7)))) (q (q (q (w 0x2af43be83791896 0x12fc26587e9102a 0x256c0088aa3899e 0x260c52385ab0ac6) (w 0x256e15182a90532 0x158c4ad8aa30025 0xa8c4c18a470b56 0x83466b82990552)) (q (w 0xa8c1548cab0532 0x291e63b8bb692b7 0xa8c4ad87750486 0x79c114495b8552) (w 0x26340164aa38352 0x3bc06f8744931b 0x321e0f787c898c7 0x25442564cd58f76))) (q (q (w 0x15fc2f882fb04f6 0x18a66cc5f512b6 0x18e0ab81510092 0x336e17d86f3095d) (w 0x8aa66ec86916fd 0x337e00480270406 0x49c5bf88b71645 0x1efc3b087d319c3)) (q (w 0x1d82671cbd70e86 0xd8c3a187bf1646 0x46c3ae4ce588e6 0x3394674c12719cf) (w 0x1a2c341886111ce 0x33843b5468399c6 0x1a0c3ee874d0f92 0x9e420883e30d07)))))))) (q (q (q (q (q (q (q (w 0x76418b82ad062a 0x12e427184e10352 0x72c66f81ce99c3 0x321c10e41cb83b2) (w 0x18b430988ab050e 0xa1a643c86f0c56 0x321c3dd89d393a6 0x1cf407087c0990f)) (q (w 0xc5c3414cdf98c6 0x337c217843307c6 0x1d2a341cc8701ae 0x1c7a643c1b101be) (w 0x321c3dd87bf162e 0x35c66f8433062e 0x1f245ec87be962f 0x275412c87da990f))) (q (q (w 0x18b44458c870362 0x310c3418b1702ce 0x33840e58c110132 0xf6c1e883b9099a) (w 0x256429341cb87be 0x21bc341c3630c52 0x1df46688c4303de 0xa541478c751996)) (q (w 0x5fc25481cb18ce 0xbf40b5818507a2 0x15642ec8cdb0b06 0x256c66c84cd0a86) (w 0x72e2e185c10bea 0x176617a85df0afd 0x1d9c32188e713c5 0x23d462188a90432)))) (q (q (q (w 0x177e23a83db091a 0x2c5e10c886b10dd 0x332c0f782310bbd 0x177e2e1877d0b82) (w 0x31d266cc0110029 0x90c4ec828f0bbe 0x72c2ee857d0afe 0x184c34245df8bb2)) (q (w 0x1cc0d8839d0506 0x1ca440a836304b2 0xee41ed88f51152 0x4c006867e98eb) (w 0x1dd266dc8150022 0x260c665877d18ea 0x23923bac5c30b82 0x177c3b98775034a))) (q (q (w 0x15fc2be824d0486 0x17640e585dd13b2 0xe720e5c5c10972 0x2c5a2ecc219112a) (w 0x2e2c31b45df80de 0x22561ea85828eeb 0xa1a472c5fb0be5 0x46459149d981de)) (q (w 0x2e2e0f38216962f 0x242263ac3910ac1 0x1ec59a4ce180f6 0x33964e08a9699c7) (w 0x182a675c6591275 0xfa45c44ced80ea 0x16bc26a8b7e9713 0x186c31b86ed0cb2))))) (q (q (q (q (w 0x133c26585be89ab 0xc6c1b1882699df 0xbf2678c39f073a 0x33d60c38cf38482) (w 0x11c267bc40708c5 0x337c38d46fd8dfa 0x1bc0b2471b8f82 0x177a67dc12719f3)) (q (w 0x32542d745df83de 0x33fe64a85d299fb 0x34062718c4715ed 0x245a5b7cc9516dd) (w 0x19c5a340818102 0x241e03e8906922f 0x8aa5a3c6cb0a49 0x25b45e24d03810a))) (q (q (w 0x27be4f788889a0b 0x30aa683c1230c01 0x13ac2714c2b8382 0x15145a388e49a13) (w 0x342e1ef858091cb 0x1e1a2edc5db0c6d 0xf4c2584d0d847e 0x49c3594d0f8926)) (q (w 0x12b42438bd09a23 0x29d44f08d138962 0x345e23a84aa9a2b 0x346606b81a90511) (w 0x147e2eb851f08e1 0x346e15082a70f0d 0x26c468ec27900c5 0xadc55182869a3f)))) (q (q (q (w 0x18a431588990c26 0x34861e889dc9547 0x5fc4ce82a90f0d 0x34961558cde9a47) (w 0x1f540938d1b0e35 0xadc44d81689a4f 0x5c415087449a53 0x8ec12087250f0e)) (q (w 0x203c2fc8a109a57 0x337c0b687631a46 0x34ac12c8d1b0e8a 0x349e3ea87c11a4e) (w 0x1802696cbd10961 0xf1c4f04d2f81d6 0x2c760138b1c9a63 0x1aca699c1330955))) (q (q (w 0x1f5269ac2590232 0x211269bc7c104b2 0x34e649d86570c2e 0x116658084590959) (w 0x2f4404d840902ad 0x2f42204c4ad095e 0x34ee25684af08b6 0x347a69ec2590d65)) (q (w 0x12ba69fcd1b02fe 0x1704379871b030a 0xbb413d85ed0be2 0x90469f87630232) (w 0x8ec3c382ed1a56 0x26dc150871a9a7f 0x1e1c6958d3f091a 0x17043794d3f8476)))))) (q (q (q (q (q (w 0x350625785ed0be2 0x349c4088d3f0fa9 0x78c5e98c129a7f 0x1c6a6a1c78717a7) (w 0x1d8c0b687d50232 0x1e1c153874505de 0x3516693881105da 0x1c6a6a3c5fd1971)) (q (w 0x4640c2871b82d6 0x351417e817f0ec6 0x211269fc7d51a7e 0xbb43744d4990c2) (w 0x352e2fa823b0f0e 0x1d1466f8aa3162d 0xbbc3c38763054e 0x2a8e3e082d105da))) (q (q (w 0x350c40685fd1599 0x17b40b5872504f6 0x49c55182fd19ea 0x1f546a584930fea) (w 0x17d44078d271022 0x34ac5664d439a7e 0x123424989b70fea 0x90440687250bfa)) (q (w 0xbf2695c80f0486 0x123424d89b71546 0x1f5469f8d431a56 0x1e1a4dbcd271022) (w 0x349e11d8aa38546 0x1c6a695c617162d 0x4646a282fd0556 0x26dc6938d230ec6)))) (q (q (q (w 0xd0427e471b8faa 0xc5227ec4d909ba 0x26de2c08913071a 0x1c924a9c9530505) (w 0x93444a4d23849a 0x349e0d58282912b 0x95e08f8257141d 0x34fe10e815f0511)) (q (w 0x34fc0d781ab12ed 0x283c159812305b2 0x1964325825304ae 0x2dfa091c6370c32) (w 0x69c35b860f0356 0x146468882d509aa 0x18dc32c8785100a 0x48e12c812303d2))) (q (q (w 0x341a12bc1ef1015 0x15142b7411f823e 0x6ac08f860885ab 0x94c69f82d9035e) (w 0x19643258a0f0566 0x34ba08fc6370c32 0x6ac37a425381ce 0xb660f481ed035e)) (q (w 0x61c42389871a1d 0x1bc3fa87250926 0x1356403806700f6 0x20143f385f9023d) (w 0x183e12c88110f0a 0x1bd61558cdf1275 0xae43e0865f0c26 0x203c3e08259024e))))) (q (q (q (q (w 0x2dba307c7c10c1e 0x17e438481231232 0x2212091cc951022 0x34940b448478926) (w 0x184c37a87c0910b 0x135409388850c56 0x202c3e08123101e 0x1f543d5860f03de)) (q (w 0x287431b41238e36 0x4cc4c384b08c1f 0x261a37ac4870916 0x221625784b10916) (w 0x1b924bbc2ed0f0d 0x16642c64a1d939e 0x2dbe35a819b034e 0x16025bfc07719d9))) (q (q (w 0x341e1ef8ced8aa6 0x29ca688c2530c11 0x61c5634a7387be 0x26de20289b6958f) (w 0x2dba692c63102d1 0x349c141860b0362 0x39c0f781ed03d2 0x283c371865901d6)) (q (w 0x34be50186371422 0x614153897705f9 0x7a41358d1092ef 0x92410c878703da) (w 0x1fd403d89770462 0x7a61428cdf1412 0x197c0d588ab0c26 0x201c47082b50cc2)))) (q (q (q (w 0x49c69785fd101a 0x1f9c40287850f82 0x12d44a441ed901e 0x17042a989470bd6) (w 0xae40f381ef1016 0x7a215ac8990dc6 0xad432186511a4e 0x17f440681ed05a2)) (q (w 0x20143f381271a5e 0x203c3e08785100e 0x7b61e8858283d3 0x1f5469b81e90f55) (w 0x12b2091c1230e36 0x135412b41e99152 0x185c44c81690572 0x337c49d86570ca2))) (q (q (w 0x1f0412c81270556 0x1c6c3d587d50246 0x95e25b88e48247 0x17aa15ac06f0e49) (w 0x8fc5e944d584ee 0x135613d84d48cbf 0x18da38dc4b70b21 0x78c0e149499a92)) (q (w 0x154636985508387 0x14a2369c4ed10bd 0x12dc4bbca0312b2 0x13f636284fc97a7) (w 0xc52362c07b10dd 0x13ac5954d118a1a 0x255e1b189569657 0x12b248bc9170a4d))))))) (q (q (q (q (q (q (w 0xf744544d27930e 0x34de0c18d3a9a5f 0x34ee24389a51109 0x34fe14782950f0d) (w 0xfa449a4d438246 0x163e1f4858e9a8b 0xa3245bc8b713b1 0x4c00680110326)) (q (w 0x19c4884d4984c2 0x59c435821c9a97 0x19de23d86769a9b 0x24226a7c0870459) (w 0xc0c20f490980de 0x8b404c4d5185fe 0x19c0d482131aa7 0xc5c1d84d558462))) (q (q (w 0x3bc4fb8a269aaf 0x197632e86289ab3 0x2da26adc631144d 0x12c0aa4d5d886e) (w 0x199618d86648097 0x2a5a6afc0711221 0x21c1174d6187d2 0x359603789109ac7)) (q (w 0x1c5a6b3c0671689 0x17d446b4d6980de 0x35ae28384e691af 0x160a6b6c0770f59) (w 0x92e1ea850b0496 0x3846b7c07b02cd 0x333e0088cce9ae3 0x163e50186e30b1d)))) (q (q (q (w 0x35ce26784cd0295 0x35d6315869916d1 0x35de0098011025d 0x22f26bcc06f0e5d) (w 0x75c3b948bd8362 0x3c1008b409af7 0xb2446b82009afb 0x333c29d4d7f8bea)) (q (w 0x9a26c0c5f51956 0x220c1654d8393ce 0x361e2fa8ad69b0b 0x5926c4c36314c1) (w 0x333c1674d8b90c2 0x35dc1674d8d9106 0x2d926c7c5f5199e 0x30b45d24d9190c2))) (q (q (w 0x7bc5074c2d8362 0x365631886c49b27 0x19b26cbc3b90739 0x13145034d998242) (w 0x2c462fa8b109b37 0x363a64dc0091935 0x4c66c4d8f9106 0xb9c6c64cd9801a)) (q (w 0x9d44414d9d8bea 0x2400581349b3f 0x368e09387ba9b43 0x20c202fc05f029d) (w 0x140c2c1414f927a 0x22ee45d821c927b 0x36960c6818b0439 0xa226d3c7590ae5))))) (q (q (q (q (w 0x78c51746538ca6 0x11c4547846e945f 0x2ac62fa8ab0951f 0x36a6202840d0225) (w 0x36ae3fe85450ffd 0x4400680130d61 0x36be178877c9b5b 0x4400680130d25)) (q (w 0x9641f485909b63 0x36d62ca8b049b67 0x2f2a6dbc1b113b1 0x7bc51b4db98352) (w 0x4941b38472946f 0x36f60ef8cce9b77 0x278a6dfc1b118bd 0x12dc64b49e388ea))) (q (q (w 0x32f665e85289b83 0x1f243e78a710eb5 0x4640b24dc38f7e 0x36466c886ac9b8b) (w 0x20cc417895b1061 0xd8c08d8a7c9b8f 0x1f7467d872c94fb 0x33ee67d87229b93)) (q (w 0x372e15382a11955 0x93a6e6c2ed180d 0x1ec3e94dcf8342 0x2eae03d8baa9ba3) (w 0x1f7a49cc1ef1271 0x8e43914b87970e 0x5bc53e4dd38ffe 0x37562668cce94fb)))) (q (q (q (w 0x375e4378b650eb9 0x333a6ecc1191599 0x32ac2fa8ab118e2 0x376e039872498e3) (w 0x8e439081190e2d 0x4642ed4ddd975a 0x3786077893a9bbf 0x378e2fd82db1a79)) (q (w 0x1d8c392806f1585 0xb2c46b812e9bcb 0x235e1288b90825f 0x379e3a186c50e7d) (w 0x91c6f4c28f1921 0x154c5ad4deb85fa 0x36c640e8db09bdb 0x1c826f7c31b1051))) (q (q (w 0x62c0dd4df18d8a 0x8e42b9821b09f2 0x37ce09387e08377 0x256430861d0129) (w 0x9846facccf1721 0x1ca466c42619ae6 0x37de037872099b3 0x1c526fcc24d1b61)) (q (w 0x37ee0b289bf00de 0x32426fecdab1005 0x308a6ffc7a1138e 0x2bb2700c1651382) (w 0x154c6424e0382f6 0x59c5d58162990b 0x381609387e29757 0x299445283850b01)))))) (q (q (q (q (q (w 0x1bc09387209c0f 0x1fd2704c16702c6 0x33ec3e94e0b974e 0x1f8c0f7883299f7) (w 0x2d8c54388569c1b 0x383e268832f171a 0x10ca708c4cb09c1 0x7ec2a04e13865e)) (q (w 0x220c00681cc83f7 0x440068cac9c2b 0x248e30d8922995b 0x248a4b3c12712cd) (w 0xcbc42e4e1789da 0x30f61768c3c9c33 0x169270dc6311bad 0x2f0a64cc9511932))) (q (q (w 0x387e1248e1d8a06 0x464317c06f0c5d 0x38863f187710e66 0x15c26efc1ef1bbd) (w 0x32bc4964da79b4e 0xb6c3834e23905e 0x21e643c82189c4b 0x1dba6d6c7671b59)) (q (w 0x389e3f088390dc2 0x38a639880731001 0x37e262cc27f18b1 0xba46d74df9848e) (w 0x2b661868ad89b5f 0x3052563c493158d 0x17046424c158bfa 0x386624a8e18990b)))) (q (q (q (w 0x2bfa485cc771215 0xffc6404aff861a 0xb660c782d887ff 0x15420bac1751a29) (w 0x17145d84551898a 0x24a62fc89289903 0x25237ac4930de9 0x1254707409582e2)) (q (w 0x369e2fc8da69a2b 0x310202dc17300b5 0xd4457f4c41861a 0x29362fd8a4c95ff) (w 0x16124dbcc77136d 0x20a2707c38d070e 0x37d2711c8351c46 0xa545c74df59106))) (q (q (w 0x385426685ea971f 0xa3c64c829505ee 0x2aa264ccb8f0396 0x2aa638b873500de) (w 0x151457381410ba5 0x37ec08d8aa89c2b 0x2042554c63710c2 0x2aa46f24dfb938e)) (q (w 0x5ac0bf8187030a 0x35966b287209553 0xb526f2c0e113d1 0x292423142d589d6) (w 0x30244e34e2b8962 0x1f5661887d49813 0xb6c716c47f0e0d 0x38c608e87709c5f))))) (q (q (q (q (w 0x32443c38441109d 0x1c5a719c7391952 0x5bc5b24e3582e2 0x1ccc3b8806f1c6f) (w 0x38ee1478e329c73 0xa547194e3d852a 0xbae1758c909c67 0x1dc271ec2971c79)) (q (w 0x5b43b64e3f82da 0x1ce422087869c83 0xb7c6484e439bfe 0x391e0b689e89c8b) (w 0x3242724c9e10961 0x390e14a828f1c86 0x27ae4f5816d1c69 0x12b471ac45b1601))) (q (q (w 0x38f614c8e3c9c97 0x393625689511a81 0xfa413086a30ef9 0x393423a848d1b5a) (w 0x986147829505fa 0x1df46d68ddf1995 0xb4417182ef1626 0xa3c14a878704c2)) (q (w 0x98614c8aa91c7a 0x1a8e25888b91c55 0x2e9245cc5451829 0x26c43514aa9877e) (w 0x30566a887e68d47 0x5826efc23b0131 0x71457b41618236 0x14d417d82289c7b)))) (q (q (q (w 0x1e003825e9c9f 0x97e40484410e95 0x390a728c5950ea5 0x7e45d84e43830a) (w 0x2fcc4854e538b8a 0x90c63b8c6697e7 0x39560f18af698cf 0x32aa71dc23b1c75)) (q (w 0x395e11d8e3d051e 0x38ca71dc2971c75 0x26471d899d052e 0x291a719ce4304c2) (w 0xa5404c8243133a 0x395c0e28c109c77 0x3966720874e9c87 0x209440e8aab1031))) (q (q (w 0x121c50c8315194e 0x26bc25884ad08ea 0x136400f8b3e994f 0xffe1ff83f0803f) (w 0x336a72dc1710e61 0x36c465485af09da 0x120e18b84829cbb 0xa3c30d86ed1cb9)) (q (w 0xa3c14a8c91052a 0x397e1dc80949cbb 0x398614782951b61 0x1be431b86191c4d) (w 0x3242713c8e70c36 0x1c5a731c28f052a 0x38563968be31c2a 0x399610d81a915ed)))))))))) (q (q (q (q (q (w 0x1be40b28e150472 0x18dc30d864b10c2 0x5ac0c38ba30972 0x385614a84b91a2a) (w 0x36406e81170375 0x2b341df864b0dae 0x1ccc31b861b1222 0x200c3a9818700f6)) (q (w 0x26470a87f30ee2 0x5ac268827f052e 0x397457584b91a2a 0x2ebc52941bb9c66) (w 0x61c397863710c2 0x34540b581bb0ffe 0x38cc72e8aeb0972 0x385614a8e3c8377))) (q (q (w 0x397457584b90376 0x399e66687e28377 0x252734ccab1a29 0x33346f88b87077e) (w 0x218467d8de7138e 0x2e8c7338ba30c6e 0xa5c14a81871cd2 0x39747198099051e)) (q (w 0x12e204ac1bb02d6 0x7142fb8e3d1c9e 0x397414a809519f7 0x2eb4317872e812b) (w 0x33ec0b58099030e 0x39740dd8295012a 0x11d455587a0812b 0x32a46658437095a)))) (q (q (q (w 0x2545758dff1b62 0x26820ddc295051e 0x18be1ec8bd11302 0x139c387828b1315) (w 0xa2e268832f171a 0xa3c6d68e2f0ef9 0x5b46ca498b852a 0x1dc440187531343)) (q (w 0x145c145898b0fc6 0xa540dd8099180a 0x25472e8e33052e 0x343c3878bee8377) (w 0xbca145c32f158e 0x395c17e82290582 0x2540dd81c50bee 0x10dc65340959cba))) (q (q (w 0x5fc14782951bfe 0x25604a8e3315d6 0x5a20ddccab15ed 0x1ec43086c50202) (w 0x213c0938cd10c6e 0x1df465487391a2a 0xa5414782971956 0x25404c8e5d1c66)) (q (w 0x2fbe11885de812b 0x12e429a8e570451 0x71414a8e3d0bee 0x25604a8e5d0a6b) (w 0x24c09f813d0185 0x1b7c430861d14a6 0x1cc411c83bf12ea 0x5fc0c3876f1746))))) (q (q (q (q (w 0x3992049c80102d6 0xa544ba86df0c96 0x20c43988239077e 0x1edc03d883515d6) (w 0xa5472240c39002 0x345404980c31bd6 0x20d457584b91062 0x389c31440938f6e)) (q (w 0x46403780c382ca 0x5fc0c3876f0e62 0x1edc04987e102d6 0x2547198e5d1072) (w 0x86c0d481ba827b 0x5c40b2862d1156 0x8e40378751024e 0x20d4398828f052e))) (q (q (w 0x20e404987e1052a 0x2547198e5d0f6e 0x5b414b8750827f 0xa2c400807b199a) (w 0x38cc72e87e10ede 0x4fc6f582eb012a 0x38cc0498295027a 0x2543db88391cba)) (q (w 0x2fca049ce5d0a6a 0x24c575829505f6 0x224c1f18a1e812b 0x10dc25b8b05108e) (w 0x37fc6658ca919b6 0x2bac04a8295051e 0x262a04ac0931c66 0x61c710809502fe)))) (q (q (w 0x25404c816b02fe 0x4fe04a898a827b 0x2e3c39988951005 0x59406b806f00f6) (w 0x1d4c08c8e471c7e 0x185c09f87e30ee2 0x26414b809310ce 0x25aa04ace33012a)) (w 0x224c2568a1f090e 0xa3c6ff8437108e 0x4f414a80951c66 0x4ace630126)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1338782651207984607975840436797446),(6,125356406538375),(8,125356406538379),(9,125356406538387),(10,657604719695413264),(15,487301631484064890391735115939970007236679),(22,999917878962176135),(26,7969898747490334834833),(29,70427603630808318149271692),(37,66497856824778177679360139),(45,3166841946425577600608726120151796729356886022),(47,66498483964537087903039633),(49,66498447197151379519078544),(64,8523395675534191108231),(73,9298276037813496897664),(74,76171477256732170312335488),(76,1425454),(79,1040449725517127830),(97,5111781294600513068209036442419214),(113,3122240455364105195389047207106953556619509767),(129,1139547609687875765),(131,381132868086438622483239765877504878977034),(143,21270183481367067735327128900281384994),(145,117660227911766),(148,9335137990867584409801),(151,75566091820550744108662930),(152,12483526811),(153,125358554357967),(165,1139544861982556347),(167,9150639005139001606187),(176,1544752266320461838),(186,1026942771368501393),(196,80273610948643),(201,91819019944070),(202,94018043199622),(203,98416089710726),(204,124804368777350),(205,14905419600110310195234),(206,92918531571846),(207,99515601338502),(211,194620672491619),(219,10846928735012546469894),(220,10847144907794660253702),(222,100617059377294),(223,792729753027223687),(225,127008761110697),(228,819750800968704134),(229,139105067213032),(230,8486326530506415587462),(231,1035927981128999046),(244,9335079444072361427104),(246,132506722099376),(249,10994520702001000833034),(250,10994736881380184383498),(253,9224430507025579335819),(254,102266259726474),(255,128655344124075),(256,128654538793098),(257,128655344099466),(283,13577348635934796931113),(290,1085463728873414798),(293,1121528812259319953),(297,14351864157160289263626),(299,563012083009773610),(302,1117024664621359281),(303,8486466127797655748697),(304,999916777302392879),(307,102266796671155),(308,100067639189650),(318,16443482301),(344,76171182131347189529133243),(346,963849490866233359),(362,111229772163813712088358960),(364,247607957310063223079140941863),(377,138551150198940),(387,14794739153262386675778),(400,12027664488512367419398),(401,12027736546106405347334),(402,12027736550504451858438),(403,12027736550504854511622),(418,13208332681419164295238),(420,127243279833567804797796360),(444,2434166483349566530422012729810991),(485,579423041480217957366827696266),(487,76171219020329538498928782),(498,247614305056154502556540813318),(511,8855437070510163378320),(516,564567761414536183752862965905),(519,1558296054108479517),(528,8412692696942356586638),(529,9335137998013806002377),(542,4192710258614144095408718211193115768867061794),(550,999917329071677587),(554,136903627759817),(556,9187564041576778530976),(572,76171551088751611135893706),(577,999917878961037335),(591,116009685147786),(594,1121521666105155791),(604,1917155),(605,1884387),(606,136355079839911),(618,139105000063157),(637,13282160193960348811304),(638,1010267275345448851108805279782),(644,118210788794518),(648,1117024664621465768),(649,5111783788315346990716298077077704),(650,1117020816129196200),(651,1117024664621220008),(653,10551893426970166534161),(655,7708172342585058639872488351555610),(665,9224430485583491883162),(670,1062978720112394410),(680,307042983687456028022492430370),(685,138554573168874),(686,131957302051020),(687,138554371817693),(688,138554573168844),(711,70376529518642),(718,96218408689806),(721,76473708756678421285134516),(722,136355885252788),(723,138554908500148),(724,136355885326525),(729,4612167947020373565454),(730,119305602539624),(731,3948017606372419149838),(748,24181431311148993462222862),(749,576493741612023834),(751,3947868970543292350481),(754,69521425950599287017750671),(761,3473536),(767,1819525176280154224),(768,14351864145614343323654),(769,69521425946094037854437510),(770,14499438098204019736582),(771,14647012050793696149510),(772,14315123789751604543522),(773,14942159955973048975366),(774,15089733908562725388294),(775,576490992228941846),(776,1878033483897847834),(777,3449143),(778,197366028484630),(779,3514655),(780,3547451),(781,3383424),(784,3449113),(785,3547417),(786,3416349),(787,3547421),(791,68916963040791419587575953),(792,2351232),(793,14647165183078376472610),(794,14499591248083033849922),(795,3539072),(796,229255959691314),(797,16980467919),(803,166578159271950),(805,3547439),(806,8523373161384344993938),(807,3383607),(809,16624574905800796888285198),(812,3547447),(813,3121467),(814,157786093314074),(815,1139543209359564969),(818,108202661326189092844003375),(820,80273610948675),(821,14647165200672710262850),(822,2028448957264014187361744988487686),(823,1801510777770672240),(824,3318087),(825,3318097),(826,14942313105852063088706),(827,123315045737121698873409602),(829,80273610948709),(831,1035908187906162790),(832,3383631),(833,1292592473864527914),(835,2974031),(836,3514703),(841,1080944184179867760),(842,38690090862199362336251929),(844,3449175),(845,2941271),(846,3514711),(849,614088989837314325567086264472),(850,1085492869287567520),(853,3514715),(855,8412683685340961161351),(856,702641815480746012),(857,576493741612089370),(861,3449191),(862,2941056),(866,1288072928097067040),(867,2973999),(868,4280131072690821414986),(869,3481963),(870,238047958712342),(873,4722911480553876881456),(874,1116972981198831736),(876,1062978719843836074),(877,3481969),(878,2951834874649145196561),(880,114860719424489438734409757),(881,3416435),(882,1085497268072218825),(883,3039575),(884,1139548159443697845),(885,1053922586415644778),(887,247725469443760142),(888,3449209),(889,130307833077937),(890,9187505490932324892829),(891,16980074649),(893,576529479565672508),(894,3394534208924291514394),(896,114852675792873177769017395),(897,563012083009781840),(898,1135039612953428137),(899,68727597662268),(900,3440768),(901,3210003717241516040217),(902,2809984),(903,113813212414112),(904,72846340947973834312122568),(905,122408203798455938494070850),(909,1666390692912054322),(924,98967322034200),(939,999917878492373195),(940,2535600816102142132265419658395682),(953,8560329705972183711912),(954,576487143736950822),(956,819735405792378934),(958,102266662355002),(959,999913480378728519),(961,927821796849270862),(963,117659825143894),(965,4722758341122505392198),(966,7822338331537795268742),(968,12322906983028797079631),(970,1562793056464879630),(972,203421664575570),(974,1414199006430904349),(976,138550546071676),(977,1139548160517439669),(978,9335169523212539822280),(980,1116992771535577142),(982,1823994135250690054),(983,125359158263965),(984,8412715215490047869085),(985,13429788193594314203180),(988,1126002723327918234),(1002,9150548933144977547322),(1053,125359158403281),(1054,8634076139426289926282),(1055,1360113478899417105),(1056,1135039057694302232),(1057,2941231),(1058,157234122457110),(1059,132505648357536),(1060,63145348132532910933272062195906871378),(1061,544999334170386520),(1062,126456320278555),(1063,70376865300568),(1064,3481959),(1065,576519583088295974),(1066,3088512),(1067,74962256293719262832951494),(1068,972895730972352647),(1069,8523422700980246069390),(1070,68916963049800271264268430),(1071,576522881690370096),(1072,3547423),(1073,1058448728514674830),(1074,11142297321521979711530),(1075,3506304),(1076,2547840),(1077,2482463),(1078,1288077326143643680),(1079,157234122457102),(1080,11142315338119512449038),(1081,70376865300584),(1082,132506722082992),(1083,999917328803635350),(1084,1771099123350495248398),(1085,1139543212648366288),(1086,132506990739663),(1087,1044962122311065775),(1088,103914385932346),(1089,125356406628520),(1090,9187505491482147815581),(1091,188022327394326),(1092,963850593868234838),(1093,3481935),(1094,2744448),(1095,4722830401465389539342),(1096,15369183352),(1097,1085489570484134048),(1098,132506722099345),(1099,2842939),(1100,3416379),(1101,2580767),(1102,1121521666105204940),(1103,1134987379708313724),(1104,153825742750172195952898288667683769876514),(1105,1139536064547512480),(1106,1040449725382910154),(1107,1139536063943147673),(1108,139103523545288),(1109,3481903),(1110,2810167),(1111,157783609884694),(1112,139105000005852),(1113,2810143),(1114,3247018808625516986390),(1115,157785757507622),(1116,111225787635561995961163824),(1117,576486593645559822),(1118,4722830383871055749134),(1119,2810191),(1120,1040432131183337622),(1121,3416445),(1122,7896057741189812011054),(1123,6715335502891617730614),(1124,12550611068),(1125,14315123807345938333762),(1126,8855437073259412701341),(1127,139105000005820),(1128,16980361403),(1129,2048215),(1130,1139548157229023386),(1131,139100771663923),(1132,139100771664026),(1133,1062978718233223343),(1134,2580791),(1135,18136064257745605194104854),(1136,1414163272303042586),(1137,2048207),(1138,563012083009732650),(1139,3416411),(1140,2842967),(1141,414379550068752410),(1142,8523395679382549422222),(1143,8191322757010028044430),(1144,190221686333466),(1145,1135022013384884302),(1146,1139543211708653646),(1147,2951834876848168452110),(1148,1292577078822617102),(1149,9187528005075795230806),(1150,67103057766500568564629638),(1151,1085489020191482032),(1152,3247018808625516978190),(1153,1040432130981970062),(1154,13208413754460270542886),(1155,842269899086766219),(1156,1771099121151471960081),(1157,9150670557827942449320),(1158,1035913683047768091),(1159,1035930179346415643),(1160,70370891841550),(1161,132505715417264),(1162,138554573168849),(1163,896335691500381770113010188303),(1164,3449203),(1165,70730351734181270345859210),(1166,6494024117452704669832),(1167,1711436585998450748),(1168,1126003273485410347),(1169,70376865202264),(1170,138554371817676),(1171,137451504312474),(1172,4612231017761222754364),(1173,1364647315633487919),(1174,1666395640982986802),(1175,2170465435547780508135207559380998),(1176,11142315338119445266446),(1177,2941243),(1178,1666400589724663858),(1179,132506722107441),(1180,32340979549720044529565710),(1181,170428262178838),(1182,1085494517749383337),(1183,1085492868750647503),(1184,1139548159443116093),(1185,1126029114626760843),(1186,1126029114626662539),(1187,1139543212648317098),(1188,70372703862806),(1189,32644945066119525420056590),(1190,1139543212648267957),(1191,1666385743700254775),(1192,136355885293748),(1193,2213875031463086604326),(1194,96218677321870),(1195,13355929156954645553199),(1196,3416427),(1197,16980582641),(1198,128654538793115),(1199,1044962122311188519),(1200,1135020363916157006),(1201,132505916866767),(1202,1139548161054572731),(1203,83021718315040),(1204,14020088508102268911676),(1206,127008760782983),(1207,69521425950599287017750662),(1208,118211393167510),(1209,1139540462862303413),(1211,576519582752784426),(1212,999917328870465671),(1213,68916963067816319242567830),(1214,74962293209726508034818248),(1215,1103507267595632840),(1216,125358889951436),(1217,100067639099446),(1218,132506990534832),(1219,136904500256972),(1220,100615380688935),(1222,564567761451555793583522513031),(1223,8892330556458291241158),(1224,13872528072909483859993),(1225,51513710743392335486092576092712124438),(1226,14832787602),(1227,75264635363109006095352008),(1228,132505044336838),(1229,1062978719843958971),(1230,12148146336),(1231,995412079573180603),(1232,4722722299678954856473),(1233,9150431837357522288792),(1234,132506453704913),(1235,1135044010866049236),(1236,1040450275608486035),(1237,1130521717258764434),(1238,8191322725120096723079),(1239,122060287877280),(1240,9150584977338716651672),(1241,122060556279968),(1242,1139548160517677269),(1243,1085489020795486384),(1244,136905573990569),(1245,819734300642893839),(1246,819750799357165583),(1247,1288077324331466777),(1248,2842911),(1249,2213875024315052933134),(1250,122060556312721),(1251,8389599320),(1252,70374918864922),(1253,9335174022963473809568),(1254,247613398214211335395356065798),(1255,127007620407462),(1256,75566497644411818020651146),(1257,247718872373968910),(1258,247725469443735566),(1259,1288061930698883089),(1260,170430141227046),(1261,13356005721448725102666),(1262,1121528813870252208),(1263,414371851607998486),(1264,125358889861273),(1265,1558366974286356509),(1266,76171219020335037466517712),(1267,1126034609567867050),(1268,1288061931168702486),(1269,85772108693537),(1270,1139548160517644476),(1271,549710062648836089724047245398),(1272,576504186167099418),(1273,109960827576454),(1274,188569935560726),(1275,157783609982998),(1276,247725469443768342),(1277,1666400589724794962),(1278,396364598112100366),(1279,3247018808627060539418),(1280,576509136654090262),(1281,3408000),(1282,9335178537559492624589),(1283,576529479565672540),(1284,139103523430553),(1285,576509136654090295),(1286,170430141227058),(1287,576493191252230170),(1288,70372435574806),(1289,576508584750628889),(1290,999913480378728583),(1291,968389382498762887),(1292,122060220801225),(1293,132505044336775),(1294,1085497268072161446),(1295,69521425955105635693084872),(1296,69521425946094587946287304),(1297,75264635363109006095343816),(1298,136903963369680),(1299,1288077325875019802),(1300,130307027828941),(1301,13208413754460270772294),(1302,792729753094414482),(1303,15503999145),(1304,136904701657257),(1305,8560329705974331457736),(1306,1121530463808970968),(1307,1414189110826254383),(1308,71032878404550149388493005),(1309,8560329705974532849870),(1310,190221686227003),(1311,7302553858654636807934968194465862),(1312,100067437764751),(1313,9224435015574619799756),(1314,1126024713963167914),(1315,1085466478055383208),(1316,122060086575264),(1317,1126002723126485146),(1318,563012083009585200),(1319,1040450275608510671),(1320,1121528814205984976),(1321,1288072926284955665),(1322,9298280537015480721624),(1323,1130531065322496166),(1324,9224430486133851676826),(1325,1058449279075868826),(1326,1288077325875019805),(1327,626472622171585122908373622984),(1328,2914918868503589240846),(1329,70374918905882),(1330,8634116676221453066444),(1331,8634076139976448901318),(1332,9298244509318241714380),(1333,1012721393541574235948188811274),(1334,16617114724944771795730637837180223498),(1335,164715443065075300034506961113725666656290),(1336,1558314197728223261),(1337,1085489570752209041),(1338,122059549286545),(1339,128654538793103),(1340,9335178530961550278844),(1341,8191286724913870004363),(1342,508965587066789905),(1343,157239759601690),(1344,157236001480729),(1345,8486322025257252274310),(1346,9335178535359059763379),(1347,1040453574210543817),(1348,576508583206928409),(1349,70370891874326),(1350,1067423488015138896),(1351,856684733725530249477381898246),(1352,896312544523829383),(1353,8633913992245169733770),(1354,3394597274164025049110),(1355,190223900885021),(1356,70374918905885),(1357,1558304300445851707),(1358,1139540462862303419),(1359,76171514199764864455123160),(1360,9187564045425740382425),(1361,136903560331350),(1362,1044962122311000233),(1363,8892389111500186714283),(1364,100949475365900790123339790),(1365,4722929496602325114972),(1366,1135044011470029001),(1367,1932092624492707862),(1368,8670987650768647307402),(1369,75264524642109967228846280),(1370,1540279456911474713),(1371,2028456387322359833842423351623686),(1372,247614305093061503154592694290),(1373,203426094669906),(1374,139104597409979),(1375,4464503924086947323918),(1376,76473782548158868056817868),(1377,70370891898894),(1378,576504185160441873),(1379,14765645969),(1380,235851150450710),(1381,819740897712545817),(1382,576504185160417297),(1383,1288077323928805393),(1384,999917878961684563),(1385,1126003273485410331),(1386,3039579),(1387,9224218816401273946282),(1388,1135039612953878729),(1389,9224435015574619922637),(1390,576519582350196815),(1391,9335178537559157080281),(1392,576519582014627899),(1393,576529479901216860),(1394,1693419988130340905),(1395,14020088512500718198876),(1396,999917878962192582),(1397,15772401851),(1398,132503768924305),(1399,132506990485703),(1400,132506990485680),(1401,132506722107537),(1402,222108463186019),(1403,9150666051479267508390),(1404,103916064104594),(1405,9224214310052061986962),(1406,1139543212648243401),(1407,138555176919241),(1408,8892357586303600722080),(1409,999917878961135639),(1410,70376529608786),(1411,576524531159326802),(1412,247613398214211335395356139526),(1413,968376736504135827),(1414,1612416766616059942),(1415,108208048433055081739894822),(1416,8228090130622240235674),(1417,16980467934),(1418,8117409665079062012051),(1419,1288061932712206361),(1420,9335137998015416795348),(1421,118761685942470),(1422,1049465169229701263),(1423,576517383058546767),(1424,3039360),(1425,1288059731944095769),(1426,1085497268139327649),(1427,1044962122311327951),(1428,69521425959608685430431946),(1429,1612416773058814055),(1430,1040428282691272873),(1431,190221686292539),(1432,190229672329275),(1433,9335174029561080512725),(1434,157234122375182),(1435,851283146125410358),(1436,8191327264458281705673),(1437,118761685901513),(1438,8191291231262544846987),(1439,247614002861602096447494873094),(1440,1126003273486385299),(1441,13208413748962376736809),(1442,1288077325875019790),(1443,1914089222441812010),(1444,1612398074985767010),(1445,819750800968704143),(1446,544755278406032920444406988938),(1447,1026942225639629000),(1448,9298244509318241714379),(1449,8670969628123868012742),(1450,1253430),(1451,132506722107561),(1452,5111781311226121239412233716981960),(1453,132506990731433),(1454,414371851607916558),(1455,1026942225236975816),(1456,1040449725315375251),(1457,74962256293719262833090758),(1458,157232310493198),(1459,76473708779199721043886267),(1460,188022394642454),(1461,188022394642502),(1462,128658364219558),(1463,67133518578305132504567109716080394274),(1464,122060556337309),(1465,8191327264457341853834),(1466,1562796904956870678),(1467,98416425255046),(1468,9224214310052397531275),(1469,788210208669253766),(1470,8523413684433464967302),(1471,14942159963120948363279),(1472,1040455773166624934),(1473,69823804979453883109982342),(1474,1053942375476846643),(1475,8855274904080005603375),(1476,1666395639640449079),(1477,1360181098931675174),(1478,125908511481958),(1480,139100771729578),(1481,132505111232681),(1482,1121528813870399654),(1483,68916963067816868796694685),(1484,277328795044833386145847509058),(1485,76473745596116778052346016),(1486,8634121188615428358312),(1487,1049465171377447046),(1488,1126029114627170474),(1489,113259361722383),(1490,12322888959833724805134),(1491,576504186167099414),(1492,1540279456911474743),(1493,86445796998759650079014934),(1494,1080966175620202523),(1495,131951865233435),(1496,9298285045013624406186),(1497,163425616307353245215308726278),(1498,1026919682966675591),(1499,1026919682899566760),(1500,9224218816401273733266),(1501,56826413423925238221193362),(1502,842269349062525062),(1503,9224218816400871252138),(1504,9335169523759611076788),(1505,1135039612953886896),(1506,8523413693231168536710),(1507,1126002723327983786),(1508,11745444009),(1509,127008760971335),(1510,137451504312490),(1511,1085495068847669424),(1512,125358554357905),(1513,576519583088328746),(1514,126456052375686),(1515,1504261104783188038),(1516,1504261104783187982),(1517,8191277710015483584660),(1518,16711975047),(1519,8670987641421523443850),(1520,1067478470576758987),(1521,1134986279055695888),(1522,9298158931028374454428),(1523,7600878270131204579382),(1524,56826413423925238221193367),(1525,1035927977034801206),(1526,53198639723788536736989320),(1527,6530629319692057313297),(1528,247614305056168015007240699910),(1529,76171477306278366437310632),(1530,68915671597550781978534031),(1531,96768768680078),(1532,121505699700874),(1533,122608097337514),(1534,9224430507025579335855),(1535,8412566580757278351530),(1536,127008962691278),(1537,138553297805468),(1538,1135029165378240668),(1539,9335178535360402374844),(1540,999887086596071517),(1541,76171219011303095710113958),(1542,1040455770549117063),(1543,122060287508561),(1544,1053944579198673062),(1545,128655344132265),(1546,188030850195478),(1547,576504738070741006),(1548,576519581544865806),(1549,96768768688143),(1550,9224425981984065831083),(1551,8892357586303600754900),(1552,9335178535360469491900),(1553,1558304301116940314),(1554,569519521424225368697598492872),(1555,1117024664621359272),(1556,13355929156955920621615),(1557,1121523315976298665),(1558,255041945181199821217651351566),(1559,113813010899089),(1560,9150422813659485626426),(1561,9150404799260976144438),(1562,1117024664621293736),(1563,1080981022584717456),(1564,190221350682650),(1565,1135035757279961163),(1566,76473561182725833756344501),(1567,9335151511563212071100),(1568,1085489569477165209),(1569,132505177284623),(1570,441401147832811542),(1571,128104850071694),(1572,9298280541963685331113),(1573,16712024170),(1574,1085467577835462710),(1575,8486321995566612815926),(1576,68916963063313819462394016),(1577,8412715214940292087968),(1578,8412670175643402879144),(1579,927841582420713487),(1580,83568722632727),(1581,1855549574514278488),(1582,1711436585998188573),(1583,1612347497450889254),(1584,128106460790951),(1585,117657945169943),(1586,1026921332167008424),(1587,16174735535),(1588,132506990534825),(1589,13208337187767973437478),(1590,114912791191690),(1591,9224430508676457545932),(1592,8670974130622171512970),(1593,137454725931214),(1594,138554573168781),(1595,16175112368),(1596,9298194954321929101383),(1597,569519521350402341061121892486),(1598,792729752087707787),(1599,9298276032309361516649),(1600,9298240006267967332522),(1601,14020088508102268649501),(1602,9335137998015013798062),(1603,100953939941889616323723278),(1604,14020088512499308519453),(1605,9150639029324163661929),(1606,68915413334122701693993094),(1607,1026919682966675598),(1608,136351522816120),(1609,1558304300445851674),(1610,1135024761962668118),(1611,1630361895557521450),(1612,42041866001036290456351914142526087318),(1613,10470252679),(1614,8412566580757278351528),(1615,8892389116999019921579),(1616,15772344507),(1617,203417436569687),(1618,1026942225639727261),(1620,1135043457620181109),(1621,15235186856),(1622,125356406538407),(1623,1135039055613829232),(1624,1116978477884440669),(1625,190229135458330),(1626,188022394642457),(1627,9150548930945954291766),(1628,13872528070710125273191),(1629,1058449279075877039),(1630,111838994239001603929882651),(1631,1540297598852866070),(1632,1126003273486483626),(1633,127005338452137),(1634,1058472918575866025),(1635,1139513522210095258),(1636,576504187979350030),(1637,128654941421674),(1638,70372703862798),(1639,125356406562984),(1640,113261778632782),(1641,8486430115490425069607),(1642,8633913996085943459883),(1643,75264524642109965081100456),(1644,98967321968656),(1645,126455918166118),(1646,70372704051238),(1647,117659959230487),(1648,2914801762269296590870),(1649,1288072928097067030),(1650,157788307865629),(1651,102265050841115),(1652,12483526683),(1653,238048227287062),(1654,1139543212648169648),(1655,16711983320),(1656,100953940049923780578500622),(1657,103365838373009),(1658,12617900177),(1659,9150688561780017922200),(1660,1288055334098911249),(1662,113648325166628989158883414),(1663,7707939635849688871640516262543420),(1664,74962256293718159898493070),(1665,932341891634380939),(1666,8523413693231168536719),(1667,1139543212647907473),(1668,127008760971369),(1669,132506990280849),(1670,8892294512816187367510),(1671,118761148645521),(1672,8892380107599735521449),(1673,8412715215486826291345),(1674,9150666051479267893455),(1675,122060287901789),(1676,1396207703839662130),(1677,14362550358),(1678,66498447197162924592570512),(1679,41210571109022704484559849993750642832),(1680,1121528813870244016),(1681,1085485169819435024),(1682,70370489188366),(1683,9187505491482953482400),(1684,2213875024314650247182),(1685,1932076679426187289),(1686,8412715215490315976849),(1687,1139536064883073169),(1688,1026940026079535257),(1689,8412715217689608093903),(1690,576493741612130333),(1691,1026942775596359825),(1692,32439284269078),(1693,75264524628596969792864413),(1694,576493741612130330),(1695,14362796118),(1696,76473561101653341734576288),(1697,14362820694),(1698,1666400589724704818),(1699,1693419988130340967),(1700,8412557571359268733078),(1701,78623671582742),(1702,1734183115005916004366),(1703,932341891634348167),(1704,188022327369750),(1705,96768164479022),(1706,3288653839),(1707,936862535503691847),(1708,391843407506702362),(1709,576508584750481434),(1710,188031051685910),(1711,576504185160384529),(1712,190223900925981),(1713,932341341542989959),(1714,56220363850866126269710358),(1715,1288108114348269600),(1716,702640709861343247),(1717,1121523314097201318),(1718,14942159963120948437007),(1719,1288072927291637782),(1720,10551929466763308433433),(1721,139103590383803),(1722,157785824878614),(1723,1026919682362540187),(1724,1080943082922696719),(1725,70126220951324129169359015),(1726,9224425982534224298131),(1727,8634080632579617603758),(1728,8707921674062632747176),(1729,75566903472783638989717650),(1730,75566276287991481338495130),(1731,8228094636420958159018),(1732,3947959054629460983822),(1733,238046415110158),(1734,9224398960386234450074),(1735,8412719703144877326492),(1736,190767415140366),(1737,4722848400468722704410),(1739,1504317179809054734),(1740,2028448957264014187361745592467462),(1741,576529479565615196),(1742,76472970810329540158881946),(1743,134705476690088),(1744,12483518599),(1745,102266795638811),(1746,166029410197518),(1747,61147023406922231373257586619848196130),(1748,8154420235271450837128),(1749,8855491110951476633678),(1750,98967322066972),(1751,1139514620849135674),(1752,131953476305008),(1753,1666385744035799095),(1754,576529479901134930),(1755,1396172515172605999),(1756,127008760193063),(1757,190222692925451),(1758,1049464069583937707),(1759,13208350699117684908079),(1760,1630361895893065770),(1761,104581381609634147943546934),(1762,1288061931168702478),(1763,1053910490579599466),(1764,86446830016421184703684640),(1765,1859737),(1766,9335178535360402374837),(1767,1080963428250927248),(1768,927843781712404495),(1769,8855364976073895190575),(1770,130304208887976),(1771,1288131758478589966),(1772,4722722299677948223505),(1773,7895855029178331422735),(1774,72542412068313880431288347),(1775,11879653422),(1776,170430141259831),(1777,4612194957624565014554),(1778,10551929455767185498137),(1780,136351724142712),(1782,1139543212648358057),(1783,8855473044873370263623),(1785,136351925075995),(1786,1139536062601134248),(1787,837748699420811279),(1788,98967925956720),(1789,1135024761962430550),(1790,9298240005716868702286),(1792,3948017606372419125262),(1793,132503768899729),(1794,138550948364315),(1795,72846414748457629229113520),(1796,10552375358860546015254),(1797,64685131984449063639842838),(1798,9298212957725321977899),(1799,1085495068377850032),(1800,127008962789574),(1801,8523395679932774998166),(1802,9150666051479267631279),(1803,576527280341049432),(1804,69823878775441777262977166),(1805,837755301188075534),(1806,9298244509318174343337),(1807,1135039612953878697),(1809,916151800548483178192161341490),(1810,563016480049291293),(1812,9150512881256066572303),(1813,74961592134360418762358936),(1814,68727597400093),(1816,1134992876326314011),(1817,9298276027917355376768),(1818,72846193346999097450823833),(1819,157232109068302),(1820,10552672603039532548143),(1821,132503433379886),(1822,74962256293718160435437736),(1823,1134992876326101017),(1824,1080949679992348697),(1825,74962256307231708298010799),(1826,1116996623987441784),(1827,1288061930967343126),(1828,8412715211091732594841),(1829,8892357586303600296089),(1830,626472621470563790119025123488),(1832,1134990677102207000),(1833,9298240006267967332527),(1834,9150666052579115155622),(1836,1080949682677350433),(1837,1116971880478416921),(1839,130873931113153175547420686),(1840,16107626608),(1841,16644497528)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500260,get4 s2500260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c62188ed1745 0x281c23f8760827b 0xc5c1dc8543073e 0x2c9c27085830afe) (w 0x165417d85af09d6 0x1bb430b86891c72 0x266209fc61b10ce 0x4fa0ddc35d065e)) (q (w 0x2bac25c8187027a 0x5fc7198093012a 0x185c6eb413f8132 0x4f40b58e1a8517) (w 0x11fc64442eb830e 0x2541758e328a6b 0x5fc09f80990126 0x11c40dd8800827f))) (q (q (w 0x2d9431488e714e2 0x2bac4188cb10236 0x46406141bb8ede 0x1dbc09e81bb0fc2) (w 0x20e43db817f030e 0x254719816b027e 0x2d946d640c38126 0x4fe4338617051e)) (q (w 0x4fc1688aed0279 0xa5c39c816d0e0e 0xa3c6d687a108fe 0x38cc04a80c3052a) (w 0x34242d7413f8126 0x192c10d86ed0352 0x18dc09e82310c36 0x12e46548aed05fa)))) (q (q (q (w 0x38cc575828f05c2 0x1ce20ddc093052a 0x5a414b89c70202 0x49c433861710de) (w 0x12bc12689b685d7 0x1876621813d0962 0x187414782eb0ef9 0x4fc0dd828f0f42)) (q (w 0x24c04a80c3052a 0x25604c8e631c66 0x1d74390806f16c9 0x24c63380948187) (w 0x16ba04ac8d10127 0x13b451b846f0b0e 0x332c66d8c91024e 0x393423a877d1b62))) (q (q (w 0x1c2435586190de2 0xa5417a88670c6e 0x26404982fb051e 0xe6459f413f812a) (w 0x59406e84c50a8e 0x28ac2948443088a 0x385c08c8e471852 0x1ce46d681ef096e)) (q (w 0x36c46658cdb1922 0x256443386170efa 0x6ee38486bb1406 0x6ea175cb3b1151) (w 0xa3c14b829502fe 0x25404c82610826 0x5b40dd444582d6 0xa5c14a87391b5a))))) (q (q (q (q (w 0x111417e828f05de 0x9842098093027e 0x24c58980950132 0x33444d08dac827f) (w 0x58465f41bb8e72 0x110414b873882c3 0x1e1c6488cdb1c2e 0x111614782951b62)) (q (w 0xc5c2c8898909b9 0x1316217843307c6 0x4cc2018c3d19b5 0x2c4c255842f078e) (w 0x20544b888a9052a 0xf0401983488807 0x11cc1f388cb09ee 0x26041d9837306ba))) (q (q (w 0x19e419384030952 0x19c03486050c02 0x1fec30b86ab02ca 0x1c2406b80d901ba) (w 0x1cac5458acd10ce 0x204c40a874b121e 0x104c70b878f0fd6 0x61c0c2817f02d6)) (q (w 0xc9e04a8093088a 0xdac26e81a91525 0x260442e83b3062e 0x131403384a90892) (w 0x1b8c35d80d702ca 0x1c2454588010c2e 0x46456688671406 0x1f843b78731096e)))) (q (q (q (w 0xc9c410882b1062 0x4fc2228b13012a 0x61c0bf816b0126 0xa3c14a877c864f) (w 0xf0653e87d28693 0x8b21a4c0950691 0xc5c48281a905f6 0x211403380d70866)) (q (w 0x219c30b816b199a 0x10dc1a487090d76 0x4fe09f8445064e 0x2b3406b84030ff5) (w 0xd26487872b1516 0x1b8c35d80d70989 0x46450187091516 0x20c43f0876f096e))) (q (q (w 0x2c4c04a8349027e 0x5fc0b58093088a 0x4fe1938437030e 0x12b407a848507e1) (w 0xc5c21b84330856 0x332c25b8a2b1246 0x324438486bb09da 0x4fc147829519b6)) (q (w 0x398404984451626 0x23f45958dc881eb 0x2642fb83d10396 0x2eac0c3816b1626) (w 0x4fe0bf816b0132 0x359409f89e90ed1 0x35c07b86170d76 0x98464c88670e12)))))) (q (q (q (q (q (w 0x61c0bf816b0132 0x3de04a80f50126 0x266450d84270399 0xd8c1288cd1108e) (w 0x12dc294835d146e 0x2c4c66581ef19b6 0x18dc501861912b2 0x3dc14a828f0efa)) (q (w 0x254049809904c2 0x3d607a8c6701ea 0x3de14782e30b45 0x1f743ae83c10e41) (w 0x377410c413f8fbe 0x18dc30b864b02ca 0x2645d181ef10ce 0x1dac6ec872c839b))) (q (q (w 0x345409f81cd0ffa 0x5ac07a8b130972 0x984049818702fe 0xbf204ac0950132) (w 0x4fe24682ef1c9a 0x1df409f82970375 0xa3c25c82951a2a 0x25407b809904c2)) (q (w 0x25604980f51626 0x2c4c04a84b91c29 0x30a04ac09301ea 0x61c09e8ccd0c62) (w 0x264130816b02fe 0x24c07a809511a2 0x30c45486a48187 0x1404265809904c2)))) (q (q (q (w 0x25404985f70396 0x90c63240c381ea 0x72c14a84cb0186 0x24e04980950bee) (w 0x355a04ac3171455 0x17042a040c38772 0x3de055847281eb 0x4f60c781910b21)) (q (w 0x9120ddc0571679 0xfa438d41cd80fa 0x98652f8314848b 0xc24188838512f9) (w 0x982193ca67075e 0x2a121a4c30f0792 0x24fc1d743c184ea 0x15402686028807))) (q (q (w 0x11161d2836c884f 0x2672262c31710a5 0x258449645478af2 0x18760ee8cce8c07) (w 0x26b236fc22d045e 0x158429e471b8016 0x1ede02883b48ac3 0x2cea476c45119dd)) (q (w 0x113c1304905889e 0x132c5a842618892 0x1144130490f96b2 0x13342be492d87a2) (w 0x38445b1496b8996 0x2dcc0cc8b8092e3 0x2b7a4bac32f1352 0x262622889810712))))) (q (q (q (q (w 0x26024c5c1e70a7d 0x15544c049a186d2 0x113c4d088a512fa 0x8c411449a992c6) (w 0x113c4108314935b 0xe0c5324a1b88a2 0x144c4cb4a37914a 0x600080e28a27)) (q (w 0x1d0a071c2550505 0x67457b42838882 0x331c667419d8326 0x21ec64289470a1a) (w 0x10dc68b450d861a 0x297e18b8ae8932f 0x13fc27181d71891 0x293c5114a6599ae))) (q (q (w 0x114467784010816 0x288e0fb8a828817 0xc52542c34b0855 0x23744704adf903a) (w 0x17e441b48dd9276 0x308c4014b2b8bfa 0x942194b3d9066 0x17ec41a4b3f8052)) (q (w 0x17d40498b598bf2 0x21144e08b2e96c7 0xd8c09386fc971f 0x13246374bab83de) (w 0x22ee0d888ba9853 0x25f247fc38711fd 0x267261ec387071a 0x6b41434c49849a)))) (q (q (q (w 0xe1c1c7803a835b 0xe3e0bf88848077 0x276a595cb2b1071 0xf742584c6f86c6) (w 0x32660c184b09913 0x13240d184cb0ee5 0x32c64578162994f 0x33ee06380f10225)) (q (w 0xae2578c55315e1 0x17f43ff4d099136 0x17f44174d179002 0x5bc00a4d579062) (w 0x32260c38c889acb 0x365641585fd1051 0x37262fe83bf0e61 0x22a26ecc17b19e5))) (q (q (w 0x364454b4ddd889e 0x2cae5ac8b2a9b23 0x379e3b0816d0e85 0x1f346f5c11b1645) (w 0x1d826f8c7510ede 0x1ec45d4dff952e 0x1cac0d8871e9c23 0x4ac0ca8a2c9c2b)) (q (w 0x1741004e1b825a 0x1ff46d5852480bb 0x7046b54dab9006 0x38860ec84e69ad7) (w 0x389e096812b0f05 0x38be2008405143d 0x21225c5c2311715 0x1f2a424c8e71186))))))) (q (q (q (q (q (q (w 0x1f2a719c8290362 0x1c82708c8291c22 0x22bc6b74e4d80e2 0x393e0d888af81be) (w 0x333a72bc2e3180d 0x1e542364e5d8492 0x38bc612479586c6 0x25844004c25943e)) (q (w 0x14d432d879c9c5f 0x1ebc6528a868cb7 0x17d45e68d489ccb 0x399e08d8cb09a93) (w 0x2a041ae89c108e1 0x22d607088b49cd3 0x2c92735c22b0131 0x27d420d4b25899a))) (q (q (w 0x39b60d8865293eb 0x107a737c11d0df9 0x157c2c248b39166 0xc6c20f4e7183ba) (w 0x1f742db875c9ce7 0x3944fa45b78fa6 0x73e01381ce9ceb 0x59a73bc0731859)) (q (w 0xa8c5db4e7990c2 0x39f663b8e7b8552 0x39fe1eb85751485 0x2c761148b1d0455) (w 0x1fd440183e91bfd 0xd8c678880a9bff 0x21146734cf1873a 0x2aec2704ce782c6)))) (q (q (q (w 0x107c21b8317146a 0x18ac371869916d2 0xa6466f8ce70c52 0x5fc0c2841309fe) (w 0x1da255dc3e902d6 0x37fc63c831b152e 0x11b2740c3e90826 0x258c4cc847506ba)) (q (w 0x107c21b83171d02 0x18ac473869916d2 0xfa455d8ce70c52 0x2aee0b5817f12b6) (w 0x3a0635686190f39 0x104c55d829919bd 0xa640914abb830a 0x123a742cabb1d07))) (q (q (w 0x23fe2488c1f11fe 0x10044b18bdd066d 0xbec2d38a3511fe 0x10bc6778aad0546) (w 0x3a1424884510866 0x3e247fc95b02fe 0xfc4189829917ba 0xfc647f8185016e)) (q (w 0x28d466b827b1955 0xaa455683370532 0x256c248802d0856 0x3a0a742cabb1d06) (w 0x8347428e8788a2 0x90c73e4e859576 0xfc47428e7d8132 0x3e415180129d0b))))) (q (q (q (q (w 0x61401682a90532 0x25ac24983f111fe 0x2aec7418e8507a2 0x3632016cabb1d0e) (w 0x191c10c43f19aee 0x33bc2548b248c8f 0x35dc16348ff8996 0xbdc47f8ccf1106)) (q (w 0xb40bf82a90546 0x23fe2fd87a0805b 0xaa41518abb9b62 0x20341f48d90964b) (w 0x2b5a6c6c5fb0eda 0x36462e182e30546 0x170c17188cf1cf5 0x2a8a741c02d164a))) (q (q (w 0x1c45544aa38552 0x3a1e18d88869d0b 0x364415188cf199d 0x59a744c2e30552) (w 0xbec7414e8b80e2 0x1c6e012871a9d07 0x2cfe24a8b3f12e9 0xe7a746c8611d15)) (q (w 0x7bc2ec44838906 0x102c09945d986c6 0x26dc2584e8f879a 0x3a4e03d839e9d23) (w 0x19b274ac06f0c8d 0x384a057c3f7015e 0x26c0ab4e13892a 0x2fc4238409b895e)))) (q (q (q (w 0x3a662f385849d2f 0x322216cc2d90435 0x3c63e4e9b88be 0x1234178840898fb) (w 0x10261c0844485e3 0x65a222c239107d 0xeda0cbcd63010a 0x1714299483f9236)) (q (w 0x246e0e284e88a67 0x5a274ec02f107d 0x36e420f4e9f9166 0x36e630986990512) (w 0x2bc62a98af114f1 0x2a02750c68917b1 0x222c5eb4ea390c2 0x2d5e2858b569d4b))) (q (q (w 0x3a9e12c81191ab1 0x17b2754c3171d25 0x3aae2fa85a104ee 0x6d44738e9708dd) (w 0x337c5408cb10c52 0x20a42838a329d2f 0xc241b186c9096e 0x150c2ae882f0972)) (q (w 0x141e40683e90ffe 0xc5c2c586e7083d 0x76451884e7096a 0x1b9e25b88308d93) (w 0x1f2a518c9c108e5 0xa94149874f1d2e 0x36c4406881b0f2e 0x16fc19d85051052)))))) (q (q (q (q (q (w 0x125c2f188a91372 0x1ffc40e849108ea 0x26e46d845bf8926 0x35d45404e979d56) (w 0x10dc230874f01c2 0x35d6248880d1d2e 0x141e2ab85071b61 0x18ac41486991ce5)) (q (w 0x1f2c0778a270d92 0x2b7c6d8850f053a 0x16842cf83e90a0e 0x1ffc2df8d750b26) (w 0xa76248880d0926 0x29743a7829f0f95 0x14e4417429f9502 0x162c1ae8363096a))) (q (q (w 0x141e47386e308e6 0xfa42838629053d 0x5ac6b3429f8b26 0xdb61c1836c8a0f) (w 0x1a7a0fdc5c503f5 0x34646450f99d6 0x23e474545578022 0x17842fb459f80e2)) (q (w 0x1b2606f8d388b7f 0x23e631586131275 0x26e613b89b9199d 0x80c004808518f5) (w 0x4542374c8d83fe 0x2463d4ceb91ce 0x3a7a63dc20114ee 0x8a404c4d3987d2)))) (q (q (q (w 0x46c5188a5c9acf 0x2626bac3e914bb 0xfa473a4e73845e 0x136434d841a9ceb) (w 0x308a34dc1b101ca 0x22fc65f4e978d56 0x82c10382b69d5b 0x3ac62448a049d5f)) (q (w 0x1e524fac25913e9 0x5f4256479587d2 0x2fc41ce4eb3891a 0xc6434c888b0836) (w 0x167c315862d063a 0x1b725f8c07102ce 0x3540894a5f94be 0x3ad623a8c228227))) (q (q (w 0x108a0f4c89303d1 0x26275bc8a9094e 0x21ec40c4eb980f6 0x28c44374ebb8996) (w 0x365c2554ebd824e 0x380431684751116 0x221a75fc36302ca 0xe045214ec18d32)) (q (w 0x17a47174a438a72 0x3b0e1f48b050b26 0x28ce519834b09c1 0x1efc2b881c51359) (w 0x3b0c6d985430a5e 0x1b6c3848919096a 0x390c3df49ad8be6 0x8bc033816901de))))) (q (q (q (q (w 0xb442a18a789c87 0x79c2ed8dab0a4a 0x1f4c3fc89cf1c86 0x280c4ac88670c2e) (w 0x1efa4e7c7fd1a2e 0x273c0d481c513b2 0x12d41dc87ff135a 0x1c2430987d3024e)) (q (w 0x8d453749ad9a2e 0x15b42cb826f06ee 0x11cc2c882370ae2 0xfa45318543160a) (w 0x1b6c4d680991d86 0x17cc09386ab1232 0x1fdc3e988670e12 0x20043ff87810fca))) (q (q (w 0x8d625a83b91a2e 0x2c142c989651c5d 0x8d425a8d1707d2 0x124c24887f50932) (w 0x28bc28b42358bea 0x124411a8a3306a6 0x12dc76142358926 0x17cc36d856d0a86)) (q (w 0x12443fa85f50ffa 0x13b424c83b91a2e 0x20043ff82350ff6 0x2a3452143778926) (w 0xee468b85f506ee 0x1ffc11a87fb09da 0x8d425d84931002 0xdde66989d8846b)))) (q (q (q (w 0x1d822b6c7af0965 0x21224d6c48d1532 0x200c71783e90f32 0x1e663848a031232) (w 0x1efa424c4411569 0x1fd43868ba9052e 0x12ca386c4930922 0x1c363868437030a)) (q (w 0x1fd42fa89ad0f31 0x1e6623a84930922 0x1e643e981271391 0xfa4386849308ea) (w 0x345c24887f50e86 0x32fa11ac493046a 0x8d407088670d3a 0x345c24888010fea))) (q (q (w 0x311c27142358926 0x3342386caf71a0a 0x26b615487998546 0x138a11ac493046a) (w 0x1a7420f49cf896a 0x18e631c8a02945f 0x11dc2398dbb1b31 0xc7418c88e708f6)) (q (w 0xd8c3c58a0315ba 0x206453cc3e914df 0x12fc3c487e91852 0x19a453c4a8d8622) (w 0x2ec437581890cf6 0x333c0098011001a 0x17ec65587870b92 0x1e1c2fd8a8d1b62)))))))) (q (q (q (q (q (q (q (w 0x130458241899b62 0x6442944669898e 0xbfc537467b831a 0x19ec1f4878b0cd2) (w 0x19a61b18a0312b2 0x3a2a33dc07b02d1 0x61438b873501c2 0x107a537c16b030e)) (q (w 0x29e623981690732 0x3762546c1710e89 0x12ec5ef4a9985c2 0x262e4c58218956b) (w 0x7e41218bff177d 0x343459687869763 0xa9c64e4bff83f2 0xa9c0b687449853))) (q (q (w 0xb843c38c478ec6 0x5ac1268aed133a 0x171402e4d999a86 0x9c4493814d058e) (w 0x11d45554dab84f2 0x26c4058c951022 0x17f42fa85c50b86 0xbc421b8dfa8137)) (q (w 0xbc640788071a26 0x1ec10c886b02d1 0x2f340f382f1046a 0x1d8c6d581150136) (w 0x9e41188cdf02da 0x20344ce82410f56 0x203c15087451b32 0x5ac6a182df0546)))) (q (q (q (w 0xb84623409b9a7e 0x26c3c3824705fa 0x17a04dc16b1a86 0x333c660405f8916) (w 0x1c9468d8a8c85e3 0x170c178409b8136 0x17ec40788110546 0x77409188070bfa)) (q (w 0x31043d78e4a85e3 0x2a36493878690d7 0x44a06ac40d01a9 0xb32089c30b06a2) (w 0xa419a435185c2 0x311e16f8786881b 0x34fe2a285fb0df5 0x73e11581cf0451))) (q (q (w 0x264a6a1c07b0469 0x24424c9c64b0cb2 0x2f41344d9999be 0x36ee11a84aa9b57) (w 0x37ee69b8e9b1151 0x1e1c5458115124d 0x26c17e824705e2 0x232466f82e30b86)) (q (w 0xbc60c381230b92 0x26c32381e71981 0xad409182e30b86 0xad63d587250472) (w 0xbc415a88c919bd 0x1dca15ac1230b92 0x171452b84b903b2 0x369c6a18c0e85e3))))) (q (q (q (q (w 0x268c118826b0432 0x1114392818705fa 0x16ac4e384370886 0x1d142b187e70f0a) (w 0x1b6c31b864b1a36 0x20442fd87ab0be6 0x84c6cc4785856a 0x346c40885fb0136)) (q (w 0x202a464c2b50f56 0x48c2e282f105aa 0x20442fd85f30db6 0xa8c66742d5856a) (w 0x79c3c2880f0552 0x202446482d51982 0x1eac40387c10362 0x21a414342d58246))) (q (q (w 0x1f0468d82d519be 0xb5615a88110bf6 0xaa43b18e2d101d 0xb5416882e1188e) (w 0xad615a88110246 0x337a16ac1c71ac5 0x1f0414386db9a36 0x203a3c2c7090c26)) (q (w 0x23262fe88699546 0x331425d47858f0a 0x33160338d8a981f 0x23246b18acd0fe9) (w 0x1c9408a804d1112 0x23141208a591682 0x17140fc88630452 0xad410682af0136)))) (q (q (q (w 0x1e163c281a90246 0x26c46486db1515 0xaa466746db822a 0x168e60382750b46) (w 0x24d2444c2a91519 0x22244078ae708ca 0x168c40885450a4e 0x1c2437c86cb1232)) (q (w 0x79c464861b0be6 0x1b6c16582cd04a2 0x202c0918563100e 0x347c4d144658f0a) (w 0x1d8c68d8a9902fe 0x203c573847508fe 0x20442fa880b056a 0x1e1430d86f90b86))) (q (q (w 0x2a8c09184651192 0xad41548c46856b 0x1be467f44658246 0x1514232880f0c36) (w 0xb4417188110bf6 0x48c3c2880b056a 0x11962d08c06856b 0x8b42c183a709c9)) (q (w 0x1e1c68685030382 0xb9c4f3814a874f 0x7e44a3414b8b86 0x170c26a8bc08b43) (w 0x1b6e1b185268b47 0x7b23c2c5f30d96 0x9ec4b288a90a02 0x9ec4b24889874e)))))) (q (q (q (q (q (w 0x170c4038888918b 0x1a0c74548898486 0x202c04d88890fea 0x170c5df81e70b42) (w 0x90c17e81870e4a 0x1b3a341c54305c6 0x238c29287f51d1a 0x150c3418809096e)) (q (w 0x168c0f3872519be 0xb8c17e8bbf030e 0x170c04d82430dee 0xad440685a11016) (w 0x2f3a2d0c5ab0246 0x1a0e45484850a02 0x8b4272834b0819 0x103628181c1127a))) (q (q (w 0x20342d0895b101d 0xa8c1d345a1856a 0x203c27f8a351476 0x2ab41d38ab28d9f) (w 0x1b3c40785bb04f6 0xe9e15a880d0b42 0x2034367c2430b05 0xb444944889856a)) (q (w 0x48c2758577177e 0x23262a182b5101a 0x138444483ab1465 0x7e42e285410bee) (w 0x7e429d88c90246 0x20321d5c1230b8a 0x21aa29dc2b50486 0x13ac439486b82f2)))) (q (q (q (w 0xeac29d88899786 0x20341d385f9192a 0xe9e2d08811056a 0x20442fc81f91111) (w 0x2f240e743ab8486 0x203409183ab0486 0xe9e1d385a1056a 0x39ea1d5c5c51799)) (q (w 0x203c29dc243100e 0xe9e15a880d074e 0x203c15a853b1019 0x168440883a70b2a) (w 0x12ec1d58bfe874f 0x12e40fc82b5101a 0x168a1d3c123074e 0x48c2a9895b05c6))) (q (q (w 0xeae15a880d0972 0xa844718cdf1c15 0x17e409185c50136 0xe9c3d58a51101e) (w 0x12e425d82b5101a 0x330229dc3ab1022 0x48c25c85c50a5e 0x15fc118898a8b43)) (q (w 0x16bc1ce84eb06ba 0x219c376864b0d12 0x1c94039861b0c6e 0xee41e883df0fea) (w 0x20442e28c950bf2 0x168c151880e8b47 0xe9c3d585a10a76 0xeac25c82b5101a))))) (q (q (q (q (w 0x2d6c3c3453b8246 0x203429d8ad70a5e 0x12e42e284bb056a 0x17e437d453b8246) (w 0xaa42a1880f192a 0x14ec1688c4716b6 0x12ec15a880d0246 0x20321d5c3ab1022)) (q (w 0x268a29dc2b507be 0x1686170817f1a3a 0x8742d1c95f1011 0x150473f81e71176) (w 0x1cc1b1880b0b8a 0xc5c1ae87f50e4a 0x1c94039839d073e 0x219c32586890a76))) (q (q (w 0x1f0409187f50c6e 0xe9c3d582b5101a 0x20341e883b90756 0x1cc691453b856a) (w 0x79c37dc2310432 0xad4406894719da 0x22261d387ab0756 0xa8c464ccfd101d)) (q (w 0x24a627581e30f0e 0x186c37686fb0b06 0x21ca4afc6370c96 0x79c4af498b992a) (w 0x192c44482b5101a 0x1fd41d387ab0c6e 0x22f42d1495f8a76 0x168e1d083170436)))) (q (q (q (w 0x8c42d18af31bb5 0x15041ae89290b06 0x192c344888912be 0x186c31b88670dda) (w 0x20343e081230b8a 0x1fd429d83ab056a 0x24d22d1c3a70f56 0x335c12d880f07da)) (q (w 0x6ac0d78809125e 0x1cc135821b117a 0x92437d87250f0e 0x1f9c4028231049a) (w 0xeac15a880d0f82 0x1c2448c86370c96 0x2322444c3a70f56 0xd8c29184b711f6))) (q (q (w 0x160c2c084eb0a86 0xad440688111112 0x186c376880b0a76 0x1fd42d185f30d96) (w 0x78c60e82ac9113 0x256c2c186f71982 0x3ad2464c2e30b86 0x279c46c8965022a)) (q (w 0x92437d878703ce 0x48c44485c31192 0x202c29d82b5101a 0x219c35586370c96) (w 0xe9c3d587f50b46 0xb345a089ee8b47 0x288453b8a4114ae 0x311c24983b3142a))))))) (q (q (q (q (q (q (w 0x29a45a883090492 0x160c2d183a70246 0x146429d82b5101a 0x139452083b48df7) (w 0x48c24988d089cb 0x238a37dc5a30df6 0x48c37d880b0b8a 0x13ac4c545a38b46)) (q (w 0x20342d184ff101e 0x154c46446fb856a 0x203409185810df6 0x1bee29d83a7056a) (w 0x32523fac873101d 0x15dc3fa8593157a 0x203c27581230df6 0xad440685a309fe))) (q (q (w 0x202c35e8dbe8df7 0x33b45c589468d7b 0x18dc376864b1252 0x20240d886bd0c36) (w 0x14ec2d184eb0df6 0x1eac15a880d0f82 0x21a21d5c3ab074e 0x154c4ae453b8bf2)) (q (w 0x170c26a8bcd124e 0x14ec40883a70b47 0xeac15a880d0246 0x3c0298bb88d7b) (w 0x2f0456b85530402 0x170c4ad82e30d7a 0xe9c1d5853b1022 0x48e15a880d0246)))) (q (q (q (w 0xad6165895d0591 0xe9e1158c7d0115 0x1efc3e483e91925 0x1ab432c8de08757) (w 0x12ec64d850c8a77 0x146c3ad450d91fa 0x5ac0c3817f0e3e 0x1bee1c183ae8d7b)) (q (w 0xbf23c8c88d0f21 0x11d402d461d8c3a 0x1f064db84ae8f57 0xed43fac34d169d) (w 0x76466748698766 0x21ce115822d133a 0x1ec39787b50482 0x2226033881d00e2))) (q (q (w 0xed425787f50961 0x22243ff82350766 0x22d23fac067103a 0x222641a8441175e) (w 0x3a0c464c9df0fbd 0xca440680e11112 0x6143a7817f02d6 0x2322194c475062e)) (q (w 0xa642058e8319be 0xca418a88a91656 0x5ac40e84750706 0x1eca194c35d030a) (w 0x18644ac85231d5e 0x1b4426e86bf0d72 0x2a4c30084b70352 0x1a4c46880a50fbe))))) (q (q (q (q (w 0x2cac5ac836b105e 0x26044d083311052 0x22d4406832f08a2 0xca42558437175e) (w 0xecc1da835d062e 0x1ac3da87ff046a 0x1d3c037806900e2 0x61c0bf81850e5e)) (q (w 0x1e5c3f787f502d6 0x1ae03383b9103a 0x207424688851655 0x37745954329895e) (w 0x2402205c81d08a2 0x1d3c72c870f062e 0x10dc40e8461130e 0x1d3c73483ae8d73))) (q (q (w 0x2cac4548a09069a 0x1db45d7880d0d72 0x12c419484750816 0x1ae640e8493095e) (w 0x1afe23a8baf08e1 0x1ac3b68e4102c1 0x36c2368c83501c2 0x17b417e827b03ba)) (q (w 0x123417783290bea 0xee459586d10653 0xa841538db08da3 0x36c2368c6d10e9e) (w 0xa7c2f582ed0552 0x2ebc1558e59053a 0x1db440e89cb0bea 0x104c72c8d8c8e1f)))) (q (q (q (w 0x1b4438788370556 0xee403586b90ffe 0xee41948b248d73 0x1d3a194c6d10d72) (w 0x102c25846b98556 0x2032205c491095e 0xca61dc840b0652 0x15442f7820b0f55)) (q (w 0x14a429283750a86 0x1ed40fc882f096e 0x79c08a81b50362 0x2e441658287035a) (w 0x256430982e30b86 0x18a431587df0c4a 0x59c128825504b2 0x1e5c3f780df0dde))) (q (q (w 0x2ce43ff41ad9036 0x12ac75f84851152 0x39843e541b5903a 0x2d643a7876d035a) (w 0x6140c3872f1656 0x6b6035816b02fe 0x25c43ff83171b11 0x20bc25c81b51a2a)) (q (w 0x6d64688b13175a 0x20340b0c0e102c1 0x6b441481b50417 0x1db40b5806b0772) (w 0x20d40c2874f02fe 0x124410541ad9656 0xb4469441b58eda 0x20d40da81ac8417)))))) (q (q (q (q (q (w 0x1d3c0bf816b00d6 0x51a0d6c329030a 0x19d40dac0c507ee 0x106c4808373067a) (w 0x203421b898701c2 0x1afc2ff8a250956 0x207440d87ef0b92 0x16ac0c2874f0772)) (q (w 0x61c3978059035a 0x1a6431488e70c4a 0x1db408b81650c56 0xca4035816b02fe) (w 0x102e23a847087ef 0x1db408b847f08e1 0x102c51246d182fe 0x203414f85e88817))) (q (q (w 0x28942fa8235053a 0x1b4441b86bf07ee 0x45c0b2862911ce 0x1db40b5806b0772) (w 0xa760d6832902fe 0xa7e1a1833d1201 0xdcc1dd89871b75 0x6d21a1c3b9103a)) (q (w 0x10ec082841b011e 0xa7c1a18675018a 0x1afc512880d01c2 0xee440d87ef0bfe) (w 0x5fc3b681870e5e 0x6b42d581850e9e 0x188431488e70c4a 0x5ac0b2862b0d32)))) (q (q (q (w 0x4121a1c32900d6 0x11c21fbc0e10876 0x239c0bf876d0902 0x1ac0b581650c52) (w 0x102e205880c8903 0x59431488e70772 0x1ac194816b035a 0x41420a8a968d7f)) (q (w 0x172c0a2410581c2 0x304082808f028e 0x298435f831d0c02 0x18d4465868f0786) (w 0x1cbc40d87970fde 0x1d3c0bf876d030e 0x239c312829d030a 0x59431586210c52))) (q (q (w 0xd0c240806b02d6 0xa7c205408f8652 0x59431488e70772 0x23c1bd84708183) (w 0x59431488e70182 0x6143a7816b00d6 0xfda047c1ad0652 0x18043358031018a)) (q (w 0x23a060c68d0d22 0x23e194817f175e 0x416194817f175d 0x19ba0a2c0e11d3d) (w 0x11bc2e483e7060e 0x5fc40d87ef1806 0x239c04783750b56 0x5ac08281650c52))))) (q (q (q (q (w 0x11d419d832900d6 0x6b422e83b90956 0xd0e0708d38853b 0x124411a880d072e) (w 0x23c0c2874f053a 0xa76194806b020a 0x124451284511849 0xd0e1a1880c87ef)) (q (w 0xee41ca839707ee 0x23c0d681850e9e 0xa74194806b020a 0x17fc1f58a968817) (w 0xa7c1e186730182 0xf0e45485128183 0x3044068a2508a2 0x206c3cb87ef0816))) (q (q (w 0x61c39783b9103a 0x6143a7817f0eda 0x23c1ba81ad0b56 0x18ac310862911ce) (w 0x1ac0b5810502ca 0x203214ec29d0652 0xef414f87ff114a 0x304406440b8772)) (q (w 0x1e5c3f787ff114a 0x61c39783b91036 0x6143a7817f0eda 0xdd41ae81ad0b56) (w 0x188431488e7011e 0x5ac08281650c56 0x30614e832900d6 0xc1c3508447020d)))) (q (q (q (w 0x11bc54783e701ba 0xd0c2098a2508ea 0xa7420580c1072e 0xee440d87970fde) (w 0x5fc3b681870e5e 0x6b42d581850e9e 0x239c047837506ba 0x59431586210c52)) (q (w 0xca4035816b020a 0x2e6419d83c28183 0x114423a8147018a 0x207440d87ef144a) (w 0xdd40d681850e9e 0x4140b286290c4a 0x1db402c806b02d6 0xee4060872f02fe))) (q (q (w 0x3160478329030e 0x2e640da843b0835 0x31440680e1053e 0x6143a7881b0fde) (w 0x18a4312808f06ea 0x4140b2862b0d32 0x30402c806b02d6 0x61c397817f0eda)) (q (w 0x30404783650652 0x203418b8144818b 0x2e6445281b5075e 0x102c1b287ff046a) (w 0x18940608059018a 0xdd408281650c52 0x1db43a7808f06ba 0x61c0bf81850e5e))))))))) (q (q (q (q (q (q (q (q (w 0x1fbc035832902d6 0xda02cc3b91036 0x76404b80210222 0x12c41ad84e7076a) (w 0x124c22e85050656 0xde2fa81748043 0x1a4a035c291199d 0x24a047c12b025a)) (q (w 0x1aac61c40978532 0x20cc23f876a8183 0x37615083f0818b 0x157a082c1270fbd) (w 0x96450741118bce 0x51e6728dea828b 0x96458b889b0f39 0xa462fd8866836b))) (q (q (w 0x107214ec23f1659 0xa7e22080e50a1e 0x1fb2183c5c106dd 0xca618083050a46) (w 0xd0e4458d97095d 0x21ea1adc0df1291 0x21e21cbcced03be 0x5e425743af80de)) (q (w 0x75c43143c3891a 0x361a1f8c1f90456 0x2f02205c5ed13ce 0x2cb455a414b8296) (w 0x7e411e808300fa 0x9c430e441d87e2 0x10260288408888f 0x120622d845f0f49)))) (q (q (q (w 0x143e07788b31689 0x290a2e5c83b136d 0xac22f3c5f5122a 0x5f469342b18976) (w 0x228a2ffc7af14ea 0x129459946359736 0x12241b7466f8266 0x18d624986348ce7)) (q (w 0x31da346c1f90db1 0xd8c47b468f8486 0x1afe0b589668d43 0xe7a368ccef1a59) (w 0x4cc44246d9877e 0x3a22387c7bf046a 0x170c4b0479d8b86 0x14c48184268f57))) (q (q (w 0xedc1c083b4884f 0x36c42fe8c908703 0xa543dac28f0f67 0x218e04b82990feb) (w 0x1a8a43dcbef05f9 0x25446a084a31bba 0x228c453828f1626 0x1ed404b488985fa)) (q (w 0x17e46f447b5852a 0x226c14787a09137 0x22ce2fc87a09137 0xa6444d48b59922) (w 0x22204bc295012e 0x4641d748c992da 0xecc18385f6875f 0xeb456388fc860f))))) (q (q (q (q (w 0x2b1c46446738ce6 0x26641a788a90a2a 0x3400883070ce6 0x256c0f685810ab2) (w 0xa3c1e8896b0972 0xbd44444307852a 0x25ac4ad830705f6 0x4a4454430787a2)) (q (w 0xf444b588a3095e 0x25c58983068253 0xa54668409790c6 0x25e04b8307851e) (w 0x25a339c5f91001 0xc1a04bc86318ce 0x391204bc0970926 0x226a183c2df1166))) (q (q (w 0x34445e74863852a 0x226e28585829113 0x2592459c4491435 0xf3401048c98b86) (w 0x23de2e08c208043 0x379247dc5c517f9 0x5f402f48fd82da 0x240e2fc899080bf)) (q (w 0x4a22e5cc770b95 0xb8c18341298926 0x24a64b589e4860f 0x29524a3c96b12f9) (w 0x12544ba495d99de 0x25861e889a892bf 0x2b024b2c3091879 0x78c73849678b82)))) (q (q (q (w 0x25d62488c5292e3 0x1202089c3550225 0x134213448188c2 0x25f62fd8aaa884f) (w 0x1b4a317c4910c5d 0x170c72b46d38bfa 0x2be18180ae9317 0x10324c8c5c51761)) (q (w 0x1f14387440d847e 0x4fe0bf813e8e1f 0x2289ccef0a25 0x7e411540018006) (w 0x26865928b2a8007 0x25924d4c5fd1c2d 0x33bc4dc49658622 0x26e62fc8ae2936f))) (q (q (w 0x582213c009084d 0x1704578416182da 0x102e2e1840a93bf 0x30924c4c4a31311) (w 0x1400049e58922 0x1618b841e8003 0x5de15081770c39 0x6b24f7c17f0959)) (q (w 0x4643f04a1b9b92 0x28865d685fd0ede 0x289639885fd0e5d 0x12142ee88891215) (w 0x1d8a444c6830912 0x242e248817f14de 0x1c9438b8ea30c6d 0x2d944854a358e2a)))))) (q (q (q (q (q (w 0x28ee318890b82d6 0x61404b8a3500e2 0x24c248818702fe 0x1dbc5388830946b) (w 0x5844084a559072 0x296641c87530ee2 0x1cc2537c8631469 0x2fc2538c7330bf2)) (q (w 0x206c3cb844101c2 0x29de2fe8a250e9e 0x128414783971b01 0x29dc2a98c731626) (w 0x6140b58097072a 0xe5e53785c1030e 0x154c17c8eb70bdd 0xee450d8ebb19da))) (q (q (w 0x14640c38097072a 0xe5e1cb8a6f0b82 0x2ebc0d686a1105d 0x20342488b12835b) (w 0xe5e2fe8a6f072e 0x25345898b5b1b01 0x31cc4b38eb70976 0x17041cb85531d62)) (q (w 0xe5e5378097072a 0x1e1c6d681610e71 0x1244147829502c3 0x17dc350c17f030a) (w 0x12a42ac8392951b 0x2604444837100c2 0x443be81271d7e 0x25c1ca81611996)))) (q (q (q (w 0x61c0bf818502d6 0x29bc0e584cb0b86 0x1a841cb82fb051e 0xe5c0d68295151a) (w 0x5fc0b580970bfa 0x28ec04940619cc6 0x3192030c09700c2 0x28d45128243037a)) (q (w 0x1ec038871d0e52 0x25c0c3806100ce 0x1ec71d87f480c3 0x33620d6c061012e) (w 0xa5414781bd80e2 0x11044d44371812e 0x1e1c0e28749102a 0xa5c7318e3b1b62))) (q (q (w 0x9044ce822d176e 0x24c2488067041a 0x1841b88295035a 0xa320d6c0971d72) (w 0x32b4006888301f6 0x3ee248896b0026 0x1df45898bab1995 0x12bc18388b508ea)) (q (w 0xa5404b80fb0126 0x2bb4168899d07be 0x18471d824d052e 0x1f842fc87e2851b) (w 0x38c42fc876e86e3 0x5847314393823a 0x124414a81ad051e 0x58643182970126))))) (q (q (q (q (w 0x7bc38582d110f5 0x8343be8c851996 0x37d21cbc1731956 0x3ad2350c2e31ae6) (w 0xee432184af11ce 0xd0a2ecc5d910e2 0xadc737866108ea 0x176411882fd05a2)) (q (w 0x1e1c1b181ef0922 0x32141cb811d1996 0xa5c39c86a10efa 0xa3c66c8cab1b5a) (w 0xa3414a81ad02c2 0x25c0308e3b041a 0xbbc45a85da82c3 0x5c42ef434385a2))) (q (q (w 0xbf414b82310e72 0x336471d81ef0686 0xa540b0828f051a 0x31cc008434380c2) (w 0x24c1cbc5f518e2 0x25c1ca8c85116a 0xa3c6558e3b041a 0xd0a2ecc061052a)) (q (w 0x1df42ec8ccb024e 0x213a1a1c295051e 0x32a407d86371cbe 0x22d411887390126) (w 0xb8435082fd052e 0xa3c66c8c910686 0x18414a828d02c2 0x12440c44061835a)))) (q (q (q (w 0x1ecc3d0809316c6 0x18404b83950d42 0x332a07dc28f052a 0x25c1ca828f072e) (w 0x2b843c34161852a 0x18404b87b30efa 0x584147849101f6 0x17f43b64097852a)) (q (w 0x17f43f040fb8ede 0x25c3da41618fbe 0x17ec3b6406180c2 0xa6403040978ee2) (w 0x6264a283f080c3 0x2f7a0d6c3c11105 0x36f42be41898312 0x2e842aa8a430b02))) (q (q (w 0x4c40248156851b 0x75c70e4049826a 0x77c59641318392 0x49c3e94135954a) (w 0x75e09389c28393 0x32c2147c0df1a99 0x3c045429581be 0x46c3ad42978016)) (q (w 0xa3614689668533 0xe72097c5f5025d 0x1d0a1a1c5230d0e 0xd6e3df87d306b6) (w 0xfc22ecc07b0ffd 0x176e0b3809900ce 0x54205fc0f1017d 0x8fc44140498092))))))) (q (q (q (q (q (q (w 0x65e0cb822e8bbf 0x6ea343c1790965 0x113c255470b87a2 0x22b420f471d928e) (w 0x37bc3ff47b58512 0x218e07787c68feb 0x1c46202883b0e21 0x226a41dc0610245)) (q (w 0x2f9c4314871847e 0x21ee20d84191752 0x17fa444c5951a7d 0x2d3a442c88507ba) (w 0x30bc6878d371d36 0xf7c466489b8926 0x26cc4bf48ad97a2 0x22b24a2c48d1d66))) (q (q (w 0x29d44ba898107a6 0x15f42ee8928915b 0x4cc3db88a492ff 0x1ede1978a4f0802) (w 0x270e27f8711153d 0x225e207889711c1 0x279232dc2590cb5 0x2a0251ac451108e)) (q (w 0x35943584a3b9382 0x9041538bb694df 0x192546ccf305da 0x78405080a300fa) (w 0xbb4546873917a2 0x12142468cf30482 0x5bc6d640658912 0xa9c1508cd90143)))) (q (q (q (w 0x1572051c48d13d6 0x2a3e2fa85c11452 0x22a42dc82f50be1 0x1f222dcc5050996) (w 0x1f2c3ad871f14fa 0x1fc4450883094fb 0x13b427884ef0f36 0x13c62b985710986)) (q (w 0x22861f48b75081d 0x1d744938d9d1b09 0x17d408a811b024e 0x6f46684aa383ba) (w 0x12343b388a8954b 0x124453188069557 0x3f406a80349567 0x1840098cd9001a))) (q (q (w 0x6f47008cca806b 0xd4046839719a2 0x123423a84910926 0x22a415382a1092e) (w 0x2363508ce8806b 0x25ac67787b31565 0x11d4153808d006a 0xa8424b8499091a)) (q (w 0x1ecc3478a8c806b 0x1ec50180990556 0x308c66c8b5d11ce 0x284077877d06c6) (w 0x33444c186a11996 0x48c23a8493072e 0xa9c046849100c2 0x123424d82a1006a))))) (q (q (q (q (w 0x1cb40b7876a806b 0x1ec032873a811b 0x5a442489eb1bce 0x1a9c430869902c6) (w 0x48c23a846f0d5a 0x126c01a806119be 0xfa42498491091a 0x19624880610246)) (q (w 0x11d4032865d1be1 0x2a8c15180610246 0x26742488035034a 0x2e3a050c48d0936) (w 0x1d443f080d582da 0x33a403283e90ede 0x68c15489a3133e 0x18466f812308ea))) (q (q (w 0x122424d80350142 0x196248848d090a 0x36b43be83e901a9 0x28403286a10e72) (w 0x1244030812319be 0xd601a848d08ea 0x20ea032cd710bb5 0x39aa050c4911512)) (q (w 0x1c7a06ac06700f6 0x3bc30b87bf14a6 0x388207eca8b10ce 0x140c1dc8e93062e) (w 0x3a9a24bc249127a 0x1d843e987bf1bce 0x184248883b0926 0x23e465f87cc8937)))) (q (q (q (w 0x176e315869900c2 0x391a32ec1a909cd 0xe640b448498bb6 0x176c29d829f08e6) (w 0x21243b7875b07d2 0x341c4f5429f80c2 0x14ec54d8ce70e9a 0xa7c39e83e911f2)) (q (w 0x18466f8ce91076 0x256c153849b0922 0x27fc1cc8a5c853f 0x1eec1f4816d13fa) (w 0xa7c39f875d1862 0x184248883b12b6 0xa7e153849b19d2 0x5b405082a902c1))) (q (q (w 0xa9c674873f0eba 0x96450940a1853e 0x176c47e80fb0eb6 0xa9c66f883b0552) (w 0x34f22edc49100c2 0x17f45978ce70286 0x1d441f488f90a76 0x176c39a874f0e7a)) (q (w 0x337c14f80a10552 0x20ec6748061054e 0x2a6a050c1dd0922 0x50e1f4824515aa) (w 0x332c5e2867f04b2 0x4c00689830efa 0x32ac66883970022 0x22c424982a1195a)))))) (q (q (q (q (q (w 0x124441d85f5006a 0x20ea14fc0a100c2 0xa7c24d84910286 0x270454d414384b2) (w 0x1d2c1f487691646 0x5a430886288bb7 0x2a4c04c807b03de 0x176c6828bc50012)) (q (w 0x33a441d84930286 0x126c248806119be 0x209a0a1c4b9053e 0x1a646dc841f0636) (w 0x2c8c12c83e90c56 0x33a40a1874d0ed6 0x12440308cdf1076 0x50e25c829f0936))) (q (q (w 0x1cf43ad8a3b0755 0x124441d84930286 0x50e14f8ce900c2 0x106c6198eab072d) (w 0x2a041f4862b0d32 0x2e222edc73d0eb6 0x1b8c44c88e11282 0x21262fa86290c23)) (q (w 0x19c03d859d0131 0x33a4673816913d6 0x50c42485da8b3b 0x33a441d80350926) (w 0x337c24d859d0142 0x50e14f849100c2 0x32fc3f08eab0ef9 0x18ac34c81430e7e)))) (q (q (q (w 0x28441d80350b3a 0x126c248806119be 0x5b46584143853e 0x1cfc3ae87bb0937) (w 0x12440308cdf19d2 0x16760a181a9053e 0x96430886510511 0x20ec67485f5006a)) (q (w 0xa7c248806119be 0x50e2ce81430352 0x176c72389c10755 0x16740a1873d0eb6) (w 0x33a4050829f19be 0x20ec01a849300c2 0x69c58240a18922 0x18417789a28287))) (q (q (w 0xe5c37984b2853f 0x17b40ee85bb0546 0xbbc0bf82fd0bde 0x167601a84930bea) (w 0xa7a2ddc6e31711 0x5fc2ce85ed04f6 0x28401a85f505de 0x16940698048853f)) (q (w 0xa8415385ed0026 0xd445882ef0b3a 0x28414f81790bea 0x2864468cf08093) (w 0xb2214fc0b707e5 0x363c0d68ccf1b5e 0xfce15785f51162 0x12401a81030552))))) (q (q (q (q (w 0x17d460781888207 0x176e75484e68b3b 0x102e03082e30815 0x20d22f7c049006a) (w 0x286c3238a770472 0x2e8c73c8637144a 0x5ac0c2818719be 0xb8c30e81230132)) (q (w 0x16742f781e700c2 0xd4458849307e6 0x124408180490bea 0x17d401a88c5046a) (w 0xb8c5b343f38092 0x12401a83f31192 0x2fdc15643f38206 0x33d4121829704f6))) (q (q (w 0x124c2fa82b5025e 0x12845c9412f80c2 0x6b41e082490c3a 0x6b62fa80351162) (w 0x1840978dd90b41 0x6b437b85f5056a 0xfcc50280490816 0x17d401a85ed0206)) (q (w 0x12ea024c04905c6 0x259c4a68d811bda 0xfcc50280490aa6 0x17d401a88b10926) (w 0x2d143ad40358206 0x3bc3e6404996ca 0x170c01a85f68207 0x6b601a8b12825f)))) (q (q (q (w 0xfa45318ad30c71 0x309c61a84b08783 0x102e47c8ce687e7 0x1444af459d8eba) (w 0x14642c88a5076a 0x103a00fc01f09ad 0x16861f48b6911d2 0xdd61ba837d0a45)) (q (w 0xdf63ee84b70fb5 0x2a9a2f7cbeb0f91 0x1aec33246118442 0xe8445d87090a42) (w 0x7d2290c31b111a 0x1eb409381f58c82 0x22f46928205024a 0x2b6c4b346419176))) (q (q (w 0x19b2328c5c10aa6 0xf9c64b8045063e 0xe841ba833d07da 0x2f6456e84b71846) (w 0x17cc365888b06c6 0x2ab21bac8670d56 0x14ec597466d88ba 0x13ac5a4453b87d2)) (q (w 0x2f4c2a2882c8def 0xd5c42348498a4e 0x2012288c5110a2a 0x130626384c11946) (w 0x20163988d450e65 0x21664078cb50ea1 0xe0e1c383831429 0x23163a98e05137d)))))))) (q (q (q (q (q (q (w 0x288a474c93f064d 0x37ea47ec009010a 0x71c6804941806a 0x3954271499f92da) (w 0xd640f285169383 0x1d641368b6e83cb 0x17f42d78cb909f2 0x153433a854f0b2a)) (q (w 0x1c2438389b91232 0x17f43af87550eca 0x16c21acc59512fa 0x17f442a85950bfa) (w 0x13dc2d744f98ede 0x6145f2454f8bfa 0x110c3b187350922 0x153c1ac83f50872))) (q (q (w 0x13e421b861b0dda 0x1dbc2ca85c90bfa 0x110e21b89c686b3 0x2bd227cc1851811) (w 0x107c58287130636 0x11ec33483e916d2 0x8d4248876301de 0x1d94030875b09f2)) (q (w 0xd642ca85630ebe 0x1dbc2fe88670d3a 0x1d8419784e689f3 0x37c1438e8b0352) (w 0x185c0b581870e2e 0x1da431b865910ce 0x1bb42d784eb1972 0x12b42ca85fd0c36)))) (q (q (q (w 0x1cd422087630922 0x271c21b835908ea 0x1d6a1acc76f09f2 0x12b21acc35900c2) (w 0x27d227cc4af1a62 0x47461c454f87d2 0x2e522d8c73f06c6 0x1aba33accad1956)) (q (w 0x2e0c5a586af8056 0xe0418a47139702 0x1d6622884b08eab 0x1d523afca85143d) (w 0x50a3aac32f171a 0x182c4e686b50b36 0x107a0a1c36506c6 0x189c34c814901fe))) (q (q (w 0x23ac23786ad0d4e 0xbe464e40ff87d2 0x64464b87928293 0x30a417e459b831a) (w 0xcbc112883e8c4f 0x78c5db46a79702 0x32423b2cc77133a 0x1d4242ac99d03c6)) (q (w 0x27d612c82a10dde 0x22b24ffc0850da9 0x64429248ad82fa 0x1bc6a64a05831a) (w 0x171451b86a29427 0x12bc16f82a11982 0x251461f4a1b8926 0xd42578a7517a2))))) (q (q (q (q (w 0x170c46a4a23891a 0x28ee06f8e9491ab 0x27de06f89f71645 0xb1a52ec16f19f1) (w 0x261a0bbc2e102ee 0x380a53bc4ad138a 0x6ac2a84a8185c2 0xb4c16b8957043a)) (q (w 0x75c4ac88ab08fa 0x1ec314862d1c02 0xb4e08e81ef0d8a 0xeba16bc3170cb9) (w 0x371431688ab05b2 0x2444365891685b3 0x1f04423447d8be6 0x197674884ae8aa3))) (q (q (w 0x15b62308aad0ad9 0x1aac09080f71515 0x87c5e140f790ce 0x124c0c284f88d8b) (w 0x124c43484b08f83 0x245e0ed8c1090d3 0xfae1f580e914f1 0x103414e8503193d)) (q (w 0x15c41f423f847e 0x13fc5e14057876e 0x8b463083b4881b 0x263a542c58314f3) (w 0xf1c5a9432b8656 0x1edc4c6895e931f 0x26044ba84ad07c2 0x2a3c2dc85168f6f)))) (q (q (q (w 0x114412e45b9950e 0x224c3d7425d8b72 0x257e0c28e488b73 0x2c72544c2510a65) (w 0x5c47454a8d8aee 0x4ec09c891e951f 0x1e94728884a8273 0x22943a587510e92)) (q (w 0x2604227843706d2 0x1d0c22884490e92 0x21443bf8a2a8277 0x4cc24885fd0be6) (w 0x1d4422487490e86 0x271c3a9477f88a2 0x1d443a48349123f 0x8c41078d668693))) (q (q (w 0x81c0d4833d09e2 0x1364515852303ce 0x2144365801f12ee 0x16642cb835d0dae) (w 0x212c3bf861b0be6 0xd243a785fd09da 0x104c3a3874b096e 0x11443a8844f086e)) (q (w 0x1d243a1898106e6 0x184520401f8e9a 0x12e468a8b811c0e 0x4cc00f8e1908a2) (w 0x7e3a487430892 0x1d3a107c96512c1 0xda4452820f0276 0x11443a18133003e)))))) (q (q (q (q (q (w 0x7e22487491302 0x4ee22884430ea1 0x112409d87a50ea5 0x4ee227874908a2) (w 0x10dc46985c3123d 0x3a92107c4510ea2 0xefc42b85f3062e 0x1cea1a4c5630bfa)) (q (w 0x5fc121873505a6 0x1564352858102d6 0x12e41a4874f134a 0x1844e2873d0e2a) (w 0x11244c084910e6e 0x7c3a684510ea2 0x172409d820f0e7e 0x7e22787491152))) (q (q (w 0x4ec10785c711a5 0x12e41a4401f803e 0x83e23f89b88277 0x13b4169c5fd0b69) (w 0x1d2c22887510e9e 0x7c1304349803e 0x11241a489a508a2 0x17e442742618e92)) (q (w 0x98421b87510ea6 0x9843a9859508a2 0x1d42130c4510ea2 0x90c5e143498b2a) (w 0x35c262843289e3 0x13c439d81b1050e 0x196437685af09d6 0x18439e86370c36)))) (q (q (q (w 0x1d442fc82610922 0x1d4c1a4874b0e9a 0x5fc2dc43499942 0x11d42ea82db0e6a) (w 0x165e13084910e92 0x1d0c39a851b0e29 0x258c4f7816b030e 0x218437c8597095a)) (q (w 0x98424886370c36 0x1cfc3a887530bf2 0x1d443a985950692 0x146e4f787348693) (w 0x12442cbc02d0959 0x27922ccc34904c2 0xd241308599155a 0x16d615187388b33))) (q (q (w 0xd242cc83d116ae 0xf4419780508693 0x100457440518922 0x166624884ab0856) (w 0x5ac0c38ac50e29 0x1cd454f87510bf2 0x12c42cc832d0f5e 0x1d4c24887490956)) (q (w 0x9841a480510e86 0x3afc575874c865b 0x196c08d80710e7e 0x1d0c24880610e7a) (w 0x1c54130834900a2 0x5ac3a9832d07be 0x1244253851b0ea2 0x2f5a28dc32d04c2))))) (q (q (q (q (w 0x2bac39f4599911a 0x16643a6870705b6 0x100439a842b062e 0x146c3528475090e) (w 0x1d0c24887510bf2 0xee4130834900a2 0x1d4c1968749134a 0xcb454f8596865b)) (q (w 0x9841a484910e92 0xd3c4bf85f6865b 0x22a459d842315d2 0x9842488c1f134a) (w 0x1c521a4c32d0e92 0x1ab443081871d16 0xba454e451b82d6 0x49c2a187350e7e))) (q (q (w 0xd8c75f83430236 0x5ac4b3874d096e 0xc3c25d874903d2 0x1c54038874b0772) (w 0x1d0c24884ab07be 0xcb41a4848512c6 0x2c4c3a6434384c2 0x234467480711d7e)) (q (w 0x1d0c0f4816b13de 0x12ac1ef871500a2 0x1d241a18a871152 0x1461308491065a) (w 0x83a196c4b718dd 0x2bac3a6820f8a8a 0x1443a789ef0e6a 0xd0e3a9849104c2)))) (q (w 0xd0c23a85451371 0x1d3446985c30ea6 0x1d44028874f1942 0xd0c15485b48687) (w 0x1c42418e8a8687 0x693 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5679322303629496979095179982151687),(1,1058448728581857422),(2,1540340479806816278),(3,1338782651207984607975840436797446),(6,125356406538375),(8,125356406538379),(9,125356406538387),(10,657604719695413264),(15,1040450825363849240),(16,136904701501641),(22,16712081569),(26,2072799),(27,1130528861332906129),(29,70428083376767420421308561),(36,10552357351061790654478),(37,66497856824778177679360139),(40,132505580797976),(43,8634076139426088837262),(44,131950053294161),(45,3166841946425577600608726120151796729356886022),(46,8633859946850014077069),(47,923324245609709713),(48,183),(49,66498447197151379519078544),(50,5801351034986359328315544640364566),(53,1026921331831406745),(64,8523395675534191108231),(70,1053928084376207393),(71,8855279414832968810608),(73,136354341511296),(74,13208765039629923311714),(75,1135039057962737692),(76,1425454),(77,14362001441),(79,1040449725517127830),(80,70730646913570407484874766),(81,139103053152289),(87,2028471242300489109506482273075206),(95,64987511238522682488291475),(96,235851083235354),(97,932356183070220359),(98,1135035759427666013),(106,96768432398351),(110,9224398960385429045401),(113,170427993727014),(122,1139539913509257386),(123,70373710495763),(125,1117024659453255708),(126,62266394973584953698418714),(127,227807263947900992657100587033),(129,1116992771199787031),(130,131953878499355),(131,381132868086438622483239765877504878977034),(136,130307833176253),(137,517519691585273118271856623762),(143,21270183481367067735327128900281384994),(145,14362787926),(148,139104395845792),(151,2072763),(152,623994626214580098034163835014),(153,125358554357967),(154,1040455770481967273),(156,14020088512495348850715),(157,41210814525176860851703570560165994513),(158,24830951459),(159,1139547060066222237),(161,1427417850839105740554105698394806289617272838),(162,576493191587774490),(163,562995037089275929),(164,8412566580757211185313),(165,9335169523759611076778),(167,9150639005139001606187),(176,1117024661466521658),(186,1026942771368501393),(187,8412557568608946045081),(196,75566534713555744942579881),(201,91819019944070),(202,94018043199622),(203,7637758287067730985106),(204,124804368777350),(205,14905419600110310195234),(206,74962256293718157952106630),(207,99515601338502),(211,194620672491619),(214,2072811),(218,562982392705556505),(219,10846928735012546469894),(220,10847144907794660253702),(221,999913480378474635),(222,810740301567746063),(223,792729753027223687),(225,127008761110697),(228,113262180548635),(229,139105067213032),(230,1085463728873414795),(231,8486322025807343861928),(235,270248416054083598),(242,136355549880457),(244,9335137994166454911136),(246,132506722099376),(249,10994520702001000833034),(250,14905446625006609326090),(253,1058470170803527819),(254,102266259726474),(255,128655344124075),(256,128654538793098),(257,128655344099466),(261,6973134995331714564110),(263,563016481458970653),(282,16107954254),(283,13577348635934796931113),(287,72846451641945226757922985),(290,1666390692912095282),(293,1121528812259319953),(297,14351864157160289263626),(299,563012083009773610),(302,5132071148167740278226327212269736),(303,8486466127797655748697),(304,119311441264664),(307,102266796671155),(308,100067639189650),(318,16443482301),(321,7600743172038122463310),(325,1932146505192570894),(326,626473226634517448222305796276),(327,16624464202816157068238862),(328,28723617905),(330,247718872374001689),(331,113259563843727),(332,100066027552795),(334,1085494515534741673),(335,14363025559),(344,76171182131349388552388795),(346,9224425982534224330926),(361,119305132712040),(362,1040445325121503367),(363,127558851551271),(364,136123914096138966376646545428456040177678),(373,9335079443522605736143),(376,9261310487121888723118),(377,138551150198940),(387,1116996623987441793),(400,12027664488512367419398),(401,12027736546106405347334),(402,12027736550504451858438),(403,614091105900292574227858055366),(404,199027308986435),(405,8892371097101610336457),(406,13356005721448725143631),(417,118210050588696),(418,13208332681419164295238),(420,6775032976425482109485291602706449),(424,1126002722589614234),(428,1116978477884383260),(429,62266542718687526106284064),(438,121509860958346),(440,1135043458022514746),(442,2596413379569350503910120593047566),(443,767592345192441872949510070319),(444,2434166483349566530422012729810991),(446,1053968769124950074),(448,999912930488664206),(449,999920627204333703),(455,1121521666440691869),(457,9298275991627766390811),(459,1058468521804464296),(467,62266173752290751940788358),(469,104580717400733504317603866),(471,17833426938439130822189073),(480,75564800543929545058386007),(481,1139532765475348633),(485,579423041480217957366827696266),(487,76171219020329538498928782),(498,247614305056154502556540813318),(501,104584702257689168430972947),(504,1058448728514699406),(505,9150666052578510700704),(507,9187514494833112236232),(511,8855437070510163378320),(513,72846193346994698733568198),(516,14027415695),(517,6862891389401107267606),(518,9298280541963685781680),(519,1558296054108479517),(526,1058448728514699409),(528,8412692696942356586638),(529,9335137998013806002377),(531,67103279127421206809239691),(542,4192710258614144095408718211193115768867061794),(545,14563647609),(546,1360149213027319825),(547,1026924081147371680),(550,999917329071677587),(554,136903627759817),(556,9187564041576778530976),(562,76473782584190414391574709),(572,76171551088751611135893706),(574,4503209977633647570298163704365078),(576,1139539913643597977),(587,12323510535753111822383),(589,2029313000838554394646),(591,116009685147786),(594,1121521666105155791),(604,1917155),(605,1884387),(606,136355079839911),(608,24832032869),(610,896286701772398630),(618,139105000063157),(626,4706091024657837483500576341147825),(632,1135039612953886895),(636,8412715217689003688089),(637,13282160193960348811304),(638,1010267275345448851108805279782),(643,1288118013711278135),(644,118210788794518),(646,23112682199994970047955271094637395110649367068816),(647,3210102802481504583694),(648,9150634525730845032608),(649,76171514195260714602135752),(650,1117020816129196200),(651,1117024664621220008),(653,12802765550262620979222),(655,7708172342585058639872488351555610),(656,316944992623153177490748727310),(665,1058448728716075162),(666,1711436585998180381),(669,50583373832247),(670,1062978720112394410),(675,1085497816351416480),(679,396364599924285462),(680,8892330557008382394528),(683,1026919682832400526),(685,138554573168874),(686,131957302051020),(687,138554371817693),(688,76171182131349388552388778),(694,623997044324460247818276413593),(711,70376529518642),(716,576519581544865862),(717,199027308748835),(718,6862891387200540475414),(719,2951834874649145163793),(720,3394597274162481569814),(721,1139543209426722990),(722,136355885252788),(723,138554908500148),(724,136355885326525),(728,856710727844387361888707780632),(729,4612167947020373565454),(731,579418204928159529598537957390),(733,1878064822126862391),(735,139103120892093),(741,132505983983792),(748,1080977167783157775),(749,100953866267494516076961839),(751,8892357563211104788655),(754,69521425950599287017750671),(755,76171182131347190804259022),(759,1053968768856514614),(761,3473536),(767,9187505491481610920081),(768,14351864145614343323654),(769,916151798998420677817390448690),(770,14499438098204019736582),(771,14647012050793696149510),(772,14315123789751604543522),(773,14942159955973048975366),(774,15089733908562725388294),(775,576490992228941846),(776,72846451601409529496297615),(777,3449143),(778,197366028484630),(779,3514655),(780,3547451),(781,3383424),(782,1026924081214480544),(784,3449113),(785,3547417),(786,3416349),(787,8412557567510642426009),(791,8412683686441143943313),(792,2351232),(793,14647165183078376472610),(794,1139547610224910496),(795,3539072),(796,70376529477682),(797,16980467919),(800,21269798123012238441691365367435345926),(803,1771099123350495215630),(805,3547439),(806,8523373161384344993938),(807,3383607),(808,9335137998015014084814),(809,16624574905800796888285198),(812,3547447),(813,563016477834666013),(814,1085489569947058336),(815,1139543209359564969),(818,108202661326189092844003375),(820,576529478961520719),(821,14647165200672710262850),(822,138555177181385),(823,76473745650164372365517007),(824,3318087),(825,1117005965943611470),(826,9187564043226448298152),(827,123315045737121698873409602),(829,1288072927291588630),(831,1035908187906162790),(832,3383631),(833,9335137995816125046960),(835,990910679237238937),(836,3514703),(838,1062978719843836079),(839,16175112367),(841,1080944184179867760),(842,38690090862199362336251929),(844,3449175),(845,2109625644049796111800782264066073),(846,3514711),(848,139100771745960),(849,614088989837314325567086264472),(850,1085492869287567520),(851,4746655843865140855873666691719306),(853,3514715),(855,8412683685342102012039),(856,702641815480746012),(857,576493741612089370),(860,136905304703000),(861,3449191),(862,10552357353810033074230),(863,88520820523067),(866,76171219020335033909338279),(867,2973999),(868,32439284269081),(869,3481963),(870,238047958712342),(871,132506722107567),(872,9187478466586117144721),(873,544997684231667760),(874,1116972981198831736),(876,12322933991431280402446),(877,1630362445917315114),(878,2951834874649145196561),(879,1026919682832384142),(880,114860719424489438734409757),(881,3416435),(882,1085497268072218825),(883,1117021358502240355),(884,1139548159443697845),(885,1053922586415644778),(887,247725469443760142),(888,3449209),(889,130307833077937),(890,9187505490932324892829),(891,1612416773058781282),(893,8191349778607792300230),(894,3394534208924291514394),(896,114852675792873177769017395),(897,563012083009781840),(898,1135039612953428137),(899,68727597662268),(900,3440768),(901,1085489569879908491),(902,614090803558139187331616596134),(903,616566682935535485006744502326),(904,8892375604000712237256),(905,571997215260460429914624344232),(909,122060220260487),(910,614091105974079550523501633744),(924,98967322034200),(938,571995401465889127551577735270),(939,999917878492373195),(940,1121518367436046496),(943,69521425955105635693109454),(946,1085495615113519264),(953,8560329705972183711912),(954,576487143736950822),(956,819735405792378934),(958,102266662355002),(961,927821796849270862),(962,576520133112619050),(963,117659825143894),(965,4722758341122505392198),(966,7822338331537795268742),(968,4722848424660461813839),(970,3948017610773687296014),(972,136903023460430),(974,139104932552886),(976,138550546071676),(977,1139548160517439669),(978,9335169523212539822280),(980,1116992771535577142),(981,9261193369337891561550),(982,1823994135250690054),(983,125359158263965),(984,8412715215490047869085),(985,1117024661064188033),(986,26297162157928486757777430),(987,4868350302091513788223017196978320),(988,1126002723327918234),(992,125359091212441),(1002,9150548933144977547322),(1018,8855473096552094556231),(1026,111834936590338226538299408),(1053,1753174),(1054,8634076139426289926282),(1055,8634076139426088599690),(1056,1135039057694302232),(1057,2941231),(1058,157234122457110),(1059,132505648357536),(1060,896344759255329837453257818154),(1062,126456320278555),(1063,70376865300568),(1064,3481959),(1065,576519583088295974),(1066,1117020812504989816),(1067,74962256293719262832951494),(1068,12618689956782866890840),(1069,8523422700980246069390),(1070,68916963049800271264268430),(1071,576522881690370096),(1072,3547423),(1073,1035927976699158551),(1074,11142297321521979711530),(1075,3506304),(1076,8412710707492306550926),(1077,1085492869421310105),(1078,1288077326143643680),(1079,157234122457102),(1080,1121528812326477993),(1081,1026917483809079438),(1082,132506722082992),(1083,999917328803635350),(1084,1771099123350495248398),(1085,103371644007166285533864018),(1086,132506990739663),(1087,1044962122311065775),(1088,103914385932346),(1089,125356406628520),(1090,9187505491478926565521),(1091,188022327394326),(1092,563016481458970684),(1093,3481935),(1094,2744448),(1095,4722830401465389539342),(1096,15369183352),(1097,1085489570484134048),(1098,132506722099345),(1099,27808319387412976311181338),(1100,3416379),(1101,8412647638952427331729),(1102,1121521666105204940),(1103,1134987379708313724),(1104,3394592761217005363222),(1105,1139536064547512480),(1106,1040449725382910154),(1107,1139536063943147673),(1108,139103523545288),(1109,3481903),(1110,1026942775260848273),(1111,2914833287466688184345),(1112,139105000005852),(1113,119311441690744),(1114,1135043457620181121),(1115,157785757507622),(1116,111225787635561995961163824),(1117,4722830383870988599310),(1118,4722830383871055749134),(1119,2810191),(1120,1040432131183337622),(1121,3416445),(1122,86447494099212237502341152),(1123,6715335502891617730614),(1124,139104597278907),(1125,14315123807345938333762),(1126,8855437073259412701341),(1127,139105000005820),(1128,16980361403),(1129,2048215),(1130,139100771729562),(1131,139100771663923),(1132,139100771664026),(1133,1062978718233223343),(1134,270248416926449686),(1135,18136064257745605194104854),(1136,1414163272303042586),(1137,2048207),(1138,563012083009732650),(1139,3416411),(1140,5030634339535196795103907870793926),(1141,414379550068752410),(1142,16711983319),(1143,8191322757010028044430),(1144,190221686333466),(1145,1135022013384884302),(1146,1139543211708653646),(1147,1139544862318485692),(1148,157783878459414),(1149,1058470170803527855),(1150,8486434621845811880075),(1151,1135006073419210865),(1152,3247018808625516978190),(1153,1693422187488927769),(1154,14430101705),(1155,842269899086766219),(1156,1771099121151471960081),(1157,1288152099779633166),(1158,1035913683047768091),(1159,623996742093032377856596467912),(1160,70370891841550),(1161,132505715417264),(1162,138554573168849),(1163,8634125667475641458857),(1164,3449203),(1165,1040455772025577647),(1166,6494024117452704669832),(1168,1126003273485410347),(1169,70376865202264),(1170,138554371817676),(1171,137451504312474),(1172,9298244509318241820880),(1173,1364647315633487919),(1174,76473450457222096489210063),(1175,2170465435547780508135207559380998),(1176,11142315338119445266446),(1177,2941243),(1178,1666400589724663858),(1179,132506722107441),(1180,32340979549720044529565710),(1181,170428262178838),(1182,1085494517749383337),(1183,1085492868750647503),(1184,139103522988177),(1185,1126029114626760843),(1186,626471714997569024025664135313),(1187,9150670557827942711496),(1188,70372703862806),(1189,32644945066119525420056590),(1190,1139543212648267957),(1191,1666385743700254775),(1192,136355885293748),(1193,2213875031463086604326),(1194,96218677321870),(1195,13355929156954645553199),(1196,3416427),(1197,16980582641),(1198,1135044010866090200),(1199,1026942774791471257),(1201,132505916866767),(1204,14020088508102268911676),(1205,16175112400),(1206,127008760782983),(1207,69521425950599287017750662),(1208,9298244509317503516841),(1209,1139540462862303413),(1210,1026938926500774048),(1211,576519582752784426),(1212,999917328870465671),(1213,68916963067816319242567830),(1214,563013732679901276),(1215,9261351021170822717648),(1216,125358889951436),(1217,100067639099446),(1218,132506990534832),(1219,136904500256972),(1220,9335178526562765693137),(1221,1139544862251368635),(1222,564567761451555793583522513031),(1223,1058467972115964102),(1224,1085496718114906287),(1225,8782902384923779895589596767240214),(1226,14832787602),(1227,122059750088793),(1228,132505044336838),(1229,1062978719843958971),(1230,12148146336),(1231,9150666051479267565703),(1232,16913399937),(1233,9150431837357522288792),(1234,132506453704913),(1235,1135044010866049236),(1236,66528037625944),(1237,1130521717258764434),(1238,16711794766),(1239,122060287877280),(1240,9150584977338716651672),(1241,122060556279968),(1242,1139548160517677269),(1243,1121530462130905259),(1244,68727597793372),(1245,819734300642893839),(1246,819750799357165583),(1247,1288077324331466777),(1248,1117024664487215270),(1249,76171514199764864455123144),(1250,122060556312721),(1251,8389599320),(1252,70374918864922),(1253,9335174022963473809568),(1254,247613398214211335395356065798),(1255,127558852329571),(1256,75566497644411818020651146),(1257,247718872373968910),(1258,247725469443735566),(1259,1288061930698883089),(1260,170430141227046),(1261,13356005721448725102666),(1262,1121528813870252208),(1263,9335137998015148032176),(1264,125358889861273),(1265,1558366974286356509),(1266,8486497688185728516296),(1267,1126034609567867050),(1268,1288061931168702486),(1269,85772108693537),(1270,1139548160517644476),(1271,122060556402845),(1272,576504186167099418),(1273,109960827576454),(1274,74960079077926086258196494),(1275,247725469242441753),(1276,247725469443768342),(1277,1666400589724794962),(1278,396364598112100366),(1279,74961038556363733322481784),(1280,576509136654090262),(1281,3408000),(1282,199018853261347),(1283,576529479565672540),(1284,139103523430553),(1285,576509136654090295),(1286,170430141227058),(1287,576493191252230170),(1288,70372435574806),(1289,1734183115005916004369),(1290,999913480378728583),(1291,968389382498762887),(1292,122060220801225),(1293,5030609572875544525106352577921184),(1294,1085497268072161446),(1295,69521425955105635693084872),(1296,9150666026735557943323),(1297,626470204061682447425381572753),(1298,1117024658647949328),(1299,1288077325875019802),(1300,130307027828941),(1301,13208413754460270772294),(1302,792729753094414482),(1303,1932092074401251350),(1304,157785422118938),(1305,8560329705974331482318),(1306,75264524637603618889466016),(1307,8634116679520457720015),(1308,71032878404550149388493005),(1309,16624501118824501647450129),(1310,190221686227003),(1311,7302553858654636807934968194465862),(1313,9224435015574619824334),(1314,1126024713963167914),(1315,1085466478055383208),(1316,122060086575264),(1317,1126002723126485146),(1318,563012083009585200),(1319,1040450275608510671),(1320,1121528814205984976),(1321,1288072926284955665),(1322,104581381672699934144397391),(1323,1130531065322496166),(1324,76171477184638290309906446),(1325,1058449279075868826),(1326,1288055333897584657),(1327,4503229787095226702500020244135953),(1328,2914918868503589240846),(1329,70374918905882),(1330,623997044324487282064853745838),(1331,8634076139976448901318),(1332,9298244509318241714380),(1333,1012721393541574235948188811274),(1334,16617114724944771795730637837180223498),(1335,5756041755717075517473),(1336,1135043455203942416),(1337,1085489570752209041),(1338,122059549286545),(1339,9187505491482953121937),(1340,576947161364753699875597967502),(1341,8191286724913870004363),(1342,72544183072845150305247286),(1343,157239759601690),(1344,132503701790865),(1345,8486322025257252274310),(1346,596754201993319784273983955086),(1347,1040453574210543817),(1348,1058448728514576435),(1349,70370891874326),(1350,72846525437937515333279914),(1351,1288072925815160849),(1352,896312544523829383),(1354,3394597274164025049110),(1355,190223900885021),(1356,102816082534545),(1358,1139540462862303419),(1359,76171514199764864455123160),(1360,9187564045425740382425),(1362,927840490560290831),(1363,8892389111500186714283),(1364,100949475365900790123339790),(1365,139103053611036),(1366,1135044011470029001),(1367,1932092624492707862),(1368,8670987650768647307402),(1371,2028456387322359833842423351623686),(1372,247614305093061503154592694290),(1373,1135039059573670017),(1375,4464503924086947323918),(1377,70370891898894),(1379,14765645969),(1380,235851150450710),(1381,819740897712545817),(1382,576504185160417297),(1383,1288077323928805393),(1384,999917878961684563),(1387,9224218816401273946282),(1388,1135039612953878729),(1390,576519582350196815),(1391,1080980472493310064),(1394,1693419988130340905),(1395,14020088512500718198876),(1396,999917878962192582),(1397,15772401851),(1398,132503768924305),(1399,132506990485703),(1402,222108463186019),(1403,9150666051479267508390),(1404,103916064104594),(1405,9224214310052061986962),(1406,1139543212648243401),(1407,138555176919241),(1408,8892357586303600722080),(1409,999917878961135639),(1410,70376529608786),(1411,576524531159326802),(1412,247613398214211335395356139526),(1413,968376736504135827),(1414,1612416766616059942),(1415,108208048433055081739894822),(1416,8228090130622240235674),(1417,16980467934),(1418,8117409665079062012051),(1419,1288061932712206361),(1420,9335137998015416795348),(1421,118761685942470),(1422,8597218666330316988586),(1423,576517383058546767),(1424,3039360),(1425,1288059731944095769),(1427,1044962122311327951),(1428,69521425959608685430431946),(1429,138555110064257),(1431,190221686292539),(1432,190229672329275),(1434,157234122375182),(1435,851283146125410358),(1438,104581381609634144050708506),(1439,8523368657784717566090),(1440,1126003273486385299),(1441,13208413748962376736809),(1442,1288077325875019790),(1443,1914089222441812010),(1446,544755278406032920444406988938),(1447,1026942225639629000),(1448,9298244509318241714379),(1449,8670969628123868012742),(1450,1253430),(1451,136905372598441),(1453,132506990731433),(1455,1026942225236975816),(1456,1040449725315375251),(1458,157232310493198),(1460,188022394642454),(1461,188022394642502),(1462,128658364219558),(1464,122060556337309),(1465,8191327264457341853834),(1467,98416425255046),(1468,9224214310052397531275),(1469,788210208669253766),(1470,8523413684433464967302),(1471,14942159963120948363279),(1472,1040455773166624934),(1473,69823804979453883109982342),(1474,1053942375476846643),(1475,8855274904080005603375),(1478,125908511481958),(1480,139100771729578),(1482,1121528813870399654),(1483,68916963067816868796694685),(1486,8634121188615428358312),(1487,1049465171377447046),(1489,113259361722383),(1490,12322888959833724805134),(1491,576504186167099414),(1492,1540279456911474743),(1495,131951865233435),(1497,163425616307353245215308726278),(1498,1026919682966675591),(1499,1026919682899566760),(1501,56826413423925238221193362),(1502,842269349062525062),(1503,9224218816400871252138),(1505,1135039612953886896),(1506,8523413693231168536710),(1507,1126002723327983786),(1508,11745444009),(1509,127008760971335),(1510,137451504312490),(1512,125358554357905),(1513,576519583088328746),(1514,126456052375686),(1516,1504261104783187982),(1517,8191277710015483584660),(1518,16711975047),(1519,8670987641421523443850),(1520,1067478470576758987),(1521,1134986279055695888),(1522,9298158931028374454428),(1524,56826413423925238221193367),(1526,53198639723788536736989320),(1529,76171477306278366437310632),(1530,68915671597550781978534031),(1532,121505699700874),(1533,122608097337514),(1536,127008962691278),(1537,138553297805468),(1538,1135029165378240668),(1539,9335178535360402374844),(1541,76171219011303095710113958),(1542,1040455770549117063),(1544,1053944579198673062),(1545,128655344132265),(1546,188030850195478),(1547,576504738070741006),(1548,576519581544865806),(1549,96768768688143),(1553,1558304301116940314),(1554,69521425977624183921295560),(1557,1121523315976298665),(1558,255041945181199821217651351566),(1562,1117024664621293736),(1563,1080981022584717456),(1564,190221350682650),(1565,1135035757279961163),(1568,1085489569477165209),(1569,132505177284623),(1570,441401147832811542),(1572,132503299162257),(1573,16712024170),(1574,1085467577835462710),(1575,8486321995566612815926),(1576,68916963063313819462394016),(1578,8412670175643402879144),(1579,927841582420713487),(1580,83568722632727),(1581,1855549574514278488),(1582,1711436585998188573),(1583,1612347497450889254),(1584,128106460790951),(1585,117657945169943),(1588,132506990534825),(1589,13208337187767973437478),(1590,114912791191690),(1592,8670974130622171512970),(1593,137454725931214),(1594,138554573168781),(1595,16175112368),(1596,9298194954321929101383),(1597,70730646949646492027437227),(1599,9298276032309361516649),(1600,9298240006267967332522),(1601,14020088508102268649501),(1602,9335137998015013798062),(1603,100953939941889616323723278),(1604,122060287844497),(1605,9150639029324163661929),(1606,70730646949646492027535531),(1607,1026919682966675598),(1608,136351522816120),(1610,1135024761962668118),(1611,1630361895557521450),(1612,999917878491947153),(1618,1026942225639727261),(1619,127008962429102),(1620,1135043457620181109),(1621,15235186856),(1622,125356406538407),(1623,1135039055613829232),(1624,247718872374001686),(1625,190229135458330),(1627,9150548930945954291766),(1629,1058449279075877039),(1630,111838994239001603929882651),(1631,1540297598852866070),(1632,1126003273486483626),(1633,127005338452137),(1634,238053864243226),(1635,1139513522210095258),(1636,576504187979350030),(1637,128654941421674),(1638,70372703862798),(1639,125356406562984),(1640,113261778632782),(1641,8486430115490425069607),(1642,8633913996085943459883),(1643,75264524642109965081100456),(1644,98967321968656),(1645,126455918166118),(1646,70372704051238),(1647,117659959230487),(1648,2914801762269296590870),(1649,1288072928097067030),(1651,1288131758478589974),(1652,12483526683),(1653,229258577018962),(1655,16711983320),(1656,100953940049993599566864398),(1657,103365838373009),(1658,12617900177),(1659,9150688561780017922200),(1660,1288055334098911249),(1661,65289927079803932852248712),(1664,74962256293718159898493070),(1665,932341891634380939),(1668,1292565532004139034),(1669,132506990280849),(1671,118761148645521),(1673,8412715215486826291345),(1674,9150666051479267893455),(1675,1117024662808698958),(1676,1396207703839662130),(1680,1121528813870244016),(1682,70370489188366),(1684,2213875024314650247182),(1685,1932076679426187289),(1687,1139536064883073169),(1689,8412715217689608093903),(1690,576493741612130333),(1693,75264524628596969792864413),(1694,576493741612130330),(1696,76473561101653341734576288),(1699,1693419988130340967),(1700,68916999808164484460380310),(1701,78623671582742),(1702,1734183115005916004366),(1703,932341891634348167),(1704,188022327369750),(1705,96768164479022),(1706,3288653839),(1707,1117024664687747178),(1708,391843407506702362),(1709,576508584750481434),(1710,188031051685910),(1711,576504185160384529),(1712,190223900925981),(1713,932341341542989959),(1715,96768433111086),(1716,702640709861343247),(1717,1121523314097250473),(1718,14942159963120948437007),(1719,1288072927291637782),(1720,10551929466763308433433),(1722,391853853202710557),(1723,1026919682362540187),(1724,1080943082922696719),(1725,70126220951324129169359015),(1726,9224425982534224298131),(1727,8634080632579617603758),(1729,75566903472783638989717650),(1731,8228094636420958159018),(1736,1139547607473242282),(1737,4722848400468722704410),(1738,1117024664419311718),(1741,576529479565615196),(1743,134705476690088),(1744,12483518599),(1745,102266795638811),(1746,166029410197518),(1748,8154420235271450837128),(1749,116010692018355),(1750,98967322066972),(1752,131953476305008),(1753,1666385744035799095),(1754,576529479901134930),(1755,1396172515172605999),(1759,13208350699117684908079),(1760,1630361895893065770),(1761,104581381609634147943546934),(1762,1288061931168702478),(1763,1053910490579599466),(1765,1859737),(1766,9335178535360402374837),(1767,1080963428250927248),(1768,927843781712404495),(1769,8855364976073895190575),(1770,130304208887976),(1771,1288131758478589966),(1774,1139536064883138775),(1775,11879653422),(1777,4612194957624565014554),(1779,927827295346475041),(1781,157233853997081),(1784,10552654602935479763064),(1785,136351925075995),(1787,837748699420811279),(1788,98967925956720),(1790,9298240005716868702286),(1791,12766281923774676959310),(1796,10552375358860546015254),(1798,9298212957725321977899),(1799,1085495068377850032),(1800,594280738806801738289658585130),(1801,1040450275608486038),(1802,8486322008206566809616),(1804,69823878775441777262977166),(1805,6899875013319594303622),(1806,9298244509318174343337),(1807,1135039612953878697),(1809,916151800548483178192161341490),(1810,563016480049291293),(1811,7600900817820719300686),(1812,9150512881256066572303),(1813,74961592134360418762358936),(1814,68727597400093),(1815,1135043459364593742),(1816,1134992876326314011),(1817,8855473083357954695207),(1818,72846193346999097450823833),(1819,157232109068302),(1820,10552672603039532548143),(1822,74962256293718160435437736),(1823,1134992876326101017),(1826,1116996623987441784),(1827,1288061930967343126),(1830,837748700830187535),(1831,3800385093794454044697),(1833,9298240006267967332527),(1836,1080949682677350433),(1837,1116971880478416921),(1838,1085492866602901675),(1842,8523422704829476823197),(1843,247718872374026262),(1845,96768432914478),(1846,31131869222130632009891854),(1849,93469629595694),(1850,396364599655809049),(1851,255041945181199821217651351569),(1853,136904499921071),(1854,16712081454),(1856,1562817794134130717),(1858,12322934004626561294353),(1859,1540287703248658454),(1861,1288072926284922897),(1863,75264487735108272215695567),(1865,1504246261309030447),(1866,1771099123350495215633),(1867,1932103070188691482),(1868,76473450466225446849061040),(1869,122059280818321),(1870,70730351734161475378430087),(1871,3210102802479558344718),(1872,1932103069383385102),(1876,1504311682318065711),(1878,1508772401461272598),(1884,11677589519),(1886,369335855334293518),(1888,231453036691478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2500260 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c5461b811914bd 0x27bc0b581870e6a 0x1d0c1308491095a 0xd0c39f83b900a2) (w 0x124450c83e08907 0xb6c69a4387870e 0x22a439a87530bf6 0x120c1c38c89115a)) (q (w 0x1cf413084910e92 0x1d3c1a1873f00c2 0x2cc4215438780a2 0x1b74314831711ce) (w 0xefc03881191b8a 0x5ac0c387350e2a 0x12ac258838f08ea 0x12443a48743070e))) (q (q (w 0x1cfc028874f04c2 0xb6c35943878686 0xbac3a9442b8bf6 0x1443a782590856) (w 0x12ac1c380610e7a 0xe3c39a82610232 0xd0c39f84910e92 0x19bc6f1875285d7)) (q (w 0x464030873d0e9e 0xbac74789ef0e6a 0x9843a48051070e 0x120e1a1873f0922) (w 0x120c70980d70815 0x3a3c25689ef02d6 0x12443a4838705d6 0x18439e805104c2)))) (q (q (q (w 0x1eda175c3430e7e 0xf1c1e98e130d7e 0x9842488749079a 0x1d3c2fe83430e7e) (w 0xe1e175875100a2 0x12b4454865b0ea5 0x30dc46681870e6a 0x98424887490616)) (q (w 0x1cfc030873d00a2 0x120e17587510686 0xd4c43b8d1909cd 0x5ac1a443538696) (w 0x1c541a983e1135e 0x1964344848317a2 0x96431b886710c2 0x1cfc13084910e92))) (q (q (w 0xbac3a885fd0686 0x1d0c1dc80610e7a 0xd4e028874f070e 0x1ebc3a9865b0e69) (w 0x1cf43a483cd1146 0x1d441a1873f00c2 0x124413084ad05d6 0xd4c50c89e4870f)) (q (w 0xe1c2488261095a 0x79c4aa81ce870f 0x371404c814500ce 0x1cd438a82390232) (w 0xe1c0b5817f030e 0x1b5c43085730462 0x1d2c276861b0c6e 0xd0c39f83b906a6))))) (q (q (q (q (w 0x1d44028874f0bfa 0xd4e030873d05d6 0x3714454806711dd 0x18dc21588610ea6) (w 0x1d442fe874904b2 0x12ac030873d05d6 0x5fc39a811902d6 0xd4c1a1873f0962)) (q (w 0x1443a7849104c2 0xe1c5668742870f 0x61c39a87150232 0xd4c258816b02fe) (w 0x1cfc17587510bfa 0x984028874f0686 0x26d423142eb8922 0xd4e2e0855315fa))) (q (q (w 0x16c428d806119bd 0x38ac0bf8735070f 0xd4c3a68745055e 0x1d12215c74305d6) (w 0x1cd415782eb070e 0x150c4ab438782fe 0x90c26a873b0907 0x238416882fd1346)) (q (w 0x186436580610e7a 0x47461186ad0d52 0x11d4246897f0e6a 0x1d343a78387095e) (w 0xbac1a9842b06ae 0x1d3c4ad874f0e86 0x34f4233863886a7 0xe1e2ca82590e0e)))) (q (q (q (w 0xb4436584830bd5 0xd8c61186fd0d52 0x7bc08f442b83de 0x1c43df411f84b2) (w 0x1c440044678e3e 0xb5c45744838e62 0xa8c15486a085af 0x191c49089d489ab)) (q (w 0x1d3c07287ca8a37 0x1eec0f783ae8ae7 0x2643ad871f0f92 0x244408c8df6875f) (w 0x165e4888d691516 0x61c4e581291aad 0x1bc3fe872d07a6 0x16c601a881900f6))) (q (q (w 0xc6c093807b1d3d 0x48c3fe8cdf07d2 0x16d603084910926 0x28d446f80e50245) (w 0x1dac602811d05b6 0x6c42da84591a76 0xaac532874d104e 0xb46e382590972)) (q (w 0x1f2410685ab12b6 0x16d6417881900c2 0x5fc3b5812713ed 0x1a922dcc0610f92) (w 0x175601a81e91bba 0x48c2a7c0e50a9d 0x16e40f484370baa 0x1f2412c80351032)))))) (q (q (q (q (q (w 0x22a471a45b980c2 0x1d340c28c4103d2 0x17e470680350b72 0x8343ee85b5029e) (w 0x20c22dac82f1032 0x4bc41985f91896 0x119456b45b58b6a 0x119603085c305c6)) (q (w 0x11943ee80611709 0x20cc2b18d5703ce 0x184c14285b50bf6 0x16c406f8b350c56) (w 0x11943ee80610f92 0x158c6ab85fb1066 0xaac3a681e70b6a 0x16c62da85631aae))) (q (q (w 0x12342db816d0eb9 0x3ab45ec45b588ea 0x1c8439f807301ca 0x2c041dc83df08b6) (w 0x1f4c01a81e9095e 0x1842ea81230252 0x93474c45b78fb2 0x1cc2da466f95da)) (q (w 0xd5c39f866f0e42 0x122445484a313c2 0x4a40f487d30b6e 0xd4106814f02c2) (w 0x7bc3ec806119aa 0x1e54091414f8b62 0xd2c3908ae900e6 0x121445484a317a2)))) (q (q (q (w 0xee43ec803508ea 0x2f6445f8b688697 0x1cc091873f01ca 0x1c8421b845108c2) (w 0xee41a58a77095a 0x53c31a89cb0fa6 0x7bc0308cd50fb2 0x33020a7c0350b62)) (q (w 0x53c1a5c5c305c6 0x22d20a7c1e700c2 0x24ba2dac1a50346 0x41c00081ab01b6) (w 0x1cc32586230436 0x2cf440187710d5a 0x18441187f30f9e 0x62d881f1031a))) (q (q (w 0x38a440081730b65 0x286c00085f90ede 0x9c41638947022a 0x22d41838a7104d6) (w 0x16041188249049a 0xdcc245838d08ea 0x16d44c089a50d4a 0x98422784491656)) (q (w 0x79c030845108a6 0x621b814f0b62 0x118c5e6835712fd 0x36e25184050542) (w 0x2cac06d89711169 0xfa434d40db8946 0x264a130c97f09d6 0x2da434f869719d6))))) (q (q (q (q (w 0x6c425b826107d2 0x294439c8cdb01ca 0x11d403082a9189a 0xbc466042618462) (w 0x36c2de8061041a 0xbd40f3814f0002 0xa1c327861e8b67 0x15cc7198097020e)) (q (w 0x1fbc3e5874f0e5e 0xe3413080611036 0x7c40c683730916 0x18409184370b62) (w 0x406d84610946 0x25e6fc81e7029e 0x101404b8a6915bd 0x36c2de845d0946))) (q (q (w 0x23fc0f3814f0002 0x406d82a90b66 0x268204bc1e7029e 0x25c17e81110b0a) (w 0x406d84a30b7a 0x36c15181e7029e 0x25e000814f03ce 0x20047148c2d1055)) (q (w 0x39dc41640db8f9a 0x36c2fc87cf11e6 0x15ec2b18a7105e2 0x26841dc83d107be) (w 0x8c425782a3179a 0x834030899d17f6 0x41e124870481b7 0x195a088cb2b116a)))) (q (q (q (w 0x336c0d882871592 0x1ce44c18a6501ca 0x10dc10680611956 0x4441548abb08c2) (w 0x4091809701b6 0x60f3814f00c2 0x1e5204bc6731005 0x11d453883b900e6)) (q (w 0x2fec06d8aed0962 0x211c45a8307012e 0x39430a866481b7 0x336c39c84b70362) (w 0x18415182ab1306 0x12e4532879904c3 0x834030810701b6 0x211c0a785b103ce))) (q (q (w 0x270c4f240db8002 0xbc43af410799de 0xc1c4ce8cc10af6 0x27921b9c061116a) (w 0x269420083731c3e 0x12b444981070b6a 0x36c09184910962 0x79c1068061108e)) (q (w 0x2aea000c001029e 0x17ec39740db8552 0x95449741078e66 0x6ac0d7837384b6) (w 0x1f2a1c6c287050a 0x101603087cf0bf6 0x60a780011341 0x2da43e98437108d))))))) (q (q (q (q (q (q (w 0x195c428869d0cca 0x7bc07282870caa 0xaac39f44a38362 0x7bc3ed83710946) (w 0x128c46981228947 0x12e42e38a6506fa 0x38341b885fb0fbe 0x1840a7800119aa)) (q (w 0x62d881ef041a 0x59c31586130719 0x35e41bec0df029f 0x17ec40d87ef0e9e) (w 0xdf6037837c8947 0x1d4a0a7c06f029d 0x128c41187f306fa 0xd0a251c107080a))) (q (q (w 0x128a2b9ccdf01be 0x6140b585b108ca 0x119600081e7030e 0x1843e585fd0f99) (w 0x2e445a08d828947 0x2cac4c585c305c6 0x11960f3806108ca 0x1c822d9c06f0ddd)) (q (w 0x6140c3873f06fa 0x119466a87d70fa2 0x5ac2d881ef00c2 0x53c390437d8002) (w 0x7bc3eb87d1030e 0x53e000816b0b62 0x18ac309838d0b61 0x40b5806f02ce)))) (q (q (q (w 0x1fcc171814a871b 0x150c01687f10bf2 0xdf400081e70652 0x1bba0a5c62912b2) (w 0x11962fc882311ae 0xe34232802d103d 0x59c0a5837d03ce 0x53c000816b00de)) (q (w 0xdf401680008297 0x1d4c2fc8750871b 0xd0a2dbc18508cb 0x9444ea4343830a) (w 0x52c1c685b71722 0x40b581e700de 0x4544fc414b829e 0x5ac5c888d904a2))) (q (q (w 0x61c0168a70871b 0x79c0a7814b071a 0x1f3a0a5c37d0002 0xb43e685f90696) (w 0x53e03087bb00c2 0x3bc09180df0685 0x41be814f0296 0x1840f385b103de)) (q (w 0xd0c0c2873e8687 0xdf40a7814b01be 0x79c2d881ef0002 0x21944218dbe8003) (w 0x17544af8cde8297 0x2e8a0a7c03500c2 0x367a1a1c067076a 0x15642f8434b899e))))) (q (q (q (q (w 0x1a84133437d8912 0xe36124806104e2 0x299466d892b10c9 0x9c46268cab116a) (w 0x944000820d00c2 0x1f322d8c2490462 0x37c2dec7cf0bf2 0xb42db8a711d2a)) (q (w 0x16c230ac06102d6 0x37c175438d871a 0x283414281230b63 0x1bc10c86450c26) (w 0xe344d0461f80c2 0x18415182668c47 0x9c40ee87b28c9f 0x188c097838d0c9e))) (q (q (w 0x33a46848dd6871b 0x9a42e18d7c8c47 0x834138806104ce 0x8e4377874e8c9f) (w 0x16f230fc61f00de 0x29c42db806f0dde 0x19560c3816b00c2 0xb4202861f020d)) (q (w 0x5ac0c281870caa 0x9441c682fd0c3f 0x75a1c6c64f0002 0xb8c13341d782de) (w 0x2cac13980da8c9f 0x41e037810681b7 0x18432780db0719 0x399a06dc38d04e6)))) (q (q (q (w 0x336c2b9816d0362 0xaac59b87391b5a 0x99c53282e10552 0x9cc10680610972) (w 0x22d2332c0db071a 0x19be332838d04e6 0x1d2a2dec0610b79 0x39b44ea876902da)) (q (w 0x7b404b807b0ae6 0xa9c2de806103c6 0x19bc70f826705c2 0x94400080610cca) (w 0xbd406d838d04e6 0x9cc030864f071a 0x9644a940db871a 0x42de82678362))) (q (q (w 0xaa4133898284e7 0xb44000806104e6 0xaa43be427384ee 0x9dc1398371071b) (w 0x6c4037828e84e7 0xb42db85bd14e2 0x172c22c428f82d6 0x15cc50945cb98ee)) (q (w 0x1ce40d8817300c2 0xaa459b8dad19b2 0xb7c17080610556 0xa1a327c00104e6) (w 0x87432286130ae6 0x78c0f6809700e6 0xc1c53881b1054e 0x184139864f0b7a)))))) (q (q (q (q (q (w 0x17e441542738002 0xc1c70f8573905a 0x336c6558a648c9f 0x18416f864f0552) (w 0x1996016899c8c9f 0x172e24985cb108d 0xee42c2850b19b5 0x1cc4ab8bd90a86)) (q (w 0x1b2c33285cb0ff6 0x96415986611116 0x1cac3ed87c7104e 0x18401684b914ca) (w 0x9cc32782d10002 0x21545e1450b841a 0x1542332c50b0bf2 0x34a22a8c49307a2))) (q (q (w 0x19be037811901be 0x19940bf85b70ede 0x16f416880010bf2 0x193c285837114e2) (w 0x1dc2332c20d04e6 0x16f40bf85b70cde 0x75e03781d68cdf 0x19bc339c99d1169)) (q (w 0x15cc70f866506e2 0x9cc327850b14e2 0x9ce1688001041a 0x48c285c4910eb1) (w 0x172c4ee8cd104c2 0x61c03088b51996 0x61c4ce426187be 0x98613982610b97)))) (q (q (q (w 0x9cc2e582a90221 0xa3c2b9411184c2 0x387c17e8187005a 0xdc2130c1110002) (w 0x25a139c5bd04b2 0x1c4c18b80911d26 0x10dc23184e90212 0x9cc6bf8a290972)) (q (w 0x8340308925061e 0x6a42b985b501b6 0x18ac31080011a9a 0x37c0b3862d1116) (w 0x2db2048c06f0b7a 0x25c1dc859f062e 0x6a404889850b02 0x1bc06f8ad91a9a))) (q (q (w 0xa3c2de861f0ae6 0xb42db861514e2 0xbf40b58185030e 0x24613081110002) (w 0xeca088c0df0e7d 0xa8c66d426187a2 0x12e4532824904e7 0xa3e048820d00c2)) (q (w 0xa3c0d882a31899 0x3342147c0610122 0xc5c4cc82a3192e 0x12dc29484dd06ba) (w 0x191435d864312b2 0xa3c6258273042e 0x83403084b914ca 0x404882310492))))) (q (q (q (q (w 0x8040048b7c842f 0x4541d082c7062e 0x9ce0308c2306c6 0xa3e41985f91061) (w 0x1924473868904e5 0x25c03982190c86 0x12bc71584750e26 0x18456c82f10af6)) (q (w 0x18541478a710b6a 0xa84000824d0462 0xad425c8d7f116a 0x8340488249060e) (w 0xc9a139c21701b6 0x137404b831707a2 0x19144ac86bb192e 0x6c443284b70c86))) (q (q (w 0xc1c6bf82730ae6 0x8c406d8001041a 0xa3c2de80910492 0x24a42574273842e) (w 0xc1e24983d10a22 0x25641838dc1012d 0x9242b988650c86 0x16f400082310c2a)) (q (w 0x85c1478091049a 0x1ebc1c98c22860f 0x3bc0b4439388ea 0x1a9409185bd024e) (w 0x192447386170726 0x18403982190c86 0x16d400082310c2a 0xa3c048824d14e2)))) (q (q (q (w 0x2b6410b827306e2 0xa844d84273860e 0x29242578315146e 0x9cc04b849307a2) (w 0x16d445a830715b2 0x9241268615042e 0x24600080910462 0x2bbc10bc5dd0bed)) (q (w 0xd424488a914ce 0x1a0c66942738122 0x37c3238d4d0462 0x7a4644816b1746) (w 0x1d0c03087bf1152 0x23d401a848912be 0x3942d087d2860f 0x10dc6ee8123025e))) (q (q (w 0x1efc3b08743060e 0x4030895f04e6 0x12342448475006a 0x23d44b5809111ea) (w 0x72c45842738122 0xd0c32343078996 0x260467b8cdf069a 0x8c417c85590bda)) (q (w 0x258c0f6816b0afa 0x4a450483d1158e 0xd44ad800100c2 0xbe604881cb060e) (w 0x2e8c06f89370c8d 0x5ac0c281870e86 0xc5603087bf095e 0x25642a189cf0a49)))))))) (q (q (q (q (q (q (q (w 0x18a40d48cd30afe 0x3a540b38d4d0462 0x5ac0c2874301be 0x17b21a1c0610f7e) (w 0x72462c87d30416 0x48c09789e119ee 0x2e8c1a185d503d2 0x1efc4ad81cb060e)) (q (w 0x1c8c1ed83d700c2 0x1ff401a831507be 0x244139800105f2 0x1f4c10585f085f3) (w 0x15d462181c918b2 0x48c097845b080e 0x17540f484af1602 0x1843df8307006a))) (q (q (w 0x96446887d28417 0x61c3a18ba30dde 0x1efc105816b030a 0x9cc01a800100c2) (w 0x1c4a105c2f90122 0x18449685030972 0x382218ac963060e 0xc5c443869f10c2)) (q (w 0x337c231830f14ce 0xd5c18a8123025e 0xf44563896302d6 0xbe410581291412) (w 0x18401a8273060e 0x4a6048895b041a 0x96462f89330565 0x170c17182b48417)))) (q (q (q (w 0xc2c1a788e884e7 0x170c15a42f98a2a 0x8743638524862b 0xab21a1c1b1096e) (w 0xd3e03082fd030a 0x2421c9c09112b6 0x47421544078dd2 0x118e2dc874c88b7)) (q (w 0x4a404881270856 0x1f6c6e883428857 0x10ac15a87dd0f76 0x178c4d2868312be) (w 0x1842038475090a 0xe5406d8001041a 0x150c26680350252 0x48a1a1c0910ab2))) (q (q (w 0x1cfc4c0840793fa 0x101a215c43700c2 0xd4c203c98100c2 0x12ac5d184370856) (w 0xbf42ba816b030e 0x170c0e585dd0542 0xe542b183930686 0x156426680350252)) (q (w 0x118c04843438122 0x190c4ac895f12ae 0xe540008ba30432 0x150c26680350252) (w 0x8c437980910ab2 0x252a1a9c343049a 0x1f74390836300e6 0x15dc0e582b506a6))))) (q (q (q (q (w 0x150c1a18231049a 0x24406d8001041a 0x61c57643438252 0x17ac3d185a486a7) (w 0x129c4b9439393da 0x72c2bd82fd069e 0xd0c048895b0726 0x86414586488727)) (q (w 0x53c0b4428b9746 0x185c6eb8ce902d6 0x45d182190c92 0x12342448129072a) (w 0x8c44b583530122 0x83406d83150b02 0x53e1a180910726 0x12bc0b5817f0515))) (q (q (w 0xe4c2c08231029e 0x8341a18353062a 0x4a41ca80db0002 0x1ce20a7c091006a) (w 0x34a466c80df1282 0xc1c03d811903ae 0x36b43be80611306 0x16a42f0845a8517)) (q (w 0x1df46d6828b08ea 0xb8c17782ed1996 0x256c000814f05a2 0x17da094c1290122) (w 0xd40f1814f8396 0x188a048c1290122 0x33a443c8b8704b2 0x2352094c0910002)))) (q (q (q (w 0x8e443c83af022a 0x83403087cb0e3e 0xa2e04880db0002 0x5843dd82ab0221) (w 0x8e4719411180c2 0x18410e82191c2a 0x1eca183c0910002 0x15941bc434384f6)) (q (w 0x256429485250602 0x12dc0a586430986 0x138a0a5c5ab10ca 0x32f415c43799af6) (w 0xe4e44c89590dc6 0x244127c1dd049d 0x9745e243af841a 0x17dc5ee8cad0c6a))) (q (q (w 0x52c66d8ca706f2 0x61c12382a30efa 0x12e418a8035075e 0x410680610462) (w 0x2e8a123c09101b6 0x356409481230e26 0x329c12c84b90232 0x167212ec061041a)) (q (w 0xaa412e873501be 0x34ac175425d8556 0x356415c81230cc6 0x52a08cc0610232) (w 0x1db43b487170472 0x412c825d0232 0x61c155816b0122 0x46612382fd02fe)))))) (q (q (q (q (q (w 0x1c845c381111d29 0x5ac08c80910002 0x4bc12382fd030e 0x4660b586c88223) (w 0x28ea123cd091b89 0x3224396823902e6 0x123445489870ed6 0x20bc40c80010912)) (q (w 0xaac3a680350122 0x5c474a425d8222 0x61c53b43798472 0x97406f83790e5a) (w 0x20bc01a82ab0e9a 0x24400081111032 0x272c6978a768223 0xa2a12ec035030e))) (q (q (w 0x26f438f813702de 0xbf2145c20d00c2 0xa2c3ad817f049e 0x1f14048825d041a) (w 0xa2a088c11100c2 0x1843e2875b04ba 0x2052127c11105de 0x1ca411c814b194e)) (q (w 0x18440c881d0fb2 0xb8c0488001041a 0x374a145c24f0222 0xc1c10c84e91d52) (w 0x19840d488ab1116 0x12e412c82b31272 0x162183c0910002 0x2e8c18382190ad6)))) (q (q (q (w 0xacc33088ab0122 0x18d202cc00104b2 0x93c168805905ee 0x4a202cc1110516) (w 0x1d74390806f02de 0x44412782ef05c6 0x1dac0eb872c8253 0xb44000812900b2)) (q (w 0x82a02cc11105de 0x20540d8814b0ace 0x97440c881d0fb2 0xb8c16880910002) (w 0x44602c824f0222 0x1840888ca704b9 0x1eca02cc059041a 0x91a088c1a50346))) (q (q (w 0x128c0b08a2104b2 0x2504175412981f6 0x1840b480ef0246 0x24402c81110946) (w 0xf4c4348ac68297 0x52c033807b1a2e 0x2c5c52e8a25030e 0x288415c86630c2e)) (q (w 0x58412c81110002 0x24402c80fb0946 0x83406d82730223 0x16401a81a1027e) (w 0xbf41188864827f 0x99c1c982d10c86 0x5846ca8259096e 0x83403085c30ee6))))) (q (q (q (q (w 0x12e46ab84a30002 0x24402c803507e6 0xd0c6034001827e 0x68617687b28297) (w 0x4fc0d080010295 0x442000c09100b2 0x684000817f062a 0x36c1068059027e)) (q (w 0x604889a10122 0x1f8a02cc1711475 0x1ed2048c7df0bf6 0x39418d80db87d2) (w 0x44603081230362 0x1da44868e8108dd 0x19b422c87af08ea 0x4fe416881507d2))) (q (q (w 0x11d469d840f0ec1 0x195c1f484590d56 0x6c408882890ff2 0x17d40728259027e) (w 0x18409180010b82 0x23ac08080fe8223 0x1d6c08e88a105b6 0x116418d84751a76)) (q (w 0x1f143e787bf0f8e 0x42e085f50222 0x1d7207fc0610246 0x11641f48d3b028e) (w 0x3fc3ec87bb0fc6 0x42e085c50bea 0x116207fc0610246 0x13fc6538aa1153e)))) (q (q (q (w 0x17042fa820d00c2 0x25ac4c341118002 0x3fc1e888471472 0x3fe08885f50002) (w 0x211c4498c250959 0x17d408880ff08a2 0x3fe00085c11342 0xd4088cb130001)) (q (w 0x124c1518396827f 0x52e15485f7028f 0x51e15481470001 0x3fe00080ff0295) (w 0x1cd408e82db112d 0x171423a8d3b0e7e 0x1d4c39e814b08b2 0x48c3a483e912b6))) (q (q (w 0x40a3806105d6 0x6b4420414781fe 0x3fe00080ff028e 0x1cfc30982d90509) (w 0x8e45a2812f0c56 0x21040918cdf00de 0xbac38a87350e9e 0x18439e87410e8e)) (q (w 0xb40bf818702d6 0x24ec048414781fe 0x18ac30980df15d6 0x44408380df02ce) (w 0xb40c3816b0002 0x195a048c14701fe 0x2c4c20240c18182 0x3fc01680010122))))))) (q (q (q (q (q (q (w 0x24401a89a08123 0x1dba016c0ff005a 0xfa452c8cbf152e 0x18a431588e70d32) (w 0x48c2db817f1216 0x1ec030849119be 0xb401a8493012e 0x333c6248a708123)) (q (w 0x140c2878ab102e2 0x2f1427183170012 0x184248812309d2 0x31cc01a85bd1656) (w 0x29c207fc5f50926 0x2cac118824d00b2 0x14bc5ad86730b7a 0x166595800103ce))) (q (q (w 0x139c34283171d81 0x337c0918503092e 0x25c59580610922 0x6c42b981a90926) (w 0x41e01a802d0b7a 0x27d2088c0610559 0xdc45388171157e 0x4444ce8bfb049a)) (q (w 0x15cc07f8059020e 0x2cac00081a90362 0x124c04b807b0b7a 0xd41f484650122) (w 0x1842488123005a 0x33840b88a7080b3 0x4444ce8231049a 0x107c18d8573092e)))) (q (q (q (w 0x164366868b0d3e 0x25c048846507d2 0x48c66f8b2b0b7a 0x18424880350926) (w 0x5c44844059805a 0x2cac1268a7101be 0x16f4232899d0462 0x37c4e94091805a)) (q (w 0x5ac0c38a7100de 0xb42de84650122 0x49c24d80fa8123 0x128c24680ff81be) (w 0x170413d88f70bda 0x582083c2ed0002 0xa54251414793be 0x26742d1811502d6))) (q (q (w 0x8340838147124e 0xbb400085c1034a 0x51e2fe874e820f 0x4083875113be) (w 0x41e17681a5005a 0x22a425d89a50dc9 0x32142a9894d13da 0x1d442fe812f0e9e)) (q (w 0x17040d2802d041a 0x14320a5c2ed0002 0x2c64211850115de 0x1234454834b134a) (w 0x23dc12689ed03af 0x1641068553129a 0xbb400085c1034a 0x582105c091020e))))) (q (q (q (q (w 0x48c09780e50b42 0x3ec6448975086e 0x121424688a918aa 0x16403084750912) (w 0xb4251814b034a 0x8341058dcf030e 0x33da0a5c091020e 0x27144d98d411302)) (q (w 0x164016814b095a 0x373c0c382ed034a 0x244083820d0416 0x27b41a981d68123) (w 0xbb42a9894d11ee 0x69402c820d0b82 0x1642fb41078002 0x9644fb87708297))) (q (q (w 0x28741b887af1c62 0x17e4000814b0b8a 0x69401684650b7a 0x75e57583708297) (w 0x1640b886ef04b2 0x29c423285bd0002 0x12ba105c02d06a6 0x85410988f30c2a)) (q (w 0x153a10cc56300e6 0x1a942568123086e 0x342a123c5bd00c2 0x52c123424f849a) (w 0xb7c1b882590caa 0x11940d481a50416 0xb42de81b10ae6 0x1854434414b80b2)))) (q (q (q (w 0x84c10c809711e6 0x52c0338073042a 0x164016824f14e2 0x52e2fc8563034a) (w 0x82e04b88f310d1 0x91e12683df0cb9 0x164105807314e2 0x1ce0338563005a)) (q (w 0x29c2105c1870c29 0x1cc25783df0432 0xb410a82130416 0x151c257407380b2) (w 0x23cc2ba85da8417 0x2962109c5630772 0x222c10984ab1302 0x195414081670c5a))) (q (q (w 0x164105816b02fe 0x16f40d885730352 0x40a58555005a 0x82e0d285f900e6) (w 0x16c319866705b9 0xb2c28d81150466 0x9641b885c505be 0x1fcc2de826b0002)) (q (w 0x18a431282511046 0x29c43b8828102ce 0x5ac0c3817f0caa 0x16f40d781ab0316) (w 0x15d42bb865c80b7 0x86603087728427 0x94412c8bc706e1 0x48c0728c450b7a)))))) (q (q (q (q (q (w 0x1842588975086e 0x16f40d280590467 0x151c295802d08ca 0x84c10c84b50a5e) (w 0x1cc105847500b6 0x8342fc814b0aaa 0x119400081a500b2 0x2442de81b10ae6)) (q (w 0x8ca02dc107005a 0x12d42a385bd034a 0x119402c820d0432 0x2442de81b10ae6) (w 0x42aa802d020e 0x1dbc0da81d680e7 0x164039814b82fe 0x20e42de84650002))) (q (q (w 0x1ce016805b020e 0x6d41b882df1981 0x1cc109817f0ede 0x11942de805900c2) (w 0xb4083805b1072 0x1640a5800080e7 0xb441c85bd08ca 0x52c10982188297)) (q (w 0x16410680730a5e 0x16f40d885730002 0x16c083802d0122 0xdc408c821280b7) (w 0x16c2e2852b0ee6 0x402c820d00c2 0x16f40d8857308ca 0x16e083802d0122)))) (q (q (q (w 0x16f412c81710b65 0x2bac1b8802d08ca 0x41278a7100b2 0x16e02d8107005a) (w 0x402c8b131655 0x184156802d00b6 0x393c2b9405b805a 0x1ce01684650b7a)) (q (w 0x140c1dc82d7073d 0x2cac1248073127a 0x59c316888b00b6 0xb423285bd01be) (w 0xf7c0c3865c80e7 0x25c0f181ec8123 0x11940b8806f00e6 0x16c124809114e2))) (q (q (w 0xb601680591656 0x401680591625 0xb60a387508003 0x166251811d11b9) (w 0x415382a11169 0x600082ab027e 0x8b40f380670251 0xd3c32f81d91792)) (q (w 0x26417e817f02d6 0x58202dc12f0002 0x1ce251802d01fe 0x32c463180df00a1) (w 0x1cf4233840680a3 0x10dc0308ce900a2 0x15d463084ab14ce 0x6a4039837d0396))))) (q (q (q (q (w 0x17c42f685c11822 0x4bc02d81a504f6 0x6140b5803500c2 0x26417e817f030e) (w 0x85c2c040518002 0x14417e84a7006a 0xa1412c816080a3 0x3ec6f5862b0c26)) (q (w 0x61401680df02fe 0x4bc02884a305fa 0x37c47c89d680a3 0xa84016812f02c2) (w 0x9042518a250f66 0x26402882430476 0x27ac205402d8002 0x318a028c2af026e))) (q (q (w 0x2da4091405b8b62 0x1df2039c43708a2 0xaa402882a30d42 0xb4155805b0482) (w 0x27ba028c0010132 0xa8c6d68091891a 0x3fe01a802d0552 0x1ce466c89d70ef9)) (q (w 0x4bc34f88610546 0x16c02880ff00e6 0xaac12082a900c2 0x1460008099005a) (w 0xaa403082a31305 0x14602880ff805a 0x16c65881a91821 0x1e74674816b0556)))) (q (q (q (w 0xbf40bf802d00c2 0x3fc000809900a2 0x150420489ca80a3 0x323c66782fb006a) (w 0xaa41518e7b1956 0x233c0008099005a 0xbd4016c0510b82 0x114473a812280a3)) (q (w 0x1d2412c8cef086e 0x2640308bb71122 0x14401682ed0002 0x68207fc2a90b56) (w 0xbb40008099148e 0x245c0a74107805a 0x3ec02d80588233 0xb8c17782d10cbe))) (q (q (w 0x3fc08382a7005a 0x14602880010132 0x8ec0d682e30231 0x18401682ed1306) (w 0x16601a80010132 0x260c02c82a90945 0xb4030805105da 0x144176838c80a3)) (q (w 0x58202cc02d05c6 0x1443be80590cbe 0x26401682ed05c6 0x24ec1b8402d8002) (w 0xa9c2de805b00a3 0x1663158613005a 0x264407dc7651785 0xb459582430b6a))))))))) (q (q (q (q (q (q (q (q (w 0xa2207fc0010132 0x6a401383a71512 0x302c0f6800303f2 0x16c315861309e2) (w 0x2645958243054e 0x3fc0c385bd0002 0x9e0f1802d00b2 0x19c0b5805b02cd)) (q (w 0x31a42498a790426 0x16f403083d103da 0xb45958243054e 0x16601380010132) (w 0xf7c538805b151d 0x16404b81e30b06 0x16f41538465004e 0x2640168b2b0486))) (q (q (w 0x267408840278002 0x2640168b2b0486 0x2a1202cc0270002 0x1c404b83d10926) (w 0x2cac121806100ce 0x3fe0008099005a 0x24040918be11149 0x6e431e86710646)) (q (w 0x744019803109a2 0x10dc48981090a2a 0x119401385b500c2 0x26140f683d10c42) (w 0x2645958243012e 0x18ac30982870002 0x61c53880ff02ce 0x5ac01685bd00b6)))) (q (q (q (w 0x18442af403180b2 0x6a411480310956 0x59c3158613050e 0x16c0c38a7101fe) (w 0x1644c2816b0b7a 0x7b403083d114f2 0x26459582430926 0xc601680970002)) (q (w 0x59c315861300a1 0x16c0c38a7101fe 0xb402c816b0b7a 0x7e436d828e8067) (w 0x6a411481e70066 0x2cac1218543050e 0x18a44ac80010132 0x3fc0b3862b0c26))) (q (q (w 0x16f402d818714e2 0xc402c816b005a 0x7e45ec828e8067 0x3fc0b3862d1116) (w 0x90c01985810772 0x29c400080991656 0xb42de805b030e 0x14402c816b0062)) (q (w 0x3fc0b3862b0c26 0x16f402d818714e2 0xc602c816b005a 0x8a4019c1a9050d) (w 0x59c31586130062 0x5ac0c38a7101fe 0x90c2de805b00b2 0x404c802d1656))))) (q (q (q (q (w 0xc40c286728063 0x2640168b2b0486 0x39f2013c0270002 0xb44d080270002) (w 0x29ea013c6310003 0x125419786d500aa 0x2f4c418402d96c2 0xd7441581e703f2)) (q (w 0x12541988087076e 0x1abc6b140318002 0x368404388210062 0x135c27788348063) (w 0xfe418b88cb0486 0x16342c8883f045a 0x2a2c561828100ce 0x1aec25b881f0fe2))) (q (q (w 0x441887091232 0x5bc679873080a3 0x14202cc76f02d6 0x20fc18b88530352) (w 0x2a2c561825300ce 0x25dc1b0836700b2 0x7e415f8831096e 0x4543cd87f103ce)) (q (w 0x1dbc3e6882b092a 0xb447e86d50256 0x19c54140518002 0x219c30b816500c2) (w 0x45400084d10016 0x1d4444d873080b3 0x20840b5816d02de 0x4ac02c80978ede)))) (q (q (q (w 0x9e0138a2680b3 0x203c07fcd5b0f99 0x1644158b611182 0x2cc05c812b012e) (w 0x18aa02cc001022a 0xc5c0778a271d82 0x203c04b83b70f9a 0x4b40428055084e)) (q (w 0x45416a86d5005a 0x45403080fe805b 0x23ec41840ff8002 0x6a418b84bb10a6) (w 0x21402a822f14f6 0x203a083c0011056 0x41c36a803101fe 0x391416440ff805a))) (q (q (w 0x18ac309828904a2 0x4260008d4a820f 0x27c18b80db101d 0x8bc541883f0352) (w 0x3c05e80b50212 0x296c2fa80610f9a 0x391416682c704a2 0x65c0d4860e813f)) (q (w 0x94403087cd013e 0x27e0008e45058e 0x2d60438e9d1ac5 0x296c2fa809f0012) (w 0xa2204fce45059a 0xd7416482510182 0x391441f83b70b8a 0x6a408a80610f9a)))))) (q (q (q (q (q (w 0x2402c8a2d0446 0x27c018880f005e 0x41c0b1403185aa 0xc454140c18bea) (w 0x6a411180c1005a 0x28b408a80610f9a 0x8ba016c09f00b2 0x1640168d6313fe)) (q (w 0x98c648402d813e 0xc472282c68063 0x3242018c0591792 0x27e5e480598f72) (w 0x12546a48103101d 0x25c01680ff01ae 0x2f244108c9105ca 0x9c4648402d8062))) (q (q (w 0x27c01682c91792 0x27e05a86d4805b 0x24e000809311f9 0x13841da857b1869) (w 0x29341218834816b 0x27c68182310772 0x20e42e288310062 0x30601685f50b86)) (q (w 0x1aac20c899708d9 0xecc1ae88670d3a 0xcbc40783e90182 0x340c04980b5062e) (w 0x171425c809f010a 0x2f24018802d0bea 0x3064418402d8002 0x18457c40318002)))) (q (q (q (w 0x25e411740938016 0x164440783e30e36 0x12dc3848919048a 0xb3452d85f51062) (w 0x4128882b0126 0x203c59082448127 0x296c6c3883112de 0x2ddc128802d1056)) (q (w 0x1b5413180bd04ca 0x306a04fc0010126 0x173441a83750bbe 0x1e6c40f87f1065a) (w 0x1c2448c858d1042 0x12dc1b1852304a2 0x2d600085f30d96 0xba42f489e30edd))) (q (q (w 0x148c2a180b51072 0x1b54131880106c6 0x1aac04f82bd0126 0x164c2f986cb10ce) (w 0x246441584b70b1a 0x4128802d0e12 0x12ec0168bdf1062 0xdd403687308127)) (q (w 0x81c2e681cd1766 0x325c29183ed106a 0x12dc2c8858d065a 0x20c448c86cb06c6) (w 0x171438485f31072 0x1e6c40f87f10b86 0xb4400820d055e 0x2de201ec001007a))))) (q (q (q (q (w 0x20ac128803d00c2 0x1734582403d8126 0x17cc365852315ba 0x1662036c00106c6) (w 0x18fc18f866b068a 0xd8c4bb81f31766 0x24e00087090d76 0xc423a83b90e39)) (q (w 0x24c02280411846 0xfb41f483e7101e 0x150c2a4854b00da 0x1b2c1968523106a) (w 0x219c2f989770d56 0x170c25b883906c6 0x14cc16788310bea 0x207c3f8882b007a))) (q (q (w 0xb4400820d055e 0x1074722403d8002 0x162020c2411976 0x7e45e485c503f2) (w 0x7e42e28cc080b3 0x1b602c82bb00c2 0xa5c51682df1769 0x13401688210116)) (q (w 0x7e403682c900b2 0x1d42020c0410b8a 0x1f436a404d854e 0x1244435405980fe) (w 0x2084077805b101e 0x20ac1fe8b0680db 0x12e41f3891b15ba 0x1804465806d0f9a)))) (q (q (q (w 0xc5c00e876f024a 0x20d41d08e3714a6 0xef41dd888b0c2e 0x219c6af80f7077e) (w 0x207c3f880310be6 0x441883630f36 0x1d44121862680db 0xefc0b58171106a)) (q (w 0x2084033803100da 0x37c2036c0411002 0x208403086271532 0x904433861702d6) (w 0x1fe000806d0e62 0x2b7420b83750649 0x743cd881f0fe2 0xd8c2f9888b0742))) (q (q (w 0x288a049c0011002 0x158c23b883905d2 0x24c1bd83c51196 0x18340be86910cfa) (w 0x4943b786070c02 0x5945b2833d003a 0x244444586170742 0x1fc401885f310ce)) (q (w 0xd8c410879b103e 0x29439888011062 0x1cc402c807f0002 0x166020806700da) (w 0x1f343a8829b00d5 0x1ae41080ef01c2 0x20d414084c50805 0xf8c1f785450b22))))))) (q (q (q (q (q (q (w 0x32466380bf1072 0x12dc24a882104c6 0x1b600087091232 0x149403682a7199d) (w 0x17cc4bb86cb06ba 0x20ac06f84b70ea2 0x2c2c0288b810f9a 0x20c4410806b101e)) (q (w 0x1b54016822503ce 0x12e402c8085010e 0x132020c0010082 0x4488873102e2) (w 0x25c17282fc809b 0x134667891102d6 0xb404182210082 0x4033882100b2))) (q (q (w 0x5345fc8b148083 0x13609582e50196 0x5ac026862713d5 0x2ec208404d834a) (w 0x14606787b913ce 0x1acc4e486f90e01 0x16623f80010c36 0x27c2035c1e30a2d)) (q (w 0x131c6cd406d8002 0x2764233407f8002 0x15602a8c6c810b 0x332a049c001174d) (w 0x25e1cb87a10cd2 0x184154812319a2 0x401a84910926 0xd42498096813f)))) (q (q (q (w 0x443340978002 0x20bc3348836814b 0x442f40b58002 0x2fe0008910817b) (w 0xeaa04fc2a3013d 0xe2c03140c1944e 0x32613c827702ae 0x68c067c0970ff1)) (q (w 0x269406dc493034a 0x339a07bc4911076 0xa840648cdf13d6 0xc5c44340c980c2) (w 0x76466f80ff89ce 0x124403082a703c6 0x21459a87ba8207 0x6a407f4085850e))) (q (q (w 0x124441d8493010a 0x185c38486990c26 0x2c1207fc00110ce 0x3bc3e783e90f52) (w 0x12ec0818c3501fe 0x1a6407b883b096a 0x27c24880610e12 0x321a07fc001006a)) (q (w 0x262081c0ef08ce 0x2840338ba30dbe 0x32404281a91382 0x184c06d82350932) (w 0x290c08186170e12 0x128407b891501fe 0x27c43386890bea 0xee441d8061006a))))) (q (q (q (q (w 0x21600084930922 0x2732064c0d300c5 0xfac07787770f86 0x3492069c12702d2) (w 0x1f5c3bd80ef1612 0xc6418e80d30f76 0x20ec038839f073a 0x185c38486990922)) (q (w 0x443386ab0d12 0xa841218bb681a7 0x1d0c62182a70132 0x7240778acf1a4a) (w 0x20ec1dc80d30f7e 0x21461b83f50626 0x18443386170926 0x21ca069c0010922))) (q (q (w 0x338c03380990486 0x1c7c09380ef1a4a 0x185c06987230e42 0xc4c61b806110ce) (w 0x1244249883b010a 0x3ea042c0010942 0x3de4c880d38486 0x424886690245)) (q (w 0xc5fd8c8e81f7 0x26407d872d03f2 0x1c8c04280671746 0xd439987290926) (w 0x273421c841a8007 0xc7423580fb8242 0xe7c1ce8d250632 0x219c34c86890006)))) (q (q (q (w 0x27c39883b90e12 0x1c6424987230e4e 0x1244091871f01de 0x15446d40038002) (w 0x1443dc8a2d0af2 0x127424c84930bea 0x8fc25d405183f2 0x269402883970312)) (q (w 0x124c6398491010a 0x444740518bea 0xe7c55b839c80ab 0x269443383f50d12) (w 0x3bc07687770f86 0x3fe00083b901d2 0x273431c80ad02d1 0x219c1fa87a90c2e))) (q (q (w 0x1f0c3e783e5134a 0xc7418c80ff0eee 0x41af83650246 0x63c0c58652820f) (w 0xfd44d24109831a 0x273403f88228223 0x349409084690222 0x424000831d0632)) (q (w 0x1a241ce80ff020e 0x41dc812310ce 0x5a41ce846b083e 0x219c34c86170d12) (w 0x14404c80ff0e12 0x48c04f800300e2 0x31cc01a83b90922 0x14600085f50926)))))) (q (q (q (q (q (w 0x11141288a4b0ed9 0x12d404c81e70b22 0x24542f388db0a7e 0x21401a84930bea) (w 0x10e44e6407f8006 0x454235807e81ff 0x185c325816f02d2 0x219c31b89111232)) (q (w 0x1c4028835d0e12 0x1c460b80010006 0x14600083b90006 0xe7418c84170285) (w 0x1f3c4338689073e 0x3b43bb87c30f7a 0x15402880e901de 0x1244091800300e2))) (q (q (w 0x14600080350772 0x5a440b83e501f5 0xc6418e836506be 0xe740818bd90b36) (w 0x185c34486cb073e 0x1c2443385f30d32 0xee424980510062 0x1c404f84910246)) (q (w 0x3da018c0010006 0x8d404284a1006a 0x14624980310ff2 0x1d0c02ac2e10191) (w 0x239c34c8cbf1bfe 0x12645a286290c56 0x27c40080850942 0x3bc3fc89a507ae)))) (q (q (q (w 0x124c24881230f7e 0xd402880991886 0x1d82028c031046a 0x5c40b7874300aa) (w 0x8d41eb89a500a2 0x124c00180310ff2 0xe04284a10932 0xd643b6403180c2)) (q (w 0x124c2f380a080a3 0x8d41dc80350922 0x156000803107be 0x179a03fcc8b105d) (w 0xc41ef80350926 0x1fc6358826810b 0x41b188488143 0x2846aa80bc8193))) (q (q (w 0xee402a80c900fe 0x1b2c38486bb013e 0x8d404280b50be6 0x401a803107be) (w 0x2fb4386805c8143 0xa40ef809d123a 0x145c0f284bd066a 0x79c0508a3310ae)) (q (w 0x27c25084910926 0x36c01883dd07be 0x3541cf405d810a 0x215c28b831703be) (w 0xee424884931466 0xf7c11a83dd013e 0x1474645409d8062 0x3541188571017a))))) (q (q (q (q (w 0x17404e80550142 0x1b5c3448085016a 0xd406d861b10ce 0xf7c11a809f0772) (w 0x124441d80010062 0x176248883a80ab 0x27600083e91b69 0x15404f88311066)) (q (w 0x20b2050c03500ba 0x30d4519882b013a 0x79c04c80d5047a 0x1e445ec8c9700f6) (w 0x27c1dc84910926 0x15401883df046a 0xd42f986cb00ba 0x223400080850142))) (q (q (w 0x153450340558002 0x11ca02ec00108f6 0xfaa042c12506ca 0x12d404e40a18242) (w 0x183433b846c817b 0x1aac0508085139a 0x1c2443386990c2e 0x2f440f879b07d2)) (q (w 0x417f8319063a 0xadc1688cf4817b 0x27c01887e1024e 0x12d431b8619013a) (w 0x245429f81e711b6 0xd742fa8e930132 0x2f441fa80bd0736 0xf7c11a80550992)))) (q (q (q (w 0xd41dc809f0062 0x1843e7409f8002 0xd425a87e31b66 0x2ae41ce40bd80aa) (w 0x35603d8e930193 0x17d405e81f91489 0x1e7c06a80991232 0x1aac050809f1046)) (q (w 0x1a2438486990c2e 0x13245e883f510ce 0xc41ef823500aa 0x20ec00080350772) (w 0xc602a84b90922 0x51412c82150c1d 0x1ec66840558002 0x2f62e08b9c813f))) (q (q (w 0x16ba06ac0010b59 0x42b840db8002 0x3de00085d081d3 0x15ba07dc0010bad) (w 0x42e941038002 0x4460008a10820f 0x1e2a08cc0011415 0x430d41218002)) (q (w 0x4de000884e8253 0x1c2209fc0010c6d 0x450141478002 0x53600085f28297) (w 0x283a0a7c0010d29 0x454541578002 0x5a600086e082c3 0x214a0c5c001163d)))))))) (q (q (q (q (w 0x466441978002 0x6b6000851e8343 0x22f20dac0010ee9 0x46af41b98002) (w 0x7460008d3c839b 0x248a0ebc0011999 0x44a441df8002 0x7ce00088ba83cb)) (q (w 0x3842103c0011391 0x4531420b8002 0x51600081448427 0x2b0a10bc0010cd1) (w 0x44bb42198002 0x8a600087848447 0x2802119c0011a49 0x431c423d8002))) (q (q (w 0x3f600080fc847f 0xd6a122c0011b25 0x41e0424f8002 0x99e000864084cb) (w 0x163a140c0010a41 0x466e42898002 0x50e00081428517 0x1662147c00108f9)) (q (w 0x41c342958002 0x47e000811e8537 0x12ca000c0010b2d 0x512001c4ad0006) (w 0x3a5c05242b383ce 0x165406d42b988fe 0xb6c0d682b68577 0x4420d6c11d08fe)))) (w 0x14c02542b784b2 0x53425b8b468097 0xaf63fd87fd00a7 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6862891436129814577174),(1,990910677492433040),(2,1540340479806816278),(3,1338782651207984607975840436797446),(6,125356406538375),(8,125356406538379),(9,125356406538387),(10,657604719695413264),(15,1040450825363849240),(16,136904701501641),(19,47832447057946),(22,9150517408498885935224),(24,1827025),(25,170435509936150),(26,2072799),(27,1130528861332906129),(29,70428083376767420421308561),(30,74961887160650264221007992),(32,1116995523670302840),(36,10552357351061790654478),(37,8117414163180929843339),(38,463044285080111909486749368353),(40,1117024659453222940),(41,59380809392170),(42,2176963524517500731407),(43,8634076139426088837262),(44,562982942729805850),(45,10200997911),(46,68727262289997),(47,923324245609709713),(48,183),(49,66498447197151379519078544),(50,5801351034986359328315544640364566),(53,136355549880520),(54,43433863675930),(57,1540367976322482198),(63,9150666053128802877545),(64,8523395675534191108231),(66,190221015179275),(70,1053928084376207393),(71,8855279414832968810608),(72,139103120851101),(73,43433863675926),(74,13208765039629923311714),(75,1004401684225122383),(76,1425454),(77,14362001441),(78,68727597711447),(79,927840490559496207),(80,12766687287315572318227),(81,139103053152289),(82,428),(87,2028471242300489109506482273075206),(90,9298240005710560288847),(94,76473819401112416853278888),(95,2147663886),(96,856740954015589664296890794010),(97,932356183070220359),(98,1135035759427666013),(100,55497297280407560090479289735984594958),(103,8449613201737656893527),(105,1135039612953419936),(106,1693419988130267224),(109,206716307144808),(110,9224398960385429045401),(113,170427993727014),(116,1657386792527724592),(122,1139539913509257386),(123,1711436585663037532),(125,1711436585126035516),(126,7600878292671192629274),(127,20106601897586841789010156831325175814),(129,1657386792527921200),(130,131953878499355),(131,1711436585663037500),(132,247723820377620494),(136,3691397142),(137,517519691585273118271856623762),(140,48384350666807),(143,309517352276665844811805614114),(144,391858252860178502),(145,14362787926),(148,413),(151,2072763),(152,623994626214580098034163835014),(153,125358554357967),(154,1040455770481967273),(155,8121122904),(156,14020088512495348850715),(157,41210814525176860851703570560165994513),(158,24830951459),(159,432),(161,170158133145859495819728945311153234526214),(162,32439284351002),(163,420),(164,8412566580757211185313),(165,416),(166,424),(167,4464634531228745654297),(171,32438948806682),(176,2147696662),(180,14021083914122044071965),(186,1026942771368501393),(187,8412557568608946045081),(196,75566534713555744942579881),(197,56630755123279),(201,91819019944070),(202,94018043199622),(203,58830784872486),(204,124804368777350),(205,14905419600110310195234),(206,74962256293718157952106630),(207,99515601338502),(208,43435675926542),(211,194620672491619),(214,114860719424487788259008541),(218,26391433527334),(219,10846928735012546469894),(220,463901001410535438),(221,999913480378474635),(222,810740301567746063),(223,792729753027223687),(225,127008761110697),(228,113262180548635),(229,139105067213032),(230,43432856961041),(231,8486322025807343861928),(232,32989308706842),(235,3959685134),(239,8121024600),(242,3959685142),(244,9335137994166454911136),(246,132506722099376),(249,463901001343385614),(250,14905446625006609326090),(253,1058470170803527819),(254,102266259726474),(255,128655344124075),(256,128654538793098),(257,128655344099466),(259,6174687258),(261,72544035498868367010684970),(263,563016481458970653),(265,6174728218),(267,68726658097231),(268,2147721230),(273,58830449360938),(276,59380809195562),(281,1745010702),(282,16107954254),(283,13577348635934796931113),(286,48384350666774),(287,7785300018),(290,481917599077490714),(291,132506050625681),(293,1121528812259319953),(295,7600896327964785492000),(297,14351864157160289263626),(299,563012083009773610),(302,139104932888721),(303,8486466127797655748697),(304,1085489569880162446),(306,9224218816396844040279),(307,2150190453584475230452402949832710),(308,100067639189650),(313,1139539361136001198),(318,16443482301),(320,32342566095827116572925966),(321,7600743172038122463310),(324,7785340978),(325,3959873574),(326,626473226634517448222305796276),(327,549708249222767296874497179670),(328,28723617905),(330,58829241442374),(331,113259563843727),(332,100066027552795),(333,563016477901807671),(334,1085494515534741673),(335,14363025559),(344,76171182131349388552388795),(345,94012204048410),(346,9224425982534224330926),(347,3959873558),(348,563008782595235866),(349,206716575621224),(350,8634112167667311427626),(361,119305132712040),(362,1040445325121503367),(373,14429650968),(376,9261310487121888723118),(377,138551150198940),(380,5030634339535307484578848588816552),(400,12027664488512367419398),(402,12027736550504451858438),(403,614091105900292574227858055366),(404,199027308986435),(405,8892371097101610336457),(420,6775032976425482109485291602706449),(424,1126002722589614234),(428,1116978477884383260),(438,121509860958346),(441,2170465435547891206616247550935046),(443,767592345192441872949510070319),(448,999912930488664206),(449,999920627204333703),(455,1121521666440691869),(469,104580717400733504317603866),(481,1139532765475348633),(485,579423041480217957366827696266),(487,76171219020329538498928782),(504,1058448728514699406),(505,9150666052578510700704),(507,9187514494833112236232),(511,8855437070510163378320),(513,72846193346994698733568198),(518,9298280541963685781680),(528,8412692696942356586638),(542,4192710258614144095408718211193115768867061794),(545,14563647609),(546,1360149213027319825),(547,1026924081147371680),(550,999917329071677587),(554,136903627759817),(556,9187564041576778530976),(563,927841588460568591),(572,76171551088751611135893706),(576,1139539913643597977),(577,1117005966950203407),(591,116009685147786),(594,1121521666105155791),(604,1917155),(605,1884387),(608,24832032869),(618,16980582587),(626,4706091024657837483500576341147825),(636,8412715217689003688089),(637,13282160193960348811304),(638,1010267275345448851108805279782),(643,1288118013711278135),(644,118210788794518),(645,136903627767968),(648,9150634525730845032608),(649,76171514195260714602135752),(665,1058448728716075162),(666,1711436585998180381),(669,50583373832247),(670,1062978720112394410),(680,132505044123808),(683,1026919682832400526),(685,138554573168874),(686,131957302051020),(687,138554371817693),(688,76171182131349388552388778),(694,623997044324460247818276413593),(720,3394597274162481569814),(723,138554908500148),(733,1878064822126862391),(735,139103120892093),(741,12148146321),(748,1080977167783157775),(751,8892357563211104788655),(754,69521425950599287017750671),(759,1053968768856514614),(767,9187505491481610920081),(768,14351864145614343323654),(769,916151798998420677817390448690),(770,14499438098204019736582),(772,14315123789751604543522),(773,14942159955973048975366),(774,15089733908562725388294),(777,3449143),(779,3514655),(780,3547451),(782,1026924081214480544),(787,8412557567510642426009),(791,8412683686441143943313),(797,16980467919),(805,3547439),(806,8523373161384344993938),(808,9335137998015014084814),(812,3547447),(813,563016477834666013),(814,1085489569947058336),(826,9187564043226448298152),(829,1288072927291588630),(831,1035908187906162790),(832,3383631),(835,990910679237238937),(836,3514703),(838,1062978719843836079),(839,16175112367),(841,1080944184179867760),(844,3449175),(846,3514711),(848,139100771745960),(849,614088989837314325567086264472),(850,1085492869287567520),(851,4746655843865140855873666691719306),(853,3514715),(856,702641815480746012),(860,136905304703000),(861,3449191),(862,10552357353810033074230),(866,76171219020335033909338279),(868,32439284269081),(869,3481963),(871,132506722107567),(872,9187478466586117144721),(873,544997684231667760),(876,12322933991431280402446),(881,3416435),(882,1085497268072218825),(883,1117021358502240355),(885,1053922586415644778),(888,3449209),(890,9187505490932324892829),(891,1612416773058781282),(893,8191349778607792300230),(897,563012083009781840),(899,68727597662268),(901,1085489569879908491),(903,616566682935535485006744502326),(904,8892375604000712237256),(905,571997215260460429914624344232),(909,122060220260487),(938,571995401465889127551577735270),(939,999917878492373195),(953,8560329705972183711912),(956,819735405792378934),(958,102266662355002),(961,927821796849270862),(963,117659825143894),(966,7822338331537795268742),(976,138550546071676),(978,9335169523212539822280),(980,1116992771535577142),(981,9261193369337891561550),(982,1823994135250690054),(983,125359158263965),(984,8412715215490047869085),(988,1126002723327918234),(992,125359091212441),(1002,9150548933144977547322),(1018,8855473096552094556231),(1026,111834936590338226538299408),(1053,1753174),(1054,8634076139426289926282),(1055,8634076139426088599690),(1058,157234122457110),(1059,132505648357536),(1062,126456320278555),(1064,3481959),(1068,12618689956782866890840),(1069,8523422700980246069390),(1070,68916963049800271264268430),(1072,3547423),(1073,1035927976699158551),(1074,11142297321521979711530),(1076,8412710707492306550926),(1077,1085492869421310105),(1078,1288077326143643680),(1079,157234122457102),(1080,1121528812326477993),(1082,132506722082992),(1085,103371644007166285533864018),(1086,132506990739663),(1087,1044962122311065775),(1088,103914385932346),(1089,125356406628520),(1090,9187505491478926565521),(1091,188022327394326),(1092,563016481458970684),(1093,3481935),(1096,15369183352),(1097,1085489570484134048),(1098,132506722099345),(1102,1121521666105204940),(1103,1134987379708313724),(1105,1139536064547512480),(1106,1040449725382910154),(1107,1139536063943147673),(1108,139103523545288),(1109,3481903),(1110,1026942775260848273),(1113,119311441690744),(1115,157785757507622),(1116,111225787635561995961163824),(1120,1040432131183337622),(1121,3416445),(1122,86447494099212237502341152),(1123,6715335502891617730614),(1124,139104597278907),(1125,14315123807345938333762),(1127,139105000005820),(1129,2048215),(1130,139100771729562),(1132,139100771664026),(1137,2048207),(1138,563012083009732650),(1139,3416411),(1142,16711983319),(1144,190221686333466),(1149,1058470170803527855),(1150,8486434621845811880075),(1153,1693422187488927769),(1154,14430101705),(1155,842269899086766219),(1159,623996742093032377856596467912),(1164,3449203),(1166,6494024117452704669832),(1170,138554371817676),(1171,137451504312474),(1174,76473450457222096489210063),(1175,2170465435547780508135207559380998),(1176,11142315338119445266446),(1178,1666400589724663858),(1181,170428262178838),(1183,1085492868750647503),(1184,139103522988177),(1185,1126029114626760843),(1186,626471714997569024025664135313),(1190,1139543212648267957),(1191,1666385743700254775),(1192,136355885293748),(1194,96218677321870),(1196,3416427),(1197,16980582641),(1198,1135044010866090200),(1199,1026942774791471257),(1204,14020088508102268911676),(1206,127008760782983),(1208,9298244509317503516841),(1210,1026938926500774048),(1213,68916963067816319242567830),(1214,563013732679901276),(1216,125358889951436),(1217,100067639099446),(1218,132506990534832),(1219,136904500256972),(1220,9335178526562765693137),(1222,564567761451555793583522513031),(1223,1058467972115964102),(1224,1085496718114906287),(1226,14832787602),(1229,1062978719843958971),(1230,12148146336),(1231,9150666051479267565703),(1233,9150431837357522288792),(1234,132506453704913),(1235,1135044010866049236),(1236,66528037625944),(1237,1130521717258764434),(1238,16711794766),(1239,122060287877280),(1241,122060556279968),(1243,1121530462130905259),(1244,68727597793372),(1245,819734300642893839),(1246,819750799357165583),(1247,1288077324331466777),(1248,1117024664487215270),(1250,122060556312721),(1251,8389599320),(1254,247613398214211335395356065798),(1256,75566497644411818020651146),(1261,13356005721448725102666),(1262,1121528813870252208),(1263,9335137998015148032176),(1264,125358889861273),(1266,8486497688185728516296),(1268,1288061931168702486),(1269,85772108693537),(1271,122060556402845),(1273,109960827576454),(1277,1666400589724794962),(1278,396364598112100366),(1282,199018853261347),(1284,139103523430553),(1286,170430141227058),(1290,999913480378728583),(1291,968389382498762887),(1292,122060220801225),(1295,69521425955105635693084872),(1299,1288077325875019802),(1300,130307027828941),(1301,13208413754460270772294),(1302,792729753094414482),(1303,1932092074401251350),(1304,157785422118938),(1310,190221686227003),(1311,7302553858654636807934968194465862),(1314,1126024713963167914),(1317,1126002723126485146),(1319,1040450275608510671),(1321,1288072926284955665),(1322,104581381672699934144397391),(1323,1130531065322496166),(1328,2914918868503589240846),(1330,623997044324487282064853745838),(1331,8634076139976448901318),(1333,1012721393541574235948188811274),(1334,16617114724944771795730637837180223498),(1335,5756041755717075517473),(1337,1085489570752209041),(1338,122059549286545),(1342,72544183072845150305247286),(1343,157239759601690),(1344,132503701790865),(1345,8486322025257252274310),(1346,596754201993319784273983955086),(1347,1040453574210543817),(1350,72846525437937515333279914),(1351,1288072925815160849),(1352,896312544523829383),(1354,3394597274164025049110),(1355,190223900885021),(1358,1139540462862303419),(1362,927840490560290831),(1363,8892389111500186714283),(1364,100949475365900790123339790),(1365,139103053611036),(1366,1135044011470029001),(1367,1932092624492707862),(1371,2028456387322359833842423351623686),(1379,14765645969),(1380,235851150450710),(1381,819740897712545817),(1383,1288077323928805393),(1384,999917878961684563),(1394,1693419988130340905),(1395,14020088512500718198876),(1397,15772401851),(1402,222108463186019),(1403,9150666051479267508390),(1405,9224214310052061986962),(1407,138555176919241),(1408,8892357586303600722080),(1409,999917878961135639),(1414,1612416766616059942),(1415,108208048433055081739894822),(1416,8228090130622240235674),(1417,16980467934),(1421,118761685942470),(1422,8597218666330316988586),(1425,1288059731944095769),(1427,1044962122311327951),(1428,69521425959608685430431946),(1431,190221686292539),(1439,8523368657784717566090),(1441,13208413748962376736809),(1442,1288077325875019790),(1446,544755278406032920444406988938),(1447,1026942225639629000),(1448,9298244509318241714379),(1449,8670969628123868012742),(1450,1253430),(1451,136905372598441),(1455,1026942225236975816),(1456,1040449725315375251),(1458,157232310493198),(1460,188022394642454),(1461,188022394642502),(1464,122060556337309),(1465,8191327264457341853834),(1468,9224214310052397531275),(1469,788210208669253766),(1470,8523413684433464967302),(1471,14942159963120948363279),(1472,1040455773166624934),(1473,69823804979453883109982342),(1478,125908511481958),(1482,1121528813870399654),(1483,68916963067816868796694685),(1487,1049465171377447046),(1489,113259361722383),(1490,12322888959833724805134),(1492,1540279456911474743),(1495,131951865233435),(1498,1026919682966675591),(1499,1026919682899566760),(1501,56826413423925238221193362),(1502,842269349062525062),(1503,9224218816400871252138),(1505,1135039612953886896),(1506,8523413693231168536710),(1508,11745444009),(1509,127008760971335),(1512,125358554357905),(1514,126456052375686),(1516,1504261104783187982),(1517,8191277710015483584660),(1519,8670987641421523443850),(1521,1134986279055695888),(1522,9298158931028374454428),(1524,56826413423925238221193367),(1526,53198639723788536736989320),(1529,76171477306278366437310632),(1530,68915671597550781978534031),(1536,127008962691278),(1537,138553297805468),(1538,1135029165378240668),(1541,76171219011303095710113958),(1542,1040455770549117063),(1544,1053944579198673062),(1545,128655344132265),(1546,188030850195478),(1549,96768768688143),(1553,1558304301116940314),(1557,1121523315976298665),(1563,1080981022584717456),(1564,190221350682650),(1565,1135035757279961163),(1568,1085489569477165209),(1575,8486321995566612815926),(1576,68916963063313819462394016),(1579,927841582420713487),(1580,83568722632727),(1581,1855549574514278488),(1582,1711436585998188573),(1592,8670974130622171512970),(1594,138554573168781),(1596,9298194954321929101383),(1597,70730646949646492027437227),(1599,9298276032309361516649),(1600,9298240006267967332522),(1601,14020088508102268649501),(1604,122060287844497),(1606,70730646949646492027535531),(1610,1135024761962668118),(1612,999917878491947153),(1618,1026942225639727261),(1619,127008962429102),(1620,1135043457620181109),(1622,125356406538407),(1623,1135039055613829232),(1625,190229135458330),(1627,9150548930945954291766),(1631,1540297598852866070),(1633,127005338452137),(1634,238053864243226),(1637,128654941421674),(1639,125356406562984),(1640,113261778632782),(1643,75264524642109965081100456),(1644,98967321968656),(1645,126455918166118),(1647,117659959230487),(1651,1288131758478589974),(1652,12483526683),(1655,16711983320),(1656,100953940049993599566864398),(1657,103365838373009),(1660,1288055334098911249),(1661,65289927079803932852248712),(1664,74962256293718159898493070),(1671,118761148645521),(1673,8412715215486826291345),(1674,9150666051479267893455),(1680,1121528813870244016),(1689,8412715217689608093903),(1693,75264524628596969792864413),(1696,76473561101653341734576288),(1699,1693419988130340967),(1703,932341891634348167),(1704,188022327369750),(1705,96768164479022),(1710,188031051685910),(1712,190223900925981),(1713,932341341542989959),(1715,96768433111086),(1717,1121523314097250473),(1718,14942159963120948437007),(1719,1288072927291637782),(1720,10551929466763308433433),(1722,391853853202710557),(1723,1026919682362540187),(1724,1080943082922696719),(1736,1139547607473242282),(1745,102266795638811),(1746,166029410197518),(1748,8154420235271450837128),(1749,116010692018355),(1750,98967322066972),(1752,131953476305008),(1755,1396172515172605999),(1759,13208350699117684908079),(1760,1630361895893065770),(1761,104581381609634147943546934),(1762,1288061931168702478),(1765,1859737),(1766,9335178535360402374837),(1768,927843781712404495),(1770,130304208887976),(1771,1288131758478589966),(1774,1139536064883138775),(1775,11879653422),(1779,927827295346475041),(1784,10552654602935479763064),(1785,136351925075995),(1790,9298240005716868702286),(1791,12766281923774676959310),(1796,10552375358860546015254),(1799,1085495068377850032),(1801,1040450275608486038),(1804,69823878775441777262977166),(1805,6899875013319594303622),(1806,9298244509318174343337),(1807,1135039612953878697),(1809,916151800548483178192161341490),(1810,563016480049291293),(1811,7600900817820719300686),(1814,68727597400093),(1815,1135043459364593742),(1819,157232109068302),(1820,10552672603039532548143),(1822,74962256293718160435437736),(1823,1134992876326101017),(1826,1116996623987441784),(1827,1288061930967343126),(1830,837748700830187535),(1833,9298240006267967332527),(1836,1080949682677350433),(1837,1116971880478416921),(1838,1085492866602901675),(1842,8523422704829476823197),(1845,96768432914478),(1849,93469629595694),(1854,16712081454),(1858,12322934004626561294353),(1859,1540287703248658454),(1861,1288072926284922897),(1863,75264487735108272215695567),(1865,1504246261309030447),(1869,122059280818321),(1872,1932103069383385102),(1884,11677589519),(1886,369335855334293518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2500260 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaf40f385430451 0xafe2a181e70a62 0x12ac164c437026d 0x170c41985f50b2a) (w 0xb341fb8830859b 0xe2418482bf0abe 0xb5e29885c3124a 0x202c0c584371451)) (q (w 0x17d42e1892505ae 0x209c2a181e7057a 0x1f2216bc531057e 0x1f74093814500c2) (w 0x14c40f382bf05ae 0x170c15987dc857f 0xa4c71e42b38a62 0x70c1168dd50aee))) (q (q (w 0x13c25c81c510fe 0x1f220e1c53103fe 0xafc09381c30566 0x70e29885c30fba) (w 0x12e453282cd1061 0x156c0fb838900c2 0x70c2e3855f124a 0x5520e1c531057e)) (q (w 0x271404540cb8196 0x138c2bb8c0d045a 0x156c2af84b90bea 0x80410185c3124a) (w 0x55629882bf0386 0x3dc37f86f101b5 0x13ac2ca80cb018a 0x10345e18dd51062)))) (q (q (q (w 0x87c0e081c70326 0x156c419839102aa 0xb14160855f124a 0x70c10182010b86) (w 0x55629882bf0a86 0x70e5ca821f0819 0x1f4a149c6c509c5 0x15dc27142b38452)) (q (w 0xa2c3df42cd9822 0x150c145c2b30452 0x7140d4815503ce 0x14c40ff84b9059a) (w 0xa8c6ea42b3857e 0x7fc15f84b91856 0x71414542cd8a62 0xacc1668d010352))) (q (q (w 0xafc25c81e70a86 0x14c40ff804f02aa 0x77c52a8800809f 0x9e402584ab086e) (w 0x140c6ea80a50d56 0x299409884e309d6 0x2415f84b90bea 0xe242af81f70582)) (q (w 0x13c2e1855b124a 0x30ea025c0610a62 0x170c06d87ab0b2a 0x13c1148800809f) (w 0x53437886cb0a4e 0x5540f38543028e 0x80414984eb0386 0x170c2ad82bf0972))))) (q (q (q (q (w 0x12e298804b0406 0x1daa027cb650ed1 0x13c26b84b70432 0x4fc0a6886110a2) (w 0x21c46ea80cb009a 0x19c18b83910abe 0xb0416281950106 0x8845e184eb142a)) (q (w 0x6ec10182010766 0xc3c1c284030792 0x12c49284cd0bea 0x78c17c404f8a62) (w 0x8845e184cd009e 0x6ec10083850766 0x12c2fa89250792 0x2304024404f8a62))) (q (q (w 0x2d940b3876301ae 0x2dac21b84aa8093 0x11fc07b41318bea 0x4c43b18811192a) (w 0x18a431588c30d32 0x3754065804d0092 0x1a9c0e18e1d0082 0xb0416184b9009e)) (q (w 0x20c1108195058a 0x80c100831700ce 0x6ec20183b3142a 0xc3c1e483850722) (w 0x13342fa855f124a 0x10602585310a86 0x80c0dd85750395 0x14c42fa80410b86)))) (q (q (q (w 0x6ec10140418096 0x15742ad83890b86 0x17d4298804b0082 0x1260c2805a8083) (w 0xfa4052869d1751 0x13612c82448097 0x1f347128ddd0f9d 0x1eec3ad84750f8a)) (q (w 0x1f146ee404f88a2 0x4c64e387ce8197 0x10dc22887cd0196 0x232413d89508197) (w 0x1f3406584370262 0x4c622187cc8197 0x1c7a065c4510195 0x1e920aac173138a))) (q (q (w 0x5ce187830908a2 0x32c3ad804f02a9 0xbac3e289810922 0x32c027415588a6) (w 0x316c09d8c4e809f 0x4c43e781730f92 0x12bc3e581330f7e 0x112422784371602)) (q (w 0x1c7c22881290f9a 0x2604248804f138a 0x79c11141318f8a 0xda454187c90bde) (w 0xe041d9833106ba 0x35c03389bd10b6 0x1af43df8e471b8a 0x13c4e281310952)))))) (q (q (q (q (q (w 0xbac052861702aa 0x1f14248898108a6 0x13e06587bb0eb6 0x337c50484810755) (w 0x2da409787bb023a 0x1f14052869d0d56 0x13c091875b086e 0x4760c28cde8197)) (q (w 0x4c6052869d1ab9 0x337a09dc04f0246 0x13e027813b08c2 0x1f3c02789c70f99) (w 0x292027c4370196 0x4ee66f80cb9592 0x114423081558246 0x70e21b84430f9a))) (q (q (w 0x2d4c1d8836b107d 0xc5c0338467094a 0x261c21b823d017e 0xd422e87c50bfe) (w 0x48c02781c30f9e 0x337c38f817108a2 0x1f14228845d0bfe 0x70c3e78035009e)) (q (w 0x10dc0aa41c58e7a 0x12344c48b7082ab 0x1f3c01a87c502aa 0x1f2a0e5c04f0386) (w 0xed43e385ef012a 0x119c70c83c7125a 0x51c0eb86bb00ce 0x5c40e585c30f76)))) (q (q (q (w 0x112445681730e3e 0x7143e681551302 0xd402787c50e7a 0x3a8204ac1c30f9e) (w 0x231c3e484670772 0x250427c83c3014a 0xd404a81790902 0x1f140e187cf091a)) (q (w 0x1234565404f809e 0x1cf204acb550e7a 0xbf20aacb551596 0x29d417789451a82) (w 0x5ac3e28155006a 0x43c5ed4173812a 0x1cf4001803513c2 0x5ac3e2817105de))) (q (q (w 0x2560b9871f012a 0x1c7c04a816f0eb5 0x17c4f0409582e6 0xf740b8871e80bf) (w 0x1f1425684b10f5e 0x2d5439e815502d6 0x48c65b80ca821f 0x43c248817399be)) (q (w 0x260a087c04f16aa 0x43e08781c38552 0x271c65b84911159 0x1f3c3e281710e3e) (w 0x1f345aa873d012a 0x43e08781550546 0x257455685050561 0x1c1c168826482ab))))) (q (q (q (q (w 0x1eec0aa87cd0f52 0x1aac2368b2f06ba 0x29423a87af0916 0x85c1f484b30f92) (w 0x1f3c3df8123009e 0xd424980310922 0x5560be87c50bea 0x13c0e2c17d1a25)) (q (w 0x27ba0aac7c502aa 0x25d20e5c17f18a2 0x72c3d7848b079a 0x1f140b981cb82fe) (w 0x35c7098cde82e7 0x5ce249817283ff 0xe7c09183171635 0x1c3c2338e85077e))) (q (q (w 0xc38f84870dea 0x1f2c02787c502aa 0xa2e5cb8002847b 0x1f2c09486ed1a8d) (w 0x1a2411e87cd0f52 0x5fc3e387cb0522 0xd4048423d8f9e 0xd22048c04f047a)) (q (w 0x11b211ec4ab0772 0x62c07687cd01fe 0x48c55680a107d2 0x25d430b869d0d56) (w 0x2fc19d83db014a 0x11d424687af0916 0x211c00187bf08ce 0x1f1c048815502fe)))) (q (q (q (w 0x43c3e287770f86 0x69c04e4091809e 0x5e42b686b70f9a 0x48c66f821714d6) (w 0xd401884910f9e 0x13443e287bd0eee 0x294c0928e8b0122 0x29430b81550e3e)) (q (w 0x399411e40ed821e 0x3a2c076886b19be 0x1f140aa871f08ce 0x1efc048804f021e) (w 0x3b605286890c2e 0x162c2c8826f000d 0x11ac3d686b5034e 0xe740538125003a))) (q (q (w 0x294c36c81d717b2 0x1ddc38f84671d16 0x185c3df810f0f7a 0x51c48c80a50d12) (w 0x5543df871f077e 0x24426880ed0f96 0x124c02789ee814f 0x1f1405383cd0f5e)) (q (w 0x5e4010817281db 0x13c3e284b10f62 0x29c07684930122 0xe3c252828a8043) (w 0x2a72048c49302fe 0xd417483c30712 0x3b603781b8814f 0x36a207fc1270099))))))) (q (q (q (q (q (q (w 0x75c3dd412593e6 0x5ce29d875c82ab 0x69e15082a70021 0x3fe3be80ff1995) (w 0x1cfa02ac0550465 0x10dc0b9816d0b42 0x16c01a89eb1912 0x4bc04d8061012a)) (q (w 0x1d9a0b9c4751152 0x25d211ec74902da 0x122411e817317a2 0x12340b589eb090a) (w 0x233c05e8a1e82e7 0x81c16883e319e6 0x26c2298d0f03a2 0x1a843be853b0236))) (q (q (w 0xa9c4a081a50996 0x18404a816b08ea 0xd40b98e9b1556 0xfa454a40958146) (w 0x2f62ca814e8147 0x11b20a7c919028d 0x28bc0524173956e 0xc2c28289a6847b)) (q (w 0xa4623f88f084df 0x74410985cf047d 0x2772149c25907d2 0x230c0a542b18486) (w 0x22cc4d342b392d2 0x132c18983111042 0x1334265887c857f 0xb5e5158820859b)))) (q (q (q (w 0x1d9a076c23901d9 0x11d423f843713de 0x1ca11cc9b9138e 0xafc4488cef19be) (w 0x51c34c82391042 0x151424985c900c2 0x36a11cc2cd103a 0x17240d181a51952)) (q (w 0x13b409486ed1042 0x201c4768b8d057e 0x207403087c50526 0x2bac3ec85c9059a) (w 0x2bac3ec81270926 0x8e624982391032 0x19c5938a171505 0x8641ae83e3100e))) (q (q (w 0x28f45978213012a 0x79c2f884751556 0x7440a2809905a2 0x18ec0a588e701fe) (w 0x209435087d9024e 0xc3426481a50472 0x133426584cf0346 0x1f1207fc0610f8a)) (q (w 0x16a0a2c0611b7e 0xc7c13380d70a12 0x1f143f48789062e 0x26407f87f900f6) (w 0x1846538cdb0a32 0xc6c40381a50346 0x329c66d80ff0ff2 0x7460d281a300c2))))) (q (q (q (q (w 0xee42b485851039 0x133426584db1d26 0x53444581470d76 0x1f140dc82310362) (w 0x26407f87f900f6 0x336c0e8823980c2 0x1840d181a5194e 0x32a41b9858c83a3)) (q (w 0x6940a284f509a6 0x1f143f484bf0346 0x1840a389190d76 0x208407f87f9063e) (w 0xb8417e414591da 0x1f64350814484cf 0x7cc11c8931100e 0x1ec3e281b10502))) (q (q (w 0x4fc32581a50346 0x3fc3fc80610132 0x20520a2c1d11032 0x132426581450ee6) (w 0xab20a2c1a300c2 0xe7c1dc84b108a6 0x13840a683171116 0x132c0d184c9034a)) (q (w 0x124407f87f900c2 0xb8410141d191da 0x904679822717da 0x10dc62d4203828a) (w 0xf8436c84b10d02 0xa401182030e52 0xc5c19b8009005e 0x14642488311061a)))) (q (q (q (w 0x23b441084ed0ac6 0x3fc3fc81d119b6 0x12c2014c1a50346 0xc4418683e105a6) (w 0x3fc47688210922 0x247411542038ac6 0x3cc086878d00fa 0x904156850901e2)) (q (w 0xc3427680290406 0x51403083130622 0x74466d88ed1042 0x512014c1a50346) (w 0x16c05f407d8d1e 0x1f14014816b030a 0xa603e881d00c2 0x268c0e88453143d))) (q (q (w 0x8fc168817f07c6 0x964654829b0ece 0x1a343d087d90cb6 0x69401488191626) (w 0x13340d1830d0992 0x20840a280610f8a 0xa607f849111da 0xb440bf8cf30379)) (q (w 0x1f6432d829b0ece 0x694589868d0f42 0x1f1426681a30992 0x23b4410814500c2) (w 0xa407f87f90922 0x43624885be81e7 0xb4408682b30f41 0x6f42568cf308ea)))))) (q (q (q (q (q (w 0x1fe40d181a508a6 0x1f440e814501fe 0x3cc40c80290922 0x1840d181a5055a) (w 0x61c0de40f391da 0x69401480f3021b 0xa607f87f90346 0x3ce01480ff1801)) (q (w 0x12c40a2c4370231 0x20745548cd9030e 0xee418d87c500fa 0x1e1c0798cdb174a) (w 0x222c3fc81a3034a 0x3fc0148061029a 0x1e1c07f80ce83a3 0x33e0d181a50052))) (q (q (w 0x1fe40d181a50219 0x43606781d101fe 0x68c07f81bd0ff1 0x6f606781d1034a) (w 0x10dc2c486d105ad 0x3bc08c8a0d083e 0x1f440e810d037a 0x3cc66d831b019e)) (q (w 0x51c32c86990d76 0x1fe40148787027e 0xc4c03087c501fe 0x2504014c1a50346) (w 0xa44af89ea80fb 0x3ce1e98c98819f 0x3fe42281271461 0xa1a086c493076d)))) (q (q (q (w 0x72c35841a38362 0x20c00a80bf02de 0x2dc06b8067004a 0x20fc014829f092a) (w 0x5614f8429092a 0x6961d8875706dd 0x6941e3836f0219 0x3cc04441a5892a)) (q (w 0x540d2802501f2 0x109424a8061016e 0x12aa00ac29f0852 0xa7c2128495132a) (w 0x3d42b040f3816e 0x3cc1e883c7074a 0x9459f81950332 0x5414f8425016e))) (q (q (w 0x8bc29b85f6804b 0x3d624a83b7092a 0x27bc575816b0001 0x2d7c07a8099095a) (w 0xed41db83cd07a6 0x35c24f8015004a 0xa7c2148425092a 0x100409940018052)) (q (w 0xa40c287c10962 0x10040858002802b 0x109407983d30266 0x400480f9053e) (w 0x601480b700c2 0x69a012c1b1032d 0xa445640b78052 0x3d60148bb681e7))))) (q (q (q (q (w 0x228a085c029114d 0xa445441958052 0x4ce0148132834b 0x26920d3c0291301) (w 0xa442e41bd8052 0x4e014801283a3 0x32008c0290021 0xa444e400d8052)) (q (w 0x89e01486a48407 0x216a117c0291601 0xa444142398052 0xa060148a08847f) (w 0x1082149c0291769 0xa45e8429b8052 0xafe014893e853f 0x2d7a166c029169d))) (q (q (w 0xa45fa42d38052 0xb66014897a85af 0x1bd216ec0291319 0xa40ba42e58052) (w 0xba60148d7682eb 0x18ba176c029199d 0xa465242ef8052 0xbde0148e5c85eb)) (q (w 0x155a17cc0290f5d 0xa40f443078052 0xc2e014886a83d3 0x37201bc029006d) (w 0xa41c740dd8052 0xc460148974861b 0x1872189c0291321 0xa465643158052)))) (q (q (q (w 0xc8e0148710863f 0x177a196c0291109 0xa414643358052 0xcde0148868851b) (w 0x189a19dc0290e25 0xa40bb433d8052 0xd0e014867482ef 0x5221a2c0291a65)) (q (w 0xa427c41498052 0xd2e01487c08693 0x11621a7c029088d 0xa412e43538052) (w 0xd6e0148e6484bb 0x277a1afc0291d1d 0xa469d43618052 0xd9e014895e86cb))) (q (q (w 0x71202fc02900bd 0xa40e541c58052 0xa2e014828a8397 0x8ba014c0290121) (w 0x246187830905f2 0x8be4ce8c1301e9 0x90c17e82e301a5 0xdae07782b681a7)) (q (w 0x3052064c0c9073d 0x27ea1b7c7e701de 0x51c48c8303060a 0xdc409787f286e3) (w 0x348414a87e486e3 0x335c15882430772 0x387c13f82ff0972 0xdc43f8895b0a32)))))))) (q (q (q (q (q (q (q (w 0x2640f78222852b 0xac63e883050602 0x16041d083a90fc9 0xca4115854300ce) (w 0x88c344895903ce 0xc0417f80a50296 0xac41218519060a 0x141c542422b852a)) (q (w 0x1a7c43083d10aa2 0x90c13f80ef1aa2 0x293c0008e128653 0xc0406b80fe8003) (w 0x19c75e40ff8606 0xc0c18080ff0472 0x3fe3e883290fce 0x90c07f816b045d))) (q (q (w 0x79c60d83a081ff 0x1f9405282230d12 0xac4121822b01fe 0xc1418082ff052a) (w 0x4843f340ff8a32 0xbfc24984910fca 0x253a090c3030602 0x53e0a78303060a)) (q (w 0x3fc115caeb0fd9 0x3fe0a787d10242 0x7e43468a8d0d9d 0x12ec13f814f0fa2) (w 0x53c3e8412181fe 0x15e40c481ce845f 0x7e447d868d0746 0x9fc2fa814f0fa2)))) (q (q (q (w 0x48609080ff0976 0x4860908aeb045d 0x6c426e88510299 0xc1417f81210f4e) (w 0x15fa090c0ff0fd6 0x148c27585430486 0x53435d86cb09ae 0xc1418082ff028e)) (q (w 0x3fc3f581210fda 0x62401287a68313 0x3fc3f581210fda 0x276c115402585fe) (w 0xc14180814d0d96 0x4bc3f980250fde 0x12544c781a6804b 0x9207fc001065e))) (q (q (w 0x53c3e8836f0922 0x1ef2012c0a50d3a 0x742012c02500c2 0x124c19780010892) (w 0x53e0e981b68243 0x29c257830b07c1 0xd44d9807d0216 0x171425c40a7891a)) (q (w 0x1e0c5bd8eb88217 0x1ee4183418980ce 0x2d5a0dbc1f907e2 0x27140d341d18062) (w 0x5c4079873283a7 0x35c11c422b9c7e 0x35b40b1422f8246 0x203213fc02502ce))))) (q (q (q (q (w 0xcfc06a404b8096 0x253214ac4f309ae 0x85c41642b18ca2 0xa36158828c85ff) (w 0x11b41fd847b1195 0xc6418e86010286 0x218c0508085047a 0x124440483e910f6)) (q (w 0x29430b869d0d56 0xa3441688130f1e 0x9425d83950bea 0xac60128a6c8287) (w 0x38421b86870e95 0x11ec158823d0832 0x204c3c7847508ee 0x21430b869d0142))) (q (q (w 0x2943558a970ed2 0x7444dc882a810b 0x2c4429c8c710a86 0x4543ed835d03f6) (w 0x2141098b2f08da 0x2943558a970ed2 0xc4248880907d2 0xe542fa828d105a)) (q (w 0x54a042c1430976 0x3ec39582d102fa 0x2642a181e7088a 0x1504414847918ea) (w 0x12ec04288fb1336 0x3452042c5c50b92 0x33ea07dc00108ae 0x50e229817903c2)))) (q (q (q (w 0x20ba078c0f105b1 0x117c17c4153896e 0x29434480c883a3 0x7441a440c98772) (w 0x12b4243813283a3 0x7460e881fb8962 0x11ec25982b10289 0x7420a2c47508ee)) (q (w 0x16ec3ef41d182f2 0x20d40478697195e 0x10dc230805f1752 0x31c03087cb0016) (w 0x20d202fc3e900fa 0x12d425d826f013a 0x12cc17c836d08f2 0x124c40680b500be))) (q (q (w 0x3c24882350062 0x1f441b803702f2 0x114c025403782ea 0x12e03087cb086e) (w 0x1843ff82350515 0x17e0bc80370096 0xb84525834f06a1 0x29c02f80b50b8a)) (q (w 0x84a02fc1790256 0x17c082808f88ea 0xdc0bc80610006 0xd54188405f8096) (w 0x33ec0a180390612 0xdc025805f101a 0x1ffa01bc00b02f2 0x12bc1e38039839a)))))) (q (q (q (q (q (w 0x12440b881a705ea 0x12c0fd80388097 0x1843e5805b0922 0xdc3a7872f02e2) (w 0x20d417280388097 0x16c2468837017a 0x1cbc0b880610f96 0x20341f480370e9e)) (q (w 0x3345a640398096 0x2b3c1e38133022a 0x1ffc11a8861095e 0x27f45b480710d3e) (w 0x203401c8003086e 0x3c39781710096 0x1f2c01b805b0e9e 0x16c098400380c2))) (q (q (w 0xe601b80610f96 0x11e441a826f0975 0x20dc17c836d017a 0xc401a80b50966) (w 0x343c0e287ff0bea 0x1f2c00783e90072 0xc01b874f00c2 0xe624880f2806f)) (q (w 0x5fc0018037101a 0xc5d781608007 0x114c051880c806f 0x1764119404b886e) (w 0x20d432d87de80bf 0x26412082ab067a 0x11fc0258d0f00be 0x5bc397807d106e)))) (q (q (q (w 0x1db401b816b1cb2 0x12c201bc003175e 0x60c229849105de 0x3bc406805b01ae) (w 0x1c410c404b806e 0x1ffc025872f02de 0x81a025c0030eda 0x35c41b847f15a2)) (q (w 0x3bc40684530922 0x2ebc3b6828100b6 0xdc02d804b0006 0xc4424484ae8007) (w 0x944974037806a 0x1c6012860a8097 0x232a053c0250c19 0x9430040b5804a))) (q (q (w 0x31e0128604817b 0x10f2066c0250f59 0x945bf40f3804a 0x50e0128252820b) (w 0x47a003c025000d 0x124c3854025804a 0x5e62e281b6823f 0x7a20c1c10b1489)) (q (w 0x12440e541b7806a 0x476030811c8397 0xd120e6c0610d79 0x12441ad41e98926) (w 0xa2e1e8835e84a7 0x268a16cc36506a5 0x170414642e580c2 0x1960708064851b))))) (q (q (q (q (w 0x2fa070c64d0001 0x13439042f581de 0x59467c89bd0e5a 0x13604c80a50c2e) (w 0x4440528587155d 0x11b2072c0e5026e 0x182209bc2b108f6 0x124c41f42b1817a)) (q (w 0x9045ea822c8603 0xc6c0d0430380c2 0xc1606f80928343 0x1f8a184c4910e35) (w 0x8fa18cc7e1138e 0x2294288432984e2 0x114419182cd0492 0x211c113865d089e))) (q (q (w 0xd62166c49107a2 0xc8e2d5870708fe 0xe4179c2f319e5 0x302c1ac8e58865f) (w 0x36b415481e303b2 0x1244115832f02da 0x33cc13b824105d6 0x12b20ecc03902d6)) (q (w 0xf641ee81a7034a 0x5ac24881d9006e 0xb8415b8720806f 0x78e369872a83b3) (w 0xc4403183b904a6 0xa8c13c873117b6 0x8ec1218cd90e5e 0x37c0ec82fd0462)))) (q (q (q (w 0x184087849102e2 0xdc4f582eb02d6 0x416082819a806f 0x12440d283590455) (w 0x76601c82eb02da 0x8ae248844f1911 0x74e24881d30959 0x76415182a91b59)) (q (w 0x8ac0b5816d03a6 0x383a0ecc2eb0072 0x9341ef83110076 0xe40e981d91cb2) (w 0x2864188403b82d6 0x5ac24882f90916 0x19e20ecc03b13d6 0xc9402380c7818e))) (q (q (w 0xe744d484f7035e 0xa1414380ad073e 0x8cc38c87230e5e 0x1a240ef817101be) (w 0x104c09f8659014a 0x11441dc8e5b1746 0x12b42578227086e 0xec4f581cb03b2)) (q (w 0x124417580370132 0xde030810f02d6 0x12c401dca1905f1 0x124422980ad895a) (w 0x1460288770835f 0x1c844be8aeb0119 0x1cc43998be30cb6 0xa2c028816f0e5e))))))) (q (q (q (q (q (q (w 0x12c44d78c0307c2 0x114c256809508ea 0x43c01b81af0922 0x29ba0ecc16b00c2) (w 0x26bc16e80f1016e 0x6bc0de84011882 0x5ac25681d90962 0x2de248803708a6)) (q (w 0x1dcc0c98241120d 0x18406e810b14ae 0x1546e8823281bb 0x154179809880ab) (w 0x279415380dd19d2 0x11344d782dd1a1e 0xaac03582ef01ae 0x12c41ef84ad053e))) (q (q (w 0x1562488e9b08a6 0x2dc24884ad012a 0x43c0b5803708a6 0x124405b817500c2) (w 0xec2564037806e 0x1a4a01dc491034e 0x124421a40038006 0x256041809880d7)) (q (w 0xf2a01dc03b0621 0x20600480810666 0x12440b08b03040d 0x6400d8196816f) (w 0x11402382228033 0x3762fa8926808f 0xe640be814508d9 0x1e6c6f884830142)))) (q (q (q (w 0x1a7430b88391002 0x2bd2078c0a50d56 0x33404e8e87042e 0x110439b87530e86) (w 0xfc20a801b01e2 0x337c05f8161110e 0x13040308cb70246 0x2940a5869d0dc6)) (q (w 0x124424980350062 0x1dec4e681368037 0xfa436480a1047a 0x26fc01f86ab0d3a) (w 0x2fc03c80a50c2e 0x26fc67381c90042 0x130405286170926 0x1244091814b0dc6))) (q (q (w 0x185c66f8035118a 0x48c21d843f014a 0x26fa01fc49100c2 0x124409180a50c2e) (w 0x25c6b5809880f3 0x200c3e78c79060a 0x12440918493006a 0x35ac413409d862e)) (q (w 0x3a1c10b809900ca 0x1a7430b8d71012e 0xfa411e8317014a 0x8d45ab8cd080cb) (w 0xfa411e809d00ca 0x124409184930062 0xfc03c811501ba 0x12440308cdf0036))))) (q (q (q (q (w 0x2640bc874c8037 0x85c39f8067022a 0x21b405f81611ade 0x6c3a987430e7a) (w 0x48c66f80a50c2e 0x124c01a849100c2 0x28418e81728037 0x20043cd888707d2)) (q (w 0xfe220843b0202 0x165416882650fa9 0x1d4c38383e9165e 0xd42fa803f0ea2) (w 0x5ac25984750926 0x1a7430b84370062 0x1b8c26080a50d56 0x124400d809b0296))) (q (q (w 0x43c49d877c807f 0x196403082a30552 0x4541094065827e 0xb2c13e89b680f3) (w 0x94403c85f5059e 0x194030810f0222 0x12cc23a84910136 0xfc21b803102d6)) (q (w 0x212032c01b0202 0xd7474382f904de 0x56439a873f0e9a 0x2cbc10b846d022a) (w 0x1d0c1f488f1152e 0x192c01f80650ea6 0x4fc34e86ab0df2 0x124c01a80a50252)))) (q (q (q (w 0x12cc23a84910136 0x10dc018801b02d6 0x6e052869d16d2 0x582018c99f0131) (w 0x48a01ac0210532 0x12440308cdf0036 0xfe74587208037 0x1d6a032c2170f91)) (q (w 0x12ca03cc0211ac2 0x8f421b8159011e 0x29434e816b16d6 0x843ad408587d2) (w 0xa84153877c811f 0x37618f8bc4813b 0xa846e582a7001a 0xa9c04b8cd081e3))) (q (q (w 0x124c24880610246 0x6e00d82a10036 0x20ea04bc8b71689 0x1bec53341018072) (w 0x40467341378036 0x1f439f805b197e 0x5161b5810e8203 0xcaa0acc01b0bed)) (q (w 0x8a415e41738036 0x1a6034816482f3 0xc2a0ecc01b14e5 0x114c41d41df8036) (w 0x6c15f83b4840f 0x6c4878260844f 0x6c1e883cf0453 0x8d6743882a8457)))))) (q (q (q (q (q (w 0x2141fd815d0191 0x84c74380a10316 0x1e6c41588010636 0x1aac34e86170136) (w 0x51c48c84c1014a 0x11ac20f4085806e 0x1e7a050c31b0342 0x6340c8879311ca)) (q (w 0x114c364801e8193 0x27bc0248ce682bb 0x2a1c0d2818b895a 0x404390418d8036) (w 0x7c02d87e1151e 0x185c0c6845302ba 0x123a00fc0a50d3a 0x12b44d7803b0802))) (q (q (w 0x6c06b8049085e 0x339c0bf80ac8077 0xc62056c01b0076 0x185c056843702ba) (w 0x5743e94101814a 0x185c080818d003e 0x4c40e2401f814a 0x72474581e50e42)) (q (w 0x20ec0778a2719ce 0x6c0528617003e 0x1f3c64481a4803f 0x14d4080c467095a) (w 0x1eec3ad8dd7039a 0x1f34010804f0f7e 0x29437c8617003e 0x7e00d80610252)))) (q (q (q (w 0x2b20aec01b0315 0x1c82056c451031a 0x5fc74581e5065a 0x3bc5138ce70392) (w 0x29430b80ad1076 0x1f3a056c01b003e 0x1864233816904ba 0x4fc0eb86f90d56)) (q (w 0x843ad8129014a 0x18405687bb00c2 0x72c6eb401f803e 0x8e403380a50c2e) (w 0x7c06b80ef1076 0x39449d873e815b 0x5fc0e881fb086e 0x37cc67481470c26))) (q (q (w 0x19c090883b0036 0x2b400f80bf02c2 0x19c437873e815b 0x20ec000823908ae) (w 0x48606b80ef01be 0x6c014817f0659 0x1840908ce70053 0x2b40528617003e)) (q (w 0x42258754815b 0x231a090c01b09a2 0x2943558079030a 0xe540ff80611076) (w 0x18400f804f0002 0x27a4047401f815a 0x29430b87bb003e 0x200200fc061015a))))) (q (q (q (q (w 0x5fc35140ad8506 0x62e00d83d10616 0xee01d845300b5 0x43c01b836b0135) (w 0x5120c6c061003e 0x51601b809b00c2 0x64656383d3066d 0x6c0e840838106)) (q (w 0x1cfc0e8875c8343 0x6c390817102de 0x5c404e873e83ff 0x11d4674821282e3) (w 0x32c21b84ad038a 0x5ac0c681710e42 0x26c030810f01de 0x7e00d801f006e))) (q (q (w 0x3243fb80251005 0x3bc093805f0cf6 0xdc04d80a50c2e 0x32621b8d0e80bf) (w 0x49c02f867b0ff9 0x26c052861701de 0x19ec6f3405f806e 0x94416418d99d2)) (q (w 0x7cc08480259026 0x68c012410983de 0x4240ad8245031e 0x18408781470c26) (w 0xedc5488a82804b 0xcc11641098036 0xc820c7c1470c26 0x3bc07580e7018e)))) (q (q (q (w 0x81403881f4818f 0x57c0f981b9008a 0x1a2022c0e701d6 0xcc40924069822e) (w 0x542188c05022f 0xd2c02a845317ca 0x12441d828103a2 0x1eec06b80ef00b6)) (q (w 0x26a20d1c01b00c2 0x72c0e887e10faa 0x1f6c0d18ce70052 0x7c03080a50c2e) (w 0x27402d41ef8036 0x3d204ec0610f76 0x90467981bf04ee 0x2643908303030e))) (q (q (w 0x2fc0498e8b00ce 0x185c0f787d3013a 0x6fe3ef801f014a 0xf3409981170861) (w 0x114c25884ad002a 0x16c024883b0106 0x5600d80d701de 0x18640b48b130f9d)) (q (w 0x29409f86f90d56 0x54010875b0252 0x45e00d8061037e 0x45e08b81e5037d) (w 0xa2c39781e30e61 0x33e40b282110772 0x114c2588d0f095a 0x12409381571076))))))))) (q (q (q (q (q (q (q (q (w 0x6fc12c80ef00b6 0x45c05286170132 0x343a0abc01b003e 0x13c0eb89bd030e) (w 0x55c0b041e380c2 0x6fc08b81e3024e 0x6940098112822f 0xec089c2a1091a)) (q (w 0x114c25880d7054e 0x57400d804900b6 0x3bc02d883b08a6 0x4020abc0a50c2e) (w 0x1efc0eb8169039a 0x55c02780210eb6 0x1be430b86ab0c32 0x18409480a5027e))) (q (q (w 0x79400d8117037e 0x2a9c58e4101837e 0xf44030824303da 0xcdc0ec41178036) (w 0x33a40338e0902fe 0x2940b080bf0c2e 0xf440d181170132 0x2a120abc01f0202)) (q (w 0x78c0eb824300ce 0x16c00d83d100c2 0x4041e8836702ae 0x55c09381610036) (w 0x14f408f81fc824f 0x49c2aa8369022e 0x20ea08bc101003e 0x3a1c0bf8721065e)))) (q (q (q (w 0x1a7404c8ce71d16 0x29404e80930c2e 0x12ec14687db0fa6 0x24e0808117003e) (w 0x12ec146803b03c9 0x24c0808117003e 0x2741b5883a813b 0xb6c02c409d8126)) (q (w 0x846d1875b0f9e 0xa340308093013a 0x40408b801f0976 0x7fc06480ca80b3) (w 0xadc01b809b02d6 0x43c01b809b01de 0x1f4a049c06100b2 0x1a741b587db1d0e))) (q (q (w 0x3bc00f8093014a 0x16408780370136 0x6c123405980c2 0x2760b887208127) (w 0x1f6c3ef89a90fc1 0x15c0048a828193 0x2600d80610602 0x10dc064814503c9)) (q (w 0xa40e881fb00b6 0x7c030802102fe 0x3bc10341018036 0x19c19b411780b6) (w 0x58430b81a310de 0x33a41e98ac7014a 0x58400a804c823f 0x65200ac06100b2))))) (q (q (q (q (w 0x1d6c0d687cf009e 0x1be40d180150f92 0x4a40b086ab0c32 0x18402c80a5027e) (w 0x136080811f19d2 0x17bc0cb814f09ad 0x2403883170c7a 0x19c00b89bd01b2)) (q (w 0x1c7c39e8cf900d2 0x1ddc3e481550eb6 0x5430b86bb0f8e 0x7c052814702c2) (w 0x614674806100b2 0x4040268009830e 0xc5c65983b0802b 0x2b1c21b84750232))) (q (q (w 0x19c0b583d31a1e 0x43c0778ce90466 0xdc05286ab0136 0x3234084401780c2) (w 0x11d404c847106ba 0x7fc140834b004a 0x1aac00b89eb011a 0x3bc11980a500ce)) (q (w 0x5401b809b021e 0x7c030810119d2 0x32200ac01b00b2 0x71466f843703ca) (w 0x5fc01c8175065a 0x5e00d801f00c2 0x16c07781af1075 0x960bf80610042)))) (q (q (q (w 0x58c0f2803f0391 0x185c00a8017004a 0xadc0644017814a 0x5fc19681c5086e) (w 0xdc04d80ef003e 0x6c0308021002e 0x941b5809c804b 0x8400b80370136)) (q (w 0x15441d401780c2 0x58402d80ef00fa 0x337a012c01719d2 0x308c03e847503a6) (w 0x29415c86ab0f9e 0x1efc3ad803500c2 0x16403080250f92 0x9600b8ce9002a))) (q (q (w 0xa9c61b8113091d 0x45c0ae84b1135e 0x58430b80d700b6 0x5c6748015014a) (w 0x1efa01ac01b004a 0x9401a803f94fa 0x5c00a805900c2 0xd60248160804b)) (q (w 0x1840128187007e 0x5c674801500b2 0x26402f8dd0804b 0x3bc119816b05e6) (w 0x43c01b8ce90136 0x2fb201fc05900c2 0xab40f08955123a 0x264679824104ee)))))) (q (q (q (q (q (w 0xfc12e807d031a 0x29430b816b002a 0x26c077823300ce 0x43c01b801719d2) (w 0x2a9201fc061004a 0xfc4f582a70542 0x26c08780ef0466 0x5c6748025006e)) (q (w 0xab200ac061002a 0xbf4246897104ee 0x1841ef824d03b2 0x6c0bf82d90616) (w 0xb640e5818a802f 0x3932012c01b02fe 0xfe12780bf03ca 0x56c42680a10391))) (q (q (w 0x63a026c0370136 0x1565d180990486 0xfc026823300ce 0x5c01280a50d3a) (w 0x7c010830b00b6 0x6c00a806100b2 0xfe0498014802f 0x4dc19b83ad1651)) (q (w 0xf441668847095e 0x8c216404d8036 0x2f942008da9024a 0x185c0ae8893036e) (w 0x35c08b805b1076 0x1840b080fd014a 0x54026801719d2 0x6c01f801f00b2)))) (q (q (q (w 0x1eec23381d68047 0x18401f802300bf 0x7c02c8015009a 0xf7c09884b08047) (w 0x8cc03380550036 0xdc04d810f01de 0x16400f804d0046 0x5c674801500c2)) (q (w 0x5ac00b8008802b 0xd402f4009802a 0x540b581870012 0x26030801719d2) (w 0x5615482a30685 0x5e3fd86031001 0x10ca00fc4550241 0x6c25840238036))) (q (q (w 0xfe00d83b4806b 0x12ba02ac01b0959 0x6c1d940598036 0x1a600d842e80bf) (w 0x224a03ec01b135d 0x6c2f2409d8036 0x32600d8aea8143 0xf3a06cc01b16e5)) (q (w 0x6c41e40fd8036 0x42600d83268203 0x31ea089c01b0375 0x6c18641178036) (w 0x47e00d84e48233 0xcb2090c01b07e5 0x6c1c141258036 0x4de00d828e824f))))) (q (q (q (q (w 0x98202bc01b00ad 0x6c06741458036 0x53e00d83fe819f 0x7ea048c01b0121) (w 0x6c04041558036 0x20622080e48037 0x672072c2410131 0x7e404c41578332)) (q (w 0x21e043809882bb 0x2220b1c1c70131 0x90c04c4089841a 0x5c6106820082d3) (w 0x2620bac1f70131 0x88404c418d844a 0x6560e08098831f 0x2620ccc21f0131))) (q (q (w 0x8343b9419d92aa 0x69654180988347 0x2df20d6cb790131 0x8345c141af841a) (w 0x6ee1498098836f 0x2620dfcbbf0131 0x28b404c41c19816 0x71e5e48098838b)) (q (w 0x2620e4cbdf0131 0x3d404c41cd85ae 0x60e0c1809881eb 0x29920e8cd630131) (w 0x386c04c41d7841a 0x786615809883b3 0x2620f1c20d13a1 0x83408b41e5963a)))) (q (q (q (w 0x7be1838098822f 0x2620fac5330131 0x83415a41f78626 0x73e0e7809883f3) (w 0x2620fdc20d05e1 0xb5404c41fd853a 0x80619a809883ff 0xcea09ac1350131)) (q (w 0x52404c4205841a 0x81e60680988293 0x26210fc8fd0131 0x353c04c42219ca6) (w 0x8361068272844b 0x26201ec03d0131 0x2ef404c402d805a 0x8e66808098845b))) (q (q (w 0x262069c0d30131 0x20c04c423b9986 0x26601b809a8107 0x16204dc47f0565) (w 0x5f40924241866e 0x5f657f8512824b 0x90e228850b00aa 0x20a2086c35d0219)) (q (w 0x2c345a8415382a6 0xafc113805f062e 0xc040808338844f 0x9061e882408203) (w 0x2da2122cb5100bd 0x97c5b440ad815a 0x221c056831b046a 0x2da418d825e846b))))))) (q (q (q (q (q (q (w 0x22056c0ad110e 0x1fc15d4247855e 0x4a437688311066 0x93626a800880ff) (w 0x22127cd910011 0xb7c004425384c6 0x976173800884b3 0x2212fc5c50011)) (q (w 0x4b4004415d82ba 0x9861628008825b 0x22131c2e10011 0xb2c004412b8256) (w 0x9be2e1800884cb 0x22139c2cf0011 0xb04004427d858e 0x5d60ba80088503))) (q (q (w 0x22141c2e30011 0x91c44042858586 0x4be09780088517 0x22064c0c90011) (w 0x6b4004428d9902 0xa3e46c8008835b 0x220dfc1bf0011 0x2fa400441c18382)) (q (w 0xa665dd80088527 0x220e4c1c90011 0x734004429d924e 0x60e0c18008839b) (w 0x2214fce450011 0x76400442af9c4e 0x78e0f1800883b3 0x220fac1f50011)))) (q (q (q (w 0x292c00442b386a2 0x7de0fb8008856b 0x220fcc1f90011 0x2bec00441fb83f6) (w 0xaee5408008856f 0x220bbc1770011 0x52400442bf91aa 0x87e10f80088293)) (q (w 0x22003c247000d 0x83400442218442 0xf601e8008841b 0x22160c7b90011) (w 0x8b4004402d805a 0x99e1338008845b 0x22069c0d30011 0x91c02240098216))) (q (q (w 0x42e0ce81ee808b 0x2a405585ef0b21 0x331409f40a981ce 0x1f3c3d4858a8157) (w 0x1b9c41540e78bde 0x7be0178300833b 0x1f3a112c087044a 0x20b2123c7c704ae)) (q (w 0x562161c5451b82 0x37043ff426184c2 0x250c0e442c59052 0x6b40e442c784be) (w 0x1b0451f41ad858e 0xaf2063c143018e 0x12ec11041c99bfa 0x6b215ec15d049e))))) (q (q (q (q (w 0x2f0a0d6c25f0976 0x4ac0cf42cb83ca 0x9dc13e419f825a 0x91437b803e859b) (w 0x7b2122c4b7007f 0x88410081e583ca 0x6b40fa82c10c76 0x7b625d825f02ba)) (q (w 0x4cc0f482d300bd 0x1a202fc3ef0536 0x17c06b803b009e 0x86408d806702c2) (w 0x17e0e5890500a2 0xfa40338b4501cd 0x29430b81230202 0x8b402f81471232))) (q (q (w 0x17e0f6812f02ea 0x4060918cdf110d 0x1f3a099c2a10375 0x4cc08041bb80f2) (w 0x89402b83170662 0x29434e805f010e 0x234a02fc17503da 0x7042c08b9f0082)) (q (w 0x424043818d031e 0x7b402f83d10456 0x16c3ad405f825e 0x2fcc0ed8d528213) (w 0x9c413441c19786 0x5e416182c48397 0x1b2c0f381c900fe 0x42203fc1ed029a)))) (q (q (q (w 0x29430b81670432 0x5fc0e080670213 0x1fc0698169030a 0x17e0f6812f00be) (w 0x227a03fc1c7039d 0x19fc37586931172 0x69403f8231039a 0x87c14781290dae)) (q (w 0x71e0f781d08383 0x21e10f81c1010e 0x28400882a119bd 0x377c072814f0116) (w 0x59c06b807f039a 0x29430b81a500ce 0x48c66f80ac8117 0xac01781331356))) (q (q (w 0xae0058e731cd6 0x59c03f813319bd 0xadc01580670612 0xf4043808b0016) (w 0x29434e861700be 0x5a4165402b83da 0x17c015802f851e 0x46c047402b83da)) (q (w 0x185c0918165168a 0x846e1405f814a 0x1f2412387ca8043 0x21e130802a80ff) (w 0x1f243e788890f95 0x71c0d240a18f9a 0x3240558133843e 0x21e043802b022a)))))) (q (q (q (q (q (w 0x584055c03b0245 0x4540608021029f 0x29435586170056 0xae0978087035a) (w 0x63c20f83170601 0xa0417e80ef07d2 0x1cca043c0a50d3a 0x55209cc16f0272)) (q (w 0x8cc09c80510262 0x20c097809901de 0x19c09486f902d6 0x238c043802d0266) (w 0x43c04c816b01a6 0x21e01580c9043e 0x4c6678815b0425 0x4e604c80370392))) (q (q (w 0xa9c0bb82a1047d 0x56c0988dfe82b7 0x4e40f3803d015a 0x15401a84750772) (w 0x4bc07780cb086e 0x43c04c816b01a6 0x1a74344802b006e 0x32404380a50d56)) (q (w 0x2b9412a80f2807b 0x165449a847501ee 0x10e43fa8c7900aa 0x32c09e823d086e) (w 0x4bc077808507d2 0x43c04c816b01a6 0x4a437c86ed0056 0x32404381471232)))) (q (q (q (w 0xbb2015c03d022a 0xac151803d8552 0x4cc033805e810b 0x17c006808a80bf) (w 0xa3c12182a30552 0xbec735400d805e 0x5fc0c2810900ce 0xac0f68085001a)) (q (w 0x1fc02d8160801b 0x57412682ab1cfa 0x3408a802b03ce 0xb1c0b481e4805f) (w 0x29fc099405f857a 0x17c0528617022a 0xac00684bb005e 0x584155805a810b))) (q (q (w 0x21405286ab0042 0xbc02f8115049e 0x36015800d0976 0x72474382ff104d) (w 0x16e15589ea805f 0x15401a812f02f9 0xac0068e7d02d6 0x10dc230813a806b)) (q (w 0xdc04c802b006a 0xd8c062400d801a 0x1c92015c2131872 0x1840064035900a) (w 0xc7c1508100801b 0x15c11c8317032a 0x270202ac4b91a2a 0x29434e8055031a))))) (q (q (q (q (w 0x15600681f50972 0x15e17e81991381 0x12e400680310459 0xcc11c405f83ea) (w 0x4fc32c80bf00ce 0xcc07780aa8067 0x29435584b90042 0x3409781f500aa)) (q (w 0x1d4c44487508043 0x144153816d0e9a 0xb4412c826305da 0x43c001805703ea) (w 0x34097802102d6 0x2c0fa84b902ea 0x96418f400380be 0x9f4004813515ee))) (q (q (w 0xe006800304e6 0x2e001828502b1 0x8ec1608013056d 0x72c0014021801a) (w 0xcc12980128067 0xc005800d0476 0x99402089848007 0x106c1438cb68017)) (q (w 0x29409f869d0cb2 0x3641f1811d0246 0x6f425384a90822 0xa5c6a981a909be) (w 0x81c116800b07be 0x9ec13c80410b02 0x2f0c150827104ca 0x34c0b482ed0292)))) (q (q (q (w 0xc006812f1c3e 0x2e0ae84b902ea 0xce3e780650f7d 0x1efc3ad811b0571) (w 0x82020c7c90f9e 0x34a010c00b04be 0xc0fe827d0292 0x86010800b001a)) (q (w 0x3400181fd0651 0xa42001c0210016 0x984001400b91ce 0x48c01380328043) (w 0x2cc05d806a8067 0x1de4013812280ab 0x4b425c81ff1a2a 0x1f3a02bc1150256))) (q (q (w 0x9c3e587c9041e 0x48c02b812f00a2 0x454006802d1a2a 0x32425c80210006) (w 0x39401d8466804f 0x4ac096815680af 0x15c735405f801a 0x3040b2812300ce)) (q (w 0x84001811502c2 0x9c05286ab0c2e 0x3d2013c12f0192 0x5a413781bf04ba) (w 0x1d6a02bc00d03fa 0x25c31487cf0016 0x19c5b0812302ca 0x39ac0e281d90352)))))))) (q (q (q (q (q (q (w 0x340ff81151ace 0xc010802700ae 0x69a005c02702d2 0x15403484df10ea) (w 0x71405d80b31ace 0xc08a8033001a 0x2c06480270042 0x2e0138169025e)) (q (w 0x1cbc399847f12f9 0x5bc0418be3011a 0x3240b5805f00a2 0x340ff812f005a) (w 0x9e001800b0042 0x8409781830441 0x34018805e8043 0x4540158dfe805b))) (q (q (w 0x2943558099006e 0x9c09784b9005a 0xe00180210016 0x5ac00181f701a5) (w 0x240ac40038016 0xe03080028017 0xc0f082a305d9 0x860ae84b9001a)) (q (w 0x9e07080fb01f1 0x332c3d0809b1b59 0xa6416882631b62 0x2409a825f025e) (w 0x260068021056e 0x22015c27104f9 0x4a004c0030546 0x3406484b9026a)))) (q (q (q (w 0xb32009c0090042 0x84004801304a6 0x4e13b802a8013 0x6ea013cb61004d) (w 0x29430b86ab144e 0x32425c80270246 0x2408a800d025e 0xd8c5e58a60804f)) (q (w 0xabc0c986eb0312 0x454006812b025a 0x32425c813505d2 0x840048027001a) (w 0x37c15282ea805b 0x289c091811502c2 0x45402080a50c2e 0x9c016819f0192))) (q (q (w 0x26001812f0012 0x58c739800b12d9 0x9e04a810a8017 0xc013802900b5) (w 0x32425c813501ba 0x840058009006e 0x39f400182a3001a 0x37c2001c0610006)) (q (w 0x238a004c2a718ba 0xf4c089400b84be 0xc52006c28103c6 0x38e2006c00d030e) (w 0x98c02882ed0012 0x1be4052861705a2 0x582004c00d0252 0x5fc02480510236))))) (q (q (q (q (w 0x1fc004831502d6 0x79c00182690016 0x2c0b84009825e 0x260018009001e) (w 0x209c416854502f1 0x724105807b03e6 0x79c00180c900fe 0x2601e8009025e)) (q (w 0x2e14784bb0519 0x61c0c8400d8012 0x20ac07687308043 0x20cc63f8dbe804f) (w 0xc6191802d905a 0xa9c14f4033804e 0x20da01ec2631be2 0x14401e80311c5a))) (q (q (w 0x185c16882630142 0xc60a68851014a 0x8fa016c02d0f9d 0x61c172403d854e) (w 0xa3c018827d007a 0x35e471b872e8063 0x98c05080510066 0x2144052861705a2)) (q (w 0x9c3d44033829a 0xb2403440278b2a 0x1634144819d0246 0x36ac711802d004e) (w 0xcc13e829304a2 0x2144004828f0062 0x340a38919029a 0x320c6d6400d8006)))) (q (q (q (w 0xb441548ccb0f42 0x2c8c35c402784c6 0x9c3e58baf0eda 0xaa411f402784c6) (w 0x185c147802704fa 0x2c09486f9014a 0x592004c009001a 0x5c2005c0bf008a)) (q (w 0xbdc1348361001e 0xc14782bf0506 0x3694005400d8012 0x53445580a50c2e) (w 0x2d0c261819a8017 0x7ac25b8dbf00e2 0x2c05480eb03e2 0x22ac05f8da503e6))) (q (q (w 0x38c48c814d10a2 0x3e0a386130362 0x6d410487810209 0x96c5a1804b00a6) (w 0x1ff400b87f7096e 0x19c03b807b0456 0x53442880e3001e 0x6c40a389190c26)) (q (w 0x29c27e40178006 0x2a407581d503e2 0x246405f81b903e6 0x21440d884d9028e) (w 0x22543984027829a 0x9c03d806f1002 0x67441884d909d6 0x158c0d880170f36)))))) (q (q (q (q (w 0x5e001814d10a2 0xd1c27d80cd0d85 0x1bb40d589c701b6 0xc607585950252) (w 0x87402581d501b5 0x3ac01880e30436 0x185c05f81650152 0x22ac09486ed014a)) (q (w 0x51c48c8613029a 0x165441388130f1e 0x3f41ea82288063 0x1ec03787fb0e56) (w 0x20ac416803100ce 0x5e2b18003002e 0x642a580430561 0x660f980530446))) (q (q (w 0x1c1c083837f015d 0x1e058800704da 0x1c0d9801d032d 0x185c05f8165008e) (w 0x24642c686f9014a 0x5344288295028e 0x315a003c1290dda 0x1f2400380670456)) (q (w 0x1f3c2f787cd0f52 0x1ddc3e187c701ce 0x3240a38919002e 0x7600680090006) (w 0x8c2d38317161d 0x3bc091820300d2 0x8e00181b101ae 0x1bc3fd824b0e55)))) (q (q (q (w 0x12dc013403180f6 0x5344558da50016 0xc3c01182868017 0x184c0a68851044e) (w 0xc03381b1028e 0x6602580188047 0x65c1a080c7050d 0x1fdc3c084b71b7e)) (q (w 0x1ec03a80230ffa 0x16ac2b181b10016 0x51c309814d10a2 0xaac3a5400b8006) (w 0x8e00580bf01be 0x2c011803119b5 0x7400680c90006 0xf5412240098012))) (q (q (w 0x2e0338c571376 0x2600e80090385 0x184c04c8db7021d 0x20aa006c003028e) (w 0xa9c154874b1206 0x34097882d19b6 0x2404c81290dda 0x3612f829d0013)) (q (w 0x9bc10682751b99 0x1cb411885ca803b 0xaa011c25710ca 0x3b4011802783ce) (w 0x53442888ab005a 0x11c01d04b2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,127008090284239),(1,46),(2,1540340479806816278),(3,11419330894640988916261227769081475601122740928526),(4,126456052482202),(5,59488064575352933344489733581846208527),(6,129208052793498),(7,4746653354683151522562576901996558),(8,12080971915),(9,12148097178),(10,16712081639),(11,623996742093032377854850424864),(12,1393942232877045037352374095678723889331060742),(13,8634116671819178164359),(14,1139542662825025583),(15,1121523315238363278),(16,13892722830),(17,337599989572097857917220086351015115677743),(18,132506856317085),(19,103366240976939),(20,136903090684061),(23,6937208078772854405693925482643478),(26,111834936590376713270476816),(27,1761313),(28,14429692049),(29,138552893956119),(31,7261726632733512488302100442046562),(38,1085496168493473952),(39,14564114486),(40,1135043461646614556),(44,14765654176),(45,136899667820577),(46,68727262289997),(48,183),(49,66498447197151379519078544),(54,43433863675930),(57,1540367976322482198),(60,1558345535017639990),(62,14497194144),(63,76171182126845787447410730),(64,66526292402201),(68,648596970684858415),(71,12214255644),(72,132504909775005),(73,16174547089),(76,704545),(78,132505648308384),(79,927840490559496207),(81,414379550068391958),(82,428),(90,1747451636638908488),(91,972895723186290714),(94,1751918947952836614),(95,2147663886),(97,932356183070220359),(100,235),(103,936860883149258785),(106,1693419988130267224),(115,916151800548456154392152391734),(116,1657386792527724592),(120,127007955992729),(127,129208120172751),(129,1657386792527921200),(131,1711436585663037500),(134,113812742193227),(135,12214255649),(136,3691397142),(139,8634112172072002478127),(140,16711811229),(143,574474002033364376239985836209),(144,1117024664620957856),(145,14362787926),(146,16711393425),(147,121509928083591),(148,413),(151,253),(155,62871780058454819286024214),(159,432),(161,1751930493898776586),(162,132505044336782),(163,420),(165,416),(166,424),(167,9297978715564486688794),(169,1080992568865325155),(170,118761148645533),(176,2147696662),(185,1085494517682487497),(188,8634112167667311665194),(197,9150670556727357333661),(205,14905419600110310195234),(208,13892821145),(209,8560329705972183662639),(215,8523413684433464639535),(219,69823804979453883109654575),(229,12215279762),(233,120960708771985),(235,623997044324487282064853745711),(239,16174522521),(252,1126028562320998447),(253,1130531065322455087),(258,69823804979453883109933103),(262,139103925846063),(267,68726658097231),(268,2147721230),(279,8523328107241766830103),(281,1745010702),(282,846825948758482372526382702614),(283,13577348635934796931113),(286,47834259308566),(288,132505043992718),(300,1548469),(303,2056427),(305,1548445),(307,11812470941),(311,2072827),(319,14943150755038969987094),(325,12684861564),(334,16778698906),(345,137450363265178),(346,137450900136090),(349,16174522513),(373,14429650968),(378,47832447057934),(380,14832697501),(423,103366106898592),(443,767592345192441872949510070319),(546,1360149213027319825),(604,1917155),(680,132505044123808),(759,1053968768856514614),(772,14315123789751604543522),(779,3514655),(812,3547447),(829,1288072927291588630),(846,3514711),(853,3514715),(861,3449191),(882,1085497268072218825),(897,563012083009781840),(980,1116992771535577142),(1059,132505648357536),(1064,3481959),(1068,12618689956782866890840),(1072,3547423),(1109,3481903),(1164,3449203),(1196,3416427),(1206,127008760782983),(1238,16711794766),(1244,68727597793372),(1251,8389599320),(1261,13356005721448725102666),(1269,85772108693537),(1282,199018853261347),(1299,1288077325875019802),(1379,14765645969),(1395,14020088512500718198876),(1407,138555176919241),(1427,1044962122311327951),(1441,13208413748962376736809),(1442,1288077325875019790),(1472,1040455773166624934),(1489,113259361722383),(1521,1134986279055695888),(1579,927841582420713487),(1580,83568722632727),(1631,1540297598852866070),(1660,1288055334098911249),(1671,118761148645521),(1674,9150666051479267893455),(1722,391853853202710557),(1724,1080943082922696719),(1790,9298240005716868702286),(1791,12766281923774676959310),(1807,1135039612953878697),(1809,916151800548483178192161341490),(1815,1135043459364593742)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2500260 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x2d0c12d80770031 0x54c4178e23001e 0x1e5c40d8835106e 0x534428826b0046) (w 0x3e00e81471232 0x11143958ac702f1 0x11d42a2814d1156 0x20a4416882715ce)) (q (w 0x9fa00cc1290df2 0x7c40cd86090286 0x151411b801903d6 0x20a4413882d1056) (w 0x9ac007878f1026 0x4a436b80a50c2e 0x1fa007c2a3003a 0x3c12c801d004e))) (q (q (w 0x3e0048003001a 0x3c00482a3002d 0x9bc14e40178192 0x5e00480170033) (w 0x1f240a688510015 0x39c3d480068017 0x1f3c00582a30f9a 0x1f0c3bb81471232)) (q (w 0x643e485ef0f8e 0xc00780c9002e 0x316411a40078012 0x5ac15182a1009a) (w 0x29434e8099006e 0x1c0878009001a 0x3bc08b802e8017 0x29434e801303ce)))) (q (q (q (w 0x264087800b001a 0xc0048007006e 0x289c0a74007825e 0x1c08a80a50c2e) (w 0x83405c81ca8013 0x1c004800d8006 0x3400340098192 0x30c26e400d8192)) (q (w 0x85410880e906ba 0x1f2c03f854513b6 0x51c35d81290dae 0x1f1c2f7814b12b2) (w 0x3e3e780670f92 0x3400783d5007d 0x59438f87bf00ce 0x17bc3e38cf900da))) (q (q (w 0x51c43086bb0012 0x1c0648115027e 0x7c68a40098006 0x584513822e801b) (w 0x6da007c13f10c2 0x36001800d12da 0xbaa009c2f50245 0x185c5a281230556)) (q (w 0x5e05f80df014a 0xc00b807b1359 0x48c01d80be802f 0x660528617168a) (w 0x2e8c0a080390ec1 0x6040e9401d8006 0x740b080df0e86 0x1be471781071746))))) (q (q (q (q (w 0x37f44dc84750252 0x6403d88031002 0xc064812f002e 0x544068809e803b) (w 0x5040c082a70ec2 0x2045138743022a 0x11d4168801d0246 0x38bc40089b9020e)) (q (w 0x2e8c03d88031bfa 0x185c09780170032 0xc09486f9014a 0x11fc05b40178192) (w 0x13ac06a84370236 0x37fc09486ed0346 0x38bc4008e1f0ec2 0x2e8c03d82bb1006))) (q (q (w 0x2400b81d70032 0x29435584b9025e 0x48a00bc0c90006 0x29430b8b4501fe) (w 0xacc1a782b48033 0x46c3b8828b02f6 0x1bc0078733022a 0xc12f801900ce)) (q (w 0xfa400281ae8033 0x1bc39984b90036 0x48c0778b4500ce 0x1a7400c84b9001a) (w 0x1600180a50c2e 0x32425c800d0025 0xee410881368027 0x1b5c2a287030206)))) (q (q (q (w 0x8439640198252 0x760108d788037 0xaa40d184eb0032 0x11dc05a401f80ce) (w 0x2b9c27b805d017a 0xd43988be304b6 0x15142618a050042 0x1be403b80750032)) (q (w 0x25640a389190252 0x1bc00d801f0296 0x34033800f02be 0x1400980c90972) (w 0xc004812f002e 0xc0098067003a 0x1d4a002c009002e 0x812006c839197e))) (q (q (w 0x3e5c08b2703b6 0x8438b835d1ae9 0xbd4033806f028a 0x12e40078123004a) (w 0x5c00180050192 0x86404740058012 0x3e002800318ae 0x48c05286ab00f1)) (q (w 0x13c004800f0002 0x18409780050f9e 0x1608d87708003 0x1408d82170ed5) (w 0x185c01b8dff0cf6 0x1604c80a50d56 0x2bfc1f0807300f9 0x4bc0028119024a)))))) (q (q (q (q (w 0x1a7408780ef02d6 0x404c80c9014a 0x7ec0fc40098006 0x774088812104a2) (w 0x4bc002826304ce 0x43c077816b0012 0x32400180010132 0xdc07889ea800b)) (q (w 0xa7408a80a28013 0x140404e81fb086e 0x9e4031847505f2 0x77c0488249055a) (w 0x24c004826304ce 0x3bc0b58003002a 0x140008099021e 0x196403d8376800b))) (q (q (w 0x43c077813f0466 0x45400180010132 0x160308005000e 0x8cc23980670219) (w 0x16a003c0a50d56 0x5ac01480731a1e 0x18408780ef000a 0x1a004c0010132)) (q (w 0xfa408d823d062e 0x264030810f01de 0x344e38858800f 0x1440aa81a1086e) (w 0x29434e8009000e 0x14097803702d6 0x264030810f01de 0x4404440078002)))) (q (q (w 0x33c4f581270542 0xe0b580590006 0x5cc372852d023d 0x18401b80150316) (w 0xbe41ab834d0aa2 0x5ac42383d100b2 0x2408a800a8013 0x10dc23a80030146)) (q (w 0x24c02c80ef0492 0x15441e88241108e 0x140038061021e 0x809902d6) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h15 h31 h45 h55 h57 h59 h61 h79 h86 h92 h95 h96 h97 h109 h112 h119 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have good : Claims4 f s2500260 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4112,(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z1072 u86 86),(R u98 Z2148 98),Z3317⟩,⟨Z333,Z1355,Z2348,Z3680⟩,⟨Z572,(R u34 (R u1 Z1666 1) 34),Z2679,Z3879⟩,⟨(R u96 Z820 96),(R u98 Z1932 98),(R (R Z2909 u119 119) u128 128),Z3993⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4150,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1158,Z2197,Z3434⟩,⟨Z404,(R u96 (R u92 Z1432 92) 96),(R u112 Z2470 112),Z3729⟩,⟨(R u45 (R u15 Z631 15) 45),Z1768,Z2719,Z3902⟩,⟨(R u82 Z907 82),(R (R Z1984 u47 47) u55 55),Z3004,Z4016⟩⟩,⟨⟨(R u1 Z206 1),(R u96 Z1216 96),Z2233,Z3524⟩,⟨Z460,Z1482,(R u34 (R u18 Z2551 18) 34),Z3793⟩,⟨Z681,(R u34 Z1802 34),(R Z2752 u119 119),Z3926⟩,⟨Z950,Z2030,(R u127 Z3152 127),Z4039⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),Z1262,(R u112 Z2268 112),Z3594⟩,⟨(R u15 Z519 15),(R u96 Z1529 96),(R (R Z2641 u119 119) u123 123),Z3833⟩,⟨(R (R u15 Z746 15) u47 47),(R u45 Z1860 45),(R Z2805 u86 86),Z3949⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2060,Z3213,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4118,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1089 18),(R u98 Z2158 98),Z3323⟩,⟨(R Z347 u79 79),(R (R Z1367 u31 31) u59 59),(R u112 Z2369 112),Z3686⟩,⟨(R Z590 u28 28),(R u98 Z1735 98),Z2690,Z3883⟩,⟨Z830,(R u98 Z1943 98),(R u57 Z2932 57),Z4002⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4154,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1177 u95 95) u119 119),Z2211,Z3462⟩,⟨(R u1 Z420 1),(R u96 (R u92 Z1438 92) 96),(R u112 Z2479 112),Z3738⟩,⟨(R u45 Z637 45),Z1777,(R (R Z2726 u55 55) u61 61),Z3911⟩,⟨Z917,Z1993,Z3017,Z4022⟩⟩,⟨⟨(R u65 Z225 65),(R u96 Z1226 96),(R u112 Z2250 112),Z3542⟩,⟨Z488,(R Z1495 u95 95),(R u98 (R u82 Z2577 82) 98),Z3805⟩,⟨Z694,Z1824,Z2761,Z3933⟩,⟨Z964,Z2040,Z3177,Z4045⟩⟩,⟨⟨(R u15 Z302 15),(R Z1285 u121 121),(R u45 Z2285 45),Z3613⟩,⟨(R u15 Z525 15),Z1536,(R (R Z2646 u119 119) u123 123),Z3847⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1881,Z2878,Z3955⟩,⟨Z1025,(R u57 (R u45 Z2076 45) 57),(R Z3224 u128 128),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4123,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1132,Z2166,Z3331⟩,⟨Z372,(R u92 Z1423 92),(R u127 (R u112 Z2414 112) 127),Z3691⟩,⟨(R u92 Z608 92),(R u98 Z1740 98),Z2695,Z3890⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1950 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4006⟩⟩,⟨⟨⟨Z146,Z4160,Z146,Z146⟩,Z1182,(R Z2220 u123 123),Z3467⟩,⟨(R u1 Z426 1),Z1453,(R (R u112 Z2486 112) u128 128),Z3756⟩,⟨(R (R Z667 u79 79) u109 109),Z1790,Z2735,Z3916⟩,⟨Z935,(R Z2007 u119 119),(R (R Z3094 u28 28) u59 59),Z4028⟩⟩,⟨⟨(R u65 Z233 65),Z1235,(R u112 Z2255 112),Z3574⟩,⟨Z497,Z1500,Z2594,Z3810⟩,⟨Z720,(R u98 Z1836 98),Z2779,Z3938⟩,⟨(R u18 Z973 18),(R u112 Z2045 112),(R Z3198 u61 61),Z4051⟩⟩,⟨⟨(R u15 Z309 15),(R u92 (R u82 Z1316 82) 92),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3635⟩,⟨Z542,Z1545,Z2654,Z3860⟩,⟨(R u15 Z782 15),(R (R Z1904 u97 97) u109 109),(R Z2883 u55 55),Z3960⟩,⟨Z1039,(R (R (R Z2115 u97 97) u109 109) u121 121),(R Z3229 u128 128),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4144,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2191 u47 47) u59 59),Z3339⟩,⟨Z387,(R u96 (R u92 Z1427 92) 96),(R u112 Z2463 112),Z3719⟩,⟨(R u15 Z621 15),Z1751,Z2700,Z3898⟩,⟨(R u82 (R u65 Z866 65) 82),Z1971,(R u57 Z2969 57),Z4010⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4167,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1192,Z2226,Z3496⟩,⟨(R u65 Z449 65),(R (R Z1473 u31 31) u61 61),Z2511,Z3786⟩,⟨Z674,(R Z1796 u97 97),(R Z2747 u119 119),Z3921⟩,⟨Z940,Z2011,(R u92 Z3112 92),Z4033⟩⟩,⟨⟨Z249,(R u57 Z1248 57),(R u112 Z2261 112),Z3579⟩,⟨(R u15 Z513 15),Z1509,(R (R Z2616 u55 55) u59 59),Z3827⟩,⟨(R u15 Z725 15),(R u98 Z1841 98),Z2793,Z3943⟩,⟨(R u92 (R u82 Z998 82) 92),(R u112 Z2052 112),Z3208,Z4058⟩⟩,⟨⟨(R u15 Z318 15),(R u92 (R u82 Z1328 82) 92),(R u45 Z2336 45),Z3644⟩,⟨(R Z559 u79 79),(R u96 Z1646 96),Z2665,Z3873⟩,⟨(R u112 Z816 112),(R u34 Z1911 34),Z2901,Z3984⟩,⟨Z1064,(R u34 Z2125 34),(R u63 Z3265 63),Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4113,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1074 u86 86),(R u98 Z2151 98),Z3318⟩,⟨Z336,(R (R (R Z1363 u28 28) u31 31) u59 59),(R Z2355 u48 48),Z3682⟩,⟨Z574,(R u34 (R u1 Z1668 1) 34),Z2680,Z3880⟩,⟨(R u112 Z821 112),(R u98 Z1936 98),(R (R Z2910 u119 119) u128 128),Z3994⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4151,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1161,Z2198,Z3439⟩,⟨Z405,(R u96 (R u92 Z1433 92) 96),(R u112 Z2472 112),Z3733⟩,⟨(R u15 Z632 15),Z1769,(R (R Z2721 u55 55) u61 61),Z3906⟩,⟨(R u82 Z909 82),Z1986,(R Z3013 u121 121),Z4017⟩⟩,⟨⟨(R u1 Z207 1),(R u96 Z1217 96),Z2239,Z3538⟩,⟨Z471,Z1491,(R u34 (R u18 Z2557 18) 34),Z3799⟩,⟨Z687,(R u34 Z1810 34),Z2753,Z3928⟩,⟨Z952,(R Z2032 u48 48),(R u127 Z3154 127),Z4042⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1267,Z2273,Z3595⟩,⟨Z520,(R u96 Z1530 96),(R (R Z2642 u119 119) u123 123),Z3835⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u45 Z1866 45),Z2859,Z3950⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2064,Z3220,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4119,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1094 18),(R u98 Z2160 98),Z3325⟩,⟨(R Z348 u79 79),(R u92 Z1375 92),(R u112 Z2370 112),Z3688⟩,⟨(R u92 Z597 92),(R u98 Z1736 98),Z2691,Z3884⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1944 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4003⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4156,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1179 u95 95) u119 119),(R Z2217 u123 123),Z3463⟩,⟨(R u1 Z421 1),(R u96 (R u92 Z1439 92) 96),(R (R u112 Z2482 112) u128 128),Z3739⟩,⟨Z650,Z1778,Z2731,Z3912⟩,⟨Z922,Z1995,Z3071,Z4023⟩⟩,⟨⟨(R u65 Z226 65),Z1227,Z2252,Z3543⟩,⟨Z491,(R Z1496 u95 95),(R u98 (R u82 Z2583 82) 98),Z3806⟩,⟨Z695,(R u98 Z1826 98),Z2762,Z3934⟩,⟨Z965,Z2041,Z3193,Z4046⟩⟩,⟨⟨(R u15 Z305 15),Z1288,(R u45 Z2294 45),Z3620⟩,⟨(R u15 Z529 15),(R u96 Z1538 96),Z2647,Z3854⟩,⟨Z777,Z1882,Z2879,Z3956⟩,⟨Z1027,(R u45 Z2077 45),(R Z3225 u128 128),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4141,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1135,Z2170,Z3333⟩,⟨Z377,(R u92 Z1424 92),(R u127 (R u112 Z2416 112) 127),Z3694⟩,⟨Z613,(R u98 Z1742 98),Z2696,Z3891⟩,⟨(R u82 (R u65 Z859 65) 82),Z1955,Z2965,Z4007⟩⟩,⟨⟨⟨Z159,Z4161,Z159,Z159⟩,Z1185,(R Z2221 u123 123),Z3488⟩,⟨(R u65 Z443 65),(R (R Z1469 u31 31) u61 61),(R (R u112 Z2487 112) u128 128),Z3763⟩,⟨(R (R Z668 u79 79) u109 109),Z1791,Z2743,Z3917⟩,⟨Z936,(R Z2008 u119 119),(R (R Z3095 u28 28) u59 59),Z4029⟩⟩,⟨⟨(R u65 Z237 65),Z1236,(R u112 Z2256 112),Z3575⟩,⟨Z498,Z1506,Z2597,Z3817⟩,⟨Z721,(R u98 Z1837 98),Z2781,Z3939⟩,⟨(R u18 Z974 18),(R u112 Z2046 112),(R Z3199 u61 61),Z4053⟩⟩,⟨⟨Z310,(R u82 Z1319 82),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3637⟩,⟨Z547,(R Z1551 u86 86),Z2655,Z3861⟩,⟨Z788,Z1905,(R Z2884 u55 55),Z3981⟩,⟨Z1044,(R (R (R Z2116 u97 97) u109 109) u121 121),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4145,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2193 u47 47) u59 59),Z3341⟩,⟨Z395,(R u92 Z1428 92),(R u112 Z2465 112),Z3721⟩,⟨(R u45 (R u15 Z622 15) 45),Z1763,Z2706,Z3899⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1979 u47 47) u55 55),(R u57 Z2971 57),Z4013⟩⟩,⟨⟨(R Z191 u66 66),(R u96 Z1213 96),Z2227,Z3500⟩,⟨(R u65 Z450 65),Z1479,(R (R Z2538 u97 97) u121 121),Z3787⟩,⟨Z675,Z1799,(R Z2748 u119 119),Z3922⟩,⟨Z941,Z2015,(R u92 Z3113 92),Z4034⟩⟩,⟨⟨Z261,(R u57 Z1251 57),(R u112 Z2262 112),Z3589⟩,⟨Z515,Z1510,(R (R Z2619 u55 55) u59 59),Z3829⟩,⟨(R u15 Z726 15),Z1850,(R Z2801 u86 86),Z3944⟩,⟨(R u82 Z1000 82),(R u112 Z2054 112),Z3209,Z4059⟩⟩,⟨⟨(R u15 Z320 15),(R u92 (R u82 Z1329 82) 92),(R u45 Z2337 45),Z3649⟩,⟨(R Z560 u79 79),(R u96 (R u92 Z1649 92) 96),Z2670,Z3874⟩,⟨(R u96 Z817 96),(R u34 Z1916 34),Z2904,Z3985⟩,⟨Z1069,(R u34 Z2128 34),(R u63 Z3266 63),Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4116,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z1077 18),(R u98 Z2154 98),Z3319⟩,⟨Z342,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u112 Z2367 112),Z3683⟩,⟨Z587,(R u34 (R u1 Z1669 1) 34),Z2681,Z3881⟩,⟨(R u112 (R u96 Z822 96) 112),(R u98 Z1937 98),(R Z2911 u128 128),Z3995⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4152,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1167,Z2200,Z3452⟩,⟨Z406,(R u92 Z1436 92),(R u112 Z2474 112),Z3735⟩,⟨(R u45 (R u15 Z633 15) 45),Z1770,(R (R Z2722 u55 55) u61 61),Z3907⟩,⟨(R u82 Z914 82),Z1988,(R Z3015 u121 121),Z4018⟩⟩,⟨⟨(R u1 Z211 1),Z1218,Z2243,Z3539⟩,⟨Z472,Z1493,(R u34 (R u18 Z2560 18) 34),Z3800⟩,⟨Z692,(R u34 Z1811 34),Z2755,Z3929⟩,⟨Z961,(R Z2037 u48 48),(R u127 Z3165 127),Z4043⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1273,(R u45 Z2281 45),Z3596⟩,⟨Z522,Z1532,(R Z2643 u119 119),Z3837⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u45 Z1867 45),Z2870,Z3953⟩,⟨(R u82 Z1012 82),(R u45 Z2065 45),Z3222,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4120,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,(R u98 Z2161 98),Z3327⟩,⟨Z353,(R (R Z1393 u95 95) u123 123),(R u112 Z2371 112),Z3689⟩,⟨(R u92 Z599 92),(R u98 Z1737 98),Z2692,Z3885⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1948 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4004⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4157,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1180 u95 95) u119 119),Z2218,Z3464⟩,⟨(R u1 Z423 1),(R u92 Z1444 92),(R (R u112 Z2484 112) u128 128),Z3741⟩,⟨Z652,Z1780,Z2732,Z3913⟩,⟨Z926,Z1997,(R Z3092 u59 59),Z4026⟩⟩,⟨⟨(R u65 Z231 65),(R u96 Z1228 96),Z2253,Z3559⟩,⟨Z492,(R Z1497 u95 95),(R u98 (R u82 Z2586 82) 98),Z3808⟩,⟨Z718,(R u98 Z1827 98),Z2767,Z3935⟩,⟨Z966,(R u112 Z2042 112),Z3194,Z4048⟩⟩,⟨⟨Z307,(R u18 Z1293 18),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3632⟩,⟨(R u15 Z530 15),(R u96 Z1539 96),Z2652,Z3858⟩,⟨(R u15 Z778 15),(R (R Z1900 u97 97) u109 109),(R Z2880 u55 55),Z3957⟩,⟨Z1037,(R u57 (R u45 Z2083 45) 57),(R Z3226 u128 128),Z4093⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4142,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1141,Z2172,Z3335⟩,⟨Z378,(R u96 (R u92 Z1425 92) 96),(R u127 Z2425 127),Z3716⟩,⟨Z618,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2697,Z3895⟩,⟨(R u82 (R u65 Z862 65) 82),Z1958,(R u57 Z2966 57),Z4008⟩⟩,⟨⟨⟨Z185,Z4163,Z185,Z185⟩,Z1186,(R Z2222 u123 123),Z3491⟩,⟨(R u65 Z446 65),(R (R Z1470 u31 31) u61 61),Z2488,Z3773⟩,⟨(R (R Z670 u79 79) u109 109),(R Z1794 u97 97),Z2744,Z3918⟩,⟨Z937,(R Z2009 u119 119),(R (R Z3096 u28 28) u59 59),Z4030⟩⟩,⟨⟨(R u65 Z238 65),(R u57 Z1239 57),Z2257,Z3577⟩,⟨(R Z510 u66 66),Z1507,Z2598,Z3823⟩,⟨Z722,(R u98 Z1838 98),Z2782,Z3941⟩,⟨(R u18 Z983 18),Z2047,(R Z3200 u61 61),Z4054⟩⟩,⟨⟨(R u15 Z314 15),(R u82 Z1323 82),Z2329,Z3639⟩,⟨Z554,(R u96 (R u92 Z1643 92) 96),Z2656,Z3866⟩,⟨Z814,(R u34 Z1906 34),Z2897,Z3982⟩,⟨Z1048,Z2117,(R u127 Z3255 127),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4146,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2195 u47 47) u59 59),Z3399⟩,⟨Z400,(R u92 Z1429 92),(R u112 Z2466 112),Z3722⟩,⟨(R u45 Z628 45),Z1764,Z2707,Z3900⟩,⟨(R u82 Z901 82),(R (R Z1982 u47 47) u55 55),Z2991,Z4014⟩⟩,⟨⟨Z194,Z1214,Z2231,Z3505⟩,⟨(R u65 Z452 65),Z1480,(R (R Z2539 u97 97) u121 121),Z3789⟩,⟨Z679,(R u34 Z1800 34),(R Z2749 u119 119),Z3923⟩,⟨Z948,Z2018,(R u92 Z3117 92),Z4036⟩⟩,⟨⟨Z275,(R u57 Z1254 57),(R u112 Z2266 112),Z3591⟩,⟨(R u15 Z517 15),(R Z1522 u32 32),(R (R Z2620 u55 55) u59 59),Z3830⟩,⟨(R u15 Z729 15),Z1852,(R Z2802 u86 86),Z3945⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u112 Z2055 112),Z3211,Z4060⟩⟩,⟨⟨Z329,(R u82 Z1332 82),(R u45 Z2338 45),Z3651⟩,⟨(R Z564 u79 79),(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2673,Z3875⟩,⟨(R u112 Z818 112),(R u34 Z1917 34),(R (R Z2906 u119 119) u128 128),Z3986⟩,⟨(R Z1070 u86 86),(R u34 Z2134 34),(R u63 Z3269 63),Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4117,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1083 18),(R u98 Z2157 98),Z3321⟩,⟨Z345,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u112 Z2368 112),Z3684⟩,⟨(R Z588 u28 28),(R u34 (R Z1729 u2 2) 34),Z2682,Z3882⟩,⟨(R u112 (R u96 Z823 96) 112),(R u98 Z1942 98),(R u57 Z2922 57),Z3996⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4153,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1176 u95 95),Z2205,Z3458⟩,⟨(R u1 Z417 1),(R u96 (R u92 Z1437 92) 96),(R u112 Z2476 112),Z3737⟩,⟨(R u45 (R u15 Z634 15) 45),Z1772,(R (R Z2724 u55 55) u61 61),Z3910⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),Z1991,(R Z3016 u121 121),Z4020⟩⟩,⟨⟨(R u1 Z212 1),(R u96 Z1225 96),(R Z2244 u48 48),Z3540⟩,⟨Z486,(R Z1494 u95 95),(R u34 (R u18 Z2561 18) 34),Z3803⟩,⟨Z693,(R u34 Z1813 34),Z2756,Z3932⟩,⟨Z962,(R u112 Z2039 112),(R (R Z3175 u109 109) u121 121),Z4044⟩⟩,⟨⟨Z300,(R Z1283 u121 121),(R u45 Z2283 45),Z3601⟩,⟨(R u15 Z524 15),Z1533,(R (R Z2645 u119 119) u123 123),Z3840⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u45 Z1872 45),Z2877,Z3954⟩,⟨Z1023,(R u57 (R u45 Z2070 45) 57),Z3223,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4122,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1130,(R u98 Z2163 98),Z3328⟩,⟨Z366,(R u96 (R u92 Z1421 92) 96),(R Z2380 u109 109),Z3690⟩,⟨(R u92 Z607 92),(R u98 Z1739 98),Z2693,Z3886⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1949 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4005⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4158,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1181 u95 95) u119 119),(R Z2219 u123 123),Z3465⟩,⟨(R u1 Z424 1),Z1447,(R (R u112 Z2485 112) u128 128),Z3745⟩,⟨(R (R Z666 u79 79) u109 109),Z1789,Z2733,Z3914⟩,⟨Z934,(R Z2005 u119 119),(R (R Z3093 u28 28) u59 59),Z4027⟩⟩,⟨⟨(R u65 Z232 65),(R Z1231 u86 86),(R u112 Z2254 112),Z3572⟩,⟨Z495,(R Z1499 u95 95),(R u98 (R u82 Z2587 82) 98),Z3809⟩,⟨Z719,(R u98 Z1828 98),Z2768,Z3936⟩,⟨Z967,Z2043,Z3196,Z4049⟩⟩,⟨⟨(R u15 Z308 15),(R u18 Z1297 18),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3633⟩,⟨(R u15 Z531 15),(R u96 Z1542 96),Z2653,Z3859⟩,⟨(R u15 Z779 15),(R (R Z1903 u97 97) u109 109),(R Z2881 u55 55),Z3959⟩,⟨Z1038,Z2094,(R Z3227 u128 128),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4143,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1151 u31 31) u55 55),Z2185,Z3337⟩,⟨Z384,(R u96 (R u92 Z1426 92) 96),(R u112 Z2462 112),Z3718⟩,⟨(R u15 Z620 15),Z1746,Z2699,Z3896⟩,⟨(R u82 (R u65 Z864 65) 82),Z1959,(R u57 Z2968 57),Z4009⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4164,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1189,Z2223,Z3495⟩,⟨(R u65 Z447 65),(R (R Z1471 u31 31) u61 61),(R u57 Z2499 57),Z3774⟩,⟨Z671,(R Z1795 u97 97),Z2746,Z3920⟩,⟨Z938,(R Z2010 u119 119),Z3111,Z4032⟩⟩,⟨⟨(R u65 Z239 65),Z1247,Z2259,Z3578⟩,⟨Z512,Z1508,(R (R Z2615 u55 55) u59 59),Z3826⟩,⟨Z723,(R u98 Z1839 98),Z2787,Z3942⟩,⟨(R u82 Z997 82),(R u112 Z2051 112),(R Z3201 u61 61),Z4057⟩⟩,⟨⟨(R u15 Z317 15),(R u92 (R u82 Z1325 82) 92),(R u45 Z2335 45),Z3641⟩,⟨Z558,(R u96 (R u92 Z1644 92) 96),Z2664,Z3868⟩,⟨(R u96 Z815 96),(R u34 Z1910 34),Z2898,Z3983⟩,⟨Z1063,(R u34 Z2122 34),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4149,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1156,(R (R Z2196 u47 47) u59 59),Z3432⟩,⟨Z403,(R u92 Z1430 92),(R u112 Z2468 112),Z3724⟩,⟨(R u15 Z630 15),Z1765,Z2710,Z3901⟩,⟨(R u82 Z903 82),(R (R Z1983 u47 47) u55 55),Z3003,Z4015⟩⟩,⟨⟨(R u1 Z205 1),Z1215,Z2232,Z3521⟩,⟨Z455,Z1481,Z2541,Z3792⟩,⟨Z680,(R u34 Z1801 34),(R Z2750 u119 119),Z3924⟩,⟨Z949,Z2021,(R (R Z3118 u123 123) u128 128),Z4038⟩⟩,⟨⟨Z288,Z1256,(R u112 Z2267 112),Z3593⟩,⟨(R u15 Z518 15),(R u96 Z1527 96),Z2630,Z3832⟩,⟨(R u15 Z735 15),(R u45 Z1854 45),(R Z2804 u86 86),Z3947⟩,⟨(R u82 Z1009 82),(R u112 Z2057 112),Z3212,Z4061⟩⟩,⟨⟨Z332,Z1341,(R u45 Z2339 45),Z3654⟩,⟨Z569,(R u34 (R u1 Z1663 1) 34),Z2678,Z3876⟩,⟨(R u112 (R u96 Z819 96) 112),(R u34 Z1922 34),(R (R Z2907 u119 119) u128 128),Z3991⟩,⟨(R Z1071 u86 86),(R u98 Z2145 98),(R (R Z3290 u32 32) u48 48),Z4110⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
