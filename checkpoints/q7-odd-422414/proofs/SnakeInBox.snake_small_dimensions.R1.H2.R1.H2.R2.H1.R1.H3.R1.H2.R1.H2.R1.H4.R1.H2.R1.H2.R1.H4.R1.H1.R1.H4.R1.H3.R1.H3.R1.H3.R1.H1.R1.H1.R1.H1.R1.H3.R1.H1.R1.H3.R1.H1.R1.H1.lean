import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2501440 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 128653330300956) (lf 141838208024582) (lf 141838208024582)) (lf 3288702989) (lf 53331750412361) (lf 132506990739632)) (node (lf 113811198713999) (lf 102816619585683) (lf 12617996333166656897046) (lf 1139544861982818492)) (node (lf 84122774184073) (lf 103366643761306) (lf 16980353229) (lf 3522871)) (node (lf 56628003266567) (lf 7047094345) (lf 13282196226605859799080) (lf 3441009))) (node (node (node (lf 10134610055) (lf 131953073193006) (lf 10134610055) (lf 10134610055)) (lf 26941189349391) (lf 132505178595473) (lf 8389566549)) (node (lf 7674638247921714299016) (lf 16443187381) (lf 66526963769429) (lf 3219847)) (node (lf 12550643867) (lf 103916399599773) (lf 53332690051153) (lf 3195205)) (node (lf 1035927981128999046) (lf 58829174300683) (lf 1630362445917274154) (lf 3473785))) (node (node (node (lf 900812294652502150) (lf 131953878499386) (lf 900812294652502150) (lf 900812294652502150)) (lf 96218677297294) (lf 14430150867) (lf 1892535)) (node (lf 14161207443) (lf 3825655833) (lf 136904298930389) (lf 3277079)) (node (lf 8117414157133615890572) (lf 630857) (lf 123709823778976) (lf 3424599)) (node (lf 15637815465) (lf 5167996941) (lf 68727060930605) (lf 83572547584016))) (node (node (node (lf 13624500363) (lf 128657893703776) (lf 13624500363) (lf 13624500363)) (lf 132503030849681) (lf 14832836821) (lf 2072701)) (node (lf 47832446984199) (lf 1116994424628740248) (lf 14765605018) (lf 3211559)) (node (lf 88521156264080) (lf 113812943986823) (lf 15638257863) (lf 3457383)) (node (lf 129204361732267) (lf 12322848423588720623686) (lf 1135037413930401964) (lf 102264782405656)))) (node (node (node (node (lf 9799024774) (lf 1425454) (lf 9799024774) (lf 9799024774)) (lf 12684992683) (lf 62127843434513) (lf 7852548179)) (node (lf 927820697673220230) (lf 3825639475) (lf 14564384979) (lf 8658067569)) (node (lf 7969822190145161576596) (lf 4094124085) (lf 123709890928797) (lf 3440955)) (node (lf 10847144912192706764806) (lf 15638012103) (lf 128108608430249) (lf 3359091))) (node (node (node (lf 13355901063) (lf 117659958689846) (lf 13355901063) (lf 13355901063)) (lf 1360113478899417102) (lf 132506252353737) (lf 13724936103172250435636)) (node (lf 1204243) (lf 1499191) (lf 66526963769369) (lf 3293443)) (node (lf 1286173) (lf 139100905906333) (lf 53332287299617) (lf 3342661)) (node (lf 7046766631) (lf 129206509478091) (lf 129758144512170) (lf 3375485))) (node (node (node (lf 2885804043) (lf 126457662455886) (lf 2885804043) (lf 2885804043)) (lf 3288719377) (lf 117661972979858) (lf 66528306077753)) (node (lf 7748434236364146507923) (lf 8120639541) (lf 123709622395033) (lf 3293467)) (node (lf 2214830097) (lf 1745101) (lf 194620672491619) (lf 3293535)) (node (lf 1400875) (lf 7315628109) (lf 139104396091627) (lf 100065222246416))) (node (node (node (lf 112710479126669) (lf 128658296356966) (lf 112710479126669) (lf 112710479126669)) (lf 1080961229026328744) (lf 16443416725) (lf 14020102025498824900668)) (node (lf 118207768879251) (lf 33539064487979) (lf 53332555767837) (lf 3309867)) (node (lf 123156108083344) (lf 127008023109831) (lf 15503777959) (lf 3359083)) (node (lf 129205167055019) (lf 114912858300615) (lf 62129722695729) (lf 126454038577176)))) (node (node (node (node (lf 4764852231) (lf 1753174) (lf 4764852231) (lf 4764852231)) (lf 11879686285) (lf 123709085573325) (lf 203417436569682)) (node (lf 82209907429036952849055752) (lf 7852204085) (lf 1777753) (lf 8658034785)) (node (lf 1269787) (lf 68723570860061) (lf 139103053717661) (lf 3375425)) (node (lf 100616656707719) (lf 14027399305) (lf 1080992019110232232) (lf 3539315))) (node (node (node (lf 84122371432583) (lf 131953610063926) (lf 84122371432583) (lf 84122371432583)) (lf 97318524510351) (lf 8855446076609906966728) (lf 139104664330421)) (node (lf 5570256915) (lf 1396146674501828630) (lf 136903762043093) (lf 3449251)) (node (lf 121508719763613) (lf 4094107697) (lf 106390194929471083827036192) (lf 3162443)) (node (lf 7046897705) (lf 15772278987) (lf 129207784521898) (lf 3539325))) (node (node (node (lf 5033517067) (lf 138552290541646) (lf 5033517067) (lf 5033517067)) (lf 7583703085) (lf 5704933397) (lf 13872528070710125199416)) (node (lf 99516339658901) (lf 94300641405253634983526424) (lf 9150562459341049888920) (lf 3326241)) (node (lf 53328528744465) (lf 56630151028807) (lf 57731273482279) (lf 3490145)) (node (lf 32438747488267) (lf 13758980237) (lf 139104127639725) (lf 126453501706256))) (node (node (node (lf 25839664226311) (lf 131957099724906) (lf 25839664226311) (lf 25839664226311)) (lf 3959857203) (lf 48934106587207) (lf 139104664527037)) (node (lf 819738705199775878) (lf 1414162721943142426) (lf 68725718556701) (lf 3457327)) (node (lf 1482921) (lf 963883583378350214) (lf 62129454243913) (lf 3539307)) (node (lf 1053944579064430763) (lf 114363102478534) (lf 13577380161132188991536) (lf 138548666662936)))) (node (node (node (node (lf 9597689991) (lf 1966192) (lf 9597689991) (lf 9597689991)) (lf 15906218125) (lf 132505178595529) (lf 2007157)) (node (lf 114910844559501) (lf 12148170901) (lf 66526963769431) (lf 1056865)) (node (lf 102814874558611) (lf 8389107757) (lf 6376054863) (lf 3506497)) (node (lf 127005338427527) (lf 8560262142083443769480) (lf 59930565173291) (lf 3375481))) (node (node (node (lf 92919001391241) (lf 117660227125306) (lf 92919001391241) (lf 92919001391241)) (lf 96768768688294) (lf 5839167571) (lf 2040039)) (node (lf 12013707411) (lf 828762948696850582) (lf 123709622509721) (lf 3383707)) (node (lf 8117288054694580748428) (lf 1441222253529727024) (lf 123709622460577) (lf 3457359)) (node (lf 11342766217) (lf 1053955576194228362) (lf 62129722712109) (lf 3441023))) (node (node (node (lf 11476787339) (lf 131955757547606) (lf 11476787339) (lf 11476787339)) (lf 97318524526737) (lf 14564368595) (lf 16712016089)) (node (lf 954862087519248530) (lf 136901614297241) (lf 14161633435) (lf 3260709)) (node (lf 88521223381137) (lf 56630687883271) (lf 1612345848116068390) (lf 3309923)) (node (lf 10994520702001000833034) (lf 15906611405) (lf 139104127393965) (lf 138548129792016))) (node (node (node (lf 96216999387275) (lf 138554572243056) (lf 96216999387275) (lf 96216999387275)) (lf 3691405331) (lf 48934106488855) (lf 139104597409980)) (node (lf 963870385950048390) (lf 102816351084699) (lf 16980386013) (lf 3359031)) (node (lf 30239724216359) (lf 5436416071) (lf 66528037642313) (lf 3342701)) (node (lf 3288703019) (lf 113813011087502) (lf 132507057856689) (lf 113260167282716))))) (node (node (node (node (node (lf 1138823) (lf 131951865233436) (lf 1138823) (lf 1138823)) (lf 7315267629) (lf 62127843434569) (lf 132506990543024)) (node (lf 113811198697611) (lf 100067639189650) (lf 12617996333166656798742) (lf 1056863)) (node (lf 101715631349911) (lf 846779546229620890) (lf 14832738461) (lf 3211577)) (node (lf 56628540137479) (lf 7047159881) (lf 136905372803303) (lf 3457393))) (node (node (node (lf 11208351879) (lf 136351119769646) (lf 11208351879) (lf 11208351879)) (lf 26941189316623) (lf 132506252353741) (lf 8389566517)) (node (lf 7674638256168252850316) (lf 12685058197) (lf 53332287332377) (lf 3227907)) (node (lf 12550627475) (lf 139100906021037) (lf 53332690051105) (lf 3227973)) (node (lf 1384489) (lf 1486230763086635018) (lf 1630361895557480490) (lf 3539321))) (node (node (node (lf 900812294652559497) (lf 136351925076026) (lf 900812294652559497) (lf 900812294652559497)) (lf 1450033) (lf 118211795902611) (lf 1761463)) (node (lf 12013756563) (lf 8120639543) (lf 123709622493337) (lf 3375385)) (node (lf 1318945) (lf 178126521466952) (lf 123709555343520) (lf 3490135)) (node (lf 15637881001) (lf 6241787981) (lf 13429734148749316948012) (lf 85771570872336))) (node (node (node (lf 7453250302387237781643) (lf 131956428636256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132503030833297) (lf 16443449557) (lf 68727329366109)) (node (lf 10256632912558071889926) (lf 1116994424628641944) (lf 14094516378) (lf 3309863)) (node (lf 1008894837687255184) (lf 127008023060679) (lf 15638257831) (lf 3178857)) (node (lf 102815948431499) (lf 12322848423588720623630) (lf 1135039063399170220) (lf 113259898847256)))) (node (node (node (node (lf 1105927) (lf 1490998) (lf 1105927) (lf 1105927)) (lf 11611234445) (lf 62128917192781) (lf 7852548147)) (node (lf 1187857) (lf 7852171315) (lf 14430134471) (lf 8658067553)) (node (lf 7969822186296669536392) (lf 4094124077) (lf 139103322218701) (lf 3473723)) (node (lf 100617059377319) (lf 13490512009) (lf 136905372803273) (lf 3391859))) (node (node (node (lf 13356032135) (lf 123157516910646) (lf 13356032135) (lf 13356032135)) (lf 1360113478899384334) (lf 123709085524113) (lf 139104933028053)) (node (lf 1812127763) (lf 31339772796967) (lf 66526426767385) (lf 3326211)) (node (lf 85837127663781805736280084) (lf 851282596235411612) (lf 106390194929471084095537232) (lf 3162439)) (node (lf 3825606697) (lf 15772262603) (lf 1062978719843958954) (lf 3391869))) (node (node (node (lf 5033287691) (lf 128656685744206) (lf 5033287691) (lf 5033287691)) (lf 7583703087) (lf 1744981) (lf 66528305946681)) (node (lf 86321931657363) (lf 3825541145) (lf 136904298930329) (lf 3490077)) (node (lf 53328528777233) (lf 14228750536) (lf 1884387) (lf 3318163)) (node (lf 32438747504683) (lf 14027432139) (lf 132507057873101) (lf 102264245534736))) (node (node (node (lf 918828891648401546) (lf 131956831289446) (lf 918828891648401546) (lf 918828891648401546)) (lf 1080961228892078224) (lf 9003002018649834406036) (lf 14020102025498824769596)) (node (lf 100615582834823) (lf 1414163272303001642) (lf 68725987057741) (lf 3359023)) (node (lf 368681) (lf 118211393151111) (lf 1044962122311188646) (lf 3391851)) (node (lf 129204361715851) (lf 114912858300559) (lf 62129722499121) (lf 128653061865496)))) (node (node (node (node (lf 2617434119) (lf 1835104) (lf 2617434119) (lf 2617434119)) (lf 15906250925) (lf 132505178595533) (lf 203417436569650)) (node (lf 114908697059469) (lf 7852236853) (lf 53332287348821) (lf 1056889)) (node (lf 32437539397651) (lf 4094074909) (lf 139103053652125) (lf 3408193)) (node (lf 127004935774343) (lf 15638143177) (lf 1117020816129196200) (lf 3277173))) (node (node (node (lf 92918464454791) (lf 136351656640566) (lf 92918464454791) (lf 92918464454791)) (lf 97318524477583) (lf 8855378520966094717072) (lf 138555110105268)) (node (lf 5570453523) (lf 1396146674501730326) (lf 119311441764505) (lf 3482023)) (node (lf 121508719730837) (lf 4094107681) (lf 106390194929469984315408416) (lf 3244363)) (node (lf 7046766601) (lf 13893197963) (lf 1941613) (lf 3359103))) (node (node (node (lf 11476770955) (lf 123159664394326) (lf 11476770955) (lf 11476770955)) (lf 3288670225) (lf 6241853525) (lf 13872528070710125068344)) (node (lf 117108525703317) (lf 101717107974297) (lf 14832787659) (lf 3178789)) (node (lf 6509830169) (lf 56630687899719) (lf 57731273252903) (lf 3514795)) (node (lf 58827831894059) (lf 14832771277) (lf 139104396091597) (lf 128652524994576))) (node (node (node (lf 43433863553039) (lf 136355146301546) (lf 43433863553039) (lf 43433863553039)) (lf 3557187603) (lf 48934106587159) (lf 139104664395965)) (node (lf 963853893275631750) (lf 103916399648939) (lf 68725718491165) (lf 3506479)) (node (lf 1482925) (lf 1035941177416278150) (lf 62129454243881) (lf 3178861)) (node (lf 1053937981860438154) (lf 936862535504150670) (lf 13577380161132188794928) (lf 1277980)))) (node (node (node (node (lf 10134560903) (lf 2031736) (lf 10134560903) (lf 10134560903)) (lf 8707709976289488486540) (lf 114912858284177) (lf 8389599349)) (node (lf 114910844690577) (lf 16443154611) (lf 53332287348761) (lf 3162371)) (node (lf 10537361555) (lf 8389107741) (lf 1576312652513853518) (lf 3522881)) (node (lf 819750800968704134) (lf 1663051) (lf 58830516477995) (lf 3408249))) (node (node (node (lf 110511187435657) (lf 123157785346106) (lf 110511187435657) (lf 110511187435657)) (lf 792729753094504590) (lf 5704933395) (lf 2040023)) (node (lf 14161191059) (lf 1515577) (lf 136903762043081) (lf 3490065)) (node (lf 8117414157133615939732) (lf 1441222253529727008) (lf 123709823844560) (lf 3490127)) (node (lf 15637749927) (lf 5436448843) (lf 68726792478797) (lf 3473791))) (node (node (node (lf 13624270987) (lf 136353804124246) (lf 13624270987) (lf 13624270987)) (lf 132503030849709) (lf 14832804051) (lf 16712016057)) (node (lf 1237015) (lf 136901614280857) (lf 14765670602) (lf 3309861)) (node (lf 123705863938201) (lf 12027664488512367419398) (lf 1612345298024710182) (lf 3359079)) (node (lf 10994736874783114616842) (lf 15906480269) (lf 1135039063399416012) (lf 85772107743256))) (node (node (node (lf 113809185431691) (lf 138555109113976) (lf 113809185431691) (lf 113809185431691)) (lf 11289668611578937106450) (lf 52232641470535) (lf 139104597278908)) (node (lf 1253401) (lf 846779546229620890) (lf 15101304989) (lf 3408183)) (node (lf 56628540153895) (lf 5973286983) (lf 66528037642281) (lf 3285391)) (node (lf 4094009387) (lf 1712209) (lf 132507057660081) (lf 117658213859356))))) (node (node (node (node (node (lf 1204359) (lf 136349911810076) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 62128917192783) (lf 132506722107568)) (node (lf 113811198697607) (lf 102266662445202) (lf 12617996332616565440534) (lf 25636634718)) (node (lf 6789122479188201341064) (lf 102816283967642) (lf 16980353181) (lf 3359035)) (node (lf 10846928735012546469894) (lf 14027399367) (lf 132506789404873) (lf 3482023))) (node (node (node (lf 13355835527) (lf 102266795671606) (lf 13355835527) (lf 13355835527)) (lf 25841409253391) (lf 123709085556881) (lf 68727597867093)) (node (lf 7674638256168252850312) (lf 16443220149) (lf 66526426865689) (lf 3260675)) (node (lf 12550627467) (lf 139100906021021) (lf 53332555800609) (lf 3260741)) (node (lf 3288670247) (lf 1486246156249423882) (lf 130307900137643) (lf 3187075))) (node (node (node (lf 1138699) (lf 138550948364346) (lf 1138699) (lf 1138699)) (lf 3288719405) (lf 14295916691) (lf 136354878636214)) (node (lf 14161240211) (lf 66524279136297) (lf 136903762026649) (lf 3244315)) (node (lf 18143888220177) (lf 1679561) (lf 1859683) (lf 3539287)) (node (lf 15637749897) (lf 7315529805) (lf 13429788191944845393964) (lf 1179664))) (node (node (node (lf 86321394720907) (lf 136354475212896) (lf 86321394720907) (lf 86321394720907)) (lf 132503030800529) (lf 16443482325) (lf 68727329366077)) (node (lf 10256777027746147745798) (lf 1116994424494424216) (lf 1810525) (lf 3162411)) (node (lf 123156108116120) (lf 118210990497927) (lf 128108608413863) (lf 3309929)) (node (lf 129205167038635) (lf 12322848423588720590862) (lf 1974385) (lf 117657945423896)))) (node (node (node (node (lf 1543626759) (lf 1523770) (lf 1543626759) (lf 1543626759)) (lf 15906218155) (lf 62128917192777) (lf 7852417075)) (node (lf 44532435656719) (lf 4094107701) (lf 14430134423) (lf 1056893)) (node (lf 7969822190145161576584) (lf 4094124061) (lf 123709890863261) (lf 3522875)) (node (lf 96218610196615) (lf 14564335817) (lf 136905372803241) (lf 3424627))) (node (node (node (lf 7305658333200028598407) (lf 126456051843126) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1360112928808026126) (lf 132505178546321) (lf 139104933028021)) (node (lf 3422740499) (lf 31339772796951) (lf 103972048106303450790821912) (lf 3350935)) (node (lf 85837127663781805736280076) (lf 1135011022429913260) (lf 106390194929471084095537184) (lf 3211591)) (node (lf 7046832169) (lf 13758980235) (lf 129758144315562) (lf 3416479))) (node (node (node (lf 2885902347) (lf 131955220676686) (lf 2885902347) (lf 2885902347)) (lf 62125695688721) (lf 6241820755) (lf 66527500640313)) (node (lf 99516071190675) (lf 8120639529) (lf 136903761928345) (lf 3178785)) (node (lf 6509830173) (lf 1630279) (lf 1917155) (lf 3375457)) (node (lf 58827026571307) (lf 14832738507) (lf 132507057873069) (lf 113259361976336))) (node (node (node (lf 918828892453707914) (lf 136354877866086) (lf 918828892453707914) (lf 918828892453707914)) (lf 1466419) (lf 1761367) (lf 14020102025498287898684)) (node (lf 118207768879239) (lf 1414163272303001626) (lf 53332555702301) (lf 3408175)) (node (lf 160532187676712) (lf 127007486173319) (lf 1908841) (lf 3441003)) (node (lf 129205167022219) (lf 114912858267791) (lf 62129454063665) (lf 131951596797976)))) (node (node (node (node (lf 4764917767) (lf 1884262) (lf 4764917767) (lf 4764917767)) (lf 12684992653) (lf 114912858316945) (lf 203417436438578)) (node (lf 97317584773263) (lf 12416622771) (lf 66526426882133) (lf 8657969249)) (node (lf 32437539397643) (lf 8389107765) (lf 6510338135) (lf 3440961)) (node (lf 100617059360903) (lf 14564270217) (lf 1117024664621220008) (lf 3342709))) (node (node (node (lf 92919001325703) (lf 138550679928886) (lf 92919001325703) (lf 92919001325703)) (lf 96218744414351) (lf 8855446076609772716176) (lf 136355885252788)) (node (lf 10134659219) (lf 1396146124410372118) (lf 123709622509769) (lf 3514795)) (node (lf 121508719730829) (lf 4094042145) (lf 123709890961617) (lf 3342667)) (node (lf 11879653543) (lf 129206509461643) (lf 68727060930667) (lf 3383707))) (node (node (node (lf 13624254603) (lf 126458199326806) (lf 13624254603) (lf 13624254603)) (lf 7583703081) (lf 5973385237) (lf 13872528070709319761976)) (node (lf 810733705035423890) (lf 136901614297269) (lf 14832787611) (lf 3195173)) (node (lf 6509830161) (lf 56630687948871) (lf 1612345848116297798) (lf 3539297)) (node (lf 58827026554891) (lf 15906513101) (lf 139104396091565) (lf 131951059927056))) (node (node (node (lf 43433863536651) (lf 138554169589866) (lf 43433863536651) (lf 43433863536651)) (lf 32439284424723) (lf 52232775721031) (lf 139104127525053)) (node (lf 963870386017198226) (lf 103916399648923) (lf 15101305045) (lf 3522863)) (node (lf 12081004712) (lf 1035945575462789254) (lf 66527500755017) (lf 3244397)) (node (lf 1053944578930204810) (lf 114363102478478) (lf 13577380161131920359472) (lf 100066027552796)))) (node (node (node (node (lf 11208302727) (lf 2064508) (lf 11208302727) (lf 11208302727)) (lf 1433647) (lf 132506252353743) (lf 8121131093)) (node (lf 6493974569610265067656) (lf 12685090997) (lf 66526426882121) (lf 3187075)) (node (lf 102814874558603) (lf 103916399665309) (lf 1843297) (lf 3547567)) (node (lf 1035927981531660455) (lf 58829174317131) (lf 1630362445917470794) (lf 3424633))) (node (node (node (lf 110512261177481) (lf 126456320278586) (lf 110512261177481) (lf 110512261177481)) (lf 96768768688270) (lf 5839151123) (lf 2039991)) (node (lf 10403111059) (lf 3825655861) (lf 119311441666201) (lf 3162391)) (node (lf 8117414157133615939724) (lf 1441222253529661472) (lf 1013430876934635680) (lf 3162451)) (node (lf 12416589993) (lf 6241755211) (lf 68726792478765) (lf 3506559))) (node (node (node (lf 11476885643) (lf 138552827412566) (lf 11476885643) (lf 11476885643)) (lf 97318524493969) (lf 16443416787) (lf 136905641238745)) (node (lf 47832447000599) (lf 136901614182553) (lf 120960373571738) (lf 3326245)) (node (lf 123705863938193) (lf 118211393167559) (lf 15638257891) (lf 3408231)) (node (lf 10994736881380184383498) (lf 1695823) (lf 1135039063399415980) (lf 1245208))) (node (node (lf 96216999387271) (lf 102816619602099) (lf 52232641470487) (lf 139104060407996)) (node (lf 84628054252200188107210760) (lf 103366643826858) (lf 16980353237) (lf 3424567)) (node (lf 30239724199943) (lf 7047028807) (lf 13282160193960348811304) (lf 3375473)) (node (lf 7315234859) (lf 53331750412365) (lf 132506789224625) (lf 123155772080156))))) (node (node (node (node (node (lf 1204363) (lf 138548935098396) (lf 1204363) (lf 1204363)) (lf 11879686315) (lf 53331750412305) (lf 1085497268139327664)) (node (lf 783705509597364358) (lf 1482805) (lf 119311441748167) (lf 8658067577)) (node (lf 7969714099905612644488) (lf 1548349) (lf 139103322218709) (lf 3391803)) (node (lf 10847144907794660253702) (lf 14564270279) (lf 132506789404841) (lf 3539313))) (node (node (node (lf 11208417415) (lf 113261912113206) (lf 11208417415) (lf 11208417415)) (lf 1360113478899417126) (lf 132505178579089) (lf 68727597867061)) (node (lf 7674638256168252833928) (lf 16443154581) (lf 66526963769417) (lf 3285391)) (node (lf 837755303000948874) (lf 139100905971869) (lf 53332555735073) (lf 3293509)) (node (lf 3825541159) (lf 13893214411) (lf 129758144512202) (lf 3219847))) (node (node (node (lf 1812062219) (lf 123159127523406) (lf 1812062219) (lf 1812062219)) (lf 3288719401) (lf 14430134419) (lf 2039929)) (node (lf 14161436819) (lf 66524279136281) (lf 136904298930377) (lf 3277083)) (node (lf 2214830105) (lf 1745097) (lf 7181492323) (lf 3211609)) (node (lf 8560118009301034123400) (lf 5436448781) (lf 13429788193594314162220) (lf 95667175669776))) (node (node (node (lf 95118293082253) (lf 138553498501216) (lf 95118293082253) (lf 95118293082253)) (lf 797232803100295312) (lf 14832803989) (lf 14020102025498824900700)) (node (lf 100615582834835) (lf 1531963) (lf 68725987057749) (lf 3244331)) (node (lf 123156108116112) (lf 127007083520135) (lf 15504007335) (lf 3342697)) (node (lf 102816082649227) (lf 12322848423038629232654) (lf 62129722695761) (lf 123155503644696)))) (node (node (node (node (lf 2617368583) (lf 1687630) (lf 2617368583) (lf 2617368583)) (lf 12685025453) (lf 62128917192721) (lf 6644457523)) (node (lf 44533509529617) (lf 3825639445) (lf 972895731106496662) (lf 8658034801)) (node (lf 7969822190145161560200) (lf 8389107771) (lf 139103322218653) (lf 3350935)) (node (lf 127005338443943) (lf 15638077641) (lf 132506789159081) (lf 3473779))) (node (node (node (lf 1122313) (lf 128655075131446) (lf 1122313) (lf 1122313)) (lf 97318524510375) (lf 132506252353681) (lf 136905641074869)) (node (lf 5570224147) (lf 1396146674501828646) (lf 123709622509781) (lf 3416479)) (node (lf 103914654638235) (lf 1135011022027194524) (lf 106390194929471084095471648) (lf 3260743)) (node (lf 3825541129) (lf 129206375243915) (lf 1062978719843958954) (lf 3441021))) (node (node (node (lf 5033385995) (lf 136353267253326) (lf 5033385995) (lf 5033385995)) (lf 3288702993) (lf 7852433491) (lf 13872528070710125199448)) (node (lf 117108257235091) (lf 8120639513) (lf 9150593986187843240136) (lf 3244321)) (node (lf 2214797329) (lf 47834058006599) (lf 1892455) (lf 3408225)) (node (lf 58827831877675) (lf 15906480331) (lf 139104127639757) (lf 123154966773776))) (node (node (node (lf 1171471) (lf 138553901154406) (lf 1171471) (lf 1171471)) (lf 3691421747) (lf 52232775721043) (lf 139104664527069)) (node (lf 118209782161559) (lf 1414163272302936090) (lf 68725987057693) (lf 3440943)) (node (lf 1417385) (lf 1035945575865450695) (lf 66528037642343) (lf 3457387)) (node (lf 837765199746654346) (lf 113813078204559) (lf 13577380161132188991568) (lf 136349643374616)))) (node (node (node (node (lf 4765048839) (lf 1917034) (lf 4765048839) (lf 4765048839)) (lf 15906349229) (lf 123709085573321) (lf 203416228479026)) (node (lf 97316510998665) (lf 12685058227) (lf 53332287348809) (lf 1056881)) (node (lf 1270030489893355530) (lf 4094009373) (lf 6510338127) (lf 3473729)) (node (lf 127005875364007) (lf 15638012041) (lf 1925227) (lf 3252619))) (node (node (node (lf 110511187370119) (lf 113262180548666) (lf 110511187370119) (lf 110511187370119)) (lf 792729753094504590) (lf 1728595) (lf 138554908508340)) (node (lf 10403094675) (lf 12282388647) (lf 136904298930391) (lf 3547567)) (node (lf 6936696433977169445004) (lf 3825606689) (lf 123709890961569) (lf 3359055)) (node (lf 12416524455) (lf 15772246155) (lf 62129722712141) (lf 3408255))) (node (node (node (lf 10403045515) (lf 128657222615126) (lf 10403045515) (lf 10403045515)) (lf 7583703057) (lf 7852499029) (lf 16712114393)) (node (lf 954862087250813074) (lf 101717107875993) (lf 14832722075) (lf 3227941)) (node (lf 10625756950164750401552) (lf 56630151012359) (lf 1612345848116297766) (lf 3162467)) (node (lf 58827831861259) (lf 14027432077) (lf 132507057627309) (lf 136349106503696))) (node (node (node (lf 43433863536647) (lf 136355548954736) (lf 43433863536647) (lf 43433863536647)) (lf 3959873587) (lf 52232775720983) (lf 139104597410012)) (node (lf 963870386017198214) (lf 103916399583387) (lf 15101305037) (lf 3162419)) (node (lf 1368103) (lf 1646665) (lf 66527500754985) (lf 3309933)) (node (lf 1417261) (lf 114363102445710) (lf 132507057856721) (lf 102265050841116)))) (node (node (node (node (lf 13355786375) (lf 123156980039726) (lf 13355786375) (lf 13355786375)) (lf 26941189349415) (lf 123709085573265) (lf 8121131061)) (node (lf 7674566190327676371080) (lf 12416622741) (lf 66526426882073) (lf 3195139)) (node (lf 10537361547) (lf 139100906021045) (lf 53332690051161) (lf 3178821)) (node (lf 1035923583082487942) (lf 58829040082955) (lf 1630362445917470762) (lf 3449251))) (node (node (node (lf 900812294115631238) (lf 128655343566906) (lf 900812294115631238) (lf 900812294115631238)) (lf 96768768655502) (lf 1522263958689046546) (lf 1892567)) (node (lf 12013723795) (lf 3825655849) (lf 136903762043033) (lf 3211543)) (node (lf 8117414155484147122316) (lf 1441222253261226016) (lf 123709823844512) (lf 3359063)) (node (lf 11879653513) (lf 7315497035) (lf 68727060930637) (lf 3539327))) (node (node (node (lf 13624369291) (lf 126458870415456) (lf 13624369291) (lf 13624369291)) (lf 132503030849705) (lf 14295916693) (lf 1121530463204868280)) (node (lf 47832446984211) (lf 1116994424628740264) (lf 14765670554) (lf 3162407)) (node (lf 123705863905425) (lf 127007486189767) (lf 128108608643239) (lf 3424615)) (node (lf 102816082665643) (lf 43435743043599) (lf 1080994218401956012) (lf 100065759117336))) (node (node (lf 113809185431687) (lf 102816485367955) (lf 12617996333166656897094) (lf 1139544861982818492)) (node (lf 84628054252200188107194376) (lf 103366643826842) (lf 14832803997) (lf 3473719)) (node (lf 56628540203047) (lf 5973352521) (lf 13282196222757367775272) (lf 3408241)) (node (lf 4094042157) (lf 62127843434573) (lf 132506990739664) (lf 126454307012636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21f63e7824d103d 0x1f1e12b824b0f8d 0x21fe202851707c1 0xfd2440c38d0695) (w 0x17d2441c3f9070a 0x1ed43ad48858f8e 0x221e3cf86ee8eb7 0x222642f856f10c9)) (q (w 0x1fb2445c7b50e21 0x223643b88630952 0xfd2447c059010d 0x1adc38d4891882a) (w 0x1e72449c33f0e37 0x225e38a88958f3e 0x1e763ce879f0f01 0xd2a44cc257067d))) (q (q (w 0x1ed4375489b897a 0x15bc12b85f4913b 0x227e3c088150f8a 0x1a12450c56f0c9d) (w 0x1e62451c6b90f66 0x1ed43d948a58f6a 0x22a6342874d114f 0x1d6c3cc48ab8a62)) (q (w 0x22b62b788a10aaa 0x1f42457c7b50e09 0x1f12458c86b081e 0x1d82459c819081e) (w 0x22de2ad88b58d66 0x1a14453c8a70f31 0x22ee44586ea9173 0x136a452c8a50df1)))) (q (q (q (w 0x7a417e48bd8762 0x23061e58880917f 0x1ed43be48c387ee 0x17d4463c7b3118b) (w 0x106c1a548c98d0a 0xe4401648cb882a 0x1e5c3ba48cd87d6 0x23462e286d7119f)) (q (w 0xd0c2e288cf0e45 0x1aee3a986ba919f 0x89a469c1e90481 0x72418048d582fe) (w 0x236644e877c91af 0x1a1246dc24b067d 0xc3440147bd8f7a 0x237e1a683f691bb))) (q (q (w 0x238640481e91019 0x2212461c8c307f1 0x74c11448858ade 0x14c432685f491c7) (w 0x1c443a6877d067e 0x1bde3d286f691cb 0x164a473c2c3055d 0xce2474c3890aca)) (q (w 0x1e742f848eb861e 0x104c1a548ed8caa 0x19e2477c38506e6 0x1c42478c209041a) (w 0x17242ff48f3915e 0x150422c88c091eb 0x23de27084df0a7e 0x1d3a47cc5c90b4d))))) (q (q (q (q (w 0x150a47dc7ab0f5a 0xc9417f48fd883a 0x240616b810491ff 0x1c643a8c7530ea1) (w 0x1ce63c287388e33 0x204a481c4290a85 0x1d4c39d49058d32 0x1bf2484c6f3120f)) (q (w 0x1eb4389490b8d62 0x47c004490d8f56 0x1eb4383490f8236 0x244634c883a8e0f) (w 0x1ca2489c68d10cd 0x245636e83430d5a 0x141c48bc4170695 0x246629f85430a16))) (q (q (w 0x1a1248bc4f7122d 0x10442a047b98f72 0x1324261834b0a16 0x141c1a5491b9232) (w 0xe9c27045078a16 0x12cc44d491d8a02 0x247e38c833c9137 0x8ac490c6b30de1)) (q (w 0x10441a549238e2e 0x203c28c8810924b 0x24a63da86f8924f 0x1c42495c8970ca5) (w 0x24be159892d9252 0x1cfa3a0c79f0e81 0x2f407c473f8f6a 0x1bc43c287ba9263)))) (q (q (q (w 0x24ce11586f18d0a 0x8ac37ac6b70de9 0x24de280834a926b 0x20ac41484991065) (w 0x24e639f874c9053 0x219249dc7ad0f55 0x1b5249ec82b0586 0x1c0e0b687030f4e)) (q (w 0x1b7249fc71f0685 0x1ca4356c16d0d5a 0x1852147c343051e 0x138236ec6af0f16) (w 0x145440949418766 0x2346468816c9287 0xbb24a2c7070df5 0x13e426f494784ee))) (q (q (w 0x252e3da87369293 0x207440c84290a0d 0x253e349881a929b 0x21924a8c3e5101d) (w 0x21924a9c68b0d0e 0x21924aac68f0d2a 0x1bf24abc6990d26 0x4cc06c4887910e)) (q (w 0x2542099c2a308ce 0x1ad637986b50e76 0xfdc1f8805b010d 0x1cee1d984da8de7) (w 0x2546187830d100d 0x1a1419e888b0f65 0x1ffa4acc31b0f67 0x15624adc83d061a)))))) (q (q (q (q (q (w 0x1c0c168495d8ade 0x1c0e4a1881085a3 0x21824afc547102d 0x13bc29949618a8e) (w 0x258e40987f3103a 0x4e24b2c29901b1 0x23bc30249678a06 0x18041c7859291df)) (q (w 0xa6c14249698c06 0x218c348887692d7 0xe4c302495592aa 0x1acc3c1496d871a) (w 0x25c63da876892df 0xdb41fb49738f32 0xb8c0b882e092eb 0xb8e124833e85c3))) (q (q (w 0x1a0c1248923067d 0xd3421b848e9247 0x25e61f485fe92ef 0xbf418080c30505) (w 0x25f646c85f092f7 0x1c243c6c79f0f19 0x14c02c809c8e13 0x25fe462876880a7)) (q (w 0x260e2cf89818be2 0x17823dac7b50f11 0x2616302860107aa 0x222c3b449878386) (w 0xf341dc488b8676 0xfe24c4c4df09c6 0x145c40784e30916 0x263630d866a9317)))) (q (q (q (w 0xb24c7c6af0f56 0x243419d499186d6 0x13bc18d890d8cd6 0x26560bf89229327) (w 0xe9c1f7889b091d 0x265e22380e909c6 0x1fc40489950f89 0x17ba4ccc06f010a)) (q (w 0x1df44cdc5b50ade 0x1e2420c86b91032 0x10dc22086110696 0x3b41fb848f07f6) (w 0x226c30d868306d6 0x26640aa87c4933b 0x266628b880f00fe 0x264e341814d1325))) (q (q (w 0x9dc40681210609 0x168c30981c904da 0x1e6435c87690f12 0x26743ee84a90ca6) (w 0xdac1fc839b074e 0x202c28b880f0d06 0x1ea24cec61b0c86 0x199c4cfc59d12e2)) (q (w 0xfdc20c88190b6a 0x139427f834b06ba 0xe9c004844709be 0x243c4c5839b0766) (w 0x145c4078683133a 0x1c0c30d863f102a 0x9dc182880c9317 0x168c30981c904da))))) (q (q (q (q (w 0x1e6435c87690f12 0x265c3ee84a90ca6 0x1a0c1cd83b30012 0x190c4058517101e) (w 0x10644cd8818933b 0x1a0c1e983fb0696 0x266c24586f29337 0x1ec04186b90efa)) (q (w 0x110430880090f12 0x138c2708437088e 0x145c407890f133a 0x1ed43be49a18c36) (w 0x11044cd86111347 0x138c27083f1086e 0x180c40c499b8c36 0x1674121824d0b66))) (q (q (w 0x269637587690456 0x123c1cc84410695 0x194c32884910ada 0xfac4d286b90f32) (w 0x1bc341839b074e 0x1e2c3d686fa934b 0x203413b8613055e 0x5fc4d2899b0242)) (q (w 0x6401088090f8a 0x26841b5808500fe 0x202c28b880f1316 0x186c31f88150c86) (w 0x17fc40c40198e06 0x48c4ce498b8b66 0x70c1cc499b800a 0x26963cc86549343)))) (q (q (q (w 0x269e14a829d05fd 0xcea4d4c93b0f35 0x23cc17649ab8e22 0xc3c13b89ad8676) (w 0x248e0aa8922935f 0x74c1168887055d 0x8240f9488784ee 0x26ce17f83051363)) (q (w 0x26c24dac63b0e05 0x26c617f830500b2 0x1b4c4dbc7a50d35 0x7544dcc16d0002) (w 0x187432949bb839a 0x5b42dc8580937b 0x11440a980fe937f 0x15cc2e386210c22))) (q (q (w 0x26f44df816b0366 0x168c1cf83430946 0x407281d50b3e 0x1d8c3b9869f0d82) (w 0x1a8435386d30e3e 0x1cac396872f0d3a 0x156c1be801506b6 0x1bf43af82b30aae)) (q (w 0x1b0c3cc876b0f16 0x1bbc35c86af0d62 0x145c34186eb0dda 0x194a07fc5470a2a) (w 0x186c40d41b38952 0x186c4c987f286b7 0x207440b881b0032 0x1e2a00cc7030c76))))))) (q (q (q (q (q (q (w 0x64409439f8f5a 0x111c4c4401992be 0x194c23b82b088a3 0x1ae435787990df6) (w 0x11de34187890f16 0x11bc15888a50ca5 0x1a0c23b861508fa 0x11f631f881488ef)) (q (w 0x202a00cc0190e06 0x90c19f44a38c86 0xb8e38882e28c43 0x1a863c587ad0eb9) (w 0x206a353c2c310e5 0xd6c40e472b8586 0x1cb64da872a86b7 0x22ec19e40198032))) (q (q (w 0x128c381472f8452 0x200cc0190ec7 0xdd234dc69d0d36 0x24ec3bf469d870a) (w 0x22ee01483f6914b 0x9dc30d82c708ed 0x26d630d86149327 0x251617589450569)) (q (w 0x1a761fc869d07e9 0x1bb24dec20703e9 0x25e42b546ed8f5a 0x9044de823e92f3) (w 0x26fe13b82b0937b 0x270638886b90df2 0x270e16082c30fdd 0x208a4e2c8f305dd)))) (q (q (q (w 0xfe2411c84303a6 0x90440449c7874e 0x16742da88189393 0x243c04281ee9397) (w 0x147c27089630242 0x199c27285230a42 0x186c341874d0f52 0x16cc40e863b1036)) (q (w 0x16c402c85a7041a 0x152c28b880f0762 0x147e00c87030c7e 0x178c290c4190695) (w 0x122c22083d907e2 0xbc2291c4e309c2 0x5fc116496384ee 0x1c144b188e1139b))) (q (q (w 0x1bc28f86b90dd6 0x72440a86431016 0x16c410685230222 0xec431f854b0b4e) (w 0x1c0c28b880f0032 0x1ade35b870c8a3f 0x199c40687b112c6 0x136c00484e50246)) (q (w 0x1741fc848b06d6 0x72429181110a3e 0x16c430d85b3041a 0x152c405881b0b4e) (w 0x190c31d863f0762 0x1a0c381880f103a 0x213a00cc5170032 0xb1c0d9451f8586))))) (q (q (q (q (w 0x148e0bf855a8367 0x1bae02e805f0b61 0x16c200cc0191025 0x11da382c05900b6) (w 0xcfa386c2770c36 0xb0c49149cf8586 0x27462b786549247 0x16a2491c17f1245)) (q (w 0x72443189d38b92 0x1bbc115822d10fa 0x5fc15786fd0d62 0x1cda4eac019103e) (w 0x1acc38b4737918a 0x204c28b880e918b 0x19da4ecc3b113af 0xac11f49db8c32))) (q (q (w 0x1a0c18689ac93bb 0x277e0f4823c935b 0x19ea3c1c8c50f05 0x278630c88c5860e) (w 0x1d8a4f1c5c90ced 0x18e42a547638e5a 0x279e320854a93cb 0x24da4f4c711067d)) (q (w 0x27ae26d893789fa 0x207c43e897d0451 0x111c271481f8d06 0x7bc004887d8246) (w 0x25f602c808100fe 0x173c26d84fd0695 0xfe42d3848b06ba 0x1c0c4eb863f0a96)))) (q (q (q (w 0x202a4f6c9d90032 0x275441549999332 0x7bc17f826d1332 0x19d44be8009010a) (w 0x1d8c27184e1088e 0x205432189d700de 0x17444f685b100b2 0x1c0c31f854b0b4e)) (q (w 0x207a4bec01913b2 0x2144cc88631112 0x275c037876300fe 0x72440a863b0c86) (w 0x17242d989ed0b62 0x1c0c31f854b0b4e 0x123a3b1c01913b2 0xd741f8881f871a))) (q (q (w 0x136c27e89998696 0x1d8c0048447017a 0x169c02c85cf12fa 0x275c31f854b0b62) (w 0x644ec89ed0e06 0x5cc31a88f08ec7 0x48c27e81f512fb 0x18d24eac4e309b6)) (q (w 0x5cc47889d988c6 0x48c05e81f5091e 0x19e2478c4470c76 0x3244b682f30bbe) (w 0x53444549ed891e 0x202c3f985a30e5a 0x257c3218683102e 0x1c0c3b1863f102a)))))) (q (q (q (q (q (w 0x6428283071026 0x9fc31a89ec93df 0x27bc17f80bf0172 0x25f40fa81f30462) (w 0x23c426f84fd0696 0x27541cd83a707de 0x275c3b180190392 0x275638184470c76)) (q (w 0x266c115861f01fd 0x206c404872d02fe 0x90c40988171016 0x18ec3218087014e) (w 0x1d8c31f881512be 0xe541f580a900de 0xfbc18280bf091e 0xc8c03684fd0696))) (q (q (w 0x642828165074e 0x275418089d7132e 0x24223812309be 0x225444f40ff8e06) (w 0x1cb42b7840f0caa 0x202c40d88190f8a 0x205431d86430d06 0x20440987030c7e)) (q (w 0x12441c985ff01fe 0x2fc33a834b091e 0x137c182830109fa 0x1c0c22380190246) (w 0xfac1d3800913aa 0x137a07fc9d707de 0x123a44fc505121e 0xe624cbc89b01d2)))) (q (q (q (w 0x3f432a802f0ada 0x1be435c86c30f32 0x12a40a582770562 0x1fcc3e2880d058e) (w 0xd2c409880b1036 0x36c05e84df09fa 0x190c00c8683091e 0x111c4cb87dd0c76)) (q (w 0x103c4c5402f8e06 0x1d343b585330b3a 0x1be437d86b90d5e 0x1a0c4f440fd8d06) (w 0x1e9436945338486 0x73c21f816d0e7a 0x1da43c485a30c2e 0x5ec11c85330d72))) (q (q (w 0xe4c07e82af02ee 0x13f430f861d0696 0xe6c26f899d09ca 0x52c31d881b0922) (w 0x202c13b889f0fe6 0x4444d640fd8c86 0xb1c0a5827701fa 0x206c3f987c5101a)) (q (w 0x190c4a188171016 0x18fc40a895f0c76 0x6444f87030ec6 0x275c04083eb074e) (w 0x221a07ec7dd1026 0x3f4017414b82fe 0xb1c0a588090102 0x205c405881b101a))))) (q (q (q (q (w 0xfbc07f89970fba 0x275c3b183a707d6 0x18fc40a863b0c86 0x227c4ea80a900de) (w 0x640048703088e 0x13f42808998805f 0xbc27184db017a 0x1c0c00c8009088e)) (q (w 0xa6c33d402f93ae 0x7ca07ec2fd12f6 0x3fe33e80fd041a 0x185c4e686ed0f15) (w 0x2034404827703a6 0x52e4af88171016 0x14ce30885b313b5 0x2022361c97d03e5))) (q (q (w 0x202c40d87c51246 0xbc03f80851026 0x205431d864313ae 0xbe03787030c7e) (w 0xc043b4c31f0505 0x138c21b814b1362 0x15c02c808300b6 0x64037802f000e)) (q (w 0x205432189d70ec6 0x3f2017c7030c7e 0x134c4d986c30ed2 0x11041fc83b309b2) (w 0x18ec321848b088e 0xd7440f83f681fb 0xa0c27e80bf0696 0x190c48e830509be)))) (q (q (q (w 0x19dc20c85de8297 0x3523b4c6350696 0x356247846b01da 0x1f142ce81511115) (w 0x1f744098683102e 0x177c21080d51136 0x20544af86770b66 0xe9c3b4839b0c7e)) (q (w 0xbc1b583f707f2 0x643b189d70c76 0x1c0c321880b0e5a 0x71c121833881ab) (w 0x1c443b085570ada 0x1be437f86b90d66 0x9c00d82b305c2 0x118c24780db01da))) (q (q (w 0x135c3b4872d01aa 0xdac1fc83f7074e 0x7cc0a581230012 0xc9418f832302ea) (w 0x257c31d8683060e 0x2024321880b02fe 0xbc07e863f102a 0x643b1870313ae)) (q (w 0x35609184de8037 0xdac1a5800909fa 0xfd41fb83a706ba 0xbc4eb87030032) (w 0xb8607680088297 0xfa444d8997091e 0x1e2e4eb8703074e 0xfe4091836b0011)))))))) (q (q (q (q (q (q (q (w 0xbc4eb870309c6 0xc0427e86c2903f 0x135c07f46c389be 0x190c00d881f0d86) (w 0x275c01780fd0c76 0x6e00c87630e06 0x6c09283b309c5 0x1c0c3b1801901fa)) (q (w 0x1cea00dc02f13ae 0xfe4245835d126e 0xd7449b40fd8766 0x21c207fc3f909b6) (w 0x16742ab88730ade 0x1abc359876b0ec2 0x16cc15986fb0dfe 0x5cc31a86790e5a))) (q (q (w 0x20544af863b0032 0x190c40587630c7e 0x6cc41d46c38e06 0x1dac2d181d31046) (w 0x1bec35c86af0f32 0x186439682b30df2 0x1a0c36185df0cf2 0x205c4af863b0032)) (q (w 0x190c405817f0ec6 0x6c31f88151012 0xd741fb84190736 0xe9c1a5802f0e06) (w 0x25120d9c7dd13ae 0xc1c406827703a6 0x230424780db0366 0xd2c1ae83f70f16)))) (q (q (q (w 0x1d8c40b80fd09fa 0x2024321880b02fe 0xe9c00d863f102a 0x64381802f01fe) (w 0x1e143b741b393ae 0x168c361c70b0d5f 0x44440681d312c6 0x3fc1cd81b309be)) (q (w 0x20544af89d70032 0x190c405802f0c7e 0x20243b188170e06 0x5c43b4401b8036) (w 0xd2c466819d02de 0xfdc00483a709a6 0x122c223844107f2 0x190c3b1801b091a))) (q (q (w 0xbc07e863f0c76 0x6e00c870313ae 0x67633e82a50ced 0xd2c20c87690bbe) (w 0x8f410986768367 0x6cc0b9897d0c6a 0x110426981b387ee 0x1c2e1d3863b0916)) (q (w 0x18ec1a5835d0365 0x834109823c8367 0x824107823c8e5b 0x1cb6396867d0ed3) (w 0x9c4de82f70481 0x118c24780bd0012 0x3f43b1867d0cee 0x6438189d7005e))))) (q (q (q (q (w 0x123a3b7c4df0036 0xbdc013867b08c6 0x8fc47881f50012 0x1dbc2ef85fb047a) (w 0x1c2c26f80fd07d2 0x1c0c4eb83a70366 0xbc00d872d0ec6 0x6d411e41b38032)) (q (w 0x26f40fa81a10edf 0x6cc1fb814b06d6 0x3f431f86430e5a 0x275c017801b0e16) (w 0x52e00c87630e06 0x9040da80270341 0xa6c31a41b3847a 0x27bc17f86790f0b))) (q (q (w 0x7244be85df03ea 0x230420c848f0366 0x135c1a5835d07ee 0xe9c385814b09fa) (w 0x18ec32187630736 0x275c01780fd0c7e 0x6e00d80190e06 0x6c1fc848b01fd)) (q (w 0x6438189d7005e 0x6e02e82408033 0xbe2d086c305dd 0x1bec07ec7ad0ed5) (w 0x52e22e844881ff 0xbaa0d9c41907ed 0x16142ff46c38d6e 0x1c2e46c82288e07)))) (q (q (q (w 0x8a4376c6ed0ed5 0x119433e47638b46 0x1cf63d2873c8ed7 0x245a398c7a50e61) (w 0x14fc2a1878b89ea 0x221e20e853a903f 0xec4271488b89f2 0x22663418898913f)) (q (w 0x23361c58389038d 0x208641082490fa9 0x208246cc49f0ca9 0x2082478c21d0496) (w 0x1a0c4e847c78f8e 0x245e2da866c9043 0x12bc25a83a70695 0x250e2da85f29247))) (q (q (w 0xfe23afc79f0ebd 0x13dc1a5479f86d2 0x25f627b84da928b 0xfca4c5c4610695) (w 0xfc24cbc0230056 0x5cc135499986ba 0x155c2cc85f09337 0x7042c94599844e)) (q (w 0xd2a4cec5ff0c06 0xd2a4d6c4af096a 0x1e2430849b1898e 0x26b23c4c5470d72) (w 0x13d44a249cd89ee 0x275624f865293a3 0x14cc2ce49d78c36 0x1bbc3b085988a67)))))) (q (q (q (q (q (w 0x1ae435886b30efa 0xacc37c86fd0dfe 0x5fc34182c70ade 0xec41f84599849a) (w 0x1a0c4cf866c8d63 0x1ae620b89248d67 0x8a2377c70b0be5 0x26dc38f46f99242)) (q (w 0xd2a37ec3430002 0xf4c29f470b8852 0xd141a484d10a86 0x1d8648a816c8e3f) (w 0x24562a0838d0a7d 0x136a492c4630ced 0x116422449b788b2 0x1a0c4e0833e93b7))) (q (q (w 0xf601e834a93db 0x13824f7c91f0a59 0x19ea4f8c5010756 0x24b419f49f389f2) (w 0x229c329492d8562 0x27d630d88a78d0a 0x152a4fbc8a90a59 0x85c33b49f98c7e)) (q (w 0x136c02f83b893f7 0xc6c19d49fd89be 0x24ac19d49ff8d1a 0x574219492b8d26) (w 0xd241a3853b0a7e 0x280e1ec85e09403 0x28162b686190c9d 0x14c2503c5b50b39)))) (q (q (q (w 0xd2a504c4831272 0x1812505c4c90986 0x283e1218a0d8ada 0x2846167833f0caa) (w 0x1c2a4d8c4c11361 0x84c501470b8846 0xbf2509c6050bfe 0x90250ac29b054a)) (q (w 0x8c379476f8ede 0x15c1fa4a1787ee 0x173c2d34a1980be 0x287618383009437) (w 0x18a50fc4050bdd 0x10042984a2180ca 0x28960da819e9447 0x27da513c7b70d09))) (q (q (w 0x1eb43db4a2989de 0x199c3d5c6850f56 0x1ca639483428f5b 0x28223dbc7a90cd1) (w 0x1d0a504c0dd02a6 0x1adc3df47438ea6 0x28b634282f11457 0x1c02517c71b13fd)) (q (w 0xac43df87018e3a 0xfec2f7471d8d0a 0x28ce0a989f69463 0x28d61fa802507e1) (w 0x50c2a04a37883a 0xfc451a83749473 0x28f620285f29477 0x228251fc4b70a75))))) (q (q (q (q (w 0xf5429d48b99172 0x231c3424a4187b2 0x290e2b78554918f 0x199a391c7230685) (w 0x25f2522c5ef114a 0x1c9c1a1497d8756 0x233e10188ce8e4f 0x15542ad81a90b01)) (q (w 0x291e09284e28353 0x28ae1768a2b0d09 0x292632a88970675 0x292e2a084610a85) (w 0x21fa526c4f51179 0x160c2ff4a4f86aa 0x259605c896494a3 0x22b2450c68f1141))) (q (q (w 0x142450048ad8d1e 0x27be34c89ee9403 0x28224acc68d12b1 0x1a4c4724a098936) (w 0x1aa6354800091cb 0x2355c6ab0001 0x1a8c000469f8d3e 0x635280008d47)) (q (w 0x5b2352c6d302d9 0x1b5c0b646d38daa 0x1b5e36c816c8dab 0xd0a0b6c6db02d9) (w 0x1c941a146d98e42 0x146e3a4851a8687 0x1a1236dc7bf0d09 0x1d4c36546858f76)))) (q (q (q (w 0x1c863d287568d97 0x1b7a35ec7a50d79 0x1e9437246df8f4a 0x1a7e3d3869e8dcb) (w 0x1b62369c7a70da5 0x1e5c35146d98f4e 0x1b563cb86d48d47 0x2391c7970e45)) (q (w 0x1dec36b40018ef6 0xd0e3bd83428daf 0x1aa2364c74b0d91 0x1d2c39346a98e96) (w 0x146e3a5851a8e4b 0x1aaa368c70f0da1 0x6ec47446ab8e1e 0x1c9e22e87848e1f))) (q (q (w 0x22123a4c68d11d5 0x164c302474b8d1e 0x1d4e2f0821302de 0xcc43284757933a) (w 0x1e16186833a8ef7 0x1d823cbc37f0ec1 0x7ca3d2c5750aee 0x3144d947a780ba)) (q (w 0x228c38847bb800e 0x221646385f28f7f 0x28ea474c7830be5 0x174c4ce48eb874e) (w 0x181410985e094a7 0x85c2ef4a558bfe 0x1ab252cc67b14af 0x1efc19f4a5b8632))))))) (q (q (q (q (q (q (w 0x297e0ae854094bb 0x7ca530c50d084a 0x1c4419e4a6380b2 0x299e44b865494cb) (w 0x17fc121856d067e 0x73c3b04a698c06 0x22162da888494d7 0x444536c43709bd)) (q (w 0x29c61e584da94df 0xfda539c7bf0675 0x29d602d800306ea 0x19ea53bc45d0cf5) (w 0x8342f14a79864a 0x29f62d385b114f7 0x1d9253fc0230011 0x1c943bb4a818e4a))) (q (q (w 0x25cc50347778b86 0x25ce30d85471142 0x22541c3b107f1 0x2a1626c8a19146a) (w 0x17062e085bf0ec1 0x19da543c8c70bdd 0x2a263158a5994b2 0x136a545c62b0ced)) (q (w 0x2a3e21b8a8d8736 0x1eca53ec3b114f9 0x1e0c2fa4a91861e 0xa9433e4a93867e) (w 0x19f41528634952b 0x144c1a54a978cee 0x1ab43bc45138a22 0x249623089249533)))) (q (q (q (w 0x2a6e132826302e9 0x199a54ec925152d 0x1dd42e14a9f8b6a 0xe241c285fe8b87) (w 0x180c1c786009543 0x17242e989fc9547 0xf0c1de83e0954b 0x12c00686aa954f)) (q (w 0xee2554c3e507c2 0xab413d4aab879e 0x1844059843e855b 0xeac2d3443f8c26) (w 0x12c1d24aad8b96 0x233a557c3e507c2 0x15bc2f785f50792 0xf241de859c919f))) (q (q (w 0x2ace35687669563 0x2ad633588fb0a59 0x138254fc61b153d 0xbfa55bc125076e) (w 0x1b7c0c24ab98242 0xc0414b82829577 0xe4c47a4abd860a 0x4741804abf871a)) (q (w 0x1122561c1ed1583 0x25f4562c4e1018a 0x2b1e1a484f70756 0x2952564c70b0a81) (w 0x16cc3034acb8726 0x1eee06387ba959b 0x2952566c56d1599 0x240a567c3450b0a))))) (q (q (q (q (w 0xee42704ad1957e 0x112400380c515a7 0xc1c4f94ad593fa 0x2d406c4ad78c32) (w 0xcea05ac10d021e 0x2b6645389e193c2 0x2b6e28184ff0695 0x169c2d883d914f5)) (q (w 0x1b5437381da94f7 0x22a6454852e8dcf 0x1cc65578731127d 0x19b22bfca810afd) (w 0x13bc188852f11f6 0x24fe2e9867691f7 0x138421b839b0a65 0x162c1a5453389be))) (q (q (w 0x12ec258834a955f 0x1334262834a8963 0x11841e988808977 0x13360de8174898b) (w 0xcea440cac509b5 0xc3c19e4ac5861e 0x286e1d58a1a95bb 0x2b7e2e883230cf9)) (q (w 0x2b86316831f0cf5 0x76635286e503b1 0x2b8e3dc878d0c21 0x18da572c56d0ab1) (w 0xe408642a5854a 0x99a573c2dd0c6f 0xe6c2d74ae9840e 0x2bae3c687b88b5f)))) (q (q (q (w 0x136a576c2630c0d 0xd2a577c3d9079e 0x19c04e43d387a6 0x2bce2ea867895e3) (w 0x29f453d83491101 0x2bde22c888095eb 0xe1c51d4af9917a 0x116445e4afb87e2)) (q (w 0x2bfe1d3888095fb 0x22580c20d03dd 0x2c1603f8b0380f6 0x184430b828b0c51) (w 0x119422e88bc8517 0x2a26544834a960f 0xd2a584c34915fd 0xcfa545c9371516))) (q (q (w 0xec457a4b0b8bda 0x2c3656d84e095eb 0x2c3e311826f0c25 0x2c461a585cf152d) (w 0xed42d8805907e9 0x2bf62308afc9627 0x2a1258ac7270cfd 0xec445e84e1018a)) (q (w 0x2c5e06780c8950b 0x2c6612882550d59 0x15de2bb817b0aad 0x262a4d4c9a90c9d) (w 0xea444843cd879a 0x2c6e1e785fe9123 0x2952290c4130a41 0x2c761a584190b16)))))) (q (q (q (q (q (w 0x2c7e1a283a91475 0x2afc590c9250695 0xf3c3a94b238b92 0x2c6e58d8a548ea7) (w 0x185a3a9c7531339 0x12642984b2584da 0x15542b68a54964f 0xfdc1fa834d074e)) (q (w 0x2cae1b683f89653 0x2a5a0ebc1d70b45 0x66a596c3490ba6 0xf541a5419b836a) (w 0x19dc1ea8a56965f 0xd242ef4a578cf6 0x14c458586549663 0x228c3a888950e22))) (q (q (w 0xfda585c7bd0f72 0x186c4954b3386c2 0x2bfe27b8afe9257 0x26c425b84f71101) (w 0x2c462838b10966b 0x150c2a084c70a0d 0xbbe35b82ee966f 0x112259cc7010565)) (q (w 0x10444d84b3b818e 0x19dc32e85fe967b 0x263c3a74b3f8ba6 0xf44035474f8a5a) (w 0x263e49e865087a3 0x2d0635286e503b9 0xa3a5a1c1e70601 0x6ac10083c708aa)))) (q (q (q (w 0x20ca095c12d0256 0x7a4182412d859e 0xa3e2da89828403 0xf1e2bc857b0b81) (w 0x20ca22ac7831285 0xc5419d47838c36 0x91c35249838592 0x271456e4b45848a)) (q (w 0x14241a549c5861e 0x91c0b64b478a1a 0xa5c1824b49848a 0xc345324b4b8602) (w 0x224c3d84a659146 0x2d3609083009127 0x66e01182330335 0x8fa119c3250cf9))) (q (q (w 0x98411e4b4f80fa 0x2d4e0f4830096a3 0x8fa5aac1bb0b25 0xfe22b1c5630bfa) (w 0x6841204b578106 0xa5c33d4b598ede 0x2d76015824096b7 0x25125afc3b115f1)) (q (w 0x31426d494588c2 0x98411f4b6189c2 0x2d96187892a96c7 0x116426f4b67859e) (w 0x107c2a04b6988c2 0xc9408c813a96d7 0x2dbe040823e96db 0xe2451d863b0b25))))) (q (q (q (q (w 0x6ec0d04b718ac2 0x2dd60c7823896e7 0x2dde18080c305f9 0x14b25bcc20f0c05) (w 0x8540354b7b8e9a 0xd2a5bec1390276 0x117431a4b7f86be 0x2e0e49b84de9703)) (q (w 0x2e1607e839f0a65 0x155a5c3c31b0fe5 0x2b2c3a94b898ebe 0x2e3613b86129717) (w 0xfc24d1c9a30bdd 0x1a843084b8f8832 0x2e4614d82828d43 0x25fe2d1897f0be9))) (q (q (w 0x2e4e0b7825b12d1 0x17c42ab821f0b3d 0x1a0c4b788b50d5e 0x2e5e5038866972b) (w 0xcba5ccc71b1131 0x2e761078b9b852e 0xcfa496c2c11259 0x2fc004492f925e)) (q (w 0x138422d83d2973f 0x2e861c283d389c6 0x26e25d1c8950ca1 0x79c55e4ba583f6) (w 0x24b6341892c974f 0x115612b845515b9 0x24ba5d4c1951379 0x9dc1574bab8582)))) (q (q (q (w 0x2ebe1ec85e2975b 0x2c062d88b010b4d 0x156a376c6ed0b41 0x2e841fa4bb1869a) (w 0xec42d84ba187f2 0x2ed621b86169767 0x18425dbc8a110c9 0x1a0c4974bb98a8e)) (q (w 0x16ae2a585aa925f 0x89a372c6e50d49 0xe6c2d14bbb8dea 0xa9633982a4977b) (w 0x185a5dfc2170bc5 0x14142704bc1873e 0x138422d84489787 0x138a523ca47178b))) (q (q (w 0xd840d94bc5978a 0x29541c483f68367 0x29dc5c14bc78832 0x89a53bc34709fa) (w 0xfec5064bc982ee 0x2f2e59e8b36941b 0x6429f8b3d0a81 0x236634188d8967b)) (q (w 0xa125e6c38906e9 0xe1c1ba4bcf852e 0xcfc44b882086eb 0x208634182cf093e) (w 0x17fa5e8c5470c25 0xf3c2d84bd38b16 0x1cc3e24bd58b52 0x249a5ecc80f17af))))))))) (q (q (q (q (q (q (q (q (w 0x17d25edc019096e 0xc6c3fe4bdd8812 0x17342d44bdf90ce 0x2f8e20283e297c3) (w 0x2134435835507cd 0x287e34a8a1e97cb 0x2f542d48bbf0601 0x1b0e36186da977f)) (q (w 0x15c53f4be7861e 0xbfa53fc23d0472 0xa0c17d4be98506 0x2fb60f3800897d7) (w 0x2fbe1808b7714fd 0x119431a4bf183be 0x2e8a5f9c67d0cf2 0x138a5d1c7af0ade))) (q (q (w 0xa7417e4bf5818e 0x6f40db823897ef 0x2fee191897a97f3 0x26f23b5c76b0c69) (w 0x2e4a5fec24103c2 0x17442d44bff8baa 0x1da41804c0183c2 0xa545fb476983be)) (q (w 0x18ce3b5863297ef 0x1dae203840f1099 0x300e40284a90fb5 0x1802602c70b0c09) (w 0x9640ba4c078b92 0x31c4c44c098fa6 0x2fa64d38be89817 0xbf2606c3d90bbd)))) (q (q (q (w 0x9fc17d4c0f863e 0x3046060898885f7 0x15aa609c1e90b61 0x16d440b4c158a9a) (w 0x19e4606867a982f 0x8e40f48984981b 0x306e0c68b4e9833 0x77c0f3800902ea)) (q (w 0x1f403c8008983b 0x307660e823d183f 0x9740c6807d046d 0x1094215834a9843) (w 0x84013823e884b 0x309612d81749847 0x24dc33e4c2784be 0xa341e187969853))) (q (q (w 0x199c2f781ff0356 0x1e5e34485f10cd2 0xedc615c11f09c1 0x30be202852e985b) (w 0x2fe411f805903e9 0x30c60de81b702de 0x92c619c56f0be1 0x30de01d8106986b)) (q (w 0xab25a6c3251699 0x2b3a156c289015a 0x278a567c3470e16 0x180254ac5c9152a) (w 0xc7c33c4c398b06 0x162c49b4c3b8c5a 0x22aa61ecae10c0a 0x1f7434c81530936))))) (q (q (q (q (w 0x204c31d82db1022 0x13144a6865f0032 0x30fe2f283fb0bee 0x228c0a9849b16f5) (w 0x6416d87dd0d32 0x1a645194b7b8a3a 0x1f74519c51d0032 0x197c2488c418976)) (q (w 0x18b431d881116f6 0x9840f94b7b89ca 0x240c5fb816100ba 0x143c32f82db134e) (w 0x2dec4098507098e 0x172461f8c3d0bf2 0x18b45708c3b07b2 0x6f432f4c3d8cc2))) (q (q (w 0x16342ff86050cde 0x141c4a684c7187f 0x31024a6c5e50cc2 0x124426285ff0ba6) (w 0x253440984e50b1a 0x1d545ec89349883 0x1a64315852f0a42 0x202432f815502fe)) (q (w 0x2a6c61381bd0f8a 0xfec405858d0486 0x1f7424d8a32926b 0x1804337865f05ba) (w 0x20546208c3f126a 0x18f431d86391022 0x13944a680191026 0x11a433d49358b1a)))) (q (q (q (w 0xe416e810f0696 0x1fcc3ee842d064a 0x5540a681530f8a 0x11c40d44c3f8286) (w 0x1c943c987650516 0xef422984970686 0x167461f852f1156 0x22d4357839f0e9a)) (q (w 0x1a643428a271146 0xfec32385e50cc2 0x181430083d50b66 0x1634603881712be) (w 0x204428a8639102a 0xc940b041a98c76 0x18ac32f867b05ba 0x204c385842f0a7e))) (q (q (w 0x6a62c686050352 0x2ec2145c70b0a75 0xd2c3428399116a 0x23d42ff895f0ba6) (w 0xd5450487dc8687 0x8cc4078167016a 0xd0c1fd85fb0a42 0xa2c00c88130d32)) (q (w 0x202432f817f0c56 0x2a6c61381bd037e 0x202c49a858d0352 0x205431d88110c7a) (w 0x1a6453940b58c72 0x64409814d0582 0x12ec4d887f30fba 0x19ec2e98307064a)))))) (q (q (q (q (q (w 0x202c05a86570cee 0x184a05ac9350c7a 0x5d20d4c95f15d6 0x7ba05acc3d016a) (w 0x169c6038061184e 0x9dc0d485c90b52 0x279431c880b102a 0x18642c681710c7a)) (q (w 0x6434c80b5101a 0x37438e41a98a3a 0x20443ee82770d32 0x197c31d82bb05ba) (w 0x18f4405880d0352 0x147400c80b50b1a 0x92435a822a8353 0x1f145ec835502fe))) (q (q (w 0x10bc40889271012 0x18ec40a8c3107f6 0x18ac31c89e30c0a 0x18f440581bd0516) (w 0x2534443880f0b1a 0x197c315828a8467 0x6a4409894d0466 0x204a0d4c0b50b1a)) (q (w 0x19ec2e98b7b13e6 0x18b432f829d0cf2 0xd0e2e486788467 0x11ac51384371781) (w 0xa8c2e9834b0d32 0x278c33d867712be 0x19da35ac515126e 0x204c283853b0bee)))) (q (q (q (w 0x202c40882770d6a 0x8cc2c5863d0c76 0x5d43168639102a 0x6a605a880d0352) (w 0x8ce4d88507127d 0x73c16583530ec1 0x22d42cf833b0aaa 0x27dc1e180fd0e22)) (q (w 0x22ac51388a30d0a 0x257c3f981470d32 0x112c33d8307064e 0x12ec1a588110fba) (w 0x19dc2d985d30962 0x64143856d0922 0x205c2c582331026 0x160c40a865d13c6))) (q (q (w 0x16342c58175126e 0x8ce0d480b5101a 0x204a165c6750bfd 0x19e42e98b7b1362) (w 0xb2e26282cb0c5a 0x6a4165893502e9 0x1a645d542cb8466 0x1f14404815502fe)) (q (w 0x90c54d8c2701ba 0x18f440a86051016 0x20443ee88130c72 0x174c25884bb1362) (w 0x14c21a9c6570cee 0x204c0aa8699123e 0xc1c290870b17b6 0xfec2488c29124a))))) (q (q (q (q (w 0x2a6c2fd87c5071a 0x202a2c1c3530486 0x1c6c19d82c10c7a 0x1a640a985310eaa) (w 0x204c315867b060e 0x26c41a587dd0032 0x160c30085d30976 0xd4c1c683fb0922)) (q (w 0x8ce16582330352 0x1c721a9c62d0ced 0x202c06e82770582 0x204c00c863d0d32) (w 0x12ec4d888110fba 0x8cc1a985d30962 0x2d440681a90596 0x6a6216834a816b))) (q (q (w 0x1552119c12109bd 0x16d454342cb8d42 0x74c2cf43538d12 0x195e1d883f48b07) (w 0x1a8620f808107e9 0x254c433869110f5 0x1d5634c89128d6b 0x54c34c82c114b9)) (q (w 0x151c45b86848ecb 0x1f7c32187e4916f 0x247e1c785949227 0x24d624c849f0fcd) (w 0x24d43f7849b10c9 0x214c25487e4926b 0x253625487dc927f 0x10ca4a9c58b13a1)))) (q (q (q (w 0x216a504c3470692 0x155a49fc935127e 0x16411c4a8792be 0x206c24c881095d7) (w 0x8fa5bdc63d0c86 0x282c4814aeb95d6 0x10bc5ec4bab868a 0x6ec11f4bc1883a)) (q (w 0xd145e34bdb8382 0x30c62c68984978f 0x15fa11ac2350609 0x554409434f869e) (w 0x13ec47b457f8f8a 0x30fe4d68542987b 0xd2a620c0d1021d 0x11941524c438c62))) (q (q (w 0xf4602a83d0854b 0x250a232c68d15b9 0x10645e949438d12 0x2636343898c95bb) (w 0x260a48bc689122d 0x1a5461749838d0e 0x30d63478c34985f 0x30c222ac69708a9)) (q (w 0xd541a74c3182de 0x22e634788b8869f 0x29124fac68713e9 0xd144754a458d12) (w 0x2436346890c91d7 0x29a259ac4c11669 0x1a4c5084a698d26 0x3d400280f69423))))))) (q (q (q (q (q (q (w 0x3de28b8be281eb 0x2a7a5f1c517185d 0x1a344e24a9f8d1e 0x2e9e0038ba6938b) (w 0x2a4247dc68b11f5 0x1a345f34a918d1a 0x233e34788ce97cf 0x49a617c20d0bbd)) (q (w 0x2432622c003000a 0x1d82623c8450636 0x151c2ab4c49840a 0x31361d88ba09897) (w 0x2dca627c5b70ec1 0x1f622b2c02b0aca 0x1fe2628c851080e 0x7d2629c7c3080e))) (q (q (w 0x16940308c55841a 0x316621b84dc98af 0x315611c8aeb18a9 0x21ba62dc3450bc1) (w 0x25a262ec85106aa 0xae262fc1970316 0x2f3e0028021179e 0x1a7262dcc5b0b25)) (q (w 0xe6c2714c6180c2 0x319627c867c98c7 0x14ea633c54710e9 0xd1c1a4845b0866) (w 0x31ae04083f698d3 0x16a42d3806103dd 0x31be370818498db 0x31c63e78409108d)))) (q (q (q (w 0x22639c2850571 0xfd41d983b11752 0x31d604180089753 0x2ea65d48c77810a) (w 0x178a63cc0851175 0x21ca63dc5a917aa 0x1a7263ec8690ade 0x2e821dac003076a)) (q (w 0x186c42e4c7f8766 0x320e0f082389903 0x19ea642c3cb0ea5 0x10740b14c87926e) (w 0xf6c03641638842 0x322e04080a09913 0xbfa646c18b0571 0x67c15c4c8f817a))) (q (q (w 0x19f2648c005017a 0x18cc5794c938baa 0x9f40ba46338baa 0x325e30d8878992b) (w 0x277604289dd07f1 0x2bea64cc5471485 0x15bc32845398a72 0x48c5fa82fe9937)) (q (w 0x2cae0428b2a97eb 0x152a64ec1e917dd 0x4842704c9f8332 0x1a7c35f80e29943) (w 0x328e31e835a8d7f 0x329664a83210601 0x229648b88a51285 0x902652cca50609))))) (q (q (q (q (w 0x1f40044ca780fa 0x32ae61180089953 0x18d2656cbf712f5 0x2cc66068bf31662) (w 0x2fca657cc0d0542 0x16a2658cb310426 0x31ba659cc7b0426 0x316c4c24c6f8da6)) (q (w 0x32d613e8b3098b7 0x1eae34387ab1319 0x26364af856f0aad 0x203a65bc12314fd) (w 0x14dc32f4cb986aa 0xc7c17f42a5854a 0x32ee4e186528a6f 0x2dda4fdc9fb0cf5))) (q (q (w 0x1bb44714cbd83be 0x74c01746ed83a6 0x32fe213834a805f 0xaba660c5070a7d) (w 0x151c0bf858301fe 0x113c54040ff84ee 0xdf40d68581077e 0x156c2d186170c26)) (q (w 0x74c07f82270aae 0x1abc45a89210a8e 0xabc37d839f0dfe 0x22a207fc17f04ee) (w 0x1a4445546ff8d22 0x8c0fa823c9503 0x24241f14cc38006 0x2eec36d49098452)))) (q (q (q (w 0x331621086049777 0x2e92663c6890d09 0x2e9611582270092 0xad2664c24b0679) (w 0x1340ed427584ea 0x178a0edc2eb05da 0xa440b643db87b6 0x3a41704291834e)) (q (w 0x1d5431689569997 0x20bc0bf88688eab 0x21da666c22b11c6 0x160a667c6970d26) (w 0x6fc1344cd18b6a 0x2972134c0a3013e 0x118c2684a5d8586 0x86410980a299a7))) (q (q (w 0x335e0cc856a99ab 0x19b20c6c18d047d 0x80c3344cd98d1a 0x3376273872499b7) (w 0x2d3252dc31514b5 0x85c5f74cdf83d2 0x338e27587a499c3 0x5d2672c04903b9)) (q (w 0x33a612c8ce784ba 0x33ae27584e70e51 0x8aa676c3b70b61 0x288a672c22719ca) (w 0x13ac66e4a23894e 0x33be2bc872899bb 0x89c114800f0311 0x33c613f82fe8313)))))) (q (q (q (q (q (w 0x22679c013030d 0x19243344cf58232 0x19409b4cf78be2 0x194433285f099f3) (w 0x1a9436f818899f7 0xc8c18f81748313 0x33fe03f897499fb 0x249a5dec1c91779)) (q (w 0x1abc2cf4d018102 0x34161d88b609a07 0x214683c195047d 0x342e1d88a349a13) (w 0x2ef61828bbd09c1 0x343603d83b307e9 0x170a687c3b1146d 0xbbc36d45c38daa))) (q (q (w 0x172c1d585ac85df 0x344e0a1833c9a23 0x150a68ac3b1124d 0x10444754d17883e) (w 0x2bfe1a48afe9a33 0x301a68dc4111415 0x32c07c4d1d8b0e 0x348655189369a3f)) (q (w 0x8e25b9c02316e5 0x282a691c1c902ee 0x1ae429d4d2587aa 0x113e22786289a4f) (w 0xaba314c6df0d49 0x13e400c4d2982ee 0x34b62c58c049a57 0x34be56484c10a7d)))) (q (q (q (w 0x14fc2a084c30849 0x34ce13b8a2a9a63 0x150a69ac24b1521 0xdf42c04d3782be) (w 0xd2a69cc5570ab6 0x34ee301896d07b2 0xaba69ec4f50e15 0x1b0a162c2c502f2)) (q (w 0x26c448146c383a6 0x35064d885429a7f 0x350e284850d0d72 0x15042a1850d1361) (w 0x184c22786168a1b 0x1c843ca8549089f 0x184a390c6a50d5a 0x1d640b685490c3e))) (q (q (w 0x1d660e582268a93 0x297a6a2c5c90c05 0x118469d4d47885e 0x352e248853a9a93) (w 0x150429f8d251539 0x10743024d2589f2 0x132c0ad853e9a9b 0x13e429f4d4f8a1e)) (q (w 0x354e46088809aa3 0x16c4382805d1741 0x337666e8b489aab 0x12b636c87470959) (w 0x180c30285d7155d 0x6a621381a88baf 0x10041f045d78bae 0x1cd439483a506a2))))) (q (q (q (q (w 0xe9603380a286a3 0x8e236cc5050cf9 0x62c3a3caeb03ea 0x355e5518c28955f) (w 0x226acc4e513ed 0x1efc46d4d5b81ce 0x2a6654c85c69abb 0xefc2e34d5f859a)) (q (w 0x161421686049ac3 0x35961cd83f29ac7 0x23226b3c4271515 0x3f42d148c98ade) (w 0x34e26b4c547144e 0x297a6b5c6ad0ece 0x34ec2a14a5f89f6 0x14ea69dc5411496))) (q (q (w 0x163c1a54d6d9416 0x15bc3bd8c329adf 0x11744fe477b8d26 0x1c6c44a8a109ae3) (w 0x35ce2ce87710eda 0x34c26bac9b10a7d 0x2b5c3284d3182be 0x1424385850c95af)) (q (w 0x35de1698c408a13 0x1fd2403c61b100d 0x77c4c24d798586 0x273e12489ce9af7) (w 0x3292560c1e71581 0x101c4274ca58242 0x35f6296852f0932 0xcba6bfc5871989)))) (q (q (q (w 0x360617f83050412 0x20226c1c085047d 0x5dc1118d85847e 0xcfa6c3c24300de) (w 0xd542914d8984a6 0x36360618b909b17 0x30e26c7c1e9194d 0x90261cc217041e)) (q (w 0x12643eb4d91810a 0x2c9a6becd7d0a5a 0x2c9a6c9c80518a6 0x364c277887b18a2) (w 0x10143ea4b279afa 0x1eca3b5c76b0f9a 0x228c17147cd8486 0x1634132860485c7))) (q (q (w 0x96411e47d58842 0x1f7a6bec1df04b3 0x1f72096c9c3025a 0x62c11f4d9381ba) (w 0x92c3d94d9584ba 0x24ce0bf89329b2f 0x36660bf8355116d 0x324a6cdc4051155)) (q (w 0xb0c3e44d9d8646 0xb0c5394d9f8fae 0x36862c7860494e7 0x2aae03085a51555) (w 0x36251ec24b1479 0xa0a6d1c0b708d2 0xc6c43c4da582e6 0x13a43944da79006)))))))) (q (q (q (q (q (q (q (w 0x29cc40d4da989da 0x1a644294a739016 0x36b618389469b57 0x212a649c3291925) (w 0xe926d7c84d1a8a 0x19c09e43a584c6 0xcec46d8da69b63 0x36ce52d8cea9b4f)) (q (w 0x4e26d8c3291b61 0x36de27f8db581a6 0x21ca6dcc0d10209 0xb5c31b48239046) (w 0x1bc6378822c8c6f 0x35fa6ddc0d10211 0xa1c5a44d7f84ca 0x36fe1e385f49b7b))) (q (q (w 0x1f0a6cbc6971b2d 0x2a1a0aac14d02aa 0x1952543c81502fe 0x195634c82c30932) (w 0x5d246bc8d70b41 0x4e26e0c321063a 0x35e44024dc3898a 0x147e28f88269af3)) (q (w 0x209e34c814d14c9 0x299630082171309 0x85619682150271 0x1afa6e2c06f07e5) (w 0x1afe241847f015e 0x29426e3c54b0e09 0x81c0ba4a518ba6 0x372e0bf8c4a9b93)))) (q (q (q (w 0x21c26e6c499114d 0x1bba6e7c84103a6 0x1f72377c1c90b66 0x12a44274dd182a6) (w 0x12a43e047e38fc6 0x14bc3f184070fae 0x2e406b47c18a5a 0x1fc4254887a909f)) (q (w 0x375627788049ba7 0x375e3f8849b10b9 0x180a6eacdd510f5 0x1014446416382c6) (w 0x1474296852f0fc6 0x216c640866a8fc7 0xec4580485b90ba 0x37662e48c6c911b))) (q (q (w 0x2cea382c7050769 0x141411982ff14ee 0xe6c26e4a778242 0x376e4fa88789677) (w 0x377642281d310e9 0x26926edcddb10ed 0x377e2b789a59146 0x35c21b4c3691185)) (q (w 0x19ec33e86350bb2 0x35c62c389848bb3 0x16b26dfcdbf0be5 0x231c5ee4de18b66) (w 0x325c5e848c7849a 0x259415c4bd190e2 0xe4c1cb8a170216 0x29543ab83470712))))) (q (q (q (q (w 0x285e207894292cb 0xec432183b51601 0x151c2994b018c82 0x378e2778a9e8a67) (w 0xd241d58a7b1101 0x31442778c529bcb 0x314e4fb88ab18a3 0x126e3ed849b0ff5)) (q (w 0x17742ed83d519a9 0x322610c8c888bbb 0x368a10cc21907b5 0x8c5e742a7854e) (w 0x2f3e05f8c8e87b7 0x288a46dc69711b5 0x1a3c6194a238a2e 0x18ce0b986329867))) (q (q (w 0x3242634c45918d1 0xd1c6964c8f8186 0x146628c8d989923 0xc0253bc32514ed) (w 0x14545934cd589ae 0x2c9e3438dbe8a2b 0x28f2511c6911445 0x1a4c4e74a3d8d2e)) (q (w 0x29763498a5c939f 0x175a442c6891109 0x2ab46f245d784c6 0xd4628b83509a5b) (w 0x145e43b8bd110d5 0x112422d834915a5 0x325c4ea445b9312 0x27563f6887710b2)))) (q (q (q (w 0x310a569c61d0ec1 0x2f4649b867b165a 0xae2621c6191819 0x81c0f94d9982ee) (w 0x36fe2da88609b47 0x1e926f2c1fd05d5 0x16ec2de843904e2 0x151c2c18ae30c26)) (q (w 0x1e3434286af0c36 0x32e440a42718f72 0x14ec5838a088b07 0x13e44f989d90c6a) (w 0x150c52584d08c6b 0x1c7e38f84331413 0x2b2265ccd530a81 0x14fa6a9c53f0986))) (q (q (w 0x31ea6f3c4f9153a 0x13e42a04de9842e 0x30cc3ce88a09bd7 0x37b614080088f3b) (w 0x20e641c84991075 0x25a26f7c7970ca1 0x13bc4034c5b98b6 0x204a403c66d0cd2)) (q (w 0x28a43fb415582aa 0x21726f8c8451076 0x14fa6f9c8670932 0x263440a4df589f6) (w 0x1ccc1d1498d9032 0x300c3fe46d58daa 0x16ac11883f48e67 0x1e5e2e087969807)))))) (q (q (q (q (q (w 0x2cee08884371675 0x1f126fbc1111705 0x5163ee87f3028a 0x21dc42c849910c5) (w 0x19f42d9879c9bf3 0x20e44214dfb8c32 0x37fe0ef81749bfb 0x89a700c3071b2d)) (q (w 0x328c45c4e038496 0x38165bd8819102a 0x1264703c6431021 0x382e46488149c13) (w 0x2456181e31661 0xc0417f828104fa 0x16cc33f4e0d864a 0x18642728307186a))) (q (q (w 0x22e44fb87b30efa 0x357233fc24b1146 0x202433f87e9059e 0x24741a54d5d9c0a) (w 0x12a44894e0f86ba 0x37441548d5d0932 0x7b40f18cb49227 0x3804702830105fe)) (q (w 0x37b417f4cb59012 0x380609180089abb 0x1c4415c889d1791 0x7240ba833d05ae) (w 0xc1429b83070646 0x356c00482811aba 0x20241258e05196a 0x494700489d9226)))) (q (q (q (w 0x1fca44ec89d1227 0x22740a68e051c1a 0x32d608e87f29793 0x2f2465a8cf50fe5) (w 0x227640c889d029a 0x31225e4c95b1b2d 0x30d420582cd0592 0x1c443be88e511b6)) (q (w 0x30d612588a31b2e 0x9a401d85131b61 0x382433f4269813e 0x256c4f7467f9012) (w 0x2052624c4e50a0a 0xd2a33fce050cfe 0x106c20a85131b6a 0x9a6032807b04d2))) (q (q (w 0x9a440784051c15 0x5346e8857f0fe6 0x147433f81430496 0x22e2134c8091c0a) (w 0x103461a84a10c3a 0x41233fc24b1192 0x202261ac0cb02b2 0x5643f44cb58cfe)) (q (w 0x22c446d813b059e 0x2a04388830712b6 0x137c05d88a31b2e 0x24704824b1892) (w 0x9a444e8e05196a 0xc9c0ba495b9012 0x144c6d8813b1893 0x32c65ac0390076))))) (q (q (q (q (w 0x15fc3f980e7186a 0x269415d80091ba2 0x14a42b781430a3a 0x256c0a688151192) (w 0x202470282690496 0x19fc08f8bc884d3 0x14a6404889d04d2 0x19fc004811b1791)) (q (w 0x14a4404889d04d2 0x53408f87f28a53 0x227613485290cff 0x2274004811b0fe5) (w 0x20641348529029a 0x1ecc1028c3284d3 0x115c3948b190d5a 0x377c45c82cd0592))) (q (q (w 0x33b2294c8a30efa 0x103429441eb83d6 0x382454089f70816 0xaec6464529902a) (w 0xc1c191833b02ea 0xa046ae8d5b0a6e 0x4da44ec0090fca 0xa04182495b82b2)) (q (w 0x356406a4bc983d2 0xaec5244c8d8182 0x12641408c8d0572 0x32360a687f29493) (w 0x32341928ac10011 0x50c67c8c8c9ab3 0x33e614282970532 0xd544c68705101d)))) (q (q (q (w 0x152c15c81770ab2 0x36d628284de8ab3 0x156406d8481086e 0x323428e857f19f2) (w 0x1ef43a188110932 0xaec2b787b90ebe 0x190c40884991bbe 0x156600488151ab2)) (q (w 0x30d267cc3251ab9 0x12646ef82bb196a 0x15fc32180cb1022 0x37440738c8d0a3a) (w 0x38142ac88150286 0x3232134c52904d2 0x1744624455999ea 0x144c492867b131a))) (q (q (w 0xe401d8177099e 0x190c61a82b90212 0x377c45c82bb0c32 0x37440a187b90ebe) (w 0x2054646851d0afe 0x30c05e80b71c12 0x3814134867f0012 0x5d2134c8190a52)) (q (w 0x9a440d45298316 0x19fe1d8869c84d3 0x225a8c07916a1 0x1efc44e4c499792) (w 0x36223dfc4990952 0x294c1a54cb5859a 0x278c50288f499eb 0x2a0444a84e507f6))))))) (q (q (q (q (q (q (w 0x18ca502c7b913ee 0x35666ec89d30412 0x362612f818b0471 0x2b66451871115b1) (w 0x38164e982091bb1 0x382e0308007148d 0x291a5a1cb431ab9 0x2f246248e0d876e)) (q (w 0x1ee43c689b49793 0x384e62e847e9c23 0x9b47088e1590ba 0x1d0c1d98061060a) (w 0x10dc3dd80090f7a 0x27dc27284df09c2 0x1843e6823c9c23 0x1f360038a4700b6))) (q (q (w 0x186c3278acd0cd1 0x1e643d48243159b 0x22ac45187b307f6 0x385e5a1830704d2) (w 0x151c27280fd1779 0x21d44fb8a270502 0x1f3470b800910de 0x2ef67088b43060e)) (q (w 0x382e6ae8e0b0601 0x1802706c0071c19 0xae40cf81bb144a 0x137c27080c10b4a) (w 0x24ac55a82bb09ca 0x2414083050c36 0x10dc1d88e12833f 0x13943a184df09c2)))) (q (q (q (w 0x67c42e89f70f7a 0x2f2470583071c1a 0x67e3218269177a 0xc1c3358cdd0f65) (w 0x37cc7058c811306 0x1c4425384990a3a 0x202432188a30f52 0x29b4571492b833e)) (q (w 0x215c3d5854709ca 0x190c6f988551902 0x14744958b43060e 0x33b20cfc19f0932) (w 0x67c4958c4903d2 0xd446d7419f8a96 0x205430b85470d5a 0xecc030830504da))) (q (q (w 0x11242258907008a 0x2b4c30a4351886e 0xd44220834b06ee 0x9b43d98243048a) (w 0x1841808305060e 0x1eec16482cd0012 0x13845968ad9086e 0xf0c1fd878d09be)) (q (w 0x22ac3de87b909ca 0x67c40485e513ee 0x67c1348a0504d2 0xfec6a2885686a3) (w 0x36a421f88a90a8e 0xb245a286ad0e7a 0x1c443c6833b0c96 0x1ee41218245048e))))) (q (q (q (q (w 0x1fec18387b31146 0x12647058a7710aa 0x202432184a70942 0xd46134819f06a2) (w 0x90c1bbc6751a41 0x10fe18384e513de 0x15b40dd8a490011 0xb3c3028175113a)) (q (w 0x2b641fd87110486 0xc7c45588a30f66 0x10fc32183070f9a 0x67c1a88bff1686) (w 0x190c3e687bf04d2 0x67c1a88b43060e 0xd461a38752833f 0x296c3568cdb0f65))) (q (q (w 0xb34327838119d6 0x27d43cc87a90592 0x186c45189f71156 0x73c6af833a887f) (w 0x168c2ce861f05d2 0x10dc1cd8ae30c2e 0x13941e184df09c2 0x151c388878d01fa)) (q (w 0x1ee451389f71156 0x21bc42288751146 0x385239ec5e5087e 0xedc1d88009088e) (w 0x139426f84e1086e 0x10fc3de89f70e86 0x3824134819f0e7a 0x10fe14d8b5a833f)))) (q (q (q (w 0x205a39ec327027d 0x139440a85338a66 0x28144fb878d01fa 0x204424c87b9144e) (w 0x67e134819f0c86 0xe2e1c3838b0215 0xf62c7803d0731 0x20023dfc52107e1)) (q (w 0xbbc0e98ddd1452 0x1f3628e8df112a2 0x22ac62983fb1431 0x47c3e6880916a2) (w 0x20723e6c11100ba 0x25443d98243159a 0x22ac3cc87a907f6 0x46c28e88a31be2))) (q (q (w 0x382448987cd0012 0x38023e6c19f04d2 0x1f342a5819f0dd6 0x170c403881c913b) (w 0xcec0fc8289059a 0x254417787b31456 0x37c438887a90786 0x147445189f71156)) (q (w 0x444004811b0b2e 0x2274704854b0dd6 0x67c13485e50f9a 0x1f36489819e8513) (w 0xcac3928dbd0f65 0x19ec1bc85d5060e 0x52c225847f0cee 0x47c26d8881086e)))))) (q (q (q (q (q (w 0x1394408800900be 0x22ac1e187bd0e86 0x2d5462a437993ee 0xc1c3d982430c0a) (w 0xd1c22e899d0cf6 0x20245d48ad513fa 0x13941fd8b2d06f2 0x9a40cf89f71156)) (q (w 0x18121bcc7cd0512 0x323c15c81bb144a 0xaec061c0bd0186 0x80c54c41bb95b2) (w 0x205c3f9859d104e 0xb34406881512be 0x36240ba828715b2 0xe6c0dd8bff03ea))) (q (q (w 0x3f41fd83c316c2 0x27dc51388ab09ca 0x17941bc80070236 0xa241348661033e) (w 0x15c34e41bb8f9a 0x190c0dd437980be 0x46c19541bb9c12 0x135c0048a950cfa)) (q (w 0x356437585a71726 0xa243e681bb0b92 0x67e0cf82690a96 0x6ee14087bb0191) (w 0x1562144c35b15c5 0xfc22accc8d023a 0xd5440784210766 0x182432947cd869a)))) (q (q (q (w 0x604115855b066e 0x120c23f86bf001a 0x381c02284990f9a 0x1e643a0875f0dea) (w 0x2445187b90db6 0x14742bf82690552 0x202440a8dd101f6 0x25b431b4045833e)) (q (w 0x11146e08a9b0696 0x35740648d2d063a 0xa0432181bb19f2 0x152c28e857f0286) (w 0x374406580e7000e 0x7dc6364181991a 0x139c27585b30eee 0x9c43d58669102e))) (q (q (w 0x2074327830f0aea 0x1ea43cc85e506b6 0x126440688091146 0x14146ac85328377) (w 0x9c40dd8e0684e3 0x1ee4513878d01fa 0x9a42a580450302 0x243c0cf8815191a)) (q (w 0xa22022c19f191a 0x33e4064843712be 0x39c40a8c490502 0x32346e880090196) (w 0x28c01d8cbe8303 0x19403c80531b6e 0x6040ddc26116a2 0x374428e857f191a))))) (q (q (q (q (w 0x9a40cf8143008a 0x20421083f68303 0x19a40fe8ce284e3 0x2f9c16484390f56) (w 0x37343278615061e 0x1ea43cc835b103a 0x381c3dc878d1146 0x39c064826d1b6a)) (q (w 0x6ec004880d0196 0x14742bf8c8d0286 0x60413480451ba2 0x203a0c0c19f102a) (w 0x11fc1a6835504e2 0x60421b84471022 0x6ec00487b90e82 0x15fc64688150286))) (q (q (w 0x9a40228dd10a3a 0x32344878e09033e 0xaec6cc4045833e 0x67e2108d0c8303) (w 0x26c2138c81f0031 0x16d44c04289874e 0x1122273c68319a2 0xa7415c453398d2)) (q (w 0x56c41087dc8ab7 0x23b2304c0190286 0x1f7424885b3059e 0x37ec33d46bf9bce) (w 0x201e4ed84de8f9b 0x23dc18687131a25 0x1a0c62287f3170a 0x1f32413c80d0032)))) (q (q (q (w 0x379c24885df042e 0x34ac4138609103e 0x92c2b784e7103a 0x6457f881b1032) (w 0x205c2a3880d124e 0x282c50887dc8c13 0x50c38d88950922 0x292c3b8876d110e)) (q (w 0x1d4c67a85a31a56 0x28dc20e81b30736 0x20540e985470c12 0x2c0440b8811101a) (w 0x19044f3863d1036 0x2024493801915fe 0x28dc1cd87628ee3 0x74c2a386090492))) (q (q (w 0x204440688150f8a 0x1bc03f888d102e 0xc00c88090ee2 0x19044f389270c7a) (w 0x207c09789f28c13 0x311457a8afd160e 0x195c6268a370d72 0x65404289bd0762)) (q (w 0xc00c89e70c12 0x11d41654609924e 0xc8c3e642cb88de 0x1d8e165879c88df) (w 0x11d43e647718b6a 0x1d6c19e8a43060e 0x1d2c3c3877d0e36 0x57c505853b07f6)))))))))) (q (q (w 0x1a0c0a188210fba 0x11bc2ef44758032 0x11d440f8de70922 0x206c49380191a56) (w 0x257c40488190496 0x328c3b8881c88df 0x92c2b7895f08de 0x18f440d8819102a)) (q (w 0x190468c88170c12 0x20444048019124e 0x1dc62d98d728e97 0x282c54e81430fba) (w 0x34ac44385410922 0xe6c20e863d1036 0x1e7600c8927146e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(12,1835103),(13,788221204657979531),(23,32644945066126123295170586),(30,4888595568657767060404891605606545),(34,614087779472288341232139903070),(41,6494024117452704669832),(90,139104932995244),(97,4888630229769055693131983080284294),(106,120960373448851),(122,117659959230615),(123,12322934001327489499150),(126,3416427),(127,297139463299507610567496359983),(149,386576056749472643801173466243810168381466),(150,136351656902713),(153,121508719665298),(162,85772108693537),(165,134704537428114),(170,123155772473377),(177,72846488427326089379152024),(182,222104838832168),(192,824256598410469415),(196,6125540256393235927987932551790632),(198,792729753027199111),(205,100067437764751),(206,139104060407989),(207,132505043869835),(212,132505379938449),(217,1085481323139809415),(221,596739995343826685928989139083),(235,13355924648406880313355),(236,17531343052985563827470346),(237,777516413555760094553181634604),(245,129207784300683),(256,1058448728716075162),(266,5111711970866114490478215791067284),(268,138554573168781),(281,120960373448861),(282,6899884020519520125071),(300,788225053955334286),(308,614090803521052000414520320094),(312,118761148645471),(314,11437247068317056942099),(324,1121520016837697739),(325,1085491220020134100),(327,316950433158366410535554383914),(328,1819518574713471015),(338,75264192573692292235722913),(339,134700644655253),(342,1378133375638200343),(354,11437526291494759424041),(357,35062686155516221718208599),(360,36269877760486248263516184),(368,968358042658816138),(369,4722789852024097996817),(375,4722789854223926640666),(381,6936818044362321772691),(417,1139544862318485692),(423,297137346941367964621597106216),(424,623996742093032377856932053195),(425,4612194984016132948048),(429,16913465461),(436,8523373161384681005198),(442,1035947225669755014),(443,1139543211708489904),(444,8486466158036507517062),(453,7416487435122425118868),(463,3416435),(466,72845455256526777952116878),(474,8671005660219421343883),(483,37783396483989687744757812),(486,121510599155912),(488,111611974123661),(489,114912522731674),(493,6973707030560253272199),(530,123709286916241),(543,139102986346675),(551,112443752373287389384572978),(552,8634044613675988443274),(554,37783101309046964621672465),(557,8634040110076361064586),(562,1441220604195110944),(567,344406966260216782916840043689340306186327),(570,2821343749995857683691773106209280897881661488),(571,36574286115857430265389106),(574,1761382),(589,7895909108658951888924),(593,1761334),(598,36271058496239748084465688),(600,136903762043084),(605,136903761952921),(610,14832836817),(614,101716906614956),(627,2535581007247940337799189867397167),(643,139103322218696),(644,9187564039927443488925),(646,1121520016233332893),(649,139103053611165),(650,58491143595836943550005854831098126368),(651,916151800548483178192161341490),(652,38689574294818503111663663),(653,1824010632019230798),(655,1117005969499996217),(656,132505379938511),(657,13208332681418425950255),(660,824257699600760999),(665,72543851175597252340236432),(667,1139513522210095258),(668,69521536640073127620591777),(676,1000367381845491118793814278184),(684,842258351462817825),(685,6973693518111768363158),(689,8892380109248801398926),(690,128106460790951),(699,13208413748962376736809),(703,15033565217),(705,126457662332999),(716,20106865613482366968483541180318138385),(725,1062978720112394410),(727,1062978719843696715),(736,37783101318056363772248104),(737,33853944816841031007174696),(747,1121528812594897041),(748,626472621913285657784195907757),(750,76171182140358783877128334),(772,963872587120697439),(784,1441249196128010272),(788,162181455118376),(793,1139547061341356205),(794,626472622134714151108481548432),(795,65288746528717261354746001),(810,13872496536165609562167),(811,129206576603278),(831,8671005660219421343878),(834,28455207006),(845,213856219643910),(846,8486466158039661658246),(847,216055242899462),(848,1013423729169260689),(849,218254266155014),(850,213308745809960),(851,1117021357562339383),(852,222652312666118),(853,224851335921670),(854,224853617901608),(855,3481963),(856,129206576603334),(857,309517654766519300482801418300),(858,138555109933185),(859,3547451),(860,123709286916303),(861,3514641),(862,3186967),(863,344406965955938532578311992478110912938032),(865,38689574254271261716135983),(868,3318043),(869,3514653),(872,3350817),(873,216057524879400),(874,23576857725383035066843146),(875,220455571390504),(876,139104060145821),(877,28992077918),(878,229255959691314),(879,3186983),(882,164380478373928),(883,32038452888361113923944458),(885,129207784136843),(886,32644945066125572801159182),(887,586835264922934209310628372494),(888,4722789847075960176654),(889,7674777888649368436870),(890,3547439),(891,3186995),(892,1914056233065988110),(894,3099395317538511470598),(895,4464548966684787605536),(896,3547447),(897,1085497268072218825),(898,8671005666816961405067),(899,3416379),(900,3039547),(901,132506252378321),(902,37783396402912796736946231),(903,136355079839911),(908,2892097),(909,3547457),(910,4722789852024635015190),(911,5030631860934444735308793803636880),(912,7504798598752546588746912274677800),(913,218258695880776),(914,222656742391880),(915,136355885244595),(916,224306009833544),(917,16643465271),(918,1139531663749259406),(919,38687840053155602192662542),(920,6774587279320842596496235353931846),(921,9150593952648576835612),(923,3023183),(924,3481935),(925,120960373612683),(926,76472675473255582055694476),(927,3383639),(928,3449175),(929,3514711),(931,8633913992795529773222),(932,1441220604195176496),(933,72544183216975183801802847),(935,2596457950850820294415753547317280),(936,3514721),(937,623996742093032377856596467912),(938,134705208270977),(939,623996742093032377856596476104),(940,11142099159290017587238),(941,3383655),(943,3449191),(944,3099395317540793450536),(945,20106926475567969884451488758460244016),(946,436900844592824345),(948,842269349196808334),(949,1080977169931051089),(951,96218677321870),(952,40047800819116286413923833000874999833),(955,33853944816845430664527916),(957,931042135182645058132356423741),(961,1116992771535577142),(962,11806492700365767835677),(964,1860050424959918162),(965,123709890896079),(966,3449203),(971,4237642504136466491769222900821201007961079848),(974,5132046381507866615748846322204767),(975,1040449725315760270),(978,36573880323514957748928556),(979,1053937981860438171),(981,563016480183779388),(982,4722929496601989464156),(985,576512433376854048),(986,3383667),(987,15200693646216236204092),(988,28186771550),(989,1053958323832209555),(990,28723642462),(991,1085484072322023622),(992,58491062362195244701993486051009331232),(995,131953073455153),(1002,1121528812259319953),(1009,58491062446391488167112047417361137696),(1027,990911229395681426),(1039,123709555335328),(1041,9150639005139001606187),(1044,9150593984536427307062),(1052,8265105217604838694970),(1063,954862089062776981),(1069,940910601334073631816454684732),(1086,118211057508499),(1087,12322934001327489499206),(1088,120960642089162),(1089,113813011112078),(1090,4612194984015461744688),(1091,1085491220020134095),(1092,9150621011627119288416),(1093,1139543211977146575),(1094,8670987641971212140682),(1095,783720353071489158),(1096,1058459725644046478),(1097,1715941830530826272),(1098,3449209),(1099,3088705),(1100,11806425166162566578193),(1101,119311441690777),(1103,129206710821018),(1104,13872496542763753201752),(1105,27717009502),(1106,37783101309053563100954672),(1107,4722911482202540408888),(1108,4722803383716721328160),(1109,4722803383716452892704),(1110,36574286196931022469922886),(1111,3383611),(1112,8855473062466563088465),(1113,131951059804241),(1114,3481959),(1115,4722848424660931493926),(1116,4464634545523806421080),(1117,936862532081139847),(1118,129207381934287),(1119,1058449279075893423),(1120,119311240405195),(1121,977397681265098894),(1122,139104597278781),(1123,38689795660254835544285201),(1124,38690090848697360352673840),(1125,116562259992721),(1126,7416487435123968778406),(1127,61147003124512628533347499552801423432),(1128,37480722275684918531293224),(1129,1058448728514674830),(1130,11142297321521979711530),(1131,109414723493153455064571978),(1132,113643491624267574021652505),(1133,1441214006924009504),(1134,1080949679992578107),(1135,114363101986887),(1136,129204092354606),(1137,11142315338119512449038),(1138,1020099166546597750554042433568),(1139,1396182408629731366),(1140,11843386218203490943024),(1141,1035945575999725773),(1143,72846340956976084891861126),(1144,131951059410991),(1145,2629947),(1146,1139543212648366288),(1148,1139543212648317130),(1149,309517654397566396361548759069),(1150,1085491219751624864),(1151,1139513522008596634),(1152,55314591967526261657600136),(1153,1085491219751575712),(1154,1835137),(1155,3514703),(1156,232756908816962640674497576974),(1157,3449143),(1158,4612208486565724749856),(1159,10537361542),(1160,123157785616442),(1162,123709823721632),(1163,14020088508102268911676),(1164,1139534415280070816),(1165,1139534414675706009),(1166,139102114128026),(1167,1117024664621293736),(1168,3481903),(1169,1013429227600077003),(1170,139104060383445),(1171,14362984543),(1172,3383607),(1174,28714017582901922745229334),(1175,28714054498908068703895574),(1176,963870386218524806),(1177,38689426680315922522431502),(1178,1117015863091470423),(1179,16980353224),(1180,2892119),(1181,3416445),(1182,1117015865104793657),(1183,1117015867252736089),(1184,120960171851915),(1185,13577366650333239574576),(1186,123709890961608),(1187,1414163272303042586),(1188,139103322128538),(1189,3383631),(1190,83571004678233),(1191,2031745),(1192,138548934582331),(1193,1121528814004609245),(1194,136355549806721),(1195,16644833409),(1196,563001633689305117),(1197,56825306493165181198278796),(1198,13208413754460270542886),(1199,15704318051),(1200,1053965465020031072),(1201,1414162722278686746),(1202,1544941102841195610533450616921110419931650754776304631952),(1203,7563885732483294199948),(1204,9150670557827942449320),(1205,134702658117778),(1206,132505715417264),(1207,3481969),(1208,3383659),(1209,37783396483988588098945098),(1210,1040445877024571527),(1211,972895727079022663),(1212,596758434119240261596547211430),(1213,846779546498138282),(1214,129207717478605),(1215,2596428236058895349062786290679850),(1217,1441220608355901472),(1218,9298244509318241452204),(1219,76171219020309195453202601),(1220,1053957775351300234),(1221,121510599164104),(1222,13208949749344904355878),(1223,7626800096939074717809861051875424),(1224,64987400504012844940984455),(1225,37783396402912796736938009),(1226,255044362147287244147764895758),(1227,936862535503896711),(1228,968388282987135177),(1229,1080963428250878096),(1230,9150670557827942711496),(1231,1715930838837510218),(1232,65289669010057027776749704),(1233,13688060625574446301264),(1234,4722911475605470642232),(1235,102816753819802),(1236,14056995511447220715608),(1237,1855553419247812640),(1238,123709622509772),(1239,38690238179429729010188314),(1240,136904298930380),(1241,8633918497494601515146),(1242,1666400589724663858),(1243,120960843423946),(1244,1918659564040838266886),(1245,32340684347767820887670790),(1246,8633913992245169733770),(1247,1396148323836420118),(1248,1445687919737495574),(1249,136349642858551),(1250,4611951757196500664346),(1251,113813212414094),(1252,93469629595694),(1253,13356523642002942476362),(1254,123709890961623),(1255,11806461172968749006865),(1256,15101305032),(1257,1139543212648317098),(1258,7626810007715084128178996790558776),(1259,113643749973274491781316633),(1260,136355885293748),(1262,932356185352691847),(1263,1058448728581857422),(1264,96723400612533925627494432),(1265,1139544862318485724),(1266,2040035),(1267,1859767),(1268,1855553418979311648),(1269,139102315430088),(1270,28714165183879959550361622),(1272,139103993176218),(1273,139104597319868),(1274,563016480183746616),(1275,4722803383716721393696),(1276,1859799),(1277,139104597278893),(1278,1053963273178300620),(1279,1441220603993653277),(1280,8855450584058294812829),(1281,1135037413930541228),(1283,13356005721448725102666),(1284,74961702814824861019668632),(1285,123709622419609),(1286,132502963167313),(1287,132505110650929),(1288,931027632500442595834974175257),(1289,9298244509318241820880),(1290,134702725243050),(1291,111225787599529899735777297),(1292,114363102093451),(1293,139103993348301),(1294,102815746965565),(1295,13577312604388730871887),(1296,61057026490673648194666635),(1297,12987052816778052313120),(1299,27918336094),(1300,38690238350587407785787421),(1301,4722789854223926706202),(1302,4722789853673566847002),(1303,1950127361886519325),(1304,13577744960948678787176),(1305,53332488683545),(1306,114363102478471),(1307,1085491219147604103),(1308,123709823778849),(1309,8486466158589753508040),(1310,13577312604388260962351),(1311,1121520017039089872),(1312,130307229155533),(1313,13208413754460270772294),(1314,37783212016548400826384464),(1315,7896116293487090090123),(1318,1058469621786099919),(1319,100949475365906288218857546),(1320,9335174030110903369933),(1321,76473708761179823231574216),(1322,9298244509318241714380),(1323,9335151511563212128465),(1324,9335151511563212128460),(1325,224858516987944),(1326,544987235649716256),(1327,123709018054801),(1328,123708816728209),(1329,1053937981860438159),(1330,9298244509318241558704),(1331,11843386222601269084216),(1332,72846488431799447536992288),(1333,264944558653512676857186967592),(1335,14764630043),(1336,120960373629133),(1337,9150404786067171934240),(1338,69521130771167260804972683),(1339,139102583742621),(1340,1139544860908806301),(1341,9298240006267967611082),(1342,9298240006267967496396),(1343,792729753094414482),(1344,4464548966684519170080),(1345,129206509420686),(1346,129207381917903),(1347,13208922725539660619823),(1348,76473745650166570851860680),(1349,1139547610761756872),(1350,14765670475),(1351,14764630091),(1352,563001634427633696),(1353,38689795660247137419395104),(1354,1139543212648267957),(1355,1139547061006074068),(1356,37480832969660159670714408),(1357,132503232192657),(1358,1139547061006074073),(1359,14020088512500718198876),(1360,132506990485703),(1361,132506990485680),(1362,9335137999114122969294),(1363,12322848430735546228806),(1364,1012735900909727103666564030482),(1365,130305953980587),(1366,132506923581645),(1367,70729023460506727251017897),(1368,1630361895557636173),(1369,198465338834984),(1371,129207381745803),(1372,103366643826845),(1373,14351810109017361276934),(1374,842273197286178962),(1375,1139543212648243401),(1376,846779546028187787),(1377,1058449279075721355),(1378,11806492736649853075488),(1379,129207717511373),(1380,1085491220020101280),(1381,76171219020326789786992841),(1383,9298244509318174744777),(1384,9335137998014946812064),(1386,8634067136076064604364),(1387,931007382402307952468476534840),(1388,626464155521392693811075285024),(1389,14832697501),(1390,1121528814205788361),(1391,1139539913106481325),(1392,1139547609687875765),(1393,576524530555273298),(1394,1612416766616059942),(1395,75263602025646816876478609),(1396,797232803033186448),(1397,96768768655499),(1398,8892393620597372199057),(1399,15906521293),(1400,53199119357155448965939336),(1401,1139544862318100653),(1402,9298240006267967553743),(1403,990911229396148426),(1404,8670960625872885375178),(1405,8486479672687237652682),(1407,123709421117645),(1409,932325396946477190),(1410,113809252556943),(1411,134705946730703),(1412,120960642048205),(1413,316949224232501754411876810784),(1414,111064097464474),(1415,1666400588180938805),(1416,9335169523212338495688),(1417,1058470171206344843),(1418,76473708738656327737770163),(1419,64383048328715367900954771),(1420,224857711607857),(1421,9298244509318241714379),(1422,76171514199766512648708300),(1423,8671005660219488985293),(1424,1139540462661107912),(1425,1139543212648243404),(1426,203421664428114),(1427,911161652310523858267926855728),(1428,7261726632733512488302100442046562),(1429,1040445326933483655),(1430,1139547061341618381),(1431,130306356682952),(1432,76473708756678421285077164),(1433,936862535436583047),(1434,136904298930378),(1435,1139547610023592096),(1436,1950089428668301334),(1437,120951849705499),(1438,1121517267387154527),(1439,76473745654662473696542925),(1440,32038674276311596202786826),(1441,6936818045462168944774),(1442,213308745850927),(1443,123709890822301),(1444,222104838873135),(1445,102816485294234),(1446,139100771664029),(1447,792729752825897095),(1449,1058449279075868826),(1451,932356186829086859),(1452,8486322025257252274310),(1454,896312544523829383),(1455,1058466873275498703),(1456,14765605011),(1457,1085463728604979342),(1458,4612231002364771237920),(1459,4612231002364771041305),(1460,14564368538),(1461,1013430876330262673),(1462,76472675500278829288685715),(1463,932341891634348177),(1464,8597119600884155211944),(1465,1049465169229701263),(1466,1040428282691272873),(1467,103366643761299),(1468,1085497266528559277),(1469,12281716825),(1470,544755278406032920444406988938),(1471,1040448076048335047),(1472,136355885244596),(1473,139102315413658),(1474,15385724089136105480290),(1475,10470006845),(1476,1896072624640639014),(1477,5111781311226121239406186403037387),(1478,1666395640378646583),(1479,1085481323207401670),(1480,134702389682322),(1482,8620303888645783627377463232553007),(1483,896344759033901351275193958474),(1484,15975389326820925243409),(1485,1135011021960085660),(1486,1135011021960126620),(1487,98416425255046),(1488,113813010727054),(1489,115154907229775632706363448),(1490,6125438744705404038538038238920710),(1491,842273197621723275),(1493,1085491218744606873),(1494,1396148323836420134),(1495,1135039063399309484),(1496,1612398074918617126),(1497,129207784562858),(1498,203423811911730),(1499,931005871208085898440947269720),(1500,1666395640982986834),(1501,4722789847626051567654),(1503,76171182131347188388020378),(1504,1085491219280551951),(1505,139101778190490),(1506,117661301424274),(1507,9298244509316563935374),(1509,9335174021313870815392),(1510,1049465171377447046),(1511,103366643605651),(1512,9335169526509195460789),(1513,1121528814205796553),(1514,129207784546474),(1515,79170139185167),(1516,113259361722383),(1517,128104850071694),(1518,111225898279992691517685777),(1519,1135030261869445181),(1520,1085496717980573866),(1521,12987016787981905813536),(1522,6774919088359350094984720541106190),(1523,563001634427650090),(1524,6936818046562150334610),(1525,56826413423925238221193362),(1526,842269349062525062),(1527,846779546095444138),(1528,846779546095444141),(1529,1139547061005811892),(1530,111063292403859),(1531,102816753819818),(1532,101716571013289),(1533,9334894774494990540970),(1534,6862977020473640075402),(1535,9335169526511208620205),(1536,1139539913509036205),(1537,584378731421040985658298343599),(1538,1085495068646342832),(1539,1139543212648366256),(1540,70728802072555694746058768),(1541,8634004066435935133834),(1542,9335151511563211866284),(1543,1139513522210095274),(1544,8634004052691838460042),(1545,1058470170803527855),(1546,1053969871657287846),(1547,128651249983597),(1548,623994626140594960057253593254),(1549,792729753027223687),(1550,6899893028269067485329),(1551,96217066512527),(1552,788223404620783751),(1553,96768768532615),(1554,1085466478122492072),(1555,132503232192687),(1556,139104060244156),(1557,120959836332171),(1558,129207381500043),(1559,1080994218401956011),(1560,9298280541963685331113),(1561,13577348635934797389872),(1562,55616380669045303061651592),(1563,65289410570967669760229521),(1564,1121528813870096557),(1565,1139547610761617589),(1566,123705796829338),(1567,1013428127618662560),(1568,65288783476248604570755208),(1569,9335133493863080362101),(1570,102265051635847),(1571,623977999130502726961712070685),(1572,71031291808897980798419078),(1573,1612347497450889254),(1574,129206509060238),(1575,279807396055062014500664606760),(1576,76169927396920719559073873),(1579,130305752514731),(1580,120959836307539),(1581,623996742093032377854448730280),(1582,9298194954321929101383),(1583,74962293209700666021634215),(1584,69521130766643865874161798),(1585,14094123083),(1586,139104060448956),(1587,1135035757280157795),(1588,8855450582408893153424),(1589,936862535235526801),(1591,16322417233370934451429382),(1592,8265069165717538734161),(1593,56221839838157080735432850),(1594,932341339932188806),(1595,113811198722191),(1596,936862533691826311),(1597,9298240006267967209642),(1598,9150639029324163661929),(1599,113809789403275),(1600,1135024761962668118),(1601,1058442681200779430),(1602,623996742093032377856395141320),(1603,139104597115068),(1604,130302598029450),(1605,62871780364736984255660168),(1606,10469777441),(1608,1121528813467541680),(1609,1139543211641249949),(1610,842273747646120104),(1611,1135039055613829232),(1612,13208413754460539248710),(1613,113643749955257346237980728),(1614,1058449279075877039),(1615,124806315171975),(1616,120959836577949),(1617,16912932981),(1618,842273747042107549),(1619,788223404419457159),(1620,788210208870621322),(1621,792729751819272330),(1622,846779546699481258),(1623,76473708756678421285118124),(1624,76473708756678421285077169),(1625,9298240006267967250602),(1626,11806492734449621663761),(1627,842269899086971035),(1628,8302025744398694383776),(1629,931005868551808799421219143735),(1630,846779546028318867),(1632,1139534415280013472),(1633,70729023428980979902242951),(1634,1085495067438088337),(1635,233104854622302),(1636,11806492730052850343968),(1637,118207768879242),(1638,747786514375139103323181146126),(1639,16644964481),(1641,9150688561780017922200),(1642,995407130697097386),(1643,8560329705973257461895),(1644,1711436585126035516),(1647,1139539910891790493),(1648,8744598960837414461610),(1650,747805852612901954708832616486),(1651,810745251451207825),(1652,98967926202513),(1653,1837537373954220104),(1655,15053088161831360036940),(1656,846779546430816403),(1657,10847144907794660253719),(1658,76473708761179823500034248),(1659,63145794043468081231188187460934246448),(1661,62481180045575623294736281731837919280),(1662,139100906021032),(1663,1040445877024596103),(1664,963866537256673375),(1665,1914089222441812010),(1666,129207381909651),(1667,824255500577259655),(1668,932345739992227975),(1669,129206576603271),(1671,1085496717913743495),(1672,132506923409578),(1674,129206979223647),(1675,1013428677307007121),(1676,1035951623716331725),(1677,1013429227197423769),(1678,9335137998015349260457),(1679,64684246671374755394920582),(1681,96768767647783),(1682,1139547060267384985),(1683,1013430876934668495),(1684,1396207697464320050),(1685,16980353119),(1686,1135036313881985229),(1687,1121528813467697312),(1688,123709823328401),(1689,4722789854223926747162),(1690,4612194976866287083552),(1691,1013428677374058641),(1692,891425031574052344718489354278),(1693,1085491219214500000),(1694,132506252452049),(1695,9187564039926302974112),(1696,1121520016233693344),(1697,9187491980133442781341),(1698,1139543212648169648),(1699,1085491220019650705),(1700,1085489020795486384),(1701,123709823778905),(1702,1085495068646301872),(1703,1139547610023174297),(1704,139103322177696),(1705,1085491220019675289),(1706,1058470171139195019),(1707,1139543212715114672),(1708,76473708761182573218447534),(1709,824242854582894726),(1712,13429788193594314154028),(1713,1085494517279621265),(1714,936862535235256395),(1715,76473745654671269252628625),(1716,4722848424660931526698),(1717,7261399777570449922909246547361830),(1718,1013430876397731993),(1719,1085495617529675945),(1720,76171219020334484220641449),(1722,1121520017038999712),(1723,65288746582760457151651976),(1724,1116992773615460380),(1725,623994626214584604382704558251),(1726,842269349196734606),(1727,1085494517682217105),(1728,9298001285247925452954),(1729,932341891634348167),(1730,96768164479022),(1731,3288653839),(1732,1085468127255675049),(1733,108202661326189092844003375),(1734,134702389682331),(1735,8670811983992216232071),(1736,932341341542989959),(1737,83568722632727),(1738,824254950418817166),(1739,508958438966288416),(1741,38689795628729638756933664),(1742,1139543211641364653),(1743,1116992772810154000),(1744,1085481872895901865),(1745,1053939631262097546),(1746,100067572031634),(1747,792357796324418884868403224608),(1748,1837521980522823709),(1749,123159664664662),(1750,1414234190803034138),(1752,76472675437228434505547921),(1753,4612122918723365871656),(1754,139102315061402),(1755,7859033637662647066764),(1756,55617266144289887205113992),(1757,65288783476248604570755222),(1759,8634085101539662078048),(1760,103916399558813),(1761,65591937173778705698422924),(1762,936862535504150543),(1763,129208052473995),(1764,98967926169768),(1765,13208350699117684908079),(1767,8855491099955487432747),(1768,10201341985),(1769,9298275989428407902297),(1770,9298275991627162722397),(1771,9298122867041077305433),(1772,76473450479738993033724076),(1773,76171477301707687473119288),(1775,38690090848697360352739384),(1776,129206173646957),(1777,114852565094405883485233181),(1778,11585046203638290464813),(1780,76171182140359338062487722),(1781,139103322112160),(1782,842273747645841542),(1783,4237653433547751752397817062144158583019479124),(1785,9298167937122211668057),(1786,123709554950301),(1787,139102315413531),(1788,9150666047630171045977),(1790,9150593984536695742522),(1791,842272098110234792),(1792,102814740201606),(1793,1360149213027319846),(1794,76473450479738993235148974),(1795,1499222),(1799,9335020891779043483802)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2501440,get4 s2501440 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2501440 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ed42aa847b0c21 0xb2c32787990eb6 0x1e746518b1b0ada 0x206c341881512be) (w 0x28dc32088170c7a 0x1e764938019083a 0x2a740a187710fc9 0x221c2a084911416)) (q (w 0x107431e881b1a56 0x644938a370736 0x259415d890c8ee3 0x13ec3fd81610636) (w 0x207c145814309ca 0x6cc1c9807f0042 0x1d5c58d8c8106a2 0x21542a38771103a))) (q (q (w 0x1d2c51b841d0f3a 0x346440b863d1036 0xd4600c89270c82 0xc7c5c083471705) (w 0x19f433b8a9705ee 0x257c3b1474b9a56 0x205465185b50ade 0xa3a3b1c6411032)) (q (w 0x215442c85470ade 0x30bc3a5881d0ec6 0x205c31e881b0d06 0x72400c86411a32) (w 0x65411f82431b22 0x249c1a880850c12 0x5d418f8bd0851f 0x10740d9825f0eae)))) (q (q (q (w 0x364411f81df051e 0x34641a88195010a 0x249c31e80190c82 0xbdc4f9428f8c12) (w 0xd461d885b114fa 0x1ae41e98b0713ce 0x28dc51a84170822 0x249c304828f0762)) (q (w 0x2144de428f8032 0x6f46ff4609832a 0x4fa3b1c23f0482 0x1ae451a47718242) (w 0x190c147479d8032 0x1f3662387f6851f 0x1f363e689511219 0x1a0c2b782cf1525))) (q (q (w 0x151c4cf8a9e8fcb 0x20742da863d1036 0x137c1cd84e509f2 0x6405e80c109c6) (w 0xa3c0048819102a 0x11ec3c44821902e 0xb2c45088ad0f32 0x349435f827088f7)) (q (w 0x139c40e8d2b08ea 0x2bfc341881b0ade 0x20241258019124e 0x2bfc237895f101a) (w 0x205c40c8019124e 0x2282138c63d1022 0x328c5ca82cb0f42 0x16d4408856f12be))))) (q (q (q (q (w 0x205c4048271103a 0x205440c863d1036 0x23640c0898c84e3 0x137c3cd875d018e) (w 0x51c3c2446f970a 0x46c3d187f30e36 0x1a0c167846f11b2 0x1cb4318852888df)) (q (w 0x1114067846b137a 0x282c29d86b907d6 0x2bfc406846f0fba 0x15bc40b8019124e) (w 0x2d8440c863d1036 0x9c440a895f1a56 0x33e14780091042 0xa041828c2f0e95))) (q (q (w 0x644938aff0246 0x33c40842718c7a 0x33e147800904e2 0x15bc4af8ca308f5) (w 0x1df43d48dee84e3 0x12943b68971112a 0x15bc3418973140e 0x290a237c5470b6a)) (q (w 0xfc43d4834d0eb6 0x2d84272878b153e 0x19a223ac5470032 0x1ea43288c330662) (w 0x1db44b888950efa 0x151c23a839b140e 0x20742da82711902 0x18f440d856f019e)))) (q (q (q (w 0x20544938683102e 0x33e14780091032 0xec457a8d2b16c1 0x152c1478009019e) (w 0x52c52c40cf924e 0x2bfc695873b04e3 0x11d60038019124e 0x11ee0038125148d)) (q (w 0x1384252c4f50891 0xde4273c01909c6 0xa3c06780070766 0x1f72067c643124e) (w 0x13e42f1452982be 0x5cc10b85d88d7f 0x27f42208a970bbe 0x281a2ecc01909f2))) (q (q (w 0x17bc3be89710a8e 0x2ee2396c6830b6a 0x136c3da874b886e 0x1cb42f7839b0efa) (w 0x16d4341856f0c36 0xb3c3e6475d902e 0x2bec4b78a308f13 0x25cc450839b0f42)) (q (w 0x15bc2da86830922 0x16d44d18bb88f9b 0x27644f948218d06 0x13e454e8173042e) (w 0x209c5af85de904f 0x6457f84f9153a 0xd241e78880913b 0x1ace18d86b2915b)))))) (q (q (q (q (q (w 0x241d98a1909cd 0x33c00c841d051e 0x2da40e180c289cf 0x33144b68cf50b26) (w 0x30e1fb86f3012a 0x362405d873d02e9 0x29dc08d81f51b6a 0x30c680806b02c2)) (q (w 0x2c8c413837507ee 0x221c2a089b11416 0x1074475828f09f2 0x139c00380cf0032) (w 0x14e468a8b8a8187 0x6420e88eb1362 0x1e2429480868b27 0x152c446835b178e))) (q (q (w 0x6427d84e50286 0x251468a8aca8a53 0x23ac47e854115f6 0x14a2379c019083a) (w 0x316c10b820d19aa 0x2e3c0af809502c6 0x2f1c5e6858f010e 0xd2c27d881d14aa)) (q (w 0x1bcc2c9888709ea 0x206c00c841d11d6 0x2f3404a8c0482c7 0x58c33f86b1010e) (w 0x1c20e828f0c7a 0x164c44384f509ce 0x6406780c30de6 0x19ac16589a882c7)))) (q (q (q (w 0x2034651895f061e 0x206c40e86831022 0x3340ba42cb8c7a 0xa0418280c903be) (w 0x135c0b080e70596 0x163c6808b8f09a6 0x29545e3856d179a 0x13942738815051e)) (q (w 0x221c27a834b09f6 0x23ac06186f30b26 0x33c00c8163083a 0x2f341188c04819b) (w 0x345433f86b10b62 0x13d40b189e7019a 0x30c3798593110e 0x33c00c841d051e))) (q (q (w 0x12bc25a8cf48187 0x30a066c41d096e 0xe4c58d40c38c86 0x33e57d83b10ea6) (w 0x30e32180c3124d 0x58e4068b670fb9 0x1382061c6410185 0x352147c3b31432)) (q (w 0xedc26d42cb888e 0xf5454e44af93fa 0x1ae2273c4b7135a 0x30c40545298882) (w 0x10dc3a984da8de7 0x194c3cc87b51772 0x1a0c596881d0c36 0xb1c4d684b50922))))) (q (q (q (q (w 0x206c29d84b90fba 0x1bcc4938019147e 0x202225ac815102e 0x29c44fe473d83d2) (w 0x2a5c52085d88f13 0xb0c37945d98032 0x236612b892c910f 0x122440c8a8d12e5)) (q (w 0x6429d84b50922 0x18fc40a863b1036 0x206225ac817124e 0x1e243ae84410e16) (w 0x206c00c84b507f6 0x249c31f88150c76 0x2a742448aee896b 0x1d7631d8019135a))) (q (q (w 0x1e24220870b0bb1 0x12d440e875d0a76 0x12d6493863b0032 0x17664d6848912f9) (w 0xdcc00480bd091d 0x1a0c4d74373924e 0x26523aec1110286 0x32dc3c4c8091782)) (q (w 0x50c37985fb0b4a 0x6421787c5110e 0x16a40f4878891db 0x1f143ae880d11da) (w 0x14ec40a86f3085e 0x137c29f88870286 0x380a3aec01909b6 0x7a4404878982fe)))) (q (q (q (w 0x16a40e48963101a 0x1adc4b785ef0b66 0x19443d187a10dea 0x4443ae88190ade) (w 0x2054379868309be 0x64443853b07f6 0x1cf42d4475d8c36 0x16cc126880d11db)) (q (w 0x26d42f785f504ee 0x1e643d087b512de 0x20643e2856f0ca2 0x10dc220870b084a) (w 0x249c341861b0eba 0x14ec1fd88150de6 0x31123aec019110e 0xdcc33e82f7025e))) (q (q (w 0x6421485c913a6 0x225456b894686e7 0x1a0c3c387810d6e 0x82419547a18032) (w 0x19dc33e8a010c62 0x17bc2d98a970b52 0xfec34182e70f42 0x19423d0c0190a76)) (q (w 0x1e0438d889513c2 0x19f247bc6830f0e 0x17bc2d985a905ee 0x15bc3d0880d11ee) (w 0x12bc08883731032 0x2054379868309be 0x221c0a1853b07f6 0x1d7440e8a1b0a7e))))))) (q (q (q (q (q (q (w 0x18ec40d80190bb2 0x12d449389f90c7e 0x17bc5cc878686e7 0x20643e285b30ade) (w 0x11043858425152e 0x221c3ae881d06e6 0x14ec29f83fb0286 0x206c40a84b50bb2)) (q (w 0x249c4fc863b0c7e 0x1c321b9c0190d06 0x12d6061880b0586 0x1766161817f125d) (w 0xfc2386c9230031 0xdcc38684db090e 0x58a243c0190a76 0x10f428d41638286))) (q (q (w 0xb1414389bb02da 0xbf41368283136a 0x168418381c903f6 0x6428e86830cd2) (w 0x58228dc61b0186 0x164e004859319fe 0x25c43da893b0a35 0x1e1c3be877f0e02)) (q (w 0x15ac478856d0be2 0xdb404280231012 0xf74341897519fe 0x16d4005854d0de6) (w 0x205228dc8171032 0x164c40c851b12e6 0x124400481630466 0x2bfc4d8881b1416)))) (q (q (q (w 0x15042438817103a 0xe6c1b9873b0032 0x12d4406416389b6 0x3540b144b59022) (w 0x26c440d881d096a 0x121c00c837315fe 0xfdc11a87ba82c7 0xe4c06280c70ad6)) (q (w 0x25cc40c40c5870e 0xe6c0628815019e 0x1164224888109a2 0x282c24884b502c6) (w 0xdcc57f89b11036 0x205c2a6881d0032 0x345457c40c5890e 0xc7c62240cf86e6))) (q (q (w 0x161c0ba8bd1064e 0xdb4011856b0b0a 0x1534061864512ea 0x33c062889d104e) (w 0x121c00c8aff1362 0x36b20b1c4df06e6 0x186437d867b0e0e 0x9dc16384770562)) (q (w 0x20444068d930fba 0x4440b1800901aa 0x206c50586f309be 0x26c406780c5051e) (w 0xdcc243801915fe 0x66c2b5864482c7 0xe4c1c3896d07ee 0x22740b1845909a2))))) (q (q (q (q (w 0x26c4067854d018a 0x121c57f80c31416 0x6429d801906e6 0x33e4d68018818b) (w 0x20c43ef87e51059 0x27b441e41638186 0x1f1c0b189c30bb2 0x3c401389bd1012)) (q (w 0x30c00c812702b6 0x58e05e80db0286 0x1f7c3c1846f1059 0x30c418882f106a) (w 0x15bc39688168337 0x10741fd8819102a 0x90c4bf42358032 0x2024120823f0392))) (q (q (w 0x1f642a3856f0b32 0x21d443787f110f2 0x10741fd8683046a 0x9c0cd8019083e) (w 0x6420e80c301e2 0x2f4170881b01b6 0xe6c1f583e9091e 0x33c39d84df09b6)) (q (w 0x64062863f0822 0x64062852906e6 0x14a445e40cf86e6 0x3c431d80ce81e3) (w 0x33e00c8373018a 0x58c11982e102c1 0x18fc29f841f07f6 0x105c5268a890e76)))) (q (q (q (w 0x2f41f58411083a 0x139c26d83e9091e 0x33c35c844109be 0x206c1b98019018a) (w 0x1ae42208a4d1512 0x104420b841d019e 0x2f600c8373018a 0x204440689930fb9)) (q (w 0x225465d40cf8de6 0x2022078c6830f02 0x17bc478856d19ae 0x20642da86831286) (w 0x66e30d881c82c7 0x206c37980f102c5 0x1f3440a40f18922 0x33c06a800901e2))) (q (q (w 0x116439d84db07d2 0x104420f83fb1416 0x31435c841d1032 0x66c40e83730032) (w 0x2f440b854d1036 0x285414c846a819f 0x72418382fd0506 0x25c449d85a10cd2)) (q (w 0x240b1877d0efe 0x136c06a839b07d2 0xfec06186830e76 0x16d42a686b9083e) (w 0x31420e8819102e 0x22078c3730032 0x8d61b683e908f6 0xa0a147c3b308f5)))))) (q (q (q (q (q (w 0x72448f82fd02e2 0x8c47882290ad6 0x2cac1fc880900de 0x6420e841f0186) (w 0xe6c26c88d685c3 0x24ec334830705c2 0x1df43bf86f512e2 0x8d400481630f0e)) (q (w 0xfec34180f1088a 0x16d42a686b9083e 0x31420e8819102e 0xdcc05e828f0032) (w 0x1cb4547882081e3 0x107440c83fb0ade 0x20741b98019018a 0x58e40b881b0336))) (q (q (w 0x205406780f10969 0x206c0cd881d02c6 0x7246f040cf817a 0x1bd44b782290be6) (w 0x184434187910f1e 0x1bc042880911e2 0x2adc11a80091506 0x206420f83fb096a)) (q (w 0x2d8400c80c5083a 0x22f421b80bd1a2a 0x2bd42a5854506e6 0x107440d819b019e) (w 0x20741b98019018a 0x3c631c80cf817a 0x58e0a184551019 0x25c43be82571285)))) (q (q (q (w 0x136c1cd8547140e 0x1f1420e881907f6 0xdcc062881d083e 0x3c440a88170032) (w 0x23c44ee8808846b 0x2ac41d142e18486 0x1aac1838735114a 0x144136827905fa)) (q (w 0x281c2cf86170392 0x250c3be89710f6a 0x2400582570b6a 0x11142a38163051e) (w 0x3c440a8235086e 0x1bcc1fd83dd102e 0x1f1435c841d1032 0x2cf4062881d083e))) (q (q (w 0x6406780bd06e6 0x3c44f28af481e3 0x31405e841d019e 0x1f72067c3730032) (w 0x640ad8d9311b2 0xb0c23b40f18286 0x49c05b846b0c32 0x2044406827701e2)) (q (w 0x1f1435c88190de6 0x227448c881b083e 0x2f406780c5083a 0x2de26f83730032) (w 0x19f4318832302e9 0x17cc0c985b30cee 0x1c5c2b6896f0ad6 0xb0c12b88991526))))) (q (q (q (q (w 0xfa405b80d50012 0x1bcc1fd868309b6 0x107c3e286b91032 0x227448c81431036) (w 0x33c05e84750a9a 0xdcc00c80c5083a 0x30c52c845d0c8a 0x31420e86b90822)) (q (w 0xdcc00c80bd019e 0x251c3848616816f 0x49c375854504ee 0x3c608886f3101a) (w 0xb8416188e91131 0x4bc0788ab70012 0x19dc33d85b3060e 0x2c1c5b084e1086e))) (q (q (w 0x50c05b8d15117a 0x1a0c40d889d1232 0x107440c86f307f6 0x107c05e87c50d72) (w 0x640678373018a 0x3c44f28350816f 0x138421b8307025e 0x345445e867b16c2)) (q (w 0x2dc59e8a890c56 0x104405e86b9019e 0xdcc062841d082e 0x364c40840b78032) (w 0x31631d881a817b 0x188430140cf910e 0x1c6c49d86670b66 0x15b432887a30f36)))) (q (q (q (w 0x2dc27286831426 0x2e8c54f40f1903a 0x18fc40a80f11032 0x207427286830c36) (w 0x150c0a1881709f2 0x6405b84f7135a 0x199a078c0cf018a 0x17fc12185b31126)) (q (w 0x13940b1c6830c0a 0x2ce20c9c143016e 0x194424787a301b6 0x5fc0c9856d0712) (w 0x642a186f30d06 0x203418388be8327 0xac44df866b04da 0x1e6c06d87011276))) (q (q (w 0xe24328848f0f46 0x64c40481630ada 0x1bcc05b84e50d06 0x186c00c85430286) (w 0x19442b681628327 0x16cc33387af112a 0x1a0c0c984d30b4e 0x50c27a834b09ca)) (q (w 0x186c27b89ad0a86 0x2dc00c84f9103a 0x64e3c486f282c7 0x7a440683110fe5) (w 0x16a40e481931012 0x24ec33586670b66 0x19443d1879b0dea 0x20540b188190ade)))))))) (q (q (q (q (q (q (q (w 0x1a0c30d89f90c7e 0x13e440e84fb09ca 0x6405b80cf01e2 0x2e643d140cf818a) (w 0x1f740a282c70ca2 0x134c1db848f1996 0x29142da881714f6 0x206c40a861b0ade)) (q (w 0x1f144fc863b0c7e 0xd2c2128819070a 0x1a0c379881d0e16 0x13d427b84f909ca) (w 0x33c29a83fb09f6 0x1fca067c0b70032 0x3c605b801909f6 0xc142b5826d1a51))) (q (q (w 0x221c32884b50ada 0x25c444a85a10392 0x1ec43d487af0e02 0x135c40c85b50cce) (w 0x153440b8acf0736 0x66c1af86b107e2 0x30c341881b0c8a 0x13e440e86f309ca)) (q (w 0x13dc1a589270f16 0x33c00c80b709ea 0x25411880868187 0x195c3ce8b130b62) (w 0x13e458e8c910762 0x279427a834b0f16 0x13dc06189b1103e 0x640678927016e)))) (q (q (q (w 0xaac5d883f0828b 0x1ed450386130736 0x199c3d4875b12e2 0x58e2da85470d06) (w 0xe241f8839b0d65 0xaec0b186190cbe 0x1ec20b1c5b50a8e 0x58c40f8143145e)) (q (w 0x20644f28af5102e 0x3c431c8815028a 0x1bcc27c881d0f16 0x13d41a584e5124e) (w 0x6405b84f71362 0x245a0b1c0c3019e 0x205c0b181938636 0x51440c89e515ea))) (q (q (w 0x13e440e80f10186 0x139406789270032 0x134c1f94019816e 0x30e0bf88e6816f) (w 0x1b2067c26f11cd 0x3c604f80a50422 0x21720a2c5b50b41 0x1fec42b88590326)) (q (w 0x66e12b87ca82c7 0x169a108c3cb0771 0x64451423587aa 0x1a3c343887885c3) (w 0x1a1c344887686e7 0x640bf86f08713 0x16342e681748823 0x206222ac6050c06))))) (q (q (q (q (w 0xdcc43d446f982e 0x11d66df886286e7 0x204a23bc42b1a6d 0x9846b1447b991a) (w 0x32c0748106890f 0x146e2e48aa2896b 0x164e40784051031 0xce22ccc2c90d49)) (q (w 0x51c3f945d98496 0x2e1c40e46218fba 0xdce1c483728ccf 0x2d3a1c4c16f1ae1) (w 0x12e42a146838332 0x11d623a88668d67 0xcec121830717dd 0x21ac0bf88308dd7))) (q (q (w 0x1fcc0a487c48de3 0x1bae375833e8de7 0x11fa37dc5c91851 0x64298447f8032) (w 0x14b600c852c8a63 0x14aa297c0190a5d 0x64241452b8032 0x121600c84848907)) (q (w 0x2392240c0190901 0x641f147098032 0xf9600c83e487c7 0xf9a1f0c01907c1) (w 0x644ac43e78032 0x1c5e00c89f68e1b 0x1c72396c01913e9 0x64453471d8032)))) (q (q (q (w 0x1b6e00c86da8eb7 0x289a3aec0190f71 0x643de477f8032 0x1a1600c86848f03) (w 0x28b23c1c0191551 0x6455347878032 0x1e3e00c88fa8f13 0x2f92398c0190e61)) (q (w 0x6454847918032 0x1e7600c88aa8f37 0xd4a3d0c01917cd 0x6445b43538032) (w 0x1eee00c8ae28f73 0x22a23b2c0190ec9 0x6445c47bd8032 0x1f2e00c89088f8f))) (q (q (w 0x1eaa3d6c0190f59 0x6451547ab8032 0x1f7e00c8a5c8f9b 0x1bfa3f2c0191501) (w 0x6466346ff8032 0x1b0e00c86c2903f 0x34d2410c0191109 0x643d948278032)) (q (w 0x215e00c8d688f67 0x29ca42cc0191775 0x6449948858032 0xbbe00c82ee910f) (w 0x1f8a3e0c0190f81 0x646cb47e38032 0x226600c8d329127 0x376a44ec0191bbd)))))) (q (q (q (q (q (w 0x6446348a38032 0x229e00c89a4914b 0x1d3a454c0191451 0x64022474f8032) (w 0xb8e00c82e2808b 0x366a134c01904d1 0x6458548ab8032 0x22e600c88c8916f)) (q (w 0x26c200cc01915b1 0x1d0c24148bd967e 0x2f605e880a917f 0x12dc20e828915f5) (w 0x231e10b86028513 0x14ea464c68d1039 0x8c0d048d793a2 0x2bac044823e8047))) (q (q (w 0x2dcc11e48d98342 0x19409c48e58472 0xcfc38c853091d3 0x23ee2118a5091ef) (w 0x17ca484c07b07ed 0x1d343be852f0792 0x139448b49138816 0x24ae2898140924f)) (q (w 0x3ca09fc0bb027d 0x1bf2496c003000e 0x89a058c44d0162 0x17545bc4227834e) (w 0x6261138188889b 0x5b415e83090671 0x5f40e581d10d52 0x1bd4115822902f2)))) (q (q (q (w 0x1d4429542278e36 0x14ae34884990f02 0x29a37ec4c5021d 0x502497c107098a) (w 0x24ec3bf40998132 0x1061ca80408283 0x234a499c1d30f0d 0x269c1724959832a)) (q (w 0x258e0ca8d9085cb 0x30424b2cd9118e9 0xc1c49349718246 0x16a42e68bbe924f) (w 0x25f62168d6692e7 0x206a4bfc29d0cf5 0x151c4394981816a 0x2541188ae8931b))) (q (q (w 0x264e1d886570b62 0xfd405080551911 0x267e1308c8a932b 0x268e34c869710c5) (w 0x217c43080ff1055 0x33444540ff8d32 0x18fc31d8957199e 0x1a4c42149a59192)) (q (w 0x255c4458cce9353 0x20c63049af9192 0x7c60f881f50006 0x7cc531800318c1) (w 0x276634c885e9387 0x276e0b8826b13b9 0x24424eec69910c1 0x191c31e80ff195a))))) (q (q (q (q (w 0x6f430240ff8576 0xa740ba49e18b1a 0x5d24f6c8c9089a 0x232433e819d089a) (w 0x27be0378d64833b 0xcaa4fac2771081 0x4bc00481ef13b6 0x13845b085b106a2)) (q (w 0x1c141d885d10cf6 0xd2c5448a8b0c56 0x14ec29f8d19082e 0x18e446489a309f2) (w 0x7be4d789a513ca 0x23240f7888b1209 0x174616d865e83df 0x1c1666784c71345))) (q (q (w 0x13e41c681610a81 0x26be0f784c91192 0x1dc24edc69310e5 0x35c37689a9064a) (w 0x99c0438171000a 0x1bc12188c91012 0x46c09f84de810f 0x5d4193800901af)) (q (w 0x276c043825f010a 0x131c27c84c9135e 0x16cc1a388c312da 0xecc1cd83870d62) (w 0xe4c2ff85d507a2 0x7bc38288c9071a 0x27844f64087920a 0x21c3df413f92ae)))) (q (q (q (w 0x7bc1a383870e0a 0xd2c2608904810f 0xe360f78087074e 0x1504505812f02c1) (w 0x19ec1c68957083a 0x11645c1893708c6 0x21c0f783a70696 0x26c44d1438d9192)) (q (w 0x7bc1d3838d199e 0x24dc57b89ea871b 0x232404381ef134a 0x1a5c40c4087871a) (w 0x23244d888fb03df 0x2541b4438d8a76 0xd242e9860309a2 0x1c0c5904369868a))) (q (q (w 0x25604a88c287a3 0x1c0e1a58d63070e 0xe6c017899f1011 0x16cc0cf84db1912) (w 0xc7c4d48df70e0b 0x118c22c867b060e 0x17540ba8703068e 0xda459189db07a2)) (q (w 0xe346678d7f0082 0x57429d88c919fe 0xda6043854102be 0x311438281710081) (w 0x57c0ae89a90656 0x276c49285d5010e 0x444231867b060e 0xd2459185411706))))))) (q (q (q (q (q (q (w 0x232429d8459068e 0x9944ca432b999e 0x240ba807f0066 0x175419580d5063e) (w 0x11644928a750cf6 0x21c0ae834708c6 0x333c46480cd0a72 0xce1b485410a76)) (q (w 0x13441c3809512d9 0x232466780cd0066 0x21c2a0815f0a76 0x22f40f7403386d2) (w 0xce464853b0066 0x7404082610475 0xbc38288090082 0xbe2d984df0222))) (q (q (w 0x10dc240863d0179 0x1db43a0802f0922 0x2bec0f8839b0b3a 0x16cc25d84b11b56) (w 0xc1c57089110ba6 0x17244ee8547064e 0x1d5433d863913b2 0x23240ce85d502ea)) (q (w 0x255c04389a30faa 0x7c1fb402f8066 0x2403f89950083 0x28ec2358a75088a) (w 0x162c2fc863b0696 0xa8c31c802f0cbe 0x1d5433d813f064e 0x6742ea85d302ea)))) (q (q (q (w 0xcc4ab89a30faa 0x268a017c8c9010e 0xce0438421083e 0x197c40489c301fd) (w 0x23d433a866f04c2 0x2b742eb86390c0a 0x232449b84fd0b16 0x17944ab8033010e)) (q (w 0x18ec019802f1346 0xbec488409592ae 0x1fc53180090dda 0x24241cd84d700de) (w 0x27741c387bf1186 0x174c2e486750696 0x5d412188c90b66 0x255c3ea84610bae))) (q (q (w 0x2546a482611012 0x268c0438033005e 0x21c32c85fe810f 0xcc4ab89a3012a) (w 0xcc464802f09f2 0xce59189fc805f 0xcc464408788b2 0x24142118535005e)) (q (w 0x25638589048067 0xce04a84590065 0x23241a48461010d 0x13e456a4095805e) (w 0x241446489ad019b 0x142c59640ff805e 0x4fc59180fe827f 0x3fe48280951192))))) (q (q (q (q (w 0x25401780cd1191 0xbe48280ff096e 0x2324017850b167d 0xbe48280ff0066) (w 0x23d432e850713c5 0x131c01988c9005e 0xbe0f7890501fe 0xce287815d0a7d)) (q (w 0x181204ac9031981 0x17545e940cd8b16 0x232427c890481ff 0x4340138d1e833b) (w 0xe431d81c7021e 0x163431e826505ba 0x18ac4fd80b4838f 0x6740f7802f0516))) (q (q (w 0xbe464894f120a 0x20920cec2e113d1 0x7be666883d110e 0x2d20f8cadd1515) (w 0x18ec47581f10baa 0x17540ba41f18c72 0x7c420984191516 0xbee0b780b48477)) (q (w 0xbc195c2e11355 0x8ee17d823a86d3 0xa7432f85f71515 0x321c31684130832) (w 0x7c420c823b0c5a 0x8ee12d8bf083e3 0x203a17dcaa50ced 0x78412c438d83e2)))) (q (q (q (w 0xf46017878084b3 0x1dfa235c24b0339 0x327c6c744b18dba 0x142e01787b2898f) (w 0x29229ac4210c05 0x354a29cc07d0062 0x2402337cbab168e 0x370a01ac03501d6)) (q (w 0x161c30246dd8126 0x1a421380a68ddb 0xc1c272813a884f 0x36623380d88e07) (w 0x1a121b8c02506e1 0xb843db44678d5e 0x310a382c5b50d12 0x8c11c4755860e))) (q (q (w 0xb843a64023847a 0x1dc601788868edb 0xfd41fb83a716fd 0x31c14147b79196) (w 0x22f6207852e910f 0x141c23bc4c908ed 0x1a5c23545079a62 0x230e0f486ea88d7)) (q (w 0x14fa464c02f05c1 0x24060ad88fb8a1e 0x1fec42e84ef02c5 0x5cc3168c0c82c7) (w 0x217612b8a168ff7 0x1dee30c85b30ef5 0x15aa481c3070a15 0xfb611f860507da)))))) (q (q (q (q (q (w 0x19e618f8a150cf1 0xdc2482c1e913a5 0x1bb411f856b070a 0x26121b8c587031e) (w 0x19ba484c60119c2 0xaac69c466f82b6 0x249658389e29223 0xbf24a7c2c70eb5)) (q (w 0x24223d3c2ff0f4e 0x13bc3a749099af6 0x20d4419882b1052 0x19b235ac6b50fea) (w 0x274429f41418282 0x1d3e1dd83a28cdb 0x1fd624984970e51 0x255e38887991421))) (q (q (w 0xffe20183ff0e51 0x261634584ef0f79 0x5244cfc30d0a15 0x26966a485409347) (w 0xd5445fc8bf0f01 0x26ae18887aa9353 0x1e724d7c74307a1 0x25c49549c3805e)) (q (w 0xc3c0a040978076 0x1eb630d87ac8283 0xcec12782530b31 0xe1c1e64253867a) (w 0xc122ccc3f507ee 0x90c0ce42b7856e 0x2766017877e9257 0x277630989db873e)))) (q (q (q (w 0x210a233c4670b45 0xbc0ce49e18586 0x34c423b894493d3 0x186c30949459a2e) (w 0x27de0e487a093db 0x25a60b785d512d1 0x15aa3c3c2770f0d 0x97c5ba436786ce)) (q (w 0x2846591838c940b 0x106429089371249 0x285e1d88d54924b 0x30da50cc0370215) (w 0x28042184a2582b2 0x35140e088f48863 0x28061d888828383 0x150236cc3250db1))) (q (q (w 0x234a513c50f02b6 0x6d60f4823d036a 0x16a211ec0eb1ab5 0xe544c54a2993ca) (w 0x4da4c5c1050212 0x13245884a2b8232 0x26c04c4a2d8986 0x28be2628d488133)) (q (w 0x8e2518cb890eb9 0x28ee13e8d89184a 0x28fe40c8bdd0f89 0x217a522cdd11025) (w 0x92c4a1496192c2 0x29840ae8d749287 0x11bc2f84a47968e 0x7ca237c819103a))))) (q (q (q (q (w 0x2462524c0a10416 0xebc2d64a4b9796 0x15fc08e88e8875f 0x218a474c14308f6) (w 0x27723b5c76b18e2 0x11224eec81512be 0x92c2fa4a5188be 0x236c40c4a55805e)) (q (w 0x10241f24a5d8e36 0xde6001837887cb 0x37aa204caaf02e9 0x334c33d4a63883a) (w 0x10dc23f4a6d8c86 0x29ce2808b0894e3 0xa0a53ac2f7196d 0x5cc5fd4a81887e))) (q (q (w 0x2a3e6b78c04951b 0x2a461a5896d0515 0x2a4e27c89ad0515 0x177a450c4991141) (w 0x7ca552cc2f151a 0xdac4e34aa79b4a 0x18ac6434aa9810a 0x12642964aaf868e)) (q (w 0xd1c2208b829563 0x2ade2c68604956b 0x3ac0c882d70571 0x118c2738cb89597) (w 0x592273c53f1bd6 0x2b3605180a10062 0x373a567c07f0365 0x36d423d4ad38496)))) (q (q (q (w 0x2b6646d880895af 0x2f8256ec3251571 0x140459641e583ca 0x2b163468ac495c7) (w 0x22f234bc6971991 0x1a4402248bd8d2a 0xf661ec88ac808b 0x275a257c73b095d)) (q (w 0x1a54489473b8d0e 0x244e0038970915b 0x32d24a2c15f1289 0x286c69649718d26) (w 0x286e2658a2c93af 0x27522edcaa50bb5 0x1a2c454437386e6 0x22a634788b88d17))) (q (q (w 0x71a01ec3470079 0x97c1b841c782b2 0x10c61a3843086e3 0x6ea34cc699116d) (w 0x1a3c67d41bb82b2 0x663498018916f 0x11219ec02f0679 0x1a3c44e40458c8e)) (q (w 0x1a1e34387ac8d1f 0x22aa0a0c68d0281 0x10b401e468d8d2a 0x10c61a48430807b) (w 0x25ca0ddc11f0375 0x85c2f0469383d2 0x1a56042818c842f 0xfd23d6c2c31015))))))))) (q (q (q (q (q (q (q (q (w 0x2a4a44ec883165e 0x108c04348ab8882 0x2572043cdeb1592 0x206c40c88150b06) (w 0x261424d48b99022 0x28c24aec79d1bae 0x1c5a4b9c85f12c2 0x5d24eac79d18a2)) (q (w 0x70c16f4a2d887e 0x85610a813a9463 0x1f863f082cf1085 0x2a4e00280070111) (w 0x2a960a1813d08f5 0x218c4328889131d 0x1eb440d495592aa 0x27864f08824931f))) (q (q (w 0x2b2641882c310ed 0x2ba640a8c9b1035 0x2b123b6c76d0fc5 0x95c3e247e38586) (w 0x3a461a4aeb9032 0x12d644d84b495ef 0x2112064c0e90191 0x25464a887f70636)) (q (w 0x90257cc35508fd 0x97c55b496592ca 0xf841de8730956f 0x11fe2c1847e8e63) (w 0x14b4298840119d5 0x1340fc86e68803 0x206a0fcc2ed05d6 0x4aa373c7dd059e)))) (q (q (q (w 0xc94310412b86fe 0x2bf60908c3c95f7 0x4ec17f8469109d 0x213c08c8c1c909f) (w 0x2914310850f14f2 0x213e674814315f6 0x41257dcc890cf9 0x2fc05c82f317f2)) (q (w 0x32c2828b6c9603 0x33a423d8c1d1617 0x213e0a1884f0a0e 0x149458c8cef114d) (w 0x1c4448b833909d6 0xb8431386251276 0xbc40b870513b2 0x238411c46259032))) (q (q (w 0x70c40d8c190c4a 0x87415d82dd036e 0x189e40e82e702de 0x30742ac8b010401) (w 0x33a401c89df00fa 0x263c31249df8286 0x205431c86ed1036 0x204424886dd1352)) (q (w 0x2bdc08780db047a 0xe440e8627186a 0x4640038813005e 0x203c0a1847b0196) (w 0x263c34746258102 0x12ec40a88191036 0x12441eb818f1212 0x29404e823f17b6))))) (q (q (q (q (w 0x32c312810f1b2a 0x277c23d8039183a 0x50c40983070c4e 0x20821ebcce9109e) (w 0xcd430188190b26 0x205c409881d0c4a 0x1f403c80090102 0x4ec09b8a030126)) (q (w 0x1e42ac80090196 0x11ec409816f00fa 0x4ea049cc9d0286 0x46406581b70dfa) (w 0xe40528c1d047e 0x11ec1eb809319d2 0x24e0a18ce9109e 0x6de698847713a1))) (q (q (w 0x186c38240938126 0x291457e862087af 0x10ac52345598286 0x11dc1e6450d8a1a) (w 0xf363508d171a62 0x1094261842b0cd9 0x15640b880928987 0x11dc4e885408127)) (q (w 0x50c2ac847b0986 0x242638cb288ef 0x32745618b7704c2 0x130e173821d11c2) (w 0x245c263c5271025 0xcdc19984cb1042 0x41406d82b1131e 0xc449d890b1882)))) (q (q (q (w 0x202c004877f0eba 0x9b413e827f052a 0x2ae4068802f0286 0x130c40b881d1032) (w 0x11dc0498dc11582 0x32ac4c542958ab2 0x269c09d806904fe 0x984090813705fe)) (q (w 0x15640a180d1052a 0x24c23b8dc11582 0x8ec65485dc852b 0x77c033821b197a) (w 0x2b0414a8ce902ea 0x24c6e084c30286 0x32c515421b88ee 0x41406d871c8477))) (q (q (w 0x9b413e880b131e 0x1fec0908537134e 0xa560688dc1005e 0x2408280271b1d) (w 0x8744708b7717ee 0x98404b829505ce 0x25e0688dc11582 0x5cc606829b15b9)) (q (w 0x332c07c4295993a 0x28946bb85391616 0x144c51781a90076 0x14e214dc0d10a22) (w 0x2db431880090352 0x25c14a829b14f2 0x25e6e08ac101a2 0xa5603e803115e1)))))) (q (q (q (q (q (w 0x33a40ba8cbd0012 0x370410d8ac1012e 0x50c2ac809308ee 0x109421784308127) (w 0x298461f89ad083e 0x86e14488d6812f 0x345a14dcaeb0f65 0x50c37986210996)) (q (w 0x15c462788728863 0x17d42f9856f0ae6 0x130e1aa8c9888ef 0xa7e086829f020d) (w 0x3472288c49f12ad 0xbc14d455984be 0x186432089dc8537 0x83417e826d15be))) (q (q (w 0x8364fd83230cfa 0x8322eec24b0be5 0x127c3ee420d89f2 0xa844bf46259036) (w 0x1f5c28388648c4f 0x51c0a4814d0fde 0x2d143ac86a48293 0x1042336c2bd057e)) (q (w 0x9d236ec1d100ea 0xf142ce427581be 0x69c2ab43bb8776 0x148406645578362) (w 0xaac3a440cd8696 0xb8436188590e22 0x1ff2376c30f03a6 0x151c41e46fd828e)))) (q (q (q (w 0x12643ce4759907e 0x1fee0e988d48fdf 0xf9a427c02f0db5 0x70413348d7920e) (w 0x1bbc2d842679a8a 0xaec39646ef8b4e 0x101c0a8879c91c3 0x255e0af8d1682a3)) (q (w 0x1bca4acc08512b1 0x1bcc0ce497f89f6 0xaec3b189a70242 0x262e11f8243005e) (w 0x217c47bc2cf11ed 0x21824d6c7e910da 0x215c43987eb11ee 0xe6c2bf8935135a))) (q (q (w 0x31e41fc83fb083a 0x9ac15c80eb0052 0x724017817104fa 0x8fc1218d9103be) (w 0x18f44ac8641010a 0xa415c47eb832a 0x2145e283f905f2 0x21ba47bc1951b22)) (q (w 0x24d62d088570b6a 0xae41798cb1102e 0x190431e81c9005e 0x31f442b8814935b) (w 0x26b463c83fb0bea 0xb84342877d0d5e 0x1fac0ba825f1032 0x36440ef81c9005e))))) (q (q (q (q (w 0x1904042823f0486 0xe6c0ca863d12b2 0x2140ca898b11ee 0x81436a47eb9022) (w 0xc5c3ff46d5877e 0x1b542cf85470312 0x8a442c804b034e 0x1a1435786db0dea)) (q (w 0xf0404841a7851a 0x6bc3a783a30fa2 0x1aac4dd87350aae 0xbf41368617087a) (w 0x69c0e4859b03aa 0x1dfc1cf8685116a 0x1ecc183819d051a 0x10f459240918de6))) (q (q (w 0x155c0e489bb05fa 0x1a1445a854710ae 0x20540d3c77f073e 0x1ecc183819d051a) (w 0x204437980911022 0x69c0c440918242 0x7240f981f71022 0x1ecc14683070602)) (q (w 0x1bd440482a9033a 0x2df20c4c02f0db6 0x1bcc27d84df14a2 0xe9c0c481430afe) (w 0xaa40488bc50736 0xf4435d800b005e 0xf743f588090c82 0x24412487c48123)))) (q (q (q (w 0x24640b87eb1012 0x227421a8b0706a1 0x2064377806f1402 0x924386881d124a) (w 0x275c2d387c50fe6 0xfec37986410a96 0xec45e28a350242 0xbc3f588090122)) (q (w 0x24dc583867a8123 0x16c457a889d05ee 0x2f142a584210b4e 0xec432086571402) (w 0x9c44f5418980fe 0x37e43f241af926e 0x29620f9c87710c6 0x217a0fbc421082a))) (q (q (w 0xb843cc879d176e 0xaec0ca8ad884e3 0x3ac018810b005a 0x11ec0f98271127e) (w 0x52c23184690466 0xfec03f81f70c32 0x190436d871b083e 0x24dc54488cb005e)) (q (w 0x106c0c48421082a 0x7dc1f481ae83ef 0x105420d84210312 0x42c16c8dd4835f) (w 0x58c07580310932 0x136c650845f12ba 0x12443de82e10f52 0xbc3c087510a62))))))) (q (q (q (q (q (q (w 0xa340fe847683ef 0x380c12588930bba 0x5dc0ca880911b6 0x24fc0758031005a) (w 0x1bd438d863d03e6 0x112c170877d0db6 0xbc3c087510a62 0x126431e886c83e7)) (q (w 0x7dc1f481f310aa 0x1e043a8807f0a62 0xfec210841f1196 0x258a0f9c02f0c82) (w 0x17742cf88090392 0x11d4431886112c2 0x41a0fbc641005e 0xc411980d308b2))) (q (q (w 0x50c522847b01d6 0x1abc0fb88cb03e6 0xbc170877d0d0a 0x7ce1fd8421083e) (w 0x139456d847b0f79 0x1abc0d781f703e6 0x107c17086850efa 0xbc1fd84210836)) (q (w 0x2a6c4e541af8312 0x1a1413e839b0d5e 0x20744d98bc5014a 0xc4049881712be) (w 0x32346e888150242 0x2e5a0f9c143005e 0x7de431886112c2 0x9c627d88070a79)))) (q (q (q (w 0x1abc652826503ed 0x215c05286850392 0x2914430885f0062 0x4845e2839b04e2) (w 0x624320807f005e 0xc407842d98286 0xb6423d862115fe 0x190403f814303e6)) (q (w 0x7ce04881af0312 0x1552020c07f0081 0x151c23b859d0bce 0xb843be8935039a) (w 0x205c34286af116a 0x14ec268844b102a 0x92c1cd802f19aa 0xd466d18a4885b3))) (q (q (w 0x190451a88df05b1 0xa3466a853b1362 0x206451a8893060e 0x1b6c38d8da700fe) (w 0x20241a88b33005e 0x1fc02080f102be 0xaec64a82b88083 0x31e412e8243033a)) (q (w 0x1040ca823f1afa 0x28da020c07f005e 0xb66567863d0ea6 0x104090815d04e1) (w 0x6243208aff05b2 0x1060f98091035e 0xc0413e8ce71b45 0x1ecc15d83070572))))) (q (q (q (q (w 0x27c1218067033a 0xac00f8029014a 0x29603f83f7005e 0x20241a88a1d1125) (w 0x72449a8c0884e3 0x9c46c8823f04ba 0x22c136827d0a2e 0xe7c34286af00fe)) (q (w 0x22e01786410efe 0xae411f825d05c9 0x7c014808b1366 0x56431e83f70056) (w 0x1d4a052c07f014a 0xe6c0528acf0c7a 0x6243208121178a 0x2960f98091035e))) (q (q (w 0x2b3c31e875307e9 0x1ffa16cc64100fe 0x2282172c86f0636 0x69c43988750c36) (w 0x1ea43cc81f702c6 0xb9434286af05c2 0x202428b8893051a 0xbd43bf8d91073e)) (q (w 0x2943ab808b05f2 0x2c01781f30082 0xd841d389750312 0x1fc0d78a35003e) (w 0x18f400180050122 0xaec01582b904da 0x32c44ca40418052 0x179413882f517e6)))) (q (q (q (w 0x267454d89948117 0x874045881882c7 0x8fc1798cb08117 0x58c04588091b22) (w 0x10453b80f10286 0xa431e82b904fa 0x6241b0802b003e 0xaec51a83a712ea)) (q (w 0x14048807f035e 0x28d41cd83f70006 0x14048807f035e 0x341c404402b8006) (w 0x1c6c1218da70083 0x29416c86db033a 0xac03f802f03e6 0x140018189035e))) (q (q (w 0x364452e88088117 0x90c566806d0416 0xac03f847b033a 0x22c5398003035e) (w 0x296002802f0db6 0x2945a68c2f0db1 0x22c53980050312 0x11ec4958acc814b)) (q (w 0x18f44ce8a771912 0x1fc01780a5159e 0xc32081af0056 0xcaa052c08b000a) (w 0x177c5678a6d060e 0x14ec0a189b1153a 0x13e46f5820d02be 0x6bc015802f014a)))))) (q (q (q (q (q (w 0x22c53980050312 0x28466a8afa814b 0xcfc19d8243060e 0x1b6c078871b0286) (w 0x744cb8351169a 0x22c53980a5032a 0x1fc0c4802b035e 0x2440018005005e)) (q (w 0x2ba2015c0050006 0x22a440a408b86b6 0x24640c881b0496 0x372464a82d30571) (w 0x2963a184808143 0x36e2078c0211175 0x118404c416385a6 0x27c46580d3020e))) (q (q (w 0x2665788067041e 0x34c0c4c361099d 0x64401a8637005a 0x11ec0b1809902ea) (w 0x15fc03f80310c86 0xd6075863d0286 0x291204cc0030c11 0x299c46d4035806a)) (q (w 0x8e20c8c2cf093e 0x6760ca81df04b6 0x1e6c3de85eb0281 0x8045cd8b52834f) (w 0x7ce0b8899a835f 0x7161cb81c50b29 0xb24166864d0f2d 0x82e6f485a883ef)))) (q (q (q (w 0x9c62a08d1b0a7d 0xb6640e83531031 0x1e821a8c73717b9 0x1abc2da859f0c16) (w 0xd4e1878705103e 0xf0c1a9838114d5 0x1d2441085f1057e 0x1b6c38d881f12de)) (q (w 0x504187870508ae 0x18fc40843538b6a 0x25e0ae809686c3 0x7a41058cb31939) (w 0x13dc69f89d08703 0x285c44643a39a5e 0x10562828ca08783 0x18ca20dc9a511f9))) (q (q (w 0x4aa133c267089a 0x1a2c4c2832b0d96 0x2342095c4ef0f02 0x97c1f643c5878a) (w 0x234a1f6c587031e 0x2612231c0270042 0xddc4f14469880a 0x133e2cc854288ef)) (q (w 0x2a3227bc51b0df5 0x1d8228bc1df041a 0x7fc1bf84a10526 0x225419d88a70ca2) (w 0x7fe17087110eba 0x65e0ca81970089 0x181411f856507ed 0x18042af85a886ff))))) (q (q (q (q (w 0x2afc27c828a8a7b 0x17e44724557868e 0x155c31e899c8abf 0x127c00c45578b92) (w 0xd145294587859e 0x166e01788a68b33 0xc021a8c35107c9 0xe6c0e484e1124e)) (q (w 0xf962da8a070b3e 0x1c8c139843b0c2d 0x2a643b987750d36 0x80c0d685e90b8e) (w 0x21641be804b0022 0x1b6c37a8c4b045a 0x1dfc1cf8685116a 0x9ce2a38467077e))) (q (q (w 0x188221dc1431aa1 0xcaa2e3c14311f6 0x1f32195c02f025a 0xbaa188c6890622) (w 0x1c0435b8bad1a46 0x87c17545e784ee 0x1f9a10fc277175a 0x29bc25845e99ba2)) (q (w 0x204a2f5c2770f0e 0x14c22fcc81b0fca 0x13e404346098d22 0xfa043ca63012a) (w 0x123c085838b003e 0x25620e841a807f 0x2a521c5c41d07e9 0x2bac4f4441b89f2)))) (q (q (q (w 0x43a344c98f0c17 0x7142ca81c38386 0x17d419b88a6838b 0xb843be85790806) (w 0x170467b42e1805e 0xbc19c82c9059a 0x2eac4e88d308807 0x20743a4880c8af3)) (q (w 0x176601785d88b83 0x53e3e2814f0fb9 0x7e2348cc7d10e1 0x7e60d58277057a) (w 0x288235dc25b1905 0x253440d407980f2 0xcfe017833e8d97 0x14c219cc02f0671))) (q (q (w 0xbc2964531805e 0x194e01786528a5b 0x1942327c02f0c9d 0xbc2f94651805e) (w 0x17be01785ee8be7 0x19a22f8c02f0be1 0xbc2974669805e 0x19ae017866a8a5f)) (q (w 0x17d219dc02f0675 0xbc38b45f5805e 0x1b66017871c8dab 0x1d7236dc02f0eb5) (w 0xbc34246ef805e 0x1bee017872e8d0b 0x1eea382c02f0f71 0xbc3de4717805e)))))))) (q (q (q (q (q (q (w 0x1cbe01787cc8e3b 0x215a361c02f0d85 0xbc42c4735805e 0x1d3e01788848e6f) (w 0x1452177c02f05dd 0xbc28c4515805e 0x1d5e01787c08a33 0x22623adc02f10b5)) (q (w 0xbc452475d805e 0xb8e01782e28ee7 0x1042134c02f04d1 0xbc3754411805e) (w 0x89e01782268dd7 0x1e1a0f7c02f03dd 0xbc3c24775805e 0x94e01782528eff))) (q (q (w 0x119a3c0c02f1351 0xbc4614467805e 0x1e1e0178ab08f0b 0x25723cbc02f117d) (w 0xbc51f479d805e 0x11be017846e8f67 0x27523dcc02f12e5 0xbc25847bb805e)) (q (w 0x1ef60178da68963 0x24ca3b6c02f0ed9 0xbc4a747c1805e 0x100601784008f9b) (w 0x24aa36ec02f0db9 0xbc0c847d1805e 0x69e01781a68323 0x22a1a9c02f06a5)))) (q (q (q (w 0xbc2ee408b805e 0x1bb601786ec8bbb 0x4aa0a8c02f02a1 0xbc0ff412b805e) (w 0xd46017835083ff 0x9ca3f2c02f0fdd 0xbc2f54273805e 0x17ae46e8840805f)) (q (w 0x261a3f5c15912cd 0x186c32847ef82de 0x207e1608368900f 0x340a42ac12d13d1) (w 0x213a42bc6850a8e 0x22cc2f948598dea 0x312a42dc8191026 0x372c41248858ade))) (q (q (w 0x113a412c83f107a 0x9dc3e0488d8f26 0x135626a848e8f83 0x22023c2c7851011) (w 0x90c4714899936e 0x229646487109143 0x83c19648a78672 0x1c4c49d8668865b)) (q (w 0x289c1ea867c8e27 0xeac65043d5864a 0x198e331871c8757 0x15942f083cf07e5) (w 0x8fc2108cc50a6a 0x83c1bb45658102 0xfec5e948bb95e6 0x1cc3b848bf8e3a))))) (q (q (q (q (w 0x355c121825b1012 0x217c07f81a90f9e 0x19cc27e838d117e 0x139427c88bb126e) (w 0xb043e840738baa 0x12ec29686070fce 0x14040398491098a 0x139427c89370b16)) (q (w 0x1ce464874d0baa 0x1ca07fc42d15d9 0x24dc2c580ff02aa 0x18e428284f90baa) (w 0xda4155861280e7 0x20f441f87591896 0xe36377878d0ebe 0x1d7430a811118b1))) (q (q (w 0x5541c6452d84ee 0x11342eb83cb0a5a 0x1bbc3c686191926 0xa2c2c58a8b0ada) (w 0x30e4104854b13a6 0x36742ea867d060e 0x1cc4fd865d0c56 0x1cc33e820f0c02)) (q (w 0x21c41d40738baa 0x27841b48143029a 0x30c434414d8fee 0x9dc17586c31046) (w 0x213c38086b7029a 0x152c5ff8d591012 0xca419183070552 0xce2061c0730c66)))) (q (q (q (w 0x202441182c3043e 0x1adc17587010e36 0x83c2f3433984ee 0x213c0398633060e) (w 0xc1c42783390e56 0x53403986330646 0xca419183070552 0x16a20a6c0730c66)) (q (w 0x175430082090aba 0x18cc107814d0186 0x524402407380e6 0x3fe2c580fe8187) (w 0x175407f85131925 0x5265d6880c81ff 0x1e4c3b38911089d 0xaf415f86d70d5a))) (q (q (w 0x8261238d6a829b 0xca60b781df0045 0xb0c32888970675 0xac467982ae8673) (w 0x98c03380a68563 0xe36282847a84c7 0x1bf21e5c4990d1d 0x141427c85e902a6)) (q (w 0x14b627c847a889b 0x18222aec94915ad 0xb0c19d45d59272 0x17a644389888baf) (w 0x215a303c93b13b1 0x7f40ee45b58b6a 0x18ae27d82328c2b 0x1be204cc0990089)))))) (q (q (q (q (q (w 0x2c143e286850492 0x2c0c2bf465d80de 0x154c2d985f08ce7 0x121411588190b56) (w 0x1d04490866f102e 0x1a143f981d30efa 0x268c32e88c90dde 0x2024447805b0492)) (q (w 0x31dc00480f30f8a 0x36c0378021160a 0x204440a80c1086e 0x8f431e862481e7) (w 0x380c2a9846e8b57 0x19bc0e988191232 0xed4496881702b6 0x1fcc24084850b56))) (q (q (w 0x268c3be87411242 0x92446486ef0d0a 0x205421b80db1012 0x1f1440680f31022) (w 0x3cc1d98b5681e7 0x12141a684810922 0x10dc40886ef0e82 0x12444ab828f01b6)) (q (w 0x8f437787410902 0x3ce06d84371022 0x204c022863d1035 0x1202079c0f301d6) (w 0x3cc49685ab135e 0x1904408843701b6 0x11ac42040f3891a 0x2de05b853a851f)))) (q (q (q (w 0x4e2138c4fb04e1 0x191202ac05500be 0xe9c6b6405f81e6 0x1a221dac3f309a6) (w 0x107c20e853f0286 0x17c4ba878b1a36 0x30407c802101ea 0x295440c455381e6)) (q (w 0x23245ed877d1012 0x197c2b686390b22 0x107429f845d0206 0xfec20b878b0d72) (w 0x3d42a984cb076a 0x30407c80210052 0x2a1c40543b581e6 0xaec17187c4882f))) (q (q (w 0x1d7c20b856d0cbe 0x1d8c4de44178dde 0x360a2a9c65f0ba2 0x105c40485530bfa) (w 0x9c00180f50afe 0x3d425d80f90042 0xd1c21a8a830296 0x271c1da80f10892)) (q (w 0x30407c80290042 0x2f6c2c8441781e6 0x26ca2a9c0030aa6 0x1ef22c8cabd154e) (w 0xaec081821508f6 0x312a081c65f0ba2 0x295440a88710de2 0x20242c881030ada))))) (q (q (q (q (w 0x1c6c3be875f0aa6 0x2a2442788c90dde 0xd1c22f84170842 0x9c00184490296) (w 0x3c41fd83b51506 0x12ec1fc84d309b2 0xa401089c701ea 0x40e07980c101f2)) (q (w 0x17a20bcdf310f5 0x1754240405f8206 0x40e43988610932 0xfec2108a5905b1) (w 0x199417542d98ada 0x74c13b85a1005e 0x120441484171bfa 0x27643a186b701fa))) (q (q (w 0x164433b83d1109e 0x10d42b185f71012 0xfec408810305b2 0x552017c38f0c72) (w 0x50c0e2842116fa 0x52c22c845f005e 0x305431c838f0892 0xe6c26c84d300be)) (q (w 0x36c07883f9138e 0x9c00180f5086e 0x3e401080291506 0x12341da80f30182) (w 0x50c02a847a805f 0x110435c80b680ab 0x20644c7846a80bf 0x218c12687fa816f)))) (q (q (q (w 0x21843e7885f1076 0x213c38e86f51056 0x3ce3f78c5a81e3 0xcf207ac4c913a1) (w 0x24c37940f995d6 0x2b140fc84648207 0xc1c27b41c5861e 0xb0c19f85d70486)) (q (w 0xb6645a8684849b 0x14b21dacaa11339 0x7ec5a044358a0a 0x132627e8a8888b3) (w 0x6540f58e011891 0x31a462b8ca689a7 0x190c0a584490cee 0x1427c894909c2))) (q (q (w 0x1504337843289fb 0x2454283891b07aa 0xc7467843d58a1e 0x154e0d486028a5b) (w 0x16462aa89770c2d 0x342a2adc55b05f9 0x8d653e83b1046a 0x49a2d0c3fd0a5d)) (q (w 0x5d2093c4e116c2 0x7a40da87691696 0x16ae26b867c836b 0x18842e8c097029d) (w 0x110e2218b168bab 0x13943ee86cb1465 0xbef 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(12,9335043359741414146080),(13,788221204657979531),(17,8486322025807343861928),(21,963884132261617799),(23,14161666199),(25,1139534415279661201),(26,1008920128266493985),(30,72845750544066088493457553),(31,4381532852081048213366829793575056),(32,824255498362609710),(34,1035928528602734689),(41,6494024117452704669832),(42,8265132248550264102945),(47,68010047315152665858064526),(57,139104395567159),(60,61057211016662830317445259),(67,139104395993248),(69,13873086586890557988920),(72,1117024664418910255),(73,102816082436129),(74,1085491219147391136),(75,123709487816849),(76,579425459257975626493840007265),(80,3793263735438554786575352534868118),(82,1932092624492707862),(88,28110587807869520008265734),(90,139104932995244),(91,1117024661197414432),(94,117659959230487),(97,1139547055636545569),(98,1761400),(100,64987511238522682488291475),(102,9187564032779678744752),(103,1396182408629755942),(106,120960373448851),(107,990895282651816076),(108,995394484165582994),(120,326709956828486495913371982854049432461344),(121,623996742093032377855052742828),(122,123709890961561),(123,12322934001327489499150),(124,1441283831818059808),(126,3416427),(127,9335174030107010637969),(129,102816082526241),(147,990902981179441290),(149,37782510801550379187413018),(150,136351656902713),(153,121508719665298),(159,1139547061341659341),(160,68726725247035),(162,13356005721448724906026),(164,1396218142824783910),(165,134704537428114),(166,61484056214735868069710193856604463148),(167,10201727009),(168,436897547668365329),(170,123155772473377),(177,55315034689386229911437448),(182,222104838832168),(192,824256598410469415),(196,614085967338297850456077557895),(198,792729753027199111),(200,36574175475925384050245657),(201,14020088508102268911645),(203,824254950284402785),(205,837748703111888945),(206,8892172917275381571719),(207,132505043869835),(211,4612194978517769216032),(212,132505379938449),(215,76170997447705630625464474),(217,1085481323139809415),(218,1058448728514576526),(219,15100747921),(221,8892118859784725340299),(224,1139543212648169641),(225,70427898747188300177637512),(226,792376530431646556752827498528),(227,75264524574524632911257745),(235,13355924648406880313355),(236,17531343052985563827470346),(237,777516413555760094553181634604),(242,1085496717980688557),(245,129207784300683),(247,747786514375157185341655736334),(248,1139547611097399503),(249,131953543487632),(251,63145794036039231885188840001519550521),(252,777458383419313632872713560110),(255,2454429082889463320893856151830560),(256,1058448728716075162),(260,59485386977857125768472550465236992038),(261,9298240006267967348906),(262,1139534413333717165),(264,1053957225595887754),(266,623988277582909994478114914452),(267,1135037413930401981),(268,138554573168781),(269,75264524637605817443016904),(271,777520038636113978410867761199),(275,130868396936808676827742222),(281,120960373448861),(282,9298240006267967496327),(285,56826413324833400894414988),(286,100615582834826),(294,96723400707168341942788128),(297,14316114619603850887185),(300,1058442131310518414),(305,72845455256526777952116872),(307,76473708761182572010389648),(308,9150666050926625734753),(312,1013423726350540953),(313,307042076919425948391274004518),(314,11437373171306787553299),(324,9187564042676491460815),(325,1085491220020134100),(327,8855274856800871374880),(328,1819518574713471015),(330,435807790716356108556700885127),(333,131951059501088),(335,7969808679346279465096),(338,75264192573692292235722913),(339,134700644655253),(342,1378133375638200343),(344,767611684168065468537604784168),(347,842273747042099354),(354,11437526291494759424041),(357,120960708993171),(360,36269877760486248263516184),(364,359),(368,4464621020979418177569),(369,30789479956497),(370,1135033560404377661),(375,32989308600346),(381,9335151512112028336334),(392,4612194957624229470234),(404,8486344547104082747565),(405,1116992773347049504),(406,1135011022429913265),(412,4464634540573118095392),(413,175925887434784),(414,175925887369248),(415,175925618933792),(417,1139544862318485692),(423,297137346941367964621597106216),(424,34155991682703462462791694),(425,37783101309035419481309232),(429,16913465461),(432,1892438),(435,8560329705973458714759),(436,4026990624),(440,72846304045474638944657577),(441,931007081019907730490600063032),(442,1035947225669755014),(443,1139543211708489904),(444,1035945575932190859),(447,72845455409661261185933454),(448,9298240006267967332527),(452,9298244509318174343337),(453,1085491219147604110),(454,139103255109665),(463,3416435),(465,136905372737696),(466,72845455256526777952116878),(469,1058466872469971101),(471,1062978718434410635),(474,9150670557827942711495),(477,1630361895557537869),(480,1058470171139063982),(482,37480722275687667310362664),(483,37783396483989687744757812),(485,4464621029226963460152),(486,8301967174510170022033),(488,428),(489,114912522731674),(490,9335065914028267380889),(491,563016481458970684),(492,15906554061),(493,6973707030560253272199),(496,1504246261309063238),(497,1504246261309063182),(498,940943844543340039500693594210),(499,1504245711217672206),(502,8892371099300633370793),(511,1837530776011939919),(512,123323420671523352985853984),(513,63145794518837056316774199828863746096),(516,70729023460508926341406892),(520,463901001343385614),(522,139101778436253),(523,9298276029016866521177),(525,1139543212648308917),(530,123709286916241),(531,72845344589573134576918664),(536,1121520016166191137),(538,16980353057),(541,139103322177569),(543,139102986346675),(545,64987621918987124745617555),(550,139103053217825),(551,112443752373287389384572978),(552,8634044613675988443274),(554,9187564045424129376432),(556,32038784983802034270830602),(557,8634040110076361064586),(561,1058448728514551943),(562,1441220604195110944),(563,58830449360938),(564,4612194978516896579613),(565,62126165450784),(567,13577938677313427013680),(570,9298240005718076661856),(571,9335151512113034797232),(573,15033663521),(574,1761382),(575,12618608887587232473170),(576,1540279456911474710),(577,1540279456911376406),(578,1540278906820018198),(579,1085494517279613073),(589,7895909108658951888924),(593,1761334),(594,1013431426556256402),(598,36271058496239748084465688),(599,120960373588107),(600,7785300018),(602,64987289796530653948436616),(605,136903761952921),(609,108203325476540737525571663),(610,14832836817),(611,123151544098849),(612,76473745650166570382098632),(614,101716906614956),(615,8302030243050049241230),(617,8670987630975894544551),(618,8154433776309922652310),(627,1139545411000434848),(635,1139543212648005808),(638,42041703702138125102628973098948575367),(643,139103321661585),(644,9187564039927443488925),(645,4026925088),(646,1121520013012082833),(648,124528251687765581783891993),(649,139103053611165),(650,7140032177226189398194071995605024),(651,1139534413333651629),(652,3948067150369521066031),(653,1139543212648112304),(655,1117005969499996217),(656,132505379938511),(657,13208332681418425950255),(660,1013428127820030159),(661,544988887400505424),(662,842272646657949843),(663,1585320401323032608),(664,1585320401054597152),(665,72543851175597252340236432),(666,1085497266461343889),(667,1139513522210095258),(668,62870636662092568835793031),(670,72846488553457116522037415),(676,1000367381845491118793814278184),(681,1085497266796888209),(683,76473450479741194674503863),(684,9335137998015349252265),(685,56524034390564292112203926),(686,139102315036705),(687,72846525437937515333279914),(689,8892380109248801398926),(690,5111763977948954719381432126767249),(699,13208413748962376736809),(700,1085491215993086097),(703,15033565217),(705,126457662332999),(707,9335043359741346840601),(712,7505377983709173423876106913333298),(713,131955220553809),(716,9335169526511208890573),(717,66527433523256),(720,12986944727638216384544),(725,1139540461721452699),(727,1062978719843696715),(730,563012083009773610),(736,1441290431706366000),(737,33853944816841031007174696),(739,1139534415279620129),(744,1013428124195684385),(746,123709487775777),(747,1441218405239021600),(748,1441214007192518703),(749,8855504637148823773366),(750,1657386792527724591),(755,130872714015360478022664247),(756,70729761325768275297255562),(757,1080966175620202557),(759,1657386792527921232),(760,1657386792527921200),(761,1657386792527724592),(762,1657386792259289136),(763,136354274148449),(764,1117015858796429344),(771,381),(772,12987052816778656350240),(773,131951059468320),(778,10994750418568285085706),(784,10470228001),(786,136349643120727),(787,139102986379445),(788,162181455118376),(789,123709152518301),(793,1139547061341356205),(794,626472622134714151108481548432),(795,65288746528717261354746001),(807,1693419988130267224),(808,1693419988130267192),(809,1693419988130136120),(810,13872496536165609562167),(811,129206576603278),(817,4612212999513684181024),(819,16912711741),(820,1711436585663037500),(821,1711436585662906428),(822,117276946601783268303298598),(823,132506251927705),(825,8265073670418691309601),(828,1139540460647653546),(831,8671005660219421343878),(833,1040428282691068039),(834,424),(835,68727597793372),(836,1117024661198209056),(837,563003285641101341),(838,508960090113040416),(839,544997684231733304),(840,9150666053128802877545),(841,76170997623352613364146330),(842,932341891634372743),(843,1441214007192444960),(844,4464621025927824343072),(845,213856219643910),(846,8486466158039661658246),(847,216055242899462),(848,1013423729169260689),(849,218254266155014),(850,213308745809960),(851,1117021357562339383),(852,222652312666118),(853,224851335921670),(854,224853617901608),(855,3481963),(856,129206576603334),(857,1013428127618302105),(858,5111781306087448420074736876699680),(859,3547451),(861,1085496714558021798),(862,3186967),(863,8855504632202162438316),(865,481918149437308975),(868,3318043),(869,136349643186265),(872,3350817),(873,216057524879400),(874,53332488683552),(875,220455571390504),(876,30790016974870),(877,66528238829624),(878,3800385095994014294027),(879,3186983),(882,164380478373928),(883,16644243513),(885,11806758476523107713056),(886,4612167936026800947247),(887,420),(888,8855473083357954695207),(889,10470162465),(890,3547439),(891,3186995),(893,2213825487468602064910),(895,544988887400448032),(896,3547447),(897,5903665253400881897533),(898,58830784872486),(899,3416379),(900,124523824041332732282142752),(901,132506252378321),(902,68722698223645),(903,136355079839911),(905,1445724207648178236),(907,7785431122),(908,2892097),(909,3547457),(910,53332488618016),(911,5030631860934444735308793803636880),(912,7504798598752546588746912274677800),(913,218258695880776),(914,222656742391880),(915,136355885244595),(916,224306009833544),(917,16643465271),(918,68727597629496),(919,32989308665882),(920,826975986208326555370187718726),(921,9150593952648576835612),(922,58830784905258),(923,26391433527334),(924,3481935),(925,13872514559909296537625),(926,129205167022126),(927,3383639),(929,3514711),(931,8633913992795529773222),(932,1441220604195176496),(933,1666447868389318759),(935,136351656149024),(936,3514721),(937,623996742093032377856596467912),(938,9335133493862006169661),(939,871584748658467005220858331168),(940,1053968769124950074),(941,114857251139413282717876284),(942,32989308706842),(943,3449191),(944,3099395317540793450536),(946,53330005327897),(948,842269349196808334),(949,1080987069696835665),(950,74962256181087482048905248),(951,96218677321870),(952,463901001410535438),(953,508963937799495697),(954,32439284351002),(955,33853944816845430664527916),(957,931042139757982528365619109949),(959,1441184320109936669),(960,463919145969901590),(961,123624987840968476690931730),(962,11806974655894640771104),(963,12987052816778924843040),(964,1504253408134668358),(965,123709890896079),(966,3449203),(967,37782916796570231252451357),(968,827016490278240978391219650574),(971,48384350666774),(973,68723436552224),(974,76170222544830296958304288),(975,1040449725315760270),(976,68723436568618),(978,36573880323514957748928556),(979,8633923006042299809964),(981,68727597662268),(982,12214804537),(985,13577884581332616077360),(986,3383667),(987,1040448076047851662),(988,8634112177562647789606),(989,76169927396920719559032864),(991,1085484072322023622),(992,481917599413035034),(995,544999334170386520),(997,24181431311148993462222862),(998,544999332492271641),(1002,1121528812259319953),(1007,66524144861216),(1008,1116994972370288697),(1009,11806479223651947700256),(1010,544988887064903712),(1013,61963241226527355190780044),(1018,1837521980254511180),(1021,91277847448039477437923375),(1027,1693422187489067064),(1039,32989040082969),(1040,563012083009585200),(1042,886435798775119776134115835951),(1043,563012079788089376),(1052,8265105217604838694970),(1063,432),(1066,1116992773346951200),(1067,59380809392170),(1068,303),(1069,13577884625315765780528),(1070,13577366650333239713809),(1086,118211057508499),(1087,12322934001327489499206),(1088,120960642089162),(1089,113813011112078),(1090,13208413754460539248678),(1091,116010692018355),(1092,9150621011627119288416),(1093,1139543211977146575),(1094,120906233110589793607516210),(1096,1058459725644046478),(1097,62126433886240),(1098,3449209),(1099,3088705),(1100,120960843432138),(1101,119311441690777),(1102,1067469673812541582),(1103,129206710821018),(1104,11142630616482445647886),(1105,9298276037806114144312),(1106,321),(1107,4026990640),(1108,544997684231667760),(1109,9335137992516717666508),(1110,15200626076826045120544),(1111,3383611),(1112,8855473062466563088465),(1113,131951059804241),(1114,3481959),(1115,7627097172625338603273428251639856),(1116,108208011521560239842902054),(1118,12987016787981905428497),(1120,119311240405195),(1122,139104597278781),(1123,1085481872090595501),(1124,413),(1126,7416487435123968778406),(1127,61147003124512628533347499552801423432),(1129,1058448728514674830),(1130,11142297321521979711530),(1131,1932087675817869326),(1132,569514684466392652439331405958),(1133,1441214006924009504),(1136,101713215168600),(1137,11142315338119512449038),(1138,8597218666330316988586),(1139,1396182408629731366),(1140,8265132239754171080737),(1141,1035945575999725773),(1142,1062978719843835950),(1143,72846340956976084891861126),(1144,131951059410991),(1145,2629947),(1146,1139543212648366288),(1148,1139543212648317130),(1149,1139534415279685789),(1150,1085491219751624864),(1151,1139513522008596634),(1152,1139534415279661209),(1153,12683968544),(1154,9335137998015013806255),(1155,3514703),(1156,76171219020335034714685615),(1157,3449143),(1158,4612208486565724749856),(1159,10537361542),(1161,1053955575052951699),(1162,123709823721632),(1163,14020088508102268911676),(1165,1139534414675706009),(1166,139102114128026),(1167,1117024664621293736),(1168,3481903),(1169,1013429227600077003),(1172,3383607),(1175,4482848325663525781442146834940040),(1176,963870386218524806),(1179,16980353224),(1181,3416445),(1182,1117015865104793657),(1183,1117015867252736089),(1184,120960171851915),(1185,13577366650333239574575),(1186,123708950913169),(1187,1414163272303042586),(1188,139103322128538),(1189,3383631),(1192,138550948626493),(1193,1121528814004609245),(1194,931005871798895180185370263648),(1197,56825306493165181198278796),(1199,15704318051),(1200,1053968771675086944),(1202,932341341542989970),(1204,9335169526511208628397),(1205,134702658117778),(1206,132505715417264),(1207,3481969),(1208,1441218403963764753),(1210,1040445877024571527),(1212,596758434119240261596547211430),(1213,846779546498138282),(1214,9335174030111238922385),(1215,123709890363425),(1216,139104395559032),(1217,1441220608355901472),(1218,563003285104230429),(1220,1053957775351300234),(1222,1117021358502240355),(1223,16644489273),(1224,64987400504012844940984455),(1225,71032730767543314557501601),(1228,968388282987135177),(1230,9150670557827942711496),(1231,32438814507037),(1232,65289669010057027776749704),(1233,32438814482449),(1235,102816753819802),(1237,563016480049291293),(1240,136904298930380),(1241,8633918497494601515146),(1242,1666400589724663858),(1244,1918659564040838266886),(1245,32340684347767820887670790),(1246,8633913992245169733770),(1247,1396148323836420118),(1248,1445687919737495574),(1249,53332220182560),(1250,4611951757196500664346),(1252,93469629595694),(1254,123709890961623),(1255,11806461172968749006865),(1256,15101305032),(1257,1139543212648317098),(1259,129207784620237),(1260,416),(1261,371),(1262,128658296438834),(1264,1116994974383554617),(1265,1139544862318485724),(1266,2040035),(1267,1859767),(1268,3758489632),(1269,139102315430088),(1270,1666400589724794930),(1271,936862535234707471),(1272,139103993176218),(1273,139104597319868),(1274,1080966172666945587),(1275,94016633266226),(1276,1859799),(1278,1053963273178300620),(1279,1441220603993653277),(1280,129206509445262),(1281,1135037413930541228),(1282,1085494515534741673),(1283,13356005721448725102666),(1284,74961702814824861019668632),(1285,123709622419609),(1286,132502963167313),(1287,132505110650929),(1288,9335174030111171772494),(1289,9298244509318241820880),(1290,134702725243050),(1291,129207784562827),(1292,65289410679054060817121415),(1293,1139539913442271385),(1295,13577312604388730871887),(1297,12987052816778052313120),(1298,65289410557456870878118033),(1299,1139534414742790297),(1300,136905037275306),(1302,1139531664017686696),(1303,132505983983792),(1304,1117020813109149876),(1306,114363102478471),(1308,123709823778849),(1309,72844680538322124993282214),(1310,13577312604388260962351),(1312,130307229155533),(1313,13208413754460270772294),(1314,15033630753),(1317,1139547610023583904),(1318,1058469621786099919),(1319,100949475365906288218857546),(1323,9335151511563212128465),(1324,9335151511563212128460),(1325,224858516987944),(1327,123709018054801),(1328,123708816728209),(1329,1139543211977072800),(1330,9298244509318241558704),(1332,72846488431799447536992288),(1334,626472621396763309622911492248),(1336,1540347076943732806),(1337,139102583906509),(1338,851283145722814619),(1339,139102583742621),(1340,1139544860908806301),(1341,9298240006267967611082),(1343,792729753094414482),(1344,1139531664219070610),(1345,129206509420686),(1346,129207381917903),(1348,76473745650166570851860680),(1349,1139547610761756872),(1350,1139513522277163178),(1351,8892344070006086434985),(1352,8892344074404670046384),(1353,113259563843727),(1354,1139543212648267957),(1355,1139547061006074068),(1356,37480832969660159670714408),(1357,132503232192657),(1358,1139547061006074073),(1359,14020088512500718198876),(1361,132506990485680),(1362,8265132240304329556001),(1364,968387733096882311),(1365,130305953980587),(1366,132506923581645),(1367,139104932765884),(1369,198465338834984),(1370,139102651064474),(1371,1121528812326477993),(1373,14351810109017361276934),(1374,842273197286178962),(1378,1441220604195176480),(1379,129207717511373),(1380,1117024661197946937),(1381,824256599686324359),(1384,9335137998014946812064),(1385,8855491099951259574315),(1386,8634067136076064604364),(1389,14832697501),(1390,139100771729565),(1392,1139547609687875765),(1393,139104865886413),(1394,1612416766616059942),(1395,75263602025646816876478609),(1397,16107307057),(1399,15906521293),(1403,64986551913254707258335368),(1404,12618036865563303231567),(1406,123707608793245),(1407,123709421117645),(1410,113809252556943),(1412,120960642048205),(1414,111064097464474),(1415,1666400588180938805),(1418,76473708738656327737770163),(1420,224857711607857),(1421,9298244509318241714379),(1422,76171514199766512648708300),(1423,8671005660219488985293),(1425,1139543212648243404),(1427,911161652310523858267926855728),(1428,7261726632733512488302100442046562),(1432,76473708756678421285077164),(1434,136904298930378),(1435,1139547610023592096),(1437,120951849705499),(1441,6936818045462168944774),(1442,213308745850927),(1443,123709890822301),(1444,222104838873135),(1445,102816485294234),(1446,139100771664029),(1449,1058449279075868826),(1451,932356186829086859),(1452,8486322025257252274310),(1454,896312544523829383),(1456,14765605011),(1457,1085463728604979342),(1458,4612231002364771237920),(1460,14564368538),(1461,1013430876330262673),(1463,932341891634348177),(1464,8597119600884155211944),(1466,1040428282691272873),(1467,103366643761299),(1469,12281716825),(1470,544755278406032920444406988938),(1473,139102315413658),(1478,1666395640378646583),(1480,134702389682322),(1486,1135011021960126620),(1487,98416425255046),(1488,113813010727054),(1490,6125438744705404038538038238920710),(1491,842273197621723275),(1494,1396148323836420134),(1495,1135039063399309484),(1497,129207784562858),(1498,203423811911730),(1500,1666395640982986834),(1504,1085491219280551951),(1505,139101778190490),(1506,117661301424274),(1507,9298244509316563935374),(1510,1049465171377447046),(1511,103366643605651),(1512,9335169526509195460789),(1514,129207784546474),(1515,79170139185167),(1516,113259361722383),(1517,128104850071694),(1519,1135030261869445181),(1521,12987016787981905813536),(1524,6936818046562150334610),(1525,56826413423925238221193362),(1526,842269349062525062),(1529,1139547061005811892),(1530,111063292403859),(1531,102816753819818),(1532,101716571013289),(1534,6862977020473640075402),(1535,9335169526511208620205),(1536,1139539913509036205),(1537,584378731421040985658298343599),(1539,1139543212648366256),(1541,8634004066435935133834),(1542,9335151511563211866284),(1543,1139513522210095274),(1545,1058470170803527855),(1546,1053969871657287846),(1549,792729753027223687),(1551,96217066512527),(1552,788223404620783751),(1553,96768768532615),(1555,132503232192687),(1557,120959836332171),(1558,129207381500043),(1559,1080994218401956011),(1560,9298280541963685331113),(1561,13577348635934797389872),(1562,55616380669045303061651592),(1565,1139547610761617589),(1566,123705796829338),(1570,102265051635847),(1573,1612347497450889254),(1574,129206509060238),(1581,623996742093032377854448730280),(1582,9298194954321929101383),(1583,74962293209700666021634215),(1585,14094123083),(1586,139104060448956),(1587,1135035757280157795),(1589,936862535235526801),(1591,16322417233370934451429382),(1593,56221839838157080735432850),(1595,113811198722191),(1597,9298240006267967209642),(1599,113809789403275),(1602,623996742093032377856395141320),(1606,10469777441),(1608,1121528813467541680),(1610,842273747646120104),(1611,1135039055613829232),(1618,842273747042107549),(1622,846779546699481258),(1623,76473708756678421285118124),(1627,842269899086971035),(1630,846779546028318867),(1633,70729023428980979902242951),(1634,1085495067438088337),(1637,118207768879242),(1644,1711436585126035516),(1647,1139539910891790493),(1650,747805852612901954708832616486),(1652,98967926202513),(1662,139100906021032),(1666,129207381909651),(1668,932345739992227975),(1671,1085496717913743495),(1672,132506923409578),(1676,1035951623716331725),(1682,1139547060267384985),(1683,1013430876934668495),(1687,1121528813467697312),(1688,123709823328401),(1693,1085491219214500000),(1694,132506252452049),(1696,1121520016233693344),(1697,9187491980133442781341),(1698,1139543212648169648),(1699,1085491220019650705),(1701,123709823778905),(1702,1085495068646301872),(1703,1139547610023174297),(1708,76473708761182573218447534),(1712,13429788193594314154028),(1713,1085494517279621265),(1717,7261399777570449922909246547361830),(1719,1085495617529675945),(1724,1116992773615460380),(1728,9298001285247925452954),(1729,932341891634348167),(1730,96768164479022),(1731,3288653839),(1732,1085468127255675049),(1733,108202661326189092844003375),(1734,134702389682331),(1737,83568722632727),(1738,824254950418817166),(1743,1116992772810154000),(1744,1085481872895901865),(1748,1837521980522823709),(1752,76472675437228434505547921),(1753,4612122918723365871656),(1754,139102315061402),(1755,7859033637662647066764),(1757,65288783476248604570755222),(1760,103916399558813),(1762,936862535504150543),(1763,129208052473995),(1764,98967926169768),(1765,13208350699117684908079),(1768,10201341985),(1769,9298275989428407902297),(1771,9298122867041077305433),(1772,76473450479738993033724076),(1777,114852565094405883485233181),(1778,11585046203638290464813),(1781,139103322112160),(1782,842273747645841542),(1786,123709554950301),(1793,1360149213027319846),(1794,76473450479738993235148974),(1795,1499222),(1799,9335020891779043483802)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2501440 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a6232ecaeb0f65 0x80e101824b048e 0xda20a3c1470efd 0x232438886971592) (w 0x1dc03a869a8ccb 0x15541bd864e8d73 0x2aac54b437b8aea 0x182624c86088aeb)) (q (w 0x181237cc7e51035 0xc9c06b46fd84be 0x325460740d78a0a 0x1d9c2be474182ea) (w 0x1d8e034895a8afb 0x9a23b3cac91145 0x216447147938c7a 0x1f3e2a388708f7b))) (q (q (w 0x9c23e8c9c10efd 0x1424697415b82b6 0x1426661874684e3 0x29b2349cc010d25) (w 0xde45e247e78c7a 0x381c1d9800708da 0x90c28543798c82 0xecc0038bc488db)) (q (w 0x1bcc1e686208fdf 0x2d621e6c14308f6 0xecc3cf837900ba 0x367a3cfc0830006) (w 0x1c6c285833b04ae 0x1e7c5d047f7909e 0x2e823cfc0830766 0x1a745ab85690036)))) (q (q (q (w 0xecc00180830f3e 0x20fc3f188728037 0x21ca2b4c875105e 0xc339469d8f56) (w 0x1502339cc7f000e 0x19cc4bf84dd0a52 0x1ec1d981430fde 0x12944a0452998fe)) (q (w 0x26641d984e3000e 0xecc4a089d10f16 0xfec55e80f0894b 0x1ec00387bf07e2) (w 0x152c50b844100b2 0xecc27084e50c7e 0x202463f8529094a 0x138c24583790036))) (q (q (w 0xecc0038bc50766 0x1fcc4c2881c80f7 0xe2c0aa40f19026 0x15c08f83b3033e) (w 0x2ed44f5415580f6 0x1e3450b881d0a8a 0x9dc37788170622 0x20643f9880d0f82)) (q (w 0x6c404880b02aa 0x220c092811f0222 0xde403d80570766 0x20743c7881282ab) (w 0x185c21b89eb149a 0x15142d9889d13b6 0x9dc40b8a170b5a 0x44400d88090f82))))) (q (q (q (q (w 0xfd41fd888300ba 0xecc1bc880b02aa 0x203408f87f300ae 0x2200dc07b024a) (w 0x312a02bc01b1a0a 0x1e243fa405d85b2 0x1ee06f84790f06 0x1b641e8860d0149)) (q (w 0x29616380dd0f9a 0x37646487110b81 0x374121824b0081 0x37657585c08083) (w 0x1b9c2cd8a0f0e91 0x2324388881b0c4a 0xc6416686a482ab 0x1c444c1850b13d2))) (q (q (w 0x1f45b1419f9192 0x1c4403e80dc858f 0x1c7a06ec2bb1192 0x5d409782d7122a) (w 0x13e462286270c6a 0x1f406e84fd1802 0x190c2a5863d010a 0x203206ec641032a)) (q (w 0x4be26f811105e2 0x254428582eb0335 0x1e4409784fb0de6 0x178c0e485a70736) (w 0x25ac0b989f318f6 0xf6c15c8c7304da 0x152c4eb806f01ba 0x241c42786b71022)))) (q (q (q (w 0x190c299864107a2 0x1f40428021032a 0x1cec40e40dd800a 0x1f7440d86e70b0e) (w 0x1e6427d866f029e 0x160c1f3412f9192 0x31145e2839b101e 0x141e88907025e)) (q (w 0x18f432180dd1022 0x1bc03e80850c82 0x28ec2ad817481bb 0x4be0ca819d1b12) (w 0x5d410689e70701 0x8409781f317f2 0x3740f4823900fa 0xbd426f419b832a))) (q (q (w 0xe0429984f90c6a 0xae431e854b0c86 0x4bc0f9819b0c82 0x21406e81e90472) (w 0x654002802100fa 0x8fc2668c728043 0x1e64020837281bb 0x27cc32180419192)) (q (w 0xb4c16a829d0542 0xc5fe80dd0576 0x1fc2097c195000a 0x206c3f082cf0f42) (w 0xa5c0db89f30082 0x18f4321826d12d6 0x9040e4812f0572 0xc5fe80dd03e6)))))) (q (q (q (q (q (w 0x8411f800511a6 0xe1c0164041832a 0x4be2a18a09072a 0x16944ce83930bfd) (w 0x142a0cdc53b1132 0x10c33786f312a2 0x66c214836f005a 0x5c411f82430482)) (q (w 0x190c31e8641058e 0x2ff406e841b1a1e 0x8446980050006 0x2862021c041032a) (w 0xb4c50582b90532 0x50c285419b832a 0x13ec4a8819b025e 0x106c0218d3d13a2))) (q (q (w 0x10431e8643158e 0x234c5fe800501ba 0x8411f82430006 0x1e6c40e4041832a) (w 0x10c31e87e08087 0x3ac11f824313d2 0x65401088d30082 0x1c4437385c08087)) (q (w 0x53c310850d1192 0x8fc12180430286 0x84469804101d6 0xc9c3f34043832a) (w 0x171c6ca891502ea 0x50c0a7844d0c42 0x37437389e881bb 0x10c31e800317fa)))) (q (q (q (w 0x10411f824301d6 0x860ca802111a6 0xbb2020c3a103ad 0x256a021c2eb009a) (w 0x43a026cce901a2 0x2206ec2dd0976 0x28c29c812f80ca 0x307c6468dd10286)) (q (w 0x8520cdc51d0afe 0x39c49880bf0402 0x43c61a84611646 0x263c39640e781a6) (w 0x70c603410f8932 0x3654087419d9646 0x67440e80dd1036 0xe4646842701a6))) (q (q (w 0x50c6e8851d0afe 0x238407341c384be 0x20740b8807d183e 0x206c4088499033a) (w 0xe421380d301ba 0x37442bf825f191a 0x20440e1851d0286 0x3b4097809c81cf)) (q (w 0x12cc25a8107183e 0xe421380d301ce 0x15fc12f8c8d1ba2 0x66a073c1430a3a) (w 0x4be28e857f0352 0x39c0d48da10695 0x37446468039084e 0x14740a1825f0afe))))) (q (q (q (q (w 0x26fc19982ea81cf 0x1bbc427890b0d6e 0x9cc42b419b84ee 0xc6c095850a833b) (w 0xd5446b83d08257 0x75e4fa88308387 0x175a0f4c5510c25 0x620f9c94711e6)) (q (w 0xef438e401989ca 0xf4448383fd07c6 0x90612e857e847f 0x9ce0768031053d) (w 0x4ba14ec7ab1035 0x12e46fa412f84c2 0xb4e1d68b0c8543 0xb5643087bd1075))) (q (q (w 0x28c216bc9bd1011 0x9cc08683990c76 0xc425e864306ca 0x11ec2bf80ed15b6) (w 0x150a16cc143148a 0xb660a182d9139a 0x2f540f742dd9472 0x72431f864313f2)) (q (w 0x48442786f50452 0x2024053824300de 0x226c034809f00fa 0x2914018814308f6) (w 0x20720f7c2dd0afe 0x206440b82ed87ae 0xc1c23d83ab064a 0xe6c07b881885e3)))) (q (q (q (w 0x27c44838b0d05aa 0x994178832d07a2 0x4f4068820f02ea 0x202440781ef0fd6) (w 0x1bc03e807f0486 0x206c034809f014e 0x50c25f84bd1136 0x15fc018847b05b2)) (q (w 0x268203fc2dd148a 0x19c1a5817506ca 0x190c16f40f780d2 0x3dc053863b037a) (w 0x9cc083810d01a6 0x15fc076803100fe 0x50c16e8a4508f6 0x12e45a3853e80ff))) (q (q (w 0x50c0a7857f0de6 0x188207bc07f0722 0x3dc0188a45012e 0x22e045881881ef) (w 0x7be0a182a10ba9 0x41c0f780d90a7d 0x175407684b9053e 0x36607b80050286)) (q (w 0x6f460d80911011 0xfec321863b05be 0x6a431f810d04e6 0x50c076810701a6) (w 0x15fc23d8a4501ee 0x136a076c07f01b2 0x3b425988c1098a 0x122403f80d9148a))))))) (q (q (q (q (q (q (w 0xc1c1eb407f81da 0x47c40b813d01b3 0x11ec0a18065185a 0x46c26e40ed8afe) (w 0x30ac00440f7888e 0x3de23d807f01ee 0x90c083c77108f9 0x27c053880900de)) (q (w 0x1940a181a9025e 0xec23d807f0012 0x18a097c57f148a 0x92c083806f13ee) (w 0x18e2bf847b00ca 0x14c17583070099 0x18c40480790392 0x213c35b812f1032))) (q (q (w 0x20340a182771026 0x11ec03f800900ca 0x128c2bf8a450076 0x47c07b8adb09fe) (w 0x13623d807f0012 0x32c56d889b1449 0x3dc281804d01d2 0x1362bf847b148a)) (q (w 0x111c08d855d1039 0x2f0c40e406388f6 0x1340318009023e 0x432026c47b00fe) (w 0xec04e81bd091a 0x36c444d834b02ea 0xeb425780d101a6 0x19402a811f00b6)))) (q (q (q (w 0x18c40e80090a0a 0x11ec522807f0286 0x206202ac04d0afe 0xfec0d482431042) (w 0xd2c01d809f013a 0x16c1d68db7102e 0x29140a18065076e 0x12d2031c57f08f6)) (q (w 0xee2818adb0076 0xec09d82970429 0x2406584470192 0x291403f814300c6) (w 0x243c330857f08f6 0x1fc23d804d00aa 0x50c25c853e8077 0xec2e8803b09f6))) (q (q (w 0x18840db86f2809b 0xee01d804d00ab 0x2022026c2371011 0x50c35940638102) (w 0x1bc3b8880880f3 0x29c04f824319d2 0x27603280d10202 0x43207bc2611011)) (q (w 0x40601c80a7037a 0x41e068831d026d 0x4740f18ca517d5 0x19c190823b0012) (w 0x1fc0a1817302de 0x15fc23d8a450076 0x41c3218bea80cf 0x109a08dc1430076))))) (q (q (q (q (w 0xb4c44d412f84ca 0xec522811d097a 0x181c334413d88f6 0xf5c40b83af0b66) (w 0x4bc40c80c50c36 0x19c0ba8a450072 0x4be0a1847b0afe 0x2072077c0ef0c6d)) (q (w 0x139414e412f825e 0xe40a188e901ba 0x205206ec57f148a 0xe141b18101013a) (w 0x374069834b1016 0x4f4097881d01de 0x5d408d8307064a 0x41c2bf800700ce))) (q (q (w 0xec522847b023a 0x3b440c409d8286 0xd2c04e803d018a 0x4bc06e80d30266) (w 0xc1c192881d027a 0x5d4003857f0236 0x291423d811d020e 0x1e03381430076)) (q (w 0xec41084151039 0x99440c83fb08f6 0x14c40b809f0486 0x1c0f6806100b2) (w 0x47408381750072 0x11ec522803b0286 0x24ba003c0670afe 0x5d401c8af7037a)))) (q (q (q (w 0x3a406581070272 0x50c00380090232 0x11ec522803b00fe 0x110a003c0670afe) (w 0xe41a5817504fe 0x46407480cb144a 0x1a4004889b096a 0x15fc033800700ca)) (q (w 0x1fc0a18a4508f6 0x3ec2ea40078076 0x1e43ee4039800e 0x274201ec0070072) (w 0x34c4003803d0856 0xe600380390fba 0x1c01c8afd0de5 0xbaa003c1430076))) (q (q (w 0x1a9433681cb0556 0xaf419982270d72 0xe637a8337057e 0xee4e18a0d0b35) (w 0x3e00780110e09 0x202201ec25b1011 0x1da4404405383be 0x186187881e80b3)) (q (w 0x5fc6c5860f0569 0x6600c86d480cb 0x2022033c3fb14d1 0x6d440440698dd6) (w 0x1fe2c1879680f3 0x202204ecab71011 0xcc40fc409f9826 0x34e16d8dba818b)))))) (q (q (q (q (q (w 0x14b206eca9502e9 0x90c01d40e98232 0x263c34c881881db 0x96c19440ef9036) (w 0x41e20689c28203 0x46e13b833505d5 0x71208ecb45033d 0x276438388c90e22)) (q (w 0x1c72099c827025f 0x9842a941399166 0x5be2c980f0827b 0xac20cfc30f0e9d) (w 0x67c40e41b58c52 0x8b4569822a833f 0x51e1678146837b 0x20420e2c4a10e51))) (q (q (w 0x1cb44224097812e 0x193a0efc84313c2 0x90c2b68465112e 0x78e30d86030bfe) (w 0x22542328a0f0c9d 0x19a43d887af0e36 0x186c18781e30b66 0x7b627287aa83c7)) (q (w 0x20413083a50ac9 0x103c38441ef8842 0x5745b541f984ae 0x13ac29742158a1e) (w 0x11745c1422d87fa 0x13dc28d834b08ee 0x1aa4374423795c6 0x96e11687f48477)))) (q (q (q (w 0x9866d483131631 0x288c39484a10801 0x73c175422d845a 0x139c52b8dea84e7) (w 0x84214bc4f9010e 0x14fc61e8899023e 0x20d208fc4fb0a82 0x282a14ec5d707ae)) (q (w 0x6c0938161074e 0xa8604087b6824f 0x50c0ad8b6b029d 0xb4e183846c8557) (w 0x168216ac8a50499 0x5b435687251b52 0x128446742d98626 0x10143468be31446))) (q (q (w 0xb760888c4c85b7 0x73e0e785bd0b3d 0xdea04cc0991011 0x358423342df8a8e) (w 0x1e5422782e90b3e 0xc2418586ad0ef2 0x172178c6ef0f1a 0x27a417881ad034a)) (q (w 0x8da02ec54706d2 0x142c17782430222 0x27f2188c9d30392 0xc9e57184f91156) (w 0x61432680130f01 0x151c1aa87050aaa 0x2a441a38bd0830b 0xf12194c5d30a1e))))) (q (q (q (q (w 0xcc461985f5040a 0x8162b782c9059a 0xb3e16787ed0fd2 0x1ffc196ca1b1201) (w 0xcb410285ea86c7 0xb3e2cb82cf06c6 0xcb61dd85b70bdd 0x2dc21b1c7130675)) (q (w 0x2744477870f119a 0x1ac42d8823109ea 0x10741d88657150a 0x78e6a581e286df) (w 0xdce33e877b0cf5 0xdca1bcc52107ed 0x4f44044373860e 0x13941fd8a84827b))) (q (q (w 0x20221bdc7870c12 0x3424404407d80fa 0x2f1c3a9838a870b 0x12540fb4387883a) (w 0xf0c46741f7893a 0x127417043418682 0x17d2170c0071022 0x12441fd868f066e)) (q (w 0x50c28788fb0a82 0x30f402a43918ade 0xafc12a833e8727 0x9646ca8174872b) (w 0x376410384f684b3 0x3512103ce0513a6 0x21d21ccc5c912fa 0x1e8443743a5825e)))) (q (q (q (w 0x296457786768757 0x184c30b8619086e 0xebe4718816875b 0x2d621d9c42f14bd) (w 0x1cd21dbc3f916ba 0xd0438e43bb8736 0x129c08343418816 0x1084040837e820f)) (q (w 0x23243be83408103 0xef6272871c8683 0x15b41a68b1b07e1 0x1d64412883d0a46) (w 0x2f8c1aa8730878b 0xf6e24b8493080a 0x1a321f3c5930df1 0x164c2fc43db87b6))) (q (q (w 0x10dc63184668817 0x1036377878d0c2e 0x1f0c39981510ff1 0x13bc3ab41518fb6) (w 0x5463dd81511ba6 0x186c5d681e90ca1 0x36c2c841e984ee 0x1c044af8277137e)) (q (w 0x1bbc3c6875f109e 0x29624f80a4881f 0x106e4788bd90ee1 0x20544af835b1719) (w 0x16cc2d74427901a 0x281c59d86168853 0x1e344af82770eba 0x205c4ec80fd0dde)))))))) (q (q (q (q (q (q (q (w 0x108c4ce442b89ca 0x284a211cad11646 0xa2410d853b0b16 0x62c4044443883a) (w 0x7860f088088317 0x20220cac1951011 0x6644044085810a 0x8e611c88088333)) (q (w 0x202212fc25f1011 0x20c40441e783ce 0x8c611888088107 0x20220c7c18f1011) (w 0x8bc404425d84ba 0x11363b78808845f 0x2022227c5631011 0x2e9c404445d96b2))) (q (q (w 0x11965ba880888c3 0x202223bcbff1011 0x3084404447d984e 0x125e53f88088927) (w 0x202224fcbf91011 0x31dc40444a38d42 0x12be62f8808894b 0x2022259cc231011)) (q (w 0x63440444b597b6 0x12fe2848808831b 0x2022262ccdf1011 0x32dc40444cd997a) (w 0x1376601880889b7 0xf02273c21d1ab1 0x362440443c1843a 0x13be5a1880889d7)))) (q (q (q (w 0x2022103c21d040d 0x6ec40441eb83d6 0x13f610e89b28377 0x2022281c6831011) (w 0x23944044487890e 0x14a646c88088a13 0x2022296cb531011 0x1a4c40442018402)) (q (w 0x14ce10e87a68a5f 0x202229ccc011011 0xdc44044551920a 0x8e011880886e3) (w 0x20222a9c9091011 0x2814404455b96de 0x159653a88088ac7 0x2022204c4091011))) (q (q (w 0x2aa440445919476 0x168634a88088b3f 0x2022049c0931011 0x307c40445ad92ca) (w 0xa5614a88088b5f 0x20222e0cc1b1011 0xfb440445c799d2 0x87610e826687db)) (q (w 0x2022133c3811011 0x360c40441af835e 0x118e23188088703 0x202228bc5171011) (w 0x179c404455f8abe 0xdfe1bf88088ba3 0x20222e9c6bb1011 0x2fb44044197832e))))) (q (q (q (q (w 0x40608088088bab 0x20222f1c7471011 0x134c40441038206 0x179e37e880889a7) (w 0x20221e6c3cd1011 0xb1c40442418482 0x860108808858f 0x2022073c0e71011)) (q (w 0x20440445598ab2 0x96612c88088103 0x20222f5cc6b1011 0xedc404436f86de) (w 0x7be0f78808876f 0x2042150c2a11011 0x23411545f5800e 0x1e8c329408d811e))) (q (q (w 0x1264396408f8ba2 0x944149816c8ba3 0x19442eb83410e4a 0x1284253833f072a) (w 0x1a3c38887990bea 0x20642b788c90796 0x205440d88130b2e 0xa4e33082a9131e)) (q (w 0x93411b80f70afd 0x23243ba87110222 0x152c27385a90392 0xa4c2e4881b101a) (w 0xda4292872c8527 0x203440e830f0f56 0x206c154898f0526 0x1cfc53842939026)))) (q (q (q (w 0x2a0c3a689eb069a 0x12641d8837b1402 0x126403386088683 0x13941fd852a80cf) (w 0x18642b689e311ea 0x139e24c86db0b36 0xf02292c2750071 0x22540f4452b8a96)) (q (w 0x1c4438a89290f6a 0xcc3f945ff8fc6 0x1a3c305830d0922 0x205416a881906d2) (w 0x2072019c2a9131e 0x203414980330bfe 0xce154898f102a 0x1a3c40c85c90845))) (q (q (w 0x50c40a843b0922 0x1e6438081e88847 0x2764464884f073e 0x263c40a8423103a) (w 0x203414980330552 0x7a60bb89c88067 0x1912149c4cf0a81 0xcc40d4423800e)) (q (w 0x5dc2ad8aea8067 0x1c044f482430292 0x18c32b44cf909e 0x1714298885b07f6) (w 0xc2c35687790fea 0x206406288ad0a16 0xafc15e880d1026 0x165c31d8811099e)))))) (q (q (q (q (q (w 0x1d344ec87070cc2 0x133e01988c90efa 0x203a298c63b0065 0x204c40a881907b6) (w 0x1d342cb85311022 0x133c1e889071192 0x34c573817487b7 0xad40e481e8899f)) (q (w 0x12ec26780db0336 0x1c040a180631122 0x133e29c8277109e 0x7242d9811b0be5) (w 0x293c1cd85b10b4e 0x204c267880f0b26 0x29142bf85f50a96 0x2764383847b101a))) (q (q (w 0xf4448388c90efa 0xcc1ed88151032 0x9d40708ba48237 0xba41edc17f056a) (w 0x46c4f283c085d3 0x12422c44cf8066 0x116641e877111aa 0x9dc18583db0e41)) (q (w 0xe54235828d08b2 0x2324388824b1126 0x1e3442787010dea 0xf6e31d88110dde) (w 0x1a6a2e2c6610c8e 0x181e13a85ff81c2 0x19b436e863b1022 0x21340eb8bad056a)))) (q (q (q (w 0x171443588410de2 0x213c38086f50552 0xcc08d8597099e 0x20540bf814883af) (w 0x774056823a8b8b 0xacc024800d03f6 0x1dc446a8bad055e 0x5e439040ad82fe)) (q (w 0x9dc1858bad0612 0x92c2ec80ad107a 0xbac0e5872083bb 0x92c05685d88477) (w 0x28f42148a4e815b 0x1a92214c83b106e 0x9d40e582b50bfe 0xafc15e842904ee))) (q (q (w 0x235402481c9015a 0x152c2cb817f0ee2 0xaf411d44298496 0x9dc0ee8333057e) (w 0x191c2cb8429107a 0x8ee2fa86610066 0x1bc442685251759 0xaa411d88410853)) (q (w 0x1bd4464877d0e22 0x241c42786b70e02 0x46c377878d07a2 0x46e26781d70bea) (w 0x26fc30585071b25 0x1f720ebc84f0e02 0x142c18687f31a9e 0x1adc0eb82c1018a))))) (q (q (q (q (w 0x14c4408880d109e 0x31608d80330b2e 0x169c2e789b10875 0x20dc1aa83e10736) (w 0xfec52585f5107a 0x188211dc143166e 0x132c4d8814f14c2 0xcc06284cf8876)) (q (w 0x18ec40840c58236 0x191c2cb83da8a4b 0x31440c80330cc2 0xe5415e84588a63) (w 0x2104147824b1126 0x213c37a88c90e22 0x241c11d811a851f 0x14c42a5803307a2))) (q (q (w 0xad4006869a8477 0x1a940bf877104ea 0x10c17581cb0e42 0x77419982bf057a) (w 0x10a413b85f50496 0x50c2fa823b1496 0x191c2cb82a90a62 0x2324388811b0cc2)) (q (w 0x213c35b87010dea 0xcc06286ef0f1a 0x46e097881c818b 0x77640680c50b2e) (w 0xec411a8a7b00ad 0x2064413881c80af 0x77414780c5046b 0x209c1ed41dd8b2e)))) (q (q (q (w 0x1394552423b8c8e 0x82c2d982190282 0x1d740e481110b52 0x9dc40e830f0f42) (w 0x7742a580c5101a 0x82e0ae850c818b 0x8660a18d430555 0x13d4147c4250de5)) (q (w 0x26c46a0853f09f6 0x3140038143158e 0x10c34d40c58066 0x19b415a827501c2) (w 0x31606281dc8557 0xf745568a111039 0x3142a58597025e 0x152c40683c10066))) (q (q (w 0xa3415f82e8825f 0x1bd428589e911aa 0x180a0eec84f0e02 0x172c20983a909ba) (w 0x1ddc4578de485d3 0x20607b80808753 0x314097852b0afe 0x264c648412f8552)) (q (w 0xba46a0809d0436 0x4bc019854b083a 0xd0a04ec52b018a 0x97c6e483070c5a) (w 0x2a2c0e4851b05d6 0x46c55685c913a6 0x152c2cb884f0d6e 0x314019880d04ee))))))) (q (q (q (q (q (q (w 0x50426383e08237 0x16a42d885b30736 0x207448387a10392 0x9dc07b839907a2) (w 0x20342bf880f06aa 0xcc08d85f5102a 0x4be2a5809d018a 0x38408b80010d8d)) (q (w 0x1b64397804301be 0xad20a0c84f0d6e 0x2b1436e866d0c0e 0x205440e880f02fe) (w 0x1c0437a88c90e22 0x27431d8811109e 0x9dc06282070066 0x4bc10dc54b101a))) (q (q (w 0xe40bf827485d3 0x1c042e28815101e 0x20342fa884f0d6e 0xe6174809d025e) (w 0x27641e8d8b106d 0xe8a08dc21b0235 0x31401c811b0286 0x126407740338066)) (q (w 0x204a01cc81b1026 0x18fc01940c581de 0x2044154803881df 0x4cc40e411b81de) (w 0x1eb4406881903ae 0x204408d85971036 0x6d2077c2a901de 0x2eb41858309034a)))) (q (q (q (w 0x213c380836913d2 0xc2c021411b84ee 0x61c370869f0da6 0x37c2bd861f0292) (w 0x1b6c383870101c2 0x276442786d90b36 0x4ce24c812f84ee 0x3bc2fa854f1026)) (q (w 0x2064154881b0f5a 0x20720a4c033101a 0x124423989b50876 0x276436c812f073e) (w 0x9dc15487ad0bea 0x20640a4812f901a 0x3bc019854f1036 0x93438c806681df))) (q (q (w 0x12645b2881d0b92 0xaa440d87ad06c2 0x1cb440e40679026 0x3720a4c49909ce) (w 0x23a0c3c073071a 0x61c40e835b061e 0x15fc073849901ee 0x1eb440980670bea)) (q (w 0x372033c2a91036 0x23e039850f0ab2 0x114c25583c90751 0x2d941b1890d0e22) (w 0x20741ad87e3061e 0x165c33787dd011e 0x23e13b881b0bca 0x1ba4158816b03b5))))) (q (q (q (q (w 0x239c00986a90dc6 0x4540898929115e 0x1dfc3e881f30e22 0x165c04787f3061a) (w 0x23e13b881b0a9e 0x53c21784871411 0x1bca06ec0070286 0x37606e866f0af2)) (q (w 0x2034033808f0286 0xcc154881b0f5a 0x11c3ba406781de 0x89c0b682250d52) (w 0xc2c1848bad058a 0x229c38080e101be 0x9dc42786d90bea 0x2064406846b0496))) (q (q (w 0x23e154881b0f5a 0x1c0435b821f0e91 0x19a073c30f0e36 0x1f8c40e408f811e) (w 0x2324388881b049a 0xad2077c08f101a 0x1522089c0e102fa 0x45c09480c3058a)) (q (w 0x44c35186a90d8a 0x1cbc17580430396 0x10f430c8343060e 0x1adc3c686170c26) (w 0x165c42786ef0e02 0x151413b85f50a9e 0x23c0338033040e 0x2072047c80d01de)))) (q (q (q (w 0x263c061c84f01ce 0x203403382a9011e 0x23e12585f080cf 0xce019863900cd) (w 0x103a033c2190799 0x206440884910ade 0x20344c78039018a 0xcc154881b102a)) (q (w 0x3be1a384c8818b 0x11c44cf85ed0aa9 0x141438e86d50fe6 0x20643af83ad09ca) (w 0x1bbc3c6895f0c2e 0xc3c21581a6822b 0x204c40c8115103a 0xcc4068277102a))) (q (q (w 0x316062863b1022 0xc3c1a983370281 0x151c30986231032 0x17d413b86ef0f1a) (w 0x207421a83ac822b 0x151c13b8129022a 0x205c40a880d08f6 0xcc377878d018a)) (q (w 0x212c16d8868818b 0x1d34430887110e6 0x205a08ac8c90efa 0x151c40a416b8066) (w 0x1f3c435416b82d6 0x13e40b583ac82db 0x31401986ef0f1a 0x1f720b5c80d04ee)))))) (q (q (q (q (q (w 0x3e2030c81d00c2 0x6dc0bec81d061e 0x314464871100c2 0x206a030c16b101a) (w 0x61e46487110bae 0x6960198067084d 0x69e377878d084d 0xe740c185710161)) (q (w 0x1c142aa875d122e 0x160c020830f140e 0x151c30b880f103a 0x3f43af88c90f52) (w 0x1e3413b85f513b2 0x205c40a88190dde 0x1bbc3c680c5034a 0xcc030816b101a))) (q (q (w 0x1b5c13c888c80c3 0xcc45d640b19376 0x9dc361817f0ff6 0x1bc1f98836818b) (w 0xd341cd83df07f6 0x148c5038943037a 0x20fc420884502fe 0x23243be883d0eb2)) (q (w 0x1bbc3af884f0dea 0x18401989d901fa 0x8ec2b4418382d6 0x232438882a910e2) (w 0x60c0b580610066 0x74c06283aa834b 0xaac2fa40c584ee 0x694073830f02fe)))) (q (q (q (w 0x9dc062887510d2 0x1adc030816b0306 0xcc42786f50e02 0x29cc49b8a8880c3) (w 0x153c395811a82d7 0x18440686390307 0x204c0998818834b 0x153c154881b131e)) (q (w 0x69440685f500c2 0x2064097881a8267 0x18431c8132825f 0x4cc267812e8267) (w 0x6d60d280610a9e 0x694030854f025d 0x10940a7412f8266 0x14fc2a084cb0982))) (q (q (w 0x2074187891709ca 0x4cc09788171032 0x6940a181b5101a 0x4be01988c90f52) (w 0x18405bc639016d 0x1122030c12f0552 0x36d409d845f0196 0x5e44dc41338a0a)) (q (w 0x380c184830b01be 0x1f0436180470336 0x1bd440b83af03a6 0x213c38082770226) (w 0x206412585f50066 0x11e030812f101a 0x392030c4570f49 0x1a9401d86bd0932))))) (q (q (q (q (w 0x61c3ef830b0486 0x213c38088e70026 0x4e02382770db2 0x3dc2b68cc505f5) (w 0x17d42bf838d0caa 0x185c21b80af0026 0x186430f854702f6 0x205c40989dd102a)) (q (w 0x1e64154898f0db2 0x239c377878d1192 0xcc023884f0e02 0x39640682771036) (w 0x60c2bf80f70bc5 0x213c38088e702ee 0x9dc40d8033008e 0x1d9425480ec825f))) (q (q (w 0x1cc09780e502a6 0x263c409880d008e 0x178a072c81b0552 0x239c3ef81770486) (w 0x53402e40ed8066 0x3b4439886d0a8e 0x19842f281870616 0x1d7c427870100e6)) (q (w 0x1bbc3c689d901fa 0x11c019880d04ee 0x21a076c80d0306 0x11c07680878286) (w 0x12a400940e581ca 0x1f044df80ab0076 0xc2442787011036 0x91c121880d06d2)))) (q (q (q (w 0x205c154898f13d2 0x4e0728033008e 0x205c13b88c50d85 0xe3424c86db0c32) (w 0x263c40980130bea 0x394406881b0552 0x143c6a340138066 0x273c3bf87c50fe6)) (q (w 0x23243888013010e 0xaa4406898f1036 0x62009c0e5008e 0x2acc2c040878932) (w 0x73412288d48157 0x3b6139814c81cb 0x191c097c0731301 0x3b2009c013008e))) (q (q (w 0x213c35b854705e2 0x9dc4ec80fd0ebe 0x3b615f86ef0f1a 0x77434d83310085) (w 0x18ec40880e104ea 0x1bd40bf82b50cda 0x9dc42786b70e02 0xcc00981a681c3)) (q (w 0x3b6076886e8277 0x90c0e48c310045 0x8e076879b0f42 0x1c44562805d0235) (w 0x8c4ec80fd1192 0xaa44068277074a 0xcc00980470bca 0x822011c13b0c8e))))))))) (q (q (q (q (q (q (q (q (w 0x1c4419d89e9062a 0x176377875f1192 0x17415e82bf1ad5 0x20f4422817f01ca) (w 0x11c2f2883f0eb2 0x1bbc3af884f0dea 0x39a02ec0330026 0x31443a886901c2)) (q (w 0x4ec323802300ba 0x4c42786f50e02 0x1b2408b405d8066 0x504382875d0522) (w 0x10f40208355061e 0x73c3098617101e 0x15fc2a3812903de 0xaa440e881508f6))) (q (q (w 0x205c2fa8143008e 0x3f4377878d00ba 0x9dc019801313b2 0x1c0440680c5101a) (w 0x205c009884f0dea 0x4c21340418066 0x10402383a30066 0x8c0a186ef0f1a)) (q (w 0x27420e83c48047 0x11c02082a90eb2 0xcc00986ef0ebe 0x10602e85f50046) (w 0x19b402182750d35 0x21a4073830f02fe 0x9dc08980c510ea 0x8c02e85f50082)))) (q (q (q (w 0x213c37a87010d6e 0x2c6a011c0330026 0xde41fa834d15ca 0xaa40cf40418a42) (w 0x23ac58e40438026 0x3dc69d405d8a42 0x10c406409d885e 0x3162e885f48087)) (q (w 0x204a070c66f0de5 0x206c40e80c501ba 0x11c01182a9131e 0x31602181430026) (w 0x77a06eca5b0af9 0x1c00982a91072 0x4c16180c30086 0x2032073c81b018a))) (q (q (w 0x4c06282c30186 0x34ec21787d68187 0x21cc37682430492 0x39c061884310f6) (w 0x4c0218143018a 0x8a009c0470066 0x142a009c0130c72 0x1df412183cb040a)) (q (w 0x190c46483851022 0x205440d881304d2 0x1984009880b1032 0x8e2a580570b2e) (w 0x202c40d80991025 0x8e01180338026 0x10e00986411015 0x4c40540238046))))) (q (q (q (q (w 0x11c31e8022808f 0x15e1a480ee8047 0x202c01a82691025 0x202c31e80230026) (w 0x19fa011c0430026 0x11c01180210c86 0x1e6c4d182ce8133 0x1f140be80f90c16)) (q (w 0x1df404c806315d6 0x203442788c90e36 0x11c31e80231036 0x1bcc0ad814e8133) (w 0x8c04c83b10946 0x30e00d82d68133 0xc34373815b0fe5 0x30c031829b0c16))) (q (q (w 0x15bc3af8c4b02ee 0x205c40a88190dde 0x264011881b101a 0x11ba061c0470c7a) (w 0x15bc3798aeb0722 0x18c14940c59032 0x23243be80c5083e 0x50c033881b102a)) (q (w 0x10c01180990186 0x11404283408047 0xb744e240679036 0x90c0e48067103a) (w 0x20441c280851392 0x11c3218045032e 0x155a033c80d1036 0xaec1b74099883a)))) (q (q (q (w 0xc3c0f184e5121a 0x8404c881d06b6 0x20340338813083a 0x152c02380231036) (w 0xed2033c0470c7a 0xfdc1cd859d0b66 0x49a04cc41d0716 0x298c44584f901ae)) (q (w 0x1ac0fa84eb02ea 0x18c20e84770b32 0x3f404c84a50106 0x205c40a854713b2) (w 0x8c02380670066 0x1eac27281e28107 0x1074041881d061e 0x8c40d8033101a))) (q (q (w 0x10c023863d00ce 0x20e20e829280cf 0xd404cc0451025 0x2c7c505814e8187) (w 0x30c20e809d11fa 0x31600381431036 0x23f42a080f5029d 0x314019841d013a)) (q (w 0x19c40581430046 0x4c40586410026 0x8e009880b0c7a 0x112c0c440338a56) (w 0x564394802d021a 0x41c01880eb1322 0x1bc40982691166 0x5dc47185b7144e)))))) (q (q (q (q (q (w 0x23c1fd87f30d5a 0xb3439b877d0dea 0xc2418582bb0dce 0x213c2b788a9133e) (w 0x11ac11a81d31192 0x205c40a824b1126 0x8c40c881b101a 0x380a033c0470066)) (q (w 0x1882047c46b0302 0x15bc23783911236 0x206c40a824b0186 0x23243be81431032) (w 0x8c019804700ce 0x144404b87c48067 0x19bc37387dd05c6 0x1f12033c8c91036))) (q (q (w 0xcf43ee8249128a 0x19c3f9830d028e 0x203440d8023083a 0x2042033c8c90e22) (w 0x1d4440d864306f6 0x204c009880b07a2 0x28d204bc03300ce 0x20443f283fb0776)) (q (w 0x19c40980450c86 0x202c40d8033102a 0x25c40b81d30026 0x2072033c80d0046) (w 0x298c58f8a0b02aa 0x2034061841d11fa 0x17d40a180331036 0x4c033880b000e)))) (q (q (q (w 0x25403788a0812f 0x203440b80c30106 0x1bd40a180331036 0x202c0118097109e) (w 0x8e021801300ce 0x246c0a782150c41 0x18f402340338286 0x10c2011c02300cf)) (q (w 0xf9c70340958432 0x11c409863d0046 0x169c35f8b60812f 0x8e40e181e10736) (w 0x3160bb82431b0e 0x1e6c285820513d1 0x204445c8ac7018a 0x840f580090c86))) (q (q (w 0x206c2a580970b2e 0x23243be8819101e 0x1a1445a880d102a 0x381a062c023008e) (w 0x203c06288170986 0x22d440c88151036 0x19c01180470d0a 0x1b9c312868e808f)) (q (w 0x22541b940c59036 0x1bbc27c889312de 0x203440c82350d0a 0x11c04b881b102a) (w 0x1f12023c04300ce 0x7d4026409786a2 0x171c0cb829504b2 0x58c00280030b5e))))) (q (q (q (q (w 0x4c40580eb0062 0x164c13480910286 0x204c522847b0afe 0x8c02380131016) (w 0x6dc06240039036 0xc02388150bea 0xc3be865c8007 0x15bc011880f1192)) (q (w 0x25a001c81b102a 0xa023c80f17b2 0x202c31e88190086 0x65c16340038026) (w 0xfec5bd89c2809b 0xc565817504c6 0x3ac0b18005050a 0x114009880b0062))) (q (q (w 0x19bc40980131016 0xc6021881b0006 0x18204bc3b30005 0x166c122830907fa) (w 0xda42fc86d50db6 0x134409881b13d2 0x204c3658061808a 0x206c0018815012e)) (q (w 0x203c40680131016 0x25e01886e70046 0x351c40986cb0075 0xc3c40e8d630a26) (w 0x206c4f483690486 0x203404b803b8dce 0x2052018c0310006 0x202c40d800300c2)))) (q (q (q (w 0x8c407880d0026 0x57440986cb0dce 0xa030c03102b2 0xc40ac80610076) (w 0x2dec2fc4031901a 0x101c009880b1026 0x203c001866f1026 0xee01887c50046)) (q (w 0x11425783291025 0x13dc25f85e30812 0x90c183881d12d2 0x1b9c4f48369158a) (w 0xc46487110076 0x2034009880b1036 0x129c25087608077 0x17e416482cd0616))) (q (q (w 0x206c171823f0a16 0x203c40984070492 0x203401187c517b2 0x19bc37382e280c3) (w 0x1f14001803b00c2 0x112018c0430062 0x57c2bc403b809a 0xec030c813009b)) (q (w 0x205c0c28e068077 0x2054407880d0622 0x1b7c1668685116a 0x202c01d87c504a6) (w 0x1c4440d80030026 0x8c1b486e71192 0xb7c39440978a96 0x19a427984f10b86))))))) (q (q (q (q (q (q (w 0x25c40e835b1356 0x276449d88150bca 0x1bbc44a8685116a 0xec3e2824f0d5a) (w 0xc009880b0dce 0xda416682c90a16 0x190440d880d061a 0x4c40580310fe6)) (q (w 0x1b541fe81c4812f 0x204c5118da90dfe 0x9143e286ad009a 0x1d4416482cd0492) (w 0xc1e883690a16 0x203c406830d1036 0xda206bc7f30046 0xc3404b80d70dce))) (q (q (w 0xc640680310fe6 0xc01d80e10afd 0xc4009880b1036 0x291404e814e8077) (w 0xea04bc1430006 0x4c40580970c82 0x13c177403b8062 0x1d411481c3066a)) (q (w 0x38c360800103a2 0x1d0c37a8af9015e 0x4c1e8884f0f02 0x11424c800b0bea) (w 0x4c405881b1026 0x17d4011880f101a 0x3ec40a803b0062 0x19bc02686f28003)))) (q (q (q (w 0x601880030002 0x29140a783b30c41 0x10c01880030002 0x3fc05a400180ce) (w 0x4e16482028007 0x2142011c7251691 0xc642387f90d16 0x21bc43a8c5d0e09)) (q (w 0x10e17380008077 0x12b2027c4d71501 0xdf40d6864d069e 0x3ec27684e90be6) (w 0x287c43f868d17c6 0x4b449e8d79080a 0x1ce43c28ac90a3e 0x1a14388874d0efa))) (q (q (w 0xec423d80011192 0x16c42d98b4d0736 0x1cf42a588ed04ce 0x11ec28540678002) (w 0xc1c2b281210486 0x439e82fd060a 0x17cc12e876a812f 0x232404b877d192a)) (q (w 0xec400082431032 0x16c429c85b30472 0x152c47684d304ce 0x19e00080670e7a) (w 0x41d8854b013d 0x40278abc812f 0x31c33a80d4809f 0x13e000804f16ee))))) (q (q (q (q (w 0x1dac004849302e9 0x160c000873d07c2 0xcf4388894b101e 0xc7c2b281230486) (w 0x13c17e8305060e 0xe6c23d863b1022 0x7ac2d88539169a 0x1cf42a588ed04ce)) (q (w 0x18f4000809700ce 0x2e44606406780ce 0x141421f8b30813f 0x35e000832515ba) (w 0xe6c45887350fa5 0x22f41fd83f10bd6 0x383c54b84e50e3a 0x1d3448e8ab50bb6))) (q (q (w 0x38e00086451192 0xfe42ed84d7152d 0x18c41b580850b3e 0x48c6068b310012) (w 0x40f3805305ee 0xefc1898a9881cf 0x175c076c31708ce 0x21c40b6857710ae)) (q (w 0x20c443588771006 0x1a1445a88c90e22 0x3bc071881281df 0x198432280d701ce) (w 0x403381c900a6 0x1c9c2ed868081c7 0x2b742828db5123a 0x3d60008121064a)))) (q (q (q (w 0xc1c5f1851f06d1 0x9b454b82ff09ca 0x151c42b840d0b66 0x3e600088c90e9a) (w 0x288c07fc26117c5 0x1ffc42487df0bae 0x2ad407c882d10da 0x3e6464874d0e22)) (q (w 0x1db4665889b1431 0x2a5c4f584e50a02 0x18442d9839b086e 0x1e342a3885708ce) (w 0xa9c40a81c90dde 0x2cc400486190c62 0xbdc0918caf181a 0x72406b80ef01f2))) (q (q (w 0x175a06bc0010cc2 0x20ac43289550eaa 0x2042077c7990e22 0x3bc06b80398072) (w 0x35e33081151192 0x14146da8aab1629 0x484192841515ba 0x3fc3ef40f98002)) (q (w 0x19c07180d681ff 0x35e00081e700a6 0x35c23d80f501f1 0x18c0f440d780ce) (w 0x20b441787c9110a 0x3bc56482c303f2 0x22d4464871100d2 0x206c23d8a8d0d0a)))))) (q (q (q (q (q (w 0xb2463740e38002 0x142c1b485d704aa 0x16e433c897b060e 0x446487110b66) (w 0x95428f81fe81eb 0x3d42f78c33143e 0x2214521832d002e 0x22d4464877d0ade)) (q (w 0x5e2a386850d5e 0x1ffc42480ff0bad 0x206c0838017105a 0x2d34464874d0e22) (w 0x128416c40178002 0x15dc5118019062e 0x200c564816d0bae 0x20c4426886b10ee))) (q (q (w 0x1d3438880ef002e 0x2a3434288b51192 0x2d3423d8661022a 0x35c5a680e30002) (w 0x2200bc00100ce 0xd341fc887d010a 0x151c2338a430736 0x79c0e48685116a)) (q (w 0x16d443d40198002 0x1a9c40340d790da 0x20bc43988750d22 0x2a7a071c8c90f32) (w 0xe542eb81071b66 0x64416885f10de 0x23243d4871101ae 0x16ec3b040198392)))) (q (q (q (w 0x215c4c185770632 0x5b42eb84a1094e 0x21ac431887710f2 0x38c00c88310ece) (w 0x22d446487110c8a 0x6621181c90d0a 0x2122077c5b51039 0x2064077886f08d2)) (q (w 0x3fe06b887681eb 0xf5c41683951b65 0x41c40e85b5153e 0x41e46487a90e22) (w 0x41c0b68c970e2d 0x1fcc0908989086e 0x407180ff01ea 0x217c23a885681eb))) (q (q (w 0x20542618818820f 0x41c07a85f5101e 0x79c00c80e301fe 0x434288b50392) (w 0x5dc44282e48033 0xc045bb81210b5a 0x2324388829d060e 0x206c0718685116a)) (q (w 0x191400380670032 0x1a207ac001002e 0x191400380f51592 0x19c00c88c90e22) (w 0x199a07ac001002e 0xa7418383010242 0x38c00c88c90e22 0x130c40a40198002))))) (q (q (q (q (w 0x22d400c85f5101e 0x206440d80e30d0a 0x5e033801701ea 0x2d2c18284610bd1) (w 0x139409c40198002 0xe6c441888100c6 0x72440b88150e6a 0x29dc23d816b00ae)) (q (w 0x400b80670c76 0x3bc40a40f59026 0x41e2a3886e81df 0x205c077c0ef1031) (w 0x3d40e480670227 0x45613e800081eb 0x208bc27f0001 0xc74000411b863e))) (q (q (w 0x4b639e8000824f 0x2092c1250001 0x48400041238246 0x4e617c80008243) (w 0x209dc2f50001 0xbf400041198232 0x51e18080008283 0x20a6c3030001)) (q (w 0xc94000415385fe 0x566182800082ab 0x20aec04304f5 0x79c000405380a6) (w 0x58e140800082bf 0x20b5c2f30001 0xc84000416d8646 0x5ee17b800082f3)))) (q (q (q (w 0x20beca150001 0x354000418195c2 0x60e5bb800081ab 0x20c2c4610001) (w 0x2fa4000418797d6 0x66e02182ac8313 0x202cc0590001 0x8cc000419f9876)) (q (w 0x69e5a68000834b 0x20dac9a70001 0x325400041bd97ee 0x72e02181d8838b) (w 0x33920e7cbf50001 0x131400041d18086 0x75e29b800083a7 0x20ecc4cd0001))) (q (q (w 0x13bc00041db89b6 0x1a6034800083bb 0x20efcd810001 0x32b400041e189fa) (w 0x79e4bd800083c7 0x20f4c52d0001 0x14bc00041ef8402 0x7d6489800083e7)) (q (w 0x20fccca50001 0x14cc00041ff9b82 0x80e47680008403 0x2102c5510001) (w 0x2f3c00042078aa6 0x86615b8000842b 0x210dc5db0001 0x2b74000421f8596)))))))) (q (q (q (q (q (q (w 0x8a667e8000844f 0x2119c5650001 0x2af400042358b22 0x7960f280008477) (w 0x2127ca8d0001 0x83400040938126 0x95657e8000841b 0x212cca790001)) (q (w 0x284000426184ce 0x6be0d780008143 0x2015c02b0001 0x145c000426388c6) (w 0x9ce1f2800084cf 0x213acb4b0001 0x10c30a42778baa 0x40608080008087))) (q (q (w 0x213dc62b0001 0x134c00041038206 0x9fe6f6800084fb 0x2140c3d50001) (w 0x21f400040e981d2 0xa4620a8000850b 0x203cc0790001 0x23fc00042938e82)) (q (w 0xa5603388168003 0xe6c33e817b09c1 0x215c27284670b66 0x203c40a8be30a8e) (w 0x3d40e488c90e9a 0x3bc40c8813052a 0x2072077c1c9052a 0x1cd42da839b0522)))) (q (q (q (w 0x206440b847b102a 0x3be03381c901de 0xa6a07ac44d02e9 0x79c18380f500c6) (w 0x18ec539821b033e 0x124c14d419f849e 0x6040f38175060e 0x204c0048be309ca)) (q (w 0x4940918819101e 0x93c23d819f0032 0x606464874d034e 0x16613a805901e9) (w 0x281c031839b076d 0x205c42e85470f8a 0x206440a8813103a 0x1a1435788c90efa))) (q (q (w 0x19c00b80ef0302 0x2004234884a833f 0x5bc40941a790ea 0x6040cf80190242) (w 0x5be033801701de 0x2074090854704e5 0x206440b847b102a 0x5c077818102de)) (q (w 0x232434287a90d5e 0x51443d401780ce 0x9742e040ef90e6 0xc63468030828b) (w 0xae20b7c6430055 0xda427182bb005e 0x119c0bb83070736 0x22244b087b902a6))))) (q (q (q (q (w 0x9a413f812310c2 0x72440c816f04ee 0x190c22d402f82be 0x606134800502be) (w 0x102a0cfccaf0571 0x190c0cf80eb127e 0x14c0c0813902f6 0x35a0cfc269032a)) (q (w 0xc40d384171bc6 0x60409086430fe6 0x206446487a9033e 0x190c42940318392) (w 0x218442f80d78986 0x21944238685116a 0x2064033802f0062 0x48c0ac402f802e))) (q (q (w 0x6c0b7827f0012 0x1dac37c8e068063 0x9a40ca89c900fa 0x211c06b88608303) (w 0x22d40c0886510be 0xbc01888190d0a 0x5c31e8067002e 0x54c06c881c805f)) (q (w 0x11ec0908819044e 0x72401840d79036 0x151c261840d101e 0x206440d80d704da) (w 0x22d423d8121102e 0xbc40a85f50d0a 0x5c31e8067002e 0x87c12f8376802f)))) (q (q (q (w 0x40408d864502ea 0x10642c785e6805f 0x35ba018c21f15b6 0x35458485e7088a) (w 0x1e1c3f284e507f6 0x5d401888111036 0x1d3413b8101024e 0x32419540319192)) (q (w 0x77c1518645088e 0x9dc01783070062 0xef2017c01702a6 0x11041fb84df07f6) (w 0x97c2d0403186d6 0xd2c018864480cf 0x2140d98ba1074e 0xbe00b802f0063))) (q (q (w 0x206a064c93d06d1 0x35e408847f0932 0xee412f837709c1 0x4b408d8ae302ea) (w 0x32141a540d982be 0x97c103858f161a 0x2624220812702ea 0x54c06c815f025a)) (q (w 0x11b462d41818202 0xcba0cfc12d060e 0x3640c0819f02e2 0x10dc1e8874301ae) (w 0xc1c064802f1312 0x57c00b810102a6 0xfec078402f825a 0x1914042836b07ee)))))) (q (q (q (q (w 0x19c0d9817517a2 0x19e00b8101010a 0x332c01b84bd053d 0x90c07b885502ce) (w 0x2ee440b403782be 0x19ec21b8619102a 0x12cc4b684d5091e 0x1e345e88365006e)) (q (w 0x57c09180090dde 0x1914096817b0242 0x215c40b40d7802e 0x35c5f985b3102a) (w 0x35e096817b0392 0x20541ad874b102d 0x944088491091e 0x63425985150f76))) (q (q (w 0x23243a6825f028a 0xcfa012c6ef0f1a 0x316c0a2c243131e 0x5c08080d7004a) (w 0x2403388c90e22 0x5ec090815f0246 0x15dc0764025825a 0x3243fe885713fe)) (q (w 0x217c430893d12c2 0x22d4012882b10ca 0x48446486850e22 0x72400b85e5005e) (w 0x23ac1a54025825a 0xbe04285210366 0x123c1f783e906fd 0x262423e8645145e)))) (q (q (w 0x31c08b81cf01aa 0x57c00b8277173e 0x4b4012816b0272 0x9409c803100cf) (w 0x25842064031802e 0x1f405140c990c2 0x1c740b2875707f6 0x1b427280371432)) (q (w 0x2b8c5e88489091a 0x5ac0c480f9145a 0x2624141829902e2 0x4e40af800508b6) (w 0xde09688c90e9a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139100167577754),(1,1139547611096916113),(3,1761313),(7,58830784421895),(9,37481165011053486778228783),(11,131956832206894),(12,8634004068086276374574),(13,1695883),(16,1058469619772219438),(17,3099395317540793491503),(18,614087780985137555549582639136),(21,117661637206151),(23,72846267097942196552261678),(24,5030607101831169210280268389531680),(25,139103322103841),(26,1008920128266493985),(27,23112760260768944465659015901847325466017105559584),(28,9150666047630171619360),(29,76170960747889306391732262),(30,132503030833198),(31,4381532852081048213366829793575056),(32,7261726632733512506316498951528486),(33,1342132619454013450),(34,1035928528602734689),(35,62264992881410568043757615),(38,132506251894929),(39,9335119966021365424298),(41,11611234350),(42,15100772385),(43,1139547611030438101),(44,93468824289326),(46,623997044324487281514292871375),(47,68010047315152665858064526),(48,132501419991136),(49,113809185431598),(50,7261870192064704909931283600498710),(51,614087780985137551698808913952),(52,1441245343005392928),(57,139104395567159),(60,129202952192046),(61,6774564996098088503714114320130071),(63,1035941169899167766),(64,1085481321864765486),(65,1085491219147260046),(66,113809051148334),(67,9334597490184097824800),(69,13873086586891230036024),(70,11142198237931459846161),(71,747771098652333547634081218592),(72,1117024664418910255),(73,9731162145),(74,136904298848289),(75,129208052998190),(76,1035951071879544953),(78,1085491215993020462),(79,626470204061502300143027060882),(80,453139555692417297216544383126),(82,66526292402201),(85,36271907132028932963270696),(86,6491138687270960293936908026175535),(88,4125806661722748463916186885165013367534190598),(90,139104932995244),(91,1080990916376125472),(94,117659959230487),(97,8486511194034660122657),(98,1116976278055739479),(100,70730646958620698483245098),(102,9187564032779678744752),(103,1396182408629755942),(105,75263602079690012673384598),(106,14765670547),(108,5132063720828739707489679702179886),(110,37783064406563713448386600),(112,1085491215523250209),(113,76171477301774766809989226),(114,11142315362309238022189),(115,42041865998561619045310321842992668718),(116,12147990675),(119,896344759919890009515996299306),(120,1135030261869314080),(121,623996742093032377855052742828),(122,810742502336348206),(123,132503030603822),(126,3416427),(127,76171477301772560404144170),(128,1085493966248714286),(129,10469359649),(131,1135033558256935011),(135,9150404784419716735063),(137,1135039063198056490),(138,12282405043),(139,12148170899),(140,10537361555),(141,16980091061),(142,14315236417675976892448),(143,8634089654073798426781),(144,1286299),(145,1269907),(146,1269899),(147,12685058205),(149,563003281882980378),(150,15771983918),(151,139104395132983),(153,76472454143853544401485977),(156,12013887643),(157,12685041819),(158,1085497266796634158),(159,1139547061341659341),(160,12617924778),(162,1441288232415666208),(163,12617859226),(164,8892389055967399698488),(165,134704537428114),(166,103366039781530),(167,10201727009),(168,58491143595842385560922584426161643552),(169,12617924762),(170,16980091037),(172,11946770586),(173,123708950945945),(174,1378131176279400466),(175,11476754478),(177,12282388627),(182,16980091053),(183,13893034119),(188,12684992669),(189,12684976283),(190,16443154602),(193,12617859219),(194,100065894031406),(195,6936795525814429106322),(197,100616656707630),(199,127004935774254),(200,36574175475925384050245657),(201,14020088508102268911645),(202,100616522227758),(203,824250549150687278),(204,127004801294382),(205,168229104672791),(206,37480648475195075696345126),(210,14765670557),(212,132505379938449),(215,9298217453630516314158),(218,12416622746),(219,15100747921),(221,8892037792791872495662),(222,12416622762),(224,1139543212648169641),(225,463918595677175822),(226,100617327837352),(227,75264524574524632911257745),(229,1918668573440794230794),(231,13557530771),(232,91284894117780385517895718),(233,139103992782894),(235,139100369076378),(236,103365704048686),(237,96768433020974),(238,846777345595457582),(240,1053940179675463727),(241,103366509641898),(242,132506923581613),(243,103366308298922),(244,129205233991726),(245,129207784005678),(246,121504424468540),(247,129204562903086),(248,1139547611097399503),(249,1058470168857100334),(250,128656686112915),(251,7708226811039945298484965820522553),(252,100616723824797),(255,12684951709),(256,1053945678844493871),(257,129758144512046),(258,1139543212648316974),(259,9298244509318241452078),(260,59485386977857125768472550465236992038),(261,136904298438801),(262,139103321907373),(264,1053957225595887754),(266,12617703571),(267,1135037413930401981),(268,100616723816602),(269,1080994218401956022),(270,76473708761182572010143791),(271,14765711507),(275,16980000925),(276,16980091048),(278,123323420671536547729367072),(279,97318256042030),(280,97318255845422),(281,103915661254702),(282,8892154900677513232430),(283,9335169526511544172698),(284,96768433111086),(285,100066967896210),(286,100615582834826),(287,436892599731879950),(288,1008903634651824161),(294,96723400707168341942788128),(297,14316114619603850887185),(298,15100805277),(300,139104597278877),(301,1010265462141119308210408906784),(302,97318121644078),(303,132503030800430),(304,1135039063265132590),(305,129202750808110),(307,139103321825326),(312,1121528813467205789),(314,12148097178),(315,94018043166766),(317,15101214877),(318,1058470169528295470),(319,100617327558790),(320,1139534411521564825),(322,14430060691),(324,9187564042676491460815),(325,1085491220020134100),(327,1013426478417936417),(329,1139511322582794408),(331,139103926231200),(333,131951059501088),(334,792357794184438938088222720032),(336,1040448076047851566),(338,75264192573692292235722913),(355,1085458779393286190),(360,36269877760486248263516184),(361,12685025312),(362,9335137998007966294048),(368,544997682620997665),(374,1134973634135023676),(403,76473708761182023395762382),(412,4464634540573118095392),(413,175925887434784),(414,175925887369248),(429,16913465461),(435,8560329705973458714759),(436,4026990624),(440,72846304045474638944608302),(442,1035947225669755014),(443,1139543211708489904),(448,932341891030114350),(451,623996742093032377857737351310),(452,9298244509318174343337),(457,123705796804641),(458,1441214006856851488),(465,136905372737696),(483,37783396483989687744757812),(486,113809922834465),(488,428),(489,114912522731674),(491,563016481458970684),(492,15906554061),(497,1504246261309063182),(502,8892371099300633321518),(511,1837530776011939919),(512,123323420671523352985853984),(513,63145794518837056316774199828863746096),(518,693613173064220714),(520,463901001343385614),(525,8855364976075572961327),(529,136354878373921),(538,16980353057),(545,76171514199766513856815311),(551,8892380109248801128494),(552,8634044613675988443274),(554,9187564045424129376432),(557,8634040110076361064586),(558,8486322022506594091054),(562,1040428282355720238),(563,58830449360938),(565,62126165450784),(566,11878760480),(571,9335169526511208603694),(573,15033663521),(574,132503232192558),(575,12618608887587232473170),(576,1540279456911474710),(577,1540279456911376406),(578,1540278906820018198),(585,765704855117422638),(587,792727003308638254),(589,7895909108658951888924),(591,101716235460654),(600,7785300018),(601,96767157788718),(602,128104447197230),(605,136903761952921),(615,139104932864033),(629,1085468126920122414),(635,1139543212648005808),(641,1040428280677720110),(643,139103321661585),(644,8597218666330316947502),(645,4026925088),(648,124528251687765581783891993),(652,3948067150369521066031),(656,132505379938511),(657,13208332681418425950255),(658,2039894),(660,569514684466392648589430013998),(666,1085497266461343889),(670,72846488553457116522037415),(685,932341891030196270),(686,139102315036705),(687,72846525437937515333238830),(689,1085494515199189038),(698,76473708666594335317909675),(699,13208413748962376736809),(703,15033565217),(705,126457662332999),(707,9335043359741346840601),(713,131955220553809),(725,1139540461721452699),(745,1085496714423746606),(747,1441218405239021600),(748,1441214007192518703),(750,1657386792527724591),(755,1085495067505139758),(761,1657386792527724592),(762,704545),(763,136354274148449),(764,1117015858796429344),(784,10470228001),(786,136349643120727),(793,1139547061341356205),(808,1693419988130267192),(809,1693419988130136120),(817,4612212999513684181024),(818,9150666024530091565088),(819,16912711741),(821,1711436585662906428),(823,132506251927705),(834,424),(835,68727597793372),(836,1117024661198209056),(838,508960090113040416),(843,1441214007192444960),(846,9150638971599333326908),(852,222652312666118),(853,224851335921670),(854,224853617901608),(855,3481963),(858,5111781306087448420074736876699680),(860,1751943688910684175),(872,3350817),(874,53332488683552),(876,30790016974870),(882,164380478373928),(883,16644243513),(887,420),(889,10470162465),(890,3547439),(891,3186995),(893,2213825487468602064910),(896,3547447),(897,5903665253400881897533),(898,58830784872486),(901,132506252378321),(902,68722698223645),(907,7785431122),(909,3547457),(910,53332488618016),(913,218258695880776),(916,224306009833544),(918,68727597629496),(923,26391433527334),(929,3514711),(935,136351656149024),(936,3514721),(941,114857251139413282717876284),(943,3449191),(945,61964384938171274156474513),(952,463901001410535438),(953,508963937799495697),(965,123709890896079),(966,3449203),(969,1080990366688133217),(971,48384350666774),(974,76170222544830296958304288),(981,68727597662268),(982,12214804537),(985,13577884581332616077360),(988,8634112177562647789606),(989,76169927396920719559032864),(995,544999334170386520),(997,24181431311148993462222862),(998,544999332492271641),(1002,1121528812259319953),(1007,66524144861216),(1019,9150404794864540024864),(1063,432),(1067,59380809392170),(1091,116010692018355),(1093,1139543211977146575),(1097,62126433886240),(1103,129206710821018),(1114,3481959),(1115,7627097172625338603273428251639856),(1123,1085481872090595501),(1124,413),(1130,11142297321521979711530),(1133,1441214006924009504),(1139,1396182408629731366),(1148,1139543212648317130),(1153,12683968544),(1155,3514703),(1157,3449143),(1166,139102114128026),(1167,1117024664621293736),(1168,3481903),(1169,1013429227600077003),(1181,3416445),(1185,13577366650333239574575),(1186,123708950913169),(1188,139103322128538),(1193,1121528814004609245),(1199,15704318051),(1200,1053968771675086944),(1208,1441218403963764753),(1210,1040445877024571527),(1212,596758434119240261596547211430),(1216,139104395559032),(1217,1441220608355901472),(1220,1053957775351300234),(1222,1117021358502240355),(1223,16644489273),(1240,136904298930380),(1242,1666400589724663858),(1244,1918659564040838266886),(1245,32340684347767820887670790),(1249,53332220182560),(1255,11806461172968749006865),(1256,15101305032),(1257,1139543212648317098),(1260,416),(1262,128658296438834),(1266,2040035),(1268,3758489632),(1270,1666400589724794930),(1271,936862535234707471),(1273,139104597319868),(1278,1053963273178300620),(1279,1441220603993653277),(1281,1135037413930541228),(1283,13356005721448725102666),(1285,123709622419609),(1289,9298244509318241820880),(1291,129207784562827),(1297,12987052816778052313120),(1300,136905037275306),(1312,130307229155533),(1314,15033630753),(1330,9298244509318241558704),(1351,8892344070006086434985),(1353,113259563843727),(1355,1139547061006074068),(1357,132503232192657),(1358,1139547061006074073),(1359,14020088512500718198876),(1361,132506990485680),(1365,130305953980587),(1366,132506923581645),(1367,139104932765884),(1373,14351810109017361276934),(1386,8634067136076064604364),(1393,139104865886413),(1399,15906521293),(1404,12618036865563303231567),(1407,123709421117645),(1410,113809252556943),(1414,111064097464474),(1415,1666400588180938805),(1427,911161652310523858267926855728),(1428,7261726632733512488302100442046562),(1432,76473708756678421285077164),(1434,136904298930378),(1442,213308745850927),(1444,222104838873135),(1456,14765605011),(1460,14564368538),(1469,12281716825),(1470,544755278406032920444406988938),(1480,134702389682322),(1486,1135011021960126620),(1488,113813010727054),(1490,6125438744705404038538038238920710),(1495,1135039063399309484),(1497,129207784562858),(1504,1085491219280551951),(1506,117661301424274),(1510,1049465171377447046),(1512,9335169526509195460789),(1514,129207784546474),(1515,79170139185167),(1516,113259361722383),(1519,1135030261869445181),(1529,1139547061005811892),(1541,8634004066435935133834),(1542,9335151511563211866284),(1546,1053969871657287846),(1559,1080994218401956011),(1560,9298280541963685331113),(1573,1612347497450889254),(1581,623996742093032377854448730280),(1586,139104060448956),(1587,1135035757280157795),(1644,1711436585126035516),(1672,132506923409578),(1676,1035951623716331725),(1682,1139547060267384985),(1683,1013430876934668495),(1702,1085495068646301872),(1717,7261399777570449922909246547361830),(1730,96768164479022),(1734,134702389682331),(1737,83568722632727),(1762,936862535504150543),(1763,129208052473995),(1764,98967926169768),(1765,13208350699117684908079),(1771,9298122867041077305433),(1793,1360149213027319846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2501440 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x21ba036c98d10d9 0xdc036861b18ce 0x1bbc258878d0c2e 0x3240188989086e) (w 0x72400b810100ce 0x4e4136815f025a 0x11b41194025804a 0xc60a08159060e)) (q (w 0xcbc09a8131014d 0x6a427f81ae806f 0x35411c81b9006e 0x2a4c063847d02ea) (w 0x1e40f4823b04ea 0x1d3401f8150806f 0x204c3dd88c90922 0x97c13182990c8a))) (q (q (w 0x2414181e301ee 0x48c09d81db09b2 0x16c401880370242 0x4042a5820503d6) (w 0xc604b8025002e 0x179a01fc71b0679 0x3d4271850907d6 0x564063847d02ea)) (q (w 0x40411d801904ea 0x1f616981da80cf 0x76c46487110289 0x9400b80670147) (w 0xdc0f740258062 0x11ec09081d30063 0x5c080812d012e 0x962118024814f)))) (q (q (q (w 0x120a018c12d0061 0x124425d80bd0b06 0x5f40de87450cbe 0x2044183832f007e) (w 0x2f403f40d5825a 0x2e4432f84910976 0x90c06a81e30282 0xc4090812303b6)) (q (w 0x28a405382050abe 0x40409680971a22 0x5c4f2863b1022 0xdd41fb4031804a) (w 0x33401785210462 0x18ec48e81f116d2 0x29e3ce87b880ff 0x49c15181670212))) (q (q (w 0x5a409b879c819b 0x9b414c80c90216 0x9c00e80cd02a6 0xfac6c281770342) (w 0xfec1e9856d0cb6 0x30c4301860102ea 0x724040863b0202 0x1c3424d402780ce)) (q (w 0x5a409b87971bae 0xa64064810b017a 0x7c481815304da 0xfdc1a68bcd0052) (w 0x6d4317865f0bfa 0x90c12f82311b92 0x2da42f0806b004e 0x1fc02e83470692))))) (q (q (q (q (w 0x204408080670392 0x20400d80310c76 0x29a00fc017004a 0x5dc00e8167021a) (w 0xfec2b686590cb6 0x180c30084b30702 0x4ac3f9401d8102 0xfc5ef8027903a)) (q (w 0x741218029909e 0xbc1a48aaf0bc2 0x18ec080817b0012 0x6c01280170062) (w 0x7c09181210222 0xa408080b4803b 0x48400e81db0486 0x9400b801f0222))) (q (q (w 0x7600b80810afe 0x18045b083cf15a9 0x5d412f858d06ee 0x7e0a9863b03ae) (w 0x162c09e83d90695 0x1461882070a52 0x26240638445003e 0x40431d818508b6)) (q (w 0x54c183846d003f 0x6144c4845b018e 0x7401280170c76 0x2d401340298062) (w 0xa408881211026 0x9e01280170202 0x15fc09080f7003d 0xc400e802708f6)))) (q (q (q (w 0x9f200ec017004a 0x4b40f782350a96 0x98c0ca82b8804b 0x8a419781bd0012) (w 0x76c01e81c50282 0x7e401281250246 0x206a012c12d09d6 0x7431e816f0132)) (q (w 0xee40e7845a804f 0xa6571815f01b2 0xa4017c2190471 0x9431e84770c86) (w 0x3cc0c582b88063 0x58c0fa805d98b6 0x14c0af864308b6 0x1ae018863d004a))) (q (q (w 0x9b44b089ed10cd 0x206c0ac8239032e 0x1bbc3c6803100d6 0x54a035c0250c7a) (w 0xf412f81c51206 0x1c5a035c06b0486 0xc421b881d0c36 0x6ec07b85471312)) (q (w 0x291423d857f102a 0x9c035881b102e 0x7400b80250c7a 0xc60b78008804f) (w 0x3cc40980871021 0x12cc15c881b0576 0x4e413b81950c86 0x48423d849700a6)))))) (q (q (q (q (q (w 0x9431e80270246 0x204a035c017003a 0xaec15c80eb0bee 0x2f441a38ad513d2) (w 0x5ec1178dc904ee 0x48c018812108f6 0x90c0128027024a 0x1ac12f803d038a)) (q (w 0x5c321863d15c6 0x97c01e8293003a 0x9600b801d00d6 0x1d340a8823d0141) (w 0xc1c0a040999192 0x94409846d0132 0xf407b825f038a 0xc4090847b00d6))) (q (q (w 0x4940918009032a 0x7400b863d004e 0xa742eb8830802f 0x963ef880a803b) (w 0x9e0c1809f0281 0x2ca2018c26d02a5 0x5b40ec406b8a8e 0x1422d409982ea)) (q (w 0xc1c3d5881c813f 0xd74247881b042a 0x252449184e513a2 0x5c2238285043e) (w 0x29e3d6808a8143 0x28613b80a10c89 0x206418380630fed 0x19c13a81e708ba)))) (q (q (q (w 0x137a050c0970142 0xdac1fb805f0f16 0x2143228ba11246 0x9da02fc0170142) (w 0x2a3a050c12d08a2 0x252427a8baf04ba 0x111c10f81750112 0x1e45ea820303e6)) (q (w 0x28400c823b04ea 0x152c00b8645030a 0x15d427040a180be 0x26d408340c989f2) (w 0xc1c0a9826d081a 0x72407180ff003a 0x110406488c90e22 0x1bbc3c68437002e))) (q (q (w 0x8ec096845b1312 0x284002805f030a 0x8c4117802c803b 0x280c5098aa3072e) (w 0x74385828b13a2 0x14c24684890916 0x116c4c484410192 0x1411d8185025a)) (q (w 0x7600b805f0142 0xb627082110a75 0x206a02fc0630d11 0xf6410d40a1804a) (w 0x4b427c867d01ce 0x7400b811302f6 0xfda064c12d0392 0x9da066c08506d6))))) (q (q (q (q (w 0x107432280cd0246 0x32600e80170192 0x18443ee87cd00d9 0x10dc248880b0972) (w 0x86c1ec8aef1482 0x13e4606867d0c32 0x1b608986ef0f1a 0x2cc13783a11371)) (q (w 0x184c23385770b7a 0x203c4af88570e2e 0x206c40b881d06b6 0x191419388151016) (w 0x48c13b800b00da 0x5ec02981c9002e 0x1e3434288b5003a 0x1b609680c90dde))) (q (q (w 0x20c2064c3070e9d 0x20cc417883507ae 0x29e053881a819b 0x7603680a30039) (w 0x1b60df81b90471 0x3560a08d8d13e5 0x14ec2a08a0b02c1 0x16c410184d70bf6)) (q (w 0x76c07b8d110242 0x27fc3f940d7825a 0x36640d87ad103a 0x150a00ec4230039) (w 0x1c0a1811f051e 0x274070814e81c7 0x48402a409d8286 0x80c027826081c3)))) (q (q (q (w 0x13e09681ef0b62 0x15e02b84f91a4d 0x56c0db86670535 0x18ec68c89b100ae) (w 0x5c00e854b009e 0x724160806881cf 0x39c40581130fba 0x18ec68c89b100ae)) (q (w 0x152c027884f0e36 0x2042034c017003a 0x39e24884b708fe 0x39c01684f90225) (w 0x262400c84370392 0x13c1e8874300d2 0x6142a58017003a 0x110c03f8066809f))) (q (q (w 0x19e00b801d012e 0x4b40f789d3006d 0xde03381010a96 0x6d414589530549) (w 0x5d43a180e702a6 0xf4421b8445018e 0x7c4c4845b04be 0xe8c31d8067006e)) (q (w 0x740c2804f0202 0x724089401f802e 0x18ec68c89b100ae 0xde00b801d012e) (w 0x125c1218667007d 0x213c4d88057006e 0x7404b863b1a32 0x7c0918121002e))))))) (q (q (q (q (q (q (w 0x9ac24f865e806f 0x19c404d8433071e 0x84c06a853b0a7e 0x98424b84d71362) (w 0x4b42d88bd50406 0x2cd4520403f8246 0x44a027c21b1556 0x7240bd804f18ca)) (q (w 0x152c00f8037007e 0x22027c017003a 0x46c0ba829b0926 0x48c1338027060e) (w 0x7c01b803f024a 0x13c00b801d0a96 0x94402881ca804f 0x27fc3868a07057a))) (q (q (w 0x20743f9895f072a 0x202c40b81131032 0x3f438d8027102a 0xdc01f89d9109e) (w 0x4842a5801d002e 0xa244454027803e 0x15b410340378886 0x257c38685550486)) (q (w 0x20743f98583116a 0xdc34288151302 0x40406b863b1022 0x191c00f8121004e) (w 0x7e2a58017003a 0x10d427a826101c5 0xe8c2a1853f0f16 0x132c31040278286)))) (q (q (q (w 0x152c0a18255004e 0x7600b801d003e 0x1e40f78dc704fd 0x7e00e80170042) (w 0x8409181250011 0x7e00f801d002e 0x13e44a48445152d 0x30bc0e481130043)) (q (w 0x9dc32180171a32 0x5bc00d827f02b2 0x7431e801f003a 0x111412f8a8e804f) (w 0xde4a4811b0132 0xe1c10b82310c05 0x56468c8277006e 0x6c0ee827f0c86))) (q (q (w 0x5c20e801d02de 0xfe31e801c806f 0x9e00f8027006e 0x2a7201bc6430039) (w 0x13e4270802d1556 0x1f4a027c15f002e 0x6dc16887d907ae 0x1344016405181f6)) (q (w 0x64c34e402d93a2 0x2b54272875b0076 0xa1c028802d068a 0x62c0ff81750fe6) (w 0x94412b82b902ee 0xda428582bb0356 0x1ea440c82a9002e 0x9fc02980371192))))) (q (q (q (q (w 0x262413b844503ea 0x740ee830702be 0x95402a402d809e 0x9c00b802d0286) (w 0xdc0af809f003e 0x162016c01f004e 0x58c5e2845b00b6 0x9c01b802d02b2)) (q (w 0x562016c01d003e 0xb201dc20d038a 0x13a016c01d0c7a 0xae2027c01f004e) (w 0x8bc12f8175036a 0x116c060816300ba 0x14c00e80371312 0x8bc62d403782be))) (q (q (w 0xda028c0530316 0x7c013802d009e 0x5645ce802e804f 0x13ac01d81f9028e) (w 0x7400b802d004e 0x190c1ec4027807e 0x7c00e8c650bbe 0x5c013817b00a6)) (q (w 0xb600f81c90226 0x9dc0a5816f13f9 0x5c09184f913e6 0x9c0bd801f003a) (w 0x5c0168643027e 0x2aec129402f803a 0x1f1418d870512e2 0x204440e8583102e)))) (q (q (q (w 0x1c6c40a881b0fe6 0x2c0b782c7109e 0xaa4090812304ee 0x1440138643013a) (w 0x7c0168017005e 0x1f40a0400b803a 0x2cc2016c0270016 0xb2017c1150276)) (q (w 0x83401782970286 0x7400f8027002e 0x5c070802c805f 0xd6c4ee4017804e) (w 0xbc00b826d005b 0x11f424b401f803e 0x7c00b811502c6 0xfc013801d0016))) (q (q (w 0x5e18381468017 0x63c6c282430679 0x3342eb80ee803b 0xe6c00e817503ae) (w 0x1c6c357805f1742 0x14c0e4884f0d0a 0x54c18381ef0016 0x206c11382ec803b)) (q (w 0xc1c00e881708f6 0x760f7881902a6 0x2e84161839b01dd 0x1a1402f83690d5e) (w 0x7bc0a98307019a 0x18fc57f821b0042 0x7440c81ef0016 0x9541e6401f8392)))))) (q (q (q (q (q (w 0xa845be40218286 0x13ec13d84450176 0x18fc57f81030016 0x7400f81430016) (w 0x12d42ca401d82be 0x2141fb856b071e 0x7413b819906da 0x760f7800b0a9a)) (q (w 0x2c00fc63f08b5 0x7bc00e802782be 0xbe0648152803b 0x20641eb8703153d) (w 0x206c0658001103a 0x7bc40b8a4508f6 0x50c1c940018286 0x1ea400e802f0002))) (q (q (w 0x90c28140019192 0x60008158803b 0x25d40b8891f1829 0xa0c0cc836d010a) (w 0xde096800b04ee 0x305201cc63f0071 0x137a01dc35f0b12 0x31c096803b13a2)) (q (w 0x45c0ba818f0072 0x2c000803700a6 0x4b40af801f0073 0x57c01c8c0b0016) (w 0x156a00fc12d0002 0x53a01cc57f0482 0x8401c403b820a 0xdc08b8175031e)))) (q (q (q (w 0x116a010c0530016 0x302c096800702be 0x57c096801f0042 0x227c549401f8002) (w 0x2c04c846504ba 0x8ec13a888700f2 0x227a010c001003e 0x8e201bc275110e)) (q (w 0x7a40ba820f0ace 0x7c010826104ea 0x97423240218016 0x1401b80890042) (w 0x2c03c81850476 0x162002c01f0002 0x62010c01f00be 0x160028021003e))) (q (q (w 0x5d403181790de5 0x140a3827500b2 0x24c5494021803e 0x7c01080590476) (w 0x2fc01d4021800a 0x1b4141825d0172 0x840b88465093e 0x400580050286)) (q (w 0x113c1fb4001803e 0x6641b680850ad6 0x206c1ad8338800b 0x4b41838a650ada) (w 0x17f42b083f6803f 0x2e841d3821712f2 0x4b40058231045e 0x3a400f86b48043))))) (q (q (q (q (w 0x4b42a683ed02ea 0x180a00fc30700a6 0x7c20e8aff042e 0x1413b863f0042) (w 0x2c000812d0a9a 0xfb40ba81d702a6 0x4096854d0016 0x1413b811700a6)) (q (w 0x400583ed02ea 0x7e096854d00a6 0x9a010c25f0711 0x16141b34027825a) (w 0x2c31f8028806f 0x7c09680530002 0x5d408b80268053 0x7c01780290042))) (q (q (w 0x4b402980010016 0x9dc0748174803f 0x3dc040850306e2 0x1c04e847b0afe) (w 0x4b4029854d003e 0x14f200fc0010016 0x5d423e85d30b9a 0x2c000856304ea)) (q (w 0xf44634021803e 0xa600f8158804f 0x5d427183eb004d 0x51c13a8059110e) (w 0x401485630032 0x6010801f0016 0x206c344801d0049 0x4005812304ee)))) (q (q (q (w 0x48402a847a8033 0x1d3a00cc0010032 0xdc40ba8bd10cce 0x66431f8005006e) (w 0x2c090812304ee 0x1534000817b00a6 0x9da002c019025a 0x15fc08c80f70a06)) (q (w 0x64002809d08f6 0x22002c0010016 0x28c00040198246 0x4840814005800a) (w 0x2c32080050002 0x2052000c00b0c72 0x202c40c824b11aa 0x72400086851242))) (q (q (w 0x2e4438158800b 0x1400080170cc9 0x5c005855c802f 0x9b40a6400b800a) (w 0x23243cc80a6802f 0x2a45d2400b8016 0x1b940e8401d830e 0xe54010c1fb003f)) (q (w 0x2054405817f11aa 0x1a1449087110b2e 0x92c449846b051a 0x72012c0011192) (w 0x1dc41ca81c9001e 0x202c40b817f11aa 0xc1c1468025102a 0x2484449846b0496)))))))) (q (q (q (q (q (q (q (w 0x446486850e22 0x7f43728042803b 0x7600e8818804b 0x2e940e480a9030d) (w 0xa66e2880e804f 0xbe13782bd055d 0x11ec01bc1550265 0x133c0a18a45000e)) (q (w 0x1f140db88128073 0x177466c808d0a4e 0xafc02487dd004a 0x380c11582c10666) (w 0x5fc056824b005e 0x202c2cb8815103a 0x1c444ec893b1032 0x1a1449088c90efa))) (q (q (w 0x9600086ef1216 0xd342c183fb13dd 0x250c1258a070456 0x20744af817f0e0a) (w 0xe40128815102e 0x1a1407e877d1242 0x17d400089d91192 0x2c00e88191016)) (q (w 0x142c12182368017 0x2c2e48bf3060e 0x142c009833a803b 0x16cc1df8bf3060e) (w 0x1c44330885708ce 0x72400b40139192 0x5fc00982af060e 0x205c3d6874f12be)))) (q (q (q (w 0x242c40a880b1036 0x5e000801d0dde 0x5c323812f1015 0xe0c06e40178016) (w 0x1e642eb872d0ca2 0x239a00ec2c30e22 0x1bbc183890b0062 0x206c3d6817f06d2)) (q (w 0x964058001102a 0x3c2de804b1371 0xee208885708ce 0x193430283fb0bf1) (w 0x203c15982431a9a 0x441ab80150ee2 0x15b413c803b1376 0x15dc2918613019e))) (q (q (w 0x20744af817f1b96 0x20541ad881b102e 0x1e344858685116a 0x203a008c0010dde) (w 0xfec1cd83e31766 0x90c0e484550b62 0xee40a87710822 0xcf439b8307004d)) (q (w 0x2324388802f0492 0x1bbc48586851242 0x9e0d187d50f8a 0x270c31d807b1021) (w 0xfec5e088130e3a 0x2f644078a9b08aa 0x7940ba800d004e 0xf44483803b02fe))))) (q (q (q (q (w 0x152c0058025102a 0x1c43e2400d8002 0x2c32013c7d5004e 0x10b407881590b4a) (w 0x115430083fb1782 0x9b40138bd91536 0x242c01d800d056a 0x16341e886ef120e)) (q (w 0x79440a817502fe 0x9400b854b0002 0x734055400d8016 0x9e3b88411035a) (w 0x198c26f84370e2d 0x204c078859d09fe 0xfe41fd8bc10736 0x1abc45a804100d6))) (q (q (w 0x207440b80010d0a 0xee037881512be 0xee01d85830a49 0xd341be8b0f004e) (w 0x257c0bf8dcb0a46 0x1e3440a8817103a 0x3434286ef116a 0x191c00b85e50002)) (q (w 0x36405800b004a 0x11ec52284bb038d 0x108c55683a30afe 0x50c2a581e502ea) (w 0x26ec396819c802f 0x1eb415980df08f2 0x1a1445a80cf0aee 0x1c141ac86ef1216)))) (q (q (q (w 0x10842bf402582fe 0x9c037808307ee 0x203c1a68025005e 0x372c28c870506fa) (w 0x242c00b881712be 0x5fc34286ef116a 0x50c2fa880b102a 0x2c2f28001001a)) (q (w 0x360e482748017 0x236c15f80211c05 0x5fc00bc24b1126 0x2c14388151032) (w 0x1a1449088c90e22 0x8640585970002 0x9e415a80af0c2d 0x380c3b8800f1376))) (q (q (w 0x5fc6e585730496 0x205440c881712be 0x1a1445a8921050e 0x202c377878d1216) (w 0x8600580010042 0x3401ec17f0e6d 0xfd201fc001001b 0x10629a84210b4a)) (q (w 0x9e415a80df0a49 0x1bc020880f0d72 0x1f1413a81c90822 0xfc1218249168a) (w 0x5fc010800b050e 0x440a86ef1216 0x239c0938030807f 0x2c01f881b01b2)))))) (q (q (q (q (q (w 0x242c464871102fe 0xc600088150dde 0x13dc0e482430079 0x2054018811b13a6) (w 0x84005854b0002 0xd3401d40319016 0x5fc3b888170e0a 0xc40088001102a)) (q (w 0x9146b5403b8042 0x191c01d895f048e 0x179400582870022 0xc434288b50042) (w 0x46000881502fe 0x263c01dc1730169 0x7240a6826d055e 0x5fc377890b007a))) (q (q (w 0x544dd403f8236 0x239c159819d04f2 0x205c4c0898f0e0a 0x198401f803b048e) (w 0x5cc40a817f0022 0x242c010800b050e 0x202c00080310dde 0x400688148023)) (q (w 0x34a006c00b1016 0x34440d87630976 0x204c23d8149024e 0xacc06d80bd009a) (w 0xcdc37787c51216 0x440a817f0492 0x17d400381430016 0x8600680111016)))) (q (q (q (w 0x5fc07280250411 0x22d440a881712be 0x3401086851242 0x17d400582870002) (w 0x362f280111016 0x34005800504e9 0x2e30d801c800b 0x1f12008c54b1765)) (q (w 0x90c124806f0082 0x440e4803d0822 0x362008c8150002 0x70c09088110c76) (w 0x10440e485b10736 0x2324388854b000a 0x440a8011101e 0x860328484803b))) (q (q (w 0x1aac409825b0801 0x846c980df009a 0x8640788150b06 0x2d2415782790d51) (w 0x204431d80a1131e 0x2f5c03a80770042 0xbc008880f003a 0x1d0c3a888b51216)) (q (w 0x5fc1e886850dde 0x202c0008815103a 0xe5418c801e803b 0x5fc01786970496) (w 0x165c40a881d1032 0x1a1449088c90e22 0x400e86ef1216 0x5ec2d5401d9016))))) (q (q (q (q (w 0x7e4e985c911f2 0x20640f2824d1301 0x2484485802f002e 0x232434286ef0e22) (w 0x440a817f0b2e 0x5e405801d0a96 0x15dc30982791375 0x2c3c20880270c36)) (q (w 0x1c141be86ef0f1a 0x1a1445a8dcb02fe 0x13640d280f0803b 0x861fd841d09ae) (w 0x743d680150565 0x1e34587890b004e 0x5fc382837d0dde 0x7634288b51b96))) (q (q (w 0x861fc802107ed 0x168c110863b0141 0x203c2c183df1022 0x179400e806f0042) (w 0x1a1440e895f0d5e 0x5fc40b8705069a 0xfec014401d902a 0x250c3b8839b07be)) (q (w 0x7440c824b140e 0x20740bf8705069a 0x1440a881712be 0x1a1435788c90efa) (w 0x1c1200ec001002e 0x6c40584021833a 0x3c11087df13d2 0x1bbc3af8dcb0f1a)))) (q (q (q (w 0x5fc0178021039a 0x1aa2007c84f0e02 0x239c1598279002a 0x92c5a480270586) (w 0x1bd4017800f0456 0x840ea884f0e02 0x1bbc3af8dcb06fa 0x205c4af817f0e0a)) (q (w 0x400e8661102a 0x2dc007c80b002e 0x21c03040158002 0x263c31f8811017a) (w 0x26044e787c50c72 0x4464871100e6 0x80200bc015001e 0x263c00b86d904da))) (q (q (w 0x1cc31c874f060e 0x5e00a800f0002 0x202a00ec0b70001 0xb544c04017802e) (w 0x3c00e801700e6 0x7631c800e802f 0x2a00bc0171015 0x206c46480a1048e)) (q (w 0x207400a85e5003a 0x5c007854f0002 0x3e320800b9016 0x1a3200ac63d0015) (w 0x2c40c880f16f6 0x1f740db8046802f 0x15bc40881910b06 0x205431e881b0c86))))))) (q (q (q (q (q (q (w 0x2c40c824b001e 0x5e00b88130002 0xc1c0e081c502a5 0x90c3e586fb07f6) (w 0x7c11b839b0392 0x79400088f913a6 0x187c30e8022803b 0x960e281d68047)) (q (w 0x8611082230041 0x2f6413280251535 0x2c00f801d046e 0x79400a8001101e) (w 0x7600b800f0a96 0x10bc40885110fb9 0x8b44098643009a 0x92412387c50d5a))) (q (q (w 0x8b4409401f848a 0x1b9c166866f0d5a 0x142c4f487f30632 0x20744c1801f0e1a) (w 0x23243a8871b003a 0x2c00b83d1109e 0x5440d8001101e 0x204c5bd86d4803b)) (q (w 0x10dc4fe84e509f2 0x7e40a895f0e2e 0x8e511823f0045 0x13e43ee85871021) (w 0x8c4098507064e 0x1d4440d82490f8a 0x2b8c00f880f07a2 0x3c00a801d002e)))) (q (q (q (w 0x204a011c0010016 0x19ec4f984e50daa 0x142c4f483070c96 0x2b8c00f86190046) (w 0x5440d800f0016 0x312a00fc017003a 0x27740098649044a 0x18cc100826d022a)) (q (w 0x8428589e9060e 0x2c00b881d003e 0x257c40b80151036 0x400e86ef0ebe) (w 0x472009c00f102a 0x1c5c059815d0dee 0x198430d8983005a 0x213c4af871b0026))) (q (q (w 0x205400a881b003a 0x2c1548001001e 0x6c13f81e08027 0x85404740158002) (w 0xc1c0a081c90012 0x5bc13f80011126 0x924386881c8013 0x19bc3e2821d0fe6)) (q (w 0x107428887dd128a 0x204401580451026 0x206431e881b0c86 0x213c46486f50012) (w 0x4007854b142e 0x52004c00b0026 0x190c015801b0032 0x2600580130012))))) (q (q (q (q (w 0x133c01c812108f5 0x3e09080368017 0x50c69282550c41 0x3c52240138012) (w 0x1c0a1801308f6 0x1e004800b0012 0x207431c810f1035 0x2440985f5000e)) (q (w 0x18f4002400b8c82 0x204c2c981210122 0x2c000800908f6 0x11ec0908004801f) (w 0x1e4a009c00b0012 0x2c0078013006a 0x962007c8130012 0x194c40e8619086a))) (q (q (w 0x19043d640138e5a 0x23243cc8012802b 0x20740f681a4802f 0x2be41998007086e) (w 0x18f440d84990026 0x204c4078121000a 0x1e641e8874308f6 0x17d400588151192)) (q (w 0x2c1403540058012 0x340088119102e 0x11ec31e80031016 0x2c40a86ef0ebe) (w 0x15fc00780050842 0x263c00940038012 0xc40d84990186 0x2c4648799000a)))) (q (q (q (w 0x242fa881308f6 0x19ac27884028007 0x141c40e835b0636 0xc31086f30fe6) (w 0x1df4427871b0496 0x2400088c90f52 0xffc59340059036 0xc6424a857b0d5a)) (q (w 0x20743968315116e 0x2942ec87dd0502 0xc0a1880b131e 0x1df4427871b0496) (w 0xb8400288c90f32 0x242fa80011036 0xffc2df85f2800f 0x2e36886cf0e46))) (q (q (w 0x1cb4258819b0901 0x1bdc00584950872 0x1df41e887430d9a 0x1904003400b9192) (w 0x1e40c880f0c72 0x1ca459383c30d0d 0x12542bd83c70d5a 0x194418a8319093a)) (q (w 0x5412585d90e5a 0x25440e835b1036 0x1c6c00180070066 0x23243cc877d109e) (w 0x242fa80011032 0x18f420d880a800f 0x3600080550416 0x20741ad800b02ad)))))) (q (q (q (w 0x1dcc00285070252 0x15bc17080fb0f66 0x203c006881b018a 0x1df412580030a3a) (w 0x17d400088191192 0x600388150012 0x22c40d81f70f8d 0xcc04a881d06b6)) (q (w 0x1ea400388150002 0x2064464877d0f32 0x600180090bea 0x206c3738625002d) (w 0x402a82710cde 0x242fa81430006 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  intro h15 h31 h32 h55 h57 h59 h61 h79 h95 h96 h97 h109 h111 h119 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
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
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2501440 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3956,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u18 Z1088 18),Z2016,(R (R Z2907 u119 119) u128 128)⟩,⟨Z336,Z1273,(R Z2193 u59 59),(R Z3229 u128 128)⟩,⟨Z593,(R (R Z1497 u95 95) u125 125),(R u109 Z2363 109),Z3579⟩,⟨Z936,(R u34 Z1811 34),(R Z2673 u50 50),Z3828⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4030,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1132,Z2047,(R u57 Z2971 57)⟩,⟨Z402,(R u82 Z1329 82),Z2235,Z3320⟩,⟨(R u109 Z654 109),Z1534,Z2437,Z3633⟩,⟨(R Z967 u81 81),Z1868,(R (R Z2724 u55 55) u61 61),Z3862⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4061,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1181 u95 95) u119 119),(R u109 Z2091 109),(R u127 (R u123 Z3062 123) 127)⟩,⟨(R u65 Z447 65),(R u32 Z1400 32),Z2261,Z3427⟩,⟨Z723,(R u34 Z1719 34),(R (R Z2485 u111 111) u128 128),Z3719⟩,⟨(R u82 Z1009 82),(R u34 Z1912 34),Z2768,Z3895⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4136,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1218,(R u98 Z2154 98),Z3177⟩,⟨Z532,(R Z1443 u96 96),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3500⟩,⟨(R (R Z824 u79 79) u96 96),Z1779,(R u123 Z2628 123),Z3789⟩,⟨Z1053,(R Z1979 u55 55),(R Z2804 u114 114),Z3924⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z3963 u15 15) u79 79),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1107 82),Z2021,(R u57 Z2920 57)⟩,⟨(R Z348 u79 79),(R u18 Z1290 18),(R u123 Z2199 123),(R u63 Z3266 63)⟩,⟨Z614,(R u32 Z1501 32),Z2368,Z3593⟩,⟨(R Z941 u17 17),(R u98 Z1828 98),Z2683,Z3833⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4039,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1153 u31 31) u55 55),Z2054,(R Z2991 u50 50)⟩,⟨Z406,Z1341,Z2242,Z3325⟩,⟨Z671,Z1546,Z2453,Z3641⟩,⟨(R u18 Z974 18),Z1881,(R (R Z2748 u119 119) u125 125),Z3873⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4108,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u32 Z1190 32),(R (R Z2114 u97 97) u121 121),Z3086⟩,⟨Z455,(R u32 Z1407 32),Z2267,Z3447⟩,⟨(R u32 Z791 32),(R u98 Z1739 98),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3755⟩,⟨Z1023,(R u34 Z1922 34),Z2781,Z3901⟩⟩,⟨⟨⟨Z288,Z4153,Z288,Z288⟩,(R Z1230 u96 96),(R u98 Z2163 98),(R Z3199 u61 61)⟩,⟨Z542,Z1452,Z2342,Z3524⟩,⟨(R (R Z828 u79 79) u96 96),Z1789,(R u123 Z2640 123),Z3801⟩,⟨Z1064,Z1985,Z2872,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z3970 u15 15) u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1114 82),Z2039,(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨Z379,(R u18 Z1303 18),Z2223,(R u63 Z3270 63)⟩,⟨Z618,Z1510,Z2374,Z3614⟩,⟨Z951,(R u98 Z1838 98),(R Z2696 u114 114),Z3841⟩⟩,⟨⟨⟨Z172,Z4046,Z172,Z172⟩,Z1158,Z2058,Z3010⟩,⟨(R u1 Z424 1),(R (R Z1364 u31 31) u59 59),Z2252,Z3333⟩,⟨Z713,(R u32 Z1617 32),Z2460,Z3661⟩,⟨(R u18 Z985 18),(R u109 Z1892 109),(R (R Z2752 u119 119) u125 125),Z3879⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4113,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u32 Z1197 32),(R u34 Z2126 34),(R Z3093 u59 59)⟩,⟨Z497,Z1418,Z2273,Z3475⟩,⟨Z795,Z1752,Z2598,Z3762⟩,⟨Z1037,(R u98 Z1938 98),Z2788,Z3912⟩⟩,⟨⟨⟨Z306,Z4158,Z306,Z306⟩,(R u57 Z1242 57),Z2172,Z3221⟩,⟨(R Z559 u79 79),(R (R Z1473 u31 31) u61 61),Z2348,Z3540⟩,⟨(R u82 Z907 82),(R Z1794 u97 97),Z2653,Z3809⟩,⟨(R Z1071 u81 81),(R (R Z2005 u111 111) u119 119),(R Z2881 u55 55),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z3977 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1121 82),Z2043,Z2965⟩,⟨Z395,(R u82 Z1322 82),Z2229,(R u63 (R u32 Z3274 32) 63)⟩,⟨Z650,(R u32 Z1515 32),(R u63 Z2399 63),Z3618⟩,⟨Z962,Z1850,Z2707,Z3858⟩⟩,⟨⟨⟨Z184,Z4054,Z184,Z184⟩,(R (R Z1177 u95 95) u119 119),(R u57 Z2067 57),(R u127 (R u123 Z3049 123) 127)⟩,⟨(R u65 Z440 65),(R Z1388 u95 95),Z2256,Z3341⟩,⟨Z719,(R u32 (R Z1628 u31 31) 32),Z2479,Z3684⟩,⟨(R u82 Z999 82),(R Z1901 u97 97),Z2757,Z3883⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4120,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1211,(R u98 Z2145 98),(R u123 Z3105 123)⟩,⟨(R Z510 u66 66),Z1430,(R u109 Z2320 109),Z3493⟩,⟨Z814,Z1766,(R (R Z2619 u55 55) u59 59),Z3773⟩,⟨(R Z1044 u17 17),(R u98 Z1948 98),Z2799,Z3917⟩⟩,⟨⟨⟨Z329,Z4164,Z329,Z329⟩,(R u57 Z1251 57),Z2179,(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z564 u79 79),Z1490,(R u109 Z2358 109),Z3572⟩,⟨Z922,(R u34 Z1800 34),Z2664,Z3817⟩,⟨(R u18 Z1077 18),(R (R Z2010 u111 111) u119 119),Z2898,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3957,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1089 18),Z2017,(R (R Z2909 u119 119) u128 128)⟩,⟨Z342,(R (R Z1285 u81 81) u121 121),(R Z2195 u59 59),(R u63 Z3235 63)⟩,⟨Z597,(R Z1498 u125 125),(R u109 Z2364 109),Z3582⟩,⟨Z937,(R u34 Z1813 34),Z2678,Z3829⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4032,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1135,Z2051,(R u57 Z2972 57)⟩,⟨Z403,(R u82 Z1331 82),Z2236,Z3321⟩,⟨(R u109 Z663 109),Z1535,Z2439,Z3635⟩,⟨Z970,(R (R Z1874 u33 33) u45 45),(R (R Z2726 u55 55) u61 61),Z3864⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4063,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1182,Z2094,(R u127 (R u123 Z3063 123) 127)⟩,⟨(R u65 Z449 65),(R u32 Z1401 32),Z2262,Z3432⟩,⟨Z777,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2486 u111 111) u128 128),Z3722⟩,⟨(R u82 Z1011 82),(R u34 Z1916 34),(R Z2776 u50 50),Z3896⟩⟩,⟨⟨⟨Z244,Z4137,Z244,Z244⟩,Z1224,(R u98 Z2157 98),Z3194⟩,⟨(R Z533 u15 15),(R Z1445 u96 96),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3505⟩,⟨(R Z825 u79 79),Z1780,(R u123 Z2629 123),Z3793⟩,⟨Z1057,(R Z1982 u55 55),(R Z2805 u114 114),Z3928⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z3964 u15 15) u79 79),Z88,Z88⟩,(R u82 Z1108 82),Z2025,(R u57 Z2921 57)⟩,⟨Z353,(R u18 Z1297 18),(R u123 Z2210 123),(R u63 Z3267 63)⟩,⟨Z615,(R u32 Z1502 32),Z2369,Z3594⟩,⟨Z948,(R u98 Z1829 98),Z2690,Z3835⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4041,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1154 u31 31) u55 55),Z2055,Z3003⟩,⟨(R u1 Z417 1),Z1343,Z2243,Z3327⟩,⟨Z694,(R Z1547 u96 96),Z2456,Z3642⟩,⟨(R u18 Z981 18),(R u109 Z1886 109),(R Z2749 u119 119),Z3874⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4109,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1191 32),Z2117,Z3087⟩,⟨Z486,(R u32 Z1411 32),Z2268,Z3456⟩,⟨Z792,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3756⟩,⟨Z1025,(R u98 Z1932 98),Z2782,Z3902⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4154,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1234 u96 96),Z2166,(R Z3200 u61 61)⟩,⟨Z546,(R (R Z1469 u31 31) u61 61),Z2343,Z3536⟩,⟨(R u18 Z890 18),Z1790,(R Z2643 u119 119),Z3803⟩,⟨Z1065,Z1988,Z2875,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z3972 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1115 82),Z2040,(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨Z383,(R u18 Z1306 18),Z2224,(R u63 (R u32 Z3271 32) 63)⟩,⟨Z624,(R u32 Z1512 32),Z2375,Z3615⟩,⟨Z953,(R u98 Z1839 98),(R Z2697 u114 114),Z3847⟩⟩,⟨⟨⟨Z173,Z4048,Z173,Z173⟩,Z1161,Z2060,(R (R Z3013 u114 114) u121 121)⟩,⟨(R u1 Z426 1),(R (R Z1366 u31 31) u59 59),Z2253,Z3335⟩,⟨Z716,(R u32 Z1618 32),Z2461,Z3665⟩,⟨(R u18 Z986 18),(R u109 Z1893 109),Z2753,Z3880⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4115,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u32 Z1199 32),(R u34 Z2128 34),(R Z3094 u59 59)⟩,⟨Z498,Z1423,(R u109 Z2307 109),Z3488⟩,⟨(R u32 Z796 32),Z1754,Z2604,Z3763⟩,⟨Z1038,(R u98 Z1942 98),Z2793,Z3913⟩⟩,⟨⟨⟨Z310,Z4160,Z310,Z310⟩,(R u57 Z1245 57),Z2174,Z3222⟩,⟨(R Z560 u79 79),Z1478,Z2349,Z3542⟩,⟨(R u82 Z910 82),(R Z1795 u97 97),Z2654,Z3810⟩,⟨(R Z1072 u81 81),(R Z2006 u111 111),(R Z2883 u55 55),(R (R Z3940 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z3979 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1126,Z2044,(R u57 Z2966 57)⟩,⟨Z399,(R u82 Z1323 82),Z2230,Z3317⟩,⟨(R u109 Z651 109),(R u32 Z1516 32),(R (R Z2404 u15 15) u45 45),Z3619⟩,⟨(R Z964 u81 81),Z1852,Z2719,Z3859⟩⟩,⟨⟨⟨Z185,Z4056,Z185,Z185⟩,(R Z1178 u119 119),(R u57 Z2074 57),(R u127 (R u123 Z3050 123) 127)⟩,⟨(R u65 Z441 65),Z1394,Z2257,Z3397⟩,⟨Z720,(R u32 (R Z1629 u31 31) 32),(R (R Z2482 u111 111) u128 128),Z3686⟩,⟨(R u82 Z1000 82),(R u34 Z1906 34),Z2761,Z3884⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4122,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1212,(R u98 Z2148 98),(R u123 Z3106 123)⟩,⟨Z512,Z1436,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3495⟩,⟨Z816,(R Z1768 u33 33),(R (R Z2620 u55 55) u59 59),Z3784⟩,⟨(R Z1046 u17 17),(R u98 Z1950 98),(R Z2800 u114 114),Z3918⟩⟩,⟨⟨⟨Z330,Z4167,Z330,Z330⟩,(R Z1256 u17 17),Z2181,(R (R Z3226 u125 125) u128 128)⟩,⟨Z565,(R Z1494 u95 95),(R u109 Z2359 109),Z3574⟩,⟨Z926,(R u34 Z1801 34),Z2665,Z3823⟩,⟨(R u18 Z1081 18),Z2011,Z2901,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3959,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1094 18),Z2019,(R (R Z2910 u119 119) u128 128)⟩,⟨Z345,(R (R Z1286 u81 81) u121 121),(R Z2196 u59 59),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z612,(R (R Z1499 u95 95) u125 125),(R u109 Z2365 109),Z3589⟩,⟨(R Z938 u17 17),(R u98 Z1826 98),Z2679,Z3830⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4034,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1141,Z2052,Z2977⟩,⟨Z404,(R u82 Z1332 82),Z2239,Z3323⟩,⟨(R u109 Z664 109),Z1536,Z2448,Z3637⟩,⟨(R u18 Z971 18),(R (R Z1877 u33 33) u45 45),Z2736,Z3866⟩⟩,⟨⟨⟨Z194,Z4064,Z194,Z194⟩,(R u32 Z1184 32),(R u109 Z2097 109),(R u123 (R Z3068 u121 121) 123)⟩,⟨(R u65 Z450 65),Z1403,Z2265,Z3445⟩,⟨Z788,(R u98 Z1735 98),Z2488,Z3724⟩,⟨(R u82 Z1012 82),(R u34 Z1917 34),(R Z2778 u50 50),(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨Z275,Z4139,Z275,Z275⟩,Z1227,(R u98 Z2160 98),Z3195⟩,⟨(R Z534 u15 15),(R Z1446 u96 96),Z2329,Z3517⟩,⟨(R (R Z826 u79 79) u96 96),Z1781,Z2630,Z3799⟩,⟨Z1058,(R Z1983 u55 55),Z2859,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z3965 u15 15) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1109 82),Z2028,(R u57 Z2922 57)⟩,⟨Z362,(R u18 Z1299 18),(R u123 Z2212 123),(R u63 (R u32 Z3268 32) 63)⟩,⟨Z616,(R u32 Z1503 32),Z2370,Z3596⟩,⟨Z949,(R u98 Z1836 98),Z2691,Z3837⟩⟩,⟨⟨⟨Z139,Z4044,Z139,Z139⟩,(R (R Z1155 u31 31) u55 55),Z2056,Z3004⟩,⟨(R u1 Z420 1),Z1344,Z2247,Z3328⟩,⟨Z695,(R Z1548 u96 96),Z2458,Z3644⟩,⟨(R u18 Z983 18),(R u109 Z1887 109),(R (R Z2750 u119 119) u125 125),Z3875⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4110,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1192,(R u34 Z2122 34),Z3091⟩,⟨Z488,(R u32 Z1412 32),Z2269,Z3469⟩,⟨(R u32 Z793 32),Z1746,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3758⟩,⟨Z1027,(R u98 Z1936 98),Z2783,Z3906⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4156,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1235,Z2170,(R Z3201 u61 61)⟩,⟨Z547,(R (R Z1470 u31 31) u61 61),Z2344,Z3538⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1791,Z2647,Z3805⟩,⟨Z1069,Z1991,Z2878,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z3975 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1119 82),Z2041,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨Z387,(R u82 Z1316 82),Z2226,(R u63 Z3272 63)⟩,⟨Z626,(R u32 Z1513 32),(R u63 Z2388 63),Z3616⟩,⟨Z960,(R u98 Z1840 98),(R Z2699 u114 114),Z3849⟩⟩,⟨⟨⟨Z175,Z4049,Z175,Z175⟩,Z1167,Z2063,(R (R Z3015 u114 114) u121 121)⟩,⟨(R u65 Z434 65),(R (R Z1367 u31 31) u59 59),Z2254,Z3337⟩,⟨Z717,(R u32 Z1620 32),Z2472,Z3670⟩,⟨(R u82 Z997 82),Z1894,Z2755,Z3881⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4118,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1200 32),(R u34 Z2132 34),(R Z3096 u59 59)⟩,⟨(R Z506 u66 66),Z1424,(R u109 Z2309 109),Z3489⟩,⟨(R u32 Z797 32),Z1763,(R (R Z2615 u55 55) u59 59),Z3764⟩,⟨Z1039,(R u98 Z1943 98),Z2794,Z3914⟩⟩,⟨⟨⟨Z316,Z4161,Z316,Z316⟩,Z1247,Z2175,Z3223⟩,⟨(R Z561 u79 79),Z1479,(R u109 Z2356 109),Z3543⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1796 u97 97),Z2655,Z3813⟩,⟨(R Z1074 u81 81),(R (R Z2008 u111 111) u119 119),(R Z2884 u55 55),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z3980 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1129,Z2045,(R u57 Z2968 57)⟩,⟨Z400,(R u82 Z1325 82),Z2231,Z3318⟩,⟨Z652,Z1532,Z2435,Z3620⟩,⟨(R Z965 u81 81),Z1855,(R (R Z2721 u55 55) u61 61),Z3860⟩⟩,⟨⟨⟨Z186,Z4059,Z186,Z186⟩,(R (R Z1179 u95 95) u119 119),(R u57 Z2080 57),(R u127 (R u123 Z3051 123) 127)⟩,⟨(R u65 Z443 65),(R u32 Z1395 32),Z2258,Z3422⟩,⟨Z721,(R u32 (R Z1630 u31 31) 32),(R Z2483 u111 111),Z3697⟩,⟨(R u82 Z1007 82),(R u34 Z1910 34),Z2762,Z3885⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4123,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1214,(R u98 Z2151 98),Z3111⟩,⟨Z522,Z1440,(R (R u109 Z2324 109) u111 111),Z3496⟩,⟨Z818,Z1777,(R u123 Z2622 123),Z3786⟩,⟨(R Z1048 u17 17),Z1958,(R Z2801 u114 114),(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨Z332,Z1262,Z2183,(R (R Z3227 u125 125) u128 128)⟩,⟨Z590,(R (R Z1495 u95 95) u125 125),(R u109 Z2361 109),Z3575⟩,⟨Z934,(R u34 Z1802 34),(R Z2670 u50 50),Z3826⟩,⟨(R u18 Z1083 18),Z2013,Z2904,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3960,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1103 82),Z2020,(R Z2911 u128 128)⟩,⟨(R Z347 u79 79),Z1288,Z2198,(R u63 Z3265 63)⟩,⟨Z613,Z1500,Z2367,Z3591⟩,⟨(R Z940 u17 17),(R u98 Z1827 98),Z2680,Z3832⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4038,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1151 u31 31) u55 55),Z2053,Z2978⟩,⟨Z405,(R u82 Z1334 82),Z2240,Z3324⟩,⟨(R Z665 u79 79),Z1545,Z2450,Z3639⟩,⟨(R u18 Z972 18),(R u109 Z1880 109),(R (R Z2747 u119 119) u125 125),Z3868⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4105,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1187 32),(R u109 Z2103 109),Z3071⟩,⟨(R u65 Z452 65),Z1404,Z2266,Z3446⟩,⟨(R u32 Z789 32),(R u98 Z1736 98),(R u57 Z2499 57),Z3726⟩,⟨Z1021,(R u34 Z1918 34),(R Z2779 u50 50),Z3900⟩⟩,⟨⟨⟨Z287,Z4140,Z287,Z287⟩,(R Z1229 u96 96),(R u98 Z2161 98),(R Z3198 u61 61)⟩,⟨Z541,Z1447,Z2341,Z3521⟩,⟨(R (R Z827 u79 79) u96 96),Z1782,(R u123 Z2635 123),Z3800⟩,⟨Z1063,(R Z1984 u55 55),Z2871,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z3969 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1113 82),Z2031,(R u57 Z2932 57)⟩,⟨Z373,(R u18 Z1302 18),(R Z2218 u111 111),(R u63 Z3269 63)⟩,⟨Z617,(R u32 Z1504 32),Z2371,Z3613⟩,⟨Z950,(R u98 Z1837 98),Z2692,Z3839⟩⟩,⟨⟨⟨Z141,Z4045,Z141,Z141⟩,Z1156,Z2057,Z3007⟩,⟨(R u1 Z421 1),(R (R Z1363 u31 31) u59 59),Z2250,Z3331⟩,⟨Z700,(R Z1552 u96 96),Z2459,Z3647⟩,⟨(R u18 Z984 18),Z1888,(R Z2751 u125 125),Z3876⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4112,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1196 32),(R u34 Z2125 34),(R Z3092 u59 59)⟩,⟨Z489,(R u32 Z1413 32),Z2270,Z3471⟩,⟨(R u32 Z794 32),Z1751,Z2594,Z3759⟩,⟨Z1032,(R u98 Z1937 98),Z2787,Z3909⟩⟩,⟨⟨⟨Z300,Z4157,Z300,Z300⟩,(R u57 Z1239 57),Z2171,Z3220⟩,⟨Z548,(R (R Z1471 u31 31) u61 61),Z2345,Z3539⟩,⟨(R u82 Z906 82),(R Z1793 u97 97),Z2652,Z3806⟩,⟨(R Z1070 u81 81),Z1997,(R Z2880 u55 55),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z3976 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1120 82),Z2042,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨Z391,(R u82 Z1319 82),Z2228,(R u63 (R u32 Z3273 32) 63)⟩,⟨(R (R Z640 u15 15) u45 45),(R u32 Z1514 32),(R u63 Z2390 63),Z3617⟩,⟨Z961,(R u98 Z1841 98),Z2700,Z3854⟩⟩,⟨⟨⟨Z176,Z4053,Z176,Z176⟩,(R Z1176 u95 95),Z2064,(R (R Z3016 u114 114) u121 121)⟩,⟨(R u65 Z437 65),(R u123 Z1382 123),Z2255,Z3339⟩,⟨Z718,(R u32 Z1623 32),Z2474,Z3680⟩,⟨(R u82 Z998 82),(R u109 Z1898 109),Z2756,Z3882⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4119,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1202 32),(R u34 Z2134 34),(R u123 Z3100 123)⟩,⟨(R Z509 u66 66),Z1428,(R u109 Z2311 109),Z3491⟩,⟨(R Z799 u15 15),Z1765,(R (R Z2616 u55 55) u59 59),Z3765⟩,⟨Z1043,(R u98 Z1944 98),Z2795,Z3916⟩⟩,⟨⟨⟨Z319,Z4163,Z319,Z319⟩,(R u57 Z1248 57),Z2177,(R (R Z3224 u125 125) u128 128)⟩,⟨(R Z563 u79 79),Z1481,(R u109 Z2357 109),Z3553⟩,⟨Z917,Z1799,Z2656,Z3816⟩,⟨Z1076,(R (R Z2009 u111 111) u119 119),Z2897,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4025,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1130,Z2046,(R u57 Z2969 57)⟩,⟨Z401,(R u82 Z1328 82),Z2233,Z3319⟩,⟨(R u109 Z653 109),Z1533,Z2436,Z3632⟩,⟨(R Z966 u81 81),Z1862,(R (R Z2722 u55 55) u61 61),Z3861⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4060,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2086 u33 33) u45 45),(R u127 (R u123 Z3061 123) 127)⟩,⟨(R u65 Z446 65),(R u32 Z1399 32),Z2259,Z3424⟩,⟨Z722,(R u32 (R Z1631 u31 31) 32),(R (R Z2484 u111 111) u128 128),Z3716⟩,⟨(R u82 Z1008 82),(R u34 Z1911 34),Z2767,Z3886⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4135,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1215,(R u98 Z2152 98),(R Z3123 u128 128)⟩,⟨Z528,(R Z1442 u96 96),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3498⟩,⟨Z821,Z1778,Z2624,Z3787⟩,⟨Z1051,Z1971,(R Z2802 u114 114),Z3923⟩⟩,⟨⟨Z333,Z1267,(R Z2191 u59 59),(R Z3228 u125 125)⟩,⟨Z591,(R (R Z1496 u95 95) u125 125),(R u109 Z2362 109),Z3577⟩,⟨Z935,(R u34 Z1810 34),(R Z2671 u50 50),Z3827⟩,⟨(R u18 Z1087 18),Z2014,(R (R Z2906 u119 119) u128 128),Z3955⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
