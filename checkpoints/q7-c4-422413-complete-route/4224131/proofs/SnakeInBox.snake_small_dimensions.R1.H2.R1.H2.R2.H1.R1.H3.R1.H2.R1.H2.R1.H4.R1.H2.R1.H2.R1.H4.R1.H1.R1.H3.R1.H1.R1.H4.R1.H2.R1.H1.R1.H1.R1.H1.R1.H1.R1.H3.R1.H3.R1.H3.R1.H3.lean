import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2569657 : Store4 := (node (node (node (node (node (lf 90119) (lf 16308986035) (lf 1071984270166999238) (lf 105563317338136)) (node (lf 385039) (lf 103366643826858) (lf 134706483716275) (lf 138550948364346)) (node (lf 10404224881745549475850) (lf 15638012103) (lf 3244315) (lf 10404224881745549475850)) (node (lf 1400875) (lf 1761367) (lf 3359063) (lf 1400875))) (node (node (lf 9597689991) (lf 1098981675520901268) (lf 136355549880520) (lf 10469810204)) (node (lf 1812127763) (lf 139101174472891) (lf 16712114389) (lf 16912449603)) (node (lf 86322065875085) (lf 6241755149) (lf 3211559) (lf 86322065875085)) (node (lf 7315267629) (lf 8120967241) (lf 3359079) (lf 7315267629))) (node (node (lf 109960827576454) (lf 35737953558553) (lf 13429734148748914294828) (lf 100067235512366)) (node (lf 954848893111279762) (lf 106115288670369) (lf 8389501021) (lf 16241279077)) (node (lf 106113677861009) (lf 7583965261) (lf 3473719) (lf 106113677861009)) (node (lf 1071953480082833550) (lf 122059885199514) (lf 3309941) (lf 1071953480082833550))) (node (node (lf 13624500363) (lf 16711688377) (lf 1657386792527921200) (lf 12214599734)) (node (lf 963853893275631750) (lf 6912925767) (lf 3227907) (lf 963853893275631750)) (node (lf 100617059360903) (lf 14430150867) (lf 3195205) (lf 100617059360903)) (node (lf 62126769446929) (lf 6510321745) (lf 95667175669776) (lf 62126769446929)))) (node (node (node (lf 1204359) (lf 133602945163411) (lf 1908841) (lf 126454038577176)) (node (lf 1187857) (lf 102816283967642) (lf 134156727763122) (lf 12885729344)) (node (lf 10537361547) (lf 1663051) (lf 3408159) (lf 10537361547)) (node (lf 10994520700901422022666) (lf 122060220809414) (lf 3539287) (lf 10994520700901422022666))) (node (node (lf 10134610055) (lf 1396146674501828646) (lf 15906660523) (lf 136349911810076)) (node (lf 10134659219) (lf 12953559197) (lf 1693419988130267192) (lf 131955757547606)) (node (lf 8117414157133615939732) (lf 14832771277) (lf 3375405) (lf 8117414157133615939732)) (node (lf 1433647) (lf 14967087307) (lf 3539303) (lf 1433647))) (node (node (lf 2885787659) (lf 66524279136281) (lf 16980484301) (lf 117659421818926)) (node (lf 5838675991) (lf 106115221553312) (lf 139104664527069) (lf 133056342933606)) (node (lf 352291) (lf 7583965201) (lf 3359035) (lf 352291)) (node (lf 26941189365777) (lf 68725987057741) (lf 3424633) (lf 26941189365777))) (node (node (lf 112710479126669) (lf 4094124083) (lf 132507192074417) (lf 133053121708086)) (node (lf 6789122479188201341064) (lf 118210990497927) (lf 3326211) (lf 6789122479188201341064)) (node (lf 100067236438150) (lf 133605092909203) (lf 3342661) (lf 100067236438150)) (node (lf 132504104607889) (lf 16309346531) (lf 9664225296) (lf 132504104607889)))) (node (node (node (lf 1543577607) (lf 1466517) (lf 108807751488355205353373736) (lf 138548666662936)) (node (lf 97317584773263) (lf 68723839311931) (lf 13724936101522781798484) (lf 136352327729216)) (node (lf 837755303000948874) (lf 1663115) (lf 3522847) (lf 837755303000948874)) (node (lf 12550758539) (lf 999917328870719638) (lf 3473761) (lf 12550758539))) (node (node (lf 13355901063) (lf 101717107957911) (lf 130857723248842) (lf 12482723875)) (node (lf 14161207443) (lf 1581121) (lf 16712007864) (lf 827488)) (node (lf 1812127759) (lf 15906480269) (lf 3457327) (lf 1812127759)) (node (lf 1360113478899384334) (lf 14832722075) (lf 3309933) (lf 1360113478899384334))) (node (node (lf 2885902347) (lf 11511308765289750265880) (lf 16175194343) (lf 131953073193006)) (node (lf 5838921751) (lf 811075) (lf 139104597409980) (lf 136355548954736)) (node (lf 1368103) (lf 62128917192721) (lf 3375425) (lf 1368103)) (node (lf 35737416622097) (lf 16980353237) (lf 3187075) (lf 35737416622097))) (node (node (lf 3154255887) (lf 3959840795) (lf 1085498367919390896) (lf 12482797626)) (node (lf 828750302635278472) (lf 126458200121478) (lf 3514795) (lf 828750302635278472)) (node (lf 3825541159) (lf 696403) (lf 3244363) (lf 3825541159)) (node (lf 1466419) (lf 893029) (lf 131951059927056) (lf 1466419)))) (node (node (node (lf 4764852231) (lf 2007225) (lf 136905372803273) (lf 105563585773596)) (node (lf 97317584773257) (lf 68723839311917) (lf 139104664576213) (lf 15435874371)) (node (lf 10478020865789331144716) (lf 6241787981) (lf 3260709) (lf 10478020865789331144716)) (node (lf 3020251149) (lf 6510272537) (lf 3162467) (lf 3020251149))) (node (node (lf 84122371432583) (lf 101167352037526) (lf 130857051963562) (lf 16107044899)) (node (lf 1243039678253408274) (lf 175926223011888) (lf 942139) (lf 16643981408)) (node (lf 157231907782670) (lf 183623811121166) (lf 3277107) (lf 157231907782670)) (node (lf 97318524477583) (lf 122060556353738) (lf 3482023) (lf 97318524477583))) (node (node (lf 11476787339) (lf 106115288719513) (lf 16040911023) (lf 102266795671606)) (node (lf 118207768879239) (lf 14228750536) (lf 1958111) (lf 138555109113976)) (node (lf 30239724199943) (lf 114912656949392) (lf 3506497) (lf 30239724199943)) (node (lf 62126769446957) (lf 16980353181) (lf 3391869) (lf 62126769446957))) (node (node (lf 122891) (lf 103916399648923) (lf 7718330419) (lf 126456320278586)) (node (lf 1946378251) (lf 860233) (lf 3457297) (lf 1946378251)) (node (lf 7046832169) (lf 14832804051) (lf 3457359) (lf 7046832169)) (node (lf 12550856883) (lf 1612345848116297766) (lf 85772107743256) (lf 12550856883))))) (node (node (node (node (lf 155659) (lf 16308920467) (lf 1071984270166999206) (lf 10201096216)) (node (lf 96216999387275) (lf 103366643826842) (lf 133605898215603) (lf 12885450816)) (node (lf 102814874558611) (lf 15638077641) (lf 3391773) (lf 102814874558611)) (node (lf 32438747504683) (lf 5839052823) (lf 3424599) (lf 32438747504683))) (node (node (lf 10134560903) (lf 1499191) (lf 16040960227) (lf 126454307012636)) (node (lf 3422740499) (lf 12685107357) (lf 16980549845) (lf 14362083414)) (node (lf 121506840682645) (lf 14027432139) (lf 3162411) (lf 121506840682645)) (node (lf 4094009357) (lf 6510157849) (lf 3424615) (lf 4094009357))) (node (node (lf 1138699) (lf 66524816023607) (lf 13429788191944442740780) (lf 102266258800686)) (node (lf 1237015) (lf 106115490054320) (lf 8389500989) (lf 16643981413)) (node (lf 88521156264080) (lf 6510223433) (lf 3506487) (lf 88521156264080)) (node (lf 1071952929991475342) (lf 1810525) (lf 3342709) (lf 1071952929991475342))) (node (node (lf 7453250302387237781643) (lf 16711622809) (lf 13577312604388730732592) (lf 12214640694)) (node (lf 963870385950048390) (lf 6912794631) (lf 3260675) (lf 963870385950048390)) (node (lf 127005875364007) (lf 16309199059) (lf 3227973) (lf 127005875364007)) (node (lf 106114751783057) (lf 193520556802128) (lf 100065222246416) (lf 106114751783057)))) (node (node (node (lf 1204363) (lf 133603213598867) (lf 66528037642343) (lf 131951596797976)) (node (lf 10035389090457605750796) (lf 1548349) (lf 133605831098546) (lf 126456722931776)) (node (lf 12550643867) (lf 5167996939) (lf 3440927) (lf 12550643867)) (node (lf 102816082649227) (lf 999917328870719638) (lf 3244381) (lf 102816082649227))) (node (node (lf 11208351879) (lf 1396146674501828630) (lf 15906463915) (lf 138548935098396)) (node (lf 10403094675) (lf 16980123837) (lf 16712106216) (lf 133055269191766)) (node (lf 8117414157133615939724) (lf 15906513101) (lf 3359023) (lf 8117414157133615939724)) (node (lf 11142049619144025096206) (lf 14967087259) (lf 3309929) (lf 11142049619144025096206))) (node (node (lf 1812062219) (lf 35737953443865) (lf 139104396091597) (lf 11677728814)) (node (lf 3691175955) (lf 581699) (lf 139104664527037) (lf 136354877866086)) (node (lf 417827) (lf 62128917192781) (lf 3391803) (lf 417827)) (node (lf 62125695688749) (lf 53332555702301) (lf 3449251) (lf 62125695688749))) (node (node (lf 112159850864778) (lf 4094124075) (lf 132507057856689) (lf 136351656640566)) (node (lf 720660063086346376) (lf 127008023044231) (lf 3350935) (lf 720660063086346376)) (node (lf 126456052433063) (lf 16309182611) (lf 3162439) (lf 126456052433063)) (node (lf 105564995960976) (lf 16242229475) (lf 117657408552976) (lf 105564995960976)))) (node (node (node (lf 2617319431) (lf 2007219) (lf 136905372803303) (lf 95667980976156)) (node (lf 114909770817679) (lf 33539064438813) (lf 139104933028083) (lf 138551351017536)) (node (lf 1286173) (lf 1679437) (lf 3178789) (lf 1286173)) (node (lf 102266259726474) (lf 6510272597) (lf 3490145) (lf 102266259726474))) (node (node (lf 13356032135) (lf 100617327796375) (lf 130857723248810) (lf 12885426211)) (node (lf 12013756563) (lf 35738222010417) (lf 136905574121656) (lf 15435874400)) (node (lf 19193348118) (lf 183623811153990) (lf 3506479) (lf 19193348118)) (node (lf 1360112928808026126) (lf 14967005339) (lf 3285391) (lf 1360112928808026126))) (node (node (lf 5033517067) (lf 12953526455) (lf 16175194287) (lf 133052584837166)) (node (lf 100615582834835) (lf 11953940565911115726914) (lf 139104597278908) (lf 138554572243056)) (node (lf 30239724216359) (lf 132505178579089) (lf 3408193) (lf 30239724216359)) (node (lf 62126769446959) (lf 14832803997) (lf 3219847) (lf 62126769446959))) (node (node (lf 139279) (lf 3959775259) (lf 1085498367650955440) (lf 117660227125306)) (node (lf 828750302635262088) (lf 1646665) (lf 3547567) (lf 828750302635262088)) (node (lf 2751782921) (lf 761941) (lf 3342667) (lf 2751782921)) (node (lf 32439284424723) (lf 958565) (lf 133050571571216) (lf 32439284424723)))) (node (node (node (lf 2617434119) (lf 1548437) (lf 136355549880550) (lf 10469531676)) (node (lf 7674638247921714299016) (lf 68723839311901) (lf 16980549875) (lf 16107044931)) (node (lf 10478164998020038606868) (lf 7315529805) (lf 3309861) (lf 10478164998020038606868)) (node (lf 7315234859) (lf 8120885273) (lf 3260771) (lf 7315234859))) (node (node (lf 110510650499207) (lf 100617260679318) (lf 1941613) (lf 16241279011)) (node (lf 86321931657363) (lf 175926222979120) (lf 207816020082746) (lf 16912449632)) (node (lf 88521223381137) (lf 183623408467982) (lf 3309875) (lf 88521223381137)) (node (lf 1071953480082866342) (lf 122060556353690) (lf 3506545) (lf 1071953480082866342))) (node (node (lf 13624270987) (lf 136902151184567) (lf 1974385) (lf 105565330604086)) (node (lf 118209782161559) (lf 1630279) (lf 1949918) (lf 118209782161559)) (node (lf 56628540203047) (lf 1728595) (lf 3522881) (lf 56628540203047)) (node (lf 35737416572945) (lf 139103053652125) (lf 3416479) (lf 35737416572945))) (node (node (lf 3154239499) (lf 103916399583387) (lf 7718199347) (lf 131953878499386)) (node (lf 3959660571) (lf 598025) (lf 3490065) (lf 3959660571)) (node (lf 3825541129) (lf 16443416787) (lf 3490127) (lf 3825541129)) (node (lf 12282388627) (lf 1612345848116068390) (lf 95667712540696) (lf 12282388627))))) (node (node (node (node (lf 9518817198302440800262) (lf 102816619585683) (lf 1071984270166769830) (lf 117657945423896)) (node (lf 96216999387271) (lf 103366643761306) (lf 134156727894226) (lf 117660629778496)) (node (lf 10537361555) (lf 15638012041) (lf 3522845) (lf 10537361555)) (node (lf 32438747488267) (lf 1540278906820018198) (lf 3473751) (lf 32438747488267))) (node (node (lf 11208302727) (lf 31339772796951) (lf 16040960203) (lf 131951865233436)) (node (lf 3422773267) (lf 16980091067) (lf 2039929) (lf 14362124374)) (node (lf 6936696433977169445004) (lf 14832738507) (lf 3244331) (lf 6936696433977169445004)) (node (lf 7315365933) (lf 8120967193) (lf 3457383) (lf 7315365933))) (node (node (lf 1006739467) (lf 31339772715033) (lf 16980517101) (lf 105564793733166)) (node (lf 1677910035) (lf 106115490054304) (lf 8389369917) (lf 16912449637)) (node (lf 105563922071696) (lf 7584096337) (lf 3522871) (lf 105563922071696)) (node (lf 1450033) (lf 68725987057749) (lf 3252619) (lf 1450033))) (node (node (lf 1155085) (lf 136902151184537) (lf 1657386792527724592) (lf 126456051843126)) (node (lf 1253401) (lf 98531217821732469624815622) (lf 3285391) (lf 1253401)) (node (lf 127005338427527) (lf 16309215443) (lf 3260741) (lf 127005338427527)) (node (lf 132504104607919) (lf 1859683) (lf 102264245534736) (lf 132504104607919)))) (node (node (node (lf 9799024774) (lf 1515699) (lf 62129454243881) (lf 133051108442136)) (node (lf 10035389090457605750792) (lf 35738222026797) (lf 2007157) (lf 131954281152576)) (node (lf 12550627475) (lf 1486229663507824650) (lf 3473695) (lf 12550627475)) (node (lf 12550791339) (lf 122060220809366) (lf 3318163) (lf 12550791339))) (node (node (lf 13355835527) (lf 1396146674501730326) (lf 16040878251) (lf 11677319203)) (node (lf 10403111059) (lf 139101174472861) (lf 136905574121656) (lf 136353804124246)) (node (lf 8117414155484147122316) (lf 14027432077) (lf 3408175) (lf 8117414155484147122316)) (node (lf 1360113478899417126) (lf 14832787659) (lf 3342697) (lf 1360113478899417126))) (node (node (lf 2885804043) (lf 66524816023593) (lf 138554573168844) (lf 11677769774)) (node (lf 5838659603) (lf 614467) (lf 139104127525053) (lf 138553901154406)) (node (lf 811043) (lf 53331750395921) (lf 3522875) (lf 811043)) (node (lf 35737416622121) (lf 68725987057693) (lf 3539321) (lf 35737416622121))) (node (node (lf 112160656171146) (lf 4094124059) (lf 1085498367919587536) (lf 138550679928886)) (node (lf 828750302635278484) (lf 117661167575174) (lf 3449251) (lf 828750302635278484)) (node (lf 126455515504774) (lf 1089988771796639890) (lf 3211591) (lf 126455515504774)) (node (lf 131953275027600) (lf 827491) (lf 9664462864) (lf 131953275027600)))) (node (node (node (lf 1543626759) (lf 1548473) (lf 132506789404873) (lf 100066027552796)) (node (lf 97316510998665) (lf 68723570860061) (lf 136905641320661) (lf 14362001475)) (node (lf 51129237069837) (lf 6241755211) (lf 3195173) (lf 51129237069837)) (node (lf 3288703019) (lf 6510272585) (lf 3514795) (lf 3288703019))) (node (node (lf 7305658333200028598407) (lf 101167352135846) (lf 130857723052202) (lf 14362001443)) (node (lf 14161240211) (lf 1441187618913452080) (lf 1024115) (lf 16107044960)) (node (lf 19193348110) (lf 1504246260973486094) (lf 3522863) (lf 19193348110)) (node (lf 97318524510375) (lf 14966939803) (lf 3375473) (lf 97318524510375))) (node (node (lf 10403029131) (lf 12416639129) (lf 1958119) (lf 136351119769646)) (node (lf 118207768879251) (lf 1679561) (lf 139104060407996) (lf 136355683172466)) (node (lf 56628003282983) (lf 132505178546321) (lf 3440961) (lf 56628003282983)) (node (lf 62125695688721) (lf 16980353229) (lf 3244411) (lf 62125695688721))) (node (node (lf 3154255887) (lf 11584825526706189451290) (lf 1990771) (lf 12483035194)) (node (lf 1269787) (lf 7047028807) (lf 3383707) (lf 1269787)) (node (lf 7046766631) (lf 696341) (lf 3359055) (lf 7046766631)) (node (lf 63225878470707) (lf 1892455) (lf 136349106503696) (lf 63225878470707)))) (node (node (node (lf 4764917767) (lf 2007229) (lf 131957033582792) (lf 117658213859356)) (node (lf 7674638256168252850312) (lf 12953559227) (lf 139104933028053) (lf 16241279043)) (node (lf 10478164998020038606860) (lf 5436448781) (lf 3326245) (lf 10478164998020038606860)) (node (lf 4094042157) (lf 8120967253) (lf 3309923) (lf 4094042157))) (node (node (lf 110511187370119) (lf 1515577) (lf 68727060930637) (lf 16643981347)) (node (lf 10537345173) (lf 106115557171377) (lf 2072701) (lf 15435874405)) (node (lf 106113677893785) (lf 1712209) (lf 3359031) (lf 106113677893785)) (node (lf 8781442908838841073806) (lf 122060556288154) (lf 3539313) (lf 8781442908838841073806))) (node (node (lf 11476885643) (lf 136901614297241) (lf 62129722499121) (lf 12214362166)) (node (lf 118209782145171) (lf 5839069255) (lf 3162371) (lf 118209782145171)) (node (lf 56628003266567) (lf 63227757748243) (lf 3547567) (lf 56628003266567)) (node (lf 62126769446953) (lf 1135028616360984732) (lf 3383707) (lf 62126769446953))) (node (node (lf 3154239495) (lf 102816351084699) (lf 63228563054643) (lf 133053390143546)) (node (lf 3959644179) (lf 7047028745) (lf 3178773) (lf 3959644179)) (node (lf 7046897705) (lf 16443482325) (lf 3539279) (lf 7046897705)) (node (lf 16308953267) (lf 1612345298024710182) (lf 100065759117336) (lf 16308953267))))) (node (node (node (node (lf 1138823) (lf 133603213631667) (lf 1071983720075411622) (lf 10201333784)) (node (lf 79174434898054) (lf 846779546229620890) (lf 134156727894194) (lf 12885688384)) (node (lf 102814874558603) (lf 1044949476249747592) (lf 3359007) (lf 102814874558603)) (node (lf 10994466657705893576714) (lf 122609976533143) (lf 3490135) (lf 10994466657705893576714))) (node (node (lf 13355786375) (lf 31339772698647) (lf 15906660555) (lf 133051376877596)) (node (lf 5570453523) (lf 139100906021021) (lf 8121032761) (lf 126458199326806)) (node (lf 8117288054694580748428) (lf 15906480331) (lf 3309867) (lf 8117288054694580748428)) (node (lf 90673421238059478307651596) (lf 14967087315) (lf 3506535) (lf 90673421238059478307651596))) (node (node (lf 1812045835) (lf 66524279136297) (lf 16175177933) (lf 11677491246)) (node (lf 3691192343) (lf 106115489988768) (lf 14020088509751603462204) (lf 131956831289446)) (node (lf 319523) (lf 6510223377) (lf 3211577) (lf 319523)) (node (lf 35737416622125) (lf 53332555767837) (lf 3375481) (lf 35737416622125))) (node (node (lf 86321394720907) (lf 1531963) (lf 1657386792259289136) (lf 131953610063926)) (node (lf 88520954929301) (lf 127008023060679) (lf 3293443) (lf 88520954929301)) (node (lf 127005875298439) (lf 14430134419) (lf 3293509) (lf 127005875298439)) (node (lf 132503030849681) (lf 13060808269526108487714) (lf 105562780467216) (lf 132503030849681)))) (node (node (node (lf 1105927) (lf 1548467) (lf 108807751456828358694338600) (lf 136349643374616)) (node (lf 79724190736521) (lf 35738222026781) (lf 13724918087124272316500) (lf 133053792796736)) (node (lf 12550627467) (lf 1679563) (lf 3490079) (lf 12550627467)) (node (lf 11745452171) (lf 122060220711062) (lf 3375457) (lf 11745452171))) (node (node (lf 11208417415) (lf 1396146124410372118) (lf 15235375275) (lf 12214255651)) (node (lf 12013723795) (lf 16980091037) (lf 16712106168) (lf 138552827412566)) (node (lf 8117414157133615890572) (lf 15906611405) (lf 3440943) (lf 8117414157133615890572)) (node (lf 1360113478899417102) (lf 14832787611) (lf 3244397) (lf 1360113478899417102))) (node (node (lf 5033287691) (lf 66524816023577) (lf 1974511) (lf 126455514972206)) (node (lf 3691175943) (lf 680003) (lf 139104597410012) (lf 133057014022256)) (node (lf 1315106069726691362) (lf 62128917192777) (lf 3350935) (lf 1315106069726691362)) (node (lf 62125695688745) (lf 12839492372788570325020) (lf 3162491) (lf 62125695688745))) (node (node (lf 1171471) (lf 3959840811) (lf 1085498367919587504) (lf 105565599039546)) (node (lf 828746454143238280) (lf 126457260597382) (lf 3482023) (lf 828746454143238280)) (node (lf 126456052375686) (lf 1744981) (lf 3162443) (lf 126456052375686)) (node (lf 131954281685136) (lf 860261) (lf 126453501706256) (lf 131954281685136)))) (node (node (node (lf 2617368583) (lf 1515669) (lf 136904835915977) (lf 102265050841116)) (node (lf 114910844559501) (lf 35738221912093) (lf 16712114419) (lf 786499)) (node (lf 51131384569883) (lf 7315497035) (lf 3227941) (lf 51131384569883)) (node (lf 4094009387) (lf 8120967255) (lf 3539297) (lf 4094009387))) (node (node (lf 9740205152083657170950) (lf 101167352135830) (lf 129757540335786) (lf 786467)) (node (lf 14161436819) (lf 175926223011896) (lf 1024059) (lf 16241279072)) (node (lf 19193315342) (lf 183623811153934) (lf 3162419) (lf 19193315342)) (node (lf 131403519221931) (lf 14161633435) (lf 3457393) (lf 131403519221931))) (node (node (lf 10403045515) (lf 16711622839) (lf 1958063) (lf 138550143057966)) (node (lf 100615582834823) (lf 1745097) (lf 1139544861982818492) (lf 138554706460786)) (node (lf 56628540153895) (lf 131955422757064) (lf 3473729) (lf 56628540153895)) (node (lf 35737416605713) (lf 14832738461) (lf 3342715) (lf 35737416605713))) (node (node (lf 3154239499) (lf 103916399648939) (lf 7718330451) (lf 12483076154)) (node (lf 1946378259) (lf 663625) (lf 3178761) (lf 1946378259)) (node (lf 3825606697) (lf 6241820693) (lf 3440975) (lf 3825606697)) (node (lf 11289920815357025861650) (lf 1612345848116297798) (lf 138548129792016) (lf 11289920815357025861650)))) (node (node (node (lf 4765048839) (lf 2007189) (lf 136355080093896) (lf 10469769244)) (node (lf 1204243) (lf 106115557187741) (lf 16980582645) (lf 16643981379)) (node (lf 121506840682651) (lf 7315628109) (lf 3162407) (lf 121506840682651)) (node (lf 3288702989) (lf 6510256153) (lf 3342691) (lf 3288702989))) (node (node (lf 110511187435657) (lf 35737953558569) (lf 68727060930605) (lf 16912449571)) (node (lf 117108525703317) (lf 106115557105825) (lf 8389566525) (lf 16107044965)) (node (lf 106113677893777) (lf 6510223437) (lf 3424567) (lf 106113677893777)) (node (lf 1071953480082866318) (lf 120960373571738) (lf 3277173) (lf 1071953480082866318))) (node (node (lf 13624369291) (lf 12953526425) (lf 1657386792527921232) (lf 117659958689846)) (node (lf 118209782145159) (lf 6912811079) (lf 3187075) (lf 118209782145159)) (node (lf 88858040197222780681601030) (lf 12470512450370236071954) (lf 3178821) (lf 88858040197222780681601030)) (node (lf 62125695639569) (lf 1827031) (lf 85771570872336) (lf 62125695639569))) (node (node (lf 122887) (lf 846779546229620890) (lf 134706483716307) (lf 136351925076026)) (node (lf 3959644171) (lf 14027399367) (lf 3162395) (lf 3959644171)) (node (lf 7046766601) (lf 14832803989) (lf 3277139) (lf 7046766601)) (node (lf 12550824083) (lf 131407143526567) (lf 102264782405656) (lf 12550824083))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x192a36dc3650711 0x191236ec5ed03aa 0x179a36fc1d503c2 0x1b7e36f85e103a6) (w 0x6ba370c3450665 0x17742d046e380e2 0xff4373c5510dcb 0x1bae2ee85068dd3)) (q (w 0x1bbe09986ed8aa2 0x168c378c5cb0a5d 0x1acc20586b88de7 0x1bde1d286088deb) (w 0x182a37cc5dd0aa1 0x1bee36886b5074a 0x142a2adc4f30ab5 0x1aca37ec5a30b96))) (q (q (w 0x156237bc6cb0dee 0x1bfe28782bb09e2 0x15542e4c5cb0b91 0x1c0615d85558952) (w 0x14aa381c3e90801 0x1bac2c747058bba 0x1522384c1370e0f 0x13bc2d245498bba)) (q (w 0x1be637c852a8e17 0x1442386c5dd0b69 0x1c3e09a851189e6 0x110c2b185c50b5d) (w 0x165427d444385a6 0x16be0c681c289f7 0x3d4388c1810509 0x141c2958135035e)))) (q (q (q (w 0x58411c44f589ea 0x81c140450781ae 0x1c4e0e982ba8a57 0x1c5629885b90a19) (w 0xe3a38bc28f0c49 0x129c233471981b2 0x1c6e2a885b50576 0x14da38ec20b0019)) (q (w 0x90c11445378ba2 0x168638685a08e3f 0x6cc390c7150269 0x1c96135826d0e47) (w 0x1a1a393c0c7026d 0x11142364729827a 0x1cb624984888e57 0x4da397c4450861))) (q (q (w 0x12aa398c2b90dda 0x16542c947338832 0x1cde1f185590e6b 0x15ea39cc5b90af1) (w 0x1cee299857b8b2a 0xf8a276c4ed0a7d 0x424006473d8e0e 0x176c2a5473f820a)) (q (w 0x1cde39b82b88a97 0x14c23a0c1630375 0x155c0d8853189de 0x14f62ee853c8e87) (w 0x1d1e11687458aa2 0x8b42a1c4f10a85 0x172c2c147498a1e 0x16023a5c50b0b07))))) (q (q (q (q (w 0x13b428545818bba 0x119c27985bc8e9b 0x143c2a1822e8e9f 0x1d4605680e28a87) (w 0x1ab23a9c4f30a69 0x1d56342865f0486 0xb623abc1630475 0xe5c335475987aa)) (q (w 0x1d76330865f0eb7 0x143a2ecc5db0bb1 0x90c35c44f189e2 0x1452287c6610d0e) (w 0x151e0a785470ba6 0x14e23afc29d0ce5 0x139628c81f709ca 0x147228cc55f05a5))) (q (q (w 0x15a4275c14f09d6 0x124c257451d85a6 0x1d8e08782848ec3 0xa0a3b2c497095d) (w 0x17414047678542 0x1c142c747698506 0x1db60c5800c8ed7 0xd9c1c6476f8c96)) (q (w 0x1dce0c684348ee3 0x182a3bac1e50585 0xfa4219477788ce 0x1dee3a182b88ef3) (w 0x163c2eec5dd0ae9 0x1b3420986d28efb 0x1e0624984aa8eff 0x1a9a3c1c7390a19)))) (q (q (q (w 0x11c23c2c6a90826 0x1bc429f47878896 0x1bc62e585768a7f 0x1e260b184590809) (w 0x18aa3c5c1630385 0xfea3c6c291051e 0x1bfc09b478f8816 0x9462a382508f23)) (q (w 0x1c5409b45478d86 0xc0c20f47938362 0x188a3cac47108de 0xa023cbc67901f6) (w 0x8da3ccc29d03f2 0x16da3cdc0d3040a 0xe5c32a479d89de 0x74415d479f8c92))) (q (q (w 0x1e8e0f882808f43 0x1e9610682150505 0x6ca3d3c551056d 0x174426e47a98a7e) (w 0x53c00285130f57 0x1ebe2a882b88f5b 0x1ec60d786f90571 0x137626f84dd0009)) (q (w 0x137e12082430c1d 0x1532388c28b0e21 0x56c1fe44f389e6 0x1ece27785408a9b) (w 0x10ca3dac2430575 0x1c342ba47b7888a 0x16dc27785568aeb 0x16de22284ce89df)))))) (q (q (q (q (q (w 0x8aa386c3d10eb1 0x1d6615b87458e8a 0x134a3dcc0d50715 0x4341dd47bb8426) (w 0x135410e84ce8f7b 0x16963d985a48f7f 0x11b23d9c37b06d9 0x17442b747c1882a)) (q (w 0x1f0e15084d28adf 0x74c32881d10be1 0x92434847c58352 0x1f1e1b283c08493) (w 0x18622e5c5cb0b45 0x107c2364295852a 0x14fe29f81ac883f 0x1f2625582190961))) (q (q (w 0x8b23e5c53d0b69 0x12c22d2c3fb0b4a 0x107425547cd8812 0x1f4618883c08f9f) (w 0x14d23e9c531035d 0x5b411d45358e9e 0x1f56276822a8e9f 0x1f5e1648215058d)) (q (w 0xb4c00287ab0abd 0x1f6610782c48f57 0x8ea3edc1f30f59 0x81c14447dd840e) (w 0x1f8614584d48fbf 0xe323f1c5950b75 0xc3c1de47e586ca 0x13940a747e787aa)))) (q (q (q (w 0x1de622a877889cb 0x8da3f4c2070915 0xbfc20247eb83f6 0xfa424247ed8606) (w 0x8ac3a681368fdf 0x1fce10a84ae8fe3 0x11ca3fac29b056d 0xb123fbc4d90826)) (q (w 0x87414047f9827a 0x3ec09947fb8426 0x1ffe22484308ffb 0x10e22c9c7e30b25) (w 0xa2c14247e38622 0x4cc3a6822a9003 0x200e10684ae8e9b 0x117a402c4950912))) (q (q (w 0x6443ef4807868a 0x202e25b86429013 0x1782406c29f0ff1 0x15a416945e18136) (w 0x1222407c33f0ad3 0x1e7c325481183fa 0x201440ac3df1027 0x205e1f28438900b)) (q (w 0xd1422f85a107ed 0x16542c345a18816 0xbbe17783888b0f 0xe322a2c55d0a89) (w 0x136a2cac3890062 0xee41be84850846 0x109426d4819900a 0x64a402c8051032))))) (q (q (q (q (w 0x1654177481984fa 0x206e1a2846485df 0x8d411b802f02d9 0x10e402e8818903b) (w 0x12043e748198916 0x207c24b8488903f 0x20641f285a10caa 0xf7c324864b05c2)) (q (w 0x10ec1dc83bf09b2 0x193c328832f064e 0x168640282d9088e 0x201624282130915) (w 0x16862d0881987d2 0x4ca40fc4970f9d 0x17442af482181a2 0xb622afc2d30b32))) (q (q (w 0x102c1fb482386c6 0x125c0fe8486904b 0x1fce3f984d2904f 0x121a2b1c56305a5) (w 0x98c2fd4829892e 0x192432583990eca 0xbb2415c5a106ca 0x1004416c4030066)) (q (w 0x16841b2879e905f 0x12aa2d0c64b1056 0x124c267482b8826 0x2042419c70d1063) (w 0x159c1694811892e 0x207c17788128acf 0x110e0d08442906b 0x205640f88151069)))) (q (q (q (w 0xfdc1fe81750821 0xe3406a85fa82eb 0x83c268481f874a 0xf8a41ac4930912) (w 0x20e619b88378efa 0x125c24482011015 0x16e428681349017 0x1cc19c85798af2)) (q (w 0x20d440586569077 0x20d622784da9017 0xe5c3254815902a 0x195440a83df0c92) (w 0xf02405c5a11016 0x113c20f4815821e 0x20f61e884ce883f 0x20fe32788250ca1))) (q (q (w 0x1b842d1c6f10b45 0xa0a378c651107e 0xca41dc483f853e 0x210617086e08653) (w 0x202a421c0af0019 0x3d4144480b9032 0x211e0398134908b 0x8d2424c2410575)) (q (w 0x12ba425c237005e 0xf7c3e3484d84b6 0x61e0a481868f8f 0xb92248c3f30921) (w 0xb3418642e58596 0x6260a48188861b 0x1042207c3ef081d 0xfcc247441187de))))))) (q (q (q (q (q (q (w 0x7de0a581f6891f 0x11020afc14702bd 0xb3c1af444187e2 0xf9e0a683e686bf) (w 0x122a3c63d0a8d 0x13a400244e789ce 0x1386270800489d3 0x53a002c4e30009)) (q (w 0x14540a744e38a26 0x145628b814e8a27 0x69a0a7c51b029d 0x158416941a78a52) (w 0xb4e2b282d28a2f 0x12ea28dc5d50975 0x173c25d45298bae 0x140e2ed85028977))) (q (q (w 0x141227cc5b909f1 0x17442cc45058aba 0x15862e8856a8abb 0x147a27fc5d109fd) (w 0x1744291451f8ba2 0x12ee2e884ba8a47 0x145a289c5d30a25 0x171427045178ba6)) (q (w 0x14562e2851489c3 0x166a2b1c5c50ac5 0x16cc00245658b66 0xb4e2d982d2800b) (w 0x159a273c58d09cd 0x153c27445678b1a 0xfb416883e689d3 0x24058874e87cf)))) (q (q (q (w 0x14ee273853a87db 0x136a2a7c5790675 0xa64275456b88a2 0x166624a882a8b1b) (w 0x167a2cdc79d08c9 0x144409b45b389d2 0x15e62bc83368b73 0x13522e2c0730692)) (q (w 0xbac1c845cf8542 0x174e16d83328ba3 0x134a2eac43b0861 0x174c1c445d786f6) (w 0x176e061838e8ba7 0x32415c43b08bd 0x159c2d5484f8056 0x11042b385b090a3))) (q (q (w 0x16c6056800c8883 0xeec056805f0019 0x214e1c685950772 0x1ee442ac0d90019) (w 0x10fc21e851c8f73 0x215e0f682c8887f 0x1fd242cc21509a5 0x3d41de485b847a)) (q (w 0xd6c18483b890bb 0x218607a882090bf 0xa0a1f6c0b707d9 0x64172486383e2) (w 0x219620a84008033 0xb1a433c2130505 0xbfc23642c783d2 0xc0c23748698602))))) (q (q (q (q (w 0x64199486b88e2 0x11543814019866e 0x21b61f484308e07 0x126c243486f88aa) (w 0xc6418a833290e3 0x21ce22287be8633 0x21d616c83631015 0xf3a43bc2ab0589)) (q (w 0x214a1e7c5630b16 0xc3c218458b87be 0x7a41644447888e 0xccc027830c90f3) (w 0x113c395404f8672 0x174606f85d08e57 0x117c233831f0885 0x21cc32844438816))) (q (q (w 0x1954323864d0886 0x214a43dc6570786 0x16b2429c3df06ca 0xc3c43a45ad89d6) (w 0x1f1c08483dc90fb 0x202c173838890ff 0x220e1ef84da9103 0xc4416a82d710fd)) (q (w 0xe2a43fc3651016 0xb9c38647b98f72 0x162e1ef83890b16 0x1f92442c1090f8d) (w 0x43c3e8488781b6 0x222625c86430fa3 0xef2445c45509b5 0x134a446c10f0622)))) (q (q (q (w 0xc441df488f854a 0xa942684891821e 0x22561d882829127 0x21b42d082d50899) (w 0xc0420145a188aa 0xa84142486d880e 0x22661528282912f 0xa8444dc44509a9)) (q (w 0x227e0858282913b 0x121a450c2ab09a1 0x21ec1f148a3843a 0x1ce42ee85910b6a) (w 0x3641c582db0666 0x434184864f001a 0xd141dd83b90b16 0xf7c44688730ca2))) (q (q (w 0xbac1c7458b8cae 0xa24107828490f7 0x229e174838e914b 0x12d432b844905b2) (w 0x12e4321888d001a 0x3643df865307be 0x162c1b38361001a 0xe841ce83a50bf6)) (q (w 0x12e432b8643111a 0xf7c32a8653096a 0x162e3cf88530f3e 0x113c22288690711) (w 0x22ae25b86571153 0x3ec456c73d0265 0x19441a2838d0186 0x1c341ec86131156)))))) (q (q (q (q (q (w 0x12dc329865706ca 0x184e1e183df0972 0x1e7c455c3df1069 0xc2441b86e0915f) (w 0xba4006810d0782 0xe942fd87b905b6 0x19441a283df1112 0x64438c800c8f73)) (q (w 0x102c22f843b086e 0x1e74445864f07d6 0x20de1e183e30b22 0x644205882b086d) (w 0xb9c006864f07d6 0x16443ce883705d2 0xeb41d285fb07c6 0x19441a287b906ce))) (q (q (w 0x12d432b870d115e 0x190c1e183df0ca6 0x19543cf858b0c26 0xba438e82888f73) (w 0x42c3e3842f0712 0xb5416b880507ba 0xd941ef880b10fe 0x20ac454870c9057)) (q (w 0xe22415c36507be 0x1f1c18486f105b6 0x20141ee83e50216 0x202c44082d505ae) (w 0xf761b283df0caa 0x43c378c3110f8d 0xe24174881f001a 0xd9441583dd0e1a)))) (q (q (q (w 0x162c30986430f72 0xf763cf865507be 0xd061a0843d08bd 0x8d221ec3090779) (w 0xf74325458b840e 0x184e1e683e287bb 0xb623cfc23d056d 0x11323dcc3d707a6)) (q (w 0x15bc28c481f865e 0xb8418a882b809e 0xdcc1a28841072a 0x194420c872a906f) (w 0x103a43fc33d068a 0xcc0b4488190a2 0x8e2444c4030802 0xa12457c23b041a))) (q (q (w 0x3341c248b1899a 0x37c43d40cd86ba 0x22ce13282c886bb 0x1f2245ac5730619) (w 0xeb42e948b78826 0x112416c43ad8612 0x99425845d389aa 0x22ee08283ba9173)) (q (w 0x5d245ec2ad09a9 0x1ffa0bac5670b56 0x127c44745ab861e 0x1c3420b87c88fff) (w 0x10da3e4c3dd0ffe 0x1f9c22484d504f6 0x1ffc1ee488f861e 0x12d432b84b90c86))))) (q (q (q (q (w 0x117c32848bf8ca6 0x12aa460c4090832 0xc5c46088c3893e 0x1fc2748573009e) (w 0xccc19c80cd00f2 0x193c316864705c2 0x163c2c085dd0f92 0x21fc1f185910f3a)) (q (w 0x13e1e183dd0e1a 0x1bc039806d0bc1 0x10dc0e281370322 0xe3c21d84670186) (w 0xc1418188c10ca2 0xf7420484190602 0x19241ef83ad1186 0x14442ee879d009e))) (q (q (w 0xf8c2cb858f0b22 0x1c341ea83d910fe 0x1f241f588bf0786 0x195c25c86430c96) (w 0x13e1ee8653096a 0x3362d584d9111d 0x136c181c45507d5 0x8ea1d6c0cd060b)) (q (w 0xcf43fb4591840a 0x18b612b84ae8bc3 0xa8c321c1f90505 0x202c18083888f93) (w 0x18b624b862c90ff 0x21fe1b283df10fd 0x168620b887d0b41 0xf8a43ec36b0915)))) (q (q (q (w 0x10ec268488f8b26 0x23060638132917f 0x230e06b81670471 0x1222462c2070505) (w 0x2162463c4970402 0x1cd41f148c98786 0x20ac44783409197 0xd042af83e6919b)) (q (w 0x17742e585b507ee 0xe541c988cd0aee 0xd142d0864f05c2 0x11d4323864d08b6) (w 0x21fc32484090cae 0x157e13184ae8683 0x111c1cc847f0bf6 0x106422788751016))) (q (q (w 0x20da2fdc87f0c92 0x130422f85b50bba 0x16841a283410c9e 0x21fc32485fb0ca2) (w 0x195c323864d0812 0xd0424b84aa8683 0xd061ee804f0c96 0x117a2d0c21509a1)) (q (w 0x854268843b111e 0x1024257864b068a 0xd0402784930956 0x11142d045fb87ba) (w 0x124c25785fb0ca2 0x23241ee804f0682 0x13c1a08493095e 0x81c40e404f87ba)))))))) (q (q (q (q (q (q (q (w 0xf762ae84e28683 0x12743e745fb87ce 0x104c0b6464d85ae 0x194605782828c9f) (w 0x135a32bc59308c9 0x77427547cf8426 0x34409b480b83b2 0x21d609f82c4906f)) (q (w 0x17062b385c1091d 0x202243fc25f0589 0x3741c6488f821e 0xd8c24248c986d2) (w 0x138c05284dc919b 0x22ee1b588ba919f 0x119a225c44b0f7d 0x127c25748d18b26))) (q (q (w 0x235624d84d291a7 0xdb246bc49b09a1 0xfa424340b7816e 0xbc058800c91b3) (w 0x23760c5828491b7 0x67c18e83750a39 0x237e08e811b02ee 0x19aa470c181035d)) (q (w 0x165c1f148e3849e 0x239e0c6828891cb 0x1962474c3e90871 0x1be40d748eb896e) (w 0x71c0e684e291db 0x1e1e1a9878691df 0x23c60e381cd029d 0xa12479c10b0509)))) (q (q (q (w 0x83c26948f5831a 0xef405a83b891ef 0x23ee100828091f3 0xa0a47ec2a910fd) (w 0xaa4162420b8416 0x20a6100882891ff 0x240614280b30501 0x12d433a82070d6d)) (q (w 0x1c341dd4903896e 0x241e0a881b0920b 0x6c2484c43b08c9 0xc8c1ac45358a6a) (w 0x1d1e3a382ba9217 0x1eb2486c3651009 0x58c11c4197832e 0x1d1e1208746921f))) (q (q (w 0xa12488c28f0571 0x64c21c4913853a 0xa3c1ec861c922b 0xb9e17382d8922f) (w 0x179248cc16d115d 0x74c424491b83aa 0x1be637c81ac9093 0x8a248ec301071d)) (q (w 0x10da48fc5510a7a 0x248618783bd065e 0x248e015802d080d 0x20541b683790779) (w 0x60c0c287ac86f3 0x20560ad86b28f5b 0xb5c1e885d71209 0x175e209840287a3))))) (q (q (q (q (w 0x121a492c2990a39 0x24a624989279006 0xc9e21983270871 0x119a495c2e10671) (w 0x2054330492d8692 0x24be0e98790902b 0x24c633d80fb0c49 0x19d4499c4b70d75)) (q (w 0x24de06887f0926b 0xcda49cc3650909 0x1134219493b868a 0x63c0e14327864e) (w 0x139c293493d88ae 0x6ec02b884e927f 0xa14480884f837e 0x250e086884e9283))) (q (q (w 0x6ea4a2c219090d 0x21b4176494788a6 0x25261f4840685db 0x252e34582e10d09) (w 0x253610682150501 0xe324a7c44508dd 0x1154202436986d2 0x254e24984d092a3)) (q (w 0x16ba4aac29d0589 0x63421c45af88ae 0x248c0b281c092af 0xad648f82b49247) (w 0x247e014802f0381 0x8e411a884309b2 0x256e38684d492b3 0x257618881090779)))) (q (q (q (w 0x4e17d8013006d 0x8743fd805d0505 0xd141f142fb8426 0x74c205846092bf) (w 0x258e15388f292c3 0x1f024b2c2a10585 0x114423747c188a2 0xf640a1446f8826)) (q (w 0x25a602f811092cf 0x1342449c49f1125 0xd5416c496b888a 0x25be08583ba92db) (w 0x6c24b8c3df0719 0xfa4494473b8e76 0x25d61e184d492e7 0x181a4bbc25b0961))) (q (q (w 0x1ae21cdc3970736 0x25e61cd860f0732 0x25ee35183a50c09 0x25fe4bc897d8d5a) (w 0x26061c4830105dd 0x260e30683990d6d 0x136a02cc0590375 0xf7c1c7498588ae)) (q (w 0x16602c81c0930f 0x1544c4c33100d5 0x156094812f09aa 0x210a4c5c4b112fd) (w 0x263614182850316 0x22024c7c45909b5 0xb761f782cb05ba 0x2206132829f0589)))))) (q (q (q (q (q (w 0x199a4c8c18d0ff5 0x128416c4993868a 0x265605e80f28943 0x265239bc28f0e6d) (w 0xf7c36d499784c6 0x111e22784468db7 0x23f23b9c4570ee5 0xe6c4bd48fd827a)) (q (w 0x4e0b980128737 0x20f20b9c13d1101 0x113c4a7483d8932 0xfce1f985c09103) (w 0x10fa16ec2e105b9 0xf54066443f87e2 0xeb61ea83ac819b 0x20b22e0c4590f15))) (q (q (w 0x57a381c70307d2 0xaac161401f803e 0x1e2e1a385f682bf 0xfea416c2530585) (w 0x5440e0494f85c2 0x12dc357497b80de 0x266e17086cc9333 0x1086201886d0841)) (q (w 0x2676366840b0db1 0x10c44cfc0610325 0x21ba4d1c4331343 0x103a3bcc779133e) (w 0xffc243440f8b5a 0x16b61a485ec890f 0x267e364840b0da9 0x2502176c2ed080d)))) (q (q (q (w 0xf6426949a5831a 0x26a60568282934f 0xa024d5c0db046d 0xd242f949ad8302) (w 0x23ce0c688f2935f 0x26c60c684571281 0x13a24d9c3650b29 0xef24dac0f901ee)) (q (w 0x43c14449b78216 0x114c0f381be9373 0xa8c0fc827e9377 0x26f604281c284ff) (w 0xc0e21a8303086d 0x8e24dfc0ad0511 0xbc11b49c18062 0x12ba4e1c2070b16))) (q (q (w 0x41c13f449d893a 0x27160fc89b884ff 0x8da4e3c4570871 0x58c11a49c981ba) (w 0x17403087c69397 0x248e26c892280c3 0xc840d1817b0a39 0x23415c82bb07c6)) (q (w 0x13e42a8858f0116 0x143437583950726 0x1cc1a388470643 0x273e10a8236939b) (w 0x8d2379c6f30361 0x35c0a149d183f6 0x11ac25949d38472 0xaac24f82c309a2))))) (q (q (q (q (w 0x1046428841093ab 0x2222428c35305b1 0xa84140488988a2 0x276615084d093af) (w 0x18124eac26113a9 0x16924edc0d1018e 0x32432f45a582b6 0x6ba4edc9db0bfa)) (q (w 0x56c3c949dd8ed6 0x19ac0ad86ca93bf 0x278e1ef87e493c3 0x1b6a180c3010db5) (w 0x20438449e585fe 0x74415c470992be 0xcea4f3c6870bda 0x27ae17089e98102))) (q (q (w 0x65a4f6c0d10459 0x27be0d881ad009a 0x187c3fa86ed1041 0x205a4f8c0f50216) (w 0xb844f583fd0612 0x27d60e982b893e7 0x8ba4fbc241056d 0x21524fcc0a103e6)) (q (w 0x126c35b485581aa 0x27ee25b84b90d76 0x26a400649fd8cea 0x8dc017821d05f6) (w 0x27fe1098219046a 0x2043c94a0193fa 0x281625a86b69407 0x127c24b8a078d76)))) (q (q (q (w 0x60414089fc9413 0x4dc2868531035e 0xf7c35180d10102 0x2804330864b0426) (w 0x87410c82c3038a 0x282e1ef86a293fb 0x1aec1ef89f10d45 0xa0c34386610936)) (q (w 0x27ec33a8213043a 0x27c650089fd0a1e 0x21cc040892f0d69 0x192c25a86bb0756) (w 0x87414189fd0d0e 0x143c4f886b70426 0x27ec33a89fd1402 0x1c43c8492f9412))) (q (q (w 0x34435149f183a2 0x198449789fb87be 0x269c30e492f9402 0x1b7c3464a018d5e) (w 0xf142b346df8f8a 0x258e0c689628f8b 0x17ee25c828d0bf5 0x15a41a5844307c5)) (q (w 0x32504c39d0742 0xf142b44a0d821e 0xf243e243c58792 0x283e0b184208f8b) (w 0x13aa508c1ff0505 0x2040d84a13848e 0x40e081800c942b 0x1e7423284c107c5))))))) (q (q (q (q (q (q (w 0x285e2ac87350aae 0x1d8a50ac15b1429 0x35c07647638322 0x209400f83f89433) (w 0x63c0df401f8816 0x1cd42da8a089437 0x147c00f85a70dca 0x74c0ec880b09c6)) (q (w 0x2040d7451f83ba 0x28761e6861c9413 0xf8c19f839d0a39 0x287e2ac87350742) (w 0x19ca510c0ff09b9 0x3ec30e4a23896e 0x289e0a8822e944b 0x27da514c45309b5))) (q (q (w 0x18144ed82410e8a 0x33c26e47458cbe 0xd542cc82d89457 0x269a2ccc7f706a6) (w 0xabc35747f78936 0xf8c21d8974945b 0x15643ce873508ca 0x28b43fb49758aae)) (q (w 0x1a8a3fbca230d5e 0x23643534a2f86a2 0xd1422f840b11b3 0x1d5415b85570f3a) (w 0x15a222fc6850d5a 0x79c0a24a31873a 0x1ff406180ee9467 0x26415c85510dd6)))) (q (q (q (w 0x85410d8a3303de 0x19cc30e8685051e 0xdd43d54099838a 0x32c0678045069e) (w 0x1ff409a89750696 0x18d435286950d46 0x46c08e85510dd6 0xae42a9850301f6)) (q (w 0x1aa446a83c3051e 0x197c04c8a330237 0x18743428a230d5e 0x2660e286730fee) (w 0x1bac3fe80c301d9 0x86c14782b90aa2 0x187404c81c5042a 0x26633986850fee))) (q (q (w 0x46c1a7c49b12d5 0x1abc32f81c50132 0x1fdc30e86851446 0x21ac38640998ce6) (w 0x10ec2af845e8237 0xa3c51186af099e 0x1aa434286730c3a 0x288c24d86ae86eb)) (q (w 0x28ce1a2873688bf 0x137409a80450239 0x32c06785110a0a 0xd141f188ad0b2e) (w 0x28cc0ee81d909c6 0xa3c31a86a50d2a 0x1222022c65f01f6 0x46c43941d9874e))))) (q (q (q (q (w 0x288c3578453088a 0xdd41e180448237 0x1a8c08d86a908be 0x116339861d0d0a) (w 0x11208dc6eb0269 0x4ca022c0990fee 0x1f5204cc6eb04e2 0xdd6099850b04d2)) (q (w 0x15444fb445f84da 0xa3c07d88c10dd6 0x11430287f70c3a 0x116342865f0ce6) (w 0x1542282c2af11a9 0x1d144fb87d58132 0x181412089db08be 0x12e435547458cbe))) (q (q (w 0x28ce222846e8fef 0x11451ac7f70ce5 0x1abc51688d4946f 0x2e2516c7f711ab) (w 0x66408e811906ee 0x139c27e8527030e 0x32c067804d09ba 0x3ec13a87fd026a)) (q (w 0x15242818a2d0c3a 0xae42a885530dd6 0x6a432f86350d2a 0x7c40e280e50d0a) (w 0x28d451188d4809b 0x60422b81bc8173 0x1c7c13a806f02a2 0x1bac29e8549026a)))) (q (q (q (w 0x1ab43aa82b70aa2 0x46607d86850cbe 0x1fdc08c849311ed 0x7c435780b90c3a) (w 0x19cc5118a37009a 0x13414587ba809b 0x13651186af146e 0x7c40fa80450d55)) (q (w 0x1a12022c65f0ce6 0x136339804d0e8a 0x61c06580cf127d 0x4740cc80490ffa) (w 0x1bac2a4850304ea 0x12607d85510aa6 0x8f43aa87610fed 0x18740248685056e))) (q (q (w 0x197c31a869507b2 0x1a1448b83c30352 0x1abc3398045009a 0x124c26940459446) (w 0x13607d88468093 0x165c28883d90c3a 0x126c3fb40b987c6 0x1aba08cc2ab09a6)) (q (w 0x46402241878556 0x4663398a230d5e 0x165c30e85110099 0xf0c4bf83e311fa) (w 0x79435486a306a2 0xb0a0ccc1e30bd6 0x6644bf82ab04be 0x288c35780450232)))))) (q (q (q (q (q (w 0x288c0c341998ce6 0xd4405c4187808a 0x1aa41e181e30bd6 0x22b205cc6a313aa) (w 0xf6430e80fb068a 0x61c161826513b6 0x1aa433986a30172 0xf0c022819913aa)) (q (w 0x11651186af0232 0x222205cc9990ce5 0x4661f4877908d6 0x8a20c3c227026d) (w 0xfe20ccc24702a6 0x167c27183e702f2 0x1dc03e84e909ba 0x5e60ad81ad0366))) (q (q (w 0x28aa07ec0fd1441 0xf9c1fc41bd8196 0xdde13082c483eb 0x6b227ec3e707f9) (w 0x7cc1378179038e 0x1c1429e86e50e3e 0x56c15b84b90aa2 0x1a9434a86ad0eaa)) (q (w 0x5e632f86850c6a 0x11432480810e45 0x56c293c27104de 0x19cc02286490cbe) (w 0x220420c88328a93 0x7140e986a9088a 0xad411e87608e47 0x12e435585490e46)))) (q (q (q (w 0x197c339815b02f2 0x1a1405c80450c92 0x1c7c293867282f3 0xadc2a8853d0cbe) (w 0xad634287550d5a 0x21b416c84991199 0x16ac15a852782a2 0x12e4355845507d2)) (q (w 0x5e435380b90ce6 0x12e44b986aa856b 0x19cc0bc86a7056a 0x1f2c38f41798172) (w 0x1c7a15ac15b12c2 0xfa443681510a7e 0x74c15a86a708aa 0x111422486a905b2))) (q (q (w 0x134c26a84990876 0x9a413586ab07b2 0x192432f86ad0972 0x187414580b9008a) (w 0x1a143398179051e 0x280424986aa856b 0xa2c14782b50972 0x12f4339868502f2)) (q (w 0x1fb43e041798172 0x118435442b588a2 0x21ac41e88508a7f 0x1114227854988e2) (w 0x72c0e486a90bd6 0x113c3ca471f838a 0x1f6c0e786a9088a 0x540e2871f00f6))))) (q (q (q (q (w 0x1a9434a81b3035a 0x1c8e0ad83f50c6a 0xfec1f3801d0b65 0xaac1a7401d87f2) (w 0x12421a7c40b0d52 0xf9c1ce85650b7e 0x172c248c3f90952 0x1c8c11645b38b92)) (q (w 0x171c24845bf82b6 0x12462a0853d0e16 0x12f42d9852f0b7e 0x16ce0ad86ab0d5a) (w 0x1ec38f807d0fb5 0x1a9434a81b3035a 0x16fe35682470c6a 0xb8c273807b0271))) (q (q (w 0xfe41fd83e70b3a 0x14bc29985cb09e2 0x56c31a86950b7e 0x16cc112827103e6) (w 0x12e4355834f04de 0x192405c86a302f2 0x197c3568673008a 0xfee248822885c7)) (q (w 0x197c0ad86a3097a 0x1aac1a780450c92 0x5e435686730972 0x9d2248c2e30172) (w 0x1514279822f0262 0x167c1f383f90b52 0x6cc0d6871f1426 0x56c35586350d4a)))) (q (q (q (w 0x27e407f801c8263 0x13b42e58275045e 0x4c4296852f0a96 0x760ad86350d2a) (w 0x16a42a281bd045d 0x138c2cf83e707f2 0x740c281831426 0xd3c1718491048e)) (q (w 0x18d4352869502b6 0x2e402286490cbe 0x12e435586ad02f2 0x7c4438401d8ce6) (w 0x1aac05c86a707d2 0x192207fc6730972 0x6f427141318102 0x24ec2be85110272))) (q (q (w 0x1edc18486a9039e 0x6040c2827311d2 0x1a540d881b30e3e 0x115435186350d4a) (w 0x61625c86ab07d2 0x4ac21d8065034d 0xf6409e871f09aa 0x3f430e84e3055a)) (q (w 0x1a5413a80f501f6 0x32c3d686350d4a 0x66411780cf13b6 0x14bc382854b09da) (w 0x1a5407f81850a5a 0x192432f86350d4a 0x5e409886ad0172 0x12e4355801d0d4e))))))))) (q (q (q (q (q (q (q (q (w 0x16ac29380450ce6 0x74353845507d2 0x2e433984b90d56 0x1961308760803b) (w 0x19cc00e84b90d56 0x6b200ec1790172 0x7d207ec19d0306 0x134a07fc475069e)) (q (w 0x4ae38682d90932 0xf642da889b0a7d 0xa4c07e861d0e0a 0x3f6145819d034a) (w 0x1ec065801509cd 0x1d4c2a281b3045e 0x53c2cf80ff0b52 0x3f41fd82471426))) (q (q (w 0x1a9434a815b069e 0x1aac25e865f0c6a 0x544436812a802b 0xfa42d581310e4a) (w 0x192400a86a708aa 0x5e435180b9008a 0x7413582690516 0x5633984b90d56)) (q (w 0x1aac00a80650d59 0x2e433981790972 0x11142278470802b 0x11638a81ae803b) (w 0x25b2032c945046d 0x241c11c40fd86a6 0x1cc42a880c30e0a 0x7f440e40ff8572)))) (q (q (q (w 0x16448f88428257 0x5e60b1890f046a 0x7620c1c213095d 0x16820c2c1fd0936) (w 0x6143fb41998432 0x54339883510e6 0x76602c8958834f 0x1aa20fac3d909a9)) (q (w 0x21ac4ad41a7834e 0x69e0d380b884eb 0x1fda149c2570029 0x148400f42e387d2) (w 0x93414685130bf6 0x16f42ad82bb0572 0xd1438d84670dca 0x88c33986350d4a))) (q (q (w 0x167a00fc40b002a 0x12e428f83e71016 0x1a9434a86a7003e 0x5411186730c6a) (w 0xb8c507401f8d5a 0x19243518673003e 0x1a1425e845b002a 0x234a00fc1a70172)) (q (w 0x2e400f81a78526 0x5412a897e803f 0x30c01f80ee8527 0x154437587fd0e1a) (w 0xe9415c861d0c0a 0x134414582af0436 0x1eda171c6730936 0x71417183eb1342))))) (q (q (q (q (w 0x1a8c439879503d6 0x1a1414986ad0352 0xa4e00f80b9088a 0xfa4171c1fd10e1) (w 0xd4e1aa87c0869f 0xa4c3fb84450ef1 0x2e400f81a90ce6 0xa2c1e184d28527)) (q (w 0x156c39a82b907c6 0xd1423385bd0b76 0x12e435581d30936 0x2e400f840b0ce6) (w 0x1ab435386850d46 0x5200fc2930d52 0x19cc00f87f7069e 0x1c42f5401f8172))) (q (q (w 0x10541aa84728527 0xd5641e82d8869f 0x7e00f81a70171 0x9741fdc4170961) (w 0xae41358a088923 0x119c38285bd0ab6 0x1a9c356840b0e36 0x115c32481d308aa)) (q (w 0x69c22786a9068a 0x1f3423341a78ce6 0x1a140d386a289e7 0x8d200fc01f0172) (w 0x21f20d3c20f042a 0x30c11c42098412 0x2072289c13702a2 0x147e12d841303ca)))) (q (q (q (w 0x148634981d10dc5 0x19b4293c243056d 0x90c30a452d8d26 0x14ee29d81f68a7f) (w 0x6fa2a5c073106d 0xa8c142459d831a 0x16ae08585a1831a 0x53a2d9c9890259)) (q (w 0xadc15c823f03ae 0x13ac0ed832083af 0xf143e281d70532 0x1bac2c7855107c6) (w 0x76e1a381d7906e 0x1ed22d5c5ab0289 0x1c440d745bf83a2 0x8fc49245c78572))) (q (q (w 0x75c3c88731069a 0x1b640e8807101a2 0x1a7c361863d0d22 0xe5c1ca83930eba) (w 0xd361c085ab009e 0x8e40c081510355 0xa2c07a80c3050a 0x144415c8135026e)) (q (w 0x7622d5c55b0ea6 0x62c13f41d982c2 0x7660ec827f801a 0x7ac283879b04fd) (w 0x172625a868e84ff 0xce41c184c50e61 0x15f42cb834707c6 0x13c0e880710b56)))))) (q (q (q (q (q (w 0x1a4436c827f03b2 0x5141a6879b072e 0x20dc4bd89ec83b3 0xd36151828284ff) (w 0x7641c1c3970be9 0x1b0c34f81da83b3 0x1bac43041db8c7a 0x71415d85510f4a)) (q (w 0x167440945fb847a 0x76c03785fb00e2 0xe041cb83950eba 0x1c461cb86d883b7) (w 0xe5c34841db83b6 0xe0c0ec81db0e3f 0x1c8e1a383e283b7 0x7660ec825503b5))) (q (q (w 0x76e41b806f0b39 0x20c00681ff11cd 0xfca2cec59d010a 0x131c1f184b50696) (w 0x156421f85d90e6a 0x79c15c86d10aa6 0xd2e31e869f038a 0x147221fc59d03b1)) (q (w 0x3d408e819f063a 0x163c15c83e3087e 0x142437585030aa2 0x1a7c11f834b03b6) (w 0xf34335863d0d86 0xe4c1ca86d90536 0x76409d83970c52 0x76e4af86d0833f)))) (q (q (q (w 0x14f439a827f03ce 0x1fd42a885590dd6 0x18a433583cd033e 0x76409d83970db2) (w 0x13842808100833f 0x10fe04087908697 0x123a280c081106d 0x170c18d84c7096a)) (q (w 0x8fc47884eb0ace 0xf8c3fa848f838e 0x17642a8858f0572 0xe4c28085090dd6) (w 0x19ac1e6829b072a 0x1b0c31e86d90c52 0x67c02783970d3e 0x67e0ec813b0e3e))) (q (q (w 0x1476006818b1389 0x14722a9c76d0511 0x6ca28ec5070f36 0x170e09b859d8e2a) (w 0x54406187258302 0x1d1611a82370512 0xa2406b81910019 0x1db63cd81f9046e)) (q (w 0x1de608789c30019 0x13c04081f90e89 0x59c1f584388f5b 0x35c11b823904fa) (w 0x43c1da800d1386 0x1d120b3c79b0eda 0x12d436a47458102 0x59e0b3819e8edb))))) (q (q (q (q (w 0x14042fd827f1025 0x1a4411e83810cd6 0x1544375853d04aa 0x1a4436c86290fea) (w 0x4ec0b3823d072e 0x1cc49b416783b2 0x1544375854a833f 0x7c4141828b056e)) (q (w 0x1984287810b033e 0x240c1a6419f8d0e 0x17b435d819f0216 0x7da0cfc14502ce) (w 0x3dc0028539096a 0x27b4115804b002e 0x1bac29e88371042 0x143c06887f50aa2))) (q (q (w 0x1a5c31b82670cc2 0x1635d86870c3e 0x8dc06b87450edd 0x1aec481879b0512) (w 0x35c50641d984aa 0x1aec481879b046e 0x140ecc1d904aa 0x59e0b3819f0276)) (q (w 0xe120cfc3470bc5 0x14ea13fc2cb059e 0x110229dc14b014a 0xf8c0d0845d0636) (w 0x634027431b898e 0x60c1a644418102 0x98c0858167069b 0x1c4398445d82ce)))) (q (q (q (w 0x131c1f8831a8bf7 0x131e170854c87e3 0x123a3b7c7fb095d 0x15443fa82b90726) (w 0x1bac02783430bb2 0x20840c688ad0a12 0x1b041e6829b01a2 0x189c334869d0c76)) (q (w 0xecc463876f096a 0x117407a8167094a 0x123e3bf84b088bb 0xb840ba47b592be) (w 0x1ed41a1833f0726 0x1a8425288ad12be 0x11dc1c241758d8a 0x5d63da817505c2))) (q (q (w 0x6bc0e9815b091d 0x63402780810366 0x14c425787fb0302 0x117433688210a1a) (w 0x59c13180f502ce 0x143415987d288bb 0x20409b87f108ef 0xa140c0818d009e)) (q (w 0xfcc18d448f8516 0xf8c1a1833f0726 0x17642a8858f0572 0xfc218dc5090dd6) (w 0xc741ca839307e6 0x163c08e827f0572 0x140c2ec85830aa2 0x22b4284850b0dd6))))))) (q (q (q (q (q (q (w 0x47614d80d11042 0xe4c257848d07e1 0x163c13f82b9072a 0x1bac2ec85830aa2) (w 0x229218ec5090a16 0x6344de4343831a 0x12d43b2862687e3 0x11dc41b43f3879a)) (q (w 0x11de06880810fe2 0x123e1458863091d 0x1766141821d095d 0x23c439847b58306) (w 0x117413187b48f6f 0x9742ec445d82ce 0x8dc06b800c8bb3 0x1eee3cd810f03f2))) (q (q (w 0x7e42ec47cb84ba 0x59c22e85d98f96 0x1f2e383883688bb 0x1f361a3807307c6) (w 0x1d923e9c3b3118d 0x12d434787db84c6 0x117622e869302ce 0x59a17dc2fb0019)) (q (w 0x7442fd45d98bb2 0x6ec0f88a268bf7 0x13c276818d0512 0x1cc42fd850b038a) (w 0x42c039848f106e 0x1a1c2f689fb028a 0x13f2247c45d0cc2 0x23bc0ad82e10aba)))) (q (q (q (w 0x172c35a85990d66 0x1cc428581c503a6 0x18dc3588081106e 0x13f635b80d10536) (w 0x1aec25a82010d6d 0x204c3e982889027 0x1adc27e804f031a 0x123c09d861f096a)) (q (w 0x1aec34381670cc2 0x6fa0b3c5d908ba 0xe0a22ec285057e 0xe5c314448f8e46) (w 0x17641e687108bb3 0xd142f8448f891e 0xd1c2f745f1868e 0xf8c45c85f10826))) (q (q (w 0x1c8e13281828e23 0x12bc0d981810ff5 0x14c42c7871102b6 0x99441b850d0dd6) (w 0x1f4e14e82828e23 0x165c288884701ea 0x1c442f1819f07c6 0xa743ba419f8102)) (q (w 0x1c4613283e30be2 0x20dc41084411089 0x211c0c6884490a3 0x144442885e3108b) (w 0x67c02787110b2e 0x6840ef84ea833f 0x10243bf880708ce 0x1e7439c892b1172))))) (q (q (q (q (w 0xe5441b85690a1a 0x1e2c1e383cb00e6 0x18fc315866d0bee 0x67c1f986a10d8a) (w 0x9940a0813d0e46 0x3d422e804e833f 0x208403780810882 0x152c2fb41a1906e)) (q (w 0x6843ae41df8cda 0xe0424785970a22 0x67e0a0813d033e 0x21320d0c16703f2) (w 0x68411b80d705f6 0x59c0cf82590f36 0x3d42a9804e8343 0x144409b81330102))) (q (q (w 0x8dc061848f0b2e 0x6840fc823701ae 0x9643cd8141027a 0x251a0cfc167033e) (w 0x6860f2877504ee 0xb6c1c2835b1031 0x1ad213bc3e9080e 0x24ac02785ad0342)) (q (w 0x28120d0c15102b6 0x5440d086b304ee 0x13b42c18739045e 0x1cc41b850b0a1a) (w 0x198406885ed0d76 0x205a0d0c25f03e2 0x6cc1fe83090302 0x9de0ad82e113d6)))) (q (q (q (w 0x6340f28943077d 0x13c35a830906b6 0x9dc2d6833b070a 0x1cc068892b05c2) (w 0xecc3e942fb8bda 0xbec35983e90916 0x160c2e585310e72 0x1cc41b850b0a1a)) (q (w 0x198435d8a050bda 0x59c0a0819f0342 0xbee48186ba8343 0x35c006829d0ed1) (w 0xbec12c879b046e 0x59e0b3819f0342 0x1b620d0c3ab0f49 0x67c40942fb8eda))) (q (q (w 0x8742448a04877f 0xefc1d383ab0506 0x59e0b3819f0d76 0x67e26f88e30bf9) (w 0x92626f82490c01 0x4da1dfc4b50c19 0x101e06483f38102 0x157a220c3bf0c21)) (q (w 0x8f43d0445d893e 0x137e0e8855b0b56 0x8da2a5c4450da1 0x74c35a455384aa) (w 0x1c8e47082808e23 0x1da626c845d02cd 0x201c20482630959 0x74c15c85570f3a)))))) (q (q (q (q (q (w 0x13541d582828edb 0x204e4ee83e28fa7 0x205e0e880750f61 0xa9c085886709a5) (w 0x1404335485187b2 0x166e2cd850c8a03 0x1b4428081d3068a 0xd144ba871290c3)) (q (w 0xe5c430486383a6 0x13c430c4450876 0x1cc41e187e090cf 0x20406881d30e12) (w 0x1f861cb866b0da2 0x1c34117835313c1 0x19ac3e984d503e2 0x34428584ed054a))) (q (q (w 0x1f841cb866b0a02 0x1c7c027850190ce 0x219e22287d28fc3 0x1ad42a882b70516) (w 0x20dc0f881d30dd6 0x20406887f10f22 0x1f8434386610a1e 0x59c3b48851028a)) (q (w 0x206a3b4c04f09b2 0xc4421a47e183a6 0x155c3ce84f28fe3 0x206e0e983450572) (w 0xa1243ec4d90fe1 0x1eec32148b98322 0x1da426c8167054a 0x257a321c76904aa)))) (q (q (q (w 0x201a3b4c7e10b26 0x257a2c9c95f0b26 0x1cc23ddc34511a2 0x74c3dd48078536) (w 0x17c436f8812919b 0x61c0d84813809e 0x156c3a985110f42 0x12d4355418783a2)) (q (w 0x1abc25784970f43 0x190c468c3df04c6 0x159e2b388f091ab 0xf1440b805309d1) (w 0xcdc1d083e3098a 0x15f42cb80cb019e 0x2040c3834713e2 0x1abc2f586ad0eaa))) (q (q (w 0x18d435186850cbe 0x23861ef86950d4a 0x3e4067833f0f55 0x4d409b83e301ee) (w 0xe741d086eb0e6a 0x1fd41e685510ab2 0x1ab43aa861d0102 0x18d4342865f0d5e)) (q (w 0xf7c3d5c6950d4a 0x2354470813b1416 0x239246ac04f0c86 0x5120c3c347030e) (w 0x238e46a88e190a2 0x1542472c3df0d09 0x1d4c4f744f589ea 0x165c06580cf044e))))) (q (q (q (q (w 0x89e1a283e30e12 0x135409a843b0b35 0xae411383c3022e 0x2044318975047e) (w 0xaea113c1d3068a 0xcfc51844f589ea 0xe841f189b50b37 0x15643758735026a)) (q (w 0x136413a48638aa2 0x13d413ac1c5088a 0x1a9434a82270d52 0x13c040865f0c6a) (w 0x257c18f830c920f 0x15a2487c7e11276 0xf8a48bc3cb078e 0x26d448b859b8b36))) (q (q (w 0x4dc09a83a1019e 0x15442ac86eb0e6a 0x204483828b056e 0x197c35687550c3a) (w 0x1a9431a86a30d0a 0xf7c483c04f0d2a 0x2354471813b08ba 0xf0c1f148d58c86)) (q (w 0x1abc31687a091c7 0xf7c46a864308ba 0x6042c68816923f 0x1d427a8285049a) (w 0xf8c1e282a303a2 0x42c26f85970742 0xd1c31a86a50d2a 0x1a140a280750d46)))) (q (q (q (w 0x238435743c58bd6 0x247c35688d5078a 0x5b21e2c643009e 0x1f74032800f07d2) (w 0x201c15c80c310c6 0xf3414d804f0102 0x1de43a24065840e 0x287c3fa823d0f36)) (q (w 0x81c03281c7039a 0x1abc1e684b50d56 0x1ab431a86a50d2a 0xe842cd4065809e) (w 0x9342d584eb0b2e 0xa2c14b84f5047a 0x6c0d844df8102 0x1cc42a888630e0a))) (q (q (w 0x137e04084df0572 0x13c0e982750d51 0x1a9434a84df054a 0x13c09d861d0c6a) (w 0x13ac1d0891684eb 0xa2c14b84f5049a 0x13a448b424d8102 0xe8405080f90036)) (q (w 0x1bac38281350362 0x93415c87310aa2 0xa9444d424d8102 0xf0c12681d30d52) (w 0x4ec30e806504ea 0x1a8c34286ad078a 0x235434a86a50c6a 0xf7c48f8643009e)))))))) (q (q (q (q (q (q (q (w 0x93606885fa80cb 0x8f425842758522 0x17b413a8674878b 0x75a13ac6bb0cc2) (w 0x17943408347072a 0x196431886710cee 0x148413585fa83af 0x143425b85310bee)) (q (w 0x137e04080d1106e 0x137c290c4b70cd9 0x7c13a808103ae 0x9d60e8832083af) (w 0x19dc2f28837068e 0x196433a86310ce2 0x9ac0d743218102 0x16360e885fb09bf))) (q (q (w 0x17cc13b89730bdd 0x172c29887390b1a 0x20dc285850d0972 0x166e04084d901a2) (w 0xa2c21d876d0ccd 0x124c02488310b6e 0xf642cd84b90cd2 0x16ac2cd86608b57)) (q (w 0x7c0a2859b8642 0x516032804f03ae 0x16ae0ad873b1255 0x1bac18e855110b5) (w 0x2041e6829b026e 0x1964340861701a2 0x1b341a78702863b 0x1ce436982770efe)))) (q (q (q (w 0x74c36b85cb0a62 0x12e4285850d038a 0x20441b8731096e 0x1e34321c4d901a2) (w 0x12c218ec31d0a42 0x8f433c873b8826 0x1d163c9879102b6 0x56c1f185e10cf1)) (q (w 0xacc27589ed122e 0x19ec3a281c5039a 0x18c41458297044e 0x3441ca86770ce2) (w 0x1bac2c7850b09da 0x203a113c081106e 0x13ac48b83e30726 0x89c39881c7039a))) (q (q (w 0x20dc1ca86eb0b1e 0x19dc30b808101a2 0x89e32c86310ce2 0x9a6135826908ed) (w 0x142c2e584d904ed 0x20dc28687390a62 0x1d8436442b38102 0x25cc51986ce8bc3)) (q (w 0x8f415985e18bc2 0x1cc415b81c503a6 0x12e4375855104d2 0xace0688081106e) (w 0x178400e833d1255 0x74c11e86670972 0xae42f0c2b7038a 0x143437587390aa2))))) (q (q (q (q (w 0x20414780fb026a 0xc7411382b30c2a 0x190a3a2c13b009e 0x19d430f82b3051e) (w 0x4ec02787450cc2 0x516032801f028a 0x16342fa82690a4d 0x143437585310aa2)) (q (w 0x163604080d1106e 0x13c00f83210eba 0x19fa190c14500ca 0x15442964643872e) (w 0x20dc25b86eb0db2 0x1d16321878d0102 0x1b442a585490da9 0x74c15b82430edb))) (q (q (w 0x1bac3988551038a 0x20441b84b904d2 0x34426c86430e8a 0x117c04c87a68e8b) (w 0x143c33a8081126e 0x7c3ae80d10e8a 0x13c0a283210276 0x9dc345409980ca)) (q (w 0x14c439c814592e6 0x1434349868f0b96 0x20dc25b84b90a16 0x1c7c03a865b09b2) (w 0x7c2f3866f009e 0xc8603280990d0e 0x12e434981450d1d 0x172c26c8081096e)))) (q (q (q (w 0x143439c85310a16 0x1c7c32d80fb1042 0x19bc190813b0c32 0x7c02780990d0e) (w 0x1314466409980ca 0x111c16c41459036 0x104c20c881d0902 0x102424a81450cf6)) (q (w 0x19f402784b1095e 0x11743404145896a 0x19404c825d028a 0xa5c0b88250828b) (w 0x156415c82bb0362 0x9b44e642518a66 0x1a84362863f0bee 0x20412e80ff0522))) (q (q (w 0x120625b85f68643 0x3fa190c32103a2 0x1d163c685e78102 0x1c0a3bcc3f50255) (w 0x1de4366877f0922 0x74c25b84b90dae 0x1364190813b0e8a 0x51422e804f04ba)) (q (w 0x516032801f0132 0x1aec25c87610d6d 0x19d404c825d096e 0x46a0a2c065028a) (w 0xae43d8855104e6 0xc86321801e8237 0x1246286853109bd 0x124426fc26d0269)))))) (q (q (q (q (q (w 0x20408d80810923 0xe0e0e883828e07 0x514190801f0e06 0x17623bcc065009e) (w 0x11142a445d9851e 0x15442a382b68a93 0x18a407d81350dd6 0x7342ec8081072e)) (q (w 0x1de409d8703038e 0x7c02780e50642 0x51404c822300ca 0x6bc38a8846828b) (w 0x4ec2f6826b04da 0x46c040828f0c3e 0x152435b411b8102 0x17b425b84b90d76))) (q (q (w 0x7140e981d10d6a 0x13640a286750236 0x12c208dc065009e 0x97411a884b0c9e) (w 0x1a4c3b0868e828b 0x26412e84b70972 0x1c7c032811b0cde 0x19408d8687003e)) (q (w 0x54411e823880cb 0x154404cc1b10576 0x46e28686eb0a62 0x3fa032c3df00c9) (w 0x138a07fc07103a2 0x13ca0bdc4dd02f6 0x98c1a6432187c2 0x7e440e434d8216)))) (q (q (q (w 0x40e083810287c3 0x2262083c21101d1 0x43400644f383f2 0x17d22a4c10f0a8f) (w 0x24da126c66b049a 0x13140c345d98486 0x19ac2fa86d9049a 0x13d20c3c081072e)) (q (w 0x17ac3aa81d10546 0x13c040834d030e 0x38c076418790a2 0xa0c0ff89950072) (w 0xd3608582a3017a 0x23c425a87c50635 0x90c361863d0db2 0x160c2a8827f056e))) (q (q (w 0xe54398850b0dd6 0xc6e04080d1106e 0x1e94032834d030d 0x61e08587c90216) (w 0x1a8431f86c504e9 0x9d604085f70f16 0x189c33483cd0239 0x3d425288c7096a)) (q (w 0xf1c2b381ae823b 0xa040ba81810796 0x231c0c183950dae 0x1a8431f86c501a2) (w 0xeac3ff866d0c56 0x142c2e585830766 0x1bac2c7850d0a62 0x5d604080f5026a))))) (q (q (q (q (w 0x13c0ba827b0edd 0x4760c383b3023a 0x1ed20bac3cd0c4d 0x234208ec263023a) (w 0x135208ec11d08ba 0x93213dc04f10c2 0xa2c13d424d8a4e 0x123c2a883ab049a)) (q (w 0x3d409a86eb0b1e 0x9363ae804f0102 0xc6c314829b0db1 0x1d740278501072e) (w 0x4740c3824d04f7 0x15441c185c6849b 0x20dc28686eb0a62 0x9ec3ae804f0102))) (q (q (w 0x93608e8187049a 0x47412689070f55 0x41a08ec187009e 0x35c4258239004a) (w 0x61e14d80fe820f 0x954083879b1419 0x95408e87ad00ca 0x1e84357411d823a)) (q (w 0x1b4c25b867a849b 0xfc25084ae84f7 0xf6c269431b932e 0x98c24f82af0636) (w 0x3cc0118750869b 0x4ba011c12101da 0x19425780bd043a 0x106425840ed8756)))) (q (q (q (w 0x8c076412185b2 0x49a011c26300ca 0x1a418d40ed817a 0x1024466412781da) (w 0xf4c09084b104f6 0x98c09383c307ae 0x13c03281d70046 0xd342cd4023823a)) (q (w 0x7c02780650046 0x1040794023823a 0x10609082d7017e 0x48402080bf1431) (w 0x7ac238404184ba 0x97418d40bf89b2 0x3a605e80e881e7 0x15605e82af00a9))) (q (q (w 0x204c466826b0cf5 0x940744121809e 0x137a012c0d70472 0x484262868104ea) (w 0x12c436f84090bce 0x97402780810082 0xa2c05e81288083 0xcb405f86df0bce)) (q (w 0x1041eb80ed0662 0x974012873f009e 0x1a41eb80ec8083 0x9439f804101e6) (w 0xd3402a402584ba 0x194011802507b2 0x75a011c11d003e 0x9600f804f063a))))))) (q (q (q (q (q (q (w 0x1ce42a885e104a1 0x4d428686eb09e2 0x18bc30a828f01f6 0x20411382b30cc6) (w 0x7c02780e5004a 0x9601184a5023a 0x1a042f281870c2d 0x1e3407f84808083)) (q (w 0x19f2020c04f0082 0x20740fe8055896a 0x206c33d84b10826 0x13c34086170536) (w 0x1664095406984ba 0x12e425b86d30dae 0x1e343a2881b038a 0x974027804100d2))) (q (q (w 0x1a61ea844a8083 0x8c012845d0081 0x9a42964023823a 0x1bac25b85510db2) (w 0x190c2908081106e 0x1d62012c01f009e 0x9a439840418faa 0x1db205fc0d10102)) (q (w 0x10415b40e989b2 0x12e4074824308be 0x34405f81c503a6 0x13c321875d0b1a) (w 0x179a012c025003e 0x13c040849104aa 0x1b6425c80e88083 0x17d40e981c5096e)))) (q (q (q (w 0x190c020804f03a2 0x7c0118025072e 0x13643c34023823a 0x1ec41398134804b) (w 0xf7c01140418236 0x7e412a881c8047 0x100c214846e817f 0x5440ad86b30826)) (q (w 0x7140e9822f0d6a 0x142c35c873109da 0x34441b85d908ee 0x6040f8808109b2) (w 0x240c42886ba81d3 0xa0c14280e90cc2 0x3a608586a3009e 0xadc35985990a1d))) (q (q (w 0x1ce42a886b504ee 0x7140e985cb0a62 0x142c28686eb0bda 0x34441b85fb0e62) (w 0x3b604084d90cc2 0x3a601182a301d1 0x1c4c0f888670d69 0x117435c850f0bb2)) (q (w 0x20dc3758551009e 0x279a079c0230cc2 0x1aec25a829b09fa 0x1bac2a880f3000a) (w 0x13c0408661106e 0x32002c0230c3e 0x9543cd81070ec6 0x13f2002c065000a))))) (q (q (q (q (w 0xa9435d4065896a 0x154415b850f00ca 0x20dc2fd86eb0bda 0xa2c040866101a2) (w 0x19415281d880cb 0x13c074861f000a 0x8ba002c0230d46 0x13644f940658f52)) (q (w 0x1adc13480ec81d3 0xd52076c6610972 0x96012844510d6 0x13540d784450e21) (w 0x187c28683d90a62 0x9b4135828f026a 0x20425b86bb0516 0x104061873081e7))) (q (q (w 0x1ad401285ec8083 0x13640e281d303a2 0x2040798040804b 0x1adc25b86bb004a) (w 0x1433a80ed0972 0xf7c011804f0d46 0x8e4af8666800b 0xa0a012c15b129d)) (q (w 0x157447740418402 0x3ce29f862881db 0x268a07fc44503e9 0x20413b410789b2) (w 0x1d4c39c870b09b2 0x1a4208dc5890b0a 0x2394343839708ba 0x1ce438580e8823b)))) (q (q (q (w 0x8bc03285410302 0x24aa074c0d102b6 0xb4c2d3833f0af6 0xd7c1f2857f098e) (w 0x3a40f880a70916 0xe141ca839306b6 0x20408d80d11296 0x12d434783df0d0a)) (q (w 0x1a0c344811d0d26 0x196c34586450d0e 0x117434940e9800a 0x125c493411b896a) (w 0x476002811b0d1e 0x4741f4811b0d1d 0x1a12074c00501d2 0x1a441ef811b872e))) (q (q (w 0x3a6002868701d2 0x1a3c25c80bf0cdd 0x3205fc00501d2 0x270c3cd811d911e) (w 0x1d8434984b70cde 0x486074800504ba 0x48434883970d0d 0x144728005017e)) (q (w 0x4860e28a02817f 0x209a093c5c90d25 0x1422e812707d2 0x1a4205fc0e9017e) (w 0x1434380bf0236 0x2fe25c866e800b 0x1aa2002c3df0009 0xf7c05c40e987be)))))) (q (q (q (w 0x4be1ef86aa824f 0x21da0c3c0fb0269 0x7b44b241d784be 0x7d6387859683b3) (w 0x21fa113c20f1145 0x6142694269853a 0x50443c41858936 0x9de48d867a84eb)) (q (w 0x7b2159c29d0585 0x50413442d38282 0xc6e1e6870884d3 0x36c35486af0c3a) (w 0xf7c2f5431d8186 0x4f4026861e865b 0x16ac08c86cc809b 0x12dc25c866d0dae))) (q (q (w 0x7140278481068e 0x1a041e687cc8233 0xd3632c85e50c2e 0x49c16481198232) (w 0x13c13a808111fa 0x75c49a800503ae 0x21dc0024127800a 0x89c1f486cc86ab)) (q (w 0x20433686d70b56 0x1b4a1afc4b70972 0xd7e1af8345096e 0x1a0433d80d10635) (w 0x23f41af86590c2e 0xb240e282c5002a 0xd540938005009e 0x49e1aa893507be))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,122608432824473),(9,145138152308745),(10,117660227911766),(12,100957333674372041076719688),(14,139104395854000),(15,117660630597718),(17,12987588791864161697846),(18,13208337187767973240879),(32,133603280773274),(34,1292559484488859662),(36,1139547611231649980),(38,86445317270822096967524369),(39,1425454),(42,133053390233658),(44,1071953480082833547),(48,133605092581515),(50,16624574905800796888285198),(52,16980517069),(76,792372905794208187097280798734),(91,1089988771796639923),(92,138552827920470),(95,105565599457344),(102,139103389196475),(116,131956361527382),(118,13097638688033935319074),(121,9150404801458388541468),(126,132505379938449),(127,139104395690141),(129,102814874558598),(131,1062973771840176302),(140,343044672622657841716651096278870444924942),(141,963875881494519872),(142,1094477526070345862),(144,97309933486102),(147,67404477461073395115622553),(149,1094501165637755054),(151,133055873171542),(152,117659421818895),(162,9187564016834813739161),(167,1819509227992186914),(175,139101174431920),(179,76171108290306255799656535),(185,1121502422637977753),(186,8928926761944420720733),(188,8781690611767021273263),(189,2028404385679169108710247599513606),(193,16711614643),(194,1139544311354327223),(195,157234122432526),(196,1342104577746755594),(203,2028404386888058061867123749240838),(204,16980476089),(207,1116992773347090489),(208,122610379088057),(211,12685074598),(222,14351864157160289263626),(235,139101174235289),(236,76473413397078220654100624),(237,12987624852548561412188),(239,10552672617333183709271),(250,23689641998),(251,1378164162030886930),(260,133605830877331),(261,1094478076094660755),(275,16309305533),(292,1116998270905163831),(294,138554707198038),(296,582583352616985332079934690775999503859726),(308,106115422691473),(314,1085473625417654417),(315,8855274904080005603375),(317,138554572750960),(319,188022327369750),(329,963849490866233359),(330,7084252354570109820987),(345,106115422945456),(346,1085497268072161446),(355,1085473625686147217),(361,8855306447427124600985),(366,36271648796553706417479720),(369,139104530219191),(370,12027736550504451858438),(371,1040449725651321031),(374,8781690634858845749382),(375,1035949974516023496),(381,138555110080632),(384,133606300901577),(385,133056746307754),(386,16242204894),(390,181424519471114),(396,183624683593798),(398,5111761486653190250020703652462639),(400,111230362711819051783135280),(403,1135039063466459306),(404,999914580024598730),(406,122605210877968),(416,8966153550553824026798),(417,12550791322),(421,163425615864559321056148537350),(422,623978001565761222349276504122),(423,8892402627246401388689),(425,1085497268072161425),(430,1040453574143172743),(436,1094496769671348371),(442,2250768520160596934678),(443,136902151209120),(444,599230082293228958457462407307),(461,14362542201),(470,1139543761531543739),(479,133051108532248),(482,16712007737),(487,307039356319737415769300418588),(488,1139532765811146906),(494,1598832846251032610),(496,1035930730981941422),(499,23757471843),(502,1035943925054292115),(504,8781492448434473541767),(505,19193520150),(509,136904701452472),(515,157236001628185),(519,297137347494842340576483147810),(520,2434166482744992868098160277864488),(527,9150670557827942711496),(528,9150666055327894225062),(542,122060555894859),(543,292764765326270486),(544,138554706690072),(545,500916249596007452038377671161135122415682),(547,16175087821),(549,139104395952333),(558,16980582553),(567,1121528814205984944),(576,138548129259536),(579,9003105614086855344295),(583,106394770402078996147478615),(590,139104932765880),(605,213863334035514),(611,13208332681419566800943),(622,14351864145614343323654),(624,14647012050793696149510),(625,1747451633954258978),(626,282280554242609088729612304402),(627,14942159955973048975366),(628,15089733908562725388294),(629,1842027226129039394),(630,3449143),(631,3023169),(632,3514655),(633,139100771770522),(636,3481873),(637,3514641),(639,3186971),(641,3416349),(642,139104530170013),(643,828762948495417479),(647,1116998272918749241),(648,3547423),(649,1288130660778958862),(650,1787984030600593442),(651,14499591248083033849922),(652,14315123807345938333762),(653,217711624732730),(654,842274297670394009),(655,75264524651099022461124785),(657,3186987),(659,1441218405574606903),(660,224308694499386),(661,1094478076094898346),(664,3481903),(666,34155991687194967395319822),(667,3186995),(669,34456821090471478885957638),(670,3383607),(673,1292563332980850710),(674,3547447),(675,102814740201606),(676,12550627462),(677,1139547061072363632),(678,13208332681418425950255),(679,40686628061198),(681,100617260572822),(682,1445722008624889912),(685,3547457),(687,16712106137),(688,3187015),(689,14647165200672710262850),(690,3285347),(692,15052993570294320398402),(693,16175128798),(695,3187019),(698,3023183),(700,43985431379982),(701,3514703),(704,3383639),(705,3449175),(707,3514711),(709,1094477526137757862),(712,842273746773524627),(713,508966138500882524),(714,122060220809351),(718,1292558934397468686),(720,102816082534554),(721,2941263),(722,31435871654542306642878486),(725,31133049948863736691679246),(726,79172421288017),(727,102816082608270),(728,85222285721734),(729,586850076478031976435410927754),(731,139104597450972),(732,29058318350),(735,11806461178466844139537),(736,1040432130981970062),(737,211692274780913678),(738,62127373238289),(741,3449191),(743,1139540462862344379),(744,8523395679382683443335),(745,1139531666232508604),(746,130857051963501),(747,9187564047074940698790),(749,122060220710935),(750,3383631),(760,131951059804241),(777,1585335794821365789),(790,16712097975),(806,1139547611030405333),(808,846779544618852499),(811,1589832798117167152),(877,16309215430),(878,783705507583754289),(879,8855301942176215605295),(880,1504264404458881094),(881,1360113478899417105),(882,3383655),(883,2941249),(884,1445712111812001830),(885,3383583),(886,2629919),(887,21542158358),(888,133605092442251),(889,1616818657659502606),(890,1117019159009239136),(891,136354878128230),(892,1445681871819456550),(893,136355549216880),(894,2941215),(895,157784281120816),(896,4464634540573453647920),(897,35738087718959),(898,3383599),(899,2892063),(900,508960090381213718),(901,3481959),(902,16980353224),(905,1441214007528063023),(907,8855139778499468304443),(908,999917328065044615),(909,15200662114419358572592),(910,1094477525801844870),(912,20334198798),(913,91280836198947207556489230),(914,770141377353924622),(915,157233853964302),(916,725165861937872960),(917,139104396050640),(918,1139547611231568050),(919,1139543212849643722),(920,292766964349321230),(921,136905574195401),(922,3514721),(923,29319845686888028321480733),(924,3481935),(925,136905372786872),(926,157786428899408),(927,10537361542),(928,8781690611216795689130),(929,1445681871819423758),(931,2398324453952576495638),(932,1292563883072208918),(933,2810143),(934,252231819058167830),(935,8486326530506415587462),(937,3547439),(938,9150548936445525671993),(939,1040432131183337622),(940,2398346976349900914710),(941,1116992769656283190),(942,136353804632118),(943,963876435813646394),(944,139104933011640),(946,16712097976),(947,1139516821147631770),(948,4169450602750603173935),(949,2892079),(951,136901748523178),(952,122060220317843),(953,129755929600175),(954,1085473625686343855),(955,111230030526305587991805976),(957,2398346971951317434382),(958,2892111),(959,9298280537558256320614),(960,139104933011688),(961,2744607),(962,9187528005075795230806),(964,1044962120432017583),(965,1134986279256858705),(966,1134992872366907451),(967,13208413754460270542886),(968,292764765326065678),(969,216198623187353614),(970,9150670558927857172656),(971,1035930179346415643),(972,106115422937258),(974,3481969),(975,175934276116540),(976,133055269281878),(977,103366643761203),(978,12550873242),(983,226503757889584),(984,2398346971951317467150),(985,1103514963975757970),(987,1000285777286424599248549101582),(988,14832697501),(989,508963939007823920),(990,999920077649698963),(991,16980476124),(992,1085497268072218825),(993,1139544860908855483),(994,122408351372412926619615298),(995,133605092835482),(997,194069641224206),(998,436899747228737553),(999,1139540462862303411),(1000,122059885076619),(1001,9335115473417257050290),(1003,12953452704),(1004,106115221577888),(1005,16712097945),(1006,1094477526070509718),(1007,1094477526070542490),(1008,13577312604388260847663),(1009,130857051701387),(1010,133605562704022),(1011,139103120760986),(1012,1094498968359362743),(1013,101167351906451),(1014,1071983718934585510),(1015,134156727935186),(1016,130857722790027),(1017,139104933019868),(1018,1441220604597829661),(1019,133055268962363),(1020,869298094524833945),(1021,16443203754),(1022,157234122432534),(1023,139104932823227),(1024,102815746965565),(1025,16712106163),(1026,16309305554),(1028,1094477526070411403),(1029,15089945614032249954338),(1030,869297544769020057),(1032,136905506832567),(1034,1035927976296177703),(1036,16309346514),(1038,1035929081647349934),(1039,138554573168861),(1040,157236001693722),(1041,133604824416456),(1042,13208413754460270772294),(1044,136905506963643),(1045,826974172487537723501651214402),(1046,106115490046128),(1047,8781695141208057888968),(1049,1139547611231781064),(1050,1974494),(1051,157236001693710),(1052,436899746759131150),(1053,43985162944529),(1054,139104530301141),(1055,869297544366366874),(1056,12322934004627232448586),(1057,98416425255046),(1058,1288132309711970321),(1059,19193348113),(1060,11806425149669825175577),(1061,101167352135815),(1062,136905573802167),(1063,8781442908838840983698),(1065,16309256407),(1066,118207768879242),(1067,8855306451275415290000),(1068,139104597278905),(1070,122060556288027),(1071,122060555313227),(1074,8892402627248079315142),(1076,1085498367919333575),(1077,1085498367919333552),(1078,1071983720075436198),(1079,133606502359242),(1080,139104530219186),(1081,16980517084),(1082,869298094524833937),(1083,139101174431904),(1085,1040453574142902407),(1086,129757338747019),(1087,106115489857689),(1088,139104396050608),(1089,1949911),(1090,1094492920508293259),(1091,1094496769671618713),(1092,8892375605650314936494),(1093,1892574),(1094,122060556165259),(1095,133603213631627),(1096,120960373448843),(1097,139104932954299),(1098,995407130697097394),(1099,1139516821147566234),(1100,139100771729562),(1102,1139543211641413819),(1103,103366643826845),(1104,139104597409985),(1106,12550750362),(1107,999917328266346631),(1108,9335137990867450216649),(1109,1974487),(1110,436899746758737942),(1111,12282282134),(1112,9335119975917305544858),(1113,1121502421899804825),(1114,224305472954378),(1115,16712081639),(1116,103366643630219),(1117,1094496770006950035),(1118,1139540462862344349),(1119,139104597016685),(1120,157233853972505),(1121,1040432681274515591),(1122,1094478076094898330),(1123,136905506832571),(1124,1094496769671618707),(1125,235851754471504),(1127,2028404383865780406318698835558406),(1129,16980582584),(1131,139104530301116),(1132,9003105600339402604630),(1133,116009685147786),(1134,846779546028163211),(1135,3166841946425881866471200815241582892791603226),(1137,193528878342224),(1139,102816284008602),(1140,1094505566838538410),(1141,102266796220470),(1142,1445681871819456526),(1143,14315123796898765725730),(1145,103366643802269),(1146,103366643802266),(1147,139104597278899),(1148,122060556288147),(1149,133603280773290),(1150,12953297049),(1151,106115221422237),(1152,103366643761299),(1153,100617327452256),(1154,1139532765609918618),(1156,1657454962584191024),(1157,114912589840528),(1158,16309305559),(1159,61151628041330302333717630304372506634),(1160,1441187618846277661),(1161,106115422830746),(1162,8781668103664690380938),(1163,123314123386407213708361757),(1164,1035928531287326854),(1166,1049460773398061206),(1168,1017935575335125146),(1169,8523413698176957669511),(1171,136905574211810),(1172,139104933011682),(1173,1504258906229702670),(1174,1657386792259026961),(1175,134705141104736),(1176,1080966175620202523),(1177,16912220219),(1178,16912957536),(1180,134156727894231),(1181,1504264404458881038),(1182,96218408665227),(1184,8781496958631842013354),(1185,8781492448984833540251),(1188,1094505566838505638),(1189,1035945574924869696),(1190,12550873258),(1192,127558852591782),(1193,1139547611231781052),(1194,106115422945440),(1195,1071980969685639343),(1197,139104060244156),(1198,122060555919499),(1199,193521630584924),(1201,139100771704989),(1202,1139516821147680944),(1203,1139532212565377168),(1204,914332989407846546),(1205,139104597450940),(1207,999920077649698973),(1208,14430126230),(1211,136904768495799),(1212,16644243543),(1214,136353804386390),(1215,16644751512),(1216,1049465171914449106),(1217,133051108442199),(1218,1818799),(1219,14430027926),(1221,127557711626392),(1222,6936818041062713122950),(1223,15503966383),(1224,16443203759),(1225,1080963972637270070),(1226,828750302903738504),(1229,1135033558256771143),(1230,9298276032309361516649),(1231,9150675058121249792105),(1233,1071986468854382766),(1234,1071960077957988527),(1235,139104597016733),(1236,846779546229465235),(1237,968375087236792473),(1238,103366643826731),(1239,1089950282312196177),(1240,103366643810479),(1241,133605562704007),(1242,15089733908563463725062),(1243,999920077112828061),(1244,102816283967627),(1245,1085463728873414798),(1247,842270998262898835),(1248,896317493198766215),(1249,1094477526137757831),(1251,124258371362986),(1252,968375087236792467),(1253,1040432681274720431),(1255,103916131205270),(1256,101167352037523),(1257,55617339958289979032076423),(1259,1139516821147631786),(1260,1139544861982597307),(1261,117659959230487),(1263,3800277003555106373646),(1264,9150620988537844391975),(1265,16309215382),(1266,133605092892873),(1268,183623408468015),(1270,1396163716999208998),(1272,292764765258956817),(1274,1441214007528095791),(1275,1441187618913443865),(1278,1103504517205704800),(1279,16443203767),(1281,26391433494550),(1283,16913416288),(1284,166029477404714),(1286,102814740267142),(1288,103366643630227),(1290,1360143716006101039),(1291,11843372707403870634032),(1293,1071953480082636939),(1294,7895909093815544946774),(1298,963856087936098331),(1300,16175055023),(1303,963832448436281361),(1305,1139547611097522352),(1306,133055269781590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569657,get4 s2569657 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569657 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ac386844b06b1 0xc6e22284d9003a 0x1f0400381690fd9 0x126c21a83eb0326) (w 0x135426883a90e1a 0x41c26c831b057e 0xfa44cd4169888a 0x1b5c07d82271076)) (q (w 0x12e42fb878b0c56 0xf7c00a834d096e 0xd560a0813d0637 0x13c04081190029) (w 0xf7c002813d0282 0x5040b483550586 0x1208cc005024e 0xb4c002435582be))) (q (q (w 0xd56093811906aa 0x54c1cb82dd08cd 0x1434501883b0f3a 0x1f3407d83c70796) (w 0x1b4c31581df01a2 0x17c425b84810cda 0x7141ef8015069a 0x4641aa831b0586)) (q (w 0x13c0938141027a 0x5a44994119800a 0x102423141698cea 0x10d4359843b12a2) (w 0x6040a8815b05b6 0x6bc0d8883b0612 0x1ad436e85ad0b8a 0x14343ce853102d2)))) (q (q (q (w 0x187c2f6804d01f6 0x20408c86610cea 0x1364093813d0282 0x1b5a026c005009e) (w 0x1a0208cc4b9096e 0x13202ac11900aa 0xaca026c00504be 0x84c3e9412784be)) (q (w 0x134150844509a2 0x1c1c2474169800a 0x8043a9872283bf 0x12d41f186ab0b2e) (w 0x17ac35183cd068e 0x2041ef86af0c3a 0x5a414e82c502ce 0x49c0e284d9101a))) (q (q (w 0x14027804d04d2 0xb0a093c00504be 0x1414e82c505a6 0x1412f8127009a) (w 0x13643928438809b 0x163c2478672824f 0xfa409b86eb0232 0x4da093c081024e)) (q (w 0x49c49a416783be 0x13c164813d028a 0x544061881d0556 0x8d4425800d0622) (w 0x83c4d5823701a6 0x14026825904ea 0x8d406181510242 0x13c12c820f046e))))) (q (q (q (q (w 0x13a090c005009a 0x8dc06181c51406 0x9640d3820f02a2 0x59a093c005009a) (w 0x8dc061831d109a 0x4f412c821d041e 0x51602781410102 0x59e11c89d31085)) (q (w 0x7542f280fb0bbd 0x4840a241699262 0x96415581270592 0xaac49a8005009a) (w 0x232c2994121800a 0x1f040a881ab067a 0x10d41f582350302 0x1c344fe849b0426))) (q (q (w 0x135426883c30752 0x13c26c8445020e 0x1e4a083c2c3038a 0x8dc11a80c302a2) (w 0x13c04082c3038a 0x1402682590242 0x123c08c8672824f 0x21f423581fd12ee)) (q (w 0xf7c0e281af0302 0x143437585310b1e 0x24d40a08081026e 0x96411c81670186) (w 0x289433941198282 0x59e109884c828b 0x1cd409a848f0289 0x14cc0d841a789e2)))) (q (q (q (w 0x59c49a8081034e 0x41c093811902a2 0x20416181c50ff2 0x96409082c50282) (w 0xf7c0278005009a 0xb14161814103da 0x1402682590242 0x212c2a48282820f)) (q (w 0x48614e811983f2 0x140268259020e 0xb0c0f48142800b 0x12e4367404d858a) (w 0x25fa093c67b020f 0x1b1a0b3c1a9000a 0x234c0b341ab85c2 0x19fa0b3c3df04a6))) (q (q (w 0x144c0d841df874a 0xb12159c7530a22 0x95c46942d384a6 0x18041d2869105bb) (w 0x59e0d4800502ce 0xc6e30883a50db1 0x25fa0efc1df0bfd 0x2874357434d87be)) (q (w 0x141a6435587be 0xf34314435f8352 0x25dc109851e8707 0x20415943d3909a) (w 0xcb21eac1c50b2e 0xf4c074432d868e 0xcb42de83e30642 0x3a604081c50566)))))) (q (q (q (q (q (w 0xf4c20485f10eed 0xacc2de83991316 0xe040e281a9000a 0xf54040835f01d2) (w 0x94c16182c5027e 0xace25c860c81d3 0xe6431683218bfe 0xe044bf81a9000a)) (q (w 0x9ea196c1a9000a 0xf54196835512be 0x94c16180e9009a 0x13608c81a9000a) (w 0x3a630883990d5d 0x13208cc3830db1 0x874426404d84a6 0x19fa026c35f009a))) (q (q (w 0xd1437d432d896e 0xe64342435587c6 0x6a4002860107be 0x23fa026c167009a) (w 0x4fc163416784a6 0xd7e1568874858f 0x1fa21c1c2ab0091 0x13444543d3885a)) (q (w 0x6a409583d58562 0x113c22289a287af 0x100e2b583eb07b7 0x112e44582530681) (w 0x2da22fc25b07c1 0xf644b7828307a2 0x1c1c1aa40b78216 0xee407a83c30266)))) (q (q (q (w 0x86424443558782 0xf4411889e287a3 0xe641eb80b906ca 0x37406f800c8173) (w 0x6a422580b88463 0x17ca05cc2b1009a 0x13441a43d1868e 0x12dc36c43d78562)) (q (w 0xcc48c44638cfe 0x152240c8af08ef 0x6a41f040b98172 0x2e4250c2530923) (w 0x60c40e40b987aa 0x17c421418384b6 0xd9440e83550776 0xf0c06f80c30706))) (q (q (w 0x1bec4bf83838e12 0xac402681a90ec2 0x25fa258c2530186 0x94c26fc7610fca) (w 0xac402683d50962 0x12c61eb80b901ca 0x13d60ef84b90da9 0xe9427a825b11a5)) (q (w 0x2e625880b901ca 0xa84295842d05c5 0x2e41ea84a081cb 0x17fc25b86108173) (w 0x1faa216c0b905c7 0x6a40c144a181a6 0x754233418387aa 0x8e2258c40b06a2))))) (q (q (q (q (w 0x11de06d838f08ee 0x4f41eb81a910ad 0x16ec25844f5885a 0x26cc0d385eb0d4e) (w 0xe5c18e823902da 0x1340d4827b08c6 0x10b404083d50562 0x15427a83d70306)) (q (w 0x5043ec881c8307 0x60c1ea81a9085a 0x19e425b86cc8307 0x60c12c82e2834f) (w 0x6a40f641838172 0xd7c16183d7063b 0xd7e1298183055a 0xe0a216c7610305))) (q (q (w 0x222c4bf84df0186 0x60c158804d0352 0x10b405c83d70c16 0x94c05c85ff0566) (w 0xe0e12c87608567 0x24ac16d86db0d59 0x4d428687390672 0x222c3658081068a)) (q (w 0x19fc31480fb0da2 0xacc1af88350706 0xe0e0c182b1009a 0x257c286879d0885) (w 0xd1404081f5026a 0x1aa434a86a50d4e 0xe741d08397028a 0xf5c1c1835f097a)))) (q (q (q (w 0x134443818307aa 0x100a0a2c2b30562 0x7d6158804d0352 0x2041c1c3451255) (w 0x100e36786c907af 0x12e433d83d70cf1 0x5a40d843d78806 0x21dc0a08081026a)) (q (w 0xfcc061823902a2 0x5a612c87530a22 0x5a42be83d71469 0xacc0a281f507aa) (w 0x6a423b818306be 0xacc12c82b1009a 0x112c1df414587aa 0x514158804d0352))) (q (q (w 0x124205cc0b90c22 0x51405c825907aa 0x5a6490844c8173 0x1c840d74183886e) (w 0xace25a86ae83eb 0x60407a808103e9 0x7140fc89d70506 0x2e40a282a112ca)) (q (w 0x15ac1f040b984a6 0x1aa20a2c96503da 0x19ca1afc60b0732 0x26ca1dfc5ff0732) (w 0x6a436f43d587be 0x100e22a88e887af 0x26a21a7c451069d 0x11640bc40af815e))))))) (q (q (q (q (q (q (w 0x103e1f7840e82f3 0xa1205bc2a7016d 0x115c1f842858762 0x10b6129887687e3) (w 0x112e23385751255 0x2072226c0b9140d 0x1aec481888b04a6 0x50a23bc0b90352)) (q (w 0x9640a240b7816e 0x2de23b81a9016e 0x2de05b814112fd 0x2dc0a2c4b90ce9) (w 0x179205bc0b90d6e 0x222c35944918972 0x187c07d883a8963 0x50439485ed0b5a))) (q (q (w 0x394170867512fe 0x1a8c41a84b10d6a 0x2dc26d80b90562 0x115422f40b788ee) (w 0x1adc25c84db0cea 0x39605c80b70352 0x11da158c0c90ff9 0x2dc12d80e50ec2)) (q (w 0x39639c892a816f 0x1ada12dc25312a9 0x10b4226445f828a 0xd244954477816e) (w 0xb4e05b82d28963 0xaf449a888b0681 0x2e423b82d30352 0xb4e13f8694857b)))) (q (q (q (w 0xb2223bc0b90ce9 0x10b405b82bd04a6 0x81400640b7816e 0x19cc1cb8674857b) (w 0x13d64c2804e89bf 0xe5c35740b7816e 0x12d436944fd8d76 0x1136226804e8a03)) (q (w 0x144e36381d50bdd 0x94c4e189c90239 0x261405b844d040e 0xc6e18d86ba816f) (w 0x261425b8477009d 0x2e435d40b7816e 0x2de05b8985009e 0xf8212cc2590591))) (q (q (w 0x2dc150882d0582 0x6dc3cc425b84b6 0x96c15084db105a 0x2e422f40b7816e) (w 0x94c09580b7009e 0x4ae155882c816f 0x19ea0dbc4b90cf1 0xe5c35a425b8972)) (q (w 0xb2636886a90583 0x1b541f0c4b90cfd 0xe5c3fb84de889b 0x19fa23bc45f089a) (w 0x261405b44df89be 0xc441aa40b79116 0x20c50d451f86ca 0x14b606e87708a43))))) (q (q (q (q (w 0x239a29fc0810365 0x1f722aec205021a 0x5a4181456782da 0xfac08783110322) (w 0x81406e874e82d3 0x5a60b4800c8aeb 0x15fe4c2897f0aea 0x25fc2bf88c90239)) (q (w 0xc4406183548aff 0xd94464800d0fca 0xd562bf897f00aa 0x15fe069816d0b21) (w 0x5a64c2835502d2 0x136c22b857f0239 0x15408ec35502d2 0xe5c443801e82d3))) (q (q (w 0x2dc1aa811d02d2 0x5a60c589b8823b 0x4da0c5c10f09e5 0xd14040871b0dd6) (w 0xa2c3d7435583a6 0x60414587b08aff 0x4722c6c2890506 0xaf414144f389e6)) (q (w 0x151c08784f2857b 0x1be415c44f389e6 0x16661d286008b23 0x30c02780b706aa) (w 0x36c1cb801e86ab 0xd5627980b706aa 0x278c2cdc4b90d1d 0x16ee3378397003e)))) (q (q (q (w 0xc441de83c30f75 0x171602781d30816 0xe341b284b90d91 0x171433c8397003e) (w 0x13cc05b83550b76 0x7c296800c86ab 0xd5427980b7072e 0xe5c1c6801e86ab)) (q (w 0x36c28f83208b77 0x12041c743218186 0xe5c1d2801f0642 0x32190c0b709e6) (w 0xc842d885bb016a 0xd5605b84f306aa 0x34c17089e3003d 0xe94040860b0a9e))) (q (q (w 0xeec18483d91262 0x12e4367836b0782 0x34e006867b016e 0x34c05680b50b75) (w 0x13c08e8321001a 0xd5436384f3016e 0x4760a888ae81a7 0x115c190c18f0fc5)) (q (w 0x34e4c280d286ab 0x12060c682050511 0x1ba2279c3d90775 0xf6431445b185c2) (w 0x202418883788b77 0x115c29043798016 0x74c2fa86550a43 0xd1439b81c503c2)))))) (q (q (q (q (q (w 0xef41e183d90c52 0x19fc25b83110db2 0x22d20f0c69106f2 0x257c42084e90632) (w 0x177439a807b05c2 0xae40ae85510ab2 0x19540e9858d0b22 0x1ab4365869f0c7a)) (q (w 0xa240c0800d013e 0xaf4102828b0902 0x2dc34881e1001a 0x210203dc0d30da2) (w 0xf0c184895f0efa 0x11341b583bb0782 0x1ab40f0800d00f6 0x2dc06986cb0da2))) (q (q (w 0x74c4c2865480f7 0x257c2cb855b0572 0x22e4145888d0786 0x574378844c82bb) (w 0x786240857482bb 0x3740f089e30899 0x1b4403d815d001a 0x1ee05b80d30d22)) (q (w 0x15ec128415d8a92 0x7860e980811256 0x7141fe86e70571 0x70c0df83e502a2) (w 0x78432a8457138e 0x1ab41a282e10732 0x1b2c361863d0446 0x30c06d851e83c3)))) (q (q (q (w 0xa3c0f08365071a 0x15c02e81090c52 0x2dc34886d100be 0x5442d882b680bf) (w 0x1ab411b823b047a 0xe3436580b70d22 0x122c31483e5051e 0x2cc05680b5020a)) (q (w 0x19fc226805f001a 0x34c348807b02ba 0x237415e405f816e 0x34e10988f680f7) (w 0x42634983cd0c31 0x111421883b110e5 0x2d4245415d889e 0x20d402f40b58166))) (q (q (w 0x7862cd866e80bf 0x94638981d30e85 0xe2215ec3670f79 0x85c078431985fe) (w 0x92432d40f181d6 0x1a2c4ef865a842f 0xa41c743798102 0x1cc2fb4389805a)) (q (w 0x120603987268863 0x147e1a3873d108d 0x1c622bac0c70e11 0x79c0e0459b85d2) (w 0x17163a481328b63 0x21aa1a7c1e7069d 0x229a2e3c445089e 0x1c5c34645c981be))))) (q (q (q (q (w 0x17860cf82ba8bb3 0xfca2f2c7830e4d 0xa2c4a045e7818e 0x1dca2fdc2b7038a) (w 0x199a192c32f064a 0x257a197c6c702b6 0x74c50446118ed6 0x18ae3a483f28c33)) (q (w 0x17ec15d4643818e 0x193e0ad86428bf7 0x26a32ac44512b5 0x174295435786ae) (w 0x1bb44fa452b918a 0x7e44a682368ce7 0x3401481c28dbb 0x13a36fc2050466))) (q (q (w 0xcc4e046e7837e 0x1bc60ad80648dd3 0xe1237cc74b0709 0xac0b7470785c2) (w 0x197c4ef86a68057 0x1c4603981368e1f 0x15a238ac3450d6d 0x13a38bc39f0746)) (q (w 0xadc11e81c502f2 0x4d20bcc2b913ea 0x3ec48886ed8dda 0x1c7e04083388e37) (w 0x24ea390c3510119 0x247420e47238f06 0x14b61ef852c883b 0x382022c045026d)))) (q (q (q (w 0x5ea394c0070016 0x28402381a30022 0x4dc045808d026a 0x5c40cb401180e2) (w 0x6bc05080510036 0x1d4c09b81350362 0x14427440478a22 0x6c40d780a10036)) (q (w 0x1bac38283f3026a 0xfb41c6401b8102 0xaec02382b8811b 0x1d4c04c40478ab6) (w 0xcac18140998ab6 0x5c641a86ce8143 0x15fa0bdc4a3099d 0xc5c2b484d70036))) (q (q (w 0x119c23282f50876 0xdec38a871f066e 0x11c2de857d06de 0x1a7431d81d30102) (w 0x21740fa41978d82 0x10ec18483030302 0x4d413985288347 0x1d4c288801b035e)) (q (w 0x68c23285bd0b6a 0x68e19b863b0d3a 0x27b217ac4bb0a31 0x1b8a18bc50b09da) (w 0x117436a432b83aa 0xdbe35b8983072e 0x2532190c3eb0641 0xdbc35543ed831a)))))))) (q (q (q (q (q (q (q (w 0x26fa1b7c05507be 0x1343434205840a 0x12ee24f87f2809b 0x85a013c0270135) (w 0x3d42bc409b833e 0x67e1dc89050612 0x1ce41c2885f0675 0x344285850d0b06)) (q (w 0x1c409a4217906e 0x15fe4a684ae89af 0x15fa2dac0c70e8d 0xbfc200457f893e) (w 0x83c24442ff905e 0xa4c09a4401843a 0x340818a108dc7 0x42c47e801e8e3f))) (q (q (w 0x1d0e08580148e6f 0x8b400b804b119d 0x14442a281370456 0xf0c1f188ad0b2e) (w 0xadc145819d0252 0x168400a419d8576 0x19c38f45a18e6e 0x4ec39b80bd024a)) (q (w 0x672033c0150546 0x165c2ad82bb039a 0x71421f419d87c6 0x1a140ce833d013a) (w 0x18d4352823d04be 0x30c324865f0d2a 0x4a403380390786 0xa8c09d85a10e6e)))) (q (q (q (w 0x4ec4ca86a3002a 0x27605e80670072 0xe404e80bd01d5 0x38a033c13b00ce) (w 0xa8c01481030ca2 0x3aa04ec067002a 0xa8c09d8125011e 0x2f404e8067002a)) (q (w 0x23e30280678e86 0x74c389808111d9 0xa0c1d9848a813b 0x222c071c201044e) (w 0x6ea075c01507d2 0x1222015c1bf0056 0x8043fd88e70766 0x16d2081c015031a))) (q (q (w 0x3e40de412583a6 0x1a5431a870f026a 0xa5c271819d8cbe 0x181427880670c3a) (w 0x1dec120823f0a66 0x1a140e982510362 0x56c1fa86350d4a 0x15d211fc6490cbe)) (q (w 0x7144b286af079a 0x187430289db0e1e 0x2554351813f0282 0x197c1fa8015047e) (w 0xda11fc1310c92 0x1c8429a817f05fa 0x6c429984fb06a2 0x67427b86a303aa))))) (q (q (q (q (w 0x56c0d8853309e2 0x4c438780c7019e 0x192411f85eb03aa 0x4201bc65f07ea) (w 0x1a14128877b145e 0x276c01b861d101a 0x18d435280150e1e 0x13c427d83f50d2a)) (q (w 0x17ac0ea81b10a66 0x192432f815b047e 0x3ac3d040118262 0x1aba01bc0110d4e) (w 0x5422d803703b2 0x6040408044806f 0x103a0bfc8970263 0x54c1cd83a30336))) (q (q (w 0x280c022846508ce 0x14343ce8081068a 0x7140bf80f50266 0x504302863512ca) (w 0x276c12686a312aa 0x3ac01b89550282 0x1a9c324865f002a 0x90404740378022)) (q (w 0x90421f408f8c3a 0x3ae32f860513b6 0x46008888b0d4d 0x44324800501d5) (w 0x192401b868503a6 0xde1a883e28023 0x4c39040eb8d46 0x31c0de84f70d46)))) (q (q (q (w 0x27c4195825100a2 0x1a5431a82930dc6 0x1c1437581d30cbe 0x1c4c2ab84f90aa2) (w 0x17ac3248011047a 0x26d42b9890e8027 0x4d40d780cf00a2 0x74c34a86350f22)) (q (w 0x15442ee87050dd6 0x156439a85570f3a 0x187435180810e26 0x1924008823d0cbe) (w 0xfca009c01300ce 0x1544375801313b6 0x4411e86490e26 0x33e4ed862a8027))) (q (q (w 0x1a14008826112f9 0x1a14008825f0026 0x33c32f40118026 0x15144ed822c8027) (w 0x5fe0818984819f 0x17ea0cec0110d56 0x15440ecc18d08ae 0xbf60c6857e847f)) (q (w 0x93400a87550022 0x1e8a1cdc19d08ea 0x103e29e8229031a 0x44342839b047d) (w 0xa94207423f802a 0x54008865f047e 0x67423a824d0736 0x8fe0bf8010833b)))))) (q (q (q (q (q (w 0x594506439b849a 0x23d448085af081f 0x163c07544f7831a 0x3d403781350dd6) (w 0x78c2f584f70786 0x63447a84571282 0xfac1d8843881d7 0xa041cd80d301d6)) (q (w 0x115c11f829d11ea 0x54008819d031a 0x93421d89d881d7 0x14343ce834908ca) (w 0x1fec07a8201026a 0x78c47a82810bd6 0x6ec03781c50ebe 0x99c0c684570b5e))) (q (q (w 0x3ac0a880150022 0x8fe3ff8014833b 0x253424e83fb05b1 0x8fc192818d07d6) (w 0xc9600a80110736 0x63419283a90871 0x8fc008801508ae 0x444c281030736)) (q (w 0x8fe07a81348207 0x15c00683f103dd 0x67422d88f51202 0x540c681bb0b5e) (w 0x4422b80eb02a2 0x8fc10788e6864b 0x5442d7806f064a 0x7642a886eb01d6)))) (q (q (q (w 0x67434281030eaa 0x1342008c0150022 0x1fd2075c2a50ff6 0x129434287550aaa) (w 0x93422280ea8207 0x443548015031a 0x3f40f585c6833b 0x1024380423f92b6)) (q (w 0x8fc238846d038a 0x1a1424f86ad0eaa 0x134426a837d091a 0xa9400886a9088a) (w 0x1aa4227819d002a 0x147c351419d8022 0x22642f580f50786 0x6644b2821303d2))) (q (q (w 0x11140ce85cf13b2 0x67600886a9002a 0x23a11fc0f50dc5 0x197c15c82bb0536) (w 0x6760ce824c811f 0x80402083af0911 0x540ce849b09a6 0x14e2126c015054a)) (q (w 0x28c0fb83e70aca 0x56c114822d07f2 0x14f423a88d9064b 0x111c411437d8dca) (w 0xe6e20a83e90fde 0x11d41cd83250d4d 0x1544372853d0812 0x1a1435782670fea))))) (q (q (q (q (w 0x136a1cdc2a30c3a 0x90430283f1800a 0x67432f86850736 0x5400886a9049a) (w 0xe6e00a829d0352 0xe6c027817f0339 0x87400886a9089e 0xb0c12f897e82ff)) (q (w 0xdf42a8439b82fe 0x99c32f87f506fb 0x5412686af033a 0x16fa1fdc6850812) (w 0x187403385eb06fa 0x674133865f07f6 0xdf63428409002a 0x156c03385bf0bd5))) (q (q (w 0x12a408185cd0c3a 0x102412686af0cbe 0x29408041038d0a 0x4cc09b822b0096) (w 0x12a42e685110a8a 0x1fd447784ff097e 0x14ea052c2b70bc2 0x8ac116804b002e)) (q (w 0x1bac29e8133026e 0x1a944ed80a50aa2 0x99c32f86950c6a 0x934357819d08ea) (w 0x1a143568409002a 0x8041be40178eaa 0x67400b8103091a 0x5e3aa86ad002a)))) (q (q (q (w 0x29602784531349 0x44354839b002e 0xaea080c17f002a 0x16a429b855b11de) (w 0x8a4051832503ee 0xf9a051c15b045a 0x15441fc82bb01da 0x28c2a0853d0e16)) (q (w 0x56c13386350d4a 0x28c11e84ae8147 0x11d420481010f0a 0x5432f8011033a) (w 0x8f413280ce8147 0x1a141fc82c30b52 0x125c49380a307ca 0x56c0bf8409033a))) (q (q (w 0x4408087850cbe 0x5400886a9014a 0x63414040a382fe 0xa1a067c201014b) (w 0x6b40c08435076e 0xf941fc85a90ea6 0x56c1008829118e 0x197c3c280cf0c92)) (q (w 0x5fc2048015033a 0x28c234846b038a 0x8fa076c0110d52 0x56c0d6853309e2) (w 0x15ac1f480e28203 0xa0c0c081010d4e 0x5c0f482010502 0x44354819d0cbe))))))) (q (q (q (q (q (q (w 0x28c0e2817f002a 0x33c027401781da 0x540ce817f002e 0x15443758844802f) (w 0x8040e2828b0572 0x79c2f5819d002a 0x4435481e50d0a 0x540ce8201014a)) (q (w 0x1a9c1f488888147 0xa0c0c08101014b 0x7a414e82010502 0x44354819d0cbe) (w 0x19240e28017002a 0x29435440cf8146 0x28c00b819d0022 0x23c2a88705142a))) (q (q (w 0x934357865f03d6 0x1a140518649038a 0xa4c3bd408f819e 0x29613a89da8147) (w 0x197c114822f047a 0x28a067c0110d52 0x28e0ad808903a2 0x19c30282410025)) (q (w 0x1a1405185eb00cf 0xf3430e810b107e 0x11cc19e83e3098a 0x9343578597089e) (w 0x5c00a80110d52 0x28e32f815b011e 0x6c2033c0670cbd 0x19c2f581d10526)))) (q (q (q (w 0x19e3a9865f02b6 0x125407e844f08e5 0x1d540e884ad0bd6 0xa6c3fa82b9047a) (w 0x67434280670c3a 0x44354824d0d5e 0x28c2ad808f002e 0x38e11283f280cf)) (q (w 0x29600880a50d51 0x8b4052825f0025 0x197c0ad80cf01c6 0x60403881b28027) (w 0x4c2f5823f0512 0x1d4c288854500ce 0x197c0ad80150146 0x540ce82010d46))) (q (q (w 0x19e1f482fe8027 0x4c353845108e6 0x1aa40ce8017011e 0x114c01540138022) (w 0x23c00886a9031a 0x19c00a80130c92 0x4c324845308e6 0x1aa40ce8017011e)) (q (w 0x25a41dd40118022 0x7b416140138772 0x5e0fc89ce802b 0x152400b816100f5) (w 0x7e411d401782c2 0x20c0f74017802e 0xada02cc0590386 0x15c36f40678dde))))) (q (q (q (q (w 0x19ba03dc2330386 0x6b2047c67f0486 0x13bc3f040a383a6 0x7d413687b0814b) (w 0x38e37682b8819f 0x3b62b780430619 0x15d2080c1d30e05 0x20449d41038786)) (q (w 0xf3c18a89850ca6 0x1b0434e88ad073e 0x4cc2868739097a 0x18342ed834502ff) (w 0xb6417982e90b36 0x1b3c224811306c2 0x67635b80f5088a 0x26da052c0a513e9))) (q (q (w 0x5fc35b41ad87b2 0xe3c30680c30e2a 0xb6417982e90b36 0x23e4089837b0f66) (w 0xf641de80f50772 0xc0c22286cf0892 0x271c0cb86528227 0xc1418184450d9e)) (q (w 0xab4347819d06da 0xef4181811309a6 0xf641dc88f9001a 0x44c4c281928227) (w 0x5fe01e80ee8227 0x40426a82ad0d1d 0x261426d8653084a 0x20d4367867d07b2)))) (q (q (q (w 0x20427a41138226 0x6761ec85d2832f 0xf640ce84a309a5 0x4ec0ef419d855e) (w 0x7ae096812900d6 0x8961ec82af09a9 0xf423b80d901dd 0x117c16a81eb0e7e)) (q (w 0x132c08984b907b2 0x67410f8219044a 0x44c25c81de807b 0x269c24f845f007a) (w 0x84c4ec403d855e 0x257c02385968227 0x1e420cec08103a6 0x68a0f5c241018e))) (q (q (w 0x18ec04080470afa 0x7b20d1c6c10d3a 0xb12089c113088a 0x6040fa421f841a) (w 0x8962c6828101ea 0x3d414586730269 0x8960e9858d044a 0x12ca114c65707c5)) (q (w 0x131a115c263093e 0x8ce0ad80810de6 0x8fe06886f9106d 0x282126c45712ad) (w 0x11442eb40a18646 0xa4e1af86b484eb 0xab636981d30d25 0xabe1f9878313d1)))))) (q (q (q (q (q (w 0xb562f885ad0d69 0x32179c0f51001 0x94c09040af815e 0x6d41f584328243) (w 0x4ac10982351396 0x134426c849b0332 0xbfe1d38484836b 0x259a0dac2ab0369)) (q (w 0x17c4114430581ae 0x17c439e81368453 0x32191c93d00de 0x4ac0f18323060a) (w 0x10b411c80c313a2 0x34c1e182ab0eea 0x16ca182c253046a 0x2b405482210992))) (q (q (w 0x7ec25082370286 0x126c19040a9801a 0x50a0fdc4d909a6 0x1324110812301ce) (w 0x8a2073c23703f6 0x71407380d30786 0x5843ba80a902c6 0x94c09581e3060a)) (q (w 0x6d4155843b085a 0x39c0fe81068247 0x58c05481230cf6 0x1dd40f1830502c2) (w 0xaac21682530256 0x962054c121036a 0x17d40f1834d0282 0x39e1e680fb0a3e)))) (q (q (q (w 0x18a40b3813d0699 0x48433f86d901ce 0x7f42a940e78152 0x1aec0c2845e820f) (w 0xaac0908675096e 0x48433a84b70d76 0x50e25b84de8247 0x2a407383df09fa)) (q (w 0x152054c1230242 0x39e16e81210c5a 0x30c50140a98152 0x84c11a823702a2) (w 0xaac095896b038a 0x24cc0548253009e 0x48402780b90cea 0xa1406941238152))) (q (q (w 0x520c2c2a113ae 0x94c1548167027e 0x81405883d2802b 0x8dc10a88c4827f) (w 0xffc2b34167840e 0x8ec0b380b508ae 0x2d61038009027e 0x89209fc3d107c5)) (q (w 0x79c23941b58102 0x8a6040804683f7 0x241212cc1f90469 0x85a142c2d706c2) (w 0x172416c421785c2 0x2be29580ae85af 0x1222091c123016d 0x227a182c49906c6))))) (q (q (q (q (w 0xf7c15e4321854e 0xc8e12a84a0857b 0x67a03dc27d00f5 0x115c0df419f8e1a) (w 0x129402f41bf831a 0x9f61ef828480bf 0x8fa046c0dd0119 0x4da06ec2e100e6)) (q (w 0x34438342858e46 0xd36170823e864b 0x8e4018838701c1 0x1bd40a8840513a2) (w 0x14c423081b10812 0x2040c3850d0f3a 0x4ac26881c50876 0x1412984d90556))) (q (q (w 0x24bc35a80150c3e 0x2a402780b90cea 0x19d449980b70242 0x484054804f0172) (w 0x560738123016e 0x21e004800b010d 0x1b42047c08f0cb1 0x2a6333868d0486)) (q (w 0x2de34385990d21 0x2e619b893b0b59 0x1e3430b829b0d01 0xce42d1878e81c3) (w 0x196425c866881cf 0x48e080804e8243 0x1541ec895d0079 0x11240c98302807b)))) (q (q (q (w 0x1f9c02e8985061e 0xc3c02a84490606 0xf0c2c9812680bb 0x134c4b5843b08be) (w 0x12ac10a81990812 0x49e02a849f11a6 0x42095c8eb0cd9 0x1cb200fc01f002a)) (q (w 0x276c1c24193841a 0xb841fb85a70b0e 0x1b1c2c986b284a7 0x98c49483e504a6) (w 0x64c00f835b04ae 0x1d842048301082e 0x20d41e181270f02 0x49c4a9843b0e1a))) (q (q (w 0x94c266819884a7 0x19da0ccc1270ec2 0x49a129c6c5096e 0xd14346429b8eca) (w 0xd7e18888848603 0x20dc06189e3003d 0x13c09580810e12 0x14440938015130a)) (q (w 0xdb649a895f0b2e 0xdb4337819d09e9 0x24d4338863104a6 0x31412e82e286db) (w 0x1fc0de84e70256 0x138c09a88ad00f2 0x9b414681dd029e 0x1a8412982b70576))))))))) (q (q (q (q (q (q (q (q (w 0xd1411e84b70c7e 0x257c2cb85110ab6 0x13c2ba82e2818b 0x544c282650256) (w 0x12dc13d80c50d26 0xa6c41a83c3126a 0xf0c1b640c58332 0x664062883504f6)) (q (w 0xa6c13183be818b 0x53e062893507be 0x17fa0ccc3450cf5 0x7c33a839908ba) (w 0x53e0a780c507be 0x3141d381930ec1 0x98c0744193824e 0x53c25b83df095e))) (q (q (w 0x125c0c980c5126a 0xe6400f40c5824e 0x24d409380c510a6 0xb34415414f85c6) (w 0x53a0c9c333062a 0x31425d81270fb6 0x1660c78058818b 0x159a093c2f711bd)) (q (w 0xf5400f414f9386 0x102c2254253872e 0xb8406885a484c7 0x1d40ea85aa84f7) (w 0x1bc04086e6851b 0x86442c429b89b2 0xbde50b82ba85c7 0xae415b812707c5)))) (q (q (q (w 0x1bac28185510b1e 0x1132093c28f0a12 0x1ab4158860f020e 0x3ec09980c307be) (w 0x7a147c6290cfe 0xa3c335882107be 0xa3e314867f01f6 0x1eda158c3df06d1)) (q (w 0x19d21b4c7c5098a 0xdb630f86870e36 0x1cd401b81150115 0x1d8201bc35109f6) (w 0x1432024c049042a 0x1c441a3807301ca 0x39622a89488117 0x139429180030311))) (q (q (w 0x1c74473411589c6 0xdee11f865a86a3 0x23ea180c3010d0d 0x242c194437d853a) (w 0xca64f2836506b2 0x7460e88071008d 0x1a9c36583970d65 0xe6e0b2842086b3)) (q (w 0xc9a177c31905dd 0x1aaa18cc18d08ae 0xefe06883279156 0x714098c1311149) (w 0x19a432980c70586 0xf3e00a820d041e 0xcac0fa80370a65 0x4c201bc07103aa))))) (q (q (q (q (w 0xb0c35581c501a2 0x60401b86cf1156 0x4f42f98627114a 0xb1400a86690282) (w 0x194c1e7860d0d6e 0x1aaa098c20d041e 0xf7c002813d9306 0xf4644586c8879f)) (q (w 0x142c276822f02b6 0x5433480c71182 0xf342c7813e87a7 0x44c26b86d70dd6) (w 0x18340a086b70be6 0x7c432982c507a6 0x189c07a820d041e 0xb0c1e781310216))) (q (q (w 0x14d2089c20f041a 0x1b244cf81d502b6 0x113c44586cf135e 0x136c2f980150cd2) (w 0x9a400285f300e2 0xefc3c941318ca6 0xf4400a866902b6 0xa7416181c500e2)) (q (w 0x194c13485f3000a 0xda038c13104ca 0xa7403886cf135a 0x9a431385f30d6e) (w 0x44c329813102e6 0x72c0e78114806f 0x18ec3c985c3045e 0x4dc28584ed0d82)))) (q (q (q (w 0x222c1ef813c80e3 0x31c038815b0d92 0x183413380150cd2 0x20432986cf006e) (w 0x260c19340718ca6 0x1b5201bc03700e2 0x11da038c0c5074a 0xf42089c0c51156)) (q (w 0xd144af839d0886 0x163c1d081130d9e 0x61c28686eb0f3a 0x31401e86d50c4e) (w 0x19f4360869d096e 0x204038860d000a 0xde35b8653006e 0x14a2038c3a50c19))) (q (q (w 0x130c0d2811389d6 0x1c4c4fa824b0ed2 0x1a3c32986c10c76 0x99c2ad8171006e) (w 0x257c3674115818a 0xf7c08a8597106a 0x1b5430689830d56 0x13140d1411580e2)) (q (w 0xdc34781d30786 0x66c08941318ca6 0x4c42c880a50982 0x8f4125825902a2) (w 0x31413386c10c76 0x194c01b868f03a6 0x1ffc36b40a5868a 0xdc34781d305ee)))))) (q (q (q (q (q (w 0x280a089c3450ca6 0xf7c0a886ab0192 0x44c11e80a504b2 0xdc347865303a6) (w 0x1aaa052c0c50786 0x1b3c22788830732 0x28cc36440a5814a 0x7ac0ad86d7038a)) (q (w 0x204315839506d2 0x18ec1ef86ab13b6 0x90432986c10d3a 0x1a3c30680a50cd2) (w 0x26dc0ba4113806e 0x11bc44084270dae 0x56c364841304ea 0x179a098c3c302a2))) (q (q (w 0x71415d85510dd6 0x90432986430262 0x44c36a80370d1e 0x4540528669018a) (w 0x44e30680710daa 0xc7c1cf83a305e9 0x1a741a287e105ee 0xdc34781d30d82)) (q (w 0x21242ab879d0ca6 0x19a412081130d9e 0x4540628267014a 0x183432980710daa) (w 0x1c635b80370d1e 0x6741e183cd0345 0x1b0434e863b068a 0x74c03880050d6e)))) (q (q (q (w 0x29632980370d1e 0x15f41e1843d1275 0x42c0408229033a 0x18ec0528627007a) (w 0x1435b86c10d3a 0xdc34781d300e2 0xf0c41c40378ca6 0x2961e083bb0612)) (q (w 0xc242c788e30771 0x3d409a85790dd6 0x1441a4113814a 0xde01b86cf00e2) (w 0x5f417c84a70821 0x6340c2824c80e3 0xbc01485ae822b 0x25343fd84ac8053))) (q (q (w 0x171c32a4131831a 0x4fe3868872827b 0x97411b41718b8e 0x5d613380c482e7) (w 0x5f601b818d06dd 0xe5c36a8991095d 0x5f435b894d006e 0xdc4c2836f025e)) (q (w 0x64000830c806f 0x20ac2b0856f05ca 0xe741e584430a32 0x1e7439a83e30742) (w 0x15442ab85590bba 0xa740f74001868a 0x7e44a689ca8033 0xe1c394412f831a))))) (q (q (q (q (w 0x11ac12a87891452 0x1d5c00a843503de 0x11644e581630376 0x342e0805b0106) (w 0x86424481e082fb 0x54097817d0162 0x7820bec7571396 0x3405882190fde)) (q (w 0x54097817d031e 0x782058c9cb0eae 0x1d5c058803101ca 0xc60978163002a) (w 0x54322812f03c1 0x2c40fe80308163 0xda018c0150c8a 0x1cc2fa40b19252))) (q (q (w 0x5f60c6837c825f 0x4541f583ab1115 0x5f415087c311ea 0x127c40141159322) (w 0xdfc05580c082fb 0x2ac13082208157 0x5f41418377023e 0x1ad2055c2a1093e)) (q (w 0x1acc33085ed051a 0x1ffa060c2d50c96 0x612055c97f0156 0x84c44a411f8856) (w 0xa8408f85cf09a2 0x2ac08a83f0823f 0x259408a81ec82fb 0xa8412f82c50282)))) (q (q (q (w 0x2ae0be844f0156 0x54c4f681770361 0x1434298850b09da 0x54e2458036822b) (w 0x54a0bbc8830155 0x5f61ad83e508fa 0x12020c2c5430e21 0x3bc2de860f0a22)) (q (w 0x3be20486d1125a 0x10120c3c96b05f5 0x71422b818701de 0x25342fa80291362) (w 0x63407282110cd6 0x61a072c1f90426 0xd0c13c89910402 0xc6408f81ee81df))) (q (q (w 0x3bc10083eb049a 0x3941a182791362 0x6e4042802d0042 0x9e405989b1001a) (w 0x1a42010c34300ae 0x64427402d81c6 0xa041a18457010e 0x151a00cc18d0042)) (q (w 0xd0c02b8019010a 0x115c0f389428033 0x2ce00c8343031a 0x213c0e281e50059) (w 0x1bc00c80b3010e 0xa0414580f508ae 0x661a1818d0042 0x22ca010c2b1006d))))))) (q (q (q (q (q (q (w 0x13643a0402d83c6 0x52c0a38064810f 0x1cf438840658292 0x98446940b3868e) (w 0x3961b2803681c7 0xda077c1fd006d 0x80c01b411f8402 0x61e24b80368297)) (q (w 0xda0cdc49b006d 0xfa401b41a38912 0x6e638e8036834b 0xda0f0c483006d) (w 0x124c01b41ed88fe 0x7f61b1803683df 0xda100c36b006d 0x1f1c01b4203840e))) (q (q (w 0x88623a83ea840f 0xda125c805006d 0x206401b42599022 0x9a641e803684cb) (w 0xda13ac86f006d 0x11d41d642798db6 0xa0e46480368503 0xda146c62d006d)) (q (w 0x22ec01b42a18682 0xb1648680368563 0xda105c20b006d 0x24e401b42f587aa) (w 0xbe64e1803685ef 0xda17dc58b006d 0x231c01b431f90e2 0x1860308036864f)))) (q (q (q (w 0xda1a0c833006d 0x11d4181436393c6 0xd9620180368607 0x152113c227006d) (w 0x121c01b405588ea 0x826104803686d3 0xda1b5c47508ed 0x1f7c01b40418082)) (q (w 0xdde462803686df 0xda1bec401006d 0x59c01b42ff85fe 0x2be057803682cf) (w 0x1102050c4750141 0x2d401b437f88ea 0xc161828036816b 0xda02ec47500b9))) (q (q (w 0x141401b438790a6 0x48623a81208757 0xda01ec4750079 0xd7c01b425384a6) (w 0x53e0a7803686bf 0xda024c049006d 0x223c01b435186a2 0xefe3f28036875b)) (q (w 0xda194c329006d 0x1f6c01b43cd91ae 0xde0838036879f 0x4e2083c5d90cf5) (w 0xf7c14043d18a86 0x10340aa85348503 0xa7c0204155839e 0xa7e43488648083))))) (q (q (q (q (w 0x19b439580230cc1 0x1ff4375858f096e 0x1f441af86590c2a 0xe1c1e180ad001a) (w 0x26041df80c305ea 0xf7c16281a505de 0x13a438b402381ca 0xcec19f807f00f2)) (q (w 0xbbe28687390666 0x1ff430a83d90255 0xfcc32083510cb2 0x1974317866305de) (w 0x9e406182db070e 0x3542fe809f0612 0x8c1038311001a 0x198417a83df077e))) (q (q (w 0x8c062875c8047 0x9a414f82d884f3 0xa7e0d28447088a 0x11141a081ef0e65) (w 0x136026803085df 0xa5607082950d25 0x19ba1a0c4fd0db1 0x2612070c29501c2)) (q (w 0x344169429587be 0xf7c34a43518d2a 0xf4e10e81a2877f 0xd1c24087830669) (w 0xf5616682cb00e6 0xf542f482a9058d 0x26c2154c8fd0c06 0xf7c16942a38546)))) (q (q (q (w 0x27dc2a88581058f 0x4f435043e9818e 0x19c41f4828b0522 0xf542f481e70546) (w 0xcd2151c2a90d06 0x154403983470bba 0x7140f382b90bd2 0xefa19ac2cd0596)) (q (w 0xf5616782cb047e 0x2ec3dc81050251 0x59409d834f001a 0xa6c0e085e9031e) (w 0xcd41ea806f00e6 0xaa434184510522 0x3fc35082a30c06 0x2ec47986708177))) (q (q (w 0x149c39d869e8177 0x9fc2c4855b042a 0xa2c1ef869501a2 0x1a5c15486830176) (w 0x1ff40df86708177 0x16242f4851103ce 0x8fc13f806f00e6 0xefc16782cb01a2)) (q (w 0x180a05dc0bb0c36 0x1404089e90bca 0xb3416580bb0c8e 0x714145813c8177) (w 0x90c15d852701ff 0x2ee05d8834820b 0xcf420481fb0bd1 0xcec19983f700e6)))))) (q (q (q (q (q (w 0xb4c2c287390e16 0xb4416682cb01a2 0x4a605d86990d2a 0x1cac33884b70d41) (w 0x1bc19e84090b5e 0xccc1fe83f702a2 0x161439c870b0676 0x4ee16882cd0596)) (q (w 0x27a20b2c0c50d3d 0xff42d3857b059a 0xb2c168864702b6 0x4a205dc0bb0d32) (w 0x2ee05d84531106 0x4a616882cb0a99 0x15ec0dfc6e10d2d 0x115409486988383))) (q (q (w 0xb2c4f485770b96 0x276c1574129859a 0x191c16682cb000a 0x7ec09484da83f7) (w 0x220a0fdc2230c8e 0x4a632381fb0252 0x169a0dfc739037d 0x31434f88250382)) (q (w 0x1a6416882cd0596 0x4a20fdc0bb0d36 0x70210ac3df130a 0x2ec34d82cd0596) (w 0x15dc2c183508383 0xb342d7806f0676 0x54410a81fb0252 0xb440e085a707fa)))) (q (q (q (w 0x16120e0c6990596 0xb341658351037e 0x116444180bb0d36 0x245205dc1290382) (w 0x30c0b94129861e 0xe5c16986030d3e 0x1b842bb85830732 0x2ec32e82cd0596)) (q (w 0x2ec32e82030d2a 0xe5c0b241738d2e 0x1a6c34a81730d2e 0x1974072825882cb) (w 0xd920b9c1650176 0x82400680610622 0x209434c85d1034a 0x15dc2e581730d3e))) (q (q (w 0xb4416682cb0dc2 0x1a6c34b80bb0cba 0x5960b280e507be 0x2040b9c9bb0c8d) (w 0x15c28f85e90a9e 0x59416682cb01ea 0xabc0b940578d2e 0x30c02d80b30bd2)) (q (w 0xb2c02b8363040e 0x1840b28697059a 0x2574448801280af 0xf7c00580570786) (w 0xa0c32e401381ca 0xd8a02bc3df0176 0x197402dc00d01be 0x4e02b80130176))))) (q (q (q (q (w 0x1430180c9055d 0x15e16682cb0c8e 0x2ce05d828d0cb9 0x1a5c00983970d29) (w 0x4c059869e8027 0xf7c09d82d28027 0x160c16340b38d32 0x2cc34d86e10aee)) (q (w 0x2ce34b82cd0596 0x197425c80170ce1 0x2cc06180130176 0xf7c02b8694802f) (w 0x3200bc01700af 0xd5401480b38aba 0x12e433882af0c8e 0x197416682cb0186))) (q (q (w 0x32600982210176 0x26604c81d30d35 0x2044f4857d106a 0xb3416589850c8e) (w 0x2ec32e80150d06 0x17a200bc0c9002e 0xd1c037869b0b62 0xb2c199833b0dc2)) (q (w 0xbcc15c40c9859a 0x1bc0e2855b0a9e 0x3242d781bb0afa 0xb341658163031a) (w 0x115434b80150d06 0x4c25c8671002e 0x262009c0bb0cba 0x2042b5857d0186)))) (q (q (q (w 0x191c02b89e9055e 0xb3416580170026 0x2ec32e80150d06 0x5e1aa80b28027) (w 0x15e14a80c506d5 0x63400b80290db9 0xfd400bc22100ae 0x2ce07e84708133)) (q (w 0x200205dc6ff0269 0x8d411c82b900f6 0x2ec375823d0aa2 0x6ec03781c5026a) (w 0x6a4018818d0b5e 0x6da018c45702c6 0x1c340bd407b8132 0x111403482b505b2))) (q (q (w 0xc402b406982c6 0x35418d4017802e 0xc6a02bc36712e2 0xb944154099896a) (w 0x145c286856d0e72 0xd141d1839f0e4e 0xc4c04c877f0d76 0x12d41fa86c50702)) (q (w 0xc6a04cc01306fe 0x20404c82d9082e 0xa406c8405009e 0x21ec1b088db0cda) (w 0x3c2ca82eb06ba 0x115402a83df001a 0x207c21a400f896a 0x644188888d106a)))))))) (q (q (q (q (q (q (w 0x115402a83df001e 0x13c2ba86ba801f 0x210c280837f11ce 0xf0c33688b701aa) (w 0xd9c296805712e2 0x24005810d057a 0x3e25a8055001e 0xa635d810306fd)) (q (w 0x49434987251225 0x3406c837f0102 0x140425a866d00aa 0x35401440578186) (w 0x56c2808057057a 0x1541108319009e 0x12d4336800f0d9a 0xf0c30881b28053))) (q (q (w 0x24841de81810d76 0xe3c17482d9061e 0xd8428083df0102 0xc64027815b12e2) (w 0x3c36680550442 0xd9c00684b50cda 0x9a014c02912e2 0x17dc198838f0712)) (q (w 0x7140ea84370142 0x14c40d981b10302 0x8841ef81350a1a 0x12d400786cd02b6) (w 0xd8417482d8804f 0xf7c013838d071e 0xc6402780810a02 0x9e02a800f0442)))) (q (q (q (w 0xedc1c582db0a9d 0x3d41ef80270612 0x88418c804f0102 0x2672013c055001e) (w 0xfe43158409078a 0xf4428584790b96 0x20401380c30272 0xa407a810d001a)) (q (w 0x140418c804f02b6 0x3c366822100aa 0x18aa013c4b50cda 0x22ac01340298482) (w 0x64408788a4804f 0x60a013c055004e 0x15e0c88311106a 0x37c1c787a50dd1))) (q (q (w 0x8841ef8057001a 0x9c2968055001e 0x111c15680ba80af 0x1ba416c8081047a) (w 0x5c1c78361009e 0x3406f85c90b2a 0x1a4c02b80f5021e 0x88401380150a5a)) (q (w 0x12d402a83df001e 0x5e296800c801f 0x9e1de88f90221 0x15e14a8081009d) (w 0xe4204cc8b10605 0x66c45f40a181ca 0xb5443b8465057e 0xdb40f2825f0d6a))))) (q (q (q (q (w 0x1e740398005038a 0x211c0a289350a1a 0x17b430f867501f6 0x111414f87948193) (w 0x52c006410389b2 0x6941cd8355063e 0x40c35a84b106b2 0x1ce449a81450192)) (q (w 0x3ec03988470a1a 0x19d430f85ed018a 0x141ef801f09b2 0x34100824a80e7) (w 0x13640d2839b06aa 0x4461cb86ca8193 0x15f42888397051d 0x4ee4958110824b))) (q (q (w 0x49409d8397025d 0x32416a83df003e 0xdaa0b1c073000a 0x9d20b1c16307be) (w 0x15e418483e1088a 0x147c09281190276 0x17d409780fb068e 0xf7c00f867f0c52)) (q (w 0x7c1cb816300e6 0x1ce062807307be 0x4661ef80c512fd 0x504016412580e6) (w 0x208407a8342805b 0x41c49880668277 0x314368835f049e 0x64404c41078d1a)))) (q (q (q (w 0x96c0878311111a 0xeb408340998a02 0x30c00a83df0132 0x36e06d860b0462) (w 0x7e412d410786c6 0xcc1c74163820e 0x36c0b1823b07be 0xf7c0838099002e)) (q (w 0xa60638028802f 0x1aa2019c10d04b5 0x31436882c10042 0xce019810d015a) (w 0xd8c06a80c50df5 0xa2204cc0c50592 0x240dc8153085e 0xcc10083c10132))) (q (q (w 0xf4c10540998016 0xcc00580090372 0x31416440098402 0x2604c83df0012) (w 0xcc44c81ff04b6 0x2412d80090a02 0x2e05a84da8013 0x13a2019c01309c1)) (q (w 0x4c2b140998026 0x2d60098518815b 0x137206dc0130ad1 0x4c0de41078026) (w 0x58e009891682a7 0x14ea0b2c0130695 0x4c02341738026 0x5ee0098716808f)))))) (q (q (q (q (q (w 0x67200dc0130035 0x4c11441838026 0x49e0098126833b 0x742038c01300e1) (w 0x4c00041b78026 0x3403088a48003 0x4e00482f50a92 0x1c2026c0150099)) (q (w 0x11641cd406187de 0x6e61ef832880e3 0x40a02cc45700b1 0x1be4410410385de) (w 0x97428e41bb81a2 0x5d434041bd800a 0x140744175837a 0x79c01541bd8d76))) (q (q (w 0x88426c8319031a 0x1b3404585f7079e 0x1dba015c66d01a2 0xb434981d9047a) (w 0x714484402d831a 0xc24086884f0ee6 0xb421880b90686 0x1bac3ce87390aa2)) (q (w 0x136409d818d0a1a 0x1abc33681bd01d2 0xb635d86d3068a 0x6f401684130261) (w 0x3140de80e90056 0xae35d83df0d5e 0xf7c015817501d1 0xae1ef83410d76)))) (q (q (q (w 0x20d2016c0e50775 0x80c0da86d30056 0x2e634080150d26 0x1a0405c83ed009d) (w 0x4c601584da8173 0x80c17d821d06d2 0x2e417d82f902da 0x2bc11b416d84ce)) (q (w 0x2e2057c20305f2 0x5b60b680af04ce 0x63410281690019 0x5b410182f9046e) (w 0x22a05cc2670172 0x4c2045c6af01a2 0x15f40db804f08ae 0x18fc36284311256))) (q (q (w 0x1a4c35783470112 0x226045866d002a 0x1fc2045c3450225 0xa2c3984131831e) (w 0xeaa0b6c0c302d3 0x42c020417587b2 0x86410681a28083 0x28616d80a0836f)) (q (w 0x1f5a010c0d50041 0x25fa06ac14103c6 0x181c1ef80e9093e 0x8842ea8592837b) (w 0x1c3420c84170526 0x12ac20484d90752 0x3a40de84bb0786 0x6fe1ef897f0c0e))))) (q (q (q (q (w 0x12ec0df83a7036d 0x25fc07481bd095e 0x12ba074c60707be 0xdfa0dec25713fe) (w 0x12ba074c0e9097a 0xc9c0c383b30f4a 0xf7c4bf81198232 0x6f400840e981d2)) (q (w 0x3a41cc83df003e 0x234a074c3df12fe 0x12d435d84bb0342 0xf7c074897f018a) (w 0x3a61ef897f0232 0x131c11781f102f9 0x79c081411982b6 0x5f61ec861e8207))) (q (q (w 0x61e25a80ab0055 0x2634000828b02f1 0x1b7416480f51186 0x1874034803107da) (w 0x1ab435286850d46 0xd044b1818d0022 0x141ef836b096a 0x7140b4406981d2)) (q (w 0x230c03780c3131a 0x170436e808701ea 0x634026803107da 0x103a018c0e9000a) (w 0x641a185af021a 0x154428781d88033 0xc43ae813b0dd6 0xf7c1b580e9000a)))) (q (q (q (w 0x1a400c83970d0e 0x3a400283df06d6 0x12d417e802a8033 0x3a40028019018a) (w 0xc622487be8033 0x13612683b50685 0x884074800509be 0x1a625c83df0032)) (q (w 0x1a406282210099 0x6600c80e9000a 0x1360a481470365 0x3a4034c0d500e5) (w 0x23f4074406f8032 0x6447e806e810f 0x640c380e9000a 0xbfc269401987be))) (q (w 0x1be00c82270336 0x248a06ac1e70165 0x804006807103ce 0x640d2826506aa) (w 0x1cc038c0e9000a 0x9dc0c501d2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,794794986386243217567349653533),(2,14966702233),(4,16107331696),(5,999901933895573618),(7,16913195123),(8,14362787926),(9,1080982120619196528),(10,1581239),(11,131955825238128),(12,1826931),(13,1860211499453505570),(14,139104395854000),(15,14362820694),(16,118207768846450),(17,118209714733110),(18,13208337187767973240879),(19,8191345271708220358794),(20,292764215503274009),(21,16913260668),(22,999920077984972914),(24,16980345037),(25,1787947744971800582),(27,100615582826610),(30,122058274218099),(32,106115422724210),(34,216198623455789070),(35,130869909614858717284810766),(36,139104932823154),(38,166029410197518),(39,1425454),(42,16912957555),(43,1761295),(44,1080969475430596747),(45,968374534997622898),(46,122059549524083),(47,8486502173637977514081),(48,504460888263721017),(50,247723820377620494),(51,292766964886224918),(52,8228117153868869238937),(55,16980394207),(56,136354945818769),(57,1004404981955240080),(61,1035930181158953075),(67,14966857885),(68,9298122851646505230353),(69,999914573581262862),(70,8486502191233452327059),(71,9150449853955188408377),(76,1841990940500246534),(77,1116998272919207993),(78,508942495779250218),(80,999917324843499591),(81,11142342363015744405542),(82,8191300209317694275598),(84,9150666030035837517881),(85,139102583791803),(86,1787984033285242952),(87,846779546632380530),(88,139104932872306),(89,8892402629995918655633),(90,1747451636638908488),(91,136352327991360),(92,1135009922716500082),(93,292764765326098446),(95,105565599457344),(96,72544035498902456233623639),(98,2039994),(100,9150666051479066239090),(102,139103389196475),(103,2398342468351690096654),(105,16980345011),(106,8892402629995918647441),(109,1837523629186318408),(110,463918595878346769),(112,1135012671697158205),(113,16980582593),(114,14430134386),(115,36574175471417937675730958),(116,1826968),(117,139104060137642),(118,213864340357195),(119,12282388594),(120,87971199107208),(121,9150404801458388541468),(126,132505379938449),(127,139104394649649),(128,62126769528879),(129,9335137991414521143410),(130,11807055750379109621815),(131,1751918947952836614),(132,9298023790046486437952),(136,1117019158270976087),(137,999914572507381774),(138,10588822941716588077070),(140,886458763679773548573985464342),(141,963875881494519872),(142,12282150951),(143,12550824050),(144,102266796138550),(145,95665095450683),(146,122608030023824),(147,5821299173575732107058574642094106),(148,8781668105313957822602),(149,138550948839478),(151,136349106503695),(152,130857722830987),(157,127008559808668),(158,139104395690160),(159,16980517064),(161,136353804664957),(162,12483190880),(165,12013690994),(167,69520134538887693346193522),(169,1751930493898776586),(170,4169428075403597389838),(174,139104396001435),(175,139101174431920),(177,15052993577442286829597),(178,17530678889124769464139782),(179,842273745968218226),(182,851263347063390222),(184,16980517040),(185,4206118885623523786758),(186,16979828850),(187,139104194404539),(189,1837523630058733593),(190,139103052759068),(191,7416419864085382987911),(193,34155844189827761848049698),(194,247725469846388753),(196,1342104577746755594),(197,139100771770507),(201,100948995705517228201410630),(203,1818639),(204,1080966171660525626),(205,16980549746),(206,15975330763532558262306),(207,9335052415876452712462),(209,134154512908402),(210,15504007282),(211,138553901662310),(213,1080990361923018823),(214,1139532765072941213),(218,842270994436988975),(219,14094377074),(220,118211526918258),(221,391858252256043034),(235,139101174235289),(237,12987624852548561412188),(239,1116994972370608186),(240,124808731189362),(245,292764215570276366),(246,134705409843314),(247,139104933027954),(250,216198623455821838),(251,1378164162030886930),(254,14295916658),(256,14161174642),(259,118211057238130),(267,8191345217275750178830),(271,106115490013344),(272,15436898419),(274,6899883986427813683214),(275,15168151666),(277,139104932921497),(281,3800470679780097130543),(287,391858252256043022),(292,1116998270905163831),(296,4169256925423617753102),(297,837743755846893665),(305,36574175471421786637598734),(306,15503868018),(308,139104060350578),(315,8855274904080005603375),(316,102266796130358),(317,3837386685925720252463),(318,139102651064474),(320,1139528916983570547),(322,508960089173049358),(329,131955757875312),(336,8486344548204064129138),(342,9298239982621621100591),(344,999920074092601458),(345,138552827338838),(354,15168364658),(356,136355549724784),(362,16107307089),(363,8191322759208849825927),(366,16980582583),(369,16980345017),(371,1040449725651321031),(374,8781690634858845749382),(378,14429511794),(379,134155586953330),(384,131954280898624),(386,139102516559986),(390,181424519471114),(395,1292580925569687590),(398,131953274781743),(400,139100771729565),(401,12282175635),(402,1540287703248683063),(403,136903292051570),(405,1360149213027319825),(406,136351925117048),(407,8855473083357954695207),(422,463918595878346766),(425,1085497268072161425),(426,15168037003),(427,594272881453273220781851115656),(431,118208037216370),(433,14429634674),(439,842273747041992818),(442,2250768520160596934678),(443,846779546565034098),(444,69520318997255801788555286),(445,58035154348203282918801422),(446,14094409842),(449,12322934004627232448526),(451,14765711474),(452,122060220260487),(470,102816619257970),(486,139104060145778),(487,16711360626),(488,2029367048981885141006),(491,1080969473349263407),(493,1139543212044009646),(494,1598832846251032610),(496,136351925076083),(499,23757471843),(505,19193520150),(515,157236001628185),(526,8855486620552499224726),(527,9150670557827942711496),(543,292764765326270486),(547,16175087821),(558,16980582553),(561,138555109621880),(583,106394770402078996147478615),(584,102264246001680),(605,16980582620),(611,13208332681419566800943),(623,136353804664890),(625,1747451633954258978),(626,282280554242609088729612304402),(629,1842027226129039394),(630,3449143),(632,3514655),(633,1139532765609566362),(634,1818670),(643,828762948495417479),(647,1116998272918749241),(648,3547423),(649,8855473062466562695215),(650,1787984030600593442),(653,217711624732730),(656,96768768483467),(657,3186987),(659,1441218405574606903),(660,224308694499386),(664,3481903),(666,34155991687194967395319822),(667,3186995),(671,166029410254886),(674,3547447),(677,1139547061072363632),(678,13208332681418425950255),(685,3547457),(687,16712106137),(698,4169401060403439853593),(700,43985431379982),(705,3449175),(713,508966138500882524),(714,122060220809351),(717,999917328266371207),(718,1292558934397468686),(731,139104597450972),(732,29058318350),(733,1139547059998621724),(737,211692274780913678),(738,252231818252861462),(739,139104395796656),(741,3449191),(777,1585335794821365789),(780,1360149214235320362),(789,252231818856939542),(806,1139547611030405333),(807,463901551636111385),(885,3383583),(888,31131869222130632009891854),(890,1117019159009239136),(891,136354878128230),(894,2941215),(898,3383599),(900,508960090381213718),(902,16980353224),(905,1441214007528063023),(908,999917328065044615),(915,157233853964302),(919,1139543212849643722),(924,3481935),(934,252231819058167830),(937,3547439),(940,2398346976349900914710),(941,1116992769656283190),(942,136353804632118),(947,1139516821147631770),(967,13208413754460270542886),(968,292764765326065678),(969,216198623187353614),(970,9150670558927857172656),(971,1035930179346415643),(974,3481969),(975,175934276116540),(978,12550873242),(991,16980476124),(997,194069641224206),(999,1139540462862303411),(1000,122059885076619),(1008,13577312604388260847663),(1011,139103120760986),(1018,1441220604597829661),(1029,15089945614032249954338),(1034,1035927976296177703),(1040,157236001693722),(1050,1974494),(1051,157236001693710),(1056,12322934004627232448586),(1066,118207768879242),(1078,1071983720075436198),(1087,106115489857689),(1089,1949911),(1097,139104932954299),(1099,1139516821147566234),(1100,139100771729562),(1102,1139543211641413819),(1104,139104597409985),(1106,12550750362),(1108,9335137990867450216649),(1109,1974487),(1110,436899746758737942),(1118,1139540462862344349),(1129,16980582584),(1133,116009685147786),(1154,1139532765609918618),(1157,114912589840528),(1178,16912957536),(1189,1035945574924869696),(1199,193521630584924),(1205,139104597450940),(1212,16644243543),(1215,16644751512),(1218,1818799),(1219,14430027926),(1223,15503966383),(1224,16443203759),(1225,1080963972637270070),(1229,1135033558256771143),(1233,1071986468854382766),(1259,1139516821147631786),(1261,117659959230487),(1264,9150620988537844391975),(1281,26391433494550),(1300,16175055023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569657 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x324096844700d5 0x89c1aa83b3074e 0x640d2826500e2 0x4ec07480bd000a) (w 0x79c3ca406b818a 0x2f626c8071888a 0xb6404b8095060d 0x63c1d9844900c6)) (q (w 0xc4409880830a42 0x3418281a305e2 0xc8c077819b0a0e 0x641ef84d904aa) (w 0x2f420d80e9000a 0x1ac074800500e6 0x50a031c01902ea 0x18e031802b07be))) (q (q (w 0x1ce00c81750249 0x40a041c0d104f1 0x25607480050032 0x34100814b0345) (w 0x1400c819b00b2 0x5fa02cc16f01d2 0x84421481c3005e 0xdf40db81a3079a)) (q (w 0x66c26c83a70e1a 0x1402c808500de 0x18c039809501d2 0x5fa017c06b0032) (w 0x86c0e182d911b6 0x134c21483050346 0x1efc01882e301a6 0x66c074800509b2)))) (q (q (q (w 0xbc003806f0032 0x18c04a8059010a 0x1cc074800500d6 0x7c1cb832c805f) (w 0x24d4017802b07be 0x68a015c0c5005e 0x47c4c888a50766 0x3a4002818d0032)) (q (w 0x20da015c02b0033 0x1a4002402f862e 0xaa002c02b01d2 0x1600c8005010e) (w 0x661f380990b3d 0x2612015c39d01b5 0x1441a4031800a 0x18e0028a2880b3))) (q (q (w 0x1a619f83c907c5 0x1a603484eb02f5 0x1ae2228353027d 0x2037c031009d) (w 0x1fc2dc4001872e 0x257c0a981070b2e 0x1ce08b80f901ee 0x21645683a102c5)) (q (w 0x15e418583a10055 0x1cc042815300f2 0xa5c0ee880b09c6 0x136a015c5270576) (w 0x992039c455000a 0xe5c0ed407983fa 0x21e002898e810b 0x18e204ac363003d))))) (q (q (q (q (w 0xf6a04bc1470146 0x140398221130a 0x28e01883da8133 0x3d407d85bb0779) (w 0x47429a40bd800a 0x13c06b808103a6 0x17fc205807b00be 0x19ec33c8345074a)) (q (w 0x23c015407b800a 0x185c000807b0cb2 0xf8425e8345007a 0x26433d86310cee) (w 0x51425c800500e6 0x1ee04485f68057 0xae05f802b00a9 0x187a044c1050045))) (q (q (w 0x17a04cc00509e6 0xa1205fc00501be 0x146c33d803300fe 0x185c07c80f71152) (w 0x241406183090cea 0x3941b1820709e6 0x14340863101ea 0xcc1cb801e8067)) (q (w 0xce015867f0cea 0x13cc26781ed1345 0x18a42a5844f07b2 0xd8a03fc00508b6) (w 0x94c02f40c9817e 0x7b41ed40db800a 0x2640be80df8b6e 0x3d4031807f01b6)))) (q (q (q (w 0x36c35d407f81f6 0x1fe03f80998db2 0x35c2ad879f0471 0x1ae442089790afa) (w 0x13c00f800d02c2 0xf64080802d0562 0x18a436883090622 0x3ec07a86cb017a)) (q (w 0x1ad205ec00504da 0x36c018804f0202 0x40427a40bd817a 0x1cc03f80bd0da6) (w 0x1fe00280330056 0x25606180d10129 0x3cc30a80bd8eb2 0x4ac12180bc81b7))) (q (q (w 0x1fc06d81750db2 0xcc07d827104da 0x115c03840338056 0x1fe1ba806680e3) (w 0x1422288a9083d 0x2f419e819e817b 0x19d206dc0051152 0x39433f838d017e)) (q (w 0x1404540bf800a 0x2fe05f84de8117 0xee206dc0e501b5 0x2cc386890b01be) (w 0x9a422785c7003a 0xae200ec005088a 0x72059c0cf04d6 0x1bac2a880b3038a)))))) (q (q (q (q (q (w 0xac031804f026a 0x2fc031804f0102 0x2ce039802b0066 0x33e00b80310245) (w 0xc402781010591 0x140cb40cf819e 0x2cc06780be81bf 0x1cc04c802b00e6)) (q (w 0x49c31440998056 0x1fc1e183d90a1e 0x36c00f80d1042e 0x1b0c0158033026a) (w 0x19fc03986cb0c7a 0x2ce00280990cd6 0x20409780d5009d 0x111422782690166))) (q (q (w 0xe5c33040b38056 0x1544044801f020a 0x2f2044c02b0dd6 0x1c405fc0e50372) (w 0xac0398083003e 0x4cc09a8081009e 0x26401980b30112 0x226041801e80e3)) (q (w 0x33e06180b386c6 0x3564af83c3070d 0x4cc06dc0c306c5 0x1ae406a85970a22) (w 0x35433d40e98da2 0xd8c061807f0cea 0x3be01182430b1e 0x1bac09980c30719)))) (q (q (q (w 0x1407280e901de 0xe541a2819281d3 0x6ec1b886b9010a 0x1b2c368866b05c2) (w 0x1c404c80730d86 0x1bac2c7850d0e72 0x1fa042c0330266 0xe5c33a86610a1e)) (q (w 0x3a400f8083010a 0x1c401580990066 0x90c04a807e80e3 0x1c434086d90cda) (w 0xce01580330132 0x19fa01bc0d7006d 0xcc25e89350192 0x12dc26f80730056))) (q (q (w 0x8400640718066 0xc4433a81df01b2 0x3d40158363040e 0xbd4006402189be) (w 0x55c1af84e5013e 0x17143a680e10532 0x19dc01984bd00ce 0x23c32c86790c62)) (q (w 0x1cc038802b0042 0x12dc26f802b01b6 0x220c00f40218066 0x1a1c348844f072e) (w 0x37c04540338042 0x84346802b01ca 0x1a440198397003e 0x11a010c0210d0e))))) (q (q (q (q (w 0x2b2015c753009a 0x1ce42b8833905be 0x4dc142850d061a 0x8606280208067) (w 0xe341c7836105cd 0x30c068801f00ba 0x1ac2484047800a 0x19e02a8199068e)) (q (w 0xc2405a80ed004d 0xcdc1e183cb078e 0x163c1d0806707c6 0x20428686eb0e72) (w 0x185c043804f07e6 0x12e433b867f007a 0x9e0028145008e 0x9bc117403d812a))) (q (q (w 0x1c09440478366 0x54443682ed05b2 0x69403c82c5008e 0xb12003c04f08aa) (w 0x1c26f8047834a 0x142c28684ed0a62 0x21c02783f30102 0x1e062803d004e)) (q (w 0x1d72013c0150242 0x1c013803d8046 0x1672003c0c5002a 0x9e1e8813904de) (w 0x118a033c3d91179 0x62035c0c5072e 0x163c06a4019829a 0x1bc437586c700e3)))) (q (q (q (w 0x44203cc081026e 0x1e400f80810de2 0x9cc04a8271018a 0x20437840798972) (w 0x25403c86b300ff 0x1e625c827104e6 0xcba041c4b90129 0x204013408581aa)) (q (w 0x163c25c8085010f 0x2782042c1330dd6 0x21400f8087072e 0x62042c0c5009e) (w 0xfe403e807703e6 0x205437a8027045e 0x21425c86b30d6a 0x4cc28584ed0b96))) (q (q (w 0x13c00a80790106 0xf406280070062 0x6600a84b9018a 0x2ca01ec0051452) (w 0x69a03bc0c3002a 0x1bc4213879700ce 0x8c1628081040e 0x3d40278007002a)) (q (w 0x69c03f812a80f3 0x1e5c119861480ff 0x7403383e5038a 0x7c03f844507b6) (w 0x13c003801500f2 0x3ec138827300ee 0x12e406d40778972 0x1e625c80150112))))))) (q (q (q (q (q (q (w 0x69c040815b004d 0x2fc0f4801c80ff 0x1c00a802300fe 0x6402780c50972) (w 0x111415583cc803b 0x12e400e801f00d6 0x6401e807700f2 0x2040678026803b)) (q (w 0x3ec031804f102a 0x24d422280670c3e 0x12e400380150cc2 0x8ba00cc01d0032) (w 0x12c0ad807d02e6 0x50401f80f0803b 0x14d41b0827705b2 0x15c0cc805d0116))) (q (q (w 0x19fc33d840b0cea 0xc4027815b018a 0x7c06180070cf2 0x196406385ff01a2) (w 0x9e0028019002a 0x66404080a101cd 0x30c068801f004e 0x19ec062867f0cea)) (q (w 0x1964018804f02b6 0x1c00c8679002a 0x7409b4027800a 0x7628885450266) (w 0xdcc18a80530065 0x20438485c3050a 0x19d433b80270332 0xc4027815b0cf6)))) (q (q (q (w 0x6433c80150cb2 0x7943ca4027800e 0x88402a844507b6 0x7c1b1844f018a) (w 0x196400380c301a2 0x7e00c8027002a 0xc611080a300a9 0x7da019c063004d)) (q (w 0x14dc11781890006 0x142c27184ed0a46 0xfcc2e18195048e 0x56c0408a030c56) (w 0x7c0188033009e 0x1c33c86310cee 0x31433f80150cb2 0x6c2001c0270032))) (q (q (w 0x188c03a81d502b6 0xf02003c6250bbe 0x1438c4019800a 0x9e00287e6803f) (w 0x1f42018c0050b29 0x1402f4033800a 0x12e0028388807b 0x1072027c0050b35)) (q (w 0x140464055800a 0x17e002821680bb 0x292031c00505ad 0x140894067800a) (w 0x1d600281ac80d7 0xb2005c0050015 0x6a40b54005800a 0x1de0d482a0805b))))) (q (q (q (q (w 0x53a02ec1a900b9 0x6a406040798352 0x1fe16d878e80fb 0x2fc07280fd0179) (w 0x82041c44504d2 0xe4c03040038006 0x1860e984608043 0x1b32042c2db130d)) (q (w 0x99c001407b80f6 0x2260bb8002810f 0xc841ec842b0f9d 0x1d600182a700ea) (w 0xa046c1f90005 0xa74001408f83fe 0x2661528002812b 0xa04fc1910005))) (q (q (w 0x43400140a1821e 0x29608580028147 0x622056c2870005 0x21c29440b3810e) (w 0x1de03b8002816b 0xa05ec0cd0005 0x224c00140bf912e 0x3163d280028183)) (q (w 0xa019c0330005 0xc9c00140c9913a 0x33e44c8002819b 0x59206ac9d70005) (w 0xdbc00140d7810e 0x386075800281b3 0xa074c3770005 0x21c27240eb82ce)))) (q (q (q (w 0x3be112800281db 0xa07bc1b50005 0x1d9c001407980f2 0x3ee1d6800281f3) (w 0xa055c0ab0005 0xa0400140fd914a 0x2e00580028203 0xa05cc0b90005)) (q (w 0x2bc00140138026 0x40e0c58002815f 0x72001c0410005 0x4bc1a6401d810e) (w 0x1b2a020c3970d96 0x443ae8397064a 0x1ee03d86ba810f 0x416107820d0585))) (q (q (w 0xdea017c243005d 0x41e00880811296 0x442e580850f1d 0x14fc06180d10a5e) (w 0x196c040815b0b86 0x216037868b0d22 0x1a1c16d834501cd 0x18ac00880c3130e)) (q (w 0x1bc32d815b04f6 0x1442bc40e78816 0x4359405380a6 0x32c02880d70d7a) (w 0x1e4405d815b02b2 0x12f4121871304a2 0x603781d30292 0x14623389930cc1)))))) (q (q (q (q (q (w 0x12ac11680c300a9 0x15624f88d3047a 0x1824065c4090455 0x60407e406180c2) (w 0x25ac10980ce81af 0x16f403040cf8132 0x1a2c21d802b03d6 0x1af403780e30182)) (q (w 0x24401a40618d8e 0xc74174803b0186 0xb0c16c800d008a 0x23c10f8181013e) (w 0x3e405f80c504fa 0x9c04c806f0156 0x1c1400081ae8077 0x1a2c12187130aa2))) (q (q (w 0xb403086cb0076 0x37c06786c700de 0x23e062815e808b 0x4f436381d30d16) (w 0x1b3404c8045038a 0x344501404580de 0x246037800f0566 0x27e037815b019e)) (q (w 0x11744c3807f0d21 0x60a03fc68d0c02 0x1d428780f3022e 0x1b0c31e86d101fa) (w 0xae411e824311a6 0x4409a807f0576 0x3442e584f10aa2 0x14cc38280c3018e)))) (q (q (q (w 0x6c43c9803b0a5e 0x204037815b0122 0x11404f806f005a 0x35c2e14075896a) (w 0x3c15980d100de 0x5c4037807f8102 0x164c06586008123 0x10ec1e186870aea)) (q (w 0x27e03780c10976 0x214059830100a5 0x72c28a8525013e 0x1a343198689039e) (w 0x14e03781c5011e 0x127c014855f0c15 0xc1a042c06f02b6 0x3417480350126))) (q (q (w 0x54c01f80f10086 0xa4315860b0186 0xbc008827d05b2 0x21420d86d10152) (w 0x18e435f800909c6 0x14c0e981cd038e 0x9c022815b005a 0x1bc0e2808f07ae)) (q (w 0x56c048807f0102 0x71403784b5008a 0x15c01d400980ea 0x1f8433040278156) (w 0x142017c0c10876 0x199c017866b0816 0xae331802b0b7a 0x19b403780270cb6))))) (q (q (q (q (w 0x23c32d4027896a 0x37c01381c503a6 0x199433680cf0cce 0x1bc01684b50012) (w 0x8fc23d83d08013 0x266c0ad80d10102 0x4641c240278cda 0xacc01386cc805b)) (q (w 0x3d403784b5001e 0x8840ae40278012 0xd60a081d6805f 0x113c39783b10191) (w 0xfe01a86f68077 0x7140c0810501a9 0x382021c1b10366 0xd240c084650876))) (q (q (w 0xfc28985ef03ea 0x10c197815b01c6 0x14343ce85310076 0x1bc0558057026a) (w 0x92201dc0f50442 0x184365401f803e 0x1a2c30c81d30002 0x57401d806f0d8e)) (q (w 0x61108009004e 0x56c1e88479098d 0x172c068806f0002 0x208428685310a16) (w 0x1bc040800901ea 0x13c0258356807f 0x34014860b0072 0x1bc1eb81c50d1a)))) (q (q (q (w 0x8840ae80548053 0x39c16d801e8073 0x3401c86910f1e 0x6c4036802903a6) (w 0x172c298800102b6 0x4d4285850d09da 0x2f401f801100ae 0x28c050803b02ba)) (q (w 0x3d4110806f014a 0xc2000c0270012 0x2ac06a80d3075e 0x19841d2866a803f) (w 0x57c01a82610bfa 0x6bc19581c50bc6 0x1434298801f0302 0x3d40558057026a))) (q (q (w 0x284051800d00de 0x74c0158664803f 0x196c040806f0cce 0x40178667003e) (w 0x6004806f004e 0x260a480970c65 0xada000c0730001 0x5ea00fc79101fe)) (q (w 0x9e2ba8285062a 0x193403181030019 0x1cc037805d0202 0x2da014c00f0002) (w 0x22c1b082d9009e 0x543488687007a 0xac04680ee8057 0xa403780570202)))))))) (q (q (q (q (q (q (w 0x400b80730002 0xb74000400f801e 0x6742be8382802f 0xab435d86af0102) (w 0x18fc36286d30d26 0x1bc25a80170d9a 0x3c0398001002a 0x1a4408d8686802f)) (q (w 0x1bc04680f68053 0x416480150052 0x602c8017001e 0x3e0e381cd00d1) (w 0xb8401640178b1e 0x640f080ac8053 0x7bc26884270852 0x33200cc0010132))) (q (q (w 0xebc024402b8002 0x4058802b0032 0x400d80b48033 0x1c14004806f03a6) (w 0x1bc05b87130aa2 0x4c00c809b097a 0x2600c897f0002 0x402380010105)) (q (w 0x1a1c1cc86008037 0x1bac2a8801e8057 0x276c01583f30102 0x1bc004801b0022) (w 0x1a2a004c0190136 0x6e300865b0c9e 0x2ec0c080f501b1 0x74c0008081013a)))) (q (q (q (w 0x2040b6401f80de 0x7c11e8079015e 0x7e000806f03a6 0x2dc00f80130525) (w 0x3d4075401f8002 0x1bc1f981350186 0xae03780810002 0x2402c8073003d)) (q (w 0x29400240098032 0x18042ba83c30212 0x4c03786870cb6 0x1c440a40058002) (w 0x1bc1f98a030dd6 0x406d80198002 0x4009806f03a6 0x160398009000a))) (q (q (w 0x170c2c7819500d1 0x31c0ad86eb06f2 0x1a2c00d8727048a 0x196c30086930102) (w 0x6e31986890d0e 0x182435e800f0d99 0x1e44315881502b6 0xfcc375858f0102)) (q (w 0x17f4007866c803f 0x13400f86630cc2 0x143437585310b1e 0x3e040879107e6) (w 0x1ba002c0590009 0xa4304400f801e 0x160c276806f0482 0xe642fe401f8b96))))) (q (q (q (q (w 0x142c00f802d8cc2 0x276c007806f07e6 0x1bc00d80050022 0x16a002c0730012) (w 0xe64342805d01f6 0x1a1c300806f0002 0x5a007c00500e6 0x29430f85f90c42)) (q (w 0xadc15d828b01d2 0x13437585510fea 0x204015850d0a62 0x1da00bc06f0002) (w 0x5a00dc06f0002 0x405c801b047a 0x24002800f00e6 0x26040808a800b))) (q (q (w 0xbda007c06f0d66 0x2ac04488a10846 0x181a00bc0010336 0x39406640098012) (w 0x72c275401b8002 0x64013806502aa 0x31c03783450102 0x16a41fc83ef0dea)) (q (w 0x56c00080c7003a 0xb141f2800900de 0x1cc00a80e5001e 0x1402c801300de) (w 0x4011801b0002 0x1aca004c005002a 0x160c2e583990052 0x1bc203850b09da)))) (q (q (q (w 0x3e00280150022 0x20438483c300bd 0x3c30586090c0e 0x1400a801100de) (w 0x276c0088059005a 0x1cc00280150012 0xe0008002800b 0x260028001079d)) (q (w 0x20435a81d30f25 0x1532007c687102a 0x6ac36388370dfa 0xd6c04540138102) (w 0x660378081020e 0x280c1f3819507b9 0x34441b81150b86 0x18e419786bf0026))) (q (q (w 0x4e03780010102 0xcc002885506c5 0x280a00dc00101ca 0x74c21f824313c2) (w 0x1bc068800f0032 0x6c00880130022 0x42007c00900e6 0x2040e9899304c6)) (q (w 0x8c33586670cca 0x1bc007865b0cc2 0x3e00480730002 0x56c01280210c55) (w 0xd6c035833f0222 0x142c2c185cb010e 0x344037808107e6 0x3c455845b0022)))))) (q (q (q (w 0x18aa009c0730012 0x344009850f102a 0x3c455801100de 0x22ac3ae80730012) (w 0x32007c00f0012 0x3c07d800b006e 0x3b2005c0050002 0x61408a81c9014e)) (q (w 0x3e00b800a801b 0x2c0a0809510fd 0x184c0034005800a 0x143437585310b1e) (w 0x19a003c081106e 0x1c02080a506b6 0x1403e82d50102 0x1cc005801500de))) (q (q (w 0x24007807b0eba 0x54002801b0022 0x2a003c0730016 0x1f2c24740038006) (w 0x3740068a028027 0x1acc40a80d1106e 0x4c35886370bda 0x14040800f0002)) (q (w 0x1cc455801100de 0x1c00180150012 0x1d6c33040018016 0x2445580110002) (w 0x58007002a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h44 h55 h59 h61 h79 h86 h90 h95 h97 h103 h109 h112 h117 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u108 := (R u44 Z2223 44)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569657 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u90 Z1268 90),(R Z2641 u123 123),Z3925⟩,⟨(R u39 (R u15 Z320 15) 39),(R (R Z1495 u95 95) u125 125),Z2947,Z4064⟩,⟨(R Z643 u45 45),(R u98 Z1828 98),Z3445,(R Z643 u45 45)⟩,⟨Z1023,Z2170,Z3716,Z1023⟩⟩,⟨⟨(R u65 Z115 65),(R u90 Z1337 90),(R (R Z2699 u84 84) u114 114),Z3953⟩,⟨(R u1 Z417 1),Z1530,(R u90 Z3007 90),Z4101⟩,⟨Z702,(R u34 Z1923 34),Z3500,Z702⟩,⟨(R u18 Z1089 18),(R u44 Z2240 44),Z3784,(R u18 Z1089 18)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1400,(R Z2776 u53 53),Z4017⟩,⟨(R Z507 u66 66),Z1649,(R u61 Z3185 61),Z4147⟩,⟨Z820,(R u39 Z2014 39),Z3577,Z820⟩,⟨(R Z1180 u95 95),(R (R u109 Z2328 109) u125 125),Z3848,(R Z1180 u95 95)⟩⟩,⟨⟨(R u65 Z239 65),(R u90 Z1433 90),(R (R Z2881 u55 55) u64 64),(R Z4041 u112 112)⟩,⟨(R Z560 u79 79),(R u39 Z1763 39),Z3321,(R Z560 u79 79)⟩,⟨Z960,(R u109 Z2091 109),Z3633,Z960⟩,⟨Z1202,(R u44 Z2446 44),Z3900,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1277,Z2647,Z3934⟩,⟨Z353,(R (R Z1499 u95 95) u125 125),(R (R Z2961 u123 123) u125 125),Z4071⟩,⟨(R u109 Z653 109),Z1852,Z3462,(R u109 Z653 109)⟩,⟨(R Z1048 u53 53),(R (R Z2217 u108 108) u123 123),Z3724,(R Z1048 u53 53)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1363 u31 31) u59 59),(R u117 Z2733 117),Z3959⟩,⟨(R u65 Z434 65),(R u90 Z1538 90),(R (R Z3093 u59 59) u64 64),Z4120⟩,⟨Z720,(R u98 Z1942 98),Z3527,Z720⟩,⟨Z1129,(R u109 Z2304 109),Z3792,Z1129⟩⟩,⟨⟨(R u1 Z200 1),Z1404,(R u117 Z2787 117),Z4023⟩,⟨(R u15 Z519 15),(R (R Z1657 u95 95) u128 128),Z3220,Z4155⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z2021 39),Z3589,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1185,Z2343,Z3860,Z1185⟩⟩,⟨⟨Z288,(R u61 Z1454 61),Z2892,Z4047⟩,⟨Z612,Z1781,Z3327,Z612⟩,⟨(R (R Z964 u81 81) u84 84),Z2106,Z3641,(R (R Z964 u81 81) u84 84)⟩,⟨Z1228,(R u117 Z2525 117),Z3904,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u90 (R u82 Z1322 82) 90),Z2673,Z3939⟩,⟨Z387,Z1504,(R Z2990 u26 26),Z4077⟩,⟨(R Z665 u79 79),(R u117 (R u109 Z1898 109) 117),Z3467,(R Z665 u79 79)⟩,⟨(R u117 Z1069 117),(R Z2222 u123 123),Z3761,(R u117 Z1069 117)⟩⟩,⟨⟨(R u65 Z129 65),Z1370,(R (R u117 Z2747 117) u125 125),Z3985⟩,⟨(R u65 Z447 65),Z1606,(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z4133 u112 112)⟩,⟨(R u15 Z735 15),(R u98 Z1950 98),Z3540,(R u15 Z735 15)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u109 Z2311 109),Z3816,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1418 u26 26),(R u127 Z2837 127),Z4030⟩,⟨(R u15 Z531 15),(R u34 (R u1 Z1669 1) 34),(R (R Z3225 u125 125) u128 128),Z4163⟩,⟨Z917,Z2031,Z3614,Z917⟩,⟨Z1190,(R u109 Z2361 109),Z3866,Z1190⟩⟩,⟨⟨(R u15 Z308 15),(R u61 Z1466 61),(R Z2909 u128 128),Z4051⟩,⟨(R Z616 u108 108),(R (R Z1798 u97 97) u103 103),Z3337,(R Z616 u108 108)⟩,⟨(R u18 Z972 18),(R u44 (R u34 Z2119 34) 44),Z3665,(R u18 Z972 18)⟩,⟨Z1235,(R u34 (R u18 Z2560 18) 34),Z3914,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u90 (R u82 Z1329 82) 90),Z2690,Z3946⟩,⟨Z396,Z1515,Z2997,Z4091⟩,⟨(R Z692 u16 16),(R u34 Z1916 34),Z3493,(R Z692 u16 16)⟩,⟨(R u18 Z1082 18),(R u44 Z2230 44),Z3765,(R u18 Z1082 18)⟩⟩,⟨⟨Z172,(R (R Z1392 u95 95) u123 123),(R (R u117 Z2752 117) u125 125),Z4009⟩,⟨(R (R Z483 u2 2) u26 26),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u63 (R u61 Z3137 61) 63),(R Z4139 u112 112)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3559,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1161,(R (R u109 Z2323 109) u125 125),Z3830,Z1161⟩⟩,⟨⟨(R u65 Z232 65),Z1426,(R u127 Z2850 127),Z4034⟩,⟨Z547,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 Z3260 127),Z4167⟩,⟨Z934,(R (R Z2059 u103 103) u112 112),Z3618,Z934⟩,⟨Z1197,(R u109 Z2365 109),Z3874,Z1197⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1479,(R u61 Z2930 61),Z4059⟩,⟨(R u15 Z620 15),(R u44 (R u34 Z1813 34) 44),Z3395,(R u15 Z620 15)⟩,⟨(R u18 Z983 18),(R u98 Z2148 98),Z3684,(R u18 Z983 18)⟩,⟨(R u90 Z1262 90),(R (R Z2616 u55 55) u59 59),Z3918,(R u90 Z1262 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u90 Z1271 90),(R Z2642 u123 123),Z3926⟩,⟨Z329,(R (R Z1496 u95 95) u125 125),Z2958,Z4065⟩,⟨Z650,(R u98 Z1837 98),Z3452,Z650⟩,⟨Z1025,(R u44 Z2179 44),Z3719,Z1025⟩⟩,⟨⟨(R u65 Z116 65),Z1341,(R u117 Z2727 117),Z3955⟩,⟨(R u1 Z420 1),(R u90 Z1532 90),(R u90 Z3010 90),(R Z4115 u112 112)⟩,⟨Z710,(R u98 Z1932 98),Z3517,Z710⟩,⟨(R u18 Z1093 18),(R u44 Z2241 44),Z3787,(R u18 Z1093 18)⟩⟩,⟨⟨Z194,Z1401,(R Z2778 u53 53),Z4018⟩,⟨Z512,(R (R Z1654 u95 95) u128 128),(R u61 Z3186 61),Z4149⟩,⟨(R (R Z825 u79 79) u112 112),(R u39 Z2016 39),Z3578,(R (R Z825 u79 79) u112 112)⟩,⟨(R Z1181 u95 95),Z2329,Z3849,(R Z1181 u95 95)⟩⟩,⟨⟨Z244,(R u90 Z1436 90),(R Z2882 u55 55),Z4042⟩,⟨(R Z564 u79 79),(R u39 Z1765 39),Z3323,(R Z564 u79 79)⟩,⟨Z961,(R u109 Z2096 109),Z3635,Z961⟩,⟨Z1216,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3901,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1280,Z2652,Z3936⟩,⟨(R Z377 u16 16),Z1500,(R (R Z2964 u123 123) u125 125),Z4073⟩,⟨(R u109 Z654 109),(R u39 Z1856 39),Z3463,(R u109 Z654 109)⟩,⟨Z1063,(R Z2218 u108 108),Z3745,Z1063⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1364 u31 31) u59 59),(R u117 Z2736 117),Z3960⟩,⟨(R u65 Z437 65),(R u90 Z1539 90),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4121⟩,⟨Z721,(R u98 Z1943 98),Z3536,Z721⟩,⟨(R Z1150 u31 31),(R u109 Z2306 109),Z3799,(R Z1150 u31 31)⟩⟩,⟨⟨(R u1 Z205 1),Z1411,Z2793,(R Z4025 u112 112)⟩,⟨(R u15 Z524 15),(R u34 (R u1 Z1663 1) 34),Z3221,Z4156⟩,⟨(R u18 (R u1 Z838 1) 18),Z2025,Z3591,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1186,Z2344,Z3861,Z1186⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u61 Z1456 61),Z2898,Z4048⟩,⟨(R Z613 u108 108),Z1792,Z3328,(R Z613 u108 108)⟩,⟨(R (R Z965 u81 81) u84 84),(R u109 Z2109 109),Z3642,(R (R Z965 u81 81) u84 84)⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3907,(R (R Z1229 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u90 (R u82 Z1323 82) 90),Z2678,Z3943⟩,⟨Z388,Z1508,Z2992,Z4078⟩,⟨Z671,Z1905,Z3488,Z671⟩,⟨(R (R Z1070 u81 81) u86 86),(R u44 Z2224 44),Z3762,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z130 65),Z1381,(R (R u117 Z2748 117) u125 125),Z3987⟩,⟨(R u65 Z449 65),Z1617,(R (R Z3123 u108 108) u128 128),(R Z4135 u112 112)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3542,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u109 Z2315 109),Z3823,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z213 1),(R u90 Z1421 90),(R u127 Z2841 127),Z4031⟩,⟨Z541,(R u34 (R Z1729 u2 2) 34),(R (R Z3226 u125 125) u128 128),Z4164⟩,⟨Z922,Z2053,Z3615,Z922⟩,⟨Z1191,(R u109 Z2362 109),Z3868,Z1191⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u61 Z1467 61),(R Z2910 u128 128),Z4054⟩,⟨(R Z617 u108 108),Z1799,Z3339,(R Z617 u108 108)⟩,⟨(R u18 Z973 18),(R u44 (R u34 Z2128 34) 44),Z3670,(R u18 Z973 18)⟩,⟨Z1247,(R u34 (R u18 Z2561 18) 34),Z3915,Z1247⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u90 (R u82 Z1331 82) 90),(R (R Z2695 u84 84) u114 114),Z3947⟩,⟨Z402,Z1516,(R u90 Z2998 90),Z4095⟩,⟨(R Z694 u16 16),(R u34 Z1917 34),Z3495,(R Z694 u16 16)⟩,⟨(R u18 Z1083 18),(R u44 Z2233 44),Z3771,(R u18 Z1083 18)⟩⟩,⟨⟨Z174,(R (R Z1393 u95 95) u123 123),Z2753,Z4011⟩,⟨Z486,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u61 (R (R Z3149 u45 45) u53 53) 61),(R Z4140 u112 112)⟩,⟨Z814,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3560,Z814⟩,⟨(R Z1177 u95 95),(R (R u109 Z2325 109) u125 125),Z3831,(R Z1177 u95 95)⟩⟩,⟨⟨(R u65 Z233 65),Z1427,Z2859,Z4035⟩,⟨Z548,Z1746,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z548⟩,⟨Z935,Z2064,Z3619,Z935⟩,⟨Z1199,Z2375,Z3875,Z1199⟩⟩,⟨⟨(R u39 Z316 39),Z1481,(R u61 Z2931 61),Z4061⟩,⟨(R u15 Z621 15),(R u44 (R u34 Z1814 34) 44),Z3397,(R u15 Z621 15)⟩,⟨(R u18 Z984 18),(R u98 Z2151 98),Z3686,(R u18 Z984 18)⟩,⟨(R u90 Z1264 90),(R (R Z2619 u55 55) u59 59),Z3922,(R u90 Z1264 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1273,(R Z2645 u123 123),Z3929⟩,⟨Z332,(R (R Z1497 u95 95) u125 125),(R (R Z2959 u123 123) u125 125),Z4068⟩,⟨(R u109 Z651 109),(R u98 Z1841 98),Z3458,(R u109 Z651 109)⟩,⟨Z1037,(R (R Z2196 u47 47) u59 59),Z3721,Z1037⟩⟩,⟨⟨(R u65 Z117 65),Z1344,(R u117 Z2729 117),Z3957⟩,⟨(R u1 Z423 1),(R u90 Z1533 90),Z3071,Z4116⟩,⟨Z718,(R u98 Z1936 98),Z3521,Z718⟩,⟨(R u18 Z1094 18),(R u44 Z2242 44),Z3789,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z195 1),Z1402,(R u117 Z2781 117),Z4019⟩,⟨(R u15 Z513 15),(R (R Z1655 u95 95) u128 128),(R u61 Z3187 61),Z4151⟩,⟨(R (R Z827 u79 79) u112 112),(R u39 Z2019 39),Z3579,(R (R Z827 u79 79) u112 112)⟩,⟨Z1182,Z2341,Z3854,Z1182⟩⟩,⟨⟨Z247,Z1439,(R (R Z2883 u55 55) u64 64),Z4044⟩,⟨Z565,Z1770,Z3324,Z565⟩,⟨Z962,(R u109 Z2102 109),Z3637,Z962⟩,⟨Z1217,Z2488,Z3902,Z1217⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u90 (R u82 Z1316 82) 90),Z2654,Z3937⟩,⟨(R Z378 u16 16),Z1502,Z2965,Z4075⟩,⟨(R u109 Z663 109),(R (R Z1877 u45 45) u53 53),Z3464,(R u109 Z663 109)⟩,⟨(R u117 Z1064 117),(R (R Z2219 u108 108) u123 123),Z3756,(R u117 Z1064 117)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1366 u31 31) u59 59),(R u117 Z2739 117),Z3981⟩,⟨(R u65 Z443 65),Z1542,(R (R Z3119 u123 123) u128 128),Z4122⟩,⟨Z722,(R u98 Z1944 98),Z3538,Z722⟩,⟨(R (R Z1151 u31 31) u55 55),(R u109 Z2307 109),Z3800,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z206 1),Z1412,(R (R Z2805 u86 86) u114 114),Z4026⟩,⟨(R u15 Z525 15),(R u34 (R u1 Z1666 1) 34),Z3223,Z4157⟩,⟨(R u18 (R u1 Z840 1) 18),Z2026,Z3596,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1187,Z2345,Z3864,Z1187⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u61 Z1457 61),(R Z2906 u128 128),Z4049⟩,⟨(R Z614 u108 108),(R (R Z1794 u97 97) u103 103),Z3333,(R Z614 u108 108)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z2114 u97 97),Z3644,(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z1231 u84 84) u86 86),(R u34 (R u18 Z2551 18) 34),(R Z3909 u112 112),(R (R Z1231 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u90 (R u82 Z1325 82) 90),Z2679,Z3944⟩,⟨Z391,Z1510,Z2994,Z4081⟩,⟨Z680,(R u34 Z1910 34),Z3489,Z680⟩,⟨(R u18 Z1077 18),(R u44 Z2228 44),Z3763,(R u18 Z1077 18)⟩⟩,⟨⟨Z139,(R (R Z1389 u95 95) u123 123),(R (R u117 Z2750 117) u125 125),Z3995⟩,⟨(R u65 Z450 65),(R (R Z1628 u31 31) u64 64),(R u63 (R u61 Z3125 61) 63),(R Z4137 u112 112)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R u39 Z1980 39) u47 47),Z3543,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1156,(R u109 Z2317 109),Z3826,Z1156⟩⟩,⟨⟨(R u65 Z225 65),(R u90 Z1423 90),(R u127 (R u117 Z2843 117) 127),Z4032⟩,⟨Z542,(R u98 Z1735 98),(R (R Z3227 u125 125) u128 128),Z4165⟩,⟨Z924,Z2056,Z3616,Z924⟩,⟨Z1192,(R u109 Z2363 109),Z3869,Z1192⟩⟩,⟨⟨(R u39 Z310 39),(R Z1468 u31 31),Z2912,(R Z4056 u112 112)⟩,⟨Z618,(R u34 Z1802 34),Z3341,Z618⟩,⟨(R u18 Z974 18),(R u44 (R u34 Z2132 34) 44),Z3680,(R u18 Z974 18)⟩,⟨Z1248,Z2594,Z3916,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u90 (R u82 Z1332 82) 90),(R (R Z2696 u84 84) u114 114),Z3950⟩,⟨Z404,(R u90 Z1527 90),Z3003,Z4097⟩,⟨(R Z695 u16 16),(R u34 Z1918 34),Z3496,(R Z695 u16 16)⟩,⟨(R u18 Z1087 18),(R u44 Z2235 44),Z3773,(R u18 Z1087 18)⟩⟩,⟨⟨Z176,Z1394,Z2767,Z4013⟩,⟨(R u90 Z497 90),Z1643,Z3177,Z4141⟩,⟨Z815,Z2011,Z3572,Z815⟩,⟨Z1178,(R (R u109 Z2326 109) u125 125),Z3832,Z1178⟩⟩,⟨⟨(R u65 Z237 65),Z1430,Z2875,Z4036⟩,⟨Z554,(R u39 Z1751 39),Z3317,Z554⟩,⟨Z936,Z2080,Z3620,Z936⟩,⟨Z1200,(R Z2381 u112 112),Z3881,Z1200⟩⟩,⟨⟨(R u15 Z317 15),Z1490,Z2932,Z4062⟩,⟨(R u15 Z630 15),(R u34 Z1815 34),Z3412,(R u15 Z630 15)⟩,⟨(R u18 Z985 18),(R u98 Z2160 98),Z3688,(R u18 Z985 18)⟩,⟨(R u90 Z1265 90),(R (R Z2620 u55 55) u59 59),Z3923,(R u90 Z1265 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1274,(R Z2646 u123 123),(R Z3931 u112 112)⟩,⟨(R (R Z348 u79 79) u103 103),(R Z1498 u125 125),(R (R Z2960 u123 123) u125 125),(R Z4070 u112 112)⟩,⟨Z652,(R Z1850 u108 108),Z3460,Z652⟩,⟨(R Z1046 u53 53),Z2214,Z3722,(R Z1046 u53 53)⟩⟩,⟨⟨(R u65 Z118 65),Z1349,(R u117 Z2732 117),Z3958⟩,⟨(R u1 Z426 1),Z1536,(R u44 Z3091 44),Z4118⟩,⟨Z719,(R u98 Z1937 98),Z3524,Z719⟩,⟨Z1100,(R u109 Z2303 109),Z3791,Z1100⟩⟩,⟨⟨(R u1 Z199 1),Z1403,(R u117 Z2782 117),Z4020⟩,⟨(R u15 Z518 15),(R (R Z1656 u95 95) u128 128),(R Z3203 u64 64),Z4154⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z2020 39),Z3582,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1184,Z2342,Z3858,Z1184⟩⟩,⟨⟨Z275,Z1447,(R (R Z2884 u55 55) u64 64),Z4046⟩,⟨Z592,Z1780,Z3325,Z592⟩,⟨Z963,(R u109 Z2103 109),Z3639,Z963⟩,⟨Z1218,(R Z2513 u53 53),Z3903,Z1218⟩⟩⟩,⟨⟨⟨Z88,(R u90 (R u82 Z1319 82) 90),Z2671,Z3938⟩,⟨Z380,Z1503,(R Z2989 u26 26),Z4076⟩,⟨(R u109 Z664 109),(R u117 (R u109 Z1886 109) 117),Z3465,(R u109 Z664 109)⟩,⟨(R u117 Z1065 117),(R (R Z2221 u108 108) u123 123),Z3758,(R u117 Z1065 117)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1367 u31 31) u59 59),(R u117 Z2745 117),Z3983⟩,⟨(R u65 Z446 65),(R u90 Z1545 90),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4123⟩,⟨Z723,(R u98 Z1948 98),Z3539,Z723⟩,⟨(R (R Z1153 u31 31) u55 55),(R u109 Z2309 109),Z3813,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z207 1),Z1413,(R u127 (R u117 Z2834 117) 127),Z4028⟩,⟨(R u15 Z529 15),(R u34 (R u1 Z1668 1) 34),(R (R Z3224 u125 125) u128 128),Z4162⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2028,Z3613,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨Z1189,(R Z2354 u45 45),Z3865,Z1189⟩⟩,⟨⟨Z300,(R u61 Z1465 61),(R Z2907 u128 128),Z4050⟩,⟨(R Z615 u108 108),(R (R Z1795 u97 97) u103 103),Z3335,(R Z615 u108 108)⟩,⟨(R (R Z967 u81 81) u84 84),Z2117,Z3661,(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1234 u84 84) u86 86),(R u34 (R u18 Z2557 18) 34),Z3912,(R (R Z1234 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u90 (R u82 Z1328 82) 90),Z2681,Z3945⟩,⟨Z395,Z1514,(R u90 Z2995 90),(R Z4085 u112 112)⟩,⟨Z681,(R u34 Z1911 34),Z3491,Z681⟩,⟨(R u18 Z1081 18),(R u44 Z2229 44),Z3764,(R u18 Z1081 18)⟩⟩,⟨⟨(R Z165 u2 2),(R (R Z1390 u95 95) u123 123),(R (R u117 Z2751 117) u125 125),(R Z3999 u112 112)⟩,⟨(R u65 Z452 65),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u63 (R u61 Z3128 61) 63),(R Z4138 u112 112)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3553,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨Z1159,(R u109 Z2320 109),Z3829,Z1159⟩⟩,⟨⟨(R u65 Z231 65),(R u90 Z1424 90),(R u127 (R u117 Z2847 117) 127),Z4033⟩,⟨Z546,(R u98 Z1736 98),(R Z3228 u125 125),Z4166⟩,⟨Z926,(R (R Z2058 u103 103) u112 112),Z3617,Z926⟩,⟨Z1196,(R u109 Z2364 109),Z3872,Z1196⟩⟩,⟨⟨(R u15 Z314 15),Z1478,(R u61 Z2929 61),Z4057⟩,⟨(R u15 Z619 15),(R u44 (R u34 Z1810 34) 44),Z3351,(R u15 Z619 15)⟩,⟨(R u18 Z981 18),(R u34 Z2135 34),Z3683,(R u18 Z981 18)⟩,⟨(R Z1260 u26 26),(R (R Z2615 u55 55) u59 59),Z3917,(R Z1260 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u90 (R u82 Z1334 82) 90),(R (R Z2697 u84 84) u114 114),(R Z3952 u112 112)⟩,⟨Z406,Z1529,(R u90 Z3004 90),Z4099⟩,⟨Z701,(R u34 Z1922 34),Z3498,Z701⟩,⟨(R u18 Z1088 18),(R u44 Z2236 44),Z3774,(R u18 Z1088 18)⟩⟩,⟨⟨Z185,Z1399,Z2768,Z4015⟩,⟨Z498,Z1646,(R u61 Z3184 61),Z4145⟩,⟨Z817,(R u39 Z2013 39),Z3575,Z817⟩,⟨(R Z1179 u95 95),(R (R u109 Z2327 109) u125 125),Z3847,(R Z1179 u95 95)⟩⟩,⟨⟨(R u65 Z238 65),(R u90 Z1432 90),(R (R Z2880 u55 55) u64 64),Z4039⟩,⟨Z558,(R u39 Z1752 39),Z3318,Z558⟩,⟨Z938,(R Z2089 u45 45),Z3632,Z938⟩,⟨Z1201,(R u127 (R u109 Z2420 109) 127),Z3896,Z1201⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R Z1494 u95 95),Z2946,Z4063⟩,⟨(R u15 Z632 15),(R u98 Z1826 98),Z3441,(R u15 Z632 15)⟩,⟨(R u18 Z986 18),(R u98 Z2161 98),Z3703,(R u18 Z986 18)⟩,⟨(R u90 Z1267 90),Z2633,Z3924,(R u90 Z1267 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
