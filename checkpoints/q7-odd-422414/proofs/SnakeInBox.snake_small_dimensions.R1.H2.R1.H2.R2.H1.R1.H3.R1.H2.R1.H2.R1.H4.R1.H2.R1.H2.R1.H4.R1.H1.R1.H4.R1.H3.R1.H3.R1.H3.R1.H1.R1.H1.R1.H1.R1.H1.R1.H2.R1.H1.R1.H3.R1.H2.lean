import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2500260 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1053944579064422538) (lf 1728595) (lf 139105067245789)) (node (lf 81605370723237347941498886) (lf 102816485367955) (lf 123709622493337) (lf 3309875)) (node (lf 819738705199775878) (lf 103916399665309) (lf 1612345848116068390) (lf 3359091)) (node (lf 1008894837687255184) (lf 6241755211) (lf 139104127393965) (lf 100067235512366))) (node (node (lf 11208351879) (lf 1433647) (lf 7852499029) (lf 8658034801)) (node (lf 114909770817679) (lf 2007221) (lf 139103322218709) (lf 3195205)) (node (lf 1269787) (lf 12617908384) (lf 66528037642281) (lf 3391869)) (node (lf 96218610196615) (lf 44535523139599) (lf 132507057856689) (lf 136351656640566))) (node (node (lf 5033287691) (lf 96218677297294) (lf 119311441748167) (lf 3383707)) (node (lf 10403094675) (lf 16711606425) (lf 778319) (lf 3490135)) (node (lf 6936696433977169445004) (lf 118211393151111) (lf 1630362445917470762) (lf 113259361976336)) (node (lf 1384615) (lf 1712209) (lf 8121131061) (lf 131955220676686))) (node (node (lf 95118293049483) (lf 11879653521) (lf 53332287332377) (lf 3309861)) (node (lf 117110136348821) (lf 138001260109995) (lf 123709890961569) (lf 3178857)) (node (lf 2214830097) (lf 14564335817) (lf 68727060930667) (lf 126454038577176)) (node (lf 10994736874783114616842) (lf 132505178595529) (lf 1693419988130267224) (lf 126458870415456)))) (node (node (node (lf 9799024774) (lf 7315267629) (lf 1522263958689046546) (lf 1139548161054703836)) (node (lf 113809185431687) (lf 100067639189650) (lf 9150593986187843240088) (lf 3473719)) (node (lf 1253401) (lf 12685058205) (lf 127558852821190) (lf 3539315)) (node (lf 1482925) (lf 14027432139) (lf 1135037413930401964) (lf 128654538260526))) (node (node (lf 13356032135) (lf 1360113478899417126) (lf 14295916693) (lf 3187075)) (node (lf 6493974569610265067656) (lf 170427993702438) (lf 139103322218653) (lf 3162439)) (node (lf 3959644179) (lf 1745101) (lf 132506789404873) (lf 3359103)) (node (lf 127005338427527) (lf 12322848423038629232654) (lf 132506990739632) (lf 1523770))) (node (node (lf 9597722763) (lf 11879702701) (lf 999917878962176198) (lf 3178773)) (node (lf 12013723795) (lf 1384601) (lf 123160269340878) (lf 3375457)) (node (lf 8117414155484147122316) (lf 1035941177416278150) (lf 130307900334283) (lf 126453501706256)) (node (lf 15637815465) (lf 53331750412305) (lf 13724936103172250435636) (lf 123159664394326))) (node (node (lf 918828891648401546) (lf 8855234388183685070992) (lf 66526963769369) (lf 3309863)) (node (lf 1677910023) (lf 1126003273486450842) (lf 1013431976714764448) (lf 3391851)) (node (lf 6509830161) (lf 14564270217) (lf 68726792478765) (lf 138548666662936)) (node (lf 129204361732267) (lf 132505178595473) (lf 16712016089) (lf 138553498501216)))) (node (node (node (lf 2617368583) (lf 15906218155) (lf 14228807826) (lf 1139544861982818492)) (node (lf 783705509597364358) (lf 3557187605) (lf 1810525) (lf 3391803)) (node (lf 10330573015638421454856) (lf 16980091037) (lf 127008761233574) (lf 3408249)) (node (lf 56628003282983) (lf 14832771277) (lf 62129722695729) (lf 102266795671606))) (node (node (lf 92918464454791) (lf 97318524510375) (lf 16443482325) (lf 3293443)) (node (lf 7674638256168252833928) (lf 12282388647) (lf 1135030266232471708) (lf 3359055)) (node (lf 102814874558603) (lf 56630151012359) (lf 136905372803241) (lf 3473791)) (node (lf 1035923583082487942) (lf 122609573945487) (lf 7852417075) (lf 131953878499386))) (node (node (lf 10403045515) (lf 97318524493969) (lf 999917878962077846) (lf 3359007)) (node (lf 14161436819) (lf 1531963) (lf 106390194929471084095537184) (lf 3514795)) (node (lf 1812127759) (lf 7047028807) (lf 138004481728683) (lf 138548129792016)) (node (lf 1400875) (lf 62127843418129) (lf 138555110105268) (lf 136353804124246))) (node (node (lf 3154255887) (lf 3959857203) (lf 119311441764505) (lf 3309867)) (node (lf 3691175955) (lf 68723570860085) (lf 1859683) (lf 3342701)) (node (lf 123705863938201) (lf 58829174300683) (lf 139104396091627) (lf 117658213859356)) (node (lf 102816082649227) (lf 132506252353737) (lf 16846250171) (lf 138553901154406)))) (node (node (node (lf 9597689991) (lf 12684992653) (lf 6241820755) (lf 2048222)) (node (lf 44533509398537) (lf 12685058227) (lf 53332555702301) (lf 3522875)) (node (lf 14563877013) (lf 1548465) (lf 62129454243881) (lf 3539321)) (node (lf 56628003266567) (lf 14832738445) (lf 13577380161132188991536) (lf 123157516910646))) (node (node (lf 900812294115631238) (lf 792729753094504590) (lf 48934106587207) (lf 3449251)) (node (lf 5570224147) (lf 1499317) (lf 6510338127) (lf 3162451)) (node (lf 33537319477275) (lf 118211393167559) (lf 1117024664621220008) (lf 85771570872336)) (node (lf 7046766631) (lf 936862535504150670) (lf 203416228479026) (lf 1687630))) (node (node (lf 13624369291) (lf 132503030849681) (lf 66526963769431) (lf 3490079)) (node (lf 86321931657363) (lf 1414163272303001626) (lf 123710025212113) (lf 3359079)) (node (lf 1288081172622131214) (lf 14027399367) (lf 1062978719843958954) (lf 113259898847256)) (node (lf 58827831894059) (lf 123709085573325) (lf 66528306077785) (lf 1917034))) (node (node (lf 5301723147) (lf 3691405331) (lf 136903762043081) (lf 3457327)) (node (lf 118207768879239) (lf 12685107381) (lf 1917155) (lf 3441009)) (node (lf 10805780625) (lf 129206509461643) (lf 130307900154029) (lf 128653330300956)) (node (lf 837765199746654346) (lf 8855446076609906966728) (lf 14020102025498824900700) (lf 136355548954736))))) (node (node (node (node (lf 1138823) (lf 1417261) (lf 5839167571) (lf 139105067180253)) (node (lf 96216999387275) (lf 102816619585683) (lf 136904298930377) (lf 3359031)) (node (lf 963870386017198226) (lf 139100906021045) (lf 1612345298024710182) (lf 3391859)) (node (lf 160532187676712) (lf 7315497035) (lf 1135039063399416012) (lf 1425454))) (node (node (lf 13355835527) (lf 26941189349391) (lf 14564368595) (lf 8658034785)) (node (lf 97316510998665) (lf 16443220149) (lf 123709890928797) (lf 3227973)) (node (lf 1946378259) (lf 178126521466952) (lf 13282160193960348811304) (lf 3416479)) (node (lf 127005338443943) (lf 43435743043599) (lf 132507057660081) (lf 138550679928886))) (node (node (lf 2885902347) (lf 1450033) (lf 119311441748119) (lf 3211529)) (node (lf 12013707411) (lf 1482905) (lf 15101321431) (lf 3539287)) (node (lf 8117288054694580748428) (lf 127007486173319) (lf 1630362445917274154) (lf 117657408552976)) (node (lf 11342766217) (lf 53331750412365) (lf 8389566517) (lf 136353267253326))) (node (node (lf 112711552966797) (lf 16174686377) (lf 66526426865689) (lf 3326245)) (node (lf 954862087250813074) (lf 138001260044443) (lf 123709890896033) (lf 3309929)) (node (lf 6509830173) (lf 15638077641) (lf 62129722712141) (lf 128653061865496)) (node (lf 10994736881380184383498) (lf 114912858284177) (lf 1693423836756508760) (lf 128657893703776)))) (node (node (node (lf 1105927) (lf 11879686315) (lf 118211795902611) (lf 1139548161054703804)) (node (lf 113811198713999) (lf 102266662445202) (lf 9150562459341049888920) (lf 3506487)) (node (lf 48930482233367) (lf 16980091061) (lf 127558852821158) (lf 3309941)) (node (lf 12081004712) (lf 14832738507) (lf 1135039063399170220) (lf 131953073193006))) (node (node (lf 22541666230281) (lf 1360113478899417102) (lf 14832836821) (lf 3195139)) (node (lf 7674638247921714299016) (lf 170427993702422) (lf 139103053717661) (lf 3211591)) (node (lf 3959644171) (lf 14228750536) (lf 132506789404841) (lf 3383707)) (node (lf 127005875298439) (lf 114912858300615) (lf 132506990543024) (lf 123157785346106))) (node (node (lf 10403029131) (lf 97318524526737) (lf 8191327264458147414166) (lf 3424537)) (node (lf 14161207443) (lf 2039977) (lf 1843297) (lf 3440993)) (node (lf 8117414157133615890572) (lf 1035945575462789254) (lf 130307900334251) (lf 128652524994576)) (node (lf 1384585) (lf 62127843434513) (lf 139104933028053) (lf 126458199326806))) (node (node (lf 918828892453707914) (lf 1466419) (lf 66526426767385) (lf 3162411)) (node (lf 3691192343) (lf 1126003273486385306) (lf 1013431976714698912) (lf 3457387)) (node (lf 18143888220177) (lf 15638012041) (lf 68727060930637) (lf 100066027552796)) (node (lf 102815948431499) (lf 132506252353741) (lf 136905574121688) (lf 128658296356966)))) (node (node (node (lf 4764852231) (lf 12685025453) (lf 14363025554) (lf 1056863)) (node (lf 927820697673220230) (lf 7852171315) (lf 68725987057749) (lf 3440955)) (node (lf 10268893333) (lf 139100905971869) (lf 1908841) (lf 3424633)) (node (lf 56628540153895) (lf 15906513101) (lf 62129454063665) (lf 113261912113206))) (node (node (lf 110511187370119) (lf 97318524510351) (lf 14832803989) (lf 3326211)) (node (lf 5570207763) (lf 12282388631) (lf 1135030266232406172) (lf 3457359)) (node (lf 85772310036618) (lf 12027664488512367419398) (lf 1117024664621465768) (lf 3506559)) (node (lf 1035927981128999046) (lf 113813078204559) (lf 203417436569682) (lf 136351925076026))) (node (node (lf 11476787339) (lf 132503030849705) (lf 999917328870719638) (lf 3408159)) (node (lf 7748434236364146507923) (lf 33539064422427) (lf 106390194929471084095471648) (lf 3539297)) (node (lf 1288047087359016974) (lf 4899528713) (lf 138004481532075) (lf 85772107743256)) (node (lf 32438747504683) (lf 62128917192777) (lf 136355885252788) (lf 138552827412566))) (node (node (lf 5301739535) (lf 3557187603) (lf 123709622509769) (lf 3359023)) (node (lf 3691175943) (lf 68723570860077) (lf 7181492323) (lf 3285391)) (node (lf 10805813393) (lf 1486230763086635018) (lf 132507057873101) (lf 1277980)) (node (lf 129205167055019) (lf 123709085524113) (lf 138555311341754) (lf 131957099724906)))) (node (node (node (lf 11208302727) (lf 15906349229) (lf 7852433491) (lf 8658067577)) (node (lf 82209907429036952849072136) (lf 16443154611) (lf 68725987057693) (lf 3350935)) (node (lf 10805780617) (lf 1548449) (lf 66527500755017) (lf 3187075)) (node (lf 56628540137479) (lf 15906480269) (lf 13577380161132188794928) (lf 126456051843126))) (node (node (lf 900812294652502150) (lf 96768768688294) (lf 48934106488855) (lf 3482023)) (node (lf 3422773267) (lf 1499305) (lf 794719) (lf 3277139)) (node (lf 51129505521691) (lf 127007486189767) (lf 1925227) (lf 95667175669776)) (node (lf 3288670217) (lf 999913480378728590) (lf 2007157) (lf 123159127523406))) (node (node (lf 13624500363) (lf 11879686289) (lf 53332287348761) (lf 3522847)) (node (lf 99516339626131) (lf 1414163272302936090) (lf 123710025212065) (lf 3424615)) (node (lf 1288081172219478030) (lf 14564270279) (lf 1126029664986939562) (lf 117657945423896)) (node (lf 58827026554891) (lf 132505178595533) (lf 13872528070710125199448) (lf 1966192))) (node (node (lf 3154239495) (lf 11289668611578937106450) (lf 119311441666201) (lf 3506479)) (node (lf 118209782161559) (lf 12685107373) (lf 1892455) (lf 3457393)) (node (lf 123705863905425) (lf 113263389532298) (lf 139104396091597) (lf 131951865233436)) (node (lf 1053944579064430763) (lf 8265082710607389065360) (lf 14020102025498824900668) (lf 138554572243056))))) (node (node (node (node (lf 1204359) (lf 3288703019) (lf 5704933395) (lf 139105067180221)) (node (lf 113809185431691) (lf 837769598330101906) (lf 123709622395033) (lf 3408183)) (node (lf 963870386017198214) (lf 103916399599773) (lf 128108608643239) (lf 3424627)) (node (lf 1417385) (lf 6241787981) (lf 1135039063399415980) (lf 123156980039726))) (node (node (lf 11208417415) (lf 26941189316623) (lf 14832804051) (lf 8657969249)) (node (lf 114910844559501) (lf 1499191) (lf 139103322218701) (lf 3293509)) (node (lf 1946378251) (lf 1679561) (lf 13282196226605859799080) (lf 3441021)) (node (lf 100617059360903) (lf 12322848423588720623630) (lf 132506789224625) (lf 113262180548666))) (node (node (lf 5033385995) (lf 62125695688745) (lf 119311441649815) (lf 3244303)) (node (lf 14161191059) (lf 2039989) (lf 15101321423) (lf 3244381)) (node (lf 8117414157133615939732) (lf 127008023044231) (lf 1630361895557480490) (lf 1179664)) (node (lf 15637749927) (lf 53331750412361) (lf 68727597867093) (lf 138552290541646))) (node (node (lf 774704907479523466) (lf 132503030800529) (lf 66526963769417) (lf 3162407)) (node (lf 1237015) (lf 846779546229620890) (lf 123709622460577) (lf 3342697)) (node (lf 2214797329) (lf 14027399305) (lf 62129722712109) (lf 131951596797976)) (node (lf 102816082665643) (lf 132506252353743) (lf 16712114409) (lf 131956428636256)))) (node (node (node (lf 4764803079) (lf 12684992683) (lf 14363033811) (lf 1139548161054572732)) (node (lf 113811198697611) (lf 1482805) (lf 9150593986187843141784) (lf 3522871)) (node (lf 48929945346057) (lf 12684992669) (lf 1044962122311188646) (lf 3252619)) (node (lf 1368103) (lf 15906480331) (lf 1974385) (lf 136351119769646))) (node (node (lf 40133852274697) (lf 1360113478899384334) (lf 16443449557) (lf 3227907)) (node (lf 7674638256168252850316) (lf 170427993604118) (lf 139103053652125) (lf 3342663)) (node (lf 10404224881745549475850) (lf 1630279) (lf 136904835915945) (lf 3408255)) (node (lf 819750800968704134) (lf 114912858300559) (lf 132506722107568) (lf 126456320278586))) (node (node (lf 11476770955) (lf 132503030849709) (lf 999917878962176150) (lf 3490073)) (node (lf 12013756563) (lf 2039961) (lf 106390194929471084095537232) (lf 3473761)) (node (lf 2214813719) (lf 5436416071) (lf 138004616011947) (lf 131951059927056)) (node (lf 1908905) (lf 62128917192781) (lf 139104933028021) (lf 128657222615126))) (node (node (lf 1171471) (lf 32439284441139) (lf 123709622509781) (lf 3195179)) (node (lf 5838675991) (lf 1126002723126591642) (lf 1013431976446263456) (lf 3178861)) (node (lf 88521223381137) (lf 8560262142083443769480) (lf 68727060930605) (lf 102265050841116)) (node (lf 129205167038635) (lf 123709085556881) (lf 16980599019) (lf 131956831289446)))) (node (node (node (lf 4764917767) (lf 11879686285) (lf 1744981) (lf 25636634718)) (node (lf 927837190347636870) (lf 7852236853) (lf 53332555767837) (lf 3473723)) (node (lf 10805780631) (lf 139100905906333) (lf 66528037642343) (lf 3449251)) (node (lf 30239724199943) (lf 14027432077) (lf 70926083956785) (lf 117659958689846))) (node (node (lf 110511187435657) (lf 97318524477583) (lf 9003002018649834406036) (lf 3350935)) (node (lf 1812127763) (lf 12282290327) (lf 1135028616360984732) (lf 3490127)) (node (lf 102264984453258) (lf 12027736546106405347334) (lf 1080992019110232232) (lf 3539327)) (node (lf 1035927981531652230) (lf 122609439662223) (lf 203417436569650) (lf 138550948364346))) (node (node (lf 13624270987) (lf 11879702673) (lf 1777753) (lf 3440927)) (node (lf 1220629) (lf 32439015923739) (lf 106390194929471083827036192) (lf 3309923)) (node (lf 1288081172622163990) (lf 7047094345) (lf 1126029664987136202) (lf 100065759117336)) (node (lf 58827026571307) (lf 53331750363153) (lf 138554908508340) (lf 1835104))) (node (node (lf 43433863553039) (lf 32439284424723) (lf 136904298930391) (lf 3408175)) (node (lf 5838921751) (lf 68723570860061) (lf 194620672491619) (lf 3375473)) (node (lf 123705863938193) (lf 129206509478091) (lf 132507057873069) (lf 123155772080156)) (node (lf 129204361715851) (lf 132505178546321) (lf 2072701) (lf 136355146301546)))) (node (node (node (lf 13355786375) (lf 15906218125) (lf 5704933397) (lf 8658067569)) (node (lf 97316511015053) (lf 1548469) (lf 68725718491165) (lf 3547567)) (node (lf 14563942553) (lf 12685025441) (lf 66527500754985) (lf 3219847)) (node (lf 10847144912192706764806) (lf 8707854109071898132620) (lf 13577380161131920359472) (lf 128655075131446))) (node (node (lf 1812062219) (lf 96768768688270) (lf 12617996333166656897046) (lf 3514795)) (node (lf 5570256915) (lf 1499289) (lf 6376054863) (lf 3342675)) (node (lf 51131384569883) (lf 127008023060679) (lf 59930564976683) (lf 100065222246416)) (node (lf 7046832169) (lf 999913480378695822) (lf 8389599349) (lf 126457662455886))) (node (node (lf 86321394720907) (lf 16174686381) (lf 66526426882073) (lf 3178789)) (node (lf 99516339658901) (lf 1414162721943142426) (lf 123710025113761) (lf 3457383)) (node (lf 1318945) (lf 15638012103) (lf 1126029114627145898) (lf 1245208)) (node (lf 58827831861259) (lf 114912858316945) (lf 1693423836756607080) (lf 2031736))) (node (node (lf 5301723143) (lf 102816619602099) (lf 136903762043033) (lf 3522863)) (node (lf 118209782145171) (lf 12685107357) (lf 1612345848116297798) (lf 3482023)) (node (lf 15100813465) (lf 128656552321162) (lf 139104396091565) (lf 136349911810076)) (node (lf 1053937981860438154) (lf 8855378520966094717072) (lf 14020102025498824769596) (lf 138555109113976))))) (node (node (node (node (lf 1204363) (lf 4094009387) (lf 5839151123) (lf 139104664527069)) (node (lf 96216999387271) (lf 102266796671155) (lf 136904298930329) (lf 3424567)) (node (lf 963870385950048390) (lf 139100906021037) (lf 128108608413863) (lf 3473779)) (node (lf 1482921) (lf 7315628109) (lf 1080994218401956012) (lf 126455514972206))) (node (node (lf 13355901063) (lf 25841409253391) (lf 16443416787) (lf 3162371)) (node (lf 114910844690577) (lf 30239992635415) (lf 123709890863261) (lf 3342661)) (node (lf 3959660571) (lf 1745097) (lf 136905372803303) (lf 3539325)) (node (lf 127005875364007) (lf 12322848423588720590862) (lf 132506990739664) (lf 117660227125306))) (node (node (lf 5033517067) (lf 62125695688721) (lf 118211661586583) (lf 3522833)) (node (lf 10403111059) (lf 16711590041) (lf 14967038159) (lf 3318163)) (node (lf 8117414157133615939724) (lf 963883583378350214) (lf 138004616012003) (lf 123154966773776)) (node (lf 1450153) (lf 62128917192783) (lf 68727597867061) (lf 1753174))) (node (node (lf 918820095555379338) (lf 16174686353) (lf 53332287234073) (lf 3211559)) (node (lf 1677910035) (lf 1126003273486450858) (lf 1013431976714764496) (lf 3359083)) (node (lf 6509830169) (lf 15638143177) (lf 68726792478797) (lf 136349643374616)) (node (lf 96218878664843) (lf 123709085573265) (lf 16712114393) (lf 136354475212896)))) (node (node (node (lf 1543626759) (lf 11611234445) (lf 117661972979858) (lf 1139548160517701820)) (node (lf 113811198697607) (lf 4094074931) (lf 9150593986187708924056) (lf 3359035)) (node (lf 10330573015638421454868) (lf 16980091053) (lf 127558852591782) (lf 3375481)) (node (lf 30239724216359) (lf 13758980237) (lf 70926084186217) (lf 138550143057966))) (node (node (lf 9740205152083120300038) (lf 1360112928808026126) (lf 14564368533) (lf 3260675)) (node (lf 7674638256168252850312) (lf 1396146124410372118) (lf 1008927826794610844) (lf 3342667)) (node (lf 102814874558611) (lf 56630687948871) (lf 136905372803273) (lf 3441023)) (node (lf 1035927981531660455) (lf 114912858267791) (lf 1085497268139327664) (lf 128655343566906))) (node (node (lf 13624254603) (lf 11879702697) (lf 972895731106496662) (lf 3244315)) (node (lf 14161240211) (lf 1116992775226982552) (lf 106389051217826615441096736) (lf 3490145)) (node (lf 2214780943) (lf 5973286983) (lf 138004481728715) (lf 136349106503696)) (node (lf 15637749897) (lf 53331750395921) (lf 136905641074869) (lf 131955757547606))) (node (node (lf 1140973575) (lf 3691421747) (lf 136903762043093) (lf 3244331)) (node (lf 47832447000599) (lf 1548349) (lf 1013430876934635680) (lf 3244397)) (node (lf 10805813401) (lf 1663051) (lf 13429788193594314162220) (lf 113260167282716)) (node (lf 129204227498123) (lf 132505178579089) (lf 16980598971) (lf 136354877866086)))) (node (node (node (lf 4765048839) (lf 15906250925) (lf 5973385299) (lf 2056415)) (node (lf 1187857) (lf 1482931) (lf 68725987057741) (lf 3506491)) (node (lf 14563877015) (lf 9298010295745849426076) (lf 62129454243913) (lf 3473785)) (node (lf 56628540203047) (lf 15906611405) (lf 13577380161132188991568) (lf 1490998))) (node (node (lf 756688309946753158) (lf 96218744414351) (lf 1761367) (lf 3416479)) (node (lf 3422740499) (lf 100617260679318) (lf 1826911) (lf 3539279)) (node (lf 1286173) (lf 12027736550504451858438) (lf 1117020816129196200) (lf 83572547584016)) (node (lf 3288670247) (lf 999913480378728646) (lf 203417436438578) (lf 117661569302606))) (node (node (lf 11476885643) (lf 16174686383) (lf 66526426882133) (lf 3473695)) (node (lf 10182981059645553156114) (lf 1414163272303001642) (lf 123710025212121) (lf 3342691)) (node (lf 1288081172622163982) (lf 7047159881) (lf 1126029664987136170) (lf 102264782405656)) (node (lf 32438747488267) (lf 62128917192721) (lf 2039929) (lf 1884262))) (node (node (lf 3154239499) (lf 3959873587) (lf 123709622509721) (lf 3440943)) (node (lf 118207768879251) (lf 68723570810909) (lf 1884387) (lf 3408241)) (node (lf 15100813469) (lf 113813212455051) (lf 139104127639725) (lf 126454307012636)) (node (lf 129205167022219) (lf 132506252353681) (lf 68727329235005) (lf 138554169589866)))) (node (node (node (lf 10134610055) (lf 8707709976289488486540) (lf 6241853525) (lf 8658067553)) (node (lf 97317584773263) (lf 1482901) (lf 12839492372788570325020) (lf 3178821)) (node (lf 7969714099905612644488) (lf 1450145) (lf 66528037642313) (lf 3375485)) (node (lf 100617059377319) (lf 1695823) (lf 132507057856721) (lf 131953610063926))) (node (node (lf 2885804043) (lf 96768768655502) (lf 12617996333166656798742) (lf 3547567)) (node (lf 5570453523) (lf 2039991) (lf 778327) (lf 3424599)) (node (lf 121506840682651) (lf 127008023109831) (lf 1630362445917470794) (lf 102264245534736)) (node (lf 11879653543) (lf 999912930287337614) (lf 8121131093) (lf 128656685744206))) (node (node (lf 95117487743115) (lf 132503030833297) (lf 66526963769429) (lf 3195173)) (node (lf 117108525703317) (lf 138001394393259) (lf 123709890961617) (lf 3539303)) (node (lf 2214830105) (lf 13490512009) (lf 1941613) (lf 123155503644696)) (node (lf 10994520702001000833034) (lf 123709085573321) (lf 1693423836756607064) (lf 2064508))) (node (node (lf 5301985295) (lf 100617462112403) (lf 136904298930389) (lf 3277107)) (node (lf 118209782145159) (lf 16980091067) (lf 1612345848116297766) (lf 3506545)) (node (lf 15100813457) (lf 5436448843) (lf 132507057627309) (lf 138548935098396)) (node (lf 1053944578930204810) (lf 8855446076609772716176) (lf 14020102025498287898684) (lf 1053944578930204810))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ffe3a382470f09 0xeea400c3610655 0x1122401c3bf06b2 0x1cac36c4805865a) (w 0x19463958650900f 0x1b6c404c7150ced 0x1f8428a87e69017 0x203e2348760901b)) (q (w 0x1fe43f284690ec9 0x204e02980909023 0x205604583dd0775 0x205e36d87150ca9) (w 0x203e3f7880f0fc1 0x1be240cc7150e25 0x123a40dc7130e2a 0x11ec195481d86c2))) (q (q (w 0x19ce3958672903f 0x135438987150d95 0x208625d84d48e27 0x1b22411c5150bb5) (w 0x209e0ac88258ca2 0x190632087290c29 0x1b22414c72b0e1d 0x1cac394482b8e56)) (q (w 0x20be30a86c9105b 0x201c387483189aa 0x145441184fd1067 0x1a3e395868e906b) (w 0x20de3f683d70e91 0x140c41cc63b0db9 0x20b6416870e9077 0x1c3c2ee483d8c2a)))) (q (q (q (w 0x1a0e4148682907f 0xef2414c1c50a71 0xe244004841803e 0x1bd2422c3bd1087) (w 0x212639488478e56 0xcaa425c6150b3a 0x196a1eec3dd07c6 0x7cc12043e38c7e)) (q (w 0x213e0cb8228909b 0x1852339c6730de9 0x18fc39a48518e66 0x196e32d88538c2a) (w 0x215633c86fd0cad 0xefa42bc32d0779 0x12ec3ea4845908a 0x21660ec822a8977))) (q (q (w 0x216e3e3833f0fad 0x21761ae85070a6d 0x16a242fc377076d 0x1662430c5ad0726) (w 0xea431c2450a42 0xd84228401b8036 0x211c36c486586b2 0x217e30b885e8db3)) (q (w 0xd641a483db0655 0x21a642a815690cf 0x182a142c2970509 0x169a435c20d0422) (w 0x108c421486d8ae2 0x21be161818a9087 0x1b3a438c3e509d9 0x1bf435948738da2))))) (q (q (q (q (w 0x21d61f884ec8d67 0x19ec35ac6d10d69 0x18e631c868690ef 0x1a4243cc82509a5) (w 0x21f6329887b8e46 0x21fe09781310011 0x18d435348818f52 0xcaa441c6630646)) (q (w 0x13b425284a107be 0xcfc1db488589d2 0x1cbe3978614910f 0xcac25283d909d5) (w 0x131444284850902 0x214e429868c9113 0x222e25284a10655 0xc3c30782170641))) (q (q (w 0x223e164886e911b 0x8ea40fc471103d 0x18ec33c4891834e 0x22561ec832a9127) (w 0x1964156863d0d15 0x1afe38a86be912f 0x226e21f88998caa 0x1cc244ec6390ca9)) (q (w 0x227e30a86790dfa 0x18fc33e48a1845a 0x228e0f3823c8cfb 0xc3c452c2490641) (w 0x22a60d382b6914f 0x1962455c7230e41 0xbec447463d8c7a 0x22b6124818a8cb3)))) (q (q (q (w 0xc8a457c6590f21 0xb240c548b18d3e 0x22d618783209167 0x18d60c186350cc5) (w 0x18de31b87030b6d 0x1862331c5ef0c31 0x93c45648b78986 0x22e617f82e8915b)) (q (w 0x22ee174805705cd 0x22f617f85ef05d5 0x8ea45fc1f10011 0x21ec34248c183e6) (w 0x231613b82d89187 0x1ac2463c4c50c31 0x232e36488c98e56 0xef2466c3f11115))) (q (q (w 0x1acc32b48cf867e 0x187c30d87e691a3 0x188431287e691a7 0x1e6431187a091ab) (w 0x62c45688b491af 0x1a1e4048686916b 0xc3c404c25d0641 0x1da430e876491b3)) (q (w 0x18ec32b815891b7 0x15404846798cf2 0xcaa46ec3bd076e 0x237e27583b70716) (w 0x237a470c89b02b1 0x12fc3e348df87b2 0x23960d3850e91c7 0x9342d582110475)))))) (q (q (q (q (q (w 0x145428048e787ca 0x23ae27987e291d3 0x23b63f086230fdd 0x23be04681f10479) (w 0x1562478c6790459 0x15e61ba81e90af2 0xcac433857f0b4d 0x11c4205844c90cf)) (q (w 0x16a41b1853691e7 0x93c11f48f58b56 0x1dda47cc19f11ef 0x1cca47dc7ad024e) (w 0x196c0ac47338da2 0x1f9431187f891fb 0x9f417348d591aa 0xd9c2d648ff85f2))) (q (q (w 0x18ec37d490186c2 0xf84294836c8df7 0x83410d855a9207 0x241e1c9858a920b) (w 0x2426193832907fd 0x1c3c485c72b0dcd 0xd0e1a183bc921b 0x243e17a81d905b5)) (q (w 0x24460c28189059d 0xdf2382c7150e09 0x14c05449138712 0x211c3734915809a) (w 0x1c0639587008dcf 0x16b42d483930b11 0x17f248bc1cd0e57 0x18fc38449198b7a)))) (q (q (q (w 0x6be0e081ae9237 0x24763cb81970fad 0xb9a48fc7010de9 0xa7418b492184d6) (w 0x249638785e29247 0x249e14b829d05d1 0x189a494c687045d 0x432e892b8e36)) (q (w 0x7540ed892d8306 0x24c62df85de925f 0x1c0a499c4690bbd 0x1c0438747038e46) (w 0x24de12185aa926b 0x189e31486270001 0x178a314c5bd0b6d 0x7fa49cc2ad0d06))) (q (q (w 0x1c8c33a493b8416 0xaaa348c691127b 0x7643c6493f84ee 0xf8419549418f66) (w 0x18fe31f86989287 0x140a34cc2f50ee5 0x1a3c38f4945832e 0x251e24d85f88d1f)) (q (w 0x157231dc63b0d11 0xfea4a4c05700b2 0x252e2d485ab06c6 0x253602980550ab9) (w 0x253e1eb82470b39 0x1ac24a8c5150bc5 0xf5c2ce46b1908e 0x230e46182a8908f))))) (q (q (q (q (w 0x174a4a9c5710c11 0x3dc2254955885a 0x1c43a34957903e 0x12442dd860c92b3) (w 0x1bae37e86ea92b7 0x1bf610682130479 0x174a4aec1bf0479 0x18ec36e495f8536)) (q (w 0x1b7628182a90c77 0x183c30482a30ba5 0x258e39186e892c3 0x168c2c349658d0a) (w 0x259e31f82d68b47 0x1ba2339c6730455 0x10c430746e9927a 0x1ae638d86b8927b))) (q (q (w 0x139a4b4c5bd0f89 0x90c11f496b87ca 0x25be1b480b092db 0x25424b8c2ff0c19) (w 0x15842ff49518c26 0xce4236832a92e7 0xd224bac453089a 0x114c226897786b6)) (q (w 0x11cc19c845092f3 0x25f6150861092f7 0x1b6a4bfc5610b35 0xcfc1df46db8e2a) (w 0x9401484529303 0x2616215832a9307 0x261e1c88865089a 0x246e346891b0b71)))) (q (q (q (w 0x11424c4c339076d 0x72429b48439086 0xcaa4c5c5a70b56 0x11cc195498d885a) (w 0xd04229498f88da 0xab434382289323 0x2656241832a9327 0xada49ac9350bbd)) (q (w 0x263c228499784d6 0x254441984fe9333 0x266e212832a9067 0x26762f582a10ba9) (w 0x16f44cfc45d0bbd 0x25b64b6859c9343 0x268e280863b0559 0x14d24d2c4250821))) (q (q (w 0x22524d3c5eb039a 0xf941db489587be 0x26ae2f885549353 0xadc4d6c1c10361) (w 0x26c614e8320935f 0x26ce0c3818904d2 0xc8c000892b0d3d 0x9b413a892c8d3f)) (q (w 0x18418681409257 0xbfc17e84b4936b 0x113421284e8936f 0xc840e382ce9373) (w 0xfc61f8832a9377 0x11444dec4230821 0x8c4e0c453137f 0x13b41c884e89387))))))) (q (q (q (q (q (q (w 0xc94194848b138b 0x272617d82ea938f 0x13a2441c8830305 0xd1a4e5c4eb06c2) (w 0xca425949cd86b6 0xf5c26a44b18962 0x1bfe36886fe8967 0x1e044e7c0710e79)) (q (w 0x274641284d08f03 0x274e25f80ed02a9 0x27560bf83ed09d5 0x20b630a882d0bbd) (w 0x20bc26849d78b7a 0xae015811093b3 0x274c4edc87d05b5 0x11d422649dd824e))) (q (q (w 0xaac44e815893bf 0x13a40ba83fc93c3 0x278e194832709ce 0x10d24f2c3970b11) (w 0x16a24f3c447088a 0x158429f49e984c6 0x26a626289a893d7 0x27b600e835f0075)) (q (w 0x149c2d649ef8396 0x1214240832a93e3 0x27d628985ac93e7 0xfc24cac47f1329) (w 0xa8c17343f187d6 0x209426a49f78536 0x49c0aa49f982ae 0x11a438985e293f7)))) (q (q (q (w 0x5843a947138a2a 0x6401d49fd8e6e 0x114a4ffc0b1015a 0x902500c4c7067e) (w 0x8446e495d92ba 0x72c01c4a03877a 0x1b3e37f86ce940b 0x1bfe28b83d30b2d)) (q (w 0x56244ec89d0555 0x55244cc43d1132 0x135244dc0f51136 0x1ccc3604a07878a) (w 0x1852399c43f0c2a 0x126c4ec4a098e5a 0x1c84391872c9417 0x1c8e2fc87218c2a))) (q (q (w 0x17ea353c6a70645 0x5f4444472d8e3e 0x283e2cf85ea941b 0x1ca6394882b0999) (w 0x1b662cb86d909f9 0x1cca360c6d10d81 0x18fc39a473381ea 0x284630a82dd1057)) (q (w 0x1cd4346c69d0d19 0x1132509c6150556 0xeda50ac449004e 0xf9450bc3bb0046) (w 0x286e34682ae9433 0x287650a83490891 0xd2a50fc4550891 0x55a510c3b7142e))))) (q (q (q (q (w 0x11d42734825904a 0x289641e88229447 0x139a513c0f502a9 0x139a514c3970726) (w 0x212430a4a2b941e 0x28b628a84fc9093 0x9e2888027056d 0x28be29681c10a15)) (q (w 0xd1a351c6a30645 0x28c6284850b0052 0x20a628488290a21 0x113a519c5270bd5) (w 0xdd45104a35865a 0x1a963528322946f 0x13f428181b90a49 0x28e623a8a1c8373))) (q (q (w 0x1852394c7290c29 0x3d4155482b9056 0x28f62368a1c9477 0x155c2aa805b06f5) (w 0x20ae41582d8947f 0x290612183c10b39 0x290e275842b09d9 0x25aa522c2fd05d1)) (q (w 0xcfc224496b898a 0x292629385a6948f 0x6a525c07302ad 0x131c443401b8386) (w 0x221e2618a228387 0x22ba411c6211045 0x3dc47948af857a 0x240e19d890291e7)))) (q (q (q (w 0x25ea4c8c4c71321 0x188c499497b8986 0x28662628a189267 0x20d2431c62110c5) (w 0x131444248358c42 0x12ce31284b2910b 0x237a4f1c4a313c5 0x188c38948df864a)) (q (w 0x18c631880008e27 0x2319c6330001 0x18b4000462b8c56 0x631780008c5b) (w 0x60a317c65d0305 0x19840c1465d8cbe 0xc8e35083228307 0x185232fc7350c29))) (q (q (w 0x1c5432546158e62 0x1936368864c8c97 0x1aa2323c69d0c8d 0x1c6c33246618e36) (w 0x19ae38d866a8ccb 0x18aa336c71d0cd9 0x1c7432e462b8e3a 0xc8e38e83228cbb)) (q (w 0x1a8a316c70d0c59 0x1bcc000469d8e1a 0x18c636386308003 0x18ca350c6c70d49) (w 0x71442e46338d36 0x1a8e213895e8d37 0x289a2d1c3930b45 0x130c4ba46a5897e)))))) (q (q (q (q (q (w 0x1b1e0af89dc8d53 0x16b2368c4bf0e65 0x162410b81850a6e 0x20fa386c98b0de7) (w 0x147444147158c82 0x15c0fe471b8a36 0x1406589ae8e3b 0x1cce424859a8e63)) (q (w 0xdf239ac57b1315 0xef41db885d80aa 0x16b410b858892bf 0x1bac30a49758b4e) (w 0x183410d858693bb 0x289e18683209447 0x13aa207c0cb081d 0x129c1f68a4d82ea))) (q (q (w 0x29460368156949f 0x1cca529c2ff0c1d 0xd1422947338ac2 0x214431e815494ab) (w 0x29662af872294af 0x62a52dc4d90c31 0x297e1628a5d8596 0x162a530c5610e45)) (q (w 0x3942284a638422 0x299e010800894cb 0x2262534c6a10dc5 0x226622e80ed02ca) (w 0x27aa535c571147d 0x16f42798823121a 0x10fc0368856921b 0x29b632d8a4a90af)))) (q (q (q (w 0x220a537c16513a5 0x1b622b5c56d0ad6 0xbec190456d89e6 0x21242cb4a7184ba) (w 0x29d607688fc94e7 0x28c2511ca230c11 0x10042264a778a4e 0x1cc6068873094f3)) (q (w 0xc82151c2a30c1d 0x3040714a7b8486 0x29f60a580c1828e 0x1ca253fc38b0aa9) (w 0x18cc3564729878e 0x12ac256832a9503 0x1bc631a86f08957 0x1042541c5610bf1))) (q (q (w 0x2a1622884490196 0xc82543c5f10c31 0xd642d34a8984ce 0xd8c2d44a8b86ba) (w 0x1b1424f4a8d8b56 0x2fc204449f8d3a 0x62a362c5b50b66 0x3fc52a4a8f8612)) (q (w 0x13f4196845094ab 0xe1c1c0853e9523 0x2a0e2de8a829527 0x2a56288835d0a15) (w 0xbb417582990511 0xd841b3886c952f 0x7dc09882ea9533 0x2a761f884ea9537))))) (q (q (q (q (w 0x15744d581ed0b15 0x2a7423684e8953f 0xd645424aa18986 0xcf45424aa3864e) (w 0x14a44ba433d864e 0x39453c4aa5864a 0x28fc29484f694f3 0x21b62f6857110da)) (q (w 0x15542ae839714c5 0x2a9e41784d294c7 0x142c28480290359 0xadc14b828a9553) (w 0x11e4237832a8517 0x2ab6218899c9557 0x2002557c5271466 0x169a400c42b0722))) (q (q (w 0x4340ac4ab18ae6 0xc1c3074ab38136 0xc0c3064ab58aee 0x3341444ab78b9a) (w 0x2aee1738ab985d6 0x2af619383631339 0x2afe317866b03bd 0x2b0639787050b65)) (q (w 0x17ac561c5130a01 0x2b1e0908a56958b 0x1752564c5ed0c31 0x2ac229ac535030e) (w 0x28bc5544ab187e2 0x2b3607581549597 0x1422567c57d0c15 0xd6c5104ad1867e)))) (q (q (q (w 0xdd41954ad3876e 0x2b5e27984fc95ab 0x21042284ad9865a 0x172c4d348418682) (w 0x2141df4adb864e 0x16e414985c895bb 0x97c2d542938b66 0xb0456545c98aea)) (q (w 0x2b2e06482e88583 0x2a1256fc6cf0b35 0xeea570c3270672 0xc8c3554ae380a6) (w 0xc3c185818a8647 0x2b9e19384ae95cb 0x64e28e819309fd 0x562574c12102ad))) (q (q (w 0xdbc1dd4aeb81ea 0x2bbe19684fc95db 0x2612578c0210359 0x96c4474af38716) (w 0x2bde17f832115eb 0xeda57cc38d0b4d 0xf6c4a14afb86ea 0xf8429789749287)) (q (w 0xf844c44afd8656 0x28de1928a369313 0xcfc0e1885d0779 0x2bfe19c895e90bb) (w 0x25d2379c38d0de5 0x1bcc4c54af995f2 0x2c0629589e88de7 0x9ea4cdc38b1335)))))))) (q (q (q (q (q (q (q (w 0x149c160467f8cfe 0x2c0e12d886e8583 0x1b3e2cb86cf09a9 0x291a582c9bd1401) (w 0xcfc26384510196 0x33c0638a00960f 0x14241b388289613 0xca42bd89609617)) (q (w 0x2c362be818a92c3 0x161a587c1bf0359 0x10442254b118652 0x2c561ad895e9627) (w 0xc941ad8a9912bd 0x120e241888a9533 0x278258bc4ed09d6 0xe5c2d34b1981d6))) (q (q (w 0xf644ca4b1b8656 0x2c7e10b860a963b 0x12ca590c2a10c15 0x15aa56fc3d715be) (w 0x1a22e2c5c70b8a 0x32c0044b23871e 0x7cc1764b25804a 0x2ca612a823e964f)) (q (w 0x21122ffc2f50bfd 0x26441a084510846 0x147c290856a9657 0x2cb62de87a08ad7) (w 0x2cbe094812b0c65 0x2cc625384a30655 0xbb240ac3751029 0x183a599c2eb0532)))) (q (q (q (w 0x8d45874b358942 0x21c11f4b0f8042 0x2ce6126823c966f 0x90259dc08d077d) (w 0x183259ec95d0366 0xa41204b3f8532 0x8fc49d82409683 0x238607688e09277)) (q (w 0x2ac623f8ab11329 0x18625a1c1a30a15 0x103a5a2c5ab0a9a 0xe341bd440f8846) (w 0xe925a3c55d0aae 0xc9c24648cb9196 0xf9c27544898912 0x289e12d8a26891b))) (q (q (w 0x5125a4c15f0ed5 0xc345474b4b825e 0x2d2e06d8b4a951f 0x2c40e7836b13fd) (w 0xdae0e281b2839f 0x62a5a6c1a30475 0xb9a5a7c2fb05f2 0x2425a8c2eb019a)) (q (w 0x1c002824904b6 0x2d5621385d296a7 0x25ca5abc4f90a21 0x1a3e17a890f0d1e) (w 0x2d661a080890779 0x17aa5adc4b70c31 0x14d44d34aad955a 0x247c2cb4535933a))))) (q (q (q (q (w 0x2d7614d8288923f 0x11425afc55f0b35 0x140a5b0c449164a 0x23d231dc2ad0c76) (w 0x19ca5b1c185049a 0xfea339c97f03b2 0x244c1de4b658712 0x210e42183bc9227)) (q (w 0x6b25b3c1f1152d 0x2da62848511038a 0xaa25b5c3e90e89 0x1a4416d4b6d84ee) (w 0x2dbe0ec87e285b7 0xd044c8842308a1 0x2dbe5b787aa96e3 0xb5a461c8c305b1))) (q (q (w 0xcfc28846918d22 0x2dd619f8b6896e7 0x2b224d6c9ad0515 0x13cc2d94b77896e) (w 0x2dee123873e96f3 0xcca5bec4f70ab1 0xe441ff43238646 0x2e0633e822896ff)) (q (w 0xcfc4c088431401 0xd9c1ae84509087 0x2e160cb84f49707 0x114c226802312ed) (w 0x2e1e10d858a92ef 0x1442348c691045d 0x17725c4c0210046 0x123c2264b8b8b7a)))) (q (q (q (w 0x2e3e0e685ac971b 0xef25c8c1970fc1 0xd761f0897506ba 0x27d21f0c5270a15) (w 0xbc416b49758782 0x128c44a426d84da 0x183a5c9c4ed13eb 0x2c7458b4b958b02)) (q (w 0x2e6613c892e972f 0x62a5cdc18d132d 0x199c0ce4b9d843e 0x17b44634b9f8c56) (w 0x2e8e27985b49743 0x2e962ab838d0ab9 0x2e9e03f80710e81 0x16725d4c32f074d))) (q (q (w 0xf1c3674bab8796 0x1fc47e46cf8c4a 0x2e465c88798975b 0x18941e388cb09a9) (w 0x2ebe07a843c9197 0x1dba5d8c1670eb9 0x1dea5d9c7a5024e 0x13425dac7b1024e)) (q (w 0x3d44f04bb78936 0x2eee1e383a49773 0x2e942ab8b8705d5 0x259e4b3865e970f) (w 0x77c5dec6310ce1 0x294e2f78a52977f 0x8f411d805114cd 0x2f0614482e894cf)))))) (q (q (q (q (q (w 0x299a5e1c28905c9 0x174a5e2c2eb16a2 0x183c5e3c60b0862 0x2f2e0f2818a9793) (w 0xb9a1a3ca95068d 0x70411d4bcd853a 0x2f1c55a4bcf838e 0x2f1e18385770bda)) (q (w 0x174a5e8c3071575 0xcc08f493d927a 0x9040f4893a8067 0x2f562be8b6297a7) (w 0x2f5e0f286fd05d5 0x11441a483270821 0x2f3614b8bcc97b3 0x1f0249ec93d0ba1))) (q (q (w 0x23d25edc3c907ae 0x26f45ec4bdd8aea 0x1df42348752937b 0x1f74234875c97b3) (w 0x2e0e5c1853697bf 0x142a5f0c3f10b59 0x15c42d44be389f2 0x2f9e0e081b297cb)) (q (w 0x52a5f4c33d0655 0x2fae25384eb072a 0xcaa5a3c5f1168d 0x10445c64bed8816) (w 0x2f025c6c3250652 0x126c3ef4bc1924e 0x16f43a84bef8ee6 0x13a44e284b497e3)))) (q (q (q (w 0xb940648bc297e7 0x2fde279879a97eb 0x2a4057839500d5 0x2fee1cb858697f3) (w 0x2f34306860b03e6 0xa041724bfd8542 0x924127818b05f2 0x70411f4bff8466)) (q (w 0x300e1cc80689803 0x13b25a3c1f3168d 0x13e42864c0588aa 0x30265e7818a980f) (w 0x12d2605c2fb05f2 0x1f52606c325064e 0x30344e54c0f97de 0x2fee5fd860c981b))) (q (q (w 0x11542744c118c16 0xbfc1904c138922 0xbe42f78bfc982b 0x113450a810097fb) (w 0x2e240d4823e982f 0x6860d08b369833 0xcaa59bc5f117c5 0x8fa5f1c3ed07e6)) (q (w 0x12ba60dc01f004a 0x10c425583911116 0x185c307886b183b 0x8ea60fc20d0422) (w 0x134a610c211042e 0x14c0ff4c23878e 0x6145e78c25847e 0x1662613c1c70382))))) (q (q (q (q (w 0xfc45524c298a2a 0xa8c4a94aa5864e 0x307430742a38ae2 0x149c2d449538c16) (w 0x214435a83a4983b 0x184430b8a2a9857 0x28e2515c88b0c1a 0x141a44a398986)) (q (w 0x29ca616c411150a 0x14e2539c61d0ac2 0x17a40e68c2f86ce 0x30ce0ec85409863) (w 0x8b261ac52d0a15 0x22c1dd487790ee 0x257a61bc4c507ce 0x185c510834b0716))) (q (q (w 0x1fa431187fc9443 0xc5430848d391a6 0x20ec30a4c398956 0x11743ab483b89e6) (w 0x11743aa4c3b8f66 0xa45b04c3d8f42 0xd8c29c4c3f8006 0x116422e875e9883)) (q (w 0x1d9c22d87e69887 0x11a43ad4c459886 0xca41fe4c478f92 0x311c3e84c49864e) (w 0x14c11d4c45988a 0x313621384109897 0x8fa627c5870c21 0x27cc43a4c4b9896)))) (q (q (q (w 0xfdc5d34c51864a 0x71411f4c5387ca 0xc941ae4c558392 0xc941be880286bb) (w 0x3166298872a98af 0x62a566c15f1599 0xcbc3eb4c5b858a 0xd7c01c4c5d887e)) (q (w 0x318612e818a98bf 0x13c0354c6384c6 0x96c130818a98cb 0x13ac236889498cf) (w 0x31ae4c784ec98d3 0x1d52636c07f0f25 0xf1c4fc4c6f81da 0x31c621b88e293f3))) (q (q (w 0x103a2d1c2170b45 0x33c4d2440f8886 0x2c8e0278b2298e7 0x260255bc5ef156d) (w 0x310c6234981898e 0x291e2638a469887 0x2ad254dc5f11535 0x18744bf4ab58bda)) (q (w 0x2626263898892ff 0x2d625a5c3011695 0x131c5b84b59898e 0x246630d891896e3) (w 0x2eba4b9c61d12e5 0x17b41514baf897e 0x292e2608a4a8547 0x2102551c3611545))))))) (q (q (q (q (q (q (w 0x131c5704841898e 0x2a661b08a9895c3 0x1b3a575c4bf15d5 0x185c4e046cf8972) (w 0x308e3128c229383 0x237a5e3c189178d 0x131c42e48df8652 0x1a3e30e868e90bb)) (q (w 0x210a54fc5f1153d 0x6245fe4843898e 0x2f760c28bdc97fb 0x2892623c18518b1) (w 0x186c4eb4a258c42 0x1ca6312872893af 0x2b7a44cc4bf1131 0x12fc4704adf8c4a))) (q (q (w 0x40c002810491c3 0x41631286fe8207 0x2eea23cc47915c1 0x12e461146ff8972) (w 0x237e26288de9777 0x232a541c6211505 0x1c5b348cb8972 0x1ca625c872896cf)) (q (w 0x2caa436c32510d9 0x18743394b2b898e 0x308e10885868ce7 0x31663f481630efd) (w 0xdaa63ac4f309fd 0x62a63bc0290a0e 0x31ee2d58c798436 0x8ec625821103fd)))) (q (q (q (w 0x31fe15c818a98fb 0xc942c44c818576 0x321619785009907 0x1b4643c18d047d) (w 0x322e2a9823c9913 0x23d2646c3af0a21 0x14da647c1a7033e 0x20e456b4c839906)) (q (w 0x32462a884f895af 0x2a562858a950a71 0x324e3f885150ff9 0xca421283fd09cd) (w 0x16c0fc4c95864e 0x7e264bc5570aaa 0x17cc30c4c998416 0x1d1c1e587ba9937))) (q (q (w 0x327e17a8918993b 0x32862ab8ba50b15 0x1442651c2b91159 0x1bec5af4347868e) (w 0x2b7e2b08ade96bf 0x24a652c5bd0fa5 0x109c2264ca7875e 0x32ae00281329953)) (q (w 0x32b61f483e50301 0x2aa657c39b00d5 0x1c741744cb18116 0x23fe17c818911fe) (w 0x2f22659c57114a5 0x15f43074cb58bde 0x15f449e8ace996f 0x32ee10882e69973))))) (q (q (q (q (w 0x87a65ec4a7131d 0x9f40c54cbf80ce 0x175621385d49983 0x2afa661c5bd0ff5) (w 0x30f43ca4abf840e 0x14d62188534987b 0x2f12662c5150bb9 0x18ca663c5f103e6)) (q (w 0x18d2091c1250246 0xb92664c6a70b86 0x182a665c2fd025e 0x17c42ab4ccd8bde) (w 0x334649e8ccc999f 0x1a8e3518c730c19 0x1134229835b1309 0x2fee5fd8ccc930b))) (q (q (w 0x2fea639cbcd1575 0x2c442e94bfb8bde 0x2c465fd85ef19a2 0x33565fd8cd38542) (w 0x335e588821719a1 0x336665082170aad 0x2462641cc830e55 0x2d3266dc61b0e42)) (q (w 0x337e0f98cdd849e 0x24e622e80ef1271 0x1ee2604cbcd1811 0x65c3c94ce1898e) (w 0x49c3b94ce38f7a 0x31ba673c15719cb 0x17bc1734c6f81ea 0x33ae33e885899d3)))) (q (q (q (w 0x1f5a676c30f0315 0x185c3044cef89e6 0x14bc2f4888b09d2 0xc6418d85a90bca) (w 0x14bc2f48a2a99e3 0x137c2d34cf38bca 0x13a267ac5eb0c22 0x18042d48cf7863e)) (q (w 0x296c2d346018c2e 0x33d42f386010c1e 0x13ba300ccf119e6 0x181c1f88be1063e) (w 0x15ec4ca85eb0b96 0xc6c27745cb8c02 0x14bc2cf8a2b1116 0x15ec4ca85cb0bca))) (q (q (w 0xb1458645cb8c02 0x259415446018596 0x9dc27981971866 0x259617f8ce88c0f) (w 0x14941c1841b14d1 0x16e42da8351037a 0x8a427f85030a8a 0x224c27981d90c0e)) (q (w 0x1c0c34486eb1072 0x65c13b82a90d0a 0x28ae17f8ccc8d0b 0x60252dc5271551) (w 0x6cc61c823f0142 0x6cc6254a69800a 0x3ac1554c398012 0x116c43984ce99d3)))))) (q (q (q (q (q (w 0x3bc49f87d50d16 0x1d743cb84bb0f8e 0x30e41958425142a 0xe4424883c1151a) (w 0x57453487a90b56 0x184430b87830642 0x149c2f48acf1456 0x16a454685ab0bca)) (q (w 0x172c16582cd057e 0x180452f830f04ba 0x12ec5dc8796899f 0x28ae2f285a88b97) (w 0x297c12e830f199a 0x80465f4a698c02 0x3d4075875a8403 0x974515860a9773))) (q (q (w 0x28ae3008a5f061e 0x1f643d486850fad 0x268a61cc58d0f2e 0x7643ce49a3832e) (w 0x149c61c4cbf8f22 0x29a451585ed0b52 0x297c12e82bf0bae 0x62a267c4cf0c02)) (q (w 0x16a4308825d0542 0x188c553460193d2 0x1e8434287ee9457 0x62c15c8aa914d3) (w 0x13e42c687b30fea 0x30cc46b89dc9873 0x277627984bb0c0e 0x1ea43eb86070f2d)))) (q (q (q (w 0xae45548cf18fb2 0x33ce3c184f90316 0x52c0a2804b00d1 0x33e614f818a99eb) (w 0x157c0e3825719e5 0x33f6311883099f7 0x1eac3f189dd0fc1 0x1d5c303875493bb)) (q (w 0x1a143d04cff8ec6 0x33fc23487b30fea 0x29a43fa4cff901e 0x277467f8cfd0f66) (w 0xb2415d81c10a16 0x13e42c6878319e6 0x20c24eec4bb02ba 0x1f7431184bb02ba))) (q (q (w 0x1d544298b6c94d3 0x1f7431184690eae 0x214e0c684bb14d2 0x8f2534c617187d) (w 0x30fe001802103fe 0x62c16188530fa9 0x27746408c2718fa 0x13041d348538abe)) (q (w 0x1d143dc807313bb 0x1ea45b6879699e7 0xcb467986b70d1a 0x13e42858509031a) (w 0x6bc61f81b299e7 0x3b43d341af8382 0x3b43ca4c3f8eae 0x1d823cacbb90eaa))))) (q (q (q (q (w 0x1e0a5dcc19701d6 0x33cc0d78c7d19e2 0xfdc1f283c10abe 0xc841e088531902) (w 0x18042be8cfb0b5a 0x6be2f785ed099e 0x180618c86050b51 0x18160b281670e8d)) (q (w 0x12ec3ea8a2b0fb9 0x11a431184cc90a7 0x16a412e8c8099e3 0x33ce30081af0c06) (w 0x1d8467dc19716d9 0x21cc67887570eaa 0x188c32f88510d1a 0x132c25d87831872))) (q (q (w 0x8a43438b6c9873 0x1f8c3f081d9032e 0x23343c287990f56 0x2aa40c582c31872) (w 0x95c12e83c119e6 0x27a42d485a70486 0x18040d784910c06 0x17b427c85ef099e)) (q (w 0x180631c8b6c835f 0x197a343cb810cbd 0x188c038878599d6 0x1f643d487450fba) (w 0x27a63c184cb0976 0x18525c0c3e90b59 0x3d41564c398c3a 0x33c60938acc99d7)))) (q (q (q (w 0x222c5c39b0b15 0x1fc3dd4cf381f2 0x340603b863099ff 0x2e7602980491739) (w 0xc82681c4a713e5 0x341e0bf8d0584aa 0x342617382b10475 0x122a064c0c90899)) (q (w 0x96c190442d885a 0x18741e587329a17 0x343e0d38c209a1b 0x1a82688c07102ad) (w 0x16f42fd4d138926 0x345e2de8a249a2b 0x62a68cc1d10a85 0x1a9a68dc24b04a2))) (q (q (w 0x281a68ec4970926 0x125c6894a0788ca 0x347e2b08d149a27 0x8a411580110339) (w 0x348614082e88453 0x31562858c551529 0x8a631786650451 0x8f2332c06d15d9)) (q (w 0x4844124aed83ea 0x348e3758540904b 0xcda692c08d0479 0x289219bc6330d5a) (w 0x68c61a46ad994a 0x3074108872a986b 0x15846918c389a4f 0x94c126818a9a53))))))))) (q (q (q (q (q (q (q (q (w 0x13141f384ec9a57 0x13a42518be29a5b 0x34be52789f309da 0x62a698c3c9154d) (w 0xc344594d33861a 0x34de16183211a6b 0xa7c67a4d3982de 0x34f60c6823a9a77)) (q (w 0x22b269fc3e513e1 0x34e669c8d418586 0x189a6a1c18d0471 0xf644f94d4581e6) (w 0x352614b818a9a8f 0x14426a5c52b17c9 0x5026a6c23f076a 0x841b54d4f842a))) (q (q (w 0x14be2978be09aa3 0x11fe54e847f09d1 0x354e25d8c451059 0x2f8a6aac42f0295) (w 0x355e27484eb0902 0x2762415c2771055 0x2dfc1dd4d59988a 0x17b42d148039006)) (q (w 0x2dfe275860d0c22 0x2f960e68be5184d 0x2312613c3d7154d 0x14926adc65310f6) (w 0x149627f850306a2 0x16ac48083970655 0x73e0e785ae9203 0x28425c0c2671701)))) (q (q (q (w 0xaba13ac12904ea 0x24b26aec22f02a2 0xbcc6ae8195031e 0x9d450882d70256) (w 0x18fc346867d04da 0x3c46a2426d8cbe 0x6540c7892a84eb 0x21c2179c1d303ae)) (q (w 0x7644b34871898a 0x259e12285c49257 0x13ac27684a71329 0x13d42e085b49a8b) (w 0x34026afc6d50306 0x15c42d54d0180f6 0x357e3188d5e9ac3 0x1232526c3f71499))) (q (q (w 0x10ac4804d6382fe 0x359622a84e69203 0x13a26b3c3e50b59 0x179c2744d699116) (w 0x8a60ec82289ad7 0x35b610582170ab5 0x34a2371cd130dc5 0xec411f4d6f89e6)) (q (w 0x35ce14e860a9ae3 0x8ea5f2c25317c9 0xa846b94d75991e 0x16ac54689529ae7) (w 0x35e624889d89aef 0x15ba6bdc4ab095d 0xfd42d646f18de2 0xdbc1dc43f58a52))))) (q (q (q (q (w 0x212e28a884a9afb 0x14926bfc5771791 0x144c56c45258dca 0x199633285428dcb) (w 0x222a56cc99509d1 0x5ec6ab4d8187e6 0x128c1f88d449aaf 0x76416d88589b07)) (q (w 0x3616685818a85b7 0x1e5a6c3c5bd0efd 0xf244184d898552 0x363657587969b17) (w 0x1f726c7c08f0011 0x209c26a4d9188b2 0x18b4327812c904f 0x56442a822e825b))) (q (q (w 0x215610882ea8c9f 0x303c2684d938436 0x8fc3c14d95905e 0x1b40c682251b2f) (w 0x1c43a242258486 0x366e53387829b33 0x134426a83d51a39 0x3d444e86a49b3b)) (q (w 0x368607a87969b3f 0x1e0a6d1c3d70ff5 0x126c3b94bd797ae 0x86c1098c1c9b4b) (w 0x27464e88aea9b4f 0x9026d4c07311f9 0x1c447e4dab811e 0x36be30f87de9b5b)))) (q (q (q (w 0x1f746cc845913a1 0x36c6038873893a3 0x1e5c60788d313a1 0x11644ec4db38f06) (w 0x36d6469815d0fba 0x36de166816f181e 0x23f26dcc49b1455 0xf1c3a64dbb9b32)) (q (w 0x1f525edcbdb0e82 0x185c45d4dbd9b6e 0x14b6296850e9177 0x1f926dfcbad0f85) (w 0xf243dc4dc18c3a 0x70447b4dc389aa 0x14c413285ac91ef 0x92c11e426587d2))) (q (q (w 0x1fc0ac453183ca 0x127a6e3c0ed1b8b 0x48c3534dc98832 0x26ae56a89aa9b97) (w 0x1d3256ac6a50f2d 0x65c4504dcd80e2 0x373e26387c69143 0x3336666829b19a1)) (q (w 0x32ee30b83071975 0x185c0c482111571 0x1c0fe8b509573 0xb9c45d81fc9ba3) (w 0xc1c55c4dd38c2e 0x375e1e388309bab 0x215630b830710a9 0x32da6eccbdb1061)))))) (q (q (q (q (q (w 0x33426edc617060e 0x624183885590aa 0x256c4ec4ddd8c2e 0xa224adc617105a) (w 0x21540c54ddf93ee 0x11644ad48558c2e 0x378e30b8aba9bc3 0xfea6c9c6171b25)) (q (w 0x29642d543918722 0x7b46f14a598782 0x16ac1f784ae9bcb 0x126424a86a6895f) (w 0x376c21884ae892b 0x97c30b8acf0afa 0x12be0938a5684bf 0x21de0cb88771751))) (q (q (w 0x2b3e5d68bb314ad 0x156c6b08a8d16c9 0x1f1a2adc6170ae2 0x32ec0c54da19b42) (w 0x32ec55c818a9977 0x32ae0018caa9977 0x2d965468b650b55 0x4d600180050269)) (q (w 0xc5430b84ad1729 0x3741898144862b 0xc4e4a087f481bb 0x8ba256c6411249) (w 0x82c0c5489f913e 0x15ae2b5859c924b 0x3332494c929055d 0x65c64249418c2e)))) (q (q (q (w 0x84455c82e6990b 0x2ae630b85a90e56 0x33362158433023d 0x1f026f3c5131715) (w 0x1caa6f4c7bf0ac2 0x325a6f5c5a90436 0x325e30b8557041a 0x183c54684311af5)) (q (w 0x230a6bdc6170c16 0x86c2ab48c384ee 0xb9c13582ae9bdb 0x100e201869e9bdf) (w 0x16a249bc9370459 0x7244924df18436 0x2f2610b8bc89be7 0x31d26fac1630ed9))) (q (q (w 0x339c3d44df7832e 0x37ee31287da9bf3 0x188c3ee4dfd899e 0x1ea26fecdfd1bff) (w 0x1f5c3cb819716da 0x3342700c72f0c72 0x32ee30b82ff1976 0x62c668c30f1971)) (q (w 0x32ec70088d51c07 0x185c16682c90586 0x2e641174cbb8f06 0x17f403f85b505ee) (w 0x1dcc5f7851d0b7a 0x1c7c19887dd0fbe 0x19f439787050c82 0x65c41d84f30cbe))))) (q (q (q (q (w 0x378c1058dd28663 0x2e6617e816f0642 0xcc467080f50f6d 0xab427f826b1732) (w 0x1b6c31c81970552 0x38043ec84f30e5e 0x1e0c65d82cd0586 0x145455c879e8663)) (q (w 0x378c2ee820b0a26 0x223c3d188af0b7a 0xb0c65d83310f42 0x1c3c1668e0105a2) (w 0xcc63eb87830c82 0xba4457c2fb0315 0xcc43ea4ab98c2e 0x2e666d787d48663))) (q (q (w 0x62a198ccbb0662 0x2db40c68a951972 0xb3416482c305de 0x185c3d482771256) (w 0x18e43ec833109f2 0x55a495c7830e5e 0x24ac3cb4cbb824e 0xc840b787729257)) (q (w 0x1fc09388590486 0x9dc16b8a1105de 0x282443d878303b2 0x21ee3d4865f0cfa) (w 0x764700c27704d9 0x1f6443d87a50f8a 0x21ee3cb87831256 0xb0c4478cb919ad)))) (q (q (q (w 0xbfc30b8321059a 0x25046ea888e9257 0x2ba417f861705d2 0x2e9c32f83e3059a) (w 0x1e0c495815d02f2 0x24946f1492b90f6 0x250619082c90586 0x1f72574c2fd02de)) (q (w 0x2fbc0c58cdb0596 0xbbc17c82fb0fbe 0x1d1265ccae91282 0x5740bc8bef1a62) (w 0x1f0a65ccae91972 0x116417c82fb14ba 0x58c6de89d91282 0x1f143b787b70936))) (q (q (w 0x24ac5748cb919c2 0x1fd243dc7d510f6 0x24ae3fb87f3099e 0x1fea4a0cdfd10f5) (w 0x187c31288d30582 0x21ec19884f91282 0x116441642c18faa 0x1fc0b18ce68663)) (q (w 0x21ee3d487b90ee6 0x2ba632f894187c6 0x1fac3f98cc50fe9 0x1ec466287b29973) (w 0x20240c54d318f5a 0xb0c6fecae51bab 0x5a439c4e058592 0xc2c6084e0782c6))))))) (q (q (q (q (q (q (w 0x5e41904e098312 0x189430f87fa9c17 0x1ec40ec87f29c1b 0x384612d818a9c1f) (w 0x384e0c3818904d1 0x1e92160c2bd0581 0x1fc5d94e1580fe 0x38660b488fc9c2f)) (q (w 0x1ec2348c1d90d21 0x91c3a04b7b96f6 0x196c6734e1b8f82 0x1e4c5d9882a9c3b) (w 0x58c4fd4e1f8f4a 0x15d45b289049c43 0x2a3460f4b658c2e 0xc7c0c5855b1ac2))) (q (q (w 0xb242b88e0502f2 0xb0c69a455b8586 0x30ae03f8c2a983f 0x24141e0836f1c3e) (w 0x185c69b89230b92 0x5e4133832105de 0x2d9469b83168b93 0x339a5b2c2c30642)) (q (w 0x21e64698c0f10f2 0x1db43da8db90f65 0x15d42d583c110f2 0x5bc0ae8ba7111e) (w 0xb3446985c916ca 0x318c160855b0f06 0x1c3c6f345c98586 0x9742ba86410b52)))) (q (q (q (w 0x17243f487e70316 0xb34160855b11a6 0xfe22adc2c30592 0x2b40548389006a) (w 0x310428784f6806b 0x8400c80230162 0x325c01a8055012a 0x62c10d8219120a)) (q (w 0xb0430b81790642 0xb342ad82c30592 0x33b46bf818a806b 0xb0c16482c10c2e) (w 0x36e43b745c9859a 0x381c61587c30f8a 0x29b243cc8d517b6 0x1dd43a3812702c2))) (q (q (w 0xdbc43c87bb0f56 0x185c0c5830d120a 0x2ba243cc8d50f06 0x49c5364b6591aa) (w 0x1eec3d587750e8e 0xc840ae816f16ca 0xb0401a85c910f2 0x235416182c90f06)) (q (w 0x16d201ac2cd0ab6 0x166c2ce851f0b8a 0x1f0c3e2818f05e6 0xe943d287930f82) (w 0x1acc382822b045a 0x1854397867d0df6 0xbce12187830cbe 0x17163c18ba717b6))))) (q (q (q (q (w 0x17143f28c9d05e5 0xdbc5d388d50b92 0x82c2ab84f11ada 0xb0c7088269042e) (w 0xb242ad8783059a 0xd61608617006a 0xb241618a710315 0xc822adc17905e7)) (q (w 0x37922e2c2fd02de 0xb24161818b05f6 0x21e612e886e8b93 0xd601a85c90581) (w 0x1ce2160c1610ee9 0x2ed4123873f024e 0x144c0c6850e8b93 0xd615e803496cb))) (q (q (w 0x5e41f489b118f5 0x34cc7038db29857 0x30ac3e382cd0586 0x1f5401a84c715ca) (w 0xf5c3a24c7b8632 0x1c7c4b94c97954e 0x1f6c32087d90fbe 0xbbc7068a8f181e)) (q (w 0x31ee63d87d515ca 0x15f46bd83db0b55 0x27a269bc2c30316 0x31ec69b82670486) (w 0x27a63ea8035099e 0x34de161816f1ba9 0x1f1c19082cd1b69 0x368447e4d6d898e)))) (q (q (q (w 0x35ee70384c71b32 0x35b41338daf9b5e 0x1f5469b8db3981e 0x31ec01a878313d2) (w 0x16ec19887dc93d3 0x23540c582170c16 0xb0c0b78321059a 0x1f72198c7c70c2e)) (q (w 0xc84166815d1bc2 0x381c2488c969b6b 0xc7c0c5825b111a 0x185c3ed8db50586) (w 0x1f1c1988dfb1b73 0x31ec01a8331898e 0x1f626eac7d513d2 0x1c46f0c7a910b2))) (q (q (w 0x19f40c5825b0e8a 0x5bc19082430cbe 0x35ea6f2ce0d0586 0x37946078d6d1606) (w 0x18747004b039c1a 0x1eac3f287e903b2 0x375458187e30f32 0xd43c18c7b13d2)) (q (w 0x250c43c8d6093d3 0x2b94307860b0862 0x34ca43cc6170ae2 0x99c6154b038586) (w 0x1e0c5818dae9857 0xd44f488791856 0x30ae69b8b038faa 0x27a443c8db30f05)))))) (q (q (q (q (q (w 0x1f546158b03006a 0x1d140b489d090f3 0x2b9419849d18f2e 0xcc63ea803510f2) (w 0x1d146d08d991c31 0x23543ea818b04b6 0x5bc6998321059a 0xd426387830586)) (q (w 0x368471049e990f2 0x214431e87a90ee6 0x27a443c84c71c1a 0xcc63ea80350662) (w 0x381a179c16f05e5 0x12446da89d904ce 0xa6c3ee860d08b2 0x36d412e8c631ba6))) (q (q (w 0xbcc26782ff0c2e 0x32cc24889d085e7 0x133c3c182f30ab6 0x1f1c2678dff0662) (w 0xbce3ea8035098e 0x1f3c3a18169184d 0x223424884c713a2 0x171446a888f04b6)) (q (w 0x156e30b816f059a 0x131c17f8db90f8d 0x1e0c2ad82cd11aa 0xbce1798331006a) (w 0x1f522adc9211425 0x318c19042f385e6 0xbcc5a78db70586 0xd426387c70662)))) (q (q (q (w 0x1f1c51d879690f3 0x18e410582e704d6 0x185c2e2872f111e 0xd42638331169e) (w 0x171643c82f31c1a 0x223c12d8e07192d 0x303c6db87db0642 0x38341988b4f0b8a)) (q (w 0x131c3e3887905e6 0x22bc19045c5806a 0xbec685487998ce 0x82c30e855a9243) (w 0xbec53883210fca 0x3d46de82c30316 0x17143cc87c90fd2 0x131c30b833105e6))) (q (q (w 0xd615e82c9006a 0x4ce17488bb0265 0x31fa179cdad0e85 0xcc6190825b04c2) (w 0x13441ea83851b91 0x56432886c909aa 0x3b46cc87451132 0xf540b9833087ab)) (q (w 0x1f42198c1370fba 0x17d419883d592b6 0x88401a8c450622 0xd415f875d0996) (w 0xcc626384cb0442 0x5a40b38e110e6d 0xc840e382b90ab7 0xc4419885c582ba))))) (q (q (q (q (w 0xcc62658221006a 0x1f263b984af0f51 0x1f1c3e480ed0eb9 0x22ee56388548f93) (w 0xf524adc95b0ecd 0xaec45d895b01da 0x31143e482ff0572 0x88401a82bf0996)) (q (w 0xf562658331098e 0x1f260b381630ea5 0x88401a833107aa 0x3b45d643318996) (w 0x22ee26584c887ab 0x338403f89f90fb5 0x29c412f818092b7 0x1d6423487c284bf))) (q (q (w 0x97c5ef895a93a3 0xd442a818b0242 0xae426588bb0442 0x2504369425f8576) (w 0x1f6c1e384d510ab 0x256e1e387da9283 0x62a4a0c94119c1 0x1b242688491196e)) (q (w 0x185c4a0887b0ca2 0x88401a825f17be 0xaec15c88bb0996 0xafc15c82bb19da) (w 0x132c11080350f92 0x22340b98bda84bf 0x185c26884d50922 0x27a60b98d0a9283)))) (q (q (q (w 0x16741168521173d 0x1f7438989f9848e 0x3a402287450fb6 0x5640ab83a501ce) (w 0xf8c46486fb0eba 0x1b4c36486cd0cfa 0xd44f4894117b6 0x1fc18884cb0442)) (q (w 0x1b3645d8ce10316 0x27a42be825d1295 0x1b340c58311062a 0x11a43d943158996) (w 0xaec5ef83148d9b 0xd415282b9057e 0x171412f84cb0442 0xc442658221006a))) (q (q (w 0x191c559425f84be 0xcc412f431587c6 0xcc65e4832084bf 0x17160c589e90e6d) (w 0x1ff2389c0710e7d 0x365245dc76908d2 0x1b343ab48c98996 0x250667087b68d9b)) (q (w 0x252e0c589e90e89 0x1da24a0c9411b16 0xf542e24a3b9b8e 0x250441784d50792) (w 0x132c11080350572 0x17165d388fc87ab 0x1d640c580ed13d2 0x88401a894107aa)))))))) (q (q (q (q (q (q (q (w 0x18d21eac2b90996 0x177c0158d9d0b8e 0x194440c864b0d92 0x80c03881590caa) (w 0x1f744a587c701da 0x131c3ef875d0316 0x132c110803507aa 0x21ea1eac2bf0572)) (q (w 0x134436983e31b9e 0x369451d45c797de 0x25062658221006a 0x25024a5c49b0ef9) (w 0x126c3e2465b8cb6 0x196e32d89418ede 0xd45ef83d51b29 0xf5615f84cb0442))) (q (q (w 0xf540ae855b0641 0x132c11080350572 0x156e038815887ab 0x27a63a284b30fb5) (w 0x1ff21eac2bb07a9 0x3b42ad494b9296 0x274c03887368ab7 0x34443a14a3b82ae)) (q (w 0x27a641789e89567 0x2f7c2e3865b09a1 0x20bc2658221006a 0x16aa2e3c18b061a) (w 0xc346ca465b995a 0x131c62284cb0316 0x132c11080350b8e 0xf5415c82bf115e)))) (q (q (q (w 0x171c54787c88b8f 0xf542658221006a 0x171e48c87de87ab 0x27464e883c71021) (w 0x2b1e26584d109a6 0x1cda581cc0f1ab1 0xf525cfc16902ce 0x37a43e243d58576)) (q (w 0x1ee45d383a49793 0x1f4465285fc984f 0x97c1ea45fd8fa6 0x6de0db819c84bf) (w 0x5040a3843301c5 0x23f435f8856828f 0xf5641883c10e5e 0x13541aa86e30a45))) (q (q (w 0x192c36485db0056 0x56432a86511032 0x2a22015c16700e2 0x59c1ea443382e6) (w 0x3b45d687b901da 0x91c56f43d582ce 0x1b8e3a287d90fb6 0xf5622d825f07a9)) (q (w 0x55242bc18919a1 0x19ca56fc1591c2e 0x19ce03883d7048e 0x132c6078855158d) (w 0x319e12387da9857 0x2f7c6e14c7b8e8a 0xc7c6a74c978e8a 0x111c2884cb3861a))))) (q (q (q (q (w 0x31ec1164cb7856a 0x2e9c64b86d30cfa 0x1d143718da299a3 0x19cc3a746e389aa) (w 0x22ec23488110fea 0xe342d54ced8d9a 0xfa4133885d0386 0x34de58584509a67)) (q (w 0x18618680610291 0x1d12513c173144d 0x31ec1154d4f848e 0x19f431f82dd02a2) (w 0xda42284d5983b2 0x5621b4c03b13de 0x289c0c54d6d9b32 0x14dc433818a9af7))) (q (q (w 0x124446e833913ce 0x135426880d50782 0x194432586c9021e 0x30aa06ac0e50caa) (w 0x36ea328c18b144e 0x289c6ca486782ce 0x30ae265818b13cf 0x42415c886717be)) (q (w 0x219e15f80e502ce 0x1d0c652802b13b1 0x132c3e987d1188a 0x13ec5b981670212) (w 0x132c676402b89f2 0xde40044ced8212 0x1f340ec86869b17 0x289c42a4d958f4e)))) (q (q (q (w 0x28041e083fb09aa 0x9742ba88f50b56 0x115424783290316 0x344229844d06b6) (w 0x1f1c265828b056e 0x219c15f82b904be 0x21561ea810902ce 0x16ac10f839507f5)) (q (w 0x15d418681d1151a 0x21ec0c5822f04ba 0x2e9c369867d07c6 0x250a43dc4cb192e) (w 0xcfc50184510846 0x2dc42084d999402 0x36640d880051306 0x21ee0c6822110f6))) (q (q (w 0x141405480550ab1 0x15d410f85a90636 0x99c0c5805f03de 0xcac205845280bf) (w 0x16ac2d483ef0d36 0x17c004818b0aea 0xae40d583f506d2 0x15d40c5405f84ce)) (q (w 0x99c02f81ef91ea 0x97c3e3885510f6 0x59c1ea8867057e 0x275a02fc2b90212) (w 0x1f4c3e88369988a 0x21564df898287df 0x17e12f805f1935 0x11544648a2713d1)))))) (q (q (q (q (q (w 0x3440c583ef089a 0x132c14582b704fe 0xf5443382bf04be 0x9fe02f810902ce) (w 0x63466882b90ca1 0x4240b382bf00be 0x153c40e81c28ca3 0xcfc2288b0b0846)) (q (w 0x18643e386511402 0x219c15f825f0996 0x9fc02f810907aa 0x1f3c35687ca8ca3) (w 0x1fea356c7d1188a 0xf1c4a0481d93ae 0x252a43dc4d109aa 0x21ee268887b103a))) (q (q (w 0x1ab2464c07f1195 0x6c4002802910aa 0x132c110827f0ca2 0xf5443382bf04be) (w 0x37620d8c05f0212 0xafc02f81b119da 0x11a44a5427f82ce 0x289c4178ac710f6)) (q (w 0x59c15f82b90316 0x9fe13f805f0212 0x9fc328c33f1a6d 0x6c43e384f904be) (w 0xf5443382bf00be 0x1fd433987f884ff 0x19ce3d987fd0e9e 0x20c441683d717e1)))) (q (q (q (w 0xafc6768673103a 0x19ce02f81b102ce 0x178c6c3849b1925 0x1ab63978819105a) (w 0x21563da81d90fed 0x13444a586ad1039 0x252c34787f48d5b 0x11a44088bd9024e)) (q (w 0x20bc35686cd1176 0x19cc15c818b144e 0xafc02f81b104fe 0x17e0b381090996) (w 0x2b720d8cbad0f81 0xcf4414427f86f2 0x1a9a339c33f1616 0xf361e683d308c2))) (q (q (w 0x1fd41898d6f0ff1 0x22347c7fd0fde 0x26b2433c28b0356 0x232e398828b0052) (w 0x17a4a0c44d08a2 0x20bc64b405f8576 0xae40c589e71307 0x132c08482bf02ce)) (q (w 0xf5415a802a937f 0x97c54382bf0b1a 0xfba015c0e500be 0x2dca4f3c4cb1a66) (w 0x279c01583ef1b32 0xafc1ea8221137e 0x17c12f8a8709f2 0x20b2015c4cb0212))))) (q (q (q (q (w 0x3946df8bad12d2 0x1d3a4dfc2bf02ce 0x27641e4894b144e 0x16b24a5c7c31062) (w 0x9744a58cfd0782 0xae41f7818b1706 0x59c08484cb137e 0x97c01582bf07aa)) (q (w 0x3fc06a8d6c9297 0x97c11080e51856 0x4241ea83ef02ce 0x16b206ac5d10996) (w 0x62c06a8b8304ba 0x20c41e082b907de 0x132c01582bf1296 0xf540b3810904be))) (q (q (w 0x1fc1e388268057 0x23fa06ac7cf0f6e 0x1fc3dc427d84fa 0x21ea413c15907df) (w 0x62c4c18a27105e 0x4240b382bf0572 0x20743fc482f8056 0x13e433987c690f7)) (q (w 0x97c15f882f150e 0x20be015805f07aa 0x20dc3a68bf11045 0x289c35648ff8e9e) (w 0x214443982b90316 0x214443986e3057e 0xac417825f150e 0xae15d805f02ce)))) (q (q (q (w 0x17e15f810917bd 0x11434f402b8056 0x1b8e19f84508d5b 0x144c25684cf0fb9) (w 0x133c701482f835e 0xac15c82bb105e 0x20bc2678bde905f 0x8aa417c02b0212)) (q (w 0x19f4334822f036e 0x13541b886d30c62 0x76403f83c71192 0x1f343db80e701d2) (w 0x59c3e780d50f4e 0x1354412806081ab 0x132c5ed8181174e 0x6de58f8c1080c3))) (q (q (w 0x1134229835b091d 0x123e28a84ac86e3 0x2a52334c33f1089 0x13e415f82bb056a) (w 0xac12f86190bda 0xc2c62746d3905e 0x30c428447b78312 0x289c57448c98882)) (q (w 0x85c19080611297 0x10940c5830f0c22 0x18643384110852 0xcac2c08d790c21) (w 0x62c18780610816 0xae4464833d16aa 0xaec56484f9057e 0x20940a4406184be))))))) (q (q (q (q (q (q (w 0x2f6c0c08ba709aa 0x87410b83211296 0x2554217842b0c22 0xc3c030844d06e2) (w 0xae412f84cb0316 0xa9406a82bb057e 0x20bc1ea81670212 0x97c0158ac909f6)) (q (w 0x164c25640618da6 0x1f3c3e88d951062 0xaec54a8651031a 0x59c3698061057e) (w 0xac56484f907aa 0x17e02f882f04be 0x1862f6830f1afd 0x295c47e807b165d))) (q (q (w 0xa4c200844d01ca 0xe0c35086a70e16 0x258c3818c330a8a 0xc4c3fa8a0909e6) (w 0x2b2462286cd101e 0x255465485d281ab 0xdc60b981448527 0x1f6c1eac48f0fad)) (q (w 0x352217c2bf0fba 0x1154230846708d2 0x88402f82bf085e 0x59c084825f0996) (w 0x17e417802b0bea 0x35614989850c19 0x198a149c2bb0315 0xae015805f04be)))) (q (q (q (w 0x98c02fc52b0e55 0xe344af425f830a 0x10be19f81c30b56 0xb6a265ca0316e5) (w 0x9a216dc071048e 0x15ac2cd44d5842e 0x2c1c6c581c28ad7 0x194628a894e8b27)) (q (w 0x30a2350c0711975 0x1d443a5874d0ac2 0x1fcc6618ba28da7 0x1fc468f87ea8e17) (w 0xbd466d48258fda 0x219e4fd8772905f 0x8aa464c5bd0e29 0x20dc4bf486990d2))) (q (q (w 0xac15e875c9297 0x253e4b987da8057 0x25fe12e8df10641 0x32ba404c30d1011) (w 0x8742c54983843a 0xd625b80348b17 0x2ea24dfc2a518dd 0x13146b144bd897a)) (q (w 0x215e267885693cf 0x281a030c18900c1 0x187c4a344b98972 0x27a63108c28928f) (w 0x1942334c4c70cd1 0x108c64a46518c42 0x14be193852e9407 0x226a503c16d1a5d))))) (q (q (q (q (w 0x17c45c344bf897e 0x2b762608bac9137 0x29b2574c5ef19ad 0x59418a4a6d8982) (w 0x19ce2638672862b 0x12e22b5c61b0ad5 0xd8455e44b98c46 0x1cce30e873286c3)) (q (w 0x1c2e3fc870b0fd9 0x267a47fc3d711fd 0x1d943fc87cf1986 0x2af6108818a933f) (w 0x7f2585c57d0b55 0x19443ed4b1f8416 0x19463eb87450fba 0x32025aac2bb1705))) (q (q (w 0x2d540d78b8390ae 0x2ea62b087e2970f 0x1ac62ce86b10979 0x1d1a5d6c02b0fa9) (w 0x1fc03887bb1702 0x9ee17b827a9853 0x16f40388a750ed1 0x156c3a64c2b97e2)) (q (w 0x1c453a455b8eca 0x313e39c87531863 0x1584541813d0bf5 0x1d2c618876298df) (w 0x325463787de992b 0x30ac2ad8a3b189e 0x190432f871f07c6 0x325654387a88ab7)))) (q (q (q (w 0xf8c51d8c4f024e 0x1f4a2adc55b0cbe 0x1f422adc55b13ae 0x30c63a787671862) (w 0x11743ae455b8ab6 0xf446e58ab29953 0xbcc18a83e301d2 0x11ac03882470cbe)) (q (w 0x1dc43a187cf08c6 0x30c42ad8ca90eb6 0x32a4615882c85e7 0x16dc13d85fc8ab7) (w 0x1a9c3408409093a 0x49c09186310d7a 0x118c2358ab3024a 0x39c31e871f0e0a))) (q (q (w 0x190439789d701d2 0x1d0c03888fd10a2 0x1d6c3e98ca50ee2 0x30c413dc2a50ab6) (w 0x2eb40bb817f02fa 0xaec55e455b82ba 0xbfc65a8681917a 0x1d6e6d6873e8e87)) (q (w 0x313c3e9c127187e 0x214431e87c71476 0x28ec09086809567 0x32d415c88510c7a) (w 0x5743e382ff0572 0x2eb40be817f0ab6 0x18f43e98a3a8ab7 0x2aca340c851189e)))))) (q (q (q (q (q (w 0x5dc0bf817d0ab6 0x27ea2adc15d175a 0xafc2ad47d381da 0x158442489e88ab7) (w 0xaec5388c7e9093 0x13b4521848a9477 0x336c60989d69567 0x90c19082ef1827)) (q (w 0x1e9e61d87a69857 0x13b42d783671565 0xa0e1418cca989f 0x32a625689d71925) (w 0x1d3c3b381651861 0x275c53787689863 0x4844168ca517e2 0x115425a8283028e))) (q (q (w 0x271c27684eb1486 0x32be428863d0572 0x332e3b181650e95 0xbcc54387df0e66) (w 0x355427442f38782 0x19b40f14cd18946 0x674023853d0cce 0x2e9c115822d184e)) (q (w 0x21fc0058cd1112a 0x14541798283028e 0xf042ce859b0a42 0x8541058c31195e) (w 0xa9411082690406 0x90c15c82bb05a2 0x1acc44986f50642 0x1904387899f0c2a)))) (q (q (q (w 0x38442ad802b0faa 0x156c15c82bb0642 0x1d140b2875c833b 0x14f60b2873885e7) (w 0x67417d82f90525 0x1fa46078cda833b 0xaf40ce459b8fce 0x13b41e0856a833b)) (q (w 0x115461d845705e2 0x1f1c3ef89d71826 0x267c0c5825b1862 0xc8415d82b90486) (w 0xac3ea819d0ab6 0x676320870f0dea 0x1f7a178c30d0525 0x6743ee82ef1826))) (q (q (w 0xaf401587d50ab6 0x115e0af877e833b 0x27ea2b5c15f0ef5 0x27cc276466782be) (w 0x1f9c1b487e88cdb 0x156c51d819c86d3 0xc8412e8c7e9827 0x57c29e4c278576)) (q (w 0x9ee13d853d93fa 0x67413382bb151e 0x67461382671862 0x59434049fd8ab6) (w 0x9ec3e887670e9e 0x202410d8c4f07ee 0x309c4fe89b10526 0x156c01583691826))))) (q (q (q (q (w 0x120454e419d833a 0xaf40ce427b89d2 0x2e9c6f0419d857e 0x2af4660896486d3) (w 0x120665a8ae90aee 0x224c29085150451 0x185425687e30b82 0x311410180611aa6)) (q (w 0x1f9c3f287ab0316 0x13a44aa8b7e8453 0x221444a8b148aef 0xda4340c4a11116) (w 0x96c30a8893138e 0x8a42bb818b00c2 0xa9401582bd0486 0xae415d83210902))) (q (q (w 0xaec572819d0ab6 0xaec6fe4229833a 0x8a2240c2b906d3 0x156c0ce82b906d2) (w 0x2c54559419d857e 0x12b2114c9c709da 0x27fa1b4cc43101a 0x32822adc4ed12de)) (q (w 0x11743b1496f8436 0x93c3c147cd8f9a 0x27a440d8822938f 0x23fe47f87da9037) (w 0x311440ecca91039 0x2a524f4c2bd0fba 0x13e44f489fd834e 0x27a60ce87830576)))) (q (q (q (w 0x1904418870f11fd 0x1f8247fcc4502ba 0x2ace3f487e51a2e 0x2c0a58ac9d70fd1) (w 0x57458a88ff02e6 0x23fe3ee82bd188a 0x304e2a8831f0475 0x309e0d38619152a)) (q (w 0x6743c189e911fe 0x433f48ff8576 0x1f2c22e87608cff 0x30c62de87de93d3) (w 0x329422e85bd0ed1 0x32a44f485150bba 0x310e320870f133e 0x8f2627c8ff02fa))) (q (q (w 0x31fc47e81e500da 0x1f443b380ed063e 0x5740ce8783189e 0x313e47f817d0576) (w 0x20963f882f51049 0x1f3c3b28bb513a5 0x1df407684ae9943 0x310c3e887670f66)) (q (w 0x5f40bb815d189e 0x327c3b444af91fe 0x27f43c148ff8ea6 0x309c3c14c4389f2) (w 0xaec0ce84af1886 0x13cc21d8a2c895f 0x309e22e875313f6 0x310e3b287d30ef5)))))))))) (q (q (q (q (q (q (w 0x16b41e088311629 0x1d9a58ac4ad0a26 0x1b458a87d114ea 0x23d40c58211047a) (w 0x5743c182570572 0x12bc15e8c450576 0xebc1a34a75833a 0x32445c485ab0a22)) (q (w 0x8ec11f818b0422 0x1e0c0d382570572 0x67415d8a750c32 0x320c47a4a75895e) (w 0x26a434d85ac962b 0x144049837d195a 0x694158857f05ca 0x8ec11e8a87191e))) (q (q (w 0xaec15c818b03ca 0x95c0bf817d02ee 0x2e22627c31b1353 0x7a40498b6309f2) (w 0x8fc62588e70422 0x15d464d4b638476 0xae40c58b63191e 0x313c12b817f0576)) (q (w 0x12bc53a819d0f06 0xc8417d8292895f 0x1e0c6518a759362 0x1d1a5b1c19d095e) (w 0x2c0a160ce070582 0x1f746228ab30f92 0xc5c15e820d1122 0x224665189b10642)))) (q (q (q (w 0x328c4d882f10641 0x1e0c5b1889105e3 0x1e0a448c4af033a 0x328c3c14ab3833a) (w 0x117447f4b03833a 0x124439085fd1876 0xbbc40e845509d2 0x2244149830d0fba)) (q (w 0xaf419089b116c6 0x8ea2fec4af1606 0x27f40d386191922 0x1e0c58182bb0bfa) (w 0x26c40c545fd833a 0xaec3c182570e43 0x86c1068d749123 0x224412e83210f06))) (q (q (w 0x12be0ce84af0bfa 0x282c41b81730eed 0x1f4c3bb45fd9062 0x1f2e3e587ad0ec2) (w 0x1f3e3e78c430f61 0x1d9c3d987d30ef9 0x17f43f047d18fa2 0x22922fec15d0fe2)) (q (w 0x21243f147d3861a 0x1f943f087e70fd2 0xf046028a249093 0x229628a859d0b7a) (w 0x1da22b5c56b0ec9 0x22962b588a508ae 0x1c2c3f6828f0e35 0x32e42fc87330ace))))) (q (q (q (q (w 0x80c2de8cdb0bba 0x287469682690fbe 0x30345f98415084a 0x13b427483c10922) (w 0x1c3c38f870308aa 0xc7c3208a09103a 0x90c0158849095e 0x177220ac7dd0576)) (q (w 0x1be637c8a259032 0x14542b085bd0b32 0x1e343c787870f12 0x2a8c19547878f16) (w 0x271427684e90946 0xa0c0718bea8f13 0x11cc0c5820b0656 0xae415d878908da))) (q (q (w 0xac20a884905fa 0x12bc121831f0f0e 0x1fa468f87e281c7 0x203438a44158fca) (w 0x1f9438ac7e90b7a 0x1c463781568f0f 0x17643f587490eee 0x1c7c3878b8b0a2a)) (q (w 0x1766428863d0c82 0x28b427f80170645 0x118c2ce8bab07a2 0x324c3a884f308d6) (w 0x17643fb87f10ed2 0x1cbc36d86410dea 0x2b0453c88fc8bb3 0x1fb43a684f300e2)))) (q (q (q (w 0x33123c5ccc30fe6 0x1764123874917e2 0x207438784550f16 0x1e1c0bb817f0c82) (w 0x1e1e0ae802b086e 0x66409186af06e5 0x55c4f583d103b6 0x18f4399822b045a)) (q (w 0x343403889631126 0x282430a8851048e 0x5fc279877d0e9e 0x1fe43f787f502ee) (w 0x5743c387e70ffa 0x38c53a802b095e 0x57c3ba40e38f06 0x1e1e501841087a3))) (q (q (w 0x1c563f287150fcd 0x38a3c6c1650e9d 0x124427440e3950e 0x23bc6c74a0399b6) (w 0xb940678a6691df 0x8ec15a82b1089a 0x207422a84af115a 0xaec0c581e505f6)) (q (w 0x2992533c0e30572 0x3a43164a65865a 0x19bc0ab8159016a 0x57402381df00da) (w 0xc844f58541047a 0x13cc2b0820303ca 0x1fd4651818b169e 0x1ff43fc87ef0ece)))))) (q (q (w 0x258c15c82bb14ce 0xb4432f8a0907c6 0xaf454380e30442 0x17f640785fc81c7) (w 0x19be3d688250eed 0x19bc45285d90f15 0x11540c5878904b6 0x190440e86f50e3e)) (q (w 0x22b43c1802b1092 0xae407184af086e 0xc7c12182bb057a 0x1764651868e8bb3) (w 0x5d981c6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(13,109962371203209),(19,8523413676186859257991),(21,824229107063308335),(25,65289410570967669760229511),(26,123160269013145),(47,76171219020334484220641449),(48,139104865837229),(96,4462655056206179564921321405194380),(100,8191327264458147258515),(106,42041906583184240199771933143008182422),(110,76472675473257231524511897),(113,5111781310923742174504648061223006),(129,117659959230615),(130,13577312604388663763017),(145,224852074258438),(150,2139948428184489377798),(153,75566091820550744108662930),(154,12483518599),(163,465519862336850895076083253388),(193,222104838832168),(201,13208413748962376736809),(206,8191318239661202849839),(208,792729753027223687),(215,139105067213032),(216,594273483259563623062188589078),(219,76473782561672416254722225),(220,891425031574052344718489616454),(225,1040449725382910154),(231,596758433233548811791408177292),(247,74962293205222905185960104),(256,321265438430319699119964784956359499186314),(274,3288653839),(276,5030617005654268494683872586629272),(303,1135039612953878697),(306,1121528812259319953),(310,316950432457173936011221524522),(314,213858702778378),(317,8892344075504718184601),(318,9224425981984200106158),(319,8670969627573507727499),(321,842273747042017427),(322,102266796662930),(325,837770147146154130),(329,12282396844),(337,1139543212648267957),(352,123155772473377),(365,34156102277593464419074065),(376,100617059303581),(377,10201727009),(393,9150639005139001606187),(394,1072084487061781021328693927950),(401,25995004526041467670028294),(408,76473782579658223837880480),(411,30830781564451929039388678),(414,1040453574210543817),(417,8523395675534191083655),(419,8523413693231168536710),(430,76171219020329538498928782),(432,138555176919241),(436,41210733378203052683801998240185581662),(437,1049465169229701254),(440,8117414155484147122321),(456,8265136755452319170704),(486,15053052124237174284313),(488,1008892084880678937),(490,8486078801186734719064),(494,116562259992721),(496,1121528813870399654),(497,3547423),(503,13824811023),(504,132506252378321),(506,1085494517279621265),(513,26297199078447575642226694),(519,14564352151),(522,7707939643711617854739444595949628),(534,9150688561780017922200),(535,596757829619396427690647609520),(537,132503768899729),(555,1134992876326101017),(572,136903627759817),(575,9187564039927511089312),(576,139104395649184),(577,1139547610023698649),(580,1117015867454570648),(582,8302034753246746378385),(583,4722911480553876996184),(586,1837521980522823709),(591,4575211411229903487004),(597,139103053611165),(598,576527279736995928),(599,76171477220698975246483550),(600,138553499295900),(601,106389641527148872540094481),(604,12987052816778052313120),(605,1835103),(606,12322888959833724805134),(607,3247018808627060539418),(613,4685796234444608885242218990125200),(615,16980582641),(618,8855504605810728960144),(658,1010267275345448851108805279782),(662,1121523314097201318),(663,1121528813467541680),(664,842269349196734606),(666,623997044472088255702203302088),(670,85772108693537),(685,4564091869069705184797558127599756),(693,1080949682677350433),(694,316946806196440125911270555718),(699,5132063715993626864461906854682784),(700,8670987641972487217325),(709,138554573168781),(713,71032915271017248799187078),(717,76171477229674282825269308),(721,130307833077937),(738,62264992948959063352541206),(739,1711506404986814524),(740,72542412068313880431288347),(741,8264961047986172067854),(746,138554908500148),(748,41875712499088505114667222716312977502),(766,41875712499087295967211942579635273822),(767,114852675792881974466011165),(768,231451157520422),(770,123154966257689),(771,3984978661710200496175),(778,28455207006),(787,213856219643910),(788,1666400589724663858),(789,216055242899462),(790,218254266155014),(791,213308745809960),(792,222652312666118),(793,224851335921670),(794,224853617901608),(795,229255959691314),(796,3449143),(797,3800470670434248212502),(798,3514655),(799,3547451),(800,27717009502),(803,3547409),(805,3449113),(806,3514649),(807,28411490944058791521599502),(808,111230326070596808081154095),(812,12685107353),(813,72846488427326089379152024),(814,216057524879400),(815,28992077918),(816,3187015),(817,16980361403),(818,896335691500381770113010188303),(819,10551960980964375732246),(820,8523373161384681005198),(821,3186987),(822,8302034746649475285145),(823,63143441561285573687647687036522930278),(825,9150666051479267893455),(828,1364642366287429646),(830,3547439),(831,17531416866987303042629638),(832,626468390340884628702179721376),(833,3088695),(834,36271907141053175118094383),(835,4722789847626051567654),(838,3547447),(839,5111781310923889784485484396740702),(840,32340979549720044529565710),(844,85770296074299),(845,136355079839911),(846,218258695880776),(847,3099395317538511470598),(848,86441664356070062073028625),(849,76473782579670868758519963),(850,1288077325875019802),(851,224306009833544),(852,8302003222551797006486),(854,25390246454815972804149254),(856,2596428235152164041324071425015822),(857,3481935),(858,3514703),(860,3187027),(863,3449175),(864,3514711),(866,13652112894997371207764),(867,3210003717241516040217),(870,9150422813660022513722),(871,34156139369260888915304480),(872,576509136654090295),(873,61149599567608196705190767746540240912),(876,316946806196426614562297086022),(877,3449191),(878,3800470670434248310822),(881,8523395679932774998166),(882,1612416773058814055),(883,3023211),(884,2973999),(885,3481963),(888,37480832969660159670714408),(889,623996742093032377856596467912),(892,1661898639365013608),(893,3481969),(894,103915594293390),(895,12322934001327489499150),(896,3383667),(897,3416435),(898,3449203),(901,916151800548483178192161341490),(902,623996742093032377856596476104),(905,837748699420811279),(906,623996742056120872006763413598),(909,36573880323514957748928556),(910,1053937981860438171),(912,96768567345312),(913,4722929496601989464156),(916,508960090381549647),(917,9298244509318241452204),(918,15200693646216236204092),(919,28186771550),(920,1035943925054292115),(921,4612194984015461744688),(922,76473708761179823231574216),(929,9335169496821240594586),(941,460557220666457442036373258262),(960,819750799357165583),(962,38689574254270711222099982),(963,72543851211626049359200400),(964,8302034751048259993757),(966,1116971880478416921),(970,117659959230487),(979,9150548933144977547322),(987,76473561182725833756344501),(996,85772108308513),(997,5801338663746843256998559864307744),(998,8634040080387332194393),(999,5801363422547628964604058517880864),(1000,5801383229588257530688457440739360),(1001,96218878574749),(1023,8264925050529462878257),(1024,14832836817),(1025,594278926894230729243063615630),(1026,999917878962176071),(1027,3383655),(1028,132502762291357),(1029,2941231),(1030,9150621011627119288416),(1031,9150621011629736509529),(1032,9150666047626010296409),(1033,783720353071489158),(1034,8670969627573977735313),(1035,2941215),(1036,3449209),(1037,36574286196933771584536624),(1038,623996742056120819229735501912),(1039,119311441690777),(1040,12987084341976047943712),(1041,13872496542763753201752),(1043,10552465403365302730774),(1044,9150666051479267770566),(1045,4722789854223926747162),(1046,576527280542302296),(1047,4612231005665520738333),(1048,4722803383716452892704),(1049,299615645498852831775425232934),(1050,36574286196931022469922886),(1051,8855473062466563088465),(1052,3481959),(1053,4722848424660931493926),(1054,25301090398),(1055,1855553423341944936),(1056,972895730972352647),(1057,1040449725315334286),(1058,8191331766408306016398),(1059,111225898279992692725645329),(1061,38690090848697360352673840),(1062,1058448728514674830),(1063,11142297321521979711530),(1064,28723642462),(1065,1117015859064864800),(1066,9298212957725321977899),(1067,139105000104109),(1068,11142315338119512449038),(1069,113812808974422),(1070,8634116676221453066444),(1071,9261202387537900388491),(1072,132506722082992),(1073,13577348635934796931113),(1074,999917328803635350),(1075,10552240223384739512342),(1076,28411527860067136100843534),(1077,1139548161054187691),(1078,9335137998013806002377),(1079,11544101017),(1080,1085491219751624864),(1081,3514721),(1082,8892344075504450085024),(1083,2089320948200596116642836349575182),(1084,842272097640382609),(1085,9298276037806114193496),(1086,2580767),(1087,102814874558598),(1088,86322065752122),(1089,3099395317540793450536),(1090,1139534415280070816),(1091,1121520017039089872),(1092,1139534414675706009),(1093,139103322218696),(1094,1139548159443574944),(1095,1409177),(1096,1085468127054266414),(1097,3481903),(1098,123709286916303),(1099,157783609884694),(1100,4464503924086947323918),(1101,76171182131347188388020378),(1102,157783609982998),(1103,4722789847075960176654),(1104,38689426680315922522431502),(1105,792729753295634571),(1107,139099966382240),(1108,1040432131183337622),(1109,3416445),(1110,12081045679),(1111,103916399657128),(1112,213310893555784),(1113,12081004697),(1114,1139509673516662944),(1115,16779059415),(1116,1139548157229023386),(1117,9298275989428407902297),(1118,139100771664026),(1119,842269349062525062),(1120,1058448728581857446),(1121,270248416926547994),(1122,1414163272303042586),(1123,16779059407),(1124,576529479901184094),(1125,69521020050158875686846614),(1126,1139543211977187537),(1127,8523395679382549422222),(1128,2744607),(1129,138555109933185),(1130,136355549806721),(1131,1117015865105063990),(1132,139104395567264),(1133,1135039057694302232),(1134,67103057766500568564629638),(1135,1013423729370775712),(1136,3247018808625516978190),(1137,1753183),(1138,1044962120432017583),(1139,8892344067255361183910),(1140,13208413754460270542886),(1141,1053965465020031072),(1142,1117019166458519654),(1143,7637794316414841143439),(1144,28411527860064937077555214),(1145,999917329071677587),(1146,9150670557827942449320),(1147,11745435790),(1148,100617059377294),(1149,1035930179346415643),(1150,576512431497592846),(1151,940910597939593495228709298200),(1152,1085489020795486384),(1153,8892371093803075444872),(1154,1126029113016426669),(1155,1135039063399211180),(1156,1080987070167130256),(1157,3383659),(1158,37783396483988588098945098),(1159,94905289007684416478355482),(1160,136351657074840),(1161,70730351734181270345859210),(1162,6494024117452704669832),(1163,9298244509314483323049),(1164,1711436585998450748),(1165,170980635459634),(1166,126456051392551),(1167,13688060625574446301264),(1168,102815948341393),(1169,1135011022429847708),(1170,98967926169768),(1171,137451504312474),(1172,16624574905800796888285198),(1173,1053910490579599466),(1174,1918659564040838266886),(1175,32340684347767820887670790),(1176,1693423836756377685),(1177,1693419988130209817),(1178,1670905838619754584),(1179,91282791774511895117348878),(1180,38690090808156164995727385),(1181,8633913992245169733770),(1182,9224489064268377325748),(1183,170428262178838),(1184,569519521424225354402068021398),(1185,132505379938511),(1186,13208332681418425950255),(1187,14020088509751603503133),(1188,1126029114626760843),(1189,61149356153906950567452909233089814576),(1190,1126029114626662539),(1191,14020606428656486285372),(1192,13872496541113814605912),(1193,9335178530960275210428),(1194,136355885293748),(1195,67103316034431699526033555),(1196,1008885487811026959),(1197,131947905556559),(1198,96218677321870),(1199,8634076139976448901318),(1200,9335178537559492624589),(1201,3416427),(1202,139100771729578),(1203,309521584144435491191459815471),(1204,1135020363916157006),(1205,1085491220020134095),(1206,911176765543606636347134902352),(1207,623997346519062210572633743530),(1208,1139548161054572731),(1209,14020088508102268911676),(1210,132502963167313),(1211,69521425950599287017750671),(1212,69521425950599287017750662),(1213,1013428127551529110),(1214,1139540462862303413),(1215,132506721820832),(1216,1040449725315760270),(1217,130302598029450),(1218,8191349782456284315798),(1219,8191349782456284356758),(1220,1085485721589465289),(1221,9150670557827942711496),(1222,134704738697416),(1223,123709622509772),(1224,968389382498336903),(1225,2029358046731506597910),(1226,136904298930380),(1227,100616455241779),(1228,8302034750497766293654),(1229,121510196502728),(1230,1135044010866049236),(1231,931007081019907730490600194160),(1232,13872528072909483859993),(1233,3837386676579804241942),(1234,14832787602),(1235,9187577558973267247304),(1236,5030634336814818372902584380154017),(1237,71335294344907842708373691),(1238,69520097640890996886749318),(1239,8486326530506415587462),(1240,12148146336),(1241,1080963428049485968),(1242,6383294111765882896523),(1243,995412079573180603),(1244,68010268680587349425651862),(1245,9150431837357522288792),(1246,569519521387313862849040892038),(1247,83568722632727),(1248,1130521717258764434),(1249,8191322725120096723079),(1250,1013431976446238880),(1251,11879653422),(1252,1126002722791047322),(1253,1013431976714641568),(1254,977398780709625990),(1255,819734300642893839),(1256,614090803299794664214959431761),(1257,1288077324331466777),(1258,1013431976714674321),(1259,68727597678680),(1260,4722803383716721393696),(1261,1292566082363932698),(1262,1504246261309030414),(1263,9187491980683735875734),(1264,3468235611326839439374),(1265,72543851211628798608523421),(1266,1135037413930541228),(1267,123709823770769),(1268,8486466127797655748697),(1269,13356005721448725102666),(1270,109412682498185),(1271,13355909257),(1272,1121528813870252208),(1273,123709622419609),(1274,1013431426220679325),(1275,1126034609567867050),(1276,275397879770156433177810635595128637483156196529618950),(1277,10551960980964577091606),(1278,74962256293718160435437736),(1279,515043509127709532471063355532),(1280,1040449725517127830),(1281,557140121031123820134305349692),(1282,109960827576454),(1283,1013431972486389905),(1284,27918336094),(1285,38690238350587407785787421),(1286,139103322103961),(1287,9187577559523492823249),(1288,4722789853673566847002),(1289,576512433041326102),(1290,999917878962176135),(1291,999913480378728583),(1292,1085491219147604103),(1293,1950088878576943126),(1294,69521425955105635693084872),(1295,999917328870719577),(1296,5091464235976343886985853390094470),(1297,76473782561672416254984396),(1298,1896085819988279400),(1299,11611119761),(1300,1067476821644869837),(1301,4464548966684787605536),(1302,13208413754460270772294),(1303,136904701657257),(1304,8560329705974331457736),(1305,1121530463808970968),(1306,972895731106103367),(1307,71032878404550149388493005),(1308,75264118786712700272099528),(1309,132503702003872),(1310,569520428339951009103682846920),(1311,9224435015574619799756),(1312,13577744987887720341608),(1313,1013431976244936864),(1314,1126002723126485146),(1315,1040450275608510671),(1316,1121528814205984976),(1317,1288072926284955665),(1318,8892344075504718160017),(1319,1013431975707648145),(1320,1288108114817843226),(1321,139104060407995),(1322,8523395679382683443335),(1323,576512431497625622),(1324,596740296394545832786114871377),(1325,75264524642109965081100456),(1326,16711581868),(1327,2039980),(1328,38690238436166247341867100),(1329,76171551088751611135893706),(1330,999917878961037335),(1332,1130522268155568263),(1333,76473782548158868056817868),(1334,576504185160417297),(1335,1288077323928805393),(1336,132503701921952),(1337,4612194984016132948048),(1339,75264524642109967228846280),(1340,999917878961135639),(1341,12617777201),(1342,544757697290793403921059741836),(1343,9224435015574619922637),(1344,179771359182854),(1345,14020088512500718198876),(1346,999917878962192582),(1347,15772401851),(1348,132503768924305),(1349,132506990485703),(1350,132506990485680),(1351,12684951709),(1352,886432171481282684979732340834),(1353,1630361895557636173),(1354,9150666051479267508390),(1355,9224214310052061986962),(1356,9335137990867584409801),(1357,1058449279075721355),(1358,8892344075504718610592),(1359,76171182131347189529133243),(1360,1085491220020125856),(1361,122060220801225),(1362,9298244509318174744777),(1363,4722803383716721328160),(1364,8560329705972183711912),(1365,136903762043084),(1366,1135044010866090200),(1367,9298280541963484373208),(1368,9187564045425740357849),(1369,8191318239664290136158),(1370,1139539913106481325),(1371,1139547609687875765),(1372,8228090128972771557530),(1373,9224218816401273946282),(1374,130304208887976),(1375,18438258805648117498970122),(1377,1612416766616059942),(1378,108208048433055081739894822),(1379,58491062446391488167112047417361137696),(1380,16980467934),(1381,9224218816399394660499),(1382,10551960978765352484889),(1383,510087516992149416944947429398),(1384,1044962122311327951),(1385,69521425959608685430431946),(1386,1288129554824822810),(1387,1914088672484712518),(1388,9187491980684071370912),(1389,9335174029561080512725),(1390,576504186167099414),(1391,708163969013839079286820306966),(1392,118761685901513),(1393,8191291231262544846987),(1394,16980091048),(1395,1008927826257715356),(1396,626472622134709627167821955249),(1397,1288077325875019790),(1398,1058442681200525451),(1399,1612398074985767010),(1400,819750800968704143),(1401,121510599155912),(1402,11879522449),(1403,1139513520800604305),(1404,9298244509318241714379),(1405,8670969628123868012742),(1406,76171514199766512648708300),(1407,70730351770212816748380361),(1408,132506990731433),(1410,8523373161384344993938),(1411,1040450275608486035),(1412,1040449725315375251),(1413,1139543210835968173),(1414,1139543212782157992),(1415,100067437764751),(1416,626472622134709627167821955244),(1417,67103352950442243128475794),(1418,623996742093032377854448730280),(1419,9335174021314206367904),(1420,3468235611326839463950),(1421,8892375600151817486536),(1422,1121520016837714127),(1423,1053939631262097546),(1424,1139548160517439669),(1425,111611974123661),(1426,116009685147786),(1427,9224430485583491883162),(1428,96218408689806),(1429,968387729405624455),(1430,1116992771535577142),(1431,224854087524358),(1432,123709890822301),(1433,1126002723327918234),(1434,9335178530961349058748),(1435,1130531065322496166),(1436,1085463729074946190),(1437,8191286724913870004363),(1438,8486322025257252274310),(1439,9335178535359059763379),(1440,896312544523829383),(1441,1044962122311000233),(1442,8892389111500186714283),(1443,8670987641421523443850),(1444,819740897712545817),(1445,8117409665079062012051),(1446,1040428282691272873),(1447,12685107368),(1448,1126003273486385299),(1449,97318390096015),(1450,74961998034795331998638230),(1451,128658364219558),(1452,968388282986668167),(1453,2048095),(1454,134702389682322),(1455,15680799886141133815856),(1456,8191327264457341853834),(1458,127006881423399),(1459,9224214310052397531275),(1460,8523413684433464967302),(1461,132505178595344),(1462,170428262178854),(1463,8634085135073625366571),(1464,968391031765778567),(1465,1040455773166624934),(1466,69823804979453883109982342),(1467,16980467807),(1468,1666395640982986834),(1469,8855274904080005603375),(1470,1062978720112394410),(1471,626471412655433664724085383328),(1472,132506722099345),(1473,139105000104119),(1474,13060772240176380764199),(1475,626472622171585119610308321430),(1476,127008760782983),(1477,1693423837025083496),(1478,614085967522769790940818358418),(1479,132505111232681),(1480,8486511180284925698087),(1481,68010268703105896915665053),(1482,9335178522163913654445),(1483,76473745582605979170234528),(1484,16913268865),(1485,100615380688935),(1486,71333560143779537324466315),(1487,83572548182049),(1488,139103993340111),(1489,1666395640982986802),(1490,1126029114627170474),(1491,113259361722383),(1492,8634085101539662078048),(1494,1008906930435637295),(1495,1540279456911474743),(1496,10201341985),(1497,927843788289327131),(1498,1080966175620202523),(1499,871548477895258300936769241117),(1500,8486186851289478258711),(1501,12987016787981905813536),(1502,164378196393990),(1503,17531121683048928624328710),(1504,9224218816401273733266),(1505,56826413423925238221193362),(1506,9224218816400871252138),(1507,1139547060938694829),(1508,9298240005716868702286),(1509,842272098110234792),(1510,137451504312490),(1511,11745444009),(1512,76473782304935348033396906),(1513,6862977020473640075402),(1514,9335169526511208620205),(1515,9224214305103185821742),(1516,9150287705671201398812),(1517,1080977169931051089),(1518,9150670557278186635437),(1519,136349643186265),(1520,1085495068646342832),(1521,123709286916241),(1522,1139543209359564969),(1523,126456052375686),(1524,8523395679932775039180),(1525,68010268631032906560807060),(1526,968389932053233811),(1527,138548934877277),(1528,1134986279055695888),(1529,76170628670472686065156252),(1530,56826413423925238221193367),(1531,1035927977034801206),(1532,435806883542358030672054009992),(1533,76473561182725831608721580),(1534,1139542659670909103),(1535,6899879516919020281999),(1536,96768768680078),(1537,995390085313699978),(1539,1053969871657287846),(1540,1126002722925281450),(1541,103916399616170),(1542,9298172445125053251740),(1543,138553498763357),(1544,76473782561672416254722220),(1545,9261323995720942141601),(1546,139100771713184),(1547,67103352950441142543122578),(1548,1040455770549117063),(1549,96768768532615),(1550,1121528814205984944),(1551,12684861593),(1552,130303873360038),(1553,1080994218401956011),(1554,70729023428980979902275750),(1555,32704288354203797418953571175767493249623814266912),(1556,8892375601793298980879),(1557,68010268428336286095097905),(1558,569519521424225368697598492872),(1559,1117024664621359272),(1560,16912425077),(1561,13355929156955920621615),(1562,1121523315976298665),(1563,1013423729169260689),(1564,233104854622302),(1566,9150548930945954291766),(1567,963872585039691799),(1568,1117024664621293736),(1570,1117015867252736089),(1571,9298280541963685331113),(1572,1080981022584717456),(1573,96768768655499),(1574,16443400338),(1576,8892344075503443116185),(1577,1085491219280551951),(1578,74962256293718159898493070),(1579,8634076139426289926282),(1580,1135030261869674529),(1581,16711516328),(1582,103371643502711450154688534),(1583,896308694488260742),(1584,132503232192680),(1585,16174710961),(1586,918845935957803149),(1587,131944684052497),(1588,68010268698602847581364384),(1589,8302034750498034778272),(1590,927841582420713487),(1591,7707632599821088315953015448379419),(1592,778327),(1593,1126003273486483626),(1594,1612347497450889254),(1595,128106460790951),(1596,130304812941480),(1597,131951059410991),(1598,8744810635517526139046),(1599,12282331304),(1600,1499308),(1602,108202698242195238399959087),(1603,96768768458791),(1604,96768767614991),(1605,9261323982526869790862),(1606,8523413690482456576143),(1607,74962293209700666021634215),(1608,16846184619),(1609,9298276032309361516649),(1610,15772401722),(1611,7140022261010161706786314215211040),(1612,837766849148313738),(1613,138554170392762),(1614,8265069165717538734161),(1616,708174245916458613843268861984),(1617,12282372271),(1619,7711635318310874202246),(1620,623996741686726566744725110872),(1621,10470252679),(1622,8892272009660383592600),(1624,62871780364736984255660168),(1625,797232252337733780),(1626,9335169523759611076788),(1627,8523413693781260034199),(1629,10551960980964577091598),(1630,1013431426757615773),(1631,8633913996085943459883),(1632,842273747646120104),(1633,1135039055613829232),(1635,1058449279075877039),(1636,37783248779414564717821992),(1637,1053925885352951841),(1638,8154420235271450837128),(1639,1062978719843836074),(1640,68010268667061703579771020),(1641,626472622319204114791516299436),(1642,76473708756678421285134508),(1644,76171551088751611135533226),(1645,563016480183779388),(1646,127005338452137),(1647,1058472918575866025),(1648,14967038030),(1649,8486430115490425069607),(1650,10469466139),(1651,10552240223384739512334),(1652,170427993702425),(1653,170430141227046),(1655,15435915363),(1656,10551960980966120595481),(1657,968358042658816138),(1658,544755279439118145865691332752),(1659,1013431976714764465),(1660,11544101013),(1661,1396172513293557807),(1662,4464548966684519170080),(1663,1008919572671488015),(1664,222654258888719),(1665,1013431426757140633),(1666,103365838373009),(1667,123707676024977),(1668,75564800543959785655361706),(1669,103365704155281),(1670,37783101309054662545375249),(1671,1067480117562171565),(1672,10551960974367507300369),(1673,1824026575072108616),(1674,14020102025499160444988),(1676,1630397080600928330),(1677,98967926202513),(1678,1837537373954220104),(1680,9224218816401206624403),(1681,1914089222441812010),(1682,932341891634380939),(1683,623997044324487282614945054891),(1684,4612194984015730294826),(1685,132503232192687),(1686,1013428677307007121),(1688,931005871798895159291025457210),(1690,103915929706649),(1692,11745337497),(1693,544755279439158684859608834192),(1694,96768768688167),(1695,9187564043226247192752),(1696,11879702681),(1697,792729753094307879),(1698,9187491980683265704093),(1699,1013429227197423769),(1700,12013895848),(1701,9335137998015349260457),(1702,69823805015482679726301350),(1703,79172420902959),(1704,1049465169229701263),(1705,74961665921305922442829940),(1707,1013431976714248337),(1708,1072128614883460406640552304663),(1709,1292566082364039194),(1710,767614100285683728870908674075),(1711,61479249239088518755695753223940947974),(1712,1139543212648169648),(1714,1013431976714698841),(1715,1085495068646301872),(1716,9335065933273479315616),(1717,9187582054326020571296),(1718,10552186180188405760022),(1720,8228189223007846523046),(1721,139105000063157),(1723,9335178533710866120880),(1725,98967322075281),(1726,936862535235256395),(1728,1139534415615631505),(1729,75264524615086170910752925),(1730,846775697267753105),(1731,1134992876125462556),(1732,170436516528166),(1734,1288129554824822798),(1736,136345952133207),(1737,1067475719784079514),(1739,96768164479022),(1741,792727003308638254),(1743,391843407506702362),(1744,14362787863),(1747,1121528813870096557),(1748,4722789864667475001361),(1749,932341341542989959),(1752,702640709861343247),(1760,1080987064529297504),(1762,10551960991960700026902),(1766,1080943082922696719),(1768,75566497648920365450494099),(1769,70730388542092227409985708),(1771,38689795628729638756933664),(1773,9335137991417541386413),(1774,9335169516612718272666),(1775,75566903472783638989717650),(1777,8228094636420958159018),(1780,8855491110951476633678),(1781,9298244509318241558704),(1782,9224430507024706805930),(1783,767598389157479723068165505046),(1785,128105185681579),(1786,837755299107913761),(1787,13208350699117684908079),(1788,10552375365460769898510),(1789,16107184225),(1790,1139543208956854432),(1791,16644055137),(1796,9335178535360402374837),(1797,103365905424529),(1798,138554572284001),(1799,8855491099955487432747),(1800,98967926145169),(1801,1080963428250927248),(1802,927843781712404495),(1805,8855364976073895190575),(1806,5755960663430689718286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500260,get4 s2500260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6462b181911105 0x199a2b1c1770f11 0xcb46c3845101ca 0x13cc38a8a2d0ac6) (w 0x1fdc3b487b51176 0x12bc28a85dd1192 0x1c3c32f83e3057a 0x115439786db0c82)) (q (w 0x19ba3c5c0e3103a 0x190438f880f0ac6 0x1274391466f88aa 0x158c38d877b0ace) (w 0x20442ee846304e2 0x1fcc3b2870b0f62 0x19bc3c587fb1986 0x1c0c22a818b0406))) (q (q (w 0x1904504881d0e1e 0xaf415c80e3095e 0x108466445678576 0xbd42ff85fb1526) (w 0x1ae42e186c48bff 0x2a4c68988b10306 0x12cc1eb8461154e 0x1d3c0ae81770fce)) (q (w 0x1df41868a270642 0x158428c85170bfe 0x1c7c364820309e6 0x1c0c61c86eb0c82) (w 0x34f427f45c39412 0x1bac2a081d10b86 0x30e42b084f31072 0x1ecc3fa868f0316)))) (q (q (q (w 0x1ff43fc87ef0ece 0xaf415d85d90ace 0x38c25784370572 0x170e5ec87748acf) (w 0x176623483d70e6d 0x166a2fec1770bf9 0x292c3a645ff85ea 0x20f4698466f976a)) (q (w 0x34443a4468f8b7a 0x16f42ee851511f6 0x574015871502fe 0x1904387865f07c6) (w 0xcb447487d68d8b 0x8ec0c682b508a2 0x62c362878303d2 0x30e4654883908aa))) (q (q (w 0xaec15c8567095e 0x1b163ed831f01c6 0x17742ce89670b2d 0x20bc3bb478b8a2a) (w 0x124447f846b0f16 0x1c5427684e90782 0x207422a82bd0056 0x1bec320871f0e1e)) (q (w 0x38c362868f1872 0xea447487bc8f17 0x11441b7832d0766 0x1b40c682b50ab2) (w 0xc8411e823b0436 0x1e2c3c1824903d2 0x13dc61c86b31072 0x1b140c5881d08aa))))) (q (q (q (q (w 0xaec15c84af0ace 0x159e2488cda8753 0x20443bd84e905ea 0x1a3c40e84550752) (w 0x38e36280e3057a 0x1f7a1d4c1e90479 0x5fc33740e381c6 0x1c3c5c5466f82ba)) (q (w 0x5bc2fe86410a2a 0x1e0c3e9818a8bfb 0x11543c4468f8056 0x17f43478ca90e2a) (w 0xaec15c84af01c6 0x290419045fd8fb6 0xc3438a817709da 0x178c0c584551176))) (q (q (w 0x1c3c15c82bd0576 0x1fec64986410dea 0x2faa071c0e30bfa 0x3064c784a70182) (w 0x18d2071c0e30fb9 0x1a9c431841505ee 0x118c24e86f50e3e 0x80c530864108d6)) (q (w 0x62c2b085bd13ae 0xbde3f187750ebe 0x1d2c5f88c6f0e71 0x12760c68a94882b) (w 0x55c20a8247045a 0x190433e83e30e3e 0x17f65d384f90cbe 0x57401582f702fe)))) (q (q (q (w 0xaf415c84f90ce6 0x4944fc42f78576 0x19f437a80e701d2 0x190447e8a6d0796) (w 0x5fc03f87510cbe 0x1fa43bf87c50ed2 0xaf43c1802b05ee 0x19cc0ae84fb054a)) (q (w 0x12bc0718a8709f2 0xaec4fe41258fb6 0x2a1c27c812505ef 0x17fc3d5412581c6) (w 0x1ed22ffc7e90eea 0x4343b146359c3a 0xf2c68689d70136 0x55c2e48bb3082a))) (q (q (w 0x19041f186470e3e 0x26e2e28ba70cbe 0x1d44086c12714d9 0x26c3da877f0f8a) (w 0x19a04dc4f90ce6 0x26041db8b9d072a 0x153c2a3818b043e 0x105619f86730aa2)) (q (w 0x1d145bd83cb0629 0x1ee43ae89d71c3a 0xc5631a8ba70cbe 0x26c30c8415174e) (w 0xc7c18d85ff02fe 0xac15c82bd0576 0x57407184af0f06 0x304c27c409b824a)))))) (q (q (q (q (q (w 0x26c0d3861913fa 0x26e3ed80e30576 0x49617a812705b1 0xff220ac53d0bf9) (w 0x3944e284ed10ca 0x1f9443d81b108aa 0x6c420a87de8363 0xac15d82bd0a7a)) (q (w 0x2a1c27c86730f06 0x21e425780e30136 0xff615d82b90136 0xfb45f1898f1371) (w 0x237c15a899887db 0x6c220ac33f0a1e 0x10545d3853d062a 0xc562ff8c0d0a72))) (q (q (w 0xad428784451405 0xbbc10c855b07da 0xae40c5825b0642 0x38722a3c2bb057a) (w 0x1f143b4815f00fe 0x10542a387b50efe 0x17fc18a8c0d0a72 0xaec1fe87830056)) (q (w 0x26c07184af057a 0xb7c1068922862b 0x186465183210476 0x38c04d8315034e) (w 0x1d1c3ff8d0c8137 0xc563f187bb0fca 0x5cc3c1802b0fd2 0x34343a343fd82ee)))) (q (q (q (w 0x151e3f187bb0fca 0x33442088a550011 0x59453645478a8e 0x151c3e287690ea2) (w 0xa0c0a381210262 0xaf413482150416 0xc8412182bb0572 0x2a1c1fe87830056)) (q (w 0xae415d8d7b05fa 0x12bc54384f90ce6 0x357a0a3c09b01c6 0x75c0e982d50a42) (w 0x216411581570bba 0x1c3c38180e901ce 0x282447e867d07c6 0xff62de865f0c82))) (q (q (w 0x1d7c3a387ff00e2 0x5bc3d587e90fca 0x13ec0ae817702e6 0x1e0c015809b01c6) (w 0x34343d24547828e 0x1d8a2adc7af0e7e 0x332a2e2c78507fa 0x2e9c2ad85c50f0a)) (q (w 0x5940d8455b9856 0xc520d8c7650e9a 0xc563c1802b0ab6 0x1ed43a882470f09) (w 0x2e9c0d883150fee 0xac27d84f90ce6 0x151c15e8783095e 0x2e3218ac0e3028e))))) (q (q (q (q (w 0x143c5a983ff056a 0x31045518321082a 0x62c4c083b7061a 0xae419f86730a9e) (w 0x2fa215ac619057a 0x18141fe43ff938a 0x1e0c3d5875f0ffe 0x334406083fe87fb)) (q (w 0x62c1868321042a 0xae415e84fb07fa 0x6c43c1802b0576 0xad45d382bd0056) (w 0x151c3c182bb062a 0x12bc071809b028e 0x289c63f40c18fbe 0x26e04d82bb0182))) (q (q (w 0x13e42a88ca30475 0x69c15d89fd0c32 0x26e3ee809b01c6 0x3063c7802b0fd1) (w 0x14da071c2bd0301 0x16b458a857f15fe 0xba20a3ccad0cb6 0x9ac4d782b714d2)) (q (w 0x115422684010b6e 0x39409085bd13ae 0x2e9c0d8c8fd02ae 0xaec18f831b028e) (w 0x214431e817d02ba 0x2a1c3c18a090e06 0x1f7c04d84af01c6 0x18f438181b081c7)))) (q (q (q (w 0x1d1c4288a0900e2 0xbf406087830056 0x57425780e302ee 0x11340728adc81c7) (w 0x275c0a384550f76 0x1c0c2d984010576 0x1f8c50485bd09e6 0x3043c1802b0fc2)) (q (w 0x5fc133817302f2 0x12bc543815d01c6 0x38e04d8a3b0136 0x17743af84630e35) (w 0xe0c13882bd13ae 0x30cc2b485b50a8a 0x1f8c2de84f303b2 0xac3d580c10fc2))) (q (q (w 0x1c0c4b186410e1e 0x16b2060c7831412 0x25020a3c15918a6 0x1154289814701ca) (w 0x1c3c2de89d70bba 0x1e0c428863d0c82 0x574060831f028f 0x1dfc35087508363)) (q (w 0x5dc0bf81b10f6a 0x1e0c428863d0182 0xc7c0f740c182ba 0x26c06082b90576) (w 0x30a2060c0e3095e 0x57c0ab80e516aa 0x6c63d581270cce 0x1dd40f7c80918fd))))))) (q (q (q (q (q (q (w 0xaf431e875f0362 0xaec01584af10a2 0x31840a341b18136 0x13aa0a3c53d0572) (w 0x2a241fb82ef0ace 0x26c15e82bb028e 0x1e0c06084af0362 0x2e043e2414781c6)) (q (w 0x1c403f8b550ea2 0x199c22b815701ca 0x1ed43bf8769024e 0x26c428863d028e) (w 0x12bc0718783057a 0x26c06082bb03de 0x233c5d340c18fba 0x1ee2071c06d18a6))) (q (q (w 0x16b419683c1074e 0x17742898ad10a12 0x1ad43ef85bd063e 0x38c32088510e1e) (w 0x2a1c27c87d502fe 0x12bc04d80c10056 0x6c60bb87d4828f 0x17fa0a3c1470f05)) (q (w 0x1dfa138c7830056 0x37e215ac7b51976 0x57418ac8510c7a 0x132a1d3c17f01c6) (w 0x9c21fec33f07ca 0x26c06084af074e 0xac0d881470f06 0x62a0a3c7dd0f06)))) (q (q (q (w 0xae42ee851312fe 0x1c3c31e82b50b7a 0x38c29e864110a2 0x6c651d82bd0576) (w 0x27fc2d5821d1245 0x2a2413383f507ee 0x28ec13882bd0362 0x12bc06081470576)) (q (w 0x51c15d81ef0136 0x3063c187dd0136 0x1f7c2de8a5910a5 0x30412b8c0f0fba) (w 0xb920a3c15d0136 0xac447780930262 0x8ec11e8283034a 0x23d40a38abd02e6))) (q (q (w 0xc6c15d89a90572 0x51e04d80c104ae 0x26c0a38a711121 0x31fa0a3c0c10442) (w 0x95c15d8c9b17ba 0x51e0a3809b0182 0x24a0d8c57518fd 0x18646488b731712)) (q (w 0x8342d583210142 0xaec15c818b157a 0x69c11d823f1896 0x26c0608257028e) (w 0x1a8c06a409b895e 0x160455e89650566 0x1d0c5888cb5030a 0x30617f85ef04fa))))) (q (q (q (q (w 0x30406ac0611901 0x1b3a060c09b1566 0x198c04d41478a2a 0xaec5ea8c7e83df) (w 0x216412d8958843b 0x90c3d5818b0fc6 0x9f6252868084e3 0x9f45d3853d1bf1)) (q (w 0x15dc254818b04b6 0x197c31e867d04e2 0xaf415d831910a2 0xac04d831f0572) (w 0x642138c1ef0f06 0x11ac61984ff0b82 0x123c27985dd08c6 0x1d7c3f18203101a))) (q (q (w 0x62c3f287e10fce 0x206450489630f56 0x26ba0c8c72f0db6 0x3874135806d1656) (w 0x35b43d480e51ab2 0x214431e865f0f06 0x2e9c18a427d8fb2 0x6440bb817f04fa)) (q (w 0xac15c82bd0576 0x5740f78783033a 0xae418782928323 0x9c40c8832104fb) (w 0x35604d80d50136 0x1f2a0c8cc250475 0x9c63e787d1091e 0xda424784b30e91)))) (q (q (q (w 0xa0e622885110e6 0x170441883cf1105 0x1d3428d851d1262 0x12b414187ed0fca) (w 0x311439788191aa6 0x1f9c259874e8507 0x9c40b982830ff2 0x574622818b0406)) (q (w 0xa0e42888730c7a 0x1f1a159ca810665 0x9c43d387cd184e 0x5dc3e787d10f96) (w 0xae415e82bb0506 0x2144397863d0db6 0x26c564815d03de 0x354453829284e3))) (q (q (w 0x9c604d82710572 0x1f82141c8a71901 0x16fc44142b5891e 0x12b441685210b82) (w 0xe141e9818b0406 0xae415a89d91062 0xad60ae87dd0576 0x20b449885c10e35)) (q (w 0xe1463f8203095a 0x19044ec88310e1e 0xad43fc87ed0fca 0x354141815d0576) (w 0xaf43ab42038136 0x13cc0728a90856b 0x11542e1876313f6 0x3946d4832286d3)))))) (q (q (q (q (q (w 0x5c51584511526 0x13fc2ec8737065a 0xda4279817309fa 0x10dc28a82bd0ec6) (w 0x117c234815d08aa 0x258c428863d08ca 0x1f5c39786db1412 0x2b241018469056a)) (q (w 0x1f540f7809b04e2 0x16e45cd8502856b 0x11342288401065a 0xc8c07d8bde8647) (w 0x282439787030db6 0x1fbc3fa87e709e6 0x26c1388ac9056a 0x204207dc20308aa))) (q (q (w 0x3ec14142b5857a 0x26c06a8203056a 0x22b4451818a81f7 0x102c21380090f6e) (w 0x139c22683d9112a 0x25ec44582bb1592 0x63449d42039656 0xcb41bb8503056b)) (q (w 0x11b44c788450776 0xda6191806d09ca 0x1c0c36d80e502ae 0x1cbc52b87c30c7a) (w 0x49c53688511412 0x1ecc3be874f09e6 0x7bc1ea87ef0fea 0x26c06a82711592)))) (q (q (q (w 0x3ec0bf817702ba 0xf3e0f787a8874f 0x23a40c6831f047d 0x1b40728451065a) (w 0x18f40ae8e1d10ce 0xf3c39786db10a2 0xe9c22a80fb02ee 0x80a1e7c0d504e2)) (q (w 0x3943de863d14a2 0x1d2452b8a6d10a2 0x394191420391f6 0x1cbc52b87030db6) (w 0x1df427981271412 0x80c1e787f50f66 0x3541388ac903de 0x5fc0bb815d0136))) (q (q (w 0xa0c1d3845501f6 0xda2101c09b01aa 0x27ec0ab87c101ca 0x5dc3bd8bb50cde) (w 0x1fcc27987b102ba 0xa0c15c88b48507 0x1c0c36d8ac90576 0x2144504872f0c7a)) (q (w 0x9c407d82030fda 0x3560f7809b01aa 0x37f207dcbad0f05 0x1b943ec42038572) (w 0x18641f281af11ba 0x1e0c56f817f1592 0x1dda138c17702ba 0x1b6c3ad827113f6))))) (q (q (q (q (w 0x1cbc07280ff0c7a 0x1e0c0ce8b8710a2 0x26c0bf817702ba 0x120407d81ef01aa) (w 0x35410e80d50136 0x2ba419040d58136 0x8aa0f7c2b905fe 0x18f433e81570b92)) (q (w 0x2e9c0ec88510cbe 0x4343a5421d8f06 0x874086c7bf0ef2 0x2b2427c86730f52) (w 0x5fc0bb815d01aa 0x1e0c0ce80fb0136 0x14f410e40c18182 0xc442bb8320843b))) (q (q (w 0xc3c68542718952 0x14f410e810c8507 0x9c415e818b0506 0x13e415d86730f52) (w 0x1e0c0ce82b901f6 0x35456480c103de 0x168c30740c18136 0x12a418884eb0642)) (q (w 0x30427c82f6821b 0x30604d80d51592 0x5dc0bf80e30629 0x1e0c0ce815d01f6) (w 0x26c06a80c10cc6 0x30404d82bb0406 0x8c0508ca681c7 0x312c11f88d91616)))) (q (q (q (w 0x69c15c818b0a22 0xaec27c80e304ae 0x26c06a8ac90182 0x2860b484b28137) (w 0x30628a88470da5 0x3043f8894b0fd5 0x38e0418aec81ab 0x2df41dd8217120d)) (q (w 0x7d41bc808d047a 0xadc068828a81f7 0x7d602d8ae2833b 0xcaa101c9bd12f1) (w 0xe344c5421d8e6a 0x9c64af83b7064a 0x127a17bc29b167d 0x250c1db4315824e))) (q (q (w 0xda61d6837a8647 0x1ee21d3c4070805 0x5dc08643ad8982 0xf3e4b48ba2821b) (w 0x8fc12081c71795 0x14208899087ab 0x3fc1d683f596e2 0x144e140ff91c6)) (q (w 0x1d1467282da87ff 0xb6e3ec87830f52 0x11b42228895076d 0xef2201c4bb096e) (w 0xb6c3ed440780aa 0x12dc44584e685b7 0x2fb435444158976 0x100450f446392f6)))))))) (q (q (q (q (q (q (q (w 0x28b45bc85db065a 0x1c9440387011032 0x13cc30984b70e3e 0x24343eb44698a2a) (w 0x11a4541446b8fb6 0x12060c68c4a88d3 0x1c92234c5bd08d1 0x145430985f9144a)) (q (w 0x12ce2398ae0895f 0x12ec56d88950829 0x132e2b0856c8983 0x103c0ce818d1065) (w 0x22207c4550a2a 0x12dc42f845301fa 0x14761d688e301fe 0x2542290c1d90f51))) (q (q (w 0xcb451688070e1e 0xeb44c788950a3a 0x103c25d846d08aa 0x17bc2f687d909e6) (w 0x1f62207c8e30fae 0x10042208b7915f6 0x11061d688e3096e 0x3fc04885790525)) (q (w 0xeec0bf8547800e 0x17c41ba82970516 0x13cc0c687d9056e 0xcb4222883511d2) (w 0x201c38084410a3a 0x1f7c2de85db0e1e 0x263c44a840f09d6 0x184c25b845508da)))) (q (q (q (w 0xeb447184f70976 0x165a145c7d70a2a 0x103e309853f0dce 0x103c2af831b0c21) (w 0x13a41e0851506de 0x1f5c2f687d909e6 0x139c44a8449084e 0x1f6c14584bb075a)) (q (w 0x103e4718b5b096e 0x1bd44858c330f51 0xbbc308855f0b2e 0x1f643ed861305b6) (w 0x103c59d81770f06 0x112407e84270012 0xf0428a88e308a2 0xeb4273889507ce))) (q (q (w 0x1f6c14584e901fe 0x13cc2f784b70976 0x1f5c5ad85ed0fb2 0x103e14e818a85b7) (w 0x674308819f0dfa 0x238c22384271196 0x67c0f38c7e8883 0x353c3c18c4b047a)) (q (w 0x110422680fd0012 0x157c37a859d0486 0xebc51686d9100e 0x1f6427982db065a) (w 0x238c30985ef0bda 0xf9c1e087d70a2a 0x3fc1d684e7112a 0x12ec5ad87db0516))))) (q (q (q (q (w 0x1be42cb42db896e 0x204c5be855f0883 0x17cc1bc80fb077e 0x1f5c28a80ff0c26) (w 0xa2c27383e70782 0xeb45ad84b70fb6 0xb6c3ef85bd0976 0x158448f8b788a3b)) (q (w 0x111c4d645518c26 0x1f642f880fb0a3a 0x100420580090aa2 0xf043eb851511c6) (w 0x1f6c14584e7112a 0x12ec1d68b5b096e 0xb6c3ef85bd01fe 0x31ec37c859c8a3b))) (q (q (w 0x184c2f980fb0f06 0xf9c1e087d70a2a 0x16f425d83ad09ce 0x3f400482db0fbe) (w 0xa2c28e844d01fe 0x238c5ad84b70fb6 0x2a1c26587d88aa3 0x1474224832d0aa2)) (q (w 0x139c1e082db0fbe 0x12ec30984b70516 0x1f6c28a88e316b6 0x3264058428b8fae) (w 0x27bc14b8547186e 0x24474818d056e 0xcb45be880700a6 0xe641dd84030e1e)))) (q (q (q (w 0x2bcc2ed88df072e 0x11dc26f84e1131e 0x12ec30984b708aa 0xb6e2de851501fe) (w 0x28a40ce823716f9 0xeec19580fd0e62 0x12dc4cd84250822 0x12ba0cec5f10976)) (q (w 0x7d41bc8b7d0abe 0x67422680fd0012 0x17c416d85bd096e 0x1f7c24884690fb2) (w 0x12cc07f828b1116 0x1f5c1d687db0976 0x12be27b8b5b11c6 0x22ac3d486991231))) (q (q (w 0x1e0c63d859d0dee 0x113407e800901f6 0xf9c44a84250946 0x17c416d84af0782) (w 0x222c3ef84690fb2 0x12dc28a828b0922 0x1f6c3eb84f70c26 0x238c5ad83ad0966)) (q (w 0x2df2145c0ff0976 0xafc3ee42db96be 0x872145c28b095f 0xf9423a846d08e6) (w 0x8745708414843b 0x238c14584bb07ca 0x262c1cb870c882b 0x204a265c2710672)))))) (q (q (q (q (q (w 0x3302270c5ab013e 0x24d45d1451d8576 0x1f7c309826b0b7a 0x67c11a8b148a8f) (w 0x100c2a389af056e 0x15fc1c687d90776 0x263c3ee898b0ae6 0x12dc22a847508e6)) (q (w 0x238c14584bb07ca 0x8d620a80ff0fae 0xf9425b82bf0995 0x8d44b5841511c6) (w 0x6c215bc4bb0516 0x7d41bc85590576 0x67422680fd0012 0x25ac15b84f70966))) (q (q (w 0x12dc4718b5b046a 0xa2c25d83e501fe 0x243c43e815281fb 0x54e3b787a51766) (w 0x2207ec0fd0759 0x27c1fe419d960e 0x2a845b981a7085e 0x2bcc57d84f91052)) (q (w 0x67423a8473131e 0x70c19f83bd00aa 0x3f407f84bb096e 0xeb204fc3ad11c6) (w 0x6c604f84bb07ca 0x167211accb7148d 0x19f437d822d16ca 0x3f430987090e0e)))) (q (q (q (w 0x12ba145c09f0782 0x31ec14585b30b7a 0x260459d806d0f06 0x8d427884f90a9e) (w 0x291c0ce84510802 0xcfc3ed87df131e 0x3f40d880ff096e 0x27c1d683d907ce)) (q (w 0x12dc30c88e30976 0x8d456484f881ff 0x12dc19f898f08a2 0x27c1d683d901fa) (w 0x27e47184bb01fe 0x21741c68b0f0b55 0x3f60e18b730cd2 0x2afa07fc09f0f2d))) (q (q (w 0x17ec29f8047032e 0x150413b826f0a06 0x2e8c196855f0326 0x1f5c138898b09e6) (w 0x242c38088ab01fa 0x177c3878711100e 0x25ac22a846d08e6 0x27c25d8613096e)) (q (w 0x16f407f83ad11c6 0x6c627c87d90fba 0x20d41b7832d076d 0x16f41d684b708d6) (w 0x35943eb84f30fb6 0x12ec25b81b10ce6 0x1f643ee83ad11c6 0x145422041b189f2))))) (q (q (q (q (w 0x1f6c33985610fae 0x13e40d883c107ca 0x238c25d86130fb2 0x6c63ee85bd075a) (w 0x263a11ac375131d 0x8d40e1898b0ae6 0x672145c96b08e6 0x70c1bc82351082)) (q (w 0x90c11d42b78976 0xe742af854d1036 0x231c25d817700ca 0x23a40c684bb09d6) (w 0x1c3c40383b7065a 0x2342bc88151046 0x65c3c184b70776 0xcb4403898f11d2))) (q (q (w 0x8d441183b70e1e 0x238c25d84b708aa 0x13dc27383ad01fe 0xa2c3ed82b70fae) (w 0xeb447184bb096e 0x1f7c0d887dd0b7a 0x238c4c784ba80cb 0x7c0be8100846b)) (q (w 0x1144583809f0976 0x238c25b83ad067e 0x143c28985dc8517 0xeb419f861316c2) (w 0xe7625b823511c6 0xde44c0828b09d1 0x16cc380870f073a 0x19cc52384f10802)))) (q (q (q (w 0x1f7447184bb096e 0x321a145c235075a 0x39422482ad075e 0x22541ec84630816) (w 0x2dc21cec4bb096e 0x22541ce80091836 0x12ec1f284b701f6 0x16741218c7b0f06)) (q (w 0x1c6438b868d0df6 0x3fc47186130bba 0xa2c3eb8515046a 0x6c41e083e707b2) (w 0x1f6c3ee87df0b7a 0xeb425d806507ca 0x9408a810080cb 0xcfc5838b7308a2))) (q (q (w 0x11d41d6809f096e 0x1e0a07dc8e30976 0x3fc0c6819707aa 0xebc31d86190be6) (w 0x1aa422480e5065a 0x269c27984270b9e 0x1f6427c80fb0fae 0x22541ec836101fe)) (q (w 0x12ec25b88e308ea 0x153c46341b1875a 0x454080801f1302 0xcfc58380fb08a2) (w 0x12ec23a809f096e 0xb6a11ac3ad11c6 0xab44c9868903a2 0x3fc309819718f6))))))) (q (q (q (q (q (q (w 0x62a145c7d70fb6 0x1e0c59e81e911ee 0xebc1d5809f0516 0x1aa42248a1501ca) (w 0x8d44d384270b9e 0xf9c1ec88950362 0xd84274896b0782 0x12dc0328475110e)) (q (w 0x1961d688e30976 0x3f627c80fd0ce5 0x19720d8c21d0975 0x93c355818b051a) (w 0x16741a683330492 0x15940e8823b0486 0xedc1b7853f0a8a 0x65c0cd832d0f06))) (q (q (w 0x13fc5168193031a 0x1c5c403890b0df6 0x1f6c4a885150e1e 0x3f43eb84f30362) (w 0x12dc273845508da 0x238c638809f0c26 0x19407f83ad073e 0x221c3ee87d90976)) (q (w 0x1e0a07ec8e30976 0x6340cb86f512da 0xebc51686dd100e 0xf0407f8613065a) (w 0x12ec1f287db0a2a 0x246c15541b1875a 0x114422480e50802 0x17bc3d482770362)))) (q (q (q (w 0xf644c780ff096e 0x6c61d684bb11c6 0x1c3c40388051459 0x288c2dd84270bba) (w 0x225430984b70362 0x13cc03283d9131e 0x19cc3eb85150fb2 0x1f6c3ee84f911c6)) (q (w 0xeb425d80fd07ca 0x6c407d84c08363 0xf7c1ec898f110a 0x238c27c80fd07ca) (w 0x2ddc25d8065075a 0xddc0ce406580ca 0x164a07dc1c310ba 0xe2c42e40fd9082))) (q (q (w 0x12dc1f284cb0386 0xeb447180650976 0x19cc23487d6833b 0x1f6427c819d0fb6) (w 0x222c3ef87dd0922 0x19447183ad0966 0x70c4c5419d8976 0x32520d8c38b072e)) (q (w 0x1c9c11ac68d127e 0x262c072855f0bf2 0x263c21280fd130a 0x12dc1f281b10656) (w 0x3fc47184910c26 0x19444587df0b7a 0x6c61d687dd0976 0x1d7438c868d19d1))))) (q (q (q (q (w 0x12ec22a84771046 0x18a2145c0ff11c6 0x1a3438082ab14f2 0xa2c2ee87190e1e) (w 0xe5c4d587a904ee 0x238c30984b70652 0x222c3ef85bd01fe 0x14541d684bb00ca)) (q (w 0x1c62145c7db0fae 0x184c25b85dd046a 0x10944c280e501fe 0x13dc28a828b0656) (w 0x16f425b82b70fae 0x1f74032888b0fbe 0x12cc0ce81b10fb6 0x8d625d88e3075a))) (q (q (w 0x1774145c683127d 0x13dc54f85150f52 0x291c07283ab0fae 0x225421289870892) (w 0x1f6c11a83d909be 0x1f7c2de819d0362 0x184c25b84b31116 0xeb447180650976)) (q (w 0x24da0cec7dd01fe 0xeec195806d072e 0x394226899b084a 0x1b7c33e868d055a) (w 0x19425b819709fe 0x67423a80ff075a 0x16aa0d8c8e30976 0x222c47389e504ae)))) (q (q (q (w 0x1e0c25d83ad00ca 0x1f643eb84f30362 0x222c556836b0a26 0x11d442080fb00ca) (w 0x238c1d6819d0976 0x14d44d341b1813e 0x19444581b1046b 0x12ec23a884101f6)) (q (w 0x3ee47183ad033a 0xe5c1dd84e10ab1 0xcb44d141b18716 0x1094226844901ca) (w 0x3fc3c181b10656 0x13dc3eb884109da 0x12dc1d680fb01fa 0x67423a8aad0a26))) (q (q (w 0x12ec032888b11c6 0x95c5a2823a81ff 0x27c556836b01fe 0x12dc07e80651116) (w 0x11d41d680fb1082 0x8d447184bb033a 0x19444580fb01fa 0x6744718475075a)) (q (w 0x11d41d68ae10976 0x27e47184bb033a 0x10942188a47134d 0x27c1f283df112a) (w 0x238c1d6819d08ea 0x60a032c4bb00ca 0x6fc623409f8326 0x296c293850b01f7)))))) (q (q (q (q (q (w 0x3fe0f88b3c81fb 0x19020cecaa31115 0x186c3fd41b180ca 0x253c3ec42b78c42) (w 0x186c30e87f885b7 0xdae03987448667 0xe5e3dc806511fa 0xe765cf86050ebd)) (q (w 0xeae0328197113d 0xeb6165880918b5 0x1ff21eac1771a89 0x2ea43f243d9856e) (w 0x100e4ad87b887fb 0x102e16187d31165 0x13b220ac3f309d9 0x27620bdc3f302f6))) (q (q (w 0x10be03287d517be 0x1106032889702a9 0x118e06c80f7023d 0x2b9a234c5711519) (w 0x21f416e446b864a 0x1f7431087da895f 0x1eec31187c28967 0xc4c31187e2896f)) (q (w 0x12ee168878303b2 0x1f74260c6230fa9 0x10560bf84148997 0x222a270c1731a09) (w 0x109451e450388e6 0xccc1ec45358986 0x1dbc0af875887b3 0x151e03f83aa8a7f)))) (q (q (q (w 0x153e3a481970e79 0x17a064c0c9182d 0x100451a405f830a 0x1eec30f87c48aa3) (w 0x1efc6f485408ab3 0x68c296455b8f8a 0xff61fe87e88a5b 0x1596212842b1439)) (q (w 0x159e3f681970f3d 0x151e3f685470f3d 0x15b67068dc10fd1 0x3ac03288971b89) (w 0xbfc4888c108aef 0x28742b28c2c8af3 0x16064b487c28acb 0x164e5988cbd0679))) (q (q (w 0x5620aac06502a9 0x194268415980ca 0x55e032815689a3 0x134a0adc06502b5) (w 0x19426644d380ca 0x10fe032843e899b 0xe9221ec0650879 0x19433c43a580ca)) (q (w 0x16de03288fc8b2f 0x27822dfc06511e1 0x1944ec45c380ca 0x172603289d68b8b) (w 0x284a2e7c06513f5 0x19441645d980ca 0x17fe032865e8bfb 0x2822302c0650e5d))))) (q (q (q (q (w 0x194428461380ca 0x185603286148c53 0x295a31ac0651421 0x194418463b80ca) (w 0x191e0328a728c83 0x2a9a32ec0651075 0x194566465f80ca 0x19e603287228cdf)) (q (w 0x336a340c06519cd 0x194678468380ca 0x1a660328cfc8d1f 0x1cca350c0651a51) (w 0x19413646a380ca 0x1a1e032868684db 0x21da355c0651141 0x1946d446c580ca))) (q (q (w 0x1b4e0328ac68d9f 0x20aa36cc0651631 0x19443446dd80ca 0xae032802a8dbf) (w 0x123a372c0651039 0x1942cd448f80ca 0x193e032864e8b37 0x219a373c06518b9)) (q (w 0x1946b646f780ca 0x199e03286668df3 0x325a380c065176d 0x194256470780ca) (w 0x1c260328ace895b 0x282a388c065104d 0x19404d471580ca 0x1c5e0328dd68137)))) (q (q (q (w 0x371238dc0651095 0x194050472380ca 0x28611e878280cb 0x24a2392c6c1087d) (w 0x17944bf4727832e 0x27942d7472f89ba 0x1eb2398c185038e 0x1efa399c77705ea)) (q (w 0x5dc404415382a6 0x54e0a987c48e6b 0x1eb43f581d90d8d 0x1d0e01081b28d8f) (w 0x1adc3adc3e302b1 0x1ccc3634785897a 0x1e143f887610eee 0x54e3e3879502a6))) (q (q (w 0x28c4363c007182d 0x8f427c81a90126 0x109c2ba872f0476 0x28cc166818b157a) (w 0x2f841fb8995058a 0x307469f85ad0726 0x1cbe29785270596 0x16ac2f984dd0c31)) (q (w 0x83410881e50642 0x8f452f8733899e 0x311c39781b30042 0x1ccc62d4021899e) (w 0x133c62380210476 0xfac2cf8a3e8043 0x8ec6a8823c8367 0x15d40f485a90e67))))))))) (q (q (q (q (q (q (q (q (w 0x1cbe397802114be 0x195c35983a50f71 0x404101879502b2 0x1c1668ba70a7a) (w 0xdbc1bd86170006 0xf941f584f70366 0x16a45be83c107ee 0x1e0c2ba85ab183a)) (q (w 0x2f0a101c7350e5e 0x87c03380070096 0x54a033c18905f6 0x22dc1668ba70a7a) (w 0xfac03385f30782 0x133c2d583f707ca 0x13e452d87350f06 0x19e0c2872f0406))) (q (q (w 0x54e3eb84bd0f8d 0x56432b86b30f72 0x26742138a390f2a 0x167c2728c53141e) (w 0xb3426783c107ca 0x32143cb421f82ba 0x1ee41bdc7d70f8e 0x1e540ac86550db6)) (q (w 0x221c29a8a848f0b 0xd245d387850986 0xd2c363837c8a6b 0x2fd2363c3bd0776) (w 0x2884354809100a2 0x2bf42f984250d8e 0x14d4262861912d6 0x14d61668783099e)))) (q (q (q (w 0x17cc5d388b70f09 0x32ac1be8bc31432 0x17a429a8003000a 0x5fc10f85ad0a26) (w 0x86c166832102ba 0x13e452d80670afe 0x6240c287350406 0x1cbc3c1852f099e)) (q (w 0x95c15f872e80cf 0x1e5c6ad868e8407 0x1ea409382f5057e 0x5dc3b987df0eba) (w 0x1e0a10fc4cf02fa 0xc7c15681970e5e 0x1d743cb80eb0fae 0x8407e42f582fa))) (q (q (w 0x18642f8831f09f2 0x562010c4c3099e 0xbd4039868b0c7a 0x87c010815d0f72) (w 0x1e5c075817f0e8a 0x140217ac17d0eba 0xcb42898159102e 0x23745568071032e)) (q (w 0x2104101896b0f06 0x3ac3eb82f507ca 0x5743ae87450f2e 0x130c267817f02fa) (w 0xafc10f802108ea 0x195436d837a8043 0x12f43eb420382b2 0x193c32b8ce30d66))))) (q (q (q (q (w 0x165c115421f82b2 0x1e5410f87c685eb 0x193c1018ce2843f 0x87c1e085af0a26) (w 0x2af460e865b174e 0x80e3ca815d03a2 0xc7c10180670315 0x5dc3c182cb058a)) (q (w 0x5f401082bf02fe 0x8412b872e8043 0x18743ed4021857e 0xbfc1628aba80cf) (w 0x19c3ef42038bde 0x87e010820300cf 0x87e10f81e514bd 0xb2c10182c51795))) (q (q (w 0x14060398158897b 0x2f421ffc01f07fd 0x29944ee452f8bde 0x165e02e81428a6b) (w 0x2cbc23084670d4d 0x17c407d8b3688c3 0x240427640fb8a4e 0x16be03f89dc88cf)) (q (w 0x55a2f4c8d113b9 0x1c417a46a9824e 0x106405e869e8d8f 0x292410b89f0817b) (w 0x1a7e26386e28833 0x56c371c3e30bfd 0x1e160ec86348e5f 0xefa1b4c38906d1)))) (q (q (q (w 0x17c4593478b9226 0x9e0d580268f1f 0x16a42d584f70365 0x6ae2628617183a) (w 0x9dc0d9c1271b3d 0x1f2e19685ae8f6f 0x2c23e7c29d0c19 0x1fd23e8c2130432)) (q (w 0x17a4280480589e6 0x8ec3c145e980e6 0x204e1208782900f 0x258240acce50f51) (w 0x5d42744817894a 0x21d46b4481b8952 0x222c271886c903b 0x209603f87829047))) (q (q (w 0x16da413c07102ad 0x48431d482b80da 0x20be32f87d4905b 0x254a37bc6f70f51) (w 0xe2451f48318ae2 0x5fc60a48338aaa 0x20ee26287b8906b 0x2e5241ec8ad047d)) (q (w 0xafc65a4847860e 0xbcc2598a6c9093 0x20d415e82bf0e8a 0x20ec0908849042e) (w 0xafc6ee4835860e 0x5dc4464835906a 0x20d2424c6170952 0x18dc30948358312)))))) (q (q (q (q (q (w 0x185c0f48dec8c6f 0x214603f815a9097 0x2d1a429c2fd09c1 0x1acc30a485989ee) (w 0x217e1f485aa90bb 0x7cc12b8c0b1789 0x3144598827a90cb 0x219e1618bc284f7)) (q (w 0x16b2434ca2710dd 0xbf4175486d8a56 0xbec1248bc490ef 0x1bac30a487983ca) (w 0x18740d8872c90f7 0x5f401a472d8ac2 0x8f43a1823a910f 0x224606882888e87))) (q (q (w 0x5ea44fc3d709a5 0x355c0bdc88b090a 0x22861088cb4890b 0x2aa2451c5ef18e6) (w 0x17c459b84f90382 0x6242e68c10914b 0x17bc6b98cb48b9b 0x13cc43d8540916b)) (q (w 0x12842948be0916f 0x5c413d48c99116 0x20fe0d8883e84f7 0x26ea465cb010315) (w 0xbf40bb87351a76 0x234658783bc919f 0x2f3449385710e39 0x48a46ec5ef1ae6)))) (q (q (q (w 0x238e0ab815901e6 0x1c76174871d05cd 0xdca1dbc38b076d 0x71c492437386fe) (w 0x133c3d1437f8642 0x1b8e371815691df 0x126e30f849b0cbd 0x18a2478c90109d5)) (q (w 0x16f433c47258e4a 0xef41ad8af28cf3 0x21ec2a248f78776 0x21ee6d0843e8a8b) (w 0xaba47eca1b0bfd 0x215c46a48ff81ea 0x9343c1490191a6 0x6142be88f4920f))) (q (q (w 0x243613b86349217 0x1afc2ef85b10879 0x367c33786551032 0x492489c45d01d6) (w 0x9dc347812590fa 0x247e1298b4c9237 0x3422017c1bb005d 0x185c12481e505f6)) (q (w 0x24d60638aca8377 0x1b7a1fcc9e307f1 0x6fc426493780e2 0x378a426c1f3047a) (w 0x216249dc60d13ee 0x9440458083169a 0xdfa42cc84d03e6 0x1541b44941852e))))) (q (q (q (q (w 0x252e097814086d3 0x16fa4a7c4a90fa9 0xac3ea495180e2 0xf1c35149538f06) (w 0x256e6fd87d492b3 0x376c41a4967899e 0x23ae47587e0906b 0x2cc4527817515b1)) (q (w 0xe3e1c78c6492d3 0x83e055820f03f9 0x211a4b6cb971109 0x1f62423c4a50bde) (w 0x25e638187d71746 0x25ee36086e70f71 0x25fe5ed8c9d0fc9 0x254a4b6c4c512d9))) (q (q (w 0x260615f88d30376 0x17742a085c1125d 0x1bac07480e710c6 0x185431d86f50e1e) (w 0x1f8c475880d0362 0xac3f3875f0fca 0x4840ae8a950f06 0x24042af81ef09f2)) (q (w 0xafc45a8bc71bba 0xd417d81850562 0x260430b88570376 0x7cc66740e78a3a) (w 0xae40dd818a81d3 0x22dc3f041bb8576 0x9c43f8c0e83df 0x7bc3f4867909f2)))) (q (q (q (w 0x2ae401581ed0fc6 0xb9c0e882bb0572 0x39c64082fb0c2e 0xb9c0f6802b07fa) (w 0x39c640861705f6 0xb9c15c88a0804f 0x39c640861705f6 0x16f441f41ef857e)) (q (w 0x1fa401385a90a26 0x82c108802b03de 0x320417d861705ce 0x7bc469402781ce) (w 0x234a013c2bf004e 0x1f9c01588d51aee 0xb9c1058211004e 0x39c640861705f6))) (q (q (w 0x9e0dd8783057e 0x185c30582b91279 0x2f7c34c40e784fa 0x15f40468bdb0377) (w 0x924108823d02ba 0x16ec2fe41ef914e 0x31141b684ab0c1a 0x131c1d883b50912)) (q (w 0xdc0c081ef0126 0x15f429986230c2e 0x229c1248211047a 0x1b340a387a4806f) (w 0xc520a3c7ad0f62 0x177c0ab83550842 0x274425685c5070a 0x17fc0dd881907c6))))))) (q (q (q (q (q (q (w 0x22c0a386230c0a 0x69411e806d006e 0x343c10882bd02ba 0x229c1248c210afa) (w 0x157c13e82bb1902 0x1f742fa802701ce 0xde15e87c8804f 0x834190815d0b89)) (q (w 0x69c15e823b17be 0x2f7c24740e78492 0x308447a82bd0fb6 0x19e20a3c7d70492) (w 0x123c3ed8c8f0abe 0x1f7c12482bd17be 0x39c0a380e70fae 0x1f4c01b40e78576))) (q (q (w 0x234c073403782ba 0x2f6a073c0270fba 0x1b2c41083c10b56 0x239428985e31032) (w 0x2fba011c0870046 0x343c0118093144e 0x69c41e82491896 0x1a843ed40238312)) (q (w 0x1f7c3ec85ab09e2 0xdc01183b11a9a 0x7440c4883d1a1e 0xaf45ef823b03d2) (w 0x18a2011c1a70492 0xafc043c02711a6 0x3b40ac41478c7a 0x131c3e3875d034b)))) (q (q (q (w 0x303c51387068377 0x21cc01b81bb11a6 0x9c07382bd010e 0x1b9201bc2bf028e) (w 0x20f411e8211191e 0xaf45ef803700da 0x1f7446980e70046 0x9240c482bf004e)) (q (w 0x35438540238faa 0x185430286fb0e0a 0xae40118292804f 0x1ffc1ce89508047) (w 0x37fc01540378e8e 0x1e0c15f87d50057 0xac3c140878046 0x1eaa015c4cf0faa))) (q (q (w 0x35618984bb0c46 0x2f4a073c24b0f05 0x69c1a380031712 0x6ee15f809a828f) (w 0x6460c5819f0321 0x67e1df83890779 0x692092c1250b9d 0x1ce43a9877100e2)) (q (w 0x137c2818228834b 0xae4564895516fe 0x7be19088851112 0xafc125c4b30375) (w 0x1f7c30d87dc84fb 0x6ee0dd82bf0563 0x56461f86a90349 0xc4e0938936834b))))) (q (q (q (q (w 0xae13e802b0375 0xae41f28b0d0b55 0xc640f743158576 0x7be2678315063e) (w 0x22142758a991115 0x7bc015431587ca 0xae3dc827d0376 0x9c20ddc61b0f85)) (q (w 0x16ac34d81a70aea 0xafc1f28d6711ce 0x95c15c82bb0316 0x13e4646823e83df) (w 0x242c0308b0b034e 0x26c0c581ef11a6 0x95c15c82bf0576 0xae13e802b0f72))) (q (q (w 0xae015883b010d 0x14ba043c2b10135 0x308c2c381ef8312 0x9f615089ba84e3) (w 0x1c0218cc5ef12e1 0x189444f43558c3e 0xe2630d89a086db 0xc5207dc5ef01f5)) (q (w 0x15ac6504315898a 0xed62f68a6a8763 0x31aa210c1cd0e61 0x62446e44898986) (w 0x9c613885828977 0xfb226fc3d9133d 0x187c38a43ed8986 0x14be310871a8a3b)))) (q (q (q (w 0x21922b5c5ef0af1 0x10dc43d45798be2 0xfe619383f88b07 0x228a2c3c61b1a29) (w 0x188c06045c1860e 0xade15b86e48183 0x8f2013c623004d 0x297c1ec45cf83e6)) (q (w 0x123e310848e8bbf 0x1c5a2f1c61b0cf1 0x17b441846798c4a 0x1a86261844c8d33) (w 0xfe2365c5ef1275 0x6242e043f98652 0xade2eb82b68b83 0xdfa013c5d7004d))) (q (q (w 0x2d82366c2c302de 0x2e2419f80030cd2 0x13a2334cb7516e6 0x8c4a946e582ee) (w 0x8e3ee84c10136 0x18843be81270f65 0x18843a644c1976a 0xae40c846fb8e9e)) (q (w 0x1b3a0c8c25717aa 0x1f1c3ae874501da 0x5f40ae802b01db 0x8c04d84c302fe) (w 0x15fe2bf85aa8d9f 0x1b403f83a90f05 0x1d4430d874e8753 0x1c5615886ce8e03)))))) (q (q (q (q (q (w 0x208c27b82a31195 0x12cc2b88817076a 0xac1cf85ed00c2 0x2e0a38bc7150046) (w 0x1c5238dc7150c2e 0x3940ac47319706 0x1adc1a386a107c6 0xfc4196842713ba)) (q (w 0x109e1e0839f0a22 0x8bc3e681d90f4d 0x195c40c88930bc2 0x1a6c22481a50caa) (w 0x1c2138c4d031a 0x184410085bb0006 0x2c2c27284e307d6 0xc7c640857d1216))) (q (q (w 0x5f40ae802b0f06 0x13e4011817f02ee 0x144c2f7871b0e2e 0x69638a8731035e) (w 0x8fc0a383ff0125 0x6440d38c811896 0xac1cf81a504ae 0x1c5c27c802302fe)) (q (w 0x1c5439885ef0e36 0x51e3ee84b30636 0x5fc0be815d01d9 0x8c0a3809b0986) (w 0x69c48541478056 0x23e415c818b047e 0x1cec36786fb04ae 0x51c036807f00e6)))) (q (q (q (w 0x8c015817f0e2a 0x64659c8782828f 0xc820d2c36b0055 0x1c84100c2490dfa) (w 0x69415d806d04aa 0x6960158825028e 0x73e10c821b039d 0x99c54482bd1902)) (q (w 0x86e0a3802307ee 0xdae3d9861b0f69 0x21e0a388d9010d 0x130c29e82b101d9) (w 0x202446c82bd010e 0x86c0a380230056 0xe243ae40879902 0x29bc3a8421b8fba))) (q (q (w 0x18f43e3821b0ed2 0x48430286291032 0x26c30b84c305d6 0x85c15e8cb507b2) (w 0x248417d837f0642 0x51c15c80870046 0x86e0b087728137 0x26c14942eb8e8a)) (q (w 0xbcc076409b8572 0x21c19980230986 0xbc2076c2bd0056 0x15843e64293828e) (w 0x1f744258587056e 0x184c45582ef09ee 0x18f41d885f50666 0x83411d81a70c52))))) (q (q (q (q (w 0xa4c4d88317057a 0x8c26182551a0a 0x26c2fa80870666 0x25204dc14701da) (w 0x1f44056801900aa 0x24141b783a50782 0xe7c12d83210432 0x172439687cc8033)) (q (w 0x137c19082ef0b7a 0x62c15e825b0032 0x1acc40c87dd0572 0xaec04d86150c0a) (w 0xac2fa833301da 0x185c04381a5028e 0x663ef80230986 0xae43ec80610315))) (q (q (w 0x6da015c2bb0032 0xc3c25083210ba6 0x51c00c818b111a 0x14ec0118617010e) (w 0x6615d802b0572 0x8e3be86210ef5 0xae3d886210f65 0x6604380190495)) (q (w 0x1563bf861d0ef5 0x1d7a00cc2bf0031 0x2132043c7c907a2 0xbdc0c54095929a) (w 0x25604a8b468137 0x169a056ccd90479 0x15cc41985ab1be6 0x3ac3cb40ed974a)))) (q (q (q (w 0x5bc3e941478eba 0x1d740b3842e834b 0x6b40df805e8497 0x2d0c0e48b4c837f) (w 0xa4e29887828393 0x1ea215cc1e90e85 0x3ac32742bb8d02 0x140038092857b)) (q (w 0x272417d837e8127 0xd41ce42bf8c2e 0x3b607683b485e3 0xb9a099c6170265) (w 0xb9e30b82fb06fe 0x57451387d305e1 0xea4073874485e3 0x118a073c07f00e6))) (q (q (w 0x1fc3e04333903e 0x16641e38bc88753 0xb0c1ce43b18b3a 0x15541c58a3e87a3) (w 0xf940fa43eb89de 0x10ac4008b1a884f 0x20841e28d1c8857 0x101c4c443c589a2)) (q (w 0x1cb219cc3391286 0xfcc4b444078b7a 0xfdc1fc43f39a8a 0x272c4c643f997c6) (w 0xfe2217c4a91036 0x293c244898f07ce 0x137e28a86b087f3 0x1aa298c8890a79)))))))) (q (q (q (q (q (q (w 0x72c05780b10106 0x229c185818b17c6 0x12842548d0504aa 0x229c447406b894a) (w 0x12a4035853d0107 0x2be437853c80d7 0x2c619780f51345 0x130c2c3caa30911)) (q (w 0x1d022f0c88b094a 0x1a0639e87490d8a 0x1ddc01184df0ef9 0x1dba26fc1610ef6) (w 0x6434084df02c2 0x5843bd44df974e 0x145405846818796 0x1cf43a4874d0e9e))) (q (q (w 0xf04276883b0d02 0x29ec26f40b18032 0xb342f087c70162 0xb24057830f13e6) (w 0x12a429e85310f06 0x1b12035c06b094a 0x1842058c075048e 0x185c67b44df9ad6)) (q (w 0x85e10982170c1e 0x1d7413b816b0365 0xb343b987970e8a 0x96c00c82170952) (w 0x14c63db87968367 0x6cc00c81ef0f51 0x13b20d9c7c70416 0x2a144458359063e)))) (q (q (q (w 0x85c25081b30986 0x130c0ce84ec8367 0x22320cec217063e 0x1bea10bc61702fa) (w 0xcc2141c28311b2 0x185c447830f059a 0x26ea198c2c309b6 0x62418783210366)) (q (w 0x95c25d45e18032 0xba409089130966 0x1d740af85310f52 0xa5c3b987970fba) (w 0x185c4d8830b058a 0x136c19880190f8e 0x1ea2340c4c30952 0x57c4dd89b70a62))) (q (q (w 0x1dcc0c5875d0596 0x178434080190f8e 0x129425084a90986 0xcc619884d709b6) (w 0x1f5c3ee832f1459 0x1b403f80a08943 0x1e4c525873c89b7 0x18ec31480f50c7a)) (q (w 0x195431c893e8bc3 0x199c00c87970d03 0x643ca875d0ee6 0x1a6e3d482c90986) (w 0xcc416182170315 0x1a0433342178d36 0x1e543b9869b8eba 0x1e5c10b84c30032))))) (q (q (q (q (w 0x2ca43c142178032 0x56c29e806d00fe 0x1ea2350c8150dee 0x643cb4217842e) (w 0x1ade150860c8d63 0xc440bb827d0c19 0xa9410b83310c2e 0x71c62d427d8d62)) (q (w 0x212418881770642 0x223a13ec21704fa 0x85e10b827d1092 0x104a0a9c85d02a5) (w 0x2adc52e427d8196 0x13da209c2170662 0x25630b809519be 0x1b1600c82ff0d95))) (q (q (w 0x17fa365c2170662 0x1e545d3875b0966 0x1e0c0ae817d02fe 0x1b2c00c82ff06fe) (w 0x85c262818b012a 0x1ada04ac4c30826 0x185c19880950606 0x33bc3ec4095842e)) (q (w 0xc0e3ed87c70942 0x25418c82ff19a5 0x25620982170662 0x24c1508c01059d) (w 0x1c740998d0704ae 0x4ce00c84c50c2e 0x98c1bf84dd171d 0x185c198809b05ee)))) (q (q (q (w 0x4cc27088ce85ef 0x223c30b871d0032 0x258410b86c505ee 0xcc43068413012a) (w 0x4ce10b82ff0c2e 0x62c27b81c71a95 0x258409983b50546 0x185c19884c5012a)) (q (w 0x85c41a80958826 0x211c13841338662 0xc1c3078ab51bb6 0x85c04a86170662) (w 0x4ce30c80958266 0x25456442178bde 0xbde4c7833c84e3 0xc1e6178c4109d9))) (q (q (w 0x35c19a86610c91 0x44420e8291005a 0x195405f864b021e 0xb622e81591132) (w 0x1954006864b0221 0x3ac36c8159005a 0x8402a402d88ba 0x185c15087ce81af)) (q (w 0x34e08180d28523 0x40e60e839313e1 0x78a198cbf70f39 0x29fc1da43358ce2) (w 0x2bba1dac5ed0ae2 0x2c7c10744138a26 0x14dc1b38870841f 0x25e4309441d8a66)))))) (q (q (q (q (q (w 0x14ce32087d48943 0x14de591858b0aa9 0x29605380a50281 0x24aa053c6c10879) (w 0x3fa2aac6230c3e 0x121207fc003011a 0x6a462a4485812a 0x73454a45719712)) (q (w 0xcfc287458b8a16 0x155e4b785568c93 0x19862758d4709d1 0x2b445b985a511a1) (w 0x945954671867e 0x1b165b98b7515e2 0x13b20cfc19f0655 0xcfc0cf46cb88ea))) (q (q (w 0x95c27b80ac833f 0x2b60f985f10b9e 0x13a45f984310bd5 0x17ae32c83208b9f) (w 0x2dcc19f82370f15 0x29c40e6818a8cb3 0x5d41fc46cf9362 0x155c66c8cc687f3)) (q (w 0x22e22abc5f103e6 0x3ac36347158bde 0xbf436682e48e2f 0x13a44ea89948e37) (w 0x1cc6162837e8e5b 0x10ca39dc2470d8d 0x1bac332443385fa 0x1c8a332c6150b6e)))) (q (q (q (w 0x23c4438475381d6 0x119e23384ea8eb7 0x2aea3b8c2310e55 0xf1c24d477d8be2) (w 0x13140be8660878f 0x131447b84ec8f6f 0x11a623486988f93 0x21dc17e89411489)) (q (w 0x1f3624885c48d33 0x1f3e1df805b0f15 0xef23e8c5271a4d 0x35823ffc23f18ee) (w 0x1ffc2d6446988d2 0x149c1d785088fff 0x5f433643af93e2 0x20262d087328cdb))) (q (q (w 0x16e2406c1650a01 0x189c34e8273080a 0x15bc37886ed0dde 0x4c10481bd0b22) (w 0x8bc34383510082 0x20e42ff867d18ea 0xe0c30987030c2a 0x2462139c4f30a8a)) (q (w 0xce21c1c13b0272 0x14d42804327864e 0x643ca433980e6 0x9dc0ec826c880b) (w 0x1d9c267876484db 0x1da429ac6230c4a 0xec658456f8c3e 0x1cf403987928b23))))) (q (q (w 0x1bb604a84c88d3b 0x95c1278bfd0315 0x117622e87dc8ddf 0x35c42d646f18f8e) (w 0x164240bc1cd0382 0x260c0c08cab195a 0x249c148813f08d6 0xc842f788170316)) (w 0x22d430c82ff111e 0x31cc0f98cd503e2 0x1bbc00c84bd0bde 0x4fe2f788c705fe))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(12,183),(13,109962371203209),(16,136905372737697),(17,1117024659453255708),(19,5111761502069724527681245322559536),(21,1117024661466521658),(22,164713615011443249617939263881648332218382),(23,9740205157030922625030),(25,65289410570967669760229511),(26,123160269013145),(27,4543690600296139803908523778424854),(42,1135039057962737692),(47,9298244509318174343337),(48,139104865837229),(50,1585329197751664657),(51,16913399937),(53,626470203914095002178764800033),(65,139099966275737),(67,123155772538913),(73,113259563843727),(74,16980386015),(77,9335178522162168692904),(79,1000363755068018761908720402476),(80,96768432914478),(82,63173310847859545213141137),(83,1932092624492707862),(86,9298217485518434066574),(87,774711505354620961),(88,279805581928444819058503049233),(94,28110587807869520008265734),(96,61149599567608196705159238151102537776),(100,67103352950441142543343768),(105,529901812135089093925043077267),(106,74962034901242087692312619),(107,76171514127668782677631004),(110,76472675473257231524511897),(113,1058442681200550027),(115,129204226744335),(116,1062978719843836079),(118,76473782548158868056817844),(125,9261387053816064991401),(126,623997044324487282064853745838),(127,8486434621845811880075),(129,1121528813870227632),(130,13577312604388663763017),(134,9335178529861837504669),(145,224852074258438),(146,4611951758295341178902),(150,2139948428184489377798),(153,16980590817),(154,12483518599),(159,1139524517729001644),(163,12215058455),(169,8486466114600764563470),(170,157232310468630),(171,157232310468622),(172,157232310435854),(173,157231907782670),(189,9335065933273814474897),(193,222104838832168),(200,1085462629361762350),(201,13208413748962376736809),(206,9335065929974877135021),(207,69823657405504043890573454),(208,792729753027223687),(210,96218878550169),(213,75264524664632913906360496),(215,139105067213032),(216,3383424),(217,9335174021313803460781),(219,76473782561672416254722225),(220,891425031574052344718489616454),(221,1117005965943611470),(223,623994626214580098034163835014),(225,1040449725382910154),(228,1040455770481967273),(231,596749970051835241733584781457),(247,1139513522277163178),(250,999913480378474635),(256,96218878574734),(257,1139547607473242282),(263,579418808948415062281202778248),(267,16980385979),(269,10469253137),(270,76473450457220447221768399),(271,75263934148117033045467265),(274,3288653839),(276,5030617005654268494683872586629272),(282,76171514195260714602135752),(293,9150593950447943032924),(303,1135039612953878697),(306,1121528812259319953),(310,4722929491650898485295),(312,16980467937),(313,2596455471344333240213639438614566),(314,213858702778378),(317,1085491220153868441),(318,14363025559),(319,8670969627573507727499),(321,9335169489123115278352),(322,102266796662930),(325,207261901709334),(329,842268247806033966),(337,1139543212648267957),(344,16913465473),(345,25994783138088232987738118),(346,8633913992243559088167),(347,1135039062928728152),(348,71032878224385271357874344),(349,1288131758478589966),(350,16624464202816157068238862),(351,8228090128972435947674),(352,123155772473377),(365,14020606488581077958716),(371,8228090128972771598496),(373,10470162465),(376,1008928923688607777),(377,10201727009),(378,1771099123350495215630),(379,8523409194030191968457),(385,108208011521562439939965007),(387,74962256302724812551553184),(393,17833426938439130822189073),(394,1139543211977072800),(396,139104597278907),(401,8892330559207405863110),(403,8892330560856673296523),(408,1053968768856514614),(409,64987289796530653948436616),(410,14905446625006609326090),(411,30830781564451929039388678),(412,6775032976425482109485291602706449),(414,1040453574210543817),(417,8523395675534191083655),(419,8523413693231168536710),(426,12987070831177165439005),(430,76171219020329538498928782),(432,138555176919241),(436,14027415695),(437,1135043458022514746),(438,12987016787981905428497),(440,8117414155484147122321),(441,1486232412488294410),(445,108207347321653600325328943),(447,103366174007456),(449,14020088512495348850715),(452,1693422187488927769),(455,111611974221965),(456,8265136755452319170704),(459,927820696665718806),(462,123155504037921),(466,1504246261309063182),(467,3210107309380807507974),(468,1080977167783157775),(469,4722830383870988599310),(470,136905372205213),(471,75264524642109966758838415),(472,61149599567608198992587028488545640496),(474,9335137998015014084814),(475,8191349778607792300230),(482,1010265462251925877840346210336),(483,4612194978516896579613),(486,15053052124237174284313),(487,916151798998420677817390448690),(488,123157450194977),(490,1121520017173250205),(492,138555110064257),(494,116562259992721),(496,1121528813870399654),(497,3547423),(501,5071186779644191149586023313948832),(502,8302003221998886633617),(503,13824811023),(504,132506252378321),(505,9187491980680044454033),(506,118211392749703),(508,1013431976378736785),(510,9298240005718076661856),(511,122060220260487),(513,131955220553809),(514,14362542103),(515,563016481458970684),(517,96218006134937),(519,12684984488),(521,1612416773058781282),(522,1013431976446206097),(524,1121528813870252205),(526,74961998034796980729086112),(528,9298244509317503516841),(531,8892344075503845859467),(533,1085495068377948360),(534,9150688561780017922200),(535,626471714886888559583406825617),(537,132503701790865),(542,1540279456911474710),(543,1540279456911376406),(544,247718872374001686),(555,1134992876326101017),(558,136345415245849),(560,29319734988405886872133638),(561,65289927079803932852248712),(563,8892344075503913009312),(564,1139543212648005808),(565,123160135016604),(572,136903627759817),(575,9187564039927511089312),(576,96768768434215),(577,1139547610023698649),(578,139103321661585),(580,1013428127618662560),(582,8302034753246746378385),(583,66528037625944),(586,1837521980522823709),(589,563003285104230429),(590,9150666051479267508263),(591,4575211411229903487004),(592,1053968765232775218),(597,139103053611165),(598,70376865202264),(599,1292565532004139034),(600,138553499295900),(601,16644964481),(603,1117015866715676750),(604,12987052816778052313120),(605,1139543209426722990),(606,1139547607473242287),(607,3247018808627060539418),(608,9150666026735557943323),(613,16644833409),(614,12987084341976316444752),(615,16980582641),(616,12987084341976316444704),(617,12987084341976316379168),(618,8855504605810728960144),(621,96768432398351),(623,626472924218550064532705214624),(624,103365838348433),(640,1288072926284922897),(641,1139534415615697111),(654,563003285641101341),(656,102261762416683),(658,1010267275345448851108805279782),(662,1121523314097250473),(663,544997684231667760),(664,819702964896923677),(665,1008876691181404192),(666,1139494277266284568),(667,623997346519053198421952430221),(670,85772108693537),(671,927827295346475041),(674,576519582752784426),(675,594280738806801738289658585130),(679,8486322008206566809616),(680,972895727079022663),(682,1053913238821748833),(683,9298240006267967332527),(684,1135030265225158734),(685,896344759624742151614636867626),(689,1013431976446320797),(690,69521425977624183921295560),(691,8855473083357954695207),(693,626472622282310626644030046360),(694,138554573062273),(695,83571541549080),(696,9150666051479267565703),(699,2914833287466688184345),(700,132506923262127),(703,1085481873164337325),(704,1135043459364593742),(705,1540331134025130054),(707,8302034750497766318240),(709,1117024664487215270),(713,8523409194030594711709),(715,66496823744058005491163275),(717,9298276029012973977660),(721,130307833077937),(727,1504246261309030447),(731,70370891841550),(735,1771099121151471960078),(736,1139547057717428397),(737,247725469443735566),(738,576514084792107040),(739,1711506404986814524),(740,8389599320),(741,8264961047986172067854),(742,76473782584190414391574709),(743,623997043992405351392961888412),(746,138554908500148),(748,70372435574806),(751,138554572636289),(752,62266394973584953698418714),(753,68727597793372),(756,2951834874649145163793),(757,102816149667993),(766,70376865300568),(767,3539072),(768,231451157520422),(770,3440768),(771,3984978661710200496175),(777,3408000),(778,3473536),(787,213856219643910),(788,3506304),(789,216055242899462),(790,218254266155014),(791,213308745809960),(792,222652312666118),(793,224851335921670),(794,576493191252230170),(795,70376529477682),(796,3449143),(797,70370891874326),(798,3514655),(799,3547451),(800,576514084523606048),(803,563012083009781840),(804,1044962121573064870),(805,3449113),(806,3514649),(807,1734183115005916004366),(808,111230326070596808081154095),(812,4746655843865140855873666691719306),(813,72846488427326089379152024),(814,576519583088295974),(815,576514084792041504),(816,8302034753246746378393),(817,16980361403),(818,4503209977633647570298163704365078),(819,1288061930967343126),(820,571996610649976672760817434798),(821,3186987),(822,1013431975909359769),(823,1288059731944095769),(824,596756922740564275981603750065),(825,9150666051479267893455),(828,508960090113040416),(830,3547439),(831,17531416866987303042629638),(832,157783878459414),(833,68727597662268),(834,36271907141053175118094383),(835,576487143736950822),(838,3547447),(839,1288061932712206361),(840,32340979549720044529565710),(844,1126002721918525594),(845,684579582644559894),(846,927841588460568591),(847,1040450275608486038),(848,86445059038924716196356118),(849,563012083009585200),(850,1288077325875019802),(851,224306009833544),(852,1288061931168702478),(853,4722830383871055749134),(854,25390246454815972804149254),(856,54),(857,3481935),(858,3514703),(859,1139548159443697845),(860,3187027),(863,3449175),(864,3514711),(866,69823804979453883109982376),(867,1771099123350495215633),(869,9187491980683735859360),(870,103365569912985),(871,1085495615851724960),(872,576509136654090295),(873,7140022271288023457899419850735648),(876,247725469443760142),(877,3449191),(878,576493741612130330),(879,1771099123350495248398),(881,70370891874318),(882,1013431976714764445),(883,12618608822715979259926),(884,2973999),(885,3481963),(886,139103187943630),(888,136353803870233),(889,623996742093032377856596467912),(891,1288131758478589974),(892,1288108661419540502),(893,1117024658647949328),(894,103915594293390),(895,12322934001327489499150),(896,1135043455203942416),(897,3416435),(898,3449203),(899,871584748658467005222938746912),(900,62266542601580736218923030),(901,916151800548483178192161341490),(902,623996742093032377856596476104),(904,1288142746280001558),(905,837748699420811279),(906,139100771729562),(907,16624501118824501647450129),(909,842270997390508185),(910,75566497648920365718945964),(912,96768567345312),(913,1288072927291637782),(914,576509136654090262),(915,31131869222130632009891854),(916,508960090381549647),(917,9298244509318241452204),(918,9187491980684071010449),(919,70370489188366),(920,136901815525536),(921,8597218666330316988586),(922,132506252058781),(925,4169175852932736925713),(929,8486322025807343861928),(937,10551893424772149936153),(941,72846082666528057452789920),(952,623994626214584597785366323367),(958,8670816494189987397802),(960,819750799357165583),(962,4722848400468722704410),(963,72543851211626049359200400),(964,8302034751048259993757),(965,8634076139426088599690),(966,1116971880478416921),(967,1058448728716075162),(970,117659959230487),(979,9150548933144977547322),(987,123709823770777),(996,8302030243050049241230),(997,1504311682318065711),(998,995365892903338016),(999,8634076139426088837262),(1000,76171514199766513923522731),(1001,96218878574749),(1023,596754201993319784273983955086),(1024,14832836817),(1025,594278926894230729243063615630),(1026,1117021358502240355),(1027,96768433111086),(1028,72846525437937515333279914),(1029,2941231),(1030,1288072925815160849),(1031,9150621011629736509529),(1032,9150666047626010296409),(1033,93469629595694),(1034,12483526683),(1036,3449209),(1038,9335137992517187469472),(1039,119311441690777),(1043,1288055334098911249),(1044,9150666051479267770566),(1045,78623671582742),(1046,85220741349398),(1047,1008876691449839648),(1051,8855473062466563088465),(1052,3481959),(1053,15101321294),(1054,98967791911054),(1056,972895730972352647),(1057,1040449725315334286),(1058,8191331766408306016398),(1062,1058448728514699406),(1063,11142297321521979711530),(1064,1288072927291588630),(1065,102816082534545),(1066,9298212957725321977899),(1067,139105000104109),(1068,1058448728514699409),(1069,113812808974422),(1071,1085497266461343889),(1072,132506722082992),(1075,56826413423919739589304466),(1076,92369514078353),(1077,1139548161054187691),(1078,1085494517749383337),(1079,11544101017),(1080,1085491219751624864),(1081,3514721),(1082,8892344075504450085024),(1083,1126002722589614234),(1084,137451504263341),(1086,2580767),(1087,102814874558598),(1088,86322065752122),(1089,3099395317540793450536),(1091,122607224758425),(1093,139103322218696),(1095,1409177),(1096,116010692018355),(1097,3481903),(1098,123709286916303),(1099,157783609884694),(1101,76171182131347188388020378),(1102,157783609982998),(1106,9261310487121888723118),(1107,139099966382240),(1108,1040432131183337622),(1109,3416445),(1110,12081045679),(1111,103916399657128),(1112,213310893555784),(1113,12081004697),(1114,1139547061005811899),(1117,9298275989428407902297),(1118,139100771664026),(1119,842269349062525062),(1120,1058448728581857446),(1121,270248416926547994),(1122,1414163272303042586),(1123,16779059407),(1124,9335137995815923720368),(1126,1139543211977187537),(1129,138555109933185),(1130,136355549806721),(1131,1117015865105063990),(1132,139104395567264),(1133,1135039057694302232),(1135,1013423729370775712),(1136,3247018808625516978190),(1137,15090724712026558668814),(1140,13208413754460270542886),(1142,1117019166458519654),(1143,1121528810581229622),(1145,999917329071677587),(1149,1035930179346415643),(1150,576490992228941846),(1151,1396163716932059174),(1153,8892371093803075444872),(1155,132503030833198),(1156,1080987070167130256),(1158,576493191587774490),(1159,94905289007684416478355482),(1160,136351657074840),(1162,6494024117452704669832),(1163,9298244509314483323049),(1164,1711436585998450748),(1165,562982392705556505),(1166,126456051392551),(1167,1085494515534741673),(1168,102815948341393),(1169,1135011022429847708),(1170,98967926169768),(1171,137451504312474),(1172,16624574905800796888285198),(1174,1918659564040838266886),(1175,32340684347767820887670790),(1176,1693423836756377685),(1177,1693419988130209817),(1178,1126003273486229651),(1180,38690090808156164995727385),(1183,170428262178838),(1184,103366106898592),(1185,132505379938511),(1186,13208332681418425950255),(1187,14020088509751603503133),(1188,1126029114626760843),(1189,56826413324833400558870668),(1191,139103053258848),(1195,67103316034431699526033555),(1196,4612194984015663063088),(1197,16107962497),(1198,96218677321870),(1199,8634076139976448901318),(1201,3416427),(1202,139100771729578),(1203,139104932855937),(1205,1085491220020134095),(1206,1139547610023583904),(1209,14020088508102268911676),(1210,132502963167313),(1211,69521425950599287017750671),(1213,15828342356412694454294),(1214,1139540462862303413),(1215,1080987069696835665),(1223,123709622509772),(1226,136904298930380),(1227,100616455241779),(1229,121510196502728),(1233,3837386676579804241942),(1234,14832787602),(1240,12148146336),(1241,1080963428049485968),(1242,6383294111765882896523),(1243,995412079573180603),(1245,9150431837357522288792),(1247,83568722632727),(1248,1130521717258764434),(1250,1013431976446238880),(1251,11879653422),(1254,977398780709625990),(1255,819734300642893839),(1257,1288077324331466777),(1261,1292566082363932698),(1262,1504246261309030414),(1263,9187491980683735875734),(1266,1135037413930541228),(1267,123709823770769),(1268,8486466127797655748697),(1269,13356005721448725102666),(1270,109412682498185),(1272,1121528813870252208),(1273,123709622419609),(1274,1013431426220679325),(1280,1040449725517127830),(1282,109960827576454),(1283,1013431972486389905),(1286,139103322103961),(1291,999913480378728583),(1299,11611119761),(1300,1067476821644869837),(1302,13208413754460270772294),(1303,136904701657257),(1305,1121530463808970968),(1307,71032878404550149388493005),(1313,1013431976244936864),(1314,1126002723126485146),(1315,1040450275608510671),(1317,1288072926284955665),(1318,8892344075504718160017),(1319,1013431975707648145),(1321,139104060407995),(1326,16711581868),(1327,2039980),(1329,76171551088751611135893706),(1336,132503701921952),(1339,75264524642109967228846280),(1342,544757697290793403921059741836),(1345,14020088512500718198876),(1346,999917878962192582),(1347,15772401851),(1348,132503768924305),(1349,132506990485703),(1351,12684951709),(1353,1630361895557636173),(1354,9150666051479267508390),(1355,9224214310052061986962),(1357,1058449279075721355),(1358,8892344075504718610592),(1360,1085491220020125856),(1361,122060220801225),(1362,9298244509318174744777),(1364,8560329705972183711912),(1365,136903762043084),(1367,9298280541963484373208),(1368,9187564045425740357849),(1373,9224218816401273946282),(1374,130304208887976),(1377,1612416766616059942),(1378,108208048433055081739894822),(1380,16980467934),(1384,1044962122311327951),(1385,69521425959608685430431946),(1386,1288129554824822810),(1387,1914088672484712518),(1389,9335174029561080512725),(1390,576504186167099414),(1394,16980091048),(1397,1288077325875019790),(1401,121510599155912),(1402,11879522449),(1403,1139513520800604305),(1404,9298244509318241714379),(1410,8523373161384344993938),(1412,1040449725315375251),(1417,67103352950442243128475794),(1418,623996742093032377854448730280),(1419,9335174021314206367904),(1422,1121520016837714127),(1423,1053939631262097546),(1424,1139548160517439669),(1426,116009685147786),(1428,96218408689806),(1430,1116992771535577142),(1431,224854087524358),(1432,123709890822301),(1433,1126002723327918234),(1434,9335178530961349058748),(1438,8486322025257252274310),(1440,896312544523829383),(1442,8892389111500186714283),(1443,8670987641421523443850),(1444,819740897712545817),(1445,8117409665079062012051),(1446,1040428282691272873),(1447,12685107368),(1448,1126003273486385299),(1451,128658364219558),(1452,968388282986668167),(1454,134702389682322),(1456,8191327264457341853834),(1459,9224214310052397531275),(1460,8523413684433464967302),(1461,132505178595344),(1462,170428262178854),(1463,8634085135073625366571),(1465,1040455773166624934),(1466,69823804979453883109982342),(1469,8855274904080005603375),(1470,1062978720112394410),(1471,626471412655433664724085383328),(1472,132506722099345),(1474,13060772240176380764199),(1476,127008760782983),(1480,8486511180284925698087),(1481,68010268703105896915665053),(1484,16913268865),(1488,139103993340111),(1491,113259361722383),(1495,1540279456911474743),(1496,10201341985),(1498,1080966175620202523),(1500,8486186851289478258711),(1501,12987016787981905813536),(1502,164378196393990),(1503,17531121683048928624328710),(1504,9224218816401273733266),(1505,56826413423925238221193362),(1508,9298240005716868702286),(1510,137451504312490),(1511,11745444009),(1513,6862977020473640075402),(1515,9224214305103185821742),(1519,136349643186265),(1521,123709286916241),(1522,1139543209359564969),(1523,126456052375686),(1525,68010268631032906560807060),(1527,138548934877277),(1529,76170628670472686065156252),(1530,56826413423925238221193367),(1532,435806883542358030672054009992),(1533,76473561182725831608721580),(1534,1139542659670909103),(1535,6899879516919020281999),(1536,96768768680078),(1537,995390085313699978),(1539,1053969871657287846),(1540,1126002722925281450),(1542,9298172445125053251740),(1543,138553498763357),(1548,1040455770549117063),(1550,1121528814205984944),(1551,12684861593),(1553,1080994218401956011),(1559,1117024664621359272),(1560,16912425077),(1562,1121523315976298665),(1566,9150548930945954291766),(1568,1117024664621293736),(1570,1117015867252736089),(1572,1080981022584717456),(1574,16443400338),(1578,74962256293718159898493070),(1579,8634076139426289926282),(1580,1135030261869674529),(1581,16711516328),(1583,896308694488260742),(1584,132503232192680),(1585,16174710961),(1587,131944684052497),(1588,68010268698602847581364384),(1590,927841582420713487),(1593,1126003273486483626),(1594,1612347497450889254),(1596,130304812941480),(1598,8744810635517526139046),(1604,96768767614991),(1605,9261323982526869790862),(1609,9298276032309361516649),(1621,10470252679),(1625,797232252337733780),(1626,9335169523759611076788),(1631,8633913996085943459883),(1633,1135039055613829232),(1638,8154420235271450837128),(1642,76473708756678421285134508),(1646,127005338452137),(1648,14967038030),(1649,8486430115490425069607),(1650,10469466139),(1653,170430141227046),(1655,15435915363),(1657,968358042658816138),(1658,544755279439118145865691332752),(1660,11544101013),(1661,1396172513293557807),(1663,1008919572671488015),(1664,222654258888719),(1665,1013431426757140633),(1666,103365838373009),(1676,1630397080600928330),(1677,98967926202513),(1678,1837537373954220104),(1680,9224218816401206624403),(1681,1914089222441812010),(1682,932341891634380939),(1685,132503232192687),(1686,1013428677307007121),(1690,103915929706649),(1692,11745337497),(1696,11879702681),(1697,792729753094307879),(1700,12013895848),(1701,9335137998015349260457),(1710,767614100285683728870908674075),(1715,1085495068646301872),(1721,139105000063157),(1725,98967322075281),(1726,936862535235256395),(1728,1139534415615631505),(1729,75264524615086170910752925),(1730,846775697267753105),(1732,170436516528166),(1734,1288129554824822798),(1736,136345952133207),(1737,1067475719784079514),(1739,96768164479022),(1741,792727003308638254),(1743,391843407506702362),(1744,14362787863),(1747,1121528813870096557),(1749,932341341542989959),(1752,702640709861343247),(1766,1080943082922696719),(1768,75566497648920365450494099),(1769,70730388542092227409985708),(1775,75566903472783638989717650),(1781,9298244509318241558704),(1783,767598389157479723068165505046),(1786,837755299107913761),(1787,13208350699117684908079),(1791,16644055137),(1796,9335178535360402374837),(1797,103365905424529),(1799,8855491099955487432747),(1800,98967926145169),(1801,1080963428250927248),(1802,927843781712404495),(1805,8855364976073895190575)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2500260 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17bc09f86ed0c31 0x4fc0f281ee827f 0x132430c413f8032 0x2e4401b42918bde) (w 0x24a201bc7830c4a 0xdc6e6879f0ace 0x1b42e540378f06 0xf74235803b041e)) (q (w 0x1f1c250803702e6 0x643ca815d03a2 0x1e7c31287988077 0xa44554803a87bb) (w 0x7b427c81eb10ae 0x294c218837f0b76 0x32d4166886b0bca 0x1c5413581890422))) (q (q (w 0xbfc0f78bc1000a 0x61409f80190bde 0x7ae2b7875e8077 0xcb40c6850f0acd) (w 0x189422d84bf0882 0x2e42148c0190a6a 0xa44220818d0a16 0x1f1c3ca863b07ba)) (q (w 0xec09087830032 0x7b427c813f10ae 0x21ac2f2837f02ba 0x84465a82cd0bde) (w 0xbfc00c81ef0312 0x1f6c39d87448077 0xec0bf87830f2a 0xdfc65a815d059a)))) (q (q (q (w 0x215c0f781d10422 0x4fc17f85ef0032 0x5a43f3403b8312 0xec52f42918e9e) (w 0xc8470989ba8863 0x18e46f744bf8032 0x564327865503a2 0x123c3ee44c9832e)) (q (w 0x26ec25d87d70fb6 0x311409f82ff0032 0xba229ac431042e 0x17643cb456f905a) (w 0x1e5410b88d504d6 0x1e542b780190862 0x14d40ae82ff0bde 0x64218821711aa))) (q (q (w 0x190c017884e8adf 0x1c445e862b03a2 0x11042648121007a 0x10f40598353001a) (w 0x1b040878111087e 0x1a2434588930c9a 0x1f843cc875f055a 0x57417f85ef1722)) (q (w 0x10c462285350f06 0x4fc00c87c7042e 0x2e043a2400d880a 0x188c49c802f8a26) (w 0x15bc3c18197001a 0x62a059c13f0f8e 0x43e5c081cd0976 0x43c3a780b30e91))))) (q (q (q (q (w 0x15bc218803b027e 0x21cc24a84d08167 0xab4220868b0246 0x24e403d876f0a36) (w 0x1ef43e184c902e6 0x2cc6718741096e 0x1e0c0ae82ff0bde 0x85c2188c450a6a)) (q (w 0x101409f80190f8e 0x17bc264400d801a 0xb447040b380e2 0x2cc3f7802d80e2) (w 0x3404b8181026e 0x14d43c1815d05fe 0x1f1c10b8431188a 0x2b72006c405027e))) (q (q (w 0x1d4a059c78311da 0xcbc21f86c307c6 0x1e0c0ae800d0166 0x85c2188c450a6a) (w 0x36202813f0f8e 0x1c43ac810f0e6d 0x343b084c900fe 0x57401d82ff0bde)) (q (w 0x4fc29a856f0f06 0x301a006c6b1080a 0x1a2c360843f065a 0x352c38e826b0556) (w 0xcb439240b38bde 0x31cc45a854b0a1a 0x73405988d519aa 0xbfc2f782610382)))) (q (q (q (w 0x1f3404d40b38032 0x18ec09087d50e2a 0x10c446a8c450bde 0x31143ca80b30076) (w 0x10c400686b102ba 0xec00c87c7027e 0x2cc0c584bb02fe 0x1f1c0bf8c450f2a)) (q (w 0x64218803b027e 0x1d1204dc6b1001a 0x37fc56e87dd005a 0x1e0c09b87d50eba) (w 0x13ec09f87c70302 0x26c0ae86b1001a 0x1f1c4df8431188a 0x11743ae402d8d62))) (q (q (w 0x4cc016409b887e 0x1a1c3c1402d8bde 0x235424e83210486 0x12ec0e881c7001a) (w 0xc8409f8b1f0a96 0x35cc5e6892700ae 0x10c400c89bb0bde 0x2732059c2ff005a)) (q (w 0x222c28684150676 0x12fc0068cab035a 0x249c02b8b1f0a96 0x12a42f78d73179a) (w 0x25418382a10632 0x26ec25d8321038e 0x4fc17f802d0032 0xec44780b30862)))))) (q (q (q (q (q (w 0x1e440ec8312801b 0x1e0c3b5873d0f3a 0x16dc0938712805b 0xee2db8db10c76) (w 0x133c707862516dd 0x1552059c78301aa 0x140c55040d58c4a 0x2aea087c095103a)) (q (w 0x4fe2f782ff0b9a 0x187c42a41ad8032 0x76411080b30f56 0x14843ec40b38fb2) (w 0x67623b819c8677 0xd4e2f782ff18e5 0xcee0e880190676 0xac20ddc1bb0f89))) (q (q (w 0x316c15844058596 0x1016538833b080a 0x10c63a8861d0e99 0x65413c826f125d) (w 0x127615682ab031e 0x643d1861d0f3d 0xcec2028066896f 0x235219dc7d90a42)) (q (w 0x4fe00c856d027e 0x56432a86390939 0x12ee075875c880b 0x6b60e881ad00cd) (w 0x643cf86210f41 0x25945a88dde897f 0xf642b585ef05fe 0x6409f817d035a)))) (q (q (q (w 0x101209fc33b03a2 0x1cfc07581ad80e2 0x2cc0be817f0eae 0x76400c813f197e) (w 0x4fe19d815d0fb2 0x2cc0bf81ad0e7d 0xcec0ae87d903b2 0x18e424e87d8835b)) (q (w 0x1c40ac8655080b 0x1fc224ec33b02ba 0x1d9a264c7e10c3e 0x234c0be87690c36) (w 0x14360be875c8a07 0x9ac090889d02a9 0x14860ae8965117a 0x14d600c84f901f9))) (q (q (w 0x37da2a5c61f0e8d 0x13e407e84c9005e 0x6415686891072 0x4fc46987d90442) (w 0x152c3a8402f8ab2 0x564113802e8a97 0x57420286550e46 0xcec0d6849d0a42)) (q (w 0x84380402f83a2 0x1274290802f02fe 0x4fc19d81d1035a 0x186c1a987a2805f) (w 0x6b600c80210f42 0x1e6446b861f11dd 0x6b600c8791035a 0x234c202c2cd0ed1))))) (q (q (q (q (w 0x187c166875e893b 0xd4c24ec8d3093a 0x6b401780eb0a1a 0x1f640ec833b027e) (w 0x1d5a1a9c01903a2 0x3ac1a980b302fa 0xcec09f81ad005e 0xbe0e887d903b2)) (q (w 0x37da059c0d50fc5 0x1e8a06ac84f1016 0x4fe00c87990c3e 0x6b6131825d1a91) (w 0x64087866d0f29 0xef45d3410f812a 0x15ec308433b80da 0x186c3d04353894a))) (q (q (w 0x1b1c075850d8f46 0x57401085030e02 0x12ec15545218032 0x1c411586770c72) (w 0x177c12d84310aab 0xb3425b824304d6 0x15ae0d683d9005e 0x15be00c82c5050d)) (q (w 0x5fc01183130df5 0xc4a2c8c15d02ee 0x32cc141802302c2 0x71c06680c30316) (w 0xac2c88285052e 0x90c01780190ade 0x223a141c56b035a 0x3400c89bb033a)))) (q (q (q (w 0x12ec36386fa833b 0x6740ae817d02fe 0x3220cec243097e 0x67416684751122) (w 0x17bc00681b70536 0x6b401780190506 0x6b44ad856b012a 0x205425782ba8193)) (q (w 0xa242f78dd0833b 0xa5c00c82870b82 0x6de11084cf035b 0x11ac0b980eb006d) (w 0x11342638aa90692 0x294c2f385e5089e 0x1449a8abd10d6 0x17bc00682030316))) (q (q (w 0x13e414382891122 0xf7416582cd03d6 0x88400c81b711aa 0xa5c190826b005e) (w 0x24d44ef40378192 0x22440d685ef001a 0xa5c00c82870512 0x1b643b241ad812a)) (q (w 0x6de2aa8071048e 0xde11081ad006d 0x140c03886d90a19 0x5fc0ae80190e02) (w 0x12dc0db8430835b 0x5f40bf81ad0042 0xcb46be41ad82ba 0x157c26489a30a86))))))) (q (q (q (q (q (q (w 0x217c37589f10a26 0x152c34483e91702 0x1fc03882ab0ab2 0x15b436c80eb00da) (w 0xb340f5813f11a6 0x6b40ae80b311a6 0xbc13580c90642 0xbfc1434037806e)) (q (w 0x6de14c80190193 0x6414382cb115d 0xa161ec82838532 0xda189c0710861) (w 0xa6400c80c9050a 0x6dc01b4285806e 0x62c17d8286836f 0x11ae1658b4e8693))) (q (q (w 0xd22141c283006d 0xd2601b82990032 0x1d82286c0190a19 0x1c9c2e1877702be) (w 0x359c0dd807f0976 0xbf4164850d039a 0xa0c1a4825f050e 0xa64135802f0032)) (q (w 0xa646318285006e 0x640648285006e 0x217a141c0370532 0x152c133826518f2) (w 0x234c03f80710ab2 0xdc14c81b704cb 0x369c26442858506 0xb443488317032e)))) (q (q (q (w 0xa1e09f88d305de 0xc5e3d5861f0f69 0x1c9c1a4c0eb0939 0xbc5a7825f0992) (w 0xa0c09f803704d6 0x132412f818a893b 0x1a441438197061a 0x6dc09f849d062e)) (q (w 0xa64177826b050a 0x6de14180b3006e 0xa6400c80c90ad9 0xde01b8283036e) (w 0x9dc16b86010d25 0x2af442f40c9832e 0x1c4090854b05ca 0x15dc32784410ab2))) (q (q (w 0x1a140f5831701d6 0xc840ae82c5059a 0x2cc2c68037005e 0xb2c09f81970bae) (w 0xd242df41b791a6 0x152c038813f07a2 0x1dfc30f87748507 0x974141818a850b)) (q (w 0x6dc121826304ce 0x21a0dbc13f032e 0x994327815d075a 0x14d426481b7032e) (w 0x3ac110802f11a6 0x1a3a132c13f03d6 0xa14141c12713b6 0x4fc17c8309062e))))) (q (q (q (q (w 0x6dc0f5826505de 0xbc46985350992 0x6de46982cd0442 0xbc00c80c90f2d) (w 0xaf2064c7a905de 0x1434380819700e2 0x9960ae80210a06 0xab2142c46b0191)) (q (w 0x8bc33b86390976 0x7346b381bb00ea 0x2d3c38081970592 0xbc06482850a1a) (w 0x186c3f74075836e 0x3f43eb40c98fe2 0x88403a801909f2 0xf943ad40758562))) (q (q (w 0x276c3544285898a 0xa1e038812702c2 0xb3416581cf0315 0xfdc0bf89b10562) (w 0x1b2a03ac1b700ea 0x99406441cf8986 0x97c190817f0042 0xa6603a81b7005e)) (q (w 0xaf6286827706d5 0xcb404c85af0375 0x122c28881110d8a 0x374c51484f908aa) (w 0x642c48329057a 0x63406480370442 0x1954325802f0c9e 0x3ac0ac86570d66)))) (q (q (q (w 0x2d5a04cc0710a1a 0x6ec1e085e9065a 0x63404c865b0b56 0x1c40758aa50c9e) (w 0x99428681ad0192 0x140c29089110e02 0x5f40bb817f0042 0xbc00c832102ba)) (q (w 0x1d614c8075036e 0xeea04cc0eb0ead 0x98c62d40c987ca 0x1d6158807504ba) (w 0x2a2c088c6030c31 0x254252888b12be 0x1d446687b900ea 0xd6c19d82f4835b))) (q (q (w 0x18344c7842d0f2a 0x169c121831d0af6 0x279c4b58d6702ba 0x6418a8a0d07ca) (w 0x6bc04a84cf005e 0x6de0d687b900ea 0x87429584f90d89 0x1be20ddc96b0032)) (q (w 0xcb404d86c307c6 0xca403a84cf12be 0x6ec3e387950916 0x279c4b5815d06ce) (w 0x1ee418a8a0d07ca 0x6404a81ad036e 0x6b603a84cf0442 0x1c720aac68102a9)))))) (q (q (q (q (q (w 0x132a0dbc5ef05fe 0x215c38e41bb899e 0x6ec03a421d8bde 0x15020d6c1ad0377) (w 0x65c279822f0dd2 0xc840be82ce84cb 0x6ec26782998032 0x1adc03a42bd80ea)) (q (w 0x1f6430387d685eb 0xc762af80190f2e 0x1e443d68e1504c9 0x232418e871d0f5e) (w 0xbc110801905ea 0x157c0d6839f006e 0x9960dd80750afa 0x263c00c85310f8d))) (q (q (w 0x139c3b987a905eb 0xc842cf815d02ee 0x9942f781af0c06 0x15ec0dd8095057a) (w 0xbcc3a9426580ea 0x18f433687970eba 0x645d3822b0cf6 0x2540d6839f005e)) (q (w 0x168c03a857b0376 0x99613282670486 0x174a15ec17f1511 0xc7659a860b1642) (w 0xc8414c84e312f9 0x133c18e81af0b4a 0xc760dd826500ea 0x8ac33d863d0575)))) (q (q (q (w 0x43c0ad433b974e 0x18f415d881502ba 0xbc5d3822b0cf6 0x12a425281ad073e) (w 0x90c15e81bb00ea 0x88401b821d0b56 0x99403a831d0376 0x5740bb833a821f)) (q (w 0x16ac121810f09d6 0x99415e821d063a 0xe7c01b802f0442 0x1d40dd8095035a) (w 0x4ca087c07515ca 0x1d408781cd035e 0x9dc0ce40758376 0xbc40a86df16f6))) (q (q (w 0x48438a410f80ea 0x1cf412386df005a 0xbc11080190f3e 0x1eaa016c075006e) (w 0x1dd201bc7b10c4a 0x256a099c77b0c4a 0xb3404c419d80ea 0x26600c802b0f22)) (q (w 0x6b63fb861d0fe5 0x1f7a0ddc0750fb5 0x18f4347426585b6 0x153c1238566857b) (w 0xbc00c822f0456 0x18946e6431d80ea 0x1a1219dc0710e8e 0x19d44b185410b1e))))) (q (q (q (q (w 0x175c42784f301aa 0x137c24181b281ab 0xc7c0e384d504d2 0x88403a81b3812a) (w 0x98462d4269833a 0x2e9a134c26904b6 0x367c08787c70d8a 0x88413b84f9024e)) (q (w 0xd2616587730032 0xb7434b82bd0eb9 0x91c06a42bd824e 0xaf43bd87770e72) (w 0x1d401782770692 0x5dc0bf82cd02ba 0x1b1a06ac2690642 0xbc39f8b7b0132))) (q (q (w 0x5fc0ae80d500ea 0x67410b82690642 0x35609384ae8133 0x1c5a0cec4af0d51) (w 0x10543a5824702d6 0x12a444589950ef2 0x1d43f9802f094a 0x2cc1668763012a)) (q (w 0x594363416b8132 0x5fc3964269848e 0x5ac07582690e96 0x1fcc04a82cd0ec6) (w 0x1d401780990166 0x2c5c6c0872c8133 0xb20b5c09502fe 0x1e0439e813702c2)))) (q (q (q (w 0xc82016c2210032 0x1dac0bb81378366 0xf740b58221005a 0x26604c801900ea) (w 0xf743b5816b0059 0x26418880750032 0x14443e58e1a805b 0x224c359831d0456)) (q (w 0xb5c3488695031a 0x1d401784f904ee 0x8ac2ca87da8367 0x224c03a8ba70366) (w 0xbc13b82d70d2a 0x6cc18d896c8367 0x6ce04c802d05de 0x1cfc0388161021d))) (q (q (w 0xb418882ff0eda 0xa1c3a5410f8132 0xbc08781b30ef2 0x43e04c831105de) (w 0x28bc03a833b0639 0x9dc16b86951126 0x13e408780370316 0xc3c1778075005e)) (q (w 0xb404c82ff0616 0x1a3c16481ea821f 0x9dc16b86970c7a 0xbc01b818b0266) (w 0xc2c18782ef00ea 0xb404c831105fe 0xb40b5810e805b 0x130413b819c805b)))))))) (q (q (q (q (q (q (q (w 0x8e01184bf0056 0xae1f387c913cd 0xb603a802d0965 0x10c425d8c670d8d) (w 0xbc0ae817d02fe 0x1d4016856d096e 0x243c43e866e806f 0x1fec5da87b10eca)) (q (w 0x1da414187b48133 0xbec02a80990c3a 0xc840c582ef061a 0xbc4d882cb059a) (w 0xb40d684b707b2 0x177a01bc03700ea 0x59438b405584b6 0x187402a8431080a))) (q (q (w 0xbc01b82430376 0x1d401684b707b2 0x1ec430e87b4805b 0x144c22a85ce805f) (w 0x1b046c1837b087e 0x1a24345847f1072 0x185c0cb832f055e 0x1f1c077802d0bda)) (q (w 0x9dc3eb87b90032 0x17c43d480190f2e 0x2abc23f4037805a 0x17b430b85271562) (w 0x28dc4ca4055805a 0xb401b83e510e2 0x13a201bc0550c2e 0x11d443888750aca)))) (q (q (q (w 0x19c30b8055006e 0x297201bc02d0bda 0x884033816b1366 0x154187813680ab) (w 0x156033816b0442 0x13dc0c5857507d5 0x135c26c8aaf058a 0xb2c2678619098a)) (q (w 0x9742ba81aa80eb 0x266165802d18b6 0x15404c807508fd 0xde3ae802d006e) (w 0xba02acac90059 0x18e40758a87127e 0xc4c07581590caa 0x5fc0ae802d00aa))) (q (q (w 0x1ac43ae80370042 0x15404a806680ab 0xac201bc0370042 0x56202ac037012a) (w 0xac203ac0eb112e 0xfdc2334037806e 0x154564409984ce 0xb201bc02d006e)) (q (w 0xdc16682b104e2 0xb42678b98805b 0xdc016895a806f 0x132a016c02d0996) (w 0x1b40114037842e 0x7045e7823f03a2 0x5dc0ae829917ca 0x132c01687830642))))) (q (q (q (q (w 0x12ec2204023806e 0x15417a879080ab 0x139c3b98019102a 0x12cc1a981af0b3e) (w 0x18342f68c7d031a 0xdc01182a10c22 0x5dc0be815d012a 0x132c01687830642)) (q (w 0x25408885aa8047 0x132c011832109c6 0x95c25940238966 0x8e01687830046) (w 0x1dcc0a3869b0f51 0x12f401bc0190f2e 0x43401182cd0032 0x15604a802d0f06))) (q (q (w 0xda086c2c50045 0x4340c588a702ee 0xb2c16680550bde 0x256c01687830046) (w 0x1561388023099e 0x8e02a89670045 0xc4401b405595ca 0x154164802305fe)) (q (w 0x37aa01bc2b10047 0x1d0a02ac3210d9e 0xc841658a5f1b4e 0xb3403a81ea821b) (w 0x8ec0c6803702ba 0x1e0c12b823d00da 0x434011813f005a 0x1e0c12b80370032)))) (q (q (q (w 0x840864075805a 0x1e0c00c825700ea 0x8c0338037005a 0x19c10685de80cf) (w 0x35433340758046 0x35603381d104ee 0x3540178019043d 0x236c0bb80d70976)) (q (w 0x1cc42b684b7059a 0x19c01b802300ea 0x297a017c02d0f06 0x19c01b8321041a) (w 0x1d6016878304ae 0x1b463a818d17a5 0x9dc34486d91072 0xc5c0f3815d127e))) (q (q (w 0x144c0f480b303ca 0x84460e84c90b52 0xb340f580eb04ae 0x4fc016878300ce) (w 0x8c01b80750042 0x297c01b4021805e 0xf2c05840218042 0xb6010882a8047)) (q (w 0x36c0a08c031695 0xbe0c4812f0602 0x57401785eb0a79 0x19e40a815a806f) (w 0x1d6010807f0dc5 0x2c60ae87d3010d 0x29f2059c20114b9 0x3561868321042a)))))) (q (q (q (q (q (w 0x31ca06bc0210e11 0x6430b82fb06fe 0x35429e80d6821b 0x92412e87831892) (w 0x1e5426e84d9098a 0x2b7206ac4c30032 0x246c3b740d78042 0x1f143ac87930f4a)) (q (w 0x1e0c41580b2821f 0xc3429e810f01ae 0x131408680d50642 0xb343ca84dd012a) (w 0x62c01084c30032 0x6c35040b38596 0x643ca883b0152 0x1b4033401b8986))) (q (q (w 0x864314863d0036 0x43412d8a270642 0x6416587950316 0xd8416684dd0986) (w 0x6e01080b3012a 0x1e5a033c0210c51 0x842db40a9855a 0x6e162801a8167)) (q (w 0xa740a5839519e9 0x14f437b40d5853e 0x62416180d50f2a 0xcb404d40d58032) (w 0x7340e087950a1e 0x43626180190592 0x143c19680e713b9 0x181431c80a9031a)))) (q (q (q (w 0x368401086290d6a 0x354086818b1882 0x13641e084f909ee 0xfc441d87c709ba) (w 0x18a431e86050d7e 0x8400d84c30032 0x2e9c41e878281cf 0x6342c5815300da)) (q (w 0x20ec26c80d50152 0x368431e86050c72 0x18a426e83f101ce 0x130c1e080190036) (w 0x363200dc021098a 0x2a601086290c7a 0x35616187351165 0x2a40b082f30ee6))) (q (q (w 0x1ee426187c700e6 0x64262801b1892 0x7b43be401b8e8a 0x48434c87728153) (w 0x185c2db872f02c2 0x13740398da10042 0x20ec3a284c30036 0x9dc11388fc8037)) (q (w 0x1342073c021121a 0x842ed410d8042 0x44601085dc821f 0x1662099c0210bf1) (w 0x842fd41378042 0x54e01084d2827f 0x16720cec0210999 0x8449841ab8042))))) (q (q (q (q (w 0x6ce01085c4835b 0x1b420ddc0210bb1 0x840d841e98042 0x7ae01085fc8363) (w 0x1812100c0210bfd 0x8430942198042 0x8ae0108614843f 0x18ea134c0210c69)) (q (w 0x8432042718042 0xa1e010865c8507 0x1a1a14cc0210cbd 0x8435542b18042) (w 0xb5e01086d2857b 0x1c1a17ac0210db9 0x84256430b8042 0xc4e01083aa861f))) (q (q (w 0x151a18bc021072d 0x84417431b8042 0xcee010890c863b 0x1cba1a4c0210a89) (w 0x8439243538042 0xd9e010863686b7 0x1e121b5c0210bc1 0x84125437b8042)) (q (w 0xe5e01083c48497 0x12821cfc0210761 0x8429943ab8042 0xec60108664875b) (w 0x9b2139c02104e5 0x8401d426d8042 0x13a400d84ee8043 0xee31c82188037)))) (q (q (q (w 0x245a02ac25700a9 0x22ec3f443c5830a 0xf662de81108797 0x2db21eec03b055d) (w 0x9dc0dd403b8076 0x8ac2798d2287d7 0x10563de87bf080b 0x8ac3758cef0a81)) (q (w 0x10c66c887d4885b 0x1f640e8855f0859 0x36c0a4443f8a9a 0xf8411887d08883) (w 0x11ae3b8850a87c3 0x6343d4803b0f2d 0x31f42d0850a8077 0x38607081488907))) (q (q (w 0x120c01dc1a70075 0x153410881fb09f2 0xb1455e41a7887e 0x7ec21f84f9186a) (w 0x3152241c54d0422 0x13e40d384830076 0x8440fd8053087e 0xc3c3ee403b8a9a)) (q (w 0xc2c3ea84e708aa 0xb0c0ae89ed0156 0x2af403388730642 0x142c289852b0b42) (w 0x185c07e81bf16d2 0x134001843f09f2 0x27940f882df00a6 0x17bc2c285890726))))))) (q (q (q (q (q (q (w 0x64108854d0076 0x139c08e8a9c8077 0x30c4088404d8c2e 0x86440c87dd0bde) (w 0x7f4235851307c2 0x17bc2c2843f09f2 0x8442a6803b03fe 0x216c56b822a8077)) (q (w 0xd2c21b832d0fb2 0x285c1948323064a 0xeec119872b0a26 0xf6c0fa81fd071a) (w 0x153401d86170b12 0x22a46d040538422 0x13460741a781ca 0x22ac35f81330136))) (q (q (w 0x69c0ac86530caa 0xdc3ef885b0b7a 0x17c3ee8abd0882 0x14c27d865907c2) (w 0xb8c16f82e109f2 0x1b404582330012 0x285c0ff81fd065a 0xe6c0fa83230776)) (q (w 0x162419483db071a 0x15342af861713ca 0x6ba01bc03b0422 0xec30b81f50b3e) (w 0x84401b85ef03fe 0x7d40ff40378a9a 0x308c2c283930bde 0x1534108803b006e)))) (q (q (q (w 0x5f425d40378c2e 0x1361f587968077 0x17e2f780538f52 0x17a099c0e50032) (w 0x10e421d85b9132e 0x115419684510f8e 0x1f5c279848f145a 0x1f6427c86170b16)) (q (w 0x1c0c11588390fb6 0x4cc2f687dd043e 0x4ce28a8c7480bf 0x17c0c68b6d0d61) (w 0x17bc3d482010d1a 0x69e166814680bf 0x9dc152805f0556 0x17bc3d482010d1a))) (q (q (w 0x6be35c840880bf 0xdea02fc05f0d61 0x121439e41bf84ee 0x7ee0be879483eb) (w 0x2d220ffca27111d 0x1d540b387990952 0x5840fa87988423 0x8ce10881f582c6)) (q (w 0x1dac25481690f31 0x7fc39e42a58466 0x844119876b054a 0x7fc0fa876a8423) (w 0x7d45a4875483eb 0x10bc5bf83208467 0x1e6404a8a4f0622 0x7d43aa823302ce))))) (q (q (q (q (w 0x2faa0fac21102ba 0x6c04a89f30232 0x5a418887550f32 0x1cf4108815d02ca) (w 0x5843b5421183ea 0x7d60fa873d0422 0xb24108c92110dd 0xa9600f80088467)) (q (w 0x1b9216fc4c307f1 0x1222191c17718d2 0xc8c59884a707be 0x2e4c00d432382ee) (w 0x13140bb83d5163a 0xd2e09382f4864b 0x11541c6c1b30fa9 0xe6e1f587a88727))) (q (q (w 0x1d0a1eac0710579 0x3332217c18503ca 0x58c3ea4439940a 0x71c67c443b8ee6) (w 0x39c1a9443f8642 0x11ae0af875c8883 0x59c4a744838ee6 0x301a245c75d0906)) (q (w 0x1a346758061031a 0xbdc3e38201059a 0x19b4035836306b2 0x122c0ae88d91116) (w 0x7d416084a5012a 0x223c24540618032 0x5ec245406180c2 0x8b2030c061012a)))) (q (q (q (w 0x9d4317818f048a 0x2e142da406b829e 0x1ac36a829516da 0xcec0e981d70c62) (w 0x3c40a6837b05ea 0x1a3438283eb01e6 0x9dc10082190cfa 0x5361e0828280d7)) (q (w 0x53e3ef85c90fb9 0x10120bdc4250819 0x91c1ea41d38ac2 0x7d617e832083af) (w 0x91602780590285 0x322a123c16d0b2d 0x40400f861904ae 0x24fc3d442f78196))) (q (q (w 0x195431c879706c7 0x641ce80e50df2 0x242417b8783150e 0x40400f8841077e) (w 0x111c54280cb0032 0xbde13e84c70886 0xefa1bdc16f0285 0x131c0048379005a)) (q (w 0x144024837a87ab 0xb040048379077e 0x39417b80f907aa 0x2a1421284290196) (w 0x9f42638443088e 0x9f40658cf285ef 0x1d7423087a886f3 0xa6414187df092e)))))) (q (q (q (q (q (w 0x1f5400580e504e2 0xbdc5ac83c1150e 0x32c00c83790202 0x1822005c27d098e) (w 0x17b456d8b730a92 0x1f545ef828286f7 0xfa41df800b06f6 0x4045ac801f0782)) (q (w 0x32c626801906f2 0x110c2238a85084a 0x2c9417b827d098e 0x2c1bc8bb08017) (w 0x131c17b827f0faa 0x3492005c27d088e 0x2dd4338808d0f9e 0x2cf213fc4f9098e))) (q (q (w 0x9fc0da808d0f9e 0x9c213fc4c716c2 0x2dd40da42f7902a 0x6d412a8d24836b) (w 0x242404283bf00b6 0x2d84012895f04fe 0xca400584f90032 0x131c2218447150a)) (q (w 0x1f3c120405b84fa 0x91c37b4085811a 0x1241df41b58df2 0x10ec024c143048a) (w 0x1ea20a1c1b502ba 0x4840ad879701ce 0x1e0c033863d0286 0x3940018101010a)))) (q (q (q (w 0x2a1421284290196 0x16c2638443088e 0x16e00c800b04fa 0x111c004801f0f15) (w 0x16c005827d098e 0x7c1df405b8196 0xca41be80cb0012 0x131c2218447150a)) (q (w 0x216005801f84fa 0x57421d81310091 0xc741e0895e81cf 0x122098c319181e) (w 0x9c40908131022a 0x214001810101ce 0xca4214842500b6 0x32c0728a85189a))) (q (q (w 0x111c22184c70032 0xa92005c00b04fa 0x269427340498196 0x2c13e8443098e) (w 0x154c30c405b8196 0x131c1df84c70482 0x2a1c0ae8020810b 0x2143c184e90dca)) (q (w 0xefc1ef83e71336 0x2c9400f8049077a 0x111c22184c701ca 0x225200fc00b04fa) (w 0x5f43db84ed084a 0x109408a801a8043 0x110c02d83e7112a 0xc080800b04fa))))) (q (q (q (q (w 0x2e0658019003e 0x6e17e86cd10cd 0x291c59e81e7111d 0x23400580030032) (w 0x11142388844803f 0x7e046801f098e 0xb343d888e90f65 0x1e5c0cb82af04ee)) (q (w 0x86436d86390fae 0x14440140498032 0x96c0a0814b04ba 0xc84089888f042a) (w 0x131c1918c1f02de 0x6400181070202 0x1124196804880b7 0x291c26380190036))) (q (q (w 0x7c3c1805901ca 0x41c005805b0202 0x50200fc0190006 0xc9c19580df183e) (w 0x1641bb804f003e 0x131c080816f00b6 0x45c00c8003020e 0x7e00c80030202)) (q (w 0x223a024cba706a5 0xc080816f136a 0xc08081130032 0x1243c1404f8032) (w 0x48407283528093 0x350411e4059809e 0x1e0c5d3805880b7 0x14402b801f00b6)))) (q (q (q (w 0x640018101009e 0xc08082c910d2 0x6940c5401f8032 0x14612e857e809f) (w 0x21a02bc0ef0559 0x15202cc0b303ea 0x15612b832105fe 0x16e3d5834b0ee9)) (q (w 0x1a7a042c3c51629 0x11d4005ca470016 0x2c40081c28197 0x2c236884481cf) (w 0x3482080c4c5067e 0x17c427c41078602 0x45602283368227 0x45e27e85510b71))) (q (q (w 0x10f2098c1850571 0xfe43a84143817a 0x115c0b381650fd2 0x1f1c072884282b7) (w 0x13f41a7810e834b 0xed4151410f8a36 0x2d1c4a48b66836b 0x6d407641e78c2e)) (q (w 0x6d60e8826881db 0x6417e86cd18e5 0x144c45287ec8483 0x20640888dcd057a) (w 0x92410c8cc30f06 0x904121818b0bde 0x1fe419082c90586 0x5bc16682fd0f3e))))))))) (q (q (q (q (q (q (q (q (w 0xc1405442418032 0x213442c80928153 0x91e27987f2848b 0x13a2134cd030cc1) (w 0x9a413ec4ed13ea 0x1314246417182e2 0x9fe19688de84d3 0x109a151c4c313bd)) (q (w 0x1c00f42a5898a 0xae60898c08803f 0xba04ac0951039 0x130c191402f800e) (w 0x7ee00c81fa8603 0x11fa18cc4c30b25 0xb24027431d9b06 0x2a60c480a8809f))) (q (q (w 0x3b2191c0191375 0xbfc10e40ed8bda 0xc9e2638668843b 0x1f52060c58d0181) (w 0x2c14005424b8496 0x1e641b6873c866f 0x3d4059434b8f3e 0x1d2c0df873e869f)) (q (w 0x18f40ab88270f02 0x223a1bbc78300ce 0x59c62c876905e2 0x7fc3b442f18fd2) (w 0x31640b4875102ce 0x11dc4e241678fd2 0x59c261815b0ed2 0x7fc62c416782ba)))) (q (q (q (w 0x130c1f6866c83ff 0x7fe0b3815d03fe 0x1da2178c4c305e1 0x7fe178815b03fe) (w 0xd941ac84631625 0x1b943368b310946 0x5840b4877f0fd2 0x1da440f81ff0ea2)) (q (w 0x5740b382f102b6 0x19c2d880a682b7 0x29e07781eb0376 0x1012077c1690e99) (w 0x2f9c11f416784e6 0x28ca0f5c01904aa 0x23020ffc1031556 0xaa2139c1e70a0a))) (q (q (w 0xb740e8823b031a 0xb7613b868b0d2e 0x1b43a2818d1651 0x2cc28082ad0f06) (w 0x4240a3879701ae 0x80434680670c7a 0xe941c082988213 0xbc603386b50786)) (q (w 0x4221acc42d0fb1 0xab2084cce10032 0x346c11f8365831a 0x1f7c3b9816d01ba) (w 0x124445884970932 0x9e415540dd883e 0x5443a280dd0c4e 0x1b4039807900fa))))) (q (q (q (q (w 0x3384084875d006a 0x484100868d0986 0x3cc07886ac81bb 0x37405982f1074a) (w 0xa0c03386b5083e 0x1f7206ecce10532 0x1d7406e84b9059a 0x6c43648ce10212)) (q (w 0x1d740bc823281bb 0x18343ef416d8212 0xd9c17785f70b76 0x5b43d48277118a) (w 0x185c21b87450812 0x107c24882010c7e 0x338452582830532 0x19c31e827101e2))) (q (q (w 0x3c403c86330d7a 0x374138815701e6 0x1e5c033863d19c2 0x21b40c540dd8032) (w 0x5b4129818a82db 0x79c0e8835882db 0x79e2af84f71012 0x185c6c9892702d9)) (q (w 0xf043a282590b56 0xe8468c84da82db 0x1f640b6812102ae 0x19c31e81e704e6) (w 0x157c2d6822b0dd6 0xf243a282590b56 0x136a0b6c4030782 0x18f40ab833b03a2)))) (q (q (q (w 0x34e467241e780ce 0x9640b687a903ce 0xf2435884030e8a 0x643ae803501ba) (w 0x338426184c70212 0x1f5206ec4c30faa 0x92443741098986 0x574164832102db)) (q (w 0x79e06e84c3006a 0x6346fa8ce51185 0x62c186820d0476 0xb2417785eb1362) (w 0x5b400c879702ba 0x4240f380350592 0x3720b6c0dd0986 0x3760b681091762))) (q (q (w 0x1ae00c806b0f2d 0x1ed2084c0dd07fd 0x10720b6c7b30b92 0x10ac57982630386) (w 0x2a84233847308ea 0x70e06e83e510e2 0x1cfa0f3c2df0905 0x1d22119c2fd07d6)) (q (w 0x33d41e083190a5e 0xa7c3a78beb0912 0x95c0c5874d058a 0x8cc1908243049e) (w 0x1e5c06e816501d6 0x1d740ae87d30032 0x2ec43ea81e70a7a 0x574513872083cf)))))) (q (q (q (q (q (w 0x60e68081828467 0x1645c8864919fd 0x1eac100868d055a 0x8cc0e681c107d6) (w 0x643cb815d01d6 0x79c3c18bb10eba 0x10fc0a0405985be 0xb9202ec30900ba)) (q (w 0x27405185f1041e 0x252c0838281014a 0x21fc02e800901b6 0x96c130818b0612) (w 0x30bc19e853880bb 0x6345c883450a1e 0x374100868d055a 0x1743ae80eb0032))) (q (q (w 0x99c16f818b058a 0x17612d82610f06 0x3ac02e83eb0f55 0x1e5c0ae805905be) (w 0x79c5d8875d0032 0x129c2c340598906 0x14f40ae80dd1662 0x45202ec059073a)) (q (w 0xe94247851f032a 0xaac15680bb13ba 0x3ac1a987410e9a 0x19c35a830f02ca) (w 0x2e9c21b82010d1a 0x115423a83c10f1a 0x17427484eb1542 0x16429e839d0602)))) (q (q (q (w 0x3743ae81e70f06 0x16600c879702ba 0x1e2202ecaa31661 0xbac04ec0dd08ee) (w 0x33ca051c15d00b2 0x13b41f6825501c6 0xd4a052c0dd08ee 0x17ca05dc4411c2a)) (q (w 0x2ec3c18619014a 0x34b41648211102a 0x2f8c1f680e511e6 0x29606e847709da) (w 0x28c06e84e900c2 0x1e5c0ae805908ee 0x3740518a070032 0x7c004406180b2))) (q (q (w 0x28e1648058803f 0x28c5478e0b00b1 0x1ae03587828177 0x2ee02c8af50175) (w 0x164164815d1b09 0x28e051818a81b7 0x16c6fa881505e9 0xbec00c879705de)) (q (w 0x36c05180bb00c2 0x16202dc0590586 0x5a43a540a38586 0x16407b801e8177) (w 0x7e030805b0582 0x7d206dcd350581 0x38e4478135042a 0x18c1998c5f12ad))))) (q (q (q (q (w 0x2406782c90316 0x5140a5804b01c6 0xb0402c815d01ba 0x307c051806100b6) (w 0x164030805b0582 0x11ec07c80328097 0x11ec1af84508067 0xb2401c40e381ba)) (q (w 0x7c02d805901c6 0x28c06d83208073 0x57402c806100b6 0x92403587aa81c7) (w 0x5040c5887f0fca 0x12c08f881f0732 0x38c63080db0582 0x57400f80390592))) (q (q (w 0x18402d80a300b2 0x1b2441b819c80d7 0x124407381b1091e 0x172439487c481b7) (w 0x318403580ef01b6 0x2bcc14884ab01c6 0xb24166845508f6 0x57400f8039023e)) (q (w 0x18402d82c100b2 0xe602584910146 0x25fc05486a30175 0x270455d406b8582) (w 0x2ee07c80050682 0x1ac2f180a907f9 0xb3412082910176 0x249412e8141026a)))) (q (q (q (w 0x124400c8243042a 0x28c447830d030a 0x57401984ab02b6 0x18402d82c10096) (w 0xc8402c803901f2 0x574160888f061a 0xce030805b00b2 0x7e02c80f9003d)) (q (w 0x36422680df0821 0x464030805b0582 0x7c06e80590066 0x263c02e84e8803f) (w 0x374229403381ba 0x12e11c87828073 0x1e0a02cc08b0f05 0xcc244405b84b2))) (q (q (w 0x17622c830e8067 0xaba030c07d165d 0x2cc346806d056a 0x25d4187406b8402) (w 0x4c143407d8506 0x1141a440a38022 0x21e43c140bb8086 0x37e0f2878281b7)) (q (w 0x1d7422d80dd0f8d 0x1b45eb40e38faa 0x9c405980d70242 0x37437840ef8c2e) (w 0x1cc3dc40f78eba 0x3bc0c540738e8a 0x643ca805281df 0x185c493405381ba))))))) (q (q (q (q (q (q (w 0x19c31e89d281f3 0x1e0a083c0dd0f8e 0x346c60041158a5a 0x203407787830e8a) (w 0x1b43cb87b90ea6 0x19c31e84c50166 0x14c083812101f2 0x37400c80538f2a)) (q (w 0x1cfa071c75d01c6 0x1e5c49f876d1af6 0x1a3400c82c50596 0xb9c0c540ef8402) (w 0x6ec13582c50596 0x59407780190f2e 0x42c07b815d02be 0x1e5a071c75d01c6))) (q (q (w 0x38c00c87dd014e 0x1e0a077c0dd0f8e 0xe243ef40f78ae2 0x3bc3ae40f98e32) (w 0xf41c2814281df 0x6cc360834d0026 0x19c1ad82710166 0x38c01ec3ad0faa)) (q (w 0x6406e87950f8e 0x14e00c80dd00a6 0x316a071c2490261 0xbcc0af8773144e) (w 0x3bc165805301de 0x38e00c80e280a7 0x24fa029c0530eb9 0x93421740ef81ea)))) (q (q (q (w 0x42e1e98282820f 0xb2430b887910dd 0x3d41cd411980a6 0x464098c797023f) (w 0x46606e80190f8e 0x37400c81310f8d 0x48415f88b28263 0xb0c41d807f06a6)) (q (w 0x221c3cb80f50262 0x14c08c8783006a 0xd606e80190f8e 0xa62029cda104e1) (w 0x9b43ec40dd981e 0x4c622a83388233 0x4d601a83b712bd 0x54a0a1c0350c31))) (q (q (w 0x7820a5c3c3092e 0x1ad40984153977a 0x804033828307c6 0xe5a098c3c9006a) (w 0x52c25c86a708be 0x2cc030827082b7 0x3cc078863280c3 0xb54157406180c2)) (q (w 0x61603c815682d3 0x29320cac4bb127d 0x11dc3e341c1806a 0xd44a183bc839b) (w 0xd437980c883c3 0x32601a83e506ba 0x7fc55585d50899 0x652081c0350206))))) (q (q (q (q (w 0x65610c863908ee 0x13a4372803b0ded 0xd419e888b03cb 0x79c0ca87a883cf) (w 0x12d20ffc0670c7a 0x13a44e28033084a 0xd4072803b089a 0xcc2b186f68067)) (q (w 0x6540b6420f806a 0x19c31e820f08aa 0x47c3e3416d83fe 0x643cb816d023f) (w 0x65601a81e482db 0x83a0f2c2df062d 0x1cfa0f3c47503ce 0x5dc28083eb07e6))) (q (q (w 0x1f1c07a86f70f72 0x5b4033863d03ce 0x2a3a0b6c6b1006a 0x1bdc3a284e10596) (w 0x1c4404b878303cf 0x25e033863d062e 0x6120ffc47d028d 0x1f7c0ad8061165e)) (q (w 0x18f40d886c90fba 0x640d3406180ce 0x21ba04bc097030b 0x5e404141a7914e) (w 0x1a9c22f81ac8107 0x1fc03a82f1165e 0x4c43a280830f06 0x1ee40a384b900c2)))) (q (q (q (w 0x3cc3e387dd0faa 0x5b400c83eb01ea 0x25c0d8870f0d92 0x51a030c6b10f52) (w 0x18f415d80191a72 0x394421806d00ce 0x20e03080f50f8e 0xdc42d983111861)) (q (w 0x20c193809109e2 0xc043ea81b30922 0x18f438282bb0fba 0x8640038b09018a) (w 0x6419b83f500ce 0x2804211840108aa 0x1f1c421806d0016 0x20e03080e501ea))) (q (q (w 0x11541de814d0fa9 0xd4005833f0202 0x29c49f87568123 0x5dc0b8827d08aa) (w 0x1f7440a82190c72 0x116401e4097806a 0x1f1c04b87c70faa 0x9c403687dd0122)) (q (w 0x20e04180610166 0x3d43e381ff0015 0xc940bb83f28123 0x2441b14097806a) (w 0x86431c80610032 0x11bc0cf40618106 0x1ac2041c0350016 0xa2c499406180c2)))))) (q (q (q (q (q (w 0x1f743ae87df0b7a 0x34e440a4091828e 0x9ec0bb8228814f 0x3e2062c03507ca) (w 0x5c43ae893f0d1a 0x9dc3ef81250ee6 0x3e618a803501ea 0xce01984770975)) (q (w 0x3be10c863901dd 0x1e5c00f81018f8e 0x1ea400c8061024b 0x64077879680c3) (w 0x62a077c01f0f8e 0xb3416582c50162 0x4c6045802a8163 0xbcc3a281710435))) (q (q (w 0xd40b8414d806a 0x6404b881482db 0x1d1404b821a833f 0x1db20d9c019035b) (w 0x5940b087570816 0x3d40dd416582ba 0x1f7a107c01f0f8e 0x214429f41198232)) (q (w 0x24746ae4211902a 0x1ac40dfc277037e 0x86410086390cfa 0x1f640ec80610032) (w 0x2d0459e42158f06 0x24b210dc035077e 0x45c05c82950a32 0x1b6c16c85b90b6a)))) (q (q (q (w 0x80431f82190e0a 0x106c204411781ca 0x150a114c5b90b6a 0xa645dd82d306e6) (w 0x1b243578d1d05b6 0x87c4b181b10e3e 0x23a43ee42338ac2 0x2cc037801303ce)) (q (w 0x8cc59780f30336 0x1f6c3ef8561020a 0x1f543ec812b0fae 0x18f40d886f5042a) (w 0x1ac410c86db00ce 0x64c3ee401380c2 0xa5408b862f03fe 0x81c0ee85b504ea))) (q (q (w 0xbd413b833b09e6 0x3cc10c87050db6 0xdb4040406f84e2 0x18cc3228d1d1776) (w 0x6403740818c5a 0x1f1c3eb87db0fb2 0x19c31e80130d4a 0x2a4a009c0610d62)) (q (w 0x157c082849f09e6 0x194248841f0c1e 0xc44270874506da 0x17c3eb87db102a) (w 0x6c437a86c9024e 0x17d4030821f12c6 0x435d822880bf 0x9dc19d84f303ba))))) (q (q (q (q (w 0x18f435282190e0a 0x9c407980f100ce 0x1ac4009805f0fae 0x8543ea87d900c2) (w 0x1843eb400181de 0x20428b81aa8027 0x79c008822507ae 0x8840c280b3055e)) (q (w 0x18f40d886f50d92 0x9dc10c863900ce 0x4444780908023 0x4ac00080e30032) (w 0x1f6c03080130252 0x2b2400c87970fbe 0x463ea80350002 0x3c401f820702a5))) (q (q (w 0x3e00782f50676 0x1e5a009c63d02ae 0x9c431e8157001e 0x429d801900ce) (w 0x2db2000c0110442 0x18e43c18019123a 0x2db2007c0610432 0x40074011844e)) (q (w 0xfe232810a8003 0xc4a000c0010d61 0x202fc19702d2 0x1d82000c019024a) (w 0x8a427988fb1a72 0x3cc0758b2f0d7a 0x4a413b806101ea 0x1ac24082ae80cb)))) (q (q (q (w 0x86431c870500ca 0x43ec827704ae 0x1b40da823c80cb 0x19416e863d02ae) (w 0x1ac4000825704ee 0x1ae053814680cb 0xd41f4808b0ffd 0x76400c81be80df)) (q (w 0x80433e82190c72 0x194358878300c2 0x6403540658fb2 0x2cc64482ae80d7) (w 0x9dc03582190c72 0xb72035c00104ae 0x19429d81550026 0x1ac00082570442))) (q (q (w 0x33ec27a40018d62 0x2cbc36b86bd0452 0x18e4094827701e6 0xaba009c2190e0a) (w 0x4a035c783123a 0x86431c806b01ea 0x4e13b87830a76 0x18f431c801102ad)) (q (w 0x1e0c03382190676 0x18403280010026 0x600c87970032 0x64000820f0f2d) (w 0x1ea400c879704ee 0x3cc07882b28003 0x18c419a401181ea 0xc4c15e8043040a)))))))) (q (q (q (q (q (q (w 0x4e07880f302a2 0x1e40ab80450dfd 0x1e0c0098074808b 0x1ae1a0843880cb) (w 0x2fcc010844f181a 0x5c43db80a508ee 0x12ec01d87c7141a 0x1e4400080e501ea)) (q (w 0x123a03cc0350032 0xc040b887b30f4e 0x403c86f7012e 0x64033863d0f5a) (w 0x21ba040c03500c2 0x184045c2c901c6 0x19400c87910976 0x1e4403087ad0a76))) (q (q (w 0x68420740658032 0x5fc12a8d0501c6 0x1b43c1873f03d6 0x19405980d70a02) (w 0x19c31e80810f4a 0x1963d880610002 0xf7c44a806b089d 0x11dc27684e90042)) (q (w 0x12ec01d87c70262 0xd4072800101ea 0x418088148043 0x1d7422e848e80d7) (w 0x2063ed87d70fba 0x194007808b0975 0x3e00c879700c2 0x19400780190099)))) (q (q (q (w 0x359c5a28732801f 0xd41f2801904ae 0x5dc3e481c0809b 0x18f440a806d0df2) (w 0x1e0c03382710166 0x41f28079009a 0x51a032c061001e 0x3c1f2866d0032)) (q (w 0x1f1a03cc0350002 0x1ac3ee817701f2 0x6440a8797033e 0x1e4138406b8002) (w 0x196007806500d6 0x2df412e82a503f1 0x15cc1ba804d0b56 0x41f2806100ca))) (q (q (w 0x79417b404d801e 0x13dc07680010066 0x404007804d00c2 0x3e00c87970f52) (w 0x1363cb801f023d 0x262007c019001e 0x59439f4065806a 0x1e94011873e80d7)) (q (w 0x2043e340238f5a 0x25c0b8830100f3 0xd403080010032 0x12ec07a81cc8103) (w 0x34b413886b10117 0xdda048c8150002 0x6400782710042 0x8640a80190f2e))))) (q (q (q (q (w 0x82048c0810122 0x204048800102fe 0x1dcc4f9846a8043 0x7a419683b90716) (w 0xf9c69689e708aa 0x20541a9806d02ba 0x7c3e3879701ea 0x840a680010032)) (q (w 0x1e2010c0010102 0x5dc16f8a0707e6 0x1e601a80610002 0x12ec07a809d0f8d) (w 0x40bb80190f2e 0x2060108079062e 0x1ec403580230f05 0x8e00f87c700c2))) (q (q (w 0x1245d3805f0fad 0x126100868d0f06 0x8c0248d3905e5 0x7c3e380f500f2) (w 0x18400c87970102 0x2943e340238042 0x9c425d80f5090a 0x1e5c01188150002)) (q (w 0x69c25a40498032 0x13b44e282c91892 0x12ec0458377032a 0x6403382710c7a) (w 0x2054010800f0002 0x1e5c01a80490046 0xec13840498032 0x12401dc7970002)))) (q (q (q (w 0x12601188150032 0x248c156820d1a85 0x385202fcd0504aa 0x57402f87830232) (w 0xd4c03682010d1a 0x7c40a87c701ea 0x17e00780190f2e 0x72c4ae891517f1)) (q (w 0x954453829d059e 0x121410887831a0a 0x574010805f02d6 0xd4c03680670c7a) (w 0x8c40a87c701ea 0x640248797003e 0x3d41a980730002 0x12400f87c70f2e))) (q (q (w 0x640108023102a 0x108414e82ce8043 0x99c0e083210952 0xc7413d801907ee) (w 0x312011c03502ee 0xd40bb831d0602 0x12417983168093 0x1e5c13d84bb0046)) (q (w 0x840008019001e 0x1940004023806a 0xecc56940498042 0x21c427581350f92) (w 0x17e01a83e50386 0x333421c801d0895 0x21d404a8bf3084a 0x12ec3e3863d032a)))))) (q (q (q (q (w 0xdac03380e50116 0x8c40a801904e2 0x3c000802100be 0x1e5c01a804900c2) (w 0x600c804d0032 0x2054000815d0075 0x1f0a000c0190046 0x203a007c7bd079e)) (q (w 0x20a00ec4550016 0x303c086402188f2 0x1142011c06710e6 0xd4276403b806a) (w 0x13601a83bc8093 0xeea030c03509d1 0xd4226406b806a 0x1e601a8a1680e7))) (q (q (w 0x25da040c0350cc5 0xd45434083806a 0x24601a8b608117 0xd7204ac0350685) (w 0xd462b4097806a 0x27601a8a428133 0xc1a052c0350f15 0xd41f940a7806a)) (q (w 0x35e01a83b0818b 0x1e1a071c0350f9d 0xd413e40ed806a 0x7600e8c44806b) (w 0x1e0a077c2550f05 0x23c3c140f983e6 0x4060d48782811f 0x7f2085c2570f05)))) (q (q (w 0x7c43c141178442 0x47e11b87828233 0x1e0a046c08d0f05 0x9443c141258346) (w 0x4a61188782824f 0x1e0a095c2490f05 0x25743c141358dfa 0x54e1108aa8829b)) (q (w 0x1e0a0aacb3d0f05 0x8845b4416596ce 0x5ae1108b7482d3 0x1e0a0b8c8ad0f05) (w 0x177969a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,186),(5,127008090284239),(6,16980295867),(7,916151800548438126794470178866),(8,2878016373708214689802),(9,32040334510305875408936983),(12,183),(13,6899902025021552533650),(14,9150593980686123450457),(15,1761313),(16,1121523315238363278),(17,9298167905234562252832),(19,5111761502069724527681245322559536),(21,1013423726350442638),(22,9596829718),(23,6899897523071393882256),(25,1135030815584346135),(26,1013428677307007133),(27,16846266539),(28,118211594469526),(29,118761685827734),(30,1008854700881346582),(31,544997683828957216),(34,100955857984391787460165643),(36,123709555343520),(37,792727004046802990),(38,114363102445710),(39,98967791837337),(40,132505111470253),(41,117659958247450),(42,1085496165607530656),(43,1396163716931960857),(44,113809185431598),(45,132503030603822),(46,66527433597015),(47,8892384612299746959520),(48,123709823844512),(50,132506251952273),(51,428),(53,114363102478478),(55,8892262988718240293009),(57,118761685926038),(58,43433863675930),(60,114363102478471),(62,8892123343589384847392),(64,2072763),(65,8486470663288824971407),(66,76171477306278366437310636),(67,123155772538913),(69,1925307),(70,113809051181102),(71,113809051148334),(72,972895730300936330),(73,113259563843727),(74,1040445877024571527),(75,9298244509316563935374),(76,1053956125748215946),(77,12618689922693643943958),(78,123709354016928),(79,1000363755068018761908720402476),(80,96768432914478),(81,58830784421895),(82,1053956125546889354),(83,9150666052578712027296),(84,1058448728984494237),(86,9298217485518434066574),(87,774711505354620961),(88,136904231477281),(89,2147663886),(93,58830448975883),(94,28110587807869520008265734),(96,7464550726651088202417856934846512),(98,1121520013012082833),(100,623996742093032377857737351310),(101,1121523315909517519),(105,529901812135089093925043077267),(106,132506251927705),(107,62871780058454819286024214),(109,137451504246830),(110,9298167905234562187296),(111,102815948431406),(112,66498779238556251163148428),(113,1053956125547126926),(115,1040453024387555530),(116,1062978719843836079),(118,8855450581309045489808),(119,11879456814),(123,9150666051479267237934),(124,129205167022126),(125,9261387053816064991401),(126,623997044324487282064853745838),(127,8486434621845811880075),(128,127004801294382),(129,623997044324473762466791555222),(130,13577312604388663763017),(131,8892366574258851537069),(132,14429577351),(133,16174686254),(134,1585320401323098144),(135,113652235457531251960594505),(136,206716307144808),(137,16846184635),(138,1121523314097201198),(139,1053936882281431087),(140,102815813951534),(143,94019452526638),(145,224852074258438),(146,127004935774254),(147,97318121644078),(148,97318256042030),(149,11879686190),(150,2139948428184489377798),(152,1013423727357198481),(153,13208413754460539248678),(154,103915459821614),(155,1657386792527921200),(159,1711436585663037500),(161,250),(163,12215058455),(165,12987070831176561827872),(166,93469830922286),(167,16913465432),(169,8560329705972183662639),(170,8486322022506594091054),(171,157232310468622),(172,157232310435854),(173,123323420671536547729367072),(178,9224214310050988122158),(179,37480648475195075696345126),(180,8523413684433464639535),(181,69823804979453883109654575),(182,123708950945945),(184,12081045550),(187,1040428282355720238),(189,14832812243),(193,1918673077040220094479),(200,1085462629361762350),(201,13208413748962376736809),(206,1585320401323098192),(210,1040445322906222615),(214,9187491972435183534113),(215,1751947539684941842),(216,413),(217,1121520016166092833),(219,9335106446426121814188),(220,891425031574052344718489616454),(221,3691397142),(228,1040455770481967273),(231,1121520016703488160),(233,563012083009773610),(235,508963386433069073),(240,1085484072321990798),(247,1139513522277163178),(250,102816149667997),(253,123709420740631),(256,432),(257,1139547607473242282),(267,16980385979),(268,420),(269,69520872489714885332385934),(270,9335137997462640672942),(277,424),(282,76171514195260714602135752),(290,8670897558982810214547),(291,1080992560946405475),(293,136354475475036),(303,1135039612953878697),(306,14020660535082456154172),(308,1013430876330262673),(312,2147696662),(314,213858702778378),(319,1013423729370464327),(322,1085491219147391136),(323,58830784872486),(329,842268247806033966),(332,53332488618016),(337,1121520016703504534),(344,26391433527334),(347,1135039062928728152),(348,1022419931495760042),(350,463901001410535438),(352,123155772473377),(363,871584749913088801011032358944),(377,10201727009),(385,108208011521562439939965007),(389,106394622638973023098249248),(393,463901001343385614),(397,72544035498868367010684970),(401,1116996073761800344),(408,1053968768856514614),(419,8523413693231168536710),(420,58830449360938),(421,871582331471045670604538036256),(423,47832447057934),(425,1745010702),(426,12987070831177165439005),(429,48384350666774),(432,138555176919241),(434,170435509936150),(435,7785300018),(436,14027415695),(447,103366174007456),(449,14020088512495348850715),(452,1693422187488927769),(454,123151477047328),(455,111611974221965),(456,8265136755452319170704),(457,123159865688096),(462,123155504037921),(463,7464550728467797728579036809797680),(467,3210107309380807507974),(468,1080977167783157775),(469,128658296438834),(471,75264524642109966758838415),(483,4612194978516896579613),(485,9298276029012705771609),(486,15053052124237174284313),(488,123157450194977),(492,206716575621224),(494,30239925518358),(496,623997044324487282064853688491),(497,3547423),(503,13824811023),(504,132506252378321),(510,9298240005718076661856),(514,59380809392170),(515,563016481458970684),(521,1612416773058781282),(522,8634112167667311427626),(524,1121528813870252205),(534,126451085828138),(536,136354474958935),(537,132503701790865),(541,15033663521),(542,1540279456911474710),(564,1139543212648005808),(586,1837521980522823709),(589,563003285104230429),(591,4575211411229903487004),(600,138553499295900),(604,12987052816778052313120),(605,10200997911),(654,563003285641101341),(658,1010267275345448851108805279782),(667,623997346519053198421952430221),(670,85772108693537),(683,9298240006267967332527),(685,896344759624742151614636867626),(700,132506923262127),(704,1135043459364593742),(705,1540331134025130054),(709,1117024664487215270),(717,9298276029012973977660),(739,1711506404986814524),(740,8389599320),(746,138554908500148),(753,68727597793372),(757,102816149667993),(792,222652312666118),(793,224851335921670),(796,3449143),(798,3514655),(803,563012083009781840),(808,111230326070596808081154095),(813,72846488427326089379152024),(821,3186987),(823,1288059731944095769),(825,9150666051479267893455),(828,508960090113040416),(830,3547439),(831,17531416866987303042629638),(833,68727597662268),(838,3547447),(846,927841588460568591),(850,1288077325875019802),(858,3514703),(864,3514711),(866,69823804979453883109982376),(883,12618608822715979259926),(885,3481963),(889,623996742093032377856596467912),(898,3449203),(901,916151800548483178192161341490),(902,623996742093032377856596476104),(906,139100771729562),(909,842270997390508185),(910,75566497648920365718945964),(917,9298244509318241452204),(921,8597218666330316988586),(967,1058448728716075162),(970,117659959230487),(1026,1117021358502240355),(1027,96768433111086),(1028,72846525437937515333279914),(1032,9150666047626010296409),(1033,93469629595694),(1043,1288055334098911249),(1044,9150666051479267770566),(1052,3481959),(1064,1288072927291588630),(1065,102816082534545),(1067,139105000104109),(1072,132506722082992),(1081,3514721),(1083,1126002722589614234),(1088,86322065752122),(1089,3099395317540793450536),(1095,1409177),(1096,116010692018355),(1097,3481903),(1101,76171182131347188388020378),(1106,9261310487121888723118),(1112,213310893555784),(1118,139100771664026),(1119,842269349062525062),(1123,16779059407),(1137,15090724712026558668814),(1151,1396163716932059174),(1153,8892371093803075444872),(1155,132503030833198),(1164,1711436585998450748),(1166,126456051392551),(1167,1085494515534741673),(1168,102815948341393),(1171,137451504312474),(1174,1918659564040838266886),(1175,32340684347767820887670790),(1184,103366106898592),(1185,132505379938511),(1186,13208332681418425950255),(1187,14020088509751603503133),(1188,1126029114626760843),(1196,4612194984015663063088),(1202,139100771729578),(1209,14020088508102268911676),(1213,15828342356412694454294),(1223,123709622509772),(1226,136904298930380),(1240,12148146336),(1243,995412079573180603),(1247,83568722632727),(1248,1130521717258764434),(1251,11879653422),(1255,819734300642893839),(1268,8486466127797655748697),(1269,13356005721448725102666),(1280,1040449725517127830),(1299,11611119761),(1302,13208413754460270772294),(1314,1126002723126485146),(1326,16711581868),(1327,2039980),(1329,76171551088751611135893706),(1336,132503701921952),(1339,75264524642109967228846280),(1345,14020088512500718198876),(1351,12684951709),(1354,9150666051479267508390),(1355,9224214310052061986962),(1357,1058449279075721355),(1365,136903762043084),(1373,9224218816401273946282),(1377,1612416766616059942),(1378,108208048433055081739894822),(1384,1044962122311327951),(1386,1288129554824822810),(1397,1288077325875019790),(1403,1139513520800604305),(1404,9298244509318241714379),(1418,623996742093032377854448730280),(1430,1116992771535577142),(1433,1126002723327918234),(1443,8670987641421523443850),(1447,12685107368),(1448,1126003273486385299),(1454,134702389682322),(1461,132505178595344),(1465,1040455773166624934),(1472,132506722099345),(1476,127008760782983),(1488,139103993340111),(1491,113259361722383),(1495,1540279456911474743),(1500,8486186851289478258711),(1501,12987016787981905813536),(1502,164378196393990),(1503,17531121683048928624328710),(1505,56826413423925238221193362),(1508,9298240005716868702286),(1527,138548934877277),(1530,56826413423925238221193367),(1533,76473561182725831608721580),(1534,1139542659670909103),(1535,6899879516919020281999),(1543,138553498763357),(1548,1040455770549117063),(1562,1121523315976298665),(1566,9150548930945954291766),(1578,74962256293718159898493070),(1581,16711516328),(1585,16174710961),(1590,927841582420713487),(1593,1126003273486483626),(1609,9298276032309361516649),(1633,1135039055613829232),(1642,76473708756678421285134508),(1646,127005338452137),(1653,170430141227046),(1663,1008919572671488015),(1666,103365838373009),(1678,1837537373954220104),(1685,132503232192687),(1715,1085495068646301872),(1732,170436516528166),(1739,96768164479022),(1741,792727003308638254),(1744,14362787863),(1747,1121528813870096557),(1749,932341341542989959),(1787,13208350699117684908079),(1796,9335178535360402374837),(1797,103365905424529),(1800,98967926145169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2500260 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1e0a0c2cbfd0f05 0x2ffc3c14195968e 0x67e15c87828337 0x3f20d0cdab0f05) (w 0x34143c140fd8442 0x69e61a87828347 0x1e0a0d4c7330f05 0x214c3c141ab8f1e)) (q (w 0x6fe2bc8782836b 0x1e0a0e0c2210e39 0x88445240e981d2 0x72e48f87828387) (w 0x1e0a0e6cd2b0f05 0x88436241c98392 0x77660c878283b3 0x1e0a07fc0ff0f05))) (q (q (w 0x2b43c141e58aae 0x79e110821c815b 0x6da0f4c8090f05 0x22fc3c141b78442) (w 0x13e027878283d7 0x1e0a0f8cc550f05 0xf843c14107820e 0x15602a878283e7)) (q (w 0x1e0a0fcc2450f05 0x1bc3c141fd99ba 0x7fe10d878280df 0x1e0a058c0b10f05) (w 0x7c3e341318262 0x3160ba80c4840f 0x1840bac3610469 0x1ba0e7c475039e)))) (q (q (q (w 0x91c3f6405b80b6 0xcb45618af880df 0x7864a181e100d6 0x220a106caf900d5) (w 0x27a4373420f8ad2 0x26c3dc832f0fba 0x1b9c19789e88423 0x19a10ac7b90136)) (q (w 0x14743e2421b92f6 0x210ec7bb0ede 0x37c66a421f85a2 0x2fea110c00105fe) (w 0x7bc4b28b5116ba 0x89600082ff0442 0x2eec1d188e30929 0x1fbc0e987fc844f))) (q (q (w 0x28b411387a28453 0x13cc0e9855b0692 0x8041f181b10d92 0xfc11586eb1072) (w 0x1fc41e387bc844f 0x238a113c2270463 0x56c24d83490742 0x1e7c3e087fb00de)) (q (w 0xf8c0d886c9044e 0x8a43fc415b8402 0x1f841fe8404844f 0x16412180c08453) (w 0x4cc0c68813100e 0x2d405d8bbe8467 0x12c03681570166 0x63400b8243040a))))) (q (q (q (q (w 0x14540998a2d073e 0xf8c0d886f509e6 0x87c11588390402 0x83a00bc15b0462) (w 0x64c137894708be 0x330c0a584b906aa 0x1fb43fd806f0e16 0x1b2400b879f0f82)) (q (w 0x8ac41c81b10e3e 0x200bc2190e0a 0x8a43f1404b8406 0x83e14080008407) (w 0x2114c2f90001 0x7b400042318be2 0x7de0fb800083db 0x207cc0f90001))) (q (q (w 0xbf4000423585c6 0x4be0978000846f 0x211cc2e90001 0xbb4000423b8bde) (w 0x8fe1728000847b 0x77a0f1c21f03c5 0x37c00041df843e 0x46608c800081bf)) (q (w 0x2120c2ff0001 0xb84000424585f6 0x9261828000848f 0x2126c21f1101) (w 0x204000424f936e 0x94653880008103 0x2129ca9b0001 0x226c000408b8116)))) (q (q (q (w 0x5960b2800084ab 0x212bc8bd0001 0x2fd40004185830a 0x96e5e1800084b3) (w 0x20cac1950001 0x66c000425d924e 0x9b65a780008337 0x4b20cfc19f0001)) (q (w 0xa4c000412d843e 0x9de490800084e7 0x213dcc730001 0x6ac000427d9576) (w 0x3ee07d80008357 0x20dac1b50001 0x2914000428190ee 0x6fe0df80008507))) (q (q (w 0x20e0c1c10001 0x70c00040e981d2 0x36e06d80008387 0x2145ca970001) (w 0x85c00041ef83de 0xa462198000842f 0x2149c5eb0001 0x1c5400042958e36)) (q (w 0x3fe07f8000854b 0x2155c21f0cfd 0x2b400041e583ca 0x360068000815b) (w 0x20f3c1e70001 0x2ccc000402f805e 0x6de0db8000855f 0x20f5c1eb0001)))))) (q (q (q (q (q (w 0x41c000401b8036 0xace57b8000820f 0x20fac1f50001 0x44c000405580aa) (w 0x2a605480008227 0x4a000c1f90001 0x5340c54013843e 0x2e419885b8829b)) (q (w 0x16ca05bc0f1016e 0x2e619887a3165a 0x2920fcc8050fdd 0x2fbc2e340a58052) (w 0x6c438f82ef046e 0x740e983ca843f 0x89c15b888f1022 0x3043eb401d83a2))) (q (q (w 0x30612180ef0fb6 0x79406f801d0fb1 0x74c3d1401d89ee 0x20400e42b58f36) (w 0xe1c2b0849e803b 0x2eec01f842d08be 0x1b24385800f0cf2 0x89c10c87050362)) (q (w 0x5bc0b9830a807f 0xa540da830a856f 0x56c3b9803f04d6 0x13dc0f281b10d92) (w 0x368410d4295844e 0xae600f820708b2 0x80c3ec8227052a 0x74400e84f703ca)))) (q (q (q (w 0x8cc3eb401d8102 0x1f643ea82038fb6 0x20e43ee84f703ca 0x8ce0d886f50456) (w 0x68c1358243004d 0x8dc15b823f0642 0x6c436480170ee6 0xae43ee84f703ca)) (q (w 0x13dc0f287d90faa 0x20400e82330fba 0x9e11a8142803b 0x61413e41a3803a) (w 0x8c427b81e50482 0x89611d8224830b 0x1bd43ee87d90406 0x61411588390362))) (q (q (w 0x4cc3ed41858346 0x56c01f87d7054e 0x1f64113879704e2 0x20e400e81210442) (w 0x3e40e881850456 0x8c44a48194807f 0xadc06083208267 0x1b2400b8773046e)) (q (w 0x8943ee81b10dea 0x13dc099803f0fb2 0x1ee200bc01d030a 0x13dc099803f8606) (w 0x5c00f822b1072 0x5e3ea801d030a 0x7609981650329 0x3cc1eb849b0259))))) (q (q (q (q (w 0x55c0598745016a 0xdbc0ff806d00b2 0x74c4f581d1008e 0x1f5c3ec87df09e6) (w 0x8041f187970fb6 0x13dc0f2822b0dd6 0x4437081b8808f 0x20402340b584ea)) (q (w 0x22c433581de808f 0x25642498105040a 0x2eec02281d30ac2 0x1f6c3eb87d90296) (w 0x1b2410083e30f72 0x19c35a81b10dea 0x4165e484148183 0x13dc0f280c10fbd))) (q (q (w 0x5a023c081008e 0x79200bc0470162 0x11e07c804b09ee 0x16b200bc0170fa9) (w 0x12e08580ad06d2 0x7611884f70039 0x216083810b0109 0x2b608381a90e55)) (q (w 0x22c0408085002d 0x3060838a5e810b 0x15200bc017010a 0xa7411f408582ba) (w 0x4ce02c8272820f 0x13cc10684130099 0x5e00c80168297 0x359a0adc17d0525)))) (q (q (q (w 0x2e840f281cd0352 0x8c407c801d055e 0x51c0ac401d89ee 0x1f620a3c0670c7a) (w 0x1f5c3ef816583a6 0x6560e881858fb6 0x1e5404d41a38102 0xb0c0b8409b8f8e)) (q (w 0x2c540e28d968353 0xa5c14441b98e56 0x74e00e8194839b 0x5f40dc806d028d) (w 0x2040e980550216 0x6e600b801d01be 0x5c0adc15b028d 0x220e9c15500da))) (q (q (w 0x3fc0aa81d30336 0x29605281a083a7 0x23e07f81d3011e 0x1e520d0c2af0315) (w 0x3b4041818b0586 0x66c09589c701de 0x1b40ac80e502b6 0x20e033863d02aa)) (q (w 0x27043e387950429 0x28401280290352 0x1e52012c0051026 0x4240ac815b0352) (w 0x14145802500da 0x6e43ee808f0106 0x7403386c10c7a 0x42c0564025802e))))))) (q (q (q (q (q (q (w 0x6e4012802984ae 0x2ca00ec017003a 0xad43cf40259b42 0x101c3cf408f8f3a) (w 0x2b63d0879d0f46 0x29607f80a502a9 0x1f1a076c217002d 0x1e5c13880ff8066)) (q (w 0x74090801715aa 0x7607680670c7a 0x652076c01f0019 0xe0c3a8410980aa) (w 0x5b4179415582c2 0x3d41a981550ee6 0x57409880ed040e 0x29403681b10e3e))) (q (q (w 0x1e5c0ae81090fba 0x5c00e808b01da 0x57402a803e8213 0x8ac41c801d003e) (w 0x28200ec08b0212 0x7a4025403f81de 0x11c2ae80e904ae 0x13dc00e823101f2)) (q (w 0x7406f8a5e808f 0x9603680248097 0x91412d40a5814a 0x29404180050316) (w 0x95c0e782c50596 0xc7c05040058052 0x140be814700da 0x5c00e80470096)))) (q (q (q (w 0xa616684ba800b 0x14090879704e2 0xb1c3ae4005803a 0x12e166853c808f) (w 0x12400f800d02e9 0x14060815d00c2 0xd6a024c017003a 0x26543ca821b04fe)) (q (w 0x740248455090e 0x7c103815d002e 0x26a002c019000a 0xcb4092818b0586) (w 0x19cc06f80e303e2 0x47c2c5401789f2 0x10c42c14017802e 0x7603386c10f8e))) (q (q (w 0x13e403386c1002d 0x162a00bc0050356 0x7aa024c3210252 0x6ac27c800501ee) (w 0x20410f87dc80c3 0xbc1bf40838faa 0xb5a017c2b7036a 0x20c0178bef111e)) (q (w 0x19c43980df0faa 0x5e0408061002e 0x2cc036836503e1 0x3fa017c2010d1a) (w 0x5c3cb802f01ea 0x1404081ab09f2 0x1da42038766802f 0x1dcc164815f0ec6))))) (q (q (q (q (w 0xbbc11482370316 0x1f6c02480df0356 0x14040801702ba 0x9b200bc1ab09f2) (w 0x8f411f81130392 0x50a00bc005002e 0x62a017c017048e 0x140fe82af01b6)) (q (w 0x1f1c07a83dc8093 0x6343cb84f90ce6 0x9ac00281c9152a 0x22c27c802f002e) (w 0x8ec0f781a080c3 0x8043468d888107 0x13e40028a95031a 0x23fc3cb409b84d6))) (q (q (w 0x22c04d8016814b 0x204c09380928137 0x61c09281770512 0x5c00280610136) (w 0x5ec0694017805e 0xdf403480e101ce 0x16c32d83db1286 0x46406f80f9000a)) (q (w 0x1f52017c239006e 0xf041fb829101ba 0xe441ca814880b7 0x30f2030c18107f6) (w 0x1b04346843d055a 0x7ec3e380670402 0x139421a80910802 0x141c03083f109c6)))) (q (q (q (w 0x16c0498d97031a 0x16ac0ee81eb005e 0x14a4150829f006e 0x1cac16182970472) (w 0x154085818b04da 0x5c002808104be 0x3e427c811901be 0xbe00b80f9010a)) (q (w 0xde01782310091 0x8fc00281cb04d9 0xcaa024c02f002e 0x10d4481894300a2) (w 0x382c08e84b10126 0xb3c08d817d009e 0x344061818b0ba2 0x73413682970142))) (q (q (w 0x72c04180550216 0xdc0178005002e 0x9e01380178092 0xbe06380cf0071) (w 0x484002867300a5 0xde04584f9002e 0xcc3ea82c30615 0x21cc07781710d3a)) (q (w 0x1f1c03680a100ce 0x4841388ad502ae 0x19c31e8027002e 0x1fa201bc081006e) (w 0x21842e4807d131e 0xbc039850708aa 0x366c06780c7100e 0x4843ee8053000a)))))) (q (q (q (q (q (w 0x20401b8027002e 0x792017c0370216 0x8c404080db033e 0x3dc1264037804e) (w 0x1b401f4039800a 0x3d40b083530e8a 0x1dcc3cb82070242 0xbc27c80270072)) (q (w 0x15200bc017006e 0xbc0ae8017037e 0x9e0898142802f 0x316a00bc019002d) (w 0x1400b80df034e 0x22017c0f909f2 0x96c0c58135011a 0xbc14581130392))) (q (q (w 0xa5c11f4037800a 0x5c16280368073 0x9644488a00806f 0x4540c58249047e) (w 0xb4050403f867e 0x62c166812b0f2a 0xfc04584f90392 0xb60178005002e)) (q (w 0x32c0058c0f0725 0x2e00280170102 0x4ac012c0250141 0x13e40e4818b0016) (w 0xbc002802d0116 0x2c10781068017 0x62a005c02f006e 0x8c4054828b0002)))) (q (q (q (w 0xb6547825a8003 0x18c0a484910719 0x1cc555847508aa 0x29201bc249002e) (w 0xd1c0c682010d1a 0x224406180370f8e 0x92411f825904d6 0x13e40e4802d0316)) (q (w 0x2c01780050002 0x1c7c17782648003 0xb60408c0f0362 0x1cc22a810d0fa9) (w 0xb411f82591122 0xbc0008081181e 0x6045806710e6 0x13e40e482450315))) (q (q (w 0x2244151402d800a 0x4016823f04b2 0x6045802f002e 0x62c11f82130049) (w 0x22c27c81c90002 0x292012c02f000a 0x634012802d84d6 0x434687c7068e)) (q (w 0x1404584f90402 0xa7401c40018016 0x601780010017 0x55c036812b0141) (w 0x7240c580670c7a 0x484002808b09f2 0x11a012c02f0002 0x1e5c090827101d6))))) (q (q (q (q (w 0x600b8001004a 0x40440980271711 0x4cc02c814c804b 0x9c0d680b0804f) (w 0xb411f4027802e 0x804346818d151e 0x9dc025402d840e 0x62c016803782ba)) (q (w 0x13e40e48027068e 0x94000801f0116 0x9e0028017005e 0x7240c5824d006d) (w 0x4013808b09f2 0x1400b802f004a 0x366a000c017058a 0x29dc0818259018e))) (q (q (w 0x241c0c88361075e 0x3ec0c584191b4e 0x50c04084f903e6 0x297a002c0050116) (w 0x5c00080050312 0x98405540018032 0xe3c32880310112 0x58c14c83c100f2)) (q (w 0xbbc3b9859b181e 0x62c46381b10dea 0x7b414180090472 0x204000823103ee) (w 0x2040e881850512 0x1f7448c83ca800b 0x58c011888f181e 0x6c438f81ed0b36)))) (q (q (q (w 0x93a00bc23705de 0x9a404e8a630716 0x1dcc00b817f07ce 0x5e27b8231046e) (w 0x92a011c17306fd 0x62c1648023181e 0x5fc4a0402383da 0x8c400b82390046)) (q (w 0x1bd4328859a802f 0x231c17781b1046e 0x124412540238462 0x960a0814902de) (w 0x303c1a5891d0551 0x19c43980250582 0x8e413582190c72 0x8e406188c70462))) (q (q (w 0x7b400b85370046 0x140c284f70462 0x1604081d10002 0x1fac3f885610859) (w 0x41418d807f0626 0x744000808b011e 0x2972002c0050102 0x2972002c00503da)) (q (w 0x140d1401784ee 0x95c27b8254800b 0x5fc0154023800a 0x9e20387d8804b) (w 0xae3f781d70e9d 0x1fc43fb8c931bed 0xac013c027005b 0x1f7401387da805f)))))))) (q (q (q (q (q (q (q (w 0x8ac41c82ef015a 0x62c1648322804f 0x1e8a018ca2702e6 0x3844705402d805a) (w 0x303c54140378592 0x1f74191817f0fb2 0x1c2c018802d006e 0x95c013823f04d6)) (q (w 0x8ac41c81b10e3e 0x1f6a013c2190e0a 0x20e417780ad005e 0xac596402f8456) (w 0x1c2c01683ab0b7a 0x9c017823f04d6 0x8ac41c800504ae 0x401182190e0a))) (q (q (w 0x9e1228a5c8047 0x18e41548bb90375 0xdc13587970432 0x1d12013c027047e) (w 0x1f6c3eb879703ae 0x40028023004e 0x2cc0098156800b 0x8e13782a88027)) (q (w 0x45a013c19719d5 0x318c1448469000e 0x95c152824110ae 0x59c14340078476) (w 0x1400380008057 0x19c31e8012800f 0x13cc318809e8027 0x2dc07981db03aa)))) (q (q (q (w 0x20e405983130026 0x65c01187050456 0x1c32017c2190c72 0x78404b832916d6) (w 0x60a018c22b1072 0x24bc20282b10412 0x3c27982790326 0x1fc03880310f7e)) (q (w 0x8c017806d00f6 0x1c1431c822b1072 0x3e00081970432 0x6f40ed86330a49) (w 0xaf418980b701e6 0x13fc10c87050166 0xc61158839032e 0x1c43e18b810e9d))) (q (q (w 0x13fc289803100fe 0x65c00781f90fea 0x411588390b1a 0x148c0d786e0801f) (w 0x4441b3841706ae 0x1c3c0c782a70b92 0x44201bc5bd0362 0x8b4117892f037a)) (q (w 0x3cc011c0370046 0x18f40598aeb016e 0x224c0d8870f00ce 0x86438286390456) (w 0x1aa01bc5bd0fd6 0x1d2404b83e90de6 0x1b403f80710f7a 0x3c3f787f1006e))))) (q (q (q (q (w 0x24b2007c58d0002 0xd2405185690082 0x2f201bc313080a 0xa3c341813f070e) (w 0xa1a01fc0bf0556 0x2ec01f8199002a 0x19c31e80b302ae 0x86438285b50e3e)) (q (w 0x1c3c1158839021e 0x347434140158362 0xaac3198799051e 0x1ec03b8c6d0192) (w 0x43c05f801500da 0x1e84596879d0b6a 0x1e6c05c87a30662 0x1c3c41c8705001e))) (q (q (w 0x22c0d8822b0432 0xfe00380050002 0xec2ea832d1589 0x3d43e38aab00e6) (w 0xee000819701ca 0xc2020cb6b0099 0xab2009c01309e6 0x20e40f083290076)) (q (w 0x65c10c86390456 0xda018c00100da 0x2d41564037925e 0x13cc6fb828706a2) (w 0x1fc03b80310f7e 0x175c2c681970026 0x86431c822b1072 0x22c3eb80138002)))) (q (q (q (w 0x1e002803f000e 0x31b44e783e90295 0x1c3cb403180da 0x81c0138796800f) (w 0x9e00082190c72 0xb2c3b083890fdd 0x9443f8818b0592 0x6c43878027001a)) (q (w 0x81c00f815d000a 0x8c412e8005800e 0x6dc14d8e08800f 0xe2013c1890476) (w 0x20e4016816503a2 0xb601382290456 0x64c13c807b006d 0x1bc3f9870b005e))) (q (q (w 0xa3401687f90ff6 0x864382822b1072 0xb616287d7004e 0x1e5a017c3510021) (w 0x140008007005a 0x10c5de81e2805b 0x14162800e806f 0x972007c08b005a)) (q (w 0x1400780398476 0x8ac41c8030801f 0x2cb400a40318f3a 0xc416287a10172) (w 0x1e6c10c87050f46 0x3c01c879d0662 0x14000802d0116 0x17c4df8210801f)))))) (q (q (q (q (q (w 0x99c16283d10586 0x81c00f815d1362 0x1400380670d82 0x2a00ac00f0f2e) (w 0x1400a8007032a 0x16007801f001a 0xaca003c2770315 0x146c008400b82f2)) (q (w 0xfa46fb82870e9e 0x25c0cb870d0fb2 0x3c1628012801f 0x8ac41c81e10652) (w 0x42007c001032e 0x466fb82870a2e 0x13fa009c1970e96 0x20e40378945005e))) (q (q (w 0x1f6200ac1970456 0x3c00a81970022 0x209c03a822b1072 0x55c03b806d04e2) (w 0x1f5c09080670c7a 0x3e00080050116 0x1efc6fb802f050d 0x20e43eb8197001e)) (q (w 0x1dc13880750456 0x22c033863d02ae 0x3e00080050242 0x463a4800b0ec1) (w 0xb60f380cd0399 0x2c0e8802b0ec5 0x54013801304fa 0x8ac41c8241005a)))) (q (q (q (w 0x1dc075823b0bea 0x55c0758011032e 0x484138882700ea 0x3c000820107c6) (w 0x2e3cb808b000a 0x692007c0210ce5 0x8041f182710d4a 0x3c5c4816a8023)) (q (w 0xd3c3e3400f8002 0x8bc10280368027 0xa40594015845a 0x5e16280168043) (w 0x19bc09183cd0935 0x1d643b78cff043a 0x5c0bc817302fe 0x1ec03f83a90f8a))) (q (q (w 0x18f40408021174e 0x4b200bc00100ce 0x1ad431e83c7008a 0xcc3ea402180ce) (w 0x2cc07980f10042 0x86033863d02ae 0x1fcc3fc8cc30045 0x1c3c34687df0042)) (q (w 0x80433e84fb0362 0x1f1c05980f301e2 0x4033863d15d6 0x51406c801a8043) (w 0x4f4177876f02de 0x1d642f1813f0922 0x1f145e485810f86 0x55c07581210042))))) (q (q (q (q (w 0x1c7c033863d0166 0x2c00b83ef0362 0x5e000808b0102 0x54c28983d90fb9) (w 0x6c438787df04be 0x5c27c800101fa 0x5e04580810016 0x6e14089410505)) (q (w 0x10042dc82a70029 0x1f1c0078a0109e2 0x3c407a80f302ae 0x18f433e870501ca) (w 0x19c10082190166 0x4a00ac53b0002 0x4e00a84f9001e 0x563e384310079))) (q (q (w 0x4dc1e0822301ad 0x6c437a85610c8e 0xb2c0a985130fb6 0x8e01287448043) (w 0x1c43ec8021002a 0x3c036801102a2 0x1f7c009808b09f2 0x40058081002e)) (q (w 0x2b440e281d8801f 0xcb4020401196e6 0x2cc00e806d00e2 0x443e380f501fa) (w 0x1c4011401389f2 0x1f1c009834f00da 0x3c04584f90022 0x2c00b80810002)))) (q (q (q (w 0xb02005c0190f2e 0xe72007c15d000e 0x3c16681f51c22 0x1f62008c15d058a) (w 0x1dcc09c813b12e6 0x1ee43ed88510fbe 0x6c438f80670c7a 0xb3406282f28027)) (q (w 0x3416580110026 0x22c3cb80f5003e 0x56000800b040e 0xcb428485130221) (w 0x16f40d8870f003a 0x5e00f800d0fbe 0x70c0e0820b04f5 0x71c0dd80a704d6))) (q (q (w 0x4c11b801703ea 0x57400a800d0fba 0x81c3cb80f5003e 0x22c27c80010016) (w 0xb244d8800e8027 0x574160808704ce 0x7d41e88c62801f 0x3e0ae800f0522)) (q (w 0x574128888f0a79 0x5e06a82f2802b 0x5740078065002a 0xd4a009c0130016) (w 0x81c3cb80f507de 0x1409080010016 0x42009c0190026 0x57400d40118596))))))) (q (q (q (w 0xe9a00ac231046e 0x2ebc0ce851f092e 0x1f5421887dd00ba 0x1ec04a83c10fb6) (w 0xd4c004806d00ee 0x94c00a8121025e 0x1f7c43982370002 0x1e5c07a80670d82)) (q (w 0x7c103800d0032 0xc5c480988013 0x2427c81691052 0x64009801d065a) (w 0x2c00f80110876 0x1c0d940038002 0x4c165815d058a 0xb2400340098016))) (q (q (w 0x1e3ae87450586 0x360ae815f02c2 0x1dcc01a8455029d 0x3b40ae8009001a) (w 0xe00580030026 0x57448e8057000d 0x1c400c8797040e 0x1407a812106a6)) (q (w 0x80434680190f2e 0x2c10380010006 0x98c00b80ae8003 0x944007828500ca) (w 0x2c0ae80130002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h31 h45 h55 h57 h59 h61 h79 h92 h95 h96 h97 h109 h119 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have good : Claims4 f s2500260 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1075 u81 81),Z2064,Z3209⟩,⟨Z323,Z1267,Z2262,Z3560⟩,⟨(R Z559 u79 79),Z1532,(R (R Z2619 u55 55) u59 59),Z3833⟩,⟨(R Z825 u79 79),(R u34 Z1910 34),Z2799,Z4017⟩⟩,⟨⟨(R u65 Z126 65),Z1129,(R u34 Z2134 34),(R u63 Z3269 63)⟩,⟨Z388,(R u92 (R u82 Z1329 82) 92),Z2367,Z3633⟩,⟨Z618,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2665,Z3874⟩,⟨Z949,Z1962,Z2898,Z4048⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1181 u95 95) u119 119),Z2198,Z3341⟩,⟨(R u65 Z437 65),(R u92 Z1430 92),(R u63 (R u15 Z2402 15) 63),Z3722⟩,⟨Z718,Z1790,(R (R Z2722 u55 55) u61 61),Z3906⟩,⟨(R u92 (R u82 Z998 82) 92),Z2011,(R u57 Z2969 57),Z4110⟩⟩,⟨⟨Z281,(R u96 Z1225 96),Z2236,Z3495⟩,⟨Z504,Z1491,Z2474,Z3793⟩,⟨(R u15 Z779 15),(R u98 Z1836 98),Z2755,Z3934⟩,⟨(R Z1046 u17 17),Z2043,(R (R Z3095 u28 28) u59 59),Z4135⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1089 18),(R (R Z2086 u33 33) u45 45),(R Z3224 u128 128)⟩,⟨Z333,(R (R Z1285 u81 81) u121 121),Z2272,Z3577⟩,⟨Z565,(R u96 Z1538 96),(R (R Z2641 u119 119) u123 123),Z3841⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),(R Z2804 u114 114),Z4029⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1151 u31 31) u55 55),(R u98 Z2152 98),Z3318⟩,⟨Z400,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2371,Z3642⟩,⟨(R u15 Z630 15),(R u98 Z1739 98),Z2679,Z3880⟩,⟨Z962,(R Z1984 u55 55),(R (R Z2907 u119 119) u128 128),(R (R Z4055 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1210 96),(R Z2217 u123 123),Z3412⟩,⟨(R u65 Z446 65),(R u96 (R u92 Z1437 92) 96),(R (R Z2430 u79 79) u109 109),Z3758⟩,⟨Z722,(R Z1795 u97 97),Z2732,Z3912⟩,⟨(R u82 Z1009 82),Z2020,(R Z2991 u50 50),Z4115⟩⟩,⟨⟨(R Z296 u66 66),Z1231,Z2242,Z3505⟩,⟨(R u15 Z517 15),(R Z1496 u95 95),(R Z2484 u128 128),Z3803⟩,⟨(R u15 Z786 15),(R u98 Z1840 98),Z2762,Z3939⟩,⟨Z1053,Z2047,(R u92 Z3117 92),Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1109 82),(R (R (R Z2115 u97 97) u109 109) u121 121),(R Z3229 u128 128)⟩,⟨(R Z347 u79 79),(R u18 Z1296 18),Z2329,Z3591⟩,⟨(R Z590 u28 28),(R u96 Z1542 96),(R (R Z2646 u119 119) u123 123),Z3859⟩,⟨Z924,(R u98 Z1942 98),Z2872,Z4034⟩⟩,⟨⟨Z173,Z1156,(R u98 Z2160 98),Z3325⟩,⟨Z405,(R u92 Z1369 92),(R Z2378 u109 109),Z3680⟩,⟨Z652,Z1765,Z2691,Z3884⟩,⟨(R Z966 u81 81),Z1993,(R u57 Z2922 57),Z4061⟩⟩,⟨⟨(R u65 Z231 65),Z1214,(R Z2221 u123 123),Z3460⟩,⟨(R u65 Z452 65),Z1447,Z2458,Z3763⟩,⟨(R u15 Z735 15),(R u34 Z1802 34),Z2744,Z3917⟩,⟨Z1023,Z2027,(R (R Z3013 u114 114) u121 121),Z4122⟩⟩,⟨⟨(R u15 Z308 15),(R u57 Z1242 57),Z2253,Z3524⟩,⟨(R u15 Z524 15),Z1507,Z2488,Z3817⟩,⟨Z816,Z1868,Z2781,Z3950⟩,⟨Z1063,Z2054,(R u127 Z3165 127),Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1119 82),(R u34 Z2122 34),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨Z372,(R u82 Z1319 82),Z2344,Z3596⟩,⟨(R u92 Z607 92),(R u96 (R u92 Z1643 92) 96),Z2654,Z3864⟩,⟨Z936,(R u98 Z1949 98),(R Z2881 u55 55),Z4041⟩⟩,⟨⟨(R Z190 u66 66),(R Z1176 u95 95),Z2172,Z3333⟩,⟨(R u1 Z421 1),(R u96 (R u92 Z1421 92) 96),(R u63 Z2390 63),Z3697⟩,⟨Z674,Z1777,(R Z2699 u114 114),Z3896⟩,⟨(R u18 Z974 18),(R Z2007 u119 119),(R (R (R u57 Z2938 57) u59 59) u61 61),(R (R Z4104 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z238 65),Z1218,Z2229,Z3465⟩,⟨Z486,(R (R Z1470 u31 31) u61 61),Z2463,Z3784⟩,⟨(R (R u15 Z749 15) u31 31),(R u98 Z1826 98),(R Z2749 u119 119),Z3928⟩,⟨Z1038,Z2039,Z3085,(R (R Z4128 u45 45) u109 109)⟩⟩,⟨⟨(R u15 Z315 15),(R u57 Z1251 57),Z2257,Z3540⟩,⟨Z547,(R u96 Z1527 96),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3828⟩,⟨(R u96 Z820 96),Z1894,Z2789,Z3956⟩,⟨(R Z1070 u81 81),Z2058,(R Z3198 u61 61),Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1076,(R u57 Z2067 57),Z3211⟩,⟨Z329,Z1273,Z2266,Z3572⟩,⟨(R Z561 u79 79),Z1533,(R (R Z2620 u55 55) u59 59),Z3835⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1911 34),(R Z2800 u114 114),(R (R Z4024 u45 45) u109 109)⟩⟩,⟨⟨(R u65 Z127 65),Z1132,(R u98 Z2145 98),(R u63 Z3270 63)⟩,⟨Z391,(R u82 Z1332 82),Z2368,Z3635⟩,⟨(R u15 Z619 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2670 u50 50),Z3875⟩,⟨Z950,Z1971,Z2901,Z4049⟩⟩,⟨⟨(R u1 Z211 1),Z1182,Z2200,Z3352⟩,⟨(R u65 Z440 65),(R u96 (R u92 Z1432 92) 96),(R u127 Z2414 127),Z3724⟩,⟨Z719,Z1791,(R (R Z2724 u55 55) u61 61),Z3907⟩,⟨(R u82 Z999 82),Z2013,(R u57 Z2972 57),Z4112⟩⟩,⟨⟨Z293,(R u96 Z1226 96),Z2239,Z3496⟩,⟨(R Z509 u66 66),Z1493,Z2476,Z3799⟩,⟨(R u15 Z781 15),(R u98 Z1837 98),Z2756,Z3935⟩,⟨(R Z1048 u17 17),Z2044,(R (R Z3096 u28 28) u59 59),Z4136⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1103 82),Z2094,(R Z3225 u128 128)⟩,⟨Z336,(R (R Z1286 u81 81) u121 121),Z2273,Z3578⟩,⟨Z572,(R u96 Z1539 96),(R (R Z2642 u119 119) u123 123),Z3848⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1936 98),(R Z2805 u114 114),Z4030⟩⟩,⟨⟨Z158,(R (R Z1153 u31 31) u55 55),(R u98 Z2154 98),Z3319⟩,⟨Z402,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2374,Z3644⟩,⟨(R u15 Z632 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2680,Z3881⟩,⟨Z963,Z1985,(R (R Z2909 u119 119) u128 128),Z4056⟩⟩,⟨⟨(R u65 Z225 65),Z1211,Z2218,Z3434⟩,⟨(R u65 Z447 65),(R u96 (R u92 Z1438 92) 96),Z2435,Z3760⟩,⟨Z723,(R Z1796 u97 97),Z2733,Z3913⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2021,Z3003,Z4118⟩⟩,⟨⟨(R Z298 u66 66),Z1235,Z2243,Z3517⟩,⟨(R u15 Z518 15),(R Z1497 u95 95),(R Z2485 u128 128),Z3806⟩,⟨Z788,(R u98 Z1841 98),Z2767,Z3944⟩,⟨Z1057,Z2051,(R (R Z3118 u123 123) u128 128),Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1113 82),(R (R (R Z2116 u97 97) u109 109) u121 121),(R u63 Z3235 63)⟩,⟨(R Z348 u79 79),(R u18 Z1297 18),Z2341,Z3593⟩,⟨(R u92 Z594 92),Z1545,Z2647,Z3860⟩,⟨Z926,(R u98 Z1943 98),Z2878,Z4038⟩⟩,⟨⟨Z176,Z1158,(R u98 Z2161 98),Z3327⟩,⟨(R u1 Z415 1),(R u92 Z1370 92),(R Z2379 u109 109),Z3684⟩,⟨(R (R Z666 u79 79) u109 109),(R Z1768 u33 33),(R Z2695 u114 114),Z3885⟩,⟨(R Z967 u81 81),Z1997,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4063⟩⟩,⟨⟨(R u65 Z232 65),Z1215,(R Z2222 u123 123),Z3462⟩,⟨Z455,Z1455,Z2459,Z3764⟩,⟨(R (R u15 Z745 15) u31 31),(R u34 Z1803 34),Z2746,Z3918⟩,⟨Z1025,Z2028,(R (R Z3015 u114 114) u121 121),Z4123⟩⟩,⟨⟨(R u15 Z309 15),(R u57 Z1245 57),Z2254,Z3536⟩,⟨(R u15 Z529 15),Z1509,(R u57 Z2499 57),Z3823⟩,⟨(R u96 Z817 96),(R (R Z1874 u33 33) u45 45),Z2782,(R (R Z3951 u45 45) u109 109)⟩,⟨Z1064,Z2055,(R (R Z3175 u109 109) u121 121),Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1120 82),(R u34 Z2125 34),(R u63 Z3265 63)⟩,⟨Z378,(R u82 Z1323 82),Z2345,Z3613⟩,⟨(R u92 Z608 92),(R u96 (R u92 Z1644 92) 96),Z2655,Z3866⟩,⟨Z937,(R u98 Z1950 98),(R Z2883 u55 55),Z4044⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1177 u95 95) u119 119),Z2179,Z3335⟩,⟨(R u1 Z423 1),(R u96 (R u92 Z1425 92) 96),(R u63 (R u15 Z2392 15) 63),Z3703⟩,⟨Z675,Z1778,Z2700,Z3900⟩,⟨(R u18 Z982 18),(R Z2008 u119 119),Z2965,Z4105⟩⟩,⟨⟨(R u65 Z239 65),(R u96 Z1222 96),Z2230,Z3467⟩,⟨Z491,(R (R Z1471 u31 31) u61 61),Z2465,Z3787⟩,⟨(R (R u15 Z750 15) u31 31),(R u98 Z1827 98),(R Z2750 u119 119),Z3929⟩,⟨Z1039,Z2040,(R Z3092 u59 59),(R (R Z4129 u45 45) u109 109)⟩⟩,⟨⟨(R u15 Z317 15),(R Z1256 u17 17),Z2258,Z3542⟩,⟨Z548,(R u96 Z1528 96),Z2594,Z3829⟩,⟨Z821,(R (R Z1900 u97 97) u109 109),Z2793,Z3957⟩,⟨(R Z1071 u81 81),Z2059,(R Z3199 u61 61),Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1077 18),(R u57 Z2074 57),Z3212⟩,⟨Z330,(R Z1282 u81 81),Z2267,Z3574⟩,⟨(R Z563 u79 79),Z1534,Z2624,Z3837⟩,⟨(R u82 Z906 82),(R u34 Z1916 34),(R Z2801 u114 114),Z4025⟩⟩,⟨⟨(R u65 Z128 65),Z1135,(R u98 Z2148 98),(R u63 Z3272 63)⟩,⟨Z395,Z1341,Z2369,Z3639⟩,⟨(R u15 Z620 15),(R u98 Z1735 98),(R Z2673 u50 50),Z3876⟩,⟨Z960,(R Z1982 u55 55),Z2904,Z4053⟩⟩,⟨⟨(R u1 Z212 1),Z1189,Z2205,Z3385⟩,⟨(R u65 Z441 65),(R u96 (R u92 Z1433 92) 96),(R u127 Z2416 127),Z3745⟩,⟨Z720,Z1792,(R (R Z2726 u55 55) u61 61),(R (R Z3908 u45 45) u109 109)⟩,⟨(R u82 Z1000 82),Z2016,Z2977,Z4113⟩⟩,⟨⟨(R Z294 u66 66),Z1227,Z2240,Z3498⟩,⟨Z512,(R Z1494 u95 95),Z2479,Z3800⟩,⟨(R u15 Z782 15),(R u98 Z1838 98),Z2757,Z3936⟩,⟨Z1051,Z2045,(R u92 Z3112 92),Z4137⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u82 Z1107 82),(R (R (R Z2111 u97 97) u109 109) u121 121),(R Z3226 u128 128)⟩,⟨Z342,Z1288,Z2274,Z3579⟩,⟨Z574,(R u96 Z1540 96),(R Z2643 u119 119),Z3854⟩,⟨Z917,(R u98 Z1937 98),Z2859,Z4032⟩⟩,⟨⟨Z159,(R (R Z1154 u31 31) u55 55),(R u98 Z2157 98),Z3321⟩,⟨Z403,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2375,Z3651⟩,⟨(R Z643 u45 45),Z1746,Z2682,Z3882⟩,⟨(R Z964 u81 81),Z1988,(R (R Z2910 u119 119) u128 128),Z4059⟩⟩,⟨⟨(R u65 Z226 65),Z1212,(R Z2219 u123 123),Z3437⟩,⟨(R u65 Z449 65),(R u96 (R u92 Z1439 92) 96),Z2456,Z3761⟩,⟨(R u15 Z725 15),(R u34 Z1800 34),Z2735,Z3914⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2025,Z3004,Z4119⟩⟩,⟨⟨Z300,Z1236,Z2250,Z3519⟩,⟨(R u15 Z519 15),(R Z1499 u95 95),(R Z2486 u128 128),Z3810⟩,⟨Z814,Z1850,Z2768,Z3945⟩,⟨Z1058,Z2052,(R u127 Z3152 127),Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1114 82),Z2117,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R Z352 u79 79),(R u18 Z1306 18),Z2342,Z3594⟩,⟨(R u92 Z597 92),Z1546,Z2652,Z3861⟩,⟨Z934,(R u98 Z1944 98),Z2879,Z4039⟩⟩,⟨⟨Z185,Z1161,Z2166,Z3328⟩,⟨(R u1 Z417 1),(R u92 Z1375 92),(R Z2380 u109 109),Z3686⟩,⟨(R (R Z670 u79 79) u109 109),(R Z1769 u33 33),(R Z2696 u114 114),Z3886⟩,⟨(R Z969 u81 81),Z2002,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4064⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1216 96),Z2223,Z3463⟩,⟨Z459,Z1464,Z2460,Z3773⟩,⟨(R (R u15 Z747 15) u31 31),(R u34 Z1811 34),(R Z2747 u119 119),Z3923⟩,⟨Z1027,Z2029,(R (R Z3016 u114 114) u121 121),(R (R Z4124 u45 45) u109 109)⟩⟩,⟨⟨Z310,Z1247,Z2255,Z3538⟩,⟨(R u15 Z531 15),Z1510,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3826⟩,⟨Z818,Z1881,Z2783,Z3952⟩,⟨Z1065,Z2056,Z3177,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1121 82),(R u34 Z2126 34),(R u63 Z3266 63)⟩,⟨Z382,(R u92 (R u82 Z1325 82) 92),Z2349,Z3620⟩,⟨(R u92 Z610 92),(R u96 Z1646 96),Z2656,Z3868⟩,⟨(R Z941 u17 17),Z1955,(R Z2884 u55 55),Z4045⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1179 u95 95) u119 119),(R Z2193 u59 59),Z3337⟩,⟨(R u1 Z424 1),(R u96 (R u92 Z1426 92) 96),(R u63 Z2399 63),Z3706⟩,⟨Z681,Z1780,Z2710,Z3901⟩,⟨(R u18 Z983 18),(R Z2009 u119 119),(R u57 Z2966 57),Z4108⟩⟩,⟨⟨Z275,(R u96 Z1223 96),Z2233,Z3488⟩,⟨Z497,(R (R Z1473 u31 31) u61 61),Z2470,Z3789⟩,⟨Z777,(R u98 Z1828 98),(R Z2752 u119 119),(R (R Z3930 u45 45) u109 109)⟩,⟨Z1043,Z2041,(R (R Z3093 u28 28) u59 59),(R (R Z4131 u45 45) u109 109)⟩⟩,⟨⟨(R u15 Z318 15),Z1262,Z2259,Z3543⟩,⟨Z554,(R u96 Z1529 96),(R (R Z2615 u55 55) u59 59),Z3830⟩,⟨(R u96 Z822 96),(R (R Z1903 u97 97) u109 109),Z2794,Z3959⟩,⟨(R Z1072 u81 81),Z2060,(R Z3200 u61 61),Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1081 18),(R u57 Z2080 57),Z3220⟩,⟨Z332,(R (R Z1283 u81 81) u121 121),Z2268,Z3575⟩,⟨(R Z564 u79 79),Z1535,Z2630,Z3839⟩,⟨(R u82 Z907 82),(R u34 Z1922 34),(R Z2802 u114 114),Z4028⟩⟩,⟨⟨(R u65 Z129 65),Z1141,(R u98 Z2151 98),Z3317⟩,⟨Z399,Z1355,Z2370,Z3641⟩,⟨(R u15 Z621 15),(R u98 Z1736 98),Z2678,Z3879⟩,⟨Z961,(R Z1983 u55 55),(R (R Z2906 u119 119) u128 128),Z4054⟩⟩,⟨⟨(R u1 Z213 1),Z1192,Z2211,Z3399⟩,⟨(R u65 Z443 65),(R u92 Z1436 92),(R u127 Z2425 127),Z3756⟩,⟨Z721,(R Z1794 u97 97),Z2731,Z3909⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2019,Z2978,(R (R Z4114 u45 45) u109 109)⟩⟩,⟨⟨(R Z295 u66 66),(R u96 Z1228 96),Z2241,Z3500⟩,⟨(R u15 Z513 15),(R Z1495 u95 95),(R Z2482 u128 128),Z3801⟩,⟨(R u15 Z784 15),(R u98 Z1839 98),Z2761,Z3938⟩,⟨Z1052,Z2046,(R u92 Z3113 92),Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1108 82),(R (R Z2112 u97 97) u109 109),(R Z3227 u128 128)⟩,⟨Z345,(R u18 Z1293 18),Z2275,Z3589⟩,⟨(R Z588 u28 28),(R u96 Z1541 96),(R (R Z2645 u119 119) u123 123),Z3858⟩,⟨Z922,(R u98 Z1938 98),Z2870,Z4033⟩⟩,⟨⟨(R Z164 u2 2),(R (R Z1155 u31 31) u55 55),(R u98 Z2158 98),Z3323⟩,⟨Z404,(R (R Z1367 u31 31) u59 59),(R Z2377 u109 109),Z3670⟩,⟨Z650,Z1763,Z2690,Z3883⟩,⟨(R Z965 u81 81),Z1991,(R Z2911 u128 128),Z4060⟩⟩,⟨⟨(R u65 Z227 65),(R u96 Z1213 96),(R Z2220 u123 123),Z3445⟩,⟨(R u65 Z450 65),(R u92 Z1444 92),Z2457,Z3762⟩,⟨(R u15 Z729 15),(R u34 Z1801 34),Z2743,Z3916⟩,⟨(R u82 Z1012 82),Z2026,Z3007,Z4120⟩⟩,⟨⟨(R u15 Z305 15),(R u57 Z1239 57),Z2252,Z3521⟩,⟨Z522,Z1500,(R Z2487 u128 128),Z3813⟩,⟨(R u96 Z815 96),Z1852,(R Z2779 u50 50),Z3949⟩,⟨Z1059,Z2053,(R u127 Z3154 127),Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1115 82),(R u34 Z2119 34),(R u127 Z3255 127)⟩,⟨Z353,(R u92 (R u82 Z1316 82) 92),Z2343,Z3595⟩,⟨(R u92 Z601 92),Z1551,Z2653,Z3862⟩,⟨Z935,(R u98 Z1948 98),(R Z2880 u55 55),(R (R Z4040 u45 45) u109 109)⟩⟩,⟨⟨(R Z188 u66 66),Z1167,Z2170,Z3331⟩,⟨(R u1 Z420 1),(R (R Z1393 u95 95) u123 123),Z2382,Z3688⟩,⟨Z671,(R Z1770 u33 33),(R Z2697 u114 114),Z3895⟩,⟨(R u18 Z971 18),(R Z2005 u119 119),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4103⟩⟩,⟨⟨(R u65 Z237 65),(R u96 Z1217 96),Z2226,Z3464⟩,⟨(R Z484 u2 2),(R (R Z1469 u31 31) u61 61),Z2462,Z3774⟩,⟨(R (R u15 Z748 15) u31 31),(R u34 Z1813 34),(R Z2748 u119 119),Z3924⟩,⟨Z1037,Z2031,Z3071,(R (R Z4127 u45 45) u109 109)⟩⟩,⟨⟨(R u15 Z314 15),(R u57 Z1248 57),Z2256,Z3539⟩,⟨Z542,Z1519,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3827⟩,⟨(R u96 Z819 96),Z1882,Z2788,Z3955⟩,⟨Z1069,Z2057,Z3196,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1126,(R u34 Z2128 34),(R u63 Z3267 63)⟩,⟨Z387,(R u92 (R u82 Z1328 82) 92),(R Z2354 u45 45),Z3632⟩,⟨Z613,(R u96 (R u92 Z1649 92) 96),Z2664,Z3873⟩,⟨Z948,Z1958,Z2897,Z4046⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1180 u95 95) u119 119),(R Z2195 u59 59),Z3339⟩,⟨(R u1 Z426 1),(R u96 (R u92 Z1427 92) 96),(R u63 (R u15 Z2401 15) 63),Z3719⟩,⟨Z701,Z1789,(R (R Z2721 u55 55) u61 61),Z3902⟩,⟨(R u82 Z997 82),(R Z2010 u119 119),(R u57 Z2968 57),Z4109⟩⟩,⟨⟨Z276,Z1224,Z2235,Z3489⟩,⟨Z498,Z1482,Z2472,Z3792⟩,⟨(R u15 Z778 15),(R u98 Z1829 98),Z2753,Z3931⟩,⟨(R Z1044 u17 17),Z2042,(R (R Z3094 u28 28) u59 59),(R (R Z4132 u45 45) u109 109)⟩⟩,⟨⟨(R u15 Z320 15),Z1264,Z2261,Z3559⟩,⟨Z558,(R u96 Z1530 96),(R (R Z2616 u55 55) u59 59),Z3831⟩,⟨(R u96 Z823 96),(R u34 Z1906 34),Z2795,Z3960⟩,⟨(R Z1074 u81 81),Z2063,(R Z3201 u61 61),(R Z1074 u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
