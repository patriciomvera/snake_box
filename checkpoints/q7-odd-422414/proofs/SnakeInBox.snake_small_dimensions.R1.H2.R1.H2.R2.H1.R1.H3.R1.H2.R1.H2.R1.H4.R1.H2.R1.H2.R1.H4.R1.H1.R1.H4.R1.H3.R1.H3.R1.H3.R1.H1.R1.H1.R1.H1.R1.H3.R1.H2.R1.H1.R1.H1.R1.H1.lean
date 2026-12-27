import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2513404 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131956428636256) (lf 90119) (lf 90119)) (lf 129204361715851) (lf 123709622509781) (lf 3522863)) (node (lf 87420906365067) (lf 1396146124410372118) (lf 1859683) (lf 3482023)) (node (lf 118209782145171) (lf 5973286921) (lf 68727060930637) (lf 128653061865496)) (node (lf 87421510402190) (lf 1080987069898621072) (lf 14020102025498824900700) (lf 11677491246))) (node (node (node (lf 9597689991) (lf 138553901154406) (lf 9597689991) (lf 9597689991)) (lf 166029410254886) (lf 14765670554) (lf 3547567)) (node (lf 5570224147) (lf 1414163272302936090) (lf 57731273482279) (lf 3473785)) (node (lf 17044376608787) (lf 13758980235) (lf 16175194343) (lf 126454307012636)) (node (lf 319523) (lf 7852433429) (lf 8658034801) (lf 12214640694))) (node (node (lf 1006739467) (lf 1974445) (lf 16980353229) (lf 3539279)) (node (lf 10182981059645284720658) (lf 680003) (lf 66527500755017) (lf 83572547584016)) (node (lf 102815008776339) (lf 14027432077) (lf 16175145169) (lf 126454441230366)) (node (lf 1368103) (lf 47834326425623) (lf 3383707) (lf 12483231802))) (node (node (lf 86321394720907) (lf 837768498751226002) (lf 1843297) (lf 3162467)) (node (lf 47832446984211) (lf 56630687948871) (lf 131407546245323) (lf 9664659472)) (node (lf 85837127663781805736280076) (lf 62128917192783) (lf 138554908639444) (lf 15033720928)) (node (lf 7046766631) (lf 1108003719927611542) (lf 3490079) (lf 15704342606)))) (node (node (node (node (lf 1335431) (lf 15436914790) (lf 1335431) (lf 1335431)) (lf 8633913991695749628042) (lf 119311441666201) (lf 3424567)) (node (lf 96217938911367) (lf 1107986125593821334) (lf 128658163130530) (lf 3391859)) (node (lf 118209782145159) (lf 13490512009) (lf 132507057873101) (lf 86871887822876)) (node (lf 87421510402190) (lf 12470386349580669698066) (lf 139104597410012) (lf 11677769774))) (node (node (node (lf 13355835527) (lf 16107110512) (lf 13355835527) (lf 13355835527)) (lf 11745452199) (lf 68725987057749) (lf 3260741)) (node (lf 10403094675) (lf 12550815898) (lf 1612345298024710182) (lf 3375485)) (node (lf 32437539397643) (lf 5436448843) (lf 16040911023) (lf 138548935098396)) (node (lf 1368227) (lf 14832836821) (lf 3187075) (lf 131953610063926))) (node (node (lf 5033385995) (lf 32439284441139) (lf 123709890928797) (lf 3293523)) (node (lf 99516339658901) (lf 11953940565911115726914) (lf 108807456308923179341512744) (lf 10939924496)) (node (lf 12550660251) (lf 44535523139599) (lf 203417436569650) (lf 138549069316126)) (node (lf 30239724199943) (lf 12617996332616565440534) (lf 3490065) (lf 15033172035))) (node (node (lf 918828891648401546) (lf 7852171315) (lf 53332287299617) (lf 3424615)) (node (lf 47832446984199) (lf 127008023060679) (lf 130307900137643) (lf 10200834072)) (node (lf 120956816408716) (lf 62127843418129) (lf 16577781943) (lf 15435874339)) (node (lf 58827831877675) (lf 53332287348809) (lf 3260709) (lf 123159664394326)))) (node (node (node (node (lf 89070240874630) (lf 16108003440) (lf 89070240874630) (lf 89070240874630)) (lf 7315234859) (lf 977398781112287384) (lf 3359035)) (node (lf 114908697059465) (lf 12215287960) (lf 893029) (lf 3539315)) (node (lf 48930482233367) (lf 15638143177) (lf 130307900154029) (lf 100066027552796)) (node (lf 18144022437905) (lf 117661972979858) (lf 139104597410012) (lf 131953073193006))) (node (node (lf 7305658333200028598407) (lf 16040452239) (lf 68725987057693) (lf 3342663)) (node (lf 14161207443) (lf 68723570860085) (lf 8781695141208057757862) (lf 3539325)) (node (lf 87421711769739) (lf 7315529805) (lf 13577380161132188991568) (lf 100066161770526)) (node (lf 434217) (lf 14832803989) (lf 3293443) (lf 12482887738))) (node (node (lf 11476787339) (lf 3959873587) (lf 139103053717661) (lf 3490135)) (node (lf 1237015) (lf 1745101) (lf 131957033566408) (lf 9664225296)) (node (lf 1286173) (lf 100948774286038799349235726) (lf 8389599349) (lf 12215148598)) (node (lf 88859811120682653817520134) (lf 135804250415255) (lf 3162391) (lf 16107044931))) (node (node (lf 43433863553039) (lf 12148170901) (lf 106390194929471083827036192) (lf 3391851)) (node (lf 118207768879251) (lf 126457260597382) (lf 1071986469458493610) (lf 102264782405656)) (node (lf 18144022421519) (lf 132506252353741) (lf 13872528070710125199448) (lf 16107044899)) (node (lf 58827831861259) (lf 66526426882073) (lf 3211559) (lf 128657222615126)))) (node (node (node (node (lf 4764852231) (lf 16913309820) (lf 4764852231) (lf 4764852231)) (lf 1417357) (lf 14832722075) (lf 3506491)) (node (lf 1543675923) (lf 33539064422427) (lf 1941733) (lf 3375481)) (node (lf 10268893333) (lf 58829174300683) (lf 8855504637150434525356) (lf 117658213859356)) (node (lf 53328528777241) (lf 7852433491) (lf 2015470) (lf 12214362166))) (node (node (lf 9740205152083120300038) (lf 1433745) (lf 16980386013) (lf 3359055)) (node (lf 7748434236364146507923) (lf 68723570810909) (lf 1908841) (lf 3441023)) (node (lf 10537361555) (lf 14832738507) (lf 132507192107217) (lf 117658348077086)) (node (lf 1482925) (lf 48934106587159) (lf 3449251) (lf 15369453626))) (node (node (lf 13624500363) (lf 102816485367955) (lf 6510338079) (lf 3440993)) (node (lf 47830836387863) (lf 1630279) (lf 1630362445917470794) (lf 15369109520)) (node (lf 51131384569883) (lf 1712209) (lf 68727597867093) (lf 1335374)) (node (lf 127005875298439) (lf 1108004270019068102) (lf 3490077) (lf 15033172046))) (node (node (lf 25840603750407) (lf 1499191) (lf 123709823844560) (lf 3375473)) (node (lf 118207768879239) (lf 5973352521) (lf 68727060930667) (lf 123155503644696)) (node (lf 10551960966121102983182) (lf 132506252353681) (lf 2072701) (lf 16912449571)) (node (lf 102815948431499) (lf 66526963769417) (lf 3408175) (lf 15033213024))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15033368672) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167022219) (lf 119311441764505) (lf 3391797)) (node (lf 87420906365063) (lf 12282388647) (lf 7181492323) (lf 3506545)) (node (lf 100615985488007) (lf 14027399367) (lf 68727060930605) (lf 131951596797976)) (node (lf 10671571094) (lf 1728595) (lf 14020102025498824900668) (lf 11677581358))) (node (node (node (lf 13355786375) (lf 131957099724906) (lf 13355786375) (lf 13355786375)) (lf 166029410254862) (lf 14765605018) (lf 3178821)) (node (lf 3422773267) (lf 1414162721943142426) (lf 1612345848116297798) (lf 3539321)) (node (lf 17044376608779) (lf 15772246155) (lf 16175194287) (lf 128653330300956)) (node (lf 352291) (lf 14564368595) (lf 8658034785) (lf 15369420854))) (node (node (lf 2885804043) (lf 1974417) (lf 14832738461) (lf 3244369)) (node (lf 10182981059645553156114) (lf 811075) (lf 66527500754985) (lf 85771570872336)) (node (lf 10671579283) (lf 15906611405) (lf 1085498367919587536) (lf 128653464518686)) (node (lf 30239724216359) (lf 12617996333166656897094) (lf 3227913) (lf 138550948364346))) (node (node (lf 95118293049483) (lf 837769598262853778) (lf 53332555800657) (lf 3309923)) (node (lf 30238650327047) (lf 47834057990151) (lf 131407546245291) (lf 138548129792016)) (node (lf 121506572230805) (lf 53331750412305) (lf 138554908639412) (lf 1876003)) (node (lf 1400875) (lf 1777753) (lf 3522847) (lf 16107044942)))) (node (node (node (node (lf 1204363) (lf 15704342629) (lf 1204363) (lf 1204363)) (lf 1417261) (lf 123709622493337) (lf 3473719)) (node (lf 783705509597364358) (lf 1499317) (lf 1876069) (lf 3424627)) (node (lf 6715326495144419672198) (lf 14564335817) (lf 132507057873069) (lf 10469269532)) (node (lf 18144022470681) (lf 14430150867) (lf 16980541676) (lf 15369355310))) (node (node (node (lf 11208417415) (lf 138554572243056) (lf 11208417415) (lf 11208417415)) (lf 11745452175) (lf 53332555767837) (lf 3293509)) (node (lf 12013707411) (lf 12550750362) (lf 131407143297191) (lf 3391869)) (node (lf 32437673615379) (lf 6241755211) (lf 1080995317913796782) (lf 10603487262)) (node (lf 1400995) (lf 16443449557) (lf 3195139) (lf 12214796342))) (node (node (lf 9597722763) (lf 3691421747) (lf 139103322218701) (lf 3342675)) (node (lf 117108525703317) (lf 1679561) (lf 108807751488355205353373736) (lf 95667175669776)) (node (lf 12550627475) (lf 52232104534087) (lf 203417436438578) (lf 11677319203)) (node (lf 56628540203047) (lf 135804250415315) (lf 3522833) (lf 1876035))) (node (node (lf 1171471) (lf 7852236853) (lf 106390194929471084095537232) (lf 3457383)) (node (lf 84023517438318590189256710) (lf 118210990497927) (lf 129207851638955) (lf 10939990040)) (node (lf 120956816359564) (lf 62128917192777) (lf 16577650871) (lf 15436374118)) (node (lf 32438747488267) (lf 66526963769431) (lf 3309861) (lf 14362124374)))) (node (node (node (node (lf 1105927) (lf 983141) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 1008925627771322520) (lf 3391803)) (node (lf 14026940559) (lf 1531963) (lf 958565) (lf 3178869)) (node (lf 48929945346057) (lf 15638012041) (lf 139104396091597) (lf 102265050841116)) (node (lf 53328528793625) (lf 1744981) (lf 1056863) (lf 11677925422))) (node (node (lf 13745036271623) (lf 131403384971407) (lf 12839492372788570325020) (lf 3162443)) (node (lf 12013756563) (lf 33539064438813) (lf 9076843046387410583718) (lf 3359103)) (node (lf 102815008792731) (lf 5436448781) (lf 1657395039200706664) (lf 102265185058846)) (node (lf 10773348927599370633250) (lf 1761367) (lf 3326211) (lf 117660227125306))) (node (node (lf 13624270987) (lf 3691405331) (lf 139103053652125) (lf 3342685)) (node (lf 17044108140563) (lf 1876173) (lf 1925227) (lf 9664315408)) (node (lf 33537319477275) (lf 12322848423588720623630) (lf 8121131093) (lf 12482723875)) (node (lf 100617059360903) (lf 135804116164807) (lf 3211543) (lf 983107))) (node (node (lf 25840603750411) (lf 16443154611) (lf 106390194929469984315408416) (lf 3457387)) (node (lf 87421443301511) (lf 1646665) (lf 1062978719843958954) (lf 10201096216)) (node (lf 17044242358287) (lf 123709085556881) (lf 1693423836756607080) (lf 16107462768)) (node (lf 90067113590792198824411146) (lf 66526963769429) (lf 3309867) (lf 131955757547606)))) (node (node (node (node (lf 2617434119) (lf 128658296356966) (lf 2617434119) (lf 2617434119)) (lf 1941677) (lf 14161633435) (lf 3522875)) (node (lf 1812111379) (lf 32439015923739) (lf 2007269) (lf 3408249)) (node (lf 14563877013) (lf 12175202411205714526218) (lf 9298226494919463764140) (lf 123155772080156)) (node (lf 53328528777233) (lf 6241853525) (lf 8658067577) (lf 12214452278))) (node (node (lf 110511187370119) (lf 1974447) (lf 15101304989) (lf 3408207)) (node (lf 15944596496403) (lf 95509714816837451367415836) (lf 66528037642343) (lf 3473791)) (node (lf 102814874558603) (lf 15906480331) (lf 16175194349) (lf 123155906297886)) (node (lf 1876141) (lf 52232775720983) (lf 3482023) (lf 126456320278586))) (node (node (lf 15944059559947) (lf 102816619585683) (lf 6376054863) (lf 3490145)) (node (lf 47832447000599) (lf 47834058006599) (lf 1630362445917470762) (lf 126453501706256)) (node (lf 51131384602653) (lf 53331750412365) (lf 68727597867061) (lf 14362001443)) (node (lf 819750800901554310) (lf 972895731106496662) (lf 3359007) (lf 827470))) (node (node (lf 43432789794823) (lf 170427993702438) (lf 15101296856) (lf 3408241)) (node (lf 118209782161559) (lf 7047094345) (lf 62129722712141) (lf 10201374744)) (node (lf 10551960966121102950414) (lf 1008921229187940496) (lf 70926889558077) (lf 16912769148)) (node (lf 129205167038635) (lf 53332287234073) (lf 3440943) (lf 15369764960))))) (node (node (node (node (node (lf 1138823) (lf 138553498501216) (lf 1138823) (lf 1138823)) (lf 6862972516324592599178) (lf 123709622509769) (lf 3359031)) (node (lf 96217938927759) (lf 12282388631) (lf 106993846205060452603936802) (lf 3539313)) (node (lf 118208171532423) (lf 14564270279) (lf 110016382146554406048989228) (lf 10201530392)) (node (lf 10671571086) (lf 5839167571) (lf 14020102025498824769596) (lf 117659421818926))) (node (node (node (lf 10134610055) (lf 15704457322) (lf 10134610055) (lf 10134610055)) (lf 166029410222094) (lf 14094516378) (lf 3195205)) (node (lf 5570256915) (lf 102816283967642) (lf 1612345848116297766) (lf 3187075)) (node (lf 32437673631771) (lf 128656552321162) (lf 16040943847) (lf 131951865233436)) (node (lf 417827) (lf 14832804051) (lf 8657969249) (lf 126456051843126))) (node (node (lf 5033287691) (lf 131953073684624) (lf 16980353181) (lf 3162451)) (node (lf 86321931657363) (lf 630857) (lf 66528037642313) (lf 86871082516496)) (node (lf 102815008776331) (lf 14832738445) (lf 7852417075) (lf 131951999451166)) (node (lf 56628003282983) (lf 12617996333166656897046) (lf 3244303) (lf 639043))) (node (node (lf 95118293082253) (lf 1482805) (lf 53332555800609) (lf 3342691)) (node (lf 47830836371463) (lf 98530627489893313900199942) (lf 130307900334283) (lf 85772107743256)) (node (lf 86321998758028) (lf 62127843434513) (lf 134705476960436) (lf 1335397)) (node (lf 32438747504683) (lf 53332287348821) (lf 3178789) (lf 983118)))) (node (node (node (node (lf 1335435) (lf 15705350250) (lf 1335435) (lf 1335435)) (lf 4094009387) (lf 123709622395033) (lf 3506487)) (node (lf 10035389081661512728588) (lf 1499289) (lf 827491) (lf 3473779)) (node (lf 7896026202252887867526) (lf 15638077641) (lf 139104127639757) (lf 10940022812)) (node (lf 18144022470673) (lf 14295916691) (lf 16980541660) (lf 126455514972206))) (node (node (node (lf 13355901063) (lf 16912449656) (lf 13355901063) (lf 13355901063)) (lf 16040452267) (lf 68725987057741) (lf 3342661)) (node (lf 10403111059) (lf 102816283967642) (lf 9076870068535266394310) (lf 3416479)) (node (lf 32437673615371) (lf 7315497035) (lf 1974385) (lf 10940039198)) (node (lf 1466531) (lf 14564368533) (lf 3227907) (lf 138550679928886))) (node (node (lf 10403029131) (lf 3959857203) (lf 123709890863261) (lf 3359063)) (node (lf 954862087250813074) (lf 1745097) (lf 132506789404873) (lf 100065222246416)) (node (lf 12550627467) (lf 43435743043599) (lf 203416228479026) (lf 11678277678)) (node (lf 56628003266567) (lf 119311441748119) (lf 3178773) (lf 15435874371))) (node (node (lf 25840603766799) (lf 11363716799950764785684) (lf 106390194929471084095537184) (lf 3211625)) (node (lf 84023517546404981246148614) (lf 127008023044231) (lf 1071986469458690250) (lf 95667712540696)) (node (lf 1302559) (lf 62128917192721) (lf 135805122822326) (lf 15704342563)) (node (lf 58827831894059) (lf 53332287348761) (lf 3326245) (lf 15369683030)))) (node (node (node (node (lf 1543626759) (lf 1876088) (lf 1543626759) (lf 1543626759)) (lf 1417387) (lf 14832787659) (lf 3440955)) (node (lf 14026940557) (lf 33539064487979) (lf 1876195) (lf 3277173)) (node (lf 10330573015638421454868) (lf 1663051) (lf 139104396091565) (lf 10469531676)) (node (lf 53328528793617) (lf 5973385299) (lf 25636634718) (lf 138550143057966))) (node (node (lf 22541666230281) (lf 1071952929991475342) (lf 15101305045) (lf 3244363)) (node (lf 14161240211) (lf 68723570860077) (lf 9076870068535266164902) (lf 3383707)) (node (lf 10671595675) (lf 7315628109) (lf 1657395039200706640) (lf 10603749406)) (node (lf 1417379) (lf 52232775721043) (lf 3350935) (lf 123157785346106))) (node (node (lf 11476885643) (lf 3959840787) (lf 6510338135) (lf 3318163)) (node (lf 17044108140551) (lf 1876181) (lf 59930565173323) (lf 117657408552976)) (node (lf 51129505521691) (lf 12322848423588720590862) (lf 8121131061) (lf 12483584058)) (node (lf 127005875364007) (lf 118211661586583) (lf 3490073) (lf 16912449603))) (node (node (lf 43432789794827) (lf 1482901) (lf 123709890961617) (lf 3309933)) (node (lf 100615985504407) (lf 5973286983) (lf 1071985919098699946) (lf 10201186328)) (node (lf 10551681742394114621454) (lf 132506252353737) (lf 1693423836756607064) (lf 983075)) (node (lf 90068884478223274941366282) (lf 53332287332377) (lf 3326251) (lf 14362280022)))) (node (node (node (node (lf 4764917767) (lf 131956831289446) (lf 4764917767) (lf 4764917767)) (lf 1433647) (lf 14765670602) (lf 3277117)) (node (lf 1812127763) (lf 1414163272303001642) (lf 1892455) (lf 3424633)) (node (lf 972861642219094152) (lf 12175328511995280900106) (lf 9298240007367613317292) (lf 10469810204)) (node (lf 53328528744465) (lf 7852466261) (lf 8658067569) (lf 117659958689846))) (node (node (lf 109960827576454) (lf 16174669969) (lf 16980353237) (lf 3457359)) (node (lf 29139004497941) (lf 581699) (lf 62129454243913) (lf 3506559)) (node (lf 10537361547) (lf 14832771277) (lf 16175177961) (lf 10604027934)) (node (lf 1876149) (lf 48934106488855) (lf 3514795) (lf 128655343566906))) (node (node (lf 24740957921293) (lf 837769598330101922) (lf 6376054815) (lf 3514795)) (node (lf 30238650327059) (lf 56630151028807) (lf 1630362445917274154) (lf 128652524994576)) (node (lf 85835946946058649289785356) (lf 44535523155985) (lf 112434676557187076642734132) (lf 14362632278)) (node (lf 1035923583015338118) (lf 1108004270019068054) (lf 3440927) (lf 1876046))) (node (node (lf 43433863667727) (lf 170427993702422) (lf 15101296848) (lf 3441009)) (node (lf 100615985488019) (lf 5436416009) (lf 62129722712109) (lf 15369175064)) (node (lf 10551960965571011592206) (lf 1080978823225868432) (lf 68727329235005) (lf 100067235512366)) (node (lf 102816082649227) (lf 66526963769369) (lf 3457327) (lf 126458870415456))))) (node (node (node (node (node (lf 1204359) (lf 15435874405) (lf 1204359) (lf 1204359)) (lf 8633859947400709554314) (lf 123709622509721) (lf 3408183)) (node (lf 96217938911371) (lf 12282290327) (lf 126459139874978) (lf 3359091)) (node (lf 118209782210711) (lf 15638012103) (lf 139104396091627) (lf 138548666662936)) (node (lf 10671538318) (lf 5839151123) (lf 14020102025498287898684) (lf 123156980039726))) (node (node (node (lf 11208351879) (lf 138554169589866) (lf 11208351879) (lf 11208351879)) (lf 1360112928808026126) (lf 1810525) (lf 3227973)) (node (lf 5570453523) (lf 12550815914) (lf 1612345848116068390) (lf 3219847)) (node (lf 32437539397651) (lf 1679437) (lf 16040943791) (lf 10469965852)) (node (lf 811043) (lf 16443416787) (lf 3162371) (lf 128655075131446))) (node (node (lf 2885902347) (lf 1466419) (lf 139103322218709) (lf 3277139)) (node (lf 99516339626131) (lf 696397) (lf 66528037642281) (lf 9663963152)) (node (lf 10671579275) (lf 44535523139655) (lf 203417436569682) (lf 10604183582)) (node (lf 56628540153895) (lf 12617996333166656798742) (lf 3457297) (lf 14362001475))) (node (node (lf 112711552966797) (lf 4094074931) (lf 53332555735073) (lf 3359079)) (node (lf 47832447049751) (lf 98531217821732469624815622) (lf 130307900334251) (lf 86871619387416)) (node (lf 120956816408724) (lf 62128917192781) (lf 16577781975) (lf 1876131)) (node (lf 58827026571307) (lf 66526426882133) (lf 3195173) (lf 16912449614)))) (node (node (node (node (lf 1335443) (lf 16107044965) (lf 1335443) (lf 1335443)) (lf 3020251149) (lf 1008925627905638600) (lf 3522871)) (node (lf 10035389081661512728584) (lf 1482905) (lf 860261) (lf 3506547)) (node (lf 1253401) (lf 14027399305) (lf 139104127639725) (lf 95667980976156)) (node (lf 53328528793629) (lf 14430134419) (lf 16980476124) (lf 128654538260526))) (node (node (lf 13356032135) (lf 16040452263) (lf 53332555702301) (lf 3211591)) (node (lf 12013723795) (lf 33539064504349) (lf 9076870068535266394278) (lf 3441021)) (node (lf 87421711769747) (lf 6241787981) (lf 62129722695761) (lf 95668115193886)) (node (lf 1859747) (lf 16443482325) (lf 3260675) (lf 12482797626))) (node (node (lf 10403045515) (lf 32439284424723) (lf 139103322218653) (lf 3424599)) (node (lf 954862087519248530) (lf 1876169) (lf 128108541542600) (lf 102264245534736)) (node (lf 6862900449933387776138) (lf 12322848423588720623686) (lf 2007157) (lf 12214255651)) (node (lf 56628540137479) (lf 119311441649815) (lf 3227925) (lf 15704342595))) (node (node (lf 43432789811215) (lf 1482931) (lf 106390194929471084095471648) (lf 3359083)) (node (lf 87421443301523) (lf 117661167575174) (lf 1071986469458690218) (lf 100065759117336)) (node (lf 18144022454295) (lf 101553901283135817486237712) (lf 66528306077785) (lf 15704809578)) (node (lf 58827026554891) (lf 66526426882121) (lf 3162407) (lf 126458199326806)))) (node (node (node (node (lf 2617368583) (lf 16912449637) (lf 2617368583) (lf 2617368583)) (lf 15906218155) (lf 14832787611) (lf 3473723)) (node (lf 1204243) (lf 33539064487963) (lf 1908965) (lf 3252619)) (node (lf 10330573015638421454856) (lf 58829174317131) (lf 139104127393965) (lf 10469621788)) (node (lf 18143888220177) (lf 6241820755) (lf 2023663) (lf 102266795671606))) (node (node (lf 40133852274697) (lf 1433773) (lf 15101305037) (lf 3342667)) (node (lf 14161436819) (lf 68723570860061) (lf 9076870067985174806694) (lf 3408255)) (node (lf 102814874558611) (lf 14027432139) (lf 1657395039200673872) (lf 10603839518)) (node (lf 1482915) (lf 48934106587207) (lf 3416479) (lf 12483076154))) (node (node (lf 13624369291) (lf 102816619602099) (lf 6510338127) (lf 3375457)) (node (lf 30238650343447) (lf 125358554317000) (lf 58830516477995) (lf 123154966773776)) (node (lf 51129237069845) (lf 12322848423038629232654) (lf 8389566517) (lf 639011)) (node (lf 127005338427527) (lf 135804116164759) (lf 3375389) (lf 14362001486))) (node (node (lf 43433863536651) (lf 2007221) (lf 123709823844560) (lf 3285391)) (node (lf 118208171548823) (lf 7047028807) (lf 1941613) (lf 117657945423896)) (node (lf 10551960966121102983190) (lf 123709085524113) (lf 1693423836756508760) (lf 1335416)) (node (lf 102816082665643) (lf 66526426865689) (lf 3359023) (lf 138552827412566)))) (node (node (node (node (lf 4765048839) (lf 15436021862) (lf 4765048839) (lf 4765048839)) (lf 25841409253391) (lf 120960373571738) (lf 3350935)) (node (lf 3422740499) (lf 1414163272303001626) (lf 57731273482311) (lf 3449251)) (node (lf 1269787) (lf 15772262603) (lf 16175194347) (lf 15369207836)) (node (lf 1335331) (lf 6241820693) (lf 8658067553) (lf 123157516910646))) (node (node (lf 1138699) (lf 1417361) (lf 14832803997) (lf 3490127)) (node (lf 46731190542357) (lf 614467) (lf 62129454243881) (lf 3539327)) (node (lf 12550643867) (lf 15906513101) (lf 16175177937) (lf 15369224222)) (node (lf 125356406571170) (lf 52232641470487) (lf 3547567) (lf 131953878499386))) (node (node (lf 42333143965709) (lf 819754100241744018) (lf 6375989279) (lf 3539297)) (node (lf 47830836371475) (lf 43435608825863) (lf 1630361895557480490) (lf 131951059927056)) (node (lf 85837127663781805736280084) (lf 53331750412361) (lf 139104664330421) (lf 15033172003)) (node (lf 1035927981061849222) (lf 1108004270018969750) (lf 3473695) (lf 15435874382))) (node (node (lf 81605370723237347941498886) (lf 170427993604118) (lf 15101264080) (lf 3457393)) (node (lf 118208171532435) (lf 7047159881) (lf 68726792478765) (lf 126454038577176)) (node (lf 87421577519247) (lf 1080987069898653840) (lf 68726792364093) (lf 102266258800686)) (node (lf 129205167055019) (lf 66526426767385) (lf 3506479) (lf 128657893703776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20be1b08457069d 0x20c60d081a70949 0x199a419c30b05ad 0x1ad42ed48358d6a) (w 0x20e634f85fa906f 0x20ee3fe84bb1005 0x1c0a41ec3fd0dfd 0x20fe414880107fa)) (q (w 0x20f640f883d0ff9 0x19f2420c69f0d39 0xb5a421c69d0d3e 0x1ad42fb48458812) (w 0x1a7434f8658908f 0x15c234ec4710cb3 0x20dc32b48498976 0x1652426c17b1097))) (q (q (w 0x1a62427c5c10d66 0x1ad432b48518d6a 0x215635a86b290a7 0x11c442bc5950cae) (w 0x216e35a861090b3 0x12a4335c5bb0cd5 0x215642a869890bb 0x2144302485f8b2a)) (q (w 0x94029801090a3 0x218e19b883290c3 0x1acc432c6b50cf1 0x21a62ca853710cf) (w 0x1722435c5bf0bc5 0x8d22e4c6830cba 0x72c110486d83fe 0x21c60f182aa90df)))) (q (q (q (w 0x1652439c8470cf1 0x16fc35f48758d7a 0x177a2f1c5e30b2a 0xf7a2efc5fd0d02) (w 0x7b4111487781f2 0x21ee083818890f3 0x21f6181830b07bd 0x5e2333c8650ccd)) (q (w 0x85c2c5487f8bbe 0x220e28385429103 0x218a2e7c6970b9d 0x108423d847d0746) (w 0x15ac2cc48858846 0x222628384ec910f 0x1662445c28f037d 0x3dc0c1488d8ace))) (q (q (w 0x224607b8186911f 0x60c07a80f70f39 0x22563ae80109127 0x225e20380f70239) (w 0x1d4444cc0870021 0x22643ca489b8efa 0x170435448998ef6 0x227e32e865a913b)) (q (w 0x11fa31ec6810c79 0x197431f48a186ea 0x1822451c5ff0c7f 0x229e13f88a58b72) (w 0x42454c6ad0c25 0x1d8400848ab8ef6 0x22be3aa8010915b 0x17b416485b50c59))))) (q (q (q (q (w 0x1ae635c85949163 0x22ce225844705ad 0x211245ac21b0b1d 0x16ec2fe44038806) (w 0x1f5a45bc225108b 0x1fa245cc7d908aa 0x22e445dc45708b6 0x22fe0c180f7117b)) (q (w 0x230639b845d0fad 0x230422f845b0e71 0x230e3b380109183 0x51c00848c585ae) (w 0x1d74464c143118f 0x1ad430248cb88b6 0x233e2de860c919b 0x1622468c5e104fe))) (q (q (w 0x218c469c4990936 0x235621c847d083a 0x1774327c69f0c9d 0x1ad432648d7878e) (w 0x176a46cc6990c9b 0x17722edc53710ca 0xcfc2c448db914a 0x4246ec2d70aca)) (q (w 0x1a0435d47518ea2 0x8942fec5950bfa 0x18062df860091bf 0x75414448e1844a) (w 0x238e22082d683ab 0x1e7c3ce83eb0f55 0x239e35686aa91cb 0xb5a2dec5bd0bc1)))) (q (q (q (w 0x8dc0df45e1886a 0x20643bd879511d3 0x1fb43ae81be91d7 0x23be31182c891db) (w 0x23c60d581ad054d 0x23ce24c849b0b15 0x6fa478c8f11116 0x23c43bdc8190ef6)) (q (w 0x16d42f648f5851e 0x1a242a545b58366 0x21c0c245ed8b6e 0x23e6077818291ef) (w 0x85415348fb8282 0x23fe1c783dc91fb 0xa22480c0870f05 0x622481c1a9035a))) (q (q (w 0x181a482c145010e 0xa0414f89079152 0xa7a485c2511213 0x50c0c1490d84a2) (w 0x1082488c0fd121f 0x1ad431c49138872 0x1d2248ac6570c73 0x166c40149178b36)) (q (w 0x168c3a349198b3e 0x1694401491b8e76 0x168c3d5491d8b42 0x23a43c3491f8f3e) (w 0x1822474c7610ff6 0x248611288399072 0x248e3c1845f0e5d 0x1f92492c4bb094d)))))) (q (q (q (q (q (w 0x14da493c74708be 0x1d3400846678cce 0x15ac48180109253 0xec40b180ce9207) (w 0x1d6400840a98152 0x24ae241874282c7 0x24b63fe85a3103d 0x1c820eec1a903b9)) (q (w 0x24be3dd8741024a 0x5ea35ec65d0d79 0x168c41449318bc6 0xa9a48ec91d1002) (w 0x16ec33f493384ae 0x1e141f587928b77 0x126419f851c8cff 0x24de13b8290926b))) (q (q (w 0x231a49cc6b50cdd 0x61c0c280f301de 0xadc0f682a09277 0x24fe0dc8290927b) (w 0x250622d84550fb1 0x250e16c838307b5 0x1e1a4a2c69f0d15 0x20ec0e588010476)) (q (w 0x1a64303857304f6 0x1a1c34485c10b6e 0x1ff424185930a92 0x200c40285510ffe) (w 0x14cc432866e928f 0x200427c883b09b6 0x78c02a82070476 0x1d842c982a9054e)))) (q (q (q (w 0x1ff4241893f0ffe 0x1ed412388050ffe 0x1e7c2b3894704a2 0x19be4a087e90ad6) (w 0x1ed433788fd1115 0x1d844a3824704a2 0x15ac3cf85670ff6 0x1a1a337c9410fd2)) (q (w 0xe2c1ed46b58d6a 0x23f619c832490cb 0x16124a3c421084a 0xe2c16b49498aa2) (w 0x1a2435686069297 0x161444e8686929b 0x94415b8549113b 0x115c39b494f8b26))) (q (q (w 0x254e337895188b2 0x1a624aac6990aed 0x14447e495790b6 0x52415684250842) (w 0x91c12883830f62 0x222a47ec5490a8e 0x12ec37a87e30482 0x1a642ba857307fa)) (q (w 0x120c47e86870b82 0x159c3cd87df0aa2 0x1f5c3ee87e10ad6 0x115c4a085930eb2) (w 0x612445c9530cde 0x9443d888fd8292 0x1a642e086870a92 0x24ec37a83fd0aea))))) (q (q (q (q (w 0x1e6c3ef85510906 0x1f5c3f0856b0ace 0x24ee22b85930eb2 0x256608280ff0021) (w 0x24ea4adc4990a35 0x19bc4a989411116 0x2b408288c69117 0xaa2463c187030a)) (q (w 0x239c34d493b84de 0x243e07f890e9283 0x19bc22b888b0fcd 0x19be33784570fca) (w 0x222e113883904f5 0x169a4a9c25103da 0xc2f2895d8d4a 0x79c0f7895f8366))) (q (q (w 0x7be2a9857483cf 0x25863ff84570fc1 0x9ea4b1c3fd0ae9 0x15443a349659242) (w 0x1d24495854912cf 0x25ae356868892d3 0x25b639d845f0fb1 0xe3c4a3496f92a2)) (q (w 0x22b44b9c14312e3 0x1e1c45d80870112 0x25cc0b149758fb2 0x240648087830112) (w 0x1a624b9c0ff0305 0x253413e49778d6a 0xeec13e49798a92 0x16dc34c86070aea)))) (q (q (q (w 0x164c34386890b82 0x9f442885748777 0xeec2a583bf076a 0x22ec3ec43b58b26) (w 0x115422b87d68777 0x1a1e0688182877f 0x89a4bdc56b0f35 0x15ac1dd497d83da)) (q (w 0x260607e818292ff 0x1cda4c1c5511005 0x22fc37a49019202 0x207c2b387f4917f) (w 0x261e22b87e4930b 0x1f944c4c5510fcd 0x259e4b387489317 0xa4bdc97b0fad))) (q (q (w 0x6122d3c5a90b4e 0xff423945a9826a 0x242e0e5890a88e7 0xed612885510769) (w 0x22b24c6c5510a95 0x1ab42fc498f8286 0x9f24c9c6131323 0x6ac11a499584a2)) (q (w 0x231a4cbc5970352 0x7b43c949998012 0x115c3cd499b8f82 0x261c401499d8f3e) (w 0x1f9c22b8804930f 0x268602c8424933f 0x9fa4d1c3e30ae9 0x94415149a58396))))))) (q (q (q (q (q (q (w 0x26a60e58226934f 0x16122dfc5bf0c35 0x186e2c98431056e 0x115c30d85510fc9) (w 0x115c2d487170fce 0x18442e086a912a2 0x254422b88be9357 0x22fc2a88962917f)) (q (w 0x1a642c9899f0fca 0x22fe22b86110b82 0x50c00880890f05 0x26ac02881ab117e) (w 0x1f7a45fc95108ae 0x159c45f82270396 0x16dc2fc81e308ae 0x22fe4d5806b0c26))) (q (q (w 0x22e645f84571171 0x60c01280ff02c5 0x22fe4a8845700a2 0x3fc1eb89a10021) (w 0x22fe45f8189020a 0xe424d0c1ab12a2 0x26843eb49ab8162 0x115c45c89a7023e)) (q (w 0xefa45cc1e308aa 0xefa4d0c95112e6 0x22fe4a881ab117e 0x115c45f81490f61) (w 0x115c4bd88b912a2 0x72c25448b988aa 0x6bc24a8486917f 0x2684430818292f7)))) (q (q (q (w 0x25ec27a84570eb2 0x22e44a883bf0ace 0x25640c4866f0b2e 0x13d419184570eb2) (w 0x165c45c856712f6 0x21864a883bf0cde 0x22e614f885b0d51 0x1c5c12882b70c36)) (q (w 0x47c0a481350f62 0x267c3f2855110c2 0x115c1df856b133a 0x10c42c043bf92a2) (w 0x94415687b48c37 0xa44634861848e 0x22ec40189a307b6 0x1a2c2a583830fb2))) (q (q (w 0x18542e085b90d32 0x164c128829f0c22 0x25fa345c3bf0ec2 0x4141dd48bb877e) (w 0xefc0a18147115a 0x25444c1868a92a3 0x22b415b88bb0f3e 0x4d40a387b50e36)) (q (w 0xefc40281490286 0x1a2e1df896d023e 0x1d8445dc9590305 0x1f6422f873b12a3) (w 0x13d24bfc3bf0d16 0x25fc4c1c05100a6 0x19bc2cb856712f6 0x26aa4bfc3bf0776))))) (q (q (q (q (w 0xefc4b649a187ae 0x108c1d289a092db 0x25fc4b68189084a 0x25641dd49a18d16) (w 0x25b40c489a10646 0xefc3b0868b12fe 0xdb429b43bb8cde 0x19be25d8576877f)) (q (w 0xc8c22b87591175 0x72c4b2468b917a 0x1a2c4a848bb8f0e 0x22ea345c8bd0646) (w 0x159c3fe806b0112 0x94402b8143115a 0x25bc34581490f6a 0x231c45e856b0f3e))) (q (q (w 0x1d864b788bd0ec2 0x1ed245dc613134d 0x12ec3f1495184a2 0x1a6427785770a0e) (w 0x181445a85c1040a 0xf6c0e583e304f6 0x94404480290f06 0x5240a187b10022)) (q (w 0x261c3ef841b0832 0x164c2cb8187133a 0x159c4bd856b0776 0x1d8422b875912b2) (w 0x25bc45e868b00ae 0x1d66483827a8d17 0x423b0c5070b11 0x5240a182050112)))) (q (q (q (w 0x231c02889590306 0x13d427681ab0a1e 0x231e2b3859712f6 0x6124b2c2510a99) (w 0x121a4b6c05500a2 0x10f4471497f8ad2 0x22f24c3c41d11c7 0x1a2c1dd896f118e)) (q (w 0x231e1d585648d17 0x16324a9c1cb12a5 0x264434449a184e6 0x26ae03686d68d13) (w 0x109c4d6c54f0b19 0x26c60a58420935f 0x185c339c6810ce5 0x8d401581de9367))) (q (q (w 0x9cc2b241df8b2e 0x106419d858e936b 0x15c34583bb064a 0x13744d982a08777) (w 0x25bc1dd81849367 0x26de35686708777 0x26e60c483d70849 0x26ee456845702c5)) (q (w 0x26f627b854f0b15 0x51c0a189991375 0x22f44b783bb1372 0x26e629f85188777) (w 0xa724dfc4f70b1d 0x13342a149c18b7e 0x21ce43982229387 0x88c4c8c9910ce1)))))) (q (q (q (q (q (w 0x115c3da49c589be 0x52415649c78f62 0x271c0a482aa9393 0x78c0f689c792de) (w 0x25ba4e5c68b12c2 0x22ea4e6c8bd12e6 0x273245dc5f90b6e 0x163a4e6c96f0286)) (q (w 0x6e412f49cf875e 0x82410381490552 0x8262b581ab00a2 0x27463fe84570fbd) (w 0x184c2db85f91352 0x47c0c149d3934e 0x1ac008810513a6 0x271c2b5899d0ace))) (q (q (w 0x1a2c4b783bb0412 0xf5c0c149d3843a 0x25bc0278053084a 0x254c3b549d58776) (w 0x271c4ea89d30ede 0x272c4e6899d0412 0x1ac4b7868b043a 0x22f42b3856b0776)) (q (w 0x191635286448413 0x8244ba84571201 0x25bc0b6868b117a 0x1a9431942098776) (w 0x1e0c04481628777 0x61c0c1804f0286 0x10740a583908c67 0x164c337468b8846)))) (q (q (q (w 0xf7418282f08cdf 0xd2c254490187c2 0x16e4338866909be 0x89c2fc85fb0b6e) (w 0x14d21a5c48303da 0x1a7c334467189f2 0x1a7e21b82d68cd3 0x6224a9c4370839)) (q (w 0xce421049758286 0x133e2678542938f 0xb5a4e5c3ab05ad 0x15d24e6c401080a) (w 0x25dc2a549d392ee 0x25ea4eac5510aea 0x27324ebc4f30a4a 0x10d434f49d9886e))) (q (q (w 0x238647086a293b7 0x15444eec3f10ae9 0xadc44e854a93bf 0x9f244ec59304a2) (w 0x80411a4907920e 0x278e439853493c3 0x19ba49ac21b1269 0xa22470c1cb11c2)) (q (w 0x1bac00849e583ba 0x241e12889068dd7 0x6e412249e7934e 0x27ae0f689e693d3) (w 0xb24001895d0c45 0x2ec01b80330c47 0x65c08a8117017e 0x1e0c4f587b08067))))) (q (q (q (q (w 0x257a05fc79b0fc2 0x7244aec249049e 0x9fc13e81e109fa 0x19e430485370a6a) (w 0x17dc2fd85c10b72 0x16e62c981ed0446 0x12ec0e586670949 0x199e03181648c13)) (q (w 0x22a304c5930c11 0xf341b981870462 0x1d9c23e847b139a 0x27ae0a388c9082e) (w 0x1544156889d0ea9 0x6ac0d6870d0eee 0x1d5600887511156 0x27a444ec37505ad))) (q (q (w 0x20414889ed837a 0x10dc0c28755010e 0x11ec213843b0872 0x41c07b83cd08fe) (w 0xe2c1c789eb0306 0x2040c247558706 0x14840a3837d13d7 0x3fc18182f1118a)) (q (w 0x165c1ee847f07b2 0x25624f7c437086a 0x10940c1818500a6 0x27bc4e687671192) (w 0x23123b3c755086e 0x15c0a1830b0802 0x108423e847b066e 0x1d563aa8767083a)))) (q (q (q (w 0x1d9e14882610511 0x2326203859713da 0x23241b889e90ecd 0x165c0a4841708fa) (w 0xf7c20383a30306 0x9c041802907c2 0x2408281870112 0x1d562cb8755000e)) (q (w 0x1d9e23f833d08f5 0x232616582d10822 0x27b60c280ad030d 0x27be3f6845b0fb9) (w 0x1e6c3ef88e10fc9 0x1fd24f8c7e30f06 0x1fbc3f9879d11c2 0xf8c4f8845b0f0a))) (q (q (w 0x147c045809308fe 0xce419285250a4e 0x3f403584250842 0x50c0c181850162) (w 0x24e3aa80070016 0xb3423e886308f5 0x58c22d88948673 0x10640c1802511c3)) (q (w 0x27bc04980530672 0x22c40d943398eaa 0x27c61c884249163 0xce416687550126) (w 0x7b41b289e28673 0x14843f887f309f2 0x1e724f1c5930a4a 0xa7c0e582470512)))))))) (q (q (q (q (q (q (q (w 0x17042fb8611044a 0xd9425d85370cf2 0x88a2e0c5970b26 0xa8430985b70bf2) (w 0x147c3f885f783da 0x1fcc2e087f48c23 0x1b544f187ef0c22 0x9c04182b70f0a)) (q (w 0x1c643fb87b30112 0x24c3aa87d7112a 0x5fc0a3811f00d6 0x170619c81350292) (w 0x91c14482510f35 0x17e42db8613053e 0x255c33745b78b2e 0x1bd43f2829f07e2))) (q (q (w 0x1e6c144828d048e 0x1f8429287df0396 0x16dc111822503da 0x5fc08f806b0b2e) (w 0x1e0c01381490f62 0x51c04981630112 0x17dc3f045b788b6 0x1e0c2db87e30a3e)) (q (w 0x1f9c3d88089056e 0x170422d81630e2e 0x51c08f806b0126 0xce619c81350292) (w 0x170623e830b08f5 0xce619c86118872 0xdf4309c33f0b1d 0x58c041847d0672)))) (q (q (q (w 0x22140a3809308b6 0x255e21c875513de 0xb5c4f1c3ab0b11 0x235229cc3710a72) (w 0x20c1be82d10722 0x51c29c8957112a 0x10e423e847b110a 0xce43aa89ef0126)) (q (w 0x23561c8841c8a73 0xdf44abc2d1066e 0xe8c20e49f388fa 0x147c16b832513eb) (w 0x20c4f949f786e2 0x51c4fb8093112a 0xce423e847b110a 0x16da4f9c75513de))) (q (q (w 0x1f9c3d887e3056e 0x27dc4f9845b0e2e 0x22140a38149026a 0x1d544f7847d08f6) (w 0xce44ed85390672 0x1fc219cc75513de 0x1e1229cc7e108b6 0x1f8a2dbc78308b6)) (q (w 0x255a4f9c7f308b6 0x255e3aa847d0126 0x40c15b890b0f39 0x1c643fb87b30fde) (w 0x34408f845b1196 0x40c1da879a9217 0x1f5c3d887e70fca 0x16dc2c4890b02c6))))) (q (q (q (q (w 0xc94292852709c2 0xb5c1d183ab083a 0x11f423d830b12ae 0x5240a381870126) (w 0x27bc19c8185026a 0x149405f49578eaa 0x94448481cb0fbe 0x1f9c08182b70f36)) (q (w 0x24c0b187b10e2e 0x4d40a48147023e 0xce40c380d1030a 0x2fe10e89570872) (w 0x12cc188830d08fd 0xb429282d70912 0x232c485875d0056 0x61c2cb80bf08b6))) (q (q (w 0xce40c281350292 0x10e421a875513de 0x22e205fc957086e 0x1e742c3c58704a2) (w 0x1ecc08182b709f2 0x116c46587190fee 0x1e6a3aec11f0b26 0x40c15b84f90b0e)) (q (w 0x58c3d887170fce 0x149c4f985390eba 0x10e405f85b70a46 0x52409a8957084e) (w 0x6140c3811f028e 0x164c3aa80930672 0x2fe18282ee8127 0x1a0a19cc36d08e1)))) (q (q (q (w 0x100c43b45878cba 0x1d5621c858c8d07 0x1d761f0830507b9 0x5da45cc9c70849) (w 0x11f2465c45d01b2 0x21542ba490986e6 0x242e2a888558b2a 0x121a4abc85708d9)) (q (w 0x15c19244878ace 0x5ea4e3c421083a 0x146a4fbc27d11b6 0x524154451b8686) (w 0x27ee27c84d893f3 0x27f6206840b05ad 0x146a44ec3711139 0x11c228dc5430436))) (q (q (w 0x4940bb49ff9096 0xff434e85769403 0x634372469d8976 0x14342764a038d82) (w 0x161e2c3865a940b 0x9f432dc8cf0ca1 0x236e46d827c919f 0x14c24ffc9ff02ed)) (q (w 0x235c0bb4a0786c2 0xd7c23848d781ce 0x282e0c986ec9413 0xf1c2ca86bd0ca1) (w 0x283635b85948d7b 0x1ada507c43112ad 0x1654355c6ab0d5a 0xb22508c5810d6f)))))) (q (q (q (q (q (w 0x1aa42c1462d8c5a 0x181642986049427 0x1ace359885308d5 0x1af2328c65d0ca1) (w 0x16fc35f46bd81ce 0x28562ca82a310a7 0x183a421c8430a61 0x9f435f860f8c42)) (q (w 0x286606d8a178b2a 0xf7250dc2b70e1d 0x160a016c3d9005a 0x1cba355c5950d56) (w 0x183c1404a1d81ee 0xb417883d8943f 0x288e1f183d89443 0x5da512c85f1091))) (q (q (w 0xcfc23b4a2781ce 0x219c2ca4a298686 0x28ae25d84a290cf 0xbba313c6270591) (w 0x28b625684af005e 0x1cba517c4d10959 0x25640788a0b9416 0x254a3a6c74d0022)) (q (w 0x18ac1644953863e 0x256618f841c8c57 0x128c25481e10995 0x1ace35985948997) (w 0x1092518c2430d95 0x214c2ca4a33829a 0x28d6073827c90a7 0xa7a51bc51f099d)))) (q (q (q (w 0xd6423c485390a6 0x28e61ac853688f3 0x28ee23e83a908fd 0x61a51ec2e1105d) (w 0x5e251fc183009e 0xb641aa4a4180de 0x291603786ca9487 0x76a130c1ad04c1)) (q (w 0x126c2b041db8352 0x159624d85648ac3 0x97a244c1af0911 0x6ac102425f835a) (w 0x81e0d58206840b 0x158a131c1ad04c5 0x6b412e45638936 0x146624c851884bb))) (q (q (w 0x1472268c49709a1 0x126c463451d8932 0x25fe0d7897e918f 0x121a4dac49b1369) (w 0x68c0fa4487835e 0x21262d0884883eb 0xb9a264c48f0991 0xafc18e42e7857a)) (q (w 0xc6e15f831a863b 0x14122aec4930ab9 0xb041c445058922 0x7ce0d181f28713) (w 0xb920e8c1a103a1 0x69c24242e5857a 0x258e2d18962890b 0x27824dcc4991371))))) (q (q (q (q (w 0x265c0ef49e1810e 0xce62d2833883bf 0x27fa0f3c1a303cd 0x168c34e499788b2) (w 0x237646988dc8d3b 0xa2d8c5b10005 0x16ac00145b38b66 0x16b62d680028b57)) (q (w 0x6ca001c5af0005 0x179c0d945af8bca 0x179e2f481b28bcb 0x9b20d9c5eb0365) (w 0x1894164426d8c06 0xb2631482c88bd3 0x16522f5c6bf0b29 0x1ab413645958d76))) (q (q (w 0x171e34085c684db 0x17622eac65d0ba9 0x18842e545d98cba 0x180e35286608b97) (w 0x17ba2e8c6a50ba1 0x1a9c2d545ef8d4a 0x179635385e48b57 0x170a2f4c6a70bd1)) (q (w 0x1a5c2d645c38d2e 0x188634b86268b5b 0x179a001c6770005 0x19dc16445e78cee) (w 0x189632a86488593 0x18aa2d8c6550b61 0x187c2fa46278caa 0x16ce30f85b28beb)))) (q (q (q (w 0x420d4c1a90021 0x6bc00841b7836e 0x67e0cf8010835f 0x420d5c1ab0021) (w 0x6d400841ad835a 0x187e3b28010836b 0x42314c72d0021 0x1dcc008462b8ed6)) (q (w 0x195638680108c93 0x4232ec7770021 0x1b2400846618ede 0x2600481be8023) (w 0x6fa006c00d037d 0xb0c242400f801e 0x125424441bf891a 0x12261d389b4890b))) (q (q (w 0x278233bc33f1371 0x117451346818a4e 0x1a9622e86bc8d2f 0xfbe1f783e70c4d) (w 0x133c353c21b12b5 0xa1614282628d5b 0x1aee00680090359 0x130626084c31161)) (q (w 0x81a35eca1b0b09 0x2c44f246bf80aa 0x2d415446c9800e 0x1cb643385348e1b) (w 0x1d962ba88d90789 0x6123b5c60f04f9 0x14842cc476f823e 0x1a9e35385428ee7))))))) (q (q (q (q (q (q (w 0xd641bc8a4506a5 0x236622689088eef 0x24a24adc051040d 0x26d6006800f0012) (w 0x26e63c5828f0482 0x10824f0c4f90e59 0x286e08f89ff8706 0xcdc20e4a27878a)) (q (w 0x21d42de8176948b 0x29262928598948f 0x1d92525c6b70b09 0xadc525476581b6) (w 0x17863c585e09497 0x1cba526c3a70b19 0x85c28e4a4f82ee 0x294e06883de94a3))) (q (q (w 0x148452ac5690b31 0x1414313867494af 0x19b426445058426 0x148444644c98bca) (w 0x19d62f0847a8bcb 0x61a52cc52514a9 0x2b44944a5b8106 0x24a252ec3dd005a)) (q (w 0x107421080ad00ae 0x297e1c583dd005a 0x1dda2f1c5e31481 0x1e523bbc8750c7e) (w 0x2862530c90b0eaa 0x2982531c77d04a2 0x15a45314a6587c6 0xd3c3bf82e10f1a)))) (q (q (q (w 0x1cbc2cc863f0292 0x11f41ac877710ea 0x10843c189c70a3e 0x29923bbc41d062a) (w 0x1e2c16b86750756 0x10042db46758f26 0x1e2c16b867508f6 0x140445845e18bc2)) (q (w 0x47c34346758a06 0x51c0a189288d0f 0x2996433853094c7 0x24c2533c4f90a61) (w 0xc5420e4a6981b2 0x29b61c183dc94d7 0xb9a364c0b70d91 0x1e2c4da4a6f8c5e))) (q (q (w 0x6600c82e6936b 0xf72359c3610d65 0x114c16b4a7181ee 0x12ec29b445388a2) (w 0x278a53ac36114e7 0x18bc00c49e38752 0x118c2f48353069e 0x131c29b401987f2)) (q (w 0x15cc25d81be94ef 0x6cc133854914f3 0x1404313866314ee 0xfcc2c085850a06) (w 0x210447385bb07f2 0x28342ca86b3128a 0x29ee1b085510d72 0xf6253ec4f90b01))))) (q (q (q (q (w 0x12b253fc2d90706 0xba42908567099a 0x2a0e0df85489503 0x26d2542c2e90959) (w 0xbb443b49b5851e 0xcbc195834e90ef 0x11400a85b2950f 0x28c2544c355069e)) (q (w 0xcec1924a318336 0x2a3609a84209517 0x2a3e3ca89af10a9 0x2a463c9867f1216) (w 0x15242a380a70711 0xc7c2018a5c814f 0x1e2c20e84210646 0x142418f84ec94bb))) (q (q (w 0x2a56283858e9527 0x108c1c7813d1251 0x242c3c94a97883a 0xd3c022831c9533) (w 0x26d43764a9b86aa 0x2a3c3c949b58332 0x147c4414a8f9532 0x41407c8a0a9107)) (q (w 0xba4341474d8e9a 0xc7c19182d71252 0x2a5a505c5670f16 0x642b3831510ee) (w 0xecc3c087890f1a 0xf8c1fe86ed07e6 0x127c2b94877884e 0x118c43b84831536)))) (q (q (q (w 0x1e043c486210c6a 0x154421683f907e6 0x15ca43bc4310e1e 0x21dc0534a998976) (w 0x21d44a288410c7e 0x154447786450d72 0xecc3c08789085a 0xb5a43bc3f307f2)) (q (w 0x163c24285131502 0xb9a54ec78b152a 0x18d418e8a9b0002 0x17a431080190c5e) (w 0x623183f307f2 0x1c3c16c8683152d 0x4193842f150e 0x134c52e838f1416))) (q (q (w 0xecc3c087890f16 0x159c52f83fd0dda 0x621383e30f1a 0xc9e06880f7149d) (w 0x9542a684d71429 0x1cbc3bf8a471512 0xbb44948a63029a 0x47c19383df05b2)) (q (w 0x10742118383071e 0x1e243168019062a 0xecc213874b0f02 0x11941f983f907c6) (w 0x21ac1fe86ed08c6 0x18fc35c89450bd6 0x663c6856710ea 0x1e3c00c83350a69)))))) (q (q (q (q (q (w 0x297c54e87910002 0x118c1f1878d0ace 0x16542dd88750c7e 0x1e4c54788770f2a) (w 0x1e42000c4271522 0x109c3c98a73152a 0xb641ef40198f2a 0x19144d680a6864f)) (q (w 0x120c3c0878911de 0xcd419584d889af 0x25141d984d6866b 0x120c19a878f0d72) (w 0x16ec00080190f1e 0x1e545068595136e 0xfe4548842710ee 0x1e4c547846307e6))) (q (q (w 0x1e544d685748003 0x1e4c35c88411216 0x1114518870e8033 0x644ab890b0f2a) (w 0x435987910f26 0x135e0c78a1c8033 0xf62310c5150b15 0x26e4376463585d2)) (q (w 0x1a0e3c9801907fa 0xf6452e82e911c5 0x2a1243bc5670f16 0x143429882d70972) (w 0x14942b384ed09ee 0x1c3c26b83de9253 0x163c471844505d2 0x151c2b7853109ee)))) (q (q (q (w 0xe2c50589290902 0x159c43b8383071e 0xff437683e30f16 0x1e3226bc67f0f26) (w 0x1e5426b878d94ea 0x1e043c484d314f6 0x25143c980190e96 0x11bc2ca85bb0d72)) (q (w 0xd840008875113e 0x29f226bc6830f22 0x238c53548778aa2 0xf6416c82e9105e) (w 0x1840b449298ace 0x1c3c365814d088a 0x9440c781950efe 0x3dc3a6877d0e5e))) (q (q (w 0x26d4387406181f6 0xc542c78a970a2e 0xba441788e305ae 0x1b2e3c582d905da) (w 0x3ec0308a170ef9 0xe2c36583df01a2 0xf8c3c585671252 0x641fe86ed0cfe)) (q (w 0x21d444f846f0c7e 0x1e3c43b879506c2 0x1e4450688e709ae 0x1e343c980010d06) (w 0x1e442ca85bb0f26 0x5240c140018d06 0x18619184228033 0xc1c25744d7829a))))) (q (q (q (q (w 0x159c5244307896e 0x159c17683de8cff 0xbae17582d68d07 0x1b2e18583111105) (w 0x1cbe21180b50721 0xb4421b831f12a6 0x10343bb86ec8e9b 0xb343c5889d08ee)) (q (w 0x1e364fe847a8eef 0x1e4c0008a610f0d 0x140415a85829253 0x198c33283ef0b6a) (w 0x151c2a581bf049a 0xd3c53b82e1076e 0x1e043c483e308f2 0x16ec49485510e96))) (q (q (w 0x16544a288e70c7e 0x1e4435c8a0d10ea 0x1e1420e83150eee 0x1e1c2f084d30f26) (w 0x292c38744798002 0x1e4c2a884270876 0x22123bbc0010f0e 0x2d400087870f16)) (q (w 0x1ddc23c89298722 0x1d342f082cd0ac2 0x11e63ca80010f0e 0xb442b0c89d08f9) (w 0x43c387778f16 0x271c1668928936b 0x43c389b50bc2 0x4e416888d49253)))) (q (q (q (w 0x11f444285e1066e 0x160c15b870f0b82 0x1e2c494879109f2 0x283447387930aa2) (w 0x1e3e00087870f1e 0x1e3c213843b0d79 0x1e4c2a880010f0e 0x1e5423c8a0d11ce)) (q (w 0x1ddc2f044798efe 0x43c385e1086e 0x11fc1f188548d7b 0xdd43c987778aa2) (w 0x1e5435e80010f0e 0x11f419b868a8d7b 0x1e1c2f082d1086e 0x242a23cc4790002))) (q (q (w 0x1ddc3ca468b87c6 0x1c3605b870c8eef 0x6cc33a83ef03dd 0x1c3c10982b90a02) (w 0x109c21d85850b02 0x1ddc1ac8a770b82 0x1e143a587810f12 0x239c35c88410f22)) (q (w 0x15442ca85bb141a 0x1e1c23c82f30f2a 0xfbe3c986bd0002 0x11ea23cc1fb0555) (w 0x1a9a3bbc5610802 0x1dfe1658521099a 0x152a3c7c0d114d9 0x11ea46ac4210706))))))))) (q (q (q (q (q (q (q (q (w 0xc54211468b8d16 0x434587869253 0x10dc345c7950f26 0x26d600087870bc2) (w 0xe5433281bf0a8d 0x242c33a85b50976 0x11fc1ac8a770a6e 0x16ec35c89450aa2)) (q (w 0x1c3c15c85030b2a 0x1d2c3c087890876 0xfbc4da840505e6 0x21dc2c080010f0e) (w 0x239c34584270b0a 0x154435e8791141a 0x17821f7c7950f26 0x10e42e0847d0c26))) (q (q (w 0x6000878707de 0x2d41f7c3250845 0x1a2e4e383910016 0xb5a35ec3831519) (w 0x294221fc443087e 0x1c3e27684f50686 0x1a0a3a5c51f0b31 0x215c2374789820a)) (q (w 0x2a6c1dd88ee90af 0x26e609a8182936b 0x12bc256802f03b5 0xa2413782609417) (w 0x287608181d904c3 0x1a0a518c3830839 0xcf44194a4b8212 0x14242a148338752)))) (q (q (q (w 0x1cbe397841c949f 0x2946047811302f5 0x12cc015828703b5 0xc7c50241db87be) (w 0x2976287858e940b 0xa9c15580b304bd 0x29861ac847e94bf 0x151a531c43908f5)) (q (w 0x11f2535c6b9128a 0x293a536c72f10c6 0x35c0bb4a4f913a 0xd0c19d841c94eb) (w 0x299e1b08a6694f7 0x81253ec3a30e5d 0x9a42ae4a85842e 0x163a134c5470a9a))) (q (q (w 0x103a546c2d70a1a 0x103e28386cb13c6 0x18ba32cc65908d9 0x71c2524a8f8bd2) (w 0x151413e44c38986 0x2a56073817a9523 0xb5a54bc23f11e9 0x1b2e28386cb13c6)) (q (w 0x137a4f1c3eb08e1 0xc445174a9b83e2 0x1a642b84a2f895a 0x2a7e289858e953b) (w 0x14da550c2d10a31 0x161e1b683390b0e 0x2a320c0c12f0301 0x15942c84a8d9166))))) (q (q (q (q (w 0x2a9621c847c9547 0x27da000c0010f05 0x16fc15049f781ae 0x2aa61d189c6954f) (w 0x2aae289850705ae 0x2ab600085a30f25 0x1e4a557c4370ac1 0x2dc1c84ab18b36)) (q (w 0x1e2c555858e9567 0x2a943ca478b8872 0x455687871562 0x1e2c2d087909557) (w 0x1e54555830b0f26 0x455687871562 0x1dae128876a8f17 0x1e2c2cd8a630f29))) (q (q (w 0x43c985a30f0e 0x1e2e10d858a8003 0x6123c8c2770b15 0x2ab60408aab828e) (w 0x19d2558c11b02d5 0x1d422acc55b0ab2 0x101c1ef4ab5825e 0x2ae607b86ee956f)) (q (w 0x2ae2521ca4307bd 0x11843d588e507fa 0x131426386749573 0x2ad60988ab48ceb) (w 0x16ca55dc5510f55 0xb5a55ec12b025a 0x1d4255fc44d0892 0x2b063d1800f001a)))) (q (q (q (w 0xaaa561c5510a8d 0x245604ac5827e 0x2b1e0ff82aa9583 0x61234fc3a90d3d) (w 0x24541a94ac98266 0x2b063d18ac0922b 0x1eaa565c56711c9 0x15bc2c04acd87fa)) (q (w 0xaac05982a6959f 0x2b4e1b0879a95a3 0x2b563d483650d99 0x166256bc28f1581) (w 0x66c3844ad98412 0x2b76471842095b7 0x97a56fc2510a91 0x13dc29a4ae184e6))) (q (q (w 0x151c4a6827e95c7 0x2bc01281ac929b 0xea61d4842095cb 0x151a573c55112f1) (w 0x88a4bbc84912ee 0x7b44394ae98c02 0xea416b48738ce2 0x25d607f89748753)) (q (w 0x6b2575c1051159 0x51c4dd4aed815e 0x25d40c38185020a 0x26ea4bac8bd12de) (w 0x25d40438089121e 0x2402577c8bd12de 0x7f41554af1871e 0x51c0a189ba95e7)))))) (q (q (q (q (q (w 0x22e41d44af592de 0x22e629185988753 0x6a60d581a90469 0x263a57bc25104f5) (w 0x12044b2498f828e 0x2be621284f50706 0x26723acc759053d 0x14943fe4afb8512)) (q (w 0x1ad41128af90396 0x211e5778787108e 0x2004279836515c5 0x164c292851f12f6) (w 0x13ce42386790b32 0x211e11189930539 0x88c2fd88a504f9 0x2bbc3c3896103da))) (q (q (w 0xaac3da886101a2 0x41407f89bb00a2 0x22f40c18107133a 0x13cc4b7897500d6) (w 0x1b5c03587d90412 0xaac3da899d0102 0x4144dd805100a6 0x60c08380ff12ea)) (q (w 0x2bea279c96f117a 0x22a415189a7048e 0x1e1c0f682230bf2 0x1ed408f806b15de) (w 0x82457a80270292 0x25bc4ba84f302fe 0x22ee45d822290c3 0x166445a851f0489)))) (q (q (q (w 0x2bbc10482b7133e 0x267e0e582249327 0x2bbc3c3852513a2 0x13d454284ec934f) (w 0x153424089a7150b 0x185c30a8845128a 0x26741288993053e 0x105c43087ff04c2)) (q (w 0xa41f083830836 0x1ed438d8083004e 0x51c0a18af502fe 0x13cc08f8149026a) (w 0x82445e897500d6 0xa02279c96f15de 0x20e60e589a91072 0x14843f1836d0b71))) (q (q (w 0x1f6c0f6883913a2 0x2bbc3c187570f8a 0xa022dcc4f308ae 0x14944e881cb1242) (w 0x1ec412885b912c2 0x20402886d30556 0x26743c18163007e 0x109405888bd020e)) (q (w 0x1ac279845715de 0x25bc0c1802501a2 0x1f5c07f89ba807f 0x60c012803f00a6) (w 0x13cc22b845512de 0x72c45b8616807f 0x14944c989d1053e 0x13cc22b8aef0f06))))) (q (q (q (q (w 0x25840f688ba8b73 0x9844ce82510b72 0x9c01483e1082e 0x2bd43d887170106) (w 0x2bbc10487d70f06 0x1ac279845708aa 0x50c09a8149023e 0x2b644b7803f02fe)) (q (w 0x1bdc07f86ea807f 0xfe01f897482ff 0x257a104c1dd04c1 0x151a0e2c1cd038a) (w 0x13dc27844f38906 0xaf454782e48b73 0x20e630082208f07 0x2186161848d12bd))) (q (q (w 0x166245bc1cb037d 0x147c54248bb8a56 0x8240138260917b 0xc9e1f18326804f) (w 0xea2490c5510ae5 0xea61f083dd05d2 0x25860a180b10311 0x25be09a84450845)) (q (w 0x25d621183a50721 0x2c08649939466 0x25d4212499d800a 0x269e0e587fc92eb) (w 0x2b724d4c0f31159 0x10f6166843d149a 0x26ee12482b10539 0x136a4e8c5170b1d)))) (q (q (q (w 0x742519c1ed0906 0x6122f8c5ab0be2 0x1744af4a4d8262 0x120c2a4405b80b6) (w 0x13bc19d84f480bb 0x1c403e86c4951f 0x1cdc03686d295b3 0xb841aa4ae395b2)) (q (w 0x2bd61b2853695df 0x1e7a57cc07d1261 0x245423849a7934e 0xf1248ac5a506c2) (w 0x10dc2114afb81ce 0x49438b4afd863e 0x1c9257fc7b10e6e 0x2c063df8745024a))) (q (q (w 0x13ba581c43108d9 0xd4a285c51f0a16 0x16945034b0586c2 0x27064e085ea940f) (w 0x7ce0f985b10be5 0x22ba583c2370011 0x2c263dc800d0012 0x3cc585c089030d)) (q (w 0x2c3e0a188f8961b 0xa92584c00f1611 0x7f40d54b1184be 0x2400686289627) (w 0x2c5639f800f0e7e 0x2c5e2c583af0ac9 0xe3c1ed4b198b1e 0x21c04481b69637))))))) (q (q (q (q (q (q (w 0x196632c8574963b 0x260258fc0b70849 0x2972590c2890166 0x159252ec50f162e) (w 0x220410b89cf939e 0x2c8e01d811c962f 0x81c1a185230a31 0x2206440858d0b16)) (q (w 0x85c28c8523040d 0x220416883af0b1e 0x2c960448188875f 0x12d425985250909) (w 0x2ca613782a6964f 0x1f8a2b1c9cf0ac5 0x22ba4e7c36306da 0x1ee40074b2b828e))) (q (q (w 0x50c4814b2d8282 0xff43724b2f820e 0x51c5974b318e4e 0x2cce2948598965f) (w 0x41c59acb2f0305 0x77e02a81de966f 0x5aa59cc12f12e5 0x2cee226847d0682)) (q (w 0x2c924b9c14112e5 0x25c40d54b25820a 0x7fc0fe8149164a 0x15ac0e9828883fb) (w 0x2cf619d89cc964b 0x41c04080831205 0x21ee0a4887a967f 0x6aa25ac5250969)))) (q (q (q (w 0x15443714b4180b2 0x14ee29d858a9687 0x5140c280510555 0x61457282a8968b) (w 0x2d1e170879a95cb 0x2b925a4c4830f49 0x1c43664ae5968a 0x2d361a185189697)) (q (w 0x2ca42c6858b03fe 0x6b41564b4f84ee 0x60c0588946835b 0x2d4e15681ff16a3) (w 0x5940b3834500d1 0x21b6293886c868b 0x28b25aac3e308fd 0x2d4a516c2cf092e))) (q (q (w 0x2c5a84b538016 0x162c5a6858c96a3 0x2d5e1f1847a969b 0xddc16b4b59884e) (w 0x238c2c7437386e6 0xdfc165838096b7 0xe061b0846e86ff 0x1dfa5aec4bb0a65)) (q (w 0x270a3bfc2cd113a 0x25142a649c38a42 0x2d8644e847696bf 0x1b125b1c5070b15) (w 0x4fc2104b658486 0x167427c8a6496cf 0xc4618884d094cb 0x1d925b4c1ed09b5))))) (q (q (q (q (w 0xd4458476587e2 0x168c4164035806e 0x164201bc919100a 0x21742ca491988a6) (w 0xfc4378485d8906 0xc342684b6b8f82 0x1bac1f8865c96db 0xfac1f886f896df)) (q (w 0x1c141f6880296e3 0xff437b4b7396e2 0xff43734b758fd2 0x2c8607e8b2096ef) (w 0xdf25bcc5270b31 0x1fd25bdc2cd05a2 0x22525b9cb7316ea 0xfb43804b7d9206))) (q (q (w 0x27f44504b7f8ffe 0x90458a4b818596 0x29d60c58a749707 0x14d25c2c4270841) (w 0x1acc33c8427137e 0x1ea24dfc361109e 0x4943884ad395a6 0x2e2611f8ac0970f)) (q (w 0x11fa5c5c43b1109 0x1f43cd4b8d939a 0x2e462af82d6971f 0x2e4e07780f30ea1) (w 0x121a4bfc49512fd 0x86c33b4487892a 0x24e049803e8cef 0x2b5a549c51f1525)))) (q (q (q (w 0x15a45654ad7851a 0x2dc65b88b749597 0x19c25bac0f51725 0x3c35d46718b3a) (w 0x25262cd89488d77 0x296a57dc45d15f5 0x4245924b9381e6 0x290622f8a40964b)) (q (w 0x218254ac45d1529 0x168c2394861834e 0xe062d2838088e7 0x28725cac1b914b9) (w 0x16945334a1d800e 0x27962b589e494cf 0x10f20f9c1a303e5 0x6e45a7443d85aa))) (q (q (w 0x24660dd8918969f 0x28925a8c14316a1 0x166c4854a258b42 0x1ace2d286b29217) (w 0x76a53bc5a114ed 0x147c52741db8ace 0x19d62478674949f 0x7122acc4910ab1)) (q (w 0x123c26041c58342 0x2e5e2d089548983 0x2c124dfc457137d 0x115c1c04b0588ae) (w 0x21de2d088768703 0x245250ec5691439 0x115c359491588ae 0x21ce2ce88728d67)))))) (q (q (q (q (q (w 0x26fa5ccc5a114e5 0x85c28c49bf8b4a 0x16b42e2807e9737 0x20140c78728973b) (w 0x2c263dc8b08973f 0x53e0028007029d 0x2c063812f0689 0xd16294888c818f)) (q (w 0x2b525d0c4830949 0x1b8a56ac2390476 0x1c5a5d1c7e706c6 0x107a5d2c6c306c6) (w 0xb84253441f8706 0x2e9e0978980894f 0x13425d4c5691665 0x1092183c4af060e))) (q (q (w 0x10e42c74bab862a 0x208425d882c975b 0x29360438a4c975f 0xb441d2837d08ed) (w 0x4045784bb1859a 0x3d607a818295e3 0x13bc27680590409 0x19ec47388769767)) (q (w 0xd943ec467b8ce2 0x2140c34bb58dae 0x13bc547851c976f 0x34007862a8a3b) (w 0x19725dcc237160e 0x2054004800d001e 0x8dc5dec28b1777 0x2f060438aaa977f)))) (q (q (q (w 0xaa25e1c5510fed 0x1afc1544bc5815a 0x1882499c1b91266 0x15ca310c5150ac6) (w 0x12ec57a48439086 0x20542a88818978f 0x19742a888aa9793 0x2f24004800d001e)) (q (w 0x17262e4808e9797 0x24006800f035d 0x95c35d4bcd892a 0x2f462a8882a979f) (w 0x1e6a2f3c5e70c39 0x120c515461d95aa 0x52c58f82a895ab 0x2ec05e805a963f))) (q (q (w 0x16ca05dc16102be 0x108a090c1230242 0x4dc1564123827e 0x275c2784bd384b6) (w 0x16325eac31513af 0x297a5ebc489082e 0x2a842b24bd99652 0x9dc550cb4d1632)) (q (w 0x159c1834bdb969a 0x2f7e29384f497bb 0x2f86550821b1631 0x2f8e28e821b09dd) (w 0x25225f2c3831709 0x1cda35bc59b0d6e 0x11fc01f4be785c2 0x2fae21b8b8c97d3))))) (q (q (q (q (w 0x24c2cc4bed807e 0xecc082817e97df 0x3400786ea82ff 0x2fc637e80090dfa) (w 0x3c00680090cc1 0x240d54bf3901a 0x240b14bf5801e 0x2fde3ee800f001a)) (q (w 0x2fe63ef81cb0f35 0x1a262a486890441 0x26ca5fdc60110f1 0x22cc23d49b383da) (w 0x2ffe2908a0a97fb 0x300607380d70ded 0x300e3cb81ed0f4d 0x215a602c0d107b9))) (q (q (w 0x244564c078b46 0x42604c00d001e 0x1b02605c6550336 0x1a2606c19b0332) (w 0x1360b58167009a 0x1eca607c5a310b1 0x3046378873301b2 0x300437780d90f39)) (q (w 0x6440c986d69827 0x305e0068010982b 0x18aa604c7fb1811 0x2024006800f0012) (w 0x88c45183529833 0x13dc18a84dc9147 0x20e641c85ea9837 0x30763d581cb103d)))) (q (q (q (w 0x21325fdcbfb0bd5 0x165260fc38100fa 0x39c13f4c218b3a 0x309601281829847) (w 0x309e07880f90355 0x2bda614c07d0fb1 0x1a6430785730942 0xf2615c84f0bd6)) (q (w 0x206a01ec30f0122 0x21e43d380918396 0x11344fe4c2d844a 0x30be20387ed0e32) (w 0x2782618c3ab0821 0x5e2619c59d06ca 0x1b439c4c3580da 0x30e642f8572986f))) (q (q (w 0x160a61dc4290c4d 0x4c444a4c3d8aa2 0x2b940c14c3f830a 0x10b4214862c95cb) (w 0x310e19184f49883 0x30ea504c3f91411 0x13e461e4c3b885a 0x88c00b81d0987b)) (q (w 0x2b3c23540178442 0x4de09b889483a3 0x5a097c12f11f1 0x2b7a00bc5af0bde) (w 0x15fc23745ef9786 0x19cc26d457f8a6a 0x311609889ea959f 0x2252623c645014d)))))))) (q (q (q (q (q (q (q (w 0x4b42d34c498112 0x13e45678c209897 0x2a9e55385ea989b 0x313e284831f09e1) (w 0x314623d844906e5 0xd1c2514c5388fe 0x3be0778180868f 0x60606881c10501)) (q (w 0x49462acb8b0e31 0x13262bc7ed023e 0x10ec14788c904ea 0xa3c11b88ec98b3) (w 0x18b42fa81f498b7 0xe6c21682ff0a06 0x19c429b8535053a 0x16ec2df885910ae))) (q (q (w 0x30842f5836d025a 0x1f1c01f87e910a6 0x214a2fac59d0fd6 0x16742fa8c571182) (w 0x8ec11c87f30daa 0x1e7439c8251043a 0x166c3fa45f58f66 0x16ec44f857e98af)) (q (w 0x1fa4610887506da 0x23b462c859d007e 0x8e411b87f30daa 0x17d415b87190476) (w 0xa3c37b457f8f66 0x1b5447681910beb 0x15fc62cc239046e 0x16ec610457f8e72)))) (q (q (q (w 0xdb4218885698bb 0x317e2ce803f0fd2 0x23b40638b1d0b51 0x60c0688a1698c3) (w 0x9442ce8853023e 0x1fd2631c719056e 0x60c24080d115ce 0x2c745a881430a3a)) (q (w 0x23b411d85790456 0xa7a573c093046e 0x614068811f120e 0xadc6318ae7030e) (w 0x8e42bf8c610e32 0x94411d87f3046e 0x169a2bfc7b30f3a 0xbe4311490781c6))) (q (q (w 0x1041d08099002a 0x11b423785850666 0x5840af817902ee 0x17642de889f0d52) (w 0x10c414f861910b6 0x167c22c82b7024a 0x8dc13788ec8083 0x57e10c81648133)) (q (w 0xbe62b989bd0a65 0x27f2199c297142d 0x47c46a43a1867e 0x2356506885312d6) (w 0x2152060c39f0181 0x5aa4dec03f16e6 0x11f41b98095075a 0x102c1b9409588f6))))) (q (q (q (q (w 0x214a573c47b08fa 0x18144ca4c6184a2 0x316c6098b730672 0x1b5411d87f30f3a) (w 0x1fa401f8c590472 0x181613b858c8673 0xce421c823711da 0x3443b543398e72)) (q (w 0x67423981870cbe 0x316c06386f7163a 0x11ce21386d506da 0x109c38c819b180d) (w 0x1fcc36a836d007e 0x1fa430284730fd2 0x1fcc11c823711da 0x1d52239c7f50476))) (q (q (w 0xce4239876b84ee 0x1e743d9823711da 0x2a6219cc57f0fee 0x1ac2d444738b42) (w 0x227262cc2250aff 0x90c36a4c63886a 0x2a0e2a78a8298cb 0x2852633c1c304f5)) (q (w 0xa02127c12b049e 0x2182634c22702e6 0xad463481c90386 0x93c50a829d025a) (w 0x16fc30786011376 0x109c46a424f8bd6 0x70c57b48618d6e 0x30ac0df86650b6a)))) (q (q (q (w 0x1fac26988610562 0x7942f5860f0eb6 0x93e39c8251049e 0x70c2d7812b1895) (w 0x26ec63482b50392 0x183c3008a15053a 0x241a430c5eb0b7e 0x70c4ae48d581ba)) (q (w 0x241e0f281eb0392 0x1f1c2cd88c110c1 0x1ce43fb875b0fd6 0x25763ce87f504a2) (w 0x1ae412789450bdd 0x23045e187f70b36 0x25740f687f10fea 0xce43c2879d0f66))) (q (q (w 0x285c0e480ea849f 0xad42d785d10442 0x283445489bb053a 0x1ada075c5eb0c02) (w 0x2940758299170a 0x5b43ad87eb023e 0xfc2f5860f18ce 0xe0c12887e90b3e)) (q (w 0x180c61581be81d7 0x7b40f282b10b5e 0x258c0758a15121a 0x1a642f7854b18ce) (w 0x213c454896b0c1e 0x2f0c1288a0d0bd6 0x1e743ad87eb0fea 0x93c3d983390f0a)))))) (q (q (q (q (q (w 0x1fdc3f4859f007e 0x8860f689c081d7 0x17460c2806b0449 0xa5c0c2806b1115) (w 0x26e214cc11f0532 0x17ec452827f01a2 0x174608f85d09117 0x25765f781cb10a6)) (q (w 0x229448686870501 0x1a1e2fc85fb1152 0x12740e5856d12ba 0x6fa4aec79d04a2) (w 0x1d624ddc5af0c06 0x31522e8c2510ba2 0x49e08f87ed024e 0x16c433181bf12f1))) (q (q (w 0x34442381eb024e 0x47c0c2818300d6 0x49e128875b0f8e 0x252421389a308f5) (w 0x185442d88410d52 0x166c093890d0c2b 0x7b430a829c824f 0x174230ac59b04a2)) (q (w 0x49a2e8c2510d0e 0x257430a85d10392 0x2f0c3fb859b0f3a 0x222c62c41278fea) (w 0x22743f945d18396 0x11fc2da8449098e 0x6fc1f1866508f6 0x17bc2ba857303da)))) (q (q (q (w 0x22a44b586990546 0x2bdc14c8607119a 0x9443ad87ed0fd6 0x1c642e882b1056a) (w 0x1fdc2cd8bc3056e 0x279c035876e8533 0x6fc42281ed10f2 0x34413e89790c16)) (q (w 0x70c2da86651372 0xac438c85d10532 0x2f0c09382b7056a 0x1fdc3ad87eb0fea) (w 0x93c075879d04a2 0x3ae19c87850f66 0x15342a980a10711 0x1894506896b0a92))) (q (q (w 0x5cc0c48738824f 0x93e035811f01a2 0xa6612881cb04f5 0x11262f582b58c1e) (w 0x6cc0df85550a91 0x27450b45538cc6 0x2bdc0e485530b62 0xa7463381eb03ca)) (q (w 0x183c128890d0442 0x28342f588a912d6 0x1d6c3f587c70892 0xce43c2879d0f66) (w 0x1fa43fa85a3007e 0x1e403985b0813b 0x17ac3078af68893 0x72c2e8c7f50b46))))) (q (q (q (q (w 0xce43c2879d0f66 0x1fa22f7c7e9007e 0x1ecc3ce803f0ba2 0x180412782228ba3) (w 0x168c1288a150bd6 0x168c1288a150666 0x19942aa85b4849f 0x49c05081bf0a96)) (q (w 0x285c506896b0aa6 0x7ac0f285530b62 0x70c128824f03da 0x28344b585d10392) (w 0x1fac3e387f50b46 0x1e143ce87b30eb6 0x2743f4803f0672 0xde423e409d8bde))) (q (q (w 0x93e2d88552824f 0x1fca199cc130e71 0x24dc3aa43398482 0x11ec1d0858e8ba3) (w 0x1fb41d0c43908fa 0x24fc3b588ec8bdf 0x27604e80eb0bde 0x5a075c5df0445)) (q (w 0x7b414e401783da 0xb741af834e8bbf 0xb7631b862d063a 0x255a2f7c4831899) (w 0x1c41a94615884e 0x1d6625d88688d0f 0x120c50689b709bd 0x211e21d847c8ed7)))) (q (q (q (w 0x23b21d3c3a7138d 0x21a604e828b047e 0x11c2445c06f1529 0xd8c3f2484d909a) (w 0x2436236846f07d6 0xf2615e82c10791 0x22fa15dc5e70575 0x1bc49845e785c2)) (q (w 0x24de0368930917f 0x243423683eb0dc1 0x1c9c5d289e2921b 0x20b45d189e292bb) (w 0x2436486895d0862 0x273c36983610dbd 0x25e657c87e492bb 0x1cc24e0c0ab04bd))) (q (q (w 0x36c37349cf971e 0x2fd24f1c3b31826 0x48431649e7801a 0x237e0e588de970b) (w 0x2e3e36f85070db9 0x21725e1c9ad0a95 0x21625fac1cb05c2 0x13a45454c2b86c2)) (q (w 0x34457c405980b2 0x10bc215862c89d3 0x2be457f8a469517 0x303e1b68c0e9897) (w 0x16042c283310a09 0x4de09d81368a0b 0x305e004800f182d 0x59a62ac2730d75))))))) (q (q (q (q (q (q (w 0x4e40b14c598192 0x266c4124c6b827a 0x3b62e980ec9337 0x14da2e9c5fd044d) (w 0x72c25345fd8cea 0x31b617084a8894f 0x31be3f084f90fc5 0x34004800f0ca9)) (q (w 0x24007864898e3 0x1f444584c73801a 0x2522458c771101e 0x188a42dc85b0d52) (w 0x8544f34c75870a 0x31e60e58ba098ef 0x215263dc8f30d75 0x2a644124c7d87d6))) (q (q (w 0x1f0263fc81b1046 0x32063dd87bf1532 0x320e0c781950d85 0x1b12642c1b91699) (w 0x1cca56dcc8315b6 0x1d12641c7b100fa 0x321e399874910e6 0x1e5a500c18f1401)) (q (w 0x6543694b87970e 0x63438d4c898e6e 0x24de49b86d49917 0x2fc25dec23f1779) (w 0x64c3608c8d847e 0x63c3724c8f832a 0x6643844c918326 0x31ca649cc910dce)))) (q (q (q (w 0xff43f24c739022 0x6842f84c958dea 0x17c629b8225098e 0x294264bc3fd0f81) (w 0xa9a528c86b0b96 0x67436a4c9993ce 0x1b6460b4c9b8dee 0x1b940ce86c2993b)) (q (w 0xff44164c0d981a 0x325c3784c9f8e0e 0x32862188726992f 0x328e38b84310fcd) (w 0x329641584310e49 0x329e11f824318e5 0x1b02650cca11059 0x232e0bc88cb00da))) (q (q (w 0x30d636a8c350e71 0x11bc64a8361107d 0x1b9a654c46108da 0x1b02655c195033a) (w 0x32b665586c50326 0x1f9a657c3ed0dfd 0x66438b4cb198de 0x242c5dd4cb38dea)) (q (w 0x6643924cb58ef6 0x32ce65986b30e06 0x5940b483b10199 0x291c3278a268763) (w 0x18540c980d90d72 0x2eca513c3ed0326 0x25ec65bc51f0a0e 0x279a65cca570482))))) (q (q (q (q (w 0x32ee5e782a70516 0x2aca65ec8f30482 0x11145b382a9087a 0x212c654443d827e) (w 0x107408f842702ee 0xb44209484b884a 0x2d9e11f8cb49567 0x9045dd83fd1969)) (q (w 0x242c4154cbf8516 0x245603e89149983 0xea2661c90b0fcd 0x2cc1308289016e) (w 0x209a1d4c2610512 0x1f8a662c7c303da 0x17bc4144cc795f2 0x20b440f88251336))) (q (q (w 0x10fc17982e68bdf 0x2af421187270c62 0xd5406a811f024a 0x21ac31c817b02f2) (w 0x11c418a865f0cae 0x64c03e8361122a 0x18c63ba88150fa6 0x332613081d916f9)) (q (w 0x1f0441486310fc9 0x98401782088c63 0x15ac3fa402f8d92 0x1f41b0884c9997) (w 0x24ca426c7f30fae 0xc44259425784ae 0x2df417686831267 0xaac12d828303f2)))) (q (q (q (w 0x1f920fcc11f0552 0x125c256425b9986 0x31cc6158bf68507 0x330e6608828895b) (w 0x32fc0c9825b1856 0xca4024862284b7 0xf7c16c835706aa 0x34406980d502f2)) (q (w 0x64c64a897900fa 0x2dcc1fd83f507c6 0x1dd43e9810f08c2 0x16f431f83fd1026) (w 0x96c1fe8ccb10ea 0x244f2425b944e 0x213c4aa47758d76 0xe40d880c292ab))) (q (q (w 0xdbc32185c30b9e 0xbf41cf81570136 0x1b403c8117022a 0x34457c8a471262) (w 0x21d42ea832f0a5a 0x234c3ba88ec8073 0x12e44aa409b8482 0xe4145809a8187)) (q (w 0x295c4ab8859084e 0x64c513825b043a 0x132c53f82688073 0x17a4164866d0d2a) (w 0x19a426f84db065a 0x283435c89b712d6 0x266c52b883d0906 0xf8c2968579043a)))))) (q (q (q (q (q (w 0x204c3e9846116e6 0x32f4665874b104a 0xe41fa83fb07fa 0xe612d8a27021e) (w 0xd842388ae90cbd 0x1fc43eb81ed00fa 0x26e0c987f30f66 0x104a0abc78b1699)) (q (w 0x6c61ee83e1060a 0x76a134c4bb12a9 0x8741ea83cd0186 0x76e1e789328187) (w 0x1f740b1805715b9 0xf641748cc7122a 0x30c425831503b6 0x16643188525090a))) (q (q (w 0x344426849d021e 0x42408082870326 0x96c5138193109a 0x15e06885690072) (w 0x30e3f98c2b0fad 0xe2c2b286150b19 0x12ac16a83a883b7 0x11840ed83e10362)) (q (w 0x26c1458a550ad2 0xe45138193021e 0x15c12d85691492 0x159428b83a680af) (w 0x294a04dc58d0b1e 0x109c4718c1f05d2 0x2dcc64a88150136 0x11841458bbb107e)))) (q (q (q (w 0x15a45248193021e 0x96c02b83fd07c6 0x297445d40578072 0x30c2b5828b095a) (w 0x18fc52141db843a 0x2be41b0887501a2 0x20fc5b98c9500fa 0xff466583e308c2)) (q (w 0x289c0c9810f03b6 0x15e02b803904b6 0x87452c825717c1 0xa1e5ca8cba83b7) (w 0x23cc10e85990a56 0xbf42b580c285fb 0xa2c3ba40c383b6 0x2dcc5ca84e905fb))) (q (q (w 0x332c2cc852b192a 0x8740ed80c307fa 0x289c0c9810f08c2 0x96c02b88f30072) (w 0x1d2448587468073 0xff43a340578072 0x1b1202bc03900ae 0x1cda061ccab047e)) (q (w 0x1d120edc74506c2 0x16440d98515098e 0xbec213832f0c4e 0x1cac39a847112ae) (w 0x82c43a889f0e7a 0x2c542a785550186 0xa2c0f7895510aa 0x15c087884f0d32))))) (q (q (q (q (w 0xe601c874707fa 0x65436c828f182d 0x30e10d824480af 0x17c20f7c5fd0a69) (w 0x219c57a401b8036 0xbee25d83be84b7 0xdbe4118bd100b9 0x20744108c3d1035)) (q (w 0xa2c1208bf0873f 0x4b4095801a874f 0xdb44988179044a 0x21d42de819500da) (w 0xea615b86b68037 0x6a1d3c039074d 0x17ac33c860105f6 0x2fc411f86c1109e))) (q (q (w 0xe9c381828b0e0a 0xa3437986e70de2 0x1bd200dc03904f2 0xe438243a780fa) (w 0xf3e27c8a10877f 0xd521dfc28d077d 0xf7c16c86f506c6 0x24c41f1863f01a2)) (q (w 0x154448589bd10ea 0xefc23086c100da 0x8fc01c87070ad2 0xf5601c828b17e2) (w 0x11e42a384830e01 0x5e41ee811f0706 0x21d42de893101a2 0x15ac1d38a0d12d6)))) (q (q (q (w 0x154448589bd07c6 0x6c23083d50dfe 0xa2c5f88707077e 0xa2c64643a78072) (w 0xe41d381950d82 0xefe43f8222874f 0xe9a1eac71f18e1 0xdb439643a7851a)) (q (w 0x32f458c870309ee 0xa341d3801b0516 0x8fc360401b8072 0xa2c1468bf10036) (w 0xa34373401b8072 0x2e9200dc0390036 0x1c9201ccba30862 0x1fc21d3c6c306da))) (q (q (w 0x25b410243e196fe 0x1b8c2c3882a840b 0x216421883a68827 0x12ae60683a792ae) (w 0x1b8c4168c0f1055 0x19c2255cc0d0956 0x2ebc20944ad8b76 0x40c52d44139056)) (q (w 0x2cfc08381868997 0x170e659895689d3 0x11845b983a70825 0x13c04543a7981a) (w 0x1c0ee8b208827 0x197448588aa83bb 0x2dcc1208cb48b9f 0x17a6146828b08c2)))))))))) (q (q (q (q (w 0x41c0c18413030d 0x6c50e85e90be3 0x12c1d845e9843a 0x2e9c2e78131030a) (w 0x2dcc2f484ab0bfb 0x118410e8a1d0be2 0x12ae146828b0036 0x2eec5e583fd10a9)) (q (w 0xa34145824117e2 0x9e01381868bd3 0x7762b5810703ba 0xe9c2fe81031371) (w 0x12ac0ee8b730bd2 0xa2c00d8461043a 0x243c27443a7851a 0xe9c5b98b668957))) (q (q (w 0x12ac14684610516 0x1f921d3c01b074e 0xf2255c6e100e2 0x3dc0bf403d8042) (w 0x17a613c89e282ff 0x2ee22fec2cf0efd 0x116c57746159012 0x116622c8a008c63)) (q (w 0x2f12321c2d3149d 0x6e4063465f815e 0x19b622b8a08818f 0x2d7230dc59f0c35) (w 0x168417d46958b42 0x18860dc862085f7 0x241a396c3a31761 0x117446b41a5834a)))) (w 0x8bb 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(1,14794586003383372562438),(4,125356406571143),(6,125356406571147),(7,125356406571155),(8,657604719695413264),(11,411078879733990672527532395383369763192866),(12,12550660246),(13,6752219970094074937391),(19,609136019426047986247859880082),(22,1108004270019068039),(23,609136020348457254126055964822),(25,381132868086438622483239765877504878977034),(26,16617053857904990317674203731435069449),(27,16913268865),(28,9297861653862831333457),(30,14026924169),(31,1835103),(32,20771215915279992755492794126762762269),(38,8117486221324723585168),(43,6346369091270420471839),(44,15906463915),(45,16616688715103144019930474951534026758),(46,1666395640982986802),(48,129207381475467),(72,8634112112688173015079),(73,16040321119),(74,1026944424863834257),(76,117659758092374),(77,1139539363350610093),(78,117660227911766),(83,13652112894997371207764),(84,121508115734677),(93,25942769225118331704186684376394212782683042488326),(95,119311374540934),(96,10183021592041931055122),(97,131957301559440),(99,815238954265763984),(117,157783073046542),(118,118477903405421912725274630),(119,716158662683549838),(122,100615985512601),(144,123615100178952994481725446),(145,120959836577949),(147,132506252443793),(151,87421711753363),(155,7896048723000072126550),(167,837756402579759239),(171,139104597442794),(175,95118293155988),(177,80273610948686),(191,968361341193633816),(192,1396207703839662130),(207,80273610948643),(210,247607957310063223079140941863),(212,8781438389294415822982),(213,94018043199622),(214,6899847980176219652230),(215,124804368777350),(216,74357203016035198334861462),(217,14905419600110310195234),(218,95117554827398),(219,99515601338502),(223,194620672491619),(226,2089335797133173826439968242941962),(232,517287686348098951613963343134660257087568),(234,9076838516396282732694),(237,1080950778497736734),(238,8486470650093142130847),(239,611611899357008754965065351307),(243,2170465435547780508135207559380998),(247,61147084264056981564120308290328887330),(249,163425616307353245215308726278),(250,10994736874783114616842),(252,334877730575873227852103298564472926027803),(254,968376735967305887),(258,837765199746654367),(259,1053937981860438154),(260,609136019426047986247255867526),(272,38689574254271261716135983),(295,33798574702658314345988824416918848561543785824262),(299,1053945129424298158),(301,4722875446808451604497),(302,102266796671155),(303,100067639189650),(304,9076635854412245549202),(305,102266796662930),(308,4722911480553876996184),(310,15385107008019447037972),(321,9076870067985376362694),(322,102266595106962),(323,1139539913643352247),(332,1396172513293557807),(346,1950115267460128815),(349,2515266397298923014271456770277404),(356,14794739153262386675778),(366,4549806655356813774617112810692846104363941898),(370,12027664488512367419398),(371,12027736550504451858438),(373,8412683688093364576391),(380,113652604986894475242381416),(381,13577348635934461796369),(382,69521647311513325978091670),(387,9076879079033056018598),(392,16108036313),(397,1486230763086635018),(398,1486246156249423882),(403,1108003715900186695),(409,7896026205551489368087),(410,1630361895557636173),(412,117659354923094),(418,15503909039),(419,108202698242201285848326219),(421,264950301752163646343785791502),(439,916151800253308189284718403634),(441,1026944424327389329),(447,131956429430928),(448,12987016787981905813536),(452,1522263958689046546),(463,7707939643711617881761042360221756),(464,139103523578009),(467,76169189648746165022998575),(468,4612231005665520738333),(471,9335128990265130705034),(472,6641535016349532831884),(474,4612231006214941007927),(477,3187019),(479,28411490944055492919640078),(484,1540282755446235158),(487,38690238436166247341867100),(490,98967590502428),(496,8634085150470546735193),(503,1053963272775221386),(513,1026940026482163865),(519,9335137998014879834326),(521,783711556978466950),(527,120959836307539),(542,139102583742621),(543,125359158263965),(548,122406174417886809864421391),(553,1139536064882999453),(556,10551974491763392094230),(558,26599578080272879938953242),(569,1693419988130340967),(572,129205167038618),(578,1917155),(579,16577749207),(580,16443400371),(595,108202698242195238399959087),(597,79172890648591),(598,1914098568693375056),(602,9076856557736384053414),(608,2454431560583041301546289728946210),(609,13208413748962376736809),(612,2271889873848535090615370251567138),(613,100615985438855),(615,72846562344936464721772744),(616,16108036296),(619,129207381745803),(628,968374535870103697),(633,1666395640982986834),(642,4237315833064222388369022851401518292576829506),(645,1085496717980573866),(652,1080994218401956012),(653,623994626362167588914137374928),(654,76171182144862937689718954),(668,128657222615135),(669,139104597450991),(681,67133518578305132504567109716080394274),(684,2535600817311215543840439949131810),(686,13724936103172250435636),(688,1085492869623152852),(689,16443605172),(690,16443408564),(703,10671595535),(707,316946806048821131826755272721),(714,28455207006),(723,14351864145614343323654),(724,10671595662),(725,14499438098204019736582),(726,14647012050793696149510),(727,14315123789751604543522),(728,14942159955973048975366),(729,15089733908562725388294),(730,15089887040847405711394),(731,117659421892654),(732,1071985917487825005),(733,3481969),(734,3514655),(735,3547451),(736,15101296841),(737,594258372572334214982023217240),(739,3481873),(740,13614057431961165742088),(741,3547409),(743,9297816614570505781336),(744,139103321899160),(745,4722789847075960176654),(746,3514649),(748,3514653),(749,1292603469383663696),(751,11585037196439035723823),(752,8301953677456122576942),(753,38689094571355955815202833),(754,16175128791),(755,108202661326189092844003375),(756,711652309847171095),(757,28992077918),(758,229255959691314),(759,623994323983120692976265658462),(760,7932924206095099101318),(762,117659891580952),(763,3947873480190233624590),(766,9298244509318174744777),(768,3547439),(769,3187043),(770,16980345013),(772,299615645461936823979594932271),(775,3547447),(776,16980385993),(777,139102986576077),(778,126455918223462),(781,14020088509751603503133),(782,100067302842422),(783,80273610948709),(784,16980517037),(785,2028448957264014187361744988487686),(786,3318099),(787,14942313105852063088706),(788,711649014735487006),(789,1035908187906162790),(790,15052993570294320398402),(792,12322888959833724805134),(793,87421241376814),(794,9076838534540707905737),(796,3383631),(798,3481935),(799,3514703),(801,8892389116998885998797),(802,3187027),(804,1080944184179867760),(806,3383639),(807,3449175),(808,3514711),(810,702641815480746012),(812,316949224343182218854402818080),(813,2810167),(814,80273610948728),(815,12550594707),(816,1053922586415644778),(819,779209057533853835),(820,3449191),(821,3481959),(822,106390195037559123547332640),(823,13872496541113814605912),(824,1657393389933256784),(825,3481963),(826,2535600816102142132265419658395682),(827,15906717905),(829,4612231016111888105552),(831,15772475607),(832,1058442130840871051),(833,1040450275608019079),(835,100948774286038799349047313),(836,4280086005355043438630),(837,1053963273446785228),(842,1657391190910009447),(843,10551929453568162258970),(846,299615645461932319830211559449),(847,1026944424931434696),(850,4722762847470307696671),(851,76171219038350535755956428),(853,4722929496601989464124),(854,5111763979158876879377413248221384),(857,508960090381549647),(858,3383667),(859,563016480183779388),(860,28186771550),(861,125356406628524),(862,120956950650963),(863,1053937981860438171),(868,9076834028190153687187),(869,9335137998015148269772),(885,684627416971264024),(902,14161502355),(903,76171182144862937690120394),(918,1080987619922960528),(919,120960642089162),(933,16510755051),(934,129207717511373),(936,819735405792378934),(938,16980541665),(940,4722911480553876996176),(942,1108003719927636118),(944,1139544862318485724),(946,316949224343168704206558650393),(947,15101264077),(949,4722848424660931526698),(951,10671472667),(953,16510755047),(954,569521334775917169711196242070),(955,1085492869623152855),(957,138550546104444),(961,247614002861602096447494873094),(964,1040450275608092807),(965,16980541613),(966,1026944424864219289),(967,1108004270018027543),(968,16980476085),(1047,12322934001327489499206),(1048,196819561537571),(1049,125359158403281),(1050,3383655),(1051,3383583),(1052,576512432504389670),(1053,1035951067181686880),(1054,1035951069798907993),(1055,1080987066072694873),(1056,3449209),(1057,38690090862213657732644944),(1058,3481903),(1059,15101198493),(1060,13872496542763753201752),(1063,27717009502),(1064,3088695),(1065,4722789854223926706202),(1066,576527280542302296),(1067,4722803383716721328160),(1068,4722803383716452892704),(1069,1418702610219368508),(1070,4722848424660931493926),(1071,25301090398),(1072,1427417850506677007530128195947216313386287135),(1073,1026940026280878283),(1074,972895731307823254),(1075,24764219486),(1076,117660227608662),(1077,3547423),(1078,1058448728514674830),(1079,1360143716006092842),(1080,12550619179),(1081,37783101309046964621795342),(1082,28723642462),(1083,14020088512500718198876),(1084,1360145915297783822),(1085,968376736504078478),(1086,1108003719860527254),(1088,9335151511013455913098),(1089,1139543212648366288),(1090,125359426863258),(1091,15973671095),(1092,9335137999664885547210),(1093,86441406191729420733243409),(1094,15973802199),(1095,118208171557017),(1096,118208171548814),(1097,716157013415608374),(1098,963850593868234838),(1099,8302003194510626160776),(1100,76168193357941247314985006),(1101,55011991514685236757053486),(1102,1085492869623087313),(1103,3514721),(1104,132506252411081),(1105,28412708595820634780811278),(1106,3449143),(1107,231450888945686),(1108,3416379),(1109,1134987379708313724),(1110,1008886590141939808),(1111,837749804301860922),(1112,594245071879327059109264850984),(1113,1139536065151606984),(1114,16980345005),(1115,13060772240176380764199),(1116,16510754991),(1117,1108017465433833646),(1118,72846451619420630209118346),(1119,38689094571355955815170065),(1120,14362591327),(1121,125903880405126),(1122,7822338331537795268742),(1123,16443449524),(1124,123709421101208),(1125,5801145523941118382703999138914330),(1126,3383607),(1127,188569935560726),(1128,157783609884694),(1129,16980418780),(1130,117570471175457090184601610),(1132,123708816728209),(1133,157783609982998),(1134,9335043409777314562228),(1135,4722830405312002252814),(1136,963850593868234847),(1137,139103523545288),(1138,1008923976489705526),(1139,3416445),(1140,123157382692910),(1141,138550545711150),(1142,117659825176662),(1143,14315123807345938333762),(1144,139100771680409),(1145,2072805),(1146,102815881175164),(1147,96217939001483),(1148,87421510426771),(1149,102815008759955),(1150,12550660238),(1151,1108004270018576531),(1152,9076834030390988685446),(1153,7932924192900087103622),(1154,842269348257251467),(1156,123709823754385),(1157,68727597678680),(1158,7140032149418608024665832702009376),(1159,14429708435),(1160,12282224787),(1161,139103322128538),(1163,1134993976173994014),(1164,9335151509361906786461),(1165,123155906568222),(1166,16107962497),(1167,123157517180982),(1168,1693423837025083496),(1169,95668115595310),(1170,13208413754460270542886),(1171,10604183647),(1172,14765211723),(1173,1053929181136314398),(1174,126458870636646),(1175,8486340030308973068315),(1176,4722789838828884639758),(1178,138554573168849),(1179,4340792220601866263133282334138390),(1180,3383659),(1181,12550840474),(1182,94905289007684416478355482),(1183,12215230616),(1184,3121529),(1185,972895727079022663),(1186,3449203),(1187,128656954572938),(1188,1711436585998450748),(1189,1026938926702100680),(1190,4280086022947766321174),(1191,309520072286103623964014600221),(1192,1008908577555275827),(1193,129207717478605),(1194,576527279736995928),(1195,4722803383716721393696),(1196,129207381934285),(1197,1053937981860438159),(1198,131951059804241),(1199,2028404384168011861222355525255174),(1200,116009148244110),(1201,1693419988130209817),(1202,1666385743700254775),(1203,138549069258782),(1204,111834936527295529410248734),(1205,3416435),(1207,139101778206877),(1208,1053960520640651402),(1209,118210050646163),(1210,117661301424274),(1211,36574286196931022469922898),(1213,1884387),(1214,11142315338119445266446),(1215,16577749175),(1216,100615985512595),(1217,1071985919098216587),(1218,135797739929686),(1219,1139536064144818376),(1220,138546586230862),(1221,16912392270),(1222,1666400589724663858),(1223,1008893738108371040),(1224,2973999),(1225,7896116293487090090123),(1226,170428262178838),(1227,316941969755170267668999782422),(1228,118208171458695),(1229,1053944579064004651),(1230,963870386017198219),(1231,1360143716006092814),(1232,139102986346675),(1233,1693472765493846132),(1234,1396172513025056790),(1235,8486511180284925698087),(1236,67705712652168439335567456),(1237,8264789916147932979215),(1238,16980344949),(1239,16979501149),(1240,120960373448851),(1241,32644945066126123295170586),(1242,454634856505791655805331191643960242651202),(1243,3416427),(1244,10671595670),(1245,262474119626695491017844785186),(1246,8265105198913611047028),(1247,1139472834641985615),(1248,100067639189653),(1249,1085497268072218825),(1250,3948044625222411042830),(1251,128657626120396),(1252,102816283967647),(1253,1103507267595632840),(1254,1026944424662982860),(1255,819741997224288271),(1256,139102986543277),(1257,1670905838619754584),(1258,4722929499349426257970),(1259,129758144315562),(1260,1026944424931434711),(1261,125359426871496),(1262,13872528070710125060121),(1263,13872528072909483859993),(1264,4722929494952654913616),(1267,125356406571179),(1268,131953543463056),(1269,87421510361227),(1270,10671513742),(1271,15369683039),(1272,963886882047082642),(1273,131955757547615),(1274,120960843423946),(1275,28411786127989469291421710),(1276,12550815903),(1277,13356005721448725102666),(1278,1026944424662892697),(1279,14765211731),(1281,5756068777307792465944),(1282,1139541563380875469),(1283,13577312604388730871887),(1285,74357719601440902302056622),(1286,27918336094),(1287,38690238350587407785787421),(1288,4722929496601989464156),(1289,15200693646216236204092),(1290,4722789853673566847002),(1291,576512433041326102),(1292,4722789869067065245721),(1293,14764630043),(1294,1040433780786192519),(1295,1950088878576943126),(1296,9076834030941080535240),(1297,1108003719927611481),(1298,4464634545523806421080),(1300,130307229155533),(1301,13208413754460270772294),(1302,9076870067985376362710),(1303,609139043659274608960014590150),(1304,14765604947),(1305,13355929156956256165935),(1306,1396163716932059167),(1307,72846488553456570256195784),(1308,1657439570428305512),(1309,15101239504),(1310,100949475365906288218857546),(1311,10671538315),(1312,10551893412126692425745),(1314,120960373629133),(1315,4722789838828884672534),(1316,16510705895),(1317,1040450275608289415),(1318,96217939026059),(1320,8782516118010110054670365691617294),(1321,1108004270018969623),(1323,16175128759),(1324,15772475575),(1325,87421241925767),(1327,102816552485034),(1328,15101263953),(1329,16980386008),(1330,4612194984016132948048),(1331,111225787599529900205940815),(1332,38689094607384752834158606),(1333,576524530555273298),(1334,8412728728488557330644),(1335,14462706768234112671750),(1336,9076770979996205572249),(1337,13577380165530571038800),(1338,86441664338046867269173273),(1339,1657391190909780009),(1340,931037904200553343609918537827),(1341,15906521293),(1342,990911229396148426),(1344,1085494518957662409),(1345,13652185023510446129202),(1346,71939757254709658328088714),(1347,12322848430735546228806),(1348,67963555842068352477073370509482319890),(1349,123314123386407213708361757),(1350,9335110972568891982024),(1351,1071985919098724522),(1352,1396180211485564950),(1353,132506923581645),(1354,10551929453568162258958),(1355,102814606041212),(1356,13872528070710125273191),(1357,13355924648406880313355),(1358,15200693644017212915800),(1359,139104395952333),(1360,1139542662825017516),(1361,1139540462862500020),(1362,16980386000),(1363,4722789854223926640666),(1364,1053963273648120012),(1365,10671472779),(1366,10671497355),(1367,1085492869623087309),(1368,990911225570467980),(1369,1008925627301560472),(1370,6715331001493094449206),(1371,9076811512392046551190),(1372,6715330998190666883126),(1373,100063947694134),(1374,123615100291544634567647238),(1375,1026944424931295389),(1376,100067639132214),(1377,1666400589724794962),(1378,12550750365),(1379,129205167055002),(1380,102815008792718),(1381,1112516116586635318),(1382,819708464468508697),(1383,1914089222441812010),(1384,12550750355),(1385,1080963972637270070),(1386,13208413754460539248710),(1387,11543978038),(1388,711647911263723535),(1389,711654512695975969),(1390,1139536064144801946),(1391,1666395640378646583),(1392,134702389682322),(1393,86871082655759),(1394,12550660250),(1395,1026944424863801489),(1396,238047421874190),(1397,67707778714526292569571424),(1398,98416425255046),(1400,9076834030389176721542),(1401,102816082509963),(1402,13577380161131920351249),(1403,170428262178854),(1404,38689094571364202219560982),(1405,12617969311018801094687),(1406,129207717437594),(1407,837756402579128347),(1408,8855274911783164182555),(1409,871548477895258300936769241117),(1410,12322934001327489499150),(1411,125356406595719),(1412,102266662387770),(1413,96217938968711),(1414,96217938993287),(1415,10671562899),(1416,6899902037667010003090),(1417,842269349062525062),(1418,98967590518814),(1419,139100301926571),(1420,16980476084),(1421,972895730300797075),(1422,815247750492995727),(1423,13557522579),(1425,7969898747490334834823),(1426,968374537145409671),(1427,1108013067185733798),(1428,12550840490),(1429,6862904952982655254586),(1430,6641602573092923793466),(1431,968374535870177414),(1432,702645111263797276),(1433,16510673071),(1434,968374535870136454),(1435,118209782210694),(1436,118208171581587),(1437,123708816728212),(1438,8744783635362990448843),(1439,7932924197847889485967),(1440,111611907031174),(1441,1134986279055695888),(1442,12550660235),(1443,819711762869313590),(1444,1035927977034801206),(1445,6715263404610951700495),(1446,1139544862251368620),(1447,1139542659670909103),(1448,15704776851),(1449,6899884020518983254163),(1450,15101198425),(1451,15101296729),(1452,15100256345),(1453,139104060473544),(1455,231453774987314),(1456,8892357587952868196564),(1457,139104597450987),(1458,132501754593296),(1460,13355929156955920621615),(1461,837753099548024890),(1462,16108036305),(1463,5608467799828595417175),(1464,1008923974476701785),(1465,123159664853081),(1466,716156463526002742),(1467,5829855740962542395422),(1468,16510705839),(1469,131955691233424),(1470,6752183951195412414550),(1472,1085492869622997145),(1473,132503232036894),(1474,16617053857906804222867422093791944710),(1475,6863008536317665730587),(1476,100067638911030),(1477,125359426347162),(1478,1026944424528707788),(1479,9335119933581074186256),(1480,9335156008563756302517),(1481,87421443252359),(1482,16980467885),(1483,1855549574514278488),(1484,1657391190909968464),(1485,1080994218401956011),(1486,1582191371073917348503010435743750),(1487,9298167905236373741599),(1488,1612347497450889254),(1489,1134986279256858705),(1491,100615985537171),(1492,15503646895),(1493,14094123083),(1494,16980476129),(1495,1135033558256984169),(1497,71939794188743396533059756),(1498,1008885488952279121),(1499,96217938968721),(1501,12081004664),(1502,12282110072),(1503,12282355832),(1504,11745353867),(1505,1666470965112619058),(1507,111225898316026437949841425),(1508,16913309813),(1509,138550546104437),(1510,15235186860),(1511,1026923531660058796),(1512,1135039055613829232),(1513,842273747042017427),(1514,129758144053323),(1515,139102382350491),(1516,12550848682),(1517,139104328958124),(1518,8855509139100660326566),(1519,1058470170803429546),(1520,139104328958132),(1521,9298240007917839073450),(1522,10335526995),(1523,711625371812421662),(1524,14497218655),(1525,1026944424931418320),(1526,1026942225505452127),(1527,16510083167),(1528,98967590469656),(1529,128654941454442),(1530,316944992623184707087797510191),(1531,12081004622),(1532,1035927975088218151),(1533,4722848419710780170254),(1534,1139536065151566024),(1535,74357830281905344559366318),(1536,963853886832238615),(1537,8633913996085943459883),(1538,1108004270019067927),(1539,4464548966684787605536),(1540,123157383315552),(1541,47153494062834282639663137),(1542,702645114417979425),(1544,7896044219949998620695),(1545,963870386016215063),(1546,1008885483583037465),(1548,126455918198886),(1549,1630433370859986986),(1550,1035927977906790439),(1552,233104854622302),(1553,1396163716931960863),(1554,87421510344839),(1555,968367938397724810),(1556,1008859096243494927),(1557,38689795628729638756933664),(1558,91282533493058972573622286),(1559,8302030247994227081244),(1560,1103501220080320664),(1561,4612194984015461736465),(1562,5801299032739074844463298571927578),(1563,7895918079570966880271),(1564,576527280542384222),(1565,122408351372412926619615298),(1567,64683398121143515860746326),(1568,123315045737123898500644930),(1569,1071985919098437771),(1570,87421711687819),(1571,14353233284986410025044),(1572,64683988425961073888280662),(1573,3772919422484454633838669965025302),(1574,4612194984015730294826),(1575,1085498367852257450),(1576,8412728726288996737169),(1577,1026944424595398801),(1578,134705476690092),(1579,117656402239574),(1580,990891434361176217),(1581,117659489476694),(1582,202868284858462),(1583,554661819743394718282082918417),(1584,4722789854223926747162),(1585,1085492869623161041),(1586,132505513148432),(1587,1396146124410445865),(1588,6288294709540321106910483858055195),(1589,86322065752142),(1590,13208332681419566997542),(1591,1080992561818869838),(1593,131953476337776),(1594,16617114722467984875198678134427828230),(1595,15302295723),(1596,13208350699117684908079),(1597,139100301975724),(1598,4722911482202741784663),(1599,113647882534899288239931498),(1600,113647882516860700474638394),(1601,837756396002205711),(1602,1139544862251368629),(1603,5111761487559958194503351493967886),(1604,711647912471937057),(1605,8264843959342521901073),(1607,810731502320230431),(1608,702645111263338527),(1609,711654513232846881),(1610,83569393999950),(1611,837753100084912186),(1612,1026923531458724012),(1613,7895891089862395871265),(1614,98967590404112),(1615,1134990677303369817),(1616,1134992876058189917),(1617,1134992874514653262),(1618,9298239962829606887517),(1619,12080783472),(1620,871582328814471303772095873056),(1622,711652313672720417),(1623,8486186877131357364311),(1624,1135039063197065294),(1626,1135006073687359576),(1627,76473450479738993033724076),(1628,9335137998012329418926),(1630,139104395681975),(1632,9298239943588153376856),(1633,1135039055009661016),(1634,9298212957725321977899),(1635,594249908615704236801753604118),(1636,609136321657502876710141509718)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2513404,get4 s2513404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2513404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1022c3c5a50b0d 0x117c57c4041831e 0x212e22d8bf48eff 0x24322f1c45f0bc5) (w 0x644528445588aa 0x7462d181d0909b 0x2ea0f7c59b03dd 0xb3c5c040bb832e)) (q (w 0x19b62d1866c90ff 0xb7246bc59d13c1 0xd8c1a942dd88ae 0x241e029899288af) (w 0x6aa486c1070031 0x207207ec10301fa 0xfba1b7c82906de 0x251c1c883a505a2))) (q (q (w 0x1fcc5e889dc874b 0x6b21f7c7031052 0x2604012890701fa 0x3f60a481850306) (w 0xe9a0d6c01b074e 0x6c0d681070032 0x81c63d82a6835b 0xe9e12b8b190436)) (q (w 0x3262483c21713cd 0xa1c1d349158d76 0x6c10e88f3168a 0x27a45f04287835a) (w 0x163454f8b90874f 0x1bc2499c1bd11c6 0x2d324b6c6cf033a 0x8fc5dd8c7d0a9e)))) (q (q (q (w 0x87414583a710d2 0x2fda1d3c287035a 0xa346398b73137e 0x11841d38b950516) (w 0x28cc31543a7835a 0x3c006800909ee 0x109c52b88d30b12 0x28344ab854f136e)) (q (w 0x2eec4768bf318fa 0xa345b9828b1612 0xa1c1d3821d1972 0x28ca4bcc461035a) (w 0x162c12186db09ee 0x153c4db819d14ae 0x2fc463e8a0d12f2 0x2c245dd88ed17e6))) (q (q (w 0x32e4145828d0482 0xa1c0d6821d074e 0x81e10a8206850f 0x295c31088f30ee9) (w 0x95e2b5874b04ae 0x25cc10d8b3f0489 0x3a1d3c28b1632 0x8fc14681b105aa)) (q (w 0x28746648413016a 0x15ac1d983a703ba 0x60c0c3804f0516 0x295c0ee41b1820e) (w 0xa1c08381b104ae 0x874230801b035a 0x6b627c87fe8037 0x15440368a690e0d))))) (q (q (q (q (w 0x29a20d8c9671686 0x5642c1425780da 0x2152143c4f910ee 0x242c3fb43a78362) (w 0x95c3fa43a7874e 0x95e3a386e10e0a 0xab45b543a7874e 0x78c08f8125048e)) (q (w 0xee411188cb0a96 0x24c4422886b128a 0x1b42ca85eb0d72 0x1b9c38386c10aa2) (w 0x30d2209c3f10dca 0x21ac06a8369170a 0x1b42f58937109a 0x1b543f983f707fe))) (q (q (w 0x1fac3e387190e72 0xe9c20986f70eb6 0x2f9c3a043a784ae 0x1b1457a87368827) (w 0x1dd615b85f68a97 0x219e27c88670d29 0x200c40285511379 0x24de14688cb8036)) (q (w 0x25e6120828b1811 0x264e23f8a3b0821 0x1fc24dfc8c906fa 0x1fdc3f787f310ce) (w 0x1adc5ac890a93c3 0x279642f83ee93c7 0x1c1c5d783f112a9 0x1c04530867093cf)))) (q (q (q (w 0x21542dd83e307e2 0x27844f385511842 0x278610e89e50bde 0x60c4c080250369) (w 0x275c20c8323030a 0x260612280c3042a 0x17024f2cb6b0f65 0xa344f089bf1302)) (q (w 0x260607e821d126e 0x22c166805313e1 0x27861468185137e 0x51c2e7cb6f0b9d) (w 0x87450e828d13c2 0x279c0a3889493cf 0x87450e891113c2 0x3f649b80fd1302))) (q (q (w 0x2eec47683f110a9 0x225249bcbf11796 0x132c55689110b9e 0x24da07ec0fd051a) (w 0x3f4146828b0482 0x25544858bae81fb 0x1d1c0c882568b9f 0x1b7212bc6e10e0a)) (q (w 0x1b0a4c0c7010322 0xd640f749e18322 0x11fc37986e913cf 0x2dac1f883e70562) (w 0x27c648589e307c6 0x1ca2500ca030dcd 0x1c62501c7490316 0x242c1f887390316)))))) (q (q (q (q (q (w 0x4fc1d38a011406 0x87412282150556 0x1c921d3c0fd04ae 0x23b2504c7450316) (w 0x289e65a8bf107e2 0x2ef4519c28b047e 0x279a1d3c28d074e 0x1ecc23f83f70562)) (q (w 0xf8c37b875b0f8e 0x278e4f1890b13e2 0x1c1c0c881b113b9 0x278c3a487f70dc6) (w 0x213c34c867907de 0x3f41d388cb04ae 0x3f45de8a3301fb 0x6c64fe847e81fb))) (q (q (w 0x2b9c21a843706e6 0x3f614680fc84af 0x9041458a271775 0x62c4f040fd81fa) (w 0x102c2b043a79402 0xa3407e43ef88f6 0x241c5e782a681fb 0x23cc58c8be10a1e)) (q (w 0x131c25d80168817 0x25543ff8555108a 0x82c5ca89bd0b2a 0x20043da8c0916e6) (w 0x5e401875f0ff2 0x10e423d88c70b19 0x6c14680170a1f 0x3f4145840b04f2)))) (q (q (q (w 0x6c2878c08802f 0x3f400b828b0482 0x3f627c8694802f 0x1b0437f8bc70de9) (w 0x1a561b2863084f3 0x1f1a439c36510e5 0x9e438143c98792 0x232e2e78cc084f3)) (q (w 0xc1a4bbc48312ed 0xfac3da49bd8a52 0x154438349dd8f66 0x208415b839e93c3) (w 0x278e2a88826873f 0x20a465083810fc9 0x8dc145893693cf 0x1b5c645873a926f))) (q (q (w 0x149c27749f195b6 0x5c49b8000944f 0x8ec0004937851a 0x201443387fe9467) (w 0x219e40087fd1006 0x15441ac8b551449 0x1c0a521c4bb0a6e 0x280c3834a099412)) (q (w 0x22ea521ca091486 0x11ea527c9370ad6 0xa1c0bc4a518876 0x1b6c390874100da) (w 0x248425d856f1036 0x16f442786a90d32 0x7c3c1492190ea 0xda45158783894a))))) (q (q (q (q (w 0xffc1fb853715ea 0x1c1c5d786e30906 0x248440b88271042 0x1ae4334884f0cf2) (w 0x29ac3c7893086d3 0x1d1436f848300da 0xffe5e88823103a 0x2b923c7c18b0e35)) (q (w 0x20ec61c49218292 0x200440188050aa2 0x1d0425d854a9077 0x232a2a5c7450e8e) (w 0x213c33c82790222 0x9e60c886e08223 0x5e40be81110e0a 0x91423c811f0a96))) (q (q (w 0x16f4427867915c6 0x252c510411190ea 0x11fc25d83771012 0x2f2c1f185730ece) (w 0x2ef4653823f1196 0xa2c42786990222 0x293c2b589211076 0x15ca088c01b126e)) (q (w 0x152e57a867d1082 0x152a088c1110001 0x3f4639454b8976 0x3f611b861517e6) (w 0x2f2c2b984bb1831 0xb64529467d98e6 0x44411b867c9297 0x2efc145884f0d32)))) (q (q (q (w 0x3f2088c28d0222 0x8744758c7318ba 0xe7c39040fd846e 0xda41ff439f8f76) (w 0x294411f839f1486 0x1a6435483e30cfa 0x219c42788cb0cf2 0x3f400081dd0036)) (q (w 0x44449b856b0766 0x17ba07ec28d0516 0x3f608880fd177e 0xda62a8885f1901) (w 0x109c53983a90e41 0x20ec23f847b06b2 0x16ec46583e30036 0xe7e08883691842))) (q (q (w 0x19f41cf82370001 0xe7e145884f0d32 0x11ec15b84270d6d 0xf8c1cf883f0e4a) (w 0x44414683691196 0x201451c847e86d3 0x173c33c83e3193e 0xda44158baf109e)) (q (w 0x8dc5f84369851a 0x6c00085cf07fa 0xea61f18a50873f 0xda41cf85cf1076) (w 0x21321b4c28d0516 0xf8c036847f06b2 0x232c2f587451002 0x8dc00081dd0036))))))) (q (q (q (q (q (q (w 0x31cc381823f0dbe 0x24dc1b4828b051a 0x62c0bc43698222 0x7743a3812500fa) (w 0x149c000828d0e0a 0x15ac39387e50b32 0x17ac43580fd126e 0x3f61b481110f82)) (q (w 0x6440bc811f1715 0x6c3a3880300da 0x8dc370800103ba 0xa345dd8705047e) (w 0x17ac43580fd0516 0xda40888815126e 0x1b14619873681fb 0x2b8c49881118e86))) (q (q (w 0x2d0c14386c286d3 0x21c411142878dba 0x21ac0888179023e 0xe7e57185eb0c02) (w 0x242c04781130e01 0x2bfc14383651866 0x21ac2e586a902f2 0x2b8c2f5884f0222)) (q (w 0x4942f1408f86d2 0x1ca43f387490dc6 0x321a047c08f0f86 0x1d0c362873706ca) (w 0x49414f411395c6 0x4443a44287856e 0xe9c1cf41118e8a 0x21f41be43698222)))) (q (q (q (w 0xf8c068876708fe 0xe7e4008cc3198e 0x22fc2f180d103f1 0xda43bd87e70dc6) (w 0xecc08883a7073e 0x6c146828b0ad6 0x2964242890d0002 0x1dea0fcc93701fa)) (q (w 0xf8c23d8427079e 0x31cc5e58bf31812 0x6c0fc823f196a 0xa2c07e8a590002) (w 0x17c40a184e883f3 0xda650e81070306 0x4441d3808f073d 0x259c15b86aa811f))) (q (q (w 0x1ccc3a1870909f2 0x17da1ffc7450e92 0x2c2415b812500fa 0x8fc1ea8bf317ee) (w 0x1dea274c0010516 0x23c1ff84e9047e 0xa2c07e856b06d2 0x400d8937051a)) (q (w 0x24dc2b58a4903f2 0x3f449b834501fa 0x2f4c09f83b0811f 0xa341228219042a) (w 0xea460441f98516 0x7e411f83a9996a 0x23c14580010036 0xa6c263824e83f3))))) (q (q (q (q (w 0x5e42b981eb03ca 0x35406988790446 0x1804435869912d6 0x17ac4278a0d1262) (w 0x4c45be40d58aa2 0x28740838ba70306 0x30cc3d8424f8766 0x1c021d8c7bd0d9e)) (q (w 0x1db43e7880b01aa 0x2fec4c040d597f6 0x35657183b101aa 0x1c0c36f8191073d) (w 0x35606a8000873f 0x3544138bfb0f85 0x15ac5718111073e 0x23c127801b093a))) (q (q (w 0x7e41468001126e 0x3f42b58a4901fa 0xa2c1d440d5926e 0x35411f80010036) (w 0x44c3a2408f811e 0x4461a2893681ab 0xaaa047c08f01fa 0x21ac10a8a41023e)) (q (w 0x1c145dd86850322 0xd94145828d0ce2 0x20a452c88250dc2 0x24343a38bbd0fca) (w 0x21cc5de86e083f3 0x20943a387e500fa 0x1f043c9882906d2 0x15ac524882d03f2)))) (q (q (q (w 0x44404780fd126e 0xe0c510408f81fa 0xf8c2418a6b1142 0x32d45f98bcb1832) (w 0x28cc00d89790516 0x24dc2b5874b0482 0x23e0478a57011e 0x32f4047828b0815)) (q (w 0xa2c5f040fd811e 0x21e411f89aa8223 0x1ed460487ff0e76 0x7742f586010a1e) (w 0x5c00d808f0516 0xbe20eec0fd0002 0x213c25d86790d32 0xa2c6398c191776))) (q (q (w 0x77604781dd172a 0x1d04362854b0e6d 0x1b120fcc7450e8e 0xe9c5008709032e) (w 0x2eec1f58c08849f 0xfac40042f991da 0x1f021b4c8290fe6 0x9a45dd439f93ba)) (q (w 0x77411b8c731832 0xa345f843a78516 0x8dc4748bbb07fa 0x77410e83a70516) (w 0x25541f18a62874f 0x8dc60c8bbb0976 0xe9c04781dd0516 0xa2c11b8c72874f)))))) (q (q (q (q (q (w 0x25e40eec1dd074e 0x2eb200dc0010036 0x30642418b6909ee 0x26dc2b5874b17e6) (w 0xa2c1208b09141a 0x23c00080170036 0x28ca00bc1dd01fa 0x5e0ee8017043a)) (q (w 0x5c2b48a490221 0x5c2b48773011e 0x6e1f5865c802f 0x23fa047c1ab0a39) (w 0xd8431840fd8202 0x53410182aa8203 0xa2405b82608223 0x149c1008c4283bb))) (q (q (w 0x80e22284208403 0x1972144c3e31809 0x188465b43a7988a 0x3f62b580fc8753) (w 0x31d21d8c6c90411 0x1c01343ff870e 0x90429f8bb2804f 0x106423e85c1137e)) (q (w 0x25fc2658005150a 0x40c0c3828d0112 0x102e5f78597007e 0xadc3f3828b0a1d) (w 0x1ec438b85f7007e 0x71412a82a28997 0x17e415982af1152 0x271443c85f70632)))) (q (q (q (w 0x1c641a581ed0906 0x1fbc3e387eb0f66 0x102c29c84cb08b6 0x61c03580890b6e) (w 0x15a4081811f026a 0x64081818317de 0x1f72081c8c10206 0xbaa0e2c73f08be)) (q (w 0x273401683df0716 0x117c3ef42eb807e 0x2f5c592440b8e82 0x29ec19d84230a56) (w 0x234c2cc82eb0b1e 0x4242b5803f0872 0x274c1b744cb8206 0x172274c59317a2))) (q (q (w 0x117c3f0805d9312 0x19bc34c86b512d2 0x22ec592824709d2 0x102c493856b07c6) (w 0x1d1422f87e289d3 0xbac27487668a1f 0x15ac01f84cb038a 0x982265c1030212)) (q (w 0x1c0e9808910f6 0x40a274c1090ad6 0x132c274852b110e 0xb4455744cb8206) (w 0x40c2b5810905d6 0x13a6265803f038a 0x22e42748109004d 0x64081856b0996))))) (q (q (q (q (w 0x66081810909d2 0x12dc25985210621 0x76452582ed090a 0x66081856b0032) (w 0xfc14580cd1675 0x53c0178ab705a2 0x7141758afd12a6 0x42400c8007007e)) (q (w 0xbaa013c1030ad6 0x14444eb402f838a 0xb4c17e40cd83f6 0x40c084831f019a) (w 0x424013802f0032 0x2a3a013c1030ad6 0x149c017826103fe 0x25ec003802703a6))) (q (q (w 0x40c2b581090032 0x9e081856b17de 0x12d4202874b09a1 0x9c0ec8a4b05da) (w 0xfc081856b0032 0x18a422f81628033 0x1d2422f87e6804f 0x108c21a8390805f)) (q (w 0x9a066c03f084a 0x15ac00c8af10032 0xe0c51141039182 0x28ac279857105b2) (w 0x1abc41a86b51082 0x12ec24185930d52 0x273453d858e8213 0xfc21c88d3079a)))) (q (q (q (w 0x14640dc809a829f 0x26e01f84390b1e 0x53c0e9c4770c26 0x53e460803f0872) (w 0x16641d8822f03b9 0xc84211814d0032 0x240401f84390136 0x40c2b58019029e)) (q (w 0x42443b409b9182 0x2734190841c8213 0x27ea0a7c03f079a 0x14c433c89390906) (w 0x1f820ecc59309f2 0x13ca0eec74308be 0x19e420e86b50706 0x15440ec8531062a))) (q (q (w 0x77427c85930976 0x8be1c58a2083b3 0x11dc1ac81d9124d 0xbc287840b007e) (w 0x40c460814f03b3 0x25da130c09b038a 0x7641f189270aa2 0x6413089010706)) (q (w 0xbc28788c10ad6 0x76620581dd0136 0x249c084c5510211 0xbc0ee81d9084e) (w 0x15ac205850f0136 0x273423d409b9182 0x108c02a89d70a1a 0x714191803f0872)))))))) (q (q (q (q (q (q (q (w 0x76646081030136 0x249c25d85511085 0xec40a7847706b2 0x1544eb8bdf09ee) (w 0x164c26b841d0846 0x15ac4bd8019007e 0x143c20581c50646 0x40c04d81d9005e)) (q (w 0x7145f642619182 0xbf6460826105d7 0x117c57f85db02e9 0xdcc1278ae303f2) (w 0x12ec2a882fd06b2 0x102c0e28593124e 0x10ec21a802f0a1e 0x3ec0688923007e))) (q (q (w 0x15ac00581110412 0xc8c130870f0a4e 0x26c4bd81d90206 0x1f9204dc8c10032) (w 0x240a07dc7f508b6 0x624211838f00a6 0x15ac0838b2f1202 0x446488809a8207)) (q (w 0x4444708aab0135 0x14c06641758032 0x23840a38175019b 0x2cdc04d80190222) (w 0x1ab204dc09b0032 0x150a088c6a7092e 0x6120bac4970932 0x24444708147019a)))) (q (q (q (w 0x76623e803e819b 0x33646080190199 0x108a0fcc56b15e1 0x8240a6c321029a) (w 0xfc23b814f139a 0x7e401381c50ad6 0x33404d85230032 0x3340e2803f17d6)) (q (w 0x53c44380cc829f 0x53e0668019166e 0x71444e89cd045d 0xdc41ba80cd0ad6) (w 0x7e601f809b029e 0x41c1ef84750205 0x53c1ba82f103f2 0xfc04d80cd0ad6))) (q (q (w 0xa0c517409b8032 0x1c5c3ba87b08207 0x143c089845f15fe 0x44e0178ae303ba) (w 0x534013838f1361 0x1ec422f8732829b 0xfc5f580cc829f 0x6459b81d9038a)) (q (w 0xc8c20e41f9819a 0xe2c07e8027138e 0x71416b89cd086a 0xfc1ba83711182) (w 0x31aa013c1f90032 0x53406a811308be 0x248c20089cd06e6 0xd14442847b0a4a))))) (q (q (q (q (w 0x26c2b4803f0b32 0x714460802703f2 0x184c4e640d58032 0x354089c47b01fb) (w 0x71446081f9007e 0x19ec52481dc81ab 0x109c21c802f124e 0x15a401f850f01aa)) (q (w 0x9c0fc83590136 0x41c00c8b34804f 0x1e6a00cc0cd004e 0x9e00c873108be) (w 0x26e25c81c10965 0x163c1c189d5005d 0x249c431833f083a 0x164c1f18401139a))) (q (q (w 0x3360e288c1007e 0xfa06aca45138d 0x3444ca410783a6 0x15d425686a0829b) (w 0x164c1f189270aa2 0x7741ac847b0a1e 0x230406a838b113a 0x74e01f81d9038a)) (q (w 0x74c01780fd020d 0x230406a838b113a 0x74e01f81d9038a 0x248c3008ae30445) (w 0x15d40f181ff0d46 0x9442a889d7029e 0x218c4938373067e 0xf8c20089cd019a)))) (q (q (q (w 0x714460803f0b26 0x3360e981d9004e 0x11ea0a7c1e313ad 0x2302066c03f019a) (w 0xbc01f81c50226 0x41a066c1d9019a 0xf2c4a94107913a 0x234c08941d3939a)) (q (w 0x8262b6859883f3 0x15ca117c5e90665 0x183c420827f0136 0x21dc06886b10d5e) (w 0x17f4174850f07be 0x109c01f85930ace 0x15440ee8027019a 0xbac066409b805e))) (q (q (w 0x19f44a0887684c3 0x204440c8815101a 0x26a141c1bd0376 0x12044a6409b890a) (w 0x149425a870f0382 0xe0c01380cd0136 0x26e017855107b2 0x149c30789a51245)) (q (w 0x7742b9870f0d46 0x102c4bd81090976 0x249c20a85510136 0x164c43e83d901a2) (w 0xbc0138475084e 0xc3444e850f0872 0x10d421b82d70606 0x9840e2803f019a)))))) (q (q (q (q (q (w 0x1a842dd8536804f 0x102c2a884bb0ae6 0x143c0138567124e 0x164c0e2802f113a) (w 0x9841ac84350872 0x9e46080cd007e 0x2652017c5931345 0x1c4439409b90a2)) (q (w 0x1b843c987c11052 0x3363f2882d104a 0x9c084c10514b5 0x10044698a8c838b) (w 0x9865f7802683bb 0x164c08882830d3d 0xfc21b8439084e 0x22f411584f48223))) (q (q (w 0x51c20c81110e1e 0xf440c381830292 0x9842cb84870ace 0x76401f80270872) (w 0xa0e48788c28223 0x2eda088c11117d1 0x105c0c142eb81ee 0xc8622d87e685fb)) (q (w 0x762199c3f10de9 0xfc08889ef13b6 0x23e0da808e8223 0x2fa20dac9db08f9) (w 0x76601f8111080a 0x182047c1af011d 0xc843fb4061828e 0x1c6422d87168643)))) (q (q (q (w 0xec649080268723 0xec404e845b0f61 0x1a6c4738585056e 0x10ec1c88551005e) (w 0x164c5f485c1084e 0x3ec0888019007e 0x1ec2017c1d90642 0x184401741d9876a)) (q (w 0xd2017c111007e 0xd608a8117017a 0x643ce845b0f35 0x45647b80268223) (w 0x9c448803d112d 0xf6a01ec02f007e 0xfc23a802705fa 0x77c08a4117805e))) (q (q (w 0x4560138019010e 0xfc0efc40708f5 0xe4623d803e85fb 0xed601783590c11) (w 0xfc1ba89db0eed 0xf2c06a43cd805e 0xf6618183d887a3 0x1c944a783b10f7d)) (q (w 0x643d484270876 0x208c2b3881d0906 0xe42205c03f079a 0x2f4420583d187a2) (w 0xbc13083cd1052 0x102c1e6882a8817 0x23f44ad82ac879b 0x72c1a587b90292))))) (q (q (q (q (w 0x1c413085671012 0xde411d86d90bc2 0x1e8c406881104be 0xb3c0dd82d30fba) (w 0x164c48783cd037a 0xbc0138019007e 0xc9619b8324855b 0x31fa1a5c885007d)) (q (w 0x19ec3d387bd0136 0xbc1ac80190b26 0x251a04dc5510a5a 0x52447e842500a6) (w 0x109c04d43cd804e 0x33408a865c8137 0x4141eb83cd0136 0xdcc181811701a2))) (q (q (w 0x14b4017843513b6 0x9c01f890f055a 0xbc1e882610ace 0x454455409b84c2) (w 0x45c1da81050f2a 0xbc01f89db0606 0x159c41080190f5a 0x120c1e88027121e)) (q (w 0x26c41688271042 0xab401782610ace 0x2ab40e282828137 0xb3c169837d004e) (w 0xbc156852d0136 0xe2c07e81068137 0x26c21c88d301aa 0x27ca04dc02f007e)))) (q (q (q (w 0x27bc190889d0cf6 0x26c1ac853901f6 0x10d421c802f084e 0x29f41c840cd807e) (w 0xbc06a834b0836 0x26e04d89ef019a 0x13bc38781051681 0x9c4878487022e)) (q (w 0x116c0ec40cd8136 0x444190809d01f6 0x33207dc01901ab 0x276c44e8303126a) (w 0x24c01f8435005e 0xa42049c02717de 0x3ec04980cd837a 0x92413640938032))) (q (q (w 0x3340e940bd817a 0xfc07d839117de 0x24c04d80270032 0x3ee4ff898c8127) (w 0x24a083c9830309 0x44617e80938762 0xf6c0548029036d 0x60c0278417007a)) (q (w 0x9c07b8b0f030e 0x24c088803f080e 0x33a00cc01901aa 0x62013c11d04ea) (w 0x44c01740198762 0x10e44698019007e 0x1d52017c03f0032 0x170423d82d70756))))))) (q (q (q (q (q (q (w 0x10e4469802f0e9a 0x6601f80190136 0x166c415402f909e 0x941ef403d8b42) (w 0x1674414403f8052 0x1bc37140938b36 0x1be460a873a8137 0x41457640d5995a)) (q (w 0x2e8c34386e28223 0x174a089c0190fce 0x28da08ac0190396 0xa1208bc33d0686) (w 0xf441640af815e 0x6b60d68800807b 0x5da0e2c37708fd 0x208a0e9c01911a2))) (q (q (w 0x1f920ecc8250b42 0x2eea124c7d90b46 0x1d12130cc090b46 0x1ffa136c7470b42) (w 0x40f6899b0b46 0x22ca141c0190526 0x24c01e4285880a 0x1b6c0e586cc807b)) (q (w 0xab607c86828127 0x1f9c3f08c6f09b5 0xbb40eb84b685fb 0x6b440243218a52) (w 0x20740e587a8835b 0x23cc2838b5a867b 0xdde42d829e8697 0x5da1c8c0190cb1)))) (q (q (q (w 0x640bd41778032 0xec600c83c282f7 0x11b21dac01908e1 0x640bc43c38032) (w 0x5f600c817c82f3 0x11aa1e6c01908dd 0x641e343d18032 0xf1600c83c4878f)) (q (w 0xd521a9c01906a5 0x641a843558032 0xd3e00c834e86a3 0x24c21abc01906ad) (w 0x644ab440b8032 0x10d600c890a882b 0x285a22dc0190d39 0x6450c445f8032))) (q (q (w 0x11b600c885488d7 0x1ae2237c0190bd5 0x6450644718032 0x12d600c8874895b) (w 0x1d9225bc0190b29 0x6454444cb8032 0x135e00c8a1489a3 0x2a1a274c019148d)) (q (w 0x644da44f38032 0x600c80008a1b 0x2992287c01910b1 0x6442e45118032) (w 0x14e600c8a6a8a47 0x28922a5c01910ad 0x6453a45938032 0x16de00c88a28b2b))))) (q (q (q (q (w 0x1ada2e5c0191421 0x642c345cf8032 0x174e00c88528b0f 0x301a2edc0191865) (w 0x6462645e18032 0x88600c82208bd7 0x21822f7c01911ad 0x640e845f18032)) (q (w 0x17de00c876a83a3 0x237a304c0191071 0x6455346118032 0x188600c8ca88c27) (w 0x318232cc01913ed 0x641df466f8032 0x9a600c8268877f 0x96a1e7c019079d))) (q (q (w 0x6422b425b8032 0x19ee00c8b0288af 0x255233ec0191465 0x6462546858032) (w 0x1a6e00c8a0e8d0f 0xf222e1c0190b85 0x6400b43c98032 0x1a7600c8c2a802f)) (q (w 0xf1a00cc0190eb1 0x8bc398469f8ca2 0x233c1e2422f9826 0x1c8415b87ba8d43) (w 0x1a9e61b86d48d47 0xd52355c06f02f5 0xfec31646ad9296 0x1f41aa43f587ea)))) (q (q (q (w 0x1abe092817887f7 0x16ca069c0d30b65 0xf341a98c410092 0x3ae075817a8d63) (w 0x29431146b580da 0x227c1e84623872e 0x1ade2d183eb096a 0x5f435cc86b08dd)) (q (w 0x11ec054811c8d93 0x25622780948eb3 0xbc23b2c1ed09ad 0xbc653883db0ace) (w 0x20923b5c4f717a9 0x94434447758906 0x1b2c4e346898396 0x10e434543a38746))) (q (q (w 0x1e561b9847c8f27 0x2ff23d9c44f08f5 0x33c08e47eb838a 0x20664508bfc819f) (w 0x150a41ac43911a5 0x1b40bc4839913a 0x1eec30887969077 0xbc33c483f985a)) (q (w 0x12b2426c5371087 0x1f40be45ed8bda 0x53e0a7822282fb 0x5e20a0c1411891) (w 0x17d2353c7390d4e 0x248443445f5832e 0xf8c21a87f6909f 0x1fd43f68c53012a)))))) (q (q (q (q (q (w 0x213c39c818b0e32 0x24ea04ac28f0dee 0x64c38c87390266 0x1bdc04a87e90332) (w 0x10d204ac869051e 0x214623d884f87c6 0x25611f809511d9 0x65439c80ef187d)) (q (w 0x326c36a819b0e32 0x272077c0950fd2 0x13c02880f51622 0x4bc14780ef112a) (w 0x66c38c81950e72 0x2543f48c9b0daa 0x4cc146809c81df 0x1ce407780f30306))) (q (q (w 0x66c64d81950e32 0x3be04a86d50fd2 0x30bc23e83411561 0x54407787ed13fa) (w 0x272077c0ef14a2 0x60c14680f58292 0x1c640c6873901e6 0x3be04a86d501de)) (q (w 0xa360998c251591 0x5c47685a10671 0x27419cc28b0fea 0x1c640c88739051a) (w 0x1b5407786f7032e 0x51458840ef812a 0x27407788fb112a 0x57c0558b10851b)))) (q (q (q (w 0x63438c8137054a 0x23b463b828d0e72 0x25436a87ed0522 0xa3619c809d01de) (w 0x1ce40c180c70219 0x1bdc38c8191026e 0x1b54146828f0bea 0xce404e80ef012a)) (q (w 0x31e1478b10812b 0x33e166830b019d 0x284a077c673096d 0x43627c859d005e) (w 0x195a09bc58f0fed 0xdb41e6428d805e 0xce620681c48617 0x2f622facae71166))) (q (q (w 0xa3c47a8853962e 0x1e1403e87d690ab 0x2543fa85a10816 0x15e442a816d045e) (w 0x52449d4857813a 0x1ce43f68bd918ee 0x2f6242bc09d10ae 0x1fb4147885998ee)) (q (w 0x29840f7485b813a 0x2dc41fb829104ca 0x1f1c3ad843507c6 0x12dc2dd885b0dee) (w 0x1fd442b87f70b3a 0x8bc099818287ef 0x4ce068809d18b6 0x24140c381410305))))) (q (q (q (q (w 0xcfc21a81368283 0x11f41f189fd0fea 0x1fd209bc7ed08f6 0x2d3c55046f790ee) (w 0x109c09b475b846e 0x14b43ad87f70dee 0x8e436a41378fe2 0x23c237bc09518be)) (q (w 0x1bdc3fb82a703ee 0x1c640a0822f026e 0x9fc12380d10266 0xfdc3ce809d04f6) (w 0xbc3548471114a 0x4de2d087f48267 0x26415341338266 0x2741fb813303fe))) (q (q (w 0x4dc2f187d68133 0x1b5458e811f0e72 0x8e44768ac715a2 0x2540ff886d046e) (w 0x2640e0809d07ee 0x13a462d822e8133 0xfdc04a8739026e 0x2a8207ac0f5023e)) (q (w 0x4ce0fb8b4d04e6 0x21dc4c68427083d 0x13e426e83150fea 0x19cc4a281330fee) (w 0xbc25b84710d52 0xaac12381e3026e 0xfdc29680f50552 0x26604c87f1013a)))) (q (q (q (w 0x3d604c823b0fe5 0x4ce1a98315029d 0x25408f81490d4d 0x88c0388c64826f) (w 0x78c09b82aa8283 0x1fcc04e82430282 0x11bc43586010132 0x4de07a87850fae)) (q (w 0x297a0a0c02f0d31 0x141c35f414f8372 0xfde3c88b291276 0x315c3fb824101ea) (w 0x4dc04c87f3013a 0x2643f9824111da 0x5ec07181208133 0x1afc153409d82f2))) (q (q (w 0x245c3a340f58552 0x4de2838bac8243 0x166c3d68439123d 0x14fc23e441f8f56) (w 0x16843d4841f0bc7 0x247c5d6891f0f56 0x107e3d5859b0f5a 0x1a9e16b89db1551)) (q (w 0x1a9c35fc9db08f5 0x1b56194831a8d4f 0x10c00a81e912bd 0x16f427481790542) (w 0xa8625688a9096a 0x1bde1f283e90c59 0x5e23adc2850b1d 0x10c42a546b98d72))))))))) (q (q (q (q (q (q (q (q (w 0x50c3a847858b3e 0x1f5e55587508f3b 0x17bc3d647f593da 0x1ea44368b4f0f4e) (w 0xadc2ce86128fef 0x17443d64613823e 0x1ea43fb87970c26 0x78c583823b0c3a)) (q (w 0x1e8c079802b046a 0x1c440c287f50b2e 0x21c3ce402b830e 0x12d2309c02b0112) (w 0x173a30ec2e10d3e 0x1e763d6869f856e 0x1e8c44284270872 0x2d4c3cb47f58f56))) (q (q (w 0x60c57687110fea 0x22404387510c26 0x1e8c5c5802b8056 0x1ea2015c02b026a) (w 0x664566823d0d3a 0x16a45ba87110dde 0x1e6c0428aad030e 0x8f6015879f083e)) (q (w 0x1b341b1841f0a1d 0xac3cf879b047a 0x2c3444d85a8883f 0x66c3778711161e) (w 0xac3cf821d033a 0x2c3444d87d68c27 0x107c56686ef161e 0x87411e86cd0c26)))) (q (q (q (w 0x2662015c02b0f3e 0x15442e5423d8112 0x77620281dc883f 0x137a0eac56903a9) (w 0x287c23740ef81de 0x1f5e120891c8c27 0x10d422f83b91319 0x25ac2a885488feb)) (q (w 0x1f5c58c84ad100a 0x6e415382471006 0x2da412081ac8fef 0x158c256858b136e) (w 0x1fdc3da81b90fae 0x6b63ff821b042a 0x15a62b484830ff9 0x1fa42c587f51009))) (q (q (w 0x159c12888030ac6 0x120c52f87fd0f6a 0x25ac2b4879f0372 0x6b410a821b095a) (w 0x8dc3eb87ff0f0e 0x85612884d6835b 0x265210dc4e31101 0xfc406d83c70cb6)) (q (w 0x52c38689468ac7 0x78c2db45698016 0xefe03683be8cb7 0x1c3622383730489) (w 0x116a3ebc26f18ed 0x1f41ab445b86c2 0x1fd61b085ee8fd3 0x193c20a8be50789))))) (q (q (q (q (w 0x112c4e847f788e2 0x25745da88008897 0x216e0ff8a2690af 0x1ed206cc0d902f5) (w 0xa0e4cd82830b46 0xf1a42ec36506a9 0xfb61f6885f81b6 0x1b9438c806d01b1)) (q (w 0x2eea06cc7090d86 0x8fc361cc730b42 0x10e445a47198516 0x2eec2cd877a90c3) (w 0x304435780d890cf 0x168c37040d982f6 0xa2c13048698dae 0x4941df486d8482))) (q (q (w 0x21c62cd87e4877f 0x1462439c9a104bd 0xf0a28ccb9b029e 0xfac1da487587d6) (w 0xb341c58adc90f7 0xeac07e8a6c912b 0x209244bc47b154a 0x1264483489b87d6)) (q (w 0x22ee21383c29147 0x198245fc383138d 0x23065878b93155a 0xc82321c2d10c85) (w 0x7ec28543218ace 0x19ee2cf867a8a17 0xc2a465c441153d 0x147c627430b8b4a)))) (q (q (q (w 0x23462cd89de919f 0x146a44ac2d51129 0x5d4267451b82ea 0x235e4798b5a899f) (w 0x2f21c8c5a30721 0xb2c08b40bd855e 0xfde0dc83f6822f 0xf3a067c30f019d)) (q (w 0x167c34d43cf8b3a 0x237e2d080188d37 0x188a178c0f705e1 0xb041ff46238582) (w 0x23862cd8a7287ff 0x1ac201ac1970069 0x168413446b18b3e 0x45e169811684d3))) (q (q (w 0x31fa20fc59b083d 0x169434e48eb83b2 0x3f623a80fc8b4b 0x2223ac1b910a5) (w 0x195c45d469d851e 0x1e24176810290a7 0xbb61478c768207 0x10e43ad8b3d0845)) (q (w 0x5c436891c8eb7 0xa2c120886690db 0x5c21c88bb807a 0x22ec00b48f590da) (w 0x23fe0a488849177 0x240637085a10dbd 0x234c2b083710745 0x2dec46e43a3954a)))))) (q (q (q (q (q (w 0xa2c2e083a30e32 0x22ec00b8aa508f6 0x1b8200bc8f510da 0x2c52145c6e30b36) (w 0x249238ccc9d00de 0x1d1c3a287410826 0x166c3e1486d8e72 0x23cc48a48bb8f82)) (q (w 0x111c2b2815691bb 0x16843924447916a 0x16843e048f58e4e 0x26c3a449038f7e) (w 0x22ac33d86548137 0x143c01c8414920b 0x324c3c786f88073 0x1be406b845e8f1f))) (q (q (w 0x1d1a483c79f0e76 0x1882485c7411532 0x2c145da428d851a 0x30a439d462186a6) (w 0x1d1403e87e2921b 0x2e607880b89223 0x32c248ac2e10761 0x14ce29b853306c2)) (q (w 0x228e27688a309e9 0x245e267840508ed 0x248e3d280e70e81 0x26225ec4bd07fd) (w 0xd843df4927802e 0xcac15f850c9263 0x2bec5a389228a1b 0xec420983c50762)))) (q (q (q (w 0xed41af8c408827 0x1cfc12b49238786 0x24e62a8810c926f 0x1ce411783f10c39) (w 0xa9413881649283 0x6d619c81b482cb 0x272a152c9410dcd 0x1ece22787b30b82)) (q (w 0x23645c689cd18a1 0x250639f89da91b3 0x2b524a5c5650b15 0x904480494d85c2) (w 0x14544e14901847e 0x1e6c52086cc929f 0x13a425a80e70b7a 0x255e00b829092ab))) (q (q (w 0x256e16685650b19 0xc461888b6d08fd 0x128a321c6431399 0x1dc08a47838f06) (w 0x2a441e2407783d6 0x1362326c64d119a 0x14da194c3290662 0xc0617f83010b92)) (q (w 0x14de3de84830f75 0x143a2e4cb490f4d 0x121c27a48cd87d6 0x257e31f835689eb) (w 0x25a609a8c250b51 0x1ff2485c9671215 0x21ee3f7881f10f6 0x20921e2c6510789))))) (q (q (q (q (w 0xce435f49778b46 0x15662ac846c8673 0x195c1e8852f083d 0x10d43934979805e) (w 0x29c2f781be92ff 0x1a6454c8471128a 0x23bc3318645005e 0xfac1fc84631876)) (q (w 0x1c74214842d12fe 0x1c9c2a885a10e2a 0x99c2a944638e36 0x15cc54c84c70cea) (w 0x189c28185510b42 0x173c20f89450a02 0x1c54385871d08e2 0x14062a883cf0b42))) (q (q (w 0xfcc1fc802f0d32 0x118c38d87270b42 0xbc4bc8a9c8c8b 0x168438d84630c8a) (w 0x15d2231c7270aa2 0x16840a085510b42 0x13142b941418e4e 0x180c53c46458b42)) (q (w 0x11fc1ac8a770b5e 0x99c2d0870b0e3a 0x14041ca85ed0a72 0x19e434c85030c8a) (w 0xf8c01785cf083e 0x15442d083cf0282 0x21420a0c4630e4e 0x5042318267884e)))) (q (q (q (w 0x14443a241418e4e 0x3fc32e44638e92 0xf645104501820a 0x140e65787fc87b3) (w 0x61447b8089115d 0x191611b8b088c07 0x1c2e3bb8c631719 0x2f8a0f7c84303dd)) (q (w 0x1ad238ac1ff0a4e 0x171c04646b581ae 0x35c46d85948e3b 0x236e09f82a89087) (w 0x23de43f89db07dd 0x25e621389291609 0x25fe17083eb078d 0x217a4c0c3610f09))) (q (q (w 0xef41aa485f87e2 0xfd24c1c5a506c2 0x228455f40d381a6 0x22862cb83de87eb) (w 0x25260aa81531291 0x1bf454689e10b25 0x100420283e30e0a 0x142448b49898dfe)) (q (w 0x1c0c28f889d022e 0x100437e89cd1312 0x176c36049178cfe 0x262637e89db1212) (w 0xcec07a8489130d 0x22cc0ab858f0896 0x1c0437e89890e0e 0x16641a285210e06))))))) (q (q (q (q (q (q (w 0x1bd437e89cd080a 0x20e219dc567122e 0x12e438184f70a42 0x1bf42b8810d0b06) (w 0x1c1420083e30aa2 0x1c0401786a90d32 0x176c381410d922e 0x1b9446c86c10ac2)) (q (w 0x1bd4200810d056e 0xcec37889170e02 0x43620286fd13b6 0x1bbc37681ed0429) (w 0x1d6c08f80171666 0x159c380810d0e0e 0x1bf448b833b0de2 0x16843b98702821b))) (q (q (w 0x4362b38705021a 0x163219dc0710d81 0x153c2a887071166 0x1bf420283e30b26) (w 0x43437f87050e06 0x10144598a9e821b 0x1bf4086844b939a 0x166c1f1846c821b)) (q (w 0x1544382810d0e0e 0x436382810d0e0e 0x9ec123893f01e9 0x183c11d86ed0396) (w 0x166c00b86ef08de 0x9ee38386ff0e0a 0x172c213853f08ed 0x121c42d855109ee)))) (q (q (q (w 0x1c1c2cd810d1172 0x78c18a84f48ac3 0x1b04038811506a6 0x11dc37a835906f2) (w 0x12dc31e851f021a 0x13bc0f1886e89eb 0x13d4213858109ee 0x11bc01786010d52)) (q (w 0x1c14383859b090e 0x221c37785990a3e 0x1c142b086ed0a3e 0x9ec38287070aa2) (w 0xfd4372427b8dfe 0x1bf42138585056e 0xbc354847b021a 0x1c14383859b021a))) (q (q (w 0x1c1c2a8827b0de2 0x19fc2fe427b8e0a 0x9ec37e847713b6 0x19fc4e343f5821a) (w 0x227413d89db0716 0xfd41b883750dfa 0x9ec37e881884f7 0x237c37f427b821a)) (q (w 0x15441e787010cfe 0x109c13d87070e06 0x1c1423f835908f6 0x2d3c3864375821a) (w 0x11fc1ba88610522 0x9ec08686fd08f6 0x1ab43554375802e 0xadc2e943f580de))))) (q (q (q (q (w 0xb3435f44f58b3a 0x2c9a2b0c10d0dfa 0xc0c186887d0302 0x1d9c1be41818ace) (w 0x183c2b083730302 0x43437e825108de 0x1c142d083750de2 0x9ec38180170dde)) (q (w 0x1bfc1ac80188303 0x1c0c38285a10302 0x66086847f04f6 0x31140848b390dd5) (w 0x6062228168821b 0x17b213dc1ed0be1 0xc3612882151436 0x11142c68277191d))) (q (q (w 0xfcc33a81d086e7 0x10d42b9846908ca 0x1aa434c86570aa2 0x1bcc374859f005e) (w 0xdcc12187030e0e 0x43437387050df2 0x43600b829104ca 0x10941c1898d0e09)) (q (w 0x1bc42388251128a 0x60438382ab0b3e 0x1bac028804b00a6 0x25a448785a9026a) (w 0x1bbc37c810d01aa 0x243c375410d802e 0x324c6068aad0212 0x1e6a086c6f9021a)))) (q (q (q (w 0x1f920e8c6cd00de 0x23721b9c6e100de 0x53a1bac23b169e 0xdd600b837503ee) (w 0x33a2b0c01708e9 0x65440140cf81e6 0xa422b8c7470dc2 0xdd42cec01713d2)) (q (w 0x16862b6874a8b3f 0x5c2cf83f70521 0x138c104459f86ea 0x9dc3c88b29169a) (w 0x5c2cf82430522 0x1f407542098ac2 0x138e00b879a81d7 0x167e0a48b1f12e9))) (q (q (w 0x3aa1dac5a30769 0x8bc398879f1922 0x78c0a4843d0872 0x24ec13b8b290b1a) (w 0x5c3be84e30522 0x214c2c640eb86ea 0x200a271c54f0c9a 0x195c25c83c30aee)) (q (w 0x20dc0e084b11082 0x1a5c0e982d90bba 0xe420e9c78f08ba 0x1cec384819909c6) (w 0x8bc0e986e70e8e 0x82404c843d13f2 0x139c08f826f01d6 0x24ec02a821b040e)))))) (q (q (q (q (q (w 0x163421387911652 0xfdc48e8b7304ee 0x3ae1ba80170522 0x23c407580170ba1) (w 0x112c40c40eb8ac2 0x206421c83a283a7 0x25dc3ff880d040f 0x8744cd859b198a)) (q (w 0x74c07542099046 0x208c4bb87ff101a 0x209c2cd882483a7 0x74e10481d30437) (w 0x74e0e9852d03b1 0x22a0ecc21d0505 0x60c0c2899d004a 0x81c4814209802e))) (q (q (w 0x2f640e981ed0f72 0x219a141c1e3002e 0x2ca44334375837a 0xa0c0f1803d0482) (w 0xe8e43887e68723 0x7b414183911175 0x2ca446e41d383a6 0x76448e8241006e)) (q (w 0x1c120e9c1e303a6 0x1ffa0ecc7070b36 0x14ec2cc428392ee 0x90413782608723) (w 0xfde24d8c548787 0x9041fb87550785 0x90413788668787 0x1eb42cd87aa887b)))) (q (q (q (w 0xf0e1e1843c8897 0x60a21ec0d70031 0x5c05782630166 0x11761e1803c815f) (w 0x240447a818d077d 0x2cc05586c302be 0x240c136826304de 0x2ae1e181d3002e)) (q (w 0x5c148886111e1 0x2ac0ab827304c7 0x2ba055c45d0786 0x1174055826f04c6) (w 0x362055c3c3123a 0x5c22540af849e 0x1ed42d187c081b3 0x20842cd881e84c7))) (q (q (w 0xd64318809884db 0xefe00b847d0eee 0x2e3404c84830bcd 0x1c41df8c63086e) (w 0x17fc334863f0746 0x5c136886f0bf6 0xdd406c81d3006e 0x86c121828b0482)) (q (w 0x23dc46486a68437 0x9041ba89db0eee 0x86e01b821b0bfa 0x234c10343758872) (w 0x1632103c21b06ea 0x144c13082d70abe 0x9221bac8d30a2a 0x264426d43bf840e))))) (q (q (q (q (w 0xf0e0e58483044e 0xdd646b88e306e9 0x19dc120879104c1 0xf0c49644378436) (w 0x5c48f828303a6 0xa3c057891a8787 0x2c058808b0312 0x47c2128975000e)) (q (w 0x1a2c12884450546 0xc5454080eb04c6 0x16f426d84dd0902 0x17e42ff88a9136e) (w 0x253c12182610446 0x74c10e82cb059a 0x86c00b891f0506 0x86a057c3c3086e))) (q (q (w 0x14840ba80af06ea 0x21a2057c4370786 0x24ca0c4c0710486 0x98612082611386) (w 0x153c07a868904c5 0x98449684830b16 0x247c14180ab043a 0x13dc12081d3002e)) (q (w 0x86c1df8189015e 0x94407a826284c3 0x13542c5854f0a92 0x25ac13083590b6e) (w 0x87412082230bf2 0x247c14180ab03a6 0x62405784f7002e 0x2ae103821b077e)))) (q (q (q (w 0x1b0a057c2770d85 0x111a0e9c1bd0376 0x55c48e80af04ee 0x64435a41578156) (w 0x2ac0ab803c840f 0xabc126829e8157 0x90c103828a82af 0x78c103c0d9007a)) (q (w 0x229413f80d88437 0x1ddc08b870a84c3 0x36c04c867f007a 0x2ac00b85fb04c2) (w 0x45e06c81d9037a 0x45c11280710745 0x45e01e82430516 0x45c09bc1370155))) (q (q (w 0xa0e21c811684c3 0x17042c689cd1861 0x6f4141847b1212 0x45c10e826113d2) (w 0x98615388ba822f 0x28ec4e1867f0821 0xa0e63180ab08fe 0x175411181eb0065)) (q (w 0x2654305860d108a 0x9b40de82828067 0x982141c0d90396 0x78c130c24704a2) (w 0x36410381910cb2 0xb360de88fe8547 0xcc305805f0e39 0x65c16688bb132a)))))))) (q (q (q (q (q (q (q (w 0xeb406d804d0e52 0x1ddc23d809907c6 0xdc444e82a30242 0x6f40dc801706b2) (w 0x3642cd88170faa 0x90c23e828b03b2 0x17e03887e68067 0x17c0d082830065)) (q (w 0xce2cd82430516 0xe8c03882430515 0xa0e2f1803280bf 0x14fc23f83051325) (w 0x5c2588bff0ace 0x98613080d88547 0x234106835d0069 0x47c0cb805b0176))) (q (q (w 0x10ec21282230e52 0x171c42285d50bb2 0xe1c1c2860b0c1a 0x984350827d0706) (w 0x26414583a301b6 0x11fc5c6824307c6 0x36413281bd002e 0x109c40b87d503b2)) (q (w 0xa8c27284e70a7e 0x142402f82830a7a 0x70410e859b0066 0x70c055851f0342) (w 0x3640e5826d0392 0x2ea019c137022e 0x1524393811f0af6 0x17644b5843b084a)))) (q (q (q (w 0x9f41c1860d0c0e 0xa2c06d82610d42 0x2e3412183e30132 0x6f400b847d08fe) (w 0x204c3e9882d01b2 0x139429f847d084e 0x70410e82a30902 0x70c0ec851f0342)) (q (w 0x3640e5826d0392 0x142409b8033022e 0xa8a01ac53d0156 0x87401a84e70a7a) (w 0x9b4055851f0382 0x4dc08b80d90396 0x19fc2a08992806b 0x3640e5826d099a))) (q (q (w 0x29414f405b8156 0x7ac2bd81b30b62 0x88c2a6854903ca 0x18ec30085bf12d6) (w 0x814090405f8c82 0xd4c18a84f10436 0x2ac10e848100be 0x2ecc06c88bb04a2)) (q (w 0x70c0ec81a104ca 0x204c3e9882d0392 0xd6410e81b901b2 0x16c2a184ab0746) (w 0xd41218117026e 0x17e01980ab0a3e 0x13b427783150cb5 0x81c2cf8120811b))))) (q (q (q (q (w 0x19fc0ec81e309d6 0x3640e580ab04da 0x12ac02f808d17b2 0x16c2a183590746) (w 0x4dc01980350486 0x45c05580170a3e 0xd633f80ea8067 0xf40dc80af0ea9)) (q (w 0x237465b40338066 0x16e055821d179a 0xce00b80330521 0x17d410e8b950489) (w 0x2ac01e803303a6 0x296147886680bf 0x904052828f00b5 0x2472019c03300be))) (q (q (w 0xcc01b80ab0696 0x180431e813280b7 0x270c1ac86910d1a 0x141c02d82490312) (w 0xcc48e80370156 0x94401a826280bf 0x153c00b891f0a92 0x2474055803716c6)) (q (w 0x23202fc05f0066 0x9240c4805f0902 0x147c02d89c306b2 0x247405580370a0e) (w 0x1064154405b8066 0x2d8c12083f71766 0x2224283821d0b1e 0xcc01b891d0a3e)))) (q (q (q (w 0xce02d897b0156 0xcc000823b1239 0x8ec11b80ae806f 0xdc3aa80330002) (w 0x16e21e8c00806f 0xf202fc06f0d29 0xcc00080370476 0x1e6c5c48b4a8067)) (q (w 0x1f435c4037802e 0x674375403d8066 0x29602b8b14811b 0x12d2055c06302d1) (w 0xcc42640af8066 0x1b3c11f8b088177 0x23cc42c87b100e2 0xd2433840d9802e))) (q (q (w 0xadc30b89b30b76 0x47c0a48b09127a 0x13e42d483d5030a 0x2fdc653806b17e6) (w 0x229a08bc23f0ef6 0x149460c84710396 0x52406882050a3a 0x1ac10e8185030e)) (q (w 0x8fc5e68243006e 0x184a01bc033022e 0xcc10a8251043e 0x327401b8b14822f) (w 0x3645fb807100fa 0x1c45fc40378526 0x34408b40938126 0x1ac0c28187023e)))))) (q (q (q (q (q (w 0x11b44d7841481b3 0x1d1a090c03307fa 0xcc2ba413396ee 0x6260198576826f) (w 0x14d20e9c0330ae5 0xcc29841d98066 0x86e0198580840f 0xf32124c0330b05)) (q (w 0xcc1e842618066 0x9b6019858484c7 0x1052141c0330815 0xcc22f428b8066) (w 0xb36019846a8547 0x1a92182c033132d 0xcc017434b8066 0xd76019846c805f))) (q (q (w 0x11c21bac03308dd 0xcc25643a38066 0xf0e01984b6877f 0x135a1e6c0330995) (w 0xcc27443d18066 0x102e019850e87ef 0x14e2208c0330a45 0xcc2a544158066)) (q (w 0x10f601985d2886f 0x17c2110c0330441 0xcc2fb44478066 0x117601986088897) (w 0x141222fc0330c21 0xcc3bf446b8066 0x1156019845488db 0x19ba237c0331095)))) (q (q (q (w 0xcc12d44718066 0x126e019868484b7 0x170a255c0330d0d 0xcc08a44ad8066) (w 0x12d6019883e822b 0xa8210ac0330429 0xcc30e42a18066 0x3be01980ee896f)) (q (w 0x1fda265c03310e9 0xcc36444cd8066 0xe6019803889ab 0x255226bc0330bd9) (w 0xcc14644e38066 0xa9601982a4851b 0x241a272c0330ec9 0xcc49144e78066))) (q (q (w 0x13ae019853289d3 0x1da180c0330601 0xcc43d40778066 0x7be01981ee8a0b) (w 0x1562284c0331215 0xcc466450f8066 0x9ee019827a8a27 0x2012019c0330619)) (q (w 0x7f4155430d993e 0x145611d8b4e83fb 0x11c20fec14903f9 0x9441514523856e) (w 0xf0c2418ace8a63 0x14d63ef87e10a67 0x1e5a29cc4bb1741 0x14ee3de87bb18f2))))) (q (q (q (q (w 0x24622a0c4270515 0x152e56087110a2e 0x1efc3da85a50f61 0x157e2d2879a8ab3) (w 0x94427245618f52 0x15d620b83da8ae7 0x1ea42bbc2430d99 0x1e7c14586b30336)) (q (w 0x2a9438883e3084e 0x1c443cb869f0f5a 0x109c3cd81350292 0x15ee3d587a31066) (w 0x2a943cf818f0515 0x1e7a2c0c7110e62 0x15ec2c045838872 0x109c1f187a31066))) (q (q (w 0x1c443cb869f0f5a 0x1bba2c0c4270f56 0x63c0cc87311126 0x1eb4142879f0516) (w 0x1e8c3d585810d3e 0x1c441d983e3084e 0xf8c2a045818f2e 0x15063d182850f3e)) (q (w 0x66c3778a970d99 0xa143cf85410332 0x1a6a2a0c7a30af2 0x10d43d645858332) (w 0xf8c3d585410b37 0x9dc46345418e22 0x166e1f1859b0b1a 0x16042a0c7ab0a82)))) (q (q (q (w 0x167e42787aa8b03 0x11f42cf80fd0f59 0x2aca07ec7a30b02 0x13041a345a38596) (w 0x7c40f485550daa 0x172429980a709b2 0x2514334874f0f4a 0x191c1e186730746)) (q (w 0x1e8447783bb0592 0x1ea21a3c4d30f32 0x2a042b043bb8b4a 0xecc2698485068e) (w 0xd1e17983e30816 0xd1c3d386cb0ac1 0x16321a3c3e30f46 0x168c1a382d70756))) (q (q (w 0x10bc215858f09ee 0x161414587ad084e 0x1e5c1f187a30f56 0x1e7c0cc810f0a82) (w 0x1a7a1a3c71101fa 0x8fc56b43ab8862 0x2b5a217c6cd0857 0x1eb42c0858f0a2e)) (q (w 0x1bbc20187ab0756 0x1e5c07e879f068e 0x3f638887a30a82 0x19f21a3c3e30abd) (w 0x1e9c18a84dd1806 0x27d439744c189ee 0xf0c33984c10a2f 0x103c2c780fd01d6))))))) (q (q (q (q (w 0x118407e83470f52 0x2ab43a840fd884e 0x1b341a3cb93161e 0x6640cd87310dde) (w 0x1c4407e840f831e 0xf8c207828a81fb 0x1cba07ec0fd0e22 0xc7e168831f0882)) (q (w 0x11063d188970ea9 0x3f43cf84c18872 0x150649c87a881fb 0x157e15b89210f2d) (w 0x3f43d684350f55 0x113c220456187c6 0x11062b0859f0f5a 0xd0616b834102d1))) (q (q (w 0x11f41a083ad02cd 0xd0609a843b0b82 0x15842cf84450f59 0x16064d6835c875b) (w 0xeb61d6859b0f55 0x22cc38881990f3d 0x1e6a2c2c7a308a6 0x1ea43d583fd0d66)) (q (w 0x109c0ce86cd0486 0x1b3407e81c48b37 0x1e7c2278711032e 0x161637785850b36) (w 0x10ac366819b0b05 0x1a0c55a45838b0a 0x224c3d280f70812 0xdb435b88df0132)))) (q (q (q (w 0x2b5c3d582410f52 0x161421381950e62 0x113c3cf87a308a6 0x161421785830e22) (w 0x10bc3028b88885f 0x114e3d9858c889f 0x2cec13b811b12ad 0x152a2c1c47b0b1a)) (q (w 0x544377828f0aca 0x1e7a0a8c2d10596 0x10bc0a8819d0b06 0x2b5a0a8c44f0d9a) (w 0x1e7c0ce86ef116a 0x10bc3d1815108a6 0x11ea0a8c44f0d9a 0x1c440cd879f01fa))) (w 0x10bc22786cd02a2 0x1fb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425454),(1,14794586003383372562438),(4,125356406571143),(6,125356406571147),(7,125356406571155),(8,657604719695413264),(11,183),(12,123709487775768),(13,5387070839945555550295),(19,65289816381322892860866696),(21,1112489175263993910),(22,1108004270019068039),(23,413),(25,990855693655793706),(26,139103993389243),(27,842272097907892239),(28,9297861653862831292448),(30,355810211233259546),(31,1108004270018519175),(32,2535548817783202240660741470543901),(38,8117486221324723585168),(43,6346369091270420471839),(44,15906463915),(45,1013393482733314071),(46,111834936018360733971103794),(47,100949475365900790123454481),(48,129207381516427),(59,3800385095994014294027),(70,45944568216195854193926161),(71,76171182144862932320731270),(72,8634112112688173015079),(73,8486322008206566809615),(74,14362001441),(76,14362787926),(77,9297870661063897899023),(78,8296213649545309759541139105619982),(82,54408008274272532376068129),(83,13652112894997371207764),(84,121508115734677),(85,990887036314665099),(87,428),(92,64987511238522682488291475),(93,7584153680),(94,126034796605192810220724249),(95,119311374540934),(96,10183021592041931055122),(97,131957301559440),(99,6899902032168378114194),(102,15369420952),(103,517519691585268614672229220487),(105,136129065463146919049809389030130734678022),(106,1008893188151312417),(108,716104780036300815),(117,16980295867),(118,118477903405421912725274630),(119,58830449360938),(122,1053945129088696492),(125,13651581491133874642994),(126,139100435169313),(128,100949475365906288218857486),(129,609139043659274607859764289671),(131,8781708649253664145547),(132,118208171483271),(134,1008924524231794712),(136,968372336846889098),(137,100954603745421208274419759),(138,463901001343385614),(139,2176963524517500731407),(144,1139477232688037913),(145,120959836577949),(147,132506252443793),(151,87421711753363),(153,711652310518538270),(155,206716307144792),(160,85770296500252),(166,170434436227127),(167,102816552427690),(171,1414162722144362522),(175,95118293155988),(177,80273610948686),(178,6899897528568952078476),(186,132507124932816),(187,1288047087694594070),(188,1288047087694594062),(189,1288047087694561294),(190,10551893420373029634070),(191,968361341193633816),(192,139098758267020),(196,206716307046488),(207,80273610948643),(210,247607957310063223079140941863),(212,8781438389294415822982),(213,94018043199622),(214,1112517765854765152),(215,124804368777350),(216,1026944424058912921),(217,14905419600110310195234),(218,1026944424058495121),(219,99515601338502),(223,194620672491619),(226,123709555286161),(232,819734300642762767),(233,206716307144808),(234,1040432131183337622),(236,202317723697232),(237,1080950778497736734),(238,9335110970919289037015),(239,123709823836313),(243,2170465435547780508135207559380998),(247,309521583996730918269268426786),(249,163425616307353245215308726278),(250,10994736874783114616842),(252,1139534415548571857),(254,118210050777247),(256,129207784300683),(257,139102315061402),(258,837765199746654367),(259,1657386792527921232),(260,7895990177304360976528),(266,32439284351002),(269,1711436585663037532),(272,481918149437308975),(279,963870386419859479),(286,118209245339783),(292,1711436585663037500),(295,711654513233231905),(299,125359426314385),(301,62129386938385),(302,102266796671155),(303,100067639189650),(304,1585320401323032608),(305,1585320401323098192),(307,123703447724125),(308,66528037625944),(310,1711436585662906428),(316,648584319253864473),(317,20771357899574858552920570202153041951),(321,17594266599438),(322,9335079445721964552407),(323,11585118260681968443421),(324,1108003719926718487),(325,53332488683552),(326,1080947479962943520),(332,1396172513293557807),(336,1193225992035504769351963476334033625973735442),(337,3691397142),(338,529893348768790964247219265566),(342,1040450275608043655),(346,1950115267460128815),(349,2515266397298923014271456770277404),(356,14794739153262386675778),(358,47832447205401),(366,555396320233986056471815483610283811291146),(370,12027664488512367419398),(371,12027736550504451858438),(373,968370137823649937),(374,15302221977),(376,65289927305007554123473030),(380,1008923976356167769),(381,13577348635934461796369),(382,109417084915129649931599914),(384,34155438284886498997313550),(386,29319698112917294823981078),(387,9076879079033056018598),(389,12987016787981905428497),(390,1135030261601239129),(392,16108036321),(397,1486230763086635018),(398,1486246156249423882),(399,139103993249997),(400,1040455773166362759),(402,128656887865482),(403,1108003715900186695),(404,1630361895557537869),(409,684613669787197518),(410,1630361895557636173),(412,1026944424595366033),(413,5608458760187908653071),(414,8855473083357954695207),(416,1026944424662524061),(418,15503909039),(419,819742553624682550),(421,396364600662482975),(423,1504246261309063238),(424,12322785372643846045710),(425,1504246261309063182),(426,1504246261309030414),(427,1504245711217672206),(430,8121122904),(436,1080987070233444441),(439,111834936554358917139660850),(441,79172890517519),(442,432),(443,37783396389387154447810586),(447,131956429430928),(448,12987016787981905813536),(452,1522263958689046546),(456,139104731693297),(463,1008923976758140986),(464,139103523578009),(465,420),(466,1053959970884829322),(467,5866771760855215292536),(468,9335137998015013798062),(469,563016480384835613),(470,14564114486),(471,9335128990265130705034),(472,1540279456911474758),(474,12987052816778656350240),(477,72542264228618128427761696),(479,416),(481,424),(482,1932092624492707862),(483,1540279456911376406),(484,188030850195478),(486,4464634531228745654297),(487,563013732679901276),(488,32438948806682),(490,98967590502428),(492,9076834030941080535249),(496,8634085150470546735193),(502,12618009843414642122777),(503,1085492869623152793),(506,55501070202298671326601762004529307665),(507,17594266632214),(509,12322785372643577421855),(511,247614305056154502556540813318),(513,1026940026482163865),(517,53332220182560),(519,819708462119526429),(520,58830784872486),(521,103371643899066700337438802),(522,7785431122),(527,68727597793372),(533,10268844086),(538,8389599320),(539,53332488618016),(542,32989308665882),(543,125359158263965),(544,123709622239286),(547,20771215838525594552040946039781605407),(548,122406174417886809864421391),(549,58830784905258),(554,106394769987741230205427744),(555,12322861933837510909966),(556,10551974491763392094230),(557,36574175471427284128497689),(558,3154460710),(559,56628540203022),(561,76171181784504590567866398),(565,517249969260297448407461202620828797698114),(566,355810211233259542),(567,3948067150369521066031),(568,32989308706842),(569,1693419988130340967),(570,139100771762349),(572,129205167038618),(578,1917155),(579,16577749207),(580,16443400371),(589,8121024600),(595,108202698242195238399959087),(597,56220880485794931382935574),(598,8855139800491848597592),(602,91282533493061179851268110),(603,463919145969901590),(606,18777475348516194578546800924689514502),(608,139103321899062),(609,13208413748962376736809),(612,2271889873848535090615370251567138),(613,12987052816778924843040),(614,5682034072250747191318),(615,8892402629997126877384),(616,8296332496021207130562548075782162),(618,17044175241230),(619,7785300018),(625,6715263409007521685530),(626,481917599077490714),(627,8264961087025680482354),(628,8276094665860160089353458796740640),(629,111230473644551594700505185),(633,1504253408134668358),(634,4612194957624229470234),(640,968361341193633912),(641,8486511163792654278743),(642,106393958637285244888809504),(644,13873086576990121500702),(645,1085496717980688557),(646,55497419007054343252594314072614830150),(647,2535600816102142055697628923232290),(648,563012083009781840),(649,544988887064903712),(650,139100771754159),(651,120960843432138),(652,8855504637148823773366),(653,76171219038350535756062928),(654,76171182144862937689718954),(657,562982392705556506),(664,3959873558),(665,59380809392170),(666,1053968763890286634),(667,1053968769124950074),(668,13208413754460539248678),(669,886435798775119776134115835951),(672,72542264354737061815091254),(681,67133518578305132504567109716080394274),(684,8855446063957603205152),(686,13724936103172250435636),(687,6715330983894599516189),(688,119309226704950),(689,4464503917492159569945),(690,16443408564),(692,15705006227),(696,1008893187614244897),(697,481917599413035034),(698,8154433776309922652310),(699,132503365402640),(701,8154438261764990918710),(703,10671595535),(704,139102985855064),(707,4169432588351824986129),(713,544999334170386520),(714,10551785325185745502233),(718,131953073520784),(720,1085496718249345206),(722,508960090113040416),(723,14351864145614343323654),(724,10671595662),(725,14499438098204019736582),(726,14647012050793696149510),(727,14315123789751604543522),(728,14942159955973048975366),(729,15089733908562725388294),(730,15089887040847405711394),(732,1071985917487825005),(734,3514655),(735,3547451),(736,15101296841),(740,1053968768856514614),(743,68727597662268),(749,563012083009576977),(751,11585037196439035723823),(752,544988887400448032),(754,16175128791),(756,711652309847171095),(757,563012083009732650),(759,68727060914256),(762,1139536065151049873),(766,9298244509318174744777),(768,3547439),(769,6862977012776253407290),(770,16980345013),(775,3547447),(778,126455918223462),(781,14020088509751603503133),(783,80273610948709),(784,100953570727747032017616910),(785,2028471242300489109506482273075206),(786,3318099),(787,14942313105852063088706),(788,711649014735487006),(789,1035908187906162790),(790,15052993570294320398402),(792,12322888959833724805134),(793,87421241376814),(794,9076838534540707905737),(796,3383631),(798,3481935),(799,3514703),(801,72846451646456524242100439),(802,102266662412346),(804,1080944184179867760),(807,3449175),(808,3514711),(810,702641815480746012),(814,80273610948728),(815,12550594707),(816,1053922586415644778),(819,779209057533853835),(820,3449191),(821,3481959),(822,12987052816778052313120),(824,1657393389933256784),(825,3481963),(826,2535600816102142132265419658395682),(829,12987070831177165439005),(830,1974318),(831,15772475607),(832,1058442130840871051),(833,1040450275608019079),(842,100949475365900790123339790),(843,10551929453568162258970),(845,563003285641101341),(846,125355869544583),(847,563016480049291293),(849,8486340029207381065789),(853,10551893412126692392977),(855,10551803340134145040398),(856,2158003661430264906565246617357488003359393888857611157510),(857,508960090381549647),(859,544988887400505424),(861,125356406628524),(862,120956950650963),(885,684627416971264024),(891,123314123386405015691821122),(901,1085492869623111884),(903,76171182144862937690120394),(906,9298240006267967332527),(908,6641602572542429224975),(918,1080987619922960528),(919,120960642089162),(933,16510755051),(934,129207717511373),(936,819735405792378934),(940,68010047157495888950247560),(942,1108003719927636118),(944,1139544862318485724),(947,15101264077),(949,129204025663563),(951,10671472667),(953,16510755047),(954,128650914357347),(955,1085492869623152855),(957,138550546104444),(961,59485062437019639940397353020015870024),(962,563003285104230429),(964,1040450275608092807),(965,16980541613),(966,1026944424864219289),(967,8264852999535111446559),(968,16980476085),(969,9335106467319258972364),(970,1026944424864284817),(974,76169041795550604689850397),(1003,15302287531),(1012,12322780866295170981919),(1013,1139536065151565969),(1018,563012083009724495),(1047,12322934001327489499206),(1048,196819561537571),(1049,125359158403281),(1050,16980418785),(1053,10551749296938616569873),(1054,1035951069798907993),(1056,3449209),(1057,2029367045133795803161),(1058,3481903),(1059,15101198493),(1060,13872496542763753201752),(1063,14563647609),(1064,123709823099001),(1066,1139513522276999292),(1067,131956428898385),(1069,1062978719843836079),(1070,12322933991431280402446),(1071,12618117929805699014681),(1073,1026940026280878283),(1074,972895731307823254),(1077,3547423),(1078,108207716328610264363876382),(1081,1139531664219070610),(1083,14020088512500718198876),(1084,1360145915297783822),(1087,132506252288153),(1088,9335151511013455913098),(1089,1139543212648366288),(1090,125359426863258),(1093,86441406191729420733243409),(1094,15973802199),(1095,118208171557017),(1096,118208171548814),(1097,716157013415608374),(1098,139102651064474),(1099,1139545411201802460),(1100,76168193357941247314985006),(1101,1053900593431257175),(1102,1085492869623087313),(1103,3514721),(1104,1076479072627376278),(1105,1071985919098699956),(1106,3449143),(1109,1134987379708313724),(1110,1008886590141939808),(1111,837749804301860922),(1112,594245071879327059109264850984),(1114,16980345005),(1115,13060772240176380764199),(1116,16510754991),(1118,72846451619420630209118346),(1119,128657626071123),(1120,1053929734247948394),(1121,125903880405126),(1122,7822338331537795268742),(1125,16980517069),(1127,132506923409578),(1128,1693422187488927769),(1130,117570471175457090184601610),(1132,1026944424528289937),(1133,12550815901),(1134,139100771745964),(1135,66528037625936),(1136,13577366654731688927312),(1137,139103523545288),(1138,1008923976489705526),(1139,3416445),(1140,123157382692910),(1141,13873032535998448173162),(1142,117659825176662),(1143,14315123807345938333762),(1145,2072805),(1147,132506453811353),(1148,87421510426771),(1149,102815008759955),(1150,12550660238),(1154,7140032149418681856698464980369440),(1156,123709823754385),(1158,1008893184392421391),(1159,14429708435),(1160,1080950779504091151),(1161,139103322128538),(1162,12618036865563303231567),(1168,1532063),(1170,13208413754460270542886),(1171,1753174),(1172,14765211723),(1173,1053929181136314398),(1175,8486340030308973068315),(1176,8855274878243026100282),(1178,138554573168849),(1179,1013396787845799966),(1180,563016481458970684),(1181,12550840474),(1184,1013431425616298014),(1185,972895727079022663),(1186,3449203),(1187,128656954572938),(1188,14020088512495348850715),(1189,139104060342452),(1190,108203325476540737525571663),(1192,1008908577555275827),(1193,129207717478605),(1195,1474712),(1196,129207381934285),(1197,139102986510516),(1198,131951059804241),(1199,1932087675817869326),(1200,116009148244110),(1201,1693419988130209817),(1202,1666385743700254775),(1203,138549069258782),(1204,10671595655),(1205,3416435),(1206,6862873421734660751393),(1207,139101778206877),(1208,1053960520640651402),(1209,118210050646163),(1210,117661301424274),(1212,100950988043956329078448142),(1213,1884387),(1214,11142315338119445266446),(1215,103367622153040725921095702),(1216,4612194978516896579613),(1217,826978101976098343806891646990),(1218,135797739929686),(1221,16912392270),(1222,1666400589724663858),(1223,1008893738108371040),(1226,170428262178838),(1231,1360143716006092814),(1235,8486511180284925698087),(1236,67705712652168439335567456),(1238,16980344949),(1243,3416427),(1244,10671595670),(1245,262474119626695491017844785186),(1246,9076879075184429359270),(1248,100067639189653),(1252,102816283967647),(1254,1026944424662982860),(1255,819741997224288271),(1260,1026944424931434711),(1261,125359426871496),(1265,1135035757078945898),(1266,963872585039945786),(1267,106394770366050197517901856),(1268,131953543463056),(1269,87421510361227),(1272,1008893188419747873),(1276,12550815903),(1277,13356005721448725102666),(1278,1026944424662892697),(1281,9297870667660967288857),(1282,1139541563380875469),(1283,13577312604388730871887),(1284,8855148809893817745441),(1285,74357719601440902302056622),(1296,9076834030941080535240),(1300,130307229155533),(1301,13208413754460270772294),(1302,9076870067985376362710),(1304,14765604947),(1306,1396163716932059167),(1310,100949475365906288218857546),(1311,10671538315),(1312,10551893412126692425745),(1318,96217939026059),(1320,15101264029),(1327,102816552485034),(1331,111225787599529900205940815),(1335,14462706768234112671750),(1336,9076770979996205572249),(1341,15906521293),(1345,13652185023510446129202),(1346,71939757254709658328088714),(1349,123314123386407213708361757),(1353,132506923581645),(1354,10551929453568162258958),(1355,102814606041212),(1357,13355924648406880313355),(1359,139104395952333),(1360,1139542662825017516),(1361,1139540462862500020),(1362,16980386000),(1366,10671497355),(1371,9076811512392046551190),(1372,6715330998190666883126),(1373,100063947694134),(1374,123615100291544634567647238),(1376,100067639132214),(1377,1666400589724794962),(1378,12550750365),(1381,1112516116586635318),(1384,12550750355),(1385,1080963972637270070),(1387,11543978038),(1388,711647911263723535),(1389,711654512695975969),(1390,1139536064144801946),(1391,1666395640378646583),(1392,134702389682322),(1393,86871082655759),(1395,1026944424863801489),(1396,238047421874190),(1397,67707778714526292569571424),(1401,102816082509963),(1403,170428262178854),(1405,12617969311018801094687),(1407,837756402579128347),(1408,8855274911783164182555),(1410,12322934001327489499150),(1411,125356406595719),(1412,102266662387770),(1413,96217938968711),(1414,96217938993287),(1415,10671562899),(1416,6899902037667010003090),(1417,842269349062525062),(1418,98967590518814),(1420,16980476084),(1421,972895730300797075),(1425,7969898747490334834823),(1427,1108013067185733798),(1428,12550840490),(1429,6862904952982655254586),(1430,6641602573092923793466),(1432,702645111263797276),(1433,16510673071),(1436,118208171581587),(1437,123708816728212),(1441,1134986279055695888),(1446,1139544862251368620),(1448,15704776851),(1451,15101296729),(1455,231453774987314),(1456,8892357587952868196564),(1457,139104597450987),(1458,132501754593296),(1461,837753099548024890),(1465,123159664853081),(1466,716156463526002742),(1468,16510705839),(1469,131955691233424),(1473,132503232036894),(1475,6863008536317665730587),(1476,100067638911030),(1477,125359426347162),(1478,1026944424528707788),(1479,9335119933581074186256),(1481,87421443252359),(1482,16980467885),(1483,1855549574514278488),(1484,1657391190909968464),(1486,1582191371073917348503010435743750),(1487,9298167905236373741599),(1488,1612347497450889254),(1492,15503646895),(1493,14094123083),(1499,96217938968721),(1504,11745353867),(1505,1666470965112619058),(1508,16913309813),(1509,138550546104437),(1510,15235186860),(1512,1135039055613829232),(1516,12550848682),(1517,139104328958124),(1518,8855509139100660326566),(1519,1058470170803429546),(1521,9298240007917839073450),(1529,128654941454442),(1531,12081004622),(1532,1035927975088218151),(1535,74357830281905344559366318),(1537,8633913996085943459883),(1540,123157383315552),(1541,47153494062834282639663137),(1542,702645114417979425),(1548,126455918198886),(1549,1630433370859986986),(1550,1035927977906790439),(1553,1396163716931960863),(1555,968367938397724810),(1565,122408351372412926619615298),(1568,123315045737123898500644930),(1570,87421711687819),(1571,14353233284986410025044),(1580,990891434361176217),(1585,1085492869623161041),(1587,1396146124410445865),(1588,6288294709540321106910483858055195),(1589,86322065752142),(1590,13208332681419566997542),(1593,131953476337776),(1595,15302295723),(1596,13208350699117684908079),(1601,837756396002205711),(1602,1139544862251368629),(1604,711647912471937057),(1609,711654513232846881),(1610,83569393999950),(1611,837753100084912186),(1614,98967590404112),(1616,1134992876058189917),(1617,1134992874514653262),(1618,9298239962829606887517),(1619,12080783472),(1624,1135039063197065294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2513404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e7a0a8c4410ecd 0x1c440a882cb881e 0x2e2413281ee82a3 0xe4c3d483590f56) (w 0x1e7c3ca812708fa 0x1d3c1a386ef0332 0x3f43d687a30f32 0x1e343cf41278e22)) (q (w 0x1b340cb819b0dde 0x54438887a3024e 0x1e7c57386cc824f 0x62c0c7818d0dde) (w 0x1c443d181270e62 0x5461658710824f 0x1eb43d5855f0b9d 0x1c44093842701fa))) (q (q (w 0x1e8c419833883df 0x62c377818d0d9a 0x1b343d18127036a 0x5440c586ef031a) (w 0x49e0f787310e22 0x5aa0a8c44108f5 0x6d60938ad70432 0x10ac093843b06fd)) (q (w 0x90456b41ef836a 0x6c20f7c1ef0433 0x1adc3d542cb889a 0x1cc421381311126) (w 0x1e7c3cd8363032a 0x49c0da81ef0596 0xb4621586cd0f46 0x61c010857b0239)))) (q (q (q (w 0xb445ba87510306 0x1e7c0ca8731025e 0x1e8c0da81ef0596 0x6d621586cd024e) (w 0x7be0938b751371 0x7bc09881190305 0x1e7a098c1b5024e 0x4c4398819514a2)) (q (w 0x110421586cd024e 0x4c439881950f3e 0x49a098c42b0d9a 0x10d2093c44114a2) (w 0x49c3cf81b587fa 0x1bbc07e87ad0f56 0x10ec0a841278262 0x5461ac86b68263))) (q (q (w 0x13220f7c07108bd 0x86c13686750426 0x1c7a109c56f05fe 0x86e3fd873f031e) (w 0x1114136c24313e1 0xb46147800c8597 0xbfe456818f0ca9 0xce645681950021)) (q (w 0x1e3a08bc11709a9 0xd1e222816d0872 0x2baa1bfc96d0f69 0x324c39d439381fe) (w 0x5c15180fc881f 0x3ac06d871304a2 0x66400b80fd012a 0x42448786548857))))) (q (q (q (q (w 0x10e42078aad0856 0x10ae0cc8347088a 0x36c217c5310f69 0x5c07e809501d6) (w 0x22b2226c4390856 0x113e0848aad121e 0x10e4207842b089a 0x12b21a3c347088a)) (q (w 0x43437c824316e6 0x111421c8427068e 0x1be40cb871a868f 0x10e41a38c0d0dae) (w 0x14c4d44347888a 0x2c3c4ba8183030a 0x1a72226c11f0857 0x1e1c2b987ff172a))) (q (q (w 0x1fec215898f161a 0xd1c22680eb0f6a 0x1ed2215c01701fa 0x113600b857910aa) (w 0x23a45ca85730ffd 0x47c226828f1812 0xd1c21580f70306 0xf52215c01701fa)) (q (w 0x79a1eacc9d0336 0x1edc3de81c30392 0xf24111824b04a6 0x1ac151899504fe) (w 0x60c0c280d101ee 0x19441ba860f0c02 0x66c36741e7815e 0x66c36e42538e26)))) (q (q (q (w 0x94c12884e50e46 0x11d400081e7023e 0xa3c1ea8237172a 0x27c400b80fd0856) (w 0x2a5a07ec439068e 0x70c11241e78af2 0x5c60b888d50b5e 0x9ac57b88b70a91)) (q (w 0x7ac2d881710cc6 0x1394238821503ca 0x14c407180dd02de 0xe8c300860f128a) (w 0x4da0b7c25106ea 0x27020b8c7ab1576 0x9c6154816704e2 0x1f0a1e6c5510799))) (q (q (w 0x1eb4383882d0ac6 0x1e6c1dd879e8857 0x36c4ca43bb824e 0xe8a226c79f0f6a) (w 0x75c11a4453928a 0x5c5ec41d78112 0x11d600088fd0456 0x84a264c1431655)) (q (w 0x2c5461181d303c2 0x6ec0de83e71242 0x20543e587630916 0x127421a80170f46) (w 0xae43dc80170ada 0xecc21d871f0d3e 0x183c21388150b9e 0x239c1d1884106ea)))))) (q (q (q (q (q (w 0x6ec3bd8bcb077e 0xd7440a41e1837a 0xf9e23988148427 0x1f7411d81ef0001) (w 0x204426783790db2 0x2f2c1d1884107ce 0x15ac2b387a31832 0x126416781e10fda)) (q (w 0x7860de81bb0b2e 0x2f2c0f08b570425 0x20f0c1bb037a 0x22fc20a41ef83fa) (w 0x78641a81e08427 0x14ca1f3c3810fb9 0xd843ee44cf89f2 0x165c1ac81751022))) (q (q (w 0x23b20bac1e10ff6 0x6ec0de85670a26 0x152e40a81e10ff6 0x1f741a7849f03a5) (w 0x120c40688a3062a 0xfe41648647014e 0x10b442089450c7a 0xf0c289840b0852)) (q (w 0x12545e585e10746 0x20542cb87cb0916 0x23cc3bd81e10ff6 0x6ec0ba854b1832) (w 0xbe41ae4175837a 0x23cc0f085671796 0xb2640a81bd0376 0x10a616480170ad9)))) (q (q (q (w 0x15c0de8473194d 0x258c37e82c91832 0x1fec40a83a31082 0x6f44798bcb03c2) (w 0x2312164c1750376 0x22444478969009e 0xb3c164873f1672 0x258c37e82d505a6)) (q (w 0x1fec40a83a31082 0x6f44798bcb03c2 0x230a164c4290376 0x60c5c98081165a) (w 0x10c434f889101ee 0xb2438f821b07aa 0xe8c42089630dfa 0x1fec40a84291796))) (q (q (w 0x6ec479877b03c2 0x282a040c175037a 0x20424b84950a4a 0x23140a289ea82eb) (w 0xb4c1678b9311f6 0x195c1f3414585aa 0x238460c41e1805e 0xbe4338880d0cfe)) (q (w 0x23cc3bd846108d2 0x86e40a81bd0376 0x19e410d86b30fb9 0x143c0ec421b805e) (w 0x119c5cb84c7098a 0x1d8c40a821b08ca 0x6ec479877b0f96 0x86e0178679037a))))) (q (q (q (q (w 0x1c7c09f801704e1 0x86c0f084270862 0x6f40dd88f30ef6 0x1fd43ee41e19022) (w 0x6f40dd88f30ef6 0x1494257421b9022 0x11cc57b88090382 0xbc1ba86990c1e)) (q (w 0x86c40688151792 0x125440881e10f72 0x5c3d18081092e 0x90c1bd41e191e6) (w 0x125c16982cf0a86 0x86e0f084610932 0x288424183830829 0x154421a83e305f2))) (q (q (w 0x1dec2308081059e 0x306428f880d11e6 0x6ec0f0821b0a42 0x3320f0c815037a) (w 0x2adc3f640cd802e 0x12ec49284a705b2 0x33413f881501a2 0xdd41d1860f0cd2)) (q (w 0x1e8c0e587dd0102 0x5c0f087fb0002 0x9444fc87b8819b 0x120c2a8825f0a92) (w 0x5c3d183a3128a 0x2043a58b51101a 0x20d43bd80cd1022 0x6f40dd81e10ff6)))) (q (q (q (w 0x176c36c40cd902a 0x6f446e81450ef6 0x21e20a2c7dd0376 0x18043d187b901b2) (w 0xa4210dc01706ea 0x40de821b028a 0x5d44068bff1022 0x125424b80cd1012)) (q (w 0x3062066c081002e 0x2c5403e817508be 0x1f740de81bb019a 0x51600b87a30002) (w 0x2c5403e845f0f45 0x1f740de81bb019a 0x8920bac0170002 0x33458a807d0382))) (q (q (w 0xdd430081bd0376 0x21da10dc7dd0002 0x20d423e877b084e 0x12cc16c83fb06b2) (w 0x2ffc40a88110436 0x51440681751012 0xbc1e186a90c7a 0x2c540408497092a)) (q (w 0x1f740de81bb019a 0x5c0f087fb0002 0x2e5a0a2c345019b 0xdf423f83e3005e) (w 0x1fec40a82d3059e 0x12ec11c852d03c2 0x51460c8815019a 0x22e20a2c1bd0376))))))) (q (q (q (q (q (q (w 0x20420bac0cd0102 0x28b20a2c175028a 0x33404084950a52 0x3445db4081828a) (w 0xd2c1e3873f0437 0x1a5464e847f07c6 0x3343d181751022 0xd6417083a30c9e)) (q (w 0x23b40408c190c62 0x18f43ee81bd0376 0x5c0f087fb0786 0xf8c25b4291828a) (w 0xdf40c3847f01a2 0x1fec16982cf0e32 0x51447687dd03c2 0x6f40dd80811832))) (q (q (w 0x8e4148806b02ea 0x3362fa8081819a 0x10da0a2c3390c51 0xbec3a34175884e) (w 0x9445af41bb8e82 0x18ac45784830746 0x8fc16841bd8cc2 0xbb406341e18102)) (q (w 0x199c16840c78102 0x20400b80050216 0xd545fc82248523 0x2bc1ba863f0c02) (w 0x42c08c82908593 0xa0a148c017000a 0x1cca167c731024e 0x34426a82a304a2)))) (q (q (q (w 0xb3c148813b023e 0xb4209dc01701a2 0x4ea148c081046e 0x42c148800115c6) (w 0x236209dc017000a 0x78409d42918102 0x1600b80050216 0x11741ba809315d1)) (q (w 0x42e04082d68127 0x100a09dc08110c5 0x20444241e18102 0xb4e04088e2859f) (w 0x227216ac0811399 0x2044fe42d78102 0x3e040800e85f3 0x22006c0810019))) (q (q (w 0x2043bb40098102 0xce6040883285f7 0x1aea1bdc081087d 0x20456e43c78102) (w 0xf9e0408b0687ab 0xe82201c08116c1 0x20414243a18102 0x105604089da850b)) (q (w 0x2e32214c0810fd5 0x2045c5443f8102 0x119e0408c7688cb 0xbb2245c08118c5) (w 0x20444b42ed8102 0x125e040869c892b 0x23da24cc0810c85 0x2043eb449f8102))))) (q (q (q (q (w 0x12ce040870a895f 0x95a1f7c08107dd 0x2040d842578102 0xd0604083408363) (w 0x2762168c08105a1 0x1dbc2b940818102 0xdd4300822300d6 0x143e11d800103da)) (q (w 0x1ed400b879f0ffe 0x152e06d827e8a87 0x243c37c844d0131 0x21c04488ad161e) (w 0x61a226c3a3114a 0x1ed400b879f029a 0x52422683a3114a 0x2d44456444d802e))) (q (q (w 0x11340c280870112 0x1e7c28a8950810f 0x14a45ee4089802e 0x10d404c8473107a) (w 0x201424288d10aa2 0x229413f81c10112 0x35c1d184e71082 0x1cec3cf828f0df2)) (q (w 0x200c00b8801010e 0x21c11b8c08810f 0x1bc31040878476 0x2c52044c7d90dae) (w 0x145611b844d851e 0x157e3e380e70791 0x158e16082c31585 0x3aa2b5c3a3128a)))) (q (q (q (w 0x15ac3ea457b911a 0x160e3e985210af6 0xafc00081ed01dd 0x160c11d87af0586) (w 0xb0416189648b07 0xd43d7445388a6 0xd62c187cf08a6 0xec41f5849f0f91)) (q (w 0xf3434786f30ca2 0x1f1c01a87d50ac6 0xb0415e867f0fa6 0x1eba01ac5830f9e) (w 0x19ac1e142c188a6 0x1e040e584a90763 0x1f3416182bd0476 0xa1423e4035806a))) (q (q (w 0x1f241ac86d10852 0xd5c417834f00e2 0xafc15e83c30c7a 0x3ac3e280350fa2) (w 0x1f542b587d2850b 0xa161608781050a 0xe8c3348a2b0fa5 0xd43e882c3057a)) (q (w 0x86c39a42c18f9a 0xd14142855f0792 0x1f141a783650da2 0xd43e882bf057a) (w 0x194431f82850582 0x5c3cc4035815e 0x250c2a64035806a 0x4241d3421b8946)))))) (q (q (q (q (q (w 0x242416a42859672 0x201414886e2857b 0x1d2450181930322 0x10e40fc8aa4857f) (w 0x16602c858e83f3 0x1da20c4c4bb0311 0xb060d081a718da 0xed2161c5030fdd)) (q (w 0x144c3a3434f87d6 0xed628987e4874f 0xd5c2d5835f14dd 0xa0c31f80e306a6) (w 0x1b7a1abc035015e 0x63c0c68801019a 0x33639287451412 0x1d121e4c0170f51))) (q (q (w 0x1efc12887251086 0xc1411c8856879b 0xd143f9836901ce 0x1d1406683a11002) (w 0xc1608f83cd0e06 0x1b7c0c68a410fc5 0x200430c85bd04ae 0xc144158041050e)) (q (w 0x1c943a2880f0ee2 0xf3438187bf04a2 0x47c0a1814b0272 0x2bda020c7a9006a) (w 0x10c2d385af038e 0x3341fb86af01c6 0xacc15b82af1056 0x10f410a85bd114a)))) (q (q (q (w 0x25c12880af0746 0x1d1408f880f0ee2 0x1c940a587bf0286 0x5c3d4881d0272) (w 0x95c36f4097806a 0x75402040cd9002 0x10604b80b3015a 0x28240c7818d0199)) (q (w 0x1f8a04bc7250e8a 0x47c0208001007a 0x50c09c80970e8a 0x5c137825c8083) (w 0x3360738282815b 0x251c12c847918e5 0x2b402080b70016 0x2de02082a9015b))) (q (q (w 0xb320eac4831045 0x14c43df425984a2 0x1d143f980e7016e 0x35c151425d8792) (w 0x1ea412887450e06 0xabe11c800084df 0x2c04520803d0dbe 0x9bc05c80c5012e)) (q (w 0x10405785bd002e 0x1d1405b87bf0fc6 0x25e12e838f015a 0x1fca020c04111f2) (w 0x104381890f059a 0x1efc00b87a904a2 0x152a020c097016e 0x3c41ee40978396))))) (q (q (q (q (w 0x2de01a85ac815b 0x16c2001c0350005 0xd42d940b9806a 0x9be01a862684bb) (w 0x18b2182c03511dd 0xd42d343c9806a 0x10a601a85aa879b 0x19d2229c03509a1)) (q (w 0xd455e4479806a 0x7ce01a81f28953 0x3102268c0351875 0xd416e4503806a) (w 0x111e01a844685bb 0x2352224c0350891 0xd40d2454b806a 0x157e01a8a8a834b))) (q (q (w 0x1ac2235c03508d5 0xd41504563806a 0x27601a809c8543 0x2e722b5c0350ded) (w 0xd42744583806a 0x34e01a80d289d3 0x5ba13dc03504f5 0x5b43c74035806a)) (q (w 0x16005800482df 0x7720b7c16f081d 0x159c08141dd8102 0x103e0b684aa8207) (w 0x6ee3a281bb0d89 0x12ae1ba86010969 0x1cec38487850e91 0x166e07383f68b0b)))) (q (q (q (w 0xc9e13483271249 0x15aa1d8c3b11741 0x3841de845309e6 0x2bc2a283c4877b) (w 0xf1606d835d0546 0xa7a18cc3191535 0x1bfa023c29d008e 0x42229c6db033a)) (q (w 0xf342d7408d811a 0x90414780a48a8b 0x1d12052c46101aa 0x2ba2cfc6df032a) (w 0x6122d1c2e112be 0x78c10a811f0456 0xd4c19584368b4f 0x16ae057863f06b6))) (q (q (w 0x297a076c42901d9 0x15c28a45ad88ce 0x1d1a02bc239046e 0x160228ac7050326) (w 0x4cc21a82bf068e 0x255a0c9c1930a2a 0xd7215fc3470c0a 0x14563708b4307fa)) (q (w 0x311414281b51155 0x2ce415f85150212 0x16320c9c193033a 0xd74394854f068e) (w 0x64c5988727086a 0x34429841938332 0x5c01a81268333 0x11840c9810c836b)))))))) (q (q (q (q (q (q (q (w 0x6600c86f8821b 0x34400b842f024d 0x64e08681350306 0x12c0c981651621) (w 0x60c0c2839300a2 0x43400b8b39026a 0x65c22786d68097 0x43400c804b0e36)) (q (w 0x18ac15a83748097 0x13242b986610cfe 0x5c08f8127121e 0x14c445740518212) (w 0x1440c180d101fe 0x1460848017024e 0x5244e481110305 0x14408489730356))) (q (q (w 0x65c3894051955a 0x65c39240ff8d9e 0x8742ce41118dbe 0x12ca0b2c0510a5a) (w 0x44417d80810ece 0x12c086801902ca 0xd04528405180a2 0x146025805102cb)) (q (w 0x64e37181970e51 0x6ae39381970dc1 0x8ec088869f0281 0x3fc1a381930356) (w 0x14400081fd02ca 0x11ec213810d0032 0x20423e42858096 0x61a040c04b050a)))) (q (q (q (w 0x5940fe80ff0332 0x5c093810d0032 0x3fe02580510002 0x7f61ae854f0b21) (w 0x7f20a6c14d0305 0x65c39141fd87c6 0x8ac2f784f10dba 0x3fc0fe81930462)) (q (w 0xce409d833f0222 0x6ac040835906e2 0x594142840105aa 0x4025810d0032) (w 0x144000823900a2 0x1460e284148097 0x9d459d843b0099 0x8dc0c88c9d009b))) (q (q (w 0x8e4127810d0032 0x13458a40818096 0x8e41278081046e 0x8e406a404d8096) (w 0x139a026c04b009a 0xa4400b88db048e 0xa4439d80d7085e 0x43400c8017024e)) (q (w 0x250448440818096 0x250207fc40505aa 0x3fe07f847b038a 0x11ea088c4050389) (w 0x44420a813b857a 0x206025808102de 0x20406a843b049d 0x9e43a3416f8096))))) (q (q (q (q (w 0x65e214862e8327 0x13140e482e70092 0x28c1aa835304d2 0x1b4c36f827d04fe) (w 0x64406b84d50d8e 0x183c057863f0936 0x159c59340a386ea 0x89416c87410382)) (q (w 0x1d1439b885d04d2 0x18fc30080a30d8a 0x126c05783750972 0xd640c98ae30766) (w 0x11ec23e82fb07c6 0x404080d502de 0x43400c804b009a 0x294200cc017024e))) (q (q (w 0x504392404b880e 0xa3c2d6404d8e52 0x1b8c34f86cf0103 0x28e00b818d0dc2) (w 0x1d2434f80810e65 0x109c02680a30e8e 0x12c203847b0872 0x11fa040c0170032)) (q (w 0x101c23d80810916 0x320c26a40818032 0x95c04040d5822e 0xf1c46d40818032) (w 0x43600c823f051e 0x67c30f81b51611 0x2c54004800f001a 0x8fc00c810d051e)))) (q (q (q (w 0xbfa086c2390002 0xb4424b8b15001e 0x20400c810d047e 0x10d41448994821b) (w 0x50615c85ce822f 0xc9c0b7c0d104fd 0xa3c08641938396 0xa3c00c410d8032)) (q (w 0x3c40028144833f 0x20408689f10032 0x4f409c81448357 0x2194085413993e2) (w 0x78408e803b0046 0x4e407c849700ce 0x27c400c816702d6 0x2c8a011c081021a))) (q (q (w 0xb42033c40901f2 0xf6c1c7814502be 0x6ac09c811d0612 0x641bd840900ce) (w 0x8c040810d13e2 0x9040528c088047 0x24006814480cf 0x4340cf8066801b)) (q (w 0xba408540678102 0x1b8c0ca8748814b 0x3e40d5411d900a 0x13440d940f98032) (w 0x1b6c0ca81ba8273 0x215c57182c882bf 0x5c04080670d06 0x46c1ef82d9021a)))))) (q (q (q (q (q (w 0x5ae07c80190046 0x110c1aa8c6b02d1 0x2bc31f885715c6 0x6ae16c89f10216) (w 0x18e433c88e102bd 0x215c5718c8906aa 0x51403181ab05d2 0x32c1ef816b05b2)) (q (w 0x167c08d80f90ae2 0x3411b800100ce 0x67c00c8023018a 0x18e040810d13e2) (w 0x11a446f85ef1035 0x121c176843517c6 0x167c03185970ace 0x642bc857100ce))) (q (q (w 0x2f8a031c081021a 0x165c24381ad05da 0x1ffc33f82c8828b 0x8dc000806d0bde) (w 0x200436b873b002e 0x18c0a283df05b2 0x15e40cf80c5001a 0x20408689f100ce)) (q (w 0x3e400c80230236 0x4340338856801b 0x22d2006c00d0102 0x5c46e80c70152) (w 0x1d7c01a4063818a 0x18c39d87b50ff2 0x67c011800d023a 0x5c093801913e2)))) (q (q (q (w 0x67c4748081021a 0x111455140358102 0x8c065819f0186 0x27c401a805700ce) (w 0x204086800d023a 0x125c045400d8032 0x8e4478891009e 0x30c4a54035916a)) (q (w 0x8c07e824108a2 0x64006828f006a 0x302c0fc898e8047 0x8dc586800f1372) (w 0x224402780f70046 0x64006828f111e 0x19fc22f862a8047 0x22bc12884e50cc2))) (q (q (w 0x79c11f8001001e 0xa3c0118bb70212 0x1ac07b8017024e 0x223c08f8891009e) (w 0x2011c019001a 0x90411b8be30956 0x3201ac01708ce 0x77c4564057921e)) (q (w 0xadc1bb84270862 0x19540a484c904a2 0x197445589b9023e 0x15c00b81270046) (w 0x3dc4478891009e 0xfa02bc019001a 0x121c01a4063909e 0x1ac03185970ace))))) (q (q (q (q (w 0x1f042918726806b 0x1d6201ac11f006a 0x26e43944063880e 0x8c37188050336) (w 0x15c01080630212 0x223c07b819f1122 0x125a010c019001a 0x223c0a48135006a)) (q (w 0x67c02b80211122 0x49c00c800d0046 0x14243a2400d802e 0x8612382a28033) (w 0x8e147823f17e5 0x5c3d383c51049 0x1184011870107c2 0x4e2011c00d012a))) (q (q (w 0x30c2c840358ab6 0x109c01a8827046e 0xdb426284c704c6 0x82c120854f1046) (w 0x2fcc1f581370936 0x227c34c828f104a 0x674057802f0e02 0x202c3b680230dba)) (q (w 0x2fca011c00d012a 0x15e14780358482 0x8c20583630fc1 0x1fc2031c8c10dba) (w 0x1b62b380679136 0x1a0c02780b50cc1 0x224407b8a71111e 0x13e1f1806d00ce)))) (q (q (q (w 0x208c40d8b991049 0x13c02b882306da 0x1b7401780630cf2 0x14330404f9182) (w 0x161ee802d01e2 0x16bc2f98c6703e9 0x10c159854b0172 0x37410a847102ae)) (q (w 0x1164357812501c6 0x64c4dd402d84a2 0x8dc411800118ce 0x2fcc2aa820b0482) (w 0xe0c14784d70a9a 0x9440168723000a 0x8c405876d0f7a 0x13c3a180170f4e))) (q (q (w 0xdd42df860f10d6 0x19a41df896b104a 0x105c155402d8746 0x209c2a7858d05da) (w 0xefc4b5898d09ae 0x91c46d40578706 0x2094027800500ae 0x11e40e94005805a)) (q (w 0x10c41fc83f308d6 0x154434d87850c36 0x1a64011880b0eda 0x159202bc02f0d52) (w 0x15444083af051e 0x209c2cc82a70552 0x1e9c123824b00ae 0x1c8c0168825002e))))))) (q (q (q (q (q (q (w 0xe0c26b4063800a 0x2204613854f07ba 0x166415382a900aa 0x2b8432f83dc80ab) (w 0xe4428c40678912 0x19c2c5858d0686 0x15a02ac01700aa 0x15441384310282)) (q (w 0xb4002872300c6 0xd44754005904a 0x209c2a8828f005b 0xd60178699104a) (w 0xb45f9854f0f15 0xb60178699051e 0x160028567006a 0x8c41185a50fc1))) (q (q (w 0xd600283e30ee6 0x102c1b182430db9 0xf8c02ac0230fc2 0x9a44114057800a) (w 0x209401a881b00ae 0x278a01ac00507c6 0x20944118593005a 0xd42b380551036)) (q (w 0xfda002c00507c6 0x143f880e70046 0x5c3d3804f0e86 0x16340658564805b) (w 0x1ef201acc5902ce 0x5c3d380e70a62 0x143f8804f0e86 0x8c1f5828a809f)))) (q (q (q (w 0x15641280050fe2 0x109c21882710e45 0x209c016811f00aa 0x1400b804f01d6) (w 0xb603d84a8800b 0x13e00b85310f4d 0x13c3de802111b5 0x13e39180170f4e)) (q (w 0x34406b89b90e85 0x5c3d38723009e 0x209a027c0050e02 0xff4011869b0242) (w 0x14380804f104a 0x2bdc25081be800b 0x19942af82bb014e 0x8e0d985b50c4a))) (q (q (w 0x2027c2370001 0x111438d405583ee 0x5e402485a280af 0xd7c48a83ff00ea) (w 0x21ac327863d09e6 0xf0c145840b01ca 0xb8425b83750746 0x1e9444586da80c7)) (q (w 0xf941f4850c80cf 0x28f4170838106c2 0x1eec3d887b70ab2 0x169440e406d8f7e) (w 0xdac20540758fbe 0x68c0d082268103 0x29e09887108117 0x1562054c8e50775))))) (q (q (q (q (w 0x132c3f240b5873e 0x97433240c38702 0x31e5bc8000818b 0x32e1ad842d04c1) (w 0x3960fa80b90be5 0x21ac31f83e307e9 0x3c61ba80af0816 0x1ec1af82df06a1)) (q (w 0x6fc33180b909a2 0x108c1c183150a9a 0x3e626984270842 0xbc35b86a908d5) (w 0xb14163842d0aa2 0x132c061882881fb 0x3c61b180f08187 0x4362478491140d))) (q (q (w 0x19b41e483f309d1 0x14a4000411b8196 0x4e613d8000823b 0xb6141802d07ed) (w 0xb407180dd04b9 0x50614d8280805b 0x5ec207829115c5 0x51605785bd02da)) (q (w 0x57e21c84950b19 0x119428b813d0649 0x4f621d847d08f6 0x237a0b5c06f08ad) (w 0x5ee3df87b106c2 0x136a0c9c3611731 0x81a0cec1e909fe 0x3ea0cfc32909f6)))) (q (q (q (w 0x107c1248427052e 0x1c6a07dc11f0aa2 0x15a0d5c9130406 0x1a5c05440578872) (w 0x6ce1978b98835b 0x6d632985ab0865 0x108a0ddc9310f61 0xd1400041c58e1e)) (q (w 0x18e2b5806283bf 0x6d20fac3150fd1 0x26b42a441b58736 0x1db42f5877883ef) (w 0x10520d3c1a3034e 0x16c55b847b05d2 0x20fcc56701a2 0x5162b381451666))) (q (q (w 0x16c0a241f983f2 0x14c20a2c1f9080e 0x2dac1e241f981ce 0x1b3c0fec2570de2) (w 0x1f04073828300de 0x51449381f90f62 0x146028847a828b 0x16f4103c6af03a2)) (q (w 0x11043cb80af0e22 0x51600b81450262 0x1ffa105c0870001 0x7844ac80870272) (w 0x1c6c1ee875d06f6 0x1d7c4c682870706 0x2f0a09cc2510ff2 0x1c6c02b82030706)))))) (q (q (q (q (q (w 0x1f401e86af023e 0x4e44028b330002 0x34407389270ace 0x16fc29887b504a2) (w 0xdd427385bd128a 0x1ed412880af0746 0x5140b680171006 0xd5c43c831c8273)) (q (w 0x16ac254812d0c6e 0x77c03e808b007a 0x39c24e83750c02 0x6ea0efc0e301ba) (w 0x1d4c3db85630486 0xb4c49442278cda 0x98616c82e90fd2 0x7842ac82d3153d))) (q (q (w 0x9841ef83e30812 0xf408f82270f86 0x1b3c59980011906 0x2bc07886570c7e) (w 0x3740a2816d005e 0x1f042b380d101c6 0x39c49381df0de2 0x29209cc0d70272)) (q (w 0x2961ee83df0716 0x40efc2390d9d 0xa0c236806f03c3 0x2962b380a480df) (w 0x1be09c853100dd 0x15240df81eb0189 0x1f9c4c5827b088e 0x251412887570fb6)))) (q (q (q (w 0x11242a940c58746 0x8540bc857303ca 0x319c4a280af0b7a 0x4e612883a3114a) (w 0x11142c68c590ac9 0x4e408f8aff112a 0x1bd41a28001018a 0x37407180d7124e)) (q (w 0x1f9424e816d01ce 0x1bc3ab87b10fb6 0x1bc3d882510546 0xfec1218ad280df) (w 0x1b3416c8b330002 0x1e6c2b380f107be 0x5c057863f075a 0x86411740c581a2))) (q (q (w 0x1e7c0b680c50152 0x3160378017028a 0xa0c000823903a1 0x1bc3cd80c508da) (w 0xccc3f2406f802e 0x5c0fc8126818b 0x1bc078c00d012a 0x2bec19586228273)) (q (w 0xd2c35982db05c6 0x12602480af0ca2 0x1220a2c54f09ad 0x2bc31f8b05073e) (w 0x1efc64187b501aa 0x4e43db87530f62 0x5c09380e702da 0x126037800d012a))))) (q (q (q (q (w 0x77a0f2c4350f85 0x1bc07887b5032a 0x1bc2024c0490002 0x7f404a41df878a) (w 0x7e600b8127001a 0x1b3c0c684650e25 0x47c09c804903f2 0x254073816d01aa)) (q (w 0x5c0378127001a 0xdf206ac1390f82 0x19120fec47d0b82 0x6443788219851e) (w 0x1b3c0fc87c0844f 0x3540008139044e 0x1b3a024c06f0092 0x6560ca80d58486))) (q (q (w 0x1bc09c87b50092 0x1c4c1bc884683f3 0x1bc40c8818b0d9e 0x1240fc8191893e) (w 0x2c22024c06f0272 0x17ac3d6406f851e 0x17243d387a91806 0x1600287fe8273)) (q (w 0x72c403827b1041 0x9442b98c690342 0xe8c45281ed0272 0x163a09cc3750c02) (w 0x13dc38881f9888a 0x1e944e785330d5e 0x89e0f6816d002e 0x1d41c0807d0369)))) (q (q (q (w 0xcf40e58bf9005a 0x49409681a1134e 0x89c128857318d2 0x16f4017865703da) (w 0x18041d188a5015e 0x1409c857906ea 0xb607880170092 0x11140fc8c1b0845)) (q (w 0xb601680008273 0x1e6c53384bb0f55 0x1e940168087000a 0xbc33c80170f52) (w 0x6d600b87ad0092 0x16341c1829b0289 0x89e22282030272 0x26dc08f81250e22))) (q (q (w 0xa2a130c017077e 0x163c12e84270ad6 0x112c27b832d008a 0x28ac2ae42758a66) (w 0x15241c283c104d6 0x160a13cc29f0a9a 0x67c031856b0b0e 0x9e412685af097e)) (q (w 0x7a41e6825d0d26 0x19e406f827503e2 0xe8c4a28669005e 0xefc4db83750b7e) (w 0x16f40bc80150af2 0xa2a06fc3f7015e 0x163c076842701a6 0x13dc196809f008a))))))))) (q (q (q (q (q (q (q (q (w 0x1e8429983d109be 0xefc4db80170e9e 0x2bc2de8179002a 0x12fc2a2404587ee) (w 0x152410d80a104d6 0x2514334829f0a9a 0x3441ba85bf0746 0xb644508234833f)) (q (w 0x12fc1d884a30382 0x27c12682950542 0x78c0f881e9033e 0xeb406f8927008a) (w 0x1243d2821d0b92 0x19a400b874f0f42 0x5403580d10746 0xfdc05785bd02f2))) (q (q (w 0x21c00281b504c2 0x11600b87a9005a 0x208427c80fb103d 0x251401786a90092) (w 0xe641c440df8746 0x120c0cfc54d0a92 0x38c254864b01be 0x4ac1d1894501ce)) (q (w 0x22944ca81a704a2 0x2514128836f0746 0x11400280490746 0x154426381d281bf) (w 0x208415885af103e 0x67c241881d100e 0x7c41e680030c8e 0x94410a820d0346)))) (q (q (q (w 0x2514017869908e2 0xc2c03f41a78746 0x9742e285030702 0x38c0d3407f816e) (w 0x37c34b83f701ba 0x11405785bd000a 0x5142c640b78092 0x89c49740df8706)) (q (w 0x1241df89b702da 0x28d43c14145823e 0x10dc1c083310a5e 0xbcc18a842709b2) (w 0xe641ea84250842 0x15342a483830926 0xbc32b82510906 0xe8c4a28669114a))) (q (q (w 0x69e08f83bf136e 0x5140d382271601 0x47c1df89b702da 0x1bfc1478614828b) (w 0xc323819f0906 0x94410a81a303e2 0x38c06b83a3128a 0x51434b83f701ba)) (q (w 0x11405785bd016e 0xb404380050092 0x3e41c0400381e2 0x4b408f82510fbe) (w 0x20743b488070256 0x2bc31f802f0cae 0xb641083a3128a 0xb422280df0405))))) (q (q (q (q (w 0x5b4497811f04a2 0x1ff402480170f4a 0xc32016c0030092 0x109c20580330afa) (w 0xbb411c828d10ae 0x16fc12881e3053a 0x149c11b851d06ea 0xce001804912f6)) (q (w 0x1ec41782f500fd 0xc543cd83bb160a 0x1d3c3d487ad038a 0x195c31f80330f42) (w 0x5c4bd802f015e 0xc293821d0092 0xce095812d023e 0x1c9c38284450069))) (q (q (w 0xd9c0d98436806b 0x11cc134839d060a 0x12a4325819f091a 0xd425d88310a96) (w 0x49408f80e301ae 0x1a6433c812b025a 0xe8c4a28669005e 0xe8c452899504a2)) (q (w 0x2e3c18a816a806b 0x7e43f182390846 0xbcc01a8b01088a 0x5b449388950216) (w 0x2bc31f802d09a6 0x25ec0198a05023e 0x28d400185270092 0xb61d188a504a2)))) (q (q (q (w 0xdb43cd81d106a5 0x8e421186cd062a 0xb43d48711088a 0x18fc092811f002e) (w 0x222016c033015e 0x149c0e283150472 0x6aa019c801023e 0x944019805701be)) (q (w 0x4943cf811f12f6 0xb400b80af0c7e 0x392016c0030092 0x3740d18043041a) (w 0xce00a8471042a 0x1ea43d581930f35 0x16f40bc80330f4a 0xbc05783f70cf2))) (q (q (w 0x8742698049002e 0x5e201ac02d0006 0x2bc1fb85bd0066 0x134c00b80350f3e) (w 0xb60168003043a 0xce2368bf90501 0x192c0cf845f037d 0x5cc04584a90cca)) (q (w 0x2514269812b006b 0x39c07183750c02 0x229412880030066 0x12401680010746) (w 0x2fe457b4003802e 0x400b8003007a 0x12401683a3114a 0x273c4bc83808007)))))) (q (q (q (q (q (w 0x40b6811f0f36 0x15e1fc8080808b 0x11403dc03d0f35 0xbc05786570c7e) (w 0x1e7c00b87a90002 0xe01680170006 0xb60e581410229 0x8ec001c0f10005)) (q (w 0x9ec09c8820808b 0x6840e58807125e 0x15cc128811f18d2 0xe8c45281ed02da) (w 0xefc4db83750c02 0x25f203fc0010092 0x40b68017139e 0x18c06980ec8103))) (q (q (w 0xc6c3d6846d09d2 0x12a438886370272 0x47c092812d0256 0xbc32b874f0f42) (w 0x7b43d28533065a 0x12400b83bf136e 0x180404081cd00f6 0x7b42e4837501de)) (q (w 0x12403f87a50002 0x18e0028045002e 0xd203fc56d16f1 0x2514095825101c6) (w 0xd61ba86010746 0xd2019c0330001 0xe8c452803301ce 0xce128800109a6)))) (q (q (q (w 0x22940bc821f15ed 0x2bc1d182150b7a 0x18c02280330002 0x13b2019c0170092) (w 0x12a427b801d03ea 0x11b43d5811b01f6 0x1d3c3d0851f0f36 0x1eb401786a90cae)) (q (w 0x2bc31f897b0752 0x1ec00083a3128a 0x18c02280330002 0x760018049002e) (w 0x8ec000890d08bd 0x1e7c02487fd02da 0x3c4001801d002e 0x3740cb82e48007))) (q (q (w 0x117a00ec0e701c6 0x97416e403382e6 0x1eec0bd87c0806b 0xc02487b5008b) (w 0x20635581e080c7 0xf2044c23b00c5 0x224019c0010066 0x1e5c02487bb0f62)) (q (w 0x205bc0170006 0x2dc14180891906 0x18c0ca800302da 0x16a001c0030f6a) (w 0xc00b87970432 0x1e5c02487bb0066 0x11b40404033802e 0x2bc2de87b10066))))) (q (q (q (q (w 0xc0c58d80268067 0x1d9c5bd837d061e 0x95c203804b08fe 0xc073805b124e) (w 0x81c388404b81a2 0x5c02584410262 0x2bc2de80330006 0x49429880a68097)) (q (w 0x18e001801707ee 0x622025c0330096 0x1f8c3ef87e5018a 0x5c259822e8103) (w 0xcc031849f02da 0x12c024897b1526 0x14436740338006 0x12dc02f806387c6))) (q (q (w 0xc3dd87bf0f62 0x18fc093809501ce 0x12400b800d015e 0x1fe03f80008093) (w 0xcc024c0f10091 0xc07881908113 0x12a019c0890066 0x28c420940498092)) (q (w 0x11f40fe83e3066e 0x4f2025c01708f6 0xc024843b05f6 0x2e1c0bc40338066) (w 0x42078ae300b6 0x127c0b682430476 0x5c05785bd0092 0x93a044c0330006)))) (q (q (q (w 0xcc04480a78486 0xc0b68049093e 0x1efc13487c08007 0x7ac10a40338f76) (w 0x15cc08f814c8093 0x2de0e5845c8113 0x1172062c1ed0e82 0x2c3c32e40d383da)) (q (w 0x38e11d83a881bf 0x50c0c180d10999 0x76c46f874681cb 0xc39d87410e8a) (w 0x10dc175885681db 0x3cc64a40f1851a 0x197207cc1630c66 0x192207dc5011616))) (q (q (w 0x5fc585862b0326 0xbc33c80f907fa 0x6a207cc0fb043a 0x102c42b80850212) (w 0x2162b6890f01f2 0x1043248b0d0e05 0x2de4293808481f3 0x2164bd80170402)) (q (w 0x2614108856f0045 0x764180847102ae 0x1ac01f80930176 0x60c0c386db023e) (w 0x25a408281090e42 0x5c1d9890f0c56 0x25141ba85bf0c1e 0x19e408683610746))))))) (q (q (q (q (q (q (w 0xe041cd83e3005e 0x14142d280af113e 0xd841c0842700c2 0x2fe419e81cb0386) (w 0x2bdc0d080850002 0xdd444f860f008a 0x3b42698017015e 0x2c2c4c740238af2)) (q (w 0x415180d10306 0xdd43078af7134e 0x5c01187b504a2 0x8f4047402381da) (w 0x15b4022c527121e 0x5c042c20116f2 0x2ee01180ed12f6 0x13442b87850225))) (q (q (w 0x23c18a89690212 0x4057863f150a 0xa64457410b921e 0xf8c01f41138c56) (w 0x41408481870072 0x165c089803f92d2 0xdd4307897b0216 0x243c05d80010046)) (q (w 0x109c146410b81da 0x42c0a38061111e 0x215c0ba410b81da 0x44a08acaad00c2) (w 0x2604587872112d2 0xcf441080750586 0x1b457b81cb17f2 0x2ec000810b124e)))) (q (q (q (w 0x227c31f84d3002e 0x4541ba860f015e 0x2036c0ed0046 0x5c57b89a7010a) (w 0x1ed41ba860f12f6 0x8e076802300da 0x258c37382410899 0xbc34c874712ce)) (q (w 0x38c001873b00db 0xa41ed407592f6 0x60c0c383e30836 0x25a408281090072) (w 0x8ec00088bd0226 0x38c1ba860f121e 0x51c083402992f6 0x25ec28f80290073))) (q (q (w 0x1d43a580170ada 0x2bdc4d3867c8053 0xa43da83750c1e 0x812011c0170046) (w 0x1562014c4670372 0x22344934075992e 0xc3a381db0a26 0x2c3c586865c810b)) (q (w 0x215c205851316e6 0x198c54140bb8472 0x3840f580b90b1a 0xe8c4a28531042a) (w 0x6c266410584a2 0x108406880250162 0x41408f8183030a 0x68405d80010392))))) (q (q (q (q (w 0x30c21380b515ee 0x2bc1ba889f0c1e 0x6e49384d3022a 0x960c18b0b0991) (w 0xd4c18a85b903b1 0x6a05dc18700d6 0x19fc2928085093a 0x19fc05a401b8046)) (q (w 0x243c01f808e820f 0x328a01fc5250ace 0x1ac2988ca51306 0x18fc0c18187026a) (w 0x227c0618199015e 0x45401f8927015e 0x1494042801b020e 0xa3c604401b8046))) (q (q (w 0x2e5449382cd0df2 0xfe3da82510cfe 0x14944878103011d 0x1c6c09484f4810b) (w 0x23c00989690172 0xb341c386f9161e 0xe43318085124e 0x26342a48481037e)) (q (w 0x251401f88050aa2 0x200440182510746 0x6c39d87b50ebe 0x149424e84d30006) (w 0x9dc5b1401b8046 0x21612080e3179a 0x4da036c00300d9 0x1f0c3e0839f0aa2)))) (q (q (q (w 0x37a071c02f0d32 0x263206fcb7307d6 0x197445589050d7a 0x37c145842701ca) (w 0xe8c4a280af113e 0x25a4121845481bf 0x51c191897481cb 0x39406f400b8016)) (q (w 0x2bc071889f04a2 0x1b4005806d124e 0x8c00d80850cfe 0x1c6c15b804680db) (w 0x198c00989690172 0x152458781bf115a 0x16fc4a286f9070e 0xdd41d182cd09ae))) (q (q (w 0x4e12885510ebe 0x1cec3da88030016 0x249c042806d100a 0x134c001801b0cfe) (w 0xe9a00dc023093a 0xe3c056402383b6 0x9bc1ca828a808f 0x15240df866309a2)) (q (w 0x1d1c3368967131a 0x32c1d189450e7a 0x1b6057889f0e92 0xf242aa84fd0b69) (w 0xcd42a4839b140e 0xe0425d80570986 0x1d1c128892b0b4a 0x1ccc39b87410e8a)))))) (q (q (q (q (q (w 0x2bc44f873d0e56 0x2514334802f0cf2 0x2b61df89b70746 0x3dc0e580250001) (w 0x1efc3e080750a72 0xf8c17840df8f76 0x116c2d2895b0dd6 0x19240db81630706)) (q (w 0x109c11e81bd0c56 0x45e080f101f6 0xdd430780df0112 0x1405683a30cd2) (w 0x61a072c0030036 0x14ac29880d10462 0x3942b680b50b32 0x14056801716a2))) (q (q (w 0x1f92072c0030036 0x299a02ec7df00ba 0x3ec455862b0976 0x22400040f1847a) (w 0xdd430780f10207 0x94402e802f0cf2 0x15ca078c3a3128a 0x4035883d005a)) (q (w 0x2f040c2888f01a2 0x16940788147147e 0x37c128836f00ba 0x19a41ba860f121e) (w 0x1405683a3128a 0x15fc650402d8006 0xd841f585050c62 0x9441b7805d0b4a)))) (q (q (q (w 0xb449380b50186 0x2514057889f0c7e 0xc00280ad0746 0x2d32016c01b01ca) (w 0x7c42a2405d846e 0x1f9c17e819d0aae 0x15342a7838700ba 0x71c0e780010a92)) (q (w 0x9440448af70906 0x1ec43ef87db0eae 0xe8c4a283750c1e 0x17649383bf136e) (w 0x4341c083bd1329 0x227c31f85a506c2 0x19e41ba860f015e 0x269c06940ad805e))) (q (q (w 0x5c3da80870002 0xb600d802d000a 0xf8c44782ad0991 0x1ccc2ac8075016a) (w 0x2ac16840758006 0x15cc0ac811f0e12 0x18a459980010bbe 0x9441ba85bf008e)) (q (w 0x4cc15684270ace 0x1d142d2838107c6 0x11e057889f0e6e 0x2bdc00081c11379) (w 0xdd430784850112 0x1d40018567008e 0x11e00d8005005a 0xed420580ad06d1))))) (q (q (q (q (w 0x40d0823910ae 0xdd4307808915ee 0x249c011800500ea 0xb400d80470006) (w 0x1ed404381028047 0xdd430780230e76 0x8e00d80050006 0xb639980c50cf9)) (q (w 0x1322023c0050006 0x1d64878603047a 0x10dc2b784270425 0x311c18240878816) (w 0x10dc1cd856f066a 0x26dc1d189450816 0xd8c06a40ab877e 0x1d4000853b0156))) (q (q (w 0x1edc1d18669002e 0x2bc44f866d0a6e 0x11c2a180050766 0x9203ac7c10f62) (w 0x11bc4bf800101a2 0x1eec3e08075124e 0x2bc32880050f62 0x19f2012c0470a86)) (q (w 0x11c01280758112 0x961ba860f000a 0x41218ae310f1 0x1ccc1ba86010476) (w 0x1bc2023c0050006 0x249c1cf83c500de 0x148444682410f82 0xdd43078075004a)))) (q (q (q (w 0x8c00d8047000a 0x1ec45fc80d28037 0x237c3d54023802e 0x1ea433f87a5004b) (w 0x2b4c1dd88e5002e 0x11e00b801b0f3e 0x90428387911581 0x15fc388406f802e)) (q (w 0x18fc00b878506a6 0xd8c2bb4075815e 0x22f418a80750157 0x1d2c015851f0072) (w 0xae00b80030e62 0xac4bd8acb02e1 0x1e7c3a5802f0d32 0x1eb400b879b002e))) (q (q (w 0x5c00d804700de 0x2b4c01287a88057 0x9600b87a50f3e 0x2ae43c48a3f0ea1) (w 0x5c1dd879f0152 0x5c1d68b51004a 0x9600b80030e62 0x86c00f82550799)) (q (w 0x2ae425284a3060a 0x21c1cd833511ca 0x1d3c3d084370816 0xe8c4a28669075a) (w 0x1eac057889f0cda 0x172418c87a50f3e 0x7e3cd83bf136e 0x29201cc0170155)))))))) (q (q (q (q (q (w 0x102c00f88e51572 0x1e6c3cf88cb0072 0x9400b83ad000a 0xac00187310f2e) (w 0x10d200fc0170036 0x1c4409a81831572 0x1eb400b87ab0756 0x1cc43cf8797003e)) (q (w 0x6e00b801b0006 0x15341c18bab01dd 0x11ea00fc3a3128a 0x145a012c43903ba) (w 0x11ec24a858909c2 0xfc41e2402b8872 0x15b401585988073 0x2bda015c017004a))) (q (q (w 0xdd430780890122 0x1f0425d853a808f 0x5c02387bf0f76 0xca023c3a30cd2) (w 0x217c380403393ca 0x2f7c000406f904a 0x21e12881f680eb 0xc01786990031)) (q (w 0x96c03188488123 0x1f043d884bb0aa2 0x18e3df87c30f76 0x13ba022cbc10089) (w 0x10fc49a83d90b2e 0x26341c1895305aa 0xa40e58c1d1042 0x94457b80450002)))) (q (q (q (w 0x183c4bd801700c6 0x2514017869906ea 0x129a022c0910746 0x1eec3e087b10976) (w 0x25a406740a58f7e 0x6c408989e906fa 0xb3437f8b0f04ae 0x2941288af70396)) (q (w 0x2c3a68b790002 0x5c02289270ada 0xe8c33483750c1e 0x2c3404740458122) (w 0x2a65e08527161e 0x11fc2ba830306f9 0x101c447847b0ece 0x259c56f40ab81ee))) (q (q (w 0x2b639987411256 0x250407f840d0549 0xd9423e847f0d8a 0x1cdc25d846306b2) (w 0x1d143a087470e86 0x253432e40b5802e 0x3e40b186610c56 0x11c0008bc1161a)) (q (w 0x2c3c08783a30cd2 0x3161b285108187 0x95c05580c3124d 0x1982067c003016a) (w 0x444558163018a 0x8e407d823d0976 0x944000836f1782 0x1a644878063008e))))) (q (q (q (q (w 0x2d41d18945005e 0x124c25e40478006 0x15242a684a3062e 0xdbc0e789fb0632) (w 0x94457b842b0906 0x25141ba860f002e 0x19a416083bf136e 0x1944170806f0746)) (q (w 0xcc0408063815e 0xbc34c8047124e 0x5943514047819e 0x207c40d88211272) (w 0xc05a8047103a 0x42420b82f0808f 0x101c447813b0222 0x1743f0406f8156))) (q (q (w 0x4571845e80bb 0xc3a082430476 0x25c19d86f48103 0xdd4259860f124e) (w 0x401488cf08be 0x25e121849f0476 0x24c11281a50599 0x233c37f84b3124e)) (q (w 0x1eec0148017093e 0x90c36d8071100e 0x25c1ba86010fbe 0x2b2038c23b0002) (w 0x25e00183a3128a 0x1ac10f816f030d 0x41218093096a 0xdd430786010476)))) (q (q (q (w 0x1b9a049c017012e 0x941d08927059a 0xc012c73304a2 0xb5431a837c812f) (w 0x2ae2b380ff087e 0x109c21d869f0e11 0xb34373825703fa 0xe0c4a980ab124e)) (q (w 0xc399825109ae 0x1d1c04b874912ce 0xf8c1e240978006 0x95c02889270dce) (w 0x1d242ed86c501fe 0x1d1c3a2873702be 0x1f02055c0030e86 0x3cc05d40ad83be))) (w 0x6c4047802906b2 0x3163df8b0f0152 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(1,1523743),(2,15705309290),(4,12081004679),(5,129206978863243),(6,1761313),(7,12081004691),(8,657604719695413264),(9,304919421966859135353826687503736196522039),(11,183),(12,13873086582492511846430),(13,15033909280),(14,193140409412957761349448032266),(15,693613173064220714),(16,12012937238),(17,1035930176057884719),(18,76473229073752120132821022),(19,65289816381322892860866696),(20,102266259726495),(21,139103993381089),(22,72846266971811713460396062),(23,413),(25,8855473100955107655738),(26,3724368744994027469421888431548274521252380678),(27,842272097907892239),(28,66526292402201),(30,355810211233259546),(31,76473229100794610497355831),(32,16107331696),(34,76171182131349389961543735),(35,76171182126845790334173239),(36,265742617738952715),(37,846823530906892690560918880343),(38,138554572505116),(39,1417262),(40,15101264017),(42,102815948431406),(43,544997683828957216),(44,139102986526891),(45,1013393482733314071),(46,594281949503896134250203299895),(47,100949475365900790123454481),(48,129207381516427),(49,343044507442832874540489758830401170137143),(51,5801338654073886930349219314401311),(54,5111558441212932919472883245514782),(55,1080987620056752281),(56,72846451637447673102196791),(58,1058470170803388462),(59,3800385095994014294027),(61,6714858063050825785370),(63,1058472370632048686),(64,1085493966517026871),(66,139104396075194),(67,13651730146203649138743),(68,11437697456868505870383),(69,166029410197518),(70,45944568243219653464956961),(71,76171182144862932320731270),(72,1135039062929260702),(73,9298244509318107316279),(74,14362001441),(75,72544220187047615435882551),(76,14362787926),(77,9297870661063897899023),(78,1012721392360838498943123038222),(81,76167971987977119220359197),(82,886437612163849145847988543535),(83,1085454382085111841),(84,9298240006264544551065),(85,8855491121400931139639),(86,6862873390947664085047),(87,428),(90,76171182126845790333943838),(91,56628540203050),(92,1823976541990764550),(93,61151262720244239175849233343777996879),(94,126034796605192810220724249),(95,119311374540934),(96,10183021592041931055122),(97,594281949503770018616827371575),(98,275400804156239292471085398113164595380664873360416826),(99,16510705710),(101,12987070831176561827872),(102,391843406298734606),(108,716104780036300815),(113,1135030265762496570),(117,16980295867),(118,1080990369440022686),(119,58830449360938),(122,1053945129088696492),(124,8855225372735810961432),(126,309521583959936520310848413773),(127,1013428124262735902),(128,100949475365906288218857486),(130,344402311244061794262844780072297784623110),(139,767597181227887846476153839671),(141,1010265462141227400649450840096),(142,16040910894),(144,1139477232688037913),(145,120959836577949),(147,12214255649),(151,87421711753363),(152,123707273224246),(156,13356582206393438527530),(157,123709823836305),(167,102816552427690),(168,941318849084227671),(175,2072801),(177,80273610948686),(178,15100797085),(187,1288047087694594070),(188,1288047087694594062),(190,10551893420373029634070),(192,139098758267020),(204,10133921847),(214,5801363425570976648366610004041754),(215,124804368777350),(216,123709018439833),(221,1080966171660525626),(233,206716307144808),(234,1080992560946405475),(235,8781690606818346393735),(236,202317723697232),(237,1080950778497736734),(242,1135009368799641658),(243,139100771524753),(247,118210050646062),(249,17531121683048928624328710),(260,7895990177304360976528),(261,128657893621806),(266,32439284351002),(272,481918149437308975),(279,963870386419859479),(292,1711436585663037500),(295,711654513233231905),(297,6862891436133170233377),(299,15100747921),(300,47832715681817),(302,1841990940500246534),(303,100067639189650),(305,1585320401323098192),(307,123703447724125),(310,1085490666103078945),(312,990894734573805722),(337,3691397142),(343,1187886),(357,9335137991967364071457),(358,47832447205401),(359,15101296794),(363,132506252378321),(380,123709622419609),(381,132506252443863),(382,109417084915129649931599914),(387,9076879079033056018598),(392,16108036321),(399,139103993249997),(400,1040455773166362759),(419,139103053217825),(423,12987052816778589241376),(425,1504246261309063182),(430,8121122904),(439,111834936554358917139660850),(441,79172890517519),(442,432),(447,8264979098125117898785),(448,12987016787981905813536),(463,1008923976758140986),(465,420),(466,1053959970884829322),(479,416),(481,424),(486,1751918947952836614),(487,563013732679901276),(499,12081029255),(502,12618009843414642122777),(503,132506252443801),(507,17594266632214),(513,1085491220020134100),(520,58830784872486),(521,103371643899066700337438802),(522,15101305032),(527,68727597793372),(538,8389599320),(542,32989308665882),(550,94568604442654),(553,8486186900221437157409),(559,56628540203022),(567,3948067150369521066031),(568,32989308706842),(570,12550660142),(572,309521583996843522005055995938),(578,1917155),(587,11543978119),(588,8892389116998886039767),(589,8121024600),(591,16175079577),(598,8855139800491848597592),(599,1466539),(603,463919145969901590),(608,139103321899062),(609,13208413748962376736809),(612,837756952268292154),(615,563012083009773610),(618,17044175241230),(619,7785300018),(625,6715263409007521685530),(629,111230473644551594700505185),(634,4612194957624229470234),(641,15053106169082507141192),(645,1085496717980688557),(647,1085454928551829559),(649,544988887064903712),(651,120960843432138),(652,8855504637148823773366),(653,76171219038350535756062928),(664,3959873558),(665,59380809392170),(666,1053968763890286634),(668,13208413754460539248678),(672,72542264354737061815091254),(681,67133518578305132504567109716080394274),(687,15052993577442286829597),(688,119309226704950),(692,15705006227),(697,481917599413035034),(701,139104194715835),(706,76170591488721168286089246),(713,544999334170386520),(714,10551785325185745502233),(717,391843406298734618),(720,1085496718249345206),(723,788223953704804407),(724,10671595662),(734,3514655),(740,1053968768856514614),(749,563012083009576977),(754,16175128791),(756,711652309847171095),(766,9298244509318174744777),(768,3547439),(775,3547447),(781,14020088509751603503133),(789,1035908187906162790),(799,3514703),(808,3514711),(816,1053922586415644778),(820,3449191),(821,3481959),(822,12987052816778052313120),(825,3481963),(829,12987070831177165439005),(830,1974318),(831,15772475607),(832,1058442130840871051),(843,10551929453568162258970),(847,563016480049291293),(857,508960090381549647),(859,544988887400505424),(906,9298240006267967332527),(918,1080987619922960528),(919,120960642089162),(934,129207717511373),(944,1139544862318485724),(949,129204025663563),(954,128650914357347),(962,563003285104230429),(969,9335106467319258972364),(974,76169041795550604689850397),(1053,10551749296938616569873),(1058,3481903),(1064,123709823099001),(1067,131956428898385),(1069,1062978719843836079),(1070,12322933991431280402446),(1077,3547423),(1078,108207716328610264363876382),(1081,1139531664219070610),(1083,14020088512500718198876),(1087,132506252288153),(1089,1139543212648366288),(1100,76168193357941247314985006),(1103,3514721),(1110,1008886590141939808),(1111,837749804301860922),(1112,594245071879327059109264850984),(1116,16510754991),(1128,1693422187488927769),(1133,12550815901),(1158,1008893184392421391),(1160,1080950779504091151),(1170,13208413754460270542886),(1171,1753174),(1179,1013396787845799966),(1181,12550840474),(1184,1013431425616298014),(1186,3449203),(1187,128656954572938),(1188,14020088512495348850715),(1190,108203325476540737525571663),(1198,131951059804241),(1200,116009148244110),(1203,138549069258782),(1204,10671595655),(1207,139101778206877),(1208,1053960520640651402),(1213,1884387),(1216,4612194978516896579613),(1221,16912392270),(1222,1666400589724663858),(1226,170428262178838),(1231,1360143716006092814),(1243,3416427),(1244,10671595670),(1266,963872585039945786),(1267,106394770366050197517901856),(1300,130307229155533),(1301,13208413754460270772294),(1312,10551893412126692425745),(1318,96217939026059),(1327,102816552485034),(1341,15906521293),(1346,71939757254709658328088714),(1354,10551929453568162258958),(1360,1139542662825017516),(1366,10671497355),(1373,100063947694134),(1378,12550750365),(1384,12550750355),(1388,711647911263723535),(1389,711654512695975969),(1392,134702389682322),(1393,86871082655759),(1396,238047421874190),(1401,102816082509963),(1403,170428262178854),(1410,12322934001327489499150),(1414,96217938993287),(1415,10671562899),(1417,842269349062525062),(1420,16980476084),(1428,12550840490),(1446,1139544862251368620),(1448,15704776851),(1458,132501754593296),(1465,123159664853081),(1469,131955691233424),(1473,132503232036894),(1481,87421443252359),(1482,16980467885),(1487,9298167905236373741599),(1492,15503646895),(1504,11745353867),(1510,15235186860),(1512,1135039055613829232),(1516,12550848682),(1517,139104328958124),(1521,9298240007917839073450),(1531,12081004622),(1541,47153494062834282639663137),(1542,702645114417979425),(1596,13208350699117684908079),(1602,1139544862251368629),(1624,1135039063197065294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2513404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x314056c9e50159 0x2c3a689270f62 0xbc33c80af0c7e 0x3cc01d8026818b) (w 0x23c5bd837d12d2 0x2c3c12b82f90362 0x109c08f82ce804f 0x1c0c383869f09ea)) (q (w 0x1c1201dc251059a 0x314128803b059a 0x9c0b2804d124e 0x19fc0af874d0016) (w 0x2b449340278a4a 0x23e2d380288077 0x2056c1ff0001 0x8cc00040c5846a))) (q (q (w 0x34e1158000819f 0x206ac22d0001 0x87412240df8452 0x3c6340800081cb) (w 0x207bc21d1509 0xf9c00040fb95e6 0x41e58680008207 0x2084c8b90001)) (q (w 0x216c000410b8642 0x4465d48000821b 0x2089ca4d0001 0x87410441158e2a) (w 0x3d610e80f4824b 0x2094cb130001 0x874014412b83ae 0x3e607c80008053)))) (q (q (q (w 0x2096cbc10001 0x3404a40018152 0x31c0e5886c812b 0x5c2b683a30cd2) (w 0x6c0018741001a 0x141c165858e8153 0x3a401a41338036 0x1dc31f80a1070a)) (q (w 0x2bc07e84d7096e 0x9444b381090e6e 0x1cac39980170ada 0xfac26987410e7a) (w 0xc3a4852d0e8e 0xc39d80a90266 0xd600d800d012a 0x3b4001802d0e85))) (q (q (w 0x5c03f402d806a 0x29201ac01b001a 0xe8c307866915ee 0x72c00d809506ea) (w 0x2e4c3154035806a 0x1bfa03bcaad161e 0x2963dd809504b2 0x26e4222811902cd)) (q (w 0x1b6c0cd8721026a 0xd43fe80a500ee 0x18aa03bc02d0036 0x25a40c184210162) (w 0x10c40308721026a 0x1f7c1f586b3084e 0x1ff440f881d1042 0xb400d8095006a))))) (q (q (q (q (w 0x5c2d0403580ee 0xd601a801b001a 0x61c37880f30991 0xb8403583ed030a) (w 0x1ed43df87b10202 0xd1c241808680c3 0x3406180a50066 0xce04a83a3128a)) (q (w 0xca030c0610f75 0xb401a80050cfa 0x18c22940338036 0x34030805d0186) (w 0x2bc328863f0416 0xb401a8033055e 0xce33e801b012a 0x17660681071815))) (q (q (w 0x18602e81350749 0x183c23780890f75 0x6c04a802306ea 0xd40028033005a) (w 0x17a4027844c8047 0x1ccc12880950546 0x22ba016c01b0006 0x94c083812f0226)) (q (w 0x602019c7b506fe 0x2c3c02e4035826a 0xc7c0348035181a 0xd6157804f001a) (w 0x60c21080b10119 0x98c09a8969084e 0x442b8b73181a 0xd4078800d0cfa)))) (q (q (q (w 0x704078802f0cae 0xcc1ba860f15ee 0x600d802d055e 0x1be40838b0f1159) (w 0x7040788001059a 0x2541ba860f15ee 0xb4157803304a2 0x2d4403040018036)) (q (w 0xb4157812d001a 0x600d80010416 0x2e54166844d0dcd 0x1ccc128801b012a) (w 0xfac21a402d8006 0x1d1c0168749012a 0xb6001873b0036 0xce0ad81550879))) (q (q (w 0x4e401ac4350e91 0x1d1c1df89b703da 0x8840a98709023e 0xfac00282510ae6) (w 0x1ccc04a873b0e8e 0x6c001802d0002 0x2ec07988ae805b 0x1ec40dd87bf161e)) (q (w 0xbc33c800b0076 0x3da027c0af0c7e 0x50c08281af0832 0x61c0c18083023e) (w 0x134c24e899501a2 0x2bdc0e481a10016 0xa4292803f009e 0x2141ba860f001a)))))) (q (q (q (q (q (w 0x6c01680950046 0x2e5404280e50002 0x34071403f8002 0x60a027c03f0036) (w 0x12b202ec1350332 0x2f342a6828f0772 0x251411f8be30902 0x1adc37040618746)) (q (w 0xcc4ca806112ba 0x183c128804d0336 0x125a019c09506ea 0x30345878c0b0482) (w 0x2c02e80330486 0x2012014c029001a 0x13c01488030026 0x134c000849d012a))) (q (q (w 0xb4011800b0a4a 0x2e01f801b001a 0x122009cb93115d 0x3840c180b9023e) (w 0x14c457402381a2 0xa64b785a912d2 0xa41298aad0025 0x1f0401d81e5161e)) (q (w 0x183c044839f0f6a 0x14016800d06ea 0x600d80010016 0x5c00081270035) (w 0x2005c0ab0003 0x940004013812e 0x204048401b8006 0x1ce42b38116804b)))) (q (q (q (w 0xe0c24f86e7059a 0x940098251131a 0xdd41d1860f128a 0x43a3801b0e92) (w 0x2009c0030e66 0x114000401b8056 0x4c00080710036 0x1bec2a987048037)) (q (w 0x70c10680db0046 0x11c410a85310392 0x47c1288af70116 0x49401d809901b2) (w 0x5c24f867f0cfa 0x1804121849d09a6 0xe8c4a283750c1e 0x4c00d8001004e))) (q (q (w 0x6e0af80008027 0x40098093008d 0x99c20f40238036 0x1f043df84f9004b) (w 0x4c00d87c30f7a 0x176c0b140278002 0x31444c86610022 0x4b408e80f90256)) (q (w 0x26341db84348023 0x208c41386dd10ba 0x22406c87e1104a 0x1bc12b80990022) (w 0x18fc00b810f161e 0x9441d18945015e 0xdd43078af70382 0x2fc181847e8023))))) (q (q (q (q (w 0xc1c258856705de 0xa608e812b0622 0xe5c0e980bd08f1 0x134380869f004a) (w 0x1a641df801102ca 0x263441181a1005e 0x15441d1894504a2 0xa40448825104e)) (q (w 0x183c2428af70382 0x2c00d808f06ea 0x9c00080130046 0x4624f80008017) (w 0x4420a82fb0075 0x2c011801b0bfa 0x1d22008c0010026 0x17f420a874710a2))) (q (q (w 0x209421a8826804b 0x9423d850f07c6 0x2c2fe8003082a 0x8c009801b0002) (w 0x5c26040038022 0x109c38887970f3a 0xc098856108f6 0x5c3d58001002e)) (q (w 0x109c0a840018006 0x153c25c87611106 0xd41f5835d0936 0x75440e400387d6) (w 0x4627f88b08017 0x2f62009c2930001 0x21ca00dc001015a 0xaac15380b30832)))) (q (q (q (w 0x5c00d40238002 0x8e01180748037 0x96000805517b5 0xa9c5688ae11699) (w 0x960008025029e 0xe041a6809d0abd 0x9600d8024804f 0x137421383150245)) (q (w 0x207c41084f9083e 0x91c1b7801f0906 0xf0c339813f11b6 0x7e00083a3128a) (w 0xa640f84cf1059 0x1eb43a48779004d 0xbf40778a2b0922 0x195c2418533099e))) (q (q (w 0x19ac1ba886b005e 0x9e02b83c30ce6 0xae41089810fbd 0xd2404e4027804e) (w 0x2c08d878501de 0x203c3f187451056 0x195c01387a90ee2 0x9e1ba886b005e)) (q (w 0x2b6a014c0291051 0xa4013802d855e 0x14105801f009a 0x2b14000401f83c6) (w 0x19e425d84ea804f 0x42014c02b005e 0x130c125861b07e6 0x2f44065866d0cf6))))))) (q (q (q (q (q (q (w 0x2074415800b06de 0x195c01487a90fc6 0xf0c335802f0d52 0xb44f383a3128a) (w 0x141058027009a 0x9400f802f0cae 0xaac00040058036 0x4626787488017)) (q (w 0x200dc1fb0001 0x52c000401f815a 0xa609f8000804b 0x2015c1490001) (w 0xaa4000402d854e 0xee02a80008067 0x7ca01fc0fb0001 0x24ec00040138026))) (q (q (w 0x11e5948000808b 0x2024c1230001 0x297c000404f97b2 0x156086800080a7) (w 0x202ec5690001 0x142c00040618a32 0x1a608a800080c7 0x2035c8db0001)) (q (w 0xdc000406f81d6 0x1c607a8000806f 0x203bc1290001 0x79c000408184e2) (w 0x2160f780008107 0x2043c4750001 0x17242a640018af6 0x22606e809f0142)))) (q (q (q (w 0x1633e80170009 0x17243d68abb0a8d 0x2363ba881e8117 0x23e3d284cf0f59) (w 0x1662048ccb10a69 0x2c1d28961019e 0x31c096802b128e 0x14042c0850ada)) (q (w 0x25c403b4005802e 0x24e01f800b003e 0x10e43c98a290b1d 0xdcc4a686dc812f) (w 0x14454a806700be 0x2bc31f85bd016a 0x10404883c30cd6 0xf8c04b808b0212))) (q (q (w 0xe3432889450826 0x251c05783a30706 0xfc0f1801f00ee 0x14049856d0132) (w 0x16421140418016 0x16c01040598872 0x2d4004828f0066 0x164045803b000a)) (q (w 0xe8c4a28383000a 0xfc005801f128e 0x37c01840098082 0x105428d831301a6) (w 0xf4c00482d70806 0x1642cb83d70796 0x7c1d289470716 0x104003800b007e))))) (q (q (q (q (w 0x3542cc4007800a 0x1e00580070013 0x463a080110e85 0x1ea2018c28f0205) (w 0x1d1201fc7a7011e 0xd7404640118022 0x28a41c183e30a8e 0x163c2a7806114f6)) (q (w 0xe8c4a28439169a 0x1b7426786da8083 0x16c12b809b0dbe 0x16f40bc83f71482) (w 0xfc0488011015e 0x1433e80118082 0x1c01d81e3023e 0x25ec011403b803e))) (q (q (w 0x15b424c84768047 0x1a4084853d0a7e 0x1d402a84190046 0xb2011c97b000a) (w 0x94002843910e6 0x1eb2016c0070076 0xfe3d587a70a82 0x5840ae85950181)) (q (w 0x1734106820f007e 0x68c02183cd0026 0x14c0dc82650022 0x5e41fb8089002a) (w 0xbc2eb811f000a 0xe8c4a280af0b7a 0xb4026803b0046 0x1405a80070052)))) (q (q (q (w 0x1c01d8023005a 0x95c11740078cfa 0x4604c84e307ee 0x4e003800d00fd) (w 0x342b680090015 0x109c0254009800e 0x134157824f0146 0x25405786510052)) (q (w 0x1bc009867d016a 0x240028007001a 0xabc018824e800b 0x1e012802900ee) (w 0x1600b80850009 0x2600584af0065 0x4e3a3859b0f55 0x2bc2de80110359))) (q (q (w 0x14439640118132 0xc5428b841d0e5e 0x21dc26e820b084e 0x43a484f91302) (w 0x1d143a187370e12 0x42c04c80130022 0x474014802500ee 0x12140f1811f000a)) (q (w 0xf0c339802f0d52 0x24003801f0012 0x14088804f0cfa 0x97c0194005810e) (w 0x1c00d800e800f 0x1e005800700ba 0x3e58c82171541 0x1a008c07d17ed)))))) (q (q (q (q (q (w 0x9cc6424007808a 0x72009c1b900e2 0x2114111401585ee 0x34037401b8786) (w 0x8e01e87de803f 0x1c08f80050e82 0x2dc0f18046804b 0x1cc2012c025000a)) (q (w 0x14012802d80f6 0x42012c007023e 0x5e44bd802500c6 0x47c00280af0b7a) (w 0x460128b83000e 0x164c49282f50039 0x24444c587e50eae 0xf0c33587df0396))) (q (q (w 0x5e403983f7007a 0x47c00880af0b7a 0xf43cd8005000e 0x640028007023e) (w 0x46008802f0d32 0x20ec36980830de9 0x2bc1fb85bd01ae 0x1c08f8005007a)) (q (w 0x3fc39d40198022 0x740908746803b 0x267c57180830dce 0x643a083c3108a) (w 0x46008806f000a 0x14398811f00f5 0x460088019800e 0x8e08f80230009)))) (q (q (q (w 0x1d5c63c80150821 0x19ac01181cb0fc2 0x1cc1fb803d0786 0x4405785bd02f2) (w 0x560028007023e 0x1d140e585390e8d 0x441e1866b0e86 0x4600280150e82)) (q (w 0x1422f824315b1 0x543a087370022 0x14003811f005a 0x462908000800f) (w 0x14009800f00a5 0x3c0088006801f 0x3c2928000801f 0x76c1a74001800e))) (q (q (w 0x460668098801f 0x4e0ec81e30ed5 0x19fc008401586a6 0x91c0354011800e) (w 0x1cec0ed806d0b0a 0xd9400a40238e6e 0x563a286c515d2 0x9649b88d10dcd)) (q (w 0x8c33f8739002a 0x18fc33c86990e8e 0x1cdc1ba80af005e 0x127400280110e92) (w 0x5600384d30002 0x2502001c0030e75 0xc016c3ef10fe 0x19fc39c80390dce))))) (q (q (q (q (w 0x1c00a80110e8e 0x47c01080328007 0x39c05785bd02ee 0x46003867f0132) (w 0x26200ac24315c5 0x8c2308025003a 0x2b8c269849d0e8e 0x1d24002802f0d32)) (q (w 0x1cea010c0070002 0x90c0104023804a 0x140018ae30022 0x2c0f1801a8007) (w 0x95c370400b800a 0x5e408f800a8023 0x1c5a005c0af0b7a 0x109c08f81590102))) (q (q (w 0x243402b85028043 0xfdc06e825d0276 0x1e40398ae30042 0x9243ab87db1222) (w 0x109c01786a91316 0x1f9c3f28cb1083e 0xc000800b00fa 0x32401b4021800a)) (q (w 0x1c5c0b4816700ca 0x1a5c37a811f02b2 0x109c01080990072 0x262c3f2841f0492) (w 0x2b8c03e87e71962 0x2bc2de80010016 0xc002802f0d52 0x2a542f280988017)))) (q (q (q (w 0x2c00a80af0b7a 0x1b12005c005000e 0x12200ac7450bb6 0x76c5828585062a) (w 0x2bc31f801d08c2 0x1d2439b80150e8a 0x3c01140218e86 0xf3c21380210e72)) (q (w 0x1d1400a89670e8e 0xbc34c80af113e 0x43a480030e86 0x2d92001c00b0e6e) (w 0x127c39d851306c6 0x179439c80390dce 0x1cdc00380030e8e 0xa404040038016))) (q (q (w 0x76c1c08585084e 0x1e3a2873708c2 0x7439c80250e8d 0x2bc44f80070e76) (w 0x43a4802f0d32 0x14005800315c6 0x140018ae30486 0x7c000c0170032)) (q (w 0x1ac25780268007 0x1f644a4817c800f 0x2e7c026818f1006 0x49c073801f000e) (w 0xbc35480af0b7a 0x2e0028001012a 0x3e38382570dc5 0x1bd2008c0110e09)))))))) (q (q (q (w 0x13540be8ae304ae 0x63400780111292 0xc003804d0316 0xbc2de86a90016) (w 0x25409380e7015e 0x29a001c0050002 0x4003826d093e 0xd2001c0170006)) (q (w 0x1d1c1f5800d00de 0x1d0a003c73b012a 0xd9400d83530026 0x18fc39b8ae3002a) (w 0x1d140178679015e 0xbc34c80250d8a 0x340378749012a 0x1d1c0028001000e))) (q (q (w 0xb400340058006 0x1600280010006 0x1d1c00280390dcd 0x2540018017024e) (w 0xac00440018002 0x2 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  intro h31 h55 h57 h59 h61 h80 h94 h95 h96 h97 h103 h109 h111 h124 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u92 := (R (R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u84 := (R u92 (R u88 (R u82 Z1007 82) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s2513404 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4137,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1065,Z2250,Z3543⟩,⟨Z328,(R (R Z1367 u31 31) u59 59),Z2488,Z3830⟩,⟨Z554,(R u34 Z1814 34),Z2767,Z3935⟩,⟨(R (R Z772 u80 80) u111 111),(R Z2062 u103 103),(R Z3198 u61 61),Z4020⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4157,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R (R Z1151 u24 24) u31 31) u55 55),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3620⟩,⟨(R u1 Z421 1),(R (R Z1471 u31 31) u61 61),Z2598,Z3862⟩,⟨Z619,(R u109 Z1887 109),(R u127 Z2837 127),Z3955⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2137 34),(R u63 Z3269 63),Z4042⟩⟩,⟨⟨(R u1 Z195 1),(R u96 (R u88 Z1223 88) 96),(R u109 Z2363 109),Z3688⟩,⟨(R Z483 u2 2),(R u34 (R u1 Z1668 1) 34),Z2655,Z3895⟩,⟨Z656,(R u98 Z1944 98),(R u88 Z2904 88),Z3975⟩,⟨Z917,Z2185,Z3341,(R Z4063 u124 124)⟩⟩,⟨⟨Z275,(R Z1286 u121 121),Z2435,Z3765⟩,⟨Z528,Z1763,Z2729,(R Z3916 u124 124)⟩,⟨Z695,Z2019,(R (R Z3012 u121 121) u124 124),Z4000⟩,⟨(R u18 Z974 18),(R Z2222 u111 111),Z3465,(R Z4109 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4142,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1075,Z2258,Z3575⟩,⟨Z343,(R Z1393 u95 95),(R (R Z2539 u97 97) u121 121),Z3835⟩,⟨Z558,(R u98 Z1829 98),Z2782,Z3940⟩,⟨(R (R Z776 u95 95) u111 111),(R Z2086 u45 45),(R (R Z3224 u125 125) u128 128),Z4026⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4163 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u88 Z1156 88),Z2341,Z3637⟩,⟨(R u65 Z437 65),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3873⟩,⟨Z626,(R u34 Z1906 34),(R u127 Z2850 127),Z3960⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2154 98),Z3318,Z4046⟩⟩,⟨⟨(R u1 Z212 1),Z1236,Z2368,Z3704⟩,⟨Z497,(R u34 (R Z1729 u2 2) 34),Z2670,Z3899⟩,⟨(R u109 Z660 109),Z1962,(R (R (R u57 Z2934 57) u59 59) u61 61),Z3980⟩,⟨Z934,(R Z2196 u59 59),Z3397,Z4085⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1297 18),Z2453,Z3787⟩,⟨Z532,Z1780,Z2736,Z3920⟩,⟨(R (R Z721 u80 80) u94 94),Z2027,(R u127 Z3062 127),Z4005⟩,⟨Z1032,Z2228,Z3493,Z4115⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4146,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1083 18),(R Z2273 u124 124),Z3589⟩,⟨Z386,(R (R u92 (R Z1444 u84 84) 92) u124 124),(R u34 (R u18 Z2560 18) 34),Z3841⟩,⟨Z572,(R u98 Z1839 98),Z2789,Z3944⟩,⟨Z782,(R (R Z2114 u97 97) u121 121),(R (R Z3229 u94 94) u128 128),Z4030⟩⟩,⟨⟨Z139,(R u88 Z1165 88),Z2345,Z3651⟩,⟨(R u65 Z447 65),Z1507,Z2643,Z3879⟩,⟨Z646,(R u34 Z1917 34),(R Z2880 u55 55),Z3964⟩,⟨(R u18 Z891 18),(R u98 Z2161 98),Z3325,(R Z4053 u103 103)⟩⟩,⟨⟨(R u65 Z232 65),(R u57 Z1248 57),Z2374,Z3722⟩,⟨Z512,(R u98 Z1739 98),(R (R Z2699 u84 84) u124 124),Z3904⟩,⟨Z671,Z1980,(R u57 Z2966 57),Z3984⟩,⟨Z941,Z2206,Z3422,Z4095⟩⟩,⟨⟨Z310,(R u82 Z1322 82),Z2460,Z3803⟩,⟨Z542,(R (R Z1795 u97 97) u103 103),(R Z2750 u125 125),Z3924⟩,⟨Z729,Z2051,(R Z3092 u59 59),Z4009⟩,⟨Z1043,Z2233,Z3500,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4152,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u88 (R u82 Z1114 82) 88),(R u109 Z2311 109),Z3595⟩,⟨(R u1 Z408 1),Z1455,(R u98 (R u82 Z2586 82) 98),Z3858⟩,⟨(R u92 Z594 92),Z1868,Z2802,Z3950⟩,⟨Z790,(R u34 Z2125 34),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128),Z4036⟩⟩,⟨⟨(R Z164 u2 2),(R u96 (R u88 Z1216 88) 96),(R u109 Z2358 109),Z3680⟩,⟨Z455,Z1519,Z2647,Z3883⟩,⟨(R u109 Z651 109),(R u98 Z1936 98),Z2888,Z3970⟩,⟨(R u82 Z910 82),Z2174,Z3333,Z4058⟩⟩,⟨⟨(R u65 Z239 65),Z1267,(R u63 Z2392 63),Z3760⟩,⟨Z519,Z1746,(R (R Z2721 u55 55) u61 61),Z3911⟩,⟨Z681,Z2011,Z2977,(R Z3994 u103 103)⟩,⟨Z963,(R Z2217 u111 111),Z3456,(R Z4105 u103 103)⟩⟩,⟨⟨Z317,Z1341,(R (R Z2483 u80 80) u111 111),Z3826⟩,⟨Z547,(R u34 Z1810 34),Z2755,Z3931⟩,⟨(R Z748 u31 31),Z2057,Z3177,Z4015⟩,⟨Z1057,Z2240,Z3538,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4139 u124 124),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1069,Z2253,Z3564⟩,⟨Z331,(R u92 Z1369 92),(R u57 Z2499 57),Z3831⟩,⟨Z555,(R u98 Z1826 98),Z2768,Z3936⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2064,(R Z3199 u61 61),(R Z4022 u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4158,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R Z1153 u24 24) u31 31) u55 55),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3632⟩,⟨(R u1 Z423 1),(R (R Z1473 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3864⟩,⟨Z620,(R u109 Z1898 109),(R u127 Z2841 127),Z3956⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2145 98),(R u63 Z3270 63),Z4043⟩⟩,⟨⟨(R u1 Z206 1),(R u96 (R u88 Z1228 88) 96),(R u109 Z2364 109),Z3691⟩,⟨(R Z484 u2 2),(R u34 (R u1 Z1669 1) 34),Z2656,Z3896⟩,⟨(R u109 Z657 109),(R u98 Z1948 98),(R Z2906 u128 128),Z3976⟩,⟨Z922,(R Z2191 u59 59),Z3353,Z4064⟩⟩,⟨⟨Z281,(R Z1287 u121 121),Z2446,Z3773⟩,⟨Z529,Z1764,Z2730,Z3917⟩,⟨Z704,Z2020,(R (R Z3013 u121 121) u124 124),Z4002⟩,⟨Z1023,Z2223,Z3467,(R Z4110 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4143,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1076,Z2262,Z3577⟩,⟨(R Z349 u103 103),(R u96 (R u92 Z1421 92) 96),Z2541,Z3837⟩,⟨Z559,(R u98 Z1836 98),Z2783,Z3941⟩,⟨Z778,(R u109 Z2091 109),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4027⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4164,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u88 Z1158 88),Z2342,Z3639⟩,⟨(R u65 Z440 65),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2639,Z3874⟩,⟨Z630,(R u34 Z1910 34),(R Z2855 u103 103),Z3961⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2157 98),Z3319,(R Z4048 u124 124)⟩⟩,⟨⟨(R u65 Z221 65),(R u57 Z1239 57),Z2369,Z3706⟩,⟨Z498,(R u98 Z1735 98),Z2673,Z3900⟩,⟨(R u109 Z663 109),Z1969,(R (R (R u57 Z2935 57) u59 59) u61 61),Z3981⟩,⟨Z935,Z2199,Z3399,Z4088⟩⟩,⟨⟨Z300,(R u18 Z1306 18),Z2456,Z3789⟩,⟨Z534,Z1781,Z2745,Z3921⟩,⟨(R (R Z723 u80 80) u94 94),Z2028,(R u127 Z3063 127),Z4006⟩,⟨Z1037,Z2229,Z3495,Z4116⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4149 u124 124),Z88,Z88⟩,(R u18 Z1094 18),(R Z2275 u124 124),Z3591⟩,⟨(R u88 Z389 88),Z1447,(R u34 (R u18 Z2561 18) 34),Z3842⟩,⟨Z574,(R u98 Z1841 98),Z2793,Z3945⟩,⟨Z784,Z2117,(R u63 Z3235 63),(R Z4032 u124 124)⟩⟩,⟨⟨Z146,Z1171,(R Z2354 u45 45),Z3661⟩,⟨(R u65 Z449 65),Z1508,Z2644,Z3880⟩,⟨Z647,(R u34 Z1918 34),(R (R Z2881 u24 24) u55 55),Z3965⟩,⟨(R u18 (R Z900 u2 2) 18),Z2170,Z3327,Z4054⟩⟩,⟨⟨(R u65 Z233 65),(R u57 Z1251 57),Z2375,Z3749⟩,⟨Z513,(R u98 Z1740 98),Z2700,(R Z3906 u103 103)⟩,⟨Z674,(R Z1982 u55 55),(R u57 Z2968 57),Z3985⟩,⟨Z960,Z2210,Z3424,(R Z4099 u124 124)⟩⟩,⟨⟨Z314,(R u82 Z1323 82),Z2461,Z3806⟩,⟨Z543,Z1799,(R Z2751 u125 125),Z3926⟩,⟨Z735,Z2052,(R (R Z3093 u28 28) u59 59),Z4010⟩,⟨Z1044,Z2235,Z3524,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4153,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u88 (R u82 Z1115 82) 88),(R u109 Z2320 109),Z3596⟩,⟨(R u1 Z411 1),Z1464,(R u98 (R u82 Z2587 82) 98),Z3859⟩,⟨(R u92 Z607 92),(R Z1874 u45 45),Z2804,Z3952⟩,⟨Z792,(R u34 Z2128 34),(R u63 Z3265 63),(R Z4038 u103 103)⟩⟩,⟨⟨Z176,(R u96 (R u88 Z1217 88) 96),(R u109 Z2359 109),Z3682⟩,⟨Z460,Z1525,Z2652,Z3884⟩,⟨Z652,(R u98 Z1937 98),(R u88 Z2889 88),Z3972⟩,⟨(R u82 Z912 82),Z2177,Z3335,Z4059⟩⟩,⟨⟨Z249,Z1273,(R u63 Z2399 63),Z3762⟩,⟨Z522,Z1751,(R (R Z2722 u55 55) u61 61),Z3912⟩,⟨Z687,Z2013,Z2978,Z3995⟩,⟨(R Z964 u84 84),(R Z2218 u111 111),Z3460,(R Z4106 u103 103)⟩⟩,⟨⟨Z318,(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3827⟩,⟨Z548,(R u34 Z1811 34),Z2756,Z3932⟩,⟨(R Z749 u31 31),(R Z2059 u103 103),Z3190,Z4016⟩,⟨Z1058,Z2241,Z3539,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4140,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1070,Z2254,Z3572⟩,⟨Z334,(R u92 Z1370 92),Z2511,Z3832⟩,⟨Z556,(R u98 Z1827 98),Z2776,(R Z3938 u124 124)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u57 Z2067 57),(R Z3200 u61 61),Z4023⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4160 u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R (R Z1154 u24 24) u31 31) u55 55),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3633⟩,⟨(R u1 Z424 1),(R (R Z1494 u94 94) u95 95),(R (R Z2616 u55 55) u59 59),Z3866⟩,⟨Z621,(R (R Z1901 u97 97) u103 103),(R u127 Z2843 127),Z3957⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2148 98),(R u63 Z3272 63),Z4044⟩⟩,⟨⟨(R u1 Z207 1),(R u88 (R Z1231 u84 84) 88),(R u109 Z2365 109),Z3697⟩,⟨Z486,(R u34 Z1719 34),Z2664,Z3897⟩,⟨Z658,(R u98 Z1949 98),(R u57 Z2922 57),Z3977⟩,⟨Z924,(R Z2193 u59 59),Z3385,(R Z4079 u103 103)⟩⟩,⟨⟨Z287,Z1288,Z2448,Z3774⟩,⟨Z530,Z1768,Z2732,Z3918⟩,⟨(R (R Z718 u80 80) u94 94),Z2021,(R (R Z3015 u121 121) u124 124),Z4003⟩,⟨Z1025,Z2224,Z3488,(R (R Z4112 u103 103) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4144,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1081 18),Z2267,Z3578⟩,⟨(R Z377 u24 24),(R u96 (R u92 Z1426 92) 96),(R u34 (R u18 Z2551 18) 34),Z3839⟩,⟨Z562,(R u98 Z1837 98),Z2787,Z3942⟩,⟨Z779,(R u109 Z2097 109),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4028⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4167 u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u88 Z1159 88),Z2343,Z3641⟩,⟨(R u65 Z443 65),(R (R Z1499 u95 95) u125 125),Z2641,Z3875⟩,⟨Z632,(R u34 Z1911 34),Z2859,Z3962⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2158 98),Z3321,Z4049⟩⟩,⟨⟨(R u65 Z225 65),(R u57 Z1242 57),Z2370,Z3716⟩,⟨(R Z509 u66 66),(R u98 Z1736 98),Z2679,Z3901⟩,⟨(R u109 Z664 109),Z1971,(R (R (R u57 Z2938 57) u59 59) u61 61),Z3982⟩,⟨Z936,Z2200,Z3412,Z4091⟩⟩,⟨⟨Z308,(R Z1311 u28 28),Z2458,Z3794⟩,⟨Z536,Z1792,(R Z2747 u125 125),Z3922⟩,⟨Z724,Z2031,(R (R Z3068 u121 121) u124 124),Z4007⟩,⟨Z1038,Z2230,Z3496,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4150 u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u88 (R u82 Z1103 82) 88),(R u109 Z2307 109),Z3593⟩,⟨(R u88 Z395 88),Z1452,(R u98 (R u82 Z2577 82) 98),Z3847⟩,⟨(R Z588 u28 28),Z1852,Z2794,Z3947⟩,⟨Z786,(R u34 Z2119 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4033⟩⟩,⟨⟨Z158,(R Z1181 u95 95),(R u109 Z2356 109),Z3665⟩,⟨(R u65 Z450 65),Z1509,Z2645,Z3881⟩,⟨(R u109 Z648 109),(R u34 Z1922 34),(R (R Z2883 u24 24) u55 55),Z3967⟩,⟨(R u82 Z902 82),Z2171,Z3328,Z4056⟩⟩,⟨⟨(R u65 Z237 65),(R u57 Z1254 57),(R u63 Z2388 63),Z3756⟩,⟨Z517,(R u98 Z1742 98),Z2706,Z3907⟩,⟨Z675,(R Z1983 u55 55),(R u57 Z2969 57),Z3986⟩,⟨Z961,Z2211,Z3437,Z4101⟩⟩,⟨⟨Z315,(R u92 (R u82 Z1328 82) 92),Z2472,Z3816⟩,⟨Z544,(R u34 Z1801 34),(R Z2752 u125 125),(R Z3928 u103 103)⟩,⟨(R Z745 u31 31),Z2054,(R (R Z3094 u28 28) u59 59),(R Z4013 u124 124)⟩,⟨Z1046,Z2236,Z3525,(R Z4122 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4154,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1129,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3602⟩,⟨(R u1 Z417 1),(R (R Z1469 u31 31) u61 61),Z2594,Z3860⟩,⟨(R Z613 u80 80),(R Z1877 u45 45),Z2805,Z3953⟩,⟨Z795,(R u34 Z2131 34),(R u63 Z3266 63),Z4039⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u88 Z1218 88),(R u109 Z2361 109),Z3684⟩,⟨Z471,(R u34 (R u1 Z1663 1) 34),Z2653,Z3885⟩,⟨(R u109 Z653 109),(R u98 Z1942 98),(R u88 Z2898 88),Z3973⟩,⟨(R u82 Z914 82),Z2179,Z3337,Z4060⟩⟩,⟨⟨Z261,(R Z1283 u121 121),(R u63 Z2401 63),Z3763⟩,⟨Z524,Z1752,(R (R Z2724 u55 55) u61 61),Z3913⟩,⟨Z692,Z2015,Z2991,Z3996⟩,⟨(R Z966 u84 84),(R Z2219 u111 111),Z3463,(R Z4107 u103 103)⟩⟩,⟨⟨Z320,(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3828⟩,⟨Z550,(R u34 Z1812 34),Z2757,Z3933⟩,⟨(R Z750 u31 31),(R Z2060 u103 103),Z3196,Z4017⟩,⟨Z1063,Z2242,Z3540,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4141,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1072,Z2256,Z3574⟩,⟨Z340,(R u92 Z1375 92),(R (R Z2538 u97 97) u121 121),Z3833⟩,⟨Z557,(R u98 Z1828 98),Z2781,Z3939⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u57 Z2080 57),(R Z3201 u61 61),Z4025⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4161,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1155 u31 31) u55 55),Z2329,Z3635⟩,⟨(R u1 Z426 1),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3868⟩,⟨Z624,Z1905,(R u127 Z2847 127),(R Z3959 u124 124)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2151 98),Z3317,Z4045⟩⟩,⟨⟨(R u1 Z211 1),Z1235,Z2367,Z3703⟩,⟨Z491,(R u34 Z1723 34),Z2665,Z3898⟩,⟨(R u109 Z659 109),Z1959,(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z3979 u124 124)⟩,⟨Z926,(R Z2195 u59 59),Z3395,Z4081⟩⟩,⟨⟨Z293,(R u18 Z1293 18),Z2450,Z3784⟩,⟨Z531,Z1770,Z2733,Z3919⟩,⟨(R (R Z720 u80 80) u94 94),Z2025,(R u127 Z3061 127),Z4004⟩,⟨Z1027,Z2226,Z3489,(R Z4113 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4145,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1082 18),(R Z2270 u124 124),Z3579⟩,⟨(R Z378 u24 24),(R u96 (R u92 Z1432 92) 96),(R u34 (R u18 Z2557 18) 34),Z3840⟩,⟨Z565,(R u98 Z1838 98),Z2788,Z3943⟩,⟨Z781,(R u109 Z2103 109),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4029⟩⟩,⟨⟨(R u65 Z130 65),(R u88 Z1162 88),Z2344,Z3644⟩,⟨(R u65 Z446 65),Z1506,Z2642,Z3876⟩,⟨Z645,(R u34 Z1916 34),Z2871,Z3963⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2160 98),Z3323,Z4051⟩⟩,⟨⟨(R u65 Z231 65),Z1247,Z2371,Z3719⟩,⟨(R Z510 u66 66),(R u98 Z1737 98),(R (R Z2697 u84 84) u124 124),Z3902⟩,⟨Z665,(R Z1979 u55 55),Z2965,Z3983⟩,⟨Z937,Z2205,Z3415,Z4093⟩⟩,⟨⟨Z309,(R u92 (R u82 Z1316 82) 92),Z2459,Z3801⟩,⟨Z539,(R (R Z1794 u97 97) u103 103),(R Z2748 u125 125),Z3923⟩,⟨Z725,Z2034,Z3085,Z4008⟩,⟨Z1039,Z2231,Z3498,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4151,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1109 82),(R u109 Z2309 109),Z3594⟩,⟨Z406,Z1453,(R u98 (R u82 Z2583 82) 98),Z3854⟩,⟨(R Z590 u28 28),Z1855,Z2799,(R Z3949 u103 103)⟩,⟨Z788,(R u34 Z2122 34),(R u127 Z3257 127),Z4034⟩⟩,⟨⟨Z159,(R u96 (R u88 Z1210 88) 96),(R u109 Z2357 109),Z3670⟩,⟨(R u65 Z452 65),Z1510,Z2646,Z3882⟩,⟨Z650,(R u98 Z1932 98),(R (R Z2884 u24 24) u55 55),(R Z3969 u103 103)⟩,⟨(R u82 Z903 82),Z2172,Z3331,Z4057⟩⟩,⟨⟨(R u65 Z238 65),Z1262,(R u63 Z2390 63),Z3758⟩,⟨Z518,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2719,Z3909⟩,⟨Z678,(R Z1984 u55 55),(R u57 Z2972 57),(R Z3993 u103 103)⟩,⟨Z962,Z2212,Z3451,(R Z4103 u103 103)⟩⟩,⟨⟨Z316,(R u92 (R u82 Z1329 82) 92),(R (R Z2482 u111 111) u128 128),Z3823⟩,⟨Z545,(R u34 Z1802 34),Z2753,Z3929⟩,⟨(R Z747 u31 31),Z2055,(R (R Z3096 u28 28) u59 59),(R Z4014 u124 124)⟩,⟨Z1051,Z2239,Z3536,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4156 u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1141,(R (R u109 Z2324 109) u111 111),Z3613⟩,⟨(R u1 Z420 1),(R (R Z1470 u31 31) u61 61),Z2597,Z3861⟩,⟨Z618,(R u109 Z1886 109),(R u127 Z2834 127),Z3954⟩,⟨Z830,(R u34 Z2135 34),(R u63 Z3267 63),Z4041⟩⟩,⟨⟨Z194,(R u96 (R u88 Z1222 88) 96),(R u109 Z2362 109),Z3686⟩,⟨Z472,(R u34 (R u1 Z1666 1) 34),Z2654,Z3886⟩,⟨(R u109 Z654 109),(R u98 Z1943 98),(R u88 Z2901 88),Z3974⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),Z2183,Z3339,Z4061⟩⟩,⟨⟨Z262,(R Z1285 u121 121),(R u63 Z2402 63),Z3764⟩,⟨Z525,Z1753,(R (R Z2726 u55 55) u61 61),Z3914⟩,⟨Z694,Z2016,Z3010,Z3999⟩,⟨(R Z967 u84 84),(R Z2221 u111 111),Z3464,(R Z4108 u103 103)⟩⟩,⟨⟨Z323,(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3829⟩,⟨Z551,(R u34 Z1813 34),Z2762,Z3934⟩,⟨Z761,(R Z2061 u103 103),Z3197,Z4018⟩,⟨Z1064,Z2243,Z3542,Z4136⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
