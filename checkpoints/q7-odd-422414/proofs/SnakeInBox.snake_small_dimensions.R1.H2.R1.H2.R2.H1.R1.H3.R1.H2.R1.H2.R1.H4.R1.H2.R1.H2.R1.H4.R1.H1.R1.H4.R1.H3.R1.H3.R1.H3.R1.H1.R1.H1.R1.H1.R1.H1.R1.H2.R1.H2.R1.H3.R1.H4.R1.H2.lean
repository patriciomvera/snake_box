import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s2500260 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1450129) (lf 8389369941) (lf 3260741)) (node (lf 44531361882121) (lf 12617908384) (lf 66527500754985) (lf 3375481)) (node (lf 3959660571) (lf 6241755211) (lf 132506789224625) (lf 12482723875)) (node (lf 88858040197222780681601030) (lf 117661972979858) (lf 2048222) (lf 131956831289446))) (node (node (lf 13355835527) (lf 12215279762) (lf 1827031) (lf 3293521)) (node (lf 3422773267) (lf 56630151012359) (lf 1630362445917470794) (lf 3473791)) (node (lf 51129237069837) (lf 1504246261309063238) (lf 8121131061) (lf 131953073193006)) (node (lf 58827831861259) (lf 9003002018649834406036) (lf 3514795) (lf 58827831861259))) (node (node (lf 5033385995) (lf 16711606425) (lf 122060287901856) (lf 3309923)) (node (lf 85772108734610) (lf 1646665) (lf 1941613) (lf 131951059927056)) (node (lf 1288047087359016974) (lf 62127843434569) (lf 1693423836756607064) (lf 12483076154)) (node (lf 1548465) (lf 999917328870719638) (lf 3522847) (lf 1548465))) (node (node (lf 1140973575) (lf 1548349) (lf 1612345298024710182) (lf 3178861)) (node (lf 118209782145171) (lf 15638143177) (lf 1974385) (lf 138548666662936)) (node (lf 10805780625) (lf 132505178579089) (lf 14020102025498824900700) (lf 128656685744206)) (node (lf 97318524477583) (lf 136903762043081) (lf 3359031) (lf 97318524477583)))) (node (node (node (lf 9799024774) (lf 1466419) (lf 8389369885) (lf 3211591)) (node (lf 88520417992845) (lf 811075) (lf 108807751488355205353373736) (lf 3539321)) (node (lf 3959644179) (lf 7315628109) (lf 132506722107568) (lf 15704342563)) (node (lf 127005338427527) (lf 6241820755) (lf 1729453183732744304) (lf 136355146301546))) (node (node (lf 13745036271623) (lf 11363716799950764785684) (lf 14967087313) (lf 3490135)) (node (lf 10403094675) (lf 98531217821732469624815622) (lf 138004616012003) (lf 3309953)) (node (lf 85837127537679366701088780) (lf 114912858300559) (lf 68727597867093) (lf 12214362166)) (node (lf 11745452171) (lf 1540279456911474758) (lf 3457297) (lf 11745452171))) (node (node (lf 10403029131) (lf 33539064487963) (lf 106993846205060452603936802) (lf 3424615)) (node (lf 1677910035) (lf 5973352521) (lf 68727060930637) (lf 10200834072)) (node (lf 157231907782670) (lf 62127843385361) (lf 16712114409) (lf 136351925076026)) (node (lf 1941693) (lf 66526426882121) (lf 3211559) (lf 1941693))) (node (node (lf 3154239499) (lf 1548475) (lf 127008828350631) (lf 3375473)) (node (lf 48930482233367) (lf 1663051) (lf 70926084186193) (lf 102265050841116)) (node (lf 319523) (lf 16174948497) (lf 139105067245789) (lf 14362124374)) (node (lf 96768768655502) (lf 16711885001) (lf 3506487) (lf 96768768655502)))) (node (node (node (lf 2617434119) (lf 3557187603) (lf 16980353237) (lf 3408207)) (node (lf 6493974569610265067656) (lf 1745101) (lf 136905372803273) (lf 3391869)) (node (lf 483355) (lf 14832771277) (lf 6644457523) (lf 100067235512366)) (node (lf 3288670247) (lf 14832804051) (lf 3227907) (lf 138555109113976))) (node (node (lf 83572548509830) (lf 170427993702422) (lf 14966988961) (lf 3391835)) (node (lf 14161207443) (lf 127008023060679) (lf 138004481728683) (lf 95667175669776)) (node (lf 6936696433977169445004) (lf 999913480378728646) (lf 16913465589) (lf 126456051843126)) (node (lf 102816082649227) (lf 119311441748119) (lf 3424537) (lf 102816082649227))) (node (node (lf 13624369291) (lf 1414162721943142426) (lf 860261) (lf 3178857)) (node (lf 47832447000599) (lf 99135754527527676485877768) (lf 16175177963) (lf 10201096216)) (node (lf 2214797329) (lf 114912858316945) (lf 16980599019) (lf 15435874371)) (node (lf 26941189349415) (lf 66526426767385) (lf 3309867) (lf 26941189349415))) (node (node (lf 96216999387275) (lf 139100906021021) (lf 1044962122311188646) (lf 3539313)) (node (lf 10330573015638421454856) (lf 5302214667) (lf 13577380161132188991568) (lf 10469810204)) (node (lf 1315106070263562274) (lf 5839167571) (lf 139104127525053) (lf 136353804124246)) (node (lf 62125695688745) (lf 6241804315) (lf 3440955) (lf 62125695688745)))) (node (node (node (lf 11208302727) (lf 3959840787) (lf 16980353181) (lf 3539279)) (node (lf 1204243) (lf 56630151028807) (lf 136355549880520) (lf 3359103)) (node (lf 85772310036618) (lf 14832738445) (lf 203416228479026) (lf 117659421818926)) (node (lf 1400875) (lf 14564368533) (lf 3350935) (lf 1400875))) (node (node (lf 1812062219) (lf 12282290327) (lf 14564335777) (lf 3539291)) (node (lf 15944596496403) (lf 127008023044231) (lf 1062978719843958954) (lf 117657408552976)) (node (lf 2214813719) (lf 999912930287337614) (lf 70926621122649) (lf 138550679928886)) (node (lf 1450155) (lf 8191327264458147414166) (lf 3408159) (lf 1450155))) (node (node (lf 10537279629) (lf 1126003273486450858) (lf 57731273482279) (lf 3391851)) (node (lf 5838659591) (lf 13490512009) (lf 16980517101) (lf 126454038577176)) (node (lf 10805813401) (lf 14027448465) (lf 2072701) (lf 16912449603)) (node (lf 1360113478899417126) (lf 119311441764505) (lf 3506479) (lf 1360113478899417126))) (node (node (lf 113811198697607) (lf 1548465) (lf 66528037642343) (lf 3506547)) (node (lf 7969714099905612644488) (lf 113263389532298) (lf 13577380161131920359472) (lf 136349911810076)) (node (lf 56628540153895) (lf 5839151123) (lf 1139548160517701820) (lf 16107044965)) (node (lf 11879702673) (lf 190221686292506) (lf 3547567) (lf 11879702673))))) (node (node (node (node (lf 1138823) (lf 1974449) (lf 6241820701) (lf 3293509)) (node (lf 82209907356971112272592904) (lf 581699) (lf 66528037642313) (lf 3408249)) (node (lf 237595) (lf 7315497035) (lf 132506990739664) (lf 13825064995)) (node (lf 88859811120682653817520134) (lf 14228807826) (lf 8658067577) (lf 136354877866086))) (node (node (lf 11208417415) (lf 12483715218) (lf 1827023) (lf 3408215)) (node (lf 5570256915) (lf 56630687883271) (lf 1630362445917470762) (lf 3506559)) (node (lf 51131384569883) (lf 1504246261309063182) (lf 8389566549) (lf 136351119769646)) (node (lf 10994520702000933650442) (lf 1761367) (lf 3547567) (lf 10994520702000933650442))) (node (node (lf 5033517067) (lf 2039961) (lf 120960776274080) (lf 3342691)) (node (lf 116558434312338) (lf 5436416071) (lf 68727060930667) (lf 136349106503696)) (node (lf 157232310468630) (lf 44535523123217) (lf 1693419988130267224) (lf 126456320278586)) (node (lf 1450125) (lf 1777753) (lf 3178789) (lf 1450125))) (node (node (lf 3154255887) (lf 33539064504349) (lf 128108608643271) (lf 3244397)) (node (lf 118209782145159) (lf 14564270217) (lf 70926084186217) (lf 10469269532)) (node (lf 10805780625) (lf 16174948553) (lf 14020102025498824900668) (lf 131955220676686)) (node (lf 792729753094504590) (lf 136903762043033) (lf 3408183) (lf 792729753094504590)))) (node (node (node (lf 1105927) (lf 32439284441139) (lf 68725718556701) (lf 3342663)) (node (lf 88520417992841) (lf 11953940565911115726914) (lf 136905372803303) (lf 3187075)) (node (lf 221203) (lf 14027432139) (lf 1085497268139327664) (lf 16107044899)) (node (lf 100067236438150) (lf 7852433491) (lf 3162371) (lf 138554169589866))) (node (node (lf 22541666230281) (lf 1499191) (lf 14967087265) (lf 3539287)) (node (lf 12013707411) (lf 98531217821735768159698950) (lf 130307900334251) (lf 83572547584016)) (node (lf 85837127663781805736280084) (lf 114912858267791) (lf 68727597867061) (lf 113261912113206)) (node (lf 15772016811) (lf 1540279456911474710) (lf 3522833) (lf 15772016811))) (node (node (lf 10403045515) (lf 1414163272303001642) (lf 1884387) (lf 3457383)) (node (lf 1677910023) (lf 7047094345) (lf 13429788193594314358860) (lf 95667712540696)) (node (lf 1318945) (lf 12396716465226540220488) (lf 16712114393) (lf 138550948364346)) (node (lf 1941645) (lf 48934106505241) (lf 3309863) (lf 1941645))) (node (node (lf 3154239495) (lf 12685107357) (lf 127558852821190) (lf 3408241)) (node (lf 48929945346057) (lf 5302231115) (lf 70926084186161) (lf 10469531676)) (node (lf 352291) (lf 8855378520966094717072) (lf 139105067180253) (lf 126458199326806)) (node (lf 96218677297294) (lf 14564270233) (lf 3522871) (lf 96218677297294)))) (node (node (node (lf 4764917767) (lf 32439284424723) (lf 14832803997) (lf 3440975)) (node (lf 7674638247921714299016) (lf 14228750536) (lf 136355549880550) (lf 3416479)) (node (lf 3959644179) (lf 15906513101) (lf 203417436569682) (lf 102266258800686)) (node (lf 2751782921) (lf 16443416787) (lf 3260675) (lf 2751782921))) (node (node (lf 109960827576454) (lf 170427993604118) (lf 14832836817) (lf 3440987)) (node (lf 12013756563) (lf 127008023109831) (lf 138004481532075) (lf 100065222246416)) (node (lf 8117414157133615939732) (lf 936862535504150670) (lf 16645005524) (lf 128655075131446)) (node (lf 129205167055019) (lf 119311441649815) (lf 3490073) (lf 129205167055019))) (node (node (lf 13624500363) (lf 138001394393267) (lf 893029) (lf 3228009)) (node (lf 3691175955) (lf 14027399367) (lf 139104127639757) (lf 113259898847256)) (node (lf 18143888220177) (lf 14027448521) (lf 16980598971) (lf 15704342595)) (node (lf 26941189349391) (lf 12691900403601495457864) (lf 3408175) (lf 26941189349391))) (node (node (lf 113809185431687) (lf 1548445) (lf 127558852591782) (lf 3359091)) (node (lf 10805780631) (lf 7181262859) (lf 13577380161132188991536) (lf 126454307012636)) (node (lf 1368103) (lf 696403) (lf 1139548161054703836) (lf 138552827412566)) (node (lf 62125695688721) (lf 6241738779) (lf 3506491) (lf 62125695688721)))) (node (node (node (lf 13355786375) (lf 92484965266054652776169490) (lf 139103053717661) (lf 3178833)) (node (lf 1812127763) (lf 56630687899719) (lf 1925227) (lf 3383707)) (node (lf 102264984453258) (lf 1695823) (lf 2007157) (lf 11677769774)) (node (lf 32438747488267) (lf 16443482325) (lf 3416479) (lf 32438747488267))) (node (node (lf 2885804043) (lf 100617260679318) (lf 122060556402896) (lf 3244381)) (node (lf 29139004497941) (lf 963883583378350214) (lf 1126029664986939562) (lf 9664503824)) (node (lf 2214813711) (lf 1712209) (lf 66528306077785) (lf 12482797626)) (node (lf 1548459) (lf 999917878962176150) (lf 3440927) (lf 1548459))) (node (node (lf 918820095555379338) (lf 1126003273486450842) (lf 1612345848116297798) (lf 3441003)) (node (lf 5838921751) (lf 14564335817) (lf 16175177933) (lf 128653061865496)) (node (lf 10805813393) (lf 132505178595473) (lf 70926889558109) (lf 117661569302606)) (node (lf 1360113478899417102) (lf 14564384969) (lf 3522863) (lf 1360113478899417102))) (node (node (lf 783705509597364358) (lf 1548449) (lf 62129454243913) (lf 3178869)) (node (lf 1269787) (lf 128656552321162) (lf 132507057856721) (lf 138548935098396)) (node (lf 30239724199943) (lf 679955) (lf 1139544861982818492) (lf 16643981413)) (node (lf 16174686383) (lf 190221686226970) (lf 3178821) (lf 16174686383))))) (node (node (node (node (lf 1204359) (lf 16174686353) (lf 8389369933) (lf 3342661)) (node (lf 82209907429036952849072140) (lf 614467) (lf 66528037642281) (lf 3424633)) (node (lf 1946378259) (lf 6241787981) (lf 132506990739632) (lf 14362001443)) (node (lf 100617059360903) (lf 14363025554) (lf 8658067569) (lf 138553901154406))) (node (node (lf 13355901063) (lf 4094074931) (lf 14967038159) (lf 3424599)) (node (lf 5570453523) (lf 98530627489893313900199942) (lf 1630362445917274154) (lf 3539327)) (node (lf 51131384602653) (lf 1504246261309030414) (lf 8389566517) (lf 138550143057966)) (node (lf 10994736881380117200906) (lf 48934106587207) (lf 3383707) (lf 10994736881380117200906))) (node (node (lf 80396297311661228071944203) (lf 16644489368) (lf 1859683) (lf 3359079)) (node (lf 116558702747794) (lf 5973286983) (lf 62129722712141) (lf 138548129792016)) (node (lf 157232310468622) (lf 62127843434513) (lf 1693423836756508760) (lf 128655343566906)) (node (lf 1941681) (lf 66526426882133) (lf 3309861) (lf 1941681))) (node (node (lf 5301739535) (lf 68723570860085) (lf 128108608643239) (lf 3342701)) (node (lf 819738705199775878) (lf 15638012041) (lf 62129722695761) (lf 95667980976156)) (node (lf 1319065) (lf 14027399313) (lf 14020102025498824769596) (lf 136353267253326)) (node (lf 96768768688294) (lf 16711885013) (lf 3424567) (lf 96768768688294)))) (node (node (node (lf 1543626759) (lf 3691421747) (lf 68725718491165) (lf 3424585)) (node (lf 97317584773263) (lf 1679561) (lf 132506789404873) (lf 3219847)) (node (lf 3959644171) (lf 14832738507) (lf 7852548179) (lf 16643981347)) (node (lf 126455515504774) (lf 7852499029) (lf 3187075) (lf 136355548954736))) (node (node (lf 40133852274697) (lf 30239992635415) (lf 14967054545) (lf 3277145)) (node (lf 10403111059) (lf 118211393167559) (lf 138004616011947) (lf 85771570872336)) (node (lf 121506572230805) (lf 122609573945487) (lf 112434676557187076642734132) (lf 117659958689846)) (node (lf 15772115115) (lf 1540279456911376406) (lf 3490067) (lf 15772115115))) (node (node (lf 11476787339) (lf 1414163272303001626) (lf 1917155) (lf 3506535)) (node (lf 3691192343) (lf 5436416009) (lf 139104396091627) (lf 100065759117336)) (node (lf 2214830105) (lf 14027448525) (lf 16712016089) (lf 13825065027)) (node (lf 1062952877965000844) (lf 66526426882073) (lf 3195179) (lf 1062952877965000844))) (node (node (lf 5301723143) (lf 16980091067) (lf 127558852821158) (lf 3457393)) (node (lf 84628054144109948558278664) (lf 7181279307) (lf 70926084153425) (lf 113260167282716)) (node (lf 417827) (lf 1728595) (lf 139104664527069) (lf 128657222615126)) (node (lf 1450033) (lf 16711884953) (lf 3359035) (lf 1450033)))) (node (node (node (lf 4765048839) (lf 3959873587) (lf 16980353229) (lf 3457359)) (node (lf 7674638256168252850316) (lf 1630279) (lf 131957033582792) (lf 3441021)) (node (lf 102814874558611) (lf 14027432077) (lf 203417436569650) (lf 11677491246)) (node (lf 7046766631) (lf 14832836821) (lf 3293443) (lf 7046766631))) (node (node (lf 109961364447366) (lf 1396146124410372118) (lf 14832836769) (lf 3473755)) (node (lf 14161240211) (lf 118211393151111) (lf 1126029664987136202) (lf 102264245534736)) (node (lf 8117414157133615939724) (lf 999913480378728590) (lf 16913440980) (lf 131953610063926)) (node (lf 129204361715851) (lf 118211661586583) (lf 3391773) (lf 129204361715851))) (node (node (lf 15944059559947) (lf 138001260044443) (lf 958565) (lf 3309929)) (node (lf 5838659603) (lf 14564270279) (lf 16980484331) (lf 117657945423896)) (node (lf 88521223381137) (lf 132505178595529) (lf 16846250171) (lf 16107044931)) (node (lf 26941189316623) (lf 14564384981) (lf 3440943) (lf 26941189316623))) (node (node (lf 113811198713999) (lf 2072765) (lf 127008761233574) (lf 3391859)) (node (lf 14563877013) (lf 129206509478091) (lf 13577312604388730732592) (lf 128653330300956)) (node (lf 30239724216359) (lf 5704933395) (lf 1139548161054703804) (lf 15435874405)) (node (lf 62125695639569) (lf 5570650139) (lf 3522875) (lf 62125695639569)))) (node (node (node (lf 10134610055) (lf 102816619585683) (lf 139103053652125) (lf 3211601)) (node (lf 3422740499) (lf 56630687948871) (lf 59930565173323) (lf 3408255)) (node (lf 1286173) (lf 44535523139655) (lf 8389599349) (lf 126455514972206)) (node (lf 58827831894059) (lf 14832803989) (lf 3449251) (lf 58827831894059))) (node (node (lf 5033287691) (lf 1499289) (lf 122060556402848) (lf 3318163)) (node (lf 46731190542357) (lf 1035941177416278150) (lf 9224435015574619766954) (lf 126453501706256)) (node (lf 1812127759) (lf 62127843434573) (lf 13872528070710125199448) (lf 113262180548666)) (node (lf 1400973) (lf 972895731106496662) (lf 3473695) (lf 1400973))) (node (node (lf 1171471) (lf 1126003273486385306) (lf 1612345848116297766) (lf 3457387)) (node (lf 118207768879251) (lf 15638077641) (lf 16980484301) (lf 131951596797976)) (node (lf 10805813393) (lf 16174948557) (lf 70926889361469) (lf 13825253454)) (node (lf 1360113478899384334) (lf 16711885015) (lf 3277107) (lf 1360113478899384334))) (node (node (lf 927820697673220230) (lf 12685025441) (lf 62129454243881) (lf 3277173)) (node (lf 1946378259) (lf 1679437) (lf 132507057856689) (lf 11677319203)) (node (lf 56628540203047) (lf 118211795902611) (lf 3129472) (lf 16912449637)) (node (lf 11879702673) (lf 190221015138330) (lf 3195205) (lf 11879702673))))) (node (node (node (node (lf 1204363) (lf 16174686353) (lf 6241755165) (lf 3162439)) (node (lf 82209907429036952849072136) (lf 680003) (lf 108807456308923179341512744) (lf 3449251)) (node (lf 3959660571) (lf 7315529805) (lf 132506990543024) (lf 15435874339)) (node (lf 127005875364007) (lf 1744981) (lf 8658034801) (lf 131957099724906))) (node (node (lf 13356032135) (lf 7852171315) (lf 14967087321) (lf 3473751)) (node (lf 82814444134824463330082835) (lf 98531217785703672605851654) (lf 1630361895557480490) (lf 3277185)) (node (lf 85835946946058649289785356) (lf 1504245711217672206) (lf 7852433461) (lf 102266795671606)) (node (lf 12550791339) (lf 48934106488855) (lf 3457291) (lf 12550791339))) (node (node (lf 9597722763) (lf 1531963) (lf 7181492323) (lf 3408231)) (node (lf 1237015) (lf 7047028807) (lf 68726792478797) (lf 85772107743256)) (node (lf 157232310435854) (lf 62127843418129) (lf 136905641238745) (lf 131953878499386)) (node (lf 1548429) (lf 48934106603545) (lf 3326245) (lf 1548429))) (node (node (lf 43433863553039) (lf 68723570860061) (lf 128108608413863) (lf 3285391)) (node (lf 48929945346069) (lf 8560262142083443769480) (lf 62129722695729) (lf 100066027552796)) (node (lf 1319057) (lf 132505178546321) (lf 14020102025498287898684) (lf 138552290541646)) (node (lf 96768768688270) (lf 14564368537) (lf 3473719) (lf 96768768688270)))) (node (node (node (lf 4764852231) (lf 3959857203) (lf 12839492372788570325020) (lf 3359055)) (node (lf 114909770817679) (lf 1745097) (lf 136904835915977) (lf 3375485)) (node (lf 221195) (lf 15906480331) (lf 7852417075) (lf 16912449571)) (node (lf 126456052375686) (lf 14564368595) (lf 3195139) (lf 138554572243056))) (node (node (lf 110511187435657) (lf 170427993702438) (lf 14967054497) (lf 3359067)) (node (lf 12013723795) (lf 127007486189767) (lf 138004481728715) (lf 9663963152)) (node (lf 121506840682637) (lf 113813078204559) (lf 139104933028053) (lf 12214640694)) (node (lf 15771984011) (lf 1540278906820018198) (lf 3375385) (lf 15771984011))) (node (node (lf 13624270987) (lf 1414163272302936090) (lf 827491) (lf 3539303)) (node (lf 5838675991) (lf 7047159881) (lf 132507057873101) (lf 102264782405656)) (node (lf 2214830097) (lf 132505178595533) (lf 136905574121688) (lf 14362001475)) (node (lf 1433647) (lf 66526426865689) (lf 3244331) (lf 1433647))) (node (node (lf 5301985295) (lf 16980091067) (lf 1044962122311188646) (lf 3482023)) (node (lf 10330573015638421454868) (lf 7181295691) (lf 70926084153393) (lf 117658213859356)) (node (lf 811043) (lf 5839167571) (lf 139104664395965) (lf 131955757547606)) (node (lf 26941189333009) (lf 9150562459341049888920) (lf 3391803) (lf 26941189333009)))) (node (node (node (lf 9597689991) (lf 3691405331) (lf 14832738461) (lf 3490127)) (node (lf 7674638256168252833928) (lf 47834058006599) (lf 136355080093896) (lf 3539325)) (node (lf 102814874558603) (lf 15906611405) (lf 203417436438578) (lf 113261375242286)) (node (lf 7046832169) (lf 16443449557) (lf 3326211) (lf 7046832169))) (node (node (lf 1138699) (lf 12282388647) (lf 14832771233) (lf 3490139)) (node (lf 14161436819) (lf 127007486173319) (lf 1126029664987136170) (lf 113259361976336)) (node (lf 8117414157133615890572) (lf 999913480378695822) (lf 2039929) (lf 136351656640566)) (node (lf 1053944579064422538) (lf 999917878962176198) (lf 3522845) (lf 1053944579064422538))) (node (node (lf 42333143965709) (lf 846779546229620890) (lf 1892455) (lf 3342697)) (node (lf 3691175943) (lf 15638012103) (lf 139104396091597) (lf 10201374744)) (node (lf 10805813401) (lf 16174948559) (lf 138555311341754) (lf 16643981379)) (node (lf 25841409253391) (lf 136903762043093) (lf 3457327) (lf 25841409253391))) (node (node (lf 113811198697611) (lf 16980091037) (lf 1908841) (lf 3424627)) (node (lf 10805780617) (lf 113813212455051) (lf 13577380161132188794928) (lf 131951865233436)) (node (lf 56628003282983) (lf 712787) (lf 1139548161054572732) (lf 15704342629)) (node (lf 1450159) (lf 190221686292554) (lf 3350935) (lf 1450159)))) (node (node (node (lf 11208351879) (lf 12483739827) (lf 1135028616360984732) (lf 3244369)) (node (lf 5570224147) (lf 47834057990151) (lf 59930564976683) (lf 3441023)) (node (lf 33537051025421) (lf 43435743043599) (lf 8121131093) (lf 128654538260526)) (node (lf 58827026554891) (lf 16443416725) (lf 3482023) (lf 58827026554891))) (node (node (lf 2885902347) (lf 2039991) (lf 122060556337312) (lf 3514795)) (node (lf 117108525703317) (lf 1035945575462789254) (lf 1126029114627145898) (lf 128652524994576)) (node (lf 1288047087359016974) (lf 44535523155985) (lf 1693423836756607080) (lf 117660227125306)) (node (lf 1941675) (lf 999917878962077846) (lf 3490079) (lf 1941675))) (node (node (lf 1140973579) (lf 1126002723126591642) (lf 1612345848116068390) (lf 3506539)) (node (lf 118207768879239) (lf 14027399305) (lf 1135039063399416012) (lf 136349643374616)) (node (lf 1319069) (lf 14027432081) (lf 68727329366109) (lf 126457662455886)) (node (lf 1360112928808026126) (lf 14564384921) (lf 3506485) (lf 1360112928808026126))) (node (node (lf 927837190347636870) (lf 1450145) (lf 66527500755017) (lf 3252619)) (node (lf 1946378251) (lf 5436448843) (lf 132507057660081) (lf 12214255651)) (node (lf 56628003266567) (lf 14363033811) (lf 2056415) (lf 128658296356966)) (node (lf 16174686383) (lf 1810525) (lf 3227973) (lf 16174686383))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e4e141828908b5 0x1e560b4816f08b9 0x76a3cbc2db0525 0x1a1c2ea479980c6) (w 0x50a3cec6490f37 0xd4419a479f8222 0x192434385ba8f43 0x1e9607d825a8f47)) (q (w 0x14f2342c6870d09 0x1a642be47a788f2 0x1a6c34c45a58b4a 0x17b634d85ec8f53) (w 0x11843d5c59f0c95 0x1ea63d486808f5b 0x7419b47af8afa 0x1ece18587968f63))) (q (q (w 0x1a6c33447b5866e 0x13e434cc6990f6f 0x168c2e047b98afa 0x1ef60d981ea8f77) (w 0x15f23dfc17d03b1 0x168c35247c18d46 0x17062e087c38afa 0x1f162eb866f0b79)) (q (w 0x5123e3c0db0f3d 0x1ed419c47c98222 0x1f2e0ce81da8f6b 0x1f3616b8467092d) (w 0x1f3e0f8848509e5 0xefa00cc0190069 0x19123e8c2d305b6 0x13c25d46458f6e)))) (q (q (q (w 0x1f140a247d383ce 0x1e9613087a48fab 0x1f5e0dd81bf0ae9 0x1eca3ecc4cd0a05) (w 0x9ac3a547b3871e 0xd5c22047db84ee 0x1f7e1bb83ae8fbb 0x1a843f0c66f0c29)) (q (w 0x1f961b184408fc7 0x176430bc63f0c2d 0x16762ce85e48fcf 0x17ca317c69b0c5d) (w 0x1a4c2f747e98b42 0x18da3f6c5b90fd7 0x18bc34747e98fd2 0xa2c2cc86048fdf))) (q (q (w 0xd4c14947f18b8e 0x10f422084150822 0x1fd615983308fe7 0x10fa34fc69f0af9) (w 0xf9c1498415069a 0x1fde21187f307d6 0xa4a3e1c7c30bd5 0xa023fcc4150822)) (q (w 0x1ff62bc87fb838a 0x61c0f247ff84ea 0x200e2cf85d69003 0x1782402c34d0525) (w 0x16842f445e18d36 0x20262df8233100f 0x16ec312c6870c49 0x16ea406c3ad1017))))) (q (q (q (q (w 0x19bc350480f8b3a 0x204e2be85d71023 0x168c2ed481583ba 0x205e31581dd0bb7) (w 0xeb4309c6250c25 0x206e0d481e69033 0x207613a81f70501 0x1a4240fc1870475)) (q (w 0x16842df48218d26 0x1cac3fb87388b43 0x20962fd828a9047 0x171a413c2750501) (w 0x145a2ccc1710b32 0x16022e3c59b0cea 0x10842c048298aa6 0x20b6136825a9057))) (q (q (w 0x9b4417c55304b9 0x20ce3f585e29063 0x93241ac235049a 0x108c2c04837842a) (w 0x20ee34986309073 0x20f61fc86238c46 0xcda41fc2b3066d 0xddc1fc4841855a)) (q (w 0x1d9c1ab878e9087 0x211e1b187f8908b 0xc94424c7e10b79 0x21363d586269097) (w 0xa022f2c79b0bc9 0x213e13a879b8406 0x214637085850db9 0x214e38b884b028d)))) (q (q (q (w 0x175c2cf85bd028d 0xcc4027807a8baf 0xc341494855866e 0x51a42bc43f0662) (w 0xd3442b4859901a 0x216e0df81e490af 0x21761ab81fb0a0e 0x31242fc47908bd)) (q (w 0x316054839d025a 0xeea096c5d703b9 0xf661ec886186fa 0x141c28282dd092d) (w 0x219608086f290c7 0x18fc35148678e86 0x51a2dfc5bf0d47 0xb8428448698b82))) (q (q (w 0x167c336486b85b6 0x6ec0e484ba8cdb 0x21be15b833690db 0x21c6133819d049d) (w 0xbea439c6870ced 0x1a6c33948758616 0x1a6e28e85648ce7 0x19d443bc6930bc5)) (q (w 0x21ee104825890f3 0x77a43ec6810a89 0x1a2c2c545e58bca 0x5c400085c310ff) (w 0x14fa441c19f1103 0x1a4c33a488588ee 0x21e643c82308ceb 0x162e2c6858b0001)))))) (q (q (q (q (q (w 0x145a2c6c8210cd5 0x854118466b8a3a 0x1d240ce8722910f 0x222e1aa82929113) (w 0x17d2446c21504a1 0x5f423045a38b46 0x17b62f6868e8beb 0x12da2cfc59f0bcd)) (q (w 0x146c28a488f899a 0x183e3db860e9123 0x15da3dbc5ef1119 0x8ba446c51b04c2) (w 0x85428c48939066 0x225e1cb8532912b 0x22661ff851b0aed 0x1972419c8330495))) (q (q (w 0x7040f3465d8cde 0x167c325489b8376 0x22760ce84a48b3f 0x178c32cc6930cb1) (w 0x19dc343865a913f 0x11ba32dc5130942 0x166c3db467782e6 0x1ede1cd85788b37)) (q (w 0x10ea450c51d0ecd 0xb8c04b48a386ae 0x2296136857685c7 0x159a453c1ed09ed) (w 0xf5414948a98986 0x22ae1e083bb055a 0xf041dd82d50579 0xf6c15683be915b)))) (q (q (q (w 0x22c60028382915f 0x1922459c4c309ed 0xacc19c46498d0e 0x22de1ca8292916b) (w 0x140a3d9c7b3077d 0xe5c14948b9892e 0xf541ed82929177 0x14602882f8917b)) (q (w 0x141a45fc2b50781 0xfa414948c186ae 0x21de43b86309187 0xefa462c2090475) (w 0xe4414948c7917a 0x232e29a854e9193 0x1842466c3cd0a81 0x8ca2f7c5ef0d26))) (q (q (w 0xe0a2cfc45f0b3e 0x12542a748cf8722 0x20161a9880491a3 0xcc2469c1c90ff5) (w 0x155425a48d586ae 0x23660c6823a91af 0xa2c000887f0bf5 0x2e401680290bf7)) (q (w 0x54c07780f1017a 0x82c109888090ff 0xeec1c8843c91b7 0x237e05a838291bb) (w 0xe0a470c3630525 0xf041df88e3871e 0xc4421e48e58042 0xa441f788e78882))))) (q (q (q (q (w 0x9a412e48e9851a 0x1fc63f8817091d7 0x10f2476c47d08b9 0x15ca477c43f05b6) (w 0x41c37748f1872e 0x23d603186b291e7 0x33c0a148f78e22 0x23ee34985b891f3)) (q (w 0x10fa47ec7ed0289 0x150247fc16706be 0x14743d4c57d0f52 0x240e41d869c9203) (w 0x3c2482c57d07ee 0x21dc11849078056 0x21de1bb821507f2 0x242617582f10bf5))) (q (q (w 0x242e16e82d308e5 0x23e4486c7ed049d 0xf741dd490f8202 0x244e40781469223) (w 0x5741b549158462 0xa44147843b087a 0x246626184a0922f 0x142246ac42311a9)) (q (w 0x23ec318491b8916 0x4441fd879f11f7 0xde41b785fa923b 0xfac1f3829286df) (w 0x230e1f288c2923f 0xfea470c35d11c1 0x140a490c2ef0206 0x50a491c509038a)))) (q (q (q (w 0x53c36349258202 0x5c01a49278d56 0xf02494c097012a 0x2152495c4250566) (w 0x512496c337003e 0x1bc2dfc57d0b7e 0x201e4038628925f 0x96c38949318462)) (q (w 0x203e40782309267 0x133439249358286 0x24de2c385830e42 0x24e61d5880b028d) (w 0x18a2406c80d0285 0xeb4351c57d0d46 0x24f634e857c9277 0x1a7249fc2710dc9))) (q (q (w 0x15f4348c6910d26 0xa2a4a0c5610d3b 0x204432546058c0a 0x204622d864b8afa) (w 0x1fda4a1c72108f2 0x13ec2a7494582ca 0x25260df84be928f 0x1916278864508b5)) (q (w 0x24ea314c63f0c51 0xcec190494b81b6 0x253e2d186a4929b 0x17aa4a8c57d04a2) (w 0x8c435285eb8bf2 0x941dd49538afa 0x841984025876e 0x1a442b14955866a))))))) (q (q (q (q (q (q (w 0x99c12646918afa 0x25661ab895492af 0xeda4adc5eb0469 0xafa4aec025057a) (w 0x23424aac33112aa 0xf7421d495f87ba 0x1e9e3d787a692c3 0x10ea4b1c0db0285)) (q (w 0x10ea4b2c3170626 0x1a642be4967928e 0x25a623c845a8d33 0x12fa4b5c6250755) (w 0x17fc145496d85d2 0x11b401382ba8bff 0x1264235496f88d6 0x25ce245854e92e3))) (q (q (w 0x25524bac11104a1 0x574358497785ea 0x25e619d83450886 0x1222301c6030515) (w 0x25ee22d8461032a 0x1c4a4bec3dd12b9 0x24fe0888103127e 0x15f231bc63f0c6d)) (q (w 0x36c118494f929e 0x26063d3872092ff 0x1c724a1c9430e39 0xf544ae49819302) (w 0x12d402982f89307 0x253c1264985896e 0x1c744b48720929f 0x26262b98724930f)))) (q (q (q (w 0x240e2be890307f1 0x262e21f83950881 0x228a4c6c29d0641 0xacc1db48a38846) (w 0x26462458502931f 0x1ac23f1c7e30af9 0x514032899382ce 0xfe431886930b72)) (q (w 0x18c60a586e50206 0x40c4cac0650289 0x185414a8324932f 0x1a84063866f077e) (w 0x1856032857d10d2 0x212e032884b0289 0x14625d805104bd 0x1fd24ccc0650d61))) (q (q (w 0x10844b047f5884a 0x121e228848692c3 0xaaa154c2830551 0x5ac0d242ab8506) (w 0x12262288488834b 0x86a296c4550a59 0x5a40c0421b82da 0x132e22984ca8303)) (q (w 0x60a0d1c16b0345 0xa0c153418382d2 0xa9614182a4854f 0xf62224c16f0891) (w 0x109445f43d981ba 0x22be21088ae917f 0x1f3a4acc42312b1 0x108c3f947cf8b0e))))) (q (q (q (q (w 0x245e20989168fe7 0x2422441c16b1105 0xa1c1b74909850a 0x215e146885686df) (w 0x24cdc1510f3d 0x165c00045958b2a 0x163e2c780008b2f 0x22c8c5910001)) (q (w 0x169c02240018b26 0x29e2d680a6808b 0x5c22c9c5c302e1 0x177c11441718b8a) (w 0x169e2fe828a8453 0xb42145c6010515 0x1a942be42d18c1a 0x15f6350857c8b5b))) (q (q (w 0x16222e1c6a70b11 0x1a4c2da45898d52 0x16c634385b08b6b 0x16a2168c68705a1) (w 0x19bc02245a98cde 0x16ce31f85b2808b 0x16aa053c63f014d 0x17e42db45ab8bf2)) (q (w 0x171634586068b6f 0x163a2e6c68d0b99 0x1a342d3458f8d1a 0x177e33f86528b4f) (w 0x17fa2c8c67f0b21 0x199c00045f98cfe 0xa2e333828a8003 0x16522fec63d0c41)))) (q (q (q (w 0x18f430145958c7a 0x165e2fb85968bff 0x112622782890891 0x243a2fbc4211155) (w 0x213422d4601829a 0xf241e285fe8c07 0x1512306c3a90c0f 0xa5419845458786)) (q (w 0xebc09e83268c43 0x20ec31287e107fa 0x18f649e869f0afa 0x184231fc2ef1319) (w 0x18fc38b46539076 0x1422333c33b06ae 0x19be45c81c5092e 0x14fa33fc10712ad))) (q (q (w 0x23e2343c5a50d02 0x52c0ac86cb0222 0xfe408386e48d17 0x141a346c3ff082e) (w 0x12043f84693862e 0x2c446c46a188fe 0x1e941fc46a5800a 0x1a3c41d86a78aca)) (q (w 0x13da354c5a5127a 0x23ec0a247a58d32 0x22ae3098326909b 0x22e2487c10312c5) (w 0x21240a2495789ae 0x24824cec327131b 0xbea4cfc7c10c6e 0xcdc19889a1809e)))))) (q (q (q (q (q (w 0x44e08981a29347 0x1c8448c865d0af9 0x44c2c549a58e3e 0xc242ff88250ba2) (w 0xff401d829f052e 0xc8425084a707ee 0x1f8432e86370646 0x1c5438d857d0f82)) (q (w 0x165a01dc2ef0dfa 0x44e0a380d901aa 0x41c2b387ef07f5 0x17ea4d3c2670812) (w 0xa024d4c29f052e 0x120c3f849ab84e6 0xda44cc8322935b 0x102449049998676))) (q (q (w 0x26c64bc86e4935f 0x10fa1c0c0b10701 0x105c1af89b382ba 0x23f647e824e936b) (w 0x1944c6c98d0645 0x26324dcc93f136f 0x5124ddc065068a 0x3ec1fe49bd80ba)) (q (w 0x270608188f8937f 0x5940af86cb0dca 0x5444dd49c38296 0x271e2618720938b) (w 0x25ae2dd83cd12d5 0x15e24e4c6590941 0x130c3d249cb84da 0x1f042d081428f4b)))) (q (q (q (w 0x273e34e8564939b 0xfec4e8c37b1211 0x13044a049d387f2 0x199c32983f693ab) (w 0xd5c38b82ef06ee 0x275e14a83208ccf 0x27324ecc4290b01 0x1fbc1fc49db819a)) (q (w 0xfe431183aa93bb 0x277e1bb83cd019e 0x240a4f0c10307f1 0x18bc4f049e38206) (w 0x27964c2871e93c3 0x158422284c11309 0x18bc439868f0a26 0x278a4f3c3f90c66))) (q (q (w 0x27a638c89e386ee 0x1b941ff85810842 0x18424f5c2930826 0x130c31f82ef1392) (w 0x1c5c4c2871f088e 0xfdc31b864c8c23 0x2726177829d08b6 0xfe24f6c82b0e31)) (q (w 0x40c47c89ef91f6 0x27c60a581650d96 0x273e3898267139d 0x99c08389dd0ac9) (w 0x1c7c2aa871293e7 0x27de261894093eb 0x158413384c313e9 0x1c8434e89f58aca))))) (q (q (q (q (w 0x1b941ff87230a3a 0x104439289eb0826 0x1a542b049f98526 0x144c45c88730982) (w 0x155438f84470cce 0x14741bb89f30e26 0x19ba34ac71d0e46 0x1a5438c895d06ae)) (q (w 0x1b941c8839507fe 0x1c944f5857f0826 0x1a564fc82930822 0xffc1ab899f0e2d) (w 0x144c24e8560933f 0x19cc4fdc82107ee 0x147434086830c5e 0xf340b286ca8ce7))) (q (q (w 0x248c23b86730a7a 0x155438f899f0882 0x1c641bb89f30e26 0x104c372839507fe) (w 0x1c8c28e89eb0afe 0x27e414984110e4a 0x1a0e28e89ce8ce7 0x267e49e883b135d)) (q (w 0x1c5c34185550e3e 0xffc34a8673131e 0x104c3728391072a 0x1c9439189eb0afe) (w 0x240a339c2930822 0x1a563898683820e 0x278433449cf86ee 0x130c1ff833b09e2)))) (q (q (q (w 0x27844f8844093c3 0x1c844e785550e3e 0x15fc372872507fe 0xafc19b49cf86ee) (w 0x278617d804f0006 0x199c4e4871712aa 0x1a542aa871f088e 0xddc4e789730e3a)) (q (w 0x1b9420883ff0e32 0x153c23b857f0826 0xe544f5839b0ce6 0x143c1fc46678526) (w 0x20ec34ac5650cfe 0x169449e868f0fd6 0x1c4c4e7c10704ce 0x13c4307832093f3))) (q (q (w 0xd144c9844093fb 0x130c17789fd0676 0x1c5c4fc85550e3e 0x1b9439088d1131e) (w 0xedc14a854f08ee 0x134428349ff8afe 0x143c2b24a0184fe 0x15fc50084409407)) (q (w 0x1c7c2238810940b 0x1c744be8357140a 0xedc14a89ff12e6 0x1c941c883ff0cce) (w 0x11dc2bf84130822 0x27ac1cd86730a9e 0x145a333c293072a 0x1aa433a86738412)))))))) (q (q (q (q (q (q (q (w 0x44438986a9927a 0xddc2c0842313ce 0x25b44fe48118a3a 0xa744c284c1037e) (w 0x1c8438e844b08f2 0xa54306496d8e2e 0x111422489710c82 0x1f0433a86290a26)) (q (w 0xcec4b68457127a 0x57c21e84430846 0x204420484050dca 0x1c5438d87250a3a) (w 0xddc24d87230cce 0x20461bb89028c1b 0x15dc372839f0265 0x4ce07d893f0206))) (q (q (w 0x15e414084c1114d 0xf241d4439f84da 0x35406c831f1212 0x18a42d089cd028a) (w 0x24f441d83fd0f82 0x85411e8710914f 0x1b2c1cf8713049a 0xea2092c125029a)) (q (w 0x18ec2fc83c9052e 0x229c09282eb081e 0x1fac41d862907fa 0x169449e87c10cd2) (w 0x110c19d81331022 0xe1c37e87150e36 0x502092c55906ee 0x40c453439f9016)))) (q (q (q (w 0x52c1e4c15f0dca 0x16042118717024a 0xe1c37e871b0c1a 0x1c8439186670526) (w 0x85449a412586ee 0x183606389cc881f 0x4944f6463b8776 0x25b64b8871c824b)) (q (w 0xec31e8447052a 0x1c6438b837705de 0x110c21084230676 0x199c1498387087a) (w 0x496092844d0e3e 0x1b924f5c0c7077d 0xddc1e449fd8206 0x108421187190e2e))) (q (q (w 0x1c6c092814b0b02 0x1c8c14983870dfa 0xf26067896a824b 0x59436583771386) (w 0x27fe00f800892d7 0x1f04502c6290755 0x1b2c1e18a07819e 0x1c641bb83e71413)) (q (w 0x4941498a0b87aa 0x283606783aa824b 0xa7c507c2971211 0x111424e89e49423) (w 0x158c28989990982 0x1f0434786750c2e 0x147438b85a5127a 0x111428d8512893b))))) (q (q (q (q (w 0x1b940a788a693cb 0x1bf438d813304ee 0x1c641bb8293070e 0x17fc32a4a138e2e) (w 0x284c24e8724942b 0xddc1b486b104c2 0x110c45184210e32 0x24e224ec667087a)) (q (w 0x284e1e680cf02a2 0x494391849d0f35 0x2612092c2931416 0x40c2df449d899a) (w 0x1b9450cc065142f 0x27b64b589ec9437 0x286e0a5815f1435 0xea4250865d0c4d))) (q (q (w 0xddc177829d088e 0x28764b587188c4f 0x49639189ed0249 0x25b24f6c04f0011) (w 0x1c724b6c295053a 0x1f844cc4a1f888e 0x284a510c9950b7a 0x17044ca4a2380ca)) (q (w 0x1f0430b8998944b 0xda451086b09333 0x289e0a888f89443 0x57c37281030c75) (w 0x25ac38c857f0296 0x10f231dc57f087a 0x1ac2514c57f12d6 0x10f40a581670c2a)))) (q (q (q (w 0x1c642bf843b0676 0x199c39181251452 0x27744fa4a2b8e2e 0x261a4eec51d0812) (w 0xefc14a82b3143e 0x1a7c4e68649018e 0x277439285510e3e 0x15fc0af86e50206)) (q (w 0x28ac45187210296 0x18ec1b68a290e32 0x199c2bf843d0e46 0x4044ca4125824a) (w 0x57c35886e50c77 0x27ca4c3c14b02ce 0x11144b649dd8812 0xa4c505812493e7))) (q (q (w 0x27d626487f0824b 0x146410481ad00a1 0x261434f844510e6 0x9a4140405191a6) (w 0x1c4250fc2031417 0x21cc28c8215047e 0x234c4c2869f088a 0xddc21180510e26)) (q (w 0x199c21e84210e32 0x146149812507ca 0x1304514c69909e1 0x1c9426184f09457) (w 0xff4235813308ee 0x18dc39082950e3a 0x266431e84470cd2 0xbbc01d85a50f82)))))) (q (q (q (q (q (w 0xddc028871f089a 0x108c19d87190e2e 0xe1c21e84430842 0xa4c09283e50cce) (w 0x1461bb87188077 0x4ce29784d50ae5 0x26662d687bb1385 0x57c372840913e1)) (q (w 0x28be0678868945b 0x160421089990e31 0x122c4b7403b8076 0x28c61b683ba9333) (w 0x1412345c68b0dc9 0x41c34a4a3389a2 0x40c4ed46958812 0x8fc36586e50e22))) (q (q (w 0x10f40a5816502be 0xf94333803b0afe 0x271a01dc1250526 0x98425a871f0f36) (w 0x144c2b08565088a 0x18cc31788730d1e 0x1c94081851d07f2 0xc3420b87f90dca)) (q (w 0xddc01d83ff062e 0x40c20483f8824b 0x146c28e89888c5f 0x144c4f983248ccf) (w 0x1a7c3e088730c2e 0xd7435880650cce 0x110c19d835f0626 0x108438c8377024a)))) (q (q (q (w 0x1c5c01d88e70afe 0x2dc35241258e46 0x1a964cb86b08ccf 0x52c2d681670f76) (w 0x1b2a4c4c15f0dca 0x5740ac86b11446 0x1b942048630932f 0x20ec20183f88c63)) (q (w 0x1b94081893d114e 0x262438b48a7932e 0x82412d4125824a 0x21cc31949c781f6) (w 0x27ce0f6828093b7 0x2a609a80a90185 0xf0c4804a23826e 0x11dc3d7853c946b))) (q (q (w 0x28de28e84cf0a06 0x241251cca350e45 0x25b41d44a3b85de 0x135c226869f0c4a) (w 0x15ca4b6c03b09a6 0xddc4b64a3d8a66 0xc4c21f84210e32 0x21f24b6c03b082a)) (q (w 0xa544b8871d08f2 0x1f042d286170642 0xcec1ae82ef0e42 0x154421f871f089a) (w 0xa444b68a3d0afe 0x1c9401d84150e46 0x4941e187171472 0x28e622384a092db))))) (q (q (q (q (w 0x182a51fc2770af1 0x1074149460b8b2e 0x24fc37285790836 0x1664332441b8206) (w 0x19961ca88f0883b 0x23c607d81071265 0xff2499c6651479 0x14744a0493f8222)) (q (w 0x290e26185609483 0xefc1db80b10705 0x291e2aa8580948b 0x11aa524c2070501) (w 0xb4c2814a4b8562 0xb742824a4d85ae 0x81c2844a4f8a0e 0xf4006859694a3))) (q (q (w 0x1122529c3250642 0xc042504a558c82 0x177c3314a578612 0x290e28e8a428bbf) (w 0x11b252cc2e90645 0xefa52dc47505ae 0xb843ec42b98572 0xf0c51b4a5d85b6)) (q (w 0x1c8c18d835d024a 0x238421f4a378076 0xfac50386ca94bf 0x3641d74a078786) (w 0x112410c8909053a 0x20ec289851707fa 0x1a7c49e862510e6 0x101420085ff0c82)))) (q (q (q (w 0xa34160811113ce 0x1bf438a871b12da 0x1b944cb849b0636 0xddc392851d13ba) (w 0x15924f3c7230e32 0x208428b83f90492 0x1a7c49e88731076 0xbbc49f424987fe)) (q (w 0x24f441d8377127f 0x279e38c89e70e3e 0x265c4b6824911dd 0x15fc1bb89dd0dca) (w 0x1c8c18d851d13ce 0x92638987190e4a 0x1ea24f3c29508d5 0x1c8c28e843b0786))) (q (q (w 0x28ea530c03b06ba 0x1c7c53083ff06ee 0x297a51bc719146e 0x2986147872312d6) (w 0x2984531c3ff0d51 0x147438c855506ee 0x1c941248a370e46 0x28ec1ff8a6094cb)) (q (w 0x28dc532871f06ee 0x49251bc7190e4a 0x18c2530c96d085e 0x1c641bb8723132e) (w 0x18c453184428c63 0xddc5308363140e 0xc6c28e8a370afe 0x92438c87250e46))))))) (q (q (q (q (q (q (w 0x281e14e83a8932f 0x1c9418d863112d9 0x3ec2aa825a946f 0x15941fc871f04c2) (w 0x18c447783ff1486 0x28dc1bb85170412 0x1a7c43982490e32 0x1c8449e88211076)) (q (w 0x1c8c392851d132e 0x14741bb86a88c63 0x184438e46a987fe 0xb7416988d308d6) (w 0x28d422284430676 0x1c9428e83770a26 0xa3434f88730e42 0x15fc4cb87190e46))) (q (q (w 0x1aa4318831b14c2 0x92438c87250e46 0x1eec4e186310afe 0x12fa124c7190b5a) (w 0x6b412e4611835a 0x1324278463184d2 0xf5421e433d867a 0xea354c42114be)) (q (w 0x265e21d836306ba 0x28d614782d31489 0x28de14782b11489 0x28c2530ca350881) (w 0x286c4b64a31818e 0x108418d88ff0d62 0x49250dc03b0492 0xc6c50d896d086a)))) (q (q (q (w 0x59c35286e4824b 0x1084477814b02be 0x4943e085a10492 0x107c0af8a608d4b) (w 0xa3414783db0d4a 0x4961248421024a 0x2982124c8ef12d9 0x1b944f1871907b6)) (q (w 0x9241ff87f90832 0x1512124c1250636 0x9222a2c69f0d0a 0x123422542499312) (w 0x154426687d9130a 0xdec06589088d4b 0xfe41fd814306e6 0x1c6c0b186cb0206))) (q (q (w 0xfe24b6c14b0dfa 0x1ffc1ff841913fa 0x4942bf87c10c6e 0x924210871906ee) (w 0x2626352871e824b 0xddc092814b114d 0x1c6c12484210e32 0xc8a092c7230dfa)) (q (w 0x252425a42499092 0x11ac013818a9093 0x88c11d48a788da 0x286e24882928447) (w 0x29861f083d70525 0xae2525c48f1495 0x85438942b981c6 0x18c611f87110c62))))) (q (q (q (q (w 0x298e23582d512dd 0x25cc532c39b1195 0xc443cb4a678916 0x12444654797872a) (w 0x133c2814a69851e 0x29b624788ca94d7 0x29be26a886d0af1 0x29c604380eb028d)) (q (w 0x11c401182390315 0x16542e54471877e 0x13544e54a738302 0x974059822094eb) (w 0xb744654a7784b2 0xd144c94a79851e 0x1a7c43985129327 0x29f6085890894f7))) (q (q (w 0x153c53fc47708bd 0x154426a8a3e9503 0x2a0e1018504947f 0x141a542c5510b01) (w 0x261425b830b0372 0x2a1e2a884cd096a 0x2a261ff89c30885 0x15fc389868d132d)) (q (w 0xfdc17484b511ae 0x1f042d086371512 0xd74465848b0896 0x29a401d8291099e) (w 0xea346c377024a 0x294a4cbc28f0522 0x17fc14b83af013a 0x29ca529c6410c86)))) (q (q (q (w 0x644008822d05e2 0xebc22f8321013a 0x145c5298449053a 0x13e4278855f0a26) (w 0x100420486e512f2 0x1bf438a871b07fe 0x110a0c8c33d06ee 0xc5c18984f11326)) (q (w 0xcf62d286690982 0x12d422286310a31 0xfdc17483f901f6 0x273c345455f86ee) (w 0x15fc2aa88e70e26 0x29b401d833d0abe 0x21cc0c886370b42 0x185c314869f0c92))) (q (q (w 0x11dc2d286690f82 0x1a3439089971196 0x157e24d81250e4a 0x13c429183411211) (w 0x44438943418ac2 0x441a084c111ae 0xa741d7845f0136 0xba42af871d0896)) (q (w 0x21cc0c883f907ee 0x185c31486370c92 0x1f0434f86690d1e 0x232c39084770b4a) (w 0x126c37e871b0d1a 0xddc3928997024a 0x25f445882bc8023 0xb5c21089970916)))))) (q (q (q (q (q (w 0xc2c18689608323 0x235c4c387128683 0x11dc3e0833d0b42 0xc6c0c8872111ce) (w 0xb5c01d84630682 0x10844cb8a451196 0x125409280110e32 0x232c52282d70322)) (q (w 0xc6c00887190842 0x12da008c997024a 0x146c28981bb088a 0x1fe426985790ae6) (w 0x26120c8c5510076 0x146c28984d5088a 0x644146848f0a9e 0x49418d869f10e6))) (q (q (w 0x6461bb80110aa2 0xfdc3eb82e90979 0x13542a4857307fe 0xff219ec3770aa2) (w 0x1c4c25e810705d2 0x28fc53a81bb0dca 0x12f626a85510af2 0x15bc1fc88f10dc9)) (q (w 0x82425e83ff0832 0x15442a7851b0a2e 0x18dc439833d06ee 0x64422587c10d3e) (w 0x18520c8c011024a 0x1ac421088e70296 0x1fe44b0833b06be 0x291400882d70076)))) (q (q (q (w 0x64438c89970842 0x23843ec433d824a 0x239c13d8578897b 0x154401d87f909a6) (w 0x1ac41a286148abf 0x10640a586e512da 0x28d44b0844107fe 0x168431b855f0582)) (q (w 0x64438c84210f82 0xcf425e8721024a 0x106a008c9970022 0xcec4eb41918afe) (w 0x106e281846b067b 0x12f61ff84091361 0x12f451d850d0ac1 0x2694334868f09e2))) (q (q (w 0x1c8426182ef0b4a 0x11dc24580110e3e 0x1c944cb81251196 0x14362108a44897b) (w 0x157e14a829d0e32 0x116c2b7c4771195 0x111c34f86490abe 0x4438f84bd0e3a)) (q (w 0x27f225ec997024a 0x270c21e461592f2 0xbbc1bb83fd0322 0x12f43fc80110e3e) (w 0x258419e8a448323 0x13740c887190842 0x1f042d086170c6e 0x4438f82ef024a))))) (q (q (q (q (w 0x12f43fc803b132e 0x106a0c8c125091e 0x279c190433d89b2 0x28ec1fe83ff0c2a) (w 0xcf4390863706ee 0x12f40c887c10c2e 0x44226871f05de 0xa544a68960867b)) (q (w 0x108452584710ff2 0x1f0430b833d0e32 0x4438f82ef089a 0x6460928191097a) (w 0x13944bd85df0995 0x116c25082cb060e 0x185c32486590642 0x157c3e0869f127a))) (q (q (w 0x15640c8871d088e 0x1c7c1778997097a 0x49429b871b0022 0x6461b989d08023) (w 0xb2e1778a850e3d 0x29aa19ec377140d 0xfb4504441b91c2 0x11c61ee871906ee)) (q (w 0xcf2008c011024a 0xcec28341258d46 0x13960d68258897b 0x50a2afc1c90aed) (w 0x13642ba45df819a 0x18c613386948c2b 0x2552345c2b308d5 0x116a346c33105aa)))) (q (q (q (w 0x1fd414a871d088e 0x4441fc46958662 0xefa458c36d0fb3 0x23423d8c2b50f62) (w 0x4ca478c28f0a5e 0x263c1598a450722 0x89c29641338aa2 0xa4a4a6c5130a32)) (q (w 0x27b419b496d8a5e 0x25e615987f50f62 0x51a4c3c0af04b5 0x2c41df4993818e) (w 0x25e64c782b312f2 0x28f24d2c1110291 0x26c62a8829309a6 0x29124e8c51d0a7d))) (q (q (w 0x279e14789d7855a 0x11724f6c5a70c11 0x5120bcc48102f2 0x36c0a3448181f6) (w 0x281e174833493fb 0x62a504c29508b5 0x28fe11f8a3d803e 0xa02525c30d116d)) (q (w 0xb5c1984a538402 0x1e8617a87a094d7 0x222a539c2f50661 0x1244491488b869e) (w 0x25da544c29306aa 0x19941494977851a 0xcda332c4cd14ba 0x268615987f51342))))))))) (q (q (q (q (q (q (q (q (w 0x141a545c2ad1345 0x7241404a8d8406 0x2a461018507151f 0x86a549c30d1191) (w 0x2c44c7421b8bba 0x17761598425077e 0x2a5605a80ad1255 0x2a5e23582e112e1)) (q (w 0xeaa54cc4d90af1 0x1441fe4a9b86ee 0xcd419b82e90566 0x2a761bb83a880a3) (w 0x16e441d837707ed 0x2a7e38c80cf028e 0x2a5c550c51d1301 0xcc439183c3095e))) (q (q (w 0x1c5c4cb88050846 0x20e438b4aa38022 0x268c5288aa30022 0xec46182e105aa) (w 0x20142118441136a 0x1c940088717132e 0xddc49c4a5182ba 0x57c21f4939819e)) (q (w 0x265c40284231547 0x2a7a552c0110e2e 0x22f448f86cb07fe 0xcc4174833700ba) (w 0x105c01d844105aa 0x265c4028423154a 0x1b2c0a880110e2e 0x20142118441123e)))) (q (q (q (w 0x1ac40088717132e 0x2a7e552841714a2 0xfdc553c623075d 0xab438c80cf06ee) (w 0xcd419b82e9052a 0x1c5c4cb88050846 0x2aa6365803b0022 0x1400e83830771)) (q (w 0x1c6242ac2ad10aa 0x20142118855145e 0x1740088717132e 0x10d40ac86cb1552) (w 0x105c01d8a9f0296 0x21565288aa507fe 0x1132528c6a31539 0xa344b8833105ea))) (q (q (w 0x1c8c45c8aa0953f 0x265c40283dd0566 0x2a861e180110e2e 0xa545508a510e31) (w 0x107c1468857062e 0x108c220843f0786 0x4438b8997100a 0x2a7a528c8550e4a)) (q (w 0x201421189810566 0x1c8c0088717132e 0x11d4046892c9303 0x19bc2268507153f) (w 0xcdc19882f5061e 0x2a944ea8aa0954b 0x22f4391851d1302 0x201421183dd07b6))))) (q (q (q (q (w 0x10240088717132e 0x294442a86e50e4a 0xddc4f849818786 0x26044f8c71913ab) (w 0x215437287250812 0x15bc391498194a2 0x235c38f8a430d2a 0x24f438986491042)) (q (w 0x102439089cf0d3e 0x112c4b286e50e4a 0x215420f830d0fea 0x265c40289810876) (w 0x15be00887170846 0x112c20488d713f1 0x1c5c4cb88050fea 0x192c34a49cf8022))) (q (q (w 0x140c23b89cf0e3e 0x259439286e50ade 0x10ec42a841f061a 0x108c4cb88051302) (w 0x93a2b7c0110e2e 0x15bc4f846958fd2 0x2154372840914a2 0x1fe44d8456f8e4a)) (q (w 0x10fc0a5893890ab 0x1c641f586cb0786 0xb5419b805d07b6 0x1c5c4cb88050846) (w 0xffc48249818022 0xcc41bb82e91302 0x21541ed82d50e32 0x1c5c4cb88050846)))) (q (q (q (w 0x2416238856f0022 0xa5438e84471285 0x2014211833700a2 0x1740088717132e) (w 0x57c3728103028a 0x108c3fc843f0296 0x4438b8997100a 0x18dc2d687bb0ade)) (q (w 0x14623887230f82 0xa34238c2d51345 0x108c482871f00a2 0x4438b8997100a) (w 0x241613a857a80a3 0x1fe426b85030a8e 0x265c40283e91186 0x250e00887170ade))) (q (q (w 0x108c1598a9f066d 0x28744cb88050a0e 0x135c21f844d1172 0x108c01d87f910aa) (w 0x1c5c2b78997100a 0xee4a187230022 0xa3416a8a5d1345 0x108c028803b1287)) (q (w 0x4438b8997100a 0x279c4f4403b8ade 0x106437287f907fe 0x265c402803b0876) (w 0x15bc00887170846 0xee26c8a8c8023 0x15e42bb84d712d9 0x15e2028c49104ea)))))) (q (q (q (q (q (w 0xe6c149456f84ea 0x14413a83110aea 0x2a0a028c2dd09f6 0x146028896d89b2) (w 0x1c824c0c5490ae9 0x265e0088585151a 0x161439084db1185 0x26c600885830e46)) (q (w 0x1b941c8897d13e1 0x25940af83ff0526 0x265c4d884410876 0x1614390848b0922) (w 0x248c00885830e46 0x265e00885850e42 0x133c38c86270e3d 0x1c841e188c307ba))) (q (q (w 0x13042c187230b0a 0x265e4cb87248c4f 0xa8414c883b13a5 0x40c4ca884b0b72) (w 0x52c0af86e50812 0x21da14cc6fd0e36 0x1c6438980d1020e 0x1b2c4be82690e22)) (q (w 0x1b941408243047e 0x10f41ff84130722 0x1404245871d0532 0xf941c3833b0e2e) (w 0x1ac42c1872311c2 0x1c844cb836306d2 0xa8600887250b0a 0x1c7437ec44d114d)))) (q (q (q (w 0x10f4282829909a2 0x153c11f839b0406 0xf941c385850e42 0xa8400885830e46) (w 0xcec47083690d62 0x1c942c28721132e 0x271214cc0110e2e 0x1b2c37286b10206)) (q (w 0xa860b2815f02ce 0x10fc389c3e90ff1 0x134c2b949978882 0x15444618547086a) (w 0xb2e16582a089a7 0x1c8c14c8717132e 0x18fa4d8c0110b0e 0x25bc38e833d0c26))) (q (q (w 0x1c5c2a8871f089a 0x15342c089c58e32 0xcec1e182db07ba 0x1fe4165843c939f) (w 0x161c39189cf0e2e 0x10f2165c0110e42 0x1c7c2b482ef0542 0x161c39185510a9e)) (q (w 0x33448a49d38022 0xb744e9858093d3 0x1c8c4d889cf0596 0x4438b87210b0e) (w 0x111c30142cb8532 0x1c7438f829d067a 0x140c23b848b09a6 0x230c1ee84d70e32))))) (q (q (q (q (w 0x15b42a744d38786 0x10ec3fc84910a06 0x134e38b899709a6 0x1a142bd851b0a85) (w 0x265428385bb04fa 0x1ac445e810309ae 0x57c0b387190dca 0x1fe421f814b12d6)) (q (w 0xf0c391847705c2 0x9f426c850284fb 0x20ec490898884fb 0x1ac408189950b72) (w 0xffc3fc84150dca 0x10ec0a5815f02ce 0x1c5c269827d0882 0x241213ec2cb0532))) (q (q (w 0x54c4dc44d389f6 0x9dc38f86e505de 0x134c4e285770cca 0xe5c1ea83e70d96) (w 0xd7419d87170786 0xda435888e10822 0xbbc4dc44d386c6 0x15ec2b985510e3e)) (q (w 0x1ac419d871709f6 0x104421e814b06d2 0x197a301c8e10a5e 0x180c2a7465f8c2e) (w 0x15ba301c8e10a5e 0xbbc38f89370aa2 0x57c37281031442 0x10f40a586030e46)))) (q (q (q (w 0x9f4470841109a6 0x4438b82990596 0xa6642689ae84fb 0xb2e081884d1241) (w 0x168c12744d380ca 0xa4c18b85028adf 0x199613f85068c07 0x1c64482c3771459)) (q (w 0x442c1872307ba 0xc5c4c8868c926f 0xf7449b843f061a 0xd5c2c187231186) (w 0x9f400885850e42 0x116c3d18142926f 0x1c442238295019a 0x280411f871f1346))) (q (q (w 0x122c38e866512ca 0x52c2c1872308ee 0x1b9408181650d96 0xd5c49b844102be) (w 0x1c9413e85850e42 0x9fc28446658022 0xd5c49b84410cca 0x9f439285850e42)) (q (w 0x275437246658022 0x189450647a382be 0xddc49bc9c30b76 0xd3438c86cb087e) (w 0x230c1ee83ed0ff2 0xf0c332827d07d2 0xacc496847492cb 0x215426b844d1172))))))) (q (q (q (q (q (q (w 0x25ac38c83d5117a 0xd5c21f81670cca 0x1c8c13e85870e42 0x250c3fc801112ca) (w 0x1c8c2c3872106ae 0x199413e801112ca 0x279c3d18718925b 0xffc13e892d0fe6)) (q (w 0x24b421d86650ff2 0x11d401180e492cb 0xacc11f844d077e 0x4ce47881330bba) (w 0x11144788a3f08e9 0xa5433e8339129a 0xff41d7828b05d2 0x20ec33a86250796))) (q (q (w 0x16e42dd8407126e 0x270c3d180cf06ee 0x1c5438d81330e32 0x161c39183870ab2) (w 0x40c0b286cb100a 0xd5c390815f0dca 0x24b43f9801112ca 0x230a099c27d0cca)) (q (w 0xa74429427d869a 0x1c92332c717019e 0x1c6e2c2867d8ffe 0x189c2268a630e39) (w 0x1c5c2a685030836 0x1c841f288c3085a 0x109c21784210e36 0x189e00881330afe)))) (q (q (q (w 0x135c2b985470a05 0x1c6c39086270e4a 0x10bc213857f1186 0x151e0998011085a) (w 0x151c39185830cf9 0x15fc0088427085e 0x10be09984230266 0xba41778a6f0e3d)) (q (w 0x1614392857f0542 0x4cc00884230e2e 0x1c94099857f0ffe 0x15d2150c0110b0a) (w 0x27bc4b14547838a 0x1b2c388814d06ee 0x1b940818243047e 0x1c6415083ff0832))) (q (q (w 0x442c287250842 0x54433242a18266 0x90c35886cb00ca 0x1c5c221833b06d2) (w 0x10bc482848b0e3a 0x1c6421182a10e42 0x2a3a217c1330842 0x80c28485050862)) (q (w 0x10a42158a908c4f 0x4cc3928627085e 0xea217c2a10e42 0xa84390842f00a2) (w 0x287201dc1330afe 0x4cc01d87230842 0x1c842c18725109e 0x4401d87230b0e))))) (q (q (q (q (w 0xee07a81368023 0x146295852913e9 0x22099c10707f1 0x97a150c0230162) (w 0x7f40f4442f8366 0xce41a882fa8a53 0x14ae133856686a3 0xad41df838f0f69)) (q (w 0x12144fa4627917e 0x147439b46658906 0x42c08785948cfb 0x105c20982928e2f) (w 0x132a3d1c43b0e37 0x14742894307860e 0x7c0f0818a90a7 0x22fe0fd81e683c3))) (q (q (w 0x20f2482c18f03d5 0x7aa41eca9d06ee 0x15e2496c1e90372 0x33c42c49378aa6) (w 0xf9420d88c290b3 0x141c25685808837 0xe061c78380895b 0xe3e14e88ab0679)) (q (w 0x26aa455c359087d 0x18a454d494d8402 0x25ae0a686e692cb 0x262604b82e51251) (w 0x264612e80b304b1 0x21c24d8c1c10a0d 0x40c0a249b9820e 0x2716532854e9387)))) (q (q (q (w 0x232a4e7c2150a29 0xa841df49d3892a 0x7ec43149d5876e 0x27c6057800893df) (w 0xcda43ac875066d 0x62c23a47b38f66 0x27d610a822e8317 0x11d2449c8930499)) (q (w 0xacc0c549f98566 0x6360c68222941b 0x5de0bf81771101 0x1ad250ec2150e65) (w 0x85428b4a2183e6 0x28fe22584b8945b 0x27b614189ed0549 0x24aa528c5db03b1))) (q (q (w 0x1ece15988b50f66 0x297600f802108e9 0x299614687d11515 0xd5449182d7066d) (w 0x82c132824a86ab 0x2a0e20988048497 0x16cc43f4a8f8882 0x169c30e834a8b67)) (q (w 0x2a8626e8578953f 0x1fe2552c27d132d 0x9f421f4aa9855e 0x23160b988c49557) (w 0x2ab62c785c90305 0x4aa440c0551101 0x1452082c1050172 0x18c35b4aaf888e)))))) (q (q (q (q (q (w 0xa741924ab180de 0x2ad61a284f89567 0xeaa55bc06f10d1 0x4043764ab981b6) (w 0x40437b4abb8e7a 0x134425b4abd8e8e 0x2b0608186f6957f 0x972561c0db1229)) (q (w 0x272a562c4b70392 0x6ec0f249cb8aa6 0x194e3298322958f 0x79c0f2804b13fd) (w 0x2b26110825a93ff 0x27fa565c22104ad 0xc8a566c25d1322 0xe6c2994acf8c1e))) (q (q (w 0x2772568c5790aea 0x6ec12d49dd8a3a 0x296c15d425f84be 0x2b5614a847495a7) (w 0x14ca56bc26f14ed 0x13644f747b78f6e 0x69c44d825c95b3 0xaf4147838295b7)) (q (w 0x1edc2984add877e 0x2b7e41d88428f6f 0x2b72570c4d110c5 0x238428448e391c6) (w 0x2b8e014888095bb 0xc8a190c2ef0641 0x28dc1494ae585de 0x10fc18a813695cf)))) (q (q (q (w 0x15343454ae9882e 0x14743624aeb8bba 0x10f4473841e95db 0x95c0578aca95df) (w 0x2bc62238730815f 0x1102579c395083d 0x11342374af58786 0xa34147841e88df)) (q (w 0x10f257cc8ef15ef 0x39257dc3ff0786 0xa4a57ec3bb004a 0x79257fc35f06ca) (w 0x13ca580c1bf038a 0x1fe42bc4b0388f2 0x2c1e2458504960b 0x2c263e086170645))) (q (q (w 0x1740f34b0b85de 0x2c3e470843a961b 0x15dc2bd857f12cd 0xbbc1fd45778ff2) (w 0x2c461b3829292cf 0xaf24bec42112f9 0x2c4e1c18a45000a 0x28a62c284c31451)) (q (w 0x128a58ac2e10931 0x1f9c0ee4b17833a 0x2c6e24782929633 0xae016802b0fe1) (w 0x108c1ac80750669 0xafc18689a2963b 0x15f258fc57f12aa 0x1b3a3d6c4470f5a))))) (q (q (q (q (w 0x1b32590c749079a 0x2752591c737079a 0x12624eac003004e 0xa441b54b2585ba) (w 0xddc1fe4b27851e 0x2cae177878a9653 0xe0a596c04d03c9 0x61c4314b2f8726)) (q (w 0x724599c1e51663 0x6d43e94b358376 0x2cb659681e88fa7 0x2cde146891f0fc9) (w 0x2ce61ab83691561 0x1cc22efc14d0bbd 0xf544024b3b88f2 0x22f42204b3d887e))) (q (q (w 0x2d06037872a967f 0xe025a1c0cf0d99 0x109445a43818762 0x263e212898e916b) (w 0x22ca53ac55114e9 0x160c34d48b38b0a 0x22a62c288a88d37 0x1ec251ac2db1469)) (q (w 0x10944f347b1884a 0x29be2a88a6e93cf 0x250a4e0c14d1381 0xa4442b494385b6) (w 0x268621289a090af 0x2992308c5550c21 0x10943d94a65884a 0x1e9e2c387a68f67)))) (q (q (q (w 0x1992480c5831201 0x114c028466588a2 0x5de0b4817680a3 0x21f2350c4510d41) (w 0xf844f34b458b0e 0x215e211885687c3 0x1a92521c5871485 0x109431346a5851a)) (q (w 0x2d1e223845c8c4f 0x63a262c4c50fe1 0x117a5a4c02708ce 0xbbc1c7445f853a) (w 0x1d9c14e8784871f 0x2d36258844c9697 0x11b62368a5b0931 0x1e4252dc10707f5))) (q (q (w 0x8a25a7c78508f2 0x8a610782630176 0xdba5a8c5570b01 0x99c34d429b8536) (w 0x2b4e569847496a7 0x1dca5aac2ef07f9 0xbbc2534b578a3a 0x2d6e19d863e96b3)) (q (w 0xeea5aec32b00f9 0x1408c4b5f8726 0x50417782488233 0x2d862108a468493) (w 0x144a5b1c55315a1 0x1edc30a4b6586ee 0x105c45e461589b2 0x40c20489de96cf)))))))) (q (q (q (q (q (q (q (w 0x2dae02d81cc96d3 0x1e3a29ac3930a69 0x102437c4b6d8a3a 0x2dc617483fa96df) (w 0x1cb25b9c0cf1535 0xe6c4e94b239646 0x125416e8a6a93a7 0x2dd623c853e94d7)) (q (w 0x165a5bbc3f50a31 0x166207ec0ff01fa 0x22ca5bcc6050a4a 0x95a2c6c8a90b1a) (w 0x15d25bdc26b022a 0x155425b4b7d8aa6 0x1ede3db8b7c96ff 0xeec1e082d5116d))) (q (q (w 0x22de1e68a9a8783 0x12da3dbc1c50f6d 0xddc4e44b7d838a 0x160c34e869a9393) (w 0x2e062e087c88d37 0x2e0e3af817d0e55 0x2d0a4e4c4471391 0x15444474b4381b6)) (q (w 0x2e162a98258911f 0x16ea5c3c48b114d 0xe3c39f4b8990e6 0x15ca1c7c7450e86) (w 0x15343fc843d0afe 0x9ec28285490922 0x15342bb4b8b84f2 0x140a5c6c5490922)))) (q (q (q (w 0x2e3e2a7857b0866 0x14145c8c27f0879 0x140a5c9c57f0ad2 0x152c5c9857913b2) (w 0x140e5c58b8d171e 0x238456e827f0885 0x230c2a7852f0ada 0x110a4ecc50309ae)) (q (w 0x13ec2bb87f904f6 0x230c4ec85490922 0x8ba281c50309ae 0x111c0be8b17113e) (w 0x9b45c24577842a 0xc0c1c58a14913f 0x145416381970912 0x117423084a70a32))) (q (q (w 0x111c0ce857703b2 0x179c32e87ab1006 0x85411785e30cea 0x2324012457782fa) (w 0x276659680089193 0x1b520dbc1b716d5 0x167a50ac0db019a 0x674399459f82fa)) (q (w 0x15fc4ea4b6b8e4e 0x2e1608186e893ab 0x244c1194b8b8222 0x1b3c067873e9227) (w 0x1b34067872c971b 0x33436c4b8f942a 0x2b943954b9382fa 0x1f143e44b958e66))))) (q (q (q (q (w 0x5f40964b9783b6 0x1ad43a180cd00c6 0x1f9c191412d8d9e 0x18c5cb47e783b6) (w 0x294652885ac972f 0x15f25ccc35b0a11 0x1bc1934b9b8b0a 0x8ca5cfc29d173b)) (q (w 0x4042ef4ba181b6 0x7660cc81d89747 0x2d9206fc0df0011 0x1bc4d24ba5888a) (w 0x2ea647d862e974f 0x28b25d5c0690b29 0x11644fa4a2d86ee 0x16b434085eb0a7e))) (q (q (w 0x11c0e644598b4a 0xbbc3bf4047809a 0x1361928323053a 0x1bbc5d6c417123d) (w 0x7f41404baf87be 0x16141a287a49763 0x1a5634a83fa9767 0x103e3968b8f081d)) (q (w 0x4d2580c1871601 0x18c0a24bb587fe 0x2e5a5dcc111176f 0x14742b14b97833a) (w 0x225dec4c31777 0x2d5c4e74bbf822a 0x1ce039886e939f 0x79a437c05d140d)))) (q (q (q (w 0x197425141b5836a 0x2f0603b81e6940f 0x162a5e1ca5d15a5 0x281c5cd410d821a) (w 0xda42834bc58986 0x15be2b785ac978f 0x2f2621183590881 0x2bfa5e5c111129d)) (q (w 0x2f36220843d0826 0x10ea5e7c9b5123e 0x5cc11a4bd187fe 0x127c1fd4bd3818e) (w 0x55c4d545678ace 0x2f560b981e482af 0x26aa5ebc3571235 0x90c5c74bd982be))) (q (q (w 0x1dc42d0879f17b7 0x2f2c12685830be6 0x7dc0ab4bdd8222 0x99c377840f17bf) (w 0x1cb410a811117ba 0x78e0b981e297bb 0x5225eecbdd0e7d 0x2f8e1278be18fda)) (q (w 0x1dc40808583129d 0x1cfc0ab82430dde 0x1bba5f2c28104c2 0x2f9436a814d17b2) (w 0x2f740a581f7042a 0x11025eec73f0e5a 0x35c2c54be595fe 0x2fa61a6891e97cf)))))) (q (q (q (q (q (w 0x24825f5c1c30261 0x7c0c7492191f6 0x2fbe402843a97db 0x253a1c5c38b0a59) (w 0x1cfa296c2150202 0x1e7a5f8c72d042a 0x2fce44385e90b42 0x10f25fac49115b9)) (q (w 0x4da5fbca5f07ca 0xf9c57f43998732 0x253a5fcc43d087e 0x7142bd4bfb842a) (w 0x2f7413a877297fb 0x2ffe2c38b7497bb 0x4040b2814b081d 0x2f74140815f0dde))) (q (q (w 0x1e7a207c73f03ee 0x16845d14bdd8f76 0x118416384889803 0xc5c1494c0388ba) (w 0x142a435c50710d6 0x20cc1174c059312 0x221634288849067 0x8ba5ccc2071731)) (q (w 0x4f411a4c0782ea 0x5d44fa4c0983be 0x116422486430b32 0x1da424d8bcb04ca) (w 0x8542d685eb0e0a 0x16660ce876c88b3 0x13ca084c1090219 0x4242c9410d8986)))) (q (q (q (w 0x92c604817b02ea 0x168c2f585db12a2 0x34c5f341098b5a 0x5ec0ba88da8497) (w 0x230c5e449f58336 0x1ae421181670f42 0x17403780630eb6 0x1d3c2c181088f43)) (q (w 0x8543b987050ed2 0x90c5c788869797 0x1cb42f8859d17cf 0x1cb410a811104a2) (w 0x2f2e3968bcb0ee2 0x1a7c22c8873139d 0x11665ab87730b06 0x5223eec4230fb9))) (q (q (w 0x2f9c39649cf97b6 0x4444e785bb0b3a 0x1cb422c87710f42 0x1c645e5819d0eda) (w 0x16b222cc40f0e7e 0x7c4028495b92b6 0x2014461844080a3 0x230a0f8c413082e)) (q (w 0x273e21f8441082e 0x1462479c8f30e7d 0x14521c5c5150716 0x19040b884490a42) (w 0x1ae0358baa9797 0x22aa4d9c3691365 0xe5443548ab82ce 0x2eae101876e90d7))))) (q (q (q (q (w 0x2f2a5edc5c10291 0x301c117859502fa 0x35c069819d0336 0x254c4a886750bd6) (w 0x209a0cdc93d0b5a 0x8c45c7820302ca 0x20dc2f8859d17cf 0x4440cd85870ede)) (q (w 0x1d3c3b487050e5a 0x11144484c078ee2 0x1544266888f0aea 0x9440cc819d0eda) (w 0x2f9a447c7eb0cea 0x301c130888f0bc6 0x4440cd85870ede 0x1cb438287690e9e))) (q (q (w 0xd5c284419b8ee2 0x2fc40cd8718911f 0x66e22c840f0e7e 0x166222cc7f90879) (w 0x1fac0a482510f42 0x221c2f485e30b42 0x8540888243171e 0x152c21e45998e5a)) (q (w 0x1cfc2cc819a8f43 0x12ea0cdc40f0e32 0x16660dc840f838a 0x141c28484db1435) (w 0x22441b08b109123 0x22462238bc486c3 0x146250dc0630d71 0x2f742d64b11888e)))) (q (q (q (w 0x107620e84ca97bb 0xd9e24683670a11 0x2b423dcc4790f71 0x19642534be789aa) (w 0x195c6014bf1927a 0x301e03787c89807 0x1a9244ec2ef1139 0x1292604c7f90852)) (q (w 0x230c21e486f90de 0x30361b287f89817 0x273a5fcc16317f1 0x1bea607c41311c2) (w 0xddc28b4c118a3a 0x305602e88689827 0x1f160a387c503bd 0xeba60bc4050c09))) (q (q (w 0xcca60cc283050e 0x203c4b14c1b852a 0x2b7c2dc4c1d81b6 0x307e2e0896295bf) (w 0x17d2610c3c31535 0x2b6c0084c23853a 0x7240e08b06984b 0x30a61bb862e984f)) (q (w 0x21a2615c07903d5 0x1744fe4c2d80c6 0x30c603186ac985f 0x69c0fcc1f903cd) (w 0x30d603781469867 0x304e49e86751825 0x1b0207ec0fd0c09 0x1364283460580c6))))))) (q (q (q (q (q (q (w 0x20560be8814986f 0x2a662bf826f1531 0x1d4a61cc57f14ed 0x270a61dc2871476) (w 0x4044e64c3d8f76 0x5f458c8ab2987f 0x2adc55d89cc9633 0x310e0ce89509883)) (q (w 0x301a622c8210c61 0xcec1914c478b82 0x312e08585fa9893 0x46208bc117177d) (w 0x1408d41198006 0x444393411b8006 0x31364448788977f 0x77a1f9c3f30645))) (q (q (w 0x5a40ef48139026 0xa144ce4c4f82d6 0x199427c4c518506 0x17962f2823498a7) (w 0x6461fd819107f1 0x3e222fc17d08bd 0x1d8a62ac395073a 0x146262bc7610986)) (q (w 0x1fc262cc21506ee 0x1fc638587790eaa 0x159262dc1c90a09 0x85444946978d2e) (w 0x31760e484b69127 0x2b5262fc51d14f5 0xa6c1d64ad582e6 0x6744ba429b8756)))) (q (q (q (w 0x43c17983fc92eb 0x2b460e28ad085e7 0x25d2630c17d168d 0xcf43bf4c638b46) (w 0x9d430a433d8ec2 0x2dde5bb84a68c2b 0x2b4212fc57f04bd 0x512568c2810486)) (q (w 0x30f431c4c658202 0x1e1c2818788987b 0x40c4dd4c678f16 0x2ee435f49bb85de) (w 0x2ee435b4c698e8a 0x1e1c5ba878898d7 0x2dd43a44c6d8efe 0xa02637c7430e8e))) (q (q (w 0x26e437c4c7182c2 0x26e63a487890f22 0x31ce39e87cb0ec1 0x31d63a3819d0f0d) (w 0x1d1a63bc06f0e79 0x53c4dd4a219442 0x1f244e186e89377 0x2f9e13a8be698f3)) (q (w 0x1ab263dc1011449 0x2af40f986b50202 0x31fe06d888698fb 0x2fee2c2826717f5) (w 0x285a43dc87b12a5 0x1bbc35c8c8180c6 0x32161008a0a9907 0x3112643c209113d))))) (q (q (q (q (w 0x270c2dc87eb1076 0x1b3a622c063029e 0x1ae2644c6d3180e 0x301c35a4c2d985a) (w 0x12140b48aac9917 0x2ab60f984f903ba 0x29c2646c1110e91 0x1ad2538c7bb0b56)) (q (w 0x2ac44344c8f80c6 0x33c03181469923 0x23e403186aa9927 0x2edc35c4c95828a) (w 0x326603789c2992f 0x1bea64dc6fb0ece 0x327637087731382 0x159264fcc570ecd))) (q (q (w 0x32863b9877116ae 0x328e0a288fb12cd 0x4c409a839d0185 0xe760ad8a488263) (w 0x154c30ac5030c29 0x25360ad894c994b 0x2fae139827f17d5 0x141a653c1110e95)) (q (w 0x26864d087f5061e 0x50c03181110d69 0x31ac39e4ca9828e 0x32ae480878e98d7) (w 0x32b63a5819d0f15 0x25c2657cab70ec5 0x2a5e1598a97146e 0x1e2462688910f19)))) (q (q (q (w 0x632658c7910f06 0xefc3338223004e 0x32ac3c6418d8776 0x32ce15983be8ccf) (w 0x183243ec5a510f9 0x11e443e460d8222 0x32de15987b4996b 0x2f9a65cc5c118f1)) (q (w 0x2d7c2994be78aa2 0xc3c4d14b5f912e 0x32ee15987f50a0e 0x13da2dfc0630b7d) (w 0x311437c4c5398a6 0x31163c887490d86 0x2aba65ec06318c9 0x1dfa65fc78716da))) (q (q (w 0x2ef63c08785177a 0x1a1a660c2670d35 0x1f540ed4cc38a3a 0x80c62d82808fab) (w 0x25416f8034998b 0x18c437c40358122 0x1e6a663c7490f22 0x8ac5a14cc984e6)) (q (w 0x22ae21188aa9687 0x32da581c5871605 0xa3c5fa4cb7884a 0x27d60b689f497eb) (w 0x10720aac155179d 0x1554562441d88a6 0x7c621181f088a7 0x1eda46dc16d11b5)))))) (q (q (q (q (q (w 0x54453847b78aa6 0x2a5e2128a9694e3 0x29e2562c58318a5 0x16143d242db85b6) (w 0xd8610283608f4b 0x29e618b83110a15 0x2f3e3c68cbf0f01 0x1e343b78b6d1199)) (q (w 0x19d44fd48cd8dba 0x183c55949fb9076 0x18c517460f89f2 0x314e35686c7145f) (w 0x130c52181230ac5 0x32540818c52997f 0x1dca629c5ad0f76 0x1dc264acc531202))) (q (q (w 0x28be36186df145e 0x32043554c95992a 0x325a665c3cd0d8e 0x1eec065834701fa) (w 0x7cc2d68c2d14e2 0x1dbc1e783d100c6 0x1da43a786ef0d72 0x325466586d50e0a)) (q (w 0x314c64140fd945e 0x57c0b381650e0b 0x33c4924c2d8296 0x43623b810c98a7) (w 0x1a6626186991605 0x2c0e220898b07dd 0x1a6c57dcafb1201 0x3256590873e9907)))) (q (q (q (w 0x1bbc665c4090d35 0x9843b9877104e6 0x333e08386fa999b 0x2dbc3a483770d05) (w 0x2c0a341c6f90f22 0x3346220850b05c2 0x2d3a5bdc21d16f5 0x28ba669c87d1202)) (q (w 0x28be36186df02a2 0x2bb44808a270dc1 0x4c407d87a916ae 0x262c1e1841f16f6) (w 0x16844748441087e 0x54435f498b8f82 0x291c64e87a50db6 0x10f266ac33b01fa))) (q (q (w 0x6921ccc4130732 0x10c24f85c90b9a 0x76c0ee83fb0306 0x20144778ab107fe) (w 0x45c00583990526 0x33545bd813101f6 0x13e427b848508f2 0x6e4517898b0676)) (q (w 0x23a4123822b0386 0x20ec334828103da 0x16842be8803127a 0x169434088cd0f82) (w 0x30b41408201185a 0x4c60a886ac8017 0x3f434d84090d8e 0x1f042d08c9d145e))))) (q (q (q (q (w 0x2e134800a81fb 0x18c0c1c14f1385 0x2a2e4c6c50df6 0xcec562400b847a) (w 0x99422086d10d92 0xf0c59083cd078a 0x266a132c9011906 0x1b14370874b019e)) (q (w 0x5445dc426584ca 0x1b5435c873f0b9b 0x80451782651317 0x30b414081ed119a) (w 0x169434086690016 0x3f2132c7c10b42 0x3f6132826104e6 0x16844a68c831939))) (q (q (w 0x1a0a4cdc2610f82 0x3f4666899b04e6 0x8f40058c2d04ca 0x3f60a686fa8017) (w 0x2492132c14d0ded 0x247c220499b829a 0x249c0a68130945f 0x1e6a382c7050263)) (q (w 0x249e616800b0382 0x72466883690e09 0x30b43cd89271992 0xf9c52f400b8016) (w 0x2a3cdc43d0e0b 0x1b62005c23f047a 0xf3422086db16b6 0x1f2c19e49278786)))) (q (q (q (w 0x31cc6268927071e 0xcf60e78ab103b6 0xe3e21e889717f9 0x1fe43f9880508e1) (w 0x23a419e89278822 0x1f84401869f0c4a 0x1f042d0898b0afa 0x7744938ab0867b)) (q (w 0x23a419e846d02e6 0x8042be8803089a 0x8f40f6838f17ce 0x2c61682810f6e) (w 0x2c427800b04ea 0x2c0a005c23f185a 0x2aca19ec44108e2 0x23a419e4471868a))) (q (q (w 0x11041718928867b 0x1db41e686da85c7 0xe7e081839e91d3 0x11b24c5ccd31955) (w 0x9fc0f24ac5830e 0x16042368b038962 0x410d4b5b830e 0x1dac1e686d88003)) (q (w 0x2ee628e86e08437 0x11e429f8b57079a 0x1a044668cd30436 0x30b60b2821b8b4a) (w 0x9fc43481a71619 0x30b43b886df019e 0x5940a5800b0022 0x1e141338bbc985b)))))))))) (q (q (q (q (w 0x1b7455e88f8977b 0x33c61f4c838ede 0x1dc436f87490df2 0x57c0a58c2d0436) (w 0x2d4c370421b82ca 0x2da43724c2d8d8e 0x1c6436587230e4a 0x42372c44d158a)) (q (w 0x59410d86e516b6 0x1dc210dc00b02be 0xe9c4b446838d06 0xf343638925088e) (w 0x23543e68508874f 0x12c03e82fb06ae 0x61411b84db04ae 0x7940f38a471662))) (q (q (w 0x9ec0ff8167034e 0x27bc2268a5c830b 0x21740df81ab00fa 0x1b960f281e9165a) (w 0x1b9459884d116a1 0x440c281ff02ce 0x216210dc21b0016 0x1b843b38b4b00ca)) (q (w 0x1b841e687730d8a 0x7dc50546e58ee6 0x113423649ef8022 0x86c4f74b5b830e) (w 0x7dc4d549ef8016 0x32760fb8010987f 0xf346164cab8016 0xffc34e8ca11642)))) (q (w 0x9844c583c3087a 0xa044f782730d06 0x1a0e10d8cab047a 0x61c2c08b4d03c9) (w 0x446558683158a 0x2cd400846838016 0x86c34182030502 0x21b8016))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(5,999916777302392879),(8,1425454),(12,109962371203209),(18,999917878962176135),(21,2028448957263792763382466160500745),(26,53198639705774138227523718),(29,66498926812497295967461516),(34,128451098641342737766514699),(35,1062952877964779659),(38,100953940049923780578500622),(40,20771641895413477735140884063891873826),(53,14942159963120948363279),(57,8523395675534191108231),(83,129660319644891343849947155),(84,544757697290703330278909321356),(87,6936818044912077586583),(98,14832328853),(111,968358042658816138),(126,1134992876326101017),(130,85837127663781805736271891),(132,21270183481367067735327128900281384994),(134,111229772163813712088358960),(137,1012721393541574235948188811274),(139,102814874558598),(140,10470252679),(141,12483518599),(146,576517383058546767),(150,4665414768478992427858285438558240),(152,85772108693537),(153,1558296054108479517),(170,122056328028305),(171,11812446361),(184,1819509228529057826),(187,255045873673483133110011969546),(188,13208413748962376736809),(192,10846928735012546469894),(193,157232109068302),(194,74962293146652470731464865),(197,8523413684433464967302),(198,569519521424225354402068021398),(200,856684733725530249477381898246),(205,117660227911766),(209,1342104577880973322),(210,1342130966965346314),(218,1058442681200525451),(219,39216972464638635146480076287477153930),(236,1360181098931675174),(240,100067437764751),(241,792729753094307879),(248,1121517817142968477),(252,96218677125262),(269,9298276027917355376768),(273,837770147146154130),(276,15790935377091301187609),(292,32341717509545088444973070),(293,14351864157160289263626),(303,122608097312922),(306,1080949679992348697),(318,136903761993935),(325,14794739153262386675778),(332,37782879821990900248297486),(333,56826586155608937123874756305851858950),(336,116009685147786),(338,12027664488512367419398),(339,12027736546106405347334),(340,12027736550504451858438),(341,12027736550504854511622),(348,8523395679932774801543),(357,3948017606372419149838),(360,127243279833567804797796360),(365,138555176919241),(369,67103057626868087918829708),(377,190222692925451),(387,1639378441600868433),(400,1504261104783188038),(414,614088989837314325567086264472),(416,136903627743435),(424,579423041480217957366827696266),(426,1085489569880154254),(432,136905372631185),(435,1085494517279621265),(439,247614305056154502556540813318),(448,14564352151),(453,112443752373287389384572978),(455,76473708675605931410989216),(460,8191313738812502548620),(462,132503768899729),(463,1544752266320461838),(467,3992222699487768239618355856416927579409702944),(480,8191349782456284315798),(484,1292599619347955737),(492,999917329071677587),(496,136903627759817),(505,12322843919989092868110),(519,1126029113016328362),(525,1121528814138884313),(526,37480832969660159670681634),(535,9224430485583491883162),(548,194620672491619),(553,1058470169796755610),(556,1139532766012571808),(559,108202698242195238399959087),(566,1117024664487215270),(567,1053969871657287846),(568,100949475365900790123339790),(576,157240564908046),(579,13282160193960348811304),(580,13282196226605859799080),(590,76473782548158868056817868),(598,8892389111500186714283),(606,132506990280785),(610,18777556488058129388781529378379333666),(613,1639378441600868428),(617,3948017606372419149841),(626,1126029112076886194),(641,16980582641),(646,118761685942470),(660,96218408689806),(661,114852675792881974466011165),(662,576493741612130333),(666,16913440979),(674,119305602539624),(675,1139548161054310577),(687,1139548161054712028),(691,7708172342585058639872488351555610),(695,576493741612023834),(699,2434166483349566530422012729810991),(702,3473536),(708,1819525176280154224),(709,14351864145614343323654),(710,37783101309053563100954672),(711,14499438098204019736582),(712,14647012050793696149510),(713,1747451634491129890),(714,14942159955973048975366),(715,15089733908562725388294),(716,137454725710001),(717,1878033483897847834),(718,3449143),(719,3837386676579804241942),(720,3514655),(721,3547451),(722,3383424),(723,14499591248083033849922),(724,3481873),(725,3547409),(726,3539072),(728,3449113),(729,583941158771317946707411031906838733004810),(730,3416349),(731,3547421),(735,576486592974372881),(736,2351232),(737,1801510777770672240),(738,3187015),(739,229255959691314),(740,10552672603039532548143),(742,1288061932175302673),(747,166578159271950),(749,3547439),(750,1040450275608486035),(751,1288059731944095769),(752,3383607),(754,16624574905800796888285198),(757,3547447),(758,3121467),(759,2744635),(762,13208332681418425950255),(763,968389382498779286),(764,14647165200672710262850),(765,2028448957264014187361744988487686),(766,3318097),(767,14942313105852063088706),(768,3210003717241516040217),(769,8892375600151817486536),(770,1080943082922696719),(771,122408203798455938494070850),(773,12064467880474358923270),(774,83021718315040),(775,2596428235152164041324071425015822),(776,129207784521915),(777,2810191),(778,16980590833),(779,3514703),(784,999913480378728519),(785,2842967),(786,3449175),(787,968387729405624455),(788,3514711),(791,190223900885021),(792,114860719424489438734409757),(795,3514715),(797,10551893426970166534161),(798,4722758341122505392198),(799,12322906983028797079631),(802,316946806196426614562297086022),(804,3449191),(805,2941056),(809,1562793056464879630),(812,3416427),(813,4280131072690821414986),(814,3481963),(815,2974031),(818,2535600816102142132265419658395682),(819,1135043461646254168),(821,1666400589724663858),(822,3481969),(823,1117025214175772872),(825,203421664575570),(826,3416435),(827,1044962122311188519),(830,1116992771535577142),(831,1414199006430904349),(834,3449209),(835,70376865300584),(837,1044962122311327951),(838,69521425959608685430431946),(840,576529479565672508),(841,1085489020191482032),(842,3394534208924291514394),(843,15938563409164618137660),(844,38690238458684245478793264),(845,68727597662268),(847,3440768),(848,299613227610234533880162320418),(849,2809984),(850,9335137998013806002377),(851,63145348132532910933272062195906871378),(852,132505916858528),(882,5111736737223424314328506623270944),(894,1053969871657156782),(898,8892330563606123118745),(905,139104932831449),(907,1823994135250690054),(909,14832697501),(969,196819561537603),(970,196819561537571),(971,14832836817),(972,1360113478899417105),(973,1085489570752233625),(974,2941231),(975,157234122457110),(976,1121531012289626272),(977,999917878492332189),(978,563012083009585200),(979,544999334170386520),(980,70376865300568),(981,3481959),(982,576519583088295974),(983,3088512),(984,972895730972352647),(985,1040449725315334286),(986,8191331766408306016398),(987,1139547057784578225),(988,4722911480553876881456),(989,3547423),(990,1058448728514674830),(991,11142297321521979711530),(992,3506304),(993,2547840),(994,1734183115005916004366),(995,1288077326143643680),(996,157234122457102),(997,11142315338119512449038),(998,136355079839911),(999,13577348635934796931113),(1000,999917328803635350),(1001,9224435015571264102539),(1002,1771099123350495248398),(1003,139105000128683),(1004,190221686292539),(1005,103914385932346),(1006,132505648357536),(1007,188022327394326),(1008,3481935),(1009,2744448),(1010,1085489570484134048),(1011,24181431311148993462222862),(1012,2842939),(1013,3416379),(1014,2580767),(1015,3121499),(1016,72539681625894416395173928),(1017,139102718124192),(1018,1040449725382910154),(1019,139102113759385),(1020,16980353224),(1021,15906341024),(1022,1139548159443697824),(1023,139104999932064),(1024,1040432131049119914),(1025,3481903),(1026,14228791503),(1027,2810167),(1028,157783609884694),(1029,2810143),(1030,3247018808625516986390),(1031,157783609982998),(1032,70374918905882),(1033,576486593645559822),(1034,4722830383871055749134),(1035,1544761063621574670),(1036,1508754259519782934),(1037,96768768458891),(1038,16979976352),(1039,1040432131183337622),(1040,3416445),(1041,6715335502891617730614),(1042,14315123807345938333762),(1043,16979984544),(1044,16980361403),(1045,2048215),(1046,1139548157229023386),(1047,1139514072368496794),(1048,139100771664026),(1049,2213875031463086604326),(1050,18136064257745605194104854),(1051,1414163272303042586),(1052,2048207),(1053,3416411),(1054,414379550068752410),(1055,8523395679382549422222),(1056,8191322757010028044430),(1057,190221686333466),(1058,1135022013384884302),(1059,139104395960529),(1060,137454725906634),(1061,2951834874649145196561),(1062,190767415115790),(1063,16980517024),(1064,1135039057694302232),(1065,1666400589724794962),(1066,1139547060938899656),(1067,113813212414112),(1068,3247018808625516978190),(1069,130303940485286),(1070,132505044115622),(1071,13208413754460270542886),(1072,8191327264458348347539),(1073,1117025214578606256),(1074,1035913683047768091),(1075,1035930179346415643),(1076,70370891841550),(1077,1085489020795486384),(1078,137454725710013),(1079,896335691500381770113010188303),(1080,94905289007684416478355482),(1081,3449203),(1082,70730351734181270345859210),(1083,3394592755169422950422),(1084,203963098349590),(1085,75564800543952635607572502),(1086,70376865202264),(1087,381132868086438622483239765877504878977034),(1088,16616688715103144019930474951534026758),(1089,2170465435547780508135207559380998),(1090,1896143544818540660),(1091,170428262178838),(1092,9150422825756194070571),(1093,132505379938511),(1094,1139548159443116093),(1095,132506722099376),(1096,563012083009773610),(1097,270248416926547994),(1098,1666385743700254775),(1099,16645005529),(1100,1139548157295632477),(1101,12685009038),(1102,13355929156954645553199),(1103,139100771729578),(1104,1135020363916157006),(1105,132505916866767),(1106,1139548161054572731),(1107,1044962122311057582),(1108,14020088508102268911676),(1109,14765645969),(1110,69521425950599287017750662),(1111,118211393167510),(1112,190229672329275),(1113,13577366650333239574576),(1114,1040449725315760270),(1115,1540297598852866070),(1116,9150670557827942711496),(1117,134704738697416),(1118,14564384972),(1119,132502896590990),(1120,132506990534832),(1121,16711885004),(1122,100615380688935),(1123,999917328468066454),(1124,67103537422388229521866887),(1125,1135044010866049236),(1126,931007081019907730490600194160),(1127,14832787602),(1128,9187577558973267247304),(1129,1941664),(1130,132505044336838),(1131,1062978719843958971),(1132,8486326530506415587462),(1133,247607957310063223078670909446),(1134,8191327264458348429462),(1135,14228807835),(1136,16174973137),(1137,569519521387313862849040892038),(1138,8191322725120096723079),(1139,122060287877280),(1140,8634040080387332194393),(1141,137451504222362),(1142,13208377720165357658150),(1143,122060556279968),(1144,9335174029561080512725),(1145,963872585308356635),(1146,819734300642893839),(1147,819750799357165583),(1148,1288077324331466777),(1149,2842911),(1150,2213875024315052933134),(1151,122060556312721),(1152,8389599320),(1153,70374918864922),(1154,8486322025257252274310),(1155,84628054184646193696653329),(1156,247613398214211335395356065798),(1157,127007620407462),(1158,1292566082363932698),(1159,1288077325875019805),(1160,1121518367436062870),(1161,247718872373968910),(1162,247725469443735566),(1163,8855437073259412701341),(1164,13356005721448725102666),(1165,1121528813870252208),(1166,414371851607998486),(1167,14564294809),(1168,1292591923102081053),(1169,16175136976),(1170,1288061931168702486),(1171,76473192166772418574647456),(1172,62871522110311706454532236),(1173,1040449725517127830),(1174,11745411214),(1175,576504186167099418),(1176,188569935560726),(1177,9335178537559157080281),(1178,247725469443768342),(1179,1139540462862303419),(1180,396364598112100366),(1181,576509136654090262),(1182,3408000),(1183,1558304300445851707),(1184,576529479565672540),(1185,9335137990867584409801),(1186,16980238489),(1187,9187577559523492823249),(1188,1126030214742950090),(1189,576509136654090295),(1190,1286289),(1191,576493741612089370),(1192,576493191252230170),(1193,70372435574806),(1194,69521425946094587946287304),(1195,76473708761179823231574216),(1196,132505044336775),(1197,576490992228941846),(1198,69521425955105635693084872),(1199,9187577558973267239112),(1200,136903963369680),(1201,1288077325875019802),(1202,235851150450710),(1203,1558304301116940314),(1204,13208413754460270772294),(1205,819740897712545817),(1206,16980517096),(1207,8560329705974331457736),(1208,9150666051479267770566),(1209,1121530463808970968),(1210,1414189110826254383),(1211,71032878404550149388493005),(1212,8523395679932775006415),(1213,7302553858654636807934968194465862),(1214,9187514494833246453960),(1215,170430141227058),(1216,9335178538108913000636),(1217,69521425950600936554086600),(1218,9224435015574619799756),(1219,9224218816399394660499),(1220,70427603630808318149271692),(1221,76171477301772560941129816),(1222,2951834876848168452110),(1223,1040450275608510671),(1224,1126003273486385299),(1225,157240296472590),(1226,1288072926284955665),(1227,1139547609822265504),(1228,75264524642109967228846280),(1229,1288061930967343126),(1230,2914918868503589240846),(1231,576529478961455133),(1232,72846414748457629229113520),(1233,8634076139976448901318),(1234,157234122375182),(1235,4722929492201660964893),(1236,16617114724944771795730637837180223498),(1237,11812470941),(1238,20106865608529699711243525526577807394),(1239,1558314197728223261),(1240,132506990543037),(1241,1085489570752209041),(1242,122059549286545),(1243,2951834876848168452113),(1244,777502516148493539412450148399),(1245,508965587066789905),(1246,157239759601690),(1247,190225914150986),(1248,157236001480729),(1249,157232310493198),(1250,1135044010866090200),(1251,1126003273485410331),(1252,3948071662766114136143),(1253,139104060407995),(1254,70370891874326),(1255,1121518366965891229),(1256,1693423837025083496),(1257,623997044472088255702203302088),(1258,1130522268155568263),(1259,8191327264458281705673),(1260,792729752825905286),(1261,3039579),(1262,4722929499349023416349),(1263,544986138285391897),(1264,4746653366775841286068112920764616),(1265,70374918905885),(1266,203426094669906),(1267,118761685901513),(1268,247725469443760142),(1269,999917878962077719),(1270,247614002861602096447494873094),(1272,98416425255046),(1273,12617777201),(1274,247607957310063223079140941863),(1275,4722929496602325114972),(1276,1040455773166624934),(1277,126035239624321693385457746),(1278,1288077325875019790),(1279,792729753094414482),(1280,132506923434145),(1281,114852675792873177769017395),(1282,1932092624492707862),(1283,1914089222441812010),(1284,1612398074985767010),(1285,12550799520),(1286,69823804979453883109982342),(1287,2028456387322359833842423351623686),(1288,247614305093061503154592694290),(1289,4464503924086947323918),(1290,117657945169943),(1291,70370891898894),(1292,576504185160441873),(1293,963849490866233359),(1294,1053942375476846643),(1295,16174768288),(1296,8855274904080005603375),(1297,66498742345056558871937164),(1298,576504185160417297),(1299,1288077323928805393),(1300,563012083009781840),(1301,1067423488015138896),(1302,1666395639640449079),(1303,999913480177057945),(1304,999917878961135639),(1305,132506923630768),(1306,122060220801225),(1307,1040453574210543817),(1308,1630362445917511754),(1309,576519582350196815),(1310,100067236438159),(1311,1062978720112394410),(1312,576529479901216860),(1313,14020088512500718198876),(1314,999917878962192582),(1315,15772401851),(1316,132503768924305),(1317,121510599155912),(1318,132506990485703),(1319,132506990485680),(1320,576487143736950822),(1321,12617777297),(1322,222108463186019),(1323,1630361895557636173),(1324,1504313881341321230),(1325,1558296053571608605),(1326,127008760782983),(1327,1085489570752659616),(1328,136903762043084),(1329,8560329705974532849870),(1330,1053960524197863574),(1331,9298280541963484373208),(1332,1135044011470029001),(1333,8855486620552499159242),(1334,9298280536464919527625),(1335,139103993299146),(1336,130869503854043088608698382),(1337,8670969628123868012742),(1338,139103993299131),(1339,1126003273486483626),(1340,1085495068377850032),(1341,70376529608786),(1342,247613398214211335395356139526),(1343,1612416766616059942),(1344,108208048433055081739894822),(1345,121510062317725),(1346,16980467934),(1347,1139543212648317134),(1348,1121528812595175628),(1349,70730351770212816748380361),(1350,16175169744),(1351,8191349783005838442653),(1352,16174940320),(1353,121510196502728),(1354,1040449725315375251),(1355,9150666051479267893455),(1356,1139543211842961595),(1357,188022394642454),(1358,188022394642502),(1359,277328795044833386145847509058),(1360,1139548159443837116),(1361,122060556337309),(1362,9335174019664603373728),(1363,1562796904956870678),(1364,1139537714150498503),(1365,9187478468785476329632),(1366,2256059431077121500592624726825006475894964675693590429702),(1367,1666395640982986802),(1368,113259361722383),(1369,12322888959833724805134),(1370,111225898279992691517685777),(1371,576504186167099414),(1372,1540279456911474743),(1373,927843788289327131),(1374,1080966175620202523),(1375,1126032413766205610),(1376,131951865233435),(1377,391843407506702350),(1378,9150666051479267631279),(1379,103915661418662),(1380,9224218816401273733266),(1381,6936818044912077586578),(1382,9224218816400871252138),(1383,1661872248267030542),(1384,1139548157295984793),(1385,8523413693231168536710),(1386,127008760193063),(1387,1139548157229056170),(1388,1139547061341700271),(1389,1126002722925133966),(1390,132506722140336),(1391,157786093314074),(1392,1117025214511497392),(1393,136123913954124955811270482328714163101705),(1394,1504261104783187982),(1395,8523395679932775039180),(1396,8191277710015483584660),(1397,9187519004480523329683),(1398,1134986279055695888),(1399,9298158931028374454428),(1400,1035927977034801206),(1401,1135028616696529052),(1402,122059750637657),(1403,138553297805468),(1404,1135029165378240668),(1405,999887086596071517),(1406,67103352950441142543122578),(1407,14228791441),(1408,130307631538351),(1409,9261323995720942141601),(1410,1139548160517537980),(1411,1121528814205984944),(1412,576504738070741006),(1413,576519581544865806),(1414,96768768688143),(1415,1085489570752692436),(1416,1666390692912054322),(1417,569519521424225368697598492872),(1418,136355549880537),(1419,13355929156955920621615),(1420,255041945181199821217651351566),(1421,1121524415823773900),(1422,113813010899089),(1423,5091464235976343886985853390094470),(1425,9150548930945954291766),(1426,136355549880529),(1427,1080981022584717456),(1428,190221350682650),(1429,1135035757279961163),(1430,96768768655499),(1431,16443400338),(1432,74962293209700666021634215),(1433,74962293209700666021634218),(1435,1085489569477165209),(1436,132505177284623),(1437,8486321995566612815926),(1438,8191345279956504141984),(1439,999917328736551072),(1440,927841582420713487),(1441,83568722632727),(1442,1855549574514278488),(1443,1612347497450889254),(1444,128106460790951),(1445,9298194954321929101383),(1446,16846184619),(1447,9298276032309361516649),(1448,138554170392762),(1449,14020088512499308519453),(1450,1558304300445851674),(1451,1135024761962668118),(1452,1630361895557521450),(1453,9150666053128870617263),(1454,7711635318310874202246),(1455,1117027412662214806),(1456,15772344507),(1457,1139547061005811899),(1458,203417436569687),(1459,121510599254173),(1460,563016479713501209),(1461,8633913996085943459883),(1462,1135039055613829232),(1463,1116978477884440669),(1464,190229135458330),(1465,188022394642457),(1466,13872528070710125273191),(1467,111838994239001603929882651),(1468,2535590908651896467661003906416674),(1469,842273747042017427),(1470,1126029114626941098),(1471,1062978719843836074),(1472,70372703862798),(1473,8486430115490425069607),(1474,102265050841115),(1475,9187564043226314096814),(1476,3039519),(1477,12483526683),(1478,963872585039691799),(1479,117659959230487),(1480,122060556402865),(1481,8486186851289478258711),(1482,100953939941889616323723278),(1483,3947868970543292350481),(1484,132506722099345),(1485,28455182449),(1486,1504245711217672239),(1487,12322888959833657655343),(1488,170430141227046),(1489,1288061932712206361),(1490,203424885801047),(1491,1288072928097067030),(1492,157788307865629),(1493,117659623358550),(1494,121510598779033),(1495,995414824928854044),(1496,103365838373009),(1497,4612194984014454849553),(1498,6936696433977169379421),(1499,1288055334098911249),(1500,1134990677102207000),(1501,14020102025499160444988),(1502,63143441561285573687386459014936616989),(1503,102266795638811),(1504,932341891634380939),(1505,8523413693231168536719),(1506,563012083009732650),(1507,132506990280849),(1508,118761148645521),(1509,8195009592078263245186414760230946),(1510,999917875270754449),(1511,916151800548483178192161341490),(1512,122060287901789),(1513,1396207703839662130),(1514,96768768688167),(1515,1121528813870244016),(1516,1441949),(1517,70370489188366),(1518,70372703862806),(1519,11745337497),(1520,173174826385422),(1521,2213875024314650247182),(1522,999917878760439953),(1523,16980574443),(1524,119311039062169),(1525,97317316411540),(1526,126456052375695),(1527,999920078052557007),(1528,576519582752784426),(1529,32439284269078),(1530,136905372541104),(1531,1121528813266370720),(1532,122060555886737),(1533,4612194957624565014554),(1534,1139544860908814513),(1535,1693419988130340967),(1536,1932076679426187289),(1537,1010267275345448851108805279782),(1538,596758433233548811791408177292),(1539,1288072928097067040),(1540,9335137998014812758222),(1541,1121518367771558048),(1542,139103053684881),(1543,9187564038278176047261),(1544,1134992876125462556),(1545,70376529518642),(1546,78623671582742),(1547,123315045737121698873409602),(1548,188022327369750),(1549,936862535503691847),(1550,391843407506702362),(1551,576508584750481434),(1552,188031051685910),(1553,108202661326189092844003375),(1554,1126002721515749422),(1555,136905372786877),(1556,190223900925981),(1557,932341341542989959),(1558,940910597939593495228709298200),(1559,1288108114348269600),(1560,702640709861343247),(1561,102816082436238),(1562,1288072927291637782),(1563,139104395854000),(1564,1004406083547480234),(1565,1053912687723536451),(1566,190767415140366),(1567,11745362077),(1568,62266542601580736218923030),(1569,4722848400468722704410),(1570,623996740063539201693241507887),(1571,576504186972528672),(1572,1504317179809054734),(1573,2028448957264014187361745592467462),(1574,9150639005139001606187),(1575,166029410197518),(1576,355821206349496334),(1577,10551929455767185498137),(1578,8154420235271450837128),(1579,8855491110951476633678),(1580,1666385744035799095),(1581,132506721951920),(1582,1126029114627039402),(1583,576529479901134930),(1584,13208350699117684908079),(1585,1950117466483343407),(1586,1288061931168702478),(1587,1053910490579599466),(1588,86446830016421184703684640),(1589,86445796998753055089745952),(1590,931005871798913197878790750314),(1591,931005871798895159291025457210),(1592,103365905424529),(1593,747786513489713412628992614414),(1594,8855491099955487432747),(1595,927843781712404495),(1596,1288131758478589966),(1597,4722722299677948223505),(1598,72542412068313880431288347),(1599,170430141259831),(1600,576486592974397457),(1601,708174245916458613843268861984),(1602,12550668433),(1603,139100771663923),(1604,86445796998757451055759384),(1605,86445058939803186149720080),(1606,136351925075995),(1607,837748699420811279),(1608,7600707147086575173654),(1609,10551929449170115698705),(1610,9150548933144977547322),(1611,86446091957475162175307802),(1612,1288072927291637789),(1613,86447494189286429072678944),(1614,1450030),(1615,9298240005716868702286),(1617,3948017606372419125262),(1618,16980517051),(1619,138550948364315),(1620,10552375358860546015254),(1622,9298212957725321977899),(1623,72543149811958446926594070),(1624,623996742056138889707700732024),(1625,8523395679932774998166),(1626,576527280341049432),(1627,8523373161384681005198),(1628,837755301188075534),(1629,596757829619396427690647609520),(1630,10551803348380549357585),(1631,7707632599821088315953015448379419),(1632,563016480049291293),(1633,70377133777000),(1634,16175136928),(1635,7708172398804795360006698150396024),(1636,16174547101),(1637,68727597400093),(1639,1134992876326314011),(1641,76171477256680489104580696)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500260,get4 s2500260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d0c36c8c530de5 0x314c37c46838ed6 0x1a763b886df0e92 0x7dc0c38ac70501) (w 0xcec57a87a693df 0x2b1e23c84f90a3a 0x1b82132c2650db9 0x2b1e1328ac701fa)) (q (w 0x2f3c3c082250d41 0x1e94263870b0eaa 0x1a6c29f8c6d0ac2 0x25745e485c90a3a) (w 0x2be457783870722 0x110421e833b07fe 0x1a3c33a85a10786 0x24f43e0898b0d02))) (q (q (w 0x7b410d827f0b4a 0x1b0c0a98c808ac3 0x158436f86f914a6 0x1c7a2b0c27f04f2) (w 0x1c8c392871d0d32 0x28d414946998e42 0x239c220843d0826 0x2dec0618ae88e3b)) (q (w 0xf541ed81b90526 0x1a642b0826b0e3a 0x158610d81ed04fe 0x1bcc0318cbf0289) (w 0x11e429d877f0d7a 0x1694347868113a2 0x27b229dc7c10b42 0x25a400ac45d002a)))) (q (q (q (w 0xf3c27c8ab5068e 0x2d3c362844707a2 0x1df43c587850dc2 0x19242d286690a76) (w 0x28c443443478d3e 0x1b04223806314f6 0x14ee5b687870f02 0x7cc35e8aed16e9)) (q (w 0x1a041e1853b068e 0x57c0b385a51316 0x1b0a34cc14b0746 0x57c0b386f91902) (w 0x86c0a586990e3f 0x158600885611416 0x158234cc1510d85 0xffc21e4561948e))) (q (q (w 0x7cc35e49d18d36 0x40c12449ed8f02 0x95c05a89fe8493 0x79411c82370776) (w 0x262c1e1821b03ee 0x2d62b081a704d2 0x16424f5c29513d5 0x5140a3809b0196)) (q (w 0x10c0d1805d0b9e 0x246425181e70296 0x111c26181a70502 0x1b7c3c481f704d2) (w 0x1d5c3c8878d0f06 0x1eec32c80b50e1a 0x73c12385ad127a 0x10e11e8a470ac2))))) (q (q (q (q (w 0x2d63a18bbd0de5 0x2d456383470a75 0x1a3c1e1871d0402 0x442d2898b0cd2) (w 0x10c10d83a303ee 0x68e13f81ed047a 0x10c0d181f71961 0xd1e0af871c8347)) (q (w 0x30441df80c71335 0x111c4b48347052a 0x330c3c586e10e96 0x8f410d84790a7e) (w 0x169434085ad0f76 0x262c1e1869f0c92 0xd1c05a453b8086 0x2d61e185a50d1e))) (q (q (w 0x1bdc263840d1281 0xf3c10783470d42 0x1b745e787470a7e 0x1d543c78b6d0f0e) (w 0xf0c05a853b0e16 0x24f44c586810cea 0x8f4021821b0b4a 0x295c1c68b78816b)) (q (w 0xe36133852b0ac6 0x11ec1c68bd90df1 0x1dec3ab870d08fa 0x169434784470986) (w 0x11721c6cb9b0cba 0x128c0cc838d17aa 0x130c22387ab0cba 0x1d243c48cb11736)))) (q (q (q (w 0x2d43c8878d0f06 0x1b0205ac0430346 0x1bda0d1cabd132a 0xe3637b82671996) (w 0x103628e87af18dd 0x2edc35e44c78086 0x147429f847910ce 0x16b43dd814b02ce)) (q (w 0x1bca295c5a50d02 0xdb414a885f13ba 0x5cc11c83bb077e 0x14ac00881ab03ca) (w 0x2e6c66987ab0786 0x10c05a821b098e 0xe343a344c784fe 0x13c21c6c043098e))) (q (q (w 0x1e5429f84f900a2 0x1bca028c4790f26 0x30b41e880511982 0x110421e833b07fe) (w 0x1a044c583c3047a 0x1eac33685a50d1e 0x10c1c6840d1736 0xc9c42f875e80a3)) (q (w 0xefc1748295065e 0x1740b982390972 0xa040f381e50392 0x14400881f70356) (w 0x112c5cd87e10f56 0x2d41c6898b0786 0xffc34d40518436 0x14437b843d04ce)))))) (q (q (q (q (q (w 0x10c206898b0786 0x6ac0f34051871a 0x1740318725071b 0x59c3628101028a) (w 0x296a206c14b04fe 0xa040dd84b905d2 0x234c1ff84f903da 0x1034220843d0676)) (q (w 0x19a41e187bb1076 0x169466985ad127a 0x1e3c5a7874b0df6 0x2d4021844b00a2) (w 0x52c0b381a280a3 0x334c1e1871c816b 0x68e10d805102be 0x18c220833b14e1))) (q (q (w 0x7b44c585ad0786 0x57c61f82810022 0x1b74139894d0d82 0x14602881a3047a) (w 0x22f420b80a915d1 0x16b42d18cc68153 0x68e41d85a50d1e 0x10360288043127a)) (q (w 0x30fc36185cd0021 0x57c11e86df129a 0x1d242d687bb081a 0x1ab2021c0510086) (w 0x14635f8aed197e 0x10360ee817308d9 0x1a3c0a2805103e6 0x16b42d285db0f76)))) (q (q (q (w 0x59c263cab1089a 0x14ae2268a970296 0x32406580ff1559 0x28941a285db0cd2) (w 0x1b142d685a510d2 0x1d9c370816700de 0x4429587590df6 0x52c22b822b047a)) (q (w 0x10c523844d152e 0x2b044ca452b8436 0x59c36085ad0f76 0x2a5c0a5852b0ec6) (w 0x86c0218a47089a 0x10c523844d158a 0x14ee5c0874a8a57 0x240404380eb0db5))) (q (q (w 0x2aec02883451766 0x16ac347814518fa 0x2ac42d685a50f76 0x31ec36240519922) (w 0x1443a586fb0ece 0x16a028c44d152e 0x22d41988047062a 0x12c425784a9039a)) (q (w 0x29c2023c2b3152e 0x2e046458a21068a 0x1eec6358c891202 0x3ae29d8ab10b5a) (w 0x1442c080471562 0x8f413f827b02ce 0x52c021821b0022 0x2c0c22640478a56))))) (q (q (q (q (w 0x1460c38581158a 0x1b02023c043008e 0x440b38abd0b7e 0x14ac02380510296) (w 0x40412640478086 0x12a609884c680a3 0x239c22087d106d5 0x199c65783c3018e)) (q (w 0x1d9c4dd86c4895f 0x12bc254878b0df6 0x2a5c008823d0262 0x10c0238a47089a) (w 0x12a60238c850436 0xd7c57f88bd11b9 0x215c11c88c6898f 0x12ba295c2b308e6))) (q (q (w 0x14ac558813101d6 0x2742075caf90932 0x131c11c84730766 0xa0413081c705c6) (w 0x311a1d9c23d0402 0x1bec3b386e1029a 0x126429583b30e96 0x12a400880eb15f2)) (q (w 0x11c021821b047a 0x2f2442b8af281d7 0x3aa1d9c2b31156 0x11e021804713de) (w 0x239c57340eb82be 0xa040e183990152 0x3ac11e80a984e6 0x11e10d8043008e)))) (q (q (q (w 0x792075c1ed172d 0x1134258839983ee 0x12660c38ac50b02 0x214090811f0b19) (w 0x19c43dd85ab132a 0x1b0c0f983451166 0x57c0b386f91562 0x103208fc7650296)) (q (w 0xd1445986710bb6 0x291c3c486c303e6 0x1d94391806f0f1a 0x1e2454b811f190a) (w 0x1c8c3c68a47089a 0x5140d185b8823f 0x1b0c08080630243 0x52c0af81670df2))) (q (q (w 0x1e44391811f0e92 0x68e023821b0086 0x20ec41080a9198d 0x5440a285b90fd6) (w 0x8f403186df0222 0x1e4408f87490d86 0x86c02187230346 0x8f436f40a9808e)) (q (w 0x1d940378b81029a 0x10c3a486f90766 0x2a44a680470436 0x10c10d811f0346) (w 0x126402387230f22 0x2a2c24b40438086 0xd5c460850909b6 0x8ec4ea825a808f))))))) (q (q (q (q (q (q (w 0xdb428b820911b2 0x147448083c30776 0x21a40a280c701f6 0x9fc13d80471562) (w 0x19d43e085a10296 0x86c5238011127a 0x1f042d085c90086 0x287c0b3815f0022)) (q (w 0x2ce428440478086 0x31c0c640a9828e 0x14fc1e184770152 0x1694340851d1202) (w 0x9fc00887c10b42 0x32f436240a98296 0x59c054874b0df6 0x443e085a102be))) (q (q (w 0x11c10d80430296 0x2a624b8cc4808f 0x3324023804315f2 0x1c7a023c043008e) (w 0x3324663411f8296 0x16b434786370b46 0x47c50f85a50f82 0x11e02180470e46)) (q (w 0x17459c883f1561 0x250420486ec823f 0xa5419d84c1064a 0x1a2c23585090a0a) (w 0x147413f853f08ee 0x1a042d086170b92 0x23520c6c5a50f82 0x6320d1c2e90566)))) (q (q (q (w 0x291c2268167023e 0x57c10d8043008e 0x319437d418d8022 0x168463c425b8e96) (w 0x47c0a58cb88767 0x10245a9440d82ce 0x11c206821a8933 0x57c0c680110086)) (q (w 0xfec0d18764831b 0x270c2dc883b135e 0x291c3c48b6f0206 0x40409041a38df2) (w 0x1be408f81a30e92 0x1e44391815f02ce 0x11c10d814b031a 0x11dc66241218086))) (q (q (w 0x168412d851d0a7e 0x4c42d287c10d02 0x63650f823d023e 0xda449481cb0a0d) (w 0x6340d1c20706ce 0x86c0238121047a 0x10c0908cc90086 0x8f40d18c44831b)) (q (w 0x6346648043143e 0x10c02381210022 0x1ad403189c2808f 0x61402341218dd2) (w 0x6160218a1f0086 0x11c0ff8ae116a1 0x1f20c2c1850086 0x2d344fc818d94ba))))) (q (q (q (q (w 0x141c140808f0b02 0x7a459681bf0376 0x7fc0c2818703ca 0x10e10d8043008e) (w 0x105449340479052 0x4c43e48120830b 0x106410081851562 0x9e43e085a1071e)) (q (w 0x44021827f047a 0x279c3fc4185808e 0x17431388d88347 0x31c6318b810412) (w 0x16b40088ca90242 0x168463487c10b42 0x48210dc0110f82 0x59c10d8ab11702))) (q (q (w 0x2c3e085a102be 0x209c0a580470022 0x10c5428043030a 0x1a7465a8682830b) (w 0x182c152421b9906 0x289406580c900be 0x24943e483d112d2 0x1ae436a844711e6)) (q (w 0x1e4c3ca83a70dde 0x86c23c8c9511d2 0x59c641869d0d06 0x1684324823d02be) (w 0x52c02387c10d3e 0x22da10dc043150a 0x86c40e4367873e 0x118210dc1850086)))) (q (q (q (w 0xdb414a8519118a 0x15ea1cfc3bb077e 0x103613a83a789ba 0xdf400481f71035) (w 0x1fe421d83bb100a 0xb421bec627115e 0x20942418349005a 0xbf417483fd06e6)) (q (w 0xdf421c88bd066a 0x163c2c586090556 0x18dc0a2805d00be 0x324065875f0b42) (w 0x28943e0869f018e 0x1b6443386bd139a 0x32d438387510eea 0x5940af814b0746))) (q (q (w 0x10c0c2821b02ce 0x5cc496402d808e 0xf543da829508c2 0x514155c39f00ba) (w 0x168433a8649018e 0x24f434f89cd0eca 0x111c0808a250f82 0x1e243a486f90d86)) (q (w 0x2a14023802d0f06 0x52c02181850436 0x2762016c16702be 0xb4607180e10472) (w 0x15ec14a84c10c89 0x7dc1688b5f077e 0x2a143a2844704ea 0x279c3fc843b0676)))))) (q (q (q (q (q (w 0xd264dd873c85a3 0x1d1437486b505a2 0xb41e1816702be 0x10c0c2821b150a) (w 0x9fc0f442d1808e 0xefc14a885f02e6 0x2e043cf805d018e 0x19243e085a10296)) (q (w 0xf0c23c82d10d3e 0xb460c2821b005a 0x1d7c2d089bd06f9 0x273451287c1018e) (w 0xe7a1bec8670d7a 0x273433a8649018e 0x111c080893d0d3e 0xb443c487490df2))) (q (q (w 0x86c542804706fa 0x57c0a58043030a 0x207401683c302ce 0xaaa016c043030a) (w 0x24940a28763018e 0x57c37b8abd016a 0x1e1c22387470296 0x19d43248a85103a)) (q (w 0x1f0449e869f0b42 0x61410d802d0f02 0x612016c0470086 0xb6021802d15b2) (w 0x2d613687b70501 0x1d1437483490d69 0x31f40ed41858e8e 0x16b42d085db028a)))) (q (q (q (w 0x44558819d0f82 0x1bd463d86be8437 0x61410d82ab8ec2 0xb4542844d152e) (w 0x10c0b3815f0296 0x11e02380110016 0xe3c10084190309 0x86a0c2c2750502)) (q (w 0xe3c140421b8262 0x294a168c41904ee 0x86c155434984ea 0xb4411e83490262) (w 0x2c2268a97030a 0x2a1402380b50022 0x1ff2023c043005a 0x11a05ac41904ee))) (q (q (w 0x10c0168a8516b6 0x2e042e08120808f 0x52c0af8167023e 0x11c41480110016) (w 0x10c4278043005a 0x23c5ae400b808e 0x7a44278c370042 0x7fc0c38475165a)) (q (w 0x2a14023844d0016 0x25a2005c043005a 0x1c40da402d852a 0x11e19d8c1a8087) (w 0x1c611d80b70445 0x23e0b6816f0a31 0x22b208fc3771621 0x255c149418591c6))))) (q (q (q (q (w 0xa3418788b8836b 0x6d210dc9a30662 0xbe2155c291069e 0x57c05a43298652) (w 0xd3e4508aae816b 0xcda1bec00511c9 0xf6c4f3438f809e 0x12a616d836a873f)) (q (w 0x6d61ea83db0369 0x4fa257c35707ba 0x1cf455d88710fda 0x1774004413f8dda) (w 0x22f418989328a57 0xbd445e453b87ba 0x22e426788bc8ac3 0x228c1ed85610fea))) (q (q (w 0x16460f681e48b1b 0x8ba2d5c9d311a1 0xf0c5e845bf841a 0x177605d80ee8b9f) (w 0x3bc07880bb0055 0x2ee14a8a448057 0xe441cd898f12bd 0x6c4482460b87ba)) (q (w 0x191616983b68363 0x199e2c385830f1d 0x19c62c185850f19 0x1f62341c0650d89) (w 0x1a5234ec79f11f6 0x1a86177810704ce 0x1a4a38fc17d1025 0xc5c45c46938622)))) (q (q (q (w 0x1fbc4b343178622 0xc644c447239152 0x57c4e743198622 0x1e4e06686e68e4b) (w 0x11023cac6670f21 0x20240a147b786ca 0x1ff63f682508fdf 0x204e3b285870ec5)) (q (w 0x206e3c485870f0d 0x1e023dbc1670f6d 0x1b0a413c7830b0e 0x93241fc587068a) (w 0xf6c3fc485f8222 0x1e4e3c986c690cf 0x1bec3c589211935 0xe444c148a98ece))) (q (q (w 0x18ba45ac421115b 0x19c43ca48b9987a 0x1bb40a686d28f2b 0x1e4e4e18792918b) (w 0x482463c1030bbd 0x4863a586e91752 0x1bd2468c62f0dd9 0xfdc46882ef0c5e)) (q (w 0x1e1c560829891b3 0x2376037871e8533 0x1d9c3b08c570945 0x7660f681d891c7) (w 0x1a9e41d88210d4d 0x23963c0817d0e69 0x23763c088dd0e69 0x1bca404c8091869)))))))) (q (q (q (q (q (q (q (w 0x33440448f39932 0x1dfc36d817d1013 0xbbc32983f69243 0x25744568b12924f) (w 0x22864508764915b 0x17b624c85ed0cfd 0x24a638d8b67146d 0x141c4aa830f13c1)) (q (w 0x40c3f7430f86ae 0xba447d83fa9267 0x217400849559382 0x2036067880c92af) (w 0xeaa4afc1e70021 0x4b439349319262 0x5f440b83ac825b 0x152466243ad81a2))) (q (q (w 0x41c34a48178862 0x202e40583ae8d2b 0x260e3b58ac30e61 0x262637982670e85) (w 0x332209fc13f0ec1 0xb2c37449bd82be 0xc8a165c73d0e8a 0x1f142de8b830fc2)) (q (w 0x4fc3b349d1828e 0x1dfc0ce8600827f 0x1eec0a346018e86 0x18024e9cab30c32) (w 0x1e1436c86f31312 0x66c5c7813f13a6 0x1d0c10a8982827f 0x1c57e46018e62)))) (q (q (q (w 0x62403e896f1307 0x205c0f281e7089a 0x90c0df839309a2 0x2b741b488c312e6) (w 0x2c1c5eb85090626 0x1602189cbf50916 0xa0428385570862 0x140c0dd81bf034e)) (q (w 0x63c00f81e7102f 0x205c0f249898626 0x13ec4c248179312 0x2fb40f3498986ba) (w 0x27560d589d383ca 0x2472189c313102e 0x1d9c376873d0812 0x51c2de87e10646))) (q (q (w 0x4c40728185171e 0xc00382431562 0xba417c857f0aaa 0xd5c1ae844b1312) (w 0x141451f833b06d2 0x140c2688507160e 0x6164de83130022 0x16c00380491595)) (q (w 0x4fa024c269039a 0x20ac1218ab10262 0xd7402485570676 0x140c283836906ae) (w 0x11345c389bd0022 0x2342024c313030a 0x4fe3ad876706ee 0xc8c177804d0ed9))))) (q (q (q (q (w 0x20ec3f0813f009b 0x2e3c0a385b90b7a 0x251c465839312fa 0xd5c27d84391672) (w 0x52c12185030676 0x1bbc4d7876c85f3 0x22a645488d906ee 0x2e7c22f82ef0e65)) (q (w 0x10ec61c819b0c02 0x1f8409f88a907fe 0x16ec2de883b0c92 0x117e5c781470b72) (w 0x10844b088b51489 0x180615e8ab108be 0xcd415f898305f5 0x12c05742bf866e))) (q (q (w 0xafc58f85f700f6 0x228c54485570722 0x140c30084230b02 0x117a15fc2430022) (w 0x25642ab8ab11056 0x1408c82fb1596 0x11dc2a682bf0006 0x52c0b382f90a12)) (q (w 0x136c0e482430502 0x6142268b870092 0x445fa8503137a 0x33c34e40498626) (w 0x1e7c5c2418586ee 0x279423542f98286 0xebc1e1829512e6 0x16ec33a86251536)))) (q (q (q (w 0x8fc5c782f90b72 0x57c0b283a30916 0x1bca22fc3770296 0x4fc5a5829d0c5e) (w 0xfda300c3770746 0x228c46a83ff05d2 0xebc1e182950c02 0x16ec41d86251536)) (q (w 0xddc22f82f90b72 0x117e0a5815f0a06 0x180631c85a30cfd 0xe8c22f823f171d) (w 0x8fc0cd445f82ca 0x107a45ac45f1153 0x232e2108b0f0d26 0x1f840ef83251705))) (q (q (w 0x1f2409048d19006 0x2ac40cc88d10b7a 0xcec18980110092 0x232c1c889611146) (w 0x8fc13f853512e6 0xefc1dd829506da 0x52c45a842107ba 0x22d6281816702be)) (q (w 0xfe4443855d0e71 0x1fac41d859d049e 0x4440a185b90b76 0x4402481210332) (w 0x8fc2a785010626 0xe0c1c8839312c2 0xdb41c080b1070a 0x140c0b3815f0296)))))) (q (q (q (q (q (w 0x1221c0c8b5018e 0x1604226827f0962 0x29a415e823f170e 0x140c2108025076e) (w 0x22a215ec45f1152 0x73c15e838387ba 0x8fc18942bd88be 0xaf400884b183fe)) (q (w 0x12b402442bd8702 0xcd41a082fb04fe 0x8fc072800700f6 0x59c0b280250962) (w 0xd5c2118381116a 0xe0c22f88a9057a 0x205c5c3402588be 0x16042aa827f089a))) (q (q (w 0x6fc15f42bd8842 0x9fc13d88c10d26 0x228c52389c508ee 0x52c1ab87b10962) (w 0x29a4210816702be 0x9415e83dd0a06 0xbbc4908732857f 0xe063e289d11706)) (q (w 0xa5446885bd0f25 0x6641c080c7077e 0x15540088ab10092 0x9fc19d85810626) (w 0xaf415f88ad12c2 0x59c0b2815f0296 0x140c5348421004a 0x76a15ec23f07ba)))) (q (q (q (w 0x2e3c1c042bf8bae 0x2c1c4608ab1097a 0x52c0cc81bf035a 0x59c008827f0092) (w 0x59401282bd047e 0x940ff8312804b 0xddc45c4025847e 0x1262c286f70ede)) (q (w 0x1ce215ec55315ad 0xaf402486fb1266 0x79c0f2805d02e6 0x2e3c012815f0296) (w 0xaf2189c1a702ca 0xe0e3b98381834e 0x1f7a22fc06508e1 0x1940a344b1853a))) (q (q (w 0xc4e13f83128baf 0xc921bec01d06f9 0x14d44b9469393d6 0xbbc0ce87e68f27) (w 0xd4c30588048fcf 0x22a64358440902f 0xc92430c0e110c1 0x18c15f48b580de)) (q (w 0xe2405185fa9173 0x17ee26c89b08147 0x142a468c4251965 0x27d40ee450b8ae2) (w 0x23561f587b68ae3 0x58e0b1891f0885 0x1e62194c30b0651 0x1eec0a0479983e6))))) (q (q (q (q (w 0x21d643a83388283 0x26bc0a781410c71 0x10ba0a0c0650206 0x2b3c459442f8aaa) (w 0x9e01388749167 0xeba405c80b0291 0x1674312823515aa 0x141c22589889243)) (q (w 0x108c2bf8b070a0a 0x256630b8ae49267 0xc824bec7bb1381 0x23ec2ef49838fc2) (w 0x27460808c1c9363 0x71c04b49d9842a 0x111c3c449dd8382 0x27962118c0893c3))) (q (q (w 0x15cc28d8ba51309 0x1dc4211857f13ca 0x27962fd835d0842 0x279419182ef0f11) (w 0x16e42de86750fc2 0xda43618065132a 0x108c3b285fb0676 0x279647d83fc8bf7)) (q (w 0x25c65180650d81 0x13540e281cb0f0e 0x15b43fc854f05ca 0xffc213842b0852) (w 0x157a172c4230ec6 0xb4c049455f8afe 0x11ac02e86c105b2 0x1eec2478145132a)))) (q (q (q (w 0xff422386390f02 0x1e1c22682ef0cb6 0xa4c26a81c50396 0x146c297837709ba) (w 0x1d8c26082e50abe 0x24e210876f0846 0x243c36e82410e69 0x12d43c341cb9382)) (q (w 0x144c17482ef088a 0x90641d867507fa 0xddc12085b90395 0x52c61741cb8a36) (w 0xb660668bf28483 0xb962dd859d110d 0x13763c48a390f05 0x268a2afc3771015))) (q (q (w 0x794008456d9552 0x28b44ed81328cb7 0x40c4f2890e93cf 0x424f5c377121f) (w 0x18dc4b349ff83d6 0x294e30988b69473 0x249a498c2151261 0x57421e492786ee)) (q (w 0x2ec4254a578832 0x11663f284588177 0x116c32686170c7d 0x1a9231fc447053a) (w 0x42326c7f9086e 0x27943e446a580de 0x312421d4a5b8222 0x328c2de83ff0fc2))))))) (q (q (q (q (q (q (w 0x2602538c2ef028a 0xc2c4c24a898afe 0x15cc4504a8b896a 0x2aa61bb8a7b0a36) (w 0x25be4b782d308d5 0xb4c15d80210f79 0x61c2c8402188d2 0x1304255872b09ee)) (q (w 0x21cc2228aa918b2 0xaee2be866d0d3e 0x52406d89ef0e55 0x2c12234c1eb00ba) (w 0x238c25182610982 0x242c23481990ade 0x19643e085a10e7a 0x11a63b08813127a))) (q (q (w 0x5cc0c38ba10e55 0xcec3b182bb08d2 0x167439e8111088a 0x26b215dc8130d3e) (w 0x13c428f82270602 0x29ec1fe85190f9e 0x2aa41bb88110982 0x21cc33682bb0022)) (q (w 0x1a7c2be81110c6e 0x1d343ae873d0f82 0x204c3b287630e06 0x228215dc4450676) (w 0xddc53d851b114a 0x10c415d84451026 0x108c210875b0852 0x2c944b742bb8afe)))) (q (q (q (w 0xaee21184210576 0x13c426084471551 0x15fc3b0857d0cda 0xcec40984210eb6) (w 0xaec3af84790852 0x11a621187650ec6 0x15fc2348a2b1515 0x1d7c23c833b1026)) (q (w 0x108c3b287630576 0x2e8215dc2bb0896 0x1c6c22144699706 0x10644f186ec8957) (w 0xddc33986a689e3 0x24f443987671142 0x8f4395456f8d3e 0x10843ad86a31572))) (q (q (w 0x59422145918846 0x15ba2c8c5910786 0x10843ad857f09e2 0x240a278c3ff0846) (w 0xffc278873d0222 0x1b4c1bb85910846 0xaec40984210eb6 0x18a445b42bb8846)) (q (w 0x1d6c15d80cf0f82 0x108c40984210eca 0x13c62c287668577 0xffc2c287ff0ecd) (w 0x307443b89530296 0x8fc39580db042a 0x10843ad87630afe 0x108c39e81110576))))) (q (q (q (q (w 0x2ac40a888688adf 0x7dc10080110d6e 0x7e60d581f88b23 0x57c13585910501) (w 0x1d6c06789c10dda 0x16462b784230842 0x108c2c882430da5 0x10ac4e545918576)) (q (w 0x29dc0dc81bf0502 0x16143b3826d047e 0x1642339c4230afe 0x1d8c33985ad0f76) (w 0xaee2b782bb0846 0x2a822b7c629075d 0x59c642459184de 0x1a8e2bf80b48ce7))) (q (q (w 0x312a2e3c5c71279 0x101420083fd05e6 0x28ec14f82971076 0xbce177863d127a) (w 0x10062bf81ab18b9 0x1a9e22a844f14f5 0x1ef60b5816f094d 0x18f4353828305e5)) (q (w 0x24f432c87bd06ee 0x1bc0a442f385de 0x1b1c06785d68d4f 0x52c0b381650d5a) (w 0x52418f83ae8f7b 0xa54239431f87fa 0x238e0a886d48f9f 0x1dcc459c2ef1165)))) (q (q (q (w 0x242e2aa85530eda 0x7ec0f284651465 0x8f40cd49ad8366 0x8f40a686d493c7) (w 0x32140cd894d0dde 0x9ac01d4a2b8296 0x1dbc2c3800b0336 0x1dc421f8a5f062a)) (q (w 0xfb41f3891f175e 0x21ea01dc11d0296 0x46c07c890b018e 0x66a062c14b018a) (w 0x1cb43ad80c51596 0xd4c16f87950ede 0x80c0dc823d0486 0x9cc19d871b0832))) (q (q (w 0x286c01d8441087a 0x2f7c0ab871903da 0xee0028a2b0296 0x9ac062c1b914ed) (w 0x15fc0ab823d0336 0x53c377403b8076 0x28ac35c803b01f3 0x2c2c38baa8077)) (q (w 0xec471411b8ee2 0x3e201dca2b0d72 0xb7e51586b904e6 0xb7c140823f0235) (w 0x2ac565411b8296 0x1bbc08b825717d6 0x28ac35c81b9029e 0xa0408d819b0076)))))) (q (q (q (q (q (w 0x9ac07c40ab8296 0x1ae408d819b0156 0x6e412e40ab9456 0x278c2bf826b022e) (w 0x54437786d502ae 0x28ac35c80ab029e 0x1c6c3cd403b8076 0x9ac12e40ab966e)) (q (w 0x9a40fb8acc81f3 0x1614348411b834e 0x19cc35c41578986 0xb7e41c875b1766) (w 0x88218acb8f10d1 0xaec21d4673816e 0x1b5646a87f88d23 0x32140cd487b97f2))) (q (q (w 0x66453b48e382ce 0x9b42a9803b057e 0x1ae40f98a1b0336 0x6fc5b1490b8e32) (w 0x90c4f1c55314ee 0x9b4471890b171e 0x154c06248e38336 0x1bf62aa86fc818b)) (q (w 0xa0435c8161171d 0x17ac0f681f30466 0x1c6439685ad14a2 0x242e47187730b0a) (w 0x32140f68a1b1029 0x286e38c81650502 0x29dc34f88850df9 0x1cb450d876b16ae)))) (q (q (q (w 0x66c47187730b0a 0x242a442c2430ee2 0xa02442c8850332 0x1bf453b81b902ca) (w 0x1a7c342853f08ee 0x22140be876b16ae 0x1c6439682430ee2 0x66c47187730b0a)) (q (w 0xec0ea8314910b 0x1c6444287730b0a 0x4343b641d591c6 0x19b40cd85550dfa) (w 0x238c3b985850afa 0x6b416f876c821b 0x1dac0ea810d14ee 0x1dcc38c872d02fa))) (q (q (w 0x8ca086c19b11c6 0x22140868b8f0f86 0x238c3b985850e5a 0x30aa086c19b04d2) (w 0x2f7c5c741d58312 0x290c121877085bf 0x1f0e0b2881c862b 0x1f0c3b984090629)) (q (w 0xb7c3778b8f0eda 0x1674086872d0466 0xb7e2d2868f0d3e 0x66c08685850705) (w 0x155408d42df85be 0xb7e0cd810d05be 0x66c08681a70731 0x1202086c2df02e6))))) (q (q (q (q (w 0xbbc25242df8076 0x1dba18ac57d0cba 0xe0e0cd810d194a 0x1fe4208848d15b9) (w 0x69c19581e68733 0x122c23581fb1236 0x25cc53184818ee2 0x2662246c7710916)) (q (w 0x1dc42a58a690902 0x1dbc1c1819b091a 0x7fc2844481821a 0x82416f8256891b) (w 0x5cc0f3805d045e 0x1a243dd85eb03ca 0x160c39682690a7e 0x25ba16fc19b0ee6))) (q (q (w 0x11dc284846b0656 0x4343b781e705be 0xb7e086876f03fe 0xb7a055c1590155) (w 0x66c2408b57034e 0x7fc4e942df8706 0x4343b7819b034e 0x26b422542df85be)) (q (w 0xb7c226810d0ede 0x9b45b142df8336 0x15540d68a768657 0x9a40cd844d0707) (w 0xda43b744818336 0x19dc3b54689821a 0x26240cc871f03be 0xbbc3b68555097e)))) (q (q (q (w 0xba43ad86b900ce 0x19c1918325052a 0x176c30b86890d72 0x66c3ad85ad0f82) (w 0x1c64086876f0e5a 0xd5c19d848105be 0x1a1a25fc10d0ede 0x248c3b7467796ae)) (q (w 0x19da343c4bf021a 0x1a1c245877108ee 0x66c652810d0ede 0x318233bc10d0ede) (w 0x12da325c76d0c96 0x176c268850703b2 0x5f432585550b5a 0x1a1c23b86770ed6))) (q (q (w 0x1dbc396819b097e 0x120416f8719021a 0xb7e0128a1e83b3 0x1dca240c5830ee2) (w 0x66c0ec8481194a 0x2d52086c10d0ede 0x66e395873306ee 0x76631c85eb18fd)) (q (w 0x57c359863b0dcd 0xcc225bc14b02ce 0x6e414044bf861a 0x1fe421a82e68c77) (w 0x21ac21f464b886e 0x1a1e16a8a4a8cef 0x2ec2344c335066e 0x1bc36087211136))))))))) (q (q (q (q (q (q (q (q (w 0x110238cc05d00ca 0xcd419b843f0d0e 0x17438c87630576 0xf34560880c8d0f) (w 0x24743a347198f1a 0x1c6411f83130e5b 0x52c156876f019e 0xa540b286dd02be)) (q (w 0x2e3c39642ad87fe 0x1e5411f860b0626 0xc3415682930ff2 0xba40b2814b07fe) (w 0x196418384a0855b 0x5cc33084610c8e 0x264496858b088e 0x19c417b87870012))) (q (q (w 0x22f42b082b50f02 0x20343b782b307ba 0xab421d83c31582 0xcd419b82e9052a) (w 0x18439087630576 0x1b74031805f00ca 0x59c0af81650d82 0x1c2c3aa86870296)) (q (w 0x1e52156c05d0676 0xc1e21f8419139e 0xc4e1ee88670f29 0x99442b829510b1) (w 0xf0c1f688c30dba 0x1b744aa83308ac3 0x1e543fc894505aa 0x1bdc560876f0ac2)))) (q (q (q (w 0x110418383ff0626 0xfea16ac423087e 0xc1a2b0c3ff1582 0xd2436043078d46) (w 0x2b0456f8145029e 0xc1c37b82ad07fe 0x1ffa183c33b0f2a 0x1e54183843f0afe)) (q (w 0x9d42ba43078676 0x90c13280930396 0x1bdc4cb857f1582 0xe8c13280488aeb) (w 0xc1c2ba878f0486 0xcec15682d50ec6 0x9644fa87468093 0x8cc39082091172))) (q (q (w 0x7b40fb81b9122a 0x9cc11f82810e6a 0x5442eb85bb0b3a 0x1d8c3bc8755019e) (w 0x1b042bf82ad05aa 0x12419d89cf129a 0x90c36e4049860e 0x126183804905ab)) (q (w 0x108421f83130881 0xc1c024876e860f 0xb343f840498676 0x3bc07882fd017a) (w 0x3be1e188bd120e 0x10443fc89d70ec5 0x3ba078c43b14e2 0x1dbc07883c30bba))))) (q (q (q (q (w 0x154455e878706ce 0x16ec2d885810aa6 0x1e343ca833b028e 0xe9a077c2ad0dee) (w 0x10d445e827b112e 0x2af43c380f1059b 0x1dbc2c088290aa2 0x1e5436e80ef019e)) (q (w 0x57c0b281670d82 0x3be19d82ad0296 0x1dbc078c0cf06cd 0x2f8a183c6f70842) (w 0xc1c077431384c2 0x57c0a582ad0f1a 0x3be02481650dba 0xc1e05e83890251))) (q (q (w 0x216417e82c30bfe 0xf0c46180cf0756 0x16244b0843b0ede 0x1de43aa85590ac2) (w 0x14dc0b286dd0676 0x59c360805501de 0x18942dc883b0b6a 0x1bdc07f81450b76)) (q (w 0x124156814b02be 0xe261ff83fa86cf 0x1bdc07f840907f5 0xe244b043a782be) (w 0x1dbc0e585728713 0x25842bf82bb0126 0xe9c3c7856106ce 0x3fc0a285b91076)))) (q (q (q (w 0x1bdc0a582ad0676 0x24e077804902be 0x72e16482c310b1 0xbf419f88c30d21) (w 0x20418342c98676 0x2f41e380ed0756 0x33c0e582c90bfe 0x16242b089610ede)) (q (w 0x1b0419d87790eaa 0x1b740af86f702ce 0x16d4077853702ca 0x18942d885b91076) (w 0xab40a581450b76 0xf1c07642c98092 0x102c1fd433f819e 0x16e441d815f0dee))) (q (q (w 0xd9e156814b028a 0xcec1c4c3890edd 0x3bc0a285b91076 0xe9e15680490296) (w 0x33c07683a50c5d 0x4a42ae812681db 0x162c05c80ed0102 0xd2c4ce83a7053e)) (q (w 0x1d542d388250c3a 0x59c36087790e16 0x59436e815f0dee 0x16e441d85b50126) (w 0x52c0a285bb0b62 0x1241648367055a 0xcec0e583888103 0x24e0a285b91076)))))) (q (q (q (q (q (w 0x24c040830507f5 0xab40a285b91076 0x1240b286dd0296 0x2f419f408181de) (w 0x187c2c585f90052 0x2b0404040938c36 0x2b02040c04902be 0x202a076c04902be)) (q (w 0xa2c2e14127819e 0x2bdc1fc855906e6 0x14dc0af87790eaa 0x16e441d808105fe) (w 0xab40a580ed028a 0x10ec1ff82c10092 0xb2607783e90676 0xc74182c0cf0abd))) (q (q (w 0xb2421082bb0ede 0x3b404081650dba 0x22b2164c049055a 0xcfe210896107ba) (w 0xcfc182c3050edd 0x1b7419d831b063a 0x3b404080ef02ca 0xcfe1648049055a)) (q (w 0x24c2c483790c5d 0x24e0e5834b0bfa 0xf741a5c7f90b55 0xcfc049876f12c2) (w 0xcec3bc870b0eaa 0x57c37b81670d82 0x3bc29b81650dba 0x16e441d808105fe)))) (q (q (q (w 0x3b40a285bb0b62 0xb2402482ad0296 0x1d8c3fa876e8593 0xcfe19d83430396) (w 0x1d8c3fa80930edd 0xcec3bc870b0eaa 0x57c37b81670d82 0x3bc29b81650dba)) (q (w 0x20ec04082ff05d2 0x5142dd85b10b72 0x124156814b01da 0xf4c43f40938592) (w 0xdcc065828b0c5a 0x25841ff83f90322 0x24c18e83050746 0x1c2c3aa82c9067e))) (q (q (w 0x59c360833b0ef2 0x59436e815f0dee 0xbfc17480ef0a6e 0x16c42dc883b0102) (w 0x52c07681450b76 0xd2a049c049055a 0x4a405e8a9f0582 0x1d544b083dd07fe)) (q (w 0x3bc0b286dd0ef2 0x5142dc85b505fe 0x154156814b01da 0x24c360815f0dee) (w 0x20402481670676 0xc1c1e383aa817b 0x1dbc06781cb153e 0x1b743bc8755017a))))) (q (q (q (q (w 0x16d404082ff02ca 0x5142dd86250b72 0x154156814b01da 0x1b040af86f70126) (w 0x204178804902ce 0xa5409340bd8126 0x1fd418383310ede 0xbc43b182bb153e)) (q (w 0x24c02a80bd067e 0x3b40a285b90b6a 0x1b7404082e905fe 0x57c0b286c10dee) (w 0xab4024814b02ce 0x15619d87790eaa 0x22c00b80f70061 0xabc22082e7066e))) (q (q (w 0x20621183e9091e 0x46a045c23f0015 0x20a43ca40938afe 0x8fc04980bd8016) (w 0x38407180088197 0x38e0df857a81c3 0x29945af81e70ff2 0x1eec3e48c8300ba)) (q (w 0x1184425864f0ec6 0x1e1c3c084470afe 0x3b63a381110aae 0x3de2bf82cd077d) (w 0x1dbc64183770791 0x1b04076829501ee 0x20740a5815f02ce 0x8f436e827503ee)))) (q (q (q (w 0x8e40b9878d00aa 0x22c11f80cb0aae 0x102437a40cb8afe 0x36c11a40ed8f16) (w 0x49e26c886281ef 0x231a094c21512a1 0x1fb433f41919752 0x1f020e5c2151746)) (q (w 0x4045f042398b0a 0x12843a9428b8cfe 0x261a156c2850512 0x18c3ea42af815a) (w 0x10640ac843e8593 0xb9e0278328859b 0xbfe1f383eb10a9 0x1842182c79710d5))) (q (q (w 0x57460543078896 0x1fca18ec71b136a 0x9f44784329954a 0x105417d4331900a) (w 0x10542a98590867f 0xd9e2aa8abe8697 0x2dfa194c4230651 0x52c61f43738366)) (q (w 0xe96177898c8713 0xa621d3c14b0c19 0x1d8c3c786f700de 0xf261a283248533) (w 0x1cac15d8805139d 0x2b4c52e892c87a7 0xc2c19b43eb830e 0x324c377430b8672))))))) (q (q (q (q (q (q (w 0xd22205c6ad0d8e 0x8fc1a4c79502ce 0x13c43b1455d8116 0x44626879889e3) (w 0xdc0bb88268ac3 0x1d543bc80e1152e 0x129c18184a28ae7 0x284c1b885110056)) (q (w 0x8642b9876f079a 0x5cc11d80c7089a 0x9440ef82250412 0x19642d88803049e) (w 0x16e42dd85bd0fd6 0x57c37b8abd18ca 0x1de43a3870b1036 0x2a1463a878d0eaa))) (q (q (w 0x251436e815100c6 0x3ac140423b8f2a 0x251436e81510476 0x206c3a386c104ea) (w 0x3ae3ca8011150a 0x176436f85a10b99 0x1d243618561128a 0x2a1400880eb0b0e)) (q (w 0x57c16840eb8f2a 0x11740c98ae28477 0x13a42718087010a 0x128c112821909d6) (w 0x64e223824f04a2 0x220441285270451 0x21417680290b16 0x11ec27684dd010e)))) (q (q (q (w 0x26427784e308fa 0x1e40b9800908ba 0x7dc0f381e500ee 0x111c3ab870d0ef6) (w 0x64c0cc81a10b0e 0x1fac32c86490b52 0x16e42dd85bd0b42 0x1d5c386877b0f92)) (q (w 0x2160a885870222 0x2e428c80a70cf1 0x44410c837b0192 0xe2c131885e810f) (w 0xce204cc6750fd6 0x128c17484e31412 0x19242dc8659094e 0x5cc47640a78b76))) (q (q (w 0x29c0cc81eb0b26 0x16ec3248099041e 0x19ec22385870b72 0x2d7c07181e68133) (w 0x1fe440e827504fe 0x27040638771115e 0x21c2c580990f3e 0x21402e805f00c2)) (q (w 0x111c36f81510df2 0x1c343ab86c3128a 0x19c42c387490ef6 0x113456288271036) (w 0x1e54075823b150a 0x2d7c433840c80c3 0x1c43b783bb0bee 0x251436e80c7019e))))) (q (q (q (q (w 0x15ec0708b5e80e3 0x9d40fb885b165a 0x22dc3b7839f0ff2 0x1c449285bb0c4a) (w 0x32c0a789450dba 0x1bdc3a3878d0d82 0x1134562823b00c2 0x1e5454280eb1072)) (q (w 0x10cc433833c80c3 0x1fdc542889717fa 0x204a038c2810fe6 0x8fc2ae808b00c2) (w 0x1fac50089b880c3 0x1be40318c650b72 0x52c2c187490d86 0x2802042c15f02ce))) (q (q (w 0x1fd43b9408786ae 0x144417487851426 0x130458b84a5088e 0x1f2c12881ed0a0e) (w 0x200c043878b195a 0x16e42de87eb0cb2 0x1bec031810104b6 0x1e443a586c50dc2)) (q (w 0x59c0b2815f010a 0x21aa042c3570296 0x2143ee843f0406 0x22c030823f06ae) (w 0x21e632840a810b 0x2e32042c0850021 0xb22043c147010e 0xd5c61b408b8202)))) (q (q (q (w 0x9fc13c80708133 0x1fe2038c5030132 0xd5c3f9843f1286 0x18403880848133) (w 0x20c02b85fe80e3 0x162c2a1802907a2 0x15ec23b80370a36 0x211c4b68387036e)) (q (w 0x86419d88e106ba 0x1c0c3a6875d186e 0x1b4c35b85030eca 0x16a42dd868502ca) (w 0x16f44018c7303da 0x57c376814b18ca 0x440b38ab10e7a 0x8942c9817109b2))) (q (q (w 0x25d40f7824f04c2 0x1d743b08c73033a 0x2aec35b80610e06 0x16f440185b90fd6) (w 0x57c376814b18ca 0x440b38ab10e7a 0x1844278a8500e2 0xde2c187648053)) (q (w 0x1d9c11f80578016 0x632014c0710052 0x2f9c0f48b2d089a 0x213c0938b3102ce) (w 0x8fc02b876709b2 0x1c6030802903fe 0x1f340c384d10435 0xd5c447885d0a0e)))))) (q (q (q (q (q (w 0x1c4041c1ff047e 0x1b4a014c0610052 0x8fc3b2823d13be 0x1cf408884210eb6) (w 0x108c37687670812 0x15e2030c9bd0052 0x9d409384d90732 0xa42bf80610a06)) (q (w 0xa601482bb0406 0x18611f82bb017a 0x1dcc03183cd1271 0x1c63c886c50dc2) (w 0x20c02b88290ecd 0x20e11f80610052 0x2160308ca50051 0x18c1bb81031015))) (q (q (w 0x1b0c36f86f9019e 0x32ec03885830902 0x268c14a82d7092e 0x223c46084db09a2) (w 0x5940b3814b06ae 0x29e005827f02be 0x21405380570ecd 0x18401480830022)) (q (w 0x1840148a1f047e 0x1bb45b486d280af 0x18450f89bd02ca 0x1d942bf882b0eb6) (w 0x108c0428767047e 0xaf2014c0570052 0x154c4524057837e 0x2061a9808080c3)))) (q (q (q (w 0x1a82041c1ad06cd 0x108c04c40858812 0x29e1328c828133 0xc5a05cc3570b19) (w 0x154424e40bd851a 0x3862108b3e8197 0x312071c03b192d 0xfb417f40eb8382)) (q (w 0x15e02b84de831b 0x27da0c9c7951199 0x108426341a18b0a 0x8662c387b883df) (w 0x102a051c2870145 0x160c5dd421b8262 0x8ee13789e28453 0xaa164c6671315))) (q (q (w 0x119425c402b82a6 0x22fc0278a3f0a0a 0x7ec0d581e509a2 0xb460d981e683f7) (w 0x2902176c5871969 0x53407842ff8b06 0xc5e21083ba81e3 0x22b21b3c4330a75)) (q (w 0x14dc16443718842 0xc3e211830e8593 0x10f21bdc295075d 0x160c372438b82be) (w 0xe7e0a5816502ce 0x1b021e8c83f01dd 0x1bba205c6c30b0e 0x1036210815f0f7a))))) (q (q (q (q (w 0x1ae4356897d0b59 0x270c20644818d56 0x194206c5c10296 0x57c0b280290902) (w 0x1206005842102ce 0x1e243b880cf0281 0x1e4436f86f90d86 0xc6c58084d1073e)) (q (w 0x59c0af81650052 0x10c40ff85070842 0x1e220a0c4810f2a 0x12763c886f9135e) (w 0x20ec24e858300e1 0x21c07d88ea80e3 0x134403885b9028a 0x1bc1018507037e))) (q (q (w 0x108421881410022 0x5940a580290afe 0x12043ca816702be 0x1bc4e1821a8283) (w 0xe7c12b8748894b 0x61c11b87c90096 0x79402e801f00fa 0xc6c252801103ce)) (q (w 0x57c0b2814b0052 0xe7a00fc48102ce 0x1c424e80111002 0x72400f85b91076) (w 0x52c014831b037e 0x80c0b3815f02ca 0x92200fc4810f2a 0x1e2c03280cf097a)))) (q (q (q (w 0x1b8437d86c50ee6 0x57c0b2814b0b06 0x134c3c4404b82ce 0x1e4437c86c316de) (w 0x80c00f804a80e3 0x59c24080710f2a 0x7e014814b02be 0x7c45e84db0a0d)) (q (w 0x40c0328a710872 0x160c37d86c50f16 0x57c0a5802900e2 0x1e54101814102ce) (w 0x3c43b9401f8902 0x12e3c886e10df6 0x1dc45b781850e91 0x1c602585830dbe))) (q (q (w 0x174037838d0021 0x1b1429c802a819f 0x31c3c886e10df6 0x88c22a855b02da) (w 0x111423285130a32 0x19d42d884b907f2 0x16ec17482eb1076 0x301c52d8c510b72)) (q (w 0xdb400881210222 0x241d081fb035e 0x23841c388610182 0x10dc06780710572) (w 0x14c42838a470872 0x7c2688ae10a0a 0x5940a580290406 0x5043ca816702be)))))))) (q (q (q (q (q (w 0x100c2ff401f8902 0x160c361402b880e 0x284c35f40c18d8a 0xe943c340f18db6) (w 0x7a077cac101de 0x15fc30a412197ce 0x6162c08141803e 0x2b4c18b87bb1325)) (q (w 0xa541c983250c32 0xcec18d847511c2 0x23a40ce8c94835f 0x1a14401854303be) (w 0xedc04385bb0b7a 0x6bc59781730f9a 0x6dc28d8003000e 0x10e421b835d0af6))) (q (q (w 0x9fc26c8127186e 0x5940a580290022 0x484226816702be 0x25b423b85530282) (w 0x1f2043c01f030a 0x2cb40f483eb06fa 0x21c0ff8ad9030e 0x11340b380290636)) (q (w 0x9ec00f81410242 0xa42c3812101de 0x206a03ec15f0296 0x1e344dd808797ce) (w 0x59c361801f0052 0x3be03e815f0df2 0x13342bc85fb1509 0xa418d85510c9a)))) (q (q (q (w 0x1be4081801f0296 0xd0c015412182be 0x40c1778ca3136e 0x50409087888283) (w 0x1b0c07784e10b12 0x1f43ab877b0df2 0x59c0af814b0052 0x2a03ec01f0ab2)) (q (w 0x1f6014807d081a 0x7fc0f48187024d 0x19435884810816 0x7c03e805d00de) (w 0xa0200fc02902ce 0x4403ec1f71136 0x7c02e807c81df 0x3012090c0290d4a))) (q (q (w 0x292411e81c70392 0x49e00f8369040e 0x1e2c65682ef0d29 0x222404241418df6) (w 0x5042c186f90f12 0x160c3a54141839e 0x284419241858e92 0x18d42db87e1020a)) (q (w 0x1dc41bb83f90c72 0xba425c8463076e 0xfea082c77b0e1a 0x41c08281af8ca6) (w 0x41636f86f902a6 0x12e423183b700e1 0x333c0a981af05d2 0x4142c186e10df6))))) (q (q (q (q (w 0x49c06081bb047a 0xe441c383ff030a 0x107c2198863198a 0x2a4419d800b06ba) (w 0x33244278a1f04c2 0xa040e480290242 0x42082c01f0406 0xffc08281411666)) (q (w 0x6ec1308cc90052 0x61410182810392 0x7c4278a1f0016 0x1c60988070820b) (w 0x41c66785830df1 0x41435480708283 0x8f409381210016 0x7c6648a1f109e))) (q (q (w 0x1e24474887c820b 0xc8c17482ef10da 0x331423b80710fc6 0xcec082857f0842) (w 0x80c140823d1522 0xa4664884f143e 0x1c6093801f0242 0xba417784bb0f11)) (q (w 0x4161bb83fd0cd6 0x4143708a270d89 0x20ec33a85a101c6 0x3ec104893d0f82) (w 0x108412e82590022 0x2d8c3ca800b0afe 0xa040e281f7047a 0xa464282690c76)))) (q (q (q (w 0x2e02071c01f00e2 0x86a082c73f0076 0x4141bb862f047a 0x20ec09087c10b42) (w 0x1c43388421127a 0x3ec5da412781c6 0x1e220dbc3fd07ee 0x6dc17484bb01e2)) (q (w 0xa0431d81c50386 0xddc179812704e6 0x24f441d857f003e 0x38c2108671020a) (w 0x8f4014812100e2 0x49e00f8c3e81e3 0x1bdc35684710de5 0x86e0a78a16836f))) (q (w 0x6dc10d86310d69 0x20ec41087e1020a 0x27bc49e857d0fd6 0xa40788011024e) (w 0x10840718121003e 0x78c0710ce2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(5,136354341511296),(8,1425454),(10,487301631484064890391735115939970007236679),(12,109962371203209),(15,16644497569),(16,4766938253770728806273945974562991),(18,136905372213377),(19,70730351734161475378430087),(20,1499214),(21,14942313110799596929053),(22,13208765039629923311714),(26,53198639705774138227523718),(27,1117005965943611470),(29,14362001441),(33,1058442681200550027),(34,128451098641342737766514699),(35,932356183070220359),(36,1080951880157102161),(37,76171477184638290309906446),(38,100953940049993599566864398),(40,1414163272303001629),(42,131950053294161),(43,8855504637148823773366),(48,139104597278907),(53,14942159963120948363279),(56,16644972727),(57,8523395675534191108231),(62,11745362062),(64,136904701501641),(65,132506923581627),(66,4612167947022185611293),(67,1139547061273763946),(69,17833426938439130822189073),(71,24830951459),(73,14966808751),(76,139104395845792),(81,2028471242300489109506482273075206),(83,86447051503473951885164656),(84,1117025214175707296),(85,132506050601113),(87,6936818044912077586583),(90,16980590749),(92,9150670557277515866319),(93,4503229787095226702500020244135953),(94,1117025214175879373),(96,1135043455203942416),(98,1139514072368595121),(101,9335137998015013961932),(103,129204428070927),(111,968358042658816138),(112,118211460300960),(113,16644530359),(117,139100771762353),(118,1135035759427666013),(119,10738581550),(120,1117015315416481917),(123,1396163716932059174),(124,1126002722589614234),(126,1134992876326101017),(132,21270183481367067735327128900281384994),(134,14362787926),(137,1012721393541574235948188811274),(139,102814874558598),(140,10470252679),(141,16778748079),(143,1666390692912095282),(144,16644497423),(146,576517383058546767),(147,136351724200093),(148,576493191587774490),(150,4665414777546231610184400822984736),(152,85772108693537),(153,1558296054108479517),(159,12766281923774676959310),(160,9298275991627766390811),(170,122056328028305),(171,563013732679901244),(177,990906280922259601),(184,1819509228529057826),(187,255045873673483133110011969546),(188,13208413748962376736809),(192,10846928735012546469894),(193,157232109068302),(194,1135043458022514746),(197,8523413684433464967302),(198,139103993274521),(200,562995037089275929),(201,113648325319812955382153328),(205,104580717400733504317603866),(208,563013732679901276),(209,1139532216256880847),(210,1342130966965346314),(215,3394561240968422703118),(216,69520134529876093897367686),(218,76473708761179823835635920),(229,562982392705556505),(234,1040445325121503367),(236,190771106373687),(240,100067437764751),(241,792729753094307879),(247,968388829588406417),(248,1121517817142968477),(252,129204361502862),(253,132506923163787),(268,544997684231667760),(276,1711436585998581820),(284,28723617905),(285,139104865444022),(288,1288118013711278135),(293,14351864157160289263626),(301,86447494099214436525146126),(303,122608097312922),(306,1080949682677350433),(318,136903761993935),(325,4611951758295139794958),(332,623994323983012590088373002272),(333,56826586155608937123874756305851858950),(336,116009685147786),(338,12027664488512367419398),(339,12027736546106405347334),(340,12027736550504451858438),(341,76473708761179823164465352),(342,199027308986435),(343,1126003273486229651),(349,16107954254),(350,139100771762346),(351,1771099123350495215630),(356,1135039062928728152),(357,579418204928159529598537957390),(358,1139532765475348633),(360,1058448728581857422),(362,136905304703000),(364,32439284269081),(365,138555176919241),(367,136905372426369),(369,67103057626868087918829708),(370,157783878459414),(371,14027415695),(374,66528037625944),(377,576529478961520719),(380,1288131758478589974),(383,68727597793372),(386,132505983983792),(387,129208052957371),(389,999912930488664206),(391,72846414743953479778762928),(393,6973134995331714564110),(394,576520133112619050),(395,118761685926038),(396,70428083376767420421308561),(398,1121518366428995729),(399,856757880894989669439354650646),(400,1504261104783188038),(404,139104932716704),(405,139104865845435),(408,9335174029561080455375),(414,614088989837314325567086264472),(415,1139539363417907338),(416,136903627743435),(419,122060287959197),(420,136355549159553),(421,16980222139),(423,916151798998420677817390448690),(424,579423041480217957366827696266),(426,1085489569880154254),(432,136905372631185),(435,1139548159242592465),(439,247614305056154502556540813318),(440,8486497688185728516296),(441,1062978719843836079),(445,1540340479806816278),(448,139100771762351),(449,129205234262198),(452,11745337377),(453,122060556402845),(455,8191291231262612177035),(460,1139543212379840688),(462,132503768899729),(467,88520820523067),(470,2089306092919755649107823954173966),(473,1932146505192570894),(480,8191349782456284315798),(484,12322933991431280402446),(488,9150666003644001427535),(489,616566682935535485006744502326),(492,999917329071677587),(496,136903627759817),(505,12322843919989092868110),(512,1058470172212830383),(519,1126029113016328362),(525,1121528814138884313),(526,37480832969660159670681634),(535,1058448728716075162),(548,194620672491619),(553,1058470169796755610),(556,1139543211775819936),(559,12322934004626561294353),(564,767592345192441872949510070319),(566,1117024664487215270),(567,1053969871657287846),(568,100949475365900790123339790),(579,13282160193960348811304),(580,13282196226605859799080),(582,132506722107567),(588,1711436585998180381),(596,76171514195249168723312784),(597,972891882144399517),(598,8892389111500186714283),(599,9335137995265630986447),(600,1540287703248658454),(603,10552357353810033074230),(607,8191349778607792300230),(610,18777556488058129388781529378379333666),(613,1639378441600868428),(626,1126029112076886194),(632,1135039061318180942),(641,16980582641),(645,76473450466225446849061040),(646,118761685942470),(660,96218408689806),(661,8523368657784717525126),(662,576493741612130333),(666,16913440979),(674,119305602539624),(675,1139548161054310577),(687,391851652233216014),(691,7708172342585058639872488351555610),(694,626468390562245557586761474252),(695,1932092074401251350),(696,50180385245266858240042181398203031566),(699,2434166483349566530422012729810991),(702,3473536),(709,14351864145614343323654),(711,14499438098204019736582),(714,14942159955973048975366),(715,15089733908562725388294),(716,137454725710001),(717,1878033483897847834),(718,3449143),(719,3837386676579804241942),(720,3514655),(721,3547451),(722,3383424),(725,76171514195260714602135752),(726,3539072),(729,583941158771317946707411031906838733004810),(731,3547421),(735,170427993727014),(736,2351232),(738,3187015),(739,70376529477682),(740,10552672603039532548143),(743,122059750088793),(747,1288072926284922897),(749,3547439),(751,1288059731944095769),(752,3383607),(754,16624574905800796888285198),(757,3547447),(758,563016477834625053),(759,2744635),(762,13208332681418425950255),(764,14647165200672710262850),(767,14942313105852063088706),(768,1562817794134130717),(769,8892375600151817486536),(770,1080943082922696719),(771,122408203798455938494070850),(775,2596428235152164041324071425015822),(777,2810191),(779,3514703),(784,999913480378728519),(785,2842967),(786,3449175),(787,968387729405624455),(788,3514711),(791,190223900885021),(792,114860719424489438734409757),(795,3514715),(797,12617867424),(798,4722758341122505392198),(799,3948071662765778534479),(802,8191327264458147504329),(804,3449191),(805,9335097457919906816136),(812,3416427),(813,96768433111086),(814,3481963),(815,2974031),(818,2535600816102142132265419658395682),(822,3481969),(823,1117025214175772872),(824,136355549028477),(825,14161461427),(826,3416435),(827,8892330561956251828384),(830,1116992771535577142),(833,1134986279256711183),(834,3449209),(836,8191349783555661750414),(837,1044962122311327951),(838,69521425959608685430431946),(841,827011049595584393299989028878),(843,15938563409164618137660),(844,1116971880478416921),(845,68727597662268),(846,414376249654509590),(847,3440768),(849,16980369565),(851,1288072927291588630),(852,132505916858528),(874,1139532766347731089),(894,9261310487121888723118),(898,8892330563606123118745),(905,139104932831449),(907,1823994135250690054),(909,14832697501),(910,999917878961766557),(911,4722830383870988599310),(913,37783101309053563033845786),(914,136904097530013),(969,9298280541963484332243),(970,138555110064257),(971,14832836817),(972,1360149213027319825),(973,1085489570752233625),(974,2941231),(975,157234122457110),(976,1121531012289626272),(977,999917878492332189),(978,563012083009585200),(979,544999334170386520),(980,70376865300568),(981,3481959),(982,576519583088295974),(983,3088512),(984,972895730972352647),(985,1040449725315334286),(986,8191331766408306016398),(987,122060287844497),(989,3547423),(991,11142297321521979711530),(992,3506304),(994,1734183115005916004366),(995,1288077326143643680),(996,157234122457102),(999,127558852329543),(1000,999917328803635350),(1001,9224435015571264102539),(1002,1771099123350495248398),(1003,139105000128683),(1004,190221686292539),(1005,103914385932346),(1006,132505648357536),(1007,188022327394326),(1008,3481935),(1009,2744448),(1010,1085489570484134048),(1011,32341717509559933328547854),(1012,2842939),(1013,3416379),(1014,2580767),(1015,247718872374001686),(1017,139102718124192),(1018,1040449725382910154),(1019,139102113759385),(1020,16980353224),(1021,15906341024),(1022,1292565532004139034),(1023,139104999932064),(1025,3481903),(1026,14228791503),(1027,2810167),(1028,2914833287466688184345),(1029,3210102802479558344718),(1031,157783609982998),(1032,70374918905882),(1034,4722830383871055749134),(1035,9187559534128390611151),(1036,1508754259519782934),(1037,1117024664687747178),(1038,16979976352),(1039,1040432131183337622),(1040,3416445),(1041,6715335502891617730614),(1042,14315123807345938333762),(1043,1117024664419311718),(1044,16980361403),(1045,2048215),(1046,1139548157229023386),(1047,1139514072368496794),(1048,139100771664026),(1049,2213875031463086604326),(1050,18136064257745605194104854),(1051,1414163272303042586),(1052,2048207),(1053,3416411),(1054,414379550068752410),(1056,8191322757010028044430),(1057,190221686333466),(1058,1135022013384884302),(1059,139104395960529),(1060,137454725906634),(1061,2951834874649145196561),(1062,190767415115790),(1063,16980517024),(1064,1135039057694302232),(1065,1666400589724794962),(1066,1139547060938899656),(1069,130303940485286),(1074,1035913683047768091),(1075,139103053750487),(1076,70370891841550),(1078,137454725710013),(1079,896335691500381770113010188303),(1080,94905289007684416478355482),(1081,3449203),(1082,8634076139426088599690),(1083,3394592755169422950422),(1084,203963098349590),(1085,139103120334993),(1086,70376865202264),(1087,381132868086438622483239765877504878977034),(1088,16616688715103144019930474951534026758),(1089,2170465435547780508135207559380998),(1091,170428262178838),(1093,132505379938511),(1094,1139548159443116093),(1096,563012083009773610),(1097,270248416926547994),(1098,1666385743700254775),(1099,16645005529),(1100,1139548157295632477),(1101,12685009038),(1102,13355929156954645553199),(1103,139100771729578),(1104,1135043459364593742),(1105,132505916866767),(1107,1044962122311057582),(1108,8892330564155275083936),(1109,14765645969),(1110,69521425977624183921295560),(1112,190229672329275),(1113,37783101309046965963980814),(1114,1504246261309030447),(1115,1540297598852866070),(1116,1771099123350495215633),(1117,134704738697416),(1118,14564384972),(1120,132506990534832),(1121,16711885004),(1122,927827295346475041),(1124,67103537422388229521866887),(1125,76171218939260897250902172),(1127,14832787602),(1128,1040450275608486038),(1129,1941664),(1130,122059280818321),(1131,1062978719843958971),(1132,104580717400719213216890962),(1133,247607957310063223078670909446),(1134,594280738806801738289658585130),(1135,14228807835),(1136,16174973137),(1138,8855473083357954695207),(1139,122060287877280),(1140,8634040080387332194393),(1141,137451504222362),(1143,122060556279968),(1144,9335174029561080512725),(1145,86446682307337514650034208),(1146,819734300642893839),(1147,819750799357165583),(1148,1288077324331466777),(1149,2842911),(1150,2213875024315052933134),(1151,122060556312721),(1152,8389599320),(1153,70374918864922),(1154,8486322025257252274310),(1156,247613398214211335395356065798),(1158,1292566082363932698),(1159,3210102804680527839261),(1160,1121518367436062870),(1161,247718872373968910),(1162,247725469443735566),(1163,8855437073259412701341),(1164,13356005721448725102666),(1165,1121528813870252208),(1167,14564294809),(1168,1042415336882693115867868577814),(1169,16175136976),(1170,1288061931168702486),(1171,3948017610773687296014),(1172,1040453574546088093),(1173,1040449725517127830),(1174,11745411214),(1175,576504186167099418),(1176,3247018815224398929942),(1177,9187564045975697481904),(1178,247725469443768342),(1179,1139540462862303419),(1180,396364598112100366),(1181,576509136654090262),(1182,3408000),(1183,1558304300445851707),(1184,576529479565672540),(1186,16980238489),(1187,9187577559523492823249),(1188,1126030214742950090),(1189,576509136654090295),(1190,1286289),(1191,576493741612089370),(1192,576493191252230170),(1193,70372435574806),(1195,132505044041774),(1196,1932103069383385102),(1197,576490992228941846),(1198,69521425955105635693084872),(1199,96768432914478),(1200,136903963369680),(1201,1288077325875019802),(1202,235851150450710),(1203,1558304301116940314),(1204,13208413754460270772294),(1205,819740897712545817),(1206,16980517096),(1207,8560329705974331482318),(1208,9150666051479267770566),(1209,1121530463808970968),(1211,71032878404550149388493005),(1212,8523395679932775006415),(1213,7302553858654636807934968194465862),(1215,170430141227058),(1216,9335178538108913000636),(1217,1914088670873903174),(1218,9224435015574619799756),(1223,1040450275608510671),(1224,1126003273486385299),(1226,1288072926284955665),(1227,1139547609822265504),(1229,1288061930967343126),(1231,576529478961455133),(1232,72846414748457629229113520),(1233,8634076139976448901318),(1234,157234122375182),(1235,4722929492201660964893),(1236,16617114724944771795730637837180223498),(1237,11812470941),(1239,1558314197728223261),(1240,1562779309213696025),(1241,1085489570752209041),(1242,122059549286545),(1245,508965587066789905),(1246,1974429),(1247,190225914150986),(1248,157236001480729),(1250,1135044010866090200),(1251,1126003273485410331),(1252,3948071662766114136143),(1253,139104060407995),(1254,70370891874326),(1255,1121518366965891229),(1256,3209999211443402309661),(1257,1035927981665935530),(1258,1058472368484516015),(1260,391845606865502237),(1261,3039579),(1262,936852637080494216),(1264,1117021358502240355),(1266,157785422118938),(1267,35062243361592060141821981),(1268,247725469443760142),(1269,391853853202710557),(1270,8855473062466562695215),(1272,98416425255046),(1273,12617777201),(1274,247607957310063223079140941863),(1276,1040455773166624934),(1277,126035239624321693385457746),(1278,1288077325875019790),(1279,93469629595694),(1281,114852675792873177769017395),(1282,1932092624492707862),(1283,1914089222441812010),(1284,1612398074985767010),(1285,12550799520),(1286,69823804979453883109982342),(1287,2028456387322359833842423351623686),(1288,247614305093061503154592694290),(1290,117657945169943),(1291,70370891898894),(1292,576504185160441873),(1294,1053942375476846643),(1295,16174768288),(1296,8855274904080005603375),(1297,66498742345056558871937164),(1298,576504185160417297),(1299,1288077323928805393),(1300,563012083009781840),(1302,1666395639640449079),(1303,999913480177057945),(1304,999917878961135639),(1306,122060220801225),(1307,1040453574210543817),(1308,1932103070188691482),(1309,576519582350196815),(1310,100067236438159),(1314,999917878962192582),(1315,15772401851),(1316,132503768924305),(1317,121510599155912),(1318,132506990485703),(1319,132506990485680),(1320,576487143736950822),(1321,1508772401461272598),(1322,222108463186019),(1323,1139532766012219537),(1324,1504313881341321230),(1325,369335855334293518),(1326,127008760782983),(1327,1085489570752659616),(1328,136903762043084),(1331,9298280541963484373208),(1332,1135044011470029001),(1333,8855486620552499159242),(1334,9298280536464919527625),(1335,139103993299146),(1336,67103352463980354708127758),(1337,8670969628123868012742),(1338,139103993299131),(1339,1126003273486483626),(1340,1085495068377850032),(1341,70376529608786),(1342,247613398214211335395356139526),(1343,1612416766616059942),(1344,108208048433055081739894822),(1345,121510062317725),(1346,16980467934),(1347,1139543212648317134),(1348,9335174027362258641084),(1349,9224435015574619824334),(1350,16175169744),(1351,8191349783005838442653),(1352,16174940320),(1353,121510196502728),(1354,1040449725315375251),(1355,9150666051479267893455),(1356,1139543211842961595),(1357,188022394642454),(1358,188022394642502),(1361,122060556337309),(1363,1562796904956870678),(1365,9187478468785476329632),(1368,113259361722383),(1370,111225898279992691517685777),(1371,576504186167099414),(1374,1080966175620202523),(1376,131951865233435),(1377,391843407506702350),(1380,9224218816401273733266),(1381,6936818044912077586578),(1384,1139548157295984793),(1385,8523413693231168536710),(1389,1126002722925133966),(1394,1504261104783187982),(1396,8191277710015483584660),(1397,9187519004480523329683),(1398,1134986279055695888),(1399,9298158931028374454428),(1400,1035927977034801206),(1403,138553297805468),(1404,1135029165378240668),(1405,999887086596071517),(1406,67103352950441142543122578),(1407,14228791441),(1412,576504738070741006),(1413,576519581544865806),(1414,96768768688143),(1415,1085489570752692436),(1418,136355549880537),(1420,255041945181199821217651351566),(1421,1121524415823773900),(1422,113813010899089),(1425,9150548930945954291766),(1426,136355549880529),(1427,1080981022584717456),(1428,190221350682650),(1429,1135035757279961163),(1430,96768768655499),(1435,1085489569477165209),(1436,132505177284623),(1437,8486321995566612815926),(1438,8191345279956504141984),(1440,927841582420713487),(1441,83568722632727),(1442,1855549574514278488),(1443,1612347497450889254),(1444,128106460790951),(1445,9298194954321929101383),(1447,9298276032309361516649),(1452,1630361895557521450),(1456,15772344507),(1457,1139547061005811899),(1458,203417436569687),(1461,8633913996085943459883),(1464,190229135458330),(1465,188022394642457),(1466,13872528070710125273191),(1467,111838994239001603929882651),(1470,1126029114626941098),(1472,70372703862798),(1473,8486430115490425069607),(1475,9187564043226314096814),(1476,3039519),(1477,12483526683),(1479,117659959230487),(1480,122060556402865),(1481,8486186851289478258711),(1482,100953939941889616323723278),(1484,132506722099345),(1486,1504245711217672239),(1488,170430141227046),(1489,1288061932712206361),(1491,1288072928097067030),(1494,121510598779033),(1496,103365838373009),(1497,4612194984014454849553),(1499,1288055334098911249),(1500,1134990677102207000),(1503,102266795638811),(1504,932341891634380939),(1505,8523413693231168536719),(1506,563012083009732650),(1507,132506990280849),(1508,118761148645521),(1509,8195009592078263245186414760230946),(1510,999917875270754449),(1511,916151800548483178192161341490),(1513,1396207703839662130),(1514,96768768688167),(1515,1121528813870244016),(1517,70370489188366),(1518,70372703862806),(1519,11745337497),(1521,2213875024314650247182),(1522,999917878760439953),(1523,16980574443),(1524,119311039062169),(1527,999920078052557007),(1528,576519582752784426),(1530,136905372541104),(1531,1121528813266370720),(1532,122060555886737),(1533,4612194957624565014554),(1535,1693419988130340967),(1536,1932076679426187289),(1537,1010267275345448851108805279782),(1539,1288072928097067040),(1542,139103053684881),(1543,9187564038278176047261),(1545,70376529518642),(1546,78623671582742),(1547,123315045737121698873409602),(1548,188022327369750),(1550,391843407506702362),(1551,576508584750481434),(1552,188031051685910),(1553,108202661326189092844003375),(1554,1126002721515749422),(1555,136905372786877),(1556,190223900925981),(1557,932341341542989959),(1560,702640709861343247),(1561,102816082436238),(1562,1288072927291637782),(1564,1004406083547480234),(1565,1053912687723536451),(1567,11745362077),(1568,62266542601580736218923030),(1569,4722848400468722704410),(1574,9150639005139001606187),(1575,166029410197518),(1576,355821206349496334),(1578,8154420235271450837128),(1580,1666385744035799095),(1581,132506721951920),(1583,576529479901134930),(1584,13208350699117684908079),(1586,1288061931168702478),(1587,1053910490579599466),(1588,86446830016421184703684640),(1589,86445796998753055089745952),(1592,103365905424529),(1595,927843781712404495),(1596,1288131758478589966),(1602,12550668433),(1603,139100771663923),(1606,136351925075995),(1607,837748699420811279),(1610,9150548933144977547322),(1614,1450030),(1615,9298240005716868702286),(1617,3948017606372419125262),(1618,16980517051),(1619,138550948364315),(1620,10552375358860546015254),(1622,9298212957725321977899),(1627,8523373161384681005198),(1632,563016480049291293),(1635,7708172398804795360006698150396024),(1636,16174547101)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2500260 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a416484c311d1 0x9842258cc70802 0x24f4410883b0fd6 0x168405385590ce2) (w 0x6ec0f281870f82 0x7f45d88127047a 0x38c03886710842 0x1fa053c01f01e2)) (q (w 0x277404a8017009e 0x21b417483230676 0xc6c1008281038e 0x13e4a680f0802f) (w 0x1474480815711d1 0x5c0c9828104c2 0x1a14663823d0402 0x1fac41d88210fc2))) (q (q (w 0x13c49e857d0d3e 0x156433880f1014e 0x1c4090801f0052 0x5e210857f01c6) (w 0x5c090823d0095 0x14cc2a3404b8842 0x1ffc13a84110502 0x15fc00f804b009f)) (q (w 0x1be42c386f68097 0x54411e86e080ff 0x1e543628ca7144a 0x38c03880290d46) (w 0x12c4a6804b002e 0x1d1c2c38748802f 0x7b43f380868097 0x9d440e82810022)))) (q (q (q (w 0xd243ca83d10096 0x1c407180170016 0x5e014801f0242 0x7e37d85850ded) (w 0x19c5a5881908e1 0x161436287730f0a 0x8fc00b40298636 0x1c642683f8802f)) (q (w 0x1cf2043cc330021 0x44447e40958222 0x23ac134863a814f 0x40c37340e38afe) (w 0x128432f832281e3 0x4860378762820b 0x110c25a830d1309 0x8d440383ae824f))) (q (q (w 0xe543cb86028327 0x86e00b810c836f 0x88e3b18b190f01 0xc720abc51d02ad) (w 0x292a114c9cf06ca 0x2c745e48bf911aa 0xda448b42378846 0x23bc45d423d95fe)) (q (w 0x8f211fc41914ae 0x26d407088bd06b2 0x20141c787f4847b 0x926159898f0722) (w 0x4341ee8aeb15f9 0xdfa12ec36d06ee 0xe4454988050fea 0x4cc3f488368573))))) (q (q (q (q (w 0xd0e10a85ec8593 0xd261ee87dd06e1 0x27021aec4790c1d 0x1fdc098436591f6) (w 0xa7406d859e86fb 0xe3651a80e086ff 0xe3e3fc84150842 0x1acc35e8b190d6d)) (q (w 0x1fc1ae86f8873f 0x1fe0a786f70de6 0xe7c03f814f0dd9 0x1bda03fcab1002e) (w 0xdfa1aec345029e 0x1af436086c308f2 0x110415d835d0d66 0x1fa1aec0170676))) (q (q (w 0xe3c01d835d13e6 0x4413a891f0486 0x105420c813106fa 0x7cc58c407f903a) (w 0x1e842bd435d80ce 0xb74280849486fb 0x1acc4dd873286ff 0x2e421c7c7350dce)) (q (w 0x7040e285790afe 0x1d5c2628788873f 0x11e423e847b0e1a 0xe8627c84f708a2) (w 0xe7c20a84111635 0xaf434e812c874b 0x59c0fb8011171e 0x6e40f6801702ca)))) (q (q (q (w 0x11040a583770746 0x4b61cf83ff0576 0x52c0fb88f30021 0xf44544844087a3) (w 0x27241fb86390f76 0x11dc20c812d05de 0xe943fc849106fe 0x7040e2839f07fe)) (q (w 0x20bc3a2412d86ee 0x31a21e8c0fb020e 0x7dc00887bb057a 0xfe400b863902ce) (w 0x2a24220814b07a2 0x6e41bb812d0dea 0x7141d2837f0832 0x4b61cf83ff0382))) (q (q (w 0xb5c096850d0435 0x4b61cf84110ff2 0x1bb4395837713cd 0x15444c0437f8e7a) (w 0x4b60e081c5025a 0x21cc2898445114d 0xe961bb81330c66 0x34410a88791459)) (q (w 0x11c21e8c6c70dce 0x1cc439a86b300ce 0x18cc3f08873145a 0xe941bb81330c6a) (w 0x146c1e8832906fe 0x9fc12380110a9e 0xe7c20c83ff0486 0x8042818017025a)))))) (q (q (q (q (q (w 0x2a9c099412d83ee 0xaf4374437f86ee 0x40c0318070874b 0x1ad400886cf02a6) (w 0xffc10081f70486 0x10641d2837701d6 0x4b400b81b9073e 0x9fc22040eb8436)) (q (w 0x108452287f905a6 0x3ae1cf841101d6 0x4b62bf81650ffd 0xe7e35f814f0de9) (w 0x10ac2bf827515a1 0xa040758244874b 0x109c215801704ea 0x265435943a5874a))) (q (q (w 0x1f0406d85a10e56 0x23144ec43d1939a 0x108c376873d0e56 0xfae00b84210436) (w 0xddc08f89db127d 0x4b61d2812c823f 0xfac210811f0435 0x24fa08fc215025a)) (q (w 0xddc37985df11f6 0x166c2dc43fb8db2 0x44037819d0292 0x47c1fd8bc3125a) (w 0x2e3c5c5821b0846 0x4b41f58421002e 0xa743bf411f889a 0x16ec3128921075e)))) (q (q (q (w 0x1bd42ef821506ee 0x86c5c5811f0db6 0xfac2108017171e 0x66a08fc44d025a) (w 0x47c36686e706ca 0x5c210821b0846 0x29ba08fc12d1716 0x16e441d83fd05d2)) (q (w 0x1b3437389c106ee 0x20dc4468a2c86cb 0x16e41fdc6750fd6 0x14a400844018afe) (w 0x524098805d00de 0xd92201cb8b05f2 0x86c1d2811f0802 0x2e3c1f584031716))) (q (q (w 0x47e0968421002e 0xba41778a6f0e89 0x1c9c0a68377121e 0xe9408f86cf0dd2) (w 0xfac21080170436 0x5343f7411f825a 0x2e2c36786e90e4e 0x4b42108017171e)) (q (w 0x8d21f5c11f02e6 0xe9410a83fb0bc6 0x2e3c10d8b8b0afe 0x5cc0968421002e) (w 0x66a08fc3eb023e 0x1b9c1b2899b11f6 0x2e3c1f5811f0d9a 0x108c00b8b8b025a))))) (q (q (q (q (w 0x47e210821b074a 0x912096c44914f5 0x1a8c08f4365802e 0xfae3f1804c823f) (w 0x5121c2c0b10709 0x43461a80db01e2 0xd2c02b43fb80de 0x9bc2bc8a751532)) (q (w 0x5c08f857f074a 0x47e2a9858100af 0x28da137c0571509 0x271c2e3434b917a) (w 0x11021d2c3771022 0x7a200cb15164a 0xb9417c440b804a 0x116a215c6e9081b))) (q (q (w 0x188c0994015802a 0x1b02232c3771536 0x11c64cf8585143e 0x1aac08189b1135d) (w 0x5c359847102ca 0x269c24580c088e3 0x141c28484c113a6 0x79c02e8ae50676)) (q (w 0x1b0431a81ff0fc2 0x67439189670022 0x21413381070332 0x156400b84710d6a) (w 0x1d0a238c40905de 0x1cca23ac745088e 0x195c244447d95e2 0x6962e881a48903)))) (q (q (q (w 0x1f62244c3e914d1 0x28220ecc37703b2 0xb843ee449188ee 0x1da2249c493092e) (w 0x113e22a844f16ca 0x11563b88b730dbd 0x125e3708ca711f1 0x6c600180770361)) (q (w 0x11b224ec05710f5 0x8945e544a58312 0x14fc5ba84850cca 0x13242ff851d0b0e) (w 0x1a7c34d82ff10e6 0x161c37586e30de2 0x1502242c51d0342 0x161c3d7851d0b0e))) (q (q (w 0x120c29f44b58df2 0x59457744bd8b0e 0xf3c37786c70842 0x12f42428387078a) (w 0x12d41e185a50d02 0x1be428e85590b0e 0x12161e18900879f 0x295225ac16515f5)) (q (w 0xebc53d8607053a 0x101417983771536 0xaec21086ef01b6 0x1bc400b86e7096a) (w 0xf3c28e84e10dd6 0x1be42c387c10c52 0x1bb41598472896b 0x33411985d702e6))))))) (q (q (q (q (q (q (w 0x16840a581670d5a 0x1bcc2d685eb0f82 0x1a0429f847716ea 0x10f428e85870b4a) (w 0x1b1c1e686ef0842 0x24041e183cf07fe 0x1b9a1e7c6f9096a 0x10f21e7c3cf002e)) (q (w 0x24c225ac43f17d2 0x8c31344bd86ee 0x8e4fc8a0d147a 0x2572262c30b0525) (w 0xacc26244c78c8a 0x11c623886ac898b 0x242432085230259 0x4b617882ef0b2a))) (q (q (w 0x189409580e7075d 0xfe431c86330b6e 0x1c22073c377107a 0x4ae0b5816f16b2) (w 0x8f21d7c1a713a5 0x154c416423d82ba 0x134e06688b8899b 0x136e066880f0bbd)) (q (w 0x137621e88ff1185 0x10721cec26b0739 0x98c44e81df02ea 0x29c32c8803080e) (w 0x1bc2dc85bd1946 0x101e083819d180e 0x16f440185710115 0x197443744df98ca)))) (q (q (q (w 0x1f72274c57d10d2 0x22a421f44eb8cee 0xfb453484aa89db 0x108c0b284b48957) (w 0x108c344844089df 0xde406a831e8a23 0xce4029887481ab 0x7a45a4833680a7)) (q (w 0xd34539431f8a12 0x924464852a86f3 0x22f4070843d06d6 0x142617384b88493) (w 0x274a291c165145d 0x70412c44fd89fa 0x175a0c3c18703ca 0x175a0e0c7bb0296))) (q (q (w 0xdd428c452782a2 0x198c2c585f90422 0x139c265841d0cc2 0xb1c01e800f032e) (w 0x176c5a381df14a2 0x19d42be87ab0b5a 0x111c5f88303127a 0x21545dc87a6807b)) (q (w 0xbd43fa86d90dbe 0xf5445e83db0786 0x25a2108c6d307ba 0x161c2be87ab0c42) (w 0xf5436988050842 0x1b82181c3dd0dbe 0x1b7c15583759202 0x7b40e8865a8557))))) (q (q (q (q (w 0x6640b982c30742 0x545f8845d12d2 0x147c17486690f56 0xc0c2d2857d0a42) (w 0x1b742c384790f4e 0x1b5c36c84470556 0x1b7c1ed83c30746 0x1b4c45e82fd07ba)) (q (w 0x5c0f040158db6 0x113454b89f91342 0x201400a8cb707ba 0x2e200ac6d307aa) (w 0x84436e40b9817a 0x5417a87f50172 0x22f41ee86d3100a 0x121436f401587aa))) (q (q (w 0x215437040b987ba 0xf6c1ee83d50172 0x2f600b86cc8173 0xf0c415855306e9) (w 0x260a0e8c3dd0dbe 0xd144b8857d052a 0x1b2a0f0c4e10b0e 0x57c0ff86c7080e)) (q (w 0x135c35485070296 0x11340f086dd11c2 0x5c47f86cd0d56 0xf5445e84210d92) (w 0x5436d83dd0dbe 0x156405c81d10d9e 0x20aa00ac3db0ff2 0x5405c81d10aae)))) (q (q (q (w 0x2e622681e0802b 0x15120e8c40905fd 0x1b7c36e84790b0e 0x78600a86d907ba) (w 0x23841ee80150369 0x1ea20dac3d503c2 0xf0c36f86e10b06 0x1b8428e83dd036a)) (q (w 0x6d61ee86df036a 0x52c03283f31329 0x8461c586c683c3 0x1b6c46b86cf0c62) (w 0x7841fb8a3b05d2 0x168c34787e11076 0x16942be893d0f76 0x1aac1b689470b5a))) (q (q (w 0x131c01283930896 0x10f4587833b06d2 0x1b840da842112c2 0xdc20f0c6d306ca) (w 0xd940da81e114d2 0x1b2c40a80bc83c3 0x255a05ec05d00ee 0x5c366818f0b3e)) (q (w 0x24441db80c7052a 0x1ec436c84210722 0x63e0da83571146 0x23405e81ff00f5) (w 0x232c1a081ed066a 0x271423b818f0526 0x1ec40128a690e36 0x78445187dd06ae)))))) (q (q (q (q (q (w 0x6d421086d906ca 0x10841ab897880f7 0xedc1c88a44811b 0x1aaa05ec4210876) (w 0x160c0a581671432 0x1c6c3638a670dbe 0x10ec22080bd0562 0x23436986e10842)) (q (w 0x1b6a05ec1b500f6 0x1943678a71148e 0x5c36683430206 0x1ec04686d30842) (w 0x2f41b486ab036a 0x84436f814b0dc2 0x2f40da8421086e 0x7863f18320831f))) (q (q (w 0xaae1338a470d9d 0xa540f086db0d36 0x104c1c886c7076e 0x160c0c786a907fe) (w 0x23436984210dbe 0x238419d81b500f6 0x1a5a0c7c6e1017a 0x84420481c10556)) (q (w 0x1aac03d808d0da6 0x10f437080bd06d2 0x1b6a0e0c421036a 0x31c14a81c103c2) (w 0x10f448883b7004a 0x25cc53387930a36 0x2343698421031e 0x2f419d81b500f6)))) (q (q (q (w 0x291416b892280f7 0x108458788e10ff2 0x24da05ec07b036a 0x130436386cf04e2) (w 0x29c408281030222 0x32c36d844705de 0xa4422584590296 0x1aac03286d90676)) (q (w 0x1b4c210843b06d2 0x1ec05e84111146 0x2a1436d40bd836a 0x20a45c5806514e2) (w 0x1b4c22c814b0716 0x10ec1b486ab011a 0x1ec05e8a370ff2 0x263a03dc1b50842))) (q (q (w 0x130c0e8408d8572 0xe2c3638a470db6 0x10840da807b0dba 0x130c17f40bd8dc2) (w 0x154c37080bd07fe 0x1b745b086db1056 0x20a205ec6df00f6 0x23436940cb8842)) (q (w 0x2bdc08185ab144a 0x1b842c280bd036a 0x1b1c0a5807b0dba 0x32c0b386ab02be) (w 0x41664284a8811b 0x1104473818f902e 0x1ec0da8421011a 0x175a046c0cb017a))))) (q (q (q (q (w 0x4205ec0650d26 0x7b40f9868b075e 0x113451487a508ee 0x2f43698a470db6) (w 0x16b43e087bb0c2e 0x1b743708585002e 0xcec0a580cb00f6 0x10f40b386ab0876)) (q (w 0x23621081b5011a 0x1aac59381010175 0xe2c0a581670d8e 0x1b4c0da8421087a) (w 0x234367833b00f6 0x108451a836a8177 0x99c29640cb8622 0x1fe436386e10b0a))) (q (q (w 0x2ec06587b7047a 0x5c36681b50842 0x1ec36e808d0d9e 0x20ec45883b68177) (w 0x319442585b9052a 0x1aac1a280650202 0xffc0a581670d8e 0x2ec21d84410e4a)) (q (w 0x1b740da84210da6 0x2ee04686cf00f6 0x7062c28267129d 0x8540e081a30dc1) (w 0x5c366807b0dba 0x6d4080843b0176 0x1b3c21087250d8e 0x2fec37041a3811a)))) (q (q (q (w 0x5c36686dd0662 0x205c1c586c70202 0x6d403d80bb0346 0x74604686cf0842) (w 0x74446880c70819 0x205c21e838b0296 0x6d421080bb0346 0x1b3c00b86cd00f6)) (q (w 0xe9c12440bb811a 0xd4c1a6835911a2 0x23436781b50842 0x1b7c03d86dd0b0e) (w 0xd0c37041a38176 0x59c363843d0ff2 0x10841478b27122e 0x5c366807b036a))) (q (q (w 0x2ec36f808d0d9e 0x1f445e9847283a3 0x2f2108c2d305ba 0x8441b588e70296) (w 0x185c0e88aff0d56 0x16b43e087bb0bd6 0x1b3c0da8421042a 0x2ec36f8587011a)) (q (w 0x1b4c19d80170d9a 0x68e03d86dd0346 0x1c6c37083430d8d 0x5c36683530fe6) (w 0x2ec36f808d0d9e 0x74621081b5087a 0x10f40d18a3506e1 0x7460e88421036a)))))))) (q (q (q (q (q (q (q (w 0x44094819913a5 0x1b1c35581f30202 0x7b40e8815f02ce 0x11e42d2866909f2) (w 0x1b3c19d81a30db2 0x1ec36e8587011a 0x5c36680bb0dbe 0x1fe402e88408347)) (q (w 0x7043dd86e118ca 0x1b7c2c382150b5a 0x10ec00b86cd0176 0x57c36381010296) (w 0x68c04686cf0882 0x1ec36e8421036a 0x70451286d28383 0x59c36386ab0202))) (q (q (w 0x68c220814b02be 0x1b3c05d86df0b0e 0x6d403d86dd011a 0x674084407b8842) (w 0x19439540bb842a 0x2a9c1fc41098d66 0x464018864b052a 0xdea08cc3ff01f6)) (q (w 0xc433c864b0c52 0x2b2410480050a2e 0x2e3c1bb8119099a 0x1524121815f02ce) (w 0x18ec28d89cb16c6 0x43415e87d7037e 0xc61368553002e 0x9b42a9801714ed)))) (q (q (q (w 0x1b7406887348233 0x6d602b856c8347 0x1ccc393819d0115 0x70600886e70d66) (w 0x27344348101191d 0x2e820e8c8691862 0x8462dd859d02ea 0x59c4cb80991035)) (q (w 0x18c3b086bf06b2 0x202a124c05700de 0xddc14e811100de 0x108c0868761171e) (w 0x432138c0170842 0x99c1a4883501a2 0x303c37a8af9020e 0x1dfc0be827117ee))) (q (q (w 0x11341218b870db6 0x140c0128c67042a 0x5c39981cf0a6e 0x44426d42718f0e) (w 0x5c399815f0dea 0x116443386a88557 0x34425e42b180ae 0x11641e182b1021a)) (q (w 0x1ccc10a80570556 0x1fe438242ab802e 0x1b6c0b28b3708b2 0x160c65680570556) (w 0x73c3a28271189a 0x136c36d42ab8f0e 0x82407d86f502ca 0x227c41880b50562))))) (q (q (q (q (w 0x5c39985530062 0xb7c3c440b58f0e 0xaac05a878b0b06 0x287205ac1990f0e) (w 0x66408c8745002e 0x8c405a85850f16 0x3344d285bb0b3a 0x1d1400b87330492)) (q (w 0x2d42c2878b0232 0x206c12186db0332 0x43205ac0b509c2 0x534374424986ee) (w 0xaae1ff84190596 0x19c0688a5315c9 0xda41f386b50d9e 0x116421f8a5f0676))) (q (q (w 0x43404c873d00ae 0x142a15cc0170562 0xaaa161ca49040e 0x1b3c16186b500ce) (w 0x1fe4219891f05c2 0x116439e82b9082a 0x73c626804b0132 0x67400b8b6b00ae)) (q (w 0x249c08642ab816a 0xb4c35a8a4500ce 0x10443fc843315fe 0xae619d805707fe) (w 0x34457286131535 0xfb4033810d0d9e 0x10f435a83c307ba 0x1cf419d82b909ba)))) (q (q (q (w 0x2dac1558329132e 0x15c05a819d002e 0xaae0cc8017057a 0xf7415cca1f0f29) (w 0x189414d42c38556 0xeb40ee82a30baa 0x1e14031817d01a2 0x1ce408686c50efa)) (q (w 0x1bf453b429b802e 0xae42a68017039e 0x9e613c81990556 0x21fc11985e10b5d) (w 0x1b040d188e5003e 0x1de43aa87350dba 0xbf420b8a1f002e 0xf0c05a819f02d6))) (q (q (w 0xae41f68017021a 0xa4c10082ab0586 0xaac15c83e9072a 0x230c17e829a8547) (w 0xa8c2c286e1190a 0x2d40cf816b04f2 0xb0c15c83ed0786 0x9e650581ed0556)) (q (w 0xa6e27882bb1555 0x1cd436080670445 0x34437042238636 0x4342c280290e72) (w 0x1241114029802e 0xa600b810d0052 0x4dc2f485b3003d 0x264410480c30462)))))) (q (q (q (q (q (w 0xbf437e804984b2 0x1cd436e86c10346 0x5c14987790eaa 0x34417e80488187) (w 0x1b8436288c30dfa 0x16143be87590e72 0x70c14d80290186 0x9a4642828103da)) (q (w 0xfa41f2854d143e 0x5ac0e782b907da 0x9e41e180b5033e 0xaac00b82c3021a) (w 0xdc3b340298332 0x239c0c7843c806f 0x5c08684210882 0x4143ca40498f2a))) (q (q (w 0x9a461c40c38622 0x5c0618441020b 0x5c082843c8187 0x1b142c286c0820b) (w 0x85c1068882831f 0x8cc118817502f6 0x1b741bb8190841b 0x127c1fb42238b0a)) (q (w 0x17a4336863709ea 0x3441bb820d0bce 0x1df43ac86e1108a 0x1cd2111c33b0446) (w 0x96600b87390b0a 0x7b411181f1003d 0x90c22082690502 0x271418d842308ee)))) (q (q (q (w 0x66408283ff0186 0x287c12c80490f2a 0xa615580b50052 0x2a6c39e83c30fb9) (w 0x17a43d586291846 0x67406882330bce 0x90c36740c382fa 0x6743a181850186)) (q (w 0x30c415810c8187 0x11342ab8b8708ea 0x32b40c285850e8e 0x5c155802916d6) (w 0xa605a819d039e 0x51c2dd859d0419 0x1814082c0cd0187 0x16143bc87550dba))) (q (q (w 0x41603181048447 0x1b82061c0630185 0x88c3be8759020a 0x1df2111c18f04b2) (w 0x23213cc7790b0a 0x88a14dcb8f019a 0x5940a580b50232 0x466014819902ce)) (q (w 0x5c39a85870e6d 0x1b3c08286b48447 0x1d0439d816502ce 0x67400b811916d6) (w 0x416014814b016a 0x1cec0b380c30d69 0x52c05a819d0e82 0x83405a40c38052))))) (q (q (q (q (w 0x18c0a385bb0b3a 0x1d6208cc0290296 0x943ab85830656 0x41401482ad0982) (w 0x27a2106c5b90cb2 0xa8e2c1877d190e 0x46415180250ef5 0x51c10681050332)) (q (w 0x30c014814b00c6 0x41401280288233 0x1b842c186de841b 0x59404642a382ca) (w 0x227c1048914811b 0x18c08c820d0546 0x30c014814b0332 0x82407d89348233))) (q (q (w 0x8360a5889f1062 0x8340b380250181 0xa40cc80c30232 0xaf439c40c3820a) (w 0x5c01287370b06 0x1b8208cc0170e4e 0x334046420d8486 0x46406180db021a)) (q (w 0x2d40ce8029020a 0x1b3a046c0170332 0x30c066808d02ca 0x67401481050232) (w 0x3182014c199016a 0x2e3a046c7bf0f3a 0x15c00b82b10a46 0x1ce42c18736816b)))) (q (q (q (w 0x4162c286e08187 0x46600f814d04ca 0x434155c0cd00f5 0x17542ce897f0462) (w 0xae600b806303b6 0x7b41048201031e 0x1e54014824304b2 0x53c04542c38406)) (q (w 0x87c00b80c48117 0x31e2062c2c3002e 0x87a161cb8b0ffa 0x244211dc0170476) (w 0x8ec2a98031055e 0x5c10f82210ce6 0x27a436e422180ae 0x8ee15c806303e6))) (q (q (w 0xa8c03189e90185 0x59c0a580170182 0x96411d818e855f 0x5940b382af004a) (w 0x82406282810296 0x1e3a062c2210052 0xafc0f98a210516 0x33403d8b8e8443)) (q (w 0x59c205818f0442 0x5c0a5816502be 0xb8a110c2590f2a 0x8ee5f28aff07da) (w 0x1e02053c14f014d 0x87a145c7850b0a 0x63a10fc01704d2 0x87c06242af80c6))))))) (q (q (q (q (q (q (w 0x30e00b80c2818b 0x87e0be82151065 0xae6080890d1745 0xb2e014821f0185) (w 0x1b9c04288c10e55 0x87c39c82730392 0xa400b82cb04e2 0x1cf2138c26109c2)) (q (w 0x434187833b0c7e 0x2fd4415850708ee 0x1d1422b801718b6 0x9c40e481850aae) (w 0xb2e1828bf684e3 0x1e0a138c26904e1 0x1f7216bc7850b06 0x1bca165c4230596))) (q (q (w 0xb2c3af808504e6 0x2e1c3c287430efe 0xa400b8025089a 0x9c60e7827104d2) (w 0xdc13980850df1 0x1e2413481850052 0x13aa042c2710b06 0x214165c42306ae)) (q (w 0x4040668be2810b 0xa8c37c82df80c6 0xa42c1808502be 0x61406080c304c2) (w 0x1bea042c26904e2 0x30c0af82a305be 0x29e03180a68547 0x93c03385ef0645)))) (q (q (q (w 0x50419d884505de 0x61415184e11522 0x304042878b04e6 0x984014826904e2) (w 0x2140e48bc6810b 0x5940128244810b 0x21604280170502 0xcd2138c0cd0d9d)) (q (w 0x80c04242a386ae 0x29342b58580810b 0x15c20a87f91346 0xe645c142df810a) (w 0x33415f87c503da 0x11643db814b1562 0x1b4c00b872b0ff2 0x211c02b84150a46))) (q (q (w 0x344232873c85c7 0xf0c433810d0062 0x1cac37686d305c6 0xa400b852305be) (w 0x106420a83ff00ae 0x21216fc085108e 0xc4c2bd42e392da 0x2ce404a8b430e7a)) (q (w 0xc41f3839709f6 0x116421f8a5f021a 0x5c39580570562 0x854414873c8563) (w 0x59c3698ab113d2 0x1cac158814b02ca 0xb7c02b8029002e 0x8a158c2e3010a))))) (q (q (q (q (w 0x228c00b84af089a 0x18ac3dd8ca885fb 0xa444d182950fbe 0x4340188b8f07de) (w 0x228c0a582e105fa 0x2644a283571156 0x15c16f82e30562 0x21428181cf002e)) (q (w 0x9160b282448133 0xb7e00b82b18502 0xb8600b89390219 0x2922171c4d90109) (w 0x140416f42fd82ce 0xc0e042850312da 0x2ac40ed83b30bb1 0x52c05a8148861f))) (q (q (w 0x17642d08c791716 0xc6c0148ab103b6 0x21420c84150132 0x329428381ed05fa) (w 0x2d617180850606 0x10fc0a5815f061d 0xc0c28381ed016a 0xa417182fd194a)) (q (w 0x21402b80990636 0xb0a042c08504ea 0x2e2c3ea8a21042a 0x133204cc0850052) (w 0x7cc3ea81c101f6 0x73c00b87350d66 0x2d604280c50052 0x12c393824304e1)))) (q (q (q (w 0x16143a340c5802e 0x57c00f825b18ca 0x16143c341c18296 0x16840e0425b8f16) (w 0x77c3e285d90536 0x52c12c8029002e 0x3440824271810a 0x41612c80170346)) (q (w 0x128c14284e30aed 0x174c2288659094e 0x14dc3df8447011a 0x19d45bb8250811b) (w 0x3aa0d1c7eb0cb2 0x9fc0e2837d0e26 0x8c55840eb80ae 0x40460e8099021a))) (q (q (w 0x5c0e78215089a 0x1b1c066842a8133 0x1ea04cc2430132 0x94408685f31802) (w 0x71600b8101183a 0x1bcc35681f30119 0x85404c81c50dee 0x90c0a580850052)) (q (w 0x3ac140815f02ce 0x288406288b8811b 0x23404280290d6a 0x3ac14081670296) (w 0x4043fe408d823e 0x7cc0a984d28133 0x230c37a87b70d7e 0xa420a84190ff2)))))) (q (q (q (q (q (w 0x1b6c02b80850f0e 0x22e2062c08d0486 0x13720e2c1f302a2 0x3340e286bf02ce) (w 0x15c12186db018a 0x214014808d0f0e 0x265c60684dc811b 0x2d2062c05702ce)) (q (w 0x23dc359811d029e 0xa0205ac1cf002e 0x2d4373815f01d6 0x9d40468017018a) (w 0xd6428888aa811b 0xa040f687be816b 0x87c0d182610ba6 0x12c4138215088e))) (q (q (w 0x73c00b8553114e 0x113440d82230052 0x21404680570802 0x234122808d009e) (w 0x99c053404b802e 0x22e43cc8a210f1e 0x8842de822d1006 0x52c12c80290382)) (q (w 0x9c40af801f031e 0x2140b28167055e 0x924038404f8096 0x1e3c56080230812) (w 0x22e40f9844d0532 0x5f4145804f0536 0x63c00f82af04e2 0x52c0b2816702be)))) (q (q (q (w 0x96401481cf002e 0x177a027c0850096 0x1d1c36e88710fda 0x1d2a046c78f157a) (w 0x2342c286e10572 0x9841398269003e 0x1e5401482430502 0x214025825b04b2)) (q (w 0x8040c7408d809e 0x21402580290116 0x122045c08d03da 0x1b84024c0db07da) (w 0xabc0a784d3057e 0x22c3a58201031e 0x12c12c87950052 0x2340f6804f010a))) (q (q (w 0xafc02486dc814f 0x63c157814f09a6 0x161404587470402 0x9643ca8029014e) (w 0x7b402780850096 0x5444284049811a 0x80414d818f1172 0x1e5401480170486)) (q (w 0x21404681ed04b2 0x544269408b8096 0x1e5401482d5014f 0x7b4042804b04b2) (w 0x1bc3f340eb811a 0x3ac0c782290576 0x96c3ca80550e8e 0x7c04681ed009e))))) (q (q (q (q (w 0x22c02580850092 0x63c053820c8093 0x7b402485850402 0x9643ca8029011a) (w 0x1d2a014c0850096 0x64a024c7470b0a 0x5f4068829d06ee 0xfe2025c017021a)) (q (w 0xffc37988650c02 0xddc2448bf70e36 0x4cc376404f8f0a 0x2fdc31b83ff181e) (w 0x12c11a85e906ee 0x34410a804f02fa 0x43401485510afe 0x3a4073404b802e))) (q (q (w 0x41c1bf8267107a 0xa741ff8c0f0dce 0x1ce4395873117ee 0xa42a8857f0096) (w 0x1ba2025c017021a 0x2fdc1bb8c0f0322 0x15fc02587270e96 0x43401485510aaa)) (q (w 0x299c5fb404b802e 0x15442bf848b0836 0x25dc461404f8052 0xa402583570fba) (w 0x10f2025c04f0afe 0xf743ee87e5115a 0x12e2bf804f0096 0x71c23185090069)))) (q (q (q (w 0xe4414083b70376 0x32c14988c90402 0x234c40b82db092a 0x10f44738441138a) (w 0x984028403587ba 0x7c2f182810fd6 0xdac38d82310402 0x10f4473844105b6)) (q (w 0x7a027c259042a 0x12f412c4051820e 0x7c4028887680ab 0x96421e804f07fe) (w 0x13c1e18054809f 0x12401a810d020a 0x15fc2aa85510096 0xa0201ac029002e))) (q (q (w 0x9841748199081e 0x85441b8b2904a2 0x178c31b87eb0222 0xa410a82310bd2) (w 0x112025c10504b2 0x27d446d888105e2 0x5a40bd82130416 0x274462885bd0422)) (q (w 0x54c03381451012 0x13c413c8259031e 0xd40254045803e 0x13e31d8a768097) (w 0x12c0248269002e 0xd400b882b021a 0x14654280288097 0x12e025805580ae))))))))) (q (q (q (q (q (q (q (q (w 0x299c22584d1024d 0x160421184270852 0x134449940858a06 0x2fda045c0290406) (w 0x12c0458085810a 0xb2201ac029006a 0x1b3c363810704ce 0x2fdc2aa83ff181e)) (q (w 0x140c37086cd010a 0x5c03d810d06ee 0x12e01a80290116 0xd4025826f10a1) (w 0x137c11840358052 0xc42dd86cf0b3a 0x2e3c03181f313fa 0x1b1c36e8851021a))) (q (q (w 0x1b4436b807b0d56 0x59c0a580170d9a 0x12e01a802502be 0x33452388870091) (w 0x3340a385bb0b3a 0x52c0148051055e 0x12c01a802502ce 0x98c107824c80a3)) (q (w 0x1445428258810b 0x14601a80250052 0x82402284e50091 0x52c014827b1586) (w 0x434211857f0096 0xabc12c80170842 0x57c00f810302ce 0xd4012805100ae)))) (q (q (q (w 0x1160dd8280806b 0x2f1a01ac03506c9 0xda4276404b840e 0x2f9c3ca4051840e) (w 0x5943cd408b8052 0x5942168a90811b 0x522053c08b006a 0x36c0888c591712)) (q (w 0x32c50f81848197 0x29c2218a8b088a 0x434033808d0afe 0x5c27786a9006e) (w 0x59402580c10186 0x154014808b006a 0x29e0b28a1e811b 0x21cc1db8c590219))) (q (q (w 0x12e42f8844508c6 0xb7c13081bb106e 0x50403381af05d2 0x238438d80370722) (w 0xc1419d83570852 0x80c2838505149e 0x30c00b808d07fe 0x614014804b0182)) (q (w 0x15401a808b014e 0xa6045802909a2 0xa40b28b370151 0x157a025c0350116) (w 0x36c0c2806f0222 0xb5c0538037053a 0x15c211810d0186 0x22c014804b0842))))) (q (q (q (q (w 0xd41218035002e 0x440fb82de8053 0xaac50a40358052 0xf7454d810c806f) (w 0x10641c5404b8786 0x22e0148c9c80ab 0x15c2b4852f17dd 0x6d419f8a6a811b)) (q (w 0x15ec2a78415086e 0x216c5968839011a 0x1ad402589bb0e7a 0x18943a286e90e8e) (w 0x1fbc2dd82e502e6 0x90c281803705f2 0x2e2c0b380570296 0x57c01a80170702))) (q (q (w 0xa4008808b0502 0xcfc535854e814f 0x105421a8437036a 0x140c0d481bf0af6) (w 0xa40088057006a 0x5c40fa84f48153 0x10ec01584770676 0xf0c1e580850a9e)) (q (w 0xb843f5866d0982 0x16e42de857b021a 0x319403887f915d6 0x17412e80810012) (w 0x2f040f389d30312 0x15c0a580a903ca 0xe043938b8b089a 0x1cd439787290dfe)))) (q (q (q (w 0x1b9c35982430d9a 0x57c0b3838f0e56 0xd4281808b0502 0xa400880a7002e) (w 0xac2a5808c8057 0x57c0b3838f0e56 0xd4281808b0502 0x1cac41c80a7002e)) (q (w 0x59c0af80a7071e 0x140c00b808b0502 0xc3402d402b806a 0x12ec2bc812f0112) (w 0x13540f381cd0fa6 0x154440e81f70356 0x9d401480110056 0xd60b982328057))) (q (q (w 0x4440f281731125 0xa040c282610376 0x30c1b281651416 0x44015879503fe) (w 0x309c4e9405b8052 0x5c0ff80250502 0x1c602d80290022 0x1240808bd50fdd)) (q (w 0x30fc134801f0232 0x441408243006e 0x1c412c805b0052 0x174489401f8056) (w 0xdc0f281e702e6 0x4400f814b02ca 0xac03882590052 0x7e014801103ee)))))) (q (q (q (q (q (w 0x2644cd40718376 0x12400f8199042a 0x57c2058037034e 0x1c4121863b10a2) (w 0xac014801104b2 0x7a015c01f00b6 0xa400881ff008a 0x7e015805b004a)) (q (w 0x1702012c34506b9 0x1744824029803e 0x1f042d08145002e 0x3ec00f8457000a) (w 0x1b7c11b86c28057 0x1be40a5814d029e 0xae08a802b008b 0x207c3b88c1f0e6d))) (q (q (w 0x1140158783152a 0x3ec05680b3022a 0x9c615402b803e 0x2b0c3b8402780f2) (w 0x274c0a5805d1256 0x1cdc0fb8a0b03ce 0x82410e89f1016e 0x95a002c007000a)) (q (w 0x16015800504d2 0x6c2013c0270011 0x2c92005c01f0016 0xae23583370a02) (w 0xcec3d281ff0f19 0x140138bc103da 0x154c3c885550f12 0xfda022c11b0afe)))) (q (q (q (w 0x18a431b83a90b9e 0x11419a82e90f82 0xa54159877106ee 0x1dc5e0800b0056) (w 0x15fc2aa844d004e 0x1600f80050236 0x2e00f8b0b0f11 0x253c481868f1405)) (q (w 0x9e204801f0b4a 0x24ba015cb8b0291 0x6f409b4045803e 0x422024c1e71136) (w 0x2124026405b9742 0x10842bf805d05ce 0x70c511404d8676 0x3102038c2730502))) (q (q (w 0x9a40274079803e 0x1e2027c0170afe 0x4459380710262 0x10a421181f70406) (w 0x108400b8b8f0862 0x1e600f8ab680e3 0x1cac39e81cb0dd9 0x1f2042c7670da6)) (q (w 0x21403c8011182a 0x1c414082730262 0x10c402b8423009e 0x108400b8243171e) (w 0x642014071803e 0x5c5c782bb0122 0x17401540198842 0x71c3e085a10032))))) (q (q (q (q (w 0x13c100894d0502 0x10c42108017171e 0xda402b82db0486 0x1f0200cc01f00e2) (w 0x7c434402b803e 0x1c64b1819a809f 0x1f623982950fbd 0x8cc02d89a50e4d)) (q (w 0x16c0b9807c80b7 0x1674210821b0846 0x1f042d0869f0c4a 0x19f453d407d803e) (w 0x1f406d873906ee 0x86c222844b164a 0x64210801711c2 0x2e5203ec01f00ae))) (q (q (w 0x42042c0db0212 0xfac02e8ab1125a 0xaec02d817308da 0x2142d0869f0b3a) (w 0x2384469807d1516 0x1f0430b857f0862 0xcec10d80170032 0x16e00f84230842)) (q (w 0x36c37f872f1211 0x1f6088814901aa 0x1c0406d8a7d17b5 0xa7c03e87270e82) (w 0x1941928323052e 0x1a7c31284210436 0x1f0431b86170b42 0x7fc024407d803e)))) (q (q (q (w 0x2ce43768011017e 0x2f6c0a786d300ba 0x25406d87c7144e 0xcec03e872b0e7a) (w 0xe1c10d84310852 0x1684211805b164e 0x7c21080170f82 0x2e9c02e80ee8093)) (q (w 0x1acc08880db17b6 0x168402486b70d6a 0x108c10d80170f82 0x12600f84310842) (w 0x7c21082f30219 0x1afc0fb82d080b7 0x174558801100b6 0x1b1421186b70092))) (q (q (w 0xf141d5405b80ae 0xfd403ec10b1212 0xc8c5ed8297053e 0x189430b805b064a) (w 0x1b0c19d869f0f82 0x108c35b86bb0032 0x43435980db0d5e 0x179202dc01f0842)) (q (w 0x2260b5816d02d2 0x1242bf886d0705 0x2361e289088117 0x19458482e90115) (w 0x22e00f833b00b6 0x5243bb836f00f9 0xa5c14f82f105d6 0xc8c0428ae50256))))))) (q (q (q (q (q (q (w 0x168430b865d064a 0x1a7c3e0857d0c4a 0xcec211808b0016 0x19400c8421021a) (w 0x287a005c01f00b6 0x2c15d80490862 0x1bda024c0170017 0x2524545405b879e)) (q (w 0x15fc19183eb05d2 0xaec19d84210846 0x1f600f804906d2 0x1f4026806f01dd) (w 0x10842118b2512de 0x1f0430b80190862 0x7c02483690576 0x7c1bb8c5e809b))) (q (q (w 0x1014264894080fb 0xbc41fe4085803e 0x42c06a408b821e 0x266222807c8123) (w 0x24242cb8c1707ed 0x168431b80910116 0xddc34f87c10c4a 0xa7c04c877b0e1a)) (q (w 0x26600f8283052e 0x17445a81f90021 0x2bfc1c38099064a 0x1241b482bb009a) (w 0x1ce204cc33b0032 0x11143a58c59002e 0xc8a053c04d00ae 0x1bc45a80a99422)))) (q (q (q (w 0x1ce40b98ba0815b 0x6cc592818708e6 0x146410480a70042 0x1674222857f06ee) (w 0x1c3c056801110e6 0x18dc04880990efa 0x185c34f86250b42 0x108c21080190f82)) (q (w 0xaec0268aff070e 0x15c19d804906d2 0x2d2c22d4021803e 0x1e3c0108b4f0f0a) (w 0x1a7c32484450132 0xda402687c10c2e 0x15c21180190092 0x1134210821b003e))) (q (q (w 0x75c4ad4019809a 0x8600f8129042a 0x14fa024c01f0a79 0x7c27b404d803e) (w 0x29e00f84f28133 0x1592056c01f0ac5 0x7c4a940b3803e 0x2fe00f894a816f)) (q (w 0x1692060c01f0c79 0x7c3d440c3803e 0x35600f85ac8197 0x24f2073c01f0d3d) (w 0x7c2be40eb803e 0x41600f89508203 0x18c208ac01f1399 0x7c0924119803e))))) (q (q (q (q (w 0x49600f87ac823b 0x2ad2093c01f14f5 0x7c2b34129803e 0x4be00f8c3a8257) (w 0x2e02099c01f1029 0x7c43e4137803e 0x51e00f89fa8283 0x1c7a0b4c01f17b9)) (q (w 0x7c4814185803e 0x63e00f88dc830f 0xbca0c8c01f1021 0x7c50b4193803e) (w 0x6a600f8bf08347 0x2f6a0d5c01f0629 0x7c49d41af803e 0x6d600f83d08363))) (q (q (w 0xe920dec01f1885 0x7c60941c1803e 0x4b600f812c8387 0xf20e2c01f09d1) (w 0x7c0f0403d803e 0x2ee00f80ba8397 0x110a00fc01f03a1 0xaa005c43d0016)) (q (w 0x93a0e6c4091472 0x41c20482670256 0x74610a80b68257 0x7860808447140d) (w 0x32a0fac75f0ec2 0x59401b41f98786 0x82e10a81bc8407 0x1cdc66088670e71)))) (q (q (q (w 0xf7439386e707fe 0x83e4808738841b 0xf0c1ee873710ce 0x83c44b80608423) (w 0x18639b82110786 0x182107c4850e6d 0x23fc359406187ba 0xf7442a415382a6)) (q (w 0x54a108c291051a 0x108403086e7041a 0x54e1ef807b117a 0x2cea106c0610419) (w 0x8443998b450172 0x2014395820f0e72 0xf0c52f843f0e6a 0x30c39b83d507b6))) (q (q (w 0x83447f86b307ba 0x6a205cc8bd0842 0x2414399847d0332 0xcd415a82e905ea) (w 0x17447b87b30616 0x1cac4cd8c65018e 0x23fc05c8439096e 0xac2d08153041a)) (q (w 0x108445e83df00f6 0x18603087270dce 0x66a05cc49d0d65 0x41c5c78945031a) (w 0x18dc54d80310e4e 0x1b9c1e1802b0c52 0x3082083c061021a 0x4340a9c02b0c52)))))) (q (q (q (q (q (w 0xfb45c7420d80c2 0x1cda030c061041a 0x41c39c80611202 0x259401540618786) (w 0x8360868b8f020f 0x121439b83dd07da 0xbdc43a420f8786 0x42413e8a730666)) (q (w 0x6c4027829500ba 0xfa418e88c30786 0x184107873900ae 0x1acc0a883dd021a) (w 0xf741f4831d171e 0x83c39c805700c2 0xf0c10641b18d9a 0x10641b38aa2841b))) (q (q (w 0x83c39c8057041a 0xb439a421380c2 0x12bc19b873108fa 0x1740848cb7069a) (w 0x1c9c07381370c92 0x1acc0a882130aa6 0x22f41ea823d0422 0x1b340d88737041a)) (q (w 0x83c39c805700c2 0x42419d8958805b 0xb3401588230e66 0x5640c6849d096a) (w 0x1ce420c8057005a 0x15ea016c061041e 0x10644b540618ff6 0x53c05c418d8d9a)))) (q (q (q (w 0x1b9a0c6c18d0173 0x1aca0c6c18d0832 0x2e437341b1929a 0x25ac36640b9929a) (w 0x8fc03040b98172 0x2e402b89b504ee 0x2ba2030c18d0296 0x2c02b891f01ea)) (q (w 0x52c0a882770d9a 0x2e603086b3031a 0x1acc05c814f0dcd 0xb4221406180c2) (w 0x53c359835f0173 0x2fe207ac6e70296 0x1b3435981630032 0x1b9c07a814d029e))) (q (q (w 0x3214660872681eb 0x1ce40a582430e6e 0x1acc07a83ff00c2 0x1b9c0a686cd029e) (w 0x10f20b1c94d01eb 0x29520c6c14b005a 0x43403e80850c0e 0x1cc41a5867d1202)) (q (w 0x19c0f982191166 0x90c39b8bdf0e22 0x1ca4397873506d6 0x1acc07a80610e72) (w 0x634188833b02c6 0x3d40a58cc90e56 0x19e0c680f51506 0x63403384170a45))))) (q (q (q (q (w 0x58e211806781ea 0x16620c6c7e10201 0xd14399861714b2 0x7b439a8bb30056) (w 0x42413982811992 0x15fc07a814b0d66 0x1ce403381630e56 0x7b6100816380c2)) (q (w 0x25c017871b0171 0x640b181ed00b2 0xbe07a814b00ce 0x2e3c0868b23020d) (w 0x3d40a881b080cf 0xc1a017c02f0d9a 0x70204bc9c5091e 0x1cdc33e869b04c2))) (q (q (w 0x1f641748727012e 0xffc38d863707ee 0xddc22187330056 0x1cac086802d0326) (w 0x108c00c84210e72 0x25e0ae857f00ae 0xb405cc15d1799 0x2cf41c54097812e)) (q (w 0xd4c07040f582be 0x57c07a871b082e 0x2e3a033c06701eb 0x19a0b1c0c711a2) (w 0xa5428640678846 0x117c1a28325021a 0x104c0f883d30212 0xb404b800b0d66)))) (q (q (q (w 0x2a3c00541b18e6a 0x30c3408bfe83db 0x6c439b867d0e6a 0x1cc439a82390c2e) (w 0x1520d8c73902be 0x15601681b100ae 0x2f621d833b0179 0x36439b808d07ed)) (q (w 0x29a40488377023a 0x16843148637021a 0xb041b1802b01c2 0x106438d8417009e) (w 0x2c395810907fe 0x15404b815f0fba 0xbc37f872f0e62 0x112403e4055805a))) (q (q (w 0x56425586430e6e 0x4345c781930226 0x15c00c84210e72 0x15422b87290dfe) (w 0x1acc4ca810f0bae 0xbc01585a1012e 0x2e3c49480bc811b 0x4242eb808d0156)) (q (w 0xb401780970d66 0x185c2d0872b00aa 0x89c000408d8056 0x190422485130a32) (w 0x43c00983f50e2e 0x4dc57283230136 0x4242eb89950792 0xbc39486ff0d66)))))))) (q (q (q (q (q (w 0xac30b85a10e56 0x1acc1a280e710e6 0x23439a80970e56 0xe2a046c05508ae) (w 0xd4c38d8423005a 0x2040334097811a 0xb422087a302b2 0x23404b842300aa)) (q (w 0x1c9413e81ec80ab 0x4ca033c42302be 0xcc62a408180c6 0x23609b87268067) (w 0x6ba04bc1d90dd1 0x1194367409b8042 0x1edc1e18097029a 0x18401b80570262))) (q (q (w 0x1fe4018803b002e 0x2bfc070409787fe 0x4c42088415012e 0x11ba04bc4190296) (w 0x17ac5d08be702e6 0xd2c01d80d50486 0x148c03f82dd05a6 0x25c0a5884f0ff2)) (q (w 0x5c030841500ae 0x15c36a809680c3 0x21cc073406180c2 0x25e50783f680ff) (w 0x29b205ec56f0055 0xd1405440d9851e 0x102442140a98792 0x44e0ff891a821f)))) (q (q (q (w 0x2792040c1f30101 0x8ca08ec79f0222 0x7400441b182fa 0x109443a801d8162) (w 0x10ea0ecc385076a 0xe141d88425119e 0x12cc2c041ed8162 0x109419c842503d6)) (q (w 0x291c0a5801e83d7 0x7ac008843d0716 0xce41a983591526 0xa840ec801d066e) (w 0xed41d88425018e 0xe44402401d870a 0x7e0b284ef0882 0x20141c880f30015))) (q (q (w 0xe141d881ed06b2 0x5c00e800301ca 0x5f4092400b8162 0x4455881ae803b) (w 0x39606d81d08163 0x21cc143828910a5 0x226409340f381ce 0x9b4212874d025e)) (q (w 0x15fc07987590062 0x4be24d82870512 0x4bc41480f30eb1 0x2f5c0e5874c81e7) (w 0x2e1c08981ff0676 0x126c1158283089a 0x6a2079c0f30eae 0xa241428011033a))))) (q (q (q (q (w 0xcb43a641138e76 0x130402e8507064e 0x19640cc82ad03ce 0xac07581a90c2e) (w 0x126c14482850506 0x4be079811303fe 0xd5c1658241063d 0x36c60c862b0f76)) (q (w 0x23420e5c1ff0456 0x472005c98f0016 0x4761438285018e 0x4743d9805d14b5) (w 0x72c3a78287050a 0x52c165411d8e76 0xc9a08ec1ff023a 0x6a430b8199161a))) (q (q (w 0x4bc08e874d0056 0xa0c079811303fe 0x1d3a079c289050a 0x108c210874d0182) (w 0x30614382850506 0x44e14382891129 0x44a08ec18d1739 0xa0c08e411380fe)) (q (w 0x291c3a9411d850a 0x1cec06080f3025f 0x4743a640c18226 0xdcc27e848c81e7) (w 0x8ac089873b0366 0x1cea08ec0c10896 0x13fc4e9418d8226 0x44c39d81b306e6)))) (q (w 0x474060844b0456 0x4763d581008227 0x44c38a817d08c2 0x3043a882890506) (w 0x227 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(2,9150517408498885935224),(5,127008090284239),(8,1425454),(10,1040450825363849240),(11,183),(12,1827025),(14,481941789675544623),(15,999917878693716121),(16,2176963524517500731407),(17,8523413693780991590574),(18,34155954825249060334985233),(19,562982942729805850),(20,287),(21,428),(22,14564114486),(23,12214255649),(24,16980295867),(25,547233880043450850055872970886),(26,170435509936150),(27,10200997911),(29,14362001441),(30,168798166894700920821188868643951332343842),(33,1058442681200550027),(34,43433863675930),(35,932356183070220359),(36,1693419988130267224),(37,1540367976322482198),(38,206716307144808),(39,2147663886),(40,132506050625681),(41,8634076139426088837262),(42,12215099446),(43,2072799),(45,1117024659453222940),(48,16980353057),(51,1121510118883827856),(53,14942159963120948363279),(56,856740954015589664296890794010),(57,8523395675534191108231),(60,43433863675926),(61,14429650968),(62,68727597711447),(63,371),(64,508963386433069073),(65,132506923581627),(66,68727262289997),(67,102814069145646),(68,247723820377620494),(69,190221015179275),(70,837769589873180686),(71,24830951459),(72,12766687287315572318227),(73,14966808751),(74,113262180548635),(75,470967413034723255374978923203506817089542),(76,1657386792527724592),(77,265742617738952726),(81,2028471242300489109506482273075206),(83,1657386792527921200),(84,55497560983919755425553331417147121678),(85,132506050601113),(86,1711436585663037500),(87,6936818044912077586583),(88,927837190413828118),(89,1711436585662906428),(90,113810192081038),(91,3691397142),(92,122060287484049),(93,309517352276665844811805614114),(94,47834259308566),(95,48384350666807),(96,132506653843511),(97,413),(98,16980582545),(101,8121122904),(103,129204428070927),(106,432),(108,1135044010798940361),(111,968358042658816138),(112,118211460300960),(113,122608097165466),(114,5838954551),(115,420),(117,416),(118,1135035759427666013),(119,10738581550),(120,100066027552795),(121,13824974895),(122,122060220784797),(123,1396163716932059174),(124,1126002722589614234),(126,1134992876326101017),(128,424),(130,32438948806682),(131,5906292758),(132,927841588460568591),(134,14362787926),(135,1558314196385636378),(137,132506922278967),(138,2147696662),(139,102814874558598),(140,14021083914122044071965),(141,16778748079),(142,359),(143,2072763),(144,1080977167783157775),(146,58830784872486),(147,7785431122),(148,13577312602188029493265),(149,114860719424487788259008541),(150,170158133145859495819728945311153234526214),(151,122058340909123),(152,85772108693537),(153,463901001410535438),(155,3959685134),(159,12766281923774676959310),(160,8121024600),(163,15385147571206043172946),(169,14563336214),(170,122056328028305),(171,563016481458970684),(177,8523368653384993406999),(180,3959685142),(184,1819509228529057826),(187,255045873673483133110011969546),(188,13208413748962376736809),(192,10846928735012546469894),(193,157232109068302),(194,463901001343385614),(195,6174687258),(197,8523413684433464967302),(198,12482797623),(199,72544035498868367010684970),(200,6174728218),(201,68726658097231),(205,104580717400733504317603866),(208,563013732679901276),(209,2147721230),(210,1819512527466618890),(212,58830449360938),(213,59380809195562),(215,1745010702),(216,1396172513025056790),(218,7600878292671192629274),(219,1085495068377948360),(222,481917599077490714),(224,9224218816396844040279),(225,7785340978),(226,549708249222767296874497179670),(230,563008782595235866),(232,3959873558),(234,1040445325121503367),(240,59380809392170),(241,792729753094307879),(247,968388829588406417),(250,8634112167667311427626),(252,14563614836),(253,132506923163787),(257,10804977687),(261,481917599413035034),(268,544997684231667760),(269,1753174),(276,1121518363744641169),(285,75263823580239281930772620),(286,122060220375185),(293,14351864157160289263626),(303,122608097312922),(306,1080949682677350433),(337,1085489569880162446),(338,12027664488512367419398),(339,12027736546106405347334),(340,12027736550504451858438),(344,136352059801776),(349,16107954254),(350,139100771762346),(364,32439284269081),(365,138555176919241),(374,66528037625944),(380,1288131758478589974),(383,68727597793372),(387,129208052957371),(395,118761685926038),(396,70428083376767420421308561),(399,596754201993319784273983955086),(404,139104932716704),(414,614088989837314325567086264472),(417,563016477834666013),(419,122060287959197),(423,916151798998420677817390448690),(424,579423041480217957366827696266),(426,1085489569880154254),(432,136905372631185),(434,2031768),(440,8486497688185728516296),(444,1058467972115964102),(445,1540340479806816278),(452,11745337377),(453,122060556402845),(454,999917328468091040),(455,72544183072845150305247286),(462,132503701790865),(463,1053928084376207393),(480,8191349782456284315798),(484,12322933991431280402446),(487,1116978477884383260),(492,999917329071677587),(496,136903627759817),(509,86446092128650433069965344),(512,1117024664621400224),(535,1058448728716075162),(548,194620672491619),(551,24832032869),(553,1058470169796755610),(554,12618689956782866890840),(556,1139543211775819936),(564,767592345192441872949510070319),(568,5756032738070379487248),(574,1053968768856514614),(576,15053083657681976754216),(579,13282160193960348811304),(584,1612416773058781282),(585,1117020816129253536),(587,86447494099212237502341152),(588,1711436585998180381),(590,16979796113),(594,9150666051479267565703),(598,8892389111500186714283),(600,1540287703248658454),(602,999920077448151193),(603,10552357353810033074230),(607,8191349778607792300230),(610,69823657405504043890573454),(622,1121518367771197585),(631,14765645977),(648,995409880751014030),(657,122059750998169),(659,1288072925815160849),(666,16913440979),(711,14499438098204019736582),(714,14942159955973048975366),(715,15089733908562725388294),(718,3449143),(720,3514655),(721,3547451),(735,170427993727014),(738,3187015),(740,10552672603039532548143),(747,1288072926284922897),(749,3547439),(757,3547447),(762,13208332681418425950255),(770,1080943082922696719),(771,122408203798455938494070850),(779,3514703),(788,3514711),(791,190223900885021),(795,3514715),(797,12617867424),(804,3449191),(812,3416427),(814,3481963),(823,1117025214175772872),(825,14161461427),(826,3416435),(830,1116992771535577142),(833,1134986279256711183),(838,69521425959608685430431946),(844,1116971880478416921),(845,68727597662268),(851,1288072927291588630),(852,132505916858528),(894,9261310487121888723118),(907,1823994135250690054),(909,14832697501),(910,999917878961766557),(914,136904097530013),(981,3481959),(985,1040449725315334286),(986,8191331766408306016398),(987,122060287844497),(989,3547423),(995,1288077326143643680),(996,157234122457102),(999,127558852329543),(1004,190221686292539),(1005,103914385932346),(1006,132505648357536),(1007,188022327394326),(1010,1085489570484134048),(1013,3416379),(1017,139102718124192),(1018,1040449725382910154),(1020,16980353224),(1025,3481903),(1026,14228791503),(1035,9187559534128390611151),(1038,16979976352),(1040,3416445),(1041,6715335502891617730614),(1042,14315123807345938333762),(1044,16980361403),(1045,2048215),(1048,139100771664026),(1053,3416411),(1081,3449203),(1082,8634076139426088599690),(1089,2170465435547780508135207559380998),(1091,170428262178838),(1093,132505379938511),(1096,563012083009773610),(1101,12685009038),(1104,1135043459364593742),(1107,1044962122311057582),(1109,14765645969),(1115,1540297598852866070),(1118,14564384972),(1122,927827295346475041),(1124,67103537422388229521866887),(1132,104580717400719213216890962),(1135,14228807835),(1136,16174973137),(1139,122060287877280),(1144,9335174029561080512725),(1146,819734300642893839),(1147,819750799357165583),(1148,1288077324331466777),(1151,122060556312721),(1152,8389599320),(1154,8486322025257252274310),(1156,247613398214211335395356065798),(1160,1121518367436062870),(1164,13356005721448725102666),(1169,16175136976),(1170,1288061931168702486),(1186,16980238489),(1190,1286289),(1199,96768432914478),(1201,1288077325875019802),(1203,1558304301116940314),(1213,7302553858654636807934968194465862),(1233,8634076139976448901318),(1236,16617114724944771795730637837180223498),(1237,11812470941),(1241,1085489570752209041),(1246,1974429),(1247,190225914150986),(1257,1035927981665935530),(1258,1058472368484516015),(1264,1117021358502240355),(1269,391853853202710557),(1270,8855473062466562695215),(1278,1288077325875019790),(1279,93469629595694),(1282,1932092624492707862),(1286,69823804979453883109982342),(1295,16174768288),(1296,8855274904080005603375),(1300,563012083009781840),(1304,999917878961135639),(1306,122060220801225),(1307,1040453574210543817),(1315,15772401851),(1317,121510599155912),(1326,127008760782983),(1328,136903762043084),(1332,1135044011470029001),(1339,1126003273486483626),(1340,1085495068377850032),(1343,1612416766616059942),(1344,108208048433055081739894822),(1345,121510062317725),(1346,16980467934),(1347,1139543212648317134),(1350,16175169744),(1352,16174940320),(1355,9150666051479267893455),(1357,188022394642454),(1358,188022394642502),(1368,113259361722383),(1381,6936818044912077586578),(1385,8523413693231168536710),(1389,1126002722925133966),(1397,9187519004480523329683),(1398,1134986279055695888),(1399,9298158931028374454428),(1403,138553297805468),(1404,1135029165378240668),(1407,14228791441),(1427,1080981022584717456),(1428,190221350682650),(1429,1135035757279961163),(1435,1085489569477165209),(1440,927841582420713487),(1443,1612347497450889254),(1447,9298276032309361516649),(1457,1139547061005811899),(1464,190229135458330),(1470,1126029114626941098),(1475,9187564043226314096814),(1477,12483526683),(1479,117659959230487),(1481,8486186851289478258711),(1484,132506722099345),(1494,121510598779033),(1496,103365838373009),(1499,1288055334098911249),(1503,102266795638811),(1506,563012083009732650),(1508,118761148645521),(1511,916151800548483178192161341490),(1519,11745337497),(1531,1121528813266370720),(1537,1010267275345448851108805279782),(1543,9187564038278176047261),(1554,1126002721515749422),(1556,190223900925981),(1562,1288072927291637782),(1567,11745362077),(1575,166029410197518),(1578,8154420235271450837128),(1584,13208350699117684908079),(1589,86445796998753055089745952),(1592,103365905424529),(1595,927843781712404495),(1596,1288131758478589966),(1602,12550668433),(1606,136351925075995),(1610,9150548933144977547322),(1614,1450030),(1615,9298240005716868702286),(1618,16980517051),(1619,138550948364315),(1620,10552375358860546015254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2500260 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x11dc26081ff0a09 0x192432e845b0942 0xa1414180e70202 0x1d4408987530512) (w 0x7438a41b38182 0x1d4408987530366 0x20a200ec2830182 0x4ba060c031084a)) (q (w 0xa14080865d1232 0x1d6400e87550512 0x1c5407984230182 0x26fc21740c1831a) (w 0x1d62079c287050a 0x66432e8919057a 0x3cc3a981a90202 0x1d541158289050a))) (q (q (w 0x3040158637003a 0x82403f8518803b 0x6341438289003a 0x1fe1bc88bc803b) (w 0x7600e80170e51 0xacc00583d50f69 0x6540c040c18846 0x44e2aa844c81e7)) (q (w 0x1b12097c8ff1179 0x3f607e8151047a 0x60608680c70f65 0x11fc22d82c50091) (w 0x65600e89a8831b 0x1e1a06ec0dd0781 0x2eb425a41b3888e 0x1104541843c8397)))) (q (q (q (w 0x5660ac81cb03b3 0x8f20e5c3ff0321 0x4840d741e78842 0x7ae00e88828243) (w 0x16520f6c01d0c0d 0x742cb41f1803a 0x83600e882483e7 0x1c5a107c01d0b1d)) (q (w 0x740bb4211803a 0x1ae00e806a82ef 0x4b2109c01d0495 0x74000412d803a) (w 0x2ee00e80ba8003 0x244200ec01d0079 0x155456d403d8842 0x87e02b8458843b))) (q (q (w 0x12da07ac42101e9 0xd5c40b4221802e 0x89e6078bf68447 0x1ad2115c0db009d) (w 0x2edc47b86bf0416 0x4401585a1028a 0x47608e8b468417 0x2dc015850f1409)) (q (w 0xfda065c0d10196 0x21d2068c195080a 0x740f041958846 0x1d24480874a803b) (w 0x292c3fa849283c3 0x1aa41ed83dd036e 0xf3a0dbc3570fba 0x8b629b869b0812))))) (q (q (q (q (w 0x153c1db846703c9 0x1edc1b8839b0722 0xf7411d84dd1792 0x10841b281bb038e) (w 0x52c0e3cbb103fa 0x86610c86bc83cb 0x7960f283890261 0x3f2035c06b02e1)) (q (w 0x53421087f9079e 0x1eda07ec94d00f6 0x10f211bc42107b6 0x2e2a097c421025e) (w 0x1bb403781af190a 0x4407e83dd1792 0x5c01780cd03ca 0x8dc0a5814d025e))) (q (q (w 0x29e207ec07b129a 0x81c1b480e10632 0x253409780fd04ca 0x105c1c640fd8296) (w 0x4c40a584210e36 0x83c304420781fa 0x5ec1548041041f 0xc9419182ed0906)) (q (w 0x1b0411882330142 0x3340d786af0d6e 0xac30b814102a2 0x2ac41d180d50bd6) (w 0xf0c1ee833b0d32 0x81c21e843f0d52 0x4407e813101ea 0x52c210807b03ca)))) (q (q (q (w 0x1c6a050c017005e 0xf7c38e40fd946a 0x16c37d41418842 0x684523839e80b7) (w 0x1b1457683430d6a 0x16c0a786c10d86 0x239c57b836b0446 0x10f403083ff0882)) (q (w 0x2840a0842107be 0x5ee0a58017005e 0x2c20f2c14b143d 0xf0400480c703f6) (w 0x239c2ab88c901ba 0x23841c881b700c2 0x50422081e51716 0x52c21e817b166e))) (q (q (w 0x20ac21080a107be 0x7f402180de81bb 0x10841ef844103de 0x26c63b81ae8087) (w 0x160402185568137 0x32145c5809b0022 0x7bc06383d91792 0x10841ef844115fe)) (q (w 0x108421e80610087 0x52c05083df01ba 0x3740aa8017005e 0x10f2030c0a10842) (w 0x28621088bd01fa 0x38206ec0750021 0xadc1a840a18142 0x61a039c00300e6)))))) (q (q (q (q (q (w 0x37e21081151462 0x38610685c5054d 0x10601f80410351 0x4207ec11b0021) (w 0x174612411b834e 0x454027807901f6 0x2424068417b8afe 0xb6404880bd0e02)) (q (w 0xe431b862906ee 0x1b401585a111f2 0xbe404a8055009e 0xac2d0842311f2) (w 0x4340758675089e 0x2e3c02b84970842 0xf1c1e5802b0b42 0xe62108017021a))) (q (q (w 0x43401585a111f1 0x82412f406d8842 0x108c0bd872b016e 0x2e3c01c806d01f6) (w 0x1b6a01cc421002e 0x17407d8011043a 0x45461a81930d9e 0x1b4c36687c7009e)) (q (w 0xac2d080390dc2 0x108400b810d171e 0x25a01cc42300ae 0x1f7c1bb8091053e) (w 0xf1c07487650e1a 0x70464a406d879a 0xddc3ec851d04c2 0x1b436f86e10d36)))) (q (q (q (w 0xffc21180570afe 0xf0c00c814b0886 0xac31b86290b42 0xec0758675089e) (w 0x1ad2036c4210072 0xbc44386e9129a 0x25e06a85eb002e 0x82412f80fb0321)) (q (w 0x25c00b802f016e 0x108401d814d02a2 0x640a5844307fe 0x25e01c80e90786) (w 0xba438d80d9060d 0xfdc36386cf0db6 0xddc31787d90326 0x1b404b86e10da6))) (q (q (w 0x108c02b802b0c6e 0x110c1ff84210076 0xf0c00c80390296 0xe601586291536) (w 0x452036c4a50021 0x43204bc05501e2 0x275201ccb8f0072 0xe2068c01703ee)) (q (w 0x1ad201cc421002e 0x27f402a40d98bae 0x1cca074c3fb00de 0x3a408640f18326) (w 0x30a437340e98842 0x72c221414d80aa 0x2a7405e83c30272 0xddc01586290296))))) (q (q (q (q (w 0x2e2c0968b2882f7 0x18a42d080910dc6 0xac31b83770c5e 0x4e40a98442830f) (w 0xddc1fb8b2907fe 0x18dc0a587671656 0xa7c09641398056 0xb1401586290962)) (q (w 0x19d41bb808f020e 0x29a4450408f81d6 0xaec3b0871b028e 0x6441fb810b011e) (w 0xf0c22183ff11b2 0x52c1bb817b020e 0x19d4227802b0c6e 0x108401d813901d6))) (q (q (w 0x23e00c80570846 0xe2096c0550dcd 0x64548413997be 0x51e01c81650033) (w 0x7dc067802918f1 0x5ee0a382bb0272 0x36c0fb80cf035d 0x24c5c5817b005e)) (q (w 0x43409c81470576 0x23a067c421002e 0x2e2c0cd807101b6 0xac2d086370126) (w 0x43406784230272 0x3a2038c421002e 0x5c00c82bb0052 0xe403881650022)))) (q (q (q (w 0x111403e87488053 0x18ec1408b7d110e 0x17ac2bf82730486 0x108400b810d01aa) (w 0x15c65381650072 0xbc06d809b1716 0x1c421180110052 0x108400b810d0072)) (q (w 0xa401780db011e 0x15e2108017021a 0x1bc0d780fb01c5 0x36c02b80190576) (w 0x440b28029005e 0x5c086803900e2 0x79c10d40198842 0x6425f89a28053))) (q (q (w 0x22dc01482f88073 0xa624e86cf006e 0x6400582b300fd 0x1c6072802e80af) (w 0x7b40f8829f1539 0x24404584490c82 0x14740c9807d010a 0x1d2c3dd86290c6e)) (q (w 0x1b3c24e80d50056 0x1c0439e87490d6a 0x38203ec3770e82 0x524162800f078a) (w 0x1eec35380bd020e 0x18dc1fe830101aa 0x3e0c883770056 0x7d203fc0190b01))))))) (q (q (q (q (q (q (w 0x17c0a240858356 0x22e00c89b280bf 0xcda047c3df0435 0x19ba048c0191116) (w 0x24e00c835706aa 0x5bc3848bc50e1d 0xb6400a40cf82d6 0x80c17c40e187be)) (q (w 0x1fe4071c43d0716 0x1ad2074c019146e 0xdc3a485270052 0x3a41ef80e1002a) (w 0x5601586290b42 0x239c0508391083d 0x31c10183bb087a 0xd1c17c40298032))) (q (q (w 0x782050c0190052 0x168405083c301c2 0x38439e41398056 0x168409c80e9002a) (w 0x54c05c40158056 0x2542eb81690d6a 0x86c06d896305f2 0x6401585a1002a)) (q (w 0x1ce43db87f8802b 0x1264070c109087a 0x1c9c3738c790442 0x1cdc02a802d0e56) (w 0xac34785a1002a 0x5600c80170186 0x282071c01901c5 0x1ad2050c3dd01d2)))) (q (q (q (w 0x57c2eb81690452 0x36c4b182f9012a 0xac2d080a10436 0x1ce2050c019002a) (w 0x168c0848119018a 0x35409b868f0c6e 0x15437380c30056 0x5c0508727002e)) (q (w 0x4ac3764015802a 0x3d463c40a18ec2 0x1ecc02e802b0b42 0x5406380db0436) (w 0x32c44386ce818b 0x57c0ac81d90786 0x32345c580e70b3a 0x174060821b0032))) (q (q (w 0x31400a804f022a 0x1743e486ce8183 0x86c00587b307c6 0x31606380db019a) (w 0x64033815f0451 0x5c06282f900cf 0x30401585a1002a 0x2c1eb84c48183)) (q (w 0x59441140c58032 0x86c0158637029a 0x2c18d8163002e 0x30400b8015005a) (w 0x54492812c802b 0x30401585a10e4e 0x57c19e4015802e 0x30600c83570156))))) (q (q (q (q (w 0xa601483df006d 0x208441d87eb0141 0x184072803a8143 0x3a600b8015005e) (w 0x41c5c583c303b1 0x113c0748749001e 0x52c22b80e710e6 0xec00b802f01b6)) (q (w 0x4400c801500c2 0x1d2c08786e8801f 0xac0d786370042 0xca40338b8b01b6) (w 0xec0a58011001e 0x5c00a802f00c2 0xec00b8070801f 0x1d405a402180c2))) (q (q (w 0x1d600c815880e3 0x53c36781590dd1 0x43e00c86b502a2 0x52c007807103a2) (w 0xec00b802f01b6 0x1f2007c01500c2 0x22dc08583c50152 0xac30b8629020e)) (q (w 0xbc06d84570136 0x54030803b002e 0x1d1c39e87010e82 0x3a43a4800f18ee) (w 0x5cc23b87ce80fb 0x1ad40ee81290792 0x2e2a054c7471442 0x185c2ed80a90452)))) (q (q (q (w 0x30c01580d50cd2 0x1cf463b807d0136 0xbc06d814b01d2 0x54030803b002e) (w 0x1ba2007c019001e 0x1f60a5814f187e 0x2e41ff8b8b0321 0x1ad408383c3087a)) (q (w 0x3c00880e900fa 0x5c01780db0296 0x6400a80610076 0x1d2c14f8186801f) (w 0x10f410f873d0e36 0xf0c16287dd0fca 0x52c22b8107017a 0x1d0400b802f01b6))) (q (q (w 0xec074800f06ee 0x3e00c801500c2 0x33c3ae80bb0ecd 0x36c08881210d4e) (w 0x18401d802b0b42 0x26e1e18bc8802b 0x44400a86a70ec1 0xec01585a101b6)) (q (w 0x1a9c462401580c2 0x2ec3c240a99716 0x61404480bb8eea 0x6c405d4089833a) (w 0x22409d81bd02da 0x5c01780e70b3a 0x167401a81e88113 0x83c152403581ce)))))) (q (q (q (q (q (w 0x2ee06d80d701a6 0x61401f81f10349 0xfe06980d7027a 0x17a067c0d10021) (w 0xfc022405f81fe 0xad401940e98022 0x7c1de8af901ff 0x13bc02183df15de)) (q (w 0x80c10d894502b2 0x1c9c06380db006e 0xbb2085c019002e 0x3d40ac8749192a) (w 0x1d0c08582f900ce 0x3c00b802b0b42 0x3c06841218032 0x1d0c380849b01d2))) (q (q (w 0x3a600b8727001e 0x1cf40748079019d 0x33e3a3800f0242 0xd4c40280ff0779) (w 0xf7c220843d003e 0xdc101821b00e2 0x7e00c80c701b6 0x168c08c8a850e71)) (q (w 0xac06a868f0c6e 0x7c02a86e70186 0x3fe00c8017019e 0x3fe07f8169019d) (w 0x88c36082190d85 0x2edc0a281d30676 0xf7c2208bc9087a 0x80c08881050436)))) (q (q (q (w 0x33c10a80db006e 0x3fc01585a10022 0x2f22082c019001e 0xb409b88f702ce) (w 0x41408a4121802e 0x33c07f81210222 0x55424e804281ff 0x44088804518d6)) (q (w 0xdc101821b01a2 0xac2d080cf01b6 0x34600c80ff001e 0x4dc08c822101c1) (w 0xb402a86e70e56 0x168431b85a301a2 0x30c01580d50d1e 0x6407f80cf002e))) (q (q (w 0x274a067c0cf02d2 0xd5c00b81ff095a 0x144404540d18032 0x2e2c02e8ca902be) (w 0xac08a804f0b42 0xd5c08580d10022 0xc7a045c00f019e 0x48409b81ff00ba)) (q (w 0xdc00c8357002e 0x33c1ab85230116 0x22c08881150032 0x22c2678a8c8117) (w 0x86a045c0cf06ae 0x57c05586b5038e 0x4417c85d70962 0x3a403c85a10c52))))) (q (q (q (q (w 0x3c3a1873d0056 0x1e600c80cf0116 0x112c543802902d1 0x1e4067808b001e) (w 0x2ac072821a8157 0x99c01340ab80f2 0x1545df86e70e72 0x2a1c00b80790156)) (q (w 0x33c045800f0896 0x43c04d8106804f 0x744030803b0296 0xbc030803b01b6) (w 0x1cf203cc017004e 0x18a407287430962 0x36c00780790056 0x9c01780610076))) (q (q (w 0x640284027802e 0x1e603e86b480a3 0x1d0c39e80250d69 0x1d1c1768748804b) (w 0xc482407d8e86 0x6400b819500a6 0x1f401081688007 0x5640ec80370786)) (q (w 0x5c02a815f00ce 0x23a010c019001e 0x1442029c03701b6 0x168408587c900ba) (w 0xd64455802b022a 0x7c105408b9716 0x7e00b8027022a 0x4ac39c802d0fe5)))) (q (q (q (w 0x42c00f87330dce 0x45431b85a30d1e 0x9c01580d50186 0x840458b8b002e) (w 0x494079845a8117 0x7c414a85cb08fa 0x3447b80c90006 0x1b345db805f00ba)) (q (w 0x1ccc04686e70d66 0x168432487310dfe 0xac0738115003e 0x2e2c00b8027001e) (w 0x22c001c16702ca 0x2dc4199400d8042 0xf0c1ff80bf052a 0x52c1ac8bc91156))) (q (q (w 0x36c5c581af00ba 0xac31b803b005e 0x3ba00fc01700c2 0xe7c08789450112) (w 0x6bc02e801f0262 0x18401d802f01b6 0x845c5800d0296 0x36013800f002e)) (q (w 0x2e3c1e1816900f9 0x79c0aa82290172 0x64007801702be 0x36c0a0821a803f) (w 0x57c00b8055006e 0x5a406c80948043 0x3400f80210286 0x1f200fc02b0b42)))))))) (q (q (q (q (q (q (q (w 0x8a405c83c303a2 0xec06d800f02be 0x5c02a801f00c2 0x9400840218032) (w 0xec007874700f2 0x84072802580c2 0x15400f80610076 0x86a00fc00d002e)) (q (w 0xdc06d849d0086 0x8600f8b8b022a 0x12741ff812f171d 0x73431b873912ce) (w 0x1b9c04b80170056 0x5c01087330e56 0x7c5c5800d004e 0x2c9c40e841e8043))) (q (q (w 0x82c071844111ce 0xac08a85a100a6 0x2e2c0068027002e 0x10e00c8021003e) (w 0x10c02fc38f0e55 0x3401380170042 0x80c08a4021803e 0x840b3805f0087)) (q (w 0x2e2c0068027002e 0x6ec0f14021803e 0x17e5d881fd0466 0x17c008801518ed) (w 0x17406a85eb0296 0x2e2c01d80db035e 0x9c00b802f00c2 0x2a440e8010802b)))) (q (q (q (w 0x52c0068015093a 0xec06d802b0b42 0x840178061003e 0x2843b34015802e) (w 0x194238868280bf 0x94058881d00be 0x3ac0d78015073e 0x18401d802f01b6)) (q (w 0x7c5c580210296 0x3600b8027001a 0x57c11380f50181 0x7fc01a40158032) (w 0x3200fcab10022 0x1440064021937a 0x1444197868c804b 0x6dc3ee843f0072))) (q (q (w 0xee201ac01906ae 0xe4462a80330036 0x38c3f2821f15de 0x14c01b821b0b42) (w 0x4540da802b018e 0xd40108b8b002e 0x940078027001a 0x42409b401b8032)) (q (w 0x9400d80338e4e 0x9c0068035002e 0x54c220401b801e 0x17400f801906d2) (w 0xec01780db035e 0x3c01a801b00c2 0x2e2c0068017004e 0x84001400d8042))))) (q (q (q (q (w 0xca001c00d0296 0x52c0b380030086 0x5c0108b8b001a 0x1d7c1a787648007) (w 0x3e1f080c4801b 0xcda00dc019077d 0x6419c401f8032 0x9600c83348043)) (q (w 0x291a013c01911cd 0x641aa40338032 0xde00c8724806b 0x8a201cc0190801) (w 0x640e240438032 0x14e00c82a280a3 0x1ca02fc01903b1 0xf3406540198032))) (q (q (w 0x1ce0c4801080cb 0x4203bc0770021 0x73c45340799136 0x2260e7818a80fb) (w 0x2e1a045c1cf1419 0x274c008408d839e 0x2560e786fc811f 0x8a04bc1d50021)) (q (w 0x140084023839e 0x460388010800b 0x10a01dc0610075 0xba4010404382ba) (w 0x1c60d987808043 0x24414a8a7f1245 0x91c00140919116 0x28608d80028137)))) (q (q (q (w 0xa054c5550005 0x95400140ab835a 0x2e613580028163 0xa05fc5530005) (w 0x9b400140c184ae 0x3261348002818b 0x1f6a065c2530005 0x47c00140cf8136)) (q (w 0x36650f800281a3 0xa019c0330005 0x20c400140e188a6 0x2be057800281c7) (w 0xa072cacb0005 0x21c00140e996c6 0x3be6428002810f 0xa079c1170005))) (q (q (w 0x3e400140f594ee 0x25604a800281f3 0xa07ec0fd0005 0xe7400140838106) (w 0x604d800081ff 0xa018c0310005 0x140014105994a 0xe0898002800b)) (q (w 0x146201fc09b007d 0x34c04e809f08fa 0x1ce433e85128137 0x27843c1409d88fa) (w 0x1cc44488738813f 0x2c6058807e81a7 0x237a083c0610061 0x25ea084c31711e2)))))) (q (q (q (q (q (w 0x42e10980bb0ca2 0x362087cc9f03e9 0x37404341118296 0x248c248801e810f) (w 0x23a06ec447003f 0x32744af408f993a 0x23e050808e8227 0x5144fe81030259)) (q (w 0x45e01585a1021a 0x34e39980d30e69 0x46635f88910d79 0x1ccc39c81570e69) (w 0x17408b411b8e6e 0x4861218130823f 0x64459482ef01d9 0x23e00b808e81db))) (q (q (w 0x4a605080c90181 0x3f40658c9d0561 0x3c439540cb8252 0x2a407e40f18e72) (w 0x2c605880ca81fb 0x44e0a2805d0225 0x168405880cb01f6 0x10240d0412b8056)) (q (w 0x2bb41cf86c10d8a 0x3cc02d814f0022 0x34400280330296 0x4ac058808f012e) (w 0x1b407940058196 0x3b409f4011811e 0xec03080fb00db 0x1134008802b0c6e)))) (q (q (q (w 0x3f4095800501a2 0x4ac0a580d90196 0xe001807e800b 0x22002c0170009) (w 0x284072807900ee 0x23c57580048013 0x47c4af4011889a 0x2840198011193a)) (q (w 0x3dc07840098012 0x2bc339803c8023 0x28400280c90182 0x46104801080ef) (w 0x43456981730252 0x113406a80770bd6 0x2404780d10066 0xac2d081128013))) (q (q (w 0x26050800901f6 0x1cc4ff800314b9 0x21c03381208007 0x440604073800a) (w 0x3542f581730172 0x3bc09040118076 0x1cc56980110296 0x1840688033089a)) (q (w 0x1405080030012 0x3cc0364005811e 0xcc039802b0c6e 0x184068800501f6) (w 0x28400180090076 0x452001c017011e 0x57c101805b0206 0x34c064863b0296))))) (q (q (q (q (w 0x1606881990156 0x1dfc3c284c30109 0x43c0c7806f030a 0x460b380ee8013) (w 0x1b630280630231 0x1b40c289ed03b5 0x1400880670b92 0x1684068819901a6)) (q (w 0x2ac08088030056 0x2ac06980090006 0x16001819901a2 0x14004c44b01c1) (w 0x1de0b380b480e7 0x1e63c180810d85 0x1e143c58b4f18c1 0x20603c822d00ff))) (q (q (w 0x31c203fc07f0e71 0x21606483650402 0x20430281830d81 0x98405c811b00b6) (w 0x4043d5802b0b42 0x147403c867c8103 0x4340fc831680f3 0x1e428a81c3013e)) (q (w 0x8243398bcf00fe 0x21404080c1015e 0x4043d5800501c6 0xc03980e710e6) (w 0x8d40eb806c80e7 0x2e3c086814d022e 0x8bc5c980b680db 0x90c02a80e70b3a)))) (q (q (q (w 0x4c401e806c80ab 0x1724073859d0c6e 0x154121802b0b42 0x30405782090ce6) (w 0x1cc00480110192 0x16001800501c6 0x512004c1bf01d1 0x1201ec04f007e)) (q (w 0x313c01e403f820a 0x404401802b0b42 0x5e42288170807b 0x67c2238c6103e2) (w 0x61401e809b01ae 0x1eac401804f189e 0x5f42df88730202 0x1aa02ac0e70b3a))) (q (q (w 0x111c10b81790e06 0x24c3b0800d0eba 0x16fc02a805d00de 0x21cc2ce81010f56) (w 0x36001817d01ce 0x65c0cf81f31805 0x4cc0c2809b01ae 0x11740738873009e)) (q (w 0x15608087ab02fa 0x18c3b28b990d85 0x117423b805500de 0x34386809f0f12) (w 0x4043d584e102fa 0x84432a400d8006 0x240402682cf090e 0x1474061868102ea))))))) (q (q (q (q (q (q (w 0x65c026406b81ae 0x16fc0ee81df03d6 0x51404d80d700d6 0x1a0401585a1009e) (w 0x167408088030186 0x1dd438380e710e6 0x19ba026c51d0efe 0x1d7c35e803506b6)) (q (w 0x13402e806f00c6 0xc00687830f0a 0xc24051400d89c2 0x4112869b015a) (w 0x4c0924001814a 0x514020800102fe 0x1a3c01585a1009e 0x63407388730a2a))) (q (q (w 0x30c34081010f56 0x1740498b408003 0x1cdc33e87330002 0x1cc404e873908fa) (w 0x21cc00686ff0e5e 0x14001803301ce 0xa545404001807e 0x298418b801b0a6a)) (q (w 0x5f406380db021a 0x111c02a400d8006 0x4044018c4f007a 0xa4400682328037) (w 0x167408087ab0122 0xc02e817d01ce 0xb1c0858232801b 0x1c0c2238c61024a)))) (q (q (q (w 0x1a400687610eba 0x13840be801b00de 0x167408087ab0a6e 0x1b62006c00301ce) (w 0x3402780cd0486 0x39400382fa8037 0x141c14881c9037e 0xd6c1028361004a)) (q (w 0x1bc031875f0d7a 0xc006801b00ba 0x14000803f0066 0x8941f880b2800f) (w 0x5dc2928515024e 0x21cc061868f0e5e 0x7cc240400d81ce 0x77400982c7032e))) (q (q (w 0x1040068125023a 0x138402781450136 0x168439c86ff0a6e 0x21cc08088030056) (w 0x1ccc23e873101ce 0x23d41ad80dc801b 0x1ccc006805d1682 0x1cc408087ab0106)) (q (w 0xc01f8001000e 0x12000c0050896 0x6000814b01b2 0x2ea002c2c70175) (w 0x1abc630812508f6 0x1172003c17d0d7e 0x1c2c03885f5000a 0x160be81010f56))))) (q (q (q (q (w 0x258c08680290229 0x407d802b0b42 0x1af424e86d8801b 0x1b2400e81248027) (w 0x12740cc86db0dae 0x414002800701ea 0x156408087ab018a 0x5f403480cd017e)) (q (w 0x1140a280cd0026 0x1eec07d8115176e 0x4006800301aa 0x42400440058066) (w 0xc408280c501ea 0x454063802d017e 0x1e00080fb000a 0x264174804708c1))) (q (q (w 0x130c48c81d703a6 0x30c334873501a6 0x3ac32c80e70c92 0x174399873108fa) (w 0xd6c00f40098e72 0x1cac02e80070012 0x2edc02281450d66 0x1924002847d0e62)) (q (w 0x3ec06a80e70f76 0x1600180010066 0x602003c00f152d 0x3543dd811512c6) (w 0x1c52e808a8013 0x8ac08640078006 0x434121807a801b 0x33401585a113fa)))) (q (q (q (w 0x44558400f809e 0x13a007c003001e 0x16844fe810d0052 0x79c37640118056) (w 0x4e0018ab10246 0x3343698161025d 0x2b45588013022a 0xffc061868f1142)) (q (w 0x1d9c3b28c9f05fe 0x344007801100de 0x4d2009c0030066 0x48c0b086ed00b2) (w 0x1944b186d301f6 0xffc1308013021a 0x22843b282ff015a 0x2ac40378767193e))) (q (q (w 0x1684068800f0022 0xc061868f0056 0x102406f400f8066 0x11dc02483c30206) (w 0x4fc061868100fa 0x1d9c45087650dda 0x44558806f01fe 0x344002800f011a)) (q (w 0xc0158637089a 0x15c086400f8066 0x4601585a113fa 0x33c0ad863b01f1) (w 0x1b1407d81030df6 0x4402e80630012 0x222008c0030152 0x113400c837706f6)))))) (q (q (q (q (w 0x27f402e80630d8a 0x1134003810d01b6 0xac2d086290022 0x1c00640118006) (w 0x142003c033089a 0x28a4053833b03a6 0x3606186690986 0x1812009c0770d7d)) (q (w 0x1f423b800d00ee 0x4f4031801300ba 0xcc226805d0012 0x3440078011000e) (w 0x1b82003c003000a 0x27aa004c791116e 0x14c03b86ad05d2 0x54115805d00c6))) (q (q (w 0xcc2268023021a 0x140078003000e 0x2d040d1812c800f 0x532006c0070006) (w 0x2c086802b0c6e 0x1ce40168005001a 0x1600b80d1000e 0x1bd2003c1030df5)) (q (w 0x1a9c00381030326 0x18dc2d08061027e 0x9a003c03b0056 0x10c16d836b0096) (w 0x52c0188007006e 0x18a401780db00c2 0x1401d80330056 0x6e407a400b8006)))) (q (q (q (w 0x2e44d58039012a 0x52c0058031000e 0xec01780db00c2 0x1e0198003000a) (w 0x1e00381110009 0x6bc2f5806f08d1 0xec01780db01aa 0x407d8003000a)) (q (w 0x82000c017000e 0x18dc0d783fd00ba 0x2f2409040038056 0x40a580670096) (w 0xec00b802f01b6 0xa540014007800a 0x36c1bb8103017a 0xe01d8017005e))) (q (w 0xf0c004890108a9 0xc02d805f00ea 0x52c0158629000e 0x36c000810700c2) (w 0x1401d8017005e 0x2814b01b2 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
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
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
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
  have good : Claims4 f s2500260 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u96 (R u86 Z1222 86) 96),(R u45 Z2335 45),Z3637⟩,⟨Z366,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2656,Z3858⟩,⟨(R u15 Z621 15),(R u34 Z1910 34),Z2904,Z3985⟩,⟨Z938,(R (R Z2112 u97 97) u109 109),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z4154⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1285 u81 81) u90 90) u121 121),(R u127 (R u112 Z2414 112) 127),Z3694⟩,⟨(R u1 Z423 1),Z1765,(R (R Z2721 u55 55) u61 61),Z3884⟩,⟨Z680,(R (R Z1979 u47 47) u55 55),(R u57 Z2969 57),Z4030⟩,⟨Z1043,Z2166,Z3337,Z1043⟩⟩,⟨⟨(R u1 Z212 1),(R u92 Z1430 92),(R (R u112 Z2486 112) u128 128),Z3773⟩,⟨(R (R Z506 u66 66) u90 90),Z1799,Z2753,Z3914⟩,⟨(R (R u15 Z746 15) u47 47),Z2017,(R (R Z3094 u28 28) u59 59),Z4057⟩,⟨(R u86 (R u82 Z1113 82) 86),(R Z2222 u123 123),Z3467,(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨(R u15 Z305 15),Z1500,(R (R Z2620 u55 55) u59 59),Z3810⟩,⟨Z554,(R u98 Z1839 98),Z2859,Z3939⟩,⟨(R u96 Z820 96),Z2053,(R Z3198 u61 61),Z4109⟩,⟨Z1161,Z2257,Z3572,Z1161⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1235,(R u45 Z2339 45),Z3644⟩,⟨Z381,(R u34 (R u1 Z1669 1) 34),Z2673,Z3864⟩,⟨(R u15 Z630 15),(R u34 Z1922 34),(R (R Z2910 u119 119) u128 128),Z4007⟩,⟨Z962,(R u34 Z2122 34),(R (R Z3290 u32 32) u48 48),Z4160⟩⟩,⟨⟨Z146,(R Z1311 u28 28),(R u112 Z2463 112),Z3722⟩,⟨(R u65 Z437 65),Z1770,Z2731,Z3891⟩,⟨Z693,Z1988,Z2977,Z4036⟩,⟨(R u86 Z1052 86),(R (R Z2191 u47 47) u59 59),Z3395,(R u86 Z1052 86)⟩⟩,⟨⟨(R u65 Z225 65),Z1453,Z2511,Z3787⟩,⟨(R u15 Z513 15),(R u34 Z1810 34),Z2767,Z3920⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2030,(R u92 Z3112 92),Z4063⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2231,Z3500,(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨(R u15 Z314 15),(R u96 (R u86 Z1528 86) 96),Z2636,Z3826⟩,⟨Z572,Z1852,Z2873,Z3945⟩,⟨(R u18 (R u1 Z833 1) 18),(R u112 Z2057 112),Z3209,Z4116⟩,⟨(R (R Z1180 u95 95) u119 119),(R u112 Z2266 112),Z3578,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u57 Z1245 57),(R u112 Z2367 112),Z3682⟩,⟨Z400,(R u98 Z1739 98),Z2690,Z3874⟩,⟨(R u45 (R u15 Z634 15) 45),(R u98 Z1942 98),(R u57 Z2932 57),Z4017⟩,⟨(R u18 Z971 18),(R u98 Z2148 98),Z3321,Z4167⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),(R (R (R Z1364 u28 28) u31 31) u59 59),(R u112 Z2470 112),Z3735⟩,⟨(R u65 Z447 65),Z1780,Z2744,Z3900⟩,⟨Z718,(R Z2005 u119 119),(R (R (R Z3013 u90 90) u114 114) u121 121),Z4044⟩,⟨Z1063,Z2200,Z3434,Z1063⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3793⟩,⟨Z522,Z1824,(R u86 Z2783 86),Z3926⟩,⟨(R u15 Z782 15),Z2041,(R u127 Z3152 127),Z4091⟩,⟨Z1130,Z2243,Z3524,Z1130⟩⟩,⟨⟨Z329,Z1536,(R Z2644 u123 123),Z3832⟩,⟨(R Z590 u28 28),(R u45 Z1867 45),(R Z2880 u55 55),Z3953⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u57 Z2067 57),Z3223,Z4122⟩,⟨Z1189,(R u45 Z2283 45),Z3593,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u57 Z1254 57),(R u112 Z2371 112),Z3688⟩,⟨Z406,Z1752,(R (R Z2699 u84 84) u114 114),Z3880⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1949 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4023⟩,⟨Z1023,(R u98 Z2158 98),Z3328,Z1023⟩⟩,⟨⟨(R u1 Z205 1),(R u92 Z1375 92),(R u112 Z2479 112),Z3741⟩,⟨Z460,Z1792,(R Z2749 u119 119),Z3907⟩,⟨(R u15 Z725 15),(R Z2010 u119 119),Z3083,Z4049⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2218,Z3462,(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨(R u86 Z287 86),(R Z1495 u95 95),Z2598,Z3803⟩,⟨(R u15 Z530 15),(R u98 Z1829 98),(R u86 Z2794 86),Z3934⟩,⟨(R u112 Z816 112),(R u112 Z2046 112),Z3177,Z4101⟩,⟨(R (R Z1151 u31 31) u55 55),Z2253,Z3542,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z345,(R u96 (R u92 Z1643 92) 96),Z2652,Z3840⟩,⟨Z613,(R (R Z1900 u97 97) u109 109),(R Z2884 u55 55),Z3959⟩,⟨Z926,(R u45 Z2077 45),(R Z3227 u128 128),Z4145⟩,⟨(R u86 Z1211 86),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3620,(R u86 Z1211 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 (R u86 Z1223 86) 96),(R u45 Z2336 45),Z3639⟩,⟨Z375,(R u34 (R u1 Z1663 1) 34),Z2664,Z3859⟩,⟨(R u45 (R u15 Z622 15) 45),(R u34 Z1911 34),(R (R Z2906 u119 119) u128 128),Z3993⟩,⟨Z941,(R (R (R Z2115 u97 97) u109 109) u121 121),(R u63 Z3265 63),Z4156⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1286 u81 81) u90 90) u121 121),(R u127 (R u112 Z2416 112) 127),Z3718⟩,⟨(R u1 Z424 1),Z1766,(R (R Z2722 u55 55) u61 61),Z3885⟩,⟨Z681,(R (R Z1982 u47 47) u55 55),(R u57 Z2971 57),Z4032⟩,⟨(R Z1044 u22 22),Z2170,Z3339,(R Z1044 u22 22)⟩⟩,⟨⟨(R u1 Z213 1),(R u96 (R u92 Z1439 92) 96),(R (R u112 Z2487 112) u128 128),Z3774⟩,⟨(R (R Z509 u66 66) u90 90),(R u34 Z1800 34),Z2755,Z3916⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z2018,(R (R Z3095 u28 28) u59 59),Z4059⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2223,Z3488,(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨(R u15 Z308 15),Z1506,Z2623,Z3813⟩,⟨Z558,(R u98 Z1840 98),Z2870,Z3941⟩,⟨(R u112 Z821 112),(R u112 Z2054 112),(R Z3199 u61 61),Z4110⟩,⟨(R Z1176 u95 95),Z2259,Z3574,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨Z88,Z1236,Z2348,Z3651⟩,⟨Z384,(R u34 (R Z1729 u2 2) 34),Z2678,Z3866⟩,⟨(R u45 (R u15 Z631 15) 45),(R u98 Z1932 98),(R Z2911 u128 128),Z4009⟩,⟨(R (R Z964 u81 81) u84 84),(R u34 Z2125 34),Z3317,Z4161⟩⟩,⟨⟨Z158,Z1341,(R u112 Z2465 112),Z3724⟩,⟨(R u65 Z440 65),Z1772,Z2733,Z3895⟩,⟨Z694,Z1991,Z2978,Z4038⟩,⟨(R u86 Z1053 86),(R (R Z2193 u47 47) u59 59),Z3399,(R u86 Z1053 86)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1469 u31 31) u61 61),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3789⟩,⟨(R u15 Z517 15),(R u34 Z1811 34),(R Z2779 u22 22),Z3922⟩,⟨Z777,(R Z2032 u48 48),(R u92 Z3113 92),Z4064⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2232,Z3505,(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨(R u15 Z317 15),(R u96 Z1529 96),(R (R Z2641 u119 119) u123 123),Z3827⟩,⟨Z574,(R u45 Z1854 45),Z2874,Z3947⟩,⟨(R u18 (R u1 Z836 1) 18),Z2060,Z3211,Z4118⟩,⟨(R (R Z1181 u95 95) u119 119),(R u112 Z2267 112),Z3579,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1247,(R u112 Z2368 112),Z3683⟩,⟨Z402,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2695 u84 84) u114 114),Z3875⟩,⟨(R u45 Z637 45),(R u98 Z1943 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4018⟩,⟨(R u18 Z973 18),(R u98 Z2151 98),Z3323,(R u18 Z973 18)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R (R Z1366 u28 28) u31 31) u59 59),(R u112 Z2472 112),Z3737⟩,⟨(R u65 Z449 65),Z1789,Z2746,Z3901⟩,⟨Z720,(R Z2007 u119 119),(R (R (R Z3015 u90 90) u114 114) u121 121),Z4045⟩,⟨Z1064,Z2205,Z3437,Z1064⟩⟩,⟨⟨(R u65 Z239 65),Z1480,(R u34 (R u18 Z2560 18) 34),Z3795⟩,⟨(R u15 Z524 15),(R u98 Z1826 98),Z2787,Z3928⟩,⟨Z788,(R u112 Z2042 112),(R u127 Z3154 127),Z4093⟩,⟨Z1132,(R Z2244 u48 48),Z3538,Z1132⟩⟩,⟨⟨Z333,(R u96 (R u86 Z1540 86) 96),(R (R Z2645 u119 119) u123 123),Z3833⟩,⟨(R u92 Z597 92),(R u45 Z1872 45),(R Z2881 u55 55),Z3955⟩,⟨Z917,(R u57 (R u45 Z2070 45) 57),(R Z3224 u128 128),Z4123⟩,⟨Z1192,(R u45 Z2285 45),Z3595,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1256,Z2374,Z3689⟩,⟨(R u1 Z417 1),Z1754,Z2700,Z3881⟩,⟨(R (R Z670 u79 79) u109 109),Z1958,Z2965,Z4026⟩,⟨Z1037,(R u98 Z2160 98),Z3331,Z1037⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1393 u95 95) u123 123),(R (R u112 Z2482 112) u128 128),Z3745⟩,⟨Z471,(R Z1794 u97 97),(R Z2750 u119 119),Z3910⟩,⟨(R u15 Z726 15),Z2011,Z3085,Z4051⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z2219 u123 123),Z3463,(R u86 (R u82 Z1107 82) 86)⟩⟩,⟨⟨(R Z295 u66 66),(R Z1496 u95 95),(R (R Z2615 u55 55) u59 59),Z3805⟩,⟨(R u15 Z531 15),(R u98 Z1836 98),(R u86 Z2795 86),Z3935⟩,⟨(R u96 Z817 96),Z2047,Z3189,Z4103⟩,⟨(R (R Z1153 u31 31) u55 55),(R u112 Z2254 112),Z3543,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R Z347 u79 79),(R u96 (R u92 Z1644 92) 96),Z2653,Z3842⟩,⟨Z618,(R (R Z1903 u97 97) u109 109),Z2897,Z3960⟩,⟨Z934,(R u57 (R u45 Z2083 45) 57),(R Z3229 u128 128),Z4149⟩,⟨(R u86 Z1212 86),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3632,(R u86 Z1212 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u86 Z1224 86),(R u45 Z2337 45),Z3641⟩,⟨Z377,(R u34 (R u1 Z1666 1) 34),Z2665,Z3860⟩,⟨(R u45 Z625 45),(R u34 Z1916 34),(R (R Z2907 u119 119) u128 128),Z3995⟩,⟨Z960,(R (R (R Z2116 u97 97) u109 109) u121 121),(R u63 Z3266 63),Z4157⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1293 18),(R u127 Z2425 127),Z3719⟩,⟨(R u1 Z426 1),Z1768,(R (R Z2724 u55 55) u61 61),Z3886⟩,⟨Z687,(R (R Z1983 u47 47) u55 55),(R u57 Z2972 57),Z4033⟩,⟨(R Z1048 u22 22),Z2172,Z3341,(R Z1048 u22 22)⟩⟩,⟨⟨Z218,(R u92 (R (R Z1444 u84 84) u90 90) 92),Z2488,Z3784⟩,⟨(R (R Z510 u66 66) u90 90),(R u34 Z1801 34),Z2756,Z3917⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z2021,(R (R Z3096 u28 28) u59 59),Z4060⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2226,Z3495,(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨(R u15 Z309 15),Z1507,Z2624,Z3817⟩,⟨(R Z559 u79 79),(R u98 Z1841 98),Z2871,Z3943⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2055 112),(R Z3200 u61 61),Z4112⟩,⟨(R (R Z1177 u95 95) u119 119),(R u112 Z2261 112),Z3575,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u57 Z1239 57),Z2349,Z3654⟩,⟨Z387,(R u98 Z1735 98),Z2679,Z3868⟩,⟨(R u15 Z632 15),(R u98 Z1936 98),(R u57 Z2920 57),Z4013⟩,⟨(R (R Z966 u81 81) u84 84),(R u34 Z2134 34),Z3318,Z4163⟩⟩,⟨⟨Z159,Z1355,(R u112 Z2466 112),Z3729⟩,⟨(R u65 Z443 65),Z1777,Z2735,Z3896⟩,⟨Z704,Z1993,Z2991,Z4039⟩,⟨(R u86 Z1058 86),(R (R Z2195 u47 47) u59 59),Z3408,(R u86 Z1058 86)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1470 u31 31) u61 61),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3791⟩,⟨(R u15 Z518 15),(R u34 Z1812 34),Z2781,Z3923⟩,⟨(R u15 Z778 15),(R u112 Z2039 112),(R u92 Z3117 92),Z4079⟩,⟨(R u86 Z1126 86),Z2233,Z3519,(R u86 Z1126 86)⟩⟩,⟨⟨(R u15 Z318 15),(R u96 Z1530 96),(R (R Z2642 u119 119) u123 123),Z3829⟩,⟨Z587,(R u45 Z1860 45),Z2876,Z3949⟩,⟨(R u18 (R u1 Z838 1) 18),Z2064,Z3220,Z4119⟩,⟨Z1182,(R u112 Z2268 112),Z3589,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u57 Z1248 57),(R u112 Z2369 112),Z3684⟩,⟨Z403,Z1746,(R (R Z2696 u84 84) u114 114),Z3876⟩,⟨Z650,(R u98 Z1944 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4020⟩,⟨(R u18 Z974 18),(R u98 Z2154 98),Z3325,(R u18 Z974 18)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1367 u31 31) u59 59),(R u112 Z2474 112),Z3738⟩,⟨(R u65 Z450 65),Z1790,(R Z2747 u119 119),Z3902⟩,⟨Z721,(R Z2008 u119 119),(R (R (R Z3016 u90 90) u114 114) u121 121),Z4046⟩,⟨Z1065,Z2211,Z3452,Z1065⟩⟩,⟨⟨Z249,Z1493,(R u34 (R u18 Z2561 18) 34),Z3799⟩,⟨(R u15 Z525 15),(R u98 Z1827 98),(R u86 Z2788 86),Z3929⟩,⟨Z814,Z2043,(R u127 Z3165 127),Z4095⟩,⟨Z1135,(R u112 Z2250 112),Z3539,Z1135⟩⟩,⟨⟨Z336,(R u96 (R u86 Z1541 86) 96),(R (R Z2646 u119 119) u123 123),Z3835⟩,⟨(R u92 Z607 92),Z1881,(R Z2882 u55 55),Z3956⟩,⟨Z922,(R u57 Z2074 57),(R Z3225 u128 128),Z4141⟩,⟨Z1201,(R u45 Z2294 45),Z3596,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1273,Z2375,Z3690⟩,⟨(R u1 Z420 1),Z1763,Z2706,Z3882⟩,⟨Z671,Z1959,(R u57 Z2966 57),Z4028⟩,⟨Z1038,(R u98 Z2161 98),Z3333,Z1038⟩⟩,⟨⟨(R u1 Z207 1),(R u96 (R u92 Z1426 92) 96),(R (R u112 Z2484 112) u128 128),Z3756⟩,⟨Z472,(R Z1795 u97 97),Z2751,Z3912⟩,⟨(R u15 Z735 15),Z2014,(R Z3092 u59 59),Z4053⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z2220 u123 123),Z3464,(R u86 (R u82 Z1108 82) 86)⟩⟩,⟨⟨Z300,(R Z1497 u95 95),(R (R Z2616 u55 55) u59 59),Z3806⟩,⟨Z542,(R u98 Z1837 98),(R u86 Z2799 86),Z3936⟩,⟨(R u112 Z818 112),(R u112 Z2051 112),Z3193,Z4106⟩,⟨(R (R Z1154 u31 31) u55 55),(R u112 Z2255 112),Z3559,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R Z348 u79 79),(R u96 Z1646 96),Z2654,Z3847⟩,⟨(R u15 Z619 15),Z1905,Z2898,Z3981⟩,⟨Z935,Z2094,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4151⟩,⟨(R u96 Z1216 96),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3633,(R u96 Z1216 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u96 Z1228 96),(R u45 Z2338 45),Z3642⟩,⟨Z378,(R u34 (R u1 Z1668 1) 34),Z2670,Z3861⟩,⟨(R u45 Z628 45),(R u34 Z1917 34),(R (R Z2909 u119 119) u128 128),Z4005⟩,⟨Z961,Z2117,(R u63 Z3269 63),Z4158⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1297 18),(R u112 Z2462 112),Z3721⟩,⟨Z429,Z1769,(R (R Z2726 u55 55) u61 61),Z3890⟩,⟨Z692,(R (R Z1984 u47 47) u55 55),(R u57 Z2975 57),Z4034⟩,⟨(R u86 Z1051 86),Z2179,Z3366,(R u86 Z1051 86)⟩⟩,⟨⟨(R u65 Z221 65),Z1447,(R u57 Z2499 57),Z3786⟩,⟨Z512,(R u34 Z1802 34),Z2761,Z3918⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z2027,Z3111,Z4061⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2227,Z3496,(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨Z310,Z1510,Z2630,Z3823⟩,⟨Z569,Z1850,Z2872,Z3944⟩,⟨(R u112 (R u96 Z823 96) 112),Z2056,(R Z3201 u61 61),Z4113⟩,⟨(R (R Z1179 u95 95) u119 119),(R u112 Z2262 112),Z3577,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u57 Z1242 57),(R Z2355 u48 48),Z3680⟩,⟨Z388,(R u98 Z1736 98),Z2681,Z3873⟩,⟨(R u45 (R u15 Z633 15) 45),(R u98 Z1937 98),(R u57 Z2922 57),Z4015⟩,⟨(R (R Z967 u81 81) u84 84),(R u98 Z2145 98),Z3319,Z4164⟩⟩,⟨⟨Z185,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u112 Z2468 112),Z3733⟩,⟨(R u65 Z446 65),Z1778,Z2743,Z3898⟩,⟨Z712,Z1997,Z3003,Z4042⟩,⟨(R u86 Z1059 86),(R (R Z2196 u47 47) u59 59),Z3432,(R u86 Z1059 86)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3792⟩,⟨(R u15 Z519 15),(R u34 Z1813 34),Z2782,Z3924⟩,⟨(R u15 Z779 15),Z2040,(R (R Z3118 u123 123) u128 128),Z4081⟩,⟨Z1129,Z2239,Z3521,Z1129⟩⟩,⟨⟨(R u15 Z320 15),(R u86 Z1535 86),(R Z2643 u119 119),Z3830⟩,⟨(R Z588 u28 28),(R u45 Z1866 45),Z2877,Z3950⟩,⟨(R u18 (R u1 Z840 1) 18),(R u45 Z2065 45),Z3222,Z4120⟩,⟨Z1188,Z2273,Z3591,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u57 Z1251 57),(R u112 Z2370 112),Z3686⟩,⟨Z405,Z1751,(R (R Z2697 u84 84) u114 114),Z3879⟩,⟨Z652,(R u98 Z1948 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4022⟩,⟨(R u18 Z983 18),(R u98 Z2157 98),Z3327,(R u18 Z983 18)⟩⟩,⟨⟨Z194,(R u92 Z1369 92),(R u112 Z2476 112),Z3739⟩,⟨(R u65 Z452 65),Z1791,(R Z2748 u119 119),Z3906⟩,⟨Z723,(R Z2009 u119 119),Z3071,Z4048⟩,⟨(R Z1075 u81 81),(R Z2217 u123 123),Z3458,(R Z1075 u81 81)⟩⟩,⟨⟨Z262,(R Z1494 u95 95),Z2594,Z3800⟩,⟨(R u15 Z529 15),(R u98 Z1828 98),Z2793,Z3932⟩,⟨(R u96 Z815 96),(R u112 Z2045 112),(R (R Z3175 u109 109) u121 121),Z4099⟩,⟨Z1141,Z2252,Z3540,Z1141⟩⟩,⟨⟨Z342,(R u96 Z1542 96),Z2647,Z3837⟩,⟨(R u92 Z608 92),Z1882,(R Z2883 u55 55),Z3957⟩,⟨Z924,(R u57 (R u45 Z2076 45) 57),(R Z3226 u128 128),Z4143⟩,⟨(R u96 (R u86 Z1210 86) 96),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3613,(R u96 (R u86 Z1210 86) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z1283 u81 81) u90 90) u121 121),(R Z2380 u109 109),Z3691⟩,⟨(R u1 Z421 1),Z1764,Z2710,Z3883⟩,⟨Z679,Z1971,(R u57 Z2968 57),Z4029⟩,⟨Z1039,(R u98 Z2163 98),Z3335,Z1039⟩⟩,⟨⟨(R u1 Z211 1),(R u96 (R u92 Z1427 92) 96),(R (R u112 Z2485 112) u128 128),Z3763⟩,⟨Z498,(R Z1796 u97 97),(R Z2752 u119 119),Z3913⟩,⟨(R (R u15 Z745 15) u31 31),Z2015,(R (R Z3093 u28 28) u59 59),Z4054⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z2221 u123 123),Z3465,(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨(R u15 Z302 15),(R Z1499 u95 95),(R (R Z2619 u55 55) u59 59),Z3808⟩,⟨Z547,(R u98 Z1838 98),(R Z2800 u114 114),Z3938⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2052 112),Z3194,Z4108⟩,⟨(R (R Z1155 u31 31) u55 55),(R u112 Z2256 112),Z3569,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R Z352 u79 79),(R u96 (R u92 Z1649 92) 96),Z2655,Z3854⟩,⟨(R u15 Z620 15),(R u34 Z1906 34),Z2901,Z3983⟩,⟨Z936,(R (R (R Z2111 u97 97) u109 109) u121 121),(R u127 Z3255 127),Z4153⟩,⟨(R u96 Z1217 96),Z2329,Z3635,(R u96 Z1217 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
