import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2577436 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 11677491246) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 26941189349391) (lf 102158438002440724053245970) (lf 1693419987324829752)) (node (node (lf 96216999387275) (lf 15369617486) (lf 96216999387275) (lf 96216999387275)) (lf 1396146674501730326) (lf 1117012018962530456) (lf 3408175)) (node (lf 12550643867) (lf 103916399599773) (lf 1876069) (lf 3424615)) (node (lf 88858040197222780681601030) (lf 14564270217) (lf 1135037413527748780) (lf 102264782405656))) (node (node (node (lf 13355786375) (lf 113261912113206) (lf 13355786375) (lf 13355786375)) (lf 3288670225) (lf 7852499029) (lf 1711436585663037500)) (node (node (lf 79724123619464) (lf 14630559834) (lf 79724123619464) (lf 79724123619464)) (lf 66524279136297) (lf 120960977617098) (lf 3350935)) (node (lf 990878240020267148) (lf 581699) (lf 128108608643271) (lf 3482023)) (node (lf 3825541159) (lf 981896882577490058) (lf 16175145137) (lf 95667980976156))) (node (node (node (lf 1812062219) (lf 12483076154) (lf 1812062219) (lf 1812062219)) (lf 63225878437907) (lf 12617996333166656798742) (lf 3285391)) (node (node (lf 30238247673875) (lf 16643981413) (lf 30238247673875) (lf 30238247673875)) (lf 1531963) (lf 8389369885) (lf 3162443)) (node (lf 2214797329) (lf 1876173) (lf 136905372803303) (lf 3359103)) (node (lf 58827831877675) (lf 1062970472097464460) (lf 1099011914909499570) (lf 11677319203))) (node (node (node (lf 86321394720907) (lf 1876163) (lf 86321394720907) (lf 86321394720907)) (lf 3825639445) (lf 66526426882073) (lf 3244315)) (node (node (lf 963870386017198214) (lf 136355683172466) (lf 963870386017198214) (lf 963870386017198214)) (lf 1548349) (lf 778319) (lf 3359067)) (node (lf 1482915) (lf 127008023109831) (lf 1941613) (lf 113259361976336)) (node (lf 7315234859) (lf 925773) (lf 139104664576213) (lf 1335397)))) (node (node (node (node (lf 1335435) (lf 119858445107246) (lf 1335435) (lf 1335435)) (lf 1360113478899384334) (lf 133605361361107) (lf 136904835801273)) (node (node (lf 113809185431687) (lf 133054732320846) (lf 113809185431687) (lf 113809185431687)) (lf 100617327796375) (lf 51133398278219) (lf 3277107)) (node (lf 120409073885339) (lf 139100905906333) (lf 958565) (lf 3342697)) (node (lf 96218610196615) (lf 50033081294923) (lf 1892559) (lf 117657945423896))) (node (node (node (lf 11208417415) (lf 15369420854) (lf 11208417415) (lf 11208417415)) (lf 97318524493969) (lf 14295916693) (lf 139104664395965)) (node (node (lf 96766755176584) (lf 131956025983066) (lf 96766755176584) (lf 96766755176584)) (lf 3825541145) (lf 990912328639266970) (lf 3473729)) (node (lf 10403111055) (lf 1630403) (lf 1044962122311188646) (lf 3277173)) (node (lf 7046897705) (lf 6241755211) (lf 64329148555315) (lf 13087506460))) (node (node (node (lf 5033385995) (lf 131953878499386) (lf 5033385995) (lf 5033385995)) (lf 102816619602099) (lf 118211661586583) (lf 3449251)) (node (node (lf 10256632912558071889926) (lf 15435907174) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 1414163272303001642) (lf 139103053766861) (lf 3457359)) (node (lf 1335331) (lf 47834058006599) (lf 136905372803241) (lf 3473791)) (node (lf 58827831861259) (lf 43435743043599) (lf 66528306159701) (lf 12482723875))) (node (node (node (lf 112710479126669) (lf 1597546) (lf 112710479126669) (lf 112710479126669)) (lf 12416622771) (lf 5973286937) (lf 3178789)) (node (lf 119307280507017) (lf 8389107771) (lf 761945) (lf 3539291)) (node (lf 1482925) (lf 8486430125394151096454) (lf 68726792478797) (lf 15369109520)) (node (lf 7315365933) (lf 925713) (lf 9298276040563618513076) (lf 868387)))) (node (node (node (node (lf 1543626759) (lf 11677810734) (lf 1543626759) (lf 1543626759)) (lf 11745452175) (lf 1089990970819895490) (lf 1121530463204868280)) (node (node (lf 13892706443) (lf 14362124374) (lf 13892706443) (lf 13892706443)) (lf 828762948696850582) (lf 12765570287955625001034) (lf 3408183)) (node (lf 120409073868939) (lf 4094107681) (lf 2007269) (lf 3506539)) (node (lf 100617059360903) (lf 50033081278475) (lf 1974385) (lf 126454038577176))) (node (node (node (lf 84122371432583) (lf 133053121708086) (lf 84122371432583) (lf 84122371432583)) (lf 1466419) (lf 14832803989) (lf 139104060407996)) (node (node (lf 3422773267) (lf 15435874405) (lf 3422773267) (lf 3422773267)) (lf 101717107875993) (lf 6241869901) (lf 3178821)) (node (lf 1261710) (lf 11953940565911115726914) (lf 62129454243881) (lf 3375481)) (node (lf 11879653513) (lf 630797) (lf 1666395641519816754) (lf 10469810204))) (node (node (node (lf 11476770955) (lf 13825065027) (lf 11476770955) (lf 11476770955)) (lf 837769598330101922) (lf 972895731106496662) (lf 3383707)) (node (node (lf 14429659287) (lf 138553901154406) (lf 14429659287) (lf 14429659287)) (lf 103916399648939) (lf 139103053652125) (lf 3277139)) (node (lf 811043) (lf 47834057990151) (lf 9150666052578913616040) (lf 85771570872336)) (node (lf 102815948431499) (lf 113813011087502) (lf 68727597867093) (lf 1597603))) (node (node (node (lf 918828891648401546) (lf 16241942642) (lf 918828891648401546) (lf 918828891648401546)) (lf 12685090997) (lf 119311441764505) (lf 3309861)) (node (lf 972878684850667656) (lf 4094074909) (lf 1585318752055656480) (lf 3408225)) (node (lf 1368103) (lf 7047028807) (lf 68727060930605) (lf 133050571571216)) (node (lf 15906218155) (lf 63227757764691) (lf 2039929) (lf 16241279011)))) (node (node (node (node (lf 4764917767) (lf 138550143057966) (lf 4764917767) (lf 4764917767)) (lf 3288719401) (lf 6241820755) (lf 68727329366109)) (node (node (lf 13892968591) (lf 131955757547606) (lf 13892968591) (lf 13892968591)) (lf 3825655861) (lf 121510733439179) (lf 3391803)) (node (lf 85837127663781805736280076) (lf 175925887434784) (lf 1612345848116297766) (lf 3342701)) (node (lf 8486285992611741450374) (lf 120410416455883) (lf 7584161841) (lf 136349643374616))) (node (node (node (lf 110511187435657) (lf 13087752250) (lf 110511187435657) (lf 110511187435657)) (lf 63225475784723) (lf 48934106587159) (lf 3162371)) (node (node (lf 117108525703317) (lf 16107044965) (lf 117108525703317) (lf 117108525703317)) (lf 136901614182553) (lf 8389369941) (lf 3293509)) (node (lf 2214830105) (lf 1679561) (lf 66528037642281) (lf 3219847)) (node (lf 8560118009301034123400) (lf 13758980237) (lf 133605898215603) (lf 131951865233436))) (node (node (node (lf 13624270987) (lf 14630469699) (lf 13624270987) (lf 13624270987)) (lf 3825639475) (lf 5973401685) (lf 3162391)) (node (node (lf 12282159239) (lf 16912449642) (lf 12282159239) (lf 12282159239)) (lf 103366643826842) (lf 1135028616763637916) (lf 3424599)) (node (lf 1859747) (lf 98531217785703672605851654) (lf 1630362445917470794) (lf 100065222246416)) (node (lf 837765199679471754) (lf 7583948873) (lf 112434676557187076642734132) (lf 14362632278))) (node (node (node (lf 43433863536651) (lf 16913031292) (lf 43433863536651) (lf 43433863536651)) (lf 31339772796967) (lf 136903762026649) (lf 3162411)) (node (lf 50031738707979) (lf 8389107741) (lf 106994141352965631956762658) (lf 3539297)) (node (lf 30239724199943) (lf 14564270279) (lf 139104396091597) (lf 10200834072)) (node (lf 15906218125) (lf 50033618214931) (lf 66527500640313) (lf 16912449571))))) (node (node (node (node (node (lf 1138823) (lf 13087653934) (lf 1138823) (lf 1138823)) (lf 25841409253391) (lf 102158438020455122562727954) (lf 136905641238745)) (node (node (lf 113809185431691) (lf 126457662455886) (lf 113809185431691) (lf 113809185431691)) (lf 1396146124410372118) (lf 1117012018962432152) (lf 3457327)) (node (lf 14698127515) (lf 139100906021037) (lf 827491) (lf 3457383)) (node (lf 88859811084653856798556166) (lf 15638012041) (lf 1974503) (lf 10201096216))) (node (node (node (lf 10134610055) (lf 117659958689846) (lf 10134610055) (lf 10134610055)) (lf 7583703081) (lf 14564368595) (lf 1711436585662906428)) (node (node (lf 792713258540826760) (lf 15369715802) (lf 792713258540826760) (lf 792713258540826760)) (lf 66524279136281) (lf 990912328639266970) (lf 3375425)) (node (lf 990895282651873428) (lf 614467) (lf 15638257863) (lf 3391859)) (node (lf 7046766631) (lf 981897982089117834) (lf 132506990739632) (lf 100066027552796))) (node (node (node (lf 2885804043) (lf 15369453626) (lf 2885804043) (lf 2885804043)) (lf 92484965266054652776169490) (lf 12617996332616565440534) (lf 3293443)) (node (node (lf 47832447000599) (lf 16644874360) (lf 47832447000599) (lf 47832447000599)) (lf 33539064487979) (lf 105181121517887267174711324) (lf 3244363)) (node (lf 2214797329) (lf 1876181) (lf 136904835915977) (lf 3383707)) (node (lf 32438747488267) (lf 1695823) (lf 133605831098546) (lf 11678277678))) (node (node (node (lf 95117487743115) (lf 15435874371) (lf 95117487743115) (lf 95117487743115)) (lf 7852204085) (lf 8120901717) (lf 3293467)) (node (node (lf 1253401) (lf 138554706460786) (lf 1253401) (lf 1253401)) (lf 4094124085) (lf 6376087639) (lf 3391835)) (node (lf 1417385) (lf 118211393151111) (lf 68727060930667) (lf 117657408552976)) (node (lf 4094042157) (lf 630801) (lf 139104664576181) (lf 1876131)))) (node (node (node (node (lf 1597579) (lf 11677769774) (lf 1597579) (lf 1597579)) (lf 1360112928808026126) (lf 133605361377491) (lf 136905574121688)) (node (node (lf 11745239183) (lf 136353267253326) (lf 11745239183) (lf 11745239183)) (lf 828762948696850582) (lf 51133398278171) (lf 3309875)) (node (lf 12550627467) (lf 851282596235411612) (lf 1876195) (lf 3359083)) (node (lf 100616656707719) (lf 58829174317131) (lf 1892527) (lf 119856968712216))) (node (node (node (lf 13355901063) (lf 126456051843126) (lf 13355901063) (lf 13355901063)) (lf 132503030833297) (lf 14832836821) (lf 139104597410012)) (node (node (lf 1812127763) (lf 133055537627226) (lf 1812127763) (lf 1812127763)) (lf 8120639529) (lf 120410617757850) (lf 3506497)) (node (lf 10335993998) (lf 1663171) (lf 1908841) (lf 3309941)) (node (lf 12416524455) (lf 7315497035) (lf 64329148424243) (lf 113260167282716))) (node (node (node (lf 5033517067) (lf 133053390143546) (lf 5033517067) (lf 5033517067)) (lf 133602945179827) (lf 118761685926086) (lf 3482023)) (node (node (lf 10256777027746147745798) (lf 131956831289446) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1414163272303001626) (lf 121510733389981) (lf 3490127)) (node (lf 319523) (lf 56630151028807) (lf 136904835670185) (lf 3506559)) (node (lf 90068884478223274941366282) (lf 12322848423038629232654) (lf 66528306159669) (lf 12483584058))) (node (node (node (lf 112711552868493) (lf 16107044931) (lf 112711552868493) (lf 112711552868493)) (lf 12685058227) (lf 8120901657) (lf 3195173)) (node (lf 972861642219094152) (lf 68723570860085) (lf 6241853473) (lf 3244381)) (node (lf 1876141) (lf 8486466154191170060422) (lf 68726792478765) (lf 126453501706256)) (node (lf 11879686315) (lf 12396716463577138528272) (lf 9150688575524852891828) (lf 1335402)))) (node (node (node (node (lf 2617368583) (lf 131953073193006) (lf 2617368583) (lf 2617368583)) (lf 792729753094504590) (lf 1089990970954113218) (lf 136904768684216)) (node (node (lf 113811198697611) (lf 15369683030) (lf 113811198697611) (lf 113811198697611)) (lf 101167352037526) (lf 12765570287955625000986) (lf 3424567)) (node (lf 981886983818403978) (lf 4094042145) (lf 1892455) (lf 3178861)) (node (lf 127005875364007) (lf 58829174300683) (lf 7584194665) (lf 10201415704))) (node (node (node (lf 92918464454791) (lf 136351656640566) (lf 92918464454791) (lf 92918464454791)) (lf 32439284441139) (lf 16443416725) (lf 1139544861982818492)) (node (node (lf 5570256915) (lf 15436914790) (lf 5570256915) (lf 5570256915)) (lf 136901614297257) (lf 8389369947) (lf 3195205)) (node (lf 1228942) (lf 1646787) (lf 66527500755017) (lf 3424633)) (node (lf 12416524425) (lf 7315628109) (lf 1666395641519685682) (lf 15369207836))) (node (node (node (lf 13624254603) (lf 13826023502) (lf 13624254603) (lf 13624254603)) (lf 1089971177462849698) (lf 118761685827734) (lf 3162383)) (node (node (lf 100615582834823) (lf 16107044970) (lf 100615582834823) (lf 100615582834823)) (lf 103916399648923) (lf 1135028616763703500) (lf 3293523)) (node (lf 1368227) (lf 56630151012359) (lf 59930565173323) (lf 9663963152)) (node (lf 102816082649227) (lf 647245) (lf 68727597867061) (lf 13825064995))) (node (node (node (lf 918828892453707914) (lf 16643981379) (lf 918828892453707914) (lf 918828892453707914)) (lf 16443187381) (lf 136903762043081) (lf 3326245)) (node (lf 1269787) (lf 8389107765) (lf 1859683) (lf 3440993)) (node (lf 30239724216359) (lf 729161) (lf 110016382146554406048989228) (lf 136349106503696)) (node (lf 12685025453) (lf 63228026200147) (lf 66528306077785) (lf 16241680498)))) (node (node (node (node (lf 4765048839) (lf 102266795671606) (lf 4765048839) (lf 4765048839)) (lf 3288719377) (lf 7852433491) (lf 68727329235005)) (node (node (lf 7600842263877932630150) (lf 133055269191766) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 3825655849) (lf 121510733439131) (lf 3506491)) (node (lf 86322065875085) (lf 175925887369248) (lf 1612345848116068390) (lf 3285391)) (node (lf 8486322024707295297670) (lf 120410282221707) (lf 1657386792527921200) (lf 138548666662936))) (node (node (node (lf 900812294115631238) (lf 113262180548666) (lf 900812294115631238) (lf 900812294115631238)) (lf 32439284424723) (lf 47834326425623) (lf 3187075)) (node (node (lf 116560313385109) (lf 16108003440) (lf 116560313385109) (lf 116560313385109)) (lf 833265998702641304) (lf 6241820701) (lf 3342661)) (node (lf 2214830097) (lf 1745097) (lf 108807456308923179341512744) (lf 3375485)) (node (lf 1400875) (lf 15906611405) (lf 134156727894226) (lf 133051376877596))) (node (node (node (lf 11476885643) (lf 14631329882) (lf 11476885643) (lf 11476885643)) (lf 4094074931) (lf 5973401673) (lf 3293463)) (node (node (lf 14429642887) (lf 133057014022256) (lf 14429642887) (lf 14429642887)) (lf 103366643761306) (lf 1135028616360984732) (lf 3490135)) (node (lf 10773348927599370633250) (lf 118211393167559) (lf 1630362445917470762) (lf 102264245534736)) (node (lf 1417261) (lf 925775) (lf 139104933028083) (lf 14630469667))) (node (node (node (lf 43433863536647) (lf 117661569302606) (lf 43433863536647) (lf 43433863536647)) (lf 31339772796951) (lf 136903761928345) (lf 3244331)) (node (lf 10404224881745549475850) (lf 95509714816837451367415836) (lf 106994141370980030466244642) (lf 3162467)) (node (lf 56628540203047) (lf 15638012103) (lf 139104396091565) (lf 10939990040)) (node (lf 8707709976289488486540) (lf 63227757748243) (lf 1693419988130267224) (lf 16912769148))))) (node (node (node (node (node (lf 1335431) (lf 113261375242286) (lf 1335431) (lf 1335431)) (lf 1360113478899417126) (lf 120410953392339) (lf 136905641238713)) (node (node (lf 9731956871) (lf 13825294414) (lf 9731956871) (lf 9731956871)) (lf 101717107957927) (lf 1117012018828214424) (lf 3522863)) (node (lf 102814874558603) (lf 139100906021021) (lf 860261) (lf 3211625)) (node (lf 88859811120682653817520134) (lf 1044953874296258696) (lf 1974479) (lf 13087473688))) (node (node (node (lf 11208351879) (lf 119858981978166) (lf 11208351879) (lf 11208351879)) (lf 7583703057) (lf 14832804051) (lf 1711436585126035516)) (node (node (lf 96766755192972) (lf 126458467762266) (lf 96766755192972) (lf 96766755192972)) (lf 3825639449) (lf 120960977617050) (lf 3408193)) (node (lf 990895282651873420) (lf 680003) (lf 15504007367) (lf 3424627)) (node (lf 3825606697) (lf 1679437) (lf 1990771) (lf 102265050841116))) (node (node (node (lf 5033287691) (lf 126456320278586) (lf 5033287691) (lf 5033287691)) (lf 92487031301390908245950482) (lf 119311441748119) (lf 3326211)) (node (node (lf 47832446984211) (lf 16912449637) (lf 47832446984211) (lf 47832446984211)) (lf 33539064422427) (lf 139103053766869) (lf 3293515)) (node (lf 270361) (lf 1026937276964864194) (lf 136904835915945) (lf 3408255)) (node (lf 58827831894059) (lf 5302214727) (lf 2007157) (lf 12214255651))) (node (node (node (lf 95118293049483) (lf 15436636262) (lf 95118293049483) (lf 95118293049483)) (lf 4094074901) (lf 5973385241) (lf 3375389)) (node (node (lf 84628054252200188107210772) (lf 138555109113976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 4094124077) (lf 6376087631) (lf 3473755)) (node (lf 1482921) (lf 127008023044231) (lf 62129722712141) (lf 119856431841296)) (node (lf 3288702989) (lf 925769) (lf 139104933028053) (lf 15435874339)))) (node (node (node (node (lf 106663500660870) (lf 15369355310) (lf 106663500660870) (lf 106663500660870)) (lf 96218744414351) (lf 981902380739748034) (lf 136905574121656)) (node (node (lf 13892722831) (lf 138552290541646) (lf 13892722831) (lf 13892722831)) (lf 101167352135846) (lf 51133398212635) (lf 3326259)) (node (lf 14698111115) (lf 1135011022027194524) (lf 1908965) (lf 3391851)) (node (lf 127005875314855) (lf 58829979623499) (lf 1695919) (lf 10201374744))) (node (node (node (lf 13356032135) (lf 12214681654) (lf 13356032135) (lf 13356032135)) (lf 132503030800529) (lf 16443449557) (lf 139104597409980)) (node (node (lf 3422740499) (lf 136354072559706) (lf 3422740499) (lf 3422740499)) (lf 8120639513) (lf 1810525) (lf 3522881)) (node (lf 10335993998) (lf 1728707) (lf 66528037642343) (lf 3342709)) (node (lf 15637749927) (lf 761933) (lf 63228563054643) (lf 117658213859356))) (node (node (node (lf 9597722763) (lf 136351925076026) (lf 9597722763) (lf 9597722763)) (lf 133603213615283) (lf 972895731106496662) (lf 3514795)) (node (node (lf 10268893319) (lf 133056342933606) (lf 10268893319) (lf 10268893319)) (lf 1414163272302936090) (lf 139103053766813) (lf 3211601)) (node (lf 352291) (lf 56630687899719) (lf 8855486620552901755048) (lf 3539327)) (node (lf 90068884532266470469812234) (lf 13893198023) (lf 68727329415253) (lf 1597475))) (node (node (node (lf 112711552966797) (lf 16107724912) (lf 112711552966797) (lf 112711552966797)) (lf 12148170901) (lf 103972048106303450790821912) (lf 3227941)) (node (lf 972878684850667668) (lf 68723570860077) (lf 761889) (lf 3318163)) (node (lf 1876149) (lf 1646665) (lf 59930564993069) (lf 9664544784)) (node (lf 12684992683) (lf 1728595) (lf 9298262528114529304756) (lf 16107044899)))) (node (node (node (node (lf 4764852231) (lf 133052584837166) (lf 4764852231) (lf 4764852231)) (lf 1450033) (lf 1744981) (lf 1121530463204868280)) (node (node (lf 11745222791) (lf 126458199326806) (lf 11745222791) (lf 11745222791)) (lf 100617260679318) (lf 12765570287955624935450) (lf 3522871)) (node (lf 1286173) (lf 3825606689) (lf 57731273482279) (lf 3244397)) (node (lf 127005875298439) (lf 58829979607051) (lf 62129722695729) (lf 131951596797976))) (node (node (node (lf 110510650499207) (lf 138550679928886) (lf 110510650499207) (lf 110510650499207)) (lf 63225610018867) (lf 1761367) (lf 1139544861982818492)) (node (node (lf 5570453523) (lf 868453) (lf 5570453523) (lf 5570453523)) (lf 136901614297241) (lf 6241869853) (lf 3227973)) (node (lf 10335993998) (lf 1679555) (lf 66527500754985) (lf 3449251)) (node (lf 15637881001) (lf 14832738507) (lf 1666395090623021106) (lf 126454307012636))) (node (node (node (lf 10403045515) (lf 14362001475) (lf 10403045515) (lf 10403045515)) (lf 1089973376486105250) (lf 118211594469526) (lf 3211535)) (node (node (lf 118207768879239) (lf 16241279082) (lf 118207768879239) (lf 118207768879239)) (lf 102816351084699) (lf 995415378645057692) (lf 3342675)) (node (lf 1400995) (lf 56630687883271) (lf 59930565173291) (lf 10939924496)) (node (lf 783720904639398026) (lf 7583948877) (lf 112434528969722038816768052) (lf 13825761358))) (node (node (node (lf 1171471) (lf 16644595832) (lf 1171471) (lf 1171471)) (lf 16443220149) (lf 119311441666201) (lf 3162407)) (node (lf 50031738724379) (lf 4094009373) (lf 63229100089443) (lf 3490145)) (node (lf 56628003282983) (lf 860233) (lf 110016824868412175078228012) (lf 138548129792016)) (node (lf 12684992653) (lf 63227623530515) (lf 66528306077753) (lf 16643981347)))) (node (node (node (node (lf 9597689991) (lf 12214362166) (lf 9597689991) (lf 9597689991)) (lf 7583703087) (lf 7852466261) (lf 68726792364093)) (node (node (lf 3288473613) (lf 136353804124246) (lf 3288473613) (lf 3288473613)) (lf 3825655833) (lf 121510733373595) (lf 3522875)) (node (lf 121508719730843) (lf 175925618933792) (lf 1612345298024710182) (lf 3375473)) (node (lf 1384489) (lf 120410416439435) (lf 16175177961) (lf 10469269532))) (node (node (node (lf 900812294652502150) (lf 117660227125306) (lf 900812294652502150) (lf 900812294652502150)) (lf 63225878470707) (lf 12617996333166656897094) (lf 3195139)) (node (node (lf 116560313417877) (lf 16241279077) (lf 116560313417877) (lf 116560313417877)) (lf 1116994424628740264) (lf 8389369933) (lf 3162439)) (node (lf 2214830097) (lf 1876169) (lf 108807751456828358694338600) (lf 3391869)) (node (lf 32438747504683) (lf 14832738445) (lf 134156727894194) (lf 136349911810076))) (node (node (node (lf 13624369291) (lf 1876035) (lf 13624369291) (lf 13624369291)) (lf 7852171315) (lf 8120901719) (lf 3375385)) (node (node (lf 14429905047) (lf 136355548954736) (lf 14429905047) (lf 14429905047)) (lf 846779546229620890) (lf 778331) (lf 3539287)) (node (lf 1384611) (lf 127008023060679) (lf 1630362445917274154) (lf 9664225296)) (node (lf 3288703019) (lf 647185) (lf 136905641320661) (lf 14631067738))) (node (node (node (lf 9961593089371192508422) (lf 119860592590926) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1396146674501828646) (lf 1117012018962530504) (lf 3309867)) (node (lf 10404368996933625331722) (lf 103916399665309) (lf 1035953273856082082) (lf 3309923)) (node (lf 56628003266567) (lf 13490512009) (lf 139104127393965) (lf 95667712540696)) (node (lf 1433647) (lf 63228026183699) (lf 1693419988130267192) (lf 100067235512366))))) (node (node (node (node (node (lf 1597575) (lf 117659421818926) (lf 1597575) (lf 1597575)) (lf 1360113478899417102) (lf 133605092925651) (lf 136905641107641)) (node (node (lf 96216999387271) (lf 131955220676686) (lf 96216999387271) (lf 96216999387271)) (lf 101717107957911) (lf 1794139) (lf 3162419)) (node (lf 120407060603019) (lf 139100905971869) (lf 893029) (lf 3309929)) (node (lf 100617059377319) (lf 1663051) (lf 1974447) (lf 113259898847256))) (node (node (node (lf 13355835527) (lf 12214640694) (lf 13355835527) (lf 13355835527)) (lf 97318524526737) (lf 16443416787) (lf 139104664527069)) (node (node (lf 96766755192968) (lf 14630600794) (lf 96766755192968) (lf 96766755192968)) (lf 8120639541) (lf 120960977551514) (lf 3440961)) (node (lf 8117414155484147122316) (lf 811075) (lf 15504007335) (lf 3506547)) (node (lf 7046832169) (lf 630859) (lf 64329148555347) (lf 10469531676))) (node (node (node (lf 2885902347) (lf 12483117114) (lf 2885902347) (lf 2885902347)) (lf 92487031319405306755432466) (lf 119311441649815) (lf 3350935)) (node (node (lf 47832446984199) (lf 16913309820) (lf 47832446984199) (lf 47832446984199)) (lf 32439015923739) (lf 121510733455517) (lf 3408207)) (node (lf 270353) (lf 1630279) (lf 136905372803273) (lf 3441023)) (node (lf 58827026554891) (lf 5302214671) (lf 68727597867123) (lf 12215148598))) (node (node (node (lf 95118293082253) (lf 868419) (lf 95118293082253) (lf 95118293082253)) (lf 7852236853) (lf 8120901705) (lf 3490077)) (node (lf 101715094462613) (lf 4094124061) (lf 6376054863) (lf 3490139)) (node (lf 1876137) (lf 7896134315035445444742) (lf 62129722712109) (lf 9664503824)) (node (lf 7315267629) (lf 598033) (lf 139104933028021) (lf 15436374118)))) (node (node (node (node (lf 1105927) (lf 126455514972206) (lf 1105927) (lf 1105927)) (lf 11745452199) (lf 1089988771796639938) (lf 136905573990584)) (node (node (lf 11745222795) (lf 119861129461846) (lf 11745222795) (lf 11745222795)) (lf 101167352135830) (lf 50033349713947) (lf 3359031)) (node (lf 14698373275) (lf 4094107697) (lf 1941733) (lf 3457387)) (node (lf 127004935774343) (lf 58829979639883) (lf 131956832059566) (lf 15369175064))) (node (node (node (lf 7305658333200028598407) (lf 131953610063926) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1080961229026328744) (lf 16443482325) (lf 139104597278908)) (node (node (lf 5570224147) (lf 138553095848026) (lf 5570224147) (lf 5570224147)) (lf 136901614297269) (lf 6241869909) (lf 3547567)) (node (lf 1261718) (lf 1859779) (lf 62129454243913) (lf 3252619)) (node (lf 12416589993) (lf 893005) (lf 1666395641519816786) (lf 119857237147676))) (node (node (node (lf 10403029131) (lf 138550948364346) (lf 10403029131) (lf 10403029131)) (lf 133603213631667) (lf 118761685926038) (lf 3547567)) (node (node (lf 12282175639) (lf 136354877866086) (lf 12282175639) (lf 12282175639)) (lf 1414162721943142426) (lf 139103053717661) (lf 3162451)) (node (lf 417827) (lf 56630687948871) (lf 9150634525732254580904) (lf 83572547584016)) (node (lf 102816082665643) (lf 13893197967) (lf 68727329415221) (lf 1335363))) (node (node (node (lf 774704907479523466) (lf 16241279043) (lf 774704907479523466) (lf 774704907479523466)) (lf 16443154611) (lf 136903762043093) (lf 3260709)) (node (lf 7969822186296669536392) (lf 68723570860061) (lf 729121) (lf 3375457)) (node (lf 1026919682631073954) (lf 598087) (lf 68727060930637) (lf 131951059927056)) (node (lf 11611234445) (lf 50033618231379) (lf 9298276040562678857908) (lf 16107462768)))) (node (node (node (node (lf 2617434119) (lf 136351119769646) (lf 2617434119) (lf 2617434119)) (lf 3288719405) (lf 5973385299) (lf 2072701)) (node (node (lf 13892706439) (lf 14362165334) (lf 13892706439) (lf 13892706439)) (lf 1515577) (lf 12765570287405265141786) (lf 3359035)) (node (lf 85837127663781805736280084) (lf 175925887434800) (lf 1612345848116297798) (lf 3309933)) (node (lf 6715398561535624495238) (lf 99739700883462732043010058) (lf 7584194609) (lf 133051108442136))) (node (node (node (lf 92919001391241) (lf 12482797626) (lf 92919001391241) (lf 92919001391241)) (lf 63225878454323) (lf 48934106587207) (lf 3129438)) (node (node (lf 99516339658901) (lf 1876074) (lf 99516339658901) (lf 99516339658901)) (lf 136901614280857) (lf 68725718605853) (lf 3260741)) (node (lf 2214830105) (lf 1745091) (lf 66528037642313) (lf 3187075)) (node (lf 15637749897) (lf 15906480331) (lf 134706483585203) (lf 10469851164))) (node (node (node (lf 11476787339) (lf 14362894422) (lf 11476787339) (lf 11476787339)) (lf 1482805) (lf 1777753) (lf 3293455)) (node (node (lf 118209782161559) (lf 16643981418) (lf 118209782161559) (lf 118209782161559)) (lf 103366643826858) (lf 1135028616763703452) (lf 3359063)) (node (lf 1466531) (lf 98530627489893313900199942) (lf 58830516477995) (lf 95667175669776)) (node (lf 837764100167843978) (lf 647241) (lf 112434676543674628493180980) (lf 14362001443))) (node (node (node (lf 43433863553039) (lf 16912449603) (lf 43433863553039) (lf 43433863553039)) (lf 1499191) (lf 136903762043033) (lf 3211559)) (node (lf 50031738707987) (lf 8389107757) (lf 106993846205060452603936802) (lf 3514795)) (node (lf 56628540153895) (lf 7047159881) (lf 110016824881924623227781164) (lf 85772107743256)) (node (lf 15906349229) (lf 63228026216531) (lf 66528305946681) (lf 16644333688)))) (node (node (node (node (lf 10134560903) (lf 13087719478) (lf 10134560903) (lf 10134560903)) (lf 7583703085) (lf 5973385237) (lf 1711436585663037532)) (node (node (lf 792713258540826760) (lf 138552827412566) (lf 792713258540826760) (lf 792713258540826760)) (lf 8120639543) (lf 120410684874907) (lf 3277117)) (node (lf 846763051944411276) (lf 1597507) (lf 15638257891) (lf 3457393)) (node (lf 3288670247) (lf 927853687049044106) (lf 16175177905) (lf 10940022812))) (node (node (node (lf 1138699) (lf 119859250413626) (lf 1138699) (lf 1138699)) (lf 63225610002451) (lf 12617996333166656897046) (lf 3227907)) (node (node (lf 1237015) (lf 16242221170) (lf 1237015) (lf 1237015)) (lf 1116994424494424216) (lf 6241755165) (lf 3211591)) (node (lf 270365) (lf 1745101) (lf 108807751488355205353373736) (lf 3416479)) (node (lf 58827026571307) (lf 15906480269) (lf 134156727763122) (lf 138548935098396))) (node (node (node (lf 13624500363) (lf 1597541) (lf 13624500363) (lf 13624500363)) (lf 4094107701) (lf 5973401625) (lf 3162395)) (node (node (lf 118209782145159) (lf 138554572243056) (lf 118209782145159) (lf 118209782145159)) (lf 102816283967642) (lf 778327) (lf 3211609)) (node (lf 1417379) (lf 118210990497927) (lf 1630361895557480490) (lf 13087408144)) (node (lf 4094009387) (lf 7583948817) (lf 136905641320629) (lf 1876003))) (node (node (node (lf 9731956875) (lf 13825253454) (lf 9731956875) (lf 9731956875)) (lf 1396146674501828630) (lf 977398781112287384) (lf 3359023)) (node (lf 10537361547) (lf 139100906021045) (lf 1089996469384528034) (lf 3342691)) (node (lf 56628540137479) (lf 15638143177) (lf 1080994217999302828) (lf 100065759117336)) (node (lf 26941189349415) (lf 102157552558725185994768402) (lf 1693419988130136120) (lf 102266258800686))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15d2473c40b0895 0x8743ab48e98a0e 0xf6c44548eb844a 0xc9c28b48ed91ba) (w 0x16dc22748ef8642 0x54428c48f1851e 0x11ac3c848f38296 0x23de3a186a291eb)) (q (w 0x23e646e846b0f29 0x233a356c64f0d59 0x3cc16c48f591ea 0x23f639a873291f7) (w 0x11d41a248ff8d4e 0x240e3a1867e9203 0x1cce39987350de5 0x18da482c52d0bf5))) (q (q (w 0x1d02328c6510e82 0x18dc37789078e86 0x1a5e3a186969213 0x242e46583e90ed5) (w 0x56c35c86ed0ce1 0x1c0a487c331121b 0x244e28e89118c96 0x1cc248ac1ab051d)) (q (w 0x245e31b8907920e 0x23dc33f4919920a 0x246e14b828e8cff 0x15d4336872f0e29) (w 0x24760bd82048aeb 0x1ee248fc21d0639 0x18da490c8a9096a 0xb9c3dc49238e96)))) (q (q (q (w 0x249e0668132924b 0x223a494c0d508a5 0x81a495c4dd09be 0x55c006492d838a) (w 0x1a1e39b8686925f 0x9160ad82450cd2 0x9f2498c0dd0269 0xba418b4933853e)) (q (w 0x24de13985ee926b 0x18b249cc26904a1 0x1a8a49dc1ed03e2 0x11dc309493d8d2e) (w 0x1cf439f86f0927f 0x250e18282d89283 0x4ba4a2c0d10265 0x2526403894781a2))) (q (q (w 0x4bc06780d11045 0x34404c887a9297 0x324a6c12f0262 0x20824a7c8570fb2) (w 0x1bd24a8c7fd0132 0x254e35586f58dee 0x1b2a364c7210d91 0x192434946cb8dee)) (q (w 0x1cf439f86a48c93 0x1b863a186e08d27 0x193434d49558dde 0x1a6639f86988c9b) (w 0x32326c64d0dcd 0x323eec85b0fba 0x324abc7fb10f2 0x3fc3e5c8390f96))))) (q (q (q (q (w 0x1d1e3a3863692b3 0x256e2648399094d 0x21f2480c4711201 0x21f24aec8090132) (w 0x1a0a4afc7dd0122 0x1aa410489618c96 0x21ec048800c8d53 0x138426f88570fb2)) (q (w 0xd143f1800c92c7 0x2596086800c8fc7 0x259e195832d0941 0x1a8c347c7430d1d) (w 0x18aa4b5c28112d3 0x1b624b6c50f0a22 0x1d0c36b46d98e6a 0x207c3e3800c8daf))) (q (q (w 0x25c6390874892df 0x824341c6370d06 0x1a16327868492e7 0x25d6411829f1139) (w 0xd124bbc1930529 0x117441949798992 0x1cfc39e497b9046 0x25fe04c813492fb)) (q (w 0x42c4c0c0910261 0x2616085800c9307 0x19bc12386410d11 0x224c3ec816e8c83) (w 0x261e35883308d13 0x262628785110c59 0x1fee46387fb02dd 0x191e0ad86470ce5)))) (q (q (q (w 0x19ce19882611219 0x183a486c08f0261 0x215c4c2498b8bb6 0x14442de47d98fb2) (w 0xb7a4c6c50b130b 0x254c18d498f80ae 0x264e08781349323 0xa524cac4df1079)) (q (w 0x1f724cbc15302ae 0x4d24ccc10f0216 0xcb422a499b811e 0x15d40ad499d8652) (w 0x1a4634c86908aeb 0x1b8a4cfc5db0b79 0x176c30546e38e7e 0x22642a088949343))) (q (q (w 0xdae194836a9347 0x22924d2c39d0941 0x26a646689a787ee 0x26ae17482e70f7d) (w 0x18dc18d88f70e81 0x211417387b48e83 0x1eec173884a935b 0x1e8417c8818935f)) (q (w 0x1edc17c88d89363 0x26d6296851a9367 0x26de3e188030019 0x265e4ce89970019) (w 0x1f5642987d50019 0x26e628585110b75 0x1d2a0ccc1530331 0x1444306474b8dee)))))) (q (q (q (q (q (w 0x192c38f49bb8a1a 0x201c22e88168c97 0x1d0e3a1870a8e3f 0xbbc4dec1c50599) (w 0x270610d831c937f 0x1aa610d86a90639 0x1c2a392c7350e49 0x1d92385c31911ee)) (q (w 0x1aa43b248f787d2 0x21f44ae808d02f6 0x257603a84e109ba 0xc624e1c0970019) (w 0x22924e2c6230d26 0x1aa24e3c82502f6 0x1cc430046a982f6 0x272e06d800c9393))) (q (q (w 0xb624e6c50f0b01 0xc624e7c26904e2 0x1cdc31c49d18d46 0x56c000866913a7) (w 0x275e0df81c713ab 0x276641d808d0eb5 0x43c4cc80850ec9 0x277623585fe93b7)) (q (w 0x82a391c73f0e45 0xa7c46b49df838a 0x81c33f831a93c3 0x5c4118828a8cff) (w 0x18ec31c800093c7 0x18ee08181308c73 0x16ca4f2c5c50c41 0x1a4414149e78b8e)))) (q (q (q (w 0x136e21284da8d23 0x27a614e829f0f31 0xc6449ec93d0599 0x21340e2881693d7) (w 0x27be14f87fc93db 0x20824f8c4e11111 0x43c25249f389c2 0x1374270887c93eb)) (q (w 0x27e611e82ce93ef 0x188a327c64f0d39 0xa743c4469d8b8e 0x277615189dc93f7) (w 0x14724fec0bf0269 0x1a5c39d49ff82f6 0x280e26f887a9403 0x221a502c29f0639))) (q (q (w 0x14b44e44a0787d2 0x28262e2862a9393 0x1714505c2e10c5d 0x283e14f8874941b) (w 0x1d8a508c0570261 0x13144bc4a1387d2 0x280a4bcc4a1098b 0x10b42f54a0389c2)) (q (w 0x16bc2b08a08942b 0x12b42e2862e9413 0x28661ad84c4942f 0x17aa50dc7210e1d) (w 0x2876318862b04ea 0x157250fc23d0595 0x1cfc3864a21838a 0x288e27087d48e1b))))) (q (q (q (q (w 0x157a512c427081d 0x15843184a2789ea 0x28ae32782c89453 0x1f1c4f980911385) (w 0x13744af47c7903e 0x257e4fb83c3012e 0x18c24e1c4dd1149 0xcb42554a2d885e)) (q (w 0x1cdc3674a2f8656 0x145a518c6b10d9f 0x1cdc3604a338a56 0xcc41cb86b10d83) (w 0x25c04c89b6946b 0x249e04b89268133 0x28de409821b0edd 0x28da51cc1fd043a))) (q (q (w 0x158c3124a3791d6 0x28f620584aa9477 0x4ba380c7350e01 0x24540cc473581ba) (w 0xa40168454922b 0x29062158344947f 0xd12521c379089d 0xc2a1c0c42d0702)) (q (w 0xd8c22a4a4583e6 0x29261188294948f 0x17b2525c163057d 0x2936305861304e6) (w 0x1562527c44907a1 0x9a415d4a099412 0x183c0da854c94a3 0x286c2ae4a538c16)))) (q (q (q (w 0x295e04683d094ab 0x3252cc9150529 0x2823bdc7850ef6 0x274c3584a5b807a) (w 0x13f2358c3310002 0x8ec4ea49d38b16 0x9d42f74a5d8466 0x5740064a5f8c52)) (q (w 0x182c2888a4c82bb 0x298e03f813094c3 0xa52532c4f30b79 0x93c16f4a67849e) (w 0x29ae10a85a294d3 0x2012536c42d0c55 0x28dc2c287610436 0x29c60bd879094df))) (q (q (w 0x29ce31482750619 0xd9a27ec50b09f9 0x2644278436786f2 0x135c19f84d89323) (w 0x1366480892889af 0x1294494c42f0b75 0x6d43074a758812 0x290c22a41b58c16)) (q (w 0x9fc4b4831c9487 0x29de317881892d3 0x28a320c64102b5 0xed42524a79877a) (w 0x93c2e14a7b8956 0x18dc48385fe94fb 0x13c253fc5c7120f 0x1b8c3a24a819212))))))) (q (q (q (q (q (q (w 0x2a1631b84911507 0x1ac2543c4dd0966 0xe7a544c3890722 0x2a2e25284a100ba) (w 0x17aa546c2f90631 0x1602547c26f0b6e 0x43c16c45818776 0x157c16385b49523)) (q (w 0x2a562b185589527 0x2a5e1fc83ef0d61 0x2a6627883110bfd 0x124438787210dc9) (w 0xb5a372c38f0abe 0xf2387c26f04ea 0x7605480a5003a 0x1c861f88235121d))) (q (q (w 0x188a54dc4b30929 0x2a6622e85c71532 0x2a76249895509e1 0x1d5a54fc08d0265) (w 0x93c2de4aa187d2 0x2a9603f812a9547 0x1e82553c3db1025 0xcc2554c13901fe)) (q (w 0x13c2555c6bb07ae 0x1d2c36d4aad88d6 0x1d1431b474b8c6e 0x2ac62608a80955f) (w 0x12d440c83050f41 0x12cc53b8ab38966 0x1df405f80ec94ef 0x1cf439f8aae956b)))) (q (q (q (w 0xa4a55cc61f156f 0x2a0255dc18b0562 0x12b453b4abd8966 0x1cf439f874494ef) (w 0x1aee35d83308e7b 0x1c0a39fc0ed0ef9 0x14b428b863712e2 0x35c3be47039026)) (q (w 0x25c604881348e8b 0x189236dc6f70db5 0x1d3239ec6370e7a 0x18dc1678abf8c9e) (w 0x1be43568a8c9583 0x2b161ed88049587 0x1d3434ac6af0d29 0x2592357c63704fe))) (q (q (w 0x113a4b2c8030f86 0x2a02563c44b0056 0xad43074ac9828a 0x2b3617782ca9597) (w 0x112a567c2d70ffd 0x662568cac706d2 0xa341478ad38052 0xa3c0b28ad295ab)) (q (w 0x17145294ad3851a 0x1bcc36c843e95af 0x177c12585bc8de7 0x1ad635a833095b3) (w 0x182a56dc27505b1 0x176c3154add8a82 0x200c3e189ca95bf 0x2b16562881295c3))))) (q (q (q (q (w 0x1532571c607051d 0x17143114ae5835a 0x2ba62c9851695cf 0x112c22a80d70909) (w 0x1ae635c833095d7 0x17ba576c4f30b75 0x2bbe2dd85c304de 0x4ca3a4c7490c6d)) (q (w 0x68c29f4af1804e 0x320d1c5170a3a 0x3fc4e58133010a 0x51c4a487a10eae) (w 0x10d440187c3027e 0x272e51883308f87 0x1b9a518c4790c1d 0x44425546e78dee))) (q (q (w 0x2afe55f863695e7 0x203a57ac9191025 0x2bd440747038e06 0x2b0e56184f095eb) (w 0x1d1255fcabf0595 0x20623a2c9ef055a 0x12b42598af78c56 0x2bee11882c895f3)) (q (w 0x2a0e31b8a830925 0x188a57ec3610895 0x3cc0974a019402 0x4bc02a813295ff) (w 0x2c0e3a5843c9603 0xc72582caf5102d 0xb343ff4b07853a 0x13f60ac84fc9613)))) (q (q (q (w 0x65a12ac15704a9 0x54c0cd419782a6 0x1036196840c8337 0x17b22f5c5110bd5) (w 0x56427f45ed8a22 0x94e0ab825289ff 0x75a208c32d0821 0x5540ea41d782aa)) (q (w 0x103e196840e83ab 0xda2209c32d0825 0x14442f443698652 0x9460ab82508bd3) (w 0x17ba49bc511126d 0x5540ec45ef8a22 0xe8619583a083b3 0xe7a2bfc50f0afd))) (q (q (w 0xcac1d1439f8656 0x1536286854c8747 0x153a2a8c50d0aa1 0x55c49c454f8a1a) (w 0x266048809882af 0x28921c0c5110701 0x144450a4939865a 0x274e0ac89d2942b)) (q (w 0x2a3a1b3c32906cd 0x10bc52f4a258a22 0x72e0a681ca94bf 0x175a29dc5050a75) (w 0xc8c1cb45d78a12 0x7360a681cc872f 0x14fa29ec5050a79 0x14242ec453f8a0a)))))) (q (q (q (q (q (w 0x175628485d48bb3 0x90a123c14f048d 0x52c0c04243829e 0x15de28385768303) (w 0x100a2b9c5070ae5 0xc941ff4403864a 0x1006192840087ff 0x60a0c2c14b0309)) (q (w 0xc841ac41838296 0xd5e190835686b3 0x13da27cc15109f1 0x54427d44f782a2) (w 0x2a3e0698aba89f7 0x91254dc4dd1535 0x5344eb4245829e 0x2a261918a8893af))) (q (q (w 0x2a5a55dc4dd1579 0x137454e4a97864a 0x1c861928720953b 0x2321c6430001) (w 0x18f400046458c8a 0x631f80008c7b 0x56a31fc66902b5 0x19b40ad46698cd6)) (q (w 0x19b6337815a8cd7 0xcc20adc67102b5 0x1adc198466f8d66 0x18de3a686368663) (w 0x1bea333c6f70ccd 0x1cdc35e46718e6e 0x194e39b86528d67 0x197a32cc7370cb1)))) (q (q (q (w 0x1cdc33a465f8e6e 0x19e639b86788ceb 0x19a231ec7390c79 0x1ce433746698e72) (w 0x639780008cdf 0x1ad2335c72f0cd5 0x1c6c33646b58e5e 0xcc638d83308cdb)) (q (w 0x196a32bc6ed0cad 0x1bb4331465b8dda 0x1ade37686c48cc7 0x190a35ec6ed0da5) (w 0x1bb435c46438dda 0x1a36350868c8d73 0x32322c6a10c89 0x584006415382a6))) (q (q (w 0x5660ac800c82c3 0x320a4c1490019 0x57c006415582aa 0x1a863e7800c82bf) (w 0x32362c7e10019 0x1fcc00646d38fce 0x1bde3f7800c8ddb 0x3237dc79f0019)) (q (w 0x1fac006471b8fee 0x363aa800c8e5f 0x5ba002c00502dd 0x1f440b740098012) (w 0x13e619384f882df 0x13ea27bc32709ed 0x140c27c44fb864e 0x13de28184f689f3))))) (q (q (q (q (w 0x13f227dc50309f5 0x142c27f4737865e 0x1ce628589d289ff 0x297a3a6c4271449) (w 0xcbc0ac47558a22 0x5263e6814882b3 0x1b12350c31f0d41 0x21840b746c590be)) (q (w 0x1b4e43286d282df 0x1bda376c8710dd9 0x1ea437d46f790da 0x1c6e43a871a8df7) (w 0x32397c8690e5d 0x53c390400d8ebe 0x1d7e14381568e43 0x166c310830f0bf9))) (q (q (w 0x1944325897d0e62 0xda23cfc749155e 0x1449747cf804e 0x13f42dd47d18012) (w 0x1f9e17383188fc3 0x243a3f5c38f1509 0x3823f7c5330a6a 0x1fce098812f0046)) (q (w 0x7523fbc05b03a9 0x274e16f82d903da 0xf42512c6510d45 0x5c41494a5f868e) (w 0x2af61cd84a6950b 0x170a494c4251251 0x4c2585c5bd084e 0x2c3e03a8b0d81e6)))) (q (q (q (w 0x112a588c5891009 0x286c3a44b138a4a 0x2c564088813152a 0x2c5e31781f70afd) (w 0x191a58cc10105b1 0xd243584b1b85ee 0x13cc2ac4b1d86a2 0x2c8627985c2963f)) (q (w 0x191a591c05703a9 0x289418e4b25834e 0xc7447f8600964f 0x1b5632286d491ff) (w 0x2ca60048005136d 0x1fda595c3ed0b7d 0x18c416c82d70afa 0x8c41f68b208afb))) (q (q (w 0x2c860e0890e8fef 0x1cf2532c23114c9 0x1cf640888130ac6 0x204a48dc2311235) (w 0x12c1cb4b2d8ac6 0x2cc61e28558965f 0x1292599c1030f41 0xd9422a4b3587da)) (q (w 0x25f43114b3781b6 0x2cee1fe8a889673 0x2aba59eca250631 0x154c30f4b399672) (w 0x2cfe4be84910b5e 0x1cfa5a0c5ab0c45 0x1cfe14b8745055a 0x1c1a544c3491511)))))))) (q (q (q (q (q (q (q (w 0x1ae438b4b438d72 0x1c1429d4b458ae6 0x2140994b478cd2 0x129402e89b69693) (w 0x4ca5a5cac70942 0x2fc0994b4d81b2 0x15c42b7890e969f 0x15c605f812e8adf)) (q (w 0x2c5c3154b5181e6 0x18aa5aac5e516a7 0xfb42274b578bca 0xa5c2e2860e96b3) (w 0x17142e38af696b7 0x2d7613a85ea95ef 0x2d7e079823105b1 0x18c25b0c02708a9))) (q (q (w 0x2825aec62b16ba 0x16400480a50362 0xf042f183090746 0x1d5c034862b0c62) (w 0x12b425a87a107ba 0x15e44048805101a 0xe8e03a83ca8363 0x160c407834f0262)) (q (w 0xe3c0d8849501e6 0x1b2c55786e31012 0x6c640288111246 0x1ae427c834d0879) (w 0x16ec0ad867107da 0x70427982a70c7e 0x15843ff855d0ab2 0x202c2588af914ee)))) (q (q (q (w 0x2d8e40a87c11002 0x1c1427e85130a75 0xf4c1f6866f0b76 0x17845b1849106ea) (w 0x6a40d88345082a 0x23f4371870d0bf6 0x1d1c55789070db2 0x20344018811071e)) (q (w 0x202440288011016 0x201c40b8591102a 0x10f407b8b1c8363 0x16ec11883ed0596) (w 0xd140e484f31616 0x1ffc170855d0ab2 0x29dc31785610af2 0x12b4258842115f2))) (q (q (w 0x2004405880d1006 0x2d8e1c785c50f82 0x157c2ac81e10aed 0x1ad4279871516cb) (w 0xfbc1eb83d30b76 0x1c345b1849107da 0x2abc32786d90dc6 0x202c1c786370e8e)) (q (w 0x17142c888191002 0x201440381b11022 0x6c640a88191012 0x2be43a288f113dd) (w 0x2c7a478c2970af2 0x101c57c85bb0ac2 0x200c47883450bc2 0x1d1422748f1901a))))) (q (q (q (q (w 0x1c34478849107da 0xe3c55789070dc6 0x2c7e4068b2891e3 0x1002594c13f1321) (w 0x23c440a44019396 0x1f82478c8171022 0x15e41a284070b06 0x1f86406880315f2)) (q (w 0x20441f6838f0921 0x2d8e55786e315a2 0x1f844018b678b06 0x6c447885c5100a) (w 0x20644048805158a 0x2acc31847e1902a 0x2ac32248f1895a 0xe3c2ae8497008e))) (q (q (w 0xd241a884b10d76 0x1c3421e843f0922 0x1d1c55786d90dc6 0xd144088415071e) (w 0x203440185610af2 0x2ace3e088011016 0xa5c1568ab5087d 0x10cc3a389070db2)) (q (w 0x12b457c8b5d15ee 0x205c1fb8ab30b4a 0xf142484ab3900a 0x2abc36c86e3087a) (w 0x2b145598ab58e8e 0x2ace402880707ee 0x2bdc219873f120d 0x203a39fcaf916ba)))) (q (q (q (w 0x156427a8af78b06 0x1cfa5b4c38f0ac2 0x1cfe25688170b4a 0x1cfc5b5cb691021) (w 0xf6c4098aaf0e1a 0x14ea39fcab3100a 0x241c2fd853b8352 0x23f427a85a71567)) (q (w 0x1c1438a8b650e8e 0x1fac1f9866f0d6a 0x169e557870d071e 0x202c1eb83d31022) (w 0x205c1ed8b659002 0x1cfe40c88050e7e 0x1f825b6c3f71569 0x113a39fc8090e7e))) (q (q (w 0x13441a247e181a2 0xfb43f04b6f899e 0x204a5b9c7eb16e3 0x201440183db16ce) (w 0x2d9e38f880909d2 0x1f3e22987cf0265 0x1c6239fcb670e7d 0x1c345b44b678c8e)) (q (w 0x2d925b4c811155e 0x10ac5364b658b22 0x115c5b2881694db 0x1c34576855896cb) (w 0x1784211838f155e 0x15842bc8811068a 0xe8a576c80d1006 0x3cc22a812d068e)))))) (q (q (q (q (q (w 0xe3c3f5849507da 0x1b8c36580d11022 0x2c7a1d1caaf1246 0xe8c23e4b758456) (w 0x20545768a6d090a 0x2b1440c880516ca 0x2d721d1c8090e7e 0x2bb62d28b6914da)) (q (w 0x514156870b0ab1 0x24042dd877d09e6 0xb840d8880d1006 0xe3c2f084230c5e) (w 0x15842bc8811068a 0x201440b880d1006 0x206440a84571012 0xa3c0e08afa8363))) (q (q (w 0x17ec29986b902b6 0xa5c4f782a70e8a 0x1d1c483864f11fa 0x67440788110c6e) (w 0xb841848b1f0b06 0x1ffc2e285e308fa 0x23c457c8a6d0c62 0x1e8457688150362)) (q (w 0x12b425884af096a 0x1cfc22b8ac50746 0x205c3e088011016 0x67640c8809100a) (w 0x1df20d8ca93092d 0x1c2e18c83a3828a 0x169e1eb83d30b4d 0x187a39fc1450631)))) (q (q (q (w 0x1f0c3be49ef8ac6 0x2a4e1f6844a8f87 0x15ca562c4110895 0x2dcc40845738e2a) (w 0x115c38f846b0efa 0x15ac0ad4aed902e 0x187c311825f0352 0x171c53f86b90bf6)) (q (w 0x20443f585a707e6 0x25f457683d707a6 0x202c3a38aaf11fa 0xf6c40b87c11002) (w 0x3cc1f684928b4f 0x1f0a57dc9490fc2 0x13a42d347c3828a 0x29b42138ad096cb))) (q (q (w 0x160c50e862b0676 0xf0c406880316d6 0x2bda536c8190b4a 0x2dae21e8b69869e) (w 0x1c34536880707ee 0x12b44918aaf0db6 0xf6c40985a70966 0x34422945a796ca)) (q (w 0x2d9610a831c94db 0x2a025b9c2f702b5 0x2dde57687c38f86 0xd4422080110795) (w 0x157c1a784f896f3 0x1040238b7b8796 0x261c37e8b790c72 0x12541eb83d30d72))))) (q (q (q (q (w 0x1b64371870d0d96 0xe3c3a38aaf1246 0x2ad41fc83ef1022 0x20044058b77100e) (w 0x2bb657685a70f82 0x98c2eb4b7789d2 0x101c2dd4b7d8c02 0x2e062c18aa696ff)) (q (w 0x17ea5bfc5e116fd 0x99c18c4b7d96fa 0x18dc35689070bae 0x11d401c80f09707) (w 0xa5c3a282ad0efa 0x13b43ab8b830e8b 0xdb4198872907ba 0x15e427e8b7f068a))) (q (q (w 0x2004405880d1006 0x206425784b1102a 0x1d143ab4b838966 0x67640b8147033a) (w 0x14ac0ce8a6b0635 0xb842e289070bf6 0x23f45c1863115f2 0x2e0431b87470d5a)) (q (w 0x121c40b83c3154e 0x2bb42598819095a 0x204a0cecb770b4e 0x20422d3c3db15ee) (w 0x2c223a2c5610aba 0x1d1431888f105c2 0xf2c1eb8a970086 0x10f4244848b16f2)))) (q (q (q (w 0x193c36c870d0d96 0x18dc3a38aaf1246 0x67440385a7069e 0x12c425687c11016) (w 0x2ddc57684b31032 0x1d162f185bc833b 0xf0c40185791515 0x202c1eb833095db)) (q (w 0x1ae45b94b099002 0x18840d4853304be 0x100c2e38a7f0bf6 0x206425e8b090da2) (w 0x2004405856115da 0x23f425688090f82 0x10641f68aaf12fa 0x1b6421e8441015e))) (q (q (w 0x2a2a576c34f0e8e 0x2dce4018b5d067e 0xa7c5bc81810a39 0x1284408838709ea) (w 0x1c7c21e83ed102e 0x19bc33b8807069e 0x29fc2fd81a90a66 0x16945b988190b8e)) (q (w 0xeb458486d10806 0xfb420c80af15da 0x23f4365843d0882 0x1d1c49186d90e02) (w 0xf0c400880b069e 0x12b40ce8809102e 0x56a0c0c71f100e 0x95c17a86778556))))))) (q (q (q (q (q (q (w 0x8b458f831b063a 0x2bb63e0880b042a 0x10f422080af0805 0x2c26081812c8807) (w 0x2aca5bbc3d70d71 0x2c22559c74711fa 0x2d72584c0bf00ea 0x2dce5b9862b084e)) (q (w 0x2ace33787051565 0x100a0c0c18115ed 0x8ac57649cb9396 0x2e0e08184a495db) (w 0x14ee2fd853b0bfd 0x129c02c8085136d 0x1bac2614b858262 0xfb42dd44c38d6a))) (q (q (w 0x2a9a5c3c43f0dd7 0x2d41ff41818302 0xc6a5c4c5b10b5e 0x56c17b862103ce) (w 0x1f0440584ed054e 0x17ec29a85330d72 0x20044058a7f0b8e 0x1d1c47e86370d5a)) (q (w 0x12e425e8aaf12fa 0x12b42058b829717 0x2aca5c6c4c10f42 0x202c1eb83db1716) (w 0x171c25c84bd1002 0x202440b8b8d102a 0xba559c181033a 0x36c042835f006a)))) (q (q (q (w 0x1d5c28e817112ca 0xe1c25383dd078a 0x160c40784f50ab2 0x20445458405068a) (w 0x200c5b985610af2 0x60425683c3101a 0x2abc38687470e02 0x6744048ab31032)) (q (w 0x168a017caa70b4a 0x14ac545857915da 0x130c35c872b16fa 0x12b4400880b1006) (w 0x2cca01ac8191012 0x204c3ab80350976 0xf6c1e983dd09da 0x129440b83c307ae))) (q (q (w 0x202440a840b095a 0x1ab447e8ab3005e 0x6740c086370e8e 0xecc1d48558805f) (w 0xbe274802e806b 0x2daa0c0c40b1695 0x2dcc2bc8a8b07da 0x25f437a8a991032)) (q (w 0x2abc49186d911fa 0x205c1e188030e8e 0x204c403819d1012 0xea62d2802f07b6) (w 0x13341d9c13f0f41 0x1bd454c8819080b 0x248c54088fd12fa 0x205c1d48747155e))))) (q (q (q (q (w 0xbc403819d1012 0x2a6632387088753 0x25f448383110c45 0x17444e54ab3955e) (w 0x202c2d3834f1566 0x201c0ce88171002 0x1d1c36c8a810752 0xea601783d307ae)) (q (w 0x2c241e583870941 0x11041f6813f0f42 0x2a042d3834f087a 0x248c36587470db2) (w 0x2a041d48819080a 0xbc0ce8809100e 0x10161ae844a8753 0xbe1d4802f0f85))) (q (q (w 0x188c1d4c94109e1 0x25064a984f08b4f 0x8c435749538632 0x2e2405a86d49567) (w 0x17cc0bf85af0b62 0x1ff428b851d007e 0x2b1c06b8347136e 0x1f04400844f0896)) (q (w 0x1df4231845d08ae 0x15b42ac417f88d6 0x18e435d863f0716 0x8fc0bb803f0c8a) (w 0x35c06a87fd136e 0x14641a3835308a6 0x16d42f985cb0a2e 0x202c0bf83ed0b5e)))) (q (q (q (w 0x119c22b87c11002 0x13d4235877d08c6 0x1c943868583101e 0x20443a38aaf0e02) (w 0x205c017871f102a 0x102c3f040d5833a 0x202438f845701aa 0xbc235877d033a)) (q (w 0x171c4f7402f902e 0xbe0178aa681ab 0x16f20bfc1950529 0xc0c0ea419d8b8a) (w 0x18a416c456d85be 0x1bcc27846d58b7e 0x17bc49b8ad28de7 0x2b4e1738b2893df))) (q (q (w 0x94a576c36508a5 0x2c2616f82db04d6 0xc72594c92f05bd 0xba43a04b4b8d46) (w 0x2dce2b085a296d7 0x10f25c5c34f0879 0x17dc3114b8f87da 0x2e4e1a784409723)) (q (w 0x15bc1558223062d 0x189431185d30ba2 0x2e5e1cf84a6972b 0x2e4a5ccc40f1515) (w 0x93c1464b93817e 0x676279819c9737 0xc625cec303163d 0x1cb2506c907141a)))))) (q (q (q (q (q (w 0xfb45c14b9f8c8e 0x130421e87a11707 0xd3c3a38a810db2 0x132c26383449743) (w 0x19ac33d81ca898f 0x19ee06d8aec8397 0x1df403f81430ead 0x4bc4a4813115c2)) (q (w 0xd7c2294949900e 0x2e9630c85589747 0x1b3c2538b89070e 0x1e844c38ba10206) (w 0x202c26084b909d2 0x1c9427a88091002 0xf5c557870d0e8e 0x40c5c24ba187a6))) (q (q (w 0x2d6e5ad8622970b 0x25f440c89b1151a 0x1e8431b86ad155e 0x2e845408457170a) (w 0x206440483dd0eae 0x20445c0880f005e 0x8c03f89b69363 0xf743ab812f0262)) (q (w 0x26c64d888149743 0x1d5c09f8b850f41 0x1d40984ba787ba 0x20245d389b09753) (w 0x2e9e2bc862a9363 0x16c41f685c51516 0xe1c5044bab8b6a 0x282625284a707da)))) (q (q (q (w 0x21411e8b4d0ff9 0x282408789650ffe 0x2abc392870d1756 0x160c40784f50e8e) (w 0xf6c1ee88130eae 0x2eae40883c31006 0xa54149826904a9 0x2ebe06c8195175b)) (q (w 0x1474229834f100d 0x36414a8171005a 0x2ec6118823d0ffa 0x26c44048bab1029) (w 0x1e845d88acc9363 0x43c4b281030ffe 0x2a045d0845701e6 0x1a643a387011032))) (q (q (w 0x2e4c0974965955e 0x4fc3d081031292 0x1b644b28acd89de 0x2e0440784f50e8e) (w 0x183a4b2c4ad1022 0x2e8614b8b9388ae 0x168a5d5c3191502 0x184c313829716ca)) (q (w 0xa5c18e46278c16 0x204c2a3862696cb 0x12b454083db08ae 0x2b3431b86ad005e) (w 0x2e0440787470db2 0x200c4d88965098a 0x189e4048815101a 0x2596239846f0689))))) (q (q (q (q (w 0x26c623d84790689 0x2c7a5d8c40f0941 0xba418c4bb384e2 0x2ede174831a976b) (w 0xd3c1e28ba51711 0xabc3064ba58346 0x15e45534bb98bce 0x179c17f862e9777)) (q (w 0x2efe12982d6977b 0x16ba5e0c5970c49 0x13d45e1c7470e4a 0x2f1e157860e978b) (w 0x15145e4c2b30c25 0x2f3632684929797 0xd2c02385690d61 0x145c2af855906a6))) (q (q (w 0x2a9c2a0880f09ea 0x1b9c380870d1536 0x1d1c55783f307fa 0x200440587eb1246) (w 0xe3c40a802f0f82 0x14ac31384b31022 0x2f3e2a08aa68ad3 0x158c409858315a1)) (q (w 0x182c19d85c50c3e 0xfdc39d8807149a 0x200c3f5865107da 0x205401783c3101a) (w 0x15a431384b31022 0xc2458f45699032 0x2f3c0174a4d860e 0x7241fe8644979f)))) (q (q (q (w 0x23c435d87ff0362 0x200440584b1095e 0x15642b0855f0f82 0x6c454987ea8363) (w 0xd3c1a9834b100e 0x203c27a8517068e 0x1c04392870d179e 0x248c3a38aaf0dce)) (q (w 0x189c408838f102a 0x1c2a549c52b0ad2 0xb0c11e87fd056a 0x184c2e282970b62) (w 0x158447887ff0c16 0x203c27a85590abe 0x1a8c392870d1702 0x20543288747155e))) (q (q (w 0x15a43138811071e 0x1ffa2b4ca93005e 0x16c411882c705be 0x3cc0dd860b0b8a) (w 0x1c9438684950abe 0x248c3a38aaf0dce 0x15a45c0880f09ea 0xe3c40a802f1526)) (q (w 0x2cea2b4c6271022 0x51455d470b87e6 0x2db440384770efa 0x2a4e174899091e3) (w 0x115c01784b311e1 0x23c640a86270ad2 0x1df259dc3f71715 0x201c5b6c4771592))))))))) (q (q (q (q (q (q (q (q (w 0x203c49186db1676 0x205431384571702 0x6c22b4c02f0ad2 0x13d41c783530696) (w 0xf5c00981b08697 0x15a41a583cb0a3a 0xe3c27a88f11032 0x1c04392870d1022)) (q (w 0x1d1c55786cb0dce 0x189c5c0880f1246 0x1d2c59d434b902a 0x189e57185bc8ad3) (w 0x2b7a478c5df178d 0x8ac2d14ae3898a 0x2be65dd8af89717 0x168a5ddc1f70c5d))) (q (q (w 0x93c47d4bc783d6 0xba437087ff092a 0x13c44e286ef05c2 0xad43be845f028a) (w 0x182c30985c5052e 0x23ee259802f0696 0xeca5e8c5610c59 0xedc25043b3949a)) (q (w 0x132456f4bd38776 0x102c5e9896497ab 0xdec5c08ad097af 0x2f6622583c31006) (w 0x25225edc24f05b1 0x2aec3738a9b01e6 0x10d4408838f1246 0x1bf45bd4bdd88ae)))) (q (q (q (w 0x2a5c35c80470082 0x2de454d83d707a6 0x1b2c36d86e70e1a 0x20441c78923155e) (w 0x2f744038ab507de 0x1f04400880b0966 0x1bf622b834b0b4a 0x11dc3be8b8d1591)) (q (w 0x1bf44048457005e 0x2e3c2dd4ab58696 0x2dee40784fd069e 0x2e362ef824d0b7d) (w 0x248c36d8acd1501 0x2b3425c89ca959b 0x2bdc1a783d707a6 0x248c36d83db1026))) (q (q (w 0x1bf44048ab5100e 0x1694400880b1032 0x1faa37ec4570696 0x13f42dd83ed15f2) (w 0x203440189651702 0xd2c37e802f0bb6 0x2e045bd49cb9022 0x248c36d89cb100e)) (q (w 0xbc2ed84571006 0x2f524e5c34b0dfa 0x2c0a55ac96517ae 0x13f41a785bb07da) (w 0x2ad44038b81101e 0x1bf42ed89cb1012 0xd2c406880308ae 0x1abc3fe46fd805e))))) (q (q (q (q (w 0xadc1d149cb850e 0x151c5b143a3963e 0xbc1e18803154e 0x2e0440384b30dfa) (w 0x6bc5ba4aa79032 0x204c1ee85a30eae 0x177c30f856107b6 0x2b3630586130b8a)) (q (w 0xd2c328873b154e 0x206425986fd005e 0x10400986b0954f 0xfbc1fc83d707a6) (w 0xe3c3f58a9b0796 0x248c37386cb0966 0x146c4088af7869e 0x1d1c4078701069e))) (q (q (w 0x2004405852b179e 0x182c0174af98f82 0x8c413e4b638dfa 0x203c27e8af70b86) (w 0x23ec14b87fd0b06 0x158c1f688130c26 0x187c408838f0fd6 0x1cec3248b630b8a)) (q (w 0x202c40186510e8e 0xbc1a587c11002 0x2a9c57c84b30dfa 0x102c5ec48fb9032) (w 0x170c11889ca954f 0x158c409858309fa 0x171414b861f1022 0x2fc553860b0c26)))) (q (q (q (w 0xbc401840b089e 0x23ec40488190dfa 0x272e328873b0696 0x191c17984ef0631) (w 0x1df415a87fd02ee 0x117c1d281db0d76 0xd1458f845b08b2 0xfb42048269087a)) (q (w 0x183c2dd85bd052e 0x2004405880d1006 0x206437e802f0f82 0xd3c1a588fb1012) (w 0x168403580a4954f 0xf2c1ee80750eae 0x187c1a28b1f0aa6 0x2a9c2e285dd0bbe))) (q (q (w 0x13f41a785170a36 0x15042a48547101e 0x14ac40883db1026 0xd2c017880d1006) (w 0x194439d86a31032 0x1c0449186db0d96 0x2b344e588070e8e 0xbc1a586510e76)) (q (w 0x100a035c8190dfa 0x13a419886d116d2 0x201c1ed881307ae 0x12b425c84bd0302) (w 0x202c491806b0db6 0x202440c85a51002 0x1ae1a586fd11f6 0x2b7c316830509a9)))))) (q (q (q (q (q (w 0x15ec31645a18bb6 0x272e1388b9c91f7 0x204427e86eb0fd5 0xf6c40985411006) (w 0xd2c37e85db0c16 0x2b7a553c02f00d6 0x102426283450af2 0x2b345538808959b)) (q (w 0x15042a384fd0b76 0x203440183db1026 0x1bf403585db0c16 0x2eca553c02f0696) (w 0x12b456f862f03ee 0x176c0da860f154e 0xbc1a586fd00d6 0x1ae20685ba805f))) (q (q (w 0x2b521a5c0ab0c85 0x23409846fd849e 0x124a57bc0f3154f 0x1b6c373843f16a2) (w 0x2c7e1fb8af99246 0x2ccc4a44b63900e 0x11dc3be8a810272 0x4ca599c457086a)) (q (w 0x1d5c554808d15c2 0x2aec4a4c1431292 0x115c21a84770efa 0x115c017880516c6) (w 0x1d5c0818aa69553 0x2da609c81430f42 0x156c2e6804b1469 0xf8458a804b8c3e)))) (q (q (q (w 0x204c27a856307ca 0x1c342c48585101e 0x2aa43288aaf0e76 0xbc40288011016) (w 0x2aa640c8811102a 0x2db24a4c4351291 0x115c40a8b6308ae 0x2db61cc8bb096c7)) (q (w 0x11ec23c84c5068a 0x20145b48a8096eb 0x2dd43be8457005e 0x200c5b188091666) (w 0x2aa40178805101a 0x173c0cf890e9553 0xf941d381df0b9a 0x14642ad861f0b36))) (q (q (w 0x1cf427a8563162a 0x1614408880f1026 0x1cec380870d0b12 0x19443a38aaf0e3a) (w 0x20143e088011016 0x20642958815005e 0x161459688108b9b 0x2014328873b0c3e)) (q (w 0x182c2e28819005e 0x179452945cd8b9a 0x166418e4b2d8676 0x1f0c23689490b33) (w 0xa5c1f9866f0dbe 0xe942e286130b5e 0xd14529852b0a5e 0x2b141a3835b0a2e))))) (q (q (q (q (w 0x203c40984f5165a 0x1c942c485851022 0x19443a386a30e02 0x2004405880d1006) (w 0x121c2f8802f100a 0x17362e68435102a 0x26da599c4270689 0x1732041c0890106)) (q (w 0x15040cc40899552 0xd5428b45cd8a92 0x2c430586390a56 0x13d42d785b50b8a) (w 0x16d412e85d896c7 0x2d8c4c34b698b5e 0x1624408880f071a 0x1c9424884930092))) (q (q (w 0x116c22c86e70e02 0x202c58f89230e8e 0xbc40287c11002 0x224403881507ee) (w 0xbc58840899552 0x2c461118646871b 0x2db258fcb550689 0x158c0254b55867e)) (q (w 0xbc400880b162a 0x2abc38686510e76 0x2b82025c8131022 0x114c04183d1073a) (w 0xbc4028517068e 0x2b863a38701100e 0xfb42258a190941 0x15642e283870b5e)))) (q (q (q (w 0x2b8429585930c16 0xfa43ab804b1032 0x161440983e107ca 0x1d1c55787250e1a) (w 0x200c403881109ea 0x20240178805101a 0x2d5c1a24ae1902a 0xecc18d4b57898a)) (q (w 0x1a8c316859705c2 0xe9c0254b638ac2 0x203c27a8b1507ca 0x2a82025c8131022) (w 0xbc40283d1011a 0x19445b14aa1868e 0x1ff40bb8720962b 0x16bc2d88231051a))) (q (q (w 0x152c58a85c50c0a 0x15641a285650ace 0x5c455083870732 0x14ac28b8519069a) (w 0x2014405880d1006 0x1c9438084f5005e 0x2054557870d0e8e 0x194435185988e43)) (q (w 0x145c3d0813f052e 0x10d45d88aa1099a 0x2b3a550c7470e02 0x18e454081c90766) (w 0x1f044008355086e 0x6cc4c38ae90376 0xd141c2856506da 0xe641e685590abe))))))) (q (q (q (q (q (q (w 0xfec1188aa1070e 0x17142d785b107e2 0x2cb4390860b0c26 0x1614409804b1032) (w 0x2004405880d1006 0x1d1c392870109ea 0x2b844088aaf0e1a 0xbc4028809101e)) (q (w 0x2aa4044838d102a 0x2262e286148097 0x10fc21e801906b1 0xf3639984f086b3) (w 0x19bc00d86bf06ad 0xf941f085c90a32 0x204c3818af50a5a 0x203c01788011016))) (q (q (w 0x20142c287470e02 0x205c40784f5005e 0xd1c5364615886a 0x205440784f50e06) (w 0x1614235877d08ae 0x205c01788050c2a 0x7742ad4615902a 0x6840ad85670b36)) (q (w 0x172c30085190d72 0x14b41f283e10b92 0x2004405881315ea 0x1cc438e84f50f82) (w 0x1c343a387010ca2 0x1614381c80f155e 0xbc40286150e3e 0x185640a8811102e)))) (q (q (q (w 0x1852390c66f0d7d 0x1352025c04b071a 0x87c58846158676 0x14d40bb85188e67) (w 0x2aa612c82449543 0x1752567c3470a2d 0x2022570c6b90e56 0x16ec2058ae995f6)) (q (w 0x1cec373861f0b8a 0x162427e86511246 0x10d44a4877d08ee 0x158c01788051006) (w 0x2d3a57dc8131022 0x16ec1f6843f0106 0x1cec36d861f0b8a 0x162427e86511246))) (q (q (w 0xfa43ab8afb100e 0x20442b1890909e2 0xbc40288031032 0x2bee40b88130096) (w 0x18b404181f90141 0x294c1d183b30706 0x11dc307860b036a 0xfa43be85890eae)) (q (w 0x203448484f11292 0x176c409802f100a 0xe8e025881715f6 0x2b7a1d9c3b51481) (w 0x176c1cc8499162e 0xf441a38b029293 0x20c57c88091292 0xe3427e85bb07da))))) (q (q (q (q (w 0xe8c40383e90eae 0x200c40b8afb0bb6 0x204c025802f100a 0x171436d8b868747) (w 0x2345a78af51246 0x201c27e83e90eae 0x200c1d1838d0f86 0x204c025802f100a)) (q (w 0x1f0e5cf85d48747 0x2bd6133841d15c1 0xf94312861f07c2 0x101c2ee85ba95f3) (w 0x189457a861e95f7 0x194439d8af895eb 0x202c40c88110ac6 0x204c02585a51002))) (q (q (w 0x12444044af98746 0x20c1e883871292 0x248c37383e90eae 0xfb4409802f100a) (w 0x294c27e837b0b76 0x2be42ed860b071a 0x12c4068803102e 0x2ba24a4c3a308ae)) (q (w 0x67c28d834711ce 0x78c2e986b902b6 0x1c042cd861f07c2 0x1cf438e873b0dce) (w 0x158c32889230e8e 0x200440588191022 0x118c22e84670f82 0x17c438f846b0efa)))) (q (q (q (w 0xe34407852d08ae 0x2524409804b0746 0xf4422481348c3f 0x124404180f3070e) (w 0x1d5c3f083ed0926 0x248c373881307d2 0x17c438f846b0efa 0x20e017880508ae)) (q (w 0x200c4738a190301 0x20c404473d901a 0x17c438f861f0e7a 0x20141d184571292) (w 0x11f2025c04b005e 0x4c2041c339067e 0x33c14743a380ba 0x20142c2804a88fb))) (q (q (w 0xd1c220404b805e 0x1cf648b86008c3f 0x182a3abcb850ead 0x1ae439547c18a86) (w 0x252611885bc922f 0x1e8440983e90ead 0x12cc40484ad0982 0x20142c288190096)) (q (w 0x108c2084757805e 0x146400d85168f43 0x12242ac81b10b26 0x185c27a870316d2) (w 0x1c3449186e7101e 0x1d1c3808aaf0e46 0x204c1f286b90e56 0x12c425788011016)))))) (q (q (q (q (q (w 0x16143ab88110096 0x20144048815071a 0x13a402541b1805e 0x23aa0d8c1b11033) (w 0x1b9c18d849715ee 0x201432889230d46 0xb8418d48eb805e 0x1c9e36d87269433)) (q (w 0x2d72574c5c50b65 0x184a57bc33f0af2 0x18c257cc5450572 0x15642b085971432) (w 0x12b41f684a1070e 0x245c5b44a1989ea 0x28642d784211607 0x1c8c01a870307ca))) (q (q (w 0x194455786a30e1a 0x1614408881309ea 0x185c02588011016 0xbc40281b10eae) (w 0x13a440a838d101e 0xacc30641b18096 0x176c58247038a8a 0x1234165480b8b8a)) (q (w 0x8c455788eb0d32 0x16f417087ff07da 0x12b43178a770b76 0x13f402587570362) (w 0x202a409c8131006 0x204c0d887571032 0xbc40285890b0a 0x166430048139012)))) (q (q (q (w 0x1d1c32888fd0d46 0x26dc06d84548b33 0x13f45bf848506b6 0x26941cc89010b12) (w 0x6042058ab50942 0x12c256880d1006 0x201440987570362 0x7dc1854181805e)) (q (w 0x18bc52682b71396 0x2b7c0da860f0efa 0x115c38f845f0bb6 0x2afc3ff471f900e) (w 0x15fc4ad80f305a6 0x16f417081f70462 0xbc402862b0c5e 0x1c7c27e85851016))) (q (q (w 0x6c44098181071a 0xbc40288030eae 0x12c276804b095a 0x12e1fb843e805f) (w 0x10f20c0c90114d9 0x24bc16c41b187ee 0x13f632889c8871b 0x112a326c64d0599)) (q (w 0xa3238fc40b06b6 0x1a3435d47578462 0x179c307468d8486 0x200e32782cc8fff) (w 0xa32405c42d0bd9 0x33c099480d84aa 0x174c2e8856e9027 0x20661f086ba8ba3))))) (q (q (q (q (w 0x54a475c0f50925 0x36c09a49a58052 0x272e1ee88209393 0x73250cc36308a5) (w 0x1e8a33cc63f0cf2 0x12cc25a8835060a 0x29b61f48758949b 0x208253bc4b31525)) (q (w 0x107c3394a9387b6 0x45c0d281e50762 0xf6c41741e58232 0x107e2608ac28763) (w 0x19ce17c84c11321 0x22c561c3dd0eb1 0x20ca4a8c7fd12a2 0x289449a4b05855a))) (q (q (w 0x2c56549882e9623 0x20ba58bc0ff12dd 0x2c41224a6d94da 0x11ac1568952848b) (w 0xa9c179831892a7 0xc64131862296bb 0x86431f4b6385e6 0xebc2bb4b6d842e)) (q (w 0x2b4e25a8ad296eb 0x2dee17182a50631 0x2e0610b821902b5 0x25ba5c2c10f0955) (w 0x191a5c3c8290012 0x145c34b8f8556 0x10b421185ba970f 0x2e7e211840c973b)))) (q (q (q (w 0x4c25d9c26b0c5d 0x25542484bcf8202 0x42c4b7495589e2 0x120419d848297ab) (w 0x120e48b8b7c8903 0x23fa48bc829170d 0x7247fc21d0a5a 0x7605481b70706)) (q (w 0x2e1e12685df0b79 0x2f5e099802708a5 0x2f6616b810b03a9 0x48409181f500e1) (w 0x48607a89be80e3 0x94a4dfc4c50949 0x19ac3614bdd84de 0x26964d284528d87))) (q (q (w 0x81a5efc023125d 0xa743544be18d0a 0x2f8e04a8a228d53 0xc3249ec93d0635) (w 0xb7a5f2c1f304d6 0xa744b44be78512 0x2fa64b5831c92d3 0x291c5f5c7a108a5)) (q (w 0x9bc128436386c6 0x1882523c5c30b76 0x25ac18c4bed8ad6 0x288a4b5c2e7053a) (w 0x4c406d8a23821a 0x280e50189f70266 0x2f8e501808f17c5 0x113c5f7c37906d1)))))))) (q (q (q (q (q (q (q (w 0x102c2e14bf188aa 0x16ec13785c297e7 0x77c4ea4bf58816 0x2fd412885c297ef) (w 0x16345f14bf98816 0x288e51189f697c7 0x1f725f4c29d17d1 0x16244fb4bfb81b6)) (q (w 0x257e4af813293ef 0x24ac14e878b01a2 0x20fc4b587ae97fb 0x2fec4cc878b01fe) (w 0x4cc09880bf01a2 0x5143c5495d92ba 0x36c068895d12d7 0x24ac0bd8bfd12be))) (q (q (w 0x27dc4e18be31012 0x24ac06e895e92bb 0x257e0e282049257 0x24ae495895d1049) (w 0x24aa4aec0db0265 0x25c5a6492b89ba 0x8f414a89f29387 0x1a8c34b82cb0462)) (q (w 0x1a444fc49f393e2 0xb9c33f4691847a 0x40c3e586fb038a 0x1aa43e349f7821e) (w 0x4bc06880dd0ef6 0x1cbc369814713ee 0x24ac04c800d12c6 0x25c046809100ea)))) (q (q (q (w 0x2f8c046858914de 0xb7c41d46a989c2 0x25a44f88231047a 0x15c0a28a6f147a) (w 0x1f1c3c3807f00b2 0x8c06e80d10faa 0x21ec5f1812f017e 0x24ac26f84e10d52)) (q (w 0xc6c20589f28f8f 0x4fc1738a6f08aa 0x1eac0428025004e 0x40c0948a231076) (w 0x21ec3e380f3021e 0x137c4958be30d52 0x1aa609984e189c2 0x26540e282e713d5))) (q (q (w 0x4c444b80f3021e 0x2f8c40384e11256 0x27ea3e3c13909be 0x18ec3d6496389be) (w 0x3343c489630f8e 0x1f1e26f84e11256 0x208a4b1c10d0261 0x258c4a780d90f8e)) (q (w 0x1aa427084df1256 0x71434886ec8f8f 0x43c0bd87cb17f2 0x4c439786d301e6) (w 0x26dc4b781590b12 0x36c06e80bf12c6 0x25a61ae83448d23 0x1aa43e386911405))))) (q (q (q (q (w 0x1386270892b17c6 0x5940d58255051d 0x2752348cbad0332 0x1352354c17d02ea) (w 0x1f1e317862d0776 0x16ba495c5bd05a6 0x127c1e8499589ea 0x27c64dd88c2936f)) (q (w 0xd5e190872106ad 0x16ca390c21d17d1 0x1a1410249f38e46 0x27e611e827c93ef) (w 0x27524fdc21d160d 0x114a4eac3270a06 0x2fba501c37f06f6 0x288e22a844f004e))) (q (q (w 0x2eb2583c36f0a35 0x2eda5a6c691004a 0x13342534be38436 0x3644a74bef8206) (w 0x15b62b682d897fb 0x2bcc2078425094d 0x300600180e097ff 0x1572601cbfd0269)) (q (w 0x5c43ab4c059452 0x1a1432782050592 0xa3406c892e8eaf 0x10942074c078526) (w 0xd1420489be9813 0x8cc17582c88813 0x29260b88a4885d7 0xe8a605c4f5114d)))) (q (q (q (w 0x3fc09843a38122 0x303e27a85b0981b 0x82a608c5db1545 0x5ec4b946838d06) (w 0x237c55887b892e7 0x30561ed88809827 0x232a60bc101025d 0x13042784c1987b6)) (q (w 0x307606882ba9837 0x226460fc3db10f5 0x308e08782da9843 0xba4515ca2b0c6d) (w 0x2400286ec984b 0x143e54c27917e 0xb7a614c8430012 0x2540994c2b821e))) (q (q (w 0x22ea617c0cd185b 0x2a72618c88107b6 0xf743ad4c3387ee 0xb6a61bc83b186b) (w 0x10942084c398216 0x2c2c49b4c3b8936 0x9409949378b7a 0x30fe067812e987b)) (q (w 0xb5a1e6c3cd0bfd 0xc0c5df4c4184e2 0x3116212840c9887 0x18aa516ca2d0bd5) (w 0x1d3424d8bbb9776 0x31261ee8886988f 0x3102625c0950269 0x6ac1094c4184d2)))))) (q (q (q (q (q (w 0x28b42f44c4d835e 0x281e1ee8a068bd3 0x28b625984b50f7d 0x313e42483e90eb5) (w 0xb540aa8c3d0529 0x30f6067899d00b6 0x16f2628c0dd0265 0xf6c3d54c538e72)) (q (w 0x315e1ed88a898ab 0x11ac3bb4c5990fa 0x11ac3c54c5b8f7a 0x181c2dd4c5d915a) (w 0x16345f84c5f889e 0x12d43d24c618b16 0x191c37f84f898c7 0x22c047800c98cb))) (q (q (w 0xf6c3b74c67812a 0x12ac53d839e98d3 0x31b606d8c4a98d7 0x74c0878a2f02aa) (w 0x31c606e899698df 0x4ba639c1910529 0x2144cb4c758216 0x4d263bc0dd00fe)) (q (w 0x1db263cc0db004e 0xf743b24c7b87ba 0x1dca63fc87d18fb 0x22ba640c88b07ba) (w 0x28b651687af0982 0x1dc2641c3dd10f9 0x171c46a4c8587d2 0x1dd42e38770990f)))) (q (q (q (w 0x4c402b82da9913 0x160c39b4c8b8216 0x4c45ef82d8991b 0x323e2ed862c97bf) (w 0x2f7a648c4f51055 0xe2454b4bdf9916 0xeec2bf43898722 0x322e17f82d68723)) (q (w 0x1d8a595c5c51655 0x31a43b04c9387ba 0xe443174a07940e 0x21c10943918c5a) (w 0x6261148189010f 0x1834307837f15c9 0xcec57286128453 0x2b9611485ed085a))) (q (q (w 0x166a634c34f0345 0x325e10e8c958a5a 0x168a64cc03901d5 0x160c2a74c9b8a8e) (w 0x1c942da4c9d8b46 0x32862708ac8993f 0x2a020d1c4370345 0xe3c24a4437827e)) (q (w 0x329608484a49947 0x18ba53bc4e114ed 0x1041664ca7860e 0x7144818697040e) (w 0x32ae0e2855a9953 0x2c9a343c6870c7d 0x1d22656c145053a 0x1c6a489c4f51226))))) (q (q (q (q (w 0x301a657c77b08c2 0x11744f84cb182a6 0x117422f87989967 0x32de2358788996b) (w 0x32e613785b704a9 0x227265dc10d02a5 0x21ea65bccb5196e 0xa3265ec78708be)) (q (w 0x265c4a74cbf84de 0x112c1bd8ad09983 0x331622f87929987 0x16d2663c45f0f2d) (w 0x1c9e1fb804b0e4e 0x374498810b1981 0x115c3098cb69993 0xb6c0e9892e9997))) (q (q (w 0x12945164ccd85b2 0x3344b74ccf895a 0xce419f847e99a3 0x13fe19784fe99a7) (w 0x2e7a39cc32f0e71 0x143c2c04cd5888a 0x2ff606e8bfc8b03 0x33421d9c32b0765)) (q (w 0x138c0254cd1819e 0x335e0668b488097 0x2cea639c0df18e5 0x24c46014b3b89ca) (w 0x27560a889d49807 0x2a2a26cc00709b1 0x26e45774a8b92ce 0x1006192840095df)))) (q (q (q (w 0x2b82596c3431659 0xcb45664ae18a12 0x15a62728568959b 0x19ca114c9bb0451) (w 0x13943724673827e 0x2de62738b788dcb 0x17422b7c5070add 0x52c35445d18a0e)) (q (w 0x1fbe28287ee8d53 0x1f425ccc9671731 0x138c0d847d182de 0x2b4e26e8ad28363) (w 0x254a3f5c4e50fd5 0xb9c3a04953828a 0x15fe0f8857e99b3 0x127602e849d0741))) (q (q (w 0x17be58585ef0b79 0x2eb25b0c02316c1 0xbe44e24cdb8322 0x337e25684a499bb) (w 0x1462670c1e9121d 0xc0894ce389ea 0x13c2673c13519cb 0xf743ba4ce98dea)) (q (w 0x1eaa676c88d19d7 0x146a677c75107ba 0xf743b54cf1869e 0x22341a788d099e7) (w 0x33de1b4845299eb 0x8a267cc0230525 0x9bc12a4cfb8326 0x33ec1494cfd851e))))))) (q (q (q (q (q (q (w 0x33fe4868c0699f7 0x1bda680c3dd1115 0x340e0998b01012a 0x3416468852d11c9) (w 0x2af2683c08b0265 0x10260058409098a 0x183229eca990a79 0xd3454b4abd8a82)) (q (w 0x54a685c3551a13 0x2382686cc070322 0x235a687c8cd0a5a 0x18ba688c8c90a5a) (w 0x2438d4d138616 0x267268ac8c3000a 0x345e003894f17fa 0x346644d85c7113d))) (q (q (w 0xf268dc38f0abd 0x35c147403d8706 0x347612789368707 0x16ba68fc57b0c61) (w 0x17a447d4d2187ee 0x14ac2d14d238af6 0x22fc2e388c69a4b 0xa1416b4d279186)) (q (w 0x240ac42858426 0x1f42694c50b000a 0x109c2f64d2b8492 0x237c2e388da9a5b) (w 0x1a7e336869e9a5f 0x17f2698c5c71065 0x102c2dd4d338a5a 0x34de2058ac69a6b)))) (q (q (q (w 0x34aa69cc109094d 0x34ee16f82db0602 0xb5a2e8c3e50ba1 0xa41474d3d849e) (w 0xa3a69fc24f1736 0x3506014818b1a56 0x18b26a1c7330d75 0x30ec31745e98bd2)) (q (w 0xde45204c3b8e9a 0x29062278455133a 0x12a1eac3d50d75 0x126c2064d4588c2) (w 0x33e60128cf89a8f 0x17b612782490bd9 0x1a7266fc3ed19bd 0x2cac3114ab7956e))) (q (q (w 0x1944373873b0926 0x11745404b2b9246 0x183440586129a93 0x352e11e827e9017) (w 0x353615782b31a51 0x2a8a6a7c2ff05b1 0x17c51e4adb95b6 0xaec3074d5180b6)) (q (w 0x355606d877a9aa7 0x1dea6abc0d90ef5 0x1e3c002878f0012 0x356e00281549ab3) (w 0x1f5204ec09d0231 0x4664408009000a 0x3576441817b1041 0x14fa6afc5db0c19))))) (q (q (q (q (w 0x7144164b439686 0x11ac5404d619036 0x359627087811ac7 0x358e2708d630f2d) (w 0x359e37d84b50fb9 0x35a637d813d0019 0x1d3a6b5c009000a 0x326b6c13d0272)) (q (w 0x143694d6f8012 0x18da6b8c8b30012 0x5ec46749f793ee 0x29042524d739066) (w 0x239a520c40b14f6 0x330a6bac37b06fe 0x16fc290892f073a 0x10bc4948d3711ce))) (q (q (w 0x28f46ba83450766 0x102c2528a7b145e 0x8140218bf68767 0x17145324bf78412) (w 0x1c042fe89330a32 0x1d12532c8fd0c92 0x8c0974d77849a 0x35ee10e831a9af3)) (q (w 0x2ac6bec23b0505 0x1eb4266862e9aff 0x2e4a6c0c89f111e 0x14343054b938b8a) (w 0x5ec4644d838a22 0x3616104892d105a 0x2c9a117c1af045d 0xcdc5774b27853e)))) (q (q (q (w 0x4626c3c32f065a 0x292a6c4c2b70572 0x193424a4a4b82d2 0x362e356873e8c9b) (w 0x1cfa6c6c4b90d71 0x13ac3114d8f855a 0x2c6e1798b1a9b23 0x4ba6c9c0ff129d)) (q (w 0x36560808bdf97be 0x18826cbc7330e59 0x12e435d4d998b2e 0x10745704d9b897a) (w 0x98c6cb85d49b3b 0x25262e289489b2f 0xa4a6c6c4bd1b19 0x2032069c19501a6))) (q (q (w 0x174c6324d9f8b4a 0xf946cd4c658b8e 0x81c00981849b43 0x5c0c14185840a) (w 0xb941718b8e802f 0x60e10e831b123e 0x28d25c7c101154d 0x12cc25e84b907b6)) (q (w 0x1a944be8a3b07ca 0x2cc2004a358636 0x18fc33a81849b47 0x61421089049b4b) (w 0x1a1423186751502 0xb9431b86bb0c7e 0xa9c18d81c50306 0x4c20c1c91f0556)))))) (q (q (q (q (q (w 0x1ccc40c41858116 0x369e50d855a9033 0x194439d8b911501 0x36a607f8a629723) (w 0x27463288b9113a1 0x1d222b9c66b0ae5 0x18da335c5631b4e 0x3cc4bf48039006)) (q (w 0x2e46270865092ff 0x36b63108dab8e76 0x36be2e18b0b0819 0x84a6d8c5871131) (w 0xf7443d4db382e2 0xc1c18486889b6b 0x307e2c68c1e9b6f 0x23aa6dcccb7120d))) (q (q (w 0x106c2ec4dbb896a 0x19d633a863e9b7b 0x1a8a6dfc4e10c6d 0x370e18c8dc19722) (w 0x2b026dcc4e11b71 0x25d46e14dc581f2 0x37262708abe9b8f 0x2afa6e5c5db0c5d)) (q (w 0x307c44c4dcd847a 0x22626e8c5871b9f 0x375644a8dd38b06 0x27926ebc21d16d5) (w 0x335c6c949e58ac2 0x1e243b18aa71b27 0x4fc0a281470f5a 0x14740e284fa9bb3)))) (q (q (q (w 0x32c00880190416 0x8ec5b686710cb2 0x9f414089f90466 0x160c44a4ddb82f6) (w 0x1ec2c2887a9bbb 0x2db402088990c72 0xb34105821d0476 0x7141028c2505d6)) (q (w 0x1f5c4488855112e 0x193c342817b05d2 0x2eaa6efc8950c6e 0x14fa5d5c6370d5a) (w 0x378628c851d06e2 0x1a5411d8d7f157d 0x8746ea4d7f8c6e 0x374a6eac89f16d6))) (q (q (w 0x37546ec887b07b6 0x375644f8ddf0a26 0x37526e9c21d1ba5 0x201c411883d09c2) (w 0x742d14dd59ba2 0xa840b9827c9bb3 0x377e0e288968543 0x676655819d0c41)) (q (w 0x82a6f1c5630b35 0x16246104de592c2 0x37a625986229bcf 0xc5a515c1c51455) (w 0x1a543808d8f1bb6 0x18dc3a386ad0d0a 0x1f5c448889d12ea 0x376a6f5c82309c2))))) (q (q (q (q (w 0x28aa6f6c3170e7e 0x13cc4cf88970462 0x176c306852b0a32 0x208c3a3870102f6) (w 0x37c651588969bdf 0xa5c6f7889b047a 0x1a1434a87011bda 0x224431b87470d5a)) (q (w 0x37ac41184e10fae 0x37546e88807107a 0x446ef820a9bd7 0x8cc0ad865b0196) (w 0x24cc1408219042e 0x1a1434a8d8f062e 0x224431b8d7f0d5a 0x201c411883d0fae))) (q (q (w 0x225a6bfc4e11ba2 0x12433884f90abe 0xb341198a5d16da 0xc5c10b81ff0592) (w 0x18dc34c870d0d5a 0x224442a85a5155e 0x5e4270883d0fae 0x3744403882302e6)) (q (w 0x37b60ff83169bbf 0x18dc34c86ad0592 0x377c44d823d155e 0x201c411883d1afe) (w 0x22744ba84e11ba2 0x374c1024d7f9bd6 0x1a1444b81c51ba7 0x37c26f7c8950c6e)))) (q (q (q (w 0x37bc4118ddf04f2 0x20f46e8880709c2 0x16c46de85b49bbf 0x19c439684f71b7b) (w 0xa646f7c63f0c8e 0x37b413e4df18536 0x1a5416481bd1be2 0x18dc34c87230d5a)) (q (w 0x226c11e8a2b155e 0x20f43eb88911bbe 0x185c6e888071046 0x35fc2f884e11baa) (w 0x10842eb4d7f9bd6 0x376c23589dd1592 0x81410c86470e5a 0x1c0449989f90586))) (q (q (w 0x1d1c342869511fa 0xb8c172817b0c6e 0x24cc1618dd29bb7 0x15dc10e892c9ba7) (w 0x157c2ad83ab008a 0x21541618a5d112e 0xb9444886470e32 0xd2a6efc2e30fae)) (q (w 0x7142af8ac10092 0x13e46ef86af112e 0x5cc0ad863f0ce2 0x1a1434a8dd302f2) (w 0x169455786370e1a 0x376c44a82e305ca 0x13846bf889d12ea 0x37444038dd50c2e)))))))))) (w 0x22443eb883d1046 0x34b90aa 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(2,1026919682631073927),(4,1026919682631073931),(6,79174099320848),(11,10847144907794660253719),(14,1049435480402305164),(23,11677712430),(26,1630361895557636173),(30,1049431082355728518),(37,12618090910408166268950),(53,9003105606939157643476),(56,66498447057536491931697290),(65,136354006221005),(67,6494042137350181625991),(68,1121523865061097589),(76,13892706350),(78,703177749821777115434740563985),(105,1040432681274515591),(106,114852565094406983399596124),(140,927840490828922958),(144,94905289007702009469853725),(164,9262120995),(169,106663836205190),(170,106664104640646),(171,102266998014131),(172,15234842758),(173,14905419600110310195234),(174,106663970422918),(175,106664238858374),(176,106664775729286),(183,107214464712872),(191,1040432131183132807),(192,8412683683694915371161),(193,18883483704888716559820497047745214599461562624610296893030432),(194,11745312913),(196,788223404620783751),(203,819750800968704134),(204,1035923583082487942),(205,1035927981531652230),(206,63145672633752686771464434882573721647),(209,490066093753129244513101901416082075967560),(216,12618090910408166268998),(218,136905573990569),(229,2150183021712667094620374800023562),(230,10994736881380184383498),(234,95669055742090),(235,102266125508746),(236,102266259726474),(242,25942769225122153478127861994331950864809295323162),(276,9187577558973266985127),(279,1080965627274182828),(289,11289668611578937106450),(290,282280554095039643588122443803),(291,11289920815357093109778),(296,102266796671155),(297,133053122248883),(298,133053390684339),(322,465521978879489530049099808910),(336,11437526291494759424041),(373,11585118260682304167978),(408,14794739153262386675778),(421,9150679552929616543830),(427,247614002861602096447494873094),(428,6937391252185562137352696987500616),(433,8929206034605582499975),(435,977398780709625990),(436,1035941177416278150),(437,1035945575462789254),(448,1103501219409182857),(449,968375087236792473),(452,2028466291749516073564784185065478),(454,7158183480143924772998),(456,1139544862250991788),(459,12175256455500821782538),(463,113263389532298),(464,119860459298954),(465,13893197963),(468,1715923141249400864),(472,131953609793590),(473,8966167083895043580058),(486,36574286111356581564579872),(490,123314603015258981706301506),(511,12470404365078758055954),(512,282280555275775397087943393298),(513,6937420966373282454330931436748870),(514,1040450275608510665),(516,76473524235186243129000075),(518,119861130461395),(519,133055269994707),(520,133055538430163),(521,133055538446547),(527,4612109405174630711325),(539,51683221241885),(574,101167352135833),(576,136354006220952),(577,511805285337479959051515661745160391819330),(590,121509726740635),(609,2515266406971510306941989988876316),(610,9335079443522806939842),(611,8412710713539151020189),(619,138553297944732),(620,8412683683694915035271),(621,1135028616293875868),(624,95),(635,194620672491619),(636,194621209362531),(637,194621209395299),(638,4464621029226762141752),(639,1982691),(669,931039717331005828323848421448),(670,2434149150677748454006948261855266),(671,13282196226605859799080),(678,1080992019110232232),(679,1117020816129196200),(680,1117024664621220008),(692,4243215057748501389391),(694,9334894772295564476554),(695,2535581007851665260734022372622370),(696,1261591),(697,2271899778577775211286597128749090),(698,2515288693821595256373964144181282),(699,13429788193594314162220),(702,76472675581359017757655214),(703,131957301805227),(704,138554371711148),(716,4464621024278556901408),(720,626472924476854018960980017339),(723,37783211930971210739318816),(742,9187564044322335940742),(744,309521584144435491191057088546),(746,13724918087124272185396),(747,13724936101522781667380),(748,13724936103172250435636),(756,9335169527061367193780),(757,1117027414004367540),(758,9298262511619103187123),(759,9298276039463032750258),(778,995415378108162204),(783,12618469214426132832278),(787,75264598406563314047271062),(795,3539038),(796,14351864145614343323654),(797,14698127502),(798,14499438098204019736582),(799,14315123789751604543522),(800,2312442300355490579888528234397714),(801,14942159955973048975366),(802,15089733908562725388294),(803,15089887040847405711394),(804,3449143),(805,3481969),(806,232760536037143348928926007322),(807,3547451),(808,3383390),(809,3186959),(811,3318031),(812,3186967),(813,3318039),(815,3186971),(817,3318043),(819,3514653),(820,14499591230488700059682),(821,4612194984015730294826),(822,14794739135668052885538),(823,14499591248083033849922),(824,3187043),(825,563001636373790749),(826,10884029392041627942946),(827,122105972343534686665277474),(828,2150183023526277184971203076702218),(829,127008090284167),(831,2213825487468602064910),(833,423364206314962958),(834,3547439),(835,11326751249810657181730),(836,963869287847886934),(838,16617053857906804222975521130776256530),(839,3383607),(840,73148498426729119146492038),(841,3121473),(842,3547447),(843,3383611),(844,3416379),(846,14020088512500852293692),(847,11695686131284848214050),(848,9262121027),(852,2089335797133173826439968242941962),(854,3547457),(855,423369154989801494),(856,2028448957264014187361744988487686),(857,3187015),(858,14647165200672710262850),(859,3318091),(860,14942313105852063088706),(861,15052993570294320398402),(862,3318099),(864,3187019),(865,12212194965348715659298),(866,9262121061),(868,3481935),(869,3514703),(871,3187027),(873,126453099315302),(874,76473524203656097062863002),(875,3383639),(876,3449175),(877,3514711),(880,3383643),(881,3416411),(882,32342381650910976496230442),(883,3514715),(885,134156727894099),(886,133050169081970),(889,28413151358217949630693398),(890,3514721),(891,131950657454192),(893,85771169087516),(894,73450729886136926427529384),(896,3449191),(897,1121530463137489065),(901,2332724719933924086383570313297926),(902,3416427),(903,134702725243050),(909,136348703965304),(911,8966104026902922125513),(912,34154183757651457591156758),(913,3416435),(914,3449203),(915,284755831186615783449415794710),(919,9262121066),(921,15089945614031377539106),(922,14429905050),(923,1884387),(924,1859759),(926,544992735825428536),(927,175925887434777),(928,51681073430560),(929,3383659),(930,1139544311555596466),(931,3440734),(932,3473502),(933,2809950),(934,136355885244595),(938,136355885326525),(939,1072111691360620170398830813226),(943,102266997989527),(957,83572145831960),(975,37783396497502685851615326),(976,133055538471123),(992,1121530463137759433),(993,2434178864865468816020628893401122),(995,9335151499467107565724),(997,102263843504186),(999,8486475169637231820950),(1000,1026919683100868776),(1002,113258959781966),(1004,963873134997454934),(1006,119856029548634),(1008,118761685926041),(1009,7822338331541016494214),(1011,1441184320109936669),(1013,481935743771099215),(1015,2454431560583041301546289728946210),(1017,117659959247000),(1019,133597307232307),(1021,1135006073687965820),(1023,1139547609419415733),(1025,423371354281426970),(1029,9298280542513306992820),(1030,8929061902373466046630),(1033,12282175630),(1036,279804675123363607700318855202),(1139,1094495120471548102),(1140,13429788191944845393964),(1141,104575551798932480008347677),(1142,136355549659256),(1143,196819561537603),(1144,1121529912375042229),(1145,196819561537571),(1146,1117019161626460249),(1147,119856432029786),(1148,1117024659184681049),(1149,1139544862318100653),(1150,3449209),(1151,36574175471422334782791712),(1152,8412692696941886718105),(1153,3383599),(1154,13872496542763753201752),(1155,544999332895195192),(1156,2891870),(1157,131956831551590),(1158,11745312907),(1159,2028448957264014187371642338213922),(1160,3481959),(1161,4243233078744483151910),(1162,69519986937908557633470598),(1163,819754099772031030),(1164,4464634545523806421080),(1165,100615380738099),(1166,11142297321521979711530),(1167,1441214006924009504),(1168,1080983767806247005),(1169,3506270),(1170,1080949679992578107),(1171,13892788359),(1172,133605831188693),(1173,5132053817913626334644123978662043),(1174,11142315338119512449038),(1175,106664641511558),(1176,118209782169742),(1177,1396182408629731366),(1178,1441220604195176496),(1179,9298276039463032791218),(1180,134706416500947),(1181,139104596893867),(1182,2213875027614258954266),(1183,1121523864993988761),(1184,1445707163607171104),(1185,1139513522008596634),(1186,14429659278),(1187,14429667481),(1188,133605830336563),(1189,84672663699510),(1190,788214607453536334),(1191,117657006293078),(1192,100065155137582),(1193,544987238132842521),(1194,28413151371729298268962848),(1195,138547727220860),(1196,837755852756664378),(1197,1139531116141191322),(1198,14429569159),(1199,11142315338119512449062),(1200,3481903),(1201,14698004619),(1202,9187505488733838868674),(1203,14765744323),(1204,69823878766432928203858114),(1205,119856968712225),(1206,16980418780),(1207,100064820248630),(1208,113809789468811),(1209,3800452647788931833870),(1210,1117010367546572857),(1211,1040432131183337622),(1212,76472970792326687528386754),(1213,1117010367546597430),(1214,3416445),(1215,113811198754843),(1216,13892796555),(1217,13893066891),(1218,133606032556210),(1219,14315123807345938333762),(1220,16980418748),(1221,1139547611231617208),(1222,16309330098),(1223,842270997189091467),(1224,3468402265405652336672),(1225,120409073827982),(1226,13651113095330943262802),(1227,968374535266058374),(1228,102814740168794),(1229,96217603424395),(1230,14430003350),(1231,1139547611231699122),(1232,1139547611231748312),(1233,9187528005075795230806),(1234,7969961822627082592394),(1235,8486484121853924925523),(1236,8929260079443331440723),(1237,138548934582331),(1238,1035930179346415677),(1239,1089973374874959933),(1240,9187505488733100589209),(1241,138548934950973),(1242,13208413754460270542886),(1243,8080624277618901082254),(1244,16309330130),(1245,16711983288),(1246,11585037196439035699226),(1247,76472970792326687394119834),(1248,1441182670238515217),(1249,13893034119),(1250,4612208486565724749856),(1251,8486484158686758821927),(1252,118207835914375),(1253,113261911916561),(1254,138554371571884),(1255,102816753819802),(1256,4612231005665520746528),(1257,842270998531358858),(1258,29922832695026112912244742),(1259,2170465435547780508135207559380998),(1260,837748151007264784),(1261,842258352066740240),(1262,1693419988129865753),(1263,11142315338119445266446),(1264,136346555850807),(1265,828762946816860199),(1266,1711502564481015868),(1267,13651153631026661179442),(1268,136349642858551),(1269,2213875032012305465370),(1270,9150422825756194070571),(1271,623996742240588306150480822446),(1272,15369437304),(1273,1878064824006098994),(1274,120960977617083),(1275,423364756406353958),(1276,11437499272096421175334),(1277,11806425144171730042905),(1278,10335928343),(1279,13208332681418425950255),(1280,1418702609883824188),(1281,128107534688406),(1282,1441218404903419936),(1283,16107815056),(1284,7505387898412236316570225952514146),(1285,139104597278781),(1286,792358097817846380900806754336),(1287,136352528539703),(1288,11476877451),(1289,117657408774230),(1290,1117027414004408500),(1291,139100838338653),(1292,972895730904776839),(1293,3481963),(1294,76473708765686722736128212),(1295,11585073225236054728730),(1296,13355929156954310008879),(1297,8486470663288824971407),(1298,2629726),(1299,13355960682153647882282),(1300,139102986403949),(1301,3948026603128125538351),(1302,138553096110173),(1303,14698438810),(1304,1121530461929537689),(1305,1612416766616289350),(1306,20771479611373917472750517534465458186),(1307,131953073455153),(1308,131951059410991),(1309,14020088508102268911676),(1310,1094495120404332698),(1311,118211594215559),(1312,8966144560948835467414),(1313,118211594494102),(1314,851282596235452572),(1315,1094498968359354550),(1316,100615380688935),(1317,136351858401432),(1318,6973711533054328791094),(1319,7933050325029493072014),(1320,833265998635532440),(1321,75264635363109006095352008),(1322,1914089222441615402),(1323,113813011087505),(1324,8486326530506415587462),(1325,60452489771367092628586630),(1326,16616688732438838669006218255830958086),(1327,113813010628679),(1328,9298280542513307254996),(1329,10335953035),(1330,1042418959786412277014991396902),(1331,1094477526070509718),(1332,1094477526070542490),(1333,132506990739505),(1334,131953610326070),(1335,95667175931953),(1336,8486186851289478258712),(1337,1103503417425625244),(1338,1094498968963555482),(1339,4612095894375950057504),(1340,8154384215269987958920),(1341,120410617782426),(1342,1094498968359362743),(1343,4612231017210527285304),(1344,51683221241888),(1345,423388948615282714),(1346,101167351906343),(1347,68725584314442),(1348,16617195862012337906097615151594356742),(1349,990912328639299788),(1350,1441220603993653277),(1351,100616656593031),(1352,120409141239986),(1353,113261912399926),(1354,13356005721448725102666),(1355,2028466291749516060052333485178886),(1356,13318999609771288756258),(1357,1558314196654440474),(1358,3394610785512663023642),(1359,13892763793),(1360,13208413748962376736809),(1361,1099011914909311159),(1362,84672462856331),(1363,13892796561),(1364,282280554205729115229634494482),(1365,15052993570294521757762),(1366,12987052815129656950809),(1367,3407966),(1368,563001636373659677),(1369,806196014104371222),(1370,626472924476817990714052501698),(1371,4612231017210527318076),(1372,563013732344250460),(1373,68725584363552),(1374,1121530463808970936),(1375,423371354281492506),(1376,423370803921633306),(1377,100065222451254),(1378,8929206035155875692742),(1379,118761685926023),(1380,51683221241881),(1381,1121530462130856089),(1382,626472924476876542457144828104),(1383,1612398074985767010),(1384,69521204589670402503540930),(1385,409875948562153501),(1386,8486331036855090659496),(1387,75264487744119319828168821),(1388,1121529913046130869),(1389,73450582312183786861117594),(1390,1121530463808970968),(1391,1139547611231781084),(1392,297140974714950986839901093940),(1393,626472924476854024459007885506),(1394,5111783787408652626005323712725159),(1395,1711502556964552764),(1396,1666466560019677234),(1397,74961333870937287085834423),(1398,1040450275608019079),(1399,9298276039463033012434),(1400,13355892871),(1401,986403780672577675),(1402,517249969341432039186687935647780430217282),(1403,9335169527061703000269),(1404,1121523315305160857),(1405,1121529913046393045),(1406,1040450275608510671),(1407,1228827),(1408,1228939),(1409,503638508511097500995821946896978467684418),(1410,1116992766971658265),(1411,1612345848116092966),(1412,1089973926376063130),(1413,133605831123122),(1414,1163291),(1415,221199),(1416,563001634427699248),(1417,1040456322989613266),(1418,131955221250102),(1419,819741454247182390),(1420,103366643826845),(1421,15089999657227509891106),(1422,16617114724944771795730637837180223498),(1423,626472924366137526820678467778),(1424,145657470096019569166547312004427082432546),(1425,95669055742095),(1426,123616539322239865447612450),(1427,544987235649716256),(1428,7158178967198448566406),(1429,601692660903777071975251804186),(1430,9335174029561080512725),(1431,12175256455500821782571),(1432,13355929156955920785479),(1433,9039931532844889342146),(1434,120960977158227),(1435,127008023134343),(1436,563013731404709948),(1437,103367400792108542938767439),(1438,51681073496096),(1439,567652471836953652352421959925243681923154),(1440,114852565067372739238002739),(1441,2434166482744992868098160277864488),(1442,2271899778577775247328590166507564),(1443,2271889873848535090615370251567138),(1444,10067517575),(1445,226503153811488),(1446,73148498426729119146492047),(1447,1163287),(1448,221207),(1449,1139544862251253964),(1450,8929215044004330725581),(1451,626472924218563573681246240962),(1452,118761685434451),(1453,114857140314784724117061689),(1454,1441220608355901472),(1455,103366642786331),(1456,118211594018951),(1457,14020966716625668972576),(1458,175934275977248),(1459,13466573562360965169186),(1460,921139219441970303187357958226),(1461,563001634427633696),(1462,14315123789751940145186),(1463,9335079443521531822237),(1464,118761685459027),(1465,132506721845357),(1466,1639378441600868396),(1467,14942313105852264448066),(1468,103375480398456633684475911),(1469,1441184319908610073),(1470,931043344219167655751412547668),(1471,1139544311555875029),(1472,14905419600110645796898),(1473,120960977182803),(1474,120410617757883),(1475,1121529913046163637),(1476,916177787583101432530488442964),(1477,1085497268139040913),(1478,1121529911972421813),(1479,113812004118673),(1480,413),(1481,136901546647641),(1482,517282369375258677201055587897399556145186),(1483,8117553794013985980554),(1484,73148129640483477639512268),(1485,1094477526137757862),(1486,133605831155925),(1487,119861331804371),(1488,136905572950073),(1489,972895730502123655),(1490,1247046469598402444111371694857565554346160134192789567782743683227720),(1491,1139544862318362829),(1492,1261583),(1493,9187577478699656118304),(1494,1089973376687325334),(1495,1089998115900416135),(1496,8929215044004330766538),(1497,1139544860908757171),(1498,1441220604195176480),(1499,1441220604195110944),(1500,1139547610493149365),(1501,139104597278893),(1502,1139547609687875765),(1503,8929070911221921120426),(1504,14020088508101262016561),(1505,522480785271013458),(1506,4280162597888548651090),(1507,1085497268139040939),(1508,1121523865061089449),(1509,1121523315305275561),(1510,11621872155385632800794),(1511,12550643854),(1512,139104597016685),(1513,130306826453197),(1514,842273196279382070),(1515,118761685434503),(1516,6936818042713322913947),(1517,1094478076094898330),(1518,134706416238771),(1519,106665245892762),(1520,1950085030084952078),(1521,11806479189566281744401),(1522,1135011021960126620),(1523,6899906535768877908119),(1524,2029358041783033077782),(1525,8929206034605851328662),(1526,14020088509751536091181),(1527,139102919409821),(1528,8486470663288824971398),(1529,1094498968963571890),(1530,1094498968963571893),(1531,3367548648892260790728930442054176270729756678),(1532,8966135553749580988598),(1533,981902926401323098),(1534,100615448510550),(1535,73148092724470733335642251),(1536,963870386017198219),(1537,824243403734728790),(1538,109417121718520516639801386),(1539,873799495061913738),(1540,133055739773139),(1541,981847947598389338),(1542,10537255051),(1543,13651113095330943262770),(1544,9335174031210079281335),(1545,76171181775500139421171744),(1546,15369617521),(1547,12550643862),(1548,131956831207503),(1549,12987070829527897997341),(1550,7932933217693809836183),(1551,117659489149014),(1552,131955758317654),(1553,120409141239978),(1554,563001634427650090),(1555,1089970077414260850),(1556,837768498281513018),(1557,120409074057386),(1558,11745280135),(1559,11745304711),(1560,16108003534),(1561,34760011924706101771370522),(1562,102264245706810),(1563,113262181089338),(1564,103366643761291),(1565,76473708765672976156090523),(1566,7932942225442216304793),(1567,12282183833),(1568,102816753819818),(1569,76473487157030168680571050),(1570,121510666354899),(1571,76473708662090184122540187),(1572,131955220676625),(1573,96217603424391),(1574,833262149740863630),(1575,131953878761530),(1576,14429905038),(1577,1099011912761753775),(1578,113260167569436),(1579,131956025802831),(1580,131956026753114),(1581,1116978479696125980),(1582,1117012564556595289),(1583,75264598406562216347639958),(1584,968389380350853254),(1585,837755298839748666),(1586,2535600817310809674953263623241762),(1587,11745222672),(1588,59822521210098784730603259450071048264),(1589,986403780940742794),(1590,118209245298823),(1591,986406528444915883),(1592,118209782038662),(1593,968374537145409671),(1594,12550586507),(1595,118209782096015),(1596,118210855911559),(1597,9664544847),(1598,119856431841359),(1599,119860593033306),(1600,136353267449976),(1601,119860592590865),(1602,133050571571313),(1603,1089939837421527146),(1604,9298248963432396005392),(1605,1139513522210095274),(1606,1974499),(1607,1139547611231781052),(1608,8486321992267675230262),(1609,117657408553039),(1610,13577348635934797389872),(1611,13577348635934797389871),(1612,7969898747490334834833),(1613,1121528814205739184),(1614,9150670557825929183400),(1615,1896078671618916402),(1616,6174736409),(1617,104576031423286146071388186),(1618,990912328639144093),(1619,1139544860908757149),(1620,124825538748690652589318155),(1621,13355929156955920621615),(1622,51680737886233),(1623,9150269683578593550423),(1624,873799495061684358),(1625,125906430140503),(1626,136349643120727),(1627,136353804386393),(1628,134704335896755),(1629,986394982230483078),(1630,963883580156223566),(1631,1103483076057931942),(1632,824241204443005014),(1633,70428415467721786926940354),(1634,83569997979735),(1635,1089954680358510679),(1636,7932942225440269975638),(1637,1044952773643403353),(1638,7158183480145334190214),(1639,1135022565288525917),(1640,84122774093878),(1641,119311374590104),(1642,119861331779735),(1643,10268844167),(1644,423370803787333661),(1645,8929061901823173116039),(1646,4612208486565456117789),(1647,120406858768467),(1648,18112759891526742782501747786997104674),(1649,13208386729564038815782),(1650,981886983818403975),(1651,8043618171440029876359),(1652,1932095923363184672),(1653,138548129792079),(1654,138552290705532),(1655,113260167823388),(1656,13208337187767973437478),(1657,126453501706319),(1658,9298194954321929101383),(1659,69521204589668203077222534),(1660,101167351849095),(1661,75264635363083714307678358),(1662,9039994569494434865302),(1663,7158165463547801551002),(1664,136353267253265),(1665,131953140613232),(1666,9298276032309361516649),(1667,11745280145),(1668,17115838912022541379696567684838801414),(1669,2089335804690251633263741172465674),(1670,873799495061987466),(1671,9150675058121249792105),(1672,1117019159009247337),(1673,76473561092627450245251228),(1674,1116991675178483832),(1675,107214665760854),(1676,9298249001915302977622),(1677,13355924648408021327914),(1678,76171477315281164759933111),(1679,1139543211641372845),(1680,13651113095330339184727),(1681,76473708765689468830515373),(1682,132506990280809),(1683,1135043461781430389),(1684,124806650757288),(1685,8412557571359201657000),(1686,1135041812513841332),(1687,9298249016208954138736),(1688,9150404784419448447030),(1689,13872496542763753201720),(1690,1099011914909573335),(1691,1094495120471548039),(1692,990912328102273181),(1693,68915671624569631903293594),(1694,1094478076094898346),(1695,1094477526137757831),(1696,68915671629080378624761991),(1697,2292159898610742275262896285294626),(1698,103367622207080622914215958),(1699,995413179621859483),(1700,544987238133063712),(1701,11437499272096421175318),(1702,1121521114201645228),(1703,1139513522210095258),(1704,1094495120404078731),(1705,75264635254996223537774744),(1706,968357492902936600),(1707,824242304827080728),(1708,810742502202212376),(1709,68915929865476964667949194),(1710,8486430115490425069607),(1711,1139547611231748280),(1712,837769589873303595),(1713,8928908745346887942176),(1714,6862873409089941487648),(1715,981870489935855709),(1716,702640715969118241),(1717,68915413320611903751454753),(1718,83572547657757),(1719,68915413320611902946066448),(1720,1035926881885814886),(1721,9150620988537844391975),(1722,1094502817254269129),(1723,1139544311555645621),(1724,10335936647),(1725,1441214007192444960),(1726,11437247068317056942099),(1727,963872587053187132),(1728,73752371049700833052246044),(1729,16711983320),(1730,91282385702865980080119822),(1731,138555110088899),(1732,9187406391946964574286),(1733,238048294404121),(1734,14942425704639981224002),(1735,175929981108249),(1736,14020088509750328131617),(1737,7895913613911605256278),(1738,106665245892765),(1739,2434178864865948503441732438204450),(1740,14020088509751938744369),(1741,15053106169082238533698),(1742,297140974714973504838037946420),(1743,6863017558368784269427),(1744,15053106176229534048322),(1745,282280555275775397087943393307),(1746,411078048925814595148352666896638757109794),(1747,1914089222441812010),(1748,10537279627),(1749,381),(1750,68727262249020),(1751,1094498968896454834),(1752,117659489140822),(1753,792729753094307879),(1754,117661569302545),(1755,9335016375532414804054),(1756,9150548914451199721528),(1757,12765570287405265018909),(1758,921139219441970303187357696050),(1759,432),(1760,321),(1761,4026990624),(1762,3468397745862435225611),(1763,9150548930941524869152),(1764,32989308665882),(1765,1139547611231649980),(1766,4243174508307478405146),(1767,131955758063702),(1768,14362730582),(1770,1135024766325276758),(1771,4612194976866287083552),(1772,8892393589807288295564),(1773,1382810916090327288441409378434832384311812130),(1774,132505513279574),(1776,891425031574052344718489354278),(1777,13577366650333239771184),(1778,1914055682974597134),(1779,131956899233878),(1780,1711436585662898236),(1783,4125806661722910743014263376384913609589063714),(1784,4125806661722910743014263376407434356907671586)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577436,get4 s2577436 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577436 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xffc32181c31b89 0x16c42da85c9015e 0xffe35e8aaf0e46 0x1244fd8b750ab9) (w 0x2ac0658643028a 0xffc27b81c51582 0x191c32d86710e32 0xa840bc815b0c7e)) (q (w 0x1c34356869513f2 0x8f455786370d5e 0x21546ed834b1136 0x201c41187d71122) (w 0x13846ea86171ba2 0x20f46bf82e305ca 0x1aa065c975113a 0x372c26784cd0e6e))) (q (q (w 0x2a72150c5130bb6 0x17646c0841d0842 0x190c05785b30b8a 0x1cb40e182c50022) (w 0x56c32382050412 0xa0c14d8311061e 0xa8444d823d13f2 0x18dc39186850d2a)) (q (w 0x224442a817b155e 0xb8427086170fae 0xb9c3d682e305ca 0x33a438842a18be2) (w 0x225c3c48cab028a 0x182c27984571362 0x1344266854300d6 0x158425684cf16de)))) (q (q (q (w 0x224c2ed8c8f1b96 0xb1644a84e110ae 0x9f4187895f1be1 0x28a21a5c23d05ca) (w 0x223c2ae83ff899a 0x360232dc0f90092 0x190c07b80b315d2 0x13dc0e28ac10cb6)) (q (w 0x191c338872d1b7a 0x5e40b9815b0c7e 0x1c8c34286950696 0x8f455786370e1a) (w 0x215415082c51136 0x138430b87d71122 0x1eb417182e505c2 0x35fc06585f105ce))) (q (q (w 0x37444038823107a 0x24a458f40cb9baa 0x812150c33b067e 0x13fc29442c5837a) (w 0x1eb407f8cc08697 0x4fc66b80cf1296 0x363c18c87630f12 0x194458886a30436)) (q (w 0x20f417484e104ee 0x3744403889d0196 0x257e042894e8cb7 0x227a514c12b154a) (w 0x36345c0465b8cb6 0x1eb4081894a953b 0x2ba625984c1111e 0x1d8c04280551981))))) (q (q (q (q (w 0x27440a3894b0266 0xba4270827715d2 0x227c06580cf107a 0x227432d82ad0f12) (w 0xabc15986888cb7 0x19bc36f846c93a3 0x32a451a855c88db 0x1a8c3a181c50ac6)) (q (w 0x1b7e174821d0636 0x279630689e50b45 0x11fc67c8031014d 0x32e41cd860f129e) (w 0xd142638a7b094e 0x27942a4854715aa 0x29e06588571126 0x1a221cdc1c50591))) (q (q (w 0x1d8c51ac22d0456 0x2c4610a867f00ee 0x2dca654c4e116d5 0x8c42de819d0c0a) (w 0x1a5c3a1897d0592 0xa5c18c86a30d4a 0x67641e81c505d2 0x8c456a854913c9)) (q (w 0x1a9434b897d0592 0x1fc5fe49e58d46 0x1934079812f0262 0x20f444784b3071e) (w 0x2aa25b9c0cb09c2 0x2aa616682c90162 0x188c1eb83d31b39 0x29a65cc4f116c6)))) (q (q (q (w 0x13043d6810314ea 0x1a5c37a873b1972 0xc645b98aa90d36 0x85c3b1819d13ca) (w 0x2c44654821b0432 0x201c43d8897038a 0x16142c18c8d15b2 0x9dc44888550b0e)) (q (w 0x20f444f82e909c2 0x32c2d2865b0be2 0x33c6c98a28814f 0x51c3d687890ec6) (w 0x29c0cec13f028a 0x27966e780a78196 0x279440386df112d 0x20f444f889110aa))) (q (q (w 0x8a24f2c0a71132 0x1a5c0ca873b15ce 0x3cc07f82cb129e 0xa3c1498a290462) (w 0x1d8c15a80cf15d2 0x5140a387ad0f12 0x9dc05389e5027e 0x196c41e889f05d2)) (q (w 0x2b9c5d540a78196 0xdc46c6870693cb 0x13d448985191bc2 0x194439d89e495cf) (w 0x12435449e585d2 0x1c04166855f15ce 0x193c10c82170e1a 0x2abc3a38241046e)))))) (q (q (q (q (q (w 0x714515863716d6 0x225444b84f513ca 0x224442a88990b06 0x226c2f882e909c2) (w 0x201c6eb8dd1100e 0x227c270883d1ba2 0x252a053c0a70cb6 0xba42708abf01e6)) (q (w 0xa3c1188277107a 0x1e2406582b5019e 0x227c32d80a7028a 0x196e27a85b4814f) (w 0x27961618b750ab5 0x357c6e5837f16dd 0xdfc3074ae79316 0x2ba65dc85e70a9a))) (q (q (w 0x1d12512ca25123d 0x2aa418c4b118496 0x180420e85d696e7 0x2d9c2bb4bab8bfa) (w 0xf841f2818296cf 0x32e610e87408307 0x194435187310305 0x23ec4e84183843a)) (q (w 0x215c44985db15ce 0xeac0ba8b6699d3 0x2584655855f040a 0x13d455787490e1a) (w 0xb8c3d68ce91136 0x1d0417082e505ce 0x185c06587d71122 0x35fe41e81c50b22)))) (q (q (q (w 0x36061d587190aed 0x191c120872d1b79 0x8140d080450d52 0x258418e855f125a) (w 0x1d24351870d0e46 0x226c27a8651155e 0x7143eb889110aa 0x372c266806a9b27)) (q (w 0x1eb46c985db0542 0x1d0417282e705c6 0x215c44988950e6e 0x226410e85f10c2e) (w 0x1544a742a1912e 0x9dc4a5813319ae 0x36763b18d93819e 0x13d4557870d0abd))) (q (q (w 0x373e6e888069b8b 0x37143238d811955 0x1c345b9823709ea 0x86410b86a30d32) (w 0x28ac3a08651155e 0x224442a88950306 0x227406582770fae 0x22625b9c83d038a)) (q (w 0x373c5b985831972 0x1dc6ce878896e7 0x20f418e892d055a 0xeb43f74d818196) (w 0x36e454086010842 0xc3c3b18d93196e 0x161443d8d810436 0x2264351873112c2))))) (q (q (q (q (w 0x22540c186510e92 0x9dc3eb889110aa 0xb9444e84e10196 0x379a0c1c83d05c6) (w 0x373c0c18d818b06 0x138444b861716e6 0x5c41e38de48307 0x226c4068dc50e92)) (q (w 0xc1c15985491abe 0x20f40e280cb1b6e 0xa5c22b898a96e7 0x1a8c256831909e2) (w 0x1a6c34b8adf0dea 0x8c418582c90af6 0x364e170899f1622 0x367632387091bc1))) (q (q (w 0x90411b87010d52 0x371451587470726 0x2dcc6c9889b09ea 0x85c44c858510f6) (w 0x1cdc3a0821d0432 0x1f5c4488855112a 0x7140c185f10196 0x225c41e8dd1100e)) (q (w 0x360417084e1014e 0x223c1ff8caa8727 0x3714557838f0e1a 0x32c674889b09ea) (w 0x357a1ffc83d038a 0x323c47d859d13a2 0x2d9c65549d18bb6 0x28ac1c5870d046e)))) (q (q (q (w 0x226c27a8dc5155e 0xffc3d682e713a2 0x35fc43d8219042e 0x225415085910b0a) (w 0x185c06587d71122 0x360444b883d038a 0x60c6e888070726 0x32c0ce80a709c2)) (q (w 0x9ac138828c814f 0x6760678d068307 0x2032150c38f1441 0x179c4064393830e) (w 0x274622e8d0087ff 0x288647284b31159 0x34ea5b9c21b1409 0xfa446f4ce9820a))) (q (q (w 0x27464e884f09a03 0xb6416f81ed0619 0x1ae41d786249a77 0x2e026bfc2991702) (w 0xc942214d818c86 0x187c1e84d938642 0x886110831c8c3f 0x1a7c17d4db78536)) (q (w 0x1a7e1ed88da85f7 0x234a6dcc2f90f55 0x37464428dcf87b6 0x1dca6e9c34f13fd) (w 0x27464e884f108ba 0x375667784c119d9 0xf743b849d193a2 0x8543a04ddb9112))))))) (q (q (q (q (q (q (w 0x379621785ec9bbf 0x379e32886a31381 0x320e27884b31905 0x1834215837f08fd) (w 0x12cc59c437f8c1e 0x37ae1ed888c9673 0x2c164f48b050efd 0x5be0b780091ab5)) (q (w 0x356e2f382b70c1d 0x18c26f6c5db00d5 0x2dbc1a28df18af2 0x8ac11687d09be7) (w 0x37de4dc88be9beb 0x37e60bd834f1225 0x19fe10d80770cfd 0x1d626fdc3031a3d))) (q (q (w 0x86c6fec773053e 0x23726ffc31b0632 0x8b40514e0187b6 0x38161c78a9a9c07) (w 0x381e3ba84b30ec9 0x38263dc82f911bd 0x1aea705c6b91701 0x219a706c4bf0976)) (q (w 0x383e19288590fd6 0x18e2708cb771701 0xf1c24a84910166 0x184a1e3c07b00f2) (w 0x8c455f4e13852e 0x347e1848d1e9c2b 0x385e43e80f50f55 0x17ea70cc36f0805)))) (q (q (q (w 0x56a70dc5090a0a 0x1ae415382ab05ca 0x38761f389c10e82 0xc740b882970525) (w 0xa843b64e1f8412 0xe9c24a4e218ac2 0x388e2588aaf0dc6 0x282712c1591b5d)) (q (w 0x19c092411b8236 0xde01b80a09c4f 0x28618c891f1c11 0x353e0048d2b1a9d) (w 0x366a714c1110fa9 0xf743a84e2b9636 0x35be0028d6e9c5b 0x20d2717c26f0fa1))) (q (q (w 0xc247134e319576 0x2dc18381229c4f 0x27b64f688d69c67 0x3b271ac00306d1) (w 0xf5c6cd40b7816e 0x38de1ba8ae081db 0x2aca71cc21d164d 0x198407d4ab3817e)) (q (w 0xe3c3db40018002 0x4fc0a3875081f7 0x38ee1ed88488cc3 0x56271ec4f30a39) (w 0x124a71fc737032a 0x33c2385c4950e16 0x11743004e4182f6 0xd3c28e4e43853e))))) (q (q (q (q (w 0x4ae042812a9c8b 0x28cc3094e47819a 0x22142b188869467 0xbf617e86889c93) (w 0x392e410829f1115 0x393648b829f1a29 0x393e00480050df5 0x1832728ce3b1075)) (q (w 0x30a2729c2b90a8a 0x2a9272ac309060e 0x4fc66c4e5781fe 0x3966266863099b3) (w 0x396e00480050ded 0x1d8272ec13f0f55 0x21644874e5f8456 0x243a730c8a10fb6))) (q (q (w 0x398e3f688b910d6 0x2af2732c1570b79 0xf6c3ea4abd8bbe 0x18c11580a49ccf) (w 0x3e4321406380fe 0x39ae2a48d5e9cd3 0x1f42734c0f71cd1 0x34242204e6d8606)) (q (w 0x7ac0b74d09887e 0x39c60bd8ce29cdf 0x241a739cc7b1109 0x34cc46b4e7588ba) (w 0x235a699c8c911a6 0x1db273bc84d038a 0x9d42de4e79838a 0x1ef409088ac84eb)))) (q (q (q (w 0x48642688d711ca 0x39ee42481c511a5 0x18ba73ec45708a1 0x1e5273fc5e706fe) (w 0x143ee4e81828a 0x22ec72d4e838012 0x3a161a788ca9cb7 0x3a1e3c3846b1115)) (q (w 0x3a0a744c8f907b6 0x11ac4264e839146 0x1dcc235874e9d17 0x3a362788e8707ba) (w 0x35ba747c2af0ffd 0x50c3a84d6f8ed2 0x393a6b6cd6d0eee 0x2392727cd590272))) (q (q (w 0x1e02748c79b08d6 0x13043de4e8b9d16 0x1eac260888c9d27 0x13c42598cec9d2b) (w 0x3a342598e909d2f 0x1e6c22f889e9d33 0x3a4e74988e49d37 0x13c274cce991d2d)) (q (w 0x24264848e899d12 0x1eaa74ec45f0f21 0x1ee274fc7870272 0xf6c750c7950272) (w 0x40416d4e9f9d3e 0x356409c87b29d47 0x60c4064d599c9e 0x223472486248307)))))) (q (q (q (q (q (w 0x227468c86229c93 0x10c405d4e4f913e 0x381a218c11f024a 0x1f444cf4ea587d2) (w 0x306660c88829d4f 0x262c5ce854b08fd 0x1084241454b9abe 0x24641f283ad11fa)) (q (w 0x120e54087470a5a 0x2fc2754c02314cd 0x3aae1498455005a 0x381c4578c5d1905) (w 0x1212641ce8d1d32 0x1840524e07867e 0x3a660e289f69d1b 0x3ab646f8a7f11b5))) (q (q (w 0x3abe27883db1d29 0x3ac642781c511b1 0x114c5d6802d0d21 0x3ab675688dc9d67) (w 0x242c3b78c891209 0xd842294c898ee6 0x21f425a87aa86c3 0x262c66a85ba9d6b)) (q (w 0xde42424eb78bb6 0x20fa75cc44f08aa 0xfa43ba4c6398c6 0xac22383669d77) (w 0x1da61f487689d7b 0x2b5275fc02d0331 0x158c6434ec184aa 0x32062c28c80990f)))) (q (q (q (w 0x304a504c4f51411 0x304e32886ef1d5e 0x12aa757c5631571 0x300a26dc4a709b6) (w 0x6640018cf90226 0x37475582930816 0xe746584c03886a 0x117c44c4ec38656)) (q (w 0x34043ba4ec58f2a 0x3b1e07f89809a03 0x3b263c0845f1079 0x3b2e3bb845f0f59) (w 0x4cc07f8cf91961 0x2445034ecd825e 0x32c2768c1311d9f 0x258a766cecd01b2))) (q (q (w 0x6546034ed380fe 0x3645a44ed59962 0x3b6674f8a809daf 0x314276dc5c71231) (w 0x35944264edd98ee 0x3b8602a89969dbf 0x1bda771c40b16c1 0x3b96369871b09fa)) (q (w 0x4ca773c0ff025d 0x3b8606e812f1dc2 0x3ba63b980771115 0xf21dac3b50939) (w 0x3446aa403d836e 0x35560678d56893b 0x39521d9c50d0765 0x2c68b4d57860a))))) (q (q (q (q (w 0x332621a8cc89a2f 0x2b6a6ddc4dd1b75 0x161c6814adb8492 0x14f6282853c9a07) (w 0x2d12691c1691a45 0x5446324b458a0e 0x15ce283857298cb 0x29725b3c50716cd)) (q (w 0x139c6fc4a5d829e 0x2b964dd8ae489cf 0xf1a26fc4df13a1 0x138c68443c789ca) (w 0x328e2728ca293a3 0x1c9a632c50918c9 0x137459c44e389c6 0x107e09f841e89bb))) (q (q (w 0x2ffa272c4e50e15 0xeec2d1470b80b2 0x2ce61e8858e8e4f 0x3222684c0d902a9) (w 0xcfc5cb4c8987d2 0x2e5e635840f084a 0x2ca2644c8fd1911 0x4bc011870b1a12)) (q (w 0x37e60878a2f0262 0x2fae5b0802717d5 0x359c4a78c330dd9 0x30ce08580f31332) (w 0x129a72acba91259 0x7ac0ea4ec39d86 0x288c6738bf083d7 0x3bae07a87b699cf)))) (q (q (q (w 0x4cc02a8cf9132d 0x2cfa67cc0dd025e 0x349259fc6e30e46 0x16b42af4eed842a) (w 0x3bc619685ba9ddf 0x3512271c4f509c5 0x3d43df474b8e96 0x32be6578ee49a8b)) (q (w 0x3412251c0590945 0x3292772c73d14fe 0xd3c4524ef387da 0x215277ac4410096) (w 0x3d44524d939b26 0x117441e4ef78f6a 0x1cf47728d0e907b 0x117444f4ead9d5a))) (q (q (w 0x3be624188d09dcb 0xd5a77dc08b0c75 0x2baa00dc5190036 0xa3a1abc329066e) (w 0x14544fb4aeb81ba 0xe4e0b283928a2b 0x2d62202c4050689 0x24a45774b5988ae)) (q (w 0x3bfe73386f69dfb 0x3252780c1c51581 0x117468a4bd197a2 0x117444c4d158d12) (w 0x20f44264f0391ba 0x16d4524851c9e0b 0x113c22983ed068e 0xccc19683569493)))))))) (q (q (q (q (q (q (q (w 0x3226644874686af 0x212a524c4f51491 0x213c42488451db6 0x3c2615688fe9e0f) (w 0x3c2e36986f70ef6 0x129a786c2ad0ef5 0x304c516839d021a 0x304e54084ad1b52)) (q (w 0x1e6c3c88edb0f2d 0x32dc75682ad0f2a 0x30ce0808c329e1f 0x1dea788c14718cd) (w 0x3c44098810b028a 0x3c560a287809e27 0x17bc5cd820f0e1d 0x93c39c8c531a3a))) (q (q (w 0x2b6c2f7420f9b0e 0x299a56dc24f0e6e 0x2b6a48ac24f122a 0xbc7858c538216) (w 0x361e7878cb7041e 0x3c5e1ed858d1075 0x340451c8b6b189d 0x3be2609cc13005e)) (q (w 0xe742c74c4f90ee 0x32dc6c38c129a03 0x304e65b802f1e16 0x1e1c785c2e91b1d) (w 0x3c662c6883b111a 0x3c62657cf0d195d 0x361c32886a307b6 0x3c2c3ca4c139826)))) (q (q (q (w 0x304c785c8df1092 0x304e6c386510d46 0x245462981451aa9 0x1fc7674c539e26) (w 0x2fc30f8ed89b0f 0x4c40998a2d00ba 0x248c36d8d87181a 0x3b4c768461f996e)) (q (w 0x32bc053861f021a 0x304c7878c53014e 0xab427e461f9dc2 0x4ca609c8a50f16) (w 0x4d2629c0cf1e22 0x255a6c3caa51d9e 0x3b3e37686d31db6 0x3b3c0858aa51911))) (q (q (w 0x243a644c61f019e 0x3404253490f90ee 0x1ee445484ad020a 0x34065588abb1502) (w 0x51c3dc8da90edd 0x1bdc46f8d01027e 0x2e043a04d019912 0x2a046cd8d8d1636)) (q (w 0x22a47798bc29da3 0x2aec27a84ad0f72 0x232c4698a811562 0x237c69788db18a6) (w 0x322630f8d011912 0x3302487c7f9121d 0x350c64a4d0181ae 0xf843f8886f119a))))) (q (q (q (q (w 0x118c28485c7190e 0x158c3cf4c8788ce 0x225444b852d0f3f 0x343c3cf88d49db7) (w 0x1ccc6cd80d48f3f 0xe0c14b831d1a66 0x54419385030462 0xfb43cf85af0b66)) (q (w 0x321c76d80d7089e 0x119c22e845716ba 0x1cec398871d0d46 0x35655787230ca2) (w 0x3b9446c80d71491 0x115c06a88d111c6 0x1d1c3808aaf0e46 0xfb45e2479f89de))) (q (q (w 0x3c0c06b844f11a6 0x1e7c4658d2f11b6 0x1e7e30f8c8908ae 0x1e7c10780cf1229) (w 0x154767420f8c3e 0x1e7e067812f0266 0x292616680f3187d 0x12f425c87ef037a)) (q (w 0x34bc17486230bf6 0x1fb443588df1196 0x3c1c75682a70f3e 0x1cec398802f0c3e) (w 0x83c31b864f0ca2 0xa4614b82908f3f 0xba441b87c90add 0xf8428381e9121e)))) (q (q (q (w 0x17e415582a70b36 0x1c74351891f1972 0x87423384630ca2 0x29c06b8eb28adf) (w 0x187c3cf845708ba 0x171c6cc479f841e 0x234446682e916d6 0x1ccc1728740921f)) (q (w 0x108435c86bb02b6 0x14b447788f31232 0xf841f28e1b121e 0x1cec38082ab054e) (w 0x1d1c7568a810e62 0x1e7c7838c530ca2 0x29223cfc61f041e 0x17ec31087ef03c2))) (q (q (w 0x193c15384bd0972 0x3ab455b87310e76 0x21ac3f686510c6e 0xba446d8d2f1196) (w 0xea46f4490f91be 0x1e7c4874a498966 0x1e7e30f820f1e0e 0x171c18c82e91095)) (q (w 0x171c6c8490f8bee 0x211446680d505d2 0x1cec38089b511a2 0x114c1a386510e8e) (w 0x35c22b8bad02e2 0x1e7c30f845d014e 0x244c46940d5841e 0x5c406a88cb11b6)))))) (q (q (q (q (q (w 0x35c2298347175a 0x1e7c22b845d014e 0x211206ac20f0c3e 0x313c6eb861d192e) (w 0x2a0438e87311c36 0x1e7e2d286511972 0x23cc48c85d11929 0x194438e852d11de)) (q (w 0x1b4a2e8c7470e02 0x2f163da876b1b52 0x1dd4627c08d1025 0xaac1ed85d1111a) (w 0x51c5e285d189fa 0xbc10e879f027e 0x1e7e30f820f01aa 0x163432388511b35))) (q (q (w 0xc6470d8aa9029a 0xf94111821f16ba 0x2dac35187310c9e 0x194431b83db1502) (w 0x3c5c17485a504ee 0x13f418a85d0978b 0x6743b545d1828e 0x3be22e8c1470ba2)) (q (w 0x17445e28877118a 0x83c06a85a50f3e 0x39ec55445d18c3e 0x2dac18c8219042e) (w 0x1a8c17488b90b4a 0x212431b864f0ca2 0x2f166d486f68f3f 0x4fc0a387b90ede)))) (q (q (q (w 0x9dc017879f190f 0x281c0408e8c8f3f 0x1ee410a86f70b1a 0x1dba040cab116d6) (w 0x2040cec147033a 0x174446f88490f3e 0x20606a820f0c3e 0x15ba2e8cd07140d)) (q (w 0x83c040802f09de 0xa4c3998b648adf 0xf8428181710d76 0x23bc4798517136a) (w 0x28ea3cfcb5d0a5a 0x229446482e90966 0x13bc3cf49b5908a 0x1a8c39d8701136a))) (q (q (w 0x119c23186510e8e 0x35c22b8453068e 0x37aa3cfc45d014e 0x102c2b7879f0b1a) (w 0x117405380d7089e 0x83c06a808108ae 0x154c28b456f8c3e 0x1cec38085f30c4a)) (q (w 0x2a1c328874709ba 0x22a417484b311a6 0x15bc46f88cb1092 0x114c1f6840b068e) (w 0x117405380d7089e 0x83c06a808108ae 0x18a425340818c3e 0x1cdc02f8aa31b5e))))) (q (q (q (q (w 0x353a06ac2d905be 0x3c4a107c2db0606 0x93c06a456f98a6 0x83c0e88d4e81ab) (w 0xfa4156874e841f 0x18ca30fc90b11fe 0xb8464b86338ac2 0x1d0438e85c5095a)) (q (w 0x1e7e32889191502 0xab4512490b843a 0x204017890b0f22 0x31d406e8cb6936b) (w 0x26d64da846b0ef6 0x1e14512c3051b29 0x26d409f81450eee 0x26d661f87858102))) (q (q (w 0x93c6d74b658216 0x2d943cf86d298eb 0x1e7e017821d0102 0x33045b2c0d7129d) (w 0x1e7c22e89b50216 0x40437d47858f0a 0x26d4644c10b0f3f 0x1cfa3c2c785027e)) (q (w 0xb6c32882e10d46 0x1d2c4548bff00be 0xab444c80d511b6 0x1e5409780bf01ba) (w 0x361a3a5c7850102 0x1e1437b874b019e 0x26d608586f68e97 0x32e23a5c7850e96)))) (q (q (q (w 0x36a44858785935a 0x20406e8cb70c3e 0x1bca30fc74b005e 0x12ac25383ed095a) (w 0x187e067861e8de7 0xaac153850719c1 0x325c1f088ef11e6 0x1a8c38e8701123e)) (q (w 0x14b432887471972 0x187e30f8d869217 0x51461f8a630e9d 0x246230fc61f028e) (w 0x141c23184830b92 0xf9464b88ef1216 0x19443a3871d0e02 0xbc30b890b8a5a))) (q (q (w 0x187c64bc0810da6 0x51461f877a99c3 0x187e30f8ce11a1f 0x115c22e844f014d) (w 0x1ae433b891e99c3 0xb9417184af07ca 0x32e45408e230d46 0x1f9407988a50ca2)) (q (w 0x242c42288b110c6 0x20430b802f0c3e 0x41c3c246778e96 0x1d2c30f890b0cee) (w 0x19de0408617005e 0x34d41678bcd1149 0x1a440e282310e9a 0xfb439b88c914b2))))))) (q (q (q (q (q (q (w 0x29c06b84e9089e 0x19dc22b845d11ea 0xbc30b890b108a 0x2043a5861f01e6) (w 0x2ff44cb4677992e 0x23d65b2877a8f0b 0x265e07f80cf0eed 0x2d960a2813f0266)) (q (w 0x2f3630f80550cee 0xb2a64bc0cf0ef5 0x193c4ec820913c6 0xa5c18883db0d0a) (w 0x51c10e84fd0c6e 0x3cc09986d300ea 0x13bc5e68145192e 0x1d2c30f8677005e))) (q (q (w 0x1dbc51c8e1c8c3f 0xeb449084af1b52 0x22e443587ed1502 0x19de45486510d46) (w 0x9dc22e894b11f1 0x276621f80a69297 0xfb409a8931017e 0x12b425384a500b2)) (q (w 0xbc4a58a810cee 0x1d2c49186db1092 0x9845c0494b8c3e 0x336408b86b90632) (w 0x2484231846705ce 0x1fb407f86770f72 0x199435188b910d6 0x3cc4548e230ca2)))) (q (q (q (w 0x252c0868849005e 0x187c37b874b0c3e 0x84a08bc61f190e 0xb7c17082891bbe) (w 0x84e00581d3199a 0x12c241858d1105 0x1cc436d8e1b1b26 0x986328892307b6)) (q (w 0x12b46098b35087d 0x248c54082610db6 0x32dc10980a70c2e 0x4d449880bf019e) (w 0x20608b8081011e 0x16341ed8eb51501 0x1d040f48c948427 0x108435d87330c8e))) (q (q (w 0x13f448c82ab054e 0x1c7429688ef11e6 0x1cc470d87470e02 0x314405342618ca2) (w 0x3fc086821308ba 0x982109c0550216 0x98654083e107ca 0x2060408213022d)) (q (w 0x1dea109c4070b7d 0x38c15f461f9a02 0x187c658815d02c2 0x33021abc43506ae) (w 0x98422e846b11ea 0x1292040c0810da6 0x24346874261899a 0x19de182838c8c3f))))) (q (q (q (q (w 0x187e040861f022d 0x1d2e09f81450eed 0x32ba477cc5301fe 0x187c477811718a6) (w 0x29a479c1170102 0x15bc47988f586ae 0x45c040861f11de 0xd3c2c688868adf)) (q (w 0x2fc44c8f030882 0x248c09a89310db6 0x45c37b88cb011e 0x199404e461f8ade) (w 0x1dbc173865119b2 0x254c3ca80cf1a0e 0x21243dc892105ce 0x3cc08580ff021a))) (q (q (w 0x15bc08b861f0dee 0x1cf417287ee813b 0x1a8c1568d8f16f6 0x674740461f8ca2) (w 0x27608b856f013a 0x23741f48a630ee5 0x45e04e871b013a 0xf9420b82591a85)) (q (w 0xc645408e23157e 0x12d466c80f51b76 0x1b9c32886a305ce 0x12cc5e0419d9246) (w 0x194439d8b6b05d2 0x199604789308adf 0x1b9c5408b590925 0x35456d48ef9246)))) (q (q (q (w 0x252e085811691e7 0x22b40ce80ff0f79 0x213446088730fea 0x237408b894b021a) (w 0x45e04e871b013a 0x1c6a4a5c10b0e35 0x51c3de87731b52 0x27604e8117027e)) (q (w 0x21ec0678a291925 0x1614540845d196e 0x15a42c287aa822f 0x1ed43d687bb08ba) (w 0x15c477a4953896a 0x248c36d858510fa 0x254c44788ab08ba 0x49a08bc8f3022e))) (q (q (w 0x17ac02884338866 0x18bc16d82d904de 0x2a0474b84ad060a 0x45a028c6510dde) (w 0x36a4028809d1d8e 0x23cc08b8c3f196e 0xd3c4444051813a 0x161c6f388088bd7)) (q (w 0x1443c58765055a 0x27408b8da9187e 0xcec2118cf680a3 0x245451181178822) (w 0x24c433280dd0122 0x5442da405180a2 0xebc34648f3829e 0x2cfc55c85b107fa)))))) (q (q (q (q (q (w 0x393c7728d1905e6 0x1cec3a38725155e 0x226c44888550ca2 0x35244a7468d89ea) (w 0x2aec4ab49159ace 0x225c259868c93c7 0x119c77288951136 0x9dc4f1845d08c6)) (q (w 0x196e1fb865a8d1b 0x21a443882310da6 0x1a3433b856d10ae 0x1c941ab82c1122a) (w 0x2742c380510e8e 0x7b42c381d48cef 0x19dc12782d905be 0x3b4233bc051013a))) (q (q (w 0x2d742fd82ab0a66 0x1d1c47e85c714fe 0x1f72346c6510d46 0x2332028c0510cee) (w 0x17ae02584410bd6 0x1a4233bcc3f0f0d 0x1fc4685491581ba 0x23340258441087e)) (q (w 0x2fc34849e38096 0x12c470d89e31453 0x1d1c54086db11fa 0x29c22e803f1246) (w 0x45e08b8bf0966b 0x2cd602889151669 0x386c4f180bf1335 0x2a0436d88fd0962)))) (q (q (q (w 0x117401f89230e8e 0x2cfe61f879293c7 0x8824f1c9e3014d 0x19944f142218556) (w 0x1f224f1cb3500a2 0x2cd60a6814f1582 0x2114464821b1259 0x2de41aa801507d6)) (q (w 0x19bc3668b35152e 0x10fc1b7848b0912 0xfae0538d930882 0x21dc30f8c3f0f35) (w 0x117442786cd8ff2 0x30da54bc4b1095e 0x18c25accc631b52 0xb8410d8a6f1c42))) (q (q (w 0x1fc7398a2b125a 0x8c45ac813500ea 0x1cdc54b8daf0b0a 0x12b455d8aaf0e1a) (w 0x12bc25883eb017e 0x2a043a388fd1c36 0x1b2c36d86370d0a 0xbc053845d1246)) (q (w 0x1ac21f5c591007e 0xf5c1c78b7901ee 0x161411888831582 0x211446481c51b5e) (w 0xfc1f587e510c6 0x248c36d86cb0e6e 0x12bc3a388fd1c36 0x29c22e8a810962))))) (q (q (q (q (w 0x123460243eb805e 0x7145158ac105c2 0xa9c5c04a97895a 0xb845accb3d0e82) (w 0x1d341eb862f0d72 0x161452c8bf11076 0x20dc3e4884f01ba 0x386c55d802f013a)) (q (w 0x12bc256874711fa 0x1b325e0ca810962 0x2cfa366c4b1095e 0x2a5c3f488670c3e) (w 0x1b3406e8a590462 0x2a0425784b11782 0xbc557870d1576 0x13a43f546cd80a2))) (q (q (w 0x2f0642385851076 0x7146128c3f1d21 0x1fac59f4bcd967e 0x2a5c59f46778cee) (w 0x2f045e685850cee 0x338452c83ed0462 0x278c1f5846b01ba 0xbc557870d013a)) (q (w 0x8c454b467780a2 0x232406e88d114b2 0x2aec54086cd108a 0x2744f183eb0cee) (w 0x1440178aaf0e1a 0x187a1f5c09d0b0e 0x2fc6aa8d930292 0x4bc30fc9230db6)))) (q (q (q (w 0x1bbc27884b1095e 0xfac3e586d30ca2 0x19de1f5835700a2 0xfac33b845d11e9) (w 0x161c04e43eb80a2 0xf5c35c8b588cef 0x18c443e841505c2 0x156c2b08585143a)) (q (w 0x12b41d681c509ea 0x2abc54088a70e1a 0x228442c868d115e 0x20fc45288a30fb6) (w 0xba366c45d1156 0x29c36688f58b0e 0x1441f586cd813a 0x2adc2338a9c93c7))) (q (q (w 0xba43468b6b16ba 0x245250ec6510d46 0x278e02889e30cee 0x2e0476886bd1c31) (w 0x2dac25c8b5d0432 0x1944351845d1502 0x145235ec9230db6 0x39d42fd8cab061e)) (q (w 0x18bc31885c50ac2 0x1944398845d05c2 0x14560e28aaf0e1a 0xa9c15582170489) (w 0x2cf43a08a2b059a 0x22bc45381c50a2a 0x2a0432784ad0d7a 0x1f6c45088590c6e))))))))) (q (q (q (q (q (q (q (q (w 0x91622e85a5107e 0x21643f78b071cc1 0x91447a4a978fb6 0x9164528277014e) (w 0x86455481ff152d 0x2d7425c8319042e 0x1a8c45082e916d6 0x193c3a387010ca2)) (q (w 0x23d654083ad0c6e 0x283632886a31419 0x5c4515830f13ed 0x7141c182930462) (w 0x1e2c1c1c0d7052e 0x22bc4538a0d055a 0x9dc54084ad11ea 0x188a47ac8a50b4a))) (q (q (w 0xc645c085f71b1a 0x1a8c1748b6b16ba 0x17de23386510e76 0x379c3e38da90ec9) (w 0x229c515838305c2 0x101c52c82310e9a 0x1f7467085f7115e 0xbc47a8c5d01ba)) (q (w 0x20fc3ed88a110b2 0xd5a1c1c09d048a 0x278c12283830cca 0x14604e805107d6) (w 0x308c1c6805f17fd 0x1a3444f43eb945e 0x364c44a87d71136 0x1a343764665887e)))) (q (q (q (w 0x1b1436981490d42 0xb6c02b89308d1b 0x278e39a8df891eb 0x14254bc92f0ad9) (w 0x28a433249e393c6 0x1cc470d89230db6 0x24c41f6802f0ca2 0x2a72332c9e300b2)) (q (w 0x21144688bb716ba 0x1a344ab4a298fca 0x12b425284a70cca 0x1996028802f1502) (w 0x21144258995108d 0x1a36487862305d2 0x2f0c22985f3159d 0x23643cd84f501ae))) (q (q (w 0x12b434688d111c6 0x115c25584a707da 0x1c04328873b0d46 0x211a2f9c7470e4a) (w 0xc9c28184f5143a 0x26564f385af029e 0x22f443787f10bed 0x140c51445f79096)) (q (w 0x17dc2d78995064e 0x1a8c233890f0d1a 0x1d1c39286510e76 0x3ac451388d88d1b) (w 0x3a2a487c8d111c6 0x12b406b8ab705d2 0x1a341f684a519c2 0x17cc1c3890f0bee))))) (q (q (q (q (w 0x29c2358aaf0e1a 0x278c017866508ba 0x17ce04e858700a2 0x1e443cb8a090f25) (w 0x2fc06b89d88bef 0x19961378bb281af 0xab42fb80d70d21 0x12b42528a0d07da)) (q (w 0x248c36d80511502 0x2abc38687470e4a 0x29a06bc9e30be6 0x278c06b845d122a) (w 0x3ba06bc09d0b0e 0x28a21bcc37906fa 0x17ce19080a7069e 0x33d43e986bd1075))) (q (q (w 0x52435e45f78642 0x17dc1ce89570f96 0x10f4190836f0be6 0x1a8c39886db1c36) (w 0x121c32889231502 0x19dc01780a708ba 0x129c1f6840b15b6 0x14406b85a5094a)) (q (w 0x17de06e844e8be7 0x115c22e80a70816 0x35c56d86779502 0x17ce2f984ad00a2) (w 0x29a42b68d5101a9 0x16409a40d5849e 0x29c21f80bf094e 0x35420589230db6)))) (q (q (q (w 0x2832346c4a507da 0x1a340a9892f0522 0x117436d843f017e 0xfb420580a71246) (w 0x17cc06a8a2f094a 0x19da148c05101ae 0x17cc06a8291095a 0x2742c3805101ae)) (q (w 0x356086878480a3 0x30ca06bc45d014e 0xa46028810b06ae 0x42c2f9c357129d) (w 0x43c148845d00a2 0x254c366429180a2 0x45a33bc291013a 0x19dc346c0dd0b0a))) (q (q (w 0x1f5233bc09d1502 0x1b4c2f985690b0a 0x19dc07f87dd0dda 0x220a33bc09d00a2) (w 0x1a3405346cd871e 0xa4404e867708ba 0x1a362c38a588cef 0x8c414b8cbb0515)) (q (w 0x187c55f831912ce 0x12fc17384ad0d46 0x1bec54086510976 0x43408187cb0da6) (w 0x1454401428b81e6 0x1cbc3e586d3038a 0x19dc14580508a2b 0x10d406a428b8522)))))) (q (q (q (q (q (w 0x19dc145805101ab 0x19dc148805101ae 0x1034085835681af 0x1441278a7d1616) (w 0x28b2145c73701ae 0x1eda148c95701fe 0x8c407f8c631e02 0xa4428a8daf0c3f)) (q (w 0x12b40798abb0e6e 0xbc1228a81096a 0x2742c380a708ba 0x91614580d700a2) (w 0x3741ab861f14b1 0x23bc25a802f01e6 0x91402880f301ba 0x161c14580d70706))) (q (q (w 0x43c0284245813a 0x1a8435e428b848a 0x2cd44ab87cb0d8a 0xa4624380f3021a) (w 0x1a343a68c471a25 0x12841f6843f017e 0x12b428a805d020e 0x3cc3a38a810db2)) (q (w 0x9141488b1108ba 0x35c04e80510b4a 0xa2c01780a70e6e 0x161c028824501aa) (w 0x5143a74051813a 0x33c53180d7828e 0x144083c12f1a1e 0x42c09f879e848b)))) (q (q (q (w 0xa4602a8b648517 0xd3c1e5838f0e5d 0x1b2403a808d0faa 0x3464b87490266) (w 0x1b4c3ee8147028a 0x14412282910be6 0xe0e09f86fa848b 0x41c14885158206)) (q (w 0x346a028c051048a 0x320404e410789ea 0x14438d8a6300a2 0xa4647a83ea848b) (w 0x4ba30fcbbb1a25 0x8c41cd467781b2 0x1af668e8d3e8d1b 0x26023a6c09107a1))) (q (q (w 0x74c16f4785821a 0x84e2f082128f3f 0x23be19683290895 0xede19f83b71761) (w 0x32c414a80cf057d 0x5840ae8153125e 0x243e02c813091eb 0x263a1bdc37b06d1)) (q (w 0x2456664824f0216 0x24ca027c04f00dd 0x43c5ef406f82f6 0x259e06d8b4892a7) (w 0x4ba4c0c2351265 0x344683498f8936 0x276670b82cc932b 0x25a24f1c1bb1845))))) (q (q (q (q (w 0x16f24b4c8e711de 0x282630781b514a2 0x2876197832d148d 0x22ba513c10b14c5) (w 0x28a646c888d1946 0x114a528cd45115d 0xda454ec0270046 0x374498845306d3)) (q (w 0x2b3e3f58c7a957f 0x13844428d5d1d31 0x2c1e0a3876095b7 0x1db259ac1470ec9) (w 0x36a45034b3d828e 0x2d261ed88de967f 0x1f0a5acc1450f25 0x1fb445c841b0ad6))) (q (q (w 0x28ec6f48625034a 0x29dc1748b63176a 0x1be4356838f0922 0x1bc44be86ef0dc2) (w 0x3a02378c4e109e2 0x36c49747c387b6 0x395c66b87ca94ef 0x3c540a380d10eb6)) (q (w 0x138470a8b2a96cb 0x29454e87d49657 0x134c1de8a6f1b52 0x85426b8c8d1252) (w 0xce419d84d294df 0x161c5378ca896d7 0x160c5378ada9767 0xbc5d98b071dba)))) (q (q (q (w 0x124256dc4e10b0e 0x7141cd855f0fee 0x1d0c3708697071e 0x2a7404d469789c2) (w 0x2a740688cf68e87 0x168c56780a5003a 0x762c18ca9042a 0x36a45fd8bd70fb9)) (q (w 0x229c0e2867f0eca 0xfb41dd83bd003a 0x160c4948ad109a6 0x2dac26b84ad191a) (w 0xba42c3802f15b6 0x34405b401d89c2 0x17143078b051c9a 0x1cec18b8623052e))) (q (q (w 0x335c39740b78d46 0x2cf40a28da90f26 0x160c56883ed0fd6 0x2b6c5b584d7095a) (w 0x194405b467f803a 0xba410a822d0456 0x160c1b440b789c2 0x134c1de80b7014a)) (q (w 0x1f8476e8453084a 0x19fc4b58b3501a2 0x2dac26b84ad003a 0x2961f687ea803b) (w 0x4bc09980ff0e85 0x29456840b781a2 0x12b446c8583111a 0x7600e88af16d6))))))) (q (q (q (q (q (q (w 0xda6270817b0d05 0xf4c1eb8b6315c1 0x2aec356897d083a 0x138431b8aaf09ba) (w 0x1a0e2a48bc88cff 0x2caa3a1c2e91c91 0x26e420247f785d2 0xb2c4a48622880b)) (q (w 0xfb43f08e809293 0x2e5254ec7eb0ac6 0x1fa446988d707ae 0x3c2a567c6250a0e) (w 0x158c1f688dd0fc2 0xba43128acf0fd6 0x1ab44be87431c1e 0x13841608637155e))) (q (q (w 0x2b3e00e8c59095a 0x19fa56dc01d18b1 0x18942d288d3153a 0x2a762708aaf12fa) (w 0x4b4595c07f0e5d 0x5143c980d115da 0x189454e85630ade 0x1384557897d05d2)) (q (w 0x25f43a18e0f140e 0x12b43fb8aaf01e6 0x138456785f1003a 0x25f456b86228adf) (w 0xd0417484e1155e 0x12b4568842509a6 0x74567856f16d6 0x2a766d4872e8adf)))) (q (q (q (w 0x294a3e7c0dd0f9d 0x14842dd4a539b06 0x2b6a567c44b0c16 0x37ac46f456f8ade) (w 0x22da00ec01d0ade 0x22044dc83ed0fd6 0x1fde57f87f68adf 0x10ac24284ad01a2)) (q (w 0x315a56bc01d16d6 0x2b5e56b887d0b06 0x1e1c3a181450751 0x22c58643a989c2) (w 0x373c3e186f08e87 0x11dc2c183a918ae 0x16942568ad70be2 0x24ba378c01d08ae))) (q (q (w 0x4b42de807f010a 0x252431180f30b8a 0x2a0434c897d166a 0x33543fb82e9155e) (w 0x138422b873715de 0x1bc400e842b095a 0x16f4327868c8fef 0x161c2e286f9005e)) (q (w 0xba40a285a709e2 0x1e1c44283a90b4f 0x1bac3f543a989c2 0x13743c985c50d1b) (w 0x1cdc17484e11592 0x11dc37887370752 0x12b400e84570fee 0x229c2d38c568dd7))))) (q (q (q (q (w 0x12b41d486eb0f16 0x743fb847708ae 0xea627086f10e6e 0x2bba2d3c29d1551) (w 0x29646c8737014a 0x29444685831691 0x10ac25688af111a 0x1e6a052c3a9003a)) (q (w 0x12b405284771592 0x138400e83a908ae 0xab40e289ea803b 0x1e1c44282e7026e) (w 0x2964458e170f56 0x13843f588eb0f6d 0x113c06e8a468753 0x2abc37183a88dd7))) (q (q (w 0x291431643a989c2 0xfb437546f18b46 0x13661af84d88fef 0xfb434d86e71b75) (w 0xb9c0e287e1059a 0x385c3d58885014a 0x38d422940a590fa 0x1a6e55f80dd0226)) (q (w 0xb9c14f813f0631 0xea445687af104a 0xce434d8b910d46 0x2dfc37584d507da) (w 0x12b405285830e6e 0x13841608587005e 0x235c5568792814b 0x138449187eb0dea)))) (q (q (q (w 0x27ae56487869293 0x3cc4a38a459d0e 0x21f455786e30926 0x2522556c4e1095a) (w 0x31745644abf895a 0x2d6256bc4e10f16 0x12b456b8abf0fd6 0x4b4595876c957f)) (q (w 0x2dbc07983dd06be 0x1fac37188b70926 0x2b6e27084ad155e 0x1fba05bcedd016d) (w 0xc6428d821705c6 0x5ec593846307a6 0x229441284f1053e 0xd1c56d87db115a))) (q (q (w 0x248c37a84ad1c1e 0x1d1c38086370d5a 0xd7c5954aed89c2 0x3cc5b78b3d025a) (w 0x12b43f58493116e 0x85c52e4b0d89c2 0x9f403d80790432 0xa7c0bd836913ee)) (q (w 0x229c4528825038a 0x2bb458688a1115a 0x2abc31b86e30d2a 0x34422980b71c1e) (w 0x1bac1f68aad157e 0xbc05285830e6e 0xb0400e84ad0b0e 0x4fc0ce40a589c2)))))) (q (q (q (q (q (w 0x1f4c43e87ab110e 0x2de270887f10a2 0xea231bc4e11211 0x2dc31b87e107da) (w 0x1ee2484c0b718ae 0x1b8c65180f507b6 0x2d62556c4e1155e 0xea455683ed0fc2)) (q (w 0x2bb609f87ae955b 0x2de05b8909155a 0x242643e8dbb0f55 0x2de05284ad016d) (w 0x2dbc1ae81811489 0x138426884ad1102 0x12b43f58dce948b 0x1344267840507da))) (q (q (w 0x60456b4405948a 0x10144518b6f06ba 0x2dc26880a5095a 0x25340174405803a) (w 0x221c445890b1d12 0x1fc3ea490b89c2 0x3440c0812d06be 0x242c58381450f0e)) (q (w 0x1b8c37a849301e6 0x220c5b78aaf1246 0x185c25684351102 0x114a485c4e109a2) (w 0x242c55f80d115b6 0xfb405b80a5003a 0xb0420287370dd6 0x1852052c0a518b2)))) (q (q (q (w 0x37c5d140b78672 0x185610e8316880b 0x148e06e852308a5 0x1f1c22982711839) (w 0x55c4cf82130a42 0x6d4305898b0a46 0x1a6c73241578bb6 0x262c2ed81570e6e)) (q (w 0x7405282c1016e 0x1cdc3af85bc82af 0x55c5b785431406 0x182c6c1898b0582) (w 0x29600e80a50bb6 0xea41f6858319cd 0x12b422b8a811cba 0x10ac05b848501a2))) (q (q (w 0x55e27080a50582 0x12b40ab84370f5d 0x55e27080a508ae 0x291a109cca10f0d) (w 0x1fac2af83ed09e6 0x2d640e28213071e 0x115c54082c11202 0x1384557870d095a)) (q (w 0xea476e80d68753 0x115c2c3802f1502 0x1384256856f1202 0x55c052801d09a2) (w 0x228c4808ad68753 0x12b40ab84d10752 0x1ee20abc0a5003a 0x39741ed83a9827e))))) (q (q (q (q (w 0x2b4a21bc4e11502 0x14863db88d3043a 0x148e22b84ad086d 0x27aa2b7c0a502ae) (w 0x115c5408e8107b6 0x30c4480469b89c2 0x55c05284ad0d36 0x55e00e856f09a2)) (q (w 0x15be2a485871805 0x9ac37882510c12 0xb042c18737133e 0xeec00e85db0f8e) (w 0x2940ab842b09aa 0x193c34b89d88c13 0x1a5e0e286f90dde 0x1a6e2708e9f09e1))) (q (q (w 0x2422290c6970a41 0xfb4475849101f6 0xbc2c587370b76 0x1a6c37786e10a42) (w 0xb8423b84570c12 0x55c2ed842b0f8e 0x1384256801d014a 0x1cdc75b8cfa81f7)) (q (w 0xb042c1856e8a43 0xa7441282971abe 0x13c437c86ad0e7e 0x12b422b87af0272) (w 0x176c21587c705c2 0x55c23b878b003a 0x14822b7c4e1014a 0x22a410e802f0b16)))) (q (q (q (w 0xa5c14e88250ade 0x13c437c86ad0e7e 0xb8422b84ad1322 0x742ed842b0f8e) (w 0x11dc3c587af0272 0x1384052815701f6 0x12446c586e881f7 0xfb414b838f05c2)) (q (w 0x26ec45b878f1312 0x2dbc45188811372 0x11dc00e84ad01f6 0x1384052815708e6) (w 0xcd419b84d2803b 0x7468b8a1c814b 0x1d0200ec4350582 0x93c4f740fb89c2))) (q (q (w 0x3740bf41579546 0x22320bfc24f1dc2 0x149477e45219b72 0x5ec3ac45258896) (w 0x3a1c109456f8ed6 0x1fac22b8b708c13 0x20ec4238edf1502 0x24bc4e9469789c2)) (q (w 0x65406f8a668d37 0x251c55f86088dd3 0x124c07983ed095a 0x2bbc1f68aaf0dc6) (w 0x160c39b8929095a 0x115c3fb46eb89c2 0x1cdc2708a81150e 0x2d9441d8847071e)))))))) (q (q (q (q (q (q (w 0x135c00e884f095a 0x115c53746f18b06 0x20843c38213195a 0x2d12109c4e1095a) (w 0x2bd433f846503d2 0xdcc46c88b50f26 0x2a0470787eb12fa 0x17c42d284e1155e)) (q (w 0x2b4422b8a808cff 0x164433f874187da 0x161c256821309c2 0x24a426983a516d6) (w 0x4044a385830e6e 0x84e37586f109ae 0x1f3c12780dd0c4d 0x24bc6d480d68cff))) (q (q (w 0xc0406d8b2305be 0x84c0988bdf025e 0x161c08089470cfe 0x1cdc37586f116d6) (w 0x189a109c4d70b06 0x7a4343462799aa 0x2ae431182470a6a 0x17bc2e282570bfa)) (q (w 0xa0411880ad0b7a 0x25f439886491266 0x19443a3829f02f6 0x20240ab8825155e) (w 0x169425688ad0b0e 0x22bc3ed88a11252 0x55e27088a5107e 0x11a42328b631c15)))) (q (q (q (w 0x1e2c4b58cad1592 0x13843ed88a110b2 0x19fe0808946848f 0x19444be86a3048e) (w 0x91e270883f155e 0xc043028bc705ad 0x189c3418e830dfa 0x20941278a7d1546)) (q (w 0xeec2c38809048e 0x55c5c384d3074a 0x24a410988af107e 0x7425685830e6e) (w 0x6ec16e415789ae 0xb7c59181308427 0x16e458c811d0602 0x55c728858b0a4a))) (q (q (w 0x1212123c01d09ae 0x91c21584858cfe 0x135c0ab8e5116d6 0x36a43bd4247803a) (w 0x252406b81450a4b 0x121433f867b0c12 0x91c4948aef07da 0x742568e5116d6)) (q (w 0x373a123c15709ae 0x25044fd44858dca 0x221c4108787028a 0x414218462789c2) (w 0x4140ac468782b2 0x11dc5c686868dcb 0x2cdc2858965077a 0x135c1238e511626))))) (q (q (q (q (w 0xb62343c01d02ae 0x6ec24246e58dca 0x11dc313810105ba 0x1ba4017867b08ae) (w 0x1a1c1f685b90dca 0x91c2c584f31ca2 0x12b400e815709ae 0x634146448589c2)) (q (w 0x56233dc24f1a9a 0x1a1e0ab84d7167e 0x274c2dc8b610261 0x121408e86870006) (w 0x135c0ab801d1ca2 0x365472844858b16 0xb7c59f892e8b73 0x1a1e18081311646))) (q (q (w 0x144d285450a51 0xc04343800306ca 0x2e1c1a085b9023a 0x188c67645b99ca2) (w 0x5c4104868112fa 0x28e42a285c50a52 0x33546d480090b76 0x4bc34d8075088e)) (q (w 0x13840178b870262 0x15140c78528888f 0xc042238365000a 0x16e46ca82e1023a) (w 0x134c1a08e51170e 0x91c2c584851252 0x55c26b801d095a 0x2ca208ec15718b2)))) (q (q (q (w 0x2f3c48680950422 0x74728858f0202 0x47626b8157023a 0x35920abc1d302a9) (w 0x10ac568418f9e2a 0xa7c5324211884a 0x232c0bd882e848f 0x2e340da8d52888f)) (q (w 0x1a5a217c425085e 0x24043f04485827e 0xfb424287a509a2 0x12b442687eb031e) (w 0x121641d88471086 0x134e42387370d19 0x1be4170829d1b15 0x11dc27887c70f02))) (q (q (w 0x4fc25684570856 0x38ea26bc4e10f4a 0x176c40d84d715ba 0x2dbc4b287c089af) (w 0x176c26984d709a2 0x210c08e84ad090a 0x121600e883b107e 0x2c9a269c4e10e8d)) (q (w 0x174440244d789c2 0x182472e8e3901a2 0x16e6270888b110e 0x10dc74484570fc1) (w 0x1fac1f686510dde 0x346a2e8cdcf09c2 0x12b42e846098376 0x1b54559812e8ba3)))))) (q (q (q (q (q (w 0x2abc3718ca301e6 0x138425687eb07da 0x1a0609f87b68ca3 0x315c14f85d10ca2) (w 0x12b42dc811d1c02 0xec22e8c583090a 0x174441086878b06 0x85469282468ba3)) (q (w 0x357472e8b270e8e 0x138444588211106 0x13843a087ea8d1b 0x2b423186b08d2f) (w 0x14cc278807b00f2 0x1bd410489330502 0x1aac481868f048e 0x5ec18e86a30d4e))) (q (q (w 0x2a2353c4e1053e 0x168c64e876d036e 0x12b435382150436 0xbc1de83bb074a) (w 0x235c27088b50fd2 0x1b5625686971192 0x344372ca230265 0x1fac32883ed13d2)) (q (w 0x1b54328c681095a 0x21403f8a968d03 0x1d940db8a7913b6 0x85410d85a3193a) (w 0x22b4452813f0d4e 0x1a0445087db0f5e 0x1a3470783a5090a 0xeec05b8587005e)))) (q (q (q (w 0x47439b8b7f09aa 0x6de27085d1095a 0x1e8c416813f0d2d 0xbc34681b7104a) (w 0xeec25680b70b0e 0x174439b8b7f09aa 0x20820dbc4e1023a 0x1a5c6e745b98b72)) (q (w 0x1944576468198ae 0x16e408e80b70d02 0x12b424285d1036e 0x12b40db85b90762) (w 0x6dc512811c836f 0x138454141b7890a 0x16e666a812e8763 0x2dfc2dd892b14a6))) (q (q (w 0x12142c3858b0e6e 0x4740db80b70bb6 0x24ac2dc8a088ba3 0x323410885b98b76) (w 0x121405b85db0b06 0x10ba328c11d036e 0x2140ae442f8856 0x8bc0d980a300fe)) (q (w 0x281c28f8d291abe 0x174432885b90b1e 0x176c3e3830305fe 0x121421784d5077a) (w 0x1f1a117c11d036e 0x1cdc108899f1cda 0x4740db85db090a 0x34a475343bd816e))))) (q (q (w 0x10943e38303085f 0x6d415b83bd159e 0x8bc23b8d831316 0x4740db85db090a) (w 0x24bc082811e845f 0x282450184d901ce 0xe4439b81f9133e 0x182c2a1854715ce)) (w 0x176c182898912ca 0xc144c48b6f09a2 0x8bc26884cf0b42 0x39e08e8485036e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,163425615864559321056148537350),(2,1026919682631073927),(4,1026919682631073931),(6,79174099320848),(11,10847144907794660253719),(13,487301631484064890391735115939970007236679),(14,8966113035201688485947),(23,11677712430),(26,1630361895557636173),(27,761192459397087372),(30,128103306305670),(37,12618090910408166268950),(39,774704908217745549),(40,9150620989088540336222),(49,132502762168459),(53,9003105606939157643476),(55,11437526317883374059567),(56,66498447057536491931697290),(64,5030631862444457987391903245254688),(65,136354006221005),(67,6494042137350181625991),(68,1121523865061097589),(76,13892706350),(78,9150666050926625734750),(80,96723363809133159824875552),(82,138553297944771),(83,14362820694),(91,121510666248348),(101,117660227911766),(105,1040432681274515591),(106,986406528176316550),(107,10201727009),(115,73450397984372232077983926),(118,15053106169082238591042),(125,4026925088),(131,109412029908202684592807978),(139,73148498570861901555875974),(140,927840490828922958),(141,5792975779010389852296),(142,76171292748756839694975170),(144,777502516148421481818412220463),(149,84672462856327),(164,9262120995),(169,106663836205190),(170,106664104640646),(171,873801143792525446),(172,15234842758),(173,14905419600110310195234),(174,106663970422918),(175,106664238858374),(176,106664775729286),(183,1026919682631098536),(191,1094501717473976503),(192,8412683683694915371161),(193,8929075414271926919334),(194,11745312913),(196,788223404620783751),(199,837753101695549498),(203,819750800968704134),(204,1035923583082487942),(205,1035927981531652230),(206,2292159901633610199596233245589533),(209,490066093753129244513101901416082075967560),(216,12618090910408166268998),(218,136905573990569),(229,2150183021712667094620374800023562),(230,10994736881380184383498),(234,95669055742090),(235,102266125508746),(236,102266259726474),(242,25942769225122153478127861994331950864809295323162),(245,97318457401482),(263,76472970648196653763477643),(264,69521389057112788866498754),(265,846779546229489707),(272,1441218403963764753),(276,9187577558973266985127),(289,11289668611578937106450),(290,9150620989089882619998),(291,127248408177052279909048358),(296,102266796671155),(297,133053122248883),(298,133053390684339),(304,1139531116342124698),(314,1094498966950027442),(322,465521978879489530049099808910),(325,102814740168737),(328,599229174639565999459250823302),(336,109411771653779054783848495),(354,11142099159290017587238),(373,11585118260682304167978),(381,2515266397298923014271456770277404),(382,64684505060910222651138134),(408,14794739153262386675778),(421,1089998668676251814),(427,1117010917369921670),(428,6937391252185562137352696987500616),(432,1040450275608486038),(433,8929206034605582499975),(435,977398780709625990),(436,463901001343385614),(437,1035945575462789254),(444,7416487435122425118868),(445,1049465170840576134),(447,9187577548526832779416),(448,1103501219409182857),(449,85771169087521),(452,2028466291749516073564784185065478),(454,7158183480143924772998),(456,1139544862250991788),(457,8929061902373466005673),(459,12175256455500821782538),(461,11585037196439035723823),(463,113263389532298),(464,119860459298954),(465,13893197963),(468,131951865233441),(472,50583642456090),(473,1094502817254269082),(474,14832722075),(475,8929291605748087439565),(483,7890714018136336792444254701240335),(486,36574286111356581564579872),(490,123314603015258981706301506),(501,73148092724463036754247814),(511,626472924550667999259517182118),(512,282280555275775397087943393298),(513,6937420966373282454330931436748870),(514,972895730502393991),(516,76473524235186243129000075),(518,119861130461395),(519,133055269994707),(520,133055538430163),(521,133055538446547),(527,563001636373856285),(535,76473745663674068514472104),(536,6936786505969716887692),(537,74054823978158554413744268),(539,1080977170736316504),(547,8855473083357954695207),(566,2434136767347830231678982132613144),(574,101167352135833),(576,136354006220952),(577,20605488388512722794080813832794030112),(590,118207634554904),(593,8117553796209653702795),(609,2515266406971510306941989988876316),(610,9335079443522806939842),(611,8412710713539151020189),(617,420),(619,66524144861216),(621,9298145413631751454874),(622,68727262109756),(623,871585959134056323021737222176),(624,95),(625,284758551601751309691830812694),(626,57491443542417847953778846112267059206),(627,34760565381070958293868591),(635,194620672491619),(636,194621209362531),(637,194621209395299),(638,4464621029226762141752),(639,1982691),(650,986373539807412257),(656,1135020366264647741),(657,1080985421168099484),(658,707148714112761880),(669,931039717331005828323848421448),(670,297137347494716228791800496162),(671,13282196226605859799080),(677,626472924476808980763803721880),(678,1080992019110232232),(679,1117020816129196200),(680,1117024664621220008),(692,4243215057748501389391),(694,9334894772295564476554),(695,8486322008206566809616),(696,1261591),(697,277331515939561726010775109666),(698,2515288693821595256373964144181282),(699,13429788193594314162220),(702,76472675581359017757655214),(703,131957301805227),(704,138554371711148),(716,4464621024278556901408),(723,52174511276858908223245561588657487897),(742,9187564044322335940742),(746,13724918087124272185396),(747,13724936101522781667380),(748,13724936103172250435636),(756,9335169527061367193780),(757,6937183316948720518830955654995990),(758,9298262511619103187123),(759,9298276039463032750258),(761,1116993322163945558),(763,118761685926071),(772,13356212883732445225039),(778,1441214007192518703),(783,9335151500564874297500),(787,594273485251992125911155195951),(793,1139544860908814445),(795,9150666037730405482528),(796,14351864145614343323654),(797,14698127502),(798,14499438098204019736582),(799,14315123789751604543522),(800,2312442300355490579888528234397714),(801,14942159955973048975366),(802,15089733908562725388294),(803,15089887040847405711394),(804,3449143),(805,3481969),(806,232760536037143348928926007322),(807,3547451),(809,3186959),(811,3318031),(812,3186967),(813,111829881547431942942285874),(815,3186971),(816,10470162465),(817,3318043),(818,139102986346675),(819,3514653),(820,14499591230488700059682),(821,4612194984015730294826),(822,14794739135668052885538),(823,14499591248083033849922),(824,3187043),(825,563001636373790749),(826,10884029392041627942946),(827,12282183815),(828,2150183023526277184971203076702218),(829,616567590331079147607972741289),(831,118210050629785),(833,1121528812863414441),(834,3547439),(835,127005807468598),(836,963869287847886934),(839,3383607),(840,73148498426729119146492038),(841,3121473),(842,3547447),(843,38219666106972866089501642702337990688),(844,3416379),(845,7158178969397471821958),(846,14020088512500852293692),(847,133057014022223),(848,9262121027),(852,2089335797133173826439968242941962),(854,3547457),(855,423369154989801494),(856,2028448957264014187361744988487686),(857,3187015),(858,14647165200672710262850),(859,3318091),(860,14942313105852063088706),(861,15052993570294320398402),(862,76171477315281164759916679),(864,3187019),(865,12212194965348715659298),(866,9262121061),(868,3481935),(869,3514703),(870,8486430074260350001227),(871,3187027),(873,126453099315302),(875,3383639),(876,3449175),(877,3514711),(879,309519165923802810023391125536),(880,3383643),(881,3416411),(882,1035946125889749142),(883,3514715),(884,8966158069546815512711),(886,133050169081970),(889,542278793642907660631004151830),(890,3514721),(891,131950657454192),(893,85771169087516),(896,3449191),(897,1121530463137489065),(901,73148092724462484783751307),(902,3416427),(903,134702725243050),(909,136348703965304),(911,8966104026902922125513),(912,34154183757651457591156758),(913,3416435),(914,3449203),(915,1085495068377850032),(919,9262121066),(921,15089945614031377539106),(922,14429905050),(923,1884387),(924,1859759),(926,544992735825428536),(927,175925887434777),(929,11745239067),(930,1139544311555596466),(932,3473502),(933,10470228001),(934,113813011087499),(938,136355885326525),(939,1072111691360620170398830813226),(948,15369109617),(957,83572145831960),(962,14698537099),(975,842270998598467723),(976,133055538471123),(993,131951596527649),(995,9335151499467107565724),(997,102263843504186),(1000,1026919683100868776),(1002,113258959781966),(1004,963873134997454934),(1006,119856029548634),(1008,118761685926041),(1009,7822338331541016494214),(1011,1441184320109936669),(1013,481935743771099215),(1015,2454431560583041301546289728946210),(1017,117659959247000),(1021,1135006073687965820),(1023,1139547609419415733),(1025,423371354281426970),(1029,9298280542513306992820),(1030,8929061902373466046630),(1033,12282175630),(1036,279804675123363607700318855202),(1054,963872582959571002),(1139,1094495120471548102),(1140,13429788191944845393964),(1142,136355549659256),(1143,14497276099),(1144,1121529912375042229),(1145,203417369329699),(1146,1116999372497830022),(1147,119856432029786),(1148,1117024659184681049),(1149,1139544862318100653),(1150,3449209),(1151,36574175471422334782791712),(1152,8412692696941886718105),(1154,13872496542763753201752),(1155,544999332895195192),(1158,11745312907),(1159,13624361099),(1160,3481959),(1161,4243233078744483151910),(1162,8966085996559346000006),(1163,819754099772031030),(1164,4464634545523806421080),(1165,100615380738099),(1166,11142297321521979711530),(1167,1441214006924009504),(1168,1080983767806247005),(1169,3506270),(1170,1080949679992578107),(1171,13892788359),(1172,133605831188693),(1174,11142315338119512449038),(1175,106664641511558),(1176,118209782169742),(1177,1396182408629731366),(1178,1441220604195176496),(1179,9298276039463032791218),(1180,134706416500947),(1181,139104596893867),(1182,2213875027614258954266),(1183,1121523864993988761),(1185,1139513522008596634),(1186,14429659278),(1187,14429667481),(1189,1116995522328051832),(1191,117657006293078),(1192,100065155137582),(1193,120409543901371),(1194,28413151371729298268962848),(1195,138547727220860),(1196,837755852756664378),(1197,1139531116141191322),(1198,14429569159),(1199,963850044447998038),(1200,3481903),(1201,14698004619),(1202,9187505488733838868674),(1203,14429593735),(1204,601708682971479263127449272524),(1206,16980418780),(1207,100064820248630),(1208,113809789468811),(1209,3800452647788931833870),(1210,1117010367546572857),(1211,1040432131183337622),(1212,76472970792326687528386754),(1213,1117010367546597430),(1214,3416445),(1215,113811198754843),(1216,11437526324480443850790),(1217,13893066891),(1218,133606032556210),(1219,14315123807345938333762),(1220,16980418748),(1221,1139547611231617208),(1222,16309330098),(1223,121510733439126),(1225,120409073827982),(1226,118209245290641),(1227,6752206471942394576920),(1228,102814740168794),(1229,96217603424395),(1230,14430003350),(1231,1139547611231699122),(1232,1139547611231748312),(1233,9187528005075795230806),(1234,7969961822627082592394),(1235,8486484121853924925523),(1236,8929260079443331440723),(1237,138548934582331),(1238,1035930179346415677),(1239,1089973374874959933),(1240,9187505488733100589209),(1241,138548934950973),(1242,1080966725309087856),(1243,8080624277618901082254),(1245,16711983288),(1246,11585037196439035699226),(1247,76472970792326687394119834),(1248,1441182670238515217),(1249,13893034119),(1250,4612208486565724749856),(1251,8486484158686758821927),(1252,118207835914375),(1253,113261911916561),(1254,138554371571884),(1255,102816753819802),(1256,465523393786755840861655188370248951742470),(1257,842270998531358858),(1258,29922832695026112912244742),(1259,2170465435547780508135207559380998),(1262,1693419988129865753),(1263,11142315338119445266446),(1264,136346555850807),(1265,120409141239851),(1266,60487216347533177735584826015986638892),(1267,13651153631026661179442),(1268,136349642858551),(1270,1116994973847191595),(1272,15369437304),(1273,1878064824006098994),(1274,120960977617083),(1275,423364756406353958),(1276,11437499272096421175334),(1277,11806425144171730042905),(1278,10335928343),(1279,13208332681418425950255),(1280,1418702609883824188),(1281,128107534688406),(1282,1441218404903419936),(1283,16107815056),(1284,75264635376617605148623000),(1285,139104597278781),(1286,76472675203004965367250976),(1287,136352528539703),(1288,11476877451),(1289,117657408774230),(1290,1117027414004408500),(1291,139100838338653),(1292,972895730904776839),(1293,3481963),(1294,133603750527158),(1295,11585073225236054728730),(1296,1135043460169924701),(1298,139101241565341),(1299,12550545547),(1300,104581381537576550012780570),(1301,3948026603128125538351),(1302,138553096110173),(1303,14698438810),(1304,1121530461929537689),(1305,108208048306936699987705926),(1306,8892294512816187121750),(1307,131953073455153),(1308,131951059410991),(1309,14020088508102268911676),(1310,1094495120404332698),(1311,118211594215559),(1312,8966144560948835467414),(1313,118211594494102),(1315,1094498968359354550),(1316,37783211930970660983504928),(1317,136351858401432),(1318,6973711533054328791094),(1319,7933050325029493072014),(1320,9298140883638609731611),(1321,9187577558973267247304),(1322,1914089222441615402),(1323,113813011087505),(1324,8486326530506415587462),(1325,60452489771367092628586630),(1326,2028404386284037923462673126735878),(1327,113813010628679),(1328,9298280542513307254996),(1329,10335953035),(1331,1094477526070509718),(1332,1094477526070542490),(1333,132506990739505),(1334,131953610326070),(1336,8486186851289478258712),(1337,1103503417425625244),(1338,1094498968963555482),(1339,968380584526274698),(1341,120410617782426),(1342,1094498968359362743),(1343,4612231017210527285304),(1344,51683221241888),(1346,101167351906343),(1347,68725584314442),(1348,16617195862012337906097615151594356742),(1349,990912328639299788),(1350,1441220603993653277),(1351,100616656593031),(1352,120409141239986),(1353,113261912399926),(1354,13356005721448725102666),(1355,76471716269594692771987590),(1356,13318999609771288756258),(1357,1558314196654440474),(1358,86321394663530),(1359,13892763793),(1360,13208413748962376736809),(1361,1099011914909311159),(1362,84672462856331),(1363,13892796561),(1364,52174511276858908223245567086349860904),(1365,15052993570294521757762),(1367,3407966),(1368,563001636373659677),(1370,626472924476817990714052501698),(1371,4612231017210527318076),(1372,563013732344250460),(1373,68725584363552),(1374,9187573055923462537397),(1376,423370803921633306),(1377,100065222451254),(1378,8929206035155875692742),(1379,118761685926023),(1381,1121530462130856089),(1382,626472924476876542457144828104),(1384,69521204589670402503540930),(1385,409875948562153501),(1386,8486331036855090659496),(1388,1121529913046130869),(1390,1121530463808970968),(1391,1139547611231781084),(1392,297140974714950986839901093940),(1393,626472924476854024459007885506),(1394,623997044361407791257462669479),(1395,626472924476817976968210743453),(1396,626472924366146514227314466984),(1397,118209849516210),(1398,119857237147681),(1400,13355892871),(1401,986403780672577675),(1402,517249969341432039186687935647780430217282),(1403,9335169527061703000269),(1404,1121523315305160857),(1405,1121529913046393045),(1406,1040450275608510671),(1407,1228827),(1408,1228939),(1409,503638508511097500995821946896978467684418),(1410,136351656902713),(1411,113259361976353),(1412,1089973926376063130),(1413,133605831123122),(1415,221199),(1416,1139544311555612853),(1418,131955221250102),(1419,819741454247182390),(1420,103366643826845),(1421,15089999657227509891106),(1422,16617114724944771795730637837180223498),(1423,626472924366137526820678467778),(1424,145657470096019569166547312004427082432546),(1425,95669055742095),(1426,123616539322239865447612450),(1430,9335174029561080512725),(1431,12175256455500821782571),(1432,13355929156955920785479),(1433,9039931532844889342146),(1434,119856431841313),(1436,8855473094358843375758),(1437,103367400792108542938767439),(1438,9664544801),(1439,131955221045387),(1440,114852565067372739238002739),(1441,2434166482744992868098160277864488),(1443,2271889873848535090615370251567138),(1444,138554572243023),(1445,226503153811488),(1446,73148498426729119146492047),(1447,1163287),(1448,221207),(1449,1139544862251253964),(1450,8929215044004330725581),(1451,626472924218563573681246240962),(1452,10201415713),(1453,114857140314784724117061689),(1454,1441220608355901472),(1455,103366642786331),(1456,118211594018951),(1457,14020966716625668972576),(1459,307042983687456028022492430370),(1460,921139219441970303187357958226),(1462,14315123789751940145186),(1463,9335079443521531822237),(1465,11806461172968749006865),(1466,1639378441600868396),(1467,14942313105852264448066),(1468,103375480398456633684475911),(1469,1441184319908610073),(1470,931043344219167655751412547668),(1471,1139544311555875029),(1472,14905419600110645796898),(1473,120960977182803),(1474,120410617757883),(1475,1121529913046163637),(1476,916177787583101432530488442964),(1477,1085497268139040913),(1479,113812004118673),(1480,413),(1481,136901546647641),(1483,8929210537655386980490),(1484,73148129640483477639512268),(1485,1094477526137757862),(1486,133605831155925),(1487,119861331804371),(1488,136905572950073),(1490,1247046469598402444111371694857565554346160134192789567782743683227720),(1491,1139544862318362829),(1492,1261583),(1493,931043344219167655751412285492),(1494,1089973376687325334),(1495,1089998115900416135),(1496,8929215044004330766538),(1498,1441220604195176480),(1499,1441220604195110944),(1500,1139547610493149365),(1501,139104597278893),(1502,1139547609687875765),(1503,8929070911221921120426),(1505,522480785271013458),(1506,1080950231963582576),(1508,1121523865061089449),(1509,1121523315305275561),(1511,12550643854),(1512,911200342474988358849300062256),(1513,130306826453197),(1514,842273196279382070),(1516,6936818042713322913947),(1517,1094478076094898330),(1518,134706416238771),(1519,106665245892762),(1520,1950085030084952078),(1521,11806479189566281744401),(1522,1135011021960126620),(1523,6899906535768877908119),(1524,2029358041783033077782),(1525,8929206034601757237383),(1526,14020088509751536091181),(1527,139102919409821),(1529,1094498968963571890),(1530,1094498968963571893),(1531,3367548648892260790728930442054176270729756678),(1532,8966135553749580988598),(1533,981902926401323098),(1534,100615448510550),(1536,963870386017198219),(1539,873799495061913738),(1540,133055739773139),(1541,981847947598389338),(1542,10537255051),(1543,13651113095330943262770),(1544,9335174031210079281335),(1546,15369617521),(1547,12550643862),(1548,131956832059494),(1549,12987070829527897997341),(1551,117659489149014),(1552,131955758317654),(1553,120409141239978),(1554,563001634427650090),(1555,1089970077414260850),(1556,837768498281513018),(1557,120409074057386),(1558,11745280135),(1559,11745304711),(1560,16108003534),(1562,102264245706810),(1563,113262181089338),(1564,103366643761291),(1565,76473708765672976156090523),(1566,7932942225442216304793),(1567,12282183833),(1568,102816753819818),(1569,76473487157030168680571050),(1570,121510666354899),(1572,131955220676625),(1573,96217603424391),(1574,833262149740863630),(1575,113811735650449),(1576,14429905038),(1578,113260167569436),(1580,131956026753114),(1581,1116978479696125980),(1583,75264598406562216347639958),(1584,968389380350853254),(1585,981886983817895994),(1586,37783396502000237560561704),(1587,11745222672),(1588,59822521210098784730603259450071048264),(1589,986403780940742794),(1590,118209245298823),(1591,986406528444915883),(1592,118209782038662),(1593,968374537145409671),(1594,8966135553199758074039),(1595,118209782096015),(1596,118210855911559),(1598,119856431841359),(1599,119860593033306),(1601,7140032177226632345236223594053664),(1602,133050571571313),(1604,102814740168732),(1605,1139513522210095274),(1606,1974499),(1607,1139547611231781052),(1608,8486321992267675230262),(1610,13577348635934797389872),(1612,7969898747490334834833),(1613,1121528814205739184),(1614,9150670557825929183400),(1615,1896078671618916402),(1616,6174736409),(1617,12765628834750780792858),(1618,990912328639144093),(1619,1139544860908757149),(1620,68723436552224),(1621,13355929156955920621615),(1622,51680737886233),(1624,873799495061684358),(1625,125906430140503),(1626,136349643120727),(1627,136353804386393),(1628,508958438966288416),(1630,963883580156223566),(1631,1103483076057931942),(1633,70428415467721786926940354),(1634,83569997979735),(1635,1089954680358510679),(1637,1044952773643403353),(1638,7158183480145334190214),(1639,1135022565288525917),(1640,84122774093878),(1641,119311374590104),(1642,119861331779735),(1643,10268844167),(1644,51681006321693),(1645,8929061901823173116039),(1646,4612208486565456117789),(1647,120406858768467),(1649,13208386729564038815782),(1650,981886983818403975),(1652,68915671624569631903293579),(1653,138548129792079),(1654,138552290705532),(1655,113260167823388),(1656,13208337187767973437478),(1657,126453501706319),(1658,9298194954321929101383),(1660,14429913271),(1661,75264635363083714307678358),(1662,9039994569494434865302),(1663,7158165463547801551002),(1665,11745280112),(1666,9298276032309361516649),(1667,11745280145),(1668,873798944500670602),(1670,873799495061987466),(1672,1117019159009247337),(1674,9150548929847785488473),(1675,13087727702),(1677,13355924648408021327914),(1679,1139543211641249949),(1680,13651113095330339184727),(1681,9335169527061702738093),(1682,132506990280809),(1683,1135043461781430389),(1684,124806650757288),(1685,8412557571359201657000),(1686,1135041812513841332),(1688,9150404784419448447030),(1690,1099011914909573335),(1691,1094495120471548039),(1692,990912328102273181),(1693,9298001285247925452954),(1694,1094478076094898346),(1695,1094477526137757831),(1696,68915671629080378624761991),(1699,995413179621859483),(1701,11437499272096421175318),(1704,1094495120404078731),(1706,100615448510488),(1707,1139514620849135674),(1708,6641602578040793268257),(1709,1139547609419391129),(1710,8486430115490425069607),(1711,1139547611231748280),(1712,837769589873303595),(1713,8928908745346887942176),(1715,981870489935855709),(1716,702640715969118241),(1717,68915413320611903751454753),(1718,85772108693537),(1719,810742502202146832),(1720,1035926881885814886),(1721,9150620988537844391975),(1722,1094502817254269129),(1723,1139544311555645621),(1724,10335936647),(1725,1441214007192444960),(1726,11437247068317056942099),(1727,34712057819312087065511462699179299030122759577634),(1728,2028404384168196360188290012364806),(1729,16711983320),(1730,91282385702865980080119822),(1732,9187406391946964574286),(1734,14942425704639981224002),(1735,175929981108249),(1738,106665245892765),(1739,2434178864865948503441732438204450),(1741,15053106169082238533698),(1742,487304290122605574901487157182466651111458),(1743,6863017558368784269427),(1744,15053106176229534048322),(1745,282280555275775397087943393307),(1746,411078048925814595148352666896638757109794),(1747,1914089222441812010),(1748,10537279627),(1749,381),(1750,68727262249020),(1751,1094498968896454834),(1752,117659489140822),(1753,792729753094307879),(1754,117661569302545),(1755,1441182120080048145),(1757,1558295504352665629),(1758,921139219441970303187357696050),(1759,432),(1760,321),(1761,4026990624),(1762,4243233078744483184682),(1763,9150548930941524869152),(1764,32989308665882),(1765,1139547611231649980),(1766,4243174508307478405146),(1768,16107815018),(1769,108202661326189092844003375),(1770,1135020366265188445),(1771,4612194976866287083552),(1772,8892393589807288295564),(1773,133054732566642),(1774,132505513279574),(1776,891425031574052344718489354278),(1777,13577366650333239771184),(1778,9298262516566905512115),(1779,423369154452783121),(1780,1711436585662898236),(1781,138552290541681),(1782,76473745663672971553325268),(1783,4125806661722910743014263376384913609589063714),(1784,1139543211641512124),(1785,626470506071704371203474423965),(1786,8892357563211104788625),(1787,15369650290),(1789,1139543211641364653),(1790,1116992772810154000),(1791,96723215973965194959642656),(1793,8892091831589153112200),(1794,12765709907790410670106),(1795,1117012018358452376),(1796,1135039057962598461),(1798,15052993575241854238749),(1800,2028448958170856126035204231258146),(1801,136904768684089),(1805,206716307021912),(1807,792372905794208177751364730894),(1809,51683154042906),(1810,8966099522201299533958),(1811,9335043388333347782801),(1812,8080601748622762098766),(1813,309515236398254127625273671714),(1814,85771571290140),(1815,1103507265045233832),(1816,9297978718315480530976),(1817,9335043392731394293913),(1819,297140974715045566830390820916),(1820,4464621024276342235168),(1821,131953878229050),(1822,1612413468081176614),(1823,124806852042890),(1824,108202698242195238399959087),(1825,1693419987324821559),(1826,13208332681419566997542),(1827,84672664182919),(1828,114857251103380087652335676),(1829,1117005969499996217),(1830,9150404814659709632569),(1832,131955221282874),(1833,1121530463137374361),(1834,11142527033691016134703),(1835,86321730297995),(1836,1139540462795194525),(1837,1080962878159519856),(1838,113260167282721),(1839,8892258482369631731728),(1841,594245071879327059109264850984),(1842,9003105606937009922230),(1843,113258959782001),(1844,122407096840672632358789126),(1845,9335174031211085889705),(1847,1026919682966642856),(1848,108203104088588605979025455),(1849,13825605738),(1851,1116994970222714923),(1852,648550785088839696),(1853,1080966172666880043),(1854,968389381894357081),(1855,76473745533047689356681368),(1856,131951596797985),(1857,981883686357368922),(1858,8855473044873370263623),(1859,1117005967486820430),(1861,1116994972370542650),(1863,1139547609419407541),(1865,1135043456009175133),(1866,1135020366264770638),(1869,1135024764043100249),(1870,1035911484024758359),(1872,1080949682677350433),(1873,103366643761309),(1874,1135026962529394781),(1876,8965959893569615552647),(1877,69521167673662056447795350),(1879,4612208498113751269468),(1880,1135009369000632363),(1883,76473745663672971553079447),(1884,9150553451042148909206),(1885,138548129792113),(1886,119310837670039),(1887,1035937327380496551),(1888,599232499111769452597506064552),(1889,66499000685055179610079366),(1890,1080981568514555993),(1891,13892821131),(1892,963872585039945786),(1893,963856092365529116),(1894,873799495061840010),(1897,14698029195),(1898,1040438178900009098),(1899,12282110087),(1900,72543149938081229880131672),(1902,14429905041),(1905,1094495120403849351),(1907,10537320587),(1908,9150512881256066572303),(1909,702619822093459483),(1910,132506989699121),(1911,109412029908191688335450154),(1912,134156727894211),(1914,6937153602757642903437406078885910),(1915,8486484144393913065499),(1917,120408268578961),(1919,131955220889734),(1921,1117024663345430617),(1922,1117010367815032890),(1924,36574175471422334178689049),(1928,11745222689),(1930,102264782405665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577436 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4fc41d85830d2d 0x2dc41d84ad1c76 0x74423883f0f4a 0x10142c18050820b) (w 0x11d40c7411f89c2 0x2dbc71d884d023e 0x12b4421883b020a 0x47e073811d003a)) (q (w 0x75469f8c3d1495 0x2f6c69e805b06ae 0x161c6468aa30eaa 0x2f6c02d8d3c831f) (w 0x39c0bf811e80b7 0x1d5402d85f282ff 0x1cdc2c78aa318e6 0x63c127843502fe))) (q (q (w 0x267a08fc0e7023e 0x150c5018737050e 0x2dbc4b2898b0c16 0x176c073810509a2) (w 0x74421811d023e 0xc0c33d8d28820b 0x1ba40ac805b05fe 0x3354147417f9822)) (q (w 0x30440bf8736831f 0x474073811f020a 0x241c05f8e7c81cf 0xca450784e10d5e) (w 0x1c0058a7d12de 0x16ec2e285c30462 0x176c43a832f065a 0xcb441c80a50b76)))) (q (q (q (w 0x7600e80e7065e 0x10f2052c4e10799 0x138427840e789c2 0x4762708494820b) (w 0x124208fc4e10925 0x1384220417f89c2 0x7e62708442836f 0x125a117c4e1087d)) (q (w 0x13841e542b789c2 0xef62708a8086af 0x1aba1e5c4e114fd 0x138448343cd89c2) (w 0x10f62708aae880b 0x1d2221fc4e11245 0x1384560444189c2 0x100e27084028887))) (q (q (w 0xd62017c4e1005d 0x1384612435989c2 0x1216270867288eb 0x2f0a248c4e11225) (w 0x1384656449389c2 0x125e2708918892b 0x2ada267c4e11571 0x138432644d989c2)) (q (w 0x1686270866a89e3 0x375a2dcc4e11455 0x13846e245d189c2 0x193627089f68be7) (w 0x107a328c4e112e5 0x1384711441f89c2 0x19ce27088028cd7 0x38e233dc4e119b1))))) (q (q (q (q (w 0x138465c468189c2 0x1a5e2708dcc8d1b 0x13f2241c4e10905 0x138475744fd89c2) (w 0x1abe2708ef48d4f 0x320a36ac4e11835 0x138439e46e989c2 0x1bc62708ab08dd7)) (q (w 0x14237ec4e11db1 0x13846f3405189c2 0x1d062708a488e7b 0x2722f5c4e10bd5) (w 0x1384040409d89c2 0x166627085988103 0x672379c4e10de5 0x1384506419d89c2))) (q (q (w 0x1d2627089548e8f 0xada122c4e10489 0xcbc77844e181e6 0x1f0636d81b68ebf) (w 0x13c20c7c18f0b81 0x8c5f544f181ea 0x119423486ba8b83 0x27e03f809e8f9f)) (q (w 0x183a3edc58b005d 0x14a23fbc2af197e 0xd9e2a28bcb06ce 0x28623fbc7f71019) (w 0x151c599480381be 0x309a406c6130c1e 0x280c2a648eb83b6 0x240e0d082048a9b)))) (q (q (q (w 0x23a60e28bb711d1 0x369229ec1a90a79 0x1a1470f49039206 0x335c37649078d5a) (w 0xb8c18b49099cae 0x70c321815b0532 0x81c0b98179037a 0x242e35686850412)) (q (w 0x244e042807f0dd9 0x1eec0a389090ee1 0x24660a28797027e 0x248e0668da90dd9) (w 0x1e5c3dd87711232 0x24660a2813f028e 0x2422312cdab0c49 0x85c55449099246))) (q (q (w 0x24ae0e284429247 0x1a324a0c08d1289 0x2464216842b1416 0x1aec1ba8b7c928b) (w 0x86415386470e5a 0x1d1c39883ad042e 0x185c5c883bd01f6 0x1fc443788bd1232)) (q (w 0x18bc170841508ae 0x15724a4c42d0856 0x100c28d848903fe 0x1ae41b7837501ce) (w 0x23345b68b810d9e 0xeb418c8583054a 0x1a8c4888a1b0db6 0x110421f83bd01f6)))))) (q (q (q (q (q (w 0x226c3cb81451722 0x2524470896508f2 0x18ac317856105c2 0x22fc4a288db11aa) (w 0x1fc443788bd10e2 0x10b420a833f08ae 0xbe46bd44158856 0x10b608784a68857)) (q (w 0x24ba4a2c1f50151 0xfac0f682df0e16 0xed41e84949821e 0x3adc55a898a876b) (w 0x25561fb83b0929b 0x25124b5c3f7056d 0x31045df494583e6 0x229c1cd8eea92e7))) (q (q (w 0x26e61cd82cb1323 0x27663cc80c31065 0x182a4edc8ef10ad 0x2a2a4f5cadd1986) (w 0x179420849ef8af2 0x280e005800c93ef 0x83a505cb911695 0x194440d420f8216)) (q (w 0x47a506cd85108a 0x1314317411f87ee 0x288e1fb81f89433 0x1cf2515c0d91759) (w 0x24a46f641418282 0x2b7c571801d191a 0x23c42a381190af6 0x1a0c44088531342)))) (q (q (q (w 0x26f607a89bc948b 0xc2418187ab1076 0x17dc43d4a4985c2 0x4622fbc3ed07ee) (w 0x183c31682af1492 0x193c2fb84930b8a 0x151c26245f79b7e 0x397a524c60b0c56)) (q (w 0x18143c385a30282 0x8c456a8297056a 0x17142f385b10232 0x1c942fb887d1492) (w 0x221440284f509a6 0x220c44088530b0e 0x15ec52288890d06 0x160c3418e8f0232))) (q (q (w 0x114443d45f78b0a 0xf341a380bf0876 0x183c29582970a2e 0xfb426987010c16) (w 0x8f42d885b50b8a 0x208426987251106 0x11462c285830bee 0x1524522ca6b01f5)) (q (w 0xc0c18281191cba 0x20ec4f7863105c2 0x124c1f685e708a2 0x29262c288890b8a) (w 0x20141a38d5d0921 0x22244418587158a 0x292443e83f710f6 0x160c2e284930bca))))) (q (q (q (q (w 0x29262c285f71112 0x124400a80451b01 0x35741b4855f040a 0x161c5df88050376) (w 0x8fc11a8a490c52 0x21fc2e285e70b62 0x1c9444187d310a2 0x258421e870d09a6)) (q (w 0x160c2fb88210882 0x161444484511076 0x35742c3880488a3 0x1144305852b0a32) (w 0x17dc26987011106 0x942228c5850b06 0x356c6c488fb0606 0x262c2ed8a090b7a))) (q (q (w 0x11422fbc5850bee 0x1cdc2fb888909ea 0x22142c185851106 0xd3428b44518b0a) (w 0x7e636d81f8869b 0x282a2fbc6951b7d 0x27cc21e4629843a 0x335c6d4894e900b)) (q (w 0x335c513894e93e7 0x282609b8789014e 0x29c5e78a6312bd 0x11024afca090f5a) (w 0x4044af4a2794aa 0x257e50487ad014e 0x257e4af81470ec5 0x3344a780911b69)))) (q (q (q (w 0x27cc09781310ec6 0x27cc08080a693e7 0x2826259810493e7 0x10fa17ec30105f9) (w 0x27cc3c44a498dea 0x299650d844094ab 0x36b2537c58b03a9 0x162443d4a798ac6)) (q (w 0x262c4d8837e94ff 0x29fe1ed8a7e9503 0x1102541c2e11b85 0x940cd4aad9222) (w 0x1e245a78be88337 0x2abe10e807512be 0x284c66b87d90261 0x201c411817b155e))) (q (q (w 0x262a3ecc0cb00ea 0x8743284a139362 0x1f663ec88071046 0x1f663ec8a7f1129) (w 0x29563d6829d14a9 0x29fe11885f704f9 0x1902557c0ad0c81 0x307c3ec4ab184b6)) (q (w 0x346c2d682b68fb3 0x179c1c845ad871e 0x1c3c31645e782d2 0x69c5a3470f85fe) (w 0x2ade13c8de09567 0x101255cc7d91b61 0xbe452a42a38546 0x208c4af831b063a))))))) (q (q (q (q (q (q (w 0x225c5568e7094ab 0x16041db4abf9136 0x7dc5df43b7939a 0xe3c44783b702d2) (w 0x15842ad85590376 0x13d42c2887b0196 0x226c2c18895112e 0x1f6444c84411436)) (q (w 0x168c10a8a54876f 0x2afc295889f076e 0x208c4038583112a 0x1f6444c8b910d46) (w 0x1c3c51a43b79572 0x81403b81bb0ec6 0x21ec10a859f0ca2 0x160c44a817b0b0a))) (q (q (w 0x168c2b08b308b03 0x21ec06583b70b02 0x225c24884f50b0a 0x2afc295889b02f6) (w 0x208c4038583112a 0x110450d8dbf0d0a 0xede55c87d91132 0x25d22c0c38f144d)) (q (w 0xb622cfc2971cd6 0x167c44c470f97b2 0x1c3a2cfc3b70fb2 0x2a0c065882314fe) (w 0x35dc0bd86890b3e 0x201c2c18c8d112a 0x2264411895f1572 0x167e06583b70fb2)))) (q (q (q (w 0x273616c8d470b85 0x1cc418e8eed0bf9 0x8c413e868f0d46 0x323444a817b139a) (w 0x201c44e89750b06 0x323c31885c50bc2 0xc0c2bd88fb0b0e 0x2264411895f0b3e)) (q (w 0x167e06583b70fb2 0x22644af85491b8d 0x370454645e18fb2 0x1b52513c89f12be) (w 0x257c4ba860f08ae 0x1eb451ac59f113e 0x9f414b85e105fa 0x36fc11886ef0d2a))) (q (q (w 0x201c2de817b1722 0x160c2c38c8d112a 0x1f6444c83b71046 0x223a17ec2e10196) (w 0x130425987ad0c76 0x14642aa836900ea 0x1cec48886210c46 0x225c0bd8b910882)) (q (w 0x208c2aac583112a 0x1f6444c859f113e 0xbf42e282e10a56 0x17862c3802e85fb) (w 0xbf63ec889905fa 0x1eb2513c59f144d 0x289c3d64a5593e6 0xbf406582d90202))))) (q (q (q (q (w 0x2a3460b87ac944f 0xf3405f8b910d46 0x208c4af8a270462 0x25d4065859f113e) (w 0x131c0368124944f 0x2e7c3d683450212 0xa5c3078a350846 0x16f42dd823104fa)) (q (w 0xbf4449882310ae 0x32c5c386890a8e 0x1f6444c8549076e 0x496187855480db) (w 0x49418d82f914a9 0x14ac4af829d0f12 0x22642cf889f1046 0x2c643d641258fb2))) (q (q (w 0x49413e8a8d0462 0x1bbc34a806d0b8a 0x1cdc5c88dbf0d46 0x227c411895f02f6) (w 0x150417e80cb0b3e 0x1f6451389a31132 0x1b63ec88990bc2 0x115c4f986d50f59)) (q (w 0xa5c14e86130f12 0x1a54499827d113a 0x257c5c88dbf0dde 0x5ec036859f113e) (w 0x2c62092c2311046 0x1e2414e831905c2 0x208c065895f13e6 0x115c1de40cb8d5a)))) (q (q (q (w 0xa5c4ba861305fb 0x32c3d684c1151a 0x1b42cf889f12be 0x1b60928dbf0d5a) (w 0x5a464682750e1d 0x1b46ee40cb849a 0x201a036c7d91132 0x1f6444c806d0b0e)) (q (w 0xfdc1c782b680db 0x2094410882d024b 0xede1d3839684eb 0x131e22c845b0d75) (w 0x19ca1eac3d907a9 0x3ea1ecc0f505ce 0x4ee09d854185ce 0x15561a787c1087d))) (q (q (w 0x25722cfcb17025d 0xba431247c1812a 0x13ec0be851c8c4b 0xbfc1818e5a89f7) (w 0x208e10a8a0a8fb3 0x36437b89b50f3d 0x340c143879f9a06 0x224c4368cfe9127)) (q (w 0x1e7c1698d030512 0xb4c61c8d0c85a7 0x3422169c89310da 0x340c43682d303a6) (w 0x1c0422b8a3285a7 0xd3c27a84d30aaa 0x236425b87b68f3f 0x227e532855e9127)))))) (q (q (q (q (q (w 0x110a4aec29f1099 0x8741024975847a 0xc9c2ac88669347 0x10842ea49f38646) (w 0x1cec17486250c42 0x7143264a279722 0x3a8a519c84b11aa 0xc1458c4a35860a)) (q (w 0x299614e828094ab 0x1cba53fc7250b61 0x21b42c186d30f3e 0x24bc14380bf07b6) (w 0x1e7e12786ed17fa 0x2ae62da87230879 0x12aa55fc23107ee 0x13d455f885b1332))) (q (q (w 0x214c2c486d30e5e 0xcb412786ed0f3e 0x1e7e5fe892f0656 0x2214441865b10f5) (w 0x1a3255fc87d1112 0x1a4c6f44ac185c2 0x108c30746938636 0x2b26696840f158b)) (q (w 0x8ba3a7c45f0e9d 0x134c36c83bd19be 0x288e1a78a22959f 0x2b5e05181ef03a9) (w 0x168a3cfc0d90f3d 0xe060dc83810af2 0x2b6e4558c0f114d 0x17b256ecc0f0f6d)))) (q (q (q (w 0x10c2219cde50866 0x42c067830100ca 0x202c2a487d10f3e 0x92414389bb049e) (w 0x28e6fa80a28bdb 0x298c571cd6d0779 0x42c0678c23145a 0x27c6678ae295df)) (q (w 0x42c57781f3013f 0xc067803d1592 0x1f443cf81d101ba 0x9244dd880b0a92) (w 0x17b422b824f050e 0x203c27188088bdb 0x138e40a88071022 0x201e3b585550ec5))) (q (q (w 0x20262aa89a9045d 0x17b4026c04d0261 0xb6a2f6c79f0216 0x1e7c0e8810b17ca) (w 0x26ec40585490fa2 0x203e143824f0492 0x2e4439d86231d35 0x203c16d82e1013e)) (q (w 0x1340988949145a 0xf4564810b0016 0x74406e8003019e 0x202c2a487d10f3e) (w 0x171412782491376 0xf614385ed0c1e 0xf418080650865 0x15243e885ed0c1e))))) (q (q (q (q (w 0x26ec124824f1016 0xf63cf810b050e 0x2afc404895f0635 0x2e4436c87250d46) (w 0x3af41a589f509a6 0x28d41708a730b0a 0x115c06e80bf05b6 0x19603b8806809b)) (q (w 0x81c0328585157d 0x134c6df87250d0a 0xb442c183eb09c6 0x854116804d0376) (w 0x183422b83811272 0x83c0b185490d06 0x161c06e810b007a 0x2fc12782311376))) (q (q (w 0x2c0018289050e 0x260c3cf403d8f3e 0x32f41ed8ec4809b 0x194516843680cb) (w 0x83c3e881d119d2 0x374001858f06ce 0xf402684ff019e 0x93c12482890f3e)) (q (w 0xf63cf810b121a 0xd0c286847f0c21 0xa1c01e833d0a22 0x2b6a01ec0cf01ba) (w 0x21f2026c5b307ee 0x28dc07d409f8d5e 0xf438581308493 0x1e7c12780dd0216)))) (q (q (q (w 0xb462138410807b 0x237a1a5ce090635 0xb443074367843a 0x44476142d18f42) (w 0x8746f143818006 0xfae3ca87930f36 0x14f2219c2f90ea1 0x273c0b7443786ea)) (q (w 0xabc55e44e38356 0x177c0c788f089ff 0x21b20c7c2af0496 0x30c0db453d8b06) (w 0x17b601e82928bbf 0x2f6c4e6849b0039 0x29f4181857b0c62 0x168a357c24f1616))) (q (q (w 0x220469e81f11cde 0x1abc2f785bd0c0a 0x58c56a80cb191a 0x16142c18587049e) (w 0xc0474a89c48f3f 0x1e1c0a2879f05c2 0x1abc44685ef056a 0x160c0b18ad5052e)) (q (w 0x17142c285870196 0x1abe1278c8d0b7a 0x332c7148acf10f5 0x1a0c05f8cd5088a) (w 0x222c69f828f0a92 0x1a8c18c8d8f052e 0x46438782e11722 0x29f42c380cb0d5e)))))))) (q (q (q (q (q (q (q (w 0x514071824f191a 0xac423e479f8b0a 0x1abc08c879f0f0e 0x93c2c385850196) (w 0xb40158a668563 0x1abe0128ea888fb 0x7b42718d291309 0x9c40d5824f14d2)) (q (w 0x5641968a7c89c7 0x202669e879f82aa 0xa3c14a84e317b5 0x149c39b44e3849e) (w 0x2ce2407c24f052a 0x181c2298daf093e 0x29f427183030d7a 0x140ca86af08fa))) (q (q (w 0x6ac2de82730a22 0x1af61278295051e 0x93c53e89b71b5d 0xafa408c6af08fa) (w 0x20444018607187a 0x65435e8d3d0b1e 0x9cc14a81ab09c6 0x1af6127828f0b7a)) (q (w 0x1af4408c10b02a5 0xcb414a84e30562 0xac6127880f14fa 0xcb415881911021) (w 0xa54271880f14fa 0x284453442b1849e 0x389235eca690f3e 0x37435e810b021e)))) (q (q (q (w 0xac6158824f01b2 0x94a35ec4c916a9 0x2c2402f856d0cca 0x310a216c10f085a) (w 0x1174482480f82d2 0xcec2f28a189023 0x23c622e81048bcb 0x234a2f6c5ed0519)) (q (w 0x32c2482c21d0b46 0x25c09a43818702 0x25406c81349273 0xacc2f64949821e) (w 0x87473d49858316 0x27162ed85ba936f 0x2bda065c5870195 0x265c6aa49cd8992))) (q (q (w 0x202602d8808932f 0x26922f2c3430bc9 0xc48a49a591de 0x273e4778ad0922b) (w 0x842477c8ef1985 0x5340e542118676 0x2036196880c8397 0xa4250cc5051565)) (q (w 0x78447442918216 0x23a610a890483c3 0x35fa0cec13f0339 0xcdc2f24905861e) (w 0x1462f880508bcb 0x2ba2108c3370421 0x4443854337855e 0x2062f880808e17))))) (q (q (q (q (w 0x312a4fbc5db13ed 0x151439b4a69819a 0x29f6081812e94e7 0x8ba559c58d005d) (w 0xbfc6944abd817e 0xeec6474ac98606 0x150c56483450c5e 0x18ba568c5db0a8a)) (q (w 0x141428c4adb9592 0xbb61768bec95c7 0xb32574c0b71939 0x743154aef9d62) (w 0x2c36288850f117e 0x7d60fa81f71bb1 0x1dba589c1710bd9 0x37541de4b1980ee))) (q (q (w 0x1c8c02689a8964f 0xab4426404d900a 0x25945e449a98f02 0x2cc20b84009653) (w 0x2cae25986a68803 0x372c56f81f70fa1 0x257440d47d1933e 0x20bc14f88dc92bb)) (q (w 0x372c0fb8ade9663 0x2cce14f8bb483ef 0x1e1c4458e871e11 0x223259bc883110e) (w 0xbe44274b398966 0x329a4d5c9ab0f4a 0x2ce443e45e38bc6 0x2d163f78a189673)))) (q (q (q (w 0xc725a3c34f01cd 0x56c3998b4b8552 0x2d9623686b90d76 0x2dae2538c090955) (w 0x4125b8ce85110d 0x30c3c847c38f86 0x2df65a3822f1056 0x582075c03101d5)) (q (w 0x4cc09880cd021a 0x3b60768104971b 0xb2402381dd0395 0xa5c57541cb8596) (w 0x7961b981e483bb 0x146a575c0bf0799 0xf140bf4a85950a 0x20b450288d6972b))) (q (q (w 0x2e8e2ed81b4940b 0x22125d9c2e70f55 0x86c09d4bc1838a 0x2f0e0e286728277) (w 0x1e2a5e3c3ad02fd 0x16044694bc9853a 0x35ec5984bcb9152 0x1b242204bcd8632)) (q (w 0x25545af8804979f 0x6c28b4b5f87ee 0x34e15a80d28037 0x31fa5ebc1470ee5) (w 0x2f661de8cef096a 0x18fa5f2c2ad0eed 0xa6414d8b6d058a 0x70c03c8368858b)))))) (q (q (q (q (q (w 0x2fae0628d7c97d3 0x15625f6c3ed02fd 0x14625f8c3a7075e 0x10ba0d0c1a90342) (w 0x262c5d18d8304e2 0x11c422742719b96 0x9e449a4471880e 0x2e442dc864d0d46)) (q (w 0x183a5ffc2e9038a 0x4fc3bb4c039cca 0x372c608830a980b 0x2112588cb1103ee) (w 0x20b2604c84709ea 0x71448e4c0f9922 0xb3650082cc9827 0x134c2ab87011ba5))) (q (q (w 0xd3c5e7835706d2 0x9c60fb82708aaf 0x346c02383530d61 0x2fc41b783fd07e6) (w 0x1fac27a8ca306ae 0x110450d86c9071e 0x2a021a9c43f0dce 0x35e431d43fd8bb6)) (q (w 0x1b0c1cb46b18206 0x1b0e28383ab03d2 0x1ed20f5c1eb15ad 0x2242500c8d105f2) (w 0x140c45088bd1a42 0x13421e48918a12 0x28de51b8a0a809b 0x237a540c45f1941)))) (q (q (q (w 0x165c3124ad788ea 0x5144cb4c1b9952 0x307606d871a932f 0x291c69a875505b5) (w 0x1c6a60fc40b094a 0x50c0064c2581fe 0x1f820a1c0db093a 0x101c4e74c3388ee)) (q (w 0x1cba4e7c33b08de 0x1bdc36286a10dbe 0x36ec3db4c3992ae 0x289e3968a26987b) (w 0x156c23a87330b52 0x110450d856305d6 0xba453c8dbf0c9e 0x289e3998a269883))) (q (q (w 0x31042d48e370b35 0x192c175855b08ea 0x36fc32784411436 0xeb41748a790842) (w 0x2c822d4c5630c4a 0xa6c1d685a906ea 0x110432589350b36 0x29e42108dbf0d5a)) (q (w 0x16a62b1862505d2 0xbc1ea858d1115 0x1fd42d4821d0e66 0x29e421088c110e6) (w 0x235c2b1862505d2 0x2d446e443d5909a 0xf5414c823304fe 0x21341748dbf0d2a))))) (q (q (q (q (w 0x16a608586ec87ab 0x191c58d82a51b85 0x236a590c8bd0fe2 0x16a40984c418b0e) (w 0x251a2d4c91319ae 0x18a440a49138206 0x2d124a3c2ad028a 0x99c0f1842106ea)) (q (w 0x370c50584050dd6 0x1fc45248105075a 0x11ac156814510de 0xf4c5a24947928e) (w 0x99c0f1842106ea 0x358c50584050dd6 0x51443787f11b86 0x29263cb846b055a))) (q (q (w 0x34e24a3c9470f2d 0x212c471839d099a 0xb9417b86ed0f76 0x2d9444489c305ea) (w 0x1a8c1f083db1062 0xa942328cc708d2 0x1a341de8b91092a 0x21bc3f8821d0c52)) (q (w 0x1e5c0a28815117a 0x2e045a58646968b 0x1fc457a8b630ad6 0x2d2e40a88bd10de) (w 0x1ffc323854911d5 0xa5c15482a50c26 0x49a3ffc8bd0fe2 0xce405d839f00c2)))) (q (q (q (w 0x4242668df31a72 0x179412b82f10f76 0x370c50582e11702 0x23545a588e30ffe) (w 0x1a8c1e987cf0d72 0x115c232846912fa 0x22241de843d1722 0x22f443787f10b0a)) (q (w 0x51440a8871117e 0x2d1446d88e10f2e 0x1ffc4714061928e 0x1ae45c08b4b063a) (w 0x22f443787f10f9e 0x115c4708145102a 0x157205dc46908ca 0x71405d83a7075e))) (q (q (w 0x25f43518b7b11aa 0x110421e8b911436 0x236c030884b077a 0x1e5c0a28815168a) (w 0x2ee2748061928e 0x20c414b81710fed 0x51424a831d1466 0x49e40a8dbf0d5a)) (q (w 0x309a1d3c30f1551 0x26bc4718e8f1a3e 0x1a0c1d38dc3176a 0x1fde16088bd1062) (w 0x2d9c4ea80450ab9 0x2ed46f0823b0022 0x5ec13e83690502 0x233438287f7053a))))))) (q (q (q (q (q (q (w 0x85c10c85830cd2 0x164445e87f1024e 0x1c04327869511c2 0xb042208a1b09a6) (w 0x1ab45bd88d5038a 0x49e0a288151b7e 0x2ed41708df111c5 0xa741d347f79b86)) (q (w 0x22f410b82190fee 0x7146df864f0d5a 0x238a1d3c81511aa 0x2edc17089af1be6) (w 0x259423983a70636 0x1ab443888bf08de 0x18ba237c2c11b7e 0xa5c0b888e307fe))) (q (q (w 0x28cc5db883105c2 0x51424a831b063a 0xb0440a8dbf0d5a 0x10542c28b9887ff) (w 0x169c5da4415902a 0xe9c20a88e305d2 0x11bc1ff82170432 0x238445e81c5024e)) (q (w 0x193c35688d5028a 0x3b2093c8151b7e 0x51445e886f1642 0xe9c2c28888874f) (w 0x86410b843f0dea 0x2ca421643a7902a 0x15e41f68b471136 0x309c2a485a313de)))) (q (q (q (w 0x2ef42c288891bf6 0x160c46683a711c6 0x238443888bf042a 0x49c425843f0db6) (w 0x19321d3c4ad075a 0xa5c2f6817113c6 0xc6c18e883105c2 0x49c42583a7092a)) (q (w 0x18425680bb075a 0x251c4708797028a 0x2ee40a8dbf0d5a 0xf6c44489c30701) (w 0x212a1c0c4ad10e2 0xa5c418838107fe 0x236c10e8629092a 0x1e5c0a288150176))) (q (q (w 0x184256894711c2 0x22240ff858080c3 0xbec12d858504fa 0x12546e182170432) (w 0x158446a8dbf0d2a 0x1fc416083050c62 0x12d43dd84ad117a 0x18a446d84b311c6)) (q (w 0x2ee0a28815053a 0x12546e182e31c21 0x236a1c0c29d028a 0xa7431483a78b0a) (w 0xe0444483ff902a 0x12bc25880bb1096 0x205445e886f0fe2 0x96c13e40bb828a))))) (q (q (q (q (w 0x1aec466864702f6 0xf4c10b82190b06 0x370c23284690c92 0x1fc41de84d3092a) (w 0x18a446d88bd10de 0x1e5c0a28815053a 0x22240a283fe8703 0x1e5c45580bb0702)) (q (w 0x2c4c4d140bb80c2 0xe0617281df1096 0xf9447086bb0c8e 0xa9425784b112c2) (w 0x110414b82a9055a 0x236c314868d077a 0x22f443787f10b0a 0xffe4558145102a))) (q (q (w 0x1a8c1f0838116c9 0x2e4414b82a512c2 0x1fc4314868d0882 0x51440a88bd10de) (w 0x11ac470846908ca 0x1e5c1ff8cc7074e 0xe0605d883100c2 0x5145048b1b0f9d)) (q (w 0x168c30288fa874f 0xb841d388e30af6 0x1cfc61382150432 0xa5c15782b3063a) (w 0x205445e886f0fe2 0x1a8c21f86f5028a 0x11a46d143a79722 0x1fac6518465198e)))) (q (q (q (w 0x18c425688d5020a 0x1b9c45e8c270af6 0x51421f86f507a6 0x18445583811112) (w 0x7fc67843ff8f2e 0x1c142c0889b0a7e 0x37c433785611652 0x12bc1eb88cd0b46)) (q (w 0x23541de8583095a 0x21bc2a4868308ae 0x1c0443888bf117a 0x23842c883d309a6) (w 0x105640a8219042a 0x235425a82a105f5 0x3a3c5b38457077a 0xb8420a83ff04ae))) (q (q (w 0x110450d88bd0fe2 0xf4c2c88a4911c2 0x20c41c08889028a 0x1e5c03088ab0176) (w 0x205410c821711c6 0xef42578b7684af 0xa945c086470f9e 0x85c10c82570632)) (q (w 0x1a8c45e886f0fe2 0x51440a83d31722 0x222403088ab0f2e 0x2c4c10242578702) (w 0x205417281df1096 0xef42578aaa840b 0x3ea1ffc3d30f9e 0x258440a8217040a)))))) (q (q (q (q (q (w 0x2c6c12b42058882 0x191c152831d0e7e 0xffc5c886a30fe2 0xe9c102886f117a) (w 0x292447088ab07a6 0x20c41c088890b22 0x1e5c0a280610176 0x8641548a0a80c3)) (q (w 0x2ec030869e8177 0x51440a83811112 0x95e64280618f2e 0x12b4455812705f5) (w 0xef425784b90976 0xf8c1f387cf0d72 0x2384102864702b6 0xa5c15682a51062))) (q (q (w 0x1fc439e849501f6 0x86c0a288bd10de 0x1843cb88150ee2 0x1dc2093c25711b6) (w 0x49c15481450e7a 0x18640a879700c2 0x3b4c37641279212 0x3ea102c06119ae)) (q (w 0x81610287710436 0x1bc46e1866703c9 0x212a12bc4c1087e 0x193c2d487bb137a) (w 0x1dc446a8dbf024e 0x205445580610436 0x2054102891901f6 0x17e45a142059232)))) (q (q (q (w 0x26ba154c1a906ee 0x81403081270b52 0x236c2c28ddb00c3 0x186030877107d2) (w 0x3032093c3af0ae9 0xf6c6204205811e 0x1842c680611112 0xe0623085de80c3)) (q (w 0x370a1d3c2b5051d 0x1ccc58d8a7904c6 0x10561ba8a1887c7 0x10b615684610e8d) (w 0x24b2230c5f51b85 0xfd42da446f9472 0x1c5431c86b50472 0x16542bb8b670e26))) (q (q (w 0x11400a81e7034e 0x338c105864d06e2 0x11044888dbf0d0a 0x227c1d5843d0e46) (w 0x160c3ca423989ea 0x11ce2e38a7887eb 0x2f422bac72b16d1 0x2ed22bbc2e1061e)) (q (w 0xa822cac2e916b6 0x1b8c21e45a78ac2 0x15522efcca30b53 0x12c44c345f989de) (w 0x13ec1c44605895e 0x19c41e38357071e 0xf5c1e984ed130e 0x10fc22086e71222))))) (q (q (q (q (w 0xe261a783ef07ee 0x22c09980bf0bf1 0x1b2c1c443c781ae 0x1de41e3877d087e) (w 0x14921e3c78d0f06 0xf1c3c483ef92ce 0x395a1e3c0d7180a 0xc4c33944fb9802)) (q (w 0x1e40e180f91216 0x1e441ed83f481f3 0x3b5c29243c7878e 0x1b6c277822e87eb) (w 0x4bc3c480bf087e 0x18145ca452587de 0x39c00c83490c72 0x1b6c37384ef045e))) (q (q (w 0x3e66df843f01f2 0xfbc0998abd0f11 0x10fc1d886db09d6 0x3cc07f877b010a) (w 0x35c60283c70a4a 0x3e407b83b0878f 0x85c10c857281f3 0x1e4410e8c1289df)) (q (w 0x16243ca87930efa 0x40478a85850b1a 0x1e1c6df8685154e 0x30141fa877f078e) (w 0x7fc16443c781ae 0x1dea292c23d13f2 0x30141fa84fb0d62 0xfbc1e3878b01ae)))) (q (q (q (w 0x1821fac0d7180a 0x30c41744fb97e6 0x1a3c32e45738f2a 0xde4010803a8cbb) (w 0x38ba01dc44d01de 0x346c74143798a22 0x170c030444d8232 0x1a3e2c288528b87)) (q (w 0xb2234fc3f702fd 0x7456f46b594ba 0x24bc04a81308d97 0x1bb643a82df121a) (w 0x15643f586190925 0x18661c784411436 0x37241d8873b1681 0x148472447159722))) (q (q (w 0x1cce06183f48e47 0x234a39fc13f0f51 0x171c24947719a22 0xa640e545c787ee) (w 0x35720e5c1a5047a 0x221a3bec56f00ee 0x285c1de47899632 0x182151c46b0546)) (q (w 0x169412a440b8816 0x92e125806084ab 0x182126c24d00c1 0x16ec03045bd8b7a) (w 0x16fe2df80608b77 0x1042129c5a504a5 0x176c03044118b4a 0x101e20380608bb7))))))))) (q (q (q (q (q (q (q (q (w 0x104a207c5a5081d 0x16dc03044138b4a 0x93e12780608b6f 0x1822eec5dd00c1) (w 0x169450a4797947a 0x1fc62d28a608f77 0x1823fbca7500c1 0x299c03047ff95be)) (q (w 0x20c65bf8060902b 0x182425c92900c1 0x2bec030486f9616 0x2226473806090e3) (w 0x2eba44dc5a51731 0x2ad403048ab8b4a 0x22fe2d28bb0917b 0x182466cacd00c1))) (q (q (w 0x169457b406b80d6 0x236e5ce806091ab 0x18238fc71f00c1 0x169434848e197f2) (w 0x238e5fa80608d23 0x182473c5a51759 0x2e1c03048eb9822 0x24662d28b4c9213)) (q (w 0x2b92494cc5f00c1 0x24dc03049478b4a 0x267e4cf8060926f 0x1822f7c5ef00c1) (w 0x34d403049af9a6e 0x10262048060937b 0x348a4eac5a51a4d 0x34fc03049e38b4a)))) (q (q (q (w 0x2856551806093df 0x18250bcb9b00c1 0x169467e4a33991e 0x1d163a28060947b) (w 0x30ea2f4c5a50bd1 0x357c0304a498b4a 0x291e523806094c3 0x182533cd5100c1)) (q (w 0x290403043b38766 0x29d66ba80609483 0x182551cdcb00c1 0x2b9c030498b9316) (w 0x2ad656c80609557 0x3b0255ecdaf00c1 0x16940c14acd8b4a 0x152e2a580608307))) (q (q (w 0x1c2a1c9c5a50725 0x16942f5470b8b4a 0x27362d289cc8bd7 0xd8a2e0c5a50b81) (w 0x169408b43638b4a 0xa462d28290822f 0x18248ac91500c1 0x16c030401d803a)) (q (w 0x25a64b4806080b7 0x182123c24700c1 0x16945154a1d943a 0x2b662d28b969457) (w 0x2efa4b9c5a512e5 0x37b40304adf8b4a 0x27164e2806095cb 0x1823afc75f00c1))))) (q (q (q (q (w 0x253403049a19342 0x2b9e2d28bdc929b 0x182509ca1300c1 0x32c0304af797b6) (w 0x2bee2d28b548197 0x182158c2b100c1 0x169440544ff89fe 0xb462d282d09017)) (q (w 0x18255fc5a5157d 0x1e7c0304ad195a2 0x138e27180608f3f 0x1af2404c80900c1) (w 0x169458446bd8b4a 0x1e862d287a09613 0x182357c6af00c1 0x63c030498d931a))) (q (q (w 0x11f623e8060831f 0x2daa407c5a5101d 0x7dc0304b0b8b4a 0x10be217806083ef) (w 0x1822f1c5e300c1 0x2e8c03047d18fa2 0xff61fe80609627 0x2242026c5a50099)) (q (w 0x169466d48918b4a 0x9c613880608b4b 0x182238c47100c1 0x2c440304b199806) (w 0x273e4e780609623 0x182590cc7500c1 0x3b8c0304b29983e 0x18636580609683)))) (q (q (q (w 0x370a365c9251091 0xf5c2724b4385ce 0x12de25b85de89cb 0x170c1f685a9056d) (w 0x26643ea838f01e6 0x24bc0ac858d0e5e 0x370a2d4c10b0f82 0x2f5409bc29d026e)) (q (w 0x322408b80dd093a 0xb842d4810f0b1a 0xb5c2c587c10216 0x42c3e08157125e) (w 0x318409b849c8b53 0xcb464482d705c2 0x42c6388bd50b52 0xa741e641378f82))) (q (q (w 0x31842efc0bf093a 0x16a419681370462 0x1f040858c7117aa 0x1b9c50d85ac826f) (w 0xa7421f8441079a 0x26742e180bf093a 0x3cc09b81bb05aa 0x163439789990faa)) (q (w 0x2f542d4832d02b2 0x4de3e0810b18e2 0x227c27a858b0da5 0x4dc1c78b090376) (w 0x1f042c687d504ee 0x1f746378b088b53 0x9dc09b87c10b52 0x16b62058c6a8b53)))))) (q (q (q (q (q (w 0x8c449785df1339 0x170c19681548bbf 0x4dc2d485df05be 0x1f0439787c102b2) (w 0x177e14e8dc28b53 0x16a45a2cc7112dd 0x4de09b890d0f82 0x31b44ce899b02a5)) (q (w 0x24365828a0a8b53 0xf324cdc995140d 0x16044104b4b847a 0x110427a8da6969b) (w 0x2d6e3428dbe96ab 0x63a5a6cb4d1059 0x1ed20c7c4ff0e6e 0x211227fc7b70922))) (q (q (w 0x3925b2c8470922 0x99c40240e58cba 0x36fc32782370736 0x2da66dd87bc8cbb) (w 0x166a5b5c52d19c5 0x59419b4437886e 0x2114738881a866f 0xf9440c4b77908e)) (q (w 0x2dfe25683bc9033 0xef25c3c145078d 0x1ca46de4b9598c6 0x2e6611e892a972f) (w 0x36a466b8cd10b3d 0x16fc2e284048b3f 0x10fc37384e48b7f 0x2e6e378883489cb)))) (q (q (q (w 0x4fc5cec45716fd 0x115c3784ba38f46 0x94c2be4bad8f46 0x20a440f8965177a) (w 0x15e4346882e8afb 0x29ac4174baf85c2 0x18ac301868d01f6 0xbc2be82e1175e)) (q (w 0x15f6414881f12ca 0x1dfc09c81371746 0x4e45cd87a308ee 0x1e8c22b84770efe) (w 0x2e6e2c4882094d7 0x160c4174baf87b6 0x1d1a5d7cbaf1763 0x207c4148901160a))) (q (q (w 0x15da5dec83308ae 0x125c346871d0b8a 0x235441788ff1722 0x4fc5d68835177a) (w 0x29ac4198baf1056 0x115c5d18137005e 0x273441244978f46 0xb9c34683d9105e)) (q (w 0x85c5b345779036 0x19ec05d8b55054a 0x16442c1882b1b86 0xe9440d82e70f8a) (w 0xbc6b0813f105a 0x3cc4ad8a9291ff 0x874569893d104a 0x11dc3bf88ff105e))))) (q (q (q (q (w 0xb9c22b813f0aee 0x358441a881b0f46 0x20ba2bbc02f092e 0x12ec4128819139a) (w 0x19ec1de82a7096a 0x1f1441388331b86 0x206c1738457103a 0x20ba47fc7a3027e)) (q (w 0x19ec15288190b0e 0x20743e288271b86 0x206c25d813f05ce 0x23fc23b877f0f46) (w 0x115c09f83bd092e 0x15de41a85770f46 0x2c1447fc13f1b85 0x207c41489651202))) (q (q (w 0x125c40d87a305ce 0x115c09f86f0892f 0x125c2bb893d8f46 0x15de19c8e06892f) (w 0x161454584231135 0x209425684970106 0x31a244dc7a3096a 0x1c042c1882b181e)) (q (w 0x125c036882709a6 0x1c1c41085f1105e 0x161441083d70d72 0x12ec25f881d104e) (w 0x12fe3d1882f1136 0x165c31882e101f5 0x303c1c385590ac2 0x2c7c19d8589117e)))) (q (q (q (w 0x2bec2c8881f1052 0x226e2208a1b105a 0x206432382f501f5 0x20cc2cc82ab054e) (w 0xf944108e0d1136 0x1f1441384bf07b6 0x12b424b8457103a 0x1e8c25a88250976)) (q (w 0x335c769896e85eb 0x4e409e877f0eb2 0x1e8c25a882505ea 0x4f609f83bc8273) (w 0x4e63d184570272 0xbd62508423117d 0x4e609c893d1069 0x12c24bc6d909a5))) (q (q (w 0xb945928a0a8943 0x172c23085f50d76 0xf142af44618b92 0x14ac01785171ac2) (w 0x20ac2c3882d181e 0xf6c41785830b46 0x110450d84d30e02 0x12fe0a2877e8977)) (q (w 0x12fc2cf813f0f45 0x12fc0a38758897f 0x17261f685ba897f 0x213244dc1a91c55) (w 0x135c3de85411846 0x8ac73781f30cc2 0x5ac0b18169042a 0x2ab4720493d899a))))))) (q (q (q (q (q (q (w 0x222c4adc5a30a56 0x9dc0368817119e 0x15ec2c185870b0a 0x161c4ad802e902f) (w 0x39741de495b8af6 0x4f43da49cd88ba 0x205c22e89cd12b6 0x1b449e85850b06)) (q (w 0x4f626684ad04ee 0x1d545238e6f1845 0x102c53a89bd0b46 0x9dc2628c8d027a) (w 0x15ec0b5816302d2 0xcac5c28a1c827b 0x4f613b813d065a 0x1b422e829f0809))) (q (q (w 0x1ec31c481784ee 0x2fac09f8319058a 0x35cc42689df17d2 0x1ef446b888b119e) (w 0x9dc43988c10fea 0x36fc34a86850d5a 0x161c017806d102e 0x3234523840b04ee)) (q (w 0x17141708d1f0b0a 0x18c413b8dfb1776 0x4f62c1857b027a 0x1d7c0f98c9b16ad) (w 0x7dc2ed8a330992 0x4f62bd816b027a 0x15ec0b58c9b0989 0x12aa40bc8fb03e6)))) (q (q (q (w 0xcac41c869701e6 0xb841818817065a 0x2e22255c13d11f6 0x19bc36887050346) (w 0x124c5f884170662 0xdcc38087251436 0x134c22084f5077a 0x21a43d48865027e)) (q (w 0x164418f885f0a7a 0x384c41141a38be2 0xc7e2a3857b0b46 0x12ac2e281a3098a) (w 0x5ac24384ad099a 0x115c0824417827a 0x2e4437784ad082e 0x13142a38b8b0cc2))) (q (q (w 0x12b425585c50346 0x13342bd816b090e 0x3cc34b41a3827a 0xcb419588390952) (w 0x3cc1f689be882f 0x2ddc11e86970b66 0x14ac2a38587005e 0x1c042e2816b04ee)) (q (w 0x160c20b84d30e4a 0x15ec31882e11776 0x168c09e81a31bf6 0x15ec0d1863103e6) (w 0x1e944ae88fe8347 0x27b403788c8882f 0x105c11e82c90b72 0xbc6df86950c9e))))) (q (q (q (q (w 0xc0c17082770b0e 0x4f40d189e30612 0x4fc3de406f8b06 0x68e18489e2827b) (w 0x105e0b483030bd1 0x1b45eb845d0809 0x15ec31685c504ee 0x305c1188aea8953)) (q (w 0x7ec6d481d914aa 0x8ac2bd858700ce 0x1bc318822b15d2 0x12a625481630af6) (w 0x7d44a280391939 0xc2433081f302c6 0x7ce2bd84a90073 0x7201cc57b0071))) (q (q (w 0x15ec4f186310b0a 0xe603781f30072 0xe45078b0102bd 0x7d60a38dfc83e7) (w 0x7cc66b803904ee 0x7d20f9c03913d2 0x7cc066815f00c6 0x9dc01c8a0f13d2)) (q (w 0x7ce09f87a48073 0x1e9c3da838901f1 0x2bb409f879d0f62 0x7dc03084ad00da) (w 0x397422086c904ee 0x1a5c2dc899081f3 0x193c0f980f9047a 0x16142c3802f1b7e)))) (q (q (q (w 0x160c170806f0af6 0x3e601c83030612 0x1d2c0318cd702bd 0x7ea031c73f0cc2) (w 0x161403388530c12 0x11045018a1b0456 0x21a4432814709ea 0x1644003885b0a7a)) (q (w 0x2e2a033c57b1466 0x2dbc68f41f58a8e 0x7d62bd816b03ea 0xfb41fb87e100d9) (w 0x151c30585c5100a 0x347c2688b6f1362 0x5141fa875b047a 0x28cc0b58277028e))) (q (q (w 0x7d459a8a250af6 0x1bc03180f900ce 0x8f453f40398072 0x219441c84f509a6) (w 0x18e2c8853d10d2 0x13d40798213113d 0x18c129838f1946 0x2dbc42d886910ca)) (q (w 0x1b8c31685c5063e 0x5a413b8583087a 0x15ec519803902d6 0x347c256806f0612) (w 0x347c25682fd08a2 0xfdc40240638072 0x213460988ce80cf 0x68e03181a281f3)))))) (q (q (q (q (q (w 0xa7c2fe88231a49 0x171401c84d311fa 0x7d62bd83090c5a 0x742958e4100d9) (w 0x9dc2c28b8b1116 0xa6460982fa83f7 0x1dcc4e0821b1b6e 0x1a1438081fb1bfe)) (q (w 0x233c6df84d30d5a 0x7d446087f511ae 0x9dc30b8587005e 0x45401c806f03b6) (w 0x15ec0d1863100c6 0x2e52031c5830612 0x22b20d1c84d107a 0x2d0c41d41f596d2))) (q (q (w 0xb9c34b41fb8f56 0x1c2455b8dbc8427 0xa6c33686470e52 0x8041a942fd8532) (w 0x161c41d802f1a36 0xb8431884ad0b0a 0x20fc17e8a0b1b86 0x210441b87c9108e)) (q (w 0x15ec0ed86170b22 0x134c39287010072 0xc2603784411436 0x5ec18fc2191b39) (w 0x161c017817b15c6 0x1c040ed85911416 0x9e4571438989a6 0x53c11a838905fa)))) (q (q (q (w 0xc0c31685c50b62 0x76c30b85910612 0x1c9438080390af6 0x1614442430989a6) (w 0x180c4fb88ee8713 0x1b432688e908a3 0xf0c4078b5f0376 0x1714017817b0712)) (q (w 0x18c43168587095a 0x13d460488a70606 0x17c42bd82770612 0x2574541430980de) (w 0xe262bd89e3082e 0x2d7c2d1845100d9 0x12b445288230b0a 0x15ec31685c50c62))) (q (q (w 0x30cc03644178606 0x22943f583ed134e 0x11442c2888288a3 0x12b420b829d0f22) (w 0x211446483030c62 0x15ec13b83890612 0x1ed2184c06f0072 0xbf2109cef70426)) (q (w 0x3d40a688a11816 0x1f9c50f82c9053e 0x76c30b859105ce 0x193c356823d0072) (w 0x134c39287011b7e 0x1bc03183090426 0x105e27a87b68713 0x15ec31685c515b9))))) (q (q (q (q (w 0xa7c20b82fc88a3 0x1ec422882e11b86 0x1c9410983890f3a 0xc2411e84d30e02) (w 0xe40ed86170b22 0x22b2109c06f00c6 0x160c109430981ea 0xc2618487bc8427)) (q (w 0x32341de84571631 0x7dc25685db0713 0xc2414f8dc2882f 0xe40378277082e) (w 0xc26160821300c6 0xbc5e189e11b85 0xc2618480390b0e 0x12b42ed82c10711))) (q (q (w 0xe413b830903ee 0x85407d43098426 0x153c26a87270713 0x370a228c0b71096) (w 0x32342288dfb12ba 0x1bc0b182770b06 0xc2410980630072 0x28cc18184168613)) (q (w 0xe42bd82770612 0xf7472543098426 0x9dc6fe8585082f 0x2dc0b18c9d0456) (w 0x28cc031863100de 0x84c2bd830905c2 0x2dc64e82151416 0xc2417086311466)))) (q (q (q (w 0x1bc01c80630426 0xc5a01cc1630af6 0x275c170829b0432 0x8c411a823f05ae) (w 0x5c13e40638376 0x117427e401784fe 0x1b6c02588f680df 0x84e0a283f4816f)) (q (w 0x292115c13f0f69 0x24044b28833160a 0x171440f84bf08ae 0x29ec39b8829137a) (w 0x29620584a5095a 0xf7441780a30eb1 0x164029882907b6 0x1c7c4b7837d1042))) (q (q (w 0xd1405289af1112 0x207c3fb879714f6 0x1cdc27d88e30816 0x102c4fa40539052) (w 0x25a4029405991c2 0x102c40f8a7b12ca 0x43c47040a39052 0xac2948052814b)) (q (w 0x20a452083b3147e 0x299c59440538816 0x212c051805312de 0x2c52029c059014a) (w 0x1cda02cc053191a 0x14c02c80a38b12 0x158c5aa882a80a7 0x1ff44168d610b12)))))))) (q (q (q (q (q (q (w 0x4e42658d39106a 0x161441740598732 0x15640e48396814b 0x16244158c0f16aa) (w 0xd142118ca51036 0x20b42b184870272 0x1c342568829103e 0xf944c386c1087a)) (q (w 0x12fc1de83ad0972 0x207441383c308ae 0x2d5459785588393 0x158c416882b181e) (w 0x16144c3882f0d82 0x2074413836d0b12 0x292184c82d1042 0xeb441083090392))) (q (q (w 0xef425c843d0e1a 0x12fc22b8abb104a 0x160c5c18b7c8393 0x20940e483db105e) (w 0xef425681391576 0x134c36c8457097e 0x20a44d8896500da 0xfc426141c9903e)) (q (w 0x209c4158b7d1676 0xf5c4178583103a 0x4e408a845707b6 0x259403689b1075a) (w 0x2e6c184c829103e 0xef426986d90392 0x124a1b6c4bf08ae 0x15d21cbc3f10842)))) (q (q (q (w 0xe5c26186b907ee 0x207441383e5181e 0xef41d68139022a 0x134c3928457097e) (w 0x207c4b2806d0be2 0xdb61b681c91052 0x2921a6c3750699 0x724184882106da)) (q (w 0x1b6422b84bf077a 0xbb412141c989a6 0x17ec12c83fb0fde 0xf2c34584930b62) (w 0xd3426186b91a62 0x209c4158c0f072e 0x4e408a881d0f8a 0x115c25f83bd075a))) (q (q (w 0x134c392870111fa 0x20b4419843d12fa 0x14ec71584728487 0xdd40d486b90e0e) (w 0x12e469883cb0bf6 0x115c40e87c5104e 0xd6212cc833075a 0x19943dd430987ee)) (q (w 0x4e45268a550c5e 0x3dc167434d895a 0x56c06481c10482 0x20b430286b90cb2) (w 0x12840d8801906de 0xaac153890100da 0x1f144138b05055a 0x12bc414881f103a))))) (q (q (q (q (w 0x1a6426986d90962 0xd3440d8833087a 0xef40e48abb106a 0xdb641284bf08ae) (w 0x1bac202837508c1 0x20743e2882706da 0xd3440d88330962 0xef40e48abb106a)) (q (w 0xd3641284bf08ae 0x121c1e18b9b0485 0x1d62121c1c9069a 0x90c41083dd0b3e) (w 0x20a440f890100da 0x128c5a242438272 0x18ec09786b1088a 0x12b408182430902))) (q (q (w 0x12fc22b83bd0392 0x28920e4c34d0272 0x1762121c139103e 0x3dc2d98dc904ce) (w 0x1cac32c80c90482 0x641b786b9130e 0x12841fb81b1095e 0x134c39286d9077a)) (q (w 0x17cc343882a8193 0x20844168d61070e 0x32441286bd117e 0x17c407182431036) (w 0x115c036808308fe 0xce425f881d104e 0x13443fe83a5067e 0x3260e48139106a)))) (q (q (q (w 0x10642d78baf181d 0x207441384c30842 0x72409c83a5022a 0x12fc22b83bd090e) (w 0x2082071c4d30e4a 0xf941eb882f0b0a 0x167c09c40e381c6 0x20ba07bc1c90aee)) (q (w 0x3dc3ac83e911aa 0x90e0e4813909a2 0x12bc39284891605 0xef4269889f07ce) (w 0x12fc40e8827181e 0x16244e5434d905a 0xe943fe8d61069a 0x8b425d434d8be2))) (q (q (w 0x15e43188307122e 0x13441ed882f1a3e 0x227a116c1c90272 0x20b46b08baf181e) (w 0x2d52183c7fd070e 0x20ac2b0882d1ac2 0x208418385890782 0xd343ac8069045a)) (q (w 0x38c412824308ae 0x1ff441a813909a2 0x12fc2be40e38392 0x4e426880e30192) (w 0x1d62064c1c9106a 0x20bc06483e901ee 0x20d407183051be6 0xce409c8829103e)))))) (q (q (q (q (q (w 0x962064c1c9067e 0xcc43688b8909ea 0x20cc47e85fb06ea 0x1c9440e83a5104e) (w 0x34c41de84b909a6 0x10d425f84571576 0x32441681c90106 0x72402c8a928107)) (q (w 0x32455d88250c2e 0x303a02cc457097e 0x20aa071c0591762 0x17c44168bb1174a) (w 0x134c39287010106 0x1c1c071843d0e1a 0xf5c19886d11b1a 0x2aec02c80a51042))) (q (q (w 0x115c1de84b9104e 0x7241d280c9097e 0x20e3e08059903a 0x4e404182051689) (w 0x2c5c09a408380b2 0x814617895119a2 0xce409c808308fe 0x1640fe81c9067e)) (q (w 0x20e30387ba80b3 0x37ba052c1470019 0xab439e40c985ca 0x1ccc314857281c7) (w 0xa7c18c40f7879a 0x7260fc843e8273 0xa020fccdc1062d 0x1e6a116c8251792)))) (q (q (q (w 0x1f2a121c83514ca 0x944734259821a 0xcc66d58a3a860f 0x2d521a6c4a11145) (w 0x36a43f1436d8ac6 0x2fc1a643b38d62 0x1fc44e1845714b2 0x186411888c31102)) (q (w 0x35c427a865b0b8e 0xfdc3fd850d0686 0x1a2426987251146 0x28540b3816d02d6) (w 0x22ca1a6c50b0a22 0xa5c0fc43c18b06 0x6160c2802e88a3 0x2d1c13e82971965))) (q (q (w 0x220432486d902f6 0x1614269802f1ae2 0x20a434485870b06 0x28544de823107da) (w 0x142c0b6898d1bee 0x11860b5851102ce 0x6ec2af83c906d1 0x1c3c18681091612)) (q (w 0x9dc0bd82530922 0x13d4017816b02da 0x11ce21e870d116e 0x42416f8b230c75) (w 0x5ac0b6870f061a 0x115c650878e8213 0x202c3f882b5095a 0x16c41f689d51516))))) (q (q (q (q (w 0x20a408482310b6a 0x13d4269872508e6 0x161445b8d711102 0xd0c1a085870b06) (w 0x5ac0b384610a1a 0x3cc498410982da 0xd4c6518075061b 0x14041a685851102)) (q (w 0x228c259885d0fbe 0x5ac0b387fb0212 0x10f4371858702da 0x11321a6c8b70a26) (w 0x124400c858500c6 0x9f414088b709ea 0x14041a6882902f6 0x5b40b5816710ba))) (q (q (w 0x19242c3802f0212 0x1a8c21e870d09a6 0xf02031c3c11722 0xa5c4dd8e4d069a) (w 0x5b40b5816700c6 0x24cc14b89f080c7 0x5ec269864904fa 0x161c01785831ae2)) (q (w 0x20a40b5816d02ce 0x18c4c68a150462 0x2b32031c5110a16 0x4260b6816708a2) (w 0xd364c6823108e9 0xba45ff88290212 0x4260178843038a 0xd3642181c50699)))) (q (q (q (w 0x136c331811501f9 0x1241c7844d1702 0x2c411b80f3070e 0x16e45e1889f0e1a) (w 0x4241a684f5087a 0x22dc6b88881038a 0x161c01785830b0a 0x1fec031884305d2)) (q (w 0x59c3ef85010682 0x1132031c16b02da 0x13d4266843d0e1a 0x26244b68d710616) (w 0x59c0b685830b0a 0x1e3a058c06302d6 0x3cc0a28829187e 0x16e45e180fb047a))) (w 0x109805e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,163425615864559321056148537350),(2,1026919682631073927),(4,1026919682631073931),(6,79174099320848),(11,767611684168065468537604784168),(13,59485062437019639940397353020015870024),(14,995415378846400626),(23,1425454),(26,1630361895557636173),(27,761192459397087372),(28,139104395567159),(29,4381532852081048213366829793575056),(30,1121499123834839191),(37,12618090910408166268950),(38,8486484122404553154610),(39,774704908217745549),(40,126456119214201),(41,986406528108871734),(44,119309226369078),(45,846779546564911218),(48,76473745632143375913828466),(49,16913408229),(50,1080981572138762329),(51,522480784801194034),(53,9003029041347177382002),(54,14362787926),(55,544997684231725112),(56,66498447057536491931697290),(64,72544035503384064085073952),(65,1103501218133999731),(67,6494042137350181625991),(68,1121523865061097589),(76,13892706350),(78,1117024664419754118),(79,6937153602761000305435512970862614),(80,96723363809133159824875552),(81,1859791),(82,79174099320865),(83,14362820694),(88,8892362070104971501610),(91,1062218445477205542467281805334),(93,25841274978329),(100,33798608172834084806772845579677294219875745857570),(101,132503701987442),(105,1121523313090437255),(106,986406528176316550),(107,10201727009),(113,544961395582771217),(114,93997229354213564211183636),(115,1540279456911474758),(117,7969682573058819367047),(118,1010265462141132818458998226976),(123,594266230589977039944330657839),(124,6125901788082387373775800200724527),(125,4026925088),(130,193520221224992),(131,109412029908202684592807978),(132,69217423157847956222599216),(139,69521278376644494559854707),(140,927840490828922958),(141,5792975779010389852296),(142,1558296054712582170),(143,12765664863547799822362),(144,777502516148421481818412220463),(146,104576326629737570555781146),(147,307042076882518938999410982946),(149,84672462856327),(155,14429937839),(156,1441218405239021600),(157,32438747373585),(158,136349911810081),(160,30789479899153),(161,968356942677360673),(164,9262120995),(169,106663836205190),(170,106664104640646),(171,873801143792525446),(172,15234842758),(173,14905419600110310195234),(174,106663970422918),(175,106664238858374),(176,106664775729286),(183,1026919682631098536),(191,1558296054712647754),(192,8412683683694915371161),(193,6973707030560253460595),(194,10335952942),(196,788223404620783751),(199,9187564036076602826866),(203,819750800968704134),(204,1035923583082487942),(205,1035927981531652239),(206,34155844162791870029905949),(208,1612345298024603689),(209,74961444560395731504414752),(216,12618090910408166268998),(218,136905573990569),(219,1540279456911376406),(228,47834259308566),(229,52174531574135881641439197620817240110),(230,10994736881380184383498),(234,95669055742090),(235,102266125508746),(236,102266259726474),(238,118209782366265),(240,7383589410300383433029353218596896),(242,3166841946426044110890936057734487742502641690),(245,6420237132911327920264),(249,102265050841121),(250,104581233963596472277155899),(251,1139547609687761010),(252,4026990640),(253,7600896313666168094752),(258,11745337483),(263,9335079424828693086347),(264,1035949424760234190),(265,1245217),(272,1441218403963764753),(276,9187577558973266985127),(277,126454307012641),(278,93699794620288599509483542),(279,1540279456911474710),(284,1382802750310584181911351040286974821047517218),(289,93701048998885614040694806),(290,1117019163707261062),(291,127243907139973097386860582),(292,1080959577744703520),(293,100617462112370),(294,102816485367922),(295,102816619585650),(296,102266796671155),(297,100067639189619),(298,102266662445171),(299,2535548808413805732673688350990362),(300,986390583378493498),(304,1139531116342124698),(312,1139547609688113266),(314,856720401243530424248489656346),(322,465521978879489530049099808910),(325,102814740168737),(328,66195625441946407068024947),(336,109411771653779054783848495),(337,9334899244551123501081),(340,277330306792439746886575341625),(344,102816619053134),(347,1558295504352788506),(354,7870322672225898957079418149060642),(358,37783211921946417352228890),(360,1121516168144158835),(361,1080966727188471920),(373,11585118260682304167978),(374,14020088509751536082989),(378,8117553800061971415155),(381,2515266397298923014271456770277404),(382,33801217365467661710479232388333880489371964375074),(387,6863013036624731758707),(388,6937391256114866212516770131591240),(390,118209782071323),(399,3991996744684384869592982791661288652735299618),(408,563012083009683516),(411,9335174029561080242357),(421,96723363809133163582980128),(425,19109822912281631034617071769791774734),(427,1504245711217672206),(428,846849518089030855946956030024),(432,1040450275608486038),(433,8043748803866770071667),(435,1135039055814598703),(436,463901001343385614),(437,1035945575462789254),(438,4612203994514123972650),(444,134702188298408),(445,1049465170840576134),(447,9187577548526832779416),(448,12618117929805699014681),(449,85771169087521),(452,11878760480),(454,7158183480143924772998),(456,1139544862250991788),(457,6863017558368448749683),(459,517967839459205205),(461,11585037196439035723823),(463,113263389532298),(464,119860459298954),(465,13893197963),(467,1121496924475826326),(468,131951865233441),(472,50583642456090),(473,66196510962232488331813009),(474,995409330391179406),(475,1486237360290619402),(478,6174736416),(483,83568990887960),(485,563016481593032760),(486,30790016974870),(490,9150422798818159239223),(492,50031738830877),(497,8295815047059457006195102043095072),(501,111230473644506514119319576),(503,968360241749172248),(506,10200817688),(510,5132066192780362879432480383238258),(511,123314123359377918959812633),(512,282280555386464868729455443995),(513,846853145309220565352855535686),(514,66528238829624),(515,118211795902578),(516,76472970792321186748522610),(517,120410953375858),(518,119861130461395),(519,117661972979827),(520,119860996235379),(521,119861130453107),(522,33853797224860848480419874),(523,1117005969499824145),(527,68725382774813),(533,11806479219253095694365),(534,9335043359741346840601),(535,76473745596093685287944306),(536,6936786505969716887692),(537,702640715096104976),(539,61146921975065661993044060364001869858),(542,416),(543,428),(544,424),(545,32438948806682),(547,8855473083357954695207),(566,2434136767347830231678982132613144),(567,91282754466637057448337422),(568,968391028141899890),(570,68723436568618),(574,896319142465953906),(577,2515318406800869481699317691990048),(578,68725382709277),(584,517972787932479526),(585,63779392733266),(586,3691380761),(587,343),(590,118207634554904),(592,517963990832963606),(603,4612167953620597448730),(607,12214255649),(609,2515266406971510306941989988876316),(610,9335079443522806939842),(611,15052993573043837698114),(615,68727262249052),(617,420),(619,66524144861216),(620,563016481593065532),(622,68727262109756),(623,871585959134056323021737222176),(624,1558330689328922698),(625,842273745968218226),(626,284756435575738609517805649926),(627,34760565381070958293868591),(631,277331515939561726011110711330),(632,27808651491857247890653213),(635,194620672491619),(636,194621209362531),(638,544997684231733304),(639,8486204898674880069660),(650,986373539807412257),(656,1135020366264647741),(657,1080985421168099484),(658,6369444173129812637842476311650351),(671,13282196226605859799080),(672,32438814507037),(677,626472923849565622568469332082),(678,8855486620552029077654),(680,1117024664621220008),(682,463919145969901590),(683,32342566095827116572925966),(692,4243215057748501389391),(694,9334894772295564476554),(695,8486322008206566809616),(696,1261591),(697,8855256894083166822423),(703,131957301805227),(704,486447589735653418),(714,940931153109909574209830871072),(716,544997683224838176),(720,563012083009732650),(722,6863013050369096867955),(723,109416530913750071848165423),(724,968370138360529046),(726,8080642291464701821042),(731,134704335839346),(732,481918149437308975),(733,134155586912370),(734,134155586650226),(735,7748434218219788238904),(736,981902925864427635),(737,124258908258418),(740,134155586125907),(742,9187564044322335940742),(744,563012079788089376),(746,13724918087124272185396),(747,13724936101522781667380),(749,139104933027954),(750,136905641074802),(751,32989040082969),(752,1974318),(753,1139531664151781490),(754,1139547609620979900),(755,1139547611030061237),(756,9335169523759611019379),(757,846820507706404471567714803734),(758,1121499123901980838),(759,9298276030114096889970),(761,517972787932512298),(763,311),(764,463918595676839958),(770,14315123812294747291714),(778,1441214007192518703),(783,9335151500564874297500),(786,68726725247035),(787,594273485251992125911155195951),(788,62126165450784),(793,1139544860908814445),(795,9150666037730405482528),(796,14351864145614343323654),(797,14698127502),(798,14499438098204019736582),(799,14315123789751604543522),(800,2312442300355490579888528234397714),(801,14942159955973048975366),(802,15089733908562725388294),(803,15089887040847405711394),(804,3449143),(805,3481969),(806,26391433527334),(807,3547451),(808,463901001410535438),(809,3186959),(811,3318031),(813,111829881547431942942285874),(814,4243233067197262110767),(815,3186971),(816,10470162465),(818,139102986346675),(819,3514653),(820,14499591230488700059682),(821,6107537434),(822,14794739135668052885538),(824,3187043),(825,32989308600346),(826,10884029392041627942946),(827,12282183815),(828,2150183023526277184971203076702218),(829,3959816221),(831,118210050629785),(832,544997681010171936),(833,1121528812863414441),(834,3547439),(838,62126433886240),(839,16174833742),(840,69520097640890996886650995),(841,4612208486015968870432),(842,3547447),(843,517946946456313882),(844,3416379),(845,7158178969397471821958),(846,14020088512500852293692),(847,12765664863547799822410),(848,9262121027),(851,563013732679901276),(852,2089335797133173826439968242941962),(854,3547457),(855,842273745229897842),(857,3187015),(858,427411269541433626037819477481425268195334),(859,3318091),(860,14942313105852063088706),(861,15052993570294320398402),(865,2211005499581924213504224828604426),(866,9262121061),(868,3481935),(869,1080966175620202557),(870,8486430074260350001227),(871,3187027),(873,126453099315302),(874,1585335794216992797),(875,3383639),(876,3449175),(877,3514711),(879,309519165923802810023391125536),(880,3383643),(881,3416411),(882,1035946125889749142),(883,3514715),(884,871585959134110393705593700384),(885,66527433523256),(886,9150427329908933083256),(888,68725382578205),(889,66196141802109452939427862),(890,3514721),(891,131950657454192),(893,85771169087516),(894,8855364982675931365464),(896,3449191),(897,1121530463137489065),(901,8080637777418975797363),(902,3416427),(903,846779546229653676),(906,37783175028475312430604314),(909,136348703965304),(912,34154183757651457591156758),(913,114857251103380091947417678),(914,3449203),(919,9262121066),(922,14429905050),(923,1884387),(924,1859759),(926,30789479956497),(928,4612208486017848016928),(929,11745239067),(930,1139534962686836850),(931,9335043359741414146080),(932,3394610785512663367712),(933,10470228001),(934,113813011087499),(935,684626314170916880),(938,136355885326525),(939,1072111691360620170398830813226),(943,16376160370),(948,15369109617),(952,1117024664419123305),(957,83572145831960),(958,69520835506133846053937167),(962,14698537099),(964,8855364976076176875535),(971,986406529451376754),(975,6899906536316687401074),(976,119861331779699),(993,12987588775371151704143),(995,9335151499467107565724),(997,102263843504186),(999,15052993573043099418649),(1000,626472923923406661850783613042),(1002,113258959781966),(1004,9335133469124001595504),(1005,1892398),(1006,119856029548634),(1011,1441184320109936669),(1013,481935743771099215),(1015,2454431560583041301546289728946210),(1017,117659959247000),(1021,1135006073687965820),(1023,1139547610761887858),(1025,972895730905047175),(1026,63779392602162),(1027,69521130482871455388450832),(1028,846779546564870258),(1029,9298280537012527595635),(1030,75264524628593670587252920),(1032,13872496542763753201751),(1033,12282175630),(1034,842273746773524594),(1036,34155844131266672168673314),(1048,1139534964968824946),(1061,124259646742642),(1079,124259109585010),(1080,1121520566459342962),(1096,1666451723256750181),(1097,1134992875118633051),(1101,2535561198091285641910035719594018),(1103,58830449360938),(1109,1040433780785995891),(1118,626472923923375135006473601138),(1126,626472924403031014418811519090),(1130,9335169526510537777267),(1133,124259378307186),(1136,8338914727845095194738),(1139,837770147146154099),(1141,9335174021861613166706),(1142,136355549659256),(1143,8597218685024632193230),(1144,1585333595462623264),(1145,203417369329699),(1146,1116999372497830022),(1148,1117024659184681049),(1150,3449209),(1152,8412692696941886718105),(1153,411078048925822023393198867443441444667426),(1154,4237311745521495003114192224007398627341623330),(1155,130872972157180921396854798),(1156,1121520564580032626),(1157,71946493676244855658828510660783128590),(1158,1116992773346951200),(1159,13624361099),(1160,3481959),(1161,120410952933529),(1162,968376736503914610),(1164,69520097640890996886724723),(1165,100615380738099),(1166,11142297321521979711530),(1167,1441214006924009504),(1168,1080983767806247005),(1169,427413596380028176164827685574127175155752),(1170,1080949679992578107),(1171,13892788359),(1172,75263971167721363864731762),(1173,481917599077490714),(1174,11142315338119512449038),(1175,106664641511558),(1176,118209782169742),(1177,1396182408629731366),(1178,1441220604195176496),(1179,9298276030114432434290),(1180,113809789468807),(1181,139104596893867),(1183,1121523864993988761),(1184,118211392774289),(1185,1139513522008596634),(1187,623997044287575753677314777203),(1188,986391135013691527),(1189,1116995522328051832),(1190,5132066192780547351371318876627058),(1191,117657006293078),(1193,120409543901371),(1194,517964540790104090),(1195,138547727220860),(1196,837755852756664378),(1198,1116994974383554617),(1199,14362001441),(1200,3481903),(1201,14698004619),(1202,9187505488733838868674),(1203,14429593735),(1205,12765664862997775466522),(1206,16980418780),(1207,100064820248630),(1208,113809789468811),(1209,6936818046562150465651),(1210,517946396431958042),(1211,1040432131183337622),(1212,76472970792326687528386754),(1213,1117010367546597430),(1214,3416445),(1215,113811198754843),(1216,11437526324480443850790),(1217,13893066891),(1218,1121499123834757255),(1219,14315123807345938333762),(1220,16980418748),(1221,1139547609419415666),(1222,15369388146),(1223,121510733439126),(1225,120409073827982),(1226,118209245290641),(1227,824243954093662236),(1228,102814740168794),(1229,1080982121894764697),(1230,14430003350),(1231,1139547610090455154),(1232,1139547610493419634),(1233,1360149213027319846),(1234,972895730300936330),(1236,1116994972370288697),(1237,138550948626493),(1238,1035930179346415677),(1240,9187505488733100589209),(1241,138548934950973),(1242,1080966725309087856),(1243,1080966168439021611),(1244,94908720322759058757402671),(1247,76472970792326687394119834),(1248,1441182670238515217),(1249,13893034119),(1250,1139547610090717298),(1251,8486484158686758821927),(1252,118207835914375),(1255,9187514494833447780466),(1256,465523393786755840861655188370248951742470),(1257,842270998531358858),(1259,2170465435547780508135207559380998),(1260,9150404799263056519191),(1261,14497112150),(1262,1693419988129865753),(1263,11142315338119445266446),(1264,136346555850807),(1266,60487216347533177735584826015986638892),(1267,13651153631026661179442),(1269,616567892931419408538531381442),(1271,842274297670066290),(1273,24294293571),(1274,120960977617083),(1276,11437499272096421175334),(1277,11806425144171730042905),(1278,10335928343),(1279,13208332681418425950255),(1280,1135033560404377661),(1281,107212048482320),(1282,11807033199944372977696),(1283,16107815056),(1284,1585335794418778144),(1285,3758489632),(1286,91282385720947998554710030),(1287,136352528539703),(1288,11476877451),(1289,626472923923307568365598613618),(1290,1099002566443196530),(1291,842274297670320242),(1292,277330306866150144393750085666),(1293,3481963),(1294,107214867447922),(1296,1135043460169924701),(1297,103367400792108542871592982),(1298,139101241565341),(1299,20771621605576233810990787261303758882),(1300,104581381537576550012780570),(1301,837770147146031219),(1302,138553096110173),(1303,14698438810),(1304,1121530461929537689),(1305,1139547610761625714),(1306,139100771664029),(1307,1080959577744670752),(1308,131951059410991),(1310,9039742366815723110515),(1311,118211594215559),(1312,8412701704137785655410),(1313,118211594494102),(1314,1085497268138115104),(1315,1017928976990388338),(1316,76473708626048742719709299),(1317,136351858401432),(1319,7933050325029493072014),(1320,9298140883638609731611),(1321,9187577558973267247304),(1322,139100771729565),(1323,113813011087505),(1324,8486326530506415587462),(1325,60452489771367092628586630),(1326,2028404386284037923462673126735878),(1327,113813010628679),(1328,1139547610493157490),(1329,10335953035),(1330,1396146123604959254),(1331,986406527370879090),(1332,96217603448967),(1334,131953610326070),(1335,127005137133706),(1336,8486186851289478258712),(1337,136904835883177),(1339,968380584526274698),(1340,563013732679901244),(1341,120410617782426),(1342,14698127510),(1344,6174728217),(1345,12684034080),(1346,108205650081569638412247110),(1347,68725584314442),(1348,16617195862012337906097615151594356742),(1350,1441220603993653277),(1351,100616656593031),(1352,120409141239986),(1354,13356005721448725102666),(1355,76471716269594692771987590),(1356,13318999609771288756258),(1357,1558314196654440474),(1358,86321394663530),(1359,13892763793),(1360,13208413748962376736809),(1361,1139547609687883890),(1362,84672462856331),(1363,13892796561),(1364,52174511276858908223245567086349860904),(1365,626472923923262529070790058098),(1366,359),(1367,2312442300355490579888528234397719),(1368,2312442301262406305528384630046738),(1369,1695790),(1370,1121520564311597170),(1372,63228495937586),(1373,68725584363552),(1374,1017933376915914866),(1375,916145150349553544317935140914),(1376,103911432511520),(1377,100065222451254),(1378,1121530461929758904),(1379,118761685926023),(1380,1139535512979595432),(1381,1121530462130856089),(1382,569508639911113083534869594227),(1383,8080367507011749019670),(1384,42041886263639155932326145372989120626),(1386,8486331036855090659496),(1387,9298239938636793921578),(1388,8080637787865074450547),(1389,9335151504415446753448),(1391,6936818044912748806259),(1392,297140974714950986839901093940),(1394,76473745587107379573063794),(1395,134702389682291),(1397,83016886444082),(1399,777502513860601809037712285722),(1400,13355892871),(1401,986403780672577675),(1402,517249969341432039186687935647780430217282),(1403,846779546565034098),(1404,1121523315305160857),(1406,1040450275608510671),(1407,1228827),(1408,1228939),(1410,136351656902713),(1411,113259361976353),(1412,842273197286178931),(1413,986405979695562867),(1414,9335083945472898482290),(1415,221199),(1416,76473745587108477003858034),(1417,1139547609419292786),(1418,131955221250102),(1419,819741454247182390),(1420,75264635300050911911919730),(1421,15089999657227509891106),(1422,16617114724944771795730637837180223498),(1424,8338910223695779127410),(1425,95669055742095),(1427,9298086840444423700512),(1429,563013732679901275),(1430,9335174029561080512725),(1432,1117024661197946937),(1433,11806479223651947700256),(1434,119856431841313),(1435,614090803521155593098198638624),(1436,1135026966689980494),(1438,9664544801),(1439,131955221045387),(1440,986406525491798130),(1442,118206762106934),(1443,12618036865563303231567),(1444,138554572243023),(1445,517946396499173398),(1446,7600878272880251945002),(1447,1163287),(1448,221207),(1449,1139544862251253964),(1450,517973337956999210),(1452,10201415713),(1453,303),(1454,1441220608355901472),(1456,118211594018951),(1457,14020966716625668972576),(1458,8486340006663701348390),(1459,307042983687456028022492430370),(1461,108203325485551235583762470),(1462,14315123789751940145186),(1464,8855473096552094556231),(1465,11806461172968749006865),(1466,1639378441600868396),(1467,886434588225968631786351575087),(1468,103375480398456633684475911),(1469,1441184319908610073),(1470,846820506821127387566534443087),(1471,14831779872),(1472,14905419600110645796898),(1474,120410617757883),(1475,10201292833),(1478,986394983169990798),(1479,113812004118673),(1480,413),(1481,136901546647641),(1482,8043618171435868438560),(1483,990463861641951598581708652594),(1484,4243233054552609906714),(1486,14832836640),(1487,119861331804371),(1488,136905572950073),(1491,1139544862318362829),(1492,1261583),(1493,931043344219167655751412285492),(1497,927827290380279867),(1498,1441220604195176480),(1499,1441220604195110944),(1500,1139547610493149365),(1504,927784408151613483),(1505,481918149437284378),(1506,1080950231963582576),(1507,1558295504352813130),(1508,981868287690743863),(1509,8855419001679251103786),(1510,96723216235194864068059168),(1511,335),(1513,130306826453197),(1514,842273196279382070),(1516,8043708243432174190624),(1519,106665245892762),(1520,1950085030084952078),(1521,11806479189566281744401),(1522,702645112874147868),(1523,6899906535768877908119),(1524,3800385095994014294027),(1525,11437373171306787553299),(1526,1558361475721683018),(1527,139102919409821),(1528,199018786078797),(1531,3367548648892260790728930442054176270729756678),(1533,981902926401323098),(1534,100615448510550),(1535,4612167936026800947247),(1536,963870386017198219),(1539,873799495061913738),(1540,1035930176594927674),(1543,1035927977571672118),(1545,91277847448039477437923375),(1546,15369617521),(1547,12550643862),(1548,131956832059494),(1549,563012082002780192),(1550,1117010915222438008),(1552,131955758317654),(1553,120409141239978),(1554,1116979029653635192),(1556,837768498281513018),(1557,120409074057386),(1558,11745280135),(1559,11745304711),(1560,16108003534),(1562,102264245706810),(1563,113262181089338),(1564,76171181694447438407262240),(1566,12765849518829103366203),(1567,12282183833),(1570,121510666354899),(1572,131955220676625),(1574,833262149740863630),(1575,113811735650449),(1576,14429905038),(1578,113260167569436),(1580,131956026753114),(1581,1116978479696125980),(1586,37783396502000237560561704),(1587,11745222672),(1589,986403780940742794),(1592,118209782038662),(1593,968374537145409671),(1595,118209782096015),(1596,118210855911559),(1598,119856431841359),(1599,119860593033306),(1604,102814740168732),(1605,1139513522210095274),(1606,1974499),(1610,13577348635934797389872),(1612,7969898747490334834833),(1615,1896078671618916402),(1616,6174736409),(1617,12765628834750780792858),(1620,68723436552224),(1621,13355929156955920621615),(1624,873799495061684358),(1626,136349643120727),(1627,136353804386393),(1630,963883580156223566),(1634,83569997979735),(1637,1044952773643403353),(1638,7158183480145334190214),(1640,84122774093878),(1641,119311374590104),(1642,119861331779735),(1643,10268844167),(1646,4612208486565456117789),(1647,120406858768467),(1649,13208386729564038815782),(1650,981886983818403975),(1653,138548129792079),(1654,138552290705532),(1655,113260167823388),(1657,126453501706319),(1658,9298194954321929101383),(1660,14429913271),(1661,75264635363083714307678358),(1666,9298276032309361516649),(1667,11745280145),(1668,873798944500670602),(1670,873799495061987466),(1674,9150548929847785488473),(1675,13087727702),(1677,13355924648408021327914),(1679,1139543211641249949),(1685,8412557571359201657000),(1693,9298001285247925452954),(1696,68915671629080378624761991),(1701,11437499272096421175318),(1706,100615448510488),(1707,1139514620849135674),(1708,6641602578040793268257),(1709,1139547609419391129),(1710,8486430115490425069607),(1712,837769589873303595),(1715,981870489935855709),(1716,702640715969118241),(1717,68915413320611903751454753),(1718,85772108693537),(1719,810742502202146832),(1720,1035926881885814886),(1721,9150620988537844391975),(1725,1441214007192444960),(1729,16711983320),(1734,14942425704639981224002),(1735,175929981108249),(1738,106665245892765),(1739,2434178864865948503441732438204450),(1741,15053106169082238533698),(1742,487304290122605574901487157182466651111458),(1743,6863017558368784269427),(1744,15053106176229534048322),(1746,411078048925814595148352666896638757109794),(1748,10537279627),(1753,792729753094307879),(1758,921139219441970303187357696050),(1759,432),(1761,4026990624),(1764,32989308665882),(1768,16107815018),(1769,108202661326189092844003375),(1781,138552290541681),(1783,4125806661722910743014263376384913609589063714),(1785,626470506071704371203474423965),(1789,1139543211641364653),(1790,1116992772810154000),(1791,96723215973965194959642656),(1793,8892091831589153112200),(1794,12765709907790410670106),(1796,1135039057962598461),(1798,15052993575241854238749),(1805,206716307021912),(1811,9335043388333347782801),(1813,309515236398254127625273671714),(1814,85771571290140),(1816,9297978718315480530976),(1817,9335043392731394293913),(1822,1612413468081176614),(1823,124806852042890),(1824,108202698242195238399959087),(1825,1693419987324821559),(1826,13208332681419566997542),(1827,84672664182919),(1829,1117005969499996217),(1830,9150404814659709632569),(1832,131955221282874),(1833,1121530463137374361),(1834,11142527033691016134703),(1835,86321730297995),(1836,1139540462795194525),(1837,1080962878159519856),(1841,594245071879327059109264850984),(1843,113258959782001),(1844,122407096840672632358789126),(1848,108203104088588605979025455),(1849,13825605738),(1851,1116994970222714923),(1852,648550785088839696),(1853,1080966172666880043),(1855,76473745533047689356681368),(1856,131951596797985),(1861,1116994972370542650),(1865,1135043456009175133),(1866,1135020366264770638),(1869,1135024764043100249),(1870,1035911484024758359),(1872,1080949682677350433),(1874,1135026962529394781),(1877,69521167673662056447795350),(1880,1135009369000632363),(1884,9150553451042148909206),(1885,138548129792113),(1887,1035937327380496551),(1890,1080981568514555993),(1891,13892821131),(1892,963872585039945786),(1893,963856092365529116),(1894,873799495061840010),(1897,14698029195),(1898,1040438178900009098),(1899,12282110087),(1902,14429905041),(1907,10537320587),(1908,9150512881256066572303),(1911,109412029908191688335450154),(1917,120408268578961),(1919,131955220889734),(1921,1117024663345430617),(1922,1117010367815032890),(1928,11745222689),(1930,102264782405665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577436 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc45b81c50161 0x2c32058c5870582 0xc2c266806b0b0a 0xb04058862b1312) (w 0x5ac288850b02da 0x2c6031850f0686 0xb84287850d1489 0x262418287b3027e)) (q (w 0x18e03180b11086 0x262417085b9116d 0x26341188843005e 0x1334586806a8163) (w 0x163431589890616 0x5ac288850b02da 0x2c6058850f0686 0xc2e14f845d0b31))) (q (q (w 0x51c3d98efb1add 0x5ac0b68167027e 0x37e06f85a4869b 0x22da1e0c0631861) (w 0x22ec017821d0212 0xb84058884300c6 0x163460a40b19312 0x18c45d80b1089b)) (q (w 0x14041f18da08163 0x22ec111885d0fbe 0x306c5db88b700c6 0x1fec03188bb1086) (w 0x5b40b581670162 0x12cc3a1871487c7 0xba4045863b1146 0x4fc3d980b10ff6)))) (q (q (q (w 0x1a8c1f181471ade 0x5ac0b388431722 0x874084445182da 0x22ec45b8451005e) (w 0x2c43fd82e900c6 0x210c0b5816d02ce 0xf8c788863a8213 0x263411885b9005e)) (q (w 0x130435188a30f66 0x22ec1988b910966 0x2c43fd82e900c6 0x210c0b5816d02ce) (w 0x1eca058c8b70212 0x51409f878f0cfe 0x113445d41098162 0x200c04043e380c6))) (q (q (w 0x18442c488c31c9a 0xef41ed84571102 0x18a414b850d0a22 0x4240b5816d02ce) (w 0x18c45d83e3005e 0x166c1f2889a8103 0x21743ef85010c3a 0x424314868d043a)) (q (w 0xf8c0178b910e3a 0x113604080631176 0x12b42268635118d 0xbc34682e10102) (w 0x143c288810907c6 0x2062040c0631176 0x14046e180fb04c6 0x12e445d885d0fbe))))) (q (q (q (q (w 0x5b40b581670ff6 0xd34256896d00c6 0x18c45d88b714f2 0x25b43fd84b31146) (w 0x5b40b58167095a 0xd361d98d6e8213 0x424017868d028e 0x21841a18341067a)) (q (w 0x12cc45180631176 0x25b43fd84c10f66 0x5b40b58167095a 0xb8443089528213) (w 0x1fec25988a30212 0x5ac05884ad12da 0x3452084c16702da 0x59c0b684571b06))) (q (q (w 0x4241de808102d6 0x51c1a687b28103 0xd0419e8081027e 0x5b40b388610686) (w 0xcc445b408182d6 0x13544b687fb05f2 0x59c1a183410f66 0x18c45d816b02da)) (q (w 0x1da2040c0810212 0x2c41e08081171e 0x1bca031c0631176 0x1dec5fe814508be) (w 0x2fc1b48cd112de 0x264048802300ea 0x2042c48d708103 0xb7c614872f038a)))) (q (q (q (w 0x5540af816102ba 0x8c0488099125e 0x26624c8081865a 0x18a2058c6291091) (w 0x5a41294109852e 0x59e58489d303aa 0x1c619f842500e1 0x2b3a0b5c45d1ae5)) (q (w 0x5ac141416d88ae 0x1b6c34a822f12f6 0x21bc21f8dbf0462 0x1624529802f0e6e) (w 0x5ae19d806d0b1a 0x13d4269823d193d 0x25bc39786d30f96 0xd062ed8a52867b))) (q (q (w 0xd0e19d842714a5 0x2744b18cd5081a 0x37404880d90b12 0x5140848cb0869b) (w 0xbc1a68d550dee 0xd3606c832d0b1a 0xece1f680bf0391 0x31121a6c5850699)) (q (w 0x5ec39043c18932 0x16344b786d3005e 0x2fc37b8589093a 0x25321f1c0db069a) (w 0xb46031832d05a2 0xa5c5828a870486 0xfb405f8281045a 0x111c4fd8790845b)))))) (q (q (q (q (q (w 0x20d2116c22d02f6 0x2a1c14b8b0505a2 0x8b4412882f0c52 0x1a8c269864907da) (w 0xd3439b8ab31722 0xe1c1f1839d0b12 0x117c1f5422d8b0a 0x14ac5c88acf0e3a)) (q (w 0x103c1a28271070a 0xd0c031806d065a 0x2b3a0b6c06d02da 0x1634017816d196e) (w 0xac1e0806d017e 0x16142c480e1003e 0x8b460083a1093e 0xe64206401f869a))) (q (q (w 0x8b400f80e1867e 0x5b624f8130803f 0xe820fac1f51099 0x7c06880e10746) (w 0x24b410d800c845b 0x30ac03a808d0f96 0x5542c6802f0262 0x1cbc6df8685093e)) (q (w 0x8b41ce832d125e 0x293c006c01f019a 0x1b452f81c8803f 0xd341f680bf003e) (w 0x342538099001a 0x4a400683d0803f 0x724036401f803e 0x7c04cc3470892)))) (q (q (q (w 0x7e1a683ed017e 0x112403683470765 0x2cac4ab422d869a 0xa0460e82971316) (w 0x134c47e864913ba 0x1cbc37b849d0b8a 0x5ec2c28abd0b7a 0x24bc4b781590da6)) (q (w 0xd3419680bf0fba 0x1634017801f19aa 0x8b43a642438b12 0x109c0b542d1801a) (w 0x90c06d8585081a 0xd341f680bf05a2 0xcf20b5c01f19aa 0xf44094809102ce))) (q (q (w 0x16341a683ed0b12 0x104c06d800d045a 0x1c2006c01f02d6 0x50c6b5840f0852) (w 0x57c006808d0252 0x18c196816102ba 0x50c0ae8a5a803f 0xee407080d101b6)) (q (w 0x4c402e83a10672 0x176006832d079e 0xac1b5833b0819 0x50c55e402b8892) (w 0x34196801f125e 0x8c04685890e6e 0x17401583d10122 0x4a4040400d8b12))))) (q (q (q (q (w 0x7c04c83d0803f 0xd3400683ed017e 0x7c1e7816c803f 0xfa4223400d801a) (w 0x5ec248401f8ade 0xae4b786d30e5e 0x2f8202ec549127d 0x1c63268dbf0efa)) (q (w 0x2402040c0630689 0x18c262409980c6 0x26031800881c3 0x2592002c0630009) (w 0x18c45e412980c6 0x5ae03188cc8287 0x6020b6c0631361 0x18c4bc418180c6))) (q (q (w 0x90e03189be845b 0x1022168c0631a55 0x18c6a0433b80c6 0xcfe0318a40867b) (w 0x5ba1a1c0631555 0x18c107416f80c6 0xd16031880c841f 0x2b421a6c0631425)) (q (w 0x18c217436b80c6 0xe6603187d0870b 0xff21cec0631be5 0xe86264806380c6) (w 0x370c07d84211b2d 0x1cda1d1ca790662 0x31c0db436b86d6 0xabc19e85ec8767)))) (q (q (q (w 0x71444f433d82d2 0x20dc1938323005e 0x2bf400683608773 0x2ed40e58bb686c3) (w 0x25fc15b41cb85d2 0x14721e0c3250646 0xf8e0bd83cf955a 0x20021f5c3270642)) (q (w 0x160c431858707c6 0x19e21f1c3270642 0xf6c42843fd83be 0x21ac1f588630b12) (w 0x219a1f5c80107c6 0x2fc1e044098772 0xc8421f81c90dce 0x164c4f943c1864a))) (q (q (w 0x11043808a1b0a2e 0x218c193832109a6 0x2ae21f1c3e310d6 0x162c1f1440d8462) (w 0x125c07343e387d6 0xe9a1f5c3250642 0x7243c18873017e 0xc841f5845f08ba)) (q (w 0xf8c40e824f064a 0x20741ed82b08827 0x16341dc442587c6 0x10941ed885110ce) (w 0x2bc406a442590d6 0x102c06e833f08aa 0xee2213c3e3103a 0x10942c388670826))))))) (q (q (q (q (q (q (w 0x2a1a1dcc42710aa 0x1022209c3250646 0x93c4a144258b0e 0x12d407987a7084a) (w 0x10fc373817f056e 0xee442c83250646 0x4a20bfc3e3103a 0x10962ed8271174e)) (q (w 0x21da213c4570b29 0xee442c817f0826 0x5fc1ed886a82ff 0x104e1f1881d0562) (w 0x216420983c10811 0xf0642888550772 0xada204c09110a1 0x102438886e7061a))) (q (q (w 0x219c0e286a10abe 0x20dc19283270646 0xf041dc88590826 0x21441f1881d1386) (w 0x207462883c0861b 0x2004350809307c6 0xf8c40e89c3061a 0x314440e409390a2)) (q (w 0x138409a430d87c6 0x72421e80bf0dc6 0xc8c190830d10aa 0xc361dc8859064a) (w 0x1a8453183df0eb9 0xadc079812f01b2 0xd5c36386e3064a 0x21ac049830d00ea)))) (q (q (q (w 0x2164191832102fe 0x24e1f1881d0772 0x28fc01687a108a5 0x40407f88e70d42) (w 0x207406e80930206 0x207406e812f07c6 0xfac42a417f87c6 0x10341d3430d82fe)) (q (w 0x117c4398783019e 0xc94193830d08ba 0x5fc42a83e3103a 0xc9c55c417f8126) (w 0x24e1188093064a 0x21cc3c180cf074e 0x20741f5845d08be 0xc841e7430d87c6))) (q (q (w 0x160c4354321864e 0x218c4bb88010c52 0xa5414b81710642 0x215406e8093051e) (w 0x5fc3d3813f061a 0xd5a049c3e3103a 0x26140b7417f979e 0x17145d0430d867a)) (q (w 0xc8e00e84248643 0x21a192c9850009 0x172c50c4087844e 0x2722113c6010bfe) (w 0x36c0954327821e 0x94a1e0c10f0773 0x36c49c43cf8cca 0xef475288de87c7))))) (q (q (q (q (w 0x29cc53043eb9576 0x3dc41744098a96 0x51c26b40f78c52 0x103646e882f0ede) (w 0x2d9a209c0931031 0x10960f3821d0432 0x2ec10b825b0c8d 0x12541ff83cd1b86)) (q (w 0x10be0498145053a 0x112676b8da912ad 0x11361de84b518b1 0x20bc46e8b331091) (w 0x1a8c5e6445191be 0x392c31444619722 0x11fe1ed8473910e 0x24c03d80790c71))) (q (q (w 0xb0c16b88488903 0x2db4240820b0376 0x135c11880ad04b6 0x2374598828104fa) (w 0x22e43f6882f088e 0x134c324847308fe 0x1184170844112c2 0x2fc54f8a368933)) (q (w 0x19242238b310502 0x127e41781fd09a6 0x24c1ff80bb0c8d 0x3a043ca87ed1172) (w 0x77c0f48bca8947 0x39413f44a9890e 0x19c57b882f0ae6 0x99c3dc88490202)))) (q (q (q (w 0xbc4171825b04ca 0x3b1425484a3054a 0x19e17087951132 0x16f2072c33d0649) (w 0x39143f242658b8a 0x2252192c14b02a2 0x24c58e433d9d3a 0x141688c8a8947)) (q (w 0x12a608886f685a3 0x2962255c6cb1b85 0x69455444bb83fa 0x1ab4327831b0632) (w 0x132e76287c2898b 0x13564698b5b1259 0x41226dc4f511a5 0x138676289211d42))) (q (q (w 0x13ee4cf8745057d 0x190a280c09313ad 0x24c322450b8126 0x130e04984c28a1b) (w 0x261a287c0930d71 0x24c35d45118126 0x14f604986388a77 0x2bd22a7c0930c79)) (q (w 0x24c57045598126 0x15d604986a88adf 0x36322bbc0930fdd 0x24c5fb457b8126) (w 0x164e0498d9a8afb 0x29722cfc0930dbd 0x24c70645a38126 0x16ce04989048b4b)))))) (q (q (q (q (q (w 0x22e3c0931cd1 0x24c24140018126 0x676049819c8907 0x242a2ecc0930f9d) (w 0x24c23645fb8126 0x131e04984c688db 0x3b20f2c09303c9 0x24c1a940ed8126)) (q (w 0xffe04983fe86a7 0x95a154c0930551 0x24c11c42578126 0x18060498e2a8473) (w 0x1812301c0930d69 0xdac57240938126 0xa743ca847708f2 0x18340d68a17105e))) (q (q (w 0x1be43568319052e 0x1f6449081b5020a 0x176c43682e1060a 0x6d45bf8aa2836b) (w 0x6d655d848711be 0xc166df86950501 0xdae417802f088e 0x11e6205890f15e5)) (q (w 0x1bda193cb41064d 0xc9e19384a908f2 0x3a0223ccc170f71 0x1562254c3a90cfe) (w 0x237c2598a870aa6 0x17c40da834106ee 0x147428d88d3093e 0xbc4be8701088e)))) (q (q (q (w 0x16341d2843d09a6 0xd6c15888cb0102 0x21b445c83c306c2 0xd1c25483271152) (w 0x1fac60b89208683 0x221c19388a911a6 0x114c1f684070682 0x113423c4341889e)) (q (w 0x12a4193834108ae 0x162424f8ab286b7 0x6d41ad83c30562 0xc9c454834108ae) (w 0xd1c71e41b58952 0x11dc118844b0b86 0x192438087950506 0x111c269829d1662))) (q (q (w 0x232c2c6802f06d6 0x20bc0da800d017e 0xd062c483c30562 0x22e421780d10f29) (w 0x2fc19388a90fda 0x4dc017882f036a 0x6d406e8341110e 0x20e1398082836b)) (q (w 0x16a139c5050551 0x904495405b8522 0x6560ca88e68483 0x20b44238b3311ad) (w 0x102c252429191b2 0xc9e29e85108553 0x2e4040835f12ad 0x1dc10340b990f2))))) (q (q (q (q (w 0x2ab467143418436 0xd7e14b8dc286b7 0x9fa1b0c9ef1011 0xdde14f85ff0b56) (w 0x101e08580ff1355 0x1722223cbb50ee9 0x11c165444b8b8a 0x1c9417e44798592)) (q (w 0x282c27a82e51222 0x32a407d844109a6 0x1fb445c88d309ae 0x2684589854c893f) (w 0x153629e863e8953 0x193c6a583110591 0x8f42698dbf0c92 0x16ae2b185808aa7))) (q (q (w 0x7622e4c9fd0505 0x30fc21846058b16 0x1fac2c488528863 0x10c2304c7dd1ace) (w 0x1f741fb86090202 0xcac1968b851a2e 0x2a043bd443182d2 0x7b4218872e8c13)) (q (w 0x554302879f03de 0x10c65c2885a83df 0x29ba0f7c1ef14dd 0x1544294460d82d2) (w 0x160c0ea8163032e 0xca419981590b16 0x4720cbc1ef02aa 0x7b40798631095a)))) (q (q (q (w 0x7544e986e7071e 0x16242c5843f0faa 0x2714129872f0afe 0x5643ee81970b06) (w 0x7bc0aa8335065a 0xcb45c2860d0c0a 0x65e30281550656 0x1f540b385811331)) (q (w 0x59e4ab872f0ac6 0xb5463585810fb9 0x1bdc2b181670b86 0x162c2c187d50e5e) (w 0x7bc0cb89570b12 0xcb40ac81bb0c0a 0x1d42e4416782aa 0x134c324836902f6))) (q (q (w 0x1f542d586f6832f 0xbc2c685870e5e 0x7be51787dd032e 0x14b43988a0f0bf9) (w 0x17142c386f71722 0x21e44e288750b76 0x170c11882d503de 0x59c369879f12de)) (q (w 0x5540ac832d0376 0x7bc0cb802e83df 0x170c4b7823105aa 0xcb40ac81bb0f3e) (w 0x65e0b386d302aa 0xac0f7c23916a9 0x1b140a486170e5e 0x1b4c017817b04ee)))))))) (q (q (q (q (q (q (q (w 0x21b41e4868e8473 0xac27a836d0abe 0x1b4c2208a1b0e5e 0x9dc1b4823912ae) (w 0xbc0b386d30376 0x10c2015c155032e 0x21b42c287d5071e 0x1cbc27a836d0abe)) (q (w 0x286c195832d12ae 0x276a11cc6d30882 0x12b430382b50c12 0x17a40cc86310bda) (w 0x58c0f881ed1276 0xac40f823902d2 0x6ec0aa8167032e 0x161c77f402b83aa))) (q (q (w 0xae01581678b1a 0xae015816703b1 0x59e17c825701f5 0xe020bfc34f02fd) (w 0x282a0cbc79516e2 0x12b43a341d9852e 0x95e34a82828473 0x168a199ca2f14ed)) (q (w 0xb2c33981bd0386 0x36fa0e1cdbf0c9e 0x13ac202425784ae 0xe0623b8d5a8597) (w 0x170a218c57b02b5 0x13ae0ac83b107da 0xfb415b838f1679 0x10fc3738b3516c2)))) (q (q (q (w 0x2143308a7d160e 0x36c09780f3012e 0x114c3d084548a53 0x15460a3876a88ab) (w 0x14a606d85290265 0x15fe0a2849d14f9 0x15fc4898ed301ad 0x4b403f83828aff)) (q (w 0x15fc3a5866101a2 0x43428a43838a52 0x44c1c1c5290706 0x44e3a580d1025e) (w 0x344089807f0265 0x11c2089c74b0cc2 0x1cbc1e3802f1732 0x25640a28f110fba))) (q (q (w 0x14a4097813301e6 0x44c76e84bf0706 0x3445c38bfa878f 0x36a41c183c708e3) (w 0x36a423843c78226 0x84a238c383153e 0xb2c275451581a2 0x1cba165c71b1c9a)) (q (w 0xba416684eb838a 0xb2c4cf89570966 0x341c017852902b2 0x5643ee8edd04ca) (w 0x5740af892f02c2 0x57e2948e57066a 0xe0c0af8b990e5d 0x395c3e58edd097e))))) (q (q (q (q (w 0x2bfc683802f0a52 0x2020afc1130a2a 0x1044132c99d1486 0xeac27742cb8706) (w 0x2a1c49a87eb0c2a 0x2e425982e90c4a 0x1a5413e83990466 0x5ec5c88dbf0d46)) (q (w 0x32643698297057a 0xd741be83ed01e2 0x2040b0815d0132 0xb2c4ce818104ca) (w 0x1f545c38d07005e 0x14a43ee81590292 0x11c476e84bf0706 0x395c29487cb1cae))) (q (q (w 0x57c08983c70a2a 0x264165801c8133 0xe0c238851502be 0x29204cc3c70226) (w 0x35c0688ee70a52 0x239204cc1130132 0xc445a540b987aa 0x11dc13840f18d2e)) (q (w 0x344145812e8227 0x57604c85290e96 0x2640ae867f0425 0x57621787dc8133) (w 0x5243628137005e 0x5861998c2a82bf 0x19fc1f780bf02bd 0x2e3c3ea8edd12de)))) (q (q (q (w 0x36c015810102c2 0xc120afcda9182e 0x2fc24e817b053a 0x162401781330da6) (w 0x259c4b7858d011a 0x2fc0ae849c82c3 0x52436281330c76 0x1b4c27583688293)) (q (w 0x57403a814882bb 0x1bda0a4c7d50f96 0xbc0a483db0b06 0x36a40b087d512de) (w 0x36ca0a4cedd12ce 0x2fc34a8281042a 0x4cc6df829d092a 0x5244ca808b07de))) (q (q (w 0x259c6d4896f0056 0x2a72015c15f1dba 0x2cf409f87b719ae 0xdbc0db414996b2) (w 0x57625e8593098e 0x57e00980150921 0x11e0238049113d 0xcf2024c1cf005d)) (q (w 0x150c0704161869e 0x177a070c2711342 0x12c456418185d2 0x20942b4882a836f) (w 0x8e41de41cf9042 0xaf617289028473 0x8ba165c3d30a1d 0x23f432486d906ee)))))) (q (q (q (q (q (w 0xc243598092859b 0xef436d81b106de 0x1b3c2884305887e 0xeb425c83d70806) (w 0xc2626983bd0db2 0x1b6404fc4a1013d 0x73e0e784d30186 0x6de36c82cd036d)) (q (w 0x1c6c0e981110dd9 0xcce2b48c7c8223 0x1a645c886a30395 0xcd62e881cb887a) (w 0x20ac41384831065 0x282c4f0882c867b 0xfa46fe435d913e 0xdde26685e286df))) (q (q (w 0xdf61ed88f11115 0xe0e41088270611 0x131200bc675002d 0x7146df83c7842e) (w 0x8221eac2e91952 0x23021f7c20b136e 0x381442344039c36 0x2084599888c8823)) (q (w 0x213a238c83b1116 0x1276426895d0796 0x32a225ccf051411 0x166225ecdbf078e) (w 0x166a277c84d12ba 0x131a288c5050a0e 0x176407645158c8e 0xf4c15286470a53)))) (q (q (q (w 0x26ac26084d88aff 0x19f226cc84f0f4a 0x135c42645818a16 0xb8c11180168b0f) (w 0xdf446e401785ca 0x131c076437d91e2 0x5e00b81388b17 0x3cc1c38eef1255)) (q (w 0xfb40e28243045a 0x15bc1768646845b 0xbb650c86ea8487 0x13122b7c4f30b79) (w 0x1fb22c6c217038a 0x22322ccc14b1346 0xba41e345ab8ba2 0x22e446f8e7b1952))) (q (q (w 0x2e22e1cdbf1092 0x229a2e4cb31053e 0x49444545d9987a 0x91402880f3115a) (w 0xbc4165815a824b 0x12d417384f08bd3 0xa7c340801689e3 0x1f94415823d09ae)) (q (w 0x2e4435188cb1162 0x156a00bc4d30c92 0x36f22b5c1c10ad6 0x191c38c872d13ca) (w 0x134c39282e305ca 0x7040f3855a8bfb 0x69c0cf835a8383 0x13d46e18a0b0bfa))))) (q (q (q (q (w 0x32540f48126833f 0x49e15382ab061e 0x2dd4231850f0e2d 0x79e1de8bf106e6) (w 0x2eaa0f4c73711c1 0x18821adc6470e5a 0x2d1a2adc5090a0e 0xaa41f680a708ba)) (q (w 0x5fa154c4cd04c2 0x88c18e4605871e 0x44e00e81128c13 0xa4a304c29b0c11) (w 0x27141598187088a 0x382222c2710732 0x17941ce460d8286 0x23121cec2e1135a))) (q (q (w 0xef422b84c70b2a 0x16565c8873b0d46 0x27121c9c2b30725 0x50c4f546118e6e) (w 0x182a30cc40b0bb6 0x176c0a1860b91de 0xd0c5d941438816 0x18a4346829705c2)) (q (w 0x184c1a288ee8c3b 0x67c0e082fc868b 0x72c46c462189ea 0x11d446841cb916a) (w 0x1886310849e8c4b 0xfb45a98bd30c55 0x18d62d885b50b8a 0x5443f485a10ff1)))) (q (q (q (w 0x282462c4151829a 0x17762ee8a308c73 0x201231ec92d0291 0x168441a46438b8a) (w 0x303c416882f1ac2 0x141428185188b43 0x19161f085588a33 0x14021b6c36d03dd)) (q (w 0x8fc11a836d06aa 0x2ddc1418b650a62 0x21143e4884102f6 0x1c0432488471036) (w 0x153c32a435589a6 0x153e008836d80fa 0x20142ae85c50c65 0x1c34256848b091a))) (q (q (w 0x12e4427448b887a 0x249c38d448d907e 0x12e63c28cb708ba 0x8dc32e848f059d) (w 0x902167cdbf0c9e 0xb3c0ad85750b8e 0x2d542af8567072a 0x1c343e28827181e)) (q (w 0x20ac0be8175087a 0xe564cd86368483 0x288422e86391691 0x6a247c37d1672) (w 0x14b425884af07ca 0x21f4443888b09ea 0x134c380888310fe 0x222c59c88f08037))))))) (q (q (q (q (q (q (w 0x335c76986f68aeb 0xc22319ca0707b6 0x18de1a783099576 0xbbc3788b930c45) (w 0xbbe5c8873b0982 0x18d2128c251133d 0x61c0174635847a 0x6460c8802e830f)) (q (w 0x26a04ac095005d 0x7f40ea409b83fa 0x74e0e9802e83ab 0xba0c9c193005d) (w 0x22c017408f811e 0x836106802e8117 0x6622c7c1fd0b1d 0x1ce4017419983fa))) (q (q (w 0x19660fe86908cab 0x24622b6c1fd0ad9 0x30bc017465d83fa 0x6260c4802e8cc7) (w 0xba337cc4d005d 0x319c017467598e6 0x19f6686802e8cf3 0xba2e6c1fd0b99)) (q (w 0x341c017468799f6 0x1a2e0fe8ad48d13 0xba347c1fd1599 0x7f45914285850a) (w 0x1a5e666802e8d23 0x274a34cc1fd152d 0x7f434d46a183fa 0x1aa60fe8ebe8d37)))) (q (q (q (w 0xba358c1fd0e1d 0x7f40cd42d385a6 0x1ace4ca802e8337 0xba35ac949005d) (w 0x7f412446b994d2 0x1aee0fe8a368493 0x7aa102c205005d 0x1bb401741eb83fa)) (q (w 0x55e0ab802e8d7b 0xba2d4c5a9005d 0x3c440174137826e 0x21e043802e8d83) (w 0xba0fec1fd06d5 0x444017436b985a 0xe561ca802e8223 0xba1c9c393005d))) (q (q (w 0x37c0174445888a 0x37e04c895e805f 0x35a2040c5470101 0x1bda363cd6d0cc6) (w 0x2643f946cb99ae 0x1b46022854e8d9f 0x212236fccb70df9 0x281a376c84500de)) (q (w 0x1acc3ad46f38116 0xfa474586810dfb 0x1bb427e80df00da 0x25744268849108a) (w 0xb8c1ad44fd84ee 0x370c3988223043e 0x87e14f8b9109ae 0x1aec0fe808d169d))))) (q (q (q (q (w 0x88e14f82770d02 0x1afc2eb841b06b1 0xd6633686690e52 0x18543f282e505c6) (w 0x117403785370a72 0x3c121adc3db0a0a 0xac3b545d78056 0x4b403a83688cd3)) (q (w 0x7e2163c0f3058e 0x2b432082f7042e 0x14d42e989330502 0x1bac1e584050d2a) (w 0x2104422817b1b7e 0x70a1e5c29f0f92 0x2fc06381c3858e 0x1a540bd89330502))) (q (q (w 0xa7c0fc82191b7e 0xb1c3f28414858f 0x7e428285d3042e 0xa7c22e86eb080a) (w 0x8640e1441585d2 0x7e413e80bf018e 0x70e6df86950502 0x2a8a2e9c6630ded)) (q (w 0x15f235fc4ad05c2 0xa0c5f5814d018e 0xb0c2bec17b123a 0x247402183fc8ddb) (w 0xff63e488450ca2 0xb942be87e51bdd 0x18a412f83fd047a 0x1a8c10e868d0c12)))) (q (q (q (w 0x36fc34a86851722 0x1f1a1fec4d30e4a 0x18a417082970686 0x16c22bec5db0d1a) (w 0x1602281c5090a06 0x5340ef81cd015a 0x9f414080430022 0x5ec328891d13f2)) (q (w 0xb8c0b98dee8087 0x1f9411e82e513f2 0x87430a8043108a 0x8740218614839b) (w 0xa0c008853c8087 0x18fc0bd865117d6 0xb240a681bd1bde 0xc4414d829908f2))) (q (q (w 0x140c06f821d039a 0x14ac0444011847a 0xd1c1f6851b100a 0xa0c05f8453089e) (w 0x134c3808dbf0d2a 0x6f6015875a8113 0x1b4044c4770111 0xff43cd817b0b03)) (q (w 0x17444fd829711a2 0x1a8c2f882770c52 0x134c39285031722 0x25640c24705847a) (w 0x7cc0a386630eb6 0x1b0409847079e2a 0x31c23c853c8e13 0x1c3e162828317d6)))))) (q (q (q (q (q (w 0x2aea2cbc597144d 0x1cec35184b3084e 0xa6c37644279722 0x3ec505891d04be) (w 0x1bb66df86950d0a 0x5b42ee80810c25 0xb940bb86468103 0xa742ef8b7b13f2)) (q (w 0x1a545c886a307fe 0x134c39285031b7e 0x14342c54177847a 0xffe1e98beb018e) (w 0x14364228dd31075 0xc12223c73d088d 0xac503430588ba 0x1c4606187988b17))) (q (q (w 0x1c56102866312ad 0x25d418982030bf5 0x52c09780f31b92 0x2fc06289f90a06) (w 0x134c1e686950e4a 0x80e11e80df1b7e 0x1a5432785251269 0xa0a292c2e90d5a)) (q (w 0xbb22fdc0c702f2 0x1fb4781821705c6 0xa7c31484d71b86 0x3c0c1ba86ea85db) (w 0xbb614f862905da 0x1cec22d84590b65 0x2e4455d8ca91b86 0x5b46ad437585d2)))) (q (q (q (w 0x12ac015876e8b67 0x166e10e859a8e2f 0x3222d5c5ab110d 0x18a434686090532) (w 0x15ac1f284308193 0x3942218cc1b0b9e 0xdf4036456b9566 0x1c9431a45cf872a)) (q (w 0x5c467463589a6 0x18d425685ce8e3f 0x9dc6e8871f09ea 0x15ac5598b910dde) (w 0x10e41318d4a8e43 0x182c395806d1b7a 0x2fc41b984570a1e 0x106c2e284ad077a))) (q (q (w 0x16d42d8863507da 0x1c346df869504ee 0x1c9411e8503087a 0x98e2f8861709a6) (w 0x374413184f51831 0x98e2b58ab30e42 0x23b200dc3db0035 0x6e00d860b8616)) (q (w 0x172c1eb81c11cc5 0x237424f88871542 0x1bbc2e780350036 0x10f438687011722) (w 0x13d42d885b50836 0x134c39282770e3e 0x1cba00dcdd1047a 0x1e4c3db82050cc6))))) (q (q (q (q (w 0x23244538177033a 0x140c3f488d3110a 0xd62698725047a 0x21f40ce858b0f55) (w 0x1c942818abf0fa6 0x5de11e83db09a6 0x1c043f686211195 0x8f4281843d0e1a)) (q (w 0xd40bb84d30e4a 0x2acc131801b0be2 0x223200dc56b0c2e 0x13d42d883db0862) (w 0x8f4281843d0e1a 0x1a8c30484d30e4a 0x72c0a88c191722 0x398c1b980ec806b))) (q (q (w 0xa6414d86470836 0x7041e985b50b62 0x127c44384f5176a 0xd43f688cb11be) (w 0x1c345c886ef0d46 0x134c3928503087a 0x6c11e8ab30396 0x2fc078401b8ad6)) (q (w 0xd6099813101e6 0x6c3838ab30de6 0x3c626d88ca8037 0x1404336823f172d) (w 0x268c0ef815f02ef 0x14c46bd829907de 0x2124058817b0a5a 0x21146048b77108e)))) (q (q (q (w 0x1a8c13b87c91082 0x1c046df86851722 0x67600d84d30e4a 0xff40bd82970b01) (w 0x234c46481cd0f26 0x1a545c886a304ee 0x674392823d0a06 0x36fc34284d30036)) (q (w 0x1a044fd88d70be2 0x6c5c886a311a6 0x304c18789f88383 0x72e11e85b902f6) (w 0x15842e38e59138d 0x268c21b815b02f2 0x26b410e86290c12 0xb940e588cb002e))) (q (q (w 0x16e42cc82e105c6 0x140c0e081c51732 0x1a8c13b819d047a 0x1a543428b910e3a) (w 0x6c26987251b7e 0x97424940178c2e 0x268c21d85010b6a 0x27fc29880c7018a)) (q (w 0x211c424835502f6 0x21044228c0916ee 0x1c046df868504ee 0x67600d84d30e4a) (w 0x2324008829f0085 0x1a145c886a311a6 0x1c946df864f0d2a 0x67430b801b09a6))))))))) (q (q (q (q (q (q (q (q (w 0x154a008c01701be 0x714021cb9916a2 0x5c06f819d0022 0xf4441d40118036) (w 0xd1c1c383c900ea 0x5ec4ff8a9507de 0x30244238849109e 0x1c046df8685108a)) (q (w 0x6c21e870d09a6 0x1c1414840178022 0x2e44351827711a6 0x67600b80110036) (w 0x8f40e281cb0c49 0x5ec38780de8383 0x23240ce852505d2 0x140c0e087e911b2))) (q (q (w 0x6c0088017047a 0x1a1434a864f0e4a 0x1f6c008cdbf09a6 0x6e3608034802f) (w 0x5342cc40358e0e 0x6762c48e50829b 0x7362b182f7086d 0x28120efc19d0021)) (q (w 0x3952131c8d3043a 0xbde6df8685043a 0x135c176802b1471 0x3cc17b87b911ba) (w 0x118417382631732 0x2e44351851304ee 0x1a8c06488d285ef 0x1c9411e85031722)))) (q (q (q (w 0x36fc342814d09a6 0x2cc321862c8193 0x5e402085610a7a 0x268c496863f086e) (w 0x1a8c10e8609123e 0x1c942818b910e3a 0x36fc342814d09a6 0xb8c1708b99038a)) (q (w 0x2ce11e85b905ca 0xd1e2f2840f04c1 0x22a41c7848b0d3d 0x1dbc015806d068e) (w 0x1ee42c488870682 0x3cc17082e70166 0x3240e28b990b72 0x144c13b82f70be2))) (q (q (w 0x10fc3738dbf0d0a 0x5c0088617047a 0xcd446c40b383be 0x1c9411e850311a6) (w 0x162444640c989a6 0x237c00882f787b6 0x32411e81c508ea 0x2ce00b81df0166)) (q (w 0x9840918429081d 0xf6c36840c9899a 0x14042b382070aba 0x172c06380c505f6) (w 0x18542ff82cd0a72 0x21344ae8f051c86 0x1cc435184d304ee 0x1c346df86851722))))) (q (q (q (q (w 0x8744238841087a 0x30a403f80368247 0x1a47198e270f96 0x3c5472381f309a2) (w 0x16241c7883a806f 0x3cc081883f12d6 0x162441d4069908e 0x20fc25683f70fd6)) (q (w 0x355c61480c91c4e 0xdc2d9816d15f2 0x51c3ad812300d2 0x1b9c78a81f3027e) (w 0x185c06f8099087e 0x4442488471072 0x36fc342814d0166 0x5cc2a64011802e))) (q (q (w 0x268c17182e5018a 0x2e642dc80410aa6 0x1a140a4863d038a 0x17ec26987250a06) (w 0x37c6df8695047a 0x39ec0214037843a 0x534008803711a6 0x2cc00b8dbf0d0a)) (q (w 0xdc0e28ad68023 0x53400880b30292 0x8f400b8dbf0d0a 0x1bf4745401183be) (w 0x5e27783e91e0a 0x267c128826b0bcd 0x10e0088277006f 0x212400b80698caa)))) (q (q (q (w 0x10742ea40b384ee 0x1802064c6a7077a 0x2c6c39680c907ca 0x5c2f883a305e6) (w 0x1a8c30488410f92 0x213c00882771722 0x5e42388490166 0x212400b821d0b0d)) (q (w 0x177426487c68167 0x1e041a1834d1546 0x1a3424a829705c2 0x176c10e88390c52) (w 0x5c42480110166 0x18042ac83bc8167 0xf941f0829b0e76 0x1a04314868d1722))) (q (q (w 0x2cc42780c98ac6 0x211c42087c90022 0x1c1c00bc0171092 0x9f4056854e8167) (w 0x13b419883110502 0x10c75881c707b6 0x5ec27e86510c9a 0x8743e48737108a)) (q (w 0x1a540a388490166 0x67400b88471b7e 0x2ce553875a802f 0x235a091c52d043d) (w 0x22d43f48771043e 0x1d9c3a98122833b 0x48e26b82250ed6 0x1ed462d87b10905)))))) (q (q (q (q (q (w 0x1f9c09186b30056 0x23b45c886a3053e 0x185c13b806d1566 0x182a091c011002e) (w 0x398a091c1231566 0x12bc3b783d70442 0xac45488870962 0x444708ab3072a)) (q (w 0x9dc59884ab0e6e 0x4e417184d703c6 0x5c5c886a311ba 0x10842bb41df8246) (w 0x23c47218405075a 0xb8c0ef806d1e06 0x2cc426b813903c6 0x48c3f688cb11ba))) (q (q (w 0x1bbc351801704ee 0x3e2091cb910e62 0x44340819d043a 0x36fc3428617002e) (w 0x88c24c419d8246 0x9dc091819d11ba 0x1714408822a8247 0x8c455e85bd0c76)) (q (w 0x1cdc008829f079a 0x37c04c8b910e62 0x23b43608133017e 0x174a0cec1231566) (w 0xea474081df840a 0x10120cec123033a 0x390c22e829f06b6 0x185c008821d01f2)))) (q (q (q (w 0x1a145c887310d46 0x37c21f86db1b7e 0x48c0a48017033a 0xb1c1898c12840b) (w 0x81445c88cb11ba 0x48c06f8149033a 0x48e00b8dbf0d0a 0x171c361419d8fb6)) (q (w 0x13e4495835d008e 0x56c37f817904f2 0x191c1ed89a3086e 0x230473b829905ca) (w 0x18a434682630c12 0x1a140a6821d0d02 0x2e446df86a30e3a 0x5c0088277033a))) (q (q (w 0xbb2102c1230a26 0x2cc43ed873d0e2e 0x5c13b820511ba 0x1202102c1230a26) (w 0x14dc1ac40c5818a 0x11747218403080a 0x10fc36d8b910e62 0x7144d18173053e)) (q (w 0xb941718dbf0d0a 0x2e44351829f0c2a 0x185c0a6822187b6 0x36fc34280df0a26) (w 0x346c45642238292 0xe1c0228bef00fa 0x1bfc32984f90abe 0xb8c17286470c7e))))) (q (q (q (q (w 0xe6a115c7f51182 0x5e4115861504f2 0x268c0a3892d02e6 0x714111813d043a) (w 0x1a14327870d033a 0x2e446df843d0d46 0x440918513002e 0x1b2a0cec2050292)) (q (w 0xd2407342239d8e 0x8cc2df8a1907da 0xc4c10b839b0462 0x36fc32786eb01be) (w 0x18fc06283cc8457 0xb8c17280c58b46 0x7e403d807902e6 0x221c11584d50c9a))) (q (q (w 0x10fc73d86db0446 0x3a040a3876f03be 0xea446e8b311e06 0x5240ce87ed1172) (w 0x5c102809901be 0x4413b81230a26 0x10a034c0690247 0x1872051c1230146)) (q (w 0x2fbc291419d87b6 0x22a41c387ff01c2 0x32ac68d889f0ac2 0x6744698e7b110e) (w 0x5c051843d0e1a 0x13cc0088277143a 0x1a409180430e6e 0xc5c13c864c8147)))) (q (q (q (w 0xe6c0a78233084a 0x15841d58a3305c2 0x1a8c327870d1956 0x2e446df843d113e) (w 0x1a40518149038a 0x185c091804309e6 0x87a021c0170022 0x2e45da88c51a0a)) (q (w 0x11440a880110b92 0x5c13b8b910d46 0x18a2034c7db0086 0x2e4435184510b92) (w 0x1a6021827700d2 0x2af45c681030e95 0x9fc11885ef143a 0x1b040998131017e))) (q (q (w 0x4413b87370b92 0x1a46df86950132 0x2342051c7db0086 0x2e4037821d17fe) (w 0x237c20a88dc80df 0x9dc2e4801700de 0x28c034814901be 0x2ffc110406f8086)) (q (w 0x53406f80b9043a 0x1bc2898dbf0d0a 0x5c02181490146 0xeca05cc0690022) (w 0x2864023850b06e2 0x2f0c5c0823b18ca 0x390c2ff82170432 0x2ffc17482eb08ea))))))) (q (q (q (q (q (q (w 0x22e446f88dd1e06 0x71406f80990172 0x193c398843f0db6 0x144c0a682770b92) (w 0x1a40a48b9100de 0x10c6df8685002e 0x2acc6f540698146 0x281a037c04311be)) (q (w 0x116412140a38d66 0x165a05cc4c708b6 0x156c65485f102a2 0x48e1748b910e76) (w 0x1b405c86330c71 0x2acc44383d30146 0x48c3f688d30f2a 0x1cec14c829b0ab6))) (q (q (w 0x2e440c08dc30dde 0x17c4021801104ee 0x5c03782e900d2 0x236460988d080d3) (w 0x19ca037c21d0ba2 0x39ec1748369161e 0x1a1403788cb11be 0x1a402180171b7e)) (q (w 0x1042e383b680df 0x9e427c84430abe 0x268c35b867102f2 0x3ac4496815b0c7e) (w 0xb9414d88d9118a 0x1a1438683db05c6 0x54434686290ba2 0x5c0088dbf087a)))) (q (q (q (w 0x87403785130086 0x2ea4105401180d2 0x370c342827901e6 0xba46df84751786) (w 0x4446f88d31cf6 0x460348043002e 0xcc2020c7150f7d 0xea2034c2e909da)) (q (w 0xfd4020806903be 0x1060a48145027e 0xd9c60982f711a1 0x36fc342814911be) (w 0x4400b80430082 0x2fc0bc828080df 0x1bdc01f8e570c06 0x8641d480f31c8e))) (q (q (w 0x156c18a8a39042e 0xba45ff80691786 0x7140a283f500de 0x1a545c8873b0292) (w 0x5c0208dbf0c9e 0x2362008c0110086 0x4200bc8d30ba2 0x5ec4c040418bc2)) (q (w 0x1f24420884505f6 0x7fc57f89748087 0x10c6a589f9017e 0x1a5414f8dc30c2e) (w 0x135c10c82171b7e 0x442c181150082 0x14040f38b548087 0x191c29980190b4a))))) (q (q (q (q (w 0x2ddc5b280ad046a 0x21044238c090f4a 0x27e414089330f92 0x164413b89ad02f6) (w 0x1a5414f8dc30022 0x1c3426987011b7e 0x135c10c8217087a 0x21042f487a480d3)) (q (w 0x160c034406f8f92 0x10400886170086 0x1d6c2eb82388087 0x28e2c2801080d3) (w 0x1d843b285a70c61 0xac470801d0eda 0x8e205cc04104ee 0x2e4036812388ba))) (q (q (w 0x1c3413b87370146 0x10c03482e1087a 0xa7c6e180410e7a 0x277a034c0110b06) (w 0x96c5b680b98902 0x1bc2ec80ad029e 0xfb414089330a0a 0x291c0bd824703f6)) (q (w 0x1cdc4d680a303d2 0x10fc3738dc309a6 0x85c6df86950d0a 0x118c02084d70432) (w 0x48c036823908ce 0x10c13b829f00d2 0x180a021c0110b06 0x2fa403d8b6d05c6)))) (q (q (q (w 0x16145f5888b0902 0x1fd4460802b00da 0x85c46782771ae6 0x1a610d87730432) (w 0x8ec24085851c95 0xb9c3f385b9058a 0x35cc4ef80690f7a 0x2304426827701f2)) (q (w 0x10473b87f511ae 0x1a543428b910d46 0x440218dbf0c9e 0x8ec13c80b88087) (w 0x1a1407d85b916da 0x10a037c2991b7e 0x1432021c0110b06 0x80c05ccc090b0a))) (q (q (w 0x19320a2c0df0022 0x31c3208501042e 0x24cc140825d015a 0x390c0bd84050a6a) (w 0x1f2442088451e0a 0x1a545c88731053e 0x8ac44140ad9b7e 0x1cc406f8403058e)) (q (w 0x53c14f81f91722 0x52406f845d0b72 0x1e40b980c482a3 0x1f9445888830026) (w 0xb8c609892d0c9a 0x37c0a8831305ca 0x7146df8685053e 0x51405685850292)))))) (q (q (q (q (q (w 0x10fc26986db0e02 0x37c04c80110b22 0xa7c02080430292 0x2b42c18010815b) (w 0x32ac118856e815b 0x18ac17085610b72 0x1a44ef40c58c5e 0x1a1413b80f91ae6)) (q (w 0x446df864f0d2a 0x4f42c18e77109a 0x440218149015a 0xddc12840438082) (w 0x2b611a82fa80d3 0x2b207cca990a7d 0x282c13e81e30432 0x2b66df86951b86))) (q (q (w 0x4f60df82171239 0x282c05682f1063d 0x164460482fd1b86 0x1f242f886170022) (w 0x1c94380817b1082 0x36fc342813d09a6 0x2b642388450086 0x94458c8b9d0cc9)) (q (w 0x1cdc05685db133e 0xc8a056c04304ee 0x160c05641518c32 0xe7a056c0110082) (w 0xe745f785850672 0x25d42e388a51cae 0xb8c0ff8b8110ca 0x5e405f876b0f6a)))) (q (q (q (w 0x370c505814b02f6 0x27e46a5873d0fce 0x36fc34a8b910d46 0x134c392823d0a06) (w 0x10c05680110082 0x14f418784788297 0x1b40638beb0dda 0x1fa43c982c50112)) (q (w 0x9dc0bd81cb0506 0x36fc32786950d0a 0x134c392823d0a06 0x2292044c29d052e) (w 0x4b42e380d1068e 0x24b432680750026 0xb9418789ad02b6 0x24ac2dc80f305c2))) (q (q (w 0x23243f28791038a 0xa6414e829b0112 0x1a1411e85030296 0x2b426987251b7e) (w 0x2982009c0410086 0x9ac1348a330b3a 0x1cdc009899f04a2 0x160c021801104ee)) (q (w 0x4f417e40138022 0x1c1c6048845028a 0x442c887c91082 0x1a140a485f10c2e) (w 0x134c39287011b7e 0x6a056c0130086 0x4c2698701028a 0x16e400d40c7815a))))) (q (q (q (q (w 0x2b411e80c70622 0x2b9200dc0130292 0x108c13486650742 0x267c1288a1d1632) (w 0x1cdc00d85db138a 0x4c04c804304ee 0x1362009c0110b06 0x12745b98f05037a)) (q (w 0x7040098277109a 0x1a8c13b82910082 0x36fc34a86851722 0xbcc18f401b8026) (w 0x2e4435183191416 0x3672021c4d30e02 0x4f402182990536 0x3024422884f02f6))) (q (q (w 0x16443e48841108e 0x1c046df86850022 0x1492021c01309a6 0x70446c88c90112) (w 0x6c2f880410086 0x4c6df86850d2a 0x4405c87068037 0x134c380801b01be)) (q (w 0x70401a801a8087 0x36fc34286950086 0x6e00d81490026 0x3c143ad802b1355) (w 0x21341e58b730272 0x2aba01ac013109e 0x9f414082f30432 0x2e4435183191416)))) (q (q (q (w 0x20fa021cdbf0d2a 0x1b42e288e109ba 0x3b422b84c70c1e 0x1cdc13b85851076) (w 0xa6414d86470dde 0xa743c08081074a 0x4f402182971072 0x5ec4238dbf0d0a)) (q (w 0x1f24420884f108a 0x10401a80110036 0x2260098b910d46 0x131c3ad802b00d9) (w 0x161441d80ed00ee 0x2244d5830f141a 0x9dc01a8081074a 0x2e4437786a30022))) (q (q (w 0xa743c082971072 0x10c14c829b0c8e 0x6c420884f02f6 0x36fc3428041027a) (w 0x1f2442388450026 0x1d431d89aa806b 0x234447283690272 0x2e443518291038a)) (q (w 0x9dc02080350026 0x2b3c25c84708113 0x1fd413d80f300de 0x2ccc5da84751786) (w 0x1b404482e90ab6 0x1cec00d873711c2 0x2e443518291038a 0x10401a82770026)))))))) (q (q (q (q (q (q (w 0x1d45a782808113 0x23940bd8369053e 0x7146df869511a2 0x4c5c886a30522) (w 0x2b6020803504ee 0x22b4015837500d9 0x37fc3fa81211442 0x2b4174855b1666)) (q (w 0x1cec35182770112 0x4c6df864f1722 0x9f2044c041006a 0x1ec24085a3058a) (w 0x16145f5888d17d2 0x1cdc13b88e100da 0x1fe400886950036 0x86409e817b118a))) (q (q (w 0x1a1401a88d91826 0x3ac446883691b7e 0x2dd2056c0410026 0x2fac15084810e26) (w 0xac2c2806d111a 0x2b445783d90f7e 0x4f41b4821b0eea 0x3ac44688c1302f6)) (q (w 0x164413b88d90ff2 0x1c346df86950d0a 0x10401a8013087a 0x5742ca40ad8022) (w 0x5ec1e98be907fe 0x1fa446488850c8e 0x1b6c6df86950dde 0x1cec174855b087e)))) (q (q (q (w 0xa646548219042e 0x2e65c886a3176a 0x16f42e2815d0c45 0x53c118827b0c8e) (w 0x1b42c280b90b72 0x1b6c39b827711c2 0x6c0448011087e 0x85c39d82e90ab6)) (q (w 0xa640208ca90432 0x2e4435180ad176a 0x229a05cc0350026 0x109c43e40c7884e) (w 0x16e40a7806f01db 0x2ed405c8585018e 0x22405682e90ab6 0x2e4439d86a30022))) (q (q (w 0x70a01ac041006a 0x2037c0df02f6 0x17e420887eb015e 0x1d431d883f0966) (w 0x20ec2ab807900f6 0x213c0f9813f0146 0x1b9c3e48707108a 0x52406f8013087e)) (q (w 0xc540e14001806a 0x2344609817b0626 0x3f203dc0df118a 0x1614023889f0d9a) (w 0x19c432f84f9027e 0x53c11d8b6d00de 0x11d41758bc3062a 0x1ec174855b17fe))))) (q (q (q (q (w 0x5240008041038a 0x2e4439d801b0022 0x4c6df864f0d0a 0x60088583006a) (w 0x1912008c00d0951 0x158c2598abb07ca 0x211c424884f107e 0x4e5c8873b1082)) (q (w 0xcf200dc0dd0cb1 0x1f423180450be6 0x195c1f283e90a76 0x191c0ad892d0aca) (w 0xb9438e86850b36 0x14b40be817505c6 0x8743268b911b7e 0x20ac41684610ba2))) (q (q (w 0x12fc4178d611066 0x440d87c5104e 0x24aa01acab30786 0x10625d80f30462) (w 0x4d2022c0dd1262 0x23423740418082 0x33c483404780ea 0x270c04e803480df)) (q (w 0x7940824035806a 0x19ec3f384b501ea 0x10fc37a866705ce 0x1ef403dcb910d46) (w 0x23043fa88ad184a 0x241a03ec051048a 0x86c10340898436 0x1c6a051ce770ee6)))) (q (q (q (w 0x161401a40ad80a2 0x166c1d781e0806b 0x1c6427b85b10bea 0x369432382c30dfe) (w 0x1a8c38e86850e4a 0x134c17182e50556 0x1a343148b911b7e 0xb8c15e40af843a)) (q (w 0x36fc34686290d0a 0x131437c40b9843a 0x3f61e386f881eb 0x1d2a090c8130e95) (w 0xd2096c661189e 0x24bc55e40358b12 0xa5c562857c827f 0x4c31485db138a))) (q (q (w 0x17c455988391092 0x2cb2009c737006a 0x97c0e6414591b6 0x2e7c62282708297) (w 0x56449785bc82bb 0x176c3af89c30f0a 0x5640a28ae482b3 0x31e06388d8828b)) (q (w 0xdb20acc2e90979 0x16bc2d883e9016a 0x14742e281c7002a 0x5c411489a307de) (w 0x1a141e183371b3e 0x134c39287011b7e 0x2ca00acab3006a 0x544d583e912b2)))))) (q (q (w 0xa5c07d88471812 0x211405889c3043a 0x43e4881b1092 0x2fbc41240159566) (w 0x227c3d18241070e 0x20b410e85410c9a 0x20bc60785a11ac2 0x268a058cab30002)) (w 0xa5c6cf817109d6 0x270c3c286f70c52 0x36fc34280b1066e 0x59c0351566)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(2,98967590600839),(4,98967590600843),(6,14161666199),(8,5132066196407472388682942389018738),(9,594280740135323136651587698720),(10,72544035611499042041184288),(11,9298239935338259013664),(13,69521167565563017651183663),(14,995415378846400626),(15,8855473083360102178855),(21,14429692049),(23,7932937721840172687406),(26,16644694202),(27,76473745650162170523467890),(28,139104395567159),(29,4381532852081048213366829793575056),(30,1121499123834839191),(32,569507731962185102672752238639),(33,170160126987793745119591157619397316853792),(34,569517404586227128570980294703),(35,91282754750383628403302447),(36,102815948431406),(37,12618090910408166268950),(38,8486484122404553154610),(39,774704908217745549),(40,126456119214201),(41,986406528108871734),(44,119309226369078),(45,8080520683831348519046),(46,9187564034427402395801),(48,76473745632143375913828466),(49,626472923665098192828168077426),(50,1080981572138762329),(51,4868308189156528670404417606246432),(52,626472923849588141666990268530),(53,9003029041347177382002),(54,14362787926),(55,130872972170691720278966286),(56,69520835506133846121111594),(61,3689758674745876021277),(62,74961887300266248299307040),(64,75264524520495183090098290),(65,134704738541683),(67,6383339152709354840110),(68,130872972157180370634285070),(69,9731956782),(71,9597706286),(73,1747451637243011144),(74,9597673518),(76,1761313),(77,7600707155339020124207),(78,1117024664419754118),(79,846820508149536170096974290966),(80,96723363809133159824875552),(81,91283049803713766209478670),(82,79174099320865),(83,14362820694),(86,1117019163707129990),(87,164715775534348383814211575477639202488352),(88,594280739729400189238846644256),(89,5132043910464044833883453649281056),(91,1062218445477205542467281805334),(92,2292164855205975424868767131516960),(93,25841274978329),(98,896345062003707906889892716591),(99,9298280529310710718496),(100,2535583484941518327431333901778976),(101,132503701987442),(105,1121523313090437255),(106,986406528176316550),(107,10201727009),(111,704545),(112,76473745609625927599800434),(113,544961395582771217),(114,1121499123834781831),(115,1540279456911474758),(117,7969682573058819367047),(118,75263675979237051439996960),(120,1080990362124550243),(122,7159972870643356091752699000078368),(123,594266230589977039943995088928),(124,2434166482744992814041768730624034),(125,4026925088),(126,58654497756310373103638112957756686368),(130,193520221224992),(131,109412029908202684592807978),(132,101712409255968),(136,9150571451691662508078),(137,76473745551076932749303922),(139,69521278376644494559854707),(140,927840490828922958),(141,5792975779010389852296),(142,1558296054712582170),(143,12765664863547799822362),(144,100615784087585),(145,1139477232017145888),(146,57494141424797629246681508794203988055),(147,61147003124512628533347503399548428322),(148,1121515618656944322),(149,84672462856327),(150,113811735674913),(155,14429937710),(156,1441218405239021600),(157,32438747373585),(158,11142315362309238022189),(159,68312352552519667882705010),(160,30789479899153),(161,626472923997162110201196200050),(162,5132066196407472433718388638277746),(164,868385),(165,61147023404446352143336129904047947810),(166,166042362306595),(168,76473745654659724179161202),(169,106663836205190),(170,106664104640646),(171,873801143523786798),(172,309519467896818642466153775136),(173,14905419600110310195234),(174,9335174017465378824306),(175,517972787932028935),(176,69521130518900802700566599),(179,4612136397083970347034),(181,76473745654661923538010226),(182,1121515617918664857),(183,98967590625448),(187,2268186199260011093222982293004695722995455806136694095878),(191,463918595677175822),(193,6973707030560253460595),(194,10335952942),(195,100616656707630),(196,765704855117422638),(199,9187564036076602826866),(200,100616522227758),(201,127005875298350),(202,8523233532199885135987),(203,6937178365188563638535128731017271),(204,1035920284480225327),(205,1035927981061693487),(206,5132066186130274296962040029634592),(207,4036603680928788265304912242890043921801691168),(208,1612345298024603689),(209,74961444560395731504414752),(216,12618090910408166268998),(218,1080982120619196528),(219,1042420474522404676952757035030),(228,47834259308566),(231,569518312129322200471960215577),(233,102815813951534),(234,94569476735023),(235,102266125508746),(236,12415533088),(238,118209782366265),(245,6309439573229223084079),(247,20605366676720917908702815054700265506),(250,104581233963612967367802962),(251,1139547609687761010),(254,72544035498868365467181078),(262,94019452526638),(263,1139513522344231051),(264,1035949424760234190),(265,1245217),(275,511804786755282129721090455014657052999714),(276,9187577558973266985127),(278,60152698801175357777346493382708912175),(279,1540279456911474710),(284,1139477232084254752),(290,1117019163707261062),(292,1080943079433035808),(293,100617462112370),(294,102816485367922),(295,102816619585650),(296,76473745587089785239273586),(297,100067639189619),(298,102266662445171),(299,30239925518358),(300,986390583378493498),(306,968390482211733654),(313,4132543599405718667321),(314,856720401243530424248489656346),(322,465521978879489530048764035118),(325,102814740168737),(337,9334899244551123501081),(340,56829628811708835489834911159519338575),(344,102816619053134),(347,1558295504352788506),(357,1824012830304231496),(359,284758551158957378383563317290),(360,76471457997162163891142791),(361,1080966727187955758),(375,9187307279762229297181),(378,8117553800061971415155),(386,299616249887962148147464618016),(387,6863013036624731758707),(388,309519467896949264999437090848),(389,544997683157721120),(390,9187320822454533054599),(400,136897050124345),(402,1612415116274950179),(403,247613398103517339262421909510),(409,65891770349261106275082319),(411,9335174029561080242357),(413,9335038899576925937778),(415,986406526230118514),(416,1360130521329647633),(418,616566985831226327944771764408),(419,626472923591311207734753575027),(421,96723363809133163582980128),(425,2332742054721878788405404268511246),(427,1504245711217672206),(431,12415631392),(432,846779546632380530),(433,8043748803866770071667),(436,463901001343385614),(437,10067435566),(439,1116992772810612793),(444,134702188298408),(445,1049465170840576134),(446,106394622792125093753053216),(447,9187577548526832779416),(448,1139547609352282265),(449,34231312599528915859304573726594875424),(450,9335173996571838972018),(452,11878760480),(454,7158183480143924772998),(456,1139544862250991788),(457,9187316318854703898670),(459,517967839459205205),(460,76473745587108476802629746),(465,2535598340524442599377111775199264),(467,1121496924475826326),(472,50583642456090),(474,995409330391179406),(476,118207835938951),(478,6174736416),(480,986406528444670087),(483,71946777714159531832676183560560132128),(486,30790016974870),(487,1139531664219070579),(490,309519468155257709832058560544),(497,118211392782471),(501,76171182054740908302860320),(512,282280555386464868729455443995),(513,206724829847640),(514,66528238829624),(515,138548868112445),(516,76473745533045489326555250),(517,120410953375858),(518,9150666024535729242160),(521,4169414566804074143778),(523,1117005969499824145),(527,68725382774813),(530,37480722140563735369343010),(531,1121465032799379488),(533,11806479219253095694365),(534,9335043359741346840601),(535,247615513834305575259969101846),(537,702640715096104976),(542,416),(543,428),(544,424),(546,5132066192175863080629072191963182),(547,96723363376734269283360800),(548,1135007721948586108),(549,124252666609747),(550,8855419053354955046941),(554,981902929555538035),(560,9150666024530091565088),(566,297135835857889432578000748568),(569,74962256181103973447884832),(570,68723436568618),(574,896319142465953906),(575,74962256181103975796695072),(576,14351922699557398528015),(578,68725382709277),(582,871585959134110398105921208352),(583,871585959134209479498089029664),(584,517972787932479526),(586,3691380761),(587,343),(588,74962256289203565623631904),(592,517963990832963606),(593,2028456387322359838346022978994186),(597,8855274910680699306016),(603,4612167953620597448730),(605,8486326530504804843567),(607,12214255649),(609,307039356319764441765379637276),(610,8782565638935489725668479102959648),(613,106394327527096638616862799),(615,68727262249052),(617,420),(619,66524144861216),(622,68727262109756),(623,871585959134056323021737222176),(624,106394327545145124940087408),(625,842273745968218226),(626,284756435575738609517805649926),(627,34760565381070958293868591),(632,409868251980709917),(637,76472896852210410891444338),(639,8486204898674880069660),(641,203417369485362),(645,1823976541990764550),(647,1824012830304206920),(648,202317723639856),(650,247614909666638251466359636002),(652,196819494412326),(656,1135020366264647741),(660,1010265462141132813510994296857),(672,32438814507037),(677,626472923849565622568469332082),(680,126453501706273),(682,463919145969901590),(683,32342566095827116572925966),(684,63140865398124028221031242144504447048),(685,208915598712892),(692,4243215057748501389391),(694,9334894772294222168111),(696,1261591),(697,8855256894083166822423),(698,871585959134110393701231083552),(699,299613227610234533879222730786),(701,1824026575273435208),(702,5132066189757716198881104666943520),(703,58488567363348641111710952743778910233),(710,71946777731502781677783662595364216864),(711,131956832059439),(713,1837537374155546696),(717,1657386792527921199),(719,37783101309057959738073120),(722,1837523629790265373),(724,968365739441569838),(725,76171182000661426742878240),(726,8080642291464701821042),(731,134704335839346),(732,481918149437308975),(733,134155586912370),(734,134155586650226),(736,981902925864427635),(737,623994322211710803653389836320),(742,9187564044321865908271),(744,563012079788089376),(749,139104933027954),(750,1121513417552896114),(751,32989040082969),(752,1974318),(753,1139531664151781490),(755,1139547611030061237),(757,846820507706404471567714803734),(758,1121499123901980838),(761,517972787932512298),(763,311),(766,4036603680928788265304912132200573380002644002),(770,3948067152569081389070),(774,76473745609625927532691570),(776,1139547610359152754),(783,9335151500564874297500),(787,594273485251992125911155195951),(788,62126165450784),(795,309519468007683773187515605024),(797,14698127502),(803,15089887040847405711394),(804,3449143),(805,3481969),(806,26391433527334),(807,3547451),(808,463901001410535438),(810,1859630),(812,69520097640877801673220143),(813,111829881547431942942285874),(814,69520097640877802277199919),(816,10470162465),(817,10268762158),(820,1035946122332127248),(821,6107537434),(823,833259400894464046),(826,968374537145081902),(827,12282183815),(828,9596944400),(829,3959816221),(830,873799495061684270),(831,118210050629785),(832,544997681010171936),(833,1121528812863414441),(834,3547439),(835,75264635363083714307473454),(836,10067517486),(837,8486331036855090610223),(838,62126433886240),(839,569508639911113083534466506799),(840,94569476775983),(841,4612208486015968870432),(842,3547447),(843,7158183480143924740142),(844,76471716269583696581935151),(845,7158178958401281769519),(846,14020088512500852293692),(848,842270997189050415),(851,563013732679901276),(852,1035937326977835055),(854,3547457),(855,842273745229897842),(856,846779546229637167),(858,986391135013363758),(860,84672664100910),(861,1080943079164600352),(862,9150427327159079993390),(863,1139547602573566013),(864,9596944417),(866,9262121061),(867,702640715968397345),(868,3481935),(871,100065894137889),(873,126453099315302),(874,1585335794216992797),(875,3383639),(876,3449175),(877,3514711),(879,74962256217145969841733724),(880,3383643),(881,3416411),(882,1035946125889749142),(883,3514715),(884,871585959134110393705593700384),(885,66527433523256),(888,68725382578205),(890,3514721),(891,131950657454192),(893,85771169087516),(896,3449191),(897,1121530463137489065),(900,10335141921),(901,8080637777418975797363),(902,3416427),(904,9150269673679834505239),(913,114857251103380091947417678),(914,3449203),(919,9262121066),(922,14429905050),(923,1884387),(926,30789479956497),(928,4612208486017848016928),(931,9335043359741414146080),(932,3394610785512663367712),(933,10470228001),(935,684626314170916880),(938,136355885326525),(939,1072111691360620170398830813226),(957,83572145831960),(962,14698537099),(964,8855364976076176875535),(971,986406529451376754),(995,9335151499467107565724),(997,102263843504186),(1002,113258959781966),(1005,1892398),(1006,119856029548634),(1011,1441184320109936669),(1013,481935743771099215),(1027,69521130482871455388450832),(1028,846779546564870258),(1029,9298280537012527595635),(1033,12282175630),(1034,842273746773524594),(1048,1139534964968824946),(1061,124259646742642),(1080,1121520566459342962),(1096,1666451723256750181),(1097,1134992875118633051),(1103,58830449360938),(1109,1040433780785995891),(1130,9335169526510537777267),(1139,837770147146154099),(1141,9335174021861613166706),(1142,136355549659256),(1144,1585333595462623264),(1145,203417369329699),(1146,1116999372497830022),(1148,1117024659184681049),(1153,411078048925822023393198867443441444667426),(1155,130872972157180921396854798),(1156,1121520564580032626),(1158,1116992773346951200),(1159,13624361099),(1160,3481959),(1162,968376736503914610),(1165,100615380738099),(1167,1441214006924009504),(1168,1080983767806247005),(1169,427413596380028176164827685574127175155752),(1170,1080949679992578107),(1171,13892788359),(1172,75263971167721363864731762),(1173,481917599077490714),(1175,106664641511558),(1176,118209782169742),(1177,1396182408629731366),(1179,9298276030114432434290),(1180,113809789468807),(1181,139104596893867),(1184,118211392774289),(1187,623997044287575753677314777203),(1189,1116995522328051832),(1191,117657006293078),(1193,120409543901371),(1194,517964540790104090),(1195,138547727220860),(1200,3481903),(1203,14429593735),(1205,12765664862997775466522),(1208,113809789468811),(1209,6936818046562150465651),(1213,1117010367546597430),(1214,3416445),(1217,13893066891),(1223,121510733439126),(1225,120409073827982),(1227,824243954093662236),(1228,102814740168794),(1231,1139547610090455154),(1232,1139547610493419634),(1233,1360149213027319846),(1234,972895730300936330),(1236,1116994972370288697),(1237,138550948626493),(1238,1035930179346415677),(1241,138548934950973),(1242,1080966725309087856),(1244,94908720322759058757402671),(1248,1441182670238515217),(1249,13893034119),(1250,1139547610090717298),(1255,9187514494833447780466),(1256,465523393786755840861655188370248951742470),(1260,9150404799263056519191),(1267,13651153631026661179442),(1269,616567892931419408538531381442),(1274,120960977617083),(1277,11806425144171730042905),(1280,1135033560404377661),(1281,107212048482320),(1283,16107815056),(1284,1585335794418778144),(1285,3758489632),(1288,11476877451),(1290,1099002566443196530),(1291,842274297670320242),(1293,3481963),(1297,103367400792108542871592982),(1298,139101241565341),(1300,104581381537576550012780570),(1301,837770147146031219),(1302,138553096110173),(1305,1139547610761625714),(1306,139100771664029),(1308,131951059410991),(1310,9039742366815723110515),(1311,118211594215559),(1316,76473708626048742719709299),(1317,136351858401432),(1320,9298140883638609731611),(1322,139100771729565),(1323,113813011087505),(1328,1139547610493157490),(1329,10335953035),(1330,1396146123604959254),(1331,986406527370879090),(1334,131953610326070),(1336,8486186851289478258712),(1341,120410617782426),(1345,12684034080),(1346,108205650081569638412247110),(1347,68725584314442),(1348,16617195862012337906097615151594356742),(1350,1441220603993653277),(1351,100616656593031),(1352,120409141239986),(1357,1558314196654440474),(1359,13892763793),(1362,84672462856331),(1363,13892796561),(1368,2312442301262406305528384630046738),(1369,1695790),(1370,1121520564311597170),(1373,68725584363552),(1374,1017933376915914866),(1375,916145150349553544317935140914),(1376,103911432511520),(1377,100065222451254),(1379,118761685926023),(1380,1139535512979595432),(1381,1121530462130856089),(1383,8080367507011749019670),(1388,8080637787865074450547),(1389,9335151504415446753448),(1391,6936818044912748806259),(1394,76473745587107379573063794),(1395,134702389682291),(1397,83016886444082),(1399,777502513860601809037712285722),(1408,1228939),(1410,136351656902713),(1411,113259361976353),(1412,842273197286178931),(1413,986405979695562867),(1416,76473745587108477003858034),(1417,1139547609419292786),(1418,131955221250102),(1419,819741454247182390),(1421,15089999657227509891106),(1424,8338910223695779127410),(1427,9298086840444423700512),(1432,1117024661197946937),(1435,614090803521155593098198638624),(1436,1135026966689980494),(1439,131955221045387),(1442,118206762106934),(1443,12618036865563303231567),(1446,7600878272880251945002),(1449,1139544862251253964),(1450,517973337956999210),(1454,1441220608355901472),(1457,14020966716625668972576),(1458,8486340006663701348390),(1461,108203325485551235583762470),(1464,8855473096552094556231),(1465,11806461172968749006865),(1468,103375480398456633684475911),(1469,1441184319908610073),(1470,846820506821127387566534443087),(1472,14905419600110645796898),(1474,120410617757883),(1479,113812004118673),(1480,413),(1482,8043618171435868438560),(1491,1139544862318362829),(1497,927827290380279867),(1498,1441220604195176480),(1500,1139547610493149365),(1504,927784408151613483),(1506,1080950231963582576),(1507,1558295504352813130),(1508,981868287690743863),(1514,842273196279382070),(1516,8043708243432174190624),(1519,106665245892762),(1521,11806479189566281744401),(1522,702645112874147868),(1523,6899906535768877908119),(1526,1558361475721683018),(1527,139102919409821),(1534,100615448510550),(1539,873799495061913738),(1540,1035930176594927674),(1543,1035927977571672118),(1548,131956832059494),(1549,563012082002780192),(1552,131955758317654),(1553,120409141239978),(1554,1116979029653635192),(1557,120409074057386),(1562,102264245706810),(1563,113262181089338),(1564,76171181694447438407262240),(1567,12282183833),(1572,131955220676625),(1578,113260167569436),(1580,131956026753114),(1589,986403780940742794),(1592,118209782038662),(1595,118209782096015),(1596,118210855911559),(1599,119860593033306),(1604,102814740168732),(1606,1974499),(1616,6174736409),(1617,12765628834750780792858),(1620,68723436552224),(1621,13355929156955920621615),(1624,873799495061684358),(1626,136349643120727),(1627,136353804386393),(1630,963883580156223566),(1634,83569997979735),(1637,1044952773643403353),(1640,84122774093878),(1641,119311374590104),(1643,10268844167),(1646,4612208486565456117789),(1647,120406858768467),(1650,981886983818403975),(1653,138548129792079),(1654,138552290705532),(1655,113260167823388),(1657,126453501706319),(1658,9298194954321929101383),(1660,14429913271),(1668,873798944500670602),(1675,13087727702),(1679,1139543211641249949),(1693,9298001285247925452954),(1708,6641602578040793268257),(1710,8486430115490425069607),(1712,837769589873303595),(1715,981870489935855709),(1721,9150620988537844391975),(1735,175929981108249),(1738,106665245892765),(1743,6863017558368784269427),(1748,10537279627),(1759,432),(1761,4026990624),(1764,32989308665882),(1789,1139543211641364653),(1790,1116992772810154000),(1791,96723215973965194959642656),(1793,8892091831589153112200),(1796,1135039057962598461),(1814,85771571290140),(1816,9297978718315480530976),(1823,124806852042890),(1824,108202698242195238399959087),(1827,84672664182919),(1829,1117005969499996217),(1832,131955221282874),(1833,1121530463137374361),(1837,1080962878159519856),(1843,113258959782001),(1848,108203104088588605979025455),(1849,13825605738),(1851,1116994970222714923),(1852,648550785088839696),(1853,1080966172666880043),(1855,76473745533047689356681368),(1861,1116994972370542650),(1865,1135043456009175133),(1866,1135020366264770638),(1869,1135024764043100249),(1877,69521167673662056447795350),(1880,1135009369000632363),(1884,9150553451042148909206),(1885,138548129792113),(1890,1080981568514555993),(1891,13892821131),(1892,963872585039945786),(1893,963856092365529116),(1894,873799495061840010),(1897,14698029195),(1898,1040438178900009098),(1899,12282110087),(1902,14429905041),(1908,9150512881256066572303),(1919,131955220889734),(1921,1117024663345430617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577436 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb0c026801b014d 0x5c411489a30b8a 0x18a434682971b3e 0x1a1405883371386) (w 0x2cc01a8ab31b7e 0x17f421287568037 0x6841d582cf052e 0x3c45aa889f033e)) (q (w 0x232c4548e7b11a6 0x534059801b1172 0x10f434287010e1a 0x2acc2f88dbf09a6) (w 0x185c01a80150162 0x3a6c0be89d08037 0x268c05c83e1115e 0x36fc34286db0ba2))) (q (q (w 0x3b1455d40b3887e 0x224405988a911be 0x33c61c803f0f0a 0x11402080a7017e) (w 0x53400b8047038a 0x36fc26986850e4a 0x2c44e18ab30002 0x20d200ac01b002a)) (q (w 0x20bc416859f006e 0x2acc000881b104e 0x6e39b8015006a 0x51406e8b011689) (w 0xd601a89c30002 0x270c00987850f95 0xfaa009c01b002a 0x22bc0228c3f1d36)))) (q (q (q (w 0x2443c284071b52 0x4c61c80170ba2 0x170c34689ab1386 0x6c01a8ab30002) (w 0x1bda009c0150e6e 0x4a00aced50212 0x2a9a009c5850b12 0x3b1c0528a9f132e)) (q (w 0x12fc4e1812d022a 0x2c52009c0130002 0x28aa00bc0130002 0x5c3ed809d0322) (w 0x2ce431d8e948037 0x281c4468c1b0116 0xd600983db1ca2 0x45c06e80d50b51))) (q (q (w 0xbc00988e7006f 0x1063ed801701ba 0x56a022c0cf0d11 0x104c2878a0b0342) (w 0x1e1c1de8b7b072e 0x4640ed8045197a 0xf941f08035066e 0x21fc44184f5140e)) (q (w 0xe4c41d88850fa6 0x2e4435180170fb6 0x10405384d30e02 0x6e1ed801b0026) (w 0x3744738193006d 0x1552017c013005e 0xde05f80cf1d8a 0x234c248817111ce))))) (q (q (q (q (w 0x4c44388cb16e2 0x5c00d802f014e 0x2dac093401b8fb6 0xfb44768c1913ce) (w 0x1c94380868d1d56 0x14440ee823109a6 0x53410e8b910e3a 0xa4c0b88dbf0d0a)) (q (w 0xbe06e8629052e 0x3fc72883db1765 0x24c401780419daa 0x36fc14b890700ea) (w 0x37400986290d1a 0x87400b84351a2e 0x40c4d5402f8036 0x374354833708aa))) (q (q (w 0x24c412a804102ca 0xa5c03a8293051e 0x874314868d120e 0x374009801b1b7e) (w 0xbc00b84351a2e 0x4c5e0883a805f 0x11e76e8a068083 0x2cdc048ccd7140d)) (q (w 0x274009801b0163 0x2ba059c3db002e 0x1f4c43f80b9038a 0x4c000883b1116) (w 0x6c059851307b6 0x332c1a380b6815f 0x2fc06780ff1b52 0xa3c0d6818b02a6)))) (q (q (q (w 0xcdc12a868f1b3e 0x20ec42985ab1766 0x18a414b8013087e 0x29c00d868d05c2) (w 0x144c02089028167 0xf6c41d80b305ca 0x1a1412f8511029a 0x36fc314868d0e3a)) (q (w 0xbc10e80af1722 0x5c009801b0002 0x2be32e8132805f 0x2ce00b80dd0036) (w 0x1d463b8a39120d 0x1ec3dc40b581ba 0x24c406a80ff18b2 0x2cc45586f7016a))) (q (q (w 0x212445c87ed002e 0x4c00d802f1b7e 0xdc76b86588167 0x221c4658c490ede) (w 0x1dba05bc013014e 0x221c73d83411da6 0x1bdc0098dbf0d0a 0x6c05980b71156)) (q (w 0x92206ac02f002e 0x3fc6d48c3f00ce 0x354454807b0f72 0x2cc05b88ab0dee) (w 0x1fb445c8849110e 0x4c00d8017005e 0xafc0eb866e8037 0x19f412586631496)))))) (q (q (q (q (q (w 0x27400180950cea 0xbe3ed84351a2e 0x10d468b81430069 0x4c00d8017005e) (w 0xcdc39b844480cf 0xbc033801d006a 0x1f6c00d80170026 0x4c09188ec805f)) (q (w 0x26ac081848e80cf 0x2e446e180670dde 0x25433e8135052e 0x274001800701b2) (w 0x5c01780a70026 0x263c1cc40678fb6 0x2ce2ed86870566 0xa1c204837f0731))) (q (q (w 0x16f40ae80b3019e 0x176c19b86110e6e 0x5c03380350167 0xbe3ed801b005e) (w 0xbc04e83db0161 0x16aa00bc0170026 0x4c41d8853033a 0xbc00b83db0036)) (q (w 0x402080b8802f 0x4c43f87d31076 0xbc00b83db0a26 0xab46d484aa802f) (w 0x11476b87950dee 0x20bc00988dd140e 0x2a12017c001002e 0x2ed41e982b504e6)))) (q (q (q (w 0x24443568ec508b2 0x11046df88df0612 0x29c0598b71006e 0x212445c88cb008e) (w 0x6c000882f110e 0x1f6c00b8013005e 0x28e43c48906805f 0x20bc06c80131dae)) (q (w 0x11c41740358002 0x248201bc0130002 0x1fc6d48135021a 0xef450380350dee) (w 0xdc78180131b7e 0x12aa01ac017005e 0x1bdc3ca82ad167e 0x237401a80d9019e))) (q (q (w 0x4c0008017105e 0x1160098a06806b 0x11e009858f005d 0x1bda033c10d1549) (w 0x5c41780671dae 0x2f12058c0450002 0xe3c27887b91dae 0x2c445488d31cf6)) (q (w 0x4c4438849008a 0xbc0008017105e 0x132c0ed80f48163 0x2d4c5dc84ad1cb6) (w 0xcec3818cd30a86 0x212445c85db01c2 0xdc73d80cf110e 0x4c4368035008e))))) (q (q (q (q (w 0x1bdc086801b005e 0x441780b101b2 0x3f436a4035802e 0x1ee401a88df090a) (w 0x3b1442488b9124a 0xdc0588e7b019e 0x5c00d8001105e 0xe3c278401b805e)) (q (w 0x36a43dc801b1152 0x1bdc4698e7b140e 0x221c01780b101b2 0x400b882f1092) (w 0x10b43c340178026 0x37408b401b9116 0xd60478132805f 0xde3ee8a230fa9))) (q (q (w 0x239a023c0d906d5 0x37422a8117005a 0x36a409040b18026 0x12fc76b88f500fe) (w 0x1160228001002e 0x2ce0678b0111e9 0x2ca05bcda911e9 0x15465840b39dae)) (q (w 0x2e615a8c3f1026 0x3b3206aced70426 0x35c61f80ff056a 0x425f80d50cc2) (w 0x5e00b804501e3 0x4c42983db10d9 0x15ec5c04017802e 0x32a45ae82e90d3a)))) (q (q (q (w 0x3d632385a4808b 0x32a45da82170afd 0x4262c1801681fb 0x5a086c3d30a51) (w 0x14461241178bc2 0x2b3a08ccc3f0cc6 0x1bbc37441218ae2 0xa9c21241278026)) (q (w 0x2fbc3d187e70cf6 0x41c1d58387104a 0x20b46b08cab0abe 0xf5c0228835181e) (w 0x1104351873b1436 0x208441588331722 0x440d87c5104e 0x19c05640458026))) (q (q (w 0x142096c0cf19ae 0x2ec07e41439dae 0x1fd4445879911ca 0x5160a1884d1182) (w 0x8e20adc65d0269 0xc6a0b9c9a91d16 0x157c2fe838b084a 0x13d45aa80bb16f6)) (q (w 0x233c3cc88d71cee 0x213446087f51116 0x5c2c886170286 0x110450d8b910d46) (w 0x4b40a2812d0026 0x2e44351843f0dea 0x4c61b41438026 0x1db409d87b6828b))))))) (q (q (q (q (q (q (w 0x1d8409d87aa82eb 0x1f9c48d82c88277 0x4ec1a0875105ce 0x2e443518175038a) (w 0x4c6df864f0d0a 0x4c77480a28277 0x4ec081815a8147 0x28c02880d9028a)) (q (w 0x1146df86850286 0x3b5c03e413b822e 0x14409288d68287 0x10fc37380b1014e) (w 0x4960228ed70026 0x516067865d1025 0x56e06c83071025 0x38e3c380e30ec1))) (q (q (w 0x38a0bac33319e5 0x14422e817502b6 0x36fc34281250146 0x11409d80b1014e) (w 0x2e02022c013022e 0x19c47a40e38a1e 0x160c0224067819e 0xac5614045802e)) (q (w 0x4ee76e81a2824b 0x270205bced7016d 0x111a0adc75b1352 0x18120bacb910d46) (w 0x20fc422884700ee 0x5e6009883b0eb6 0x56c03b821b00dd 0x1be009883b0eb6)))) (q (q (q (w 0x5160008145097d 0x11425f819511e9 0x3fc0a2815b8002 0x45c10980cf187e) (w 0x5160008045097e 0x204c02a80cf02b5 0x425f874b187e 0x1540568145008a)) (q (w 0x1d2c76b8c3f1026 0x11400084bf0cc2 0x288c3c84045828a 0x27a02ac7870f16) (w 0x29a04fc43f0db6 0x40098821024a 0x4bc6d48cd0824b 0x208458b83dd0eb2))) (q (q (w 0x3ea0a2c0010026 0x17f42af83ab084a 0x303c4168d611956 0x1dfc05d8b7b01fa) (w 0x1a8c3778a1b028a 0x17c42c88b910882 0x209c3e2881b01e2 0x4c4108017008a)) (q (w 0x5c2c181170002 0x3ac08d8e4681fb 0x2b0c06680850062 0x4009882100b2) (w 0x40c56c403181fa 0x10d422f8583039e 0xc018877f024a 0x5c009800101fa))))) (q (q (q (q (w 0x3742c186588063 0x117c2aa40eb802e 0x3f63ea877b0da6 0x2f8c1d683f10985) (w 0xef42f5822f07ce 0x20ec43f8cbd0ec2 0x2e4421f86db0d46 0x201a08dc0a70026)) (q (w 0x36a408d83dd0e9e 0x29c009811501fa 0x160c0758659017e 0x11400b80f10172) (w 0x1d92075c1170062 0x4563b5874f0ad2 0x1de08a80770111 0x3ac45580d9015d))) (q (q (w 0x1eda018c1170062 0x8b42d74089833e 0x151c41a8c0f105a 0x183c30982ef0b8a) (w 0x1f1400b807b104a 0x110450d8059104e 0x370c14b84d30e4a 0x206c01887a305ce)) (q (w 0x408b84bf008a 0x1eac03d887c80b3 0x2be009883b0fa6 0x183c345826f0d1d) (w 0x28f2075c0170d06 0x30242da40838106 0xa5c14782311b92 0x20c5d389ab1b86)))) (q (q (q (w 0x114c1f6849b0252 0x24c40168a3f01e6 0x37432e865911ce 0x1c9402c8031002e) (w 0xb608b804509a6 0x17cc1d582370849 0x19ec27a8cab0b72 0x1eac5d988850082)) (q (w 0x286c41d87d31106 0x17ca041c0130882 0xa5c1c38a0b03fe 0x2ee412c8d9f1616) (w 0x145c0b8852b1456 0x3024423834f16ca 0x29c2208911108a 0x60c0678e7e8237))) (q (q (w 0x1ed2092c2931b3e 0x1a8c3f387b10112 0x2262208a1b1722 0x106403c88b5064d) (w 0x2d1c0bf849107f6 0x8dc3234079869e 0x3ec2dc8219042e 0x26b43da88c90b4a)) (q (w 0xe1c5bc80791162 0x12b41d683d705ea 0x10fc36d86c9077a 0x29c2208911064a) (w 0x3ac092817108ae 0xc9408d8089052e 0x17c42c886170106 0x29c00b84411222)))))) (q (q (q (q (q (w 0x1eac378888c80f3 0x140c2bf88d08107 0x33c11885550f22 0xa5c149828d017e) (w 0x236467a84908237 0xd3c27f412591a2 0x49437881298f6a 0x20c192811b02e2)) (q (w 0x85c14b80eb08ae 0x26ac07d8dc30432 0x1bbc01680a700f2 0x1c9422089111722) (w 0x45c02c801309a6 0x27a016c0450062 0x3ac1498457017e 0x3b245ca40798026))) (q (q (w 0x164414b82b50112 0x2bc19285f1002e 0x244426987251122 0x26e2044c0a70882) (w 0x2fc173828f0462 0x5c45ca809f0252 0x193c075807908ae 0x26aa03cc0131b7e)) (q (w 0xa5c0448dc30c2e 0x224405380af00f2 0x134c392802d0162 0x16402281170062) (w 0x5c2c1804501e2 0x40c24b82a8805b 0xb400080131042 0x122424083568063)))) (q (q (q (w 0x23c4073809307f2 0xac053897b069e 0x1b2436d83d71586 0x2e44220843f0dde) (w 0x208441387c5104a 0x11600088330026 0x25ec41a834f0705 0x121c0298031014e)) (q (w 0x4c410802d008a 0xc60008833022e 0x86410b82a701e9 0xb9c33d8dc3077a) (w 0x14c4bd83d7008b 0x4c41088270f8a 0xc43d18833022e 0x14e01680011036))) (q (q (w 0x1f1440d807b1049 0x1e8c0298001104e 0x441580010062 0x14e06e833e8063) (w 0x40c0298121014d 0xb40298cb7005a 0x14e0188103187e 0xc406e840b0dc9)) (q (w 0x28a02cc02d0026 0x29c22e8cb7025a 0xb9c2c6867a80f3 0x4677806f1ce6) (w 0x1a8c6df802d0026 0x1145f2407b9722 0x100c0b98239008b 0x248a044cb910e62))))) (q (q (q (q (w 0x1f9c05d854105ce 0x21343cc8e770f7a 0x6c19283d70112 0xef4256807b025a) (w 0x29c00080790806 0x1a145c887310d46 0x11044888dbf0c9e 0x14c02c80170bc2)) (q (w 0x6e01680310026 0xf5c19280451d25 0x26a40418403077a 0x4c26f812d196e) (w 0x2e4439886ef014e 0x26ac6e184411222 0x19e66b8066808b 0xc400d8045022d))) (q (q (w 0x1db200dc05900a6 0x16dc14b80c51382 0x62c75c8293052a 0x20c40288005151e) (w 0x347c64680a300de 0x1a8c00b85e30bc2 0x286c6df86851722 0xb400d801d0882)) (q (w 0xac01880dd0026 0x33e414b8174808b 0x36fc093811900de 0x1140158b910d46) (w 0x4ea022c0310036 0x31e2029ced700fa 0xfb40fa805119ca 0x2f6422b844f08a6)))) (q (q (q (w 0x10fc373801300a6 0xc400d804501ba 0x3140c58378808b 0x39cc0bc8d1f180e) (w 0xc76b84ad052e 0x1bbc02888f10246 0x29c2208a1b1722 0x5c2f08c8d157a)) (q (w 0xb4018801b0026 0x50c0514059808a 0x5c2f08059109a 0xc46df86850036) (w 0x5d414b8ecc80b3 0xc76b81270232 0x6c02c848d00fa 0x1140188b910dde))) (q (q (w 0x117405185e080b3 0x5c02c805317b2 0xc46df86850036 0x42402280a70026) (w 0x26ac5288aee8037 0x24ac0a3875a8063 0x9414a82310292 0x204c07980ff11ea)) (q (w 0x2dc06b80cf187e 0x6c08b8001097e 0x1984059874a808b 0x400d84bf008a) (w 0x56403488348037 0x209c40d8d61191a 0x6c2f08001097e 0x942022c017005a)))))))) (q (q (q (q (q (q (q (w 0x13cc4cf8a3304d6 0x2d3444f88350ac2 0x206c016801b084e 0x2084416838f097e) (w 0x412029c0010026 0x14a02cc3190d7e 0x11441281171ac2 0xf1c33d40458002)) (q (w 0x17846b082e71b7e 0x209c40d802d002e 0x402287a3097e 0x102c4948eaa808b) (w 0x337c5a3405381ba 0x1e0476488451942 0x1b6c05380131076 0xacc2a54069887e))) (q (q (w 0x1be55a84cd0732 0x21fc446804102b1 0x1a42f080f10002 0x14c0818c3f00de) (w 0x5c64680130b06 0x106016801b008a 0x36a409780bf01f9 0x56203ccc3f1dae)) (q (w 0xba45f1855b1cf2 0x3c4000807919d6 0x1cec35180a70bc2 0x30fc03780691722) (w 0x4c2c180530206 0x6c0228017191a 0x1a2020c041005a 0x132424d8063056a)))) (q (q (q (w 0x32340298b11138a 0x6c02280170b06 0x1a60208013005a 0x69410b8b630a29) (w 0x3ec26086f107a6 0x1a44d5884f1b86 0x1f24420883b0f4a 0x14c05385e101e2)) (q (w 0x1a8c0098583191a 0xb40228b910e76 0x1a6020801b002e 0xad43f38ecb0779) (w 0x12b42648063052e 0x323402980f11622 0x2e4435180130b06 0x6c00b802d008a))) (q (q (w 0x1312029c0690082 0xb400088c51d62 0x1eda031c01b01e2 0x156c0ac81c505de) (w 0x3ec14b821700c6 0x1a402989ab1b86 0x2e446df873b0082 0xb42f080f10002)) (q (w 0x2232020c0170036 0xac61a405381da 0x1f2a031c0131076 0x29c0bc8ed71b52) (w 0x18e022804100c6 0xd043b284270ee9 0xac0638053038a 0x1a1402080f102a2))))) (q (q (q (q (w 0x4c00b81171b7e 0x2712029c01b005a 0x1124676406982ba 0x562037c0450026) (w 0x2e4439d82e90ab6 0x1a406381c500de 0x439b806300a6 0xb400d804101e2)) (q (w 0x14e00b8583022e 0x213c6e1832109b9 0x6c078883f172a 0x18e02989ab0082) (w 0x5442ed8acb1d91 0x3c45ca806308ae 0x6c02280530082 0x18e0168013002e))) (q (q (w 0x187c646884b15c9 0x63c00981510bb6 0x11400b801b005a 0x31c2ad83d4808b) (w 0x18c02289ab0062 0x2e446df873b0c9e 0xb40008053022e 0x6e020801b01e2)) (q (w 0x4c05f80cf01f9 0x1c0058c71014e 0x4e00d8001103e 0x21a443c81c508e9) (w 0x196425d89c50462 0x1440098875022e 0x1c41c832d065e 0x160c000801b103e)))) (q (q (q (w 0x4e1608001802e 0x200bcb090001 0xbfc000401b849a 0xc60878000805b) (w 0x2020c10b0001 0x404000404585aa 0x18e16b800080a7 0x2037c2db0001)) (q (w 0xb64000407985ba 0x1f616f800080f7 0x2041c24f0001 0x74c00040498092) (w 0x24e0e880008113 0x2051c3030001 0x266400040a78602 0x2c640a8000815f))) (q (q (w 0x2059cbd50001 0x23ac00040b79326 0x31e4848000818b 0x2075c56d0001) (w 0x2f7c00040ed9846 0x3d650a800081e3 0x207eca170001 0x1c2c00040ff850a)) (q (w 0x40e34b80008203 0x2084c6990001 0x252c000410b871a 0x45e6448000821f) (w 0x208ccd950001 0x26d4000411b9a76 0x49633f80008243 0x2093c6a10001)))))) (q (q (q (q (q (w 0x25cc00041298d36 0x4ee56f8000825b 0x20a1c9f50001 0x254c0004145841e) (w 0x56e51a800082b3 0x20aec6b10001 0x32c000417385a6 0x5d65c280008197)) (q (w 0x20bcc2b10001 0x1ad4000417d9592 0x60e2f680008303 0x201ec03d0001) (w 0x2024000418b89c6 0x64652a8000831f 0x20c9ca910001 0x11f400041958d5e))) (q (q (w 0x67e56d8000833b 0x20d0cdfb0001 0x245400041a39642 0x6b635e8000834b) (w 0x20deca250001 0x16c00041c19856 0x70e145800080b7 0x20abc1570001)) (q (w 0x4dc00041c5971e 0x72e4c18000826f 0x20e6c30d0001 0x2f9c00040e581ca) (w 0x74e1e0800083a3 0x20ebc2d10001 0xd8400041b5836a 0x6088800083b7)))) (q (q (q (w 0x10a088c0131561 0x59c3dc40138026 0x10e3f688b911be 0x61e15981870305) (w 0x20ac41281071041 0x7762268c54820f 0x20b41f085630ab1 0x48a0efc827105e)) (q (w 0x133a0f0c8ad053e 0x60a0f1c5090a0e 0x124106816f055e 0x7340ab416f830e) (w 0x12d44aa41878092 0x222c725812283cb 0x32dc35c800083cf 0x6018813708ba))) (q (q (w 0x23b4073830b16e1 0x12b4252800107da 0x1b42f08b1506fa 0x1b643778031026e) (w 0x1c2455984d31722 0x2a0c03d40018062 0x4d45828aeb0462 0x55c073c0950d72)) (q (w 0x7ce2f08b1483d3 0x40c0d682e10271 0x2e4435180e703d2 0x23c2073cab303e6) (w 0x104029810f1ace 0x335c18581968273 0x1b6c22e8bd90bc2 0x12d46514197887e))))) (q (q (q (q (w 0x235c44587bd035b 0x14c09c8197115a 0x1b9c0f980e701e6 0x1b45c8843f0dde) (w 0x39e5598001026e 0x1d2c09886630385 0x39a09cc1bd0d82 0x12dc3ea41978e12)) (q (w 0x1040798117015e 0x198c2f086de822f 0x10fc3738a29022e 0x14c51680f3026e) (w 0x40cb8ab30292 0x4d2000c0e70272 0x39e12280d9012a 0x223c43d81ad0f59))) (q (q (w 0x7943d54139912e 0x11c056419790fa 0x600080e70082 0x702056c0310261) (w 0x2b4047892f02ae 0x2b3c0b08cbc811f 0xfb405f806d0392 0x25435c8c6b016e)) (q (w 0x4dc559808f0006 0x117c0e7408f8062 0xde01b86d2815b 0x281a02ac0ad00a9) (w 0x39e55985e1030a 0x3cc0578d67023d 0x15208fc04100a6 0x1561b580bf019a)))) (q (q (q (w 0x10fc373811f0db6 0x1b404780e71566 0x335c3b24157826e 0x1920b0c3dd0f16) (w 0x24bc1de8a0719ae 0x17840348abd145a 0x4dc000873702ae 0x39c0208053011e)) (q (w 0xc438440659566 0x15408f408f80ca 0x10fc36d86e70e12 0x156559813700da) (w 0x3562073c70900c9 0x6243318029010e 0x31c55e8045125e 0x1b1c04581330e6e))) (q (q (w 0x1940478055026e 0x39c02080530002 0x5bc68480b68053 0xd449740458112) (w 0x60402281c1007a 0x61c0e88134806b 0xa5c11281830cf2 0x17840b98dc301f6)) (q (w 0x40c02481cc808b 0x402282e100de 0x47c4a740458052 0x85407f80950093) (w 0x370c50586e705c2 0xa5c0208137087e 0x15432a81a280ab 0x114020867d030e))))))) (q (q (q (q (q (q (w 0x40148035026e 0x11c05c80d6806b 0x4014803501aa 0xa6083882c8003) (w 0xd617081bb00dd 0x25544b5838f1125 0x36401b8bfc808b 0x1f6c0004047817e)) (q (w 0x8d414c827c8003 0x17615c805c80ab 0xda40d381bf01f1 0x258410340658ca2) (w 0x7bc24840878882 0x282c0d481768113 0x1c940af820109ae 0x6fc26987011ce2))) (q (q (w 0x1a540bd80550112 0x64285408b9b7e 0xa7c4998281047e 0x82410e8b8100ca) (w 0x1a5434280550116 0xdc404481c71b7e 0x124426987011ce2 0x6340c1401982f6)) (q (w 0x1c740a540558566 0x22145c886290d1a 0xb601685e680cb 0x8642bf8b1b0631) (w 0x1bbc045c10d042e 0x166c45c408f8d46 0x202a04ac5050a0e 0x60c2e6819902ca)))) (q (q (q (w 0x43c28128816f 0xb840aa80628173 0x39e49780010d1a 0x3e64568a0911c9) (w 0xd442518a89178d 0x3fe15a818281f7 0x26a081c155002d 0x26e098812f0046)) (q (w 0x4098807f0211 0x1f541ed8120820f 0x1b44b381070082 0x2b640e98108821b) (w 0x115209bc0010062 0x4dc6108c7106ca 0x43402a814517fa 0x4342c78000821b))) (q (q (w 0xc12980ea821b 0x4360868a068297 0x52e000814b020d 0x32f466281ad0eed) (w 0x18a40ee89fb1792 0x9d408f8cd709c2 0x6f40a580f30062 0x1bd437384350002)) (q (w 0x281c6df86ad087e 0x42401e812a8297 0x1382075c00101d6 0x3b540698297123e) (w 0x6f409b80eb023e 0x1540a284350002 0x28e40ec8ed481a7 0x52c02a814501a6))))) (q (q (q (q (w 0x36fc37386f50d5a 0x434000802d087e 0x1bea02ac0010b1e 0x34e4ab86f70856) (w 0x5c129816903a9 0x453180eb824e 0xf6c290410d940e 0x3cc02980430d1a)) (q (w 0x154000810d026f 0x36fc05a8930821b 0x5600a8000816b 0x540a5ca63140d) (w 0x1d44834015821a 0x36409581351472 0x46df801502af 0x5943454015821a))) (q (q (w 0xa5c01e8183128e 0x36a403f80a1026a 0x36fc3568eff140e 0x402a810d002a) (w 0x4340008dbf02ae 0x4360958a06802b 0x402a81370029 0xb840838248802b)) (q (w 0x4016825300f6 0x1e54215877680ab 0x4de050829d0f36 0x34e0e28a6301a5) (w 0x55e17081cb0215 0x36fc35680d30492 0x15600a800100aa 0x5402a80970261)))) (q (q (q (w 0xfcc24a846c80ab 0x8741f28955077a 0x1b146b383b10cd6 0x3cc05980af0242) (w 0x34e01880530082 0xed20afc0db06c5 0x7c431881eb0042 0x1a34170815d0276)) (q (w 0x1040008cd709c2 0xc40af809700a6 0x29b204bc02d04a6 0x1714326804d04f2) (w 0x57409d893b0376 0x28e412486bb05c2 0x94c21f86f5012e 0x57c036802d0b12))) (q (q (w 0xc400085f101a6 0x1eba026c01500aa 0x255434688af05f2 0x1b40268a2d0086) (w 0x14c079801502be 0x17c402a80d30062 0x255445440438002 0x25c4638404d9242)) (q (w 0x138202ac9c301ba 0xf40c8807b1582 0x10fc4b886f5019e 0x270c00080b90212) (w 0x1ee00a804300aa 0xa244d181bb00f1 0x42c0c1897102e2 0x1a3431482e1052e)))))) (q (q (q (q (q (w 0x36fc34289c30002 0x28240678ec480f3 0x1bdc46f88a912e2 0x15421f86f500f2) (w 0x5403d89c30172 0x25544a740558086 0x14c0578d6718e2 0x15407980410062)) (q (w 0x5600a80431386 0x87404381bb002d 0x1dba021c13100ea 0x10c37b814700fe) (w 0x409781310046 0x29202ac0150087 0x1b9c08f4079811a 0x19843a5843f19ae))) (q (q (w 0x1ee06f803100a6 0x15406780d501ad 0x5600a807b025e 0x423f814b0ded) (w 0x3c0c1134055802a 0xc743b782170772 0x20bc28983d716e6 0x1cc43f68b3111ba)) (q (w 0x11fc24c84730d5a 0x402a8dbf1722 0x55c2304055802a 0x21e02a80150002) (w 0xb8445482310325 0x1284230862901ee 0x3340368cb5160a 0x21c49c83e3017e)))) (q (q (q (w 0x15600a800100aa 0x22a4490800f09c9 0x11fc23980950dee 0x1a140a68b910e3a) (w 0x1a0409040879b7e 0xdba046c10f0166 0x874314890d19ae 0xef44a088f8812f)) (q (w 0x13449086bb00da 0x21c04680971662 0x3cc020803100a6 0x13600a800100aa) (w 0x1a34170805b01cd 0x1e5202ac04d0002 0xb841248d8f00ce 0x1bdc6df805b0d5a))) (q (q (w 0x54000805511ba 0xc1443d4055809a 0x144c1ed888b10fa 0x2e4438e8095013a) (w 0x13400a8001016a 0x2ac07d405b80aa 0x6c425783c5056e 0x3c0c1be83f70096)) (q (w 0x1b9c37a80b51132 0x22a421f803f0db6 0x221c45c87ed0dee 0x54000805500b6) (w 0x162404e403f809a 0xfe026803f002a 0xfc06c89390219 0x76467c403f809a))))) (q (q (q (q (w 0x7740488cb68097 0x23d4000821d0096 0xc4029804d0082 0x1392025c015007e) (w 0x22e43f688a91242 0xc4079804b110e 0x10447a800f00a6 0x270c00a804d007e)) (q (w 0x13401f804111ea 0x1ec021400f802a 0x30fc1094015801e 0x3c03d8015007f) (w 0x5c5088102801f 0x35745328786802b 0x1dac273876c802f 0xa4038821b0ec2))) (q (q (w 0x1e4427387928053 0x160c00740438efe 0xc07580008097 0x30fc3744015802a) (w 0x144567889c809b 0x33c01e8cb70b06 0x17c09a81c1017e 0x1cd456c8b0b0202)) (q (w 0x14600a800f0cee 0x1f5c44b80891129 0x2fc0e8809f0376 0x5c426987251122) (w 0x15c0ad8bd880ab 0x60c02a813500fe 0x185c34182b308ae 0xbc1228583028a)))) (q (q (q (w 0xbe2c180010212 0x1dac3b2865b0ec5 0x1c9455f8e7307ba 0x8c4013845509a6) (w 0x3640958127026a 0x42c1802f0006 0xbe39a80148007 0x11c004809300f9)) (q (w 0xf621f86db007a 0x2afc03b873d0ec5 0x4d4118892f00fe 0x1c9401e84bb056a) (w 0xabc1598dbf09a6 0x42c180b7052e 0x3c00a80510006 0x298c374402f805e))) (q (q (w 0x10fc37a80cf11ea 0x144001802f025e 0x1d8a017c00f002a 0x282c10d8761022a) (w 0x160c0c180ff052e 0x10fc37a804c807b 0x9c0128455007a 0xbc06c812b026a)) (q (w 0x400a80510006 0x16140074003801e 0x328c39740038006 0x1f546b3843f0dce) (w 0x5602080f3015e 0x1eba012c03100a6 0x48c388402782ce 0x134c65b8b05036e))))))))) (q (q (q (q (q (q (q (w 0x255463f402f80da 0xb840ae83cf095a 0xe40178cd71bfe 0x1b413a8dbf0d5a) (w 0x62017c43f0dce 0x1e4c3c8877909ea 0x8443e340198f1a 0xb840ae8ae7079e)) (q (w 0x185c01c80190bbe 0x20940d6882c807b 0x12023c8210f46 0xe401e805d0702) (w 0x8c46b9827c807b 0x370c170815d0546 0x36fc34a8b050032 0x9b401d40198c2e))) (q (q (w 0x4ec0968a4902ca 0x2f64170845702ba 0x14c00c8cd71bfe 0x36c0188dbf0d5a) (w 0xf401c804103aa 0x10fc3738047004a 0x66079803100a6 0x1c9447983b1004d)) (q (w 0x2b1a01dc1e309a6 0xef422b803b07da 0x9400c8a2d1452 0xc4029843f0dce) (w 0xb2c5c0401981e6 0x1ab46e1831b0532 0x2554452403b9b7e 0xf3c29584ad1c82)))) (q (q (q (w 0xb840ae812d0c26 0x115c22d84590076 0xc940218cd717b2 0x134c3808197015a) (w 0x2244023802f0072 0xa40dd84d30e4a 0x65c056804319ae 0x1b9c21e870d00da)) (q (w 0x1140134029887e 0xc940148a2d1452 0x640368891032e 0x134c37387010e4a) (w 0x4012804b087e 0xc402980f3001e 0x170409940198006 0x9dc0208b450062))) (q (q (w 0x9600c800301ba 0x9e01880410091 0x25540cb845f02c1 0x1bd437381050272) (w 0xcc7014029887e 0xbe2748bd9010a 0x7540eb88d500e6 0x12b451681a101ca)) (q (w 0x10fc37380270052 0x3c0008019004a 0xc4029804101e6 0xe00785850006) (w 0x1542007c10115b1 0x6606f8b070aae 0x12fc00c8a63006d 0x8c03a80bf01be))))) (q (q (q (q (w 0x12c01f812f0262 0x52421f86db001e 0xc04c80010262 0x1e2007c00300f6) (w 0x72c09781310046 0x1d2c66b81c28033 0x3c00c80530cc2 0x10cc3ba40038006)) (q (w 0xa5c007c73d1b86 0x961ef8b308047 0x255a013ca630251 0xa6020872f022e) (w 0x11cc50580251bf9 0x22c46840259472 0x22c41a40339162 0x6d201bc8270efe))) (q (q (w 0x67c1cc403b87b6 0x176c204837f007b 0x10e001860c807f 0x1165c8808f0929) (w 0x1b3a024c0030075 0x62a025c74b00a6 0x20c01881c11a12 0x10bc454404d8006)) (q (w 0x6cc0d780a880a3 0xefc2a28a0714c2 0x740fb8b53070a 0x176c016804300c2) (w 0x3a5439140438006 0x1a944be8a070056 0x1243c3882113f6 0xc0da80990086)))) (q (q (q (w 0x243c2d640438002 0x163a024c0310f2e 0x132a021c0010086 0x1aac31386f50c52) (w 0xb845a98319095a 0x2c4c1c8845719a6 0xfc14b82bb02c6 0xc00085db005a)) (q (w 0x2232021c0430096 0x8741ed87d300ca 0x1fb402288de80ab 0x221c41787951172) (w 0x154289858e808b 0x17c40258043008a 0x26450540438002 0x10c5828001043a))) (q (q (w 0x2b3a022c003036a 0x1fb42b980510062 0x221c41787951172 0x1b40258cb70c52) (w 0x40218b05008a 0x1163348a008087 0x3040a785190221 0x1140bd828104fa)) (q (w 0x50405d85df042e 0xc000829d092a 0x1c046df86950132 0xf5c200404589a6) (w 0xe3c5048a871536 0x1e6c3c9878b07a6 0x1bbc37380450f1a 0x10d40018b91087e)))))) (q (q (q (q (q (w 0x2fb44f540518132 0x1a8c22b85c50dc2 0x264546841f19ba 0x38c34940558966) (w 0x183c1a285c5074a 0x26422b846508d2 0x1d24225874080b7 0x15414b82a500b6)) (q (w 0x1d6401587a305f2 0x20941c784b307ba 0x209c416877f106a 0x323400080510f8a) (w 0x5442c180490132 0x11441040498006 0x160c0a880490f0e 0x1bbc02c40498006))) (q (q (w 0x2df436e86d70d5a 0xaec1f68b1308ae 0x1b401f89c5052e 0x1bbc0a78032807f) (w 0x12541e685550d46 0x117c061829d1722 0x116413980128067 0xc2428d83d3027a)) (q (w 0xd3c0bd86850e02 0x1e4c3c88dbf09a6 0xcc3c687790f36 0x18da009c0010006) (w 0x1dfc415883508be 0x164401f8013104e 0x12c03680cb191a 0x10c00185830092)))) (q (q (q (w 0x30c2fb80168027 0x400987871042 0x10c2c1804900da 0x3b453385ac8027) (w 0x160c02140178062 0xf3405f82648067 0x5742bc82310b6e 0xe441886310c5e)) (q (w 0x1e1a01fc0030002 0x1cdc01f8051008a 0x370c1708017003a 0x1d1a01fc0030132) (w 0x1dfc419803708d6 0x282c01f87c51042 0x745c886ef0d46 0x2646e182e1002e))) (q (q (w 0x10c01980030002 0x2342019c013160a 0x186c13383250aee 0x85c2ba83ad0842) (w 0x282c20286eb11e2 0x2e4437780f91b86 0xde00084d30e02 0x12c6e182e102b1)) (q (w 0x276201fc013160a 0x57411883cd0246 0x401c8dc305c2 0x1142c18036808b) (w 0x160c0918036808b 0x12c01f80451066 0x2c14019806d196e 0x7f2009c0430026))))) (q (q (q (q (w 0x6d2019c6290ae6 0xde00080030c52 0x4c201fc35f01f9 0x7040c981ed0d22) (w 0x4c04180010062 0x6ac27d40438006 0x374058828f1c7e 0xc0098083034a)) (q (w 0x2e4437784e0808b 0x6340be40498c52 0x12414b80fd03b6 0x64402281a30e6e) (w 0xc00980830002 0xec0bc40498086 0xf6c270403b8006 0xa5c05086ab0dea))) (q (q (w 0x40c5828f00a6 0xec00181790106 0x12600980430092 0xb8439b8527007d) (w 0x68c02480d9031e 0x10c00180130076 0x1d54253403b8426 0x1340e0819300be)) (q (w 0x3d40d180c50062 0x20c2c180450e6e 0x269201fc0030026 0x67407a89370c0e) (w 0x2c414781531c7e 0xc04181a501ba 0x10c64681a2808b 0x4c01d803f008a)))) (q (q (q (w 0xcc03640138006 0xfe2c480128077 0xc43c289390211 0x21c42be40438002) (w 0x340218069036a 0x161439b8001138a 0x29c414140438006 0x1a9c4174045853a)) (q (w 0x1a540228835105a 0x17142568dbf0066 0x2fc00685bb0286 0xf8c49c823100da) (w 0xc43c28129024e 0x1cdc00083c302f2 0xfc02180030b0a 0xd4326400d8026))) (q (q (w 0x2a9c00f8a390492 0xf0c0bc813700a6 0x2e4435180030b0a 0xfc00080130086) (w 0x14bc2c981de803f 0xe8c2cd8b1b1c62 0x20b441780bb0ac6 0x1dfc4158825106a)) (q (w 0x1a1404a814d003e 0x2e446df871d0e76 0x42f883c302f2 0x10c00680030b0a) (w 0xea006c013007e 0x345828001006e 0x4c1e18179007e 0x3600985850006))))))) (q (q (q (q (q (q (w 0x3400c80530e95 0x132401e400d8026 0x3842ed816d1ca6 0x4e0068003005a) (w 0x5ac23d85471341 0x7e0068003138a 0x1a423b80110225 0x460068003138a)) (q (w 0xf34141829f1ae5 0x24e2019c4d30c92 0xbe475d4035819a 0x5b44d040378d1a) (w 0x1a4519851f0776 0xe1408981f70146 0x176c0168e530b12 0x4e001800d0026))) (q (q (w 0xb63c280350251 0x1a3401482e101e1 0xd60068cd70002 0xee2c48013140e) (w 0x335c0908a630ded 0xd2c1708118807b 0x1a8c01e8a390492 0x4009803b1722)) (q (w 0xf40124013801a 0x1624006800108fe 0xc401640138026 0x4a012c00d0002) (w 0xa401340138b06 0x340008cd7004f 0x249c0e14029940e 0x70c08340198032)))) (q (q (q (w 0x4c0de866119ae 0x160c014402d801a 0x340098019005a 0x163c01280108027) (w 0x4600980010e6e 0x3466b8a631ccd 0x24bc0aa807c804b 0x335c04681068053)) (q (w 0x1032016c00d0002 0x28e435d8dfd07d2 0x460008011005a 0xa2016c03d0019) (w 0x3466b80311da6 0x25040e5813e8053 0x335c0168029006a 0x1cdc008800d0006))) (q (q (w 0x3243df40358026 0xc4d98a6d006e 0x110432580950492 0x53408c8e090002) (w 0x1104124896105c2 0x4600080350022 0x335c01681c30049 0x281c00680110032)) (q (w 0x4600680110032 0x7e001801f00d1 0x335c0de8015020d 0x40138029001a) (w 0x442c2800d19ae 0x966fe800e802b 0x7e0018151003d 0x184c077802106f5))))) (q (q (q (q (w 0x273c22980bd0046 0x34068812508ee 0xc0638001002a 0x440098737003e) (w 0x183c22b8b268043 0xc408d8a7b0b6e 0x148417c8e2c8047 0x28b403585c50c46)) (q (w 0x25f404080230bba 0x34007843d052e 0x33b400180c70002 0x4439b801f0042) (w 0x6e200fc0150026 0x152430980e90712 0x29c0cd80090572 0x26c097813105c2))) (q (q (w 0x31c00f80530232 0x54008800d0006 0x2600987370002 0x5742bc85b704c9) (w 0x1f1c00e81a10c62 0x1ab46ff82e1002e 0xc06888311b7e 0x1cdc0008015001a)) (q (w 0x6f400880130012 0xc3c0918772802f 0x11044b080710682 0x46df86ad1bfe) (w 0xbc21c87ea803b 0x13c7398bd903c2 0x24bc01c8033000a 0x104118801b008e)))) (q (q (q (w 0x3b4037806301e6 0x37fc170801d0376 0x10f46df86e30d5a 0x6f400b806d03ce) (w 0x400a80110006 0x92002c0130012 0x34092800f082e 0x5400480050002)) (q (w 0xb8408c84de801f 0x1bbc007806d1bfe 0x146df8b910d5a 0x161400a80010012) (w 0x8c412b40058022 0x4c405f805700fa 0x14c0bd812f0136 0x154433084bf0032))) (q (q (w 0x40098015000a 0x6544094001801a 0x62c1d3804111ea 0xc0008083019e) (w 0xe0038001801a 0x2002c32d0001 0x2c00040078652 0x2e19580008013)) (q (w 0x2006c7cd0001 0x2477f400f90be 0x10041de40118006 0x359c1a987eb023a) (w 0x215c2c1802b10ca 0xf4c1eb86e701be 0xe3c21f83dd1406 0x44434817510b6)))))) (q (q (w 0x24006800f10a6 0x2c00280010006 0x5fc2c18864801b 0x5d442d838f001a) (w 0x14008886910a6 0x328a006c00b0002 0x4c407980531ace 0x5d442d800d00ea)) (q (w 0x214c434843f0dce 0x1400080030012 0x1c52b80058016 0x161443640078016) (w 0x140038a0307d2 0x30002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h40 h48 h55 h59 h61 h73 h79 h80 h95 h96 h111 h112 h117 h119 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577436 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4020,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1132,Z2088,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z329,Z4107,Z329,Z329⟩,(R (R Z1366 u31 31) u59 59),(R Z2272 u112 112),Z3538⟩,⟨(R u79 Z647 79),Z1534,Z2541,Z3787⟩,⟨Z938,(R u98 Z1840 98),(R Z2804 u117 117),Z3924⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4038,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1199 32),(R u34 Z2134 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4125,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,Z1403,(R (R Z2323 u111 111) u125 125),Z3613⟩,⟨(R Z719 u80 80),(R u34 (R u1 Z1663 1) 34),Z2623,Z3830⟩,⟨(R u18 Z972 18),(R Z1903 u117 117),(R u119 Z2892 119),Z3943⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4057,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1254,(R Z2195 u59 59),Z3324⟩,⟨⟨Z515,Z4149,Z515,Z515⟩,Z1447,(R u48 Z2345 48),Z3661⟩,⟨(R u32 Z794 32),(R u98 Z1740 98),Z2678,Z3880⟩,⟨Z1032,(R Z1955 u104 104),(R Z2962 u123 123),Z3981⟩⟩,⟨⟨⟨Z275,Z4090,Z275,Z275⟩,(R u18 Z1302 18),Z2233,Z3445⟩,⟨⟨(R Z562 u73 73),Z4165,(R Z562 u73 73),(R Z562 u73 73)⟩,Z1500,(R u63 (R u48 Z2390 48) 63),Z3733⟩,⟨(R u82 Z903 82),Z1789,Z2753,Z3906⟩,⟨(R u18 Z1083 18),(R u48 (R u40 Z2025 40) 48),Z2997,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4024,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1154 u31 31) u55 55),Z2096,Z3117⟩,⟨⟨Z333,Z4111,Z333,Z333⟩,Z1381,Z2281,Z3559⟩,⟨Z654,Z1546,(R u34 (R u18 Z2561 18) 34),Z3800⟩,⟨Z949,Z1854,(R u127 (R u119 Z2849 119) 127),Z3929⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4043,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1214,(R u98 Z2152 98),Z3222⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4129,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,(R u32 Z1411 32),(R Z2327 u125 125),Z3617⟩,⟨(R u79 Z761 79),(R u98 (R u65 Z1689 65) 98),(R Z2644 u123 123),Z3847⟩,⟨(R u18 Z985 18),(R u34 Z1910 34),Z2921,Z3948⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4061,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1262,Z2211,Z3333⟩,⟨⟨(R Z533 u15 15),(R Z4153 u117 117),(R Z533 u15 15),(R Z533 u15 15)⟩,(R (R Z1469 u31 31) u61 61),Z2363,Z3684⟩,⟨Z830,Z1751,Z2691,Z3884⟩,⟨Z1043,Z1971,Z2968,Z3985⟩⟩,⟨⟨⟨Z288,(R Z4094 u117 117),Z288,Z288⟩,(R u82 Z1316 82),(R u48 Z2241 48),Z3488⟩,⟨Z600,(R u32 Z1504 32),(R u48 (R u40 Z2446 40) 48),Z3741⟩,⟨(R u82 Z910 82),Z1795,Z2761,Z3911⟩,⟨(R u18 Z1094 18),(R u48 (R u40 Z2031 40) 48),Z3013,(R Z4007 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4029 u117 117),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u119 Z1171 119),(R Z2115 u73 73),(R Z3121 u123 123)⟩,⟨⟨(R u79 Z341 79),Z4116,(R u79 Z341 79),(R u79 Z341 79)⟩,(R Z1391 u123 123),(R Z2297 u61 61),Z3574⟩,⟨Z664,(R u32 Z1618 32),(R u98 (R u82 Z2587 82) 98),Z3808⟩,⟨Z960,Z1867,Z2859,Z3934⟩⟩,⟨⟨⟨Z172,Z4047,Z172,Z172⟩,Z1235,(R u98 Z2161 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4141,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1428,(R u48 Z2331 48),Z3632⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),Z2654,Z3858⟩,⟨(R u82 Z1008 82),(R u40 (R u34 Z1918 34) 40),(R (R Z2934 u59 59) u61 61),Z3953⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4079,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1282 u73 73),(R Z2220 u123 123),Z3341⟩,⟨⟨(R u79 Z545 79),Z4157,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1478,Z2375,Z3703⟩,⟨(R u18 (R u1 Z840 1) 18),Z1764,Z2699,Z3896⟩,⟨Z1057,(R (R Z2006 u104 104) u111 111),Z2977,Z3992⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4098,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1325 82),Z2253,Z3495⟩,⟨(R Z616 u80 80),(R u32 Z1512 32),(R (R u48 Z2458 48) u64 64),Z3759⟩,⟨Z917,(R u34 Z1802 34),Z2768,Z3915⟩,⟨(R u82 Z1109 82),Z2067,Z3071,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4033,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1187 32),(R u34 Z2122 34),Z3194⟩,⟨⟨(R u79 Z346 79),Z4120,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u32 Z1395 32),Z2307,Z3591⟩,⟨Z695,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2616 u55 55) u59 59),Z3817⟩,⟨Z966,Z1880,(R u40 Z2878 40),Z3938⟩⟩,⟨⟨⟨Z185,Z4052,Z185,Z185⟩,Z1245,Z2174,Z3317⟩,⟨⟨Z498,Z4145,Z498,Z498⟩,Z1440,(R u48 Z2341 48),Z3639⟩,⟨(R u48 Z790 48),(R u98 Z1735 98),Z2665,Z3868⟩,⟨Z1021,(R u98 Z1938 98),Z2958,Z3957⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4083,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1290 18),(R u48 Z2224 48),Z3422⟩,⟨⟨(R u79 Z555 79),(R Z4161 u117 117),(R u79 Z555 79),(R u79 Z555 79)⟩,(R (R Z1496 u95 95) u125 125),(R Z2379 u112 112),Z3719⟩,⟨(R u82 (R u65 Z866 65) 82),Z1769,(R (R Z2721 u55 55) u61 61),Z3901⟩,⟨(R Z1075 u117 117),(R u40 Z2017 40),Z2991,Z3996⟩⟩,⟨⟨⟨Z316,Z4102,Z316,Z316⟩,Z1343,Z2265,Z3517⟩,⟨Z638,(R u32 Z1516 32),Z2512,Z3764⟩,⟨Z934,(R u98 Z1827 98),Z2793,Z3920⟩,⟨(R u82 Z1121 82),Z2077,Z3091,Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4021,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1141,Z2089,Z3111⟩,⟨⟨Z330,Z4108,Z330,Z330⟩,(R (R Z1367 u31 31) u59 59),(R Z2274 u112 112),Z3540⟩,⟨(R u79 Z648 79),Z1535,(R u34 (R u18 Z2551 18) 34),Z3789⟩,⟨Z940,(R u98 Z1841 98),(R u127 (R u119 Z2837 119) 127),Z3926⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4039,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u32 Z1200 32),(R u98 Z2145 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R Z402 u104 104),Z4126,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1404,(R Z2324 u111 111),Z3614⟩,⟨(R Z720 u80 80),(R u34 (R u1 Z1666 1) 34),(R u119 Z2626 119),Z3835⟩,⟨(R u18 Z974 18),(R Z1904 u117 117),(R (R Z2911 u104 104) u128 128),Z3944⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4058,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1256,(R Z2196 u59 59),Z3325⟩,⟨⟨Z522,Z4150,Z522,Z522⟩,Z1452,Z2354,Z3665⟩,⟨(R u48 Z795 48),(R u98 Z1742 98),Z2681,Z3881⟩,⟨Z1037,Z1958,(R (R Z2964 u123 123) u125 125),Z3982⟩⟩,⟨⟨⟨Z276,Z4091,Z276,Z276⟩,(R u18 Z1303 18),(R u48 Z2235 48),Z3447⟩,⟨⟨Z565,Z4166,Z565,Z565⟩,(R u32 Z1501 32),(R u63 Z2394 63),Z3735⟩,⟨(R u82 Z906 82),Z1790,Z2755,Z3907⟩,⟨(R u18 Z1087 18),(R u48 (R u40 Z2026 40) 48),Z2998,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4026,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1155 u31 31) u55 55),Z2102,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u79 Z334 79),Z4112,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1388 u95 95),Z2283,Z3560⟩,⟨(R u79 Z658 79),(R Z1547 u96 96),(R u98 (R u82 Z2577 82) 98),Z3801⟩,⟨Z951,Z1855,(R u127 (R u119 Z2850 119) 127),Z3930⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4044,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1224,(R u98 Z2154 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4130,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1412 32),(R (R Z2328 u111 111) u125 125),Z3618⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u98 (R u65 Z1692 65) 98),Z2647,Z3848⟩,⟨(R u82 Z998 82),(R u34 Z1911 34),Z2922,Z3949⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4062,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1265,(R (R Z2217 u111 111) u123 123),Z3335⟩,⟨⟨(R Z534 u15 15),Z4154,(R Z534 u15 15),(R Z534 u15 15)⟩,(R (R Z1470 u31 31) u61 61),Z2364,Z3686⟩,⟨(R u18 (R u1 Z833 1) 18),Z1752,Z2693,Z3885⟩,⟨Z1046,(R Z1984 u55 55),Z2969,Z3986⟩⟩,⟨⟨⟨Z289,Z4095,Z289,Z289⟩,(R u82 Z1319 82),(R u48 Z2242 48),Z3489⟩,⟨(R Z613 u80 80),Z1507,(R u48 Z2448 48),Z3745⟩,⟨(R u82 Z912 82),Z1796,Z2762,Z3912⟩,⟨(R u82 Z1103 82),(R u40 Z2034 40),Z3015,(R Z4008 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4030,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1176 u95 95),(R Z2116 u73 73),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z342,Z4117,Z342,Z342⟩,(R (R Z1392 u95 95) u123 123),(R Z2299 u61 61),Z3575⟩,⟨(R Z669 u73 73),(R u32 Z1620 32),Z2594,Z3810⟩,⟨Z961,Z1868,(R u40 Z2871 40),(R Z3935 u117 117)⟩⟩,⟨⟨⟨Z173,Z4048,Z173,Z173⟩,Z1236,(R u98 Z2163 98),(R Z3228 u125 125)⟩,⟨⟨(R u1 Z424 1),Z4142,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1429,(R u48 Z2332 48),Z3633⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 Z1730 98),Z2655,Z3860⟩,⟨(R u82 Z1010 82),(R u34 Z1922 34),(R (R Z2935 u59 59) u61 61),Z3954⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4080,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1285 u73 73),(R (R Z2221 u111 111) u123 123),Z3382⟩,⟨⟨Z546,(R Z4158 u117 117),Z546,Z546⟩,Z1479,(R Z2376 u112 112),Z3704⟩,⟨(R u82 (R u65 Z859 65) 82),Z1765,Z2706,Z3898⟩,⟨Z1063,(R u48 (R u40 Z2013 40) 48),Z2978,Z3993⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4099,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1329 82),Z2257,Z3496⟩,⟨Z618,(R u32 Z1513 32),Z2488,Z3760⟩,⟨Z922,(R u40 (R u34 Z1810 34) 40),Z2776,Z3916⟩,⟨(R u82 Z1113 82),Z2070,Z3085,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4034,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1190 32),(R u34 Z2125 34),Z3196⟩,⟨⟨Z349,Z4121,Z349,Z349⟩,(R u32 Z1399 32),Z2309,Z3595⟩,⟨Z702,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2619 u55 55) u59 59),Z3823⟩,⟨Z969,Z1887,(R (R Z2881 u55 55) u64 64),Z3939⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4053,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1247,Z2185,Z3318⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4146,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R Z1441 u96 96),(R u48 Z2342 48),Z3641⟩,⟨(R u32 Z791 32),(R u98 Z1736 98),Z2670,Z3873⟩,⟨Z1023,(R u98 Z1948 98),(R (R Z2959 u123 123) u125 125),Z3958⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4084,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1293 18),(R u48 Z2228 48),Z3428⟩,⟨⟨(R u79 Z556 79),Z4162,(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z1497 u95 95) u125 125),(R Z2381 u112 112),Z3722⟩,⟨(R u18 (R Z900 u2 2) 18),Z1777,(R (R Z2722 u55 55) u61 61),Z3902⟩,⟨Z1076,(R u48 (R u40 Z2019 40) 48),Z2992,Z3997⟩⟩,⟨⟨⟨Z319,Z4103,Z319,Z319⟩,Z1344,Z2269,Z3521⟩,⟨(R Z639 u15 15),Z1525,Z2513,Z3765⟩,⟨Z935,(R u98 Z1828 98),Z2794,Z3921⟩,⟨Z1126,Z2080,(R (R Z3092 u59 59) u64 64),Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4022,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1151 u31 31) u55 55),Z2091,Z3112⟩,⟨⟨(R u79 Z331 79),(R Z4109 u117 117),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1369,(R Z2275 u112 112),Z3543⟩,⟨Z652,Z1536,(R u34 (R u18 Z2557 18) 34),Z3794⟩,⟨Z941,(R Z1850 u104 104),(R u127 (R u119 Z2840 119) 127),Z3927⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4040,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1202 32),(R u98 Z2148 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4127,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,(R u32 Z1406 32),(R (R Z2325 u111 111) u125 125),Z3615⟩,⟨(R Z721 u80 80),(R u34 (R u1 Z1668 1) 34),(R u119 Z2632 119),Z3837⟩,⟨(R u18 Z981 18),Z1905,Z2912,Z3945⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4059,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1259,Z2200,Z3327⟩,⟨⟨Z528,Z4151,Z528,Z528⟩,Z1455,Z2361,Z3668⟩,⟨(R u48 (R u32 Z796 32) 48),(R u98 (R Z1745 u66 66) 98),Z2682,Z3882⟩,⟨Z1038,(R u40 Z1959 40),Z2965,Z3983⟩⟩,⟨⟨⟨Z281,Z4092,Z281,Z281⟩,(R u18 Z1305 18),(R u48 Z2236 48),Z3451⟩,⟨⟨Z588,Z4167,Z588,Z588⟩,(R u32 Z1502 32),(R u63 Z2396 63),Z3738⟩,⟨(R u82 Z907 82),Z1792,Z2756,Z3908⟩,⟨(R u18 Z1088 18),(R u48 (R u40 Z2028 40) 48),Z3003,Z4005⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4027,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,Z1167,(R Z2112 u73 73),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u79 Z335 79),Z4113,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1389 u95 95) u123 123),Z2285,Z3561⟩,⟨(R u79 Z659 79),(R Z1552 u96 96),(R u98 (R u82 Z2583 82) 98),Z3803⟩,⟨Z952,Z1860,(R u127 (R u119 Z2852 119) 127),Z3932⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4045 u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1227,(R u98 Z2157 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4131,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 Z1413 32),Z2329,Z3619⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u98 (R u65 Z1694 65) 98),Z2652,Z3849⟩,⟨(R u82 Z1000 82),(R u40 (R u34 Z1916 34) 40),Z2932,Z3950⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4063,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1268,(R Z2218 u111 111),Z3337⟩,⟨⟨(R u79 Z543 79),Z4155,(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R Z1471 u31 31) u61 61),Z2365,Z3690⟩,⟨(R u18 (R u1 Z836 1) 18),Z1754,Z2696,Z3886⟩,⟨Z1048,(R u119 Z1996 119),Z2971,Z3990⟩⟩,⟨⟨⟨Z293,Z4096,Z293,Z293⟩,(R u82 Z1322 82),Z2247,Z3491⟩,⟨(R Z614 u80 80),Z1509,(R u48 (R u40 Z2450 40) 48),Z3756⟩,⟨(R u82 Z914 82),Z1799,Z2763,(R Z3913 u117 117)⟩,⟨(R u82 Z1107 82),Z2064,Z3016,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4031,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1182,Z2117,(R Z3123 u128 128)⟩,⟨⟨(R u79 Z343 79),Z4118,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1393 u95 95) u123 123),(R Z2300 u61 61),Z3579⟩,⟨Z671,(R u32 Z1623 32),Z2598,Z3813⟩,⟨Z963,Z1872,Z2872,Z3936⟩⟩,⟨⟨⟨Z174,Z4049,Z174,Z174⟩,Z1239,Z2170,(R Z3229 u128 128)⟩,⟨⟨(R u1 Z426 1),(R Z4143 u117 117),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1430,(R u48 Z2333 48),Z3635⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1731 98),Z2656,Z3861⟩,⟨(R u82 Z1011 82),(R u98 Z1936 98),(R (R Z2938 u59 59) u61 61),Z3955⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4081,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1286 u73 73),(R (R Z2222 u111 111) u123 123),Z3384⟩,⟨⟨Z547,(R Z4159 u117 117),Z547,Z547⟩,Z1490,(R Z2377 u112 112),Z3706⟩,⟨(R u82 (R u65 Z862 65) 82),Z1766,Z2707,Z3899⟩,⟨(R Z1072 u117 117),(R u40 Z2014 40),Z2989,Z3994⟩⟩,⟨⟨⟨Z300,Z4100,Z300,Z300⟩,(R u82 Z1332 82),Z2258,Z3498⟩,⟨Z628,(R u32 Z1514 32),Z2499,Z3762⟩,⟨Z924,(R u40 (R u34 Z1811 34) 40),Z2778,Z3917⟩,⟨(R u82 Z1119 82),Z2074,Z3086,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4036,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 Z1191 32),(R u34 Z2131 34),Z3197⟩,⟨⟨(R u40 Z369 40),Z4122,(R u40 Z369 40),(R u40 Z369 40)⟩,(R u32 Z1400 32),Z2311,Z3596⟩,⟨Z707,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2620 u55 55) u59 59),Z3826⟩,⟨Z970,Z1893,(R u119 Z2886 119),Z3941⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4054,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1248,(R Z2191 u59 59),Z3319⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4147,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R Z1442 u96 96),(R u48 Z2343 48),Z3642⟩,⟨(R u48 Z792 48),(R u98 Z1737 98),Z2671,Z3874⟩,⟨Z1025,(R u98 Z1949 98),(R (R Z2960 u123 123) u125 125),Z3959⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4088,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1297 18),(R u48 Z2229 48),Z3432⟩,⟨⟨(R u79 Z557 79),Z4163,(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1498 u125 125),(R u63 (R u48 Z2385 48) 63),Z3724⟩,⟨(R u82 Z901 82),Z1780,(R (R Z2724 u55 55) u61 61),Z3904⟩,⟨(R u18 Z1077 18),(R u48 (R u40 Z2020 40) 48),Z2994,Z3998⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4104,(R Z322 u15 15),(R Z322 u15 15)⟩,(R (R Z1363 u31 31) u59 59),(R Z2270 u112 112),Z3524⟩,⟨(R Z640 u15 15),Z1532,(R Z2537 u117 117),Z3773⟩,⟨Z936,(R u98 Z1829 98),Z2799,Z3922⟩,⟨Z1129,Z2083,(R (R Z3093 u59 59) u64 64),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4023,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1153 u31 31) u55 55),Z2093,Z3113⟩,⟨⟨Z332,Z4110,Z332,Z332⟩,Z1370,Z2276,Z3553⟩,⟨Z653,Z1545,(R u34 (R u18 Z2560 18) 34),Z3799⟩,⟨Z948,Z1852,(R u127 (R u119 Z2841 119) 127),Z3928⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4042,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1211,(R u98 Z2151 98),Z3220⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z4128 u117 117),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,(R u32 Z1407 32),(R (R Z2326 u111 111) u125 125),Z3616⟩,⟨Z722,(R u34 (R u1 Z1669 1) 34),(R u119 Z2633 119),Z3840⟩,⟨(R u18 Z983 18),(R u40 (R u34 Z1906 34) 40),Z2920,Z3947⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4060 u117 117),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1260,Z2205,Z3328⟩,⟨⟨Z532,Z4152,Z532,Z532⟩,Z1464,Z2362,Z3682⟩,⟨(R u48 (R u32 Z797 32) 48),Z1746,Z2690,Z3883⟩,⟨Z1039,(R u40 Z1962 40),Z2966,Z3984⟩⟩,⟨⟨⟨Z287,(R Z4093 u117 117),Z287,Z287⟩,(R u18 Z1306 18),(R u48 Z2240 48),Z3456⟩,⟨Z594,(R u32 Z1503 32),(R u63 Z2399 63),Z3739⟩,⟨(R u82 Z909 82),Z1794,Z2757,Z3910⟩,⟨(R u18 Z1089 18),(R u48 (R u40 Z2029 40) 48),Z3004,Z4006⟩⟩⟩,⟨⟨⟨⟨Z88,Z4028,Z88,Z88⟩,(R u119 Z1168 119),(R Z2114 u73 73),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u79 Z340 79),Z4114,(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R Z1390 u95 95) u123 123),Z2294,Z3572⟩,⟨(R u79 Z660 79),(R u32 Z1617 32),(R u98 (R u82 Z2586 82) 98),Z3806⟩,⟨Z953,Z1866,(R u119 (R Z2855 u117 117) 119),Z3933⟩⟩,⟨⟨⟨Z139,Z4046,Z139,Z139⟩,(R Z1230 u96 96),(R u98 Z2160 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4132,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1424,(R u48 Z2330 48),Z3620⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u98 (R u65 Z1695 65) 98),Z2653,Z3854⟩,⟨(R u82 Z1007 82),(R u40 (R u34 Z1917 34) 40),(R (R Z2933 u59 59) u61 61),Z3951⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4064,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1274,(R (R Z2219 u111 111) u123 123),Z3339⟩,⟨⟨(R u79 Z544 79),Z4156,(R u79 Z544 79),(R u79 Z544 79)⟩,(R (R Z1473 u31 31) u61 61),Z2374,Z3697⟩,⟨(R u18 (R u1 Z838 1) 18),Z1763,Z2697,Z3895⟩,⟨Z1051,(R u119 Z2000 119),Z2972,Z3991⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4097,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1323 82),Z2252,Z3493⟩,⟨Z615,Z1510,(R u48 (R u40 Z2453 40) 48),Z3758⟩,⟨(R u82 (R Z916 u66 66) 82),(R u40 (R u34 Z1800 34) 40),Z2767,Z3914⟩,⟨(R u82 Z1108 82),Z2065,Z3017,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4032,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1184 32),(R u34 Z2119 34),Z3177⟩,⟨⟨(R u79 Z344 79),(R Z4119 u117 117),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1394,(R Z2302 u61 61),Z3589⟩,⟨Z694,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2615 u55 55) u59 59),Z3816⟩,⟨Z964,Z1874,(R u40 Z2875 40),Z3937⟩⟩,⟨⟨⟨Z184,Z4051,Z184,Z184⟩,Z1242,Z2172,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z497,(R Z4144 u117 117),Z497,Z497⟩,Z1436,Z2339,Z3637⟩,⟨(R u32 Z789 32),(R u98 Z1732 98),Z2664,Z3866⟩,⟨(R u82 Z1012 82),(R u98 Z1937 98),Z2948,(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4082,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1288,Z2223,Z3388⟩,⟨⟨Z548,(R Z4160 u117 117),Z548,Z548⟩,(R (R Z1495 u95 95) u125 125),(R Z2378 u112 112),Z3716⟩,⟨(R u82 (R u65 Z864 65) 82),Z1768,Z2719,Z3900⟩,⟨(R Z1074 u117 117),(R u48 (R u40 Z2016 40) 48),Z2990,Z3995⟩⟩,⟨⟨⟨Z310,Z4101,Z310,Z310⟩,Z1341,Z2259,Z3500⟩,⟨Z637,(R u32 Z1515 32),Z2511,Z3763⟩,⟨Z926,(R u34 Z1813 34),Z2779,Z3918⟩,⟨(R u82 Z1120 82),Z2076,Z3087,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4037,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 Z1197 32),(R u34 Z2132 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z400 u80 80),Z4123,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u32 Z1401 32),Z2320,Z3602⟩,⟨(R Z718 u80 80),Z1659,(R u119 Z2621 119),Z3829⟩,⟨(R u18 Z971 18),(R Z1901 u117 117),(R u119 Z2889 119),Z3942⟩⟩,⟨⟨⟨Z194,Z4055,Z194,Z194⟩,Z1251,(R Z2193 u59 59),Z3321⟩,⟨⟨Z512,Z4148,Z512,Z512⟩,(R Z1446 u96 96),(R u48 Z2344 48),Z3644⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z1739 98),Z2673,Z3875⟩,⟨Z1027,(R u98 Z1950 98),(R (R Z2961 u123 123) u125 125),Z3960⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4089,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1299 18),(R u48 Z2230 48),Z3441⟩,⟨⟨Z558,Z4164,Z558,Z558⟩,(R (R Z1499 u95 95) u125 125),(R u63 (R u48 Z2388 48) 63),Z3726⟩,⟨(R u82 Z902 82),Z1781,(R (R Z2726 u55 55) u61 61),Z3905⟩,⟨(R u18 Z1081 18),(R u40 Z2021 40),Z2995,Z4002⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4106,(R u79 Z328 79),(R u79 Z328 79)⟩,(R (R Z1364 u31 31) u59 59),(R Z2271 u112 112),Z3536⟩,⟨(R u79 Z646 79),Z1533,(R Z2539 u117 117),Z3774⟩,⟨Z937,(R u98 Z1839 98),(R Z2802 u117 117),Z3923⟩,⟨Z1130,Z2086,(R (R Z3094 u59 59) u64 64),Z4018⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
