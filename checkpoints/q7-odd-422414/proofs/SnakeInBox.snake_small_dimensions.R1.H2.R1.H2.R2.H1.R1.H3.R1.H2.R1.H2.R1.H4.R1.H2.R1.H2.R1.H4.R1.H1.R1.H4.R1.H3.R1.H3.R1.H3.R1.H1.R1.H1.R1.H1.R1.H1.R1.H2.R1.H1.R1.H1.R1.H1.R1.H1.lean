import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2496832 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 128655343566906) (lf 141838208024582) (lf 141838208024582)) (lf 10994736881380184383498) (lf 936862535504150670) (lf 13872528070710125199448)) (node (lf 43433863536651) (lf 132504104607913) (lf 122060220711062) (lf 3211543)) (node (lf 118209782145171) (lf 35737953443865) (lf 1859683) (lf 3359055)) (node (lf 4362346521) (lf 12027664488512367419398) (lf 62129722712141) (lf 3219847))) (node (node (node (lf 11208302727) (lf 126457662455886) (lf 11208302727) (lf 11208302727)) (lf 4094009387) (lf 7584096337) (lf 14020102025498824769596)) (node (lf 1812127763) (lf 11289668611578937106450) (lf 66526426767385) (lf 3309861)) (node (lf 1946378259) (lf 138001260109995) (lf 127558852591782) (lf 3318163)) (node (lf 1368103) (lf 4899528713) (lf 132507057627309) (lf 100065759117336))) (node (node (node (lf 2885804043) (lf 2031736) (lf 2885804043) (lf 2885804043)) (lf 25841409253391) (lf 118211795902611) (lf 8658067569)) (node (lf 15944596496403) (lf 7852236853) (lf 139103053717661) (lf 3309875)) (node (lf 85837127663781805736280084) (lf 68723570860077) (lf 136904835915977) (lf 3309929)) (node (lf 100617059360903) (lf 129206509461643) (lf 132507057856689) (lf 117658213859356))) (node (node (node (lf 1946263563) (lf 138555109113976) (lf 1946263563) (lf 1946263563)) (lf 35737416622125) (lf 14832803989) (lf 3326211)) (node (lf 3691192343) (lf 12282380454) (lf 14967038159) (lf 3473729)) (node (lf 1288081172622131214) (lf 1581232) (lf 130307900334283) (lf 3359091)) (node (lf 7046897705) (lf 14027432077) (lf 68727597867093) (lf 105565330604086)))) (node (node (node (node (lf 9799024774) (lf 113262583201856) (lf 9799024774) (lf 9799024774)) (lf 102815948431499) (lf 1712209) (lf 16712106216)) (node (lf 5301985295) (lf 1080969475564880040) (lf 48934106603545) (lf 3326235)) (node (lf 963870386017198226) (lf 94300641436780481776877608) (lf 1917155) (lf 3539279)) (node (lf 123705863938201) (lf 127008023060679) (lf 68727060930637) (lf 3441021))) (node (node (node (lf 13355835527) (lf 138552290541646) (lf 13355835527) (lf 13355835527)) (lf 7315365933) (lf 132505178595529) (lf 139105067180253)) (node (lf 5570453523) (lf 102816619585683) (lf 53332555767837) (lf 3309863)) (node (lf 3959644171) (lf 137451504287914) (lf 62129454243913) (lf 3514795)) (node (lf 30239724199943) (lf 5973286921) (lf 1135037413930401964) (lf 117657945423896))) (node (node (node (lf 5033517067) (lf 131956428636256) (lf 5033517067) (lf 5033517067)) (lf 1360113478899384334) (lf 1744981) (lf 8658034785)) (node (lf 99516071190675) (lf 134152566751380) (lf 1135030266232471708) (lf 3473719)) (node (lf 720662262378037388) (lf 68723839311901) (lf 136904835670185) (lf 3457387)) (node (lf 819750800968704134) (lf 6241755211) (lf 132506990739632) (lf 128653330300956))) (node (node (lf 112710479093899) (lf 7583703087) (lf 48934106587159) (lf 3482023)) (node (lf 5838659603) (lf 35737953558581) (lf 106390194929471084095537184) (lf 3178821)) (node (lf 270365) (lf 178126521466952) (lf 130307900137643) (lf 3539315)) (node (lf 15637815465) (lf 8707854109071898132620) (lf 139104933028021) (lf 123157516910646)))) (node (node (node (node (lf 4764803079) (lf 126456722931776) (lf 4764803079) (lf 4764803079)) (lf 129204361715851) (lf 6510223439) (lf 16980599019)) (node (lf 113259295359110) (lf 3691421747) (lf 66526426882121) (lf 3440927)) (node (lf 84628054252200188107210772) (lf 33539064487963) (lf 1612345848116068390) (lf 3359063)) (node (lf 123156108116120) (lf 127008023044231) (lf 13429788193594314162220) (lf 3383707))) (node (node (node (lf 2751668233) (lf 128657222615126) (lf 2751668233) (lf 2751668233)) (lf 11879686285) (lf 1008921229322191048) (lf 139105000128732)) (node (lf 14161191059) (lf 102266796662930) (lf 68725718491165) (lf 3359023)) (node (lf 85772310036618) (lf 1126002723126591642) (lf 66528037642313) (lf 3342691)) (node (lf 10846928735012546469894) (lf 15638077641) (lf 62129722499121) (lf 128653061865496))) (node (node (node (lf 13624254603) (lf 131956831289446) (lf 13624254603) (lf 13624254603)) (lf 97318524477583) (lf 5704933397) (lf 8657838145)) (node (lf 117108525703317) (lf 31339772698647) (lf 6510338135) (lf 3359035)) (node (lf 990878240020267148) (lf 1581121) (lf 1117020816129196200) (lf 3285391)) (node (lf 1384489) (lf 7315529805) (lf 203417436569682) (lf 100067235512366))) (node (node (lf 122891) (lf 62126769446953) (lf 12617996333166656798742) (lf 3211529)) (node (lf 5838921751) (lf 35737953558553) (lf 123710025212065) (lf 3342661)) (node (lf 4362346521) (lf 14228750536) (lf 138004481532075) (lf 3342709)) (node (lf 58827026571307) (lf 12322848423588720590862) (lf 138555110105268) (lf 136351656640566)))) (node (node (node (node (lf 2617434119) (lf 138551351017536) (lf 2617434119) (lf 2617434119)) (lf 1053937981860438154) (lf 7583965261) (lf 2072701)) (node (lf 10035389090458612383756) (lf 32439284424723) (lf 66526426865689) (lf 3178789)) (node (lf 84122707067016) (lf 1414163272303001626) (lf 128108608413863) (lf 3211609)) (node (lf 1417385) (lf 1646665) (lf 139104127639757) (lf 3506559))) (node (node (node (lf 1138699) (lf 1835104) (lf 1138699) (lf 1138699)) (lf 1433647) (lf 5839167571) (lf 25636634718)) (node (lf 12013756563) (lf 3557187605) (lf 123709890928797) (lf 3506479)) (node (lf 1286173) (lf 68723839311931) (lf 13282196226605859799080) (lf 3457383)) (node (lf 96218610196615) (lf 1486230763086635018) (lf 13577380161132188991536) (lf 100066027552796))) (node (node (node (lf 11476885643) (lf 136355146301546) (lf 11476885643) (lf 11476885643)) (lf 96768768688270) (lf 14832804051) (lf 3195139)) (node (lf 954862087519248530) (lf 1396146674501730326) (lf 778327) (lf 3350935)) (node (lf 1812127759) (lf 11806492703664571351088) (lf 1630362445917470794) (lf 3457393)) (node (lf 7046766631) (lf 14832738507) (lf 2007157) (lf 131953073193006))) (node (node (lf 647183) (lf 106114751783081) (lf 122060220809414) (lf 3457297)) (node (lf 118207768879251) (lf 66524279136281) (lf 123709958095008) (lf 3162443)) (node (lf 6510092321) (lf 56630687899719) (lf 1126029664986939562) (lf 3449251)) (node (lf 58827026554891) (lf 114912858267791) (lf 66528306077785) (lf 117660227125306))))) (node (node (node (node (node (lf 1138823) (lf 131953878499386) (lf 1138823) (lf 1138823)) (lf 102816082665643) (lf 999913480378728590) (lf 13872528070710125199416)) (node (lf 3154239495) (lf 864788446912544936) (lf 999917328870719638) (lf 3424537)) (node (lf 118209782145159) (lf 66524816023593) (lf 7181492323) (lf 3440975)) (node (lf 6509830169) (lf 12027736546106405347334) (lf 62129722712109) (lf 3375485))) (node (node (node (lf 13355786375) (lf 128656685744206) (lf 13355786375) (lf 13355786375)) (lf 3020251149) (lf 123709085573325) (lf 14020102025498287898684)) (node (lf 3422740499) (lf 102816619602099) (lf 103972048106303450790821912) (lf 3326245)) (node (lf 1946378251) (lf 138001260109979) (lf 127008761233574) (lf 3375457)) (node (lf 30239724216359) (lf 5973352521) (lf 139104127393965) (lf 102264782405656))) (node (node (node (lf 5033287691) (lf 2064508) (lf 5033287691) (lf 5033287691)) (lf 11142049619144025096206) (lf 14363033811) (lf 8658067553)) (node (lf 29139004497941) (lf 12148170901) (lf 139103053652125) (lf 3326259)) (node (lf 88521223397525) (lf 68723570860061) (lf 136904835915945) (lf 3342697)) (node (lf 127005875364007) (lf 113263389532298) (lf 132507057660081) (lf 1277980))) (node (node (lf 3020136461) (lf 35737416622121) (lf 16443416725) (lf 3350935)) (node (lf 5838675991) (lf 12282380438) (lf 123160269340878) (lf 3506497)) (node (lf 1288081172219478030) (lf 1581216) (lf 130307900334251) (lf 3391859)) (node (lf 11879653543) (lf 15906611405) (lf 68727597867061) (lf 113261912113206)))) (node (node (node (node (lf 1105927) (lf 117660629778496) (lf 1105927) (lf 1105927)) (lf 129205167038635) (lf 53331750412365) (lf 16712106216)) (node (lf 113811198697611) (lf 1080969475564863656) (lf 53332287348809) (lf 3391773)) (node (lf 963870386017198214) (lf 94300641405253634983526424) (lf 1892455) (lf 3162451)) (node (lf 123708011454621) (lf 127008023109831) (lf 68727060930605) (lf 3473789))) (node (node (node (lf 11208417415) (lf 1753174) (lf 11208417415) (lf 11208417415)) (lf 11879686315) (lf 132506252353743) (lf 139104664527069)) (node (lf 82814444134824463330082835) (lf 102266796671155) (lf 68725987057741) (lf 3162411)) (node (lf 10404224881745549475850) (lf 137451504287898) (lf 62129454243881) (lf 3539297)) (node (lf 56628540203047) (lf 14027399367) (lf 1135039063399170220) (lf 1245208))) (node (node (node (lf 9597722763) (lf 136354475212896) (lf 9597722763) (lf 9597722763)) (lf 1360112928808026126) (lf 5973385299) (lf 8658034753)) (node (lf 117108257235091) (lf 1499191) (lf 1135030266232406172) (lf 3506487)) (node (lf 8117288054694580748428) (lf 68723570810909) (lf 1117024664621465800) (lf 3178861)) (node (lf 1035923583082487942) (lf 7315497035) (lf 132506990543024) (lf 131951865233436))) (node (node (lf 112711552966797) (lf 4362477613) (lf 48934106488855) (lf 3514795)) (node (lf 47832446984211) (lf 31339772813337) (lf 106390194929471084095471648) (lf 3195205)) (node (lf 4362346525) (lf 1679561) (lf 138004481728715) (lf 3178869)) (node (lf 15637749897) (lf 1695823) (lf 136905641074869) (lf 126456051843126)))) (node (node (node (node (lf 1543626759) (lf 128655746220096) (lf 1543626759) (lf 1543626759)) (lf 129205167022219) (lf 7583965263) (lf 16980598971)) (node (lf 113261375774858) (lf 32439150206995) (lf 66526426882073) (lf 3473695)) (node (lf 84628054252200188107210760) (lf 33539064422427) (lf 1612345298024710182) (lf 3424599)) (node (lf 123158188531868) (lf 963883583378350214) (lf 139104396091627) (lf 3408255))) (node (node (node (lf 4899151881) (lf 131955757547606) (lf 4899151881) (lf 4899151881)) (lf 15906250925) (lf 1080978823360118984) (lf 139105000063196)) (node (lf 10403111059) (lf 1482805) (lf 12839366271999003951132) (lf 3408175)) (node (lf 102265051635858) (lf 35738222026805) (lf 66528037642281) (lf 3359079)) (node (lf 10847144907794660253702) (lf 15638012041) (lf 70926084153393) (lf 131951596797976))) (node (node (node (lf 10403045515) (lf 136354877866086) (lf 10403045515) (lf 10403045515)) (lf 96218744414351) (lf 6241853525) (lf 116061638501487749844697152)) (node (lf 117110136316053) (lf 30239992635415) (lf 6510338127) (lf 3391803)) (node (lf 990879889489035404) (lf 35738222010417) (lf 1117024664621220008) (lf 3375473)) (node (lf 3288670247) (lf 7315628109) (lf 203417436569650) (lf 105564793733166))) (node (node (lf 122887) (lf 7583834161) (lf 12617996332616565440534) (lf 3260681)) (node (lf 47832446984199) (lf 66524816023607) (lf 123710025113761) (lf 3162439)) (node (lf 6509830169) (lf 1630279) (lf 1126029664987136202) (lf 3252619)) (node (lf 58827831877675) (lf 12322848423038629232654) (lf 136355885252788) (lf 138550679928886)))) (node (node (node (node (lf 4764917767) (lf 117661569302606) (lf 4764917767) (lf 4764917767)) (lf 1053944578930204810) (lf 62128917192777) (lf 68726792364093)) (node (lf 10035389090458612383752) (lf 3959873587) (lf 66526963769417) (lf 3195173)) (node (lf 87971199107208) (lf 1414163272302936090) (lf 127008828350631) (lf 3277145)) (node (lf 1482921) (lf 5436416071) (lf 139104127639725) (lf 3539327))) (node (node (node (lf 1812045835) (lf 1884262) (lf 1812045835) (lf 1812045835)) (lf 26941189349415) (lf 5704933395) (lf 2056415)) (node (lf 14161240211) (lf 4094107701) (lf 139103322218701) (lf 3522863)) (node (lf 33537051025421) (lf 33539064504349) (lf 136905372803303) (lf 3539303)) (node (lf 127005338443943) (lf 1486246156249423882) (lf 13577380161132188794928) (lf 102265050841116))) (node (node (node (lf 13624369291) (lf 138554169589866) (lf 13624369291) (lf 13624369291)) (lf 96768768655502) (lf 16443416787) (lf 3227907)) (node (lf 1237015) (lf 1396146124410372118) (lf 778319) (lf 3375425)) (node (lf 1288047087359016974) (lf 11806492703664571351072) (lf 1630362445917470762) (lf 3482023)) (node (lf 3825606697) (lf 15906480331) (lf 8389599349) (lf 136351119769646))) (node (node (lf 5301985295) (lf 132503030849705) (lf 999917328870719638) (lf 3490065)) (node (lf 100615582834823) (lf 35737953542169) (lf 1013431976714698912) (lf 3195211)) (node (lf 2214830105) (lf 56630687948871) (lf 1126029114627145898) (lf 3473785)) (node (lf 58827831861259) (lf 122609573945487) (lf 66528306077753) (lf 1523770))))) (node (node (node (node (node (lf 1204359) (lf 136351925076026) (lf 1204359) (lf 1204359)) (lf 96218878664843) (lf 999913480378695822) (lf 13872528070710125068344)) (node (lf 5301723143) (lf 1080961229026328744) (lf 53332287348821) (lf 3490073)) (node (lf 819738705199775878) (lf 66524816023577) (lf 194620672491619) (lf 3457359)) (node (lf 53330676293657) (lf 118211393167559) (lf 68726792478797) (lf 3391869))) (node (node (node (lf 10134610055) (lf 131955220676686) (lf 10134610055) (lf 10134610055)) (lf 4094042157) (lf 132505178595533) (lf 139105067245805)) (node (lf 5570224147) (lf 100617462112403) (lf 1810525) (lf 3162407)) (node (lf 3959660571) (lf 138001260044443) (lf 1908841) (lf 3440993)) (node (lf 56628003282983) (lf 7047094345) (lf 1135039063399415980) (lf 105563317338136))) (node (node (node (lf 2885902347) (lf 126458870415456) (lf 2885902347) (lf 2885902347)) (lf 1360113478899417126) (lf 14228807826) (lf 8658067521)) (node (lf 10182981059645553156114) (lf 16443154611) (lf 1135030266232471756) (lf 3359031)) (node (lf 121506840682651) (lf 68723839311925) (lf 136905372803273) (lf 3359083)) (node (lf 127005338427527) (lf 128656552321162) (lf 132506789224625) (lf 123155772080156))) (node (node (lf 5167620109) (lf 4362477615) (lf 1761367) (lf 3416479)) (node (lf 47832447000599) (lf 12282282134) (lf 1843297) (lf 3522881)) (node (lf 1318945) (lf 12953452704) (lf 138004616011979) (lf 3424627)) (node (lf 11342766217) (lf 14832738445) (lf 13724936103172250435636) (lf 117659958689846)))) (node (node (node (node (lf 1006706695) (lf 1572928) (lf 1006706695) (lf 1006706695)) (lf 102816082649227) (lf 53331750412361) (lf 2040052)) (node (lf 113811198697607) (lf 1466419) (lf 66526963769431) (lf 3359007)) (node (lf 1253401) (lf 1531963) (lf 1612345848116297798) (lf 3277139)) (node (lf 123708011454617) (lf 118211393151111) (lf 13429734148749316948012) (lf 3539325))) (node (node (node (lf 13355901063) (lf 123159664394326) (lf 13355901063) (lf 13355901063)) (lf 11611234445) (lf 132506252353741) (lf 1139548161054703836)) (node (lf 10134659219) (lf 100067639189650) (lf 53332555702301) (lf 3244331)) (node (lf 102814874558611) (lf 137451504222362) (lf 66527500755017) (lf 3162467)) (node (lf 56628003266567) (lf 15638012103) (lf 1974385) (lf 123155503644696))) (node (node (node (lf 10403029131) (lf 138553498501216) (lf 10403029131) (lf 10403029131)) (lf 97318524510375) (lf 6241820755) (lf 8657969249)) (node (lf 99516339626131) (lf 31339772796967) (lf 1135028616360984732) (lf 3522871)) (node (lf 990879889489084564) (lf 95509714830349899919687724) (lf 1117024664621465768) (lf 3244397)) (node (lf 1035927981128999046) (lf 5167996941) (lf 132506722107568) (lf 136349911810076))) (node (node (lf 112161729912970) (lf 62126769446957) (lf 12617996333166656897094) (lf 3547567)) (node (lf 3691175943) (lf 66524279136309) (lf 106390194929471083827036192) (lf 3227973)) (node (lf 6509830173) (lf 1745097) (lf 138004481728683) (lf 3277173)) (node (lf 1400875) (lf 12322848423588720623686) (lf 139104664330421) (lf 128655075131446)))) (node (node (node (node (lf 2617368583) (lf 131954281152576) (lf 2617368583) (lf 2617368583)) (lf 837765199746654346) (lf 62128917192781) (lf 16846250171)) (node (lf 113261375774854) (lf 3959857203) (lf 66526963769429) (lf 3490079)) (node (lf 88520954929301) (lf 32439015923739) (lf 128108608643271) (lf 3490135)) (node (lf 123158188531864) (lf 1035941177416278150) (lf 132507057873101) (lf 3441023))) (node (node (node (lf 9740205152083657170950) (lf 136353804124246) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15906218125) (lf 1080987069898653896) (lf 139104597410012)) (node (lf 12013723795) (lf 3825639475) (lf 12839492372788570325020) (lf 3440943)) (node (lf 102265051635850) (lf 35738222026797) (lf 13282160193960348811304) (lf 3408231)) (node (lf 10847144912192706764806) (lf 1663051) (lf 62129454063665) (lf 136349643374616))) (node (node (node (lf 11476787339) (lf 138553901154406) (lf 11476787339) (lf 11476787339)) (lf 792729753094504590) (lf 7852466261) (lf 3162371)) (node (lf 117110136348821) (lf 1396146674501828646) (lf 794719) (lf 3522875)) (node (lf 2214813719) (lf 35738222010401) (lf 1925227) (lf 3408241)) (node (lf 3825541159) (lf 6241755149) (lf 203417436438578) (lf 1425454))) (node (node (lf 5301723143) (lf 106114751783085) (lf 118211661586583) (lf 3293449)) (node (lf 84023517546404981246148614) (lf 31339772715033) (lf 123709890896033) (lf 3211591)) (node (lf 532513) (lf 47834058006599) (lf 1126029664987136170) (lf 3375481)) (node (lf 32438747488267) (lf 114912858300615) (lf 138554908508340) (lf 105565599039546)))) (node (node (node (node (lf 4765048839) (lf 1687630) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 6510223433) (lf 14020102025498824900700)) (node (lf 1204243) (lf 3691405331) (lf 53332287234073) (lf 3227941)) (node (lf 87971199090824) (lf 1414162721943142426) (lf 127558852821190) (lf 3244381)) (node (lf 1482925) (lf 5973286983) (lf 139104396091597) (lf 3277185))) (node (node (node (lf 5033271307) (lf 1917034) (lf 5033271307) (lf 5033271307)) (lf 26941189349391) (lf 5839151123) (lf 2048222)) (node (lf 14161436819) (lf 7852204085) (lf 123709890863261) (lf 3162419)) (node (lf 51131384569883) (lf 68723570860085) (lf 132506789404873) (lf 3178857)) (node (lf 100616656707719) (lf 129206509478091) (lf 13577380161131920359472) (lf 105563585773596))) (node (node (node (lf 13624500363) (lf 136355548954736) (lf 13624500363) (lf 13624500363)) (lf 96218677297294) (lf 14295916693) (lf 3260675)) (node (lf 1677910035) (lf 100617327796375) (lf 15101321431) (lf 3408193)) (node (lf 1288081172622163990) (lf 11806492703664571285536) (lf 1630362445917274154) (lf 3506545)) (node (lf 3288670217) (lf 14832771277) (lf 8121131093) (lf 138550143057966))) (node (node (lf 3154239499) (lf 132504104607919) (lf 122060220809366) (lf 3424531)) (node (lf 118207768879239) (lf 66524816023605) (lf 123709957996704) (lf 3293515)) (node (lf 4362346525) (lf 47834057990151) (lf 1941613) (lf 3539321)) (node (lf 10994520702001000833034) (lf 122609439694991) (lf 66528305946681) (lf 123157785346106))))) (node (node (node (node (node (lf 1204363) (lf 138550948364346) (lf 1204363) (lf 1204363)) (lf 129204361732267) (lf 999912930287337614) (lf 13872528070709319761976)) (node (lf 43433863536647) (lf 1080969475564880044) (lf 66526426882133) (lf 3244315)) (node (lf 963853893275631750) (lf 66524279021593) (lf 1884387) (lf 3490127)) (node (lf 106113677893785) (lf 113812943986823) (lf 68726792478765) (lf 3416479))) (node (node (node (lf 11208351879) (lf 136353267253326) (lf 11208351879) (lf 11208351879)) (lf 7315267629) (lf 123709085573321) (lf 139105067245789)) (node (lf 5570256915) (lf 102816485367955) (lf 68725987057749) (lf 3211559)) (node (lf 3959644179) (lf 102816283967642) (lf 66528037642343) (lf 3490145)) (node (lf 56628540153895) (lf 7047159881) (lf 1080994218401956012) (lf 113259898847256))) (node (node (node (lf 5033385995) (lf 128657893703776) (lf 5033385995) (lf 5033385995)) (lf 1360113478899417102) (lf 14363025554) (lf 8658034801)) (node (lf 86321931657363) (lf 16443154581) (lf 1008927826794610844) (lf 3424567)) (node (lf 121506840682645) (lf 68723839311917) (lf 136905372803241) (lf 3391851)) (node (lf 127005875298439) (lf 5436448843) (lf 132506990739664) (lf 126454307012636))) (node (node (lf 9887797121271134789642) (lf 62126769446959) (lf 48934106587207) (lf 3449251)) (node (lf 3691175955) (lf 100617260679318) (lf 53332555800657) (lf 3547567)) (node (lf 2214830105) (lf 12953452704) (lf 138004616011947) (lf 3473779)) (node (lf 15637749927) (lf 15906480269) (lf 139104933028053) (lf 1490998)))) (node (node (node (node (lf 2617319431) (lf 123158187999296) (lf 2617319431) (lf 2617319431)) (lf 129205167055019) (lf 62128917192783) (lf 2040040)) (node (lf 95667109314694) (lf 32439284441139) (lf 53332287348761) (lf 3408159)) (node (lf 48932092846103) (lf 33539064487979) (lf 1612345848116297766) (lf 3342675)) (node (lf 105563922071704) (lf 127007486173319) (lf 13429788191944845393964) (lf 3359103))) (node (node (node (lf 13356032135) (lf 126458199326806) (lf 13356032135) (lf 13356032135)) (lf 15906218155) (lf 132506252353737) (lf 139105000128748)) (node (lf 12013707411) (lf 102266662445202) (lf 68725987057693) (lf 3309867)) (node (lf 102814874558603) (lf 1126002723126591642) (lf 66527500754985) (lf 3309923)) (node (lf 56628540137479) (lf 13490512009) (lf 62129722695729) (lf 126454038577176))) (node (node (node (lf 11476770955) (lf 128658296356966) (lf 11476770955) (lf 11476770955)) (lf 97318524510351) (lf 7852433491) (lf 8657969217)) (node (lf 99516339658901) (lf 31339772796951) (lf 1826911) (lf 3211577)) (node (lf 990879889489084556) (lf 95509714816837451367415836) (lf 1080992019110232232) (lf 3342701)) (node (lf 1035927981531652230) (lf 6241787981) (lf 7852417075) (lf 138548935098396))) (node (node (lf 1171471) (lf 4362477609) (lf 12617996333166656897046) (lf 3383707)) (node (lf 5838659591) (lf 35737953558569) (lf 123710025212113) (lf 3293509)) (node (lf 270361) (lf 1745101) (lf 129207851638955) (lf 3309941)) (node (lf 32438747504683) (lf 12322848423588720623630) (lf 138555110105300) (lf 131953610063926)))) (node (node (node (node (lf 4764852231) (lf 136352327729216) (lf 4764852231) (lf 4764852231)) (lf 1053944579064430763) (lf 6510223437) (lf 138555311341754)) (node (lf 5436219407) (lf 3557187603) (lf 53332287332377) (lf 3522847)) (node (lf 87971199107220) (lf 1414163272303001642) (lf 128108608643239) (lf 3539287)) (node (lf 160532187676712) (lf 1035945575462789254) (lf 132507057873069) (lf 3473791))) (node (node (node (lf 109962438189190) (lf 138552827412566) (lf 109962438189190) (lf 109962438189190)) (lf 1062946280693907596) (lf 1728595) (lf 1056863)) (node (lf 14161207443) (lf 4094074931) (lf 139103322218709) (lf 3457327)) (node (lf 102264984453258) (lf 35738222026781) (lf 13282196222757367775272) (lf 3424615)) (node (lf 100617059377319) (lf 58829174300683) (lf 13577380161132188991568) (lf 138548666662936))) (node (node (node (lf 13624270987) (lf 131957099724906) (lf 13624270987) (lf 13624270987)) (lf 96768768688294) (lf 7852499029) (lf 3187075)) (node (lf 954862087250813074) (lf 1396146674501828630) (lf 6376054863) (lf 3277117)) (node (lf 2214813711) (lf 35737953509409) (lf 59930565173291) (lf 3441009)) (node (lf 2751782921) (lf 14027432139) (lf 203416228479026) (lf 123156980039726))) (node (node (lf 385039) (lf 132503030849709) (lf 122609976533143) (lf 3244301)) (node (lf 100615582834835) (lf 66524279136297) (lf 123709958095056) (lf 3342663)) (node (lf 794657) (lf 56630151028807) (lf 1062978719843958954) (lf 3424633)) (node (lf 58827831894059) (lf 114912858300559) (lf 2039929) (lf 113262180548666)))) (node (node (node (node (lf 10134560903) (lf 123159127523406) (lf 10134560903) (lf 10134560903)) (lf 3288703019) (lf 7583965257) (lf 14020102025498824900668)) (node (lf 1812111379) (lf 3959840787) (lf 66526963769369) (lf 3260709)) (node (lf 1269787) (lf 102816351084699) (lf 127558852821158) (lf 3342685)) (node (lf 12081004712) (lf 7047028807) (lf 139104396091565) (lf 85772107743256))) (node (node (node (lf 1812062219) (lf 1966192) (lf 1812062219) (lf 1812062219)) (lf 26941189316623) (lf 1522263958689046546) (lf 8658067577)) (node (lf 7748434236364146507923) (lf 4094074901) (lf 139103322218653) (lf 3277107)) (node (lf 85835946946058649289785356) (lf 33539064438813) (lf 132506789404841) (lf 3211625)) (node (lf 127005875314855) (lf 113813212455051) (lf 132507057856721) (lf 113260167282716))) (node (node (node (lf 7453250302387237781643) (lf 138554572243056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1450033) (lf 16443482325) (lf 3293443)) (node (lf 1677910023) (lf 100617260679318) (lf 15101321423) (lf 3440961)) (node (lf 1288081172622163982) (lf 11806492703664302850080) (lf 1630361895557480490) (lf 3539313)) (node (lf 7046832169) (lf 15906513101) (lf 8121131061) (lf 102266795671606))) (node (node (lf 5301723147) (lf 132504104607917) (lf 118211594469526) (lf 3178773)) (node (lf 118209782161559) (lf 66524279119897) (lf 123709823778976) (lf 3342667)) (node (lf 53330676293661) (lf 56630151012359) (lf 68727060930667) (lf 3187075)) (node (lf 10994736874783114616842) (lf 999913480378728646) (lf 66527500640313) (lf 126456320278586))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f4a3ebc2690fad 0xfb23e9c26904e6 0x100a431c40f09a6 0x11e2432c4070756) (w 0x1dc123486786e6 0x21ae3c8873290d3 0x1b6c436c7910d19 0x21c63bc86b490df)) (q (w 0x149c42548738e6e 0x127c3d74875908a 0x21e63c886da90ef 0x2174424849f0f65) (w 0x21f602a808e90f7 0x1a42372c66d0dc9 0x211243fc7370ef2 0x1dda43bc85310ee))) (q (q (w 0x220e36f88818ef2 0x1d5a442c35f0c06 0x1ac2443c7770ef2 0x1de439248898f22) (w 0x181427687258eee 0x222e26a84ec8eef 0x149c300488d82f2 0x22464368722911f)) (q (w 0x224e337878f0c71 0x1e3a44ac7910ee9 0x18e439188978f22 0x1b4244dc4ed1133) (w 0x108442846d18f22 0x227e3348738913b 0x225c3ba48a18a26 0x1b12451c639112f)))) (q (q (q (w 0x79c2a94895912a 0x229e0128404914b 0x1e3c454c7910ea5 0x22b633686969157) (w 0x163c34e87730e99 0x19ee394867a915f 0x912458c20f04b9 0x7b419648b38356)) (q (w 0x57c123811f116b 0x19bc34686b1116f 0x1a360e082e48cdf 0x22243a946b181f6) (w 0x22ee08f832c9173 0x18e245ec26706bd 0x19b43cd47998f32 0x1a4a34bc6970c72))) (q (q (w 0x1f2a45fc6b70eb6 0xdcc20248c1866e 0x231619b87c29187 0x36c17148c786b6) (w 0x10840c184ec9193 0x233607e84809197 0x22c0258289046d 0x20e2467c19f00aa)) (q (w 0x7dc12348d189aa 0x23562ff85bc91a7 0x1c8c3a9835f09da 0xe2c41d48d78db6) (w 0x1dfc35e48d99056 0x236e17982d48d7b 0x23761d685190aa1 0x237e01783890395))))) (q (q (q (q (w 0x15e2399c8a90e65 0x9dc2cb825900ae 0x22fc0af48e1840e 0x1b4636886da91c7) (w 0x1bb2472c5930b8d 0x12cc1b4871d0ee6 0x239e0e1851e8967 0x13f2474c5930ae5)) (q (w 0x184c19548eb8856 0x23be394872691db 0x13f2382c75b0e09 0x1ca438348f1885e) (w 0x199e33386c68e0f 0x1b4a479c89109d5 0x23de34788f58f0e 0x203247cc6451099))) (q (q (w 0x2247dc8390ca2 0x23f63fd812d025e 0x1a8c1b486630de1 0x12dc213837091ff) (w 0x240627c84fd0976 0x18e2481c38b07fd 0x137c48047958f2a 0x12ec25b83709203)) (q (w 0x18cc1198364920b 0x242633486b6920f 0x4ce09a80070265 0xdc209ac2d90fc1) (w 0x1e44362490b8846 0x243644186048d8b 0x1b2a487c6c50db5 0x1de438949118cd6)))) (q (q (q (w 0x11c4489c6910e27 0x1c463c88710922b 0x1d7a48bc6670d21 0xb6a48cc5bd0cda) (w 0x246e14d86951222 0x18e435b875b0f2d 0x1aea48fc249123b 0x81412c49218cda)) (q (w 0x24960e182e69247 0x1fc2493c29b05b5 0x24a63f487e5091a 0x1e12495c7110e45) (w 0x19ac34a492d8f0e 0x1b3c3c0869a8cd7 0x9d40cf4695832e 0x1f72498c7dd125f))) (q (q (w 0xda23eec93104f2 0x198c35149318dd2 0x1d8c2ea4663832e 0x14c12e46a38cca) (w 0x24d6309863c9267 0x24ba49bc4dd0c79 0x8ac194492f84f2 0x164194493986c2)) (q (w 0x184c196493b8656 0x24fe4448722927b 0x224a0c4eb0492 0x9f41b04943841a) (w 0x22be4578196928b 0x18f24a3c29b0631 0x1e44380494989be 0x252e21789048e03)))))) (q (q (q (q (q (w 0x24141b8842d09ed 0x183430785e70a8a 0x215429d885e929b 0x25463828692929f) (w 0x18fc425495387e2 0x193442549558c86 0x192440b49578c8e 0x192c4254959901e)) (q (w 0x1fc24acc9590ca2 0x1b1a4adc7e90c92 0x9fc1b246c790e2 0x25760c6836290e3) (w 0x1adc334869302c1 0xffc02b808e8d6f 0x24540b0495f880a 0x258626c882a922b))) (q (q (w 0x9724b1c1c30a41 0xe5c02e89658386 0x259e04584050806 0x25a619c83370f9d) (w 0x18e41ae88790f1d 0x1f1a43cc3490f1f 0x9724b5c7ff066e 0xd2442d496d841a)) (q (w 0x8bc12b496f8f92 0x25c621582770b96 0xc2a4b9c5270a21 0x24cc196430b8d2a) (w 0x211a34ac63b041a 0xb0c06c49338a06 0x2114324885292eb 0x22c106825892ef)))) (q (q (q (w 0x25ee35b824892f3 0x11f24bec4c302a1 0xec42a8497f8882 0xaba4c0c5cb0b92) (w 0x4943e34983858a 0x5824c3c7ff130b 0x192442e49898d2e 0xca24abc9571092)) (q (w 0xaa4171498b8546 0x19a43ac498d81ee 0x26461ef85aa931f 0x264e1b6836f0869) (w 0xd7a4cac7910e89 0x1de43b2499784ca 0x101c1eb83c48ecb 0x22a43a24999880a))) (q (q (w 0x1d863c887608e8b 0x17342e483df0b51 0x22a62ed86208f23 0x20ea4cdc66d0ed1) (w 0x1d4a4cec7e70356 0xa34194499f8ec2 0x1dd430349a183da 0x269636d835a9347)) (q (w 0x1a644d3c77f0ca9 0x7e44d4c1970002 0x127c30249ab83e2 0x26be3c38762935b) (w 0x92a4d8c25f0b95 0x1e1c39a49b383ee 0xbcc40947638ec6 0x195400049b590b2))))) (q (q (q (q (w 0xeac1cb46558cae 0x26de11583608caf 0x10124dcc92d0ea9 0x176c2ea49bb805a) (w 0x101c32b8402937b 0x26fe115821a8caf 0x1b4c4e0c7870d65 0x271614d82d69387)) (q (w 0x271e17882f30f69 0x1f6a4e4c28106c1 0xdc23edc80503ee 0xa6c18e49cb8852) (w 0x19b633686d4939b 0x26b236ac3430f85 0x6ac28949ad85f2 0x1b2633486c8939f))) (q (q (w 0x274602c805b0af5 0x274e02a80570af5 0x15d24eac2f306bd 0x19a437049d78b26) (w 0x1b8622f84c68cd3 0x1d62369c6d31399 0x10842de46698cd2 0x20fc4e6c5270eb3)) (q (w 0x18b62c9862c93b3 0x1d224edc2c50c61 0x78c12c47498eb6 0x277e16285f293bb) (w 0x144c16a86c90e71 0x1ce63c387468d93 0x169a4f0c4290809 0x15f431949e38b86)))) (q (q (q (w 0x279e336831693cb 0x1d1a45cc8b9048d 0x199436947479382 0x1b4e22f86328ccb) (w 0x1432385c77f0e15 0x1dfc37c49c18a4a 0x27a62ed88288df3 0x96a4f5c42b09ed)) (q (w 0x9943ec49ed84be 0x27be11c82670fb3 0x188a3ecc7d30fb1 0xbe440b49f18afe) (w 0x27d61c2848093e7 0x116427b83f50901 0x27de4fa847d06e2 0x1cda4fcc57f0b75))) (q (q (w 0x270c18e47378ef2 0x27ee1c584069387 0x175a4fec3430f79 0xa2a4cdc6cd1336) (w 0x7a42a849ff833a 0xf12500c5c70b96 0x1b1c1224a0380b6 0x281614682e68d8f)) (q (w 0xdc2503c1f70fe9 0x27b42de4a0988b2 0xa240cc828693db 0x20442818812850f) (w 0x282e22c84448513 0x18dc2de87330a21 0x283e108825c941b 0x16ea485c4271215))))))) (q (q (q (q (q (q (w 0x242412348b99172 0x284e21583fe9423 0x1aea50ac6150ae5 0x1d4c2dd46bb9232) (w 0x44d386e89233 0xa644d446e986d2 0x10bc1b849a7851e 0x28660148480942f)) (q (w 0x286e27e83dd09f1 0xa1247fc8ff032d 0x1b1c16d4a1d83d2 0x190c32888188d8f) (w 0x13241b784ca943f 0x132e21084ec8993 0x1d72510c05b080d 0x1dc3e8475d8e52))) (q (q (w 0x288e44884e88fa3 0x289626c80e302b9 0xb8a513c51b0a0d 0x225c3024a29854a) (w 0x28ae2ed88978c72 0x582516c89909d1 0xd6a517c2d7122e 0xd6a518c6450692)) (q (w 0x13da486c64b121a 0xdbc1b68a338866 0x28de1f185a8946b 0x28e629285d90c01) (w 0x284a51dc57f0ab1 0x24ac2764a1389be 0x61c1b1492b88e2 0x28fe29285cc947b)))) (q (q (q (w 0xd7c3038a4184be 0x10b450b4a43860a 0x171c1198a36942f 0x8140cf4a458b9a) (w 0x291e0e281bb0012 0x13b2524c2c50651 0x1e4208815f1122 0x292e092815c9123)) (q (w 0x120a526c1690f3d 0x972241c4e10716 0x9c4af49dd93ba 0x14c2014a4f880a) (w 0x16642b94a5180b6 0x1d743934a53877a 0x14a420d85b68e4f 0x244648887148ebb))) (q (q (w 0x244e237891302c1 0x29560df853f0a3d 0x72a52bc40d09d9 0x1e4c31c4a5983c6) (w 0x29762578a2c94b7 0x1e4a52fc1bd05c9 0x1e1631c87850f0e 0x1bc41b447938c3a)) (q (w 0x29863c1861e8de3 0x24aa531c18d1201 0x1432532c0e5030a 0x1c52399c5b70e66) (w 0x19b43cd47158e52 0x29a631c831d14cf 0x1e6c366c6e70d99 0x11f2373c63905ae))))) (q (q (q (q (w 0x28b2535c479005a 0xa41ff4185830a 0x1b3416d4a6d8806 0x29ac1ca847894df) (w 0xffc536839694e3 0x13841cb840094e7 0x29de451888e94eb 0xb84171802b0395)) (q (w 0x29ee39b850c94f3 0x13da53ec0f102b9 0x18e253fc3e307be 0x149c28648ab9156) (w 0x2a0e05b82e29503 0xda2542c5430c1d 0x26e430e46ed8dda 0xbc1c949b98b6e))) (q (q (w 0x148a543c51d0a3e 0x2294291438f871e 0x14ec30448a58a3a 0x2a2e1b9847e9513) (w 0xda2546c1e70a9d 0x1c9430046ef8dde 0x144c0ec85388e4b 0x299c31c41d98a1a)) (q (w 0x2a3e07882d694cf 0x15d42b9805d0785 0x299e53383189523 0x27aa431c37b10c5) (w 0x149430049eb89be 0x2a561c584789527 0x57a54bc53b0b8d 0xac1704a9980f2)))) (q (q (q (w 0x254c0af4a9b85c6 0x2bc4ba495380f2 0x240e270890292eb 0x13da3ecc3510fb1) (w 0x191c4474a9d89ba 0x2236328888c911f 0x27d2035c06b12f9 0x19244d6497d89ba)) (q (w 0x27d607d8a5e935b 0x132a465c64d1195 0x12e451a44cb8c9a 0x24ae268892a94bf) (w 0x254a448c4db1121 0x191443c495389b6 0x29962478a6490f3 0x246bc64b11ad))) (q (q (w 0x1984000465f8cbe 0x196632c80008cc3 0x232dc65b0001 0x19f405540018cba) (w 0x197634c81968157 0x65a33ec69b032d 0x1a7c0cb46998d3a 0x65e35081968d37)) (q (w 0x18e21b4c6eb06d1 0x1e5c31c469d8f36 0x194e3ce86528c73 0x1a0a345c7870d15) (w 0x1de405546838ef2 0x19e63ad86788157 0x1cb2342c7290d09 0x1dfc379469f8efe)))))) (q (q (q (q (q (w 0x1a963bf86a48d43 0x1bea355c77f0d55 0x1e0432c46eb8f02 0x19f63c0867c8cb3) (w 0x196a1b4c78106d1 0x1dcc34c465b8ee6 0x1bb63b986ec8d33 0x2339c7510ce5)) (q (w 0x1d4434d40018ea2 0x19d639086748d37 0x197a379c7210df9 0x1c84377465f8e42) (w 0x1a2636c86888ddf 0x1982361c6d90d85 0x79c46e46618db2 0x1bee22d89de8db3))) (q (q (w 0x29f237ec3df13c5 0xc4b3472189b2 0x1cb626e847c8e53 0x27da3a8c1771121) (w 0x121c377475b89be 0x15442e644878922 0x1dce2d482330332 0xd4c30147799402)) (q (w 0x24b43ba85b90c3e 0x18e452d8893131e 0x1e0601081ca8eff 0x172a3c3c33706b5) (w 0xe8c47f479787c6 0x14b429788fe8f37 0x224602c82188f3b 0x1b6a46ec1310655)))) (q (q (q (w 0x22ac2dd49679126 0x278e2ce8a0093bf 0xffc4fbc0570789 0x8cc2d44a7d880a) (w 0x198a54fc5c70b9a 0x259c1af4aa1868e 0x2a9636d835c9547 0x277a553c06f02bd)) (q (w 0x40c0044aa98afe 0x78c1704aab8202 0x1e64335815c955b 0x1d41bf83f0955f) (w 0x259e4b3835a80eb 0x180a558c57f0f25 0x36c5574ab385f2 0x2ade12f8360956b))) (q (q (w 0x2255cc0db0901 0xa344644abb804e 0x2afe2ec85d0957b 0x124c071816f1225) (w 0x2b0633087429227 0x14d2561c5931521 0x230a562c67d0e7e 0x2a62461c47100de)) (q (w 0x162447f4ac78d2e 0x140c3994ac98b16 0x2b3608f814c9597 0x18c2567c8ab0b6d) (w 0x14ec5434ad18bce 0x2b5621b847c95a7 0x188456bc5d90c19 0x2b6e19c878e95b3))))) (q (q (q (q (w 0x19a61af86690b79 0x15ca541c0bd1505 0x198437b4add87b2 0x130426183708def) (w 0x130e331874e8983 0x111256fc57f0c39 0x2b862408479016e 0x14722c6c74d0b19)) (q (w 0xb141954ae38a7a 0x2b9e30a863c95cb 0x2ba61d683ab0b8d 0x2bae2e583b10b91) (w 0xfb2576c0ff0901 0x1982577c3cf0792 0xfc41f680430026 0x1bb438e84b495e3))) (q (q (w 0xfb402183ba8e3b 0xf242ac4af387e2 0x198c3a14af587a6 0x2be62ed8ade95ef) (w 0x147a57dc9750231 0x120257ec523075a 0x23cc0ae4aff8722 0x2c0636d835e91e7)) (q (w 0x84c581c12f0659 0x3f407c8008960b 0x17f62fe8620960f 0x2c26195822b1121) (w 0x15ec50a820b0b55 0x2c36105832c9617 0x2b82587c5890b6d 0x2b82588c36d0756)))) (q (q (q (w 0x2b52589c36d0712 0x10dc2ea4ad581b6 0x2a4429e8506962b 0x2c5e308859311ca) (w 0x46c08e80ad01b1 0x2c6e2ec860a9633 0x1ab634c86ad03fd 0x72258ec89909d5)) (q (w 0x2c7e28f851d005e 0x1202590c1c705c9 0x3a423943898712 0x16542b94473887a) (w 0x2c962a283709647 0x183a593c2c50be9 0x15143074b298a76 0x2cb62fa860c9657))) (q (q (w 0xdc2597c59b0c65 0xce41ad4b318b32 0x2cd619c835c9667 0x762354c65f0d51) (w 0x18c23a0c6ef0e82 0x2e41564b378bd2 0x1bfa59cc329065a 0x2bcc03f80850cc2)) (q (w 0x2cee1bd847307e2 0x2cf632e86ab03f9 0x2cfe3ca87650ba1 0x11fa5a0c2a905cd) (w 0x1834172845b0a32 0x2aba5a1c0ff0c1e 0x18445974b45823e 0x2d26308863c968f)))))))) (q (q (q (q (q (q (q (w 0x67a5a5c5470c1d 0x66c2fa4b4d8bd2 0x285c4724b4f8a9e 0x2d4e26e8ae096a3) (w 0x18ba5aac0e102b9 0xe2c28e4b578b3e 0x2d6e1de837096b3 0x18325aec5030a19)) (q (w 0x229c2404b5f8bd6 0x179c30648a7871a 0x151c29d81ca96c3 0x2d962f3837096c7) (w 0x26a2568cad106e1 0x2d41954b67807e 0xb4011811896d3 0x1c9c2dd4b6b872e))) (q (q (w 0x18b6308862c96db 0x2dbe1b6838515c1 0x2c8a5b8c0550805 0x32c05f4b23877a) (w 0x1bd61b486f496e7 0x198a5bac36d098d 0x143a5bbc26d04e2 0x180a0d3c52f034e)) (q (w 0x47c0af4b79859a 0x2df6078816096f7 0x16e25bfc3730a19 0x182c1b0852504be) (w 0x2e0e29285209703 0x171a5c2c3ad07fd 0x10944e54b8787b6 0x240c4fb84049397)))) (q (q (q (w 0xf6c3b949f78716 0x2e1e5c38a9e8ee7 0x28223b9c7731401 0x1afc1504a0987b2) (w 0x2e2e0fd855e9713 0x2a521c7c1c7071d 0xe2c2708481016e 0x2ec0598482971b)) (q (w 0x1c9639284ec8907 0x67a5c7c59d0c65 0x102444d4b918b3e 0x2e560f181c89727) (w 0x169a5cbc3df06e1 0x16d41af4b9986de 0x220436d84ed0c0e 0x1e643ca889311de))) (q (q (w 0x2e7639385bc9737 0x16f25cfc4210996 0x176c4864ba18a4e 0x2e9614682e09747) (w 0x1b0e15086c30de1 0x28ba5d3c5e90c19 0x19b418d4ba981c2 0x1dbe32f876e9757)) (q (w 0x132a5d6c2330c5d 0x16f25d7c42116da 0x225d8c98f0a4a 0x12025d9c02b016e) (w 0x1aac1004bb5871a 0x8341964bb78cba 0x2eee18287f09773 0xcc25dec72b09d5))))) (q (q (q (q (w 0xd243f94bbf841e 0x2f0e0f682589783 0x14ce29885331591 0x19825e2c5db0fe1) (w 0xd6a5e3c1270252 0x19725e4c2fd068a 0xdc25e5c26104c6 0x13dc25ec4bd0972)) (q (w 0xccc17d835a979b 0x9841318196979f 0x224c19b8aa497a3 0x2f4e25b8632954b) (w 0x2e525e0cbc10f71 0x2a4a5cac02704a2 0x83c1964a938bb6 0x170c12c4bd58c2a))) (q (q (w 0x2f6613b825897af 0x9725edc08b080d 0x9725eec9dd039a 0xc143024bdf805e) (w 0x96c4df825c97c3 0x2f8e3098632937f 0x147a48ac0e31229 0xf6c1e14be58376)) (q (w 0x5325f3c57b0aea 0x19443cc4be9825a 0x2fa60668be897d7 0x95a5f6c1e70399) (w 0x2e41944bef8376 0x14242914bf1865a 0x2fd6047840297e7 0x18f253dc52514f5)))) (q (q (q (w 0x6841244bf7899e 0x183c5a7860c97f3 0x267e4cf85b6969f 0x2fe23b1c7630ba1) (w 0xb141564bf99242 0x11e45d9848097f7 0x66413b898097fb 0x3006490824697ff)) (q (w 0x2235dc6bb0491 0x161c30f4c03816a 0x301e11089a8980b 0x1722604c1c305c9) (w 0x1745ee4c0b845e 0x303620284030716 0x147429181e70391 0x303e14d82d48a3b))) (q (q (w 0xd72608c1f7108d 0x1ff2609c33702fa 0x1d1c2ae4c119822 0x30561c585228e8f) (w 0xb8a28ec38b0a39 0xb940e5819b055e 0x6b40d289a8982f 0x306e2678b489833)) (q (w 0x15da60ec5030ba1 0x1bd41c04c1f8a0e 0x308649082448deb 0x1202611c3c10a11) (w 0x9fc1b04c258716 0x30a61d68480984f 0x30ae60b802705c9 0x30b601380290a45)))))) (q (q (q (q (q (w 0x2f82617c2651669 0x6845d24be18926 0x24843368245062e 0x30c60d58844974b) (w 0x10124f0c38713c1 0x2a7e2148a9f075a 0x28fa619c53b0a3d 0xcf418b4a3f8812)) (q (w 0x12e4485428f851e 0x242c27e433d89fa 0x30de2d18632986b 0x281261cc29d1355) (w 0xf641e24a058342 0x30f628c81ca9877 0xe5a61fc5031079 0x8dc0cf4c41875a))) (q (q (w 0x311622f860c9887 0x311e03080631351 0x171a624c5030ba5 0xf6c2bd4c4b8a8a) (w 0xdec1f84c4d8aea 0x314620985bc989f 0x1fa2629c0891311 0x3c42374c319862)) (q (w 0x315e0bb880e98ab 0x31663fb81250f7d 0x316e40181250f95 0x315a62ec5970ae9) (w 0x3c45174c5782ea 0x318632085b698bf 0x2022631c40f07dd 0x279c34e4c6584ce)))) (q (q (q (w 0x2022633c33913cf 0x197c3574c698112 0x95c0298aba98d7 0xab41934abb84b2) (w 0xcb45f88aba98db 0x17ca638c20318df 0x18cc639c62f08be 0xe4e57e839298eb)) (q (w 0x202e408837b1015 0x166c3088c73165d 0x31ce1b98522965f 0x2ffa369c6d30be5) (w 0x166c2ba4c778b3e 0x31ee308820718f3 0x111263ec2030659 0x31fe240839506da))) (q (q (w 0x20922f8c6d30be1 0x1eaa369c4110842 0x1732640c841093e 0x10c42e54c83942e) (w 0x2f4157443186de 0x321e284851e990b 0x2f9a644c1c105cd 0x11041b84c8b8c2a)) (q (w 0x1f0c2578842991b 0x13e450d84cc991f 0x324e30a82189923 0x31b619380b518d9) (w 0x97264ac5030fd5 0x169a64bc63d064a 0xa9c1934c9987c6 0x93c13a8279033e))))) (q (q (q (q (w 0xf961f2806c9937 0x15ea645c20f1915 0x323c41c4c9d841e 0x326664c8630993f) (w 0x83c3c84ca18c5e 0x29ac0824ca384ae 0x71412d4ca588fa 0x18546434ca7985a)) (q (w 0x94015825a990f 0xb84655cc031953 0x24142634cad85ca 0x32be22f84c107ba) (w 0x183a658c20718b9 0x18342fa836d151a 0xaec1e7879a9967 0x18742db822503b6))) (q (q (w 0x1e6e32085b90c3e 0xcaa33ac675032d 0x18ec1628a4900b2 0x8bc1198256996b) (w 0x32e620784ea996f 0x32ee12d80550435 0x99c65ec5270b71 0xea40088034997f)) (q (w 0x104404d84ed07e2 0x33062c986328753 0x32be3178caf0c65 0x612661c53b0b91) (w 0x61627288d10ca2 0x18ba662ca1709ed 0x116c4854cc78b26 0x332e26e8a709993)))) (q (q (q (w 0xe523b1c7630a19 0x33362228ae1000a 0x2b3e320857f159d 0x147a667c1f70ab5) (w 0x15041b84cd18a86 0x335653a840299a7 0x29cc1cb83d914f9 0x19244304cd78c76)) (q (w 0x203a4aac955109a 0x18e247cca1f11f2 0x1e8a450c5031142 0x154a50fc8050926) (w 0x124c3d64cd98762 0x123c4254cdb891a 0x1ea266eccdb0f6a 0x321266fc82d093e))) (q (q (w 0x171412c4c85858a 0x10ca670c3b10a9e 0x20d2671c36d06de 0xb82672ccdd19be) (w 0xeb45384ce7858a 0x15142184ce988f2 0x9d41b044318bea 0x33b602a825699d7)) (q (w 0xaba677c45b0889 0x33c617282e1016a 0x3032679c5a70c69 0x33b412d4c0d8116) (w 0x33d61f3806c99db 0x5340a98633009a 0x7a40f3825a99ef 0x3104670840499f3))))))) (q (q (q (q (q (q (w 0x2a7e1b58a9e99c3 0x33ee1b583c510c9 0x277a67ec5470f21 0x2d524efc64f04e6) (w 0xeb43074b5582ce 0xdec41d4cff88f2 0x183c6724d0188e2 0xcb41068c029a07)) (q (w 0xebc01b4d058656 0x341e240811b005e 0x67a4f2c9e50b75 0xdc2684c28104fe) (w 0x149c3f54d0b8bd6 0x7e00f80369a1b 0x1e82687c0890fc5 0x17b41b84d1181c6))) (q (q (w 0x1bf611986fc9a27 0x2c3268ac0bb1415 0x184c59b4d178c2a 0x27ee27089fa966f) (w 0x2a5266dccdb19bd 0x18545824a9589c2 0x2cd63228b34960b 0x2ed24fcc64113f1)) (q (w 0x18fc4544cdf89c2 0x27c632089f09153 0x2f6262ac4d918a9 0x18446604d19840e) (w 0x32260818c889a37 0x229a54cc4db1531 0x13845b748a789c2 0x11ce26c847296df)))) (q (q (q (w 0x2df25e4c63f1791 0x13545f54b7d89b2 0x347631d848097d7 0x2cba65cc64d1971) (w 0x191c65f4b2f833a 0x29962688a64997f 0x30324fbc4e113ed 0x18545854c0d8006)) (q (w 0x30962708c249617 0x29da67ec19919f9 0x18fc5154a778c8e 0x26e632089b89457) (w 0x2eba489c4d91225 0x136448a4baf8c9a 0x1c96324872489b3 0x290a3bfc63f0efd))) (q (q (w 0x136c59d49158c96 0xea626983a89487 0x24e04980030129 0x25608480050215) (w 0x318a084c64d0eb9 0x134c65c410b89a6 0x29963288a648ebb 0x303257cc64715f1)) (q (w 0x19146174b3b89c2 0x2c5e1b58b16981b 0x319a56dc64515b5 0x27746704c2f8c8a) (w 0x319e11785a698c7 0x143a65cccf9033d 0x160447f4ce18a06 0x348620888289a3f))))) (q (q (q (q (w 0x174691c22f0435 0x33b46914d258ad2 0xdac2d44d2384ae 0x34a61bd85109a4f) (w 0x962695c1a104b5 0x14943c84d2d8ae2 0xabc00281ca9a5f 0x20a41bd88549a63)) (q (w 0x70c0db89809a67 0x349e69385509a6b 0x154a5aec89f16b9 0x258a57ec51f15fa) (w 0x218269bc52506e6 0x28ca69cc8550a4e 0x28ce1b6836f08b2 0x338269dc1bf19e1))) (q (q (w 0x17410a4d3d8342 0x6c269fc5750ae6 0x2bdc29b4d418d4e 0x2bde0f18cf08a6f) (w 0x226a1c6170c79 0x104c40f4d458382 0x26ee04689ba9a8f 0xb8a6a4cc0305c1)) (q (w 0xd8a6a5c60b058a 0xd0c4544d4d82ca 0x15d462685aa9a9f 0x213c2938858989b) (w 0xe4e1c985229aa3 0x354e00183c10cad 0x20da6aac57f175d 0x116c23e4d578bb6)))) (q (q (q (w 0x356e00281309ab3 0x6426aec0b30261 0x324c1954d5f828a 0x1c0598c93864e) (w 0x262c448832a9ac3 0x164c5f14d63833a 0x359e07f82e29acb 0x18ca63ac61318e9)) (q (w 0x17c45ab4d698b3e 0x8bc1944b578b3e 0x35b620f8ac89ad7 0x17d26b7c2a3033d) (w 0x176c42f4d7188b6 0x35d65198ae09ae7 0x262e4c5824d06c1 0x1b5a6bbc2211679))) (q (q (w 0x9e41b04d798d36 0xcb402d81309af7 0x117c5a74d7d97e2 0x153c1d88b849aff) (w 0x36062938602970b 0x360e30a820f18dd 0x19826c2c02f0809 0x1bc2091c1230242)) (q (w 0xa8c1934d878912 0x362e01682e49b13 0x6f46c6cd6f05c5 0x1c9c4fc4d8f8056) (w 0x36465bb86f08e4f 0x18ba6c9c0b3064d 0x18542ba4d958c26 0x17c62f88d949b2f)))))) (q (q (q (q (q (w 0x1bee37d8d150c61 0x36526ccc41313f1 0x17ca64cc6131932 0x326430985f11732) (w 0x9c01282e49733 0x366e1d8860e9933 0x17d26cec3870801 0x70412e4d9f8546)) (q (w 0x36260978d889b43 0xc9c6d1c0b305c5 0x8cc2f84da58552 0x8cc2ba45f19732) (w 0x19f46a04da7989a 0xb8467c8d6e9b53 0x1e426d5c1c11932 0x4041714d279a4e))) (q (q (w 0x36be0e182e09b5b 0xb8c17281bf1add 0x18fc3c288a89b63 0x36d613c8bee9b67) (w 0x12443004db7841e 0x124631f8ac90a66 0xb92299c18d06cd 0x80c5f84db9836e)) (q (w 0x36f6270881c9b77 0x36fe41081ab0fc5 0x1f0a6e0c2a505c1 0x37160af8dc3824a) (w 0x1d1e0fb874711a5 0x275a688c0f11a21 0x184c19449d78c22 0x37265a6860c9b8f)))) (q (q (q (w 0x372e1b0827f1392 0x20ea6e6c92111a5 0x14ec58f4dcf8a06 0x3c407087a89ba3) (w 0x1f7c0fb87ec9ba7 0x375e3248b1c9bab 0x9626ecc6491135 0x376e00180270436)) (q (w 0x1fe26eec4db07e1 0x1f926efc7a301c6 0x1f966e987a101c6 0x143a49fc93f048d) (w 0x1cdc2e98c0f0bf6 0x1acc35a89af0cce 0xa6c28181ab048a 0x1f9c420883b03ee))) (q (q (w 0x25ea35ac83d0ff6 0x1ffc07080770356 0x1ad43ea4dd38f46 0x184c6e58b1f1bc3) (w 0xa0412f86110a12 0x29e26f1c36104fa 0x207418e8b59051a 0x1f0c4b084db024a)) (q (w 0xd8c0b2818b1b8a 0x1acc35c88f50cd6 0x1fec0fb807711a6 0x142430987d5107a) (w 0x9f4140825f0c22 0x378e6f1883906c2 0x214a610cc210d39 0x1a726f2c7f10356))))) (q (q (q (q (w 0x210432480771b9a 0x1394468883d0ff6 0x379e05385d69b9b 0x378c6e6cdcd0fa9) (w 0x184c1b0825f04fa 0x18e26f1cdcb0c22 0x2241f94de98c82 0x3c416c4deb86f6)) (q (w 0x2d560928b549bdb 0xd7263cc20b18f1 0xa6416d4def84ce 0x75415e81969be3) (w 0x37d607e80089be7 0x1eb26fbc08912f5 0x1f432f4df982e2 0x1540258c429bf7))) (q (q (w 0x27bc3e988149887 0x1fb40d5884e9bfb 0x2a8a6ffc24911a6 0x2d423e4aa385e6) (w 0x19042098aa89c03 0x6e60dc825a9c07 0x1bba451c8a30c05 0x176c30f4e05894e)) (q (w 0x2a861a28aa09c0f 0x2c3a704c5db14ed 0x129c3784b0f882a 0x126c52b4e0b8956) (w 0x38162558e0494af 0x38360e380fb05c9 0x1bc2703c57f1c0d 0x540da45318a62)))) (q (q (q (w 0x2bf2707c245048e 0x67a708c51f19f2 0x1a947074e13836e 0x84412c4e0f8cba) (w 0x37046784e1593a6 0x38663a4855a9c2f 0xe4a70dc08b04b1 0x34dc1f84e1d985a)) (q (w 0x125424d8ac89a6f 0x388604580089c3f 0x28b2711c1c104b5 0x269444987830bfa) (w 0x4a432a45fd9126 0x33460dd8cd0934b 0x26222c6c6990b19 0x8bc3c8469981b6))) (q (q (w 0x2eac34e4e259986 0x389e13b819e9757 0x5e44b34e2984f6 0xef42bc496789aa) (w 0xb3c5574e2b8b2a 0x9cc6284e2d94ce 0x38c62088b1c9c5f 0x9525e1c06f1785)) (q (w 0x12bc58e4e338342 0x1904468882d0842 0x38de07686549c6b 0x2fb26c8c4151b21) (w 0x242c27b4e39804e 0x38f622785e49c77 0x2c524efc42113bd 0x15146414b158bb2))))))))) (q (q (q (q (q (q (q (q (w 0x38fe14d8a669907 0x2c72720c6471b01 0x23d44a34e438842 0x14943054e458d1e) (w 0x20c07681608c17 0x19ac09381290caa 0x1e3c5f58e2d1796 0x259a716c17912ce)) (q (w 0x2b6a716ce2d05d2 0xe7c29c4e4784ce 0x582724c50f0a26 0xa645344e4b85a2) (w 0x56416d4299824e 0x26a2727c24b1c9b 0xd0472781a90346 0xa6453483170252))) (q (q (w 0x19b43668921051e 0x3b44d4428f8d3a 0x49c4d2429981ce 0x39462bf85b8934b) (w 0x38da729c9a50cb9 0x68c4d34e3781ce 0x39560f781f50352 0x279a475c4df11d5)) (q (w 0x29bc34e49e783ee 0x174c71e85d69caf 0x1a7c3b885051c7b 0x174a72cc65d0cc6) (w 0x1cbc0cb85050bbe 0x396e12f82488e5f 0x9126fdc0831bf5 0x14542004e5d83de)))) (q (q (q (w 0x172a28ac21500aa 0x10ac2e64e5f8b26 0x398e48284f89cc3 0x67a732c8bf048d) (w 0x1c642514e678a8e 0x8cc2bc4e6986d2 0x16845924e6b8456 0xc5a592c5cb0b9a)) (q (w 0x10341f64e6d83ee 0x1bfc37883bb06ee 0xb846768caa86ef 0x32ca1f6c1c31812) (w 0xc62655c60d058a 0x2e4c48a4abd957a 0x32b66768cac9727 0x22709ce1319e1))) (q (q (w 0x6842884e6f81ee 0x130e26185909ce3 0x1e3a739c3cb0b21 0x1d3c2c84e7584ce) (w 0x333c2af86630796 0x39e62a0860e9cef 0x140c52d87390abd 0x262400c89a49cf7)) (q (w 0x19ac044824b02be 0x39f631c89090f32 0x392273fc1b719e1 0x3a0e3318e818e86) (w 0x33c2742c0330135 0x36c1724e87833a 0x19de32d86769d13 0x3a2e29d827d14f1))))) (q (q (q (q (w 0x1ee2746c5db0f9d 0x236c3f34e8f85e6 0x13b404b835e9d23 0x19ac47786db16fa) (w 0xbcc6f686cb0d8a 0x684420880d0fce 0x8408c409784b6 0x25e0b280969d27)) (q (w 0x395e0d0828d1cad 0x3c472b8b450655 0x119412d80971252 0x25e47c863b02ca) (w 0xcaa72bcb7d0fcd 0x1f9c1798c5f051a 0x3a56037863b101a 0x4b4271808d0011))) (q (q (w 0x11944208e95025e 0x33d667a81509d2b 0x25a74bc48d1081 0x3a560c981651d2a) (w 0x3a6636d886d16f9 0x203474dc26513a9 0x1dc47c87e71d32 0x22d645a82469d3b)) (q (w 0x3a543ea8e9d1081 0x29c0954e9582ca 0x1c43908c550d12 0x115c255841d0de2) (w 0x23bc30284e909da 0x3a6443687111102 0xd7c36d86df0dc6 0xc343f3880d05e6)))) (q (q (q (w 0x2104421825f0272 0x59474a86899d2e 0x35ba388c19311f2 0xb8c6dc832d0406) (w 0x57c0b0811f01b6 0x32dc6d54c558c76 0x242e585cd0382 0x132c276883f0812)) (q (w 0x25e462a886d0e46 0x6841214c55931a 0x36c19682e503da 0x22b40af8161023e) (w 0x1732121c63b1242 0x13b441f84091526 0x90c395877d0996 0x2a4e62a87d504ca))) (q (q (w 0x1f544bc8d4504b5 0x138c549806f00ee 0x2104406898d08ca 0x31560e08cac9527) (w 0x246a2c20d1605 0x1a726d5c63b18aa 0x1dc1328e958486 0x36ac74fc7d51d3b)) (q (w 0x23e454988191b57 0x18ec6a24a93931a 0x3516358898d0012 0x3a863ea825f1d29) (w 0xa0c751c22b0659 0x1dc75042838c76 0x2a4c6a2cd450faa 0x35146d54a9391f2)))))) (q (q (q (q (q (w 0x2a4c6a2c48d102e 0x5940c98711131a 0x245c6f6471191f2 0x36ae3358720922f) (w 0x18ec196822d02a1 0x13a409e835a9d43 0x19ac47786db0e42 0xcaa752c6cb0d8a)) (q (w 0x1a1c0954ea78c76 0x35bc194412b8cb6 0x58445f824a8cb7 0x22fe32f8bd08d0f) (w 0x67a754c22f0659 0x1c4441c4ea19d42 0x1e163c28ad88e23 0x1f52755c66b17d5))) (q (q (w 0x68411f8ead84b6 0x2df2757c25f00de 0xb143064e659cca 0x3ace0b289889d63) (w 0x33e43074eb581e2 0x1bc03b87d51d6f 0x100275ac19f1d6a 0x23e475a4eb986e6)) (q (w 0x3ac63888eb10e22 0x8b40a880c70559 0xcb47538eb1033a 0x300434e4eb18c76) (w 0x3ac675887e69803 0x99455dcabb0fa9 0x9bc1af4eb584be 0x2d160b28b449d77)))) (q (q (q (w 0x23e475887e701e2 0x3af607887e69d63 0x3a521a7cd79069d 0x1ac475a87d500ee) (w 0x59418f898d0012 0x2ad41714d7991f2 0x59408f812f1af2 0x22c4ee4ab591f2)) (q (w 0x27d64fa8ea09af3 0x18ec196804f02a1 0x3444fa80091d2b 0x2634151860d1b3e) (w 0x1c4431d8ab50656 0x2e45fd49f59d62 0x3a86174865c956b 0x327c3e183490f09))) (q (q (w 0x214095478591f2 0x27d43c24eb180fe 0x152430747118e22 0x2df24fac3710f0b) (w 0x10344954a239446 0x210a495c3750916 0x1e44c447118e22 0x1f5463489889d6b)) (q (w 0x1c46388880c98d3 0x262275fc08d04b9 0x1f440af4ec180ee 0x8ac196811f0e42) (w 0xb141b081e9033e 0x1e64335860f0c1a 0x35ec0cf47d18c76 0x33ac30682c51d87))))) (q (q (q (q (w 0x210a3e8c1650fa2 0x1f463e88ec58c86 0x210403b848d1445 0x21042468a2c9447) (w 0x327c4aa81651d8f 0x3b023e8c7d1030e 0x3b063f387d501e2 0x2514764c421107d)) (q (w 0x3b2e436872309d6 0x3b2c390811f0655 0x327c3f3863b02ca 0x5940c387d11d82) (w 0xecc01b47d19d8a 0x3b364948a2c9d97 0x183c61385471add 0x22642758421107e))) (q (q (w 0x3a8e75183609d9f 0x3b3e32181651d9d 0x24768ccb5033d 0x183c30681e71da7) (w 0xb8c170893901f6 0x210a76ac98d0c76 0x61c64f8ed51d9e 0x18ec75147d18fa2)) (q (w 0x3b3e0f382e49d47 0x3b1a3e8c7d10e21 0x5943e88955193e 0x2172388c711030e) (w 0x13ac2748421091a 0x1c4638888388fa3 0x2c9a49dc63b1275 0x3b1e388860d08be)))) (q (q (q (w 0x25a76aceaf16f9 0x23e40c9806f0d12 0xbcc420409782ca 0x25c76bcc5f0d13) (w 0x1dc76b409782ca 0x59440680970faa 0x12940b284651d9a 0x3b1c388828d11f2)) (q (w 0x18ec0a2832a812f 0x25c76bc4c91d9b 0x117c6cf40978e22 0x25c0b28a929db3) (w 0x59404b88f91a8a 0x132404b82a91d8e 0x25e3888ed70e22 0x1c4404b81870991))) (q (q (w 0x13261328e64812f 0x212204bc0971071 0x104440e47118c82 0x2eec3d04a9389da) (w 0x27cc3d247a1938e 0x2240b049c7938e 0xab25ddc0e313e7 0x35160968145166e)) (q (w 0x1f543f380770991 0x5442cc806c8993 0x8bc00380c70432 0x31e31d8633055a) (w 0x18ec19681ed0991 0x64c6a2880d02ca 0x16644fa44c9812e 0x179c10c89f5833e))))))) (q (q (q (q (q (q (w 0x2cdc3198631045e 0x18ec76683291276 0x2d6e5ad8a149ccb 0x64a763c7210fcd) (w 0x132604b84c91cca 0x15f42cf85b9107d 0x20fa732c63b0c66 0xa0c20484210b96)) (q (w 0x12940a2862b09d6 0xa0e0b281991cca 0x35bc2a38759107d 0x90c395875f0506) (w 0x594406807704ca 0x183c292860d0faa 0x90c74e880e8487 0x132404b87d502ca))) (q (q (w 0x2a6c49d80088487 0x13244c682430507 0x13265988b5a8487 0xdc2121c2430325) (w 0x179c2a284c1171e 0x2cc631d860d0c1e 0x247a121c8fb0485 0x78c58f491f8356)) (q (w 0x1384121882a9ccb 0xbcc03b8c5e8487 0x59442087e7101a 0x317e14682430faa) (w 0x3a7642e859310b1 0x3b5e0b28e9f1019 0x317e121895918be 0x3a725d7c48d175d)))) (q (q (q (w 0x1fba4efc57d13be 0x1234551889b0842 0x2ebc40a49df93be 0x164c6fe89df102e) (w 0x15f411782190aaa 0x3b3431983291276 0x277e3ea81650c76 0x1b944568ed506bd)) (q (w 0x181c1b98b82975f 0x2ebc38b877d08e2 0x37b40d081ab1076 0x3c424682f31d4a) (w 0x21043f3880d0f86 0x25643ea816513be 0x1c5e62f80970486 0x35aa4efc1651d3d))) (q (q (w 0x256476b4b838c76 0x20ac41c87170486 0x31c195424389c2 0xca449d8218818f) (w 0x18ec58647178c76 0x2ebe207889a961b 0x317e232824309c5 0x13aa6b5c63b1d51)) (q (w 0xcb425281ed127e 0x35a249fc63b0c66 0x9945514e9d8c76 0x29241564e9f904e) (w 0x8c6b8847e9d4b 0x67408c83b3006e 0x138c306860f0332 0x4b40a184e31bea))))) (q (q (q (q (w 0x2ce21d9c193025e 0x2e743ae4df58c76 0x90c1d94b9d881e 0x1d4c2de883e8767) (w 0x1b4c6fe82471112 0x23e42188ea98faa 0x14943ea81ed00ee 0x8bc307860d1072)) (q (w 0x90c31d832d0456 0x2e721d9c3b3033a 0x118c4ba443184ce 0x3b56456815e9d9b) (w 0x3b5e3e5834910bd 0x20fa76dc63b15c9 0x1f5429284311cce 0x3aac0af811f1db6))) (q (q (w 0x10c63ea8dbd00ee 0x7441d486730e35 0x19e438287230946 0x21b4229839d033e) (w 0x57c3a889530d26 0xcb42088165023e 0x994086863b1492 0x57c08f8eda8753)) (q (w 0x1ae42a3866b033e 0xea40f682471d52 0x1dc2fb843104ca 0x183c6de85250c1a) (w 0x138c40687d502ca 0xecc47c8c5f0486 0x265c72582488753 0x9943728921115a)))) (q (q (q (w 0x1fa4218c69d0767 0x59403b83a9101e 0x11fa1d4c8f90faa 0x1407c80bb072a) (w 0x2a8c3f346738262 0x59440682651082 0xea63ea83a911f2 0x5943f184311011)) (q (w 0x2ef238dc7d500ee 0xd3a3a8c4110766 0x92415d822103aa 0x24844cb835d048e) (w 0x994275872b0dca 0xd3e30c830d0822 0x23e640687d500ee 0xf24229839d1cd1))) (q (q (w 0x1cac1f783f109da 0x265e20883b30e12 0x31e31d80c70659 0x35145c189f50e2d) (w 0x18c431985e7018e 0x4e438d88f9094a 0x59431d8ba70326 0x2022063c3a90486)) (q (w 0xd3a38dc7e31d3e 0x10446eb434f8272 0x1dc3ea834f102e 0x1c721a7c7d50e36) (w 0x13b41e48453073a 0x1c2439583ef07e2 0x1f9c30c84110766 0x4e438d834f101a)))))) (q (q (q (q (q (w 0x1f540b2819300ee 0x23ec1d48243018e 0x207c03d8430818f 0xece5a58b90869f) (w 0x18cc276cb2b0981 0xd3c32788490766 0x90c0b2863b174e 0x64c3f4880f0faa)) (q (w 0x1b6a1a7c3a9018e 0x25644258e9b0cde 0x1fa403d8265069e 0x18ec063880f103e) (w 0x1ee3ea824302ca 0x31e25684a90de1 0x2d0c0688e930395 0x183c07f82e503ce))) (q (q (w 0x64c3068d9f069f 0x1ec12184e31ace 0x12a60d089408753 0x237c28c8b310a9d) (w 0x79c1a7844508fe 0x3fc307819305ca 0x263412183a909c6 0x2fe4172424380f6)) (q (w 0x25644ef807a869f 0x36ca03dc80d0486 0x3b0441542438692 0x2aba1d4c8fb02ca) (w 0x36c1a744ad824a 0x994337c9890d3a 0x5943ea871b80ee 0x1dc33743a98752)))) (q (q (q (w 0x23e64d28bca91bf 0xc4c600494182be 0x183a4acceab02be 0x277e1708a9b16c6) (w 0xea640688fb0751 0x138403b84310fc5 0x2b6c42144318ca2 0x265c3a849f584ca)) (q (w 0x4343f385f70ca2 0x10c603b84650862 0x79c23f802f1879 0x183c30682e5190a) (w 0x1f5421880ff1ace 0x1d4624a871c8863 0x1d424cbc1a105c9 0x295c275888d07aa))) (q (q (w 0x19e439183d58132 0x1044328869310da 0x19ec47783d48ea3 0x91a1eac4110ca2) (w 0x1ae41ae888d8626 0x1d440af83d50dc6 0x194442089f50c32 0x1fec2188dbd04ca)) (q (w 0x1ec3ea807702ca 0x20e41d481930272 0x3af4415407b901a 0x1dc75581610753) (w 0x19ba1eac7d502f2 0x1dc13281790ca2 0x22d21eac7d507aa 0x82419644318c76))))) (q (q (q (q (w 0x35bc53c46e38c76 0x22d60018d5a8ea3 0x5224facd6f11d9 0x8b631d832d045a) (w 0x67a598caa11c15 0x3b3408e4b43858a 0xdc42a4819e9723 0x2fe60298a74977b)) (q (w 0x2162600c1e505c9 0x19444ac47db8fb6 0x36f41ea495982f2 0x57c08f843098bf) (w 0x2fac34e866b1242 0x1f5404481790ca2 0x10c63ea8c5f04ca 0x92a07ac68101e9))) (q (q (w 0x3b44a04681923a 0x2fac62989590cd6 0xccc04481790ca2 0x38b46de87fb0faa) (w 0x1f9c3fd86510faa 0x8461e847e923b 0xb9408d8c8503ce 0x3fc3078d670c1a)) (q (w 0xf5403d8841123a 0xc4c73e407b8862 0x25643358bcb02be 0x2240bc865117d6) (w 0xeea48ecdbd0666 0x6c1f983f1078e 0x39f44d2812903ee 0x1c1c5e5815f0df2)))) (q (q (q (w 0x2fac3c782fd0cd6 0x5e4328896718a6 0x1fec6de891d0112 0xf54218807b0faa) (w 0x8ac0cf407b9072 0x192c1338aa287ab 0x10c63278e7487e3 0x34a237cc63b17cd)) (q (w 0x1234303491d8356 0x183a4a0c65105e6 0x15fc41249599382 0x3a3c3e649679046) (w 0x1f8c17988269383 0x19440bf8aa497cf 0x7960f2878082ff 0x20323c0cc010235))) (q (q (w 0xa3416d407b80f6 0x6846394aa58652 0x14e6560853897d7 0x1ef2560c4390dd1) (w 0x26c41244c0182da 0x7b45bd893c9363 0x97c0b28077048e 0x338261ec36106c6)) (q (w 0x20ec2928c5f8356 0x1cdc307883d0fce 0x37d2639c7d50f2a 0x97c35a4d458456) (w 0x37143fd46b586ce 0x1ad40b2818700ee 0x22b461e869d115a 0x1ec639869d1242)))))))) (q (q (q (q (q (q (q (w 0x193441f46b58faa 0x21026adcdcb187b 0x356e6ad8e2d8c92 0x1ad641c86b500f6) (w 0x279c1a18a3d0f8d 0x1fac42788550536 0x393453449e78ffe 0x199c0fb829b0496)) (q (w 0x1fec34e89210f2a 0x279c3f381ab107a 0x392e670883c93cf 0x1f9c3ca87370356) (w 0x30e41254e4d9076 0x188404485d30696 0x1f0c647852f0bb6 0x1e0c1bf88411086))) (q (q (w 0x24843ca87651126 0x6ac45085030d3a 0x12340b68a5c8697 0x206c41388290f7e) (w 0xd2e51e834b1b7a 0x174c14689390e2d 0xd2c3f887f30bb6 0x3934639863b0a06)) (q (w 0x279c41e87950eca 0x20ec3ea807b0d6a 0x3b1441c434b9072 0xd2e35a834b06ff) (w 0xd8412f807711a5 0x248403d883d0ff6 0xa3a35ac7d50d3a 0x2adc12349e78536)))) (q (q (q (w 0x22b45bd893d03da 0x59403b869d1242 0x1ad43ea807b06c6 0x31ce1b1807a9873) (w 0x31cc0b28c8f1c61 0xd8a726c07b147a 0x39346de881b012e 0x20e435a8c3900f6)) (q (w 0x215c6e588588d6b 0x356c35a481b90b6 0x2ca442f4c3980f6 0x30e4321864d12aa) (w 0xd2e41c86b50696 0x1f0c044816d1b89 0x22b435ac7fb103a 0x6746504c398d3a))) (q (q (w 0x393607887e29ab7 0x39d6326864310bd 0x39f640181f710ad 0x359a747c089048d) (w 0x1ea57dc0ff15f6 0x19bc3ea4e9386c2 0x234c09288e29d37 0x3a6c32488050f9a)) (q (w 0x372c41e8e9304be 0xd8c03b8165147a 0x3a7e03d87d50696 0x3aa60cd819d0509) (w 0x3aae7548af70509 0x18cc25284a919e1 0x1f5431d8eab0466 0x1b4c1b08ea904be))))) (q (q (q (q (w 0xd8c0b280771d3e 0x12a63ea834b00f6 0x200c62d88e311a5 0xd8412f84a90c9a) (w 0x59403b8e9f107a 0x1ec3ea8a3d06c6 0x3a7e07f84e28953 0x1f5403b81651d35)) (q (w 0x49414689c29d57 0x1f3c4ef81f711a6 0x190c4aa881b100e 0xd8c03b8eab0c92) (w 0x16b4749825f147a 0x12a403d834b0faa 0x277e13488029387 0x1dc1b0825f1d35))) (q (q (w 0x1ec1a58e7502ee 0x12a63ea84a91386 0x1ae4751866b16f5 0x6840f182491ade) (w 0x1dc74f82e305ca 0xd841b1825f02ca 0x12a403d834b0faa 0x12a613488248697)) (q (w 0x37121a5c34b1071 0x19ac35a46978d2e 0x5b60b68a4a8d6b 0x91c35ac6b50d71) (w 0x131c1ec857903da 0x18cc317819f0bda 0xd8412f828104fe 0x1f5403b863b0b26)))) (q (q (q (w 0x61c61c87d49387 0x30e603d8c7316f7 0xe8401a82b30ce9 0x67c111800f03ae) (w 0x26404d82470492 0xd8412f828104fe 0x254c34986791212 0x34843e7812502be)) (q (w 0x30e432188071052 0x5941a5810d1386 0x1f546398077030e 0x279441f467580f6) (w 0x263c39184eb094a 0x270e31d869310da 0x19f24f2cb7b00f5 0x395433883190676))) (q (q (w 0x3c0eb83a1006a 0x26c12482470446 0x23d433c89090132 0x254c0af868f0d26) (w 0x20943f787cb18b6 0x97c4f2864d1006 0x61c0b2810d1d26 0x19d436987d500ee)) (q (w 0x3e41c807b18e6 0x14ec2a286730655 0x183430782c5196a 0x28f431d84e3033e) (w 0xd61b0828104fe 0x35840ebc0370231 0x22d4263813106d6 0x17b416382c50656)))))) (q (q (q (q (q (w 0x18cc317819f196a 0xa0413f863b0b26 0xd2c0078a3d06c2 0x38c46de422380f6) (w 0x25542718c9f1072 0xd4111836302ca 0xd603d800f147a 0x88e1058d7d1cd5)) (q (w 0x18ec51e8361050a 0xd4007807b0696 0x7b42be88b88743 0x47c41f893d127e) (w 0x22da338c9c302be 0x13ac3958921115a 0x18ec3698671193e 0x183c41c895700ee))) (q (q (w 0x97c1b18165147a 0x38d441b467386c2 0x19ca33ac8330f82 0xd41d0836103d2) (w 0x3e03d87d5001e 0x39ba01ac1690f89 0x316a1d0c2e31536 0x684290467384d2)) (q (w 0x1ad412448b78a4a 0xb940d0883900ee 0x28f43ea84e301fe 0x1ec007836104be) (w 0xa8c111819e8d6b 0xd8431d84e31ace 0x3c1a586b5147a 0x2bdc1b0422380f6)))) (q (q (q (w 0x78c1b0434b8336 0x88c27180ff05ca 0x390a007c07b001e 0x97c6e6422382ca) (w 0x20e403d8dcb06c2 0x1dc1d489888d6b 0x3b1445cc17709c2 0x1f5435a8839127f)) (q (w 0x129472146b5801e 0x59414282330c66 0xd8441f863b06c6 0x20e435a8c3d00f6) (w 0x1fec469883c9387 0x20fc111836293cb 0x88e73a8a3d193e 0x21340fb864113cd))) (q (q (w 0x211c3f487fd1092 0x1f5435a89c30446 0x1454715422380f6 0x28f42638507077a) (w 0x397c472827f1a7e 0x18cc317845f1396 0x1ea263c63b0b26 0x24fc3ea4515947a)) (q (w 0x3c03d8223098e 0x5dc51144c79072 0xef437046b58fce 0x8cc73586330c5e) (w 0x145431d8361050a 0x1ec0078223098e 0x1f0c1d4816c8447 0x1b863cc866b0ff6))))) (q (q (q (q (w 0x145426384e11cea 0x88e41c800f0446 0x123425281771459 0x1c5c16288410c62) (w 0x18ec1b0827f1a12 0x129435a44c79b96 0x372c3ea84c71aca 0x372c716807b0446)) (q (w 0x3c270882b00f6 0x3aa46a244c79072 0x1ec1118361050a 0x25c41544c7898e) (w 0x3c270822306c6 0x1b8204bc07b098e 0x30f451e822389c2 0x131e007807b1b96))) (q (q (w 0x145603d89c9012d 0x131c28a89570445 0x88e007807b147a 0x19c2263c4211135) (w 0x5dc41f80770842 0xa040f4860f12ae 0x1f54111836104be 0x88e41c807b012e)) (q (w 0x3c4e48e751171 0x88c03d80970faa 0x97c46f400f9072 0xd840bb87d5012f) (w 0x38b4111c07b001e 0xd8228ac07b1b96 0x25e1b18165012e 0x3c28a87d5187a)))) (q (q (q (w 0x183a007c83900f6 0x14561b0807b83d2 0x20e40078ec50445 0x5e40b987a4801f) (w 0x88e07187aa82e7 0x35a338c0971019 0x12bc3e646b5815e 0x1c5e03b81608dc3)) (q (w 0x22e642f84af0f95 0x20da46fc4cb107d 0x218249fc7b7091e 0x226446f46e18dc2) (w 0x237e65582e49133 0x20a24e1cdb11955 0x355c310496792ce 0x35a4f3c837106a))) (q (q (w 0x288e0a4814f08c2 0x1e544c487131185 0x2d5a461c89b0812 0x164c69f4b57833a) (w 0x30e64e98d5296f7 0x20fa639cc27033d 0x32045494cb584d2 0x348614283609527)) (q (w 0x217a69fc5c506c1 0x223c3e34d459456 0x7dc42d4d539d1a 0x2c4c4524d65900e) (w 0x71c0044dcd8716 0x30ac6c28c169c57 0xbc60b4c2b85ca 0x34ea6c2ca8305ca))))))) (q (q (q (q (q (q (w 0x309c3a84d3b8336 0x358e1518d628ea3 0x584718c0891039 0x390e22d860c9c6b) (w 0x183c2a7836d1659 0x395653c8b2d8546 0x2b82746c0470dd1 0x3a4e1c58a9508b6)) (q (w 0x32824d1c8931345 0x149c4d14bad975a 0x33ce0ce8cf29d37 0x2f8a6accd590be5) (w 0x78c6b74e9f828a 0x3b061b082e305ca 0xa0476dc53f0f21 0x176431a4edd8332))) (q (q (w 0x3b8611982849dbf 0xd82771c0f71451 0x22ac6284ee59d52 0x32cc67848ab84d2) (w 0x3ba601781ca9dcf 0x34c653c8d3119e1 0x3bae42b8d731891 0x214442a8e07109d)) (q (w 0x3bb621089f89c0f 0x20f2777ca4b0f85 0x145472a4ef183ee 0x396e03b8e5a9de7) (w 0x6fe0df81e90a3d 0x22e2471c8e3048d 0x22e6516889b0842 0x139445c848d0ce9)))) (q (q (q (w 0x22e644e89f88ceb 0x27e63d9848f1065 0x1eaa77ac9f1107d 0xf645014ef7891e) (w 0x3e267800e9407 0x34426fec2391bf9 0x4bc3714d118596 0x313e26b8c4e8dc7)) (q (w 0x5b2717c64f1c5d 0x372c5ab416d89aa 0x358605a8d609df3 0x37da6f5c4d71bd5) (w 0x193c45e4df789b6 0x2c3e3208b0e917b 0x3a2a52bc4d314ad 0x191c65e4e8b8a8e))) (q (q (w 0x2dee3088b7a997b 0x2eea641c36d1905 0x138474944d789ae 0x3a4e30a832c9777) (w 0x23ca3bbc6490eed 0x19345cf44d589aa 0x2e7e26f833c91e7 0x1f42629c4db18a5)) (q (w 0x184c2f844d189a2 0x1f4626d8ac68be3 0x295a563c4e11b99 0x19345ce4a578c92) (w 0x2a8e3258aa2973b 0xdda554c6411551 0x3bac428437789a6 0x32f441f44d390ba))))) (q (q (q (q (w 0x3bae117819e9b9b 0x35b277dc57f108d 0x16f42f185e1060e 0x178630086070b72) (w 0x1bbc4238583032d 0xbfc18385dd1692 0x268c3008419083e 0x1e5444085b90b7a)) (q (w 0x1fea2f1c639131e 0x124c3db4d6d95ce 0x3bfe0718a4a9dfb 0x34e250fca1f0ff1) (w 0x1eaa780c9a31456 0x59c5254f0382de 0x29360b78a4c9e0b 0x268a783c413189d))) (q (q (w 0x1ec266dccdb10ea 0x1f52784c8310926 0x25c1b08f0b84f2 0x32f4443888e9e1b) (w 0x3c3e1548008910f 0x216426884210e4d 0x212c41a886110ba 0x211c3c18af88e4f)) (q (w 0x19d4449884d1092 0x97c0b28c9f0e4e 0x15fc2ed88868e4f 0x21244238845110f) (w 0x232c41f4f11909a 0x3c4444987230f56 0x2162465cce504be 0x212c430885d1aaa)))) (q (q (q (w 0x1c9c0c38ce51196 0x3512393c16504be 0x1c9c1b048cb9e02 0x35160e18afc8e4f) (w 0x1f5478685090e4e 0x83c32d4727812e 0x59444c465b8c2a 0x38244224d5599ca)) (q (w 0x3554704c84d1092 0x19d441c4d5599ca 0x19d60b28d55147a 0x2c7466e8a3d0dc1) (w 0x20d442e84211136 0x19d60b286751096 0x1bc60480db1d65 0x18f457e856d12ca))) (q (q (w 0x1f5439386750386 0x41a33acf0d012e 0xb8c0e0824d1b4a 0x45c446e185c2) (w 0x20cc24987b28e4f 0x9d46b786e09713 0x20bc24987ae8dc3 0x35562ed884299bb)) (q (w 0x1f5478686e106c1 0x1b8604b8675031a 0x200c3ff8493110d 0x20043d187f9100e) (w 0x3ace0928a24910f 0x29dc2bf8d570f6e 0xd0c7034d57997a 0x176c42d4e0790aa)))))) (q (q (q (q (q (w 0x354c7038a771aae 0x15fc77e88369aa7 0x354c7848cdd197a 0x1ecc62d8a249aa7) (w 0x1e0c3358d531066 0x224c3cc87530eea 0x12b2443cab7110e 0x2014256c7cd01c6)) (q (w 0x1b8444388350f6a 0x19d40c6818b02ca 0x196c13a8d828dc3 0x355453b465b8faa) (w 0x1eda443c83f1076 0x279a6a7c79f1a9e 0x124c41b87c10686 0x102427b84a51a9e))) (q (q (w 0x224c3a987830b7a 0x221c66e8b890a4e 0x1ed2443cab70ff6 0x1fec4438835095a) (w 0x59404b86e10cb6 0x19d40c6818b1e1a 0x196e6a287d4895b 0x2d408346e18a12)) (q (w 0x259460482e11932 0x18f40e18d450ada 0x63425686e10faa 0x2d678680970cea) (w 0x292c281846b1501 0x1f2a256c4930f3e 0x1f5233ac7b31dfe 0x25143ea46e187da)))) (q (q (q (w 0x2d604b80b5110f 0xd8a4f3cd271301 0x5dc01a40b5816a 0x1f5413e8366806b) (w 0x227644e889a9713 0x1ffc3d78eff0f8d 0x19d44014d27905e 0x3bfc3e646759066)) (q (w 0x353e41a87b5100a 0x21126a9c41f0ddd 0x3aaa44ec165113a 0xdc26aac36304be) (w 0x13f427c84b91622 0x21d44514d579436 0xd82451c84d0bb6 0x28cc2224d559aaa))) (q (q (w 0x2124451884a9467 0x381e13488509147 0x9341938b4506c5 0xa8c17182e101b6) (w 0x2d166aa8361125e 0x34c255cc3731571 0x2272755ccf103c6 0x62c6ab487790ee)) (q (w 0x261c55e8f04913b 0x1f1c3ff818d0f5e 0x106620c8d52957b 0x62c43b4d53832e) (w 0x307c127840290ef 0x3bf65a287fa9aaf 0x327c41c842109d5 0x3bfe449872302ca))))) (q (q (q (q (w 0xd84755cea91d55 0x178408786029e03 0x263c3d585db1496 0xd840b2825f1bd2) (w 0x1a7445685270f86 0x2af22f0c8930eea 0x6342f087c70686 0x1a74456866d1dfe)) (q (w 0xd8c41f8efd168a 0x66c73f45e19086 0xd8412f8758957b 0x2b243cd47598a4e) (w 0xbfc25084990f37 0x1eb470485db060e 0x149c3c187591146 0x37a443b8893131e))) (q (q (w 0x17841b1818b030e 0x1d6442642ff907e 0x217c44987530316 0x178417f836310aa) (w 0x6fc1f642ff9082 0x2b9c2848d551a8a 0x19cc33745e185fe 0x59403b869d1daa)) (q (w 0x3022337c5e10faa 0x15b44b2806f0d32 0x19bc31e8d450a12 0xbfc2f08d3b02ca) (w 0x19be09283188bc3 0x17841b146738686 0x1a6613c83ec8bc3 0x1c8c5ce87011a6d)))) (q (q (q (w 0x20e454986d3103a 0x12c0a884a5107e 0x2aac161808b00a6 0x61c60482e119e2) (w 0x97c1b181650316 0x2b9c4b2825700de 0x18f42f085090ada 0x2d40e186991a8a)) (q (w 0x314a05acd5505fe 0x25146aa42ff81b6 0x210205ac0b50bc3 0x2d234cc83b1b9a) (w 0xd847558759926a 0x211c43a8ce090ef 0x18ca451c849108a 0x2ab453c4aab920a))) (q (q (w 0x2b2665d8256955b 0x17745a2c5831aa5 0x29dc65e83070b7a 0x211c3d68cdb10ea) (w 0x263c26388451096 0x1b4a65dcce50c72 0x1ecc44d80e31186 0x97c65d88331092)) (q (w 0x33940cf82b306c2 0x21dc0b28ceb157a 0x107c47f4cbb8eb2 0x17740ea8b44883f) (w 0x29dc74d8cbd0b7a 0x211431c898f10ea 0x211c45188491096 0xacc1b0825f1132)))))))))) (q (q (q (q (q (q (w 0x2af43ca8737033e 0x2d163ac887719d6 0x336e24689cd105d 0x3a406380710cc1) (w 0x5b4268815f01de 0x20143e6848b024a 0x336c41940c7906a 0x1432063c0c7091a)) (q (w 0x21d42818a4b08d6 0x212442288470f8a 0x97c06387fd105a 0x32ec0c38b4506c2) (w 0x1e64477866b02ca 0x18e44c787950e6e 0x19ac77740c78eb2 0x107a0b6c7fb01c6))) (q (q (w 0x5b441885dd0b06 0xaf43358675060e 0x32f42de87ab07a2 0x19d4693852704be) (w 0x5940c6866b0316 0x1e54440888f1d36 0x18e44c7867506c2 0x5940c6818b1a4e)) (q (w 0x1bd20b6c7990cd6 0x314424c8a8101be 0x1f043d485031496 0x287c78483a3095a) (w 0x32f42de83d102da 0x349c293836104be 0x62c0c686751a9e 0x1e643358165018e)))) (q (q (q (w 0x18e44c787950e6e 0x1bdc1c040c78eb2 0x2d45a480c682db 0x33ac0cf40c786c6) (w 0xe060d088a2860f 0x131c3d688750bc5 0x594420836104be 0x131c1c043a3816a)) (q (w 0x1cdc1d180ff05ca 0xe0606381650f2a 0x2d241c088991091 0xe061b18165016a) (w 0xb941b981a112e5 0x1bd21d1c0ff0902 0x120457a80db1d6a 0x10841b9801d1bae))) (q (q (w 0x1ec4281850d0a1e 0x59423285270746 0x1ce424d8495093e 0x20ec3ca873714b6) (w 0x2d40638b490702 0x281428943a39072 0x120421b83730bae 0x3fc640441f88fa)) (q (w 0x26bc39b841f08d7 0x212c2818a5b0f2a 0x2d241d1885310b2 0xe8e1c080b5018e) (w 0xb941b981a11141 0x215c43d80ff0902 0xe8c1b1449f90a2 0x31c5a48381093e))))) (q (q (q (q (w 0x3a247774381816a 0x67a1d1c9730342 0x24679892f1246 0x108c485844108b6) (w 0x2af45a484f708fa 0x127e66f897d120a 0x1cdc256c0db083d 0x296c3ca8aaf135e)) (q (w 0x20143e68503024a 0x1d643fd44c790b2 0x12041b983a289a3 0x19ac0b28eef01b6) (w 0x13443ca87370f32 0xe8e06383810316 0x20843358aa7093d 0x2abc3e8879901b6))) (q (q (w 0xe8c263449f930e 0x31c5a48759093e 0x62c0b280b510ee 0x292a1d1c3630702) (w 0x5940c587cb095a 0xd8c42b85031006 0x19ac4d787371692 0x21443cc8a5b0f2a)) (q (w 0x2d406383810746 0x3512063c5e10eb2 0x355449a8509157a 0x178405a80c71692) (w 0x31e1548dac816b 0x34121c0c1770995 0xca21d1c1070166 0x127e6b782e1049a)))) (q (q (q (w 0xb841f682a3125d 0x22e442744ad8386 0x33b2263c9cd10aa 0x102475c44d1836e) (w 0x100c11989908bc3 0xf040458259183e 0x10dc3b145e38422 0x1e3a33ac50306e6)) (q (w 0x382c7028aa117a2 0x32408c46f5945a 0x1d664c680088def 0x25cc2ed8a050ba9) (w 0x24f410489f48f53 0x21d6787832a906b 0x203243bc3050f55 0x8a465e487b82f2))) (q (q (w 0x1bc45bb86630f1e 0x29dc18182fd08ae 0x20ec44987531d36 0x376451684150836) (w 0x20ec4cb89729133 0x20ac235848106e6 0x1e5439b8899091a 0x22235c0b5101a)) (q (w 0xaa41984899818e 0x5e46004331841e 0x11ac05a887a82f3 0x228e308857a88d7) (w 0x20fa45cc6131771 0x2dc2235c84108d6 0x1c6c406492380ba 0x327c121471b816a)))))) (q (q (q (q (w 0xc9a121c8430f86 0x1e543b285d3051a 0x2b9c41e49918bb6 0x22e442189910a06) (w 0x20ec38d87d5041a 0x185419880088e37 0xc0c29686f48663 0x176c5158bc90c02)) (q (w 0x224c36d87951102 0x22e647688428deb 0x2264415848d0dea 0x2441d82a90faa) (w 0x226605a880d0e36 0x18042e9852d0d85 0x22e42ed8bc9094e 0xc341658a2d15ea))) (q (q (w 0x220428182a9013a 0x224c36d87950eca 0x1b0e41d8a5b0e72 0x32044158e6f083d) (w 0x1cdc3b286c3091a 0xcc441e85030f2a 0x1c6c004883b1132 0x11f2198c0b5101a)) (q (w 0xc0c75d46c398fe 0x100c5eb85768e37 0x226610883c10116 0x239245cc9e306e1) (w 0x1294204862d1472 0x1e545168dd91102 0x134613d84d09323 0x27363088b5716f5)))) (q (q (q (w 0xffc1b583db1401 0x109445c49e394fa 0xb1431a48b986de 0xdec40e49f5855e) (w 0x1494620850d07fe 0xed42be883b0b8e 0x7dc2818e7b0ab6 0x20f439b87390812)) (q (w 0x26443ca8a5b1136 0x1fec41d86f51086 0x89c3ce46f5891a 0x2b6c5e486010c3e) (w 0x1b6c25385db0672 0xf3c44987830eea 0x37ca502c89b145a 0x268c287841d0dde))) (q (q (w 0x10e42ad81f30f3a 0x27d42eb85d30afa 0x1d9439b848d051a 0x1fec52d87390f2a) (w 0x230c40e4a1f8a06 0x1e6438a80db1a02 0xdec4f1881c9187 0xb7c0d088a106e6)) (q (w 0x20f41598a1f1186 0x210c63b8991033e 0x12941e78409140a 0x2d44068a2d1136) (w 0x134424687fb1076 0x20ac37a87d50012 0x230e23580b5101a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(7,123160269013145),(15,109962438303881),(26,15033663521),(53,9334975834338937225364),(58,12322888963682015502343),(61,16711557289),(73,13825851535),(74,117659959230615),(75,869295341987151919),(85,127242468005662085500534803),(90,9150584965792367902814),(99,118210050842771),(122,118477903405421912725274630),(132,13577312604388663763017),(133,12322934001327489499150),(145,224852074258438),(149,2139948428184489377798),(153,12483526811),(154,93698835389548385819475990),(182,25994783138088232987738118),(185,105563317608481),(188,105563586043937),(191,3579091724402713559069),(194,436899747295928345),(203,222104838832168),(211,13208413748962376736809),(220,792729753027199111),(223,1040455771018895529),(235,7379454318343925956742),(236,891425031574052344718489616454),(242,126455515504777),(273,10201260055),(278,67404514305009850864844948),(289,9298167905236172914753),(321,1004405533523198098),(323,131954281685166),(324,1053968769527603264),(327,316950432457173936011221524522),(332,2029376059480614297610),(383,680113917779107872),(387,106114953109672),(389,36269877760486248263516184),(408,2765605501285234679696716672705440981998878752),(414,8302034753796502192285),(421,106115355828393),(423,15975704609030874193934),(436,216059672625224),(443,8276050094276458852956317082550282),(447,16913268865),(448,1585329197751713880),(452,1040453574143320214),(455,1040455772629557383),(457,8523413693231168536710),(464,100617260572810),(465,75565759774647218894725254),(468,14362787863),(473,1139547611097571508),(490,98967926169768),(498,121507578749066),(502,127005875372207),(504,36574175430877293685628960),(524,222658688614481),(527,916183836123359655998794817634),(536,4169387534761486311456),(565,614090803521227667738022649950),(569,188022327394323),(577,1040449725315375251),(579,1824024375511933004),(584,62476251402708055010567876863376916520),(591,75564763632453941124759720),(596,1080977165501472815),(598,1040437629345521839),(601,3542193743102168596508),(606,123709890822301),(608,139103053611165),(609,37480832969660159670714408),(611,61149599567608199878030748425254608944),(612,76473229078270016700874939),(613,12987016787982040104992),(616,1085468127255666827),(617,916151800548483178192161341490),(618,38689205310393581574504470),(619,10551929466763308433433),(620,3247018808625516978190),(630,1139547611097440413),(650,16711688361),(654,69823804979453883109982342),(664,15053088161831360036940),(665,123708011577497),(667,36271648864101102147436584),(668,297139463225581012236298698758),(710,33853944816841031007174696),(752,932356183070220359),(753,623994324020014200917109104779),(760,76473708756678421217968305),(766,2596457950850820294415752003813408),(773,16712106089),(790,1139544862318485724),(796,28455207006),(809,120897341779946266543521856),(810,213856219643910),(811,69521425946094037854437510),(812,216055242899462),(813,74962256293718160435380270),(814,213308745809960),(815,222652312666118),(816,224851335921670),(817,224853617901608),(818,1878033483897847834),(819,3449143),(820,316946806048744554688024018976),(821,3514655),(822,3547451),(823,1414163272303001629),(824,824229106861735983),(825,1414199006430904349),(826,7785422279210133422183),(827,147885521977350),(828,3481873),(829,3514641),(830,216057524879400),(832,4722789847075960176654),(833,3449113),(834,3514649),(835,28411490944058791521599502),(836,136343804387383),(837,3416349),(838,100617059221639),(842,1004405532986228875),(843,5755960663430689718286),(844,13577920662914649129008),(845,220455571390504),(846,28992077918),(847,3187043),(848,3187015),(849,229255959691314),(850,3186983),(852,162179173138438),(853,3186987),(854,32038452888361113923944458),(856,100617059246215),(858,954862089062776981),(859,1364642366287429646),(861,316946806048744545341571121166),(862,3186995),(865,69521425950597084236365958),(866,3383607),(867,16624574910307145563291670),(868,31133455732197912253710374),(870,3547447),(872,2629947),(873,131955220553809),(874,85770296074299),(876,136355079839911),(880,127005875372078),(881,1004405532851937419),(882,3547457),(883,4722789852024635015190),(884,3099395317538511470598),(885,3219787),(886,218258695880776),(887,222656742391880),(888,224306009833544),(889,3318091),(890,180358621595245434262690810718594278900474590771142688),(891,815235655261118600),(892,8670987650768647307402),(893,9335178537557479022747),(894,130307833077937),(896,3383631),(898,3481935),(899,3514703),(901,3187027),(904,1080987064529297504),(905,3449175),(906,3514711),(907,1288081173628846102),(909,11806492734451232350240),(910,4575211411229903487004),(912,1288077325875019802),(914,299616552193190518950048956448),(915,17531416866987303042629638),(916,549710062648836114465542234251),(918,123709488251030),(919,1000367381845491118793814278184),(921,316946806196426614562297086022),(923,3449191),(924,3416427),(928,7261399777570449922926840881152070),(930,3023211),(931,32644945066125572801159182),(932,3481963),(936,72846267003352858871840936),(940,842273745901011078),(941,8302003220902328230038),(942,12987016787981905813536),(944,3383667),(945,4280113056093288677446),(946,3449203),(951,205060126621702),(953,623996742093032377856596467912),(955,299616551934922587820161171488),(956,623996742093032377856596476104),(959,309521584107542002496432750657),(960,824251651280019606),(962,16711753897),(963,96718788228419618752167965),(967,4722789856972772868128),(968,9298244509318241452204),(969,4722929496601989464156),(970,28186771550),(971,1085489020191482032),(972,28723642462),(973,4237642504136466491769222900821201007961079848),(974,36573880323514957748928556),(976,1116992773347090489),(980,61484056360821860128728594972676866118),(1000,70374046040090),(1001,105564794134577),(1003,1008901981626695729),(1004,131953072807985),(1005,9150639005139001606187),(1006,9298028306845622304814),(1010,117659959230487),(1029,8486466149785069477952),(1037,8633945489401927565418),(1050,9334894775043940892811),(1073,100949475365906288218857546),(1074,999912930287362190),(1075,122060220809287),(1076,166029477404714),(1077,3383655),(1078,3383583),(1079,2629919),(1080,132504104575136),(1081,2941231),(1082,9224214310600743927942),(1083,83571004416057),(1084,4612109392529710120989),(1085,12885696545),(1086,95668988403846),(1087,2941215),(1088,3449209),(1089,3088705),(1090,316949224343213728106459562016),(1091,16174817326),(1092,3383599),(1093,12987084341976047943712),(1094,91276150149420264703877134),(1095,13872496542763753201752),(1096,1053937981860438171),(1097,27717009502),(1098,3088695),(1099,4722911482202540408888),(1100,72846451619431626734690443),(1101,4722803383716452892704),(1102,1013431976379031709),(1103,3481959),(1104,4722848424660931493926),(1105,1139539913509257386),(1106,9150666051479267770566),(1107,118211460325511),(1108,1711436585998450748),(1109,4722875446808451604527),(1110,3547423),(1111,37480722275684918531293224),(1112,1058448728514674830),(1113,11142297321521979711530),(1114,10470252679),(1115,127006881423399),(1116,76473708761179823164465352),(1117,137451504222235),(1118,11806425149669892284448),(1119,19646963250823611354791942),(1120,8855139778499468304443),(1121,22655840266533128701480310034106437512312935661600),(1122,85766269542459),(1123,96719821529817821747806240),(1124,12282380311),(1125,5111781310923741751129993231663160),(1126,999917328065044615),(1127,594282553118156631684418756747),(1128,1835103),(1129,11142315338119512449038),(1130,911162559004888571988586995760),(1131,8356652372349728772538716756770848),(1132,113812808974422),(1133,11437526296992653131814),(1134,9224214307852099141770),(1135,76171514195260712051695766),(1136,9224457533569333829771),(1137,28411527860067136100843534),(1138,1139543212648366288),(1139,1044962122311065775),(1140,9335178533710799323338),(1141,132506252337312),(1142,139100771729562),(1143,3514721),(1144,1085491220154228896),(1145,34155991763781452579602464),(1146,3416379),(1147,2580767),(1148,19647221518752543628550150),(1149,15033958529),(1150,86322065752122),(1151,3099395317540793450536),(1152,139103322103968),(1153,1040449725382910154),(1154,139103322218696),(1155,9335178522163108225184),(1156,3481903),(1157,123709286916303),(1158,36574286084320138514333728),(1159,2629943),(1160,2810167),(1161,544983389170769934),(1162,7626978365443625745080110658355225),(1163,1292580925569687590),(1164,15200693639618629337136),(1165,1292565532339650582),(1166,108202698242195238399959087),(1167,38689426680315922522431502),(1168,3547439),(1169,999913480378474635),(1170,1040432131183337622),(1171,1396148323769171990),(1172,9150593984536427307062),(1173,38689205287875036433350678),(1174,3416445),(1175,106114953126063),(1176,213310893555784),(1177,1053965465020031072),(1178,16980361403),(1179,16779059415),(1180,1126006022265520301),(1181,122608097312907),(1182,139100771664026),(1183,9298122867041077305433),(1184,113643491624268673533354039),(1185,842269349062525062),(1186,16174817455),(1187,1414163272303042586),(1188,16779059407),(1189,1139543211977187537),(1190,1139547611097473246),(1191,9298280537558256320614),(1192,2744607),(1193,360331405596819482),(1194,138555109933185),(1195,136355549806721),(1196,1612425562709311558),(1197,1117015865105063990),(1198,15101075609),(1199,8191291231262276436102),(1200,1753183),(1201,1044962120432017583),(1202,1040432130981970062),(1203,9298240005716868702286),(1204,1134992872366907451),(1205,8486340029205837258813),(1206,842269348726947979),(1207,9298212941231439749181),(1208,8892344067255361183910),(1209,13208413754460270542886),(1210,116560246309013),(1211,1117019166458519654),(1212,932347939015483531),(1213,28411527860064937077555214),(1214,1013428127551529110),(1215,999917329071653011),(1216,9150670557827942449320),(1217,134702658117778),(1218,1035913683047768091),(1219,1035930179346415643),(1220,576512431497592846),(1221,75564985011400523086422183),(1222,102816619372691),(1223,3481969),(1224,5132046387851922984382377147170848),(1225,131956429463761),(1226,3383659),(1227,12282150951),(1228,8634076139426088599690),(1229,170980635459634),(1230,126456051392551),(1231,13688060625574446301264),(1232,137451503247403),(1233,4722911475605470642232),(1234,213858971246598),(1235,17833685210871661313736710),(1236,1918659564040838266886),(1237,32340684347767820887670790),(1238,13872496542762679066649),(1239,3416435),(1240,91282791774511895117348878),(1241,11142315338119445266446),(1242,9150639008432972570679),(1243,12953428139),(1244,37783212016548400826384464),(1245,8191291231260732743815),(1246,1666400589724663858),(1247,8633913992245169733770),(1248,9150404801458388541468),(1249,5111783786802234149630074586194070),(1250,1396148323836420118),(1251,1116998270905163831),(1252,16174817449),(1253,132505379938511),(1254,76473708761182573218447534),(1255,13208332681418425950255),(1256,1126029114626760843),(1257,1126029114626662539),(1258,96718788480624496352821280),(1259,1139543212648317098),(1260,111230030418228544327655472),(1261,1139548159443640499),(1262,96218677321870),(1263,1080966169043017775),(1264,8892330556458223648903),(1265,614091105900292574227858055366),(1266,11142887365091176865806),(1267,623996742093032377854448730280),(1268,1135020363916157006),(1269,132506252443855),(1270,911176765543606636347134902352),(1271,131945757810735),(1272,14020088508102268911676),(1273,10551960991960700026902),(1274,9335115471767855325330),(1275,8634116676221453066444),(1276,8855401009271242760281),(1277,1040449725315760270),(1278,7084252354570109820987),(1279,1080969475833340072),(1280,9150670557827942711496),(1281,128657693171867),(1282,21270183533371733351272746645233033248),(1283,7084387452663326171179),(1284,121510196502728),(1285,14832787602),(1286,279805884750263087619675389990),(1287,1058442130840731787),(1288,1914056233065988110),(1289,1085491219147604166),(1290,1062978719843958971),(1291,132506252378321),(1292,999917324843737223),(1293,123709957972128),(1294,1080992015553249452),(1296,8191286722711960797323),(1297,54407565547911714012545164),(1298,1288077324331466777),(1299,15235342503),(1300,100617461874835),(1301,563016480183746616),(1302,4722803383716721393696),(1303,28411823044005510519111694),(1304,11806479192865420607517),(1305,8855450587356695478418),(1306,8855450587357299515598),(1307,1135037413930541228),(1309,13356005721448725102666),(1310,12953297049),(1311,132502963167313),(1312,132505110650929),(1313,846851936088311591789258203212),(1314,9298244509318241820880),(1315,8523206506205483950226),(1316,1126034609567867050),(1317,10551960980964577091606),(1318,10470228001),(1319,8191291231262276436135),(1320,999913480378343563),(1321,9335178530411660304589),(1322,1085494518957400233),(1323,12987052816778052313120),(1324,1035925232752582790),(1325,27918336094),(1326,38690238350587407785787421),(1327,8855450587356829696157),(1328,15200693646216236204092),(1329,1139534414675976345),(1330,29319661219450040407744537),(1331,4722789854223926706202),(1332,4722789853673566847002),(1333,122060220809351),(1334,999913480378728583),(1335,1950088878576943126),(1336,8486502191235264528584),(1337,69521425946094587946287304),(1338,569519823360496332880223518854),(1339,4464634545523806421080),(1340,1035928531555958952),(1341,1896143543140630598),(1342,8634076139976448901318),(1343,130307229204685),(1344,13208413754460270772294),(1345,14161469587),(1346,16711999657),(1347,8560329705974331457736),(1348,136905574195431),(1349,118211594076231),(1350,1080992019110232231),(1351,1396163716999209010),(1352,9224435015574619799756),(1353,871584748658466996424765325344),(1354,127008023134415),(1355,1121528814205984976),(1356,157235464634394),(1357,12282380423),(1358,123709823836368),(1359,76171219020329538498928782),(1360,1842040971433844776),(1361,4464535439940503601184),(1362,93700975234437208313479190),(1364,4612194984015461744688),(1365,1139548160517742792),(1366,1035928531555983534),(1367,576512431497625622),(1368,38690238436166247341867100),(1369,113643749955257345633607705),(1370,134702389682331),(1371,1581105),(1372,122060219670551),(1373,792727003308638254),(1374,102266863739049),(1375,203426093613138),(1376,26297199078447575642226694),(1377,76473782548158868056817868),(1378,33853797224871843798024232),(1379,9150666051479267893455),(1380,8633913992795529773222),(1381,316946806196440125911270555718),(1382,990879889489035291),(1383,4612194984016132948048),(1384,9335178538107839021256),(1385,75264524642109967228846280),(1386,122060219768855),(1387,2039925),(1388,14020646962703608021052),(1389,4612109392530448449568),(1390,9224435015574619922637),(1391,114852675792886373922201692),(1392,122060220825798),(1393,1085494518957547718),(1394,1126034609567867034),(1395,15772401851),(1396,132506990485703),(1397,132506990485680),(1398,999917328065290393),(1399,12322848430735546228806),(1400,1012735900909727103666564030482),(1401,827043686533885356516693344326),(1402,1630361895557636173),(1403,837770148085899433),(1404,14020088512500718198876),(1405,7933054815431893917832),(1406,9150666051479267508390),(1407,1040453574142902407),(1408,15200693613226860347424),(1409,1126002722589614219),(1410,129205166907531),(1411,118207768879242),(1412,75566497644411818222141611),(1413,76171182131347189529133243),(1414,1058468520529338522),(1415,13577366650333038387277),(1416,122060220801225),(1417,127008492937417),(1418,203426094538802),(1419,9335137998013806002377),(1420,7822230223157177032840),(1421,16712007797),(1422,4722803383716721328160),(1423,8560329705972183711912),(1424,127005875159175),(1425,9224457533572756660429),(1426,9187564032779745624237),(1427,138554908508339),(1428,16712081639),(1429,16712081609),(1430,623997044287575755326783643816),(1431,139104865837229),(1432,37782510950181813489213480),(1433,96718788498638895130804256),(1434,11806479192865622065184),(1435,1139547609687875765),(1436,1126002723395109034),(1437,7933036814229268979851),(1438,17531343052985563827470346),(1439,576524530555273298),(1440,842273746773524627),(1441,134702188298408),(1443,139103993299117),(1444,16980467934),(1445,16712081577),(1446,1139547611365474472),(1447,9298280541413661376712),(1448,9335137998015416770772),(1449,123709488267462),(1450,10551960980966120595481),(1451,1139548161323180205),(1452,1044962122311327951),(1453,71335294344907842708373691),(1454,1914088672484712518),(1455,16711852213),(1456,16980582613),(1457,9187564044322335940742),(1458,1139547611365736648),(1459,15717659148627495421599750),(1460,1126002721515823251),(1461,8486466154191169724564),(1462,13023977838920902246448),(1463,14430101705),(1465,64383048328715367900954771),(1466,1008927826257715356),(1467,1842034374364004401),(1468,930969599633468175430514532391),(1469,76473450479738993033724076),(1470,1288077325875019790),(1471,1612398074985767010),(1472,111230362982079011971014764),(1473,1067475719784120493),(1474,72544146395566073112510632),(1475,9298244509318241714379),(1476,132504104468526),(1477,13355924648406880313355),(1478,127008023109779),(1479,1139548160853246157),(1480,9039710828422380069000),(1481,511837853857300509387526326461032374206489),(1482,100067437764751),(1483,130306356682952),(1484,76473708756678421217968300),(1485,2596448044912654372142095438118944),(1486,34155991763780352463994912),(1487,1013431426086076573),(1488,111225898316026437949849648),(1489,37783396371375504784556064),(1490,130872971751863002314694698),(1491,16980582581),(1492,28411823044005510519136270),(1493,4722789854223926640666),(1494,9335178535360402374833),(1495,38689795628729638756933664),(1496,15680781871742624333872),(1497,116009685147786),(1498,999917328668999815),(1499,32038674276311596202786826),(1500,1126002722925133963),(1501,134705678311631),(1502,9187528003982458257580),(1503,9224430485583491883162),(1504,9297978754048064987190),(1505,96768767647759),(1506,1116992771535577142),(1507,224854087524358),(1508,11806479223652350337056),(1509,1747432393037717551),(1510,1013431975909327005),(1511,96718788228419618550841369),(1512,1819489987075645487),(1513,1139548160517742805),(1514,129205167055002),(1516,1085463729074946190),(1517,8191286724913870004363),(1518,8486322025257252274310),(1519,896312544523829383),(1520,113643749955257344492838937),(1521,139104060407995),(1522,1044962122311000233),(1523,9150512902143969075257),(1524,8117409665079062012051),(1525,127008760193063),(1526,1049465169229701254),(1527,1040428282691272873),(1528,137451504222355),(1529,128658364219558),(1530,67103057766502767587836038),(1531,2048095),(1532,4665506392969185958954791938908294),(1533,134702389682322),(1534,999917328065159306),(1535,9150670557827942441133),(1537,98416425255046),(1538,114852675792886373519163437),(1539,18438037404183536125165574),(1540,127005875363990),(1541,1085495065357689003),(1542,11806479192865622056992),(1543,1396148323836420134),(1544,8634085135073625366571),(1545,11806492703664504176669),(1546,1040455773166624934),(1547,69520097640890996886749318),(1548,31131758528153741401669642),(1549,16980467807),(1550,1666395640982986834),(1551,1062978720112394410),(1552,4722789847626051567654),(1553,124808462950539),(1554,127008023109782),(1555,16174817453),(1556,1049460773398061206),(1557,4665503917089107316127303529054354),(1558,127008760782983),(1559,4612109392530448465962),(1560,8486511180284925698087),(1561,1121528813870399654),(1562,1013431976177819808),(1563,1139548159443837101),(1564,619041052521112706395909251211),(1565,128657693171850),(1566,16107184225),(1567,15704318051),(1568,1049465171377447046),(1569,8707673947492133757067),(1570,16711917781),(1571,1918641543595014856710),(1572,1666395640982986802),(1573,1121528814205796553),(1574,76171551088751611135492266),(1575,12322888959833724805134),(1576,13577380161131920351280),(1577,576504186167099414),(1578,100617126535303),(1579,15033958433),(1580,927843788289327131),(1581,1080966175620202523),(1582,9224457533572756381866),(1583,13208350699117684908079),(1584,13577366650333306880080),(1585,4726370957172189611122971573862534),(1586,7600923311624432263215),(1587,1080994218401956011),(1588,510089331044961625543394197526),(1589,164378196393990),(1590,6899902037667010003095),(1591,1126002722992414890),(1592,1126002722992414893),(1593,132504104632488),(1594,1139547061005803700),(1595,9335169526511208620205),(1596,9335178530411660140717),(1597,1139539913509036205),(1598,1126002722925289626),(1600,136349643186265),(1601,1121528813467541680),(1602,134704335896755),(1603,1130531065322496166),(1604,968374537145409671),(1605,8670987641421523443850),(1606,968389932053233811),(1607,138548934877277),(1608,9298172445125791449244),(1609,6899884019970099855498),(1610,1035927977034801206),(1611,8191196638075767971982),(1612,12282093703),(1613,58337570675922776699854991),(1614,9224430507025579335855),(1615,138553498763357),(1616,9335178535360402374828),(1617,623994626140594960057253593254),(1618,8191322758107861549202),(1619,1040455770549117063),(1620,96768768532615),(1621,9298280541413661106343),(1622,100617126535334),(1623,1139548160517611720),(1624,9224457533572756398253),(1625,9298280541413661114535),(1626,16106528815),(1627,130303873360038),(1628,1049437680969285774),(1630,13577348635934797389872),(1631,111225640025577860217970735),(1632,1139548160853369052),(1633,1121528814205984944),(1634,1085491220154384596),(1635,1139548161054744811),(1636,1103505617925578959),(1637,8486515702034146640072),(1638,69521425950600386865381576),(1639,13355929156955920621615),(1640,1121523315976298665),(1641,1121524415823773900),(1642,69520909405732027682111622),(1643,5091464235976343886985853390094470),(1644,1117024664621293736),(1646,8486466127797655748697),(1647,118211392749703),(1648,1612347497450889254),(1649,131955691233486),(1650,1117015867252736089),(1651,134702456807590),(1652,8597218688323167076558),(1653,12953444525),(1654,96768768655499),(1655,16443400338),(1656,102266863780006),(1658,71636972154264668710535306),(1659,76473782453548636836176020),(1660,128104850071694),(1661,8634076139426289926282),(1662,9298280541963685331113),(1663,1121518367436062921),(1664,103371643502711450154688534),(1665,1044958273214808153),(1667,67103315845260171661222038),(1668,132504104632497),(1669,1121531011081502901),(1670,8486321995566612815926),(1671,927841582420713487),(1672,83568722632727),(1673,1139545409590984885),(1674,14832787611),(1675,129205167038618),(1676,1085496714558021774),(1677,139104396075228),(1678,138003139313814),(1679,279807396055062014500664606760),(1680,1080970025119350952),(1681,8744810635517526139046),(1682,130305752514731),(1684,13208337187767973437478),(1685,96768768458791),(1686,9261323982526869790862),(1687,9298244509314483322985),(1688,8486340044054479618216),(1689,9298194954321929101383),(1690,74962293209700666021634215),(1692,9298276032309361516649),(1693,127006076756137),(1694,1612380483001057383),(1695,132506789224641),(1696,14462490573459618586630),(1697,138554170392762),(1698,74962256293718160435437736),(1699,1008919573812740177),(1700,824250001408475270),(1701,1121523862846480534),(1702,1581089),(1704,9150639029324163661929),(1707,4787230567801684267853193982386351),(1708,9150688564528863936662),(1709,9335178535360402374837),(1710,85772310077578),(1711,1008927823371657368),(1712,842268799373861011),(1713,9224425981984200106158),(1714,9298212957725321977899),(1715,118209782366361),(1716,1139548160853246125),(1717,1067475719784079514),(1718,15772401722),(1719,842273747646120104),(1720,138554908500148),(1721,1135039055613829232),(1722,72543851211628248718491846),(1723,18438258805648117498970122),(1724,932341341543014539),(1725,12953444521),(1726,1126011519823593628),(1727,76171514217784210901147848),(1728,113643749955257346237980728),(1729,129205167063215),(1730,69521020050158875686846614),(1731,15052944032347686764569),(1732,6899906541816393212043),(1733,109413689245831),(1734,842273747176325270),(1735,842273747176317063),(1736,279803768429039432424491483185),(1737,842270998262898835),(1738,139104597409979),(1739,1062978719843836074),(1740,13577366650333239566384),(1741,16711819465),(1742,7674777890850203615367),(1743,9298262511619103187123),(1744,824254950485901447),(1745,100617260589203),(1746,102816619511955),(1747,76171551088751611135533226),(1748,16322417233370934451429382),(1749,1932092072589000730),(1750,118209782366355),(1751,127005875388591),(1752,1040434330542112918),(1753,563016480183779388),(1754,1040437628540108969),(1755,8671010152272834715817),(1756,100617059377302),(1757,1126002722925289619),(1758,14967038030),(1759,8486430115490425069607),(1760,100617462005907),(1761,10469466139),(1762,10552240223384739512334),(1763,139100771729578),(1764,139104932429992),(1765,139104932995265),(1767,15435915363),(1768,75264524642109965081100456),(1769,4665414768477147753450914483396640),(1770,8633913996085943459883),(1771,4464548966684787605536),(1772,4464548966684519170080),(1773,70729023428980979902242951),(1774,1504246261309030414),(1775,963872585039691799),(1776,74962034928263685993775152),(1777,1139548710609158337),(1778,9150620988537844391975),(1779,1666385741552508947),(1780,233104854622302),(1781,12322888959833657655343),(1782,1396163716999208998),(1783,96718788444595699669393440),(1784,11437247068317056942099),(1785,1819518574713471015),(1786,1004405533456105642),(1787,2914801762269296590870),(1788,1008889885857685537),(1789,222654258888719),(1790,131954280636463),(1791,747786514375139103323181146126),(1792,999917328870563987),(1793,4612194984015461736496),(1794,1824026575072108616),(1795,1080990361251618863),(1797,1837537373954220104),(1798,127005875183751),(1799,6125540256393235927987932551790632),(1800,74962256293718159898493070),(1801,837770148085883052),(1802,9224430507023834407051),(1803,102266863665299),(1804,1914089222441812010),(1805,932341891634380939),(1806,8523413693231168536719),(1807,309521583996843517607345029160),(1808,932341339932188806),(1809,824255500577259655),(1810,623997044324487282614945054891),(1811,1085466478122492072),(1812,132503232192687),(1813,1040432130444902538),(1814,16644055137),(1815,1657386792259280961),(1816,13824811023),(1817,792729753094307879),(1818,10552465403365302730774),(1819,213858702778378),(1820,1049465169229701263),(1821,1013431976714731727),(1822,112443752373287389384572978),(1823,4722789854223926747162),(1824,13872496542763753201720),(1825,16711852243),(1826,1292566082364039194),(1827,37783101250491923128770592),(1828,891425031574052344718489354278),(1829,1612417316439253030),(1830,927841584635559959),(1831,767614100285683728870908674075),(1832,111225898334040836727963696),(1833,2176950012070290743302),(1834,623997044287575755326783602856),(1835,1288129554824822798),(1836,7504798598752546588746912274677800),(1837,166038134448166),(1838,11142099159290017587238),(1839,1139543212648169648),(1840,1085495068646301872),(1841,1139534415682666656),(1842,70126220951324129169359015),(1843,1121528814004240556),(1844,36271058496239748084465688),(1845,1126029113016328365),(1846,11585037196439035723823),(1848,1612380482799722566),(1849,13429788193594314154028),(1850,138554572284001),(1851,492749472607348385689250130003689879191592),(1852,16711999689),(1853,4722848424660931526698),(1854,8855491099955487432747),(1856,1010267275345448851108805279782),(1857,7261399777570449922909246547361830),(1858,82209907541635740633079822),(1859,102266863722662),(1860,12282282007),(1861,75264524651099022461124785),(1862,25390246454815972804149254),(1863,1360130521396797482),(1864,11437801047356919398438),(1865,129205167014042),(1866,67405731853167461009621131),(1867,136345952133207),(1868,1445703312832987150),(1869,38690090848697360352739384),(1870,1139543211842961581),(1871,9335115453624235565211),(1872,14314966166514163875880),(1873,1004408832326475930),(1874,75566903472783638989717650),(1875,122608097312922),(1876,131953543487662),(1878,96768164479022),(1879,3288653839),(1880,2914846787819471519759),(1881,10551929455767185498137),(1882,576512434651791382),(1883,136900943093902),(1886,12214525975),(1887,932341341542989959),(1888,869297544702034070),(1889,106114953109676),(1890,16912490593),(1891,1288129554824822810),(1892,16106922065),(1893,128104380047494),(1894,134702188167317),(1895,128105386942614),(1896,9039909001650465210507),(1897,74054934541520611004530822),(1898,1950110317845626894),(1899,9298239962829606625341),(1900,9298262516566905512115),(1901,76171219020334484220641449),(1902,9298244509318174482601),(1903,139104060407925),(1904,1080994214576505000),(1905,100617461899411),(1906,131954348826798),(1907,76171514195260712253055156),(1908,1035937327380496551),(1909,130304208887976),(1910,13577366650333239713840),(1911,10552240223384739512342),(1912,128646820257835),(1913,623997044287575758625586995374),(1914,14020606428656486285372),(1915,83569393999959),(1916,1139548160853024941),(1917,8634085101539662078048),(1920,8855473089410235818158),(1921,1245217),(1922,10551960980964375732246),(1923,12322934004626561294350),(1925,106114751733806),(1927,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2496832,get4 s2496832 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2496832 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x287e13d81b704ad 0x3dc50f8a29033d 0x264448a821b0f56 0x1dd4204884318ee) (w 0x224c44d8a050db6 0x12343fd883b101a 0x230c00380b51056 0x11ac41586f50faa)) (q (w 0x1bd619880b5101a 0x126c255830311fd 0xd6c30f8227092a 0x2b6c5028bc91b66) (w 0x1e0c36d85db0672 0x3fc20f49919126 0x1eac6408b92883f 0x2d2441e8503083e))) (q (q (w 0x1cdc3b289911086 0x224c3ca86db0eea 0x20ec05a880d08d6 0xcc43fd86f5083f) (w 0x1bd65dc88748663 0x20221d7c3af0231 0x272c1ff480b9016 0x203447e82429323)) (q (w 0xcc405a830d09ca 0x90c00388c28487 0x4cc20f88fc940b 0x90e1988243140a) (w 0x2405cc0b91b45 0x90e49a82430662 0x107c3fd48c39186 0xcc405c88c30486)))) (q (q (q (w 0x90e1fb83c28173 0x2e605a887b0171 0x2102198c43d1581 0x944df43f78172) (w 0x136e26d881c883f 0x70443dc08d137d 0x40c66f84da9187 0xc143344a0592c2)) (q (w 0x13da334c6370a4e 0x28a646884cf120a 0x25f64be8c8d0e59 0x30741b9843708f1) (w 0x1e0c43587611502 0x176c57c8503099e 0x2a9e780880c9473 0x18743c5898f197e))) (q (q (w 0x242c514478b8c6e 0x2b2a560c8d116c2 0x4040044acb8afe 0x15643a285b695f3) (w 0x9643ec47458c6e 0x15f431a4b4584be 0x102429383b50e8a 0x20ec308883d0a06)) (q (w 0x13dc485847908b6 0x133c41f88d109b6 0x1fea3a2c96117ee 0x16dc3a98995199e) (w 0x20fc31b86350afa 0x1d145ed87d5107a 0x11e4080845b0012 0x102429389610902))))) (q (q (q (q (w 0x281426d84f71216 0x184c26788d1107e 0x2fdc308883d0a06 0x27d417147459076) (w 0x26564b0844108ea 0x8140cf85ed0c69 0x1f546768259036e 0x11f4080800904d2)) (q (w 0x1d4c2de825f132a 0x2a04399886b0afa 0x140c3a2837307f2 0x18dc3098611107a) (w 0x102441d852712c2 0x281426d84f71216 0x133c4688bf7107e 0x6740cc8d308bdb))) (q (q (w 0x101c43e8c1f0b56 0x281430b83c10bc6 0x2fdc26784f70846 0x16ae2f688d109b6) (w 0x18dc2bf899f1839 0x16ac23a8c168e8b 0x1d1441e86150bc6 0x258421b84410012)) (q (w 0x242c204883b0a4e 0x2fdc267883f09ee 0x176c50288d109b6 0x2a9a2d5c5ed1086) (w 0x178c3ea8cb50cd2 0x13dc204883b0c2e 0x234427c816509b6 0x281408080090bda)))) (q (q (q (w 0x16ac23e80ff0f56 0x25845fb84cf107e 0x2b9c565883c8cd3 0x16ac23c83730cd2) (w 0x13dc20485ed1086 0x25844688637099e 0x16ae41d883f0a4e 0x17b622c8a830889)) (q (w 0x307c3ea857d0f15 0x2449183c10bc6 0x133c2f6847d0202 0x28e441e86150bb6) (w 0x16ac4828843094a 0x20fc4688b6f140a 0x2fdc4b0883b09b6 0x1fec36a88a88cd3))) (q (q (w 0x32d42de8755125a 0x40400485e30faa 0x242c22c84b908fa 0x20f430a86690812) (w 0x129448288431472 0x18dc26785270b56 0x136c5b7883f1076 0x2814468896117ee)) (q (w 0x2d3c2f58ee68973 0x136c5b7860d1582 0x16ae4b084b91082 0x1ccc334c5250c1d) (w 0x2b9c41e85030afe 0x11e420483730b56 0x2d3c22f845b153a 0x21043068ac11086)))))) (q (q (q (q (q (w 0x136c41f8b6f0972 0x18dc26789611076 0x366c21944b991a2 0x10ac5b78a288867) (w 0x16ae4b084b911a2 0xe1450083e30ef1 0x311426646d593c6 0x27ac5228545179a)) (q (w 0x1cce468842b099e 0x63c3068b271d15 0x29fc2e5803715f6 0x15145e6873306de) (w 0x133c36a8a450a8e 0x16ac50289610856 0x234425c89eb11d6 0x26a4053815a8e67))) (q (q (w 0x17540f781ad034a 0x1d8412382490ff6 0x1e343c18921115a 0xa3412f85db0c3a) (w 0x183417083611082 0x13340cf845f0566 0x16542cb806f0396 0x100c3ea89c90afa)) (q (w 0xf0444c818f0aee 0x3fc00480391246 0x17b423e80db0202 0x18542838b6f179a) (w 0x27ac0b284a50e66 0x20ec2d5884311d6 0x18dc267896117ee 0x12e4468842b140a)))) (q (q (q (w 0x2e34004415b89b6 0xe2c2028057034b 0x56c50284cf1206 0x136a0e5c4db12c2) (w 0x12e60e588d10856 0x16f22d5c60d158d 0x24844c78249116e 0x56c31b87690ece)) (q (w 0x21020e5c1cb0812 0x72c2e885db0c1a 0x2f6c03787d5196a 0x1404284856b13f6) (w 0x2eec0d284370b56 0xe2c41f8843152a 0x56c25c8a05099e 0x133c31e896109b6))) (q (q (w 0x16ac5a485088397 0x12e40ad84cf1776 0x56e4b081cb09b6 0x1f9a0e5c18d1019) (w 0x133c27b44b982b6 0x2de4624456b91a2 0x21ac3b088810a1e 0x140c2db87530eae)) (q (w 0x2b1c2bf883b0a4e 0x15ac204842b107e 0x234431b883d0a12 0x176c25c84db12c2) (w 0x229c0d245ab9082 0x20322f6c9030782 0x22c0c687d313aa 0x18dc01281a5020a))))) (q (q (q (q (w 0x2e3425c815b11a2 0x133c26d838b0902 0x2aca399c16512c2 0x233429087ab0a4a) (w 0x12e431b800917fa 0x258426d8b8d0716 0x1ccc27c4745899e 0x1dd43a283c113f6)) (q (w 0x17443b487610dca 0x2b1c54a8501086e 0x21044b088d1099e 0x1eaa399c83f09b6) (w 0x234417c82f30396 0xfe469541cb8972 0x110406d847905b2 0x133c485842312fa))) (q (q (w 0x32a466f474591a2 0x133c2f187450012 0x32d43ea88d10856 0x1b344c785bd04be) (w 0x72c301877d0ef6 0x258431b84cf09f2 0x1ccc41d85270972 0x210c2ed85ab0812)) (q (w 0x15ac215883f1082 0x18322d5c4db11a2 0x178e4b084db1776 0x1f540d58cb51419) (w 0x133c2928b8519f2 0x20ec41f84b909b6 0xdcc1fc83f50c1e 0x178c306845b08f2)))) (q (q (q (w 0x2a744f584091216 0x258446884cf0b56 0x27b43ea45ab89b6 0x21ac0d081ab0ea6) (w 0xdcc1fc8a810d92 0x149c20484b90c6e 0x136c468842b107e 0x10dc4cd82d68bc7)) (q (w 0x178c240847901b6 0x133c30987fb0536 0x258448081cb0972 0x2a022f1c4db11a2) (w 0x180c3ba886b10ce 0x178c31885d908b6 0x72c4858637099e 0x20f428185ab1202))) (q (q (w 0x2584563883b0a4e 0x10ac41f88410a12 0x2b0426d88d10ad6 0x16ac26d856b084e) (w 0x15ae2d58c1b11a2 0x240c4fb83bf0349 0x240c1ec89f6834b 0x2344267842b0daa)) (q (w 0x16ae26d89610ad6 0x20fc5638a391075 0x129441e85090b56 0x2dbc48288431082) (w 0x23442b5896109b6 0xf8c4818a008b57 0x27146b645e387b2 0x18743c686c98d9a))))))) (q (q (q (q (q (q (w 0x72c50080db0afa 0x116427e85ed08fa 0x133c21585e306e2 0x12e44b084a50c6e) (w 0x15ac48288430bb6 0x178e26d884111a2 0x1d8416b8ad51379 0x180c3be87750d9a)) (q (w 0x1fec14d84fd0396 0x133c1b783e316b6 0x176c25c89610c6e 0x23442b589051086) (w 0x20fc41d852709b6 0x180c364877c8dab 0x18dc26784fd0396 0x11f406d84b911a2))) (q (q (w 0x149c36a837108b2 0x133c2f6883b0a0e 0x15ac48288430bb6 0x16ac2f1883f1082) (w 0x23444b084db16de 0x1eac4ae880c8397 0x12e446882f905e6 0x1b5644a89c48d93)) (q (w 0x149c3fd86c90c06 0xfd441d85071616 0x11f423c8a9501b6 0x72c211890b08b2) (w 0x176c2d585e3107e 0x133c5b789051086 0x25842b588d10c6e 0x72e42084b909b6)))) (q (q (q (w 0x221fac3851209 0x1f54045824f1b26 0xa6c16687fb0492 0x24844d7847d1892) (w 0x1cd421b806f04be 0x1d8c20185cb0e76 0xf641f182c50a1a 0x2b841b885f506e6)) (q (w 0x133c30685d908be 0x140c26d88a70972 0x25840e5860f0a4a 0x16ae468856b120a) (w 0xdc403783e31361 0x11f450484590806 0x248436682d901b6 0x133c0d5850f0e76))) (q (q (w 0x258425c84db0ad6 0x63c07c86f68973 0x172c0cf827d006e 0x25c459d8a370012) (w 0x15ac48284fd02b6 0x136c45384cf179a 0x12e43ea896111a2 0x20ec28185470b56)) (q (w 0x183c5f68525107a 0x136c0e588a7034a 0x18320adc15b12c2 0x24140ad84b99afe) (w 0x234445381a50ad6 0x56e4b084db0396 0x28542bb89230429 0xdc40ce83d907c6))))) (q (q (q (q (w 0x141c306845f0bea 0x133c26d815b0bda 0x15ac48289610396 0x355c2e541a591a2) (w 0xdc210ac3d907c6 0x69410a83e3988a 0x56c26785ed0ad6 0x12e44b081cb09b6)) (q (w 0x15ac482815b0bda 0x23440e5896109b6 0x56e4b084db16de 0x72c0ad8c451215) (w 0x56e468856b09b6 0x27320d2c1a7032d 0x1fba0e5c6110656 0x33f210ac7e31c5e))) (q (q (w 0x374429d851f03c6 0x133e1068bdc8973 0x11e226dc3c5080d 0x56c44943ab8756) (w 0x15de4e387e08ad7 0x16ae323863f10bd 0x21722f1cef51079 0x3ad22f6c63f0c82)) (q (w 0x1b2640e863782b6 0x1bde0bb816f0f59 0x1f0a399cdf9101d 0x59c3d2473582d6) (w 0x5c43cf473b8f7a 0xdac1b684c48e8b 0x17f60ad85fc898b 0x1a060ad81ab0d01)))) (q (q (q (w 0x39ac3aac3dd0f2d 0x16ac430475787b2 0x1d160b587448ec3 0x20323b1cefb1091) (w 0x1f123b3c8410c96 0x5e60bc880f02d6 0x1da618d825f1785 0x2dd23bdc59315d5)) (q (w 0xbf432e477d86d6 0x209c32388248f17 0x2104323883e8f2f 0x1f6c32488468fa7) (w 0x219e18687d503ee 0x2104435c6491071 0x214c323885090fb 0x225646088149127))) (q (q (w 0x1f3244cc7a106bd 0x1d1439d48b78692 0x17b62f687608e77 0x1d1642186451019) (w 0x1d4630785470ea1 0x3b6a3b0ce011949 0x3f457f48c18332 0x234621b8a8a919b)) (q (w 0xe461c881c50a45 0x29c24b0c6e3033d 0x6ac3f7497188b2 0x1c44426497d90a2) (w 0x2eb41b047119cea 0x164c6578a00932b 0x29c44b88ccc9337 0x267e4f4882692e3)))))) (q (q (q (q (q (w 0xb6412f806f1c65 0x22b4366835f02c2 0x2be24d8c15b0dca 0x5724dec2e71912) (w 0x56c0b0415d82b6 0x11b60ad846c82c3 0x57a274c15b09d1 0x56c0b1415f82b6)) (q (w 0x13ae0ad84ea82c7 0x11ba238c15b08e1 0x56c46b446f82b6 0xfbe0ad83ee91af) (w 0x1ada1f9c15b07e5 0x56c4c446b782b6 0x25ee0ad897a9313 0x28ba43cc15b10f1))) (q (q (w 0x56c51649c782b6 0x132e0ad84ca93d3 0x292a4f6c15b1455 0x56c37349f782b6) (w 0x225e0ad88968dcf 0x1a723bfc15b0efd 0x56c3ca469d82b6 0x28060ad8a5a8f2b)) (q (w 0x18e23ccc15b0f31 0x56c579463982b6 0x28360ad8af0940b 0x2aba50ac15b14d1) (w 0x56c03a4a2982b6 0x28ae0ad8aee80eb 0x226a516c15b15b5 0x56c617489b82b6)))) (q (q (q (w 0x28e60ad8ace945f 0x2cfa450c15b1141 0x56c3924a4b82b6 0x1dde0ad87768e4b) (w 0x29da52dc15b1639 0x56c3c94a6982b6 0x29de0ad8dc48f27 0x36ca53fc15b1ba5)) (q (w 0x56c4794a8b82b6 0x299e0ad8a6691e7 0x2a8a553c15b16a9 0x56c7014aa382b6) (w 0x2ace0ad8dd8955f 0x37a2560c15b1bad 0x56c5544acb82b6 0x2b3e0ad8e469553))) (q (q (w 0xa3a3c7c15b0f1d 0x56c73d428f82b6 0x2b6e0ad8c2095ab 0x31a248fc15b123d) (w 0x56c5d54aeb82b6 0x5fe0ad817e95df 0xfc2578c15b1da9 0x56c5d443f182b6)) (q (w 0x19c60ad867095e7 0x38fa218c15b0861 0x56c4714af982b6 0x25e0ad809691c7) (w 0x3a6a465c15b1195 0x56c5584afb82b6 0x22ae0ad88aa9563 0x1a5a343c15b0d0d))))) (q (q (q (q (w 0x56c680469782b6 0x2c760ad8eee95ff 0x3c1238bc15b0e2d 0x56c5494b2782b6) (w 0x268e0ad89a29527 0x297259dc15b1c69 0x56c05a4a5d82b6 0x2e60ad80b8816b)) (q (w 0x2eba235c15b08d5 0x56c5cd4b3f82b6 0x27ce0ad89f296ab 0xfda1c0c15b0701) (w 0x36e46c6415b82b6 0x2d6e0128da087ef 0x1dc5b8c1ab12f5 0x2de612c87d496eb))) (q (q (w 0x208a5c6c71508e1 0x29fc3ef4b9386f6 0x2e6e0178d8a94ff 0x7325d4cdbf12f5) (w 0x22b40b04027804e 0x29e41628d309757 0x2a4253ccb290c1a 0x962216c42d0b7e)) (q (w 0x20aa5d7c2571c72 0x2f5e41d8bbb989e 0x24743f34bed903a 0x29e248ec83b1056) (w 0x2fd253cc9c9128a 0x1c4b88a09128a 0x111450b8cc5000a 0x183c306853b08b6)))) (q (q (q (w 0x13325facb2b09ba 0x311426e8cc50eaa 0x1d566e589eb04fa 0x29e43f38e45154d) (w 0x1eac3fd81250686 0x6340c587c31086 0x2fd46654a799b96 0x14425facb291656)) (q (w 0xdcc292816110fe 0x257c30780770356 0x10ac45387550faa 0x1f9c070883b17ea) (w 0x6340c581650f56 0x1d423aacb2909ba 0x29e43aa8b29128a 0x41c4a28d608eab))) (q (q (w 0x35bc17182e11b1e 0x247243fcc271696 0x24760b086910e6e 0x1f5403b8ba90faa) (w 0x2fd426f840497eb 0x183c1cb85250b8a 0x21fc3f281651656 0xd8412f8755031a)) (q (w 0x2ca4003808f14f2 0x1dc48e8ba897eb 0x237248ec7d512be 0x171448e863b1da2) (w 0x183c30683970a4a 0x5945fa8b291656 0x63443f87e50316 0x97c5a58c270eaa)))))))) (q (q (q (q (q (q (q (w 0x324a46eca7906c2 0x62c46e8003116a 0x25ea46eca79184e 0xb145448077133a) (w 0xd8412f88dd033e 0x63443f87e502ca 0x29e461387d50eaa 0x313c41d47559696)) (q (w 0x1ade35b824691bb 0x20fa3aac9450ea9 0x2ea6421891d8c82 0x28625fac07902c1) (w 0x6844bd4a19804a 0x30064568bf497ef 0x377260bc6131671 0x12743784ab99572))) (q (q (w 0x97c3704497892e 0x97c13486e0893b 0xd746f7849c9837 0x307606d8bf4893b) (w 0xb9260fcce70c19 0x1d7c0d088ad183a 0x1d7e0448c510d76 0x494609886f02bd)) (q (w 0x30761528dac9827 0x16ea080c10112fd 0x1c8c3a984eb07a6 0x40c5da4415882a) (w 0x2246ee497f89c2 0x30866b38190976b 0xb8c23e82c51ae1 0x25464a88ddc985f)))) (q (q (q (w 0x57a614cc290a9d 0x3743304c69824a 0x323603b86b698ff 0x41a649cce71511) (w 0x1ba2652c003000e 0x91265ac44d014e 0x7546034cbb83aa 0x91c05080450032)) (q (w 0x24840b0815f0492 0x330a603c2bb115a 0x78429b4cbf8b2e 0x333e65d8e0e8a6f) (w 0x1b941af8c0706b9 0x44404f815c980f 0x2a34172409f81ba 0x3c240860f075a))) (q (q (w 0xba4199835899b7 0x7bc0fa865f032e 0x92412381a30352 0x58a0fac6e51242) (w 0x22b434e4359823e 0x2d2679c16319cf 0x1b9434e4d018c1e 0x24662b589189a0b)) (q (w 0x28522bcc5990af1 0xd246f74d2783ee 0x90e1eb82429a57 0x15e630883bd0af1) (w 0x22c269bc26910d1 0x3afc7104d4f8382 0x35560b787a49aa7 0x20626b6cb5b020d))))) (q (q (q (q (w 0x18545df4d7f8bb6 0x362e0e18522977f 0x10126c9c61317e1 0x1dec5554da189ea) (w 0x141c2164aab8b26 0x18ec66185c90b96 0xdcc5da442d89be 0x2034327883e9b47)) (q (w 0x36ce28188589b5b 0x21026dfc27b0fa9 0x312c4824dc58c96 0x312e31d863309de) (w 0x312c2cf8b4b1b91 0x20fc40688fb1b8a 0x45a625c80d0c9e 0x312c4214dc59d9a))) (q (q (w 0x1362625c80d0c8a 0x284c201837300de 0x37361ec83c29427 0x67a6e9c2490fa9) (w 0x302c5ec4d199a32 0x25445fa4c0b84ee 0x15c004495180f2 0x37662f386089baf)) (q (w 0x1f526f4cb6106e1 0x38060d08df984ae 0x1fea701c25d0fa9 0x1e842bb4e099b86) (w 0x1e8625d8b8e8aef 0x254226bc17109ad 0x33a4304495181c6 0x23c473146099512)))) (q (q (q (w 0x33366668442971f 0x383e48284f5162d 0x1d9a710c37b12a1 0x1d146d688fb129a) (w 0x15ac58047459896 0x23ee733860e8ecf 0xcbc4f2c90913c9 0xefc02f806f0c72)) (q (w 0x2fe65fc8a509603 0x2fe419682af1601 0xdc41df83e90c4e 0x57a1f4c7450bce) (w 0xfa43064b0180ee 0x9dc3ea823104be 0x172c115850713ae 0x15141d988fb0012))) (q (q (w 0x364c67843e98c1e 0x1faa5fcc5cb14b2 0x17442ea85030536 0x4645268a7f107a) (w 0x10dc05d80b100d6 0x247c3ef406b88fa 0x1c5a625cdff0ffe 0x310403580db18ae)) (q (w 0x17642f38371080a 0xdc31d860d129a 0x1e543b285450a8e 0x312c03787990cd6) (w 0x2fe43ea86391212 0x275c307827707d2 0x97c47d822b0a0e 0x1ae3a283b30b96)))))) (q (q (q (q (q (w 0x179c1b883d919a9 0x1bc035862f0c66 0x1d1431c89091896 0x2fe43ea825f0a8a) (w 0x275c13b860f07d2 0x172c47d822b0a0e 0xfa45fc8c170766 0x23ec2e582770456)) (q (w 0x280c536406b8766 0x184c6fa832f0c66 0x312a1f4c005055a 0xfa431c890900ee) (w 0x9dc12f87450faa 0x172c115850713ae 0xfa61d988fb00d6 0x2fe62e582771559))) (q (q (w 0xcb431984c11169 0xfa45fc82af0c26 0x23ec115806b000a 0x183c2a283b30b96) (w 0xece037898880d7 0x2622035cba700d5 0x339c38b43e98e8a 0x1ae594806a91f7)) (q (w 0x272a5fcc11f1451 0x34141ad4c4b96c2 0x1ae625806a99ab 0x32ba58ecb1d0ff5) (w 0xc26d4c4b8b26 0x2a4226dcb63005e 0x31c22b9c57307ae 0x1d5c3194a9184ee)))) (q (q (q (w 0x1d943ca47578b3e 0x1ac40e4b638ba6 0x16f42b5875298e3 0x32b60db8cac9a0b) (w 0x1432487c90f1bd9 0x7a42a6437986f2 0x2f9e5f388089b27 0x18e43b3898f11a9)) (q (w 0x36b626f881c91ab 0x96a6ffc6411051 0x5c45124e33925e 0x38e63a287989c6b) (w 0x2bc271fc2670ecd 0x2034044869d02d6 0xd8c3e187d50e8a 0xca427884bf0406))) (q (q (w 0x47c4218b830c66 0x2e0e6d6863b1d4e 0x1d14406816b0fa1 0x18ec31984f106c6) (w 0x99c0b58c069c8b 0xd843a2880d0d3a 0x31bc723c7d50112 0x47c18f8e450466)) (q (w 0x1f0c41f8dad0c76 0x80c1158e469c8b 0x18ec3e18e45065a 0x301a722c83f1b5a) (w 0x1a741338e4782ea 0xd92731c745101a 0x1f540448e630316 0x18cc1198eeb18de))))) (q (q (q (q (w 0x18ec41f8e45097e 0x67430c8b831b5a 0x1a8c50043658332 0x35ec24f83608d47) (w 0xd8a24fcceb0c76 0x25742714b838316 0x398e2838c8a9c8b 0x18e2733c7450f1d)) (q (w 0x12f427c4e6b8e0a 0x31ba478c8f11cdf 0x18e273ac20304ea 0x15ac5304e7b8e92) (w 0x3a530c57f0c82 0x9c12b4e7f831a 0x2f4156402784b2 0x3a2e21084ea817b))) (q (q (w 0x183a71fc64f1c7d 0x179c4854e9b8a2e 0x3afa753c4f70c62 0x1bc5784eab838a) (w 0x6742f48ca09d6b 0x3aee1398eec9d73 0x36526a9cd5304b9 0x2b12766c6131492)) (q (w 0x6244784ac583be 0x3b561668e489da3 0x171c12f85251109 0xbe444b48858b96) (w 0xee01d812a912f 0xca25cacb950809 0x1f82448c32b1122 0x2ba44824215842a)))) (q (q (q (w 0x141c45a81ca9db7 0x231c40641cb92be 0xf1c1dc48c78e8a 0x4c0f989a88773) (w 0x28a40af831b0082 0x280447a87990cd6 0x121424586f08637 0x1b6c3ba891492bf)) (q (w 0x3bb66e587f2922b 0x296a777cce702bd 0x399a257c643095e 0x5f61a8817d066e) (w 0xdec5c6cb8d0f31 0x89415f89a89ccf 0x27c08881dd001a 0x360b0811306be))) (q (q (w 0x1e2a04fc5db0f25 0xd741ad826b04de 0xafe1b1874483bb 0x1e2e26e89711539) (w 0x1f2a4b8c16b0f0d 0x97c3b34ef582d6 0x36006835a9df7 0x21e277ec7451401)) (q (w 0x1cd44064eff82d6 0x157e73d855e8e6b 0x1fd273dc3a908e1 0x231a780c80505e6) (w 0x1a72463c7fb0e6a 0x684782c2491242 0x3c361a488429e13 0x1a72788c3d30b19))))))) (q (q (q (q (q (q (w 0x3c416d4a6f94de 0x174c4d78efc9e27 0x3c5e13b87d49e2b 0x3c660cc859f1301) (w 0x91250ac29b1429 0x23dc339424584ce 0x2712339c29b154e 0x124c07284711222)) (q (w 0xcd4729815e91ef 0x22b407682e905de 0x1a744c487670f1e 0x1972488c3510e8a) (w 0x56471b83190666 0x3a864d28ea0954f 0x269c5538a290dce 0xd443a2869d0cda))) (q (q (w 0xf04108857a934f 0x3c461138f10954f 0x3c6e03f8085134d 0xd7c488833505de) (w 0x1d142b586db06ba 0x2cc5b44f1d86a2 0x3c7e0c484f896d3 0x3c8625f818909f5)) (q (w 0x22c227ac4f506c5 0x3c8e107825903c6 0x18c4792ca491be9 0x90e02b82429e4f) (w 0xfca5b6cb6d09d5 0x1dc4bd4f298112 0x3cb60f483609e57 0x1c44797c0970fa9)))) (q (q (q (w 0x3cce083895d1e63 0x24f46b88e55152a 0x8ac047809300a6 0x67c1b08ceb184e) (w 0xa8c154860d0a2a 0x36c4c44093804a 0x315c3a2806f1e6b 0x389c12b4f378126)) (q (w 0x367a713c2a3143e 0x1a543068ed9146a 0x3cdc16e820d1c4e 0x140c5b14a358116) (w 0x2aa62078aa896c7 0x3cde31e832104b9 0x31545ad807b07a9 0x20e262acf0f0546))) (q (q (w 0x23ec6e58f39987a 0x64279dc6f70faa 0xd841b18ee11d3e 0x138a74fcdcb1d46) (w 0x1df279eca031b3a 0x28a2116cf3d045a 0x35ac08f8f3d8e8a 0x3a7c0ca822d17c6)) (q (w 0x67c2838c790dee 0x183c6cf85490a82 0x40c64c80db0c1a 0x35c6cd8c550c76) (w 0xaa478780fb06da 0xd940cf422d8546 0x183c6cf85490a8a 0xa8c1b6822d0c1a))))) (q (q (q (q (w 0x31e674e8364845b 0x59439d8acd02c5 0x1f543358c530112 0xdbc06b87450f32) (w 0x67c6d6851515a2 0xa8c154890518f2 0x2b3631d80fb01b6 0x3a764908dfd10d1)) (q (w 0x141c37c869d03da 0x183c26f85430a8e 0x58a79fc7d50e8a 0x1d1403b8ce71176) (w 0x1f5479f819f0416 0xa8c62a863b01b6 0x150c2838b0a9177 0x3a8c1b7819f0786))) (q (q (w 0x62c30681311b3e 0xaa445d887f06c6 0x183c26f810301f6 0x3c3c62a822d159a) (w 0x381c55743c38546 0x22ee427885510a2 0x19043db8e21106d 0x22ec41f84131156)) (q (w 0xd8c6d681650faa 0x1d1462948ab90fe 0x137c0b2881d1177 0x13fc20488dc955f) (w 0x22439d882b097a 0x1c1c557881d1176 0x22ac3a287990faa 0x14941e185090a46)))) (q (q (q (w 0x36c26f8acd0c1e 0xb408180fb05ba 0xf0e1168c551e1e 0x367a0b9c1730e65) (w 0xf6c1b7860d17c6 0x12942048401078a 0x326441c89e91136 0x138c07d86f7005a)) (q (w 0x1cce78781030786 0x1c42455c9331089 0x36c3a2887f1e76 0x3154787810301f6) (w 0x3bdc41548dd8786 0x18342ec85d31156 0x23743ca87330eca 0x3ec08183c3051a))) (q (q (w 0x29c23747339e1e 0x28a403e87130256 0x190c52e87951312 0x210c5b084c8814f) (w 0x138c3998507045a 0x13261e18f0f0206 0x20ac41c848f014d 0xc3426480a78f56)) (q (w 0xf0c37b800b01b6 0x1f54787810301f6 0x130409844c998aa 0x210a399cb47161a) (w 0x2c06d830d014e 0x3ec3ea86f70206 0x150c284819f0e66 0xf0c26485230a42)))))) (q (q (q (q (q (w 0xa8c1548c55045a 0x29e787802d05ba 0x2b9c45d89991039 0xf0e133880c845b) (w 0x29c07d86f70459 0x36c7878c99005a 0x132479b87d48993 0x29c7878c9905ba)) (q (w 0x1cce49783608993 0x25a46ec711012d 0x24ce3ea8839187a 0x1ccc07d810310fe) (w 0x13261518f0f0992 0x67c5968d1717e5 0x62c098893500f6 0xaa443f836106c6))) (q (q (w 0x40c07d82dd0546 0x13240538f0f005a 0x13f41f0806c90ff 0x6640b2873b1446) (w 0xc8c3ea8b2d045a 0xaa431e8f370a46 0x326416e80db0546 0x1324053802d01f6)) (q (w 0xf862848f0f10fe 0x2032511cb611215 0x184c61b4a5d8f1e 0x24d41f04aaf8976) (w 0xf860538ae7014e 0x8b40b28e6f0e75 0x183c2a28f370faa 0x3ec64c82dd01b6)))) (q (q (q (w 0xf84787887f005a 0xfa2053c4c9014e 0x834713422d80ee 0xfa630a8c5c87c3) (w 0x1f22264cc491079 0x132441d487f9892 0x2c2e77e8acd935e 0xa34586c60d0bb2)) (q (w 0x151c0cf820907d2 0x2ca43a885070c1e 0x29c1f083e98546 0x27e4424475185ba) (w 0xb7434a893493f3 0x2cb261ec7d5014e 0x28d44b2825503d2 0x8343a882dd0c1e))) (q (q (w 0x1f5461e8a35814e 0x20d40978734987b 0x31260b28363014e 0x179c30781eb1631) (w 0x2c660b2873b0c1a 0x53c19683e718cd 0x2c1425f812f17c6 0xa8c3098c491632)) (q (w 0x5941b18751014e 0x1a421984fe960b 0x1a609784bd029e 0x1a439d8b910c19) (w 0x2e460b2854903d6 0x17641c985011e29 0x1a439d80ff0c1a 0x183c5c88b2d0a82))))) (q (q (q (q (w 0xc16e828d160a 0x5941b18751014e 0x1a60b2836318ae 0x14060a787850981) (w 0x2a140f483611615 0xa8c14685a3033e 0x168e307860d0bb2 0x47c3c2c3611e79)) (q (w 0x319c2d3832d0466 0x184c03480db0b46 0x16645de45a38ea2 0x183c5f185a3168e) (w 0x168e151860d0bce 0x1e1630781e90f09 0x2c1641f8b9d1071 0x25a585c0db1e79))) (q (q (w 0x207c5858b918c9a 0x8dc12f8b05104a 0x47c0268785033e 0x149403480db065a) (w 0x183431584a50c1e 0xa8c3a88c3d0b46 0x8b211bc0a70c26 0xc7c41a81e906c2)) (q (w 0x29c06d860f046e 0x23ea116c069187a 0x1a461e823781b6 0x8b611687510e22) (w 0x1e1640a8ed706b9 0x1efc4148d2b1011 0x31443c24835904a 0x21b44c786db106a)))) (q (q (q (w 0x1e1606d8b3b0d26 0x2c1642f82671031 0x209245dc0db1175 0x14943c288bb18ca) (w 0x10cc54e47858c1e 0x3b643a8895d020e 0x8b43068d9f06de 0x10ce15480a70006)) (q (w 0x1a43a887851879 0x3a52034c4330e8a 0x1a42318a5f025e 0x29c3068d9f1db2) (w 0x168c034c22d0ea2 0x67c1b2863c8867 0x10cc482860f0a92 0xa8c11680690c26))) (q (q (w 0x33bc30640698ea2 0x1b4c6a38848845b 0x183476c84f886cb 0x10ce0348c5709be) (w 0x140458c45a382ca 0x824027819f0b46 0xd8c05382a3063e 0x24040bc450182ca)) (q (w 0x594309832d025e 0x29c1b185010866 0x27ea219c16500d2 0x2cb47998c151846) (w 0xc307836103d2 0x24c39980690ea2 0xaa415182dd014e 0x140673f89348127))))))))) (q (q (q (q (q (q (q (q (w 0x184c1ea8b030322 0xd8403d836306c2 0x41c5b789048b47 0x168c26f895d1d4e) (w 0xaa439980930c26 0x1a405380030546 0xeb44678da08127 0x13dc31589050a92)) (q (w 0x2d84480860f1216 0x41a2d1c4df0c1a 0xc34a800f09c2 0x1d4404985a30c7a) (w 0xb7405380690546 0x8da034c6130552 0x24c3ea87450866 0x3942034c069146a))) (q (q (w 0x210c41e883f04ce 0x3a4a053c4df0e22 0x18ec109823793a2 0x145c2b58753014e) (w 0x19c429282e51966 0xa8c26f87110faa 0x2cb2053c60f00d2 0x8340458d7912ca)) (q (w 0x2f640cf40a7814e 0xa8c106808b09a2 0x2c32053c0a707d2 0xfdc0e18c2711c2) (w 0x1a414683e907c2 0x70c65942138c76 0xb921f0c2a30d2a 0x10ce4e183e980d2)))) (q (q (q (w 0x27bc1a744d180d2 0x20d440687d50112 0x1d142b5869d0db6 0x371430645a38faa) (w 0x1a42d181650e76 0x210c48e869c8b47 0x47c3ea807715e2 0x168c1b1832d02ca)) (q (w 0x1b8c10480a70c76 0x29e10983e109a2 0xa8c0cf8b4b0865 0x38ac172420980d2) (w 0x1a46138e55014e 0x29e67581990552 0x29c4aa8ceb1e5d 0x8cc74f8c74814f))) (q (q (w 0x3c0cc82a306c2 0x1f52053c0a719d6 0x36c049895711f6 0x272400786f71d82) (w 0x29c151819f1af6 0x29e1078d968127 0x127c49d8d610011 0x18ec49c82e31536)) (q (w 0x3a2c41940938126 0x1b4c246872309c2 0x251456089e90ad6 0x1294324836302ca) (w 0x27a2109c63b0c66 0x192407d810319ca 0x12941b182e502ca 0xf8631d82e113b6))))) (q (q (q (q (w 0x22c219c6d316d9 0x19241f08009141e 0xd8412f81650afa 0xb146ad83631b82) (w 0x276c2528213128a 0x251441f863b05c2 0xb243158cf487c3 0xb8c0c880b3015a)) (q (w 0x2ce00482a51dc6 0xf6c53a86d31231 0x97c324836b07be 0xf8412881c30382) (w 0x35ec0cf894506c2 0x3082268c2130afa 0x2a9c271805102a2 0xb1c28388a313a2))) (q (q (w 0x6422d1c63b0c62 0x18ac1648147022a 0x10ca08ac2e30b46 0x276c28384a5154e) (w 0x18ec26885a7022a 0x70c12f81650c92 0x7044a2824d0166 0x67c1b1836107c2)) (q (w 0x51e109857d1af6 0x129455386d314b5 0x18ec08a89db0a0e 0x3004412411582ca) (w 0xb8c53a869d01b6 0x169c162836b07b6 0x51c08a8d5b0dfa 0x70c12682510166)))) (q (q (q (w 0x5944a283e10382 0x18ec0cf836306c2 0x33ac1098d7b0c92 0x38c41b40b39082) (w 0x201c63487ce822b 0x84e0718160828f 0x138441583e18f56 0x283c2848d448867)) (q (w 0x134a268c1c3183e 0x1e544c78765098e 0x97c1268c4d0c72 0x141c059884112ae) (w 0x2514162860d06c2 0xb941718c09051a 0x131e41c8ceb0c76 0x20ec31c898f13b1))) (q (q (w 0x97c41c884112ae 0x2ec456545a384fa 0x1c4449f89f91a06 0x296c44d8c8f147a) (w 0x97c41f84210e22 0x18ae0b2827d1072 0x18ac27087110d91 0x59426380db04fa)) (q (w 0x168e1b085a3174e 0x24268808b09c5 0x131c0cd86b101fe 0x70c1f6827d1b82) (w 0x23cc6b9462b8b46 0x33646ce86d30e4a 0x20e44208ce50aa6 0x15bc317860d0a4a)))))) (q (q (q (q (q (w 0x26fc4b185230ac6 0x32946b68c99005a 0x66c049863b020e 0xb1413e825f1b82) (w 0x594263862b1b5e 0x158e2d181c307da 0x14c262804b02a1 0x24059855309a2)) (q (w 0x11dc0818963183e 0xb0c31581910ac6 0xfb46d78dc104fa 0x20e426385a30386) (w 0x384a059c3630336 0x2ce0598ceb0126 0x67c3ea8b4b11b9 0x372c49944778166))) (q (q (w 0x20fc61384770166 0x2cc3ea88391722 0xb8c1468a6688ef 0x38b404b44c581b6) (w 0x1f5423b8839098f 0x131c3ea44778166 0x25a263cdcb1072 0x131c04bc8391d8a)) (q (w 0x1ff2268c0b30faa 0x158e3ed88670c92 0x11de23b80b31dc9 0x15fc40944d189a2) (w 0x16f42db8b0504ce 0x104c6ee456f8e8a 0x14de1d285368b47 0x34045a78b6f18c5)))) (q (q (q (w 0x2d401581c304a2 0x1bf45018be28c57 0xcac01689bb080e 0x356c10682c50012) (w 0x2da4458825d04b6 0x19c612d892f0c26 0x24f44ed81451af9 0x32ba34ac6131b8e)) (q (w 0x1b8e43284030dfa 0x280c5f183db18cd 0x24bc162832b0dc6 0x39d41078ca104b6) (w 0x343447946e38c26 0x14243f8892915fa 0x38cc12f82791d72 0x35ba399c7e904b6))) (q (q (w 0xb941718ceb036e 0x6dc16283068ea3 0x2d417282e30c1a 0x67c0db8ac8860f) (w 0x3b9c2f5862a8f0b 0x2d40e1860d049a 0x20d660f8cf08c57 0x24ba315c0b50c56)) (q (w 0x2d4315860d0bd2 0xc1e183881d06c2 0xf5e20383d70809 0x18ae42487d712f5) (w 0x32944818cc91529 0x15c315895d0c1a 0x36c1b18165011e 0x219e037802b0342))))) (q (q (q (q (w 0x228e1b08ea919e1 0x84a45dcddf1e55 0x84e3cf87c100ee 0x2092183c3071e5d) (w 0x1f4c18348cf9bfe 0x179c71d883891bb 0x189e31e860d0c4e 0x238c0fb8b491045)) (q (w 0x12a45c18c5900ee 0x59431387f7103e 0x193446e87d506c6 0x3722254c307107e) (w 0x2e9c678462799d6 0xd2c31384a8903f 0xdac1e2434b91ba 0x1442254ca8d170a))) (q (q (w 0x27dc34887370cd2 0x36c128840506e6 0x17ac17183611216 0x21540d0860d1956) (w 0x5ec60f8b830f9e 0x201c7738b830f9e 0x5ee388895d0f6e 0x70c1f68c1f0fb9)) (q (w 0x228a0bdc23902f6 0x1a4c48482490342 0x5940c58077028e 0x5ec3ea836304d2) (w 0x19041a58711119e 0x5ee18388dd107e 0x5ec1b18a7906fd 0x210c31f8840860f)))) (q (q (q (w 0x23ea183c3070697 0xb9406d836302ca 0x17146154307860e 0xa941628d4b1512) (w 0x15945c342a585ba 0x2ca455647dd8806 0xa966398361054a 0x19ac109cc690425)) (q (w 0x1f7246ec2490d72 0x171c45d88dd00de 0x289c36c8ee916b2 0x5940c6818b149e) (w 0x18f43ea825f11d6 0x2d44aa842b0342 0x159453e47dd854a 0x172c36c83ff07b6))) (q (q (w 0x255421587dd1cc2 0x18f418382a5016a 0x377a152c17b0faa 0x2d2109c1610426) (w 0x2724152430792aa 0x5ec26382a582f6 0x131e48289ea87ff 0x20ac3d584931425)) (q (w 0x15e02b842b1082 0x1fec03b87471079 0x2402b8403076a 0x33ea02bc42b0faa) (w 0x97c02b8007011e 0xe1c1c285cd0afa 0xdac53e83ad15d2 0x298c4808165098e))))))) (q (q (q (q (q (q (w 0x372c5a483ff0856 0x15e40e817b054a 0x15a047c4c51451 0x134202bc17b128a) (w 0x24d202bc0571b5a 0xa9602b817b8126 0xc9c28c8a210011 0x8ac30788671b4a)) (q (w 0xb8417181c7050a 0x1ee1b0807b1de6 0xc9a1c2c2a51e61 0xb841b0824d17f2) (w 0x33ac3a8820901b6 0x1c441b18165070a 0x15c04982a5060e 0x41c67f8b4e8413))) (q (q (w 0x17ac1268da5045a 0x70c0cf83610bd2 0xb840db860d0382 0x2574675875100d2) (w 0x93c33882de820f 0x35bc0cf8dc71316 0x184c73a836104f2 0x2d43cb80b50bda)) (q (w 0x8246d68057020e 0x36b43e980b4854b 0x24d403d43078412 0x25ec08a87b680f7) (w 0x68412f8077123a 0x1ec03482e506c2 0x5944ae87d509ca 0x3bca03dc93506c6)))) (q (q (q (w 0x1ec063822d152a 0xc1c49a82a5119e 0x1ee1048dad00ae 0xb8408ac5191519) (w 0x30bc23c8cff00d2 0x31c116860f0c1a 0x38c4194385926a 0x1dc35d897b0f66)) (q (w 0x13dc204836104be 0x17d4307845f0a4a 0x5944ae87d51dca 0x24d430681a106c6) (w 0xc1c1c2807b054a 0x1ee02b82091b5a 0x1ec104c3e905c1 0x3caa03dc057060e))) (q (q (w 0xb8c0d082a581b6 0xd84151825f05c2 0x1f544e48c27033e 0x251403d805702ca) (w 0x204202bc36300f6 0x1ee3a2881316c6 0x13a2183c19d182d 0x4ec01d4385891a)) (q (w 0x2fd404c80a101de 0x173201dca9900f2 0x6f4104413b8a8e 0xfa62688744837b) (w 0x31c21ffc6130c61 0x1d543a2445f9b96 0x131e3088cc6898b 0x3aca268c6151939))))) (q (q (q (q (w 0x1914599416782ce 0x15963278dee8a8f 0x2e2322c64d1d15 0x193420a40b98c92) (w 0x19c6325871a882b 0x388235dc6111585 0x137427e46d982de 0x1d1e0b58c128e37)) (q (w 0x2ac23a8c2f911ed 0x184c4ca47558c82 0x1276327849c8f2f 0x2d52327c4651cf5) (w 0x19442fe47dd8ca2 0x16ae2d588ca8bfb 0x1fba325c64b1109 0x1d141ae46518e66))) (q (q (w 0x21b436d873386a2 0x83c12c483382c2 0x2e62fb80b890cf 0x2bea3abc6110ead) (w 0x18fc04f46478c8e 0x22163268b3e813f 0x312a45dc6111335 0x184455548cb8c22)) (q (w 0x23763098f26919f 0x336a470c74515d5 0x17dc2d548e381fe 0x6e604681b88b57) (w 0x21964328b970805 0x13e21a0c3411809 0x2cc79748eb8316 0x21ae420886b016a)))) (q (q (q (w 0x18da479c413107d 0x23de41587ab01c6 0x13740c6816500ae 0x24061a5886b016a) (w 0xfac3e98e0f1a35 0x240e480886b00ae 0x1f5448cc0db17ed 0x251412f82e305c2)) (q (w 0x67a494c36113b6 0x13c477c89291392 0x240443581650c76 0x24ce49b886a9253) (w 0x1f5410989e50d25 0x251412f8d631273 0x2724499819f06c2 0x62c0c681651df2))) (q (q (w 0x24ce481890110d6 0x2466171891905c1 0x27d425b8edb15c1 0x59449c8c1d1232) (w 0x240c435818b031a 0x97c3ea86131252 0x24cc6f183610b82 0x2724613819f1202)) (q (w 0x25ea480c7d3128a 0x240e06d87d504d2 0x13740c6816511ed 0x15c4358901016a) (w 0x1f5205ac05700f2 0x2d41b1486b97b2 0x24060b487c2816b 0x20ac41f8f071075)))))) (q (q (q (q (q (w 0x24a6597819e9233 0x92469881a10411 0x33ac1b087d504be 0x24ce0cc819d016a) (w 0x25743db84130db1 0x19043268057109a 0x1ae438389188db3 0x142c23280571266)) (q (w 0x24e620980569267 0x363c0f183a30509 0x8241b086131d82 0x372405a43a3816a) (w 0x258e0cd8af6927f 0x14443ea85b30491 0x66c67881a1036e 0x248439b83a3127e))) (q (q (w 0x24e462787090e06 0x15c1bd846512ba 0x1f543eb82488b67 0x24d467881a1036e) (w 0x351c62787091242 0x66c1f4805707d6 0x16cc05a864d1b92 0x4422d9c9330db2)) (q (w 0x1b3c37783090912 0x311c33e81970182 0x210a031c06300ca 0x6dc3ea43098c82) (w 0x6840cf82490913 0xe8c349890919e2 0x1b3e0b2846502c2 0x1b6642289351a75)))) (q (q (q (w 0x1b3c67882690911 0xe8c69d87af01c6 0xfa436c46cf88ca 0x67c32686cf12ba) (w 0xc241b180b5174e 0x22d452c43098b66 0x57a36cc93d0d9f 0x47c12486b90cd6)) (q (w 0x2d4104893d0342 0x193441c470982ca 0x1f5c4ae82128faf 0x68412486b90cd6) (w 0x97c115870919e2 0x4e467583610faa 0xafc0b2819d08ca 0x361c08842138612))) (q (q (w 0xc6414982b50cc2 0x30c07181250676 0x12b40d08dd28187 0x18c06188070412) (w 0x264018806500c2 0x1a0c33c89090136 0x1a4c1be837511ea 0x5844a8868f0d22)) (q (w 0x1edc07184131836 0x84c426885512ba 0xb2c2d982bf02ca 0x2d42fb805706a2) (w 0x1202018c6410c9a 0x68426e81071206 0x1b3a030c0b50412 0xdc449e860f0a82))))) (q (q (q (q (w 0xd845578b610456 0x82441b83a319d6 0xeb408a4063816a 0x18c30780610137) (w 0x8240b286410322 0x24d43884061816a 0x186030895d07d2 0x18e05a89631b91)) (q (w 0x1f545a488d3108d 0xd8412f806319d6 0x1ff463486931212 0x59432683e90e22) (w 0x18e09c803100c2 0x2e9c678809b15c1 0x2d45b084dd0c1e 0xc4030882b0137))) (q (q (w 0x11e2061c0630272 0x104c4a983731aea 0x20dc40384dd024a 0x59403080630186) (w 0x190409c805707d6 0x15a018c3630062 0xc641f803100f2 0x18e12f82751ba5)) (q (w 0x30e3e786410f95 0x2e9c05a41159706 0x67c0f3860e8427 0x62c3e78213016a) (w 0xa4e1b186410062 0x38c3e080610135 0xd843ea825f1bee 0x1f3c03c829319d6)))) (q (q (q (w 0x15c4ae818b0f3e 0xd8c0b281a10062 0x19dc03340618c82 0x2641f783cd007a) (w 0x37c06e867b0e0e 0x1f5431586b9007b 0x67c10e8ceb00c6 0xd8403c825f03c6)) (q (w 0x84c0c38d470f5a 0x193403087110f8a 0x684018805707d6 0x37da030c36302ca) (w 0x18c3ea86b9007a 0x78c0cf821d19d6 0x1e4109836104be 0x1ecc42487110822))) (q (q (w 0x1843e581870316 0x15c0d0836302ca 0x824743403d8062 0x84c6784061816a) (w 0xf4104871100c7 0x8240314067816a 0xc408a80b5007a 0x18dc02b403180ce)) (q (w 0xf61b181650062 0xf406d88df05c5 0xd0c047403d816a 0x1f2c401885f18b6) (w 0xd8c0c581650062 0x19e79a8c0880c7 0xc43ea86690ebd 0x18c60d841302ca)))))))) (q (q (q (q (q (q (w 0x15c1b1803d016a 0x594018807900ce 0xf602b803d06c6 0x2d6c291856d137d) (w 0x19e10586f880c7 0x20fa04cc60f0169 0x924444875318a2 0x26429281a10062)) (q (w 0x8240e187d500ee 0x97c02b80b5007a 0x127c083409986c2 0x26401e80b51de6) (w 0x67c6758d30807b 0x26605a8963174e 0x67c1ea8ceb0db1 0x82430681e30bd2))) (q (q (w 0xf45c183610132 0x13c449a4099816a 0x78c0e18ee10c66 0x2d410483630c26) (w 0x3c1204cc099007a 0x1f5412f803100ee 0x184142409b8342 0x18604c89630136)) (q (w 0x18404dcceb127d 0xd8401e809912c6 0xd844b1809a807b 0x5ea030c0311e5e) (w 0x228a030c061007a 0x3cba04cc0b50412 0xb4031409b8062 0x82431e8c031932)))) (q (q (q (w 0x2d40e18daf1812 0x18460f8ee680c7 0x26c01e80b300c6 0x1b22083c0b50412) (w 0xb8c1b1816501b6 0x41c03080311956 0x2d401e80b300c6 0x18e02b83eb0136)) (q (w 0x352a04dce6b1e0d 0x66c4c480db1852 0x18401880b51dce 0x1e404d882d0167) (w 0xf40188849108a 0x38c3d7410780ae 0x20bc0188a3d1312 0x18e434b87051776))) (q (q (w 0x41c36980310166 0x15c03c805707d6 0x26c05987f8820f 0x1e43ff88030062) (w 0xf423b810700ae 0x1847728cb28167 0x41e05a80b30412 0x21346a387631371)) (q (w 0x327c3078525173a 0x67c1b08d8904be 0x20fc6758ae7036e 0x18c0308107041a) (w 0xf4049805707d6 0x2cc104860d0bb2 0x24ba01ecd4d016a 0x2d404c83ed183e))))) (q (q (q (q (w 0x70c7974061807a 0xf6018803d00c2 0xf405a8dcb012d 0x15a030c03d110e) (w 0x2d4262816505fe 0x1841b1827d0faa 0x3c241724057807a 0x9f43ea807700ae)) (q (w 0xd8c05a84c504be 0xf61b0803d00c2 0x1dc71c870717d9 0x18677b888a80af) (w 0x3c8a031c8771081 0x276c0cf409393a6 0x24e0498c8a812f 0x274c04ccda704b1))) (q (q (w 0x1eac07087e68167 0x4cc0268152816b 0xc14402404d826e 0x78c46041078f46) (w 0x7a45f741158392 0xbe4420413397ca 0x6de53b87fa82f7 0x2ce31d80b30df1)) (q (w 0x4da0e4c0e10d0d 0x81412e420b80a6 0x1c0484213937e 0x104452d4293800a) (w 0x3fc6dc42ff82ee 0x5e2184c4dd001e 0x1f7a1a1c165029e 0xbcc42e43759e02)))) (q (q (q (w 0x151a1bec7ef102a 0x3e405f43a385e6 0x1eec1a4880681f3 0x82c0a843cd92d2) (w 0x1340a6420b8096 0xf561bd846c809b 0xfa637b8a3d0069 0x22236c42b1245)) (q (w 0x1faa23bcee30d62 0x9ec09d449f81e2 0x12b62928e708277 0x13a4445840d1c15) (w 0x16ce10f86ac8adb 0x18ae18c8317008a 0x2e9233bc27b1959 0x19ee13081ef066a))) (q (q (w 0x53419584630d69 0x1ad62ed8a608d5b 0x63a259c3d30965 0x18a452246cf9ace) (w 0x129454546d98b8e 0xec42e2854e8e13 0x207470489528ebf 0x13e40b2840911d6)) (q (w 0x1d7c307476389ee 0x1f040e18cf08f83 0x6741b785f30332 0x3c7440147c1850e) (w 0x8542de8825102a 0x183c2928639131e 0x594204825f0f82 0x108c0ce836f0be6)))))) (q (q (q (q (q (w 0x18d427c8be30e8a 0x8cc319863b09ee 0x148c3f28bf6842b 0xdcc3af807715c2) (w 0x9d43b1860f0faa 0x17cc10a803d031a 0x67412f836f0846 0x14245f186350332)) (q (w 0x13dc27c81650c22 0x85611986330c76 0x6641d88b6519b1 0x22643f281348847) (w 0x2c7209ac7450aee 0x1b3409a81890752 0x1d1434e86e5115a 0x2c7c54a81a104ea))) (q (q (w 0x2f8c0cc825f0a3e 0x116c0b286110a12 0x18d410a84231bb2 0x18ec27b84f919c6) (w 0x266209ac2330c66 0x6dc0378bdd0006 0x1d8e0b2818916d6 0x5943b188991019)) (q (w 0xfe45ee47638e8a 0x22b43b1847914d6 0x9d43a2869d0dca 0x18445f1822b04be) (w 0x3764231845b06da 0x338c31a82150846 0x18cc31d84f709f2 0x4d46f081350466)))) (q (q (q (w 0x37643088be304be 0x13dc31a82150846 0x4d611986330c76 0x204c3f689d510b1) (w 0x118e30785f287f3 0x854211819d026a 0x18d4319863b09ee 0x67423141358466)) (q (w 0x20446c0881688c7 0x15ac3ba8767102a 0x2e8440b47638e8a 0x1f063a288151022) (w 0x14ac2948d1f10b1 0x1f162de85bb0a4e 0xc143e581890f65 0x5f642e880302fa))) (q (q (w 0x214c33185810a61 0x16ec3e281e1109e 0x1e3c15d817d0b7a 0x18e44c787630f82) (w 0x239c23184491bb2 0x4d401e8745050e 0x87412f82150846 0x142431a85d917c6)) (q (w 0x13e40b284090c22 0x8cc319863b09ee 0x1f545388056826b 0x6841528d5880af) (w 0x1f5402b851f150e 0x10bc215845b1bb2 0x33142e2827704fe 0x18d40ce825f026a))))) (q (q (q (q (w 0x59420486110a12 0x18cc31d84f709f2 0x12dc66940578466 0x1f5209ac0570976) (w 0x1f9c1d48f0316ea 0x1d14018827512ba 0x29f440e403184be 0x227c286837b1b5a)) (q (w 0x119429280310c72 0x15141d6875f0976 0x20ec2818199120a 0xc602b883d026a) (w 0xeb40188b531055 0xc602b84b7120a 0x24142a085070ae9 0x8cc11580310c22))) (q (q (w 0x3182018c60f00ae 0x29ec38141358afe 0x2464307837b0a06 0x5f64158a851076) (w 0x2b440be8c37033d 0x18ec03c84dd174e 0x2c920bec4df103a 0x2d2c50b819f00ae)) (q (w 0x241a02bc60d0bce 0x20ea10ac63b031a 0x1e4415809b1cf2 0x20f40be82150e8a) (w 0x20fc26f881d168e 0x26e26e8ba700ae 0x1d4c2998e2f1019 0x183c380852503d2)))) (q (q (w 0x26c0cf8a851232 0x137402b883f00f2 0x15e5d384df103a 0x1e3c33c866b0075) (w 0x1d1c01dc6390f32 0x1e4415841304e6 0x2d5c0188b248137 0x36c1d487811b1a)) (q (w 0x12fc31d81b702c2 0x137427884ef096e 0x1e404d883f19ce 0x137c40e874509ba) (w 0x12fc39a880d0f86 0x137 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(6,435608955239042172246866945141269950808074),(7,123160269013145),(15,109962438303881),(19,8486322025807343861928),(24,1139547610023338157),(26,15033663521),(29,316938947145468840460836798496),(30,1581239),(38,8117405149934361149586),(43,9335174021314273575065),(48,106391080512799859534331936),(49,136349642924089),(51,71032730835096759883374730),(52,1121499123834839191),(53,1139547611097325760),(58,1504258905759932423),(61,8634112159971266789426),(71,6752084824719307833370),(73,75566534713555744942579881),(74,117659959230615),(75,9335178522162168692904),(76,623997346519053198422153969806),(77,9335065933823570608281),(79,68727597793372),(83,1062978719843836079),(85,127242468005662085500534803),(89,623994324019996187068288327850),(90,12215058455),(92,8486502173637977514081),(94,116010692018355),(97,1135039057962737692),(99,118210050842771),(122,118477903405421912725274630),(124,64987511238522682488291475),(128,999917329071923347),(131,9150422813657874776121),(132,13577312604388663763017),(133,12322934001327489499150),(138,623994626214580098034163835014),(145,224852074258438),(149,2139948428184489377798),(153,1040455770481967273),(154,13577366650333239771216),(157,1121528812326477993),(163,86447494099214436525146126),(173,74961887318280646809354337),(174,157232310468630),(175,157232310468622),(176,157232310435854),(177,157231907782670),(179,1288077326143430681),(182,25994783138088232987738118),(185,123158188458017),(188,123158188490785),(189,136343267500057),(191,436884901942657053),(194,436899747295928345),(203,222104838832168),(210,1000363755068018761908720402476),(211,13208413748962376736809),(219,1288131758478589966),(220,932341891634372743),(222,1121499123834757255),(223,1040455771018895529),(228,16624464202816157068238862),(229,2821381867769869707156993971918832362000335004),(235,7379454318343925956742),(236,891425031574052344718489616454),(238,117277610995353481179004960),(242,126455515504777),(250,8782600290678451883182326737420302),(260,136901748514982),(261,66497782974746539718729867),(265,8633913992245639692430),(273,10201260055),(278,16711835794),(283,9224430507024572563595),(289,14027415695),(290,11142342363015744405542),(321,1004405533523198098),(324,1053968769527603264),(327,38690238179429178918953002),(329,13825630351),(332,2029376059480614297610),(351,1310849),(383,70375254491215),(387,1139513522277163178),(388,1004420926685913241),(389,36269877760486248263516184),(397,2596413366571885129873384928395282),(408,3210107309380807507974),(414,8302034753796502192285),(416,114852675792886373519155245),(417,8265132242503352811553),(421,16913465473),(423,15975704609030874193934),(428,157240564826126),(434,131956429406289),(436,216059672625224),(442,9150449853955188408377),(443,8276050094276458852956317082550282),(444,13208337187768711700553),(446,9150666030035837517881),(447,16913268865),(448,193521630584920),(450,106390195037559124419862560),(452,1040453574143320214),(455,1040455772629557383),(456,1040455773166362759),(457,8523413693231168536710),(464,100617260572810),(465,96718677800160054364004384),(468,14362787863),(469,999917328870809801),(471,905332936777318548),(473,78623671582742),(476,1486232412488294410),(481,105560699969583),(486,1135009371148263485),(490,12618036865563303231567),(491,999912930488664206),(496,1288113062150406158),(497,136904030388424),(498,121507578749066),(500,15033966625),(502,127005875372207),(503,1504246261309063182),(504,4464621008333423632416),(505,1504245711217672206),(506,9335065932723656450247),(507,842273747377684630),(508,6490985162157264901185089604812832),(511,139104597278907),(522,15200626076826045120544),(524,222658688614481),(527,70729023424472431063023751),(534,75264524664632913906360496),(536,508942496047685664),(537,10552542026688421429262),(559,139104932995150),(565,74962256289212361784426593),(566,8892344075503845859467),(567,1540279456911474710),(568,1540279456911376406),(569,188022327394323),(571,824258249356419210),(577,1040449725315375251),(579,1824024375511933004),(580,100616656707630),(584,62476251402708055010567876863376916520),(587,1837521980254421017),(590,96722588789153246367678496),(591,1035927976699158551),(596,4868357731243201954454976924541066),(598,1612416770911297606),(599,563003285104230429),(601,4021822604765838245916),(604,623997044324487282064853745838),(606,123709890822301),(608,139103053611165),(609,37480832969660159670714408),(610,1121528813467213953),(611,139104597450987),(612,1666460512773005362),(613,1585329197751664672),(615,69520134529876093897367686),(616,1058470170803527855),(617,916151800548483178192161341490),(618,38689205310393581574504470),(619,10551929466764516515865),(620,3247018808625516978190),(621,41377110008946353102540412852773380238),(628,12987084341976316444704),(629,12987084341976316379168),(630,1139547611097440413),(634,123709890896065),(640,9334921798841131081881),(650,16711688361),(654,69823804979453883109982342),(665,123708011577497),(667,36271648864106050285371436),(668,297139463225581012236298698758),(675,11806479192865622130720),(687,576519582752784426),(689,74962034901242087692312619),(690,11806425149670160719904),(693,3383424),(694,1010265462251925877840346210336),(695,7464550728467797665528642026471471),(697,9224435015574619824334),(699,1116998272919207993),(700,1139539912234213546),(710,33853944816841031007174696),(721,1504264403250888718),(725,9298240003512141021240),(729,32038452901873012317683722),(752,932356183070220359),(753,14020606488581077958716),(758,138555110064257),(760,76473708756678421217968305),(766,37783396411922745173442592),(772,75264635367608206803747022),(773,16712106089),(787,1139547607875838120),(789,6368939076971017257972522568499240),(790,1139544862318485724),(795,70374046040086),(796,3473536),(802,1585329197751697440),(803,544997684231733304),(805,596758433233301089616807788576),(807,1540331134025130054),(808,23112782560154675428755739988406882976241218404384),(809,120897341779946266543521856),(810,213856219643910),(811,69521425946094037854437510),(812,216055242899462),(813,74962256293718160435380270),(814,213308745809960),(815,222652312666118),(816,224851335921670),(817,224853617901608),(818,1878033483897847834),(819,3449143),(820,2039913),(821,3514655),(822,3547451),(823,1414163272303001629),(824,1441218405574451232),(825,562982392705556505),(826,7785422279210133422183),(827,132503433502889),(828,3481873),(829,15975704562302368210989),(830,216057524879400),(832,4722830383870988599310),(833,3449113),(834,3514649),(835,1734183115005916004366),(836,136343804387383),(837,3416349),(838,100617059221639),(842,9334966834837874622625),(843,702631914573660174),(844,13577920662914649129008),(845,220455571390504),(846,3539072),(847,3187043),(848,3187015),(849,70376529477682),(850,3186983),(852,162179173138438),(853,3186987),(854,5071209058029987414145589767782552),(856,100617059246215),(858,563016481458970684),(859,1771099123350495215630),(861,9335137998015013961932),(862,3186995),(865,69521425950597084236365958),(866,3383607),(867,16624574910307145563291670),(868,113258287857686),(870,3547447),(871,7932964743440822968476),(872,2629947),(873,131955220553809),(874,1697889498870243350),(876,9261351021170822717648),(880,127005875372078),(881,42041703694710787356644026537626353806),(882,3547457),(883,576491542320398358),(884,3099395317538511470598),(885,3219787),(886,218258695880776),(887,222656742391880),(888,224306009833544),(889,3318091),(890,9224214310602153345158),(891,15033630753),(892,8670987650768647307402),(893,9335178537557479022747),(894,130307833077937),(898,3481935),(899,3514703),(900,121504424468540),(901,3187027),(904,138554573062273),(905,3449175),(906,3514711),(907,157233317150742),(909,123709488234656),(910,4575211411229903487004),(912,1288077325875019802),(914,36574286156395326617550880),(915,17531416866987303042629638),(916,549710062648836114465542234251),(918,123709488251030),(919,1000367381845491118793814278184),(921,1441187618913386528),(922,12886179873),(923,3449191),(924,3416427),(925,105563586494497),(928,7261399777570449922926840881152070),(930,1572993),(932,3481963),(936,4464503917492159569945),(938,563013732679901276),(939,1139543212648145069),(940,842273745901011078),(941,8302003220902328230038),(942,12987016787981905813536),(944,8191322758107861770392),(946,3449203),(947,576496490189815840),(948,94907133470422605081296911),(951,205060126621702),(953,623996742093032377856596467912),(955,36574286124865180886564896),(956,623996742093032377856596476104),(957,1139543212648112304),(958,123160135016604),(959,37783396497502685851615297),(962,70729023460508926341406892),(963,96718788228419618752167965),(965,8486515702034012422344),(967,576496490458251296),(968,9298244509318241452204),(969,576529479565672540),(970,3440768),(971,9335151511563211907259),(972,3506304),(973,4237642504136466491769222900821201007961079848),(974,36573880323514957748928556),(976,1139548160853287117),(980,61484056360821860128728594972676866118),(992,911198831170329078187952701488),(1000,70374046040090),(1001,16644964481),(1004,131953072807985),(1005,9150639005139001606187),(1006,36574175444400737622622240),(1010,117659959230487),(1029,8486466157489234174016),(1037,8633945489401927565418),(1039,1139547607406141606),(1049,2398346971950310670350),(1050,136901681406118),(1073,100949475365906288218857546),(1074,8744756606617729450126),(1075,1058448728581857422),(1076,166029477404714),(1077,1085462629361762350),(1078,3383583),(1079,2629919),(1080,132504104575136),(1081,2941231),(1082,9224214310600743927942),(1083,83571004416057),(1084,562985690770702365),(1085,70729798237268071574225031),(1086,16644833409),(1087,111834272093205015187308572),(1088,3449209),(1089,3088705),(1090,508960090113040416),(1091,16174817326),(1093,12987084341976047943712),(1094,91276150149420264703877134),(1095,13872496542763753201752),(1096,9224425981983864504492),(1097,1117024664419311718),(1098,8855301932278463569979),(1099,4722911482202137485337),(1100,792356585258758943291015036960),(1101,576514084523606048),(1102,1013431976379031709),(1103,3481959),(1104,576519583088295974),(1106,9150666051479267770566),(1107,118211460325511),(1108,1711436585998450748),(1109,1053968771675086944),(1110,3547423),(1111,37480722275684918531293224),(1112,1058448728514674830),(1113,11142297321521979711530),(1114,10470252679),(1115,9150287690829337731133),(1116,76473708761179823164465352),(1117,9335169526511544615112),(1118,11806425149669892284448),(1119,19646963250823611354791942),(1120,9298244509318174343337),(1121,70729798237272470224715911),(1122,85766269542459),(1123,1441257446358351928),(1124,12282380311),(1125,1139543212648177864),(1126,1040453574142926983),(1127,1139543212648308912),(1128,118207566995527),(1129,11142315338119512449038),(1130,316949224232465717916732882976),(1131,1020099166546597742856454406176),(1132,113812808974422),(1133,11437526296992653131814),(1134,9335056924972766642346),(1136,7600923345158597246998),(1137,616566683599807453082953302169),(1138,1139543212648366288),(1139,1044962122311065775),(1140,9335178533710799323338),(1141,1013431976714576029),(1142,139100771729562),(1143,3514721),(1144,1085491220153893021),(1145,16106790991),(1146,3416379),(1147,963853891731578912),(1148,19647221518752543628550150),(1149,70371898556438),(1150,86322065752122),(1151,3099395317540793450536),(1152,1277985),(1154,139103322218696),(1156,3481903),(1157,123709286916303),(1158,36574286084320138514333728),(1159,1445703312900284454),(1160,2398342472200047820814),(1161,544983389170769934),(1162,1020135437826175646525613670425),(1163,1292580925569687590),(1164,12323506031606748536846),(1165,1292565532339650582),(1166,16107184253),(1167,4722830383871055749134),(1168,3547439),(1169,999913480378474635),(1170,1040432131183337622),(1171,1396148323769171990),(1172,1139547060938637480),(1173,38689205287875036433350678),(1174,3416445),(1176,213310893555784),(1178,16980361403),(1179,16779059415),(1181,122608097312907),(1182,139100771664026),(1184,113643491624268673533354039),(1185,842269349062525062),(1186,16174817455),(1187,1414163272303042586),(1188,16779059407),(1189,1139543211977187537),(1190,1139547611097473246),(1191,9298280537558256320614),(1194,138555109933185),(1195,136355549806721),(1196,1612425562709311558),(1197,1117015865105063990),(1198,15101075609),(1199,1837521980254511180),(1200,8228090128972100378763),(1202,1040432130981970062),(1203,9298240005716868702286),(1205,8486340029205837258813),(1206,842269348726947979),(1207,9298212941231439749181),(1208,11806492703664504242205),(1209,13208413754460270542886),(1210,116560246309013),(1211,1117019166458519654),(1212,932347939015483531),(1213,1771099121151471960078),(1214,8855473083357954695207),(1215,118211393020039),(1216,9150670557827942449320),(1217,134702658117778),(1218,1035913683047768091),(1219,1035930179346415643),(1220,70370891841550),(1222,102816619372691),(1223,3481969),(1224,8892330559207405863110),(1225,131956429463761),(1227,12282150951),(1228,8634076139426088599690),(1230,126456051392551),(1231,1135043459364593742),(1232,137451503247403),(1233,576527279736946744),(1234,213858971246598),(1235,1318502717786347765770225310580742),(1236,1918659564040838266886),(1237,32340684347767820887670790),(1238,13872496542762679066649),(1239,3416435),(1240,8782716688778993169534749866459158),(1241,11142315338119445266446),(1242,9150639008432972570679),(1243,12953428139),(1246,7932924208295196278922),(1247,8633913992245169733770),(1248,9150404801458388541468),(1250,1396148323836420118),(1251,2066283061724913516558),(1252,16174817449),(1253,132505379938511),(1254,76473708761182573218447534),(1255,13208332681418425950255),(1256,1126029114626760843),(1259,1139543212648317098),(1261,1139548159443640499),(1262,96218677321870),(1263,1080966169043017775),(1264,8892330556458223648903),(1265,614091105900292574227858055366),(1267,623996742093032377854448730280),(1268,576514084792107040),(1269,132506252443855),(1270,68727597629496),(1271,131945757810735),(1272,14020088508102268911676),(1273,1288072927291637782),(1275,1288061931168702486),(1277,1040449725315760270),(1278,7084252354570109820987),(1279,1080969475833340072),(1280,3408000),(1282,100957481266335730660638790),(1283,7084387452663326171179),(1284,121510196502728),(1285,14832787602),(1286,123624987840968476690931730),(1288,1914056233065988110),(1290,576493191587774490),(1291,132506252378321),(1292,122060220260487),(1293,123709957972128),(1294,1080992015553249452),(1295,1085468127255675049),(1297,1139547610023600335),(1298,1288077324331466777),(1300,70370891874326),(1301,1504253408134668358),(1302,562985691509030944),(1303,562985691509047338),(1304,11806479192865420607517),(1305,8855450587356695478418),(1307,1135037413930541228),(1308,563012083009781840),(1309,13356005721448725102666),(1310,12953297049),(1311,132502963167313),(1312,132505110650929),(1313,846851936088311591789258203212),(1315,8523206506205483950226),(1316,1126034609567867050),(1317,70376529608786),(1318,10470228001),(1320,999913480378343563),(1321,9335178530411660304589),(1322,1085494518957400233),(1323,12987052816778052313120),(1325,576514084792041504),(1326,864761501226237984),(1328,563013732679901244),(1329,1139534414675976345),(1330,29319661219450040407744537),(1332,544999334170386520),(1334,999913480378728583),(1335,576490992228941846),(1336,8486502191235264528584),(1337,69521425946094587946287304),(1338,569519823360496332880223518854),(1342,8634076139976448901318),(1343,569508639837186428572916899872),(1344,13208413754460270772294),(1345,14161469587),(1346,16711999657),(1347,8560329705974331457736),(1348,136905574195431),(1349,68727597662268),(1350,1080992019110232231),(1351,1396163716999209010),(1352,1126032410544562349),(1353,106394622638973022024507424),(1354,127008023134415),(1355,1121528814205984976),(1356,157235464634394),(1357,12282380423),(1358,123709823836368),(1359,76171219020329538498928782),(1360,1842040971433844776),(1361,544971292731113504),(1362,93700975234437208313479190),(1363,9224430507025914781835),(1364,4612194984015663063088),(1369,544988887132012576),(1370,134702389682331),(1371,1581105),(1372,100953497260508168780439566),(1373,792727003308638254),(1374,102266863739049),(1375,203426093613138),(1376,544988887400448032),(1378,33853797224871843798065196),(1379,9150666051479267893455),(1380,8633913992795529773222),(1382,1878129702909935666),(1383,4612194960923368480800),(1385,75264524642109967228846280),(1386,576519583088328746),(1387,2039925),(1388,14020646962703608021052),(1389,576487143736950822),(1390,9224435015574619922637),(1391,114852675792886373922201692),(1392,122060220825798),(1393,1085494518957547718),(1394,1126034609567867034),(1395,15772401851),(1396,132506990485703),(1398,999917328065290393),(1399,576493741612023834),(1401,2066283061724913541134),(1402,1630361895557636173),(1404,576493741612130330),(1406,9150666051479267508390),(1407,12618608822715979259926),(1408,157233317150746),(1410,9298239982621621100591),(1411,118207768879242),(1412,75566497644411818222141611),(1415,13577366650333038387277),(1416,122060220801225),(1417,127008492937417),(1418,203426094538802),(1419,9335137998013806002377),(1421,16712007797),(1422,1288131758478589974),(1423,8560329705972183711912),(1424,127005875159175),(1425,9224457533572756660429),(1426,9187564032779745624237),(1427,1288061930967343126),(1428,16712081639),(1429,16712081609),(1432,37782510950181813489213480),(1434,11806479192865622065184),(1435,1139547609687875765),(1436,1126002723395109034),(1437,1288142746280001558),(1438,17531343052985563827470346),(1440,842273746773524627),(1441,134702188298408),(1442,1080957378587271217),(1443,139103993299117),(1444,16980467934),(1445,16712081577),(1446,1139547611365474472),(1447,9298280541413661376712),(1448,9335137998015416770772),(1451,1139548161323180205),(1452,1044962122311327951),(1454,1914088672484712518),(1455,16711852213),(1456,16980582613),(1459,15717659148627495421599750),(1463,14430101705),(1464,31131869213123432084062222),(1465,64383048328715367900954771),(1467,1842034374364004401),(1468,96768432914478),(1469,76473450479738993033724076),(1470,1288077325875019790),(1471,1612398074985767010),(1472,111230362982079011971014764),(1473,15101075613),(1475,9298244509318241714379),(1476,132504104468526),(1477,13355924648406880313355),(1478,576509136654090262),(1479,1139543211977195680),(1481,8634004026300337676359),(1482,67103057766500569101770919),(1483,130306356682952),(1484,76473708756678421217968300),(1485,13356163207),(1487,1013431426086076573),(1489,37783396371375504784556064),(1490,130872971751863002314694698),(1491,16980582581),(1492,16913399937),(1493,238046415077390),(1494,9335178535360402374833),(1495,8597218666330316988586),(1497,116009685147786),(1498,1504246261309030447),(1499,32038674276311596202786826),(1500,1126002722925133963),(1503,1058448728716075162),(1504,9297978754048064987190),(1505,96768767647759),(1506,1116992771535577142),(1507,224854087524358),(1508,11806479223652350337056),(1509,1747432393037717551),(1510,1013431975909327005),(1511,96718788228419618550841369),(1512,1819489987075645487),(1513,1139548160517742805),(1514,129205167055002),(1515,12323460986805389221902),(1516,1085463729074946190),(1517,8191286724913870004363),(1518,8486322025257252274310),(1519,896312544523829383),(1520,113643749955257344492838937),(1523,9150512907648506642489),(1524,8117409665079062012051),(1525,127008760193063),(1527,1040428282691272873),(1528,137451504222355),(1529,128658364219558),(1530,157235464634390),(1533,134702389682322),(1534,999917328065159306),(1535,9150670557827942441133),(1537,98416425255046),(1539,130870942632526845019684878),(1540,127005875363990),(1541,1085495065290580110),(1542,11806479192865622056992),(1543,1396148323836420134),(1544,8634085135073625366571),(1546,1040455773166624934),(1548,31131758528153741401669642),(1550,118209782390931),(1551,136901480063142),(1554,127008023109782),(1555,16174817453),(1558,127008760782983),(1560,8486511180284925698087),(1561,1121528813870399654),(1562,1013431976177819808),(1564,619041052521112706395909251211),(1565,128657693171850),(1567,15704318051),(1568,1049465171377447046),(1569,8707673947492133757067),(1570,16711917781),(1575,12322888959833724805134),(1576,13577380161131920351280),(1577,576504186167099414),(1579,15033958433),(1580,927843788289327131),(1581,1080966175620202523),(1583,13208350699117684908079),(1587,1080994218401956011),(1588,1288061931168702478),(1589,164378196393990),(1590,6899902037667010003095),(1591,1126002722992414890),(1594,1139547061005803700),(1595,9335169526511208620205),(1596,9335065933823503458477),(1597,1139539913509036205),(1598,1126002722925289626),(1599,1841985993033465862),(1600,136349643186265),(1601,1121528813467541680),(1602,134704335896755),(1603,1130531065322496166),(1604,968374537145409671),(1605,8670987641421523443850),(1606,216198623455870998),(1607,138548934877277),(1608,9298172445125791449244),(1609,9187564043223428407462),(1610,1035927977034801206),(1611,8191196638075767971982),(1612,12282093703),(1613,58337570675922776699854991),(1615,138553498763357),(1616,9335178535360402374828),(1617,623994626140594960057253593254),(1619,1040455770549117063),(1620,96768768532615),(1621,9298280541413661106343),(1624,9224457533572756398253),(1625,9298280541413661114535),(1626,28110587807869520008265734),(1627,130303873360038),(1628,1049437680969285774),(1629,11142090152090762821673),(1630,13577348635934797389872),(1631,9187564045425672847533),(1632,1139548160853369052),(1633,1121528814205984944),(1634,1085491220154384596),(1637,8486515702034146640072),(1638,8486502189586064195784),(1639,6125540257300004097690147737665578),(1640,1121523315976298665),(1642,576496490458316832),(1643,5091464235976343886985853390094470),(1646,8486466127797655748697),(1647,118211392749703),(1648,1612347497450889254),(1649,131955691233486),(1650,1117015867252736089),(1652,8597218688323167076558),(1653,12953444525),(1654,96768768655499),(1655,16443400338),(1656,102266863780006),(1657,70370489188366),(1659,76473782453548636836176020),(1660,128104850071694),(1661,8634076139426289926282),(1662,9298280541963685331113),(1666,576522881690370096),(1667,67103315845260171661222038),(1668,132504104632497),(1669,1121531011081502901),(1671,927841582420713487),(1672,83568722632727),(1673,1139545409590984885),(1674,14832787611),(1676,8892389088408227872910),(1677,139104396075228),(1678,138003139313814),(1680,1080970025119350952),(1681,8744810635517526139046),(1682,130305752514731),(1683,4722848400468722704410),(1684,13208337187767973437478),(1686,9261323982526869790862),(1687,9298244509314483322985),(1689,9298194954321929101383),(1690,74962293209700666021634215),(1691,166033839480874),(1692,9298276032309361516649),(1694,1612380483001057383),(1695,132506789224641),(1696,14462490573459618586630),(1697,138554170392762),(1698,74962256293718160435437736),(1700,824250001408475270),(1701,1121523862846480534),(1702,1581089),(1703,8670811988390866698375),(1704,9150639029324163661929),(1705,932341341542989970),(1706,105563317338145),(1707,4787230567801684267853193982386351),(1710,85772310077578),(1711,1008927823371657368),(1714,9298212957725321977899),(1715,118209782366361),(1716,1139548160853246125),(1717,1067475719784079514),(1719,842273747646120104),(1720,138554908500148),(1721,1135039055613829232),(1723,18438258805648117498970122),(1725,12953444521),(1727,1135012667334762560),(1729,129205167063215),(1730,69521020050158875686846614),(1733,1040455772025577647),(1735,842273747176317063),(1736,279803768429039432424491483185),(1737,1117024664621465777),(1738,139104597409979),(1740,13577366650333239566384),(1741,16711819465),(1745,1504311682318065711),(1747,76171551088751611135533226),(1748,16322417233370934451429382),(1749,1932092072589000730),(1750,15101321294),(1751,127005875388591),(1752,1040434330542112918),(1753,1117021358502240355),(1754,1040437628540108969),(1755,8671010152272834715817),(1757,1126002722925289619),(1758,14967038030),(1759,132503030800430),(1761,10469466139),(1763,139100771729578),(1764,139104932429992),(1765,139104932995265),(1766,121509860958346),(1767,15435915363),(1768,75264524642109965081100456),(1770,8633913996085943459883),(1771,111610229284998),(1773,70729023428980979902242951),(1774,1504246261309030414),(1777,1139548710609158337),(1778,9150620988537844391975),(1779,1666385741552508947),(1780,139104932692168),(1781,12322888959833657655343),(1782,1396163716999208998),(1784,11437247068317056942099),(1785,1819518574713471015),(1786,1004405533456105642),(1788,96768433111086),(1789,222654258888719),(1790,131954280636463),(1792,96768432128039),(1793,93469629595694),(1794,1824026575072108616),(1796,12483526683),(1797,1837537373954220104),(1798,127005875183751),(1800,74962256293718159898493070),(1801,837770148085883052),(1802,9224430507023834407051),(1803,102266863665299),(1804,1914089222441812010),(1805,932341891634380939),(1806,8523413693231168536719),(1807,309521583996843517607345029160),(1809,824255500577259655),(1810,623997044324487282614945054891),(1811,72844680538322124993282214),(1812,132503232192687),(1814,16644055137),(1816,13824811023),(1818,1288077326546059289),(1819,213858702778378),(1820,3506368),(1821,1013431976714731727),(1822,112443752373287389384572978),(1823,508942495779250208),(1824,13872496542763753201720),(1825,16711852243),(1826,1004420378473799833),(1827,15975456864322124636174),(1828,891425031574052344718489354278),(1829,1612417316439253030),(1830,927841584635559959),(1831,767614100285683728870908674075),(1833,2176950012070290743302),(1835,1288129554824822798),(1836,7504798598752546588746912274677800),(1837,166038134448166),(1838,11142099159290017587238),(1839,1139543212648169648),(1840,1085495068646301872),(1841,8671005655820032925834),(1842,70126220951324129169359015),(1843,4722830402015615115286),(1844,36271058496239748084465688),(1845,2744448),(1846,11585037196439035723823),(1849,13429788193594314154028),(1851,492749472607348385689250130003689879191592),(1852,16711999689),(1854,8855491099955487432747),(1856,1010267275345448851108805279782),(1857,7261399777570449922909246547361830),(1858,82209907541635740633079822),(1860,12282282007),(1862,25390246454815972804149254),(1863,1360130521396797482),(1864,11437801047356919398438),(1865,129205167014042),(1867,136345952133207),(1868,1445703312832987150),(1869,136904701665447),(1870,1950190592932044842),(1872,160950038866115298091547713542),(1874,75566903472783638989717650),(1876,131953543487662),(1877,1040445325121503367),(1878,96768164479022),(1879,3288653839),(1880,2914846787819471519759),(1882,238053864243226),(1883,136900943093902),(1884,9335178538109181444277),(1885,13577366650333239713857),(1886,12214525975),(1887,932341341542989959),(1889,106114953109676),(1891,1288129554824822810),(1892,16106922065),(1893,128104380047494),(1894,1139540460647653546),(1895,128105386942614),(1896,1085491220153868441),(1897,74054934541520611004530822),(1898,59822521210098784730594229708680224808),(1902,9298244509318174482601),(1903,139104060407925),(1904,1080994214576505000),(1905,100617461899411),(1907,76171514195260712253055156),(1909,130304208887976),(1910,9187564022332639903798),(1911,70370891874318),(1912,128646820257835),(1914,1080949679992610849),(1916,1139548160853024941),(1917,797207507151290400),(1918,3408064),(1919,68723839205405),(1921,1245217),(1925,106114751733806),(1926,138542827675677),(1927,842273747645841542),(1928,33853944816850376856051752),(1929,1396163716932059174),(1931,132503030833198),(1932,9335169526511208628397),(1933,195614173428622344027323498511),(1934,2914878330061172637728),(1935,1013431976714281113),(1936,9335065933272942092441),(1937,1058448728514699406),(1938,9224475541371578925226),(1940,1504245711217672239),(1942,15637946537),(1947,8191196640275395297422),(1948,16107962497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2496832 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26a0bec16b06bd 0x13c41b1409b92ba 0x137c47b881c842b 0x85439d874509ba) (w 0x202204dc4bf0136 0xd7210ac7bf066e 0x5ac19b86970ed2 0x203434e866d0dca)) (q (w 0x6da143c7450f86 0xa1c3ea80890e6a 0x1d143cc866b1c12 0x2a02143cdad0ff6) (w 0xa9641d884106f6 0x3c43358a990fc5 0x24521aeca290f32 0x7dc57744238926))) (q (q (w 0x1e44798c4e8893 0x118c449879888c7 0x12de1b0828688c7 0x118c4798da30a41) (w 0x1c14335882b0c1e 0xf43f281630d26 0x38246d6808909ba 0x78c0f487d512ba)) (q (w 0xa1c25b82790502 0x118e4ae828683c7 0xd8442080311b91 0x20ac1bd87ab0ea2) (w 0x36b426e828703c6 0x199434744b788c6 0x1f5404481f702c6 0x38741c98003137e)))) (q (q (q (w 0x382426f84b71076 0x1374143803d0fca 0x20f428484631b5a 0x12de143803d0fce) (w 0x2d32277ca4d1639 0x18cc31888410b36 0x1f9c3d589c505f2 0x78c04d863b096e)) (q (w 0x1f9427786910cce 0xa1c23184dd007a 0x246c59341e38ff6 0x118c3f287c30f56) (w 0x68426e8287007a 0xf43f387fb03c6 0xf471c41e3850e 0x2fd2143c66b0fce))) (q (q (w 0x1f9c01e880d02e2 0x1eac14384df103a 0x88e26e882b0446 0xa1e3a2829b0dcd) (w 0xbc63d582f11019 0x13744158d11050e 0x1fec0f18b830446 0x1c11a806c8447)) (q (w 0xdbc068804d02a6 0x26c67b404d8be6 0x78c11181890c76 0x3467358bd680db) (w 0x26c319804d0c61 0x78c11181890c76 0x54e0ba880c809b 0x1b211ac0b7088d))))) (q (q (q (q (w 0x78c111819d019e 0x1b402b804c80db 0x1f52026c2230136 0x26c02b406d99f2) (w 0x1a4767860e80af 0x78e31d83291bea 0x1c5c2648d830fa9 0x1f944d7866b1076)) (q (w 0x79c1048efd0f32 0x1764307854303d2 0x59414687450c1a 0x88e306831f0d5a) (w 0x2e5c27f816506b9 0x15240f382e11056 0x88c195811f0c1e 0x2e0c319874503c6))) (q (q (w 0x18ec02b84dd09be 0x2cdc0cf860d0bce 0x1b20f1c09b009a 0x19ac4c489f300de) (w 0x8243f282238f32 0x13426e81e71b5a 0x15c307873b0e8a 0x26c0268b37033e)) (q (w 0x2cdc0cf851503c6 0x20fa02bc04d0136 0x148438383730b46 0x2fbc3a281e90f32) (w 0x141c0378db70376 0x18ec10780931e46 0x36c0a9871683c7 0x38e4335804d1b62)))) (q (q (q (w 0x141c11b86f8850f 0x78c3ea863b050e 0x1340cf84df1b5a 0xa1e45a832c846f) (w 0x13404d823711b9 0x1d146fe8e46846f 0xf446e431f902a 0x8de026809b046e)) (q (w 0x20fc40682671d1d 0x1d1434e87d51242 0x1346d6819f03c6 0x8de11b81ed09be) (w 0x1dc5d587d30d39 0x1f540b2818d0fca 0x78c11b803d06c6 0x15c02684df033e))) (q (q (w 0x1f520f1cdad09ba 0x34843a2869d1d3a 0x276c19481ed041e 0x18ec04d81e30336) (w 0x373c41e41e3809a 0x20fc11bc82b054a 0xdac2a98a87054b 0x18cc5cc85a70336)) (q (w 0x1e5439b85090c76 0x137402684df0e8a 0x26c02b81e31b5a 0x118e3e98a28888f) (w 0x1f941b1811f02ca 0x2e644ed895d11da 0x26c0f18447007a 0x137402b804d0c76)))))) (q (q (q (q (q (w 0x26c4e4809683c7 0x251444844478c76 0x18ec0f1804d088e 0x1f9c0a98720888f) (w 0x24ec08f83a11056 0x19ac31d804d0656 0x137422387450f32 0x20ec52a83a88743)) (q (w 0x14240a984c90c6e 0x207477e89af0e8a 0x137c1d0828d012e 0x18ec04d86310bb2) (w 0xe8626e81e3088e 0x20344208be10f55 0xe8425bc7451056 0x111c3a2856b0eea))) (q (q (w 0x26c31d86310bb2 0x78c66084dd00ae 0x13463c863b0136 0x15e49a804d8136) (w 0x1eaa04dc04d0c79 0x1a8433f41e389ae 0xae401980c50706 0x1a0c088811308a2)) (q (w 0x58448986910152 0x1a0c08940338926 0x58401986910022 0xbe424980e115e6) (w 0x20546fe8d988023 0x2f2c72e865c8067 0x37c2062c2e905de 0xf442ac40eb81d6)))) (q (q (q (w 0x7542874111878e 0x190c3c9411383c2 0x200428187fe8573 0xe8664a87ec8707) (w 0x3a223c48d1135 0x7dc4594451804e 0xfce38383f289df 0x1aea278c6af0401)) (q (w 0x1486308859315ba 0x20520f5c1eb1d95 0x3b446aa453182ea 0xf045ed454982ea) (w 0x156646588e48aa7 0x226a2cdcd3504b5 0x20320c1c4110306 0x14945bf45a3807a))) (q (q (w 0x179e0468d4e8b4f 0x19961328077180d 0x19fe4188e350f61 0xd2642a83490f8d) (w 0xe3e1c78ae70a11 0x6f41048ae70951 0x16e418f41bd8006 0x91c0f685750afa)) (q (w 0x1bc30a89210ea6 0x101453e869d0ad6 0xe1c1d887d50fb2 0x152c6c981b906d6) (w 0xf43a281bd0a9a 0x136a0dcc5250a0e 0x32640e0802f07ae 0x19920dec20915ce))))) (q (q (q (q (w 0x1a740ba803d0e8a 0xc7e3ea803d0e8a 0x6f467d855119f2 0xc2d1838f0372) (w 0x6e4046831e8373 0x315a0dccae70b46 0x2e7c27c41bd807a 0xec65668a00870f)) (q (w 0xec442185db1081 0xa342f8803d0e8a 0xa2c016819b05be 0x96c10482031332) (w 0x2340e08ebf0bce 0xb7e1c78003007a 0x1f543a281530cc9 0x1d1416f869d0b46))) (q (q (w 0x226c41c42df807a 0x1a7433285a2871f 0x1d1416f842b037a 0x199434e43d7807a) (w 0x136e01e87450953 0x19ac196811f1601 0x152e01e87450f32 0x6f42a4c5490e69)) (q (w 0xf1430a85690a96 0xf5c53685c707b6 0x6e4001803d0faa 0x3cdc17341b985be) (w 0x7042f38999005a 0xb600181b9011a 0x1d1434e8077069d 0x7043ea8265007a)))) (q (q (q (w 0x8220dcc5a305ca 0x168a0dcc1b90056 0x38a441f42df863e 0x1d143cc88ef0996) (w 0x2a6c41c82a3007a 0xc7e0e0825b19ca 0x80c18f80fb07ed 0xb7c04681c11d7e)) (q (w 0xb426f81bd0372 0xf741ec8a6c805b 0x2124567884c8373 0x5fc38e42df8ffa) (w 0xc7e38a846e82ff 0x18344c180fb05c5 0x260c30643d7800a 0x25fc54d802d000a))) (q (q (w 0xf763728c0c87b3 0x206a265c0031185 0x152e3a286490c86 0x133e001808b099d) (w 0x704101827704ad 0x15a601e87348a9b 0x2aca2f3c19b13fd 0x38422f8c26711aa)) (q (w 0x1e6a332cc2d038a 0x1a0e17e83030bfe 0x2d6460a85c51729 0xac66f46978716) (w 0x29c2350cc150a3a 0x141c04c43ab8756 0x83c30a886704fa 0xe2c12989988133))))))) (q (q (q (q (q (q (w 0x1cc4d246ad982a 0x1c92357c16102ba 0x16c62d785b11c3e 0x360a37ccbcf1ca5) (w 0x1c0630a820f1b4e 0x27ca381c2691919 0x1a541b1472581c2 0xf410784d11672)) (q (w 0xf461e888ae8d2b 0x22c239dc24d0f21 0x12ba3a3c02b004a 0x18545244751881e) (w 0x63427c475f841e 0x1dec465476389be 0x6640f38ac88ed3 0x9641fe857a8ef7))) (q (q (w 0x1744cc47818c76 0x7b412a4793880e 0x1e6e63f849684ab 0x2a8453082bd19a9) (w 0x14ec71247c596ee 0x1bbc24a89e88faf 0x107420b81971c0a 0x1b6c5e4867104d6)) (q (w 0x70c05c44178ad6 0x1da472f441d8382 0x335418886e68ed3 0x1fe61a887451452) (w 0x13f240dc4bf1e3d 0x184434a44fd831a 0x20b62e08bae8d2b 0x175a417c16f17e9)))) (q (q (q (w 0x195437682970876 0x1644261874b0e9a 0x5c11381df0b5e 0x92c56d839f0086) (w 0x227c34e892119c2 0xf2c50089af0c72 0x28b214bc5030abe 0x2b621e5c27302ea)) (q (w 0x2ae45fa443b8672 0x7dc14744c380f2 0x1ed46e587b2851f 0x190c3db86490c9a) (w 0x1bb603c87e28b23 0x10d23a6c079104d 0x146c20089490efa 0x141c1078d5304a2))) (q (q (w 0x2b9c02684e284a3 0x2fc434a856104a2 0x16645ea820f028a 0x184c6ca83ff1942) (w 0xd72128c27d06c6 0x59401e882b12ae 0xcac08f85e906c6 0x94413e8613058a)) (q (w 0x21021aec279033e 0x1f9423144358926 0x59401e835d031a 0x47c2f4827d06c6) (w 0x67c12882c50656 0x19421aec61304f2 0x1344ab87991b56 0x93408f835d0dc6))))) (q (q (q (q (w 0x29242f4832b049e 0x59412882c50ebe 0x9f413c819f06c6 0xd8401e882b0c26) (w 0x944101830684a3 0x16443d64251807a 0x118e381883e86bb 0x124e01e89b7060d)) (q (w 0x124e2498515033d 0x3b841b045158bd2 0x365412884930336 0x271a249cdcb0a2a) (w 0x1eba28ac6b71342 0x14546f281ab05f2 0xf455b807712f6 0x7b43338aa48a2b))) (q (q (w 0x6ac0b086870d22 0x184c28a87e68a37 0x1f543f2836302ca 0x145601e849304a2) (w 0x4603b801109b1 0x222a26cc03d0fcd 0x4442045618c92 0x20e43d58e2d18a6)) (q (w 0x20ac0c887d50272 0x136428a850b04a2 0x34442498ce502ca 0x1eaa008c4d91056) (w 0x4221ac471086a 0x461b186130136 0x44128850106c5 0x39f43268c108023)))) (q (q (q (w 0x26e3ea85631b96 0x152a128c7d5191a 0x1345c744938c9a 0x184c75c8b388a03) (w 0x190c6b24515807a 0x8e43a2809b0ffa 0x26aa04dc83d03ee 0x6a42a5c29d0522)) (q (w 0x158e16c82d70346 0xf43f986410fdd 0x14543a245918e8a 0x1a4433385628a2b) (w 0x3843d5459982c2 0x21541348b708c93 0x2ea2326c07710be 0x3a9228ac1ed0a2a))) (q (q (w 0x1e5c3098dc717e2 0x1d1401e85150bda 0x3a14377451583da 0x504032844d0832) (w 0x484055834d027e 0x1a6c4d586d70182 0xd4457982eb032e 0x19040f881f70e8a)) (q (w 0x25ec0d481a30d22 0x1a4c33c868f0d16 0x19603b80e102c2 0x199c03282cd0ac5) (w 0x1dc0b0897b0d22 0x1e8c3dd89df01c2 0x26c73e818d0316 0x1d1401e85151baa)))))) (q (q (q (q (q (w 0xafc0b2883d03ee 0x1dc17c859880cb 0x63426287a30fb6 0x7dc11c87450136) (w 0x19415f8165107a 0x199c2b1883c8157 0x59403b81610d22 0x357c04b40c1857e)) (q (w 0xd84329828109ca 0x18643098dc7127a 0xafc0f683510696 0x309c17c810d0b5a) (w 0x1a6c3a280650156 0xbd441e81f105d6 0x190c42a40c18182 0x321c5244121908a))) (q (q (w 0x6ac090853b1512 0xa044bd819f0342 0x372c262836104be 0x5940f68c270182) (w 0x1d140558065057e 0xad433e40c180ee 0x392416d813f8e7e 0x21144558c310226)) (q (w 0xf42b185090972 0x16b441e81f10472 0x13142fb87370cce 0x1d140328dcb057e) (w 0x78409f8e488283 0x6ac62f850305b6 0x14242b184b910aa 0x20f40f88239007a)))) (q (q (q (w 0x1946e585f70b5a 0x199c0a086430e8a 0x18fc3da413f8e6e 0x1d144aa818d0f6e) (w 0x7860c687aa8283 0x17040f08b1f12ed 0xa040cf8ecd0a12 0x184c28d8c2706c2)) (q (w 0x1a44060813f0282 0x8e401e807702c2 0x19415f816503da 0x12e2055c7450156) (w 0x2554060c03d0a12 0x24dc008413f8e8a 0x1fc431f87f30c26 0xd363a2803d098a))) (q (q (w 0x1fa44ad86431dd9 0x1d1401e87df069a 0x12042ec8674869b 0x1834292894f08fa) (w 0x16b43db800f0c1e 0x19d4090441992aa 0x149423e84810bb2 0x3c307860d027e)) (q (w 0x255420c86430f5a 0xebc0118036827f 0x644007847b0232 0x25c37d82c3028a) (w 0x309c1b08281033e 0x184c6e5893d1b8e 0x36c0f0813f0e8a 0x2ac078882b01c2))))) (q (q (q (q (w 0x7dc15f8065069a 0x1d1411c81ed107a 0x26c0c687a2828b 0x1d1405580e1028a) (w 0x7dc15f8065069a 0xd743a24065907a 0x2ae24988468137 0x516459887318bd)) (q (w 0xf43f486430fe5 0x182c0a241918e8a 0xb1454481210322 0xa0412f8955033e) (w 0xc720a2c74504fe 0x23d430987fb1c12 0x28f418ec63d0d66 0x8e4070809b001e))) (q (q (w 0x1d1401e8dcb12b6 0x51412f828d10d2 0x94204dc0650156 0x142458f85c11b2a) (w 0x97c01e836302ca 0xa0413f819f058a 0x1b1c0d589770e8a 0x5146e5895b0136)) (q (w 0x19411c803d0156 0x26e3a2825f051a 0x13412f831d048d 0xa3403b87450316) (w 0x1d1404d806506c6 0x1fcc31f87f0828b 0x50464680e104a3 0x1d1401e8165098a)))) (q (q (q (w 0x26c0a2827f86c6 0x26e12f80650e8a 0xafc0b286491919 0x1d14388859112ba) (w 0x51604d825f00ca 0x1d1401e8ea90555 0x1d82155c09b0472 0x2eb4162895d017a)) (q (w 0xf415586130022 0x514026809b0e8a 0x1d1204dc09b1e72 0xd843a2414589b2) (w 0x11f204dc09b0557 0xf4128431d990a 0x4fc41542518e8a 0x25ec5be80db01c2))) (q (q (w 0x2ac11c874507d2 0x1ae433580770322 0x6ac155825f1166 0x1d12055c19100ca) (w 0x2ac09040c18182 0x2ae11c89550182 0x9440d580770391 0x3060b284c50282)) (q (w 0x2ac06083670e89 0x12e441d40c180ca 0x3043a2803d0a12 0x100a060c34b0472) (w 0x97c13f41218856 0x1d1405580650182 0x2ba4314863c8157 0x13425d890514fa)))))))) (q (q (q (q (q (q (q (w 0x2ac4a5881d0156 0x3044f5881c8183 0xeb421489e28183 0x372c43e413f8aa2) (w 0x3be444841418e8a 0x50405541918c26 0x1c92060c0c10283 0x13f43f387ab1e06)) (q (w 0x1dc12386b90cd6 0x3040328745007a 0x1bf40558141009a 0x18ca060c2ab04be) (w 0x378a0e4c74509ea 0x2ac3a281c91a7e 0x6da0e4c1410182 0x1dc12386b90cd6))) (q (q (w 0x9fe0b2850084a3 0x91c35c866b036e 0x2ac25f806500ee 0x6442e5825f0282) (w 0x7243a282390136 0x9420dbc0c10156 0x6dc27d81650316 0x6440e485cb04be)) (q (w 0x26c03282390182 0x2ac0a0804d0e8a 0x3065848dc68157 0x5820a0c0ab1e71) (w 0x25743cf80e11a9a 0x6463a2803d0f72 0x147a060c6130181 0xc414241b79cca)))) (q (q (q (w 0x1d1401e81b70a86 0x29fc6348190836f 0x19ac1b181650316 0x6dc03b82470d72) (w 0x142412f8065007a 0x8e404d80c10156 0xd843a2814112ba 0x26e05587d30e8a)) (q (w 0x5940c6864908c5 0x1c442c880650e8a 0x19615f80ab0136 0x26e4018641100d) (w 0x2ae0d182f505b1 0x192060c5970859 0xcfc72c41419692 0x19cc4e2894705d6))) (q (q (w 0x2b9c04d8e090536 0x30c28585f70aaa 0x26bc33380ab01c2 0x584347869111ea) (w 0x1940a0807701c2 0x13143a2818b02ca 0x193204dc7ab057e 0x2872055c0e1123a)) (q (w 0x8e41b0860f0062 0x131404d87ab0156 0xc63a282bf02ca 0x26e19d82950631) (w 0x2ea2018c0310289 0xafc2628031009a 0xc4026834a8063 0x14f457481ca8157))))) (q (q (q (q (w 0x2d0c50b8b51162e 0x131c5e984bf120a 0xc411c85931a36 0x194308819d0156) (w 0x50601887d28187 0x30c0a2c0310695 0x2ac5a485ec8187 0x2ae01880c300ca)) (q (w 0x30e03280311252 0x2ac0cf8c270e89 0xc601880c30bda 0x5140a082810ed1) (w 0x257403287450062 0x372c1bf40318e8a 0x3ce2032c7450062 0xc443e80650062))) (q (q (w 0x196240882a8063 0x1f4a055c06f02bd 0xc43ea82ab04fa 0x9d415540c38e8a) (w 0x30e5d380c28283 0x35ec0618141033d 0x30e3a280310faa 0x221a0a0cec30fa9)) (q (w 0x30c5d487450062 0x67a061c3b30063 0xf945f4414598fa 0x67409680cd0292) (w 0x5241b387348293 0x1ad440a414982ca 0x1e3a0c8c8191026 0x200c40a88951dea)))) (q (q (q (w 0x22477741b78062 0x81c05941c98062 0x9462f5819e8397 0x137440e807917ad) (w 0x137c3cc87070812 0x142456982758062 0x137c671836d09ba 0xa04060819e8503)) (q (w 0x137c6718b4b16be 0x3042e2860e8183 0x2d3a060c4df19c6 0x30450b8d9b009a) (w 0x45c00f811c8503 0xa0454285f5058e 0x13cc026860d1b36 0xf0c682401f8182))) (q (q (w 0xc429287d5107e 0x47601887988183 0x1d4c3ea856f107d 0xa06018804d0ad6) (w 0xe4c0d082d90fcd 0x20fc2de825f194e 0x1e543a986670502 0x13743f285090ad6)) (q (w 0x3412140c03109be 0xc44c442858062 0x9d65948274852b 0x36b404489ef0491) (w 0xaae018869d1242 0x16dc2b7857d0ae5 0x15ac3a982ab102a 0x2a340e185170faa)))))) (q (q (q (q (q (w 0x137c31d82090342 0x14946cd8409009a 0xaae01882750c1e 0x3b1a15fc63b1e49) (w 0xcac140811f06ae 0x18ec0f38a8d1686 0xa0626e882b0a4a 0x96c0378e1d17ad)) (q (w 0xa02163c4dd09be 0x1e6433582bf0406 0x1f542b982c70062 0x16dc12f82670afa) (w 0x102426f863b050a 0x14946cd860d003e 0xaac13a8dad0c1e 0x1c1c2b58753101a))) (q (q (w 0x9d441f80310f32 0x1d7c1078df48503 0x1e6433581e2857f 0xa0428482bf0faa) (w 0x1374155882b101a 0xc46d6860d003e 0x15cc37c880083c7 0x21451c825b0a2e)) (q (w 0x2624421854f00de 0x38c0b88e350446 0x20ac6cd84df0c76 0x1e6433586db09ba) (w 0x16dc113857d04be 0xa14138856b0ea6 0x183c29282751b5a 0x1eac018804d0812)))) (q (q (q (w 0x1024307880d0182 0x7c13a81e3107e 0x306113858c803f 0x7e2798363003d) (w 0x20fc0f1c3cb0ff5 0xc43e842239086 0x3bc4d281dc84eb 0x21042b586c90db6)) (q (w 0xc4415833904ea 0xf40a9803d101a 0x13426e801f1086 0x1fec26f881d09be) (w 0x1e643358e5683bb 0x28f43e142818062 0x5a60b4880d1e06 0x1e4140828582ea))) (q (q (w 0x137c40e84dd1056 0xd8c0a941dd83ba 0x1e41d480311312 0xa066d684dd09e6) (w 0xfbc0cb80470cbd 0x3a40778bc91532 0x19ac383826b04de 0x1e6401d89890db6)) (q (w 0x54c01880790ad6 0x102402688411086 0xa0401e81dd061a 0x1374415801f1b5a) (w 0x7e140803d101a 0x18aa01dcd5110ad 0x7760ed829b05d2 0x285414d824114dd))))) (q (q (q (q (w 0xc41af42418062 0xafe018888a8557 0x1812163c03109d1 0xc430342eb8062) (w 0xcee018860085eb 0x16ea19fc0310c05 0xc42db434b8062 0xd5e018861c869b)) (q (w 0x16e21aec0310c45 0xc430f435f8062 0xdfe01884ea86cf 0xd6a1d9c0310c41) (w 0xc42de435b8062 0xf2e01889e88787 0x15aa1f2c0310dcd 0xc434e44198062))) (q (q (w 0x10b601887948853 0x18e2231c0311401 0xc4514447b8062 0x12ee0188bce8927) (w 0x2282262c0311135 0xc452544c78062 0x13ae0188c5089d3 0x1352279c03114b5)) (q (w 0xc43c744d58062 0x13ee0188ad489eb 0x247a27ec03115b5 0xc457745018062) (w 0x145e018892a8a2b 0x2be228dc0310c6d 0xc4549453d8062 0x158e01889a28a9f)))) (q (q (q (w 0x56a235c03108d5 0xc4340415b8062 0x15be01888988ad7 0x1b222b9c0311361) (w 0xc460345918062 0x166601887668b2f 0x25c20fac03103e9 0xc450a45b78062)) (q (w 0xc6e018831a8b73 0x322ddc0310f0d 0xc4733400d8062 0x157e018855e8b7b) (w 0xe122f6c0311701 0xc467943858062 0x180e0188b8c8c03 0x23a030c03100c1))) (q (q (w 0xc4351408f8062 0xd0601883408c0b 0x5f2068c03101a1 0xc466a417d8062) (w 0x182e0188d268c0f 0x225a30ec03115bd 0xc452e461f8062 0x15b6018856c8c43)) (q (w 0x3bea1fcc03107f1 0xc425446238062 0x112601884488953 0x17c217fc03105fd) (w 0xc41d845f18062 0x18a601886f88763 0xe3a0c1c0310305 0xc43e2438f8062))))))) (q (q (q (q (q (q (w 0x105e01884168c6f 0xa5a223c031088d 0xc421d42978062 0xa3e018828e8877) (w 0x13fa018c03111f5 0x200a140c4f90502 0x7dc12244ff912a 0x18e63fd883f107a)) (q (w 0x18346b380ff0639 0x199c216431d8c76 0x1906697833e8c7f 0xb6a321c5db067d) (w 0x10241bf463f8c7e 0x194614d83e48c9b 0x18cc318859d1a25 0x11ec2818e188b3b))) (q (q (w 0x1d246e7855a8c63 0x3a5c41c465388f6 0x7b42be86528ce7 0x18ec6668a708ceb) (w 0x159c33a883c8cf3 0x1a0649084288ceb 0x1f5a343c0cd02a1 0x147a345cc33049a)) (q (w 0x159c30b46938e76 0x8bc4a282168d2b 0x147a34ec80d0ace 0x303a351cd230b82) (w 0x21043f386cd05e6 0x1a743fd86b38852 0x142435181c30342 0x19d42b3822f042e)))) (q (q (q (w 0x1a5431286751512 0x1ade14d8f128d3b 0x14246688ba71dd5 0x8bc10b86950cea) (w 0x1acc40646958ace 0x70c12687fb06c2 0x1a7434a8e110342 0x85c02a86750a12)) (q (w 0x13da34ac567045e 0x22dc1ae469d8c76 0xd0c42188e1013e 0x36c64f84190f06) (w 0x111434e863b08fa 0x153c27b88388687 0x53c0a880cf02ca 0x23bc309863b0686))) (q (q (w 0x17047758361023a 0x45428f83930a7e 0x19d4284857d0972 0x13c02c80070006) (w 0xf7c1b78a37041a 0x1a5430985a50b52 0x92a027c22f0ace 0x684214892100ee)) (q (w 0x83402782e10faa 0x13e0f686950642 0x327c421809f1081 0x1a2c1ef857d0d3a) (w 0x170465380090d0e 0x864349853f1dd6 0xf9c2d286750a12 0xc943098a370b52))))) (q (q (q (q (w 0x8bc2b3804f0436 0x23645ae847a809f 0xe5c2328373107a 0x29b41b7899106d6) (w 0x100c12787910a4a 0x1094491821907b6 0x159c027863b0b52 0x24941d44059845e)) (q (w 0x1a7464f411581b6 0x584347892d06ae 0x52442185db022a 0x23044208eeb0d0e) (w 0x142402c86ad0d16 0x93c00483250642 0x29b410d821900de 0xf6c1f389230806))) (q (q (w 0x18ec51b85a9084a 0x13c11785670afa 0x1eac06982c880b3 0x20e440687e714ca) (w 0x70c523882b0562 0x11b4003862513f6 0x101c1b9840910ca 0x16fc6f18d2500aa)) (q (w 0x18ec49186fd19da 0x184c10b821b009e 0x34e2b3822f00b2 0x119441e84c711b1) (w 0x33b40d080d30cae 0x248c20386fd06e6 0x85c692800300aa 0x18ec02c86130436)))) (q (q (q (w 0x156027822f0ace 0xf7c30989230435 0x13c02a8c670b4a 0x13e31d8567045e) (w 0x2b2202ac18d0c91 0x20ea02cc6110c26 0x9e41e18afd0a4e 0x33ac210805904be)) (q (w 0x11ec4c7883f0a12 0x147a069c6111082 0x14244ce8afd1e5a 0x20e208ac1a10c22) (w 0x4543ea80d312ba 0xbcc0d087ab101a 0xa6c1f282db05f2 0x210421486cd0fce))) (q (q (w 0x20aa069c6130ff6 0xc0c17a846708f2 0x175c2ee843711fe 0xb84159828d0992) (w 0x2034309863b19e2 0x184441e8503007a 0xf0c1cd81a106e6 0x160c2c08a8119c2)) (q (w 0x20ec34c85030a4e 0x142412f8abd1a8a 0x227c4c7883f107a 0x220423189af08f6) (w 0x18443098841085a 0x6846768d488293 0xfb441d852719c2 0x20fc41e81491952)))))) (q (q (q (q (q (w 0x1844420847b113e 0x30620a4c0db01a6 0x20ec01f85031bce 0x66c1468afd0c16) (w 0x2e9467882e10666 0x118c4d785090cf6 0x99c12386390342 0x36c069803d101a)) (q (w 0x5243ea81f7107e 0x1fec2148921107a 0x33820a4c6110c26 0x18e43ea414f8a4e) (w 0x68401e81c3101a 0x7dc727860a82a3 0x2acc2ff83c2842f 0x20e40b2825f0842))) (q (q (w 0x1eac4ae836306c2 0x303c46d82f9101a 0x20ec0a887e70536 0x20fc41e81a1029e) (w 0x263c21486cd1242 0x1844420847b113e 0x1f5213cc6130ff6 0x6640f4821700b2)) (q (w 0x53c41d8afd0a3e 0x248441f883d0a12 0x11ec44f84290d9a 0x1f9c14d86111082) (w 0x1fec0a4827905ca 0xdcc03240598c26 0x191c54085d708d2 0x7d2032c63b0a06)))) (q (q (q (w 0x28419a826716ce 0x4543058e6d101a 0x1dec19f87d50bbe 0x147c0e8852503d2) (w 0xb44032883b15fa 0x34c14d80590032 0x52413c82e50fce 0x19b444f89af1102)) (q (w 0x10a423d8463085a 0x20fc41e85091082 0x16630987fb0c22 0x99c45e8157048d) (w 0x234a032c9210dca 0x1944068159156e 0x10a449081f70c16 0x16e4094865880cb))) (q (q (w 0x240f686a7013a 0x33b412b8ca70366 0x1844284825f03a6 0x1fec3ea81a10a16) (w 0x23641b240d38c26 0x5545be80b51e42 0xb2c31d81591b86 0xf0c2048429115a)) (q (w 0x184c3fd847b131e 0x1dbc2f24115907e 0x175c22782c1014a 0x14f42ab81fb0ba6) (w 0x34c1af81150b72 0x147c291852500ca 0x303c16b81a10032 0x20fc41e85090c32))))) (q (q (q (q (w 0x1b3414d80590bee 0x26bc23d898f0852 0x184c3fd861108c6 0x2943b740658a16) (w 0xd7a069c5d71c7a 0x10fa08ac34b0a6e 0x1dac07981498e16 0x34c22780a502ab)) (q (w 0x155c2e985d71c7a 0x7ec0f982bb022a 0x263c14d85b90a7a 0x55e23189af08f6) (w 0x38f4069844f02a9 0x4542ab85d30bae 0x67c675880c81a7 0x34a0aac2b305d2))) (q (q (w 0x263c14d81fb03e6 0x28423189af08f6 0x334431340d382ae 0x24420f4c6110a12) (w 0xc5c0f4880d06aa 0x18640ab815901a6 0x19b414d85f7107a 0x142c30987fb0852)) (q (w 0x18442848cd102aa 0xc5c0fd8e3681a7 0x203413683530cba 0x34c12f81db06c2) (w 0x20f42848cd102aa 0x10a4336829b0c22 0x182a069c6130ff6 0x34c3ea89b302b2)))) (q (q (q (w 0xa6c308883d05a2 0x184c3fd84291242 0xd7c2c18e5281a7 0x55e23d898f1d5e) (w 0x97c13383611019 0x39b415d815711a6 0x19b449081a90c16 0x10a436682db03aa)) (q (w 0x7b41a9831682af 0x97c1b08257101a 0x24420d4c6130ff6 0x7a44068355002a) (w 0x6cc71e8557062e 0x197433186a50ee2 0x5540d4835f0b06 0x14942a181570faa))) (q (q (w 0xb6c0d081d50a3e 0x1864285806501a6 0x17dc41f883d0a12 0x19b4366829b00b2) (w 0x26bc23d898f0852 0x184c3fd861108c6 0x1764306805880cb 0xa6c032883b0992)) (q (w 0x1fec3088463135e 0x60440640658c26 0x19a402c40d38f56 0x33840d0881e82ab) (w 0x20f423d889f02aa 0x1f9c02c86130c22 0x1a040a8415580ca 0x1943f386130c22))))))))) (q (q (q (q (q (q (q (q (w 0x1f9c41a81551076 0x196309805900ca 0x36420a8c7150239 0x317c3f041558836) (w 0x182a0abc8111026 0x12cc1b341818536 0x220d4c5db1152 0xcf414041e9804a)) (q (w 0x35a20fac4df0316 0x21c462b42178c26 0x91e0b28b8f02ca 0x2d5a12bc19d18e9) (w 0x315a123c2470c76 0x91e13f82471b96 0xec413cc29b0ff5 0x330c13b8dd084ff))) (q (q (w 0x142413f82b18332 0x85c31a8b470bb2 0x85e276859f0596 0x14242608ae915c5) (w 0x167c10b8b570c22 0xa6c17983e484ff 0x11f406d87fb101a 0x20743f2851a867b)) (q (w 0x1dda1a1c9eb1da2 0x10241a18839091a 0x119440682f30c96 0x309c31d82470596) (w 0x9fc31a85d916ae 0x20aa1a1c2170b3e 0x18ec12b8343067a 0x17cc22d8b57184e)))) (q (q (q (w 0x9fc31a8217033a 0x9fe10b88410b3e 0xcf640284ef10a5 0x2a8c3fa84ef1021) (w 0x1b9449083f9067a 0x3c643ea825f0852 0x1844613827f18ee 0x167c165825716ae)) (q (w 0x140210bc217048e 0x2314303425780ee 0xcf630987fa84ff 0x91c406868904fd) (w 0x9fe19e8c27042e 0x14f219ec2051c35 0x184441e4343866e 0xc5c462880c8697))) (q (q (w 0x7b414d84290cda 0x309c10b8199004e 0x1844284827f0562 0x317a1aac59f0596) (w 0x60421689850e6e 0x172429283550faa 0x142413f82b1042e 0xd2c165859f0c22)) (q (w 0xd5e0d584fc86ab 0x1f540c081f7130a 0x85c1aa825f04ee 0x1844284827f0562) (w 0x9fe1a582cb0b3e 0x1db43a18ed51c79 0xba4177869b0cc6 0x184c13f87fa8697))))) (q (q (q (q (w 0xd561318e8284ff 0x80c013435d8356 0xd743ea436b8332 0x16b42cc862306d6) (w 0x10b439b821d0596 0x17642e982910696 0x18642d687fb1b2a 0x1cdc123859f043a)) (q (w 0x117a1aec42d0eca 0x1d5c35d83df87d6 0x17dc61f835c87cf 0x309c406850707ce) (w 0xd7613f8b571076 0x26143e383431021 0x275c61f834a8687 0x16ec18b82f303da))) (q (q (w 0x87430c85ad066e 0x1b9414d8507048e 0x1d9439b84290cda 0x309c1ae8343085a) (w 0x91e613880d042e 0x2d5c2ec83e710fd 0xd0c123859f0c5e 0xd7414d842d0eca)) (q (w 0x9fc61382170a0e 0x18cc217877c848f 0x14ec54b85090ab2 0xd6a158c59f0562) (w 0x2d5a1a1c33f1106 0x85c16582470562 0xbcc1a1421784fe 0x45e2308116848f)))) (q (q (q (w 0x191a13fc3e918ad 0x115c27442b1891a 0xe941bc43438872 0x210417c89ec86bb) (w 0x84428443799086 0xd6a1f3c0090726 0x64440b43e985e6 0xf344fe88188323)) (q (w 0x11862bf863088af 0x95a081c1030d19 0x36c1ac425784d2 0x30d462b426980de) (w 0x36c14a84e102ca 0xa521acc06f007a 0x11a6037846581b6 0x11b60b2814b0e69))) (q (q (w 0xf4029804b08d2 0x241ac845908ba 0xc21acc97f016e 0x101a0b7c7a502de) (w 0x5ba1acc4e106b2 0x5d4018416f807a 0x5be06d80ff02de 0x57418080730c51)) (q (w 0x1b9445682ab02c2 0x20343fd83350852 0xf478183270f56 0xf478186208603) (w 0x97c12e82dd0602 0x2402e805b04b2 0x5bc3ea80b712fe 0x375c06d835901fe)))))) (q (q (q (q (q (w 0x5be1ac897f016e 0xc064018e3f0fe9 0x11b20b7c16f0469 0x52a1acc0530096) (w 0x624028c05100b6 0x5bc23a823488d3 0x115c1e687f482df 0x5940a68034879b)) (q (w 0x1fec357893088af 0x114c33588430956 0x11b6279811d098a 0x11e631e827d1a59) (w 0x327c41c8e0909a9 0x4dc23c8195029a 0xc37b80db0e8e 0x33bc3168105004a))) (q (q (w 0x8b4640414d816e 0x20e44368723057e 0x229c20480db0e2e 0x2dc0b781050dee) (w 0x264c0a687d5046a 0x9445384070812 0x117405b816f020a 0x138423a8ae108b2)) (q (w 0x61c0a5414d846a 0xf040618406832b 0x652061c4e10012 0xf0420380530096) (w 0x30c62b80350012 0x2dc06d814d01fa 0x11d4570845908ba 0x1312029c23509c2)))) (q (q (q (w 0x1e4c70d40c39902 0x138428e86970116 0xbcc3fc414d8a12 0x10a20cac841101a) (w 0x6541ba87f50ae6 0x1e4c5ee41958fce 0x2ff40a681cf0116 0xac53e899309c2)) (q (w 0x2b841b7805302de 0x53611a84e108ea 0x73e045879304b9 0x52c028804b080d) (w 0x1c5c0b280350097 0x1f9c12087fa80a3 0x19ac028811f02c6 0x36c0e787d5023a))) (q (q (w 0x11d4570845908ba 0x14c11a814d09c2 0x117422b405182de 0x138423a8ae108b2) (w 0x2dc0288137046a 0x20e430680c2826f 0x9407e84010812 0x1441e281370012)) (q (w 0x2b841b780b719de 0x14c11a84e108ea 0x24012840680a3 0x2b841b783c5016e) (w 0x9611a84e108ea 0x4bc02540c380a6 0x1f540188165006a 0x305402880c3099e))))) (q (q (q (q (w 0x142422e8459029a 0x13840b780db15c2 0xd6029823508ea 0x12e42f8d651a6d) (w 0x13da028c0b703d1 0x15c431e40539416 0x138420384e104ba 0x13e40b280308187)) (q (w 0x109c50480c30faa 0x940288405080e 0x11d427080db1766 0x1f52012c035046a) (w 0x116414081650062 0x5bc06d80531216 0x8d42708035016e 0x1cd4234840680a3))) (q (q (w 0x133c0ca405386b2 0x1424029860d158e 0x282422e845b0ec6 0x174213890b0856) (w 0x154c0458bdb080a 0x94001810500a2 0x8d42708475006a 0x9605b80db02de)) (q (w 0x16844c0859513cd 0x17642f640359302 0x16dc43789f680a3 0x822029c16b01e2) (w 0xb442cc40b79b1e 0x2a540128c248187 0x151c0ee8b34804b 0x97c3b440fd8672)))) (q (q (q (w 0x1662082c2f30556 0x227c23d413782ea 0x5361108bb68297 0xd3a0b1c3370cdd) (w 0x1854284416f84ce 0x35c0a1811a832b 0x9cc09b40d781b2 0x143446885d681b3)) (q (w 0x57c43782aa826f 0xbac2ef8ac48287 0x3c8c0e641cf85ea 0x11045b941e99162) (w 0x13946728184845b 0x1314245846c830b 0x90665a846e846b 0x1b6c2b2837d0c0d))) (q (q (w 0x2f9c71f42818832 0x2242cb42f5904a 0x100613383598852 0x195222bc35105ea) (w 0x38da040c0870102 0x20412581c9008a 0x2a8c05182b71796 0x21741be82d905aa)) (q (w 0xbd422b87ef12fa 0x11ec484842d0cce 0x2a8a040c3510502 0x21e42e87ef13de) (w 0x14b4286839d0675 0xdf62908d1a8503 0x82222bc48d0ac1 0x38e2234c60f03ce))))))) (q (q (q (q (q (q (w 0x31a2236cbb50e0e 0x14543358475847a 0x1f2c401811d036e 0x6de40a8ef509fe) (w 0x197a23cc7430a69 0x2a3c16d8df3035e 0x140c42b44b381e2 0x135674c83e88983)) (q (w 0x3c820c4c189070d 0x4e470444e5809a 0x13be30888e889db 0x1a5a286c4df1c75) (w 0x1344a6451d89c2 0x14b66ed8ac88a43 0x1cca105c0070415 0x24840af8537911a))) (q (q (w 0x38e4214866b0dca 0x145609285148a77 0x17e102823100bd 0x183c70b85251a79) (w 0x14fe18d885a8463 0x150e60480f707cd 0x154e78e8eaf124d 0x33822abc1c31925)) (q (w 0x173c18f414b8296 0x39430f83e5023a 0x173c16b40e585f2 0x131a175c2f305d6) (w 0x97c711431f8342 0x34c71f85990faa 0x9222acc03d107e 0xb940d080890fb2)))) (q (q (q (w 0x36b435880fb0faa 0x158403185588ac3 0x203423d89091932 0x38343d54063807a) (w 0x20ac71c866b09ae 0x203426f881d09ba 0x36c4194559807a 0x54c12f80791642)) (q (w 0xce42ac87d504b6 0x210c3fd880d103a 0x137c026803d038e 0x54c51645619932) (w 0x20340e0825b04be 0x29042884565807a 0x3ec17281a10492 0x1f5404484d70f56))) (q (q (w 0x19ac484889f0aca 0x20ec1bd811d08f6 0xf4421880d103a 0x13426f801f0acb) (w 0x18c64c84dd1056 0xc0c32e40638ac2 0x2f2427a8599068e 0x1fea2b0c4190db6)) (q (w 0xf5e1eb806380c6 0x210c5678565107d 0x1fdc26b87a28acb 0x1eac0b885648acf) (w 0x1f5471c866b0ace 0x13426f801f007a 0xf5c64c84dd1056 0x18a1ebc68d1642))))) (q (q (q (q (w 0xf5c0158cf1183e 0x2fca031c03d101a 0x71c6048b9b0e8e 0x71e03185590faa) (w 0x10a445680d31675 0x137c06d80fb007a 0x363c2acc2e507af 0x1dc124456580c6)) (q (w 0x10a44908e5a8acf 0x10a449085668ae3 0x19fc06b81188acf 0x47c0a5836d101a) (w 0x17346b585250aa2 0x15c42b38dfd0b96 0x20ec2ac81a103ca 0x18c00f8005007a))) (q (q (w 0x10a445683d70472 0x6640ce81c709ba 0xc2b280670aca 0x71c283806309be) (w 0x14445c9882a81af 0x37f42e685250296 0x15640d085710ace 0x35c05b80671076)) (q (w 0xf4283847b113e 0x137426f801f0006 0x2462033c1c700c6 0x80c6d6825d00de) (w 0x19c3ea81c10a9a 0x1374031811d0e0e 0xa946d640d7838e 0x71c26e847b113e)))) (q (q (q (w 0x79603180d7016e 0x3c0c06d811f0925 0x35bc23b82e70656 0xc12d827b033e) (w 0x79464c81c10c76 0x19c3ea806301ae 0x71c03387d51cc6 0x18e00184df00c6)) (q (w 0x19e1bd84731d61 0x2e2a06bcc5b036d 0x11418c41b7876e 0x1bc12e41c7862e) (w 0x9ee503881283cb 0x47214bc2970c61 0x385218bc37b07e6 0x1b441f443d78c76))) (q (q (w 0x31ec0e543f3928e 0x43405a8bf48397 0x36f22acc11d0cd6 0xf2427945658a36) (w 0x474383840b07de 0x172c6b580b68acf 0x97c43a84090da6 0x11c15587fb07de)) (q (w 0x1e6c08780390252 0x2034086863b1902 0x56408f80df007a 0x1b6c0ac85670306) (w 0x156408e87070832 0x4362b284e11b7a 0x43e2be86531079 0x474335810d1531)))))) (q (q (q (q (q (w 0x11740eb410d9b7a 0x1ac4541844506da 0x244b082ae8307 0xebc05789750586) (w 0x60c23f839506da 0x3c2708d670d62 0x2be18480ff09ba 0x137400780ff1811)) (q (w 0x2be08687ab015e 0x3a32086c0791b79 0x159c1f780ed01ce 0x1c1c229810d052a) (w 0x36f427984c5023a 0x10a43668552821b 0xe7403c8ddc8307 0x1c1c2628dbd021a))) (q (q (w 0x2a646de410d823a 0x436086811d0cd6 0x1f9a07ac65901e9 0x36f420880af021a) (w 0x10a2057c4dd1072 0x137441c410d8b2e 0x2864057c0af02ee 0xabe58884bc82ef)) (q (w 0x46c240802303d5 0xabc27c4023815e 0x370c29e42af815e 0xc260578aec8587) (w 0x432157c2af0e35 0xb4265410d84ce 0x11c41cd82be875f 0xafe2558e0b12be)))) (q (q (q (w 0x158a22ec085178d 0x157a23fc4c5147e 0x32ea26ec045008e 0x32cc10444e183b6) (w 0x80e10187d48aa7 0x1f522acc0af1055 0x123c2ac454d8a9a 0x2bc27145658f56)) (q (w 0x15962b2883889c7 0x159426f80e30b21 0x18322b2c7ab0ab2 0x5a22b8c63b15ca) (w 0x5a63d5856502e2 0x176c0b383cf0e39 0x1fec21c839b030a 0xe3c41c84b71082))) (q (q (w 0x5a42378471101a 0x1dd408e87150cd6 0x38c057882b0832 0x59e057882b007a) (w 0x39642080e50fcd 0x2bc415816902ce 0x5cc01e80e482cf 0x2bc0b4882b02ce)) (q (w 0xe6c2da81ce82cf 0x47438a8471071e 0x38c2b184190eea 0xc14155835b044a) (w 0x1b6c28585a31082 0x5c60b485590832 0x2894006c03f0019 0x20744208433060a))))) (q (q (q (q (w 0x38c0b4880d15fe 0x1a1401e855902e2 0x1b6c08e87150cd6 0x39441541718832) (w 0x5c6057816902e2 0xf400883790fcd 0x5a40b3817102e6 0xcd46674167815e)) (q (w 0x5ce12f82aa82e3 0x1f520c2c6650fa9 0x176c25b422597aa 0x106401e88430eea) (w 0x1564420804d01ca 0x396057816902ce 0x199c38982eb08dd 0x3943d541679102))) (q (q (w 0xfc1e7824081cb 0xf2c38a839b002e 0x4743018493052a 0x385a00bc38f1072) (w 0x25940e183e70412 0x207426b8aff0faa 0x18c335871500de 0x5c08e829509be)) (q (w 0x38c07280af101a 0x32072c1690ab2 0xbc4342866b0db6 0x47420c8493052a) (w 0x38c072880d0fce 0x67a006c1690ab2 0x39626883fd1e46 0x5a006c0d30019)))) (q (q (q (w 0x2bc3f2882b02d2 0x20ba069c00d007a 0x137c214881d115a 0xf405780d30fca) (w 0xd8c00640d3801a 0x1f52006c0d302ca 0x343d540d38276 0x57c0238316801b)) (q (w 0x10341ea833100fe 0x22b438987051456 0x11ec1e584c501de 0xdec2de8429085a) (w 0x1bc4b687588277 0x15620b4c00d02c2 0x38342a142418ce6 0x2bc0b0806f12ca))) (q (q (w 0x3022175c1c3001a 0x3c175831781b6 0xde608e866b001a 0x3af40068c09001d) (w 0x9042ac801701b6 0x814544828a871f 0x300c4c18abd1aa6 0xfb4104837901ee)) (q (w 0x70c7068c091b5e 0x8161c7800d001e 0x5121bcc6a90365 0x9e42e941458ae2) (w 0x2c3c498869f0a0a 0x183c30685250bb2 0x10643a98ba71086 0x15d21cdc463135e)))))))) (q (q (q (q (q (q (w 0x97412c82331d36 0x1f9c1cd819f040e 0x15545ea8b29107e 0x47c542850b0c76) (w 0x8ce14a806f0926 0x176415c84e70699 0x183c306857f0a4a 0x1d4c5d3839b1086)) (q (w 0x97624584850832 0x84c0d0827905b5 0x1f9c41f825d033e 0xa5403784290d9a) (w 0x51212ec0af1056 0x122c11941458c76 0x8ce057882b090a 0x20e41198b2904b9))) (q (q (w 0x3c249811f028a 0xe3c54282050a16 0x2bc10283a9001a 0x9761d480168467) (w 0x2bc102882b0466 0x27141a981dc840b 0x1fc094860083bb 0xbdc0d986a70cb2)) (q (w 0x1b3414d89c505b6 0x315c10241b38852 0x20340b38840840b 0xe8c082884282cf) (w 0x59c420880d0dbe 0x20aa082c82b01e2 0x369c3c042338ce6 0x77459a427998f6)))) (q (q (q (w 0xae637286cd0cda 0x3423b8677033d 0xdec5158a42871f 0x342a1cdc75d081e) (w 0xe8e307860d0a8a 0x2df21eacb4b033e 0x20443f5849f0306 0x3c720c1c11d0cd6)) (q (w 0x384a0eec0f103ba 0x2a9c1c743e788ee 0x8142838cb109c6 0xe3e31d800d001e) (w 0x1fec33981050fcd 0xf541c78559015e 0x141c65884e31646 0x18ec006800f040a))) (q (q (w 0x840678118820b 0x7a445882870e8e 0x83c26880e507fa 0x138c658838f020a) (w 0x141c31d800d001e 0x81c13c4105840a 0x39470941e98c76 0x18ec553800d08ee)) (q (w 0x1f9c17987dc840f 0x20343398841107e 0x4140f482070ab2 0x3c102850709c6) (w 0x17a465c4279801a 0xae4307860d1086 0xea414a842900de 0x9e440687fb0fce))))) (q (q (q (q (w 0x81c2aa80af0472 0x141c271810503d2 0x20e4006800f040a 0x1e040cd828a840f) (w 0x7a4103820f01ca 0x3400784e3020a 0x307a072c2050a0e 0x1832082c60f095a)) (q (w 0x14420f4c467157e 0x81e1bd8c4f147e 0x144403785251815 0x81e13b837b040e) (w 0x338412f85fb0b31 0x2104406883d0762 0x25c14681a113ce 0x1cdc31d82e305ca))) (q (q (w 0x20ac00b80db085a 0x20ec12083cb094a 0x814006800f157a 0x7a204bc0e5015e) (w 0x26bc4158105187e 0x2bc216873708c6 0x6842928e4a83d3 0x5c06d82e51a96)) (q (w 0x1cdc0cf809703d2 0x20ec057882b085a 0x394006800f157a 0x81441d4097840a) (w 0xa1e0a5883c84f3 0x2f641fd85cd0a4a 0x2ffc65b822f0342 0x814006800f04ee)))) (q (q (q (w 0x8c4004428b81ca 0x10b439b828b107a 0x9dc19e86b101ca 0x3400784e3012e) (w 0x183204bc83904f2 0x12344208b4b1da6 0x5c00683f701ee 0x15641d783f701b6)) (q (w 0x3400780af09c6 0x34007863b1522 0x25e07280971072 0x20ac41081830ffd) (w 0xac20f4183815e 0x2b242e28a748463 0x2d2c0e6860f1656 0x2f7402e80e50482))) (q (q (w 0x3400782050116 0x9e604b84e30006 0x9e426285e10c9d 0xc0458bdd00ba) (w 0x25c415800d001e 0x2bc102811d0e2a 0x119408c405d89c6 0xdc03780090192)) (q (w 0x340078bdd033e 0x86e072821b040a 0x46c08c80cf0325 0x21ec0cf82310042) (w 0x9045a58b2b0436 0x138c04b800d001e 0x5a010c0e500ba 0x2bc010882b1d7a)))))) (q (q (q (q (w 0x52c4114021812e 0x1cdc08e8707040e 0x393414a405d885a 0x68412d806f189e) (w 0x1c1c415818300ba 0x10242e48525023a 0x9dc228822f0b96 0x3400780210332)) (q (w 0x25c057820501ca 0x84c69e849e80bb 0x1741fd883d046a 0x102427984a50c66) (w 0x8bc2e485cb0a4a 0x1cdc0cc827708a2 0x3c31d842d0042 0x20ac0728205001a))) (q (q (w 0x8641c80af012e 0x19ac0ae811f0289 0x9dc1b5405d823a 0x2d2c1d4805c819f) (w 0x2bc006800f0466 0x8404b882b04ba 0x7a41204021815e 0x2af4102819f1076)) (q (w 0x25e072800d001e 0x1834420814f1079 0xb9416281a1107e 0x25c00b80db05c6) (w 0x2af42168737033e 0x20ac41d800d001e 0x81405780e50042 0x14940d08286812f)))) (q (q (w 0x20ec119860f19e2 0x67410280af01ca 0x37cc0a7411b812e 0x1bbc41f82b114d2) (w 0x20f4281834306ba 0x13141e7842d0e6e 0xa341d841458796 0x210430682e30bb2)) (w 0x5c06d8145828a 0x20ec04b821d0236 0x81407280211056 0x97815e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(6,1826968),(7,123160269013145),(8,139102583791803),(11,1008854700881346582),(15,15101321425),(16,1085490670465450016),(17,1049456921415983254),(18,15503909071),(19,8486322025807343861928),(22,963884132261617799),(24,3154378774),(25,911196411547329493163301142575),(26,76171477306276165736333480),(29,9150666053128802877545),(30,1581239),(37,91283197620910218216964143),(38,16980386015),(39,16846266539),(40,13577925140668169986156),(41,3210026235240592629789),(42,1013416029835419671),(43,16980385979),(44,139105067270384),(46,75263860361136889445744662),(47,61057284826165919385501835),(48,12987192428367037726752),(49,123710024900743),(50,16980599024),(51,846782119921144469815990378511),(52,1121499123834839191),(53,1139547611097325760),(54,128104447197230),(58,1504258905759932423),(61,8634112159971266789426),(64,614090803521155609590000640032),(67,74962256072979098611605536),(71,824191721117319194),(73,75566534713555744942579881),(74,117659959230615),(75,67708074011069503561801760),(76,76170997641370311213834382),(77,1414162722144362522),(79,68727597793372),(83,1062978719843836079),(85,157239759601690),(87,1827031),(89,623994324019996187068288327850),(90,12215058455),(91,1121499123834781831),(92,8486502173637977514081),(94,116010692018355),(96,33853944816841031007215656),(97,2398324453952643661847),(98,960732746783178471124440047654),(99,118210050842771),(103,8892366574258851537069),(104,1035945567408742414),(105,1121528812326428718),(107,8855301948774091194415),(108,7583834168),(114,1058469072701227040),(117,11437373171306787553299),(122,25993897478173524536410118),(124,64987511238522682488291475),(126,6491148537296048619942960259514400),(128,999917329071923347),(129,118209782341767),(130,13208990253700715700294),(131,9150422813657874776121),(132,13577312604388663763017),(133,12322934001327489499150),(134,508942495175147534),(135,130307833249834),(136,1630361895557537869),(137,1612345298024603689),(138,7464223873909382567510261274902572),(139,995412626375909526),(142,428),(144,8892344075503846113422),(145,224852074258438),(149,2139948428184489377798),(153,1040455770481967273),(154,13577366650333239771216),(155,916183835864812461557218558002),(157,3800466176732373311520),(159,614091105900306089425726202024),(160,106114953084974),(161,2398328957551801221134),(162,326709956828384973946903407904817982832672),(163,86447494099214436525146126),(164,1751947539684941842),(165,58830852251686),(166,32038784983802034270830602),(167,13208413754460539248678),(168,343),(169,1572897),(170,34155733450810477121011761),(171,886435798775146797731880108079),(173,9150621010532305518689),(175,157232310468622),(176,157232310435854),(177,1414166021082071069),(179,127248592964239793381105686),(180,5801321324425933384387613738401814),(182,25994783138088232987738118),(183,130872972157216656732839950),(184,411078048215947592297046454630857218318378),(185,1441249191900151840),(187,14429577351),(188,123158188490785),(189,136343267500057),(190,1441187618644951069),(191,2515258979331053197700459567472688),(192,481917599413035034),(194,9150666051479267237934),(196,1013431975841865881),(200,76171477301774764258885692),(202,16846184635),(203,222104838832168),(210,1000363755068018761908720402476),(211,13208413748962376736809),(212,940872213253296423671303733276),(217,2454424125688328239786590503845894),(219,13355924648407215857675),(220,999920627204333703),(222,15033884705),(223,1040455771018895529),(227,1414163272303001611),(228,43433863675930),(229,72544220164528519129718957),(231,7626485626316221622787699097608236),(235,7379454318343925956742),(236,891425031574052344718489616454),(238,52178486644004665409261417288239005728),(240,123708011454488),(241,102262970916929),(242,96218677297167),(245,15637487750),(250,1013423728565338269),(257,102815948431406),(258,127008627220672),(260,136901748514982),(261,8117405148284489687179),(266,7600923335263932358715),(267,139104395567159),(273,138554572750913),(274,129205166882862),(278,64987621918987124745617555),(281,136354475982937),(283,108208011494538642077917263),(289,14027415695),(290,11142342363015744405542),(291,36574286156377732552253472),(296,1121531011685253288),(298,792729752825872427),(299,62129319632943),(302,8265105215403600830496),(308,157240565883023),(314,5301862426),(317,8633941019883402027051),(319,1835041),(320,113652235457531251960594505),(321,1004405533523198098),(322,33),(324,1053968769527603264),(327,4612167936026800963631),(329,13825630351),(330,2147663886),(331,37480648475195075696345126),(332,2029376059480614297610),(338,108208011521562439939965007),(341,1441187618644951072),(343,123709487841437),(351,8276094731445308140653526317793302),(353,85765933981751),(355,1585320401323098144),(367,623994323613987603633131610144),(373,708171526165495961091894935574),(376,105563317280823),(378,5030631855191235327246594361122848),(383,6510313551),(384,72542633564303475236790304),(387,1139513522277163178),(388,118210789040281),(389,36269877760486248263516184),(395,127005875363863),(397,264937304471315608136763785234),(398,9261387039519393898649),(399,91816402411590),(408,3210107309380807507974),(413,1693419988130267224),(415,1693419988130267192),(416,14020088509751536082989),(420,9298194926832661831741),(421,503677388511116231227065908077701942927404),(422,1657386792527921232),(423,15975704609030874193934),(426,487304290122605574295806762269036482232358),(427,463901001410535466),(428,355820107911782432),(429,1441187618913452064),(431,1657386792527921200),(434,131956429406289),(435,1711436585663037500),(436,216059672625224),(442,9150449853955188408377),(443,8276050094276458852956317082550282),(444,30829305680793252013359110),(446,1139543212648317134),(447,1585320401323032608),(448,193521630584920),(449,1053968769124950074),(450,12987052816778924843040),(451,1013431975841890461),(452,1040453574143320214),(456,1040455773166362759),(457,8523413693231168536710),(461,58492969225598849587264305239272579104),(464,1053968768856514614),(465,136905372565685),(468,14362787863),(469,8486502191235264553166),(471,8634040110628063273095),(472,128658296438834),(473,1711436585662906428),(476,1486232412488294410),(481,1657386792259289136),(485,53332488683552),(486,1135012671697158205),(488,37480722275687667310362664),(491,8670987650766634082443),(492,136903090692231),(494,15975443353523980722208),(495,139104932995279),(496,1288113062150406158),(497,136904030388424),(498,30790016974870),(499,6863013050370573410442),(500,11806461178467179749408),(502,127005875372207),(503,1504246261309063182),(504,4464621008333423632416),(505,36572404390320531703070746),(506,9335065932723656450247),(507,842273747377684630),(508,792356587177400500631468638240),(511,139104597278907),(512,508950192964624416),(522,15200626076826045120544),(523,37783396411916697859399712),(524,413),(526,8191178623677325320289),(529,1020135437826175645975857856537),(532,432),(534,420),(536,508942496047685664),(538,12618689922693643943958),(541,14020646961052125765691),(547,544988887064903712),(548,481918149437284378),(555,12987052816778589241376),(558,1842015682263474191),(559,139104932995150),(560,563012083009773610),(561,416),(562,10133700622),(564,136901748514985),(565,9150666050929243381857),(566,864735114222420015),(569,188022327394323),(570,86440373038948906868932637),(572,15053047625036465766440),(573,424),(575,72844274430684240670031904),(577,1040449725315375251),(579,1824024375511933004),(580,100616656707630),(584,62476251402708055010567876863376916520),(585,2147696662),(587,1837521980254421017),(590,96722588789153246367678496),(596,4362461216),(599,563003285104230429),(601,6287836686234260446678971253407754),(604,623997044324487282064853745838),(605,11806208973589042167833),(606,123709890822301),(608,1080992560946405475),(609,100955858475349018097082400),(610,53332220182560),(611,58830784872486),(612,1666460512773005362),(613,8634008573885799587975),(615,8486434621845811880075),(617,916151800548483178192161341490),(618,36573216069578322816008206),(620,1581110),(621,100609676402720),(622,58830448975883),(624,1360118426701742121),(626,1139534414742790297),(628,7785431122),(629,1657386792259280944),(630,12482486299),(631,1139543212648317130),(632,14905446625006609326090),(633,53332488618016),(634,35738154827808),(637,58830784905258),(638,26391433527334),(639,8855301948774091194429),(640,463901001410535438),(646,123709823811791),(650,32989308600349),(651,3579060206902842753046),(653,5301862422),(654,72846304045475188767637681),(656,139104932995297),(662,8633913992795529773191),(664,131954281152545),(665,123708011577497),(667,6491118808599484406086204083363854),(668,297139463225581012236298698758),(669,58030837683970552075911182),(670,32989308706842),(671,41875428258099370294367663538965790738),(675,11806479192865622130720),(676,1085491220154155041),(677,32340795046248860879224838),(678,8892172917275247042606),(679,12987624833859011223584),(681,76171514195260712320164020),(683,9187564043223428407471),(684,1826902),(687,58830449360938),(688,14315236417676849315872),(691,436892599731879950),(692,12282200097),(693,463901001343385614),(694,123323420671523352985853984),(695,96723215973969593341706272),(697,1072108970797933207916078432278),(699,1116998272919207993),(700,1139539912234213546),(710,33853944816841031007174696),(712,13824688150),(716,35737886392352),(717,74962293209700666021634190),(718,9335178533709792477365),(721,1499200),(723,1612416773058781282),(725,9298240003512141021240),(728,20771641892937597656682705808196436000),(729,32038452901873012317683722),(732,32439284351002),(753,14020606488581077958716),(755,131954281717937),(760,36574175444396339576037408),(766,37783396411922745173442592),(770,7785300018),(771,35738154893344),(772,75264635367608206803747022),(773,481917599077490714),(782,14020088509751939129436),(788,6490532023206920968054703158140934),(789,6368939076971017257972522568499240),(792,59380809392170),(795,1012672735236750103585097056288),(799,30239925518358),(800,7626810005599242411798720026673208),(801,1693422187489067064),(802,1585329197751697440),(804,10200997911),(806,1585381974309830688),(807,1540331134025130054),(808,32439351566358),(810,213856219643910),(811,69521425946094037854437510),(812,216055242899462),(813,74962256293718160435380270),(814,213308745809960),(815,222652312666118),(816,224851335921670),(817,224853617901608),(819,3449143),(821,3514655),(822,3547451),(824,1441218405574451232),(825,136354474958935),(828,9261301471128218878152),(830,216057524879400),(833,517290344743233387603466977292448157933625),(838,100617059221639),(845,220455571390504),(848,8523413693780991590574),(849,596758736424482141547269578918),(853,3186987),(855,1752057489169580054),(856,100617059246215),(858,563016481458970684),(859,1396163717200535590),(862,3186995),(865,69521425950597084236365958),(866,3383607),(870,3547447),(871,7932964743440822968476),(873,131955220553809),(874,1697889498870243350),(876,9261351021170822717648),(880,127005875372078),(882,3547457),(884,3099395317538511470598),(885,3219787),(886,113261911916559),(888,224306009833544),(889,3318091),(890,9224214310602153345158),(896,9298240006267967332527),(899,3514703),(900,121504424468540),(905,3449175),(906,3514711),(909,123709488234656),(910,4575211411229903487004),(912,1288077325875019802),(915,17531416866987303042629638),(916,549710062648836114465542234251),(918,123709488251030),(919,1000367381845491118793814278184),(921,1441187618913386528),(922,12886179873),(923,3449191),(924,3416427),(928,7261399777570449922926840881152070),(932,3481963),(934,136353267253263),(936,4612194978516896579613),(938,563013732679901276),(941,8302003220902328230038),(942,12987016787981905813536),(945,1013430876330533017),(946,3449203),(948,139104396075184),(953,623996742093032377856596467912),(956,623996742093032377856596476104),(959,37783396497502685851615297),(962,70729023460508926341406892),(965,8486515702034012422344),(968,9298244509318241452204),(969,8634076139426088837262),(974,36573880323514957748928556),(976,1139548160853287117),(980,61484056360821860128728594972676866118),(992,911198831170329078187952701488),(1005,9150639005139001606187),(1006,36574175444400737622622240),(1010,117659959230487),(1020,2398342472750273396758),(1029,8486466157489234174016),(1037,1139534415682314393),(1046,72846525437937515333279914),(1049,2398346971950310670350),(1050,136901681406118),(1073,100949475365906288218857546),(1077,1085462629361762350),(1078,3383583),(1083,83571004416057),(1084,562985690770702365),(1088,3449209),(1089,3088705),(1090,508960090113040416),(1091,16174817326),(1095,13872496542763753201752),(1102,1013431976379031709),(1103,3481959),(1106,9150666051479267770566),(1109,1053968771675086944),(1110,3547423),(1113,11142297321521979711530),(1114,10470252679),(1116,76473708761179823164465352),(1117,9335169526511544615112),(1118,11806425149669892284448),(1119,19646963250823611354791942),(1123,1441257446358351928),(1124,12282380311),(1126,1040453574142926983),(1127,1139543212648308912),(1131,1020099166546597742856454406176),(1133,11437526296992653131814),(1137,616566683599807453082953302169),(1139,1044962122311065775),(1141,1013431976714576029),(1142,139100771729562),(1143,3514721),(1144,1085491220153893021),(1146,3416379),(1148,19647221518752543628550150),(1150,86322065752122),(1151,3099395317540793450536),(1152,1277985),(1154,139103322218696),(1156,3481903),(1157,123709286916303),(1158,36574286084320138514333728),(1159,1445703312900284454),(1163,1292580925569687590),(1168,3547439),(1169,999913480378474635),(1174,3416445),(1176,213310893555784),(1178,16980361403),(1179,16779059415),(1182,139100771664026),(1184,113643491624268673533354039),(1185,842269349062525062),(1186,16174817455),(1188,16779059407),(1196,1612425562709311558),(1198,15101075609),(1199,1837521980254511180),(1202,1040432130981970062),(1203,9298240005716868702286),(1205,8486340029205837258813),(1207,9298212941231439749181),(1209,13208413754460270542886),(1212,932347939015483531),(1215,118211393020039),(1219,1035930179346415643),(1222,102816619372691),(1227,12282150951),(1228,8634076139426088599690),(1230,126456051392551),(1231,1135043459364593742),(1235,1318502717786347765770225310580742),(1236,1918659564040838266886),(1237,32340684347767820887670790),(1238,13872496542762679066649),(1239,3416435),(1241,11142315338119445266446),(1242,9150639008432972570679),(1246,7932924208295196278922),(1247,8633913992245169733770),(1248,9150404801458388541468),(1250,1396148323836420118),(1251,2066283061724913516558),(1253,132505379938511),(1254,76473708761182573218447534),(1255,13208332681418425950255),(1256,1126029114626760843),(1259,1139543212648317098),(1262,96218677321870),(1264,8892330556458223648903),(1265,614091105900292574227858055366),(1267,623996742093032377854448730280),(1269,132506252443855),(1270,68727597629496),(1272,14020088508102268911676),(1273,1288072927291637782),(1275,1288061931168702486),(1282,100957481266335730660638790),(1284,121510196502728),(1286,123624987840968476690931730),(1288,1914056233065988110),(1291,132506252378321),(1293,123709957972128),(1295,1085468127255675049),(1297,1139547610023600335),(1301,1504253408134668358),(1302,562985691509030944),(1303,562985691509047338),(1304,11806479192865420607517),(1305,8855450587356695478418),(1308,563012083009781840),(1309,13356005721448725102666),(1310,12953297049),(1312,132505110650929),(1313,846851936088311591789258203212),(1320,999913480378343563),(1321,9335178530411660304589),(1322,1085494518957400233),(1323,12987052816778052313120),(1328,563013732679901244),(1329,1139534414675976345),(1332,544999334170386520),(1337,69521425946094587946287304),(1342,8634076139976448901318),(1344,13208413754460270772294),(1345,14161469587),(1346,16711999657),(1349,68727597662268),(1351,1396163716999209010),(1358,123709823836368),(1359,76171219020329538498928782),(1360,1842040971433844776),(1361,544971292731113504),(1364,4612194984015663063088),(1369,544988887132012576),(1370,134702389682331),(1371,1581105),(1373,792727003308638254),(1374,102266863739049),(1376,544988887400448032),(1379,9150666051479267893455),(1380,8633913992795529773222),(1383,4612194960923368480800),(1387,2039925),(1392,122060220825798),(1395,15772401851),(1396,132506990485703),(1402,1630361895557636173),(1406,9150666051479267508390),(1407,12618608822715979259926),(1408,157233317150746),(1410,9298239982621621100591),(1411,118207768879242),(1416,122060220801225),(1417,127008492937417),(1418,203426094538802),(1421,16712007797),(1422,1288131758478589974),(1423,8560329705972183711912),(1426,9187564032779745624237),(1428,16712081639),(1429,16712081609),(1432,37782510950181813489213480),(1434,11806479192865622065184),(1436,1126002723395109034),(1437,1288142746280001558),(1438,17531343052985563827470346),(1440,842273746773524627),(1442,1080957378587271217),(1444,16980467934),(1445,16712081577),(1447,9298280541413661376712),(1455,16711852213),(1456,16980582613),(1463,14430101705),(1467,1842034374364004401),(1468,96768432914478),(1469,76473450479738993033724076),(1470,1288077325875019790),(1475,9298244509318241714379),(1476,132504104468526),(1484,76473708756678421217968300),(1489,37783396371375504784556064),(1491,16980582581),(1495,8597218666330316988586),(1500,1126002722925133963),(1503,1058448728716075162),(1504,9297978754048064987190),(1505,96768767647759),(1506,1116992771535577142),(1507,224854087524358),(1508,11806479223652350337056),(1509,1747432393037717551),(1510,1013431975909327005),(1512,1819489987075645487),(1517,8191286724913870004363),(1518,8486322025257252274310),(1519,896312544523829383),(1523,9150512907648506642489),(1525,127008760193063),(1528,137451504222355),(1530,157235464634390),(1533,134702389682322),(1534,999917328065159306),(1535,9150670557827942441133),(1540,127005875363990),(1543,1396148323836420134),(1546,1040455773166624934),(1548,31131758528153741401669642),(1550,118209782390931),(1554,127008023109782),(1558,127008760782983),(1561,1121528813870399654),(1564,619041052521112706395909251211),(1565,128657693171850),(1568,1049465171377447046),(1569,8707673947492133757067),(1570,16711917781),(1575,12322888959833724805134),(1579,15033958433),(1580,927843788289327131),(1583,13208350699117684908079),(1588,1288061931168702478),(1589,164378196393990),(1590,6899902037667010003095),(1591,1126002722992414890),(1595,9335169526511208620205),(1600,136349643186265),(1601,1121528813467541680),(1604,968374537145409671),(1605,8670987641421523443850),(1607,138548934877277),(1608,9298172445125791449244),(1611,8191196638075767971982),(1613,58337570675922776699854991),(1615,138553498763357),(1617,623994626140594960057253593254),(1619,1040455770549117063),(1620,96768768532615),(1621,9298280541413661106343),(1624,9224457533572756398253),(1626,28110587807869520008265734),(1630,13577348635934797389872),(1631,9187564045425672847533),(1634,1085491220154384596),(1637,8486515702034146640072),(1638,8486502189586064195784),(1639,6125540257300004097690147737665578),(1640,1121523315976298665),(1643,5091464235976343886985853390094470),(1646,8486466127797655748697),(1652,8597218688323167076558),(1653,12953444525),(1655,16443400338),(1656,102266863780006),(1661,8634076139426289926282),(1662,9298280541963685331113),(1667,67103315845260171661222038),(1668,132504104632497),(1671,927841582420713487),(1674,14832787611),(1676,8892389088408227872910),(1678,138003139313814),(1684,13208337187767973437478),(1689,9298194954321929101383),(1690,74962293209700666021634215),(1691,166033839480874),(1692,9298276032309361516649),(1696,14462490573459618586630),(1697,138554170392762),(1702,1581089),(1705,932341341542989970),(1707,4787230567801684267853193982386351),(1710,85772310077578),(1715,118209782366361),(1717,1067475719784079514),(1719,842273747646120104),(1720,138554908500148),(1721,1135039055613829232),(1723,18438258805648117498970122),(1727,1135012667334762560),(1730,69521020050158875686846614),(1733,1040455772025577647),(1748,16322417233370934451429382),(1750,15101321294),(1751,127005875388591),(1752,1040434330542112918),(1753,1117021358502240355),(1754,1040437628540108969),(1757,1126002722925289619),(1759,132503030800430),(1766,121509860958346),(1780,139104932692168),(1781,12322888959833657655343),(1782,1396163716999208998),(1788,96768433111086),(1789,222654258888719),(1792,96768432128039),(1793,93469629595694),(1794,1824026575072108616),(1796,12483526683),(1797,1837537373954220104),(1800,74962256293718159898493070),(1803,102266863665299),(1805,932341891634380939),(1811,72844680538322124993282214),(1812,132503232192687),(1816,13824811023),(1819,213858702778378),(1822,112443752373287389384572978),(1823,508942495779250208),(1824,13872496542763753201720),(1825,16711852243),(1826,1004420378473799833),(1828,891425031574052344718489354278),(1831,767614100285683728870908674075),(1833,2176950012070290743302),(1840,1085495068646301872),(1844,36271058496239748084465688),(1849,13429788193594314154028),(1851,492749472607348385689250130003689879191592),(1852,16711999689),(1856,1010267275345448851108805279782),(1857,7261399777570449922909246547361830),(1860,12282282007),(1864,11437801047356919398438),(1865,129205167014042),(1872,160950038866115298091547713542),(1876,131953543487662),(1877,1040445325121503367),(1878,96768164479022),(1879,3288653839),(1882,238053864243226),(1883,136900943093902),(1884,9335178538109181444277),(1885,13577366650333239713857),(1886,12214525975),(1887,932341341542989959),(1891,1288129554824822810),(1892,16106922065),(1894,1139540460647653546),(1896,1085491220153868441),(1902,9298244509318174482601),(1903,139104060407925),(1905,100617461899411),(1907,76171514195260712253055156),(1912,128646820257835),(1916,1139548160853024941),(1918,3408064),(1919,68723839205405),(1921,1245217),(1925,106114751733806),(1926,138542827675677),(1927,842273747645841542),(1928,33853944816850376856051752),(1929,1396163716932059174),(1931,132503030833198),(1933,195614173428622344027323498511),(1934,2914878330061172637728),(1940,1504245711217672239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2496832 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1234420846900b9 0x3c1fb80db002e 0xa34141411b801a 0x18344c685d90762) (w 0x576006848d1082 0x5c06d81451075 0x156408d821d02ba 0x3941028021012e)) (q (w 0x21437440979072 0x28ac23983b7189e 0xdec431840f0736 0x1054198411b8eba) (w 0x6bc2eb8eaf007e 0xa6c5be87210d6e 0x20f428187fb0fce 0x1b3408e866b0832))) (q (q (w 0x20ec23189af0852 0x8404b883f1056 0x396057820501ca 0x394245841b0989) (w 0x2bc4158021107e 0x1bc75b40219072 0x19ac0788b7d00ba 0x3c11987e7023a)) (q (w 0x3e057882b001a 0x20ac12e80970042 0x8662b80af012e 0x36c08e866b05d5) (w 0x17601084df1812 0xd3a04bc1e31085 0x20344f980db04ca 0x474335842900ee)))) (q (q (q (w 0x2022072c05d0faa 0x1f5426f80e50952 0x203202ec02100ba 0x22406d883f02de) (w 0x97c1eb40e593e6 0x210c3fd8009145a 0x3455e819f1dc6 0x18ec6588063009a)) (q (w 0x35bc4e88bbe828b 0x137c31d8c8b0126 0x24c0a2880c8127 0x174283863b1962) (w 0x1bfc1dd40938042 0x313c0238661078e 0x2842ac8deb01de 0x20ec0e489f30112))) (q (q (w 0x474383866b0aaa 0x207404987d500ba 0xf9a049c02109be 0x2cc38081cb0422) (w 0x2ce26f804d001a 0x47433580e50851 0x24c6d680b30faa 0x24e010805d0a0e)) (q (w 0x22fa059cd6b1b61 0x210c40680ef1792 0x172c059882b0fb6 0x92c06d825f008a) (w 0x27cc08f80a10492 0x1f5405781c90112 0x47433584190db6 0x70c6d684291242))))) (q (q (q (q (w 0x2bc1c98b290342 0x18c26f804d003e 0x7e04985090042 0xdec41e8997098d) (w 0x2fd406d80931076 0x7c08e866b0ab2 0x3b9a00fc0211b5a 0x10b439b8237020a)) (q (w 0x20ec415883f06f6 0x36b402680af00ba 0x2ce00f80930042 0x19ac41e831f02d1) (w 0x8da072c37b023a 0x2bc41f819d0aa6 0x392026cdad009a 0x18c02683f701b6))) (q (q (w 0x20ec415842d0e6e 0x2bc02e801f1b5a 0x13605980210126 0x1f54044810d1019) (w 0x7c6d6883f009a 0x3af428d401f8042 0x7e057801f1056 0x23d420c86db01f9)) (q (w 0x7c40e404d88c6 0x2fd200fc02109be 0x2b3c02640219d7a 0x7e0a9801e80bb) (w 0xf4031c3a90925 0x28f470480af003e 0xf2a049c00d003e 0x9fc0498839001e)))) (q (q (q (w 0x327a007c01f007a 0x2bc008800f147a 0x3400f827f0126 0x3426f8e44801f) (w 0x36057801f001e 0x1f0c42082f300a5 0x245c5be400f8fce 0x7e2a284bc8023)) (q (w 0x21043e1833707e5 0x30243f387fb101a 0x72424987d501b6 0x124a029ce0902f2) (w 0x28ac38e4093862e 0x10445598ac1092a 0x2d242848d8b06e6 0x23bc52b87070c32))) (q (q (w 0xfb2057c00d023a 0x2bc4218a2d04be 0x168c41c87fb1082 0xea420884c2815f) (w 0x21043f382f30ca2 0x2bc41c87fb101a 0x1c1c33580530272 0x14e62b800d023a)) (q (w 0x177419982470369 0x1bc45e586a70a6a 0x198432a86590e86 0x3ca2057c2630032) (w 0x1bcc32f83bb0036 0x26cc12583150e5e 0x49c1318261015e 0x72459d85370252)))))) (q (q (q (q (q (w 0x20344208a570ace 0x22441c8c570ff6 0x1b9449080530faa 0x26bc335870711de) (w 0x142c77e811d0852 0xcfa029c3eb0b5a 0x1eac29283051dbe 0x3b4425f88e70d46)) (q (w 0x70c5a48e090a12 0x3420c87750126 0x231c76880b4815f 0x1f9c14d82f307ca) (w 0x10a4372880d0ff6 0x21dc2a340b3801a 0x2bc70488431da2 0x10a437287fb0126))) (q (q (w 0x12a43ea4093801a 0x1522049c093015f 0x24c05940e5801a 0x2c72049c0e5101a) (w 0x24c42040b3862e 0xc145d1405380a6 0x24e42087ab1902 0x36c10881e51065)) (q (w 0x302470b800904be 0x3be0e186b107da 0x24b40d481390165 0x1b74250849910da) (w 0xc142a3890d0db6 0xce407787ab0126 0x1fec5a488430bb6 0x315a049c00d1082)))) (q (q (q (w 0x345a440b381ca 0xdd44f6880681cb 0x171449140ef900a 0x70c4b2859b137e) (w 0x385c00440fd801a 0x239c35180fd0116 0x70c5a483af0a12 0x2034057800d004a)) (q (w 0x350a057c053103a 0xcea049c00d0126 0x97c2928b351106 0x3f62ed85cb0b8e) (w 0x220459a8a410675 0xd9c3c687890dca 0x176c19c80fd0afa 0x2104012882b0ce6))) (q (q (w 0xf7439540fd8ff6 0x20e407e840908ae 0x9441587d51082 0x1c244f540fd8ff6) (w 0x1fec19c884101fa 0x207405788430126 0x73a049c80d00a6 0x19cc4a08457074a)) (q (w 0x2be42082f31072 0x10ac76884230f55 0xfa41558335015e 0x1b1447786db0eea) (w 0x20ac0078a8f0d96 0x20742d6850b004a 0x203442082f300a6 0x1fec04987e70536))))) (q (q (q (q (w 0x362007c0b3001a 0x108446b405385e6 0x179c678409384e6 0x12a43ea81c307da) (w 0x3f6006863c815f 0x127419c884300b2 0x20fc3fd84290dca 0x36441f4059801e)) (q (w 0x16442087e705e6 0x3e4068153001e 0xdfa02cc1f7199d 0x15b2082c40b0956) (w 0x41417d8663092e 0x57663581fe828b 0x47445687070985 0x17c20b4c00d0852))) (q (q (w 0x9c478d416f881e 0x5e678e829504da 0x38da0b4c41102d1 0x24c463489f700fe) (w 0x3b40b041838e3a 0xa5422e84928327 0x3b407386608333 0x166c3ea419d8332)) (q (w 0x14da0d4c06f00ee 0xc6a0d7c15f11f2 0x58c4fb82b50146 0x13d44e081db024a) (w 0x47433583cd0c0e 0x3c0a0dac4290cda 0x11220e5c00d0312 0x1b0a0e7c1c9042a)))) (q (q (q (w 0x73c3ea868d1506 0x36c704847d107a 0x4743fd866b163a 0x40c05c41cf801a) (w 0x210441c87d503c7 0x56a0f2c00d1676 0x1a346c2415b801a 0x34240847d02b6)) (q (w 0x19ac0f280db1072 0x4ec40e41e5823a 0x3c41582331076 0x1f9c00781e51072) (w 0x7a619b851483cb 0x7fe007850706f9 0x1e417f85670305 0x20ec2648a570bba))) (q (q (w 0x19ac20c87231082 0xa6c2168765023a 0x3c3fd881d1072 0x60e30c81e503fe) (w 0x10241c684471055 0x22e41e28403080e 0x796006800313c2 0x79403782650a75)) (q (w 0x210405c84cb0faa 0x1fec0728183001e 0x60e41c87e7001a 0x4da0f2c2550fa9) (w 0x20ec26485030bf2 0x3c423f882b107a 0x1cdc3b2825f01b6 0xa6c2168aa30ff2))))))) (q (q (q (q (q (q (w 0x394007884105e6 0x60e41c87fb0306 0x5be40e816f107d 0x7fe41586d3088d) (w 0x7fc3f3800d03c5 0x60c420816f0faa 0x1bc12a416f801e 0x74c729815f0b72)) (q (w 0xccc19a81a10032 0xfa446d825f0ff2 0x1f544208aa305e6 0x5bc165829b0102) (w 0x19ac20c86db0306 0x3c2168667023a 0x5540bf416f9072 0x223c20d82fd0bba))) (q (q (w 0xf3c41f883b0fba 0x20ac223848d070a 0x1dd439180b912fe 0x7920aac00d0832) (w 0x57c2dc806f047e 0x68400c81d31ca6 0x97c3fc8333066a 0x2a8c17983e911b6)) (q (w 0x21040aa87e70536 0x47433584190db6 0x20e4007842d0cce 0x1fec0c1861902de) (w 0x5563088a528033 0x213a0b7c00d08d5 0x3041b3405980b2 0xd9c1818f1082ff)))) (q (q (q (w 0x151c5168bc90766 0x212c42685db0672 0x12ac06041838ffa 0x2f242fe83670606) (w 0x176c19c8a2d0a8e 0x10643c186db1086 0x60c2aa88410ff6 0x6420c86db0f06)) (q (w 0xcfa0c1c5ad0aaa 0x1e0c24a849b0d06 0x106453487530eea 0x201c3ff85270bb6) (w 0x5ba0f1c8051006 0x1743f341e5801e 0x210c0f281ff907e 0x15540c1800f03c6))) (q (q (w 0x359c41541e38032 0x12443d6828d03cb 0x114c17e83050c56 0x1fa43ba866d04e2) (w 0x10a45168a8b0c0e 0xce43bf82470832 0xb7c2ed8a690a4e 0x212c4228849109a)) (q (w 0x15540c181e30ffa 0x13ca0c1c019001e 0x1af47028561082e 0x44427941e38d82) (w 0xd1c59884950f3a 0xfa40d380ef067e 0x78c15082cb05e6 0x2f2414085d30152))))) (q (q (q (q (w 0x1dd439b87650e72 0x10642168efd0dca 0xe0c21485db09d2 0x201440088070ffe) (w 0x69e00c884281df 0x12ac17e830302fd 0x28b42fe86070f06 0x2b220bfc3390832)) (q (w 0x78e006841d17fe 0x78c3ea8e530891 0xd9c2be822702fe 0x1e0c12f82fd0606) (w 0x2c20c8a2d0c0e 0x3419c85ad0172 0x1fac14088fe8017 0xbf418183410742))) (q (q (w 0x1cdc25584a705e6 0x181c0bf87750f06 0xce420c842d0bfa 0x21042ed800b0bb6) (w 0x60c07785ad034e 0x217a005c00f0032 0x24e20c88610126 0x18dc2bf81091c15)) (q (w 0x214c42c885d13e2 0x5fe20c87830ea6 0xa020d3c5b110ad 0x1ad442888ff0a06) (w 0x12ac2538227034e 0x176c5e485fd06ce 0x28b42a381db02fe 0x1e0c39b80930672)))) (q (q (q (w 0x106421686db0eea 0x6400780ef0016 0x113447f400b8306 0xd040ed8af50127) (w 0x181c5458bc90502 0x1dd43c187370e72 0xce451684e90db6 0x176c20c842d1dfa)) (q (w 0x1ff44258845109a 0x60c00588ab108e 0x157a005c00f0032 0x38f4187855b1ce6) (w 0xcd4331874f0ee2 0x6621687650666 0x3be0f982270ab5 0x77c0bfc1d30295))) (q (q (w 0x140c30385990032 0x4c021865e8307 0xc3c249815f0abe 0x1dc471e829f0622) (w 0xccc19a8663032e 0x10b43b2811d0cd6 0x1f1c76887ae8087 0x10146e641a7801a)) (q (w 0x18cc127842f15d2 0x18442c988cf1176 0x275c277800d0422 0x2c0078507139a) (w 0x197c038815e83a7 0x1abc06f80dd0c52 0x9bc038c1970cba 0x1edc182859901bf)))))) (q (q (q (q (q (w 0xf3419983351da2 0x19ac20c86db100e 0x16ca0f1c00d023a 0x51c0f4823d0082) (w 0xc0c3db8ed10f9e 0x181c27a82fd060a 0x201c08e866b03c6 0x19244e24147801a)) (q (w 0x15540e9814683e7 0x1f0a0a3c00b1082 0x343d581d39da2 0x81619b800b060a) (w 0x1e7c038852f02fd 0x2420bfc7c90f8e 0x13c73082590416 0xdb406a859d0aa2))) (q (q (w 0x340cd84bf198a 0x1e142968ac91a6a 0x7cc0bf87e701ab 0x47433584190db6) (w 0x166412f842d0cce 0x5fe00681d318ee 0x1f1c28181f71ced 0x9943ea41d38f92)) (q (w 0x8142cc817f03e7 0x2c19b8333066a 0x1fec00781471082 0x81614f831a82ff) (w 0x1f0c0f48bc318d1 0x81e12f811d0cd6 0x9840e9847503d1 0x19ac2d682070faa)))) (q (q (q (w 0xc0c17e84f5023a 0x31dc06a41d38c0e 0x2c3f3825f001e 0x13d41f481d303e6) (w 0x1b6c39c87fb02fe 0x210400784191dfa 0xa7c29f40d5828e 0x3b443e7812502c6)) (q (w 0xbf418283030f6e 0x10a433681e30c0e 0x2c0a380d5100e 0xf4206ac00d1082) (w 0xd4c65e83c30452 0x51e29382fd0606 0x1f2a0bfc0d909fd 0xa7c0ae41d384e6))) (q (q (w 0x8f410f80410026 0x7a44fb8c6902c6 0x10a4336811d0cd6 0x1a9c25481b083c7) (w 0x53c33e8a81003a 0x13fc4b587c90a06 0xc0c179842d0e6e 0x20fc29383c283d3)) (q (w 0x7a427284091076 0x1d4c18283530f56 0xcd419983370832 0x7ce00e8d4083d3) (w 0x1b6c06c80df0f65 0xccc08e866b0832 0x37e0f48599066a 0x7a406f881b02fd))))) (q (q (q (q (w 0x7cc54040df801a 0x53c07782670cfa 0x1ec43d987af0a06 0x58c10281e282ff) (w 0x10a433681d3024a 0x13d4303830305fa 0xc14181817f1036 0x181c27a83e905fa)) (q (w 0x2c3fd80e501be 0x106436d80d51082 0x3bf439c842d0e6e 0x36206fc00d001e) (w 0x215420c8753028e 0x13d206cc55510be 0x3c42080d904e6 0x36606a80df10be))) (q (q (w 0x19f4353804b0361 0x10a449082f30606 0x201c19a8333003a 0x4442c0834c8097) (w 0x11541ce86f08223 0x16642d58e4116ee 0x10643ba83330096 0x140c540814f100e)) (q (w 0x10b439b885510b6 0x9b46d4404b90be 0xfa421882fd0606 0x444025860709ea) (w 0x140c0a78a81003a 0x217c69c80d910b6 0x1cdc39c80df10aa 0x10b477e86db0ea6)))) (q (q (q (w 0x354420800f0832 0x27c1e483ee803b 0x10243fb857d00f2 0x1e742e68e610b92) (w 0xd1c12f84990a4a 0x181c2cc89ed067e 0x1dd400581070f46 0x2f242ed811d0e0e)) (q (w 0x1ffc00e84190db6 0x12c4060404b801e 0x13d454583670606 0x3b441e687bb0c0e) (w 0x1e0c2d686190096 0x15544208bc90bb6 0x7420c86db0016 0x76c788404b801a))) (q (q (w 0x28b42a38a8b06ce 0x176c5e4804b0672 0x106436d87831082 0x12e2aa85ad003a) (w 0x1c2060c00d1da1 0xc2a038c1db05f6 0x1f3416581250136 0x1c43da8ed1036a)) (q (w 0x1b6c336873901de 0x3bf430381db0cd6 0x47420c85030852 0x201442c8339145a) (w 0x1864005800f10a6 0x26e006804b003a 0x1afc1b385870d35 0xc0c76882a1079a)))))))) (q (q (q (q (q (q (q (w 0x3430c810705e6 0x161457a809e81ab 0xcfc1a3844b0f3a 0x2a406a860713da) (w 0x1d9439c8bc90ba6 0x13a436d87750f06 0xe0c20c842d1dfa 0x3562ed87ff1002)) (q (w 0x3d206cc00d09ed 0x1efc0948c4f00ea 0x31a40af80a1034e 0x3c0da81a9052a) (w 0x102408e87070cd6 0x163406c8ed10856 0x15f41e982270f56 0xbf418284a506ce))) (q (q (w 0x1e0c12f81db05e6 0x106451686071516 0xce42ed85ad0c32 0x2c025809b01aa) (w 0x2e006801d001e 0x11f41b984370f51 0x121c41580ff0612 0xc0c2c4858b032e)) (q (w 0x1dfc5e48375020e 0x1dd439b8765067e 0x106421685270db6 0x176c3ff880314d2) (w 0x121c0f2404b801a 0x65c315833b051a 0xce44288acf0b5e 0x12440f24075844e)))) (q (q (q (w 0x223c3158453051a 0x1f9c03a858d159e 0x76c214866d0eea 0xf4c30382fd05e6) (w 0x1e0c1b382271516 0x21042ed83390832 0xa040494075945a 0x15fc428850309d2)) (q (w 0xf4c11387ab00ea 0x76c17e830506ce 0x2a2c3ba87830e6e 0x10642168a2d0c0e) (w 0x210402583390bb6 0x203400e800f0016 0x9c413689a68017 0x48200ecf1d00fe))) (q (q (w 0x10ac54f800d0ee6 0x198c15f404b801a 0x2e0a9800a80eb 0x19431e40939652) (w 0x159c25a409b801a 0x67422981590e3e 0x4a426284f302f2 0x26a06ac4ed0fce)) (q (w 0x9c415540df8126 0x127419c87fa81eb 0x106436d8843107e 0x9b40768ea0820f) (w 0x3c740bc860704e2 0x210c19c87e70a7a 0x41c41f881d0ff6 0x2812049c09301be))))) (q (q (q (q (w 0xda41ce83a7026a 0xbbc07a40df8dd6 0x216042819281eb 0x18f4038831d0f55) (w 0x2562038c00d0ff6 0x3bc038882b06f6 0x60c089801909ea 0x210c1be883d0a06)) (q (w 0x20743fd85ad0bee 0x19ac20c86db0a0e 0x20ec2168737023a 0x1c60b4881c8033) (w 0x4ec52184e70875 0x1fec2aa80711056 0x47438a87070f06 0x20ec20c8723020a))) (q (q (w 0x6430c8d43103a 0x24c0058efd0e72 0x2d845704019801a 0x662083c399072a) (w 0x128c1bb839d141a 0x1c640948127028a 0x37c047827104da 0xce45168547020a)) (q (w 0x114c2fb80e51086 0x47438384c509e6 0x1b6c2aa839b0aaa 0x1c1c20c87530e46) (w 0x1c7206fc11d0e2a 0x41e0068843020e 0x28e453085251635 0x4e408341118672)))) (q (q (q (w 0x41e0058103039e 0x41c415848b0235 0x20f42818af50222 0x1ce420087d501be) (w 0x1c8c22987070e2a 0x1314279811d1dfa 0x1b4c40e883f0832 0x2c04987fb1076)) (q (w 0x172a00cc8390032 0xba40d740df809e 0x13404285470112 0x1b6c40e87e71086) (w 0x248408e866b0832 0x15541be87fb0852 0x3540af41078a0e 0x1f9c41f8085003a))) (q (q (w 0x19ac0ff86d3103a 0x41c3fd801d823a 0x3562aa80190126 0x41e00684370c11) (w 0x41c415843d0965 0x3bc26485d70bb2 0x3c7414d8503036e 0x20ec40e87e7107a)) (q (w 0x10b43b286670ff6 0x3be0058efd0e72 0x3c47348529026d 0x114c57a80db0752) (w 0xa6c0bc80e10a06 0x20fc00e84c509e6 0x20ec369881d0fce 0x1d9439c80ef0ff6)))))) (q (q (q (q (q (w 0x17dc2168efd0e6e 0x35400c80930016 0x8ac3b440199072 0x269a00ec9d716f6) (w 0x10c40948083066a 0x1b6c07a8181021a 0x15458e40938832 0x2c4c48284f911d6)) (q (w 0x35608e866b001a 0x286c15784590999 0x36c02a847d09f2 0x227458e40ef801a) (w 0x474335800d01de 0x3c42c840d581aa 0xf43f380d51056 0x41e0ea837881ab))) (q (q (w 0x11f421b8ad70ba9 0x3406d842d0eca 0x20aa089c29b0223 0xa6c2c880f10222) (w 0x540d941118ff6 0xb6c420881d024e 0x19ac14a84931676 0xa6c2168667023a)) (q (w 0x20ac03888388243 0x354285812101e2 0x35626c87fb0222 0x2714093810705b5) (w 0x36c61241078536 0x354088c0f11056 0x38240c583868243 0x123400b4135801a)))) (q (q (q (w 0x9409a882b1072 0x48406a84931082 0x8fc20a895e8243 0x2ca40838bc7107e) (w 0x20e43fd86b7002a 0x9441581f5002e 0xa542498b1d007e 0x354285803d0222)) (q (w 0x199c08e866b0832 0x35626c8121085a 0x176c17c86d51359 0x2d442087ab1086) (w 0x3566a680d48223 0x3478181891201 0x4e600681888243 0x393a0a2c1ab0d6d))) (q (q (w 0x51e14d8181133a 0x342038bdf17b9 0xb0429589a882a7 0x175c2e98137014a) (w 0x10b43b287370632 0x4de06d84290cda 0x10fa011c0230c1d 0x58e2eb85d3089e)) (q (w 0x1d7418983b90ab9 0x1bfc70585e309e6 0x1ce420c87830e46 0xa520b4c57f08c6) (w 0x5a45e380ed00e6 0x20fc421857f0212 0x20e441e81291076 0x35426c84190ea6))))) (q (q (q (q (w 0x8840fd813680e7 0x14f414d85b90a06 0x191209bc49301da 0x20f20b4c6611c16) (w 0x20ac41d883f026e 0x47433580730e42 0x2bd2039c0d509b2 0x15f4084871d0a06)) (q (w 0xe0425284530c66 0x19441d883f0c8a 0x10643a98723024a 0x186406a84630e72) (w 0x43868162826f 0xa6c2dc850303f6 0x19ac390842d0eca 0x124c07680e7023a))) (q (q (w 0x136403981371076 0x9fc41c883d01aa 0x1ce06a883a8003 0x10840b485290785) (w 0xa5416d80151d5e 0x10643a987230226 0x44e14d842d0cce 0xf40898a3d0221)) (q (w 0x20fc03981270252 0x5a2039c8431c12 0x2df435b848b002a 0x1cc41583a9002e) (w 0x49c094883f1086 0x47433584190e46 0x1f9c01e842d0cce 0x340008b49007a)))) (q (q (q (w 0x8840ae40179072 0x14f42dc80e70082 0x19ac0af87e70026 0x155401e811d0926) (w 0x600b82390002 0x1f5441d8257107d 0x9fc26c800101aa 0xf40a34001928a)) (q (w 0x2484216866703ee 0x13643ea80d50852 0xf2a009c83d0002 0x181421f844b089a) (w 0x7bc0ed8197057a 0x6ac2b58501181e 0x1cc438781630a0a 0x3b40ac8bc70cbe))) (q (q (w 0x199c09381290536 0xb6a00bc42d0eca 0x5a039c7d5133a 0x10b4333807301e2) (w 0x5e14d87d50aaa 0x1ce08e866b1601 0x4c00080170faa 0xf43f3803d01aa)) (q (w 0x63fd82851072 0x3c407680e702d9 0xb6c041854a8027 0x3562168667052a) (w 0x11410f865f09e1 0x3b40ac856b0a02 0x11c085404581ce 0x3242023c07f02be))))))) (q (q (q (q (q (q (w 0x298c0c48763022e 0x406d864900aa 0x42e4ae864880ff 0xf43f3800d00fd) (w 0x409a849280ff 0x42c000407f80fe 0x1fc2c8803d0fce 0x3446640019a9a)) (q (w 0x42e006848080ff 0x100a088c00d0809 0x3423e4113801a 0x4d60068728822f) (w 0x29ca09bc00d14a1 0x345704147801a 0x5a6006893482bb 0x29f20b6c00d1621))) (q (q (w 0x345e64179801a 0x6060068ae682ff 0x33a20c1c00d17f9 0x3464b4189801a) (w 0x64e0068a9e8317 0x33ea0cbc00d1a0d 0x3432b4199801a 0x69e0068c38833b)) (q (w 0x2e20d4c00d1aad 0x344f140b9801a 0x6c60068bda835f 0x26620d9c00d0d85) (w 0x3466641b5801a 0x4060068100836f 0xeaa0dcc00d0371 0x3466241cf801a)))) (q (q (q (w 0x4fe006813e83a7 0x23c20eac00d0f25 0x3426141db801a 0x7960068a3283c7) (w 0x1f52006c00d0711 0x7043ea41e9841e 0x23604687d48383 0x1f520e2c1c50fa9)) (q (w 0x8e410c41ef84fa 0x7d610687d483e7 0x1f520e1c1c30fa9 0x22c3ea41fb84a6) (w 0x7fe12787d48117 0x1f520ddc1bb0fa9 0x25e43ea4205849a 0x4d609a87d4840f))) (q (q (w 0x2c7a105c9dd0fa9 0x2f743ea420d8472 0x8465dc87d4841f 0x1f52109cc6f0fa9) (w 0x328c3ea418b8316 0x86664587d4842b 0x1f5210dcc890fa9 0x33ac3ea42279936)) (q (w 0x8ae69a87d48453 0x1f52117cca90fa9 0x3afc3ea42319b76 0x8d611c8ea88467) (w 0x1f520d4c1a90fa9 0x287c3ea41b18362 0x90637a87d4846f 0x12e200ec2390039))))) (q (q (q (q (w 0x15cc3ea42478472 0x93e66887d4849b 0x1f52129c3910fa9 0x34643ea4255937a) (w 0x96e5d787d484b3 0x1f5212ec23911c5 0x29c3ea426d977e 0x9e01387d4814f)) (q (w 0x1f52138ceab0fa9 0x36bc3ea42739c36 0x9e671387d484ef 0x1f5213ecd530fa9) (w 0x4cc3ea42839c52 0xa1e11c86a08267 0x1f52145cca70fa9 0x1c043ea42a1899e))) (q (q (w 0x26604c87d4855f 0x1f52158c82d0fa9 0x38443ea42b59286 0x33e06787d48573) (w 0x1f5215ec5570fa9 0x36d43ea405f80be 0x5e11c8016857f 0x1f5211ccabd0fa9)) (q (w 0x40c3ea415382a6 0xb062a08de88207 0x2a16fc61701f9 0x684701400b8002) (w 0xbe6000880c85d7 0x183c3068b150311 0xbee00080188313 0x53217ecb6f1bd1)))) (q (q (q (w 0x1ffc28088b30082 0x3ac07986548083 0x3ce20981e281d7 0x10c407a82e90081) (w 0x1fd4401830104ce 0x248420c86db0002 0x2b3c42140418852 0x39417c80f5907e)) (q (w 0x722020c5550082 0xb2c0008809002e 0x5360008c56802f 0x2d3a0e4c04d1085) (w 0x78e396860d08b6 0x394165c5550391 0xbe217fc7fb05f2 0x10417f830182ea))) (q (q (w 0x40ba87f48083 0x5160a2881082eb 0xb2a020c3010081 0xb2e005804107be) (w 0xba40e3829905b5 0xce40d5826104c6 0x210c41d8a2d0a8e 0x1b6c3fd829b0596)) (q (w 0x10a433686cd0832 0x2c02083df05f2 0xef40d485ca8597 0x183a0d4c595084a) (w 0xb2a00fc18f003e 0x643fa418f850a 0x72417c42cb8002 0x141c1be85550596)))))) (q (q (q (q (q (w 0x462b818f0082 0x20a402688088393 0x400b880e809b 0x5e0c782cb0392) (w 0x31606280eb05b5 0x63c0008019002d 0x1d940c44017829a 0x72614d80eb885a)) (q (w 0x10a433686cd03b9 0xdf402681c91056 0x2c2aa80010ff6 0xbe40208507031e) (w 0x6240a2882a809b 0x1d9421486cd0002 0xa6c005818f085a 0x71c11d80c4828b))) (q (q (w 0xce45168a2f0a8e 0x514075882b1086 0x1b3433687fb0536 0x106421486db1242) (w 0x2c283804d003a 0x5d400ec18f0082 0x1341e682c2809b 0x1040c7850706fa)) (q (w 0x740b281db0002 0x3c00bc041002e 0x4007401d8002 0x106160860e801f) (w 0x67a026c26706bd 0x17442140c596be 0x43fd880d107e 0x1cd202ec0e50aaa)))) (q (q (q (w 0x2ca400b40eb8396 0x14c202ec05d003a 0x17417c8001012e 0x5c00e8b2901ca) (w 0x7656b85d2802f 0x10b43b2829b0a06 0x2c00b883d1076 0x1304428405d8ff6)) (q (w 0x4111880c812f 0x4a400a8106828b 0x3c45be8721002b 0x4a641581078d6e) (w 0x20ac01280f31011 0x142c0008815020e 0x10a436688ad00ba 0x3ce3fd811d0e0e))) (q (q (w 0x22b417d80250251 0x3cc28584290d9a 0x124a079c05d0ff6 0xa6c16d8295002a) (w 0x1cb406d84290d9a 0x18342ec8605086e 0x3c07981290536 0x22b402e850b0ff6)) (q (w 0x3e14284290d9a 0x56567809310b5 0x5442f828f10ad 0x3c04d87fb0536) (w 0x452007c2f9002e 0xfe200ac57f068e 0x3a02ec85704ce 0x2b3c42d400f850a))))) (q (q (q (q (w 0x1b6c0b9409390ae 0x7c413088b281e7 0x40358018820f 0x6617c800f0016) (w 0x2c00c8521001d 0x35fc03d400f850a 0x1d9400e4019902e 0x19342e5401d885a)) (q (w 0x7b4318857d0c36 0x166412f8cfd004e 0x106439186db06b6 0x16641a28354822b) (w 0x1cdc20c86db06b6 0xbbc7414129885a 0x5d678b8b2482e7 0x9e06980df004d))) (q (q (w 0xb7a06fcaa108f1 0x1f9c007c017001e 0x5160728144802f 0x26e0a2809b05bd) (w 0x2d3a0a2cebb1079 0xe5a0c4cb6f0202 0xdc20c7c1b50332 0x9620cccb2b0202)) (q (w 0x220e3c1a90746 0x26c04583d90332 0x32c08c41c9802e 0x3dc30785f503d6) (w 0x1d2065c60d1dc6 0x12ec163826f04d6 0x1c4c36d87231066 0x1a4443680e3091e)))) (q (q (q (w 0xce406583e10f56 0xf6440680091086 0x39400081c91056 0x71c045806f0352) (w 0x26c00b800b0472 0x27aa03ac8390ff6 0x6a403a8b2b07c6 0x1aa03ac09b0016)) (q (w 0x185c005809b0002 0x32fa035c07501fa 0x30cc0cf85091e2e 0x26c00582bd0472) (w 0x1ae00b806b0386 0x1ac00080eb18ad 0x1d6000827a80d7 0x38fc490833302e1))) (q (q (w 0x38e13384290862 0x3ae45284270221 0x13207bc3370861 0x19743a5852b0b1e) (w 0xcd4041807d0caa 0x43404e84150666 0x20fc00482670862 0x20e420c87531076)) (q (w 0x18440aa82fd034e 0x2c00b83d90c32 0x1fec03585070aaa 0x3d4035404d85f2) (w 0x1fec17c804d013b 0x7b42bc8040809b 0x2c285800f01c6 0xbe43fd883f00d6))))))))) (q (q (q (q (q (q (q (q (w 0x1fec17c809d009a 0x1f0c07b880c8083 0x36425f87fb01ae 0x2c02080011446) (w 0x136c3fa404180d6 0x13603580170002 0x10602082f9013a 0x27600b8001015d)) (q (w 0x13f2020c3010081 0x2be03e8c191de2 0x374415825d0f61 0x49c305849301d2) (w 0x35e035800b053e 0xaec19a80af00b1 0x99c2188e3f0a76 0x2484035800f0002))) (q (q (w 0x5c06b883f0852 0x2be17c87fb0082 0x38a00ac2bb0029 0x142c035800f1de2) (w 0x2bc17c87fb107e 0x10441e40af8082 0x140c270804281af 0x10e214892103ee)) (q (w 0xccc19a805901ae 0x10a42188e3f1242 0x2c2fb800f0ff6 0xbe413386190082) (w 0x194319405980d6 0x24141b8811307b6 0x2d84086806f1216 0x2c17c80591cf2)))) (q (q (q (w 0x215202cc0af00d6 0x10c471f80930086 0x17dc02682f9159e 0x16403580410016) (w 0x1d469b4043907e 0x27403584291242 0x106020883f0086 0x5c2b481cb029a)) (q (w 0xf7c42140418082 0x28b2020c00b0082 0x10417c806b04ca 0x2e1c08940418ff6) (w 0x10618080408087 0xbea026c3bf0225 0x19617c80598082 0x3ec035c1c105c9))) (q (q (w 0x14440d0883480eb 0x11ec44f860f0a4a 0x204407e831d1016 0x10400780010fc2) (w 0xf34047405980b2 0x1f843de81250a42 0x30400780010fea 0x49413a40938136)) (q (w 0x3c3ef87e30f72 0x1194172400f8082 0x1ffa04ec1a11d5e 0x2be02087f71a52) (w 0x23c62c8d29130d 0x13d444f809d015e 0xf34415804108f6 0x183c290831d0a4a))))) (q (q (q (q (w 0x304000800f01fa 0x2c02c80930136 0x166020881c801f 0x26c0208b2b0f15) (w 0x164406d81b2811f 0x23c50b81010206 0x19400b809b0082 0x1e41f040178016)) (q (w 0x20ac21488ad00b2 0x5e00b800f801e 0x1642368409011d 0x36c08583730002) (w 0x2c03280170062 0x2ca404d4001801e 0x6180800b0002 0x3372005c411088d))) (q (q (w 0x207421a8aff06f6 0x216c69984c6801f 0xc34000401790aa 0x1660b480008083) (w 0x196429846110c1 0x216c01d89b50c85 0x10643ba87ed10b2 0x196032885c8077)) (q (w 0xc1c03ccba70281 0xa8c000408f8002 0x26e15380008127 0x204ec6150001) (w 0xc8c00040af83d2 0x376097800081af 0x2071c3250001 0xca400040e9825a)))) (q (q (q (w 0x3de196800081eb 0x207dc32f0001 0x184c00041018656 0x43619380008207) (w 0x7f2092c0410401 0x80c00041278082 0x4be0fa8000825b 0x20a0c3210001)) (q (w 0x10447e414d8552 0x5a6103800082ab 0x20b8c1810001 0x3a4c000418197e2) (w 0x6a61088000834f 0x20e3c93d0001 0x84c00041c991da 0x62e0c5800083b7))) (q (q (w 0x20eec2150001 0x86400041e998da 0x7d65a0800083d7 0x20fbc2270001) (w 0x10459e41fd9ade 0x80e0208d768403 0x2103cb990001 0x10409542118462)) (q (w 0x31e06380008257 0x2109c2410001 0x89400042159672 0x88e13680008433) (w 0x2112cecd0001 0x82400040a7814e 0x1a603480008413 0x2113c2790001)))))) (q (q (q (q (q (w 0x15c0004231860e 0x8e61ff800080af 0x1c9a11dc2a10001 0xabc00042418082) (w 0x26604c800084b3 0x2016c02d0001 0xad4000425d8a9a 0x33e067800084cb)) (q (w 0x2135cf0f0001 0x65400040b7816e 0x19e02080668003 0x67a020c0410089) (w 0xe842eb40458416 0x28e07380a3014a 0x10a2016c97f0059 0x122410440a59d6a))) (q (q (w 0x82e6558208832b 0xe843f98bc50ba1 0x9be0f789e684db 0x67a13acdb310a5) (w 0xbc0da42799b7e 0x3ab4017818284f7 0x236c3f5418382ee 0x11843f9414f829e)) (q (w 0x61c2a7428f8fd6 0x38e07180fc830f 0xa6e04e89d103d5 0x7aa14fc2a51039) (w 0x20ea0d4c29b0352 0x121440e883f0236 0x12bc095411b8916 0xa5405080ed0842)))) (q (q (q (w 0xed40a9806f02be 0x118451d81ed0092 0x20ec41e88430a06 0x10a445687e7107e) (w 0x141c12c847b0e92 0x1aac093404980b2 0x129c084821f1262 0x11c230857f1552)) (q (w 0x20ec41e81050eba 0x10a4456881d107e 0x1c1c20c87530e46 0x964050c843023a) (w 0x9fc02c80490a0e 0x23c28382588093 0x12441c408f815e 0x26412185cc8093))) (q (q (w 0x141c0d4409983de 0x382c5604109813a 0x19c420b8aa10502 0x2a8c1f485030bb6) (w 0x20ec41e8843101a 0x1dd421486e51082 0x221c23d889f0832 0x33c12d8790824f)) (q (w 0x164093804882a7 0x6d2093c7e702e2 0x131c14a837300de 0x45400e82cd059e) (w 0x20ec41e88430a06 0x49c11d8887101a 0x1f9c024817100b2 0x2e2462b401d9072))))) (q (q (q (q (w 0x12400e811582ca 0x49e0938838803b 0x19c0ec81230e85 0x2141bd85030a2e) (w 0x20ec41e83a916fa 0x227c38a87e7103a 0x22b44158ec708f6 0x19e2033c11d0852)) (q (w 0x2cac5a5860d04a2 0x17dc2d6806701fa 0x1240938839019e 0x12408a8171003a) (w 0x20e4016815a803b 0x2c4154049803a 0x36fc0fe400b903a 0x974001821b0306))) (q (q (w 0x315c05c800b0007 0x7401e816f1082 0x2032005c8390092 0x10643a98843028a) (w 0x5c441f8059007a 0xdbc21281748093 0xe8c212804c80cf 0x22c0ca886b033e)) (q (w 0x822042c265009b 0x5c441e40b983f6 0x10c2d38110822b 0xf6404280088247) (w 0x664033819e810b 0x19e0ca8085183a 0x122042c5030245 0x9cc004406780ce)))) (q (q (q (w 0x314065812d1e2e 0x65420489cb00c2 0x2322030c05907b2 0x1bc045829504d6) (w 0xf644158061010a 0x227c20c872300b2 0x19c024817108f6 0x2c0de81151076)) (q (w 0x992024c839003a 0x3ea030c12d016e 0x36c0348493023e 0x19c03581b280cf) (w 0x67a033c10300c2 0x2e9c03381030422 0x46c4424067832a 0x1c8c41f881d1056))) (q (q (w 0x47438a87070832 0x5c402480a100ce 0x1d02033c01d0016 0xdec09d84850916) (w 0x210c4158503020a 0x1c8c40e883b107a 0x1c423d889f0832 0x1642d681710bee)) (q (w 0x20e4024800b00ce 0x2e00e803d18ae 0x1e844f583f502f1 0x252200ec1030856) (w 0xb62024c00b0206 0x582033c05502f6 0x1a608e866b016a 0x242c2868a090225))))))) (q (q (q (q (q (q (w 0x118441e406b8882 0x1c641f883b1086 0x86402c808583da 0x20ac3f284348143) (w 0x2de55187e6816b 0x172c620804f126d 0x2340fd81ff03ba 0x284215804b035e)) (q (w 0x164096800b0432 0x1e44048806c818b 0x3ab2036c1ef04de 0x32e3c889e703ce) (w 0x26c164822d0bdd 0x15bc0cf8b070192 0x4bc096825f1b7e 0x32a082c4190db6))) (q (q (w 0x845f341158526 0x97c08282ab1056 0x284036880d022a 0x164097812d04ca) (w 0x47433584190db6 0x212010c219018a 0x1bc034406d8432 0x2e240f7818d0196)) (q (w 0x270443c88428143 0x1b6c2b782ab0182 0xea2062c80d0832 0xab40b081011a3a) (w 0x8bc0cd806f0052 0x31412f89e70196 0x84002806d0142 0x4b402c811d0cd6)))) (q (q (q (w 0x1a2002c00b0432 0x1bc00580218a66 0x7dc0044029841e 0xa611d820f0052) (w 0x234036c27b0465 0x380a014c23b0052 0x2865bc8f0b039a 0x45c062c95d0fc9)) (q (w 0x36c01081f703ca 0x19ac050806f02c2 0x1f940074021823a 0xbc4ae8d1d1056) (w 0x582007ce030056 0x3c0378177018a 0x2104014802101ee 0x47438a866b000a))) (q (q (w 0x71a007c00b0432 0x97c05b4021800a 0x134c0a781a11bf2 0x203401d810d051a) (w 0x227c3b2800f0042 0x10a423d842d0d9a 0x3e00288410432 0x860e381ef02a5)) (q (w 0x1f9c014caa31019 0x8402c815304be 0x8640028841001e 0x3e1d48294800b) (w 0xae3f6828f0fdd 0x442017c0e30009 0x33ba046c08d071a 0x1ad43f740a18176))))) (q (q (q (q (w 0x2de3f887ed0fe6 0x1b611d806d041d 0x1408f8171014a 0x15c00540a5805e) (w 0x20345a280288177 0x20ac037874d01de 0x3b1c3f3849302be 0xbc002811f0016)) (q (w 0x2ec052811d0cd6 0x73406088b48053 0x2de43768dbf0c92 0x124c0af806f1c06) (w 0x474335811f0016 0x1401780a50052 0x2ad425f8238800b 0xa60c080f50262))) (q (q (w 0x262002c2850009 0x15ec05381c70562 0x1404e80af011e 0x221c038402f8a0e) (w 0x140f6812d00f2 0x23e037800e80f3 0x1bc7018cab0219 0xd8c0c681c700d2)) (q (w 0x1401780790042 0x15401140218016 0x124c03180db0c92 0x8408f800b0fce) (w 0xa410c4021800a 0x15ec08482590782 0x141c005809d015e 0x8c02480848047)))) (q (q (q (w 0x2dbc06d81e28053 0x1b4037800f052a 0x1400580490052 0x6dc0e740298046) (w 0xbe0e78e4302da 0xdb430783ad02b9 0x1cca017c02f0f16 0x97c17482ef0406)) (q (w 0x1c40f68b79049a 0x3c078803f00de 0x10a437287e700c6 0x2ec017882b101a) (w 0x8c00580050052 0x1ac07c40238042 0x67c13281410192 0x2c408c402983fe))) (q (q (w 0x119408b8459088a 0x2c014806d00de 0x3574396402982e2 0xdc01380291a2a) (w 0x23449b801f02fe 0x845b78a9d0e36 0x10ac069823b019e 0x7e01180050016)) (q (w 0x335c0a381b90789 0x25242158b2b13d6 0x2c002823b0043 0x7e0b8801f0046) (w 0x24dc6658e430cf1 0x5642c840279656 0x8c013800f00c6 0x1600f800b000a)))))) (q (q (q (q (q (w 0x1200fc8870165 0xbc45184005850a 0x84a011c8430f86 0x31c13240278206) (w 0x7d2014c005005a 0x1bc0fd816101b6 0x4bc1328029031e 0xb40b8811d0cd6)) (q (w 0x21dc1554029800a 0x9ac00c816904be 0xa4420810d051a 0xf400580270272) (w 0x1421486e5005a 0x2524005402782e2 0xbe0b880848053 0x1d6a01bc0290206))) (q (q (w 0xb74022805f077e 0x9ac13e81690116 0x2c0868093029a 0x13ea01fc005005a) (w 0x25bc1a483030402 0xaac10e83b50576 0x97c022819d09ea 0x6401c81690116)) (q (w 0x434146809304d6 0x40c01b8841007e 0x10a437280270052 0x5c4002802d007a) (w 0x2e40c4818e8033 0x164016812f04ca 0x5c40868027800a 0x32ac13e40298032)))) (q (q (q (w 0x1640138029029a 0x6600281710032 0x2c00c81cb0ad1 0x7ec0254019800a) (w 0x9ac0058255003a 0x76002802d025e 0x63c62081ff0b99 0x14016812f003a)) (q (w 0x76005842b035e 0x7f407d86d913d5 0x8dc09f85cd1e2e 0x2c2158005003a) (w 0x67c60e818e803b 0x4b409782650172 0x9e0028195005a 0x1c6c0bf826b0d9d))) (q (q (w 0xb401e8b6f009a 0x1400580270856 0x84005402782e2 0x22c0c981348043) (w 0x7402c80270042 0x1400580190856 0x24c103401982e2 0x4b40b880050392)) (q (w 0x704004401d805e 0x1d407f81b28043 0x6ca013c3050f56 0x97c6fc81c105ba) (w 0x4340a680270b32 0xf44068841050a 0x5e00b8836804f 0x11ec44f8027053d))))) (q (q (q (q (w 0x140b88019003a 0x67c5d38070803b 0x6540b881ed025a 0x82c0864027800a) (w 0x2c00e802700ae 0x8144f3401d800a 0x172a013c12d0912 0x20740688409021e)) (q (w 0x9ac065800300de 0x9c17080930506 0x7b4096812f00b2 0x5c400c8005003a) (w 0x129404f80168007 0x10243bc836d03a6 0x15f4037881d01a2 0x8ac01a8b790366))) (q (q (w 0xa0c0d081c105ba 0x434049814d044e 0xc420823700ae 0x2c00e81710032) (w 0x17ac50b4003800a 0x81405685cb0592 0x13c0a0820905c6 0x2c0968061033e)) (q (w 0x5e00280fd032a 0x6600e8003021a 0x16fc1b88c4501b1 0x183c0048c430b42) (w 0x7f40e08c8316f2 0x24c0a682270506 0xc0ca80170032 0xe002800b003a)))) (q (q (q (w 0x2ac5bc401781c6 0x19ac0c884f504be 0x9a40c54019823a 0x25cc1a4401d85ce) (w 0x6c420483730f82 0x2402d80dd026e 0x20fc01e8abb04be 0x6844208005005a)) (q (w 0x47c4648492804f 0xb600280030053 0x3a406e80210039 0x2034016816b0f86) (w 0x4743358003007a 0xa1400c401d800a 0x47c01e827d004e 0x1d4c05d80170006))) (q (q (w 0x5c423d889f0832 0x66002801d029a 0x860e08e890925 0x36c01081b3053d) (w 0x11ec44f811f0926 0x7400c8003029a 0x66142800502e2 0x24c0a682831575)) (q (w 0x1400b8019003a 0x15c10540178006 0x1400b800b003a 0x3f406b80288017) (w 0xf4001800b0166 0x8141b04003800a 0x2e28480058572 0x2e00581ff06c1)))))))) (q (q (q (q (q (q (w 0x1c5441586730c9d 0x7ec2914017823a 0x2b1c00b837303aa 0x5e00182230a12) (w 0x2e00182230015 0x2dc0c883e91081 0x64786880c8033 0x2fac16c40198f86)) (q (w 0x4e43f28577016a 0x40408180190fce 0x10a438a86e50d9a 0x14240018ac7023a) (w 0x48400b800b0446 0x61c1b1400b802e 0x323c1b2837e802f 0x4744778839002e))) (q (q (w 0x12005c0590016 0x20aa002c29500de 0x1f9c00280f101de 0x16411185090016) (w 0x2032002cd4d0006 0x20fc3f3884100a6 0x3f2002c10d000a 0x111a005c0050282)) (q (w 0x54405a40179d92 0x20e44ae80eb06e6 0x614004808b002e 0x1424563882b1082) (w 0x5e0058003034e 0x5c04d8229033d 0x140058003057e 0xdfc0c38c9e802f)))) (q (q (q (w 0x1f9a00cc83906ca 0xd8c00c81e100ce 0x10a4366811d11de 0x142457e81a1002e) (w 0xc02c82bf034e 0x18fa00bcd4d0016 0x1424563882b01e2 0x4cc57e81a10fce)) (q (w 0x2c002828d0006 0x210200ec1710a12 0x10a4366880d1d22 0x14240018afd0342) (w 0x3c4c3f34021851a 0x5c0108004804f 0xa4c701401782e2 0x5c0cd81bb055a))) (q (q (w 0x2c0028003003a 0xd6a005c887000b 0x7ec0ea4017921e 0x76057838b182a) (w 0x2bc756851903a9 0x4143ba86408043 0x94c132812d0832 0x176c05785090006)) (q (w 0x2034179884300b2 0x2104005800500b2 0x3abc00740298fce 0x10a455186cd1bda) (w 0x210440687e705e6 0x3e00580291056 0x3a014cb890165 0xbaa007c005003e))))) (q (q (q (q (w 0xbcc26a801700de 0x43200bc7e7101a 0x380416a402d801e 0x10a455186cd04be) (w 0x20343f3884105e6 0x3c016800b051a 0x1f9c17980108017 0x3cc5bc400f901a)) (q (w 0x271c16b806f0d8a 0x20345e080f105e6 0x7c0054011802e 0x2e0718005800a) (w 0x3c4348867302cd 0x5e41587e70e42 0x47c0018ac700c5 0x7e0b88509000a))) (q (q (w 0x20e400c81970a9d 0x47447786ed01de 0x3bfc430401981b6 0x1f0c406817d05e6) (w 0x97c00c81550fce 0x94c7018b790266 0x3b1c0af882b00de 0x1408f80030926)) (q (w 0x47433585090016 0x5c400f84290dca 0x40c0ed401980b2 0x170c09b8008803f) (w 0x7c13c82250302 0xc13881030462 0x20ac00788408013 0x1bc2418887001f)))) (q (q (q (w 0x37e45bc8abb0342 0x1400580190006 0x44428c8042803f 0xb343f3402d9c06) (w 0x44406800f0286 0xb4037882b1082 0x14740aa80170856 0x2400f825f03de)) (q (w 0x64002811f04e2 0x5c428480030016 0x2de41498aba8013 0x26004800b000a) (w 0x1f9c4068aa31081 0x64004825f03de 0x2aec2f382148013 0x1cd46a6809d01d2))) (q (q (w 0x2400580051a9a 0xc0c281548017 0x2c00485091202 0x240b28029000a) (w 0x196c0df86e0800b 0x600080fc8013 0x2600180050012 0x142452a81fd04ed)) (q (w 0x1400480af025a 0x89c13b400b8006 0x1400481c30016 0x8430740058006) (w 0x110a004c003000a 0x26c16480bf0bd6 0x36c3f280c90017 0x74004806f052a)))))) (q (q (q (w 0x2bc284824f033e 0x26002812d0006 0x10a43f386e50045 0x2c40680cd0192) (w 0x67c04d81c90216 0x4b40578509049e 0x183a007c003000a 0x1400780118a32)) (q (w 0x242c8400f8006 0x3e1b0800f01b6 0x2400780911d59 0x179a004c265025e) (w 0x3340058095147a 0x20f43aa88428017 0x327c41f860d0bb2 0x30ec06c400f815e))) (q (q (w 0x1d4c1e184090226 0x2c007883f0832 0x99404d81c9025e 0x97c096824f033e) (w 0x1424102851f0a4a 0x7fc0028025015e 0x259a005c0030012 0x10643a9835f09d6)) (q (w 0x1494005883f04be 0x72400482050a3e 0x93c0cf82650136 0xc00280af0a12) (w 0x9825a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,227),(1,1884206),(2,2031662),(4,72542264561920788427816992),(6,127008023060630),(8,136904701436071),(9,2878016373708214689802),(10,61147023404446352143336132103339712560),(18,15503909071),(19,1396215945881862182),(21,76171182126845787447410730),(24,3154378774),(25,911196411547329493163301142575),(29,623996742056138889708103450730),(32,3911173644627768205335),(35,100955857984391787460165643),(37,623996742093032377857737351310),(40,13577925140668169986156),(44,253),(46,53174150463260288632216846802960637984),(49,117659958247450),(50,76171477301772560404144170),(57,3154378778),(61,8634112159971266789426),(63,127008022667399),(64,614090803521155609590000640032),(67,74962256072979098611605536),(71,117659959156768),(75,1080992568865325155),(78,2056427),(79,68727597793372),(80,16443400347),(81,13651644583313924087827),(87,15771983918),(94,116010692018355),(97,2398324453952643661847),(106,264935792871278699685022531606),(111,309518863618569940569451634728),(113,1400987),(114,2072811),(119,9298172441276224823319),(123,16778608794),(129,2072827),(131,91277847448042775972798509),(133,14430027926),(134,11946770586),(139,14430126230),(142,428),(146,1342130966025822218),(148,170161124152290926347941646155927305633824),(149,126115634181390342),(164,1751947539684941842),(165,58830852251686),(170,10537361542),(171,886435798775146797731880108079),(175,157232310468622),(177,13652112885100960956434),(184,235),(185,487304290122605574295806784790333489512486),(210,1000363755068018761908720402476),(211,15771975834),(218,1053956125546889354),(225,127005875298350),(226,127004801294382),(227,16979935386),(228,16980000922),(235,7379454318343925956742),(244,819754099637698711),(249,1053936882281431087),(260,16711606438),(262,8560329705972183662639),(267,139104395567159),(282,131953543487535),(288,1992482575180009390086),(290,11142342363015744405542),(291,623997044324487282064853745711),(299,62129319632943),(310,916151800548456154392152391734),(314,1117021365884354659),(320,113652235457531251960594505),(322,33),(323,8523413693780991590447),(324,1053968769527603264),(325,1040455770548789294),(330,2147663886),(331,37480648475195075696345126),(332,2029376059480614297610),(378,5030631855191235327246594361122848),(415,1693419988130267192),(421,503677388511116231227065908077701942927404),(427,463901001410535466),(428,355820107911782432),(431,1657386792527921200),(435,1711436585663037500),(446,1139543212648317134),(457,8523413693231168536710),(464,1053968768856514614),(495,139104932995279),(500,11806461178467179749408),(504,4464621008333423632416),(512,508950192964624416),(524,413),(532,432),(534,420),(536,508942496047685664),(559,139104932995150),(560,563012083009773610),(573,424),(585,2147696662),(596,4362461216),(611,58830784872486),(622,58830448975883),(633,53332488618016),(634,35738154827808),(640,463901001410535438),(668,297139463225581012236298698758),(693,463901001343385614),(716,35737886392352),(721,1499200),(770,7785300018),(782,14020088509751939129436),(814,213308745809960),(815,222652312666118),(816,224851335921670),(819,3449143),(821,3514655),(853,3186987),(870,3547447),(873,131955220553809),(882,3547457),(899,3514703),(912,1288077325875019802),(918,123709488251030),(936,4612194978516896579613),(946,3449203),(948,139104396075184),(1103,3481959),(1113,11142297321521979711530),(1118,11806425149669892284448),(1133,11437526296992653131814),(1156,3481903),(1168,3547439),(1198,15101075609),(1203,9298240005716868702286),(1231,1135043459364593742),(1237,32340684347767820887670790),(1255,13208332681418425950255),(1270,68727597629496),(1288,1914056233065988110),(1304,11806479192865420607517),(1310,12953297049),(1346,16711999657),(1349,68727597662268),(1361,544971292731113504),(1371,1581105),(1410,9298239982621621100591),(1428,16712081639),(1470,1288077325875019790),(1506,1116992771535577142),(1509,1747432393037717551),(1512,1819489987075645487),(1533,134702389682322),(1548,31131758528153741401669642),(1558,127008760782983),(1583,13208350699117684908079),(1615,138553498763357),(1626,28110587807869520008265734),(1655,16443400338),(1668,132504104632497),(1671,927841582420713487),(1691,166033839480874),(1692,9298276032309361516649),(1720,138554908500148),(1721,1135039055613829232),(1789,222654258888719),(1793,93469629595694),(1797,1837537373954220104),(1816,13824811023),(1819,213858702778378),(1828,891425031574052344718489354278),(1856,1010267275345448851108805279782),(1884,9335178538109181444277),(1902,9298244509318174482601),(1916,1139548160853024941),(1940,1504245711217672239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2496832 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x210c41f857f06bd 0x149420c8753107a 0x714145851f04be 0x2bc284800300b2) (w 0x2c14280088017 0x2fec306400981c6 0x2e0048005021a 0x6d2007c0250005)) (q (w 0x3c0478e030022 0x24001800502e2 0x9a005c00b000e 0xe4c0d084290d9a) (w 0xa3405e81171056 0x69c284810d03d2 0x2e00580090006 0x434162860d0009))) (q (q (w 0x18a005c0090016 0x2c08f8003004a 0x20e436984f2801f 0x2843064011993e) (w 0x124c06d80110e5a 0x19ac390882b023e 0x55408f87e7023a 0x1402c800b001e)) (q (w 0x380c0008c2c8017 0xa140054001838a 0x2ca400180090002 0x822000c003000a) (w 0xc00280010386 0x216c69c8c5e8003 0x1f9a001c7f310aa 0x1641f883b04ae)))) (q (q (q (w 0x327c2bf80510c39 0x2004c95d107a 0x21c40a4005800a 0xfc423088108017) (w 0x194015800b0006 0xe23d889f0076 0x3e14a804102bd 0x242413388b31075)) (q (w 0x1aac092401188f6 0xa443878162802f 0x3b407889ab0cc2 0x14ac0fc80d50146) (w 0x55c14481ab08c2 0x227c40888191026 0x5442a401988f6 0xba416a4015909e))) (q (q (w 0x5cc094401d8522 0x7e04b8857020e 0xab43b4800703e5 0x71c0e48ef91a12) (w 0x177c03d40078206 0x28c07689ab0522 0x14bc263829701aa 0x1f8440981570356)) (q (w 0x11ec44f8811102e 0x37ea010c42d0eca 0x21645e888db053a 0x8c14b84c68047) (w 0x11ec484856b1166 0x8e2168667003a 0x28c07682631355 0x19ac14a8501001e))))) (q (q (q (q (w 0x199c00e8765023a 0x9d41a5401d885a 0x166427a8aa30442 0x16b4011801d047a) (w 0x10b43b2847b113e 0x8425480008047 0x14003861901ca 0xf7c1be40258002)) (q (w 0x392471b873c804f 0xa5c0e880d503f2 0x6ac10b89cf033e 0x20443f088130512) (w 0x11ec44f86190b5a 0x942fb80270952 0x142838001000e 0x474335800e800f))) (q (q (w 0xcfc1d380de801f 0x1b6c3ba83e913da 0xbb416a402585e6 0x197c0d240278522) (w 0x3b40fc81f10a06 0xa542b5800f0146 0x9c3b2847b113e 0x1dc21686670356)) (q (w 0x198474040298002 0x28c07681df03f2 0x1d9414a85010ad6 0x227c0d5850f085a) (w 0x216403b802b88f6 0x42d6802904ea 0x14d40a4873c8053 0xcfc302844b074e)))) (q (q (q (w 0x68c16882d313da 0xb62ed84190eea 0x26ac17b81df067d 0xb401382490496) (w 0x2df405180ed005f 0x1dd408e866b052a 0x199c23d89090832 0x176c427842d0eca)) (q (w 0xa4429885500ee 0x32d2014c5ad0002 0xadc545836707a6 0x131a01ac0a90482) (w 0x137401a81ad0036 0x474335829502be 0x10b43b285d30f06 0x1dd423d889f0502))) (q (q (w 0x382c54540358832 0x90433087e9056e 0x20c03e8d0f0096 0xa04054803500de) (w 0x1fc45e287ed0ba6 0x1fac13687f30742 0x1dd444f87650052 0x5c420c847b085a)) (q (w 0x1e00380050002 0x3e00785030055 0x16b400780770001 0x20ec000802b8bee) (w 0x16002800702e2 0x6c1cf81df0a71 0x1e263814b0492 0x1614280050fcd)))))) (q (q (q (q (q (w 0x22ca01bc23506c1 0xe623d8909156e 0x242401c8d3710a1 0x407b81ed08f6) (w 0x444064039813a 0x40d381ed107e 0x5c32e40118072 0x4600887e6802f)) (q (w 0x131c0fc839f0025 0x9141f580d518be 0x21c45e82ef00ba 0x40c75c80210102) (w 0x242420c86db0c32 0xe60d5847b113e 0x14ac200801301a9 0x7e421687650032))) (q (q (w 0x11ec44f8c5f073e 0x2c009c1ab098e 0x5a001c03b0006 0x74110801300fa) (w 0x10c445e82ef048a 0x242420c86db0032 0x6ac216876508f6 0x217c00f88148017)) (q (w 0xe400185f70016 0x227c48482b30356 0x40c75c400388f6 0x22f4179801510a6) (w 0x214440882670862 0x1d4c36d80370006 0x400887e70832 0x284423d4003800a)))) (q (q (q (w 0x7e40d182988017 0x2c124829503e2 0x403b847b1212 0x12a440840118566) (w 0x14008825f06c2 0x460b8884f0002 0x5c4001802b0051 0x82009c0010022)) (q (w 0x7b40e340158046 0x22422f401786ae 0x16b400085f7001e 0x5c12f8361002a) (w 0x440d580130c32 0x3e00081710006 0x7e40f880a31831 0x24240058249052a))) (q (q (w 0x2e216876508f6 0x1c3f082611831 0x16b415985f706c2 0x2f1401a400784be) (w 0x137400387f104da 0xa540af800b0146 0x19ac15987f300ee 0x1d9423d8909023a)) (q (w 0x1fb41d087eb085a 0xacc03b800a800f 0x144a005c7ed0fd6 0x137432f8c190036) (w 0x19ac14a815f0146 0x1d9423d889f023a 0xa5c2894011885a 0x2f44008823f047a))))) (q (q (q (q (w 0x97c1b087e104c2 0x1fb400386190016 0x227c00787eb0742 0x4001817108f6) (w 0xe14280050566 0x1ca002c5db0049 0xe0008003023e 0x2172003c0c30491)) (q (w 0x2c141338263000a 0xd4417a841906b2 0x35c40648cee8017 0x1fc08b860d03ae) (w 0x3600687b7150a 0x4ac5e582e91461 0xdcc79483b71c6e 0x1c13388570216))) (q (q (w 0x3e07680e701b6 0x1d4c3d58a3d0011 0x203441f84190f06 0x57c3728707001e) (w 0x19ac5be882b001a 0xa5406d80e1023a 0x1640b884291242 0x1dc40e80010006)) (q (w 0xcc40940098002 0x1d44023812a801b 0x3e08e87070cd6 0x39c00780ef1071) (w 0x19ac0af829501da 0x35cc017400f823a 0x34007885710ba 0x1dd43a986cd1086)))) (q (q (q (w 0x2484285800b0832 0xa5407680e70852 0x4743358b7d1056 0x28f43df400d8002) (w 0x1e9c04f8367027a 0x259c4cf88271012 0x57c070800d1052 0x1e0c08e866b052a)) (q (w 0x4285800b0832 0x16400180091c62 0xba004c00102e2 0x1b3440b88130bb6) (w 0x10a449084190eea 0x2102005c0ed01ce 0x142c0038263000a 0x248400082950832))) (q (q (w 0xbdc4d540058852 0xb419f824b004e 0x149441e88410bb6 0x140058edd041a) (w 0x1dd4366850b1086 0x412385ad0832 0x3b407384291242 0x4743358b7d052a)) (q (w 0xc0048e310a12 0x160b8800100b2 0xa1c41580f10061 0xc00281710a12) (w 0x12a42d187e70002 0x2850002 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  intro h15 h31 h45 h55 h57 h59 h61 h72 h79 h92 h94 h95 h97 h108 h109 h119 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u8 := (R (R (R Z3908 u45 45) u72 72) u109 109)
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have good : Claims4 f s2496832 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4060,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z1048 u17 17),(R Z2007 u119 119),(R Z3092 u59 59)⟩,⟨Z316,Z1226,(R (R Z2221 u108 108) u123 123),Z3424⟩,⟨Z554,Z1411,Z2488,Z3680⟩,⟨(R u8 Z794 8),(R Z1768 u33 33),Z2756,Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4108,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1081 18),(R u8 Z2031 8),(R Z3200 u61 61)⟩,⟨(R u1 Z417 1),(R Z1256 u17 17),Z2243,Z3495⟩,⟨(R u15 Z619 15),Z1491,(R (R Z2645 u119 119) u123 123),Z3756⟩,⟨Z917,(R u34 Z1803 34),Z2795,Z3923⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4131 u45 45) u109 109),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1141,Z2094,(R u63 Z3266 63)⟩,⟨Z460,(R u18 Z1306 18),Z2374,Z3560⟩,⟨Z694,Z1509,Z2681,Z3799⟩,⟨Z960,Z1894,Z2898,Z3950⟩⟩,⟨⟨⟨(R u8 Z249 8),Z4167,(R u8 Z249 8),(R u8 Z249 8)⟩,Z1184,(R u98 Z2161 98),Z3327⟩,⟨(R u15 Z518 15),(R (R (R Z1389 u92 92) u95 95) u123 123),(R u127 Z2425 127),Z3617⟩,⟨(R (R u15 Z749 15) u31 31),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z2732,Z3833⟩,⟨(R u18 Z985 18),(R u98 Z1944 98),Z2977,Z4035⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4067,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1057,Z2011,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨(R u15 Z320 15),(R Z1233 u72 72),Z2227,Z3449⟩,⟨(R Z561 u79 79),Z1416,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3688⟩,⟨Z816,Z1780,Z2767,Z3876⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4113,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1094 18),Z2043,Z3211⟩,⟨(R u1 Z426 1),Z1273,Z2342,Z3505⟩,⟨(R u15 Z632 15),(R (R Z1495 u94 94) u95 95),Z2653,Z3763⟩,⟨Z934,(R u34 Z1814 34),(R Z2804 u114 114),Z3929⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4137,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1154 u31 31) u55 55),Z2117,(R u63 Z3270 63)⟩,⟨Z488,(R (R Z1337 u92 92) u94 94),(R Z2378 u109 109),Z3577⟩,⟨(R Z718 u94 94),Z1516,Z2693,Z3806⟩,⟨(R Z964 u81 81),(R u34 Z1910 34),(R (R Z2907 u119 119) u128 128),Z3956⟩⟩,⟨⟨Z282,(R u8 Z1192 8),Z2174,Z3335⟩,⟨(R u15 Z525 15),Z1395,Z2458,Z3632⟩,⟨(R u15 (R u8 Z779 8) 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2736,Z3841⟩,⟨(R u82 Z1009 82),Z1955,Z3004,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4073,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1065,(R u8 Z2020 8),(R u127 Z3152 127)⟩,⟨(R (R Z348 u72 72) u79 79),(R u57 Z1239 57),Z2231,Z3463⟩,⟨Z588,Z1453,(R (R Z2619 u55 55) u59 59),Z3716⟩,⟨(R (R Z825 u72 72) u79 79),Z1792,(R Z2779 u50 50),Z3881⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4119,(R u8 Z158 8),(R u8 Z158 8)⟩,(R u82 Z1114 82),(R Z2059 u72 72),(R (R Z3226 u94 94) u128 128)⟩,⟨(R u65 Z441 65),(R (R Z1287 u81 81) u121 121),Z2349,Z3536⟩,⟨(R (R Z666 u79 79) u109 109),(R Z1499 u95 95),Z2664,Z3774⟩,⟨(R Z938 u17 17),(R u98 Z1837 98),Z2875,Z3935⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4154,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1161,(R u34 Z2126 34),(R u63 Z3274 63)⟩,⟨Z498,Z1349,(R u63 Z2388 63),Z3589⟩,⟨(R Z722 u94 94),Z1606,(R Z2697 u114 114),Z3823⟩,⟨Z970,(R u34 Z1917 34),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4017⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z1200,(R Z2195 u59 59),Z3352⟩,⟨(R u15 Z531 15),Z1400,Z2465,Z3641⟩,⟨(R u15 Z783 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2746,Z3849⟩,⟨Z1027,(R Z1983 u55 55),(R (R Z3013 u114 114) u121 121),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4078,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1072 u81 81),(R u8 Z2027 8),Z3177⟩,⟨(R u8 Z377 8),Z1247,Z2239,Z3488⟩,⟨(R (R Z615 u92 92) u108 108),(R (R Z1470 u31 31) u61 61),Z2630,Z3726⟩,⟨(R u82 Z906 82),Z1799,Z2787,Z3885⟩⟩,⟨⟨⟨Z194,(R (R Z4124 u45 45) u109 109),Z194,Z194⟩,Z1129,(R u57 Z2067 57),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u65 Z449 65),(R u18 Z1296 18),Z2368,Z3542⟩,⟨Z671,Z1504,(R Z2673 u50 50),Z3789⟩,⟨Z949,(R (R Z1874 u33 33) u45 45),(R Z2881 u55 55),Z3944⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4160,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2148 98),Z3319⟩,⟨(R Z510 u66 66),(R (R Z1366 u31 31) u59 59),(R u63 (R u15 Z2401 15) 63),Z3613⟩,⟨(R u15 Z735 15),(R Z1628 u31 31),(R (R Z2721 u55 55) u61 61),Z3829⟩,⟨(R u18 Z974 18),(R u98 Z1936 98),Z2965,Z4030⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z1213,(R (R Z2217 u108 108) u123 123),Z3395⟩,⟨Z542,Z1404,(R (R Z2484 u108 108) u128 128),Z3661⟩,⟨(R u15 Z787 15),Z1754,(R Z2750 u119 119),Z3861⟩,⟨Z1039,Z1991,Z3085,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4061,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1051,(R Z2008 u119 119),(R Z3093 u59 59)⟩,⟨(R u15 Z317 15),(R Z1229 u72 72),(R Z2222 u123 123),Z3434⟩,⟨Z558,Z1412,(R u57 Z2499 57),Z3683⟩,⟨(R u8 Z795 8),(R Z1769 u33 33),Z2757,Z3873⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4109,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1082 18),Z2039,(R Z3201 u61 61)⟩,⟨(R u1 Z420 1),Z1262,Z2247,Z3496⟩,⟨(R u15 Z620 15),Z1492,(R (R Z2646 u119 119) u123 123),Z3758⟩,⟨Z922,(R u34 Z1810 34),Z2799,Z3924⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4132 u45 45) u109 109),(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1150 u31 31),(R (R (R Z2111 u97 97) u109 109) u121 121),(R u63 Z3267 63)⟩,⟨Z471,(R u82 Z1322 82),Z2375,Z3561⟩,⟨Z698,Z1510,Z2682,Z3800⟩,⟨Z961,(R (R Z1900 u97 97) u109 109),Z2901,(R (R Z3951 u45 45) u109 109)⟩⟩,⟨⟨(R u8 Z261 8),Z1187,(R u98 Z2163 98),Z3328⟩,⟨(R u15 Z519 15),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R Z2430 u79 79) u109 109),Z3618⟩,⟨(R (R u15 Z750 15) u31 31),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z2733,Z3835⟩,⟨(R u82 Z997 82),(R u98 Z1948 98),Z2978,Z4038⟩⟩⟩,⟨⟨⟨⟨Z88,Z4068,Z88,Z88⟩,Z1058,Z2013,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨Z342,(R Z1234 u72 72),Z2228,Z3452⟩,⟨(R Z563 u79 79),Z1418,Z2594,Z3697⟩,⟨Z819,Z1789,Z2768,Z3877⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4114 u45 45) u109 109),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1103 82),Z2045,Z3220⟩,⟨Z429,(R (R Z1283 u81 81) u121 121),Z2343,Z3517⟩,⟨(R Z643 u45 45),(R (R Z1496 u94 94) u95 95),Z2654,Z3764⟩,⟨Z935,(R u98 Z1826 98),(R Z2805 u114 114),(R (R Z3930 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4139,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2119 34),(R u63 Z3271 63)⟩,⟨Z489,Z1341,(R Z2379 u109 109),Z3578⟩,⟨Z719,Z1519,(R Z2694 u114 114),Z3810⟩,⟨(R Z966 u81 81),(R u34 Z1911 34),(R (R Z2909 u119 119) u128 128),Z3957⟩⟩,⟨⟨Z293,(R u8 Z1196 8),Z2179,Z3337⟩,⟨Z528,Z1397,Z2459,Z3633⟩,⟨(R u15 Z780 15),(R u98 Z1735 98),Z2743,Z3842⟩,⟨(R u82 Z1012 82),Z1958,Z3007,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4074,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1069,(R u8 Z2021 8),(R u127 Z3154 127)⟩,⟨(R (R Z350 u72 72) u79 79),Z1241,Z2233,Z3464⟩,⟨Z590,Z1455,(R (R Z2620 u55 55) u59 59),Z3719⟩,⟨(R (R Z827 u72 72) u79 79),(R Z1794 u97 97),Z2781,Z3882⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4120,(R u8 Z159 8),(R u8 Z159 8)⟩,(R u82 Z1115 82),(R Z2060 u72 72),(R (R Z3227 u94 94) u128 128)⟩,⟨(R u65 Z443 65),Z1288,(R Z2351 u45 45),Z3538⟩,⟨(R (R Z667 u79 79) u109 109),Z1501,Z2665,Z3784⟩,⟨(R Z940 u17 17),(R u98 Z1841 98),Z2877,Z3936⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4156,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1167,(R u34 Z2128 34),Z3290⟩,⟨Z501,Z1355,(R u63 Z2390 63),Z3591⟩,⟨(R Z723 u94 94),Z1617,(R Z2699 u114 114),Z3826⟩,⟨(R u18 Z971 18),(R u34 Z1922 34),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4019⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),(R u8 Z1202 8),(R Z2196 u59 59),Z3355⟩,⟨Z532,Z1401,Z2470,Z3642⟩,⟨(R u15 Z784 15),Z1746,(R Z2747 u119 119),Z3854⟩,⟨Z1032,(R Z1984 u55 55),(R (R Z3015 u114 114) u121 121),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4103,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1074 u81 81),Z2028,Z3197⟩,⟨(R u8 Z378 8),(R u57 Z1248 57),Z2240,Z3489⟩,⟨(R (R Z616 u92 92) u108 108),(R (R Z1471 u31 31) u61 61),Z2636,Z3729⟩,⟨(R u82 Z907 82),(R u34 Z1800 34),Z2788,Z3886⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4127 u45 45) u109 109),(R u1 Z199 1),(R u1 Z199 1)⟩,Z1130,(R u57 Z2074 57),(R u127 Z3255 127)⟩,⟨(R u65 Z450 65),(R u18 Z1299 18),Z2369,Z3543⟩,⟨Z679,Z1506,Z2678,Z3792⟩,⟨Z950,(R (R Z1877 u33 33) u45 45),(R Z2883 u55 55),Z3945⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4161,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2151 98),Z3321⟩,⟨Z512,(R (R Z1367 u31 31) u59 59),(R u63 (R u15 Z2402 15) 63),Z3614⟩,⟨(R (R u15 Z745 15) u31 31),(R Z1629 u31 31),(R (R Z2722 u55 55) u61 61),Z3830⟩,⟨(R u18 Z981 18),(R u98 Z1937 98),(R u57 Z2966 57),Z4032⟩⟩,⟨⟨(R u8 Z310 8),Z1215,(R Z2218 u108 108),Z3397⟩,⟨Z546,Z1406,(R Z2485 u128 128),Z3663⟩,⟨(R u8 Z788 8),Z1763,(R Z2752 u119 119),Z3862⟩,⟨Z1043,Z1993,Z3086,(R (R Z4055 u45 45) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4063,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1052,(R Z2009 u119 119),(R Z3094 u59 59)⟩,⟨(R u15 Z318 15),(R Z1231 u72 72),Z2224,Z3437⟩,⟨(R Z559 u79 79),Z1413,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3684⟩,⟨Z796,Z1777,Z2761,Z3874⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4110,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1087 18),Z2040,Z3208⟩,⟨(R u1 Z421 1),Z1264,Z2329,Z3498⟩,⟨(R u15 Z621 15),Z1493,Z2647,Z3760⟩,⟨Z924,(R u34 Z1811 34),(R Z2801 u114 114),Z3925⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4135,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1151 u31 31) u55 55),(R (R (R Z2115 u97 97) u109 109) u121 121),(R u63 Z3268 63)⟩,⟨(R Z484 u2 2),(R u82 Z1323 82),(R Z2376 u109 109),Z3572⟩,⟨Z701,Z1513,Z2690,Z3801⟩,⟨Z962,(R (R Z1903 u97 97) u109 109),Z2904,Z3952⟩⟩,⟨⟨(R u8 Z262 8),(R u8 Z1190 8),Z2170,Z3331⟩,⟨Z522,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2435,Z3619⟩,⟨Z777,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2734,Z3837⟩,⟨(R u82 Z999 82),(R u98 Z1949 98),(R Z2991 u50 50),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z4069 u45 45) u109 109),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1063,Z2016,(R (R (R (R Z3120 u92 92) u108 108) u123 123) u128 128)⟩,⟨Z345,Z1235,Z2229,Z3460⟩,⟨Z565,Z1447,(R (R Z2615 u55 55) u59 59),Z3703⟩,⟨Z822,Z1790,(R Z2776 u50 50),Z3879⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4115,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1108 82),Z2051,(R Z3224 u128 128)⟩,⟨(R u65 Z434 65),(R (R Z1285 u81 81) u121 121),Z2344,Z3521⟩,⟨Z650,(R (R Z1497 u94 94) u95 95),Z2655,Z3765⟩,⟨Z936,(R u98 Z1828 98),Z2859,Z3931⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4140,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1156,(R u34 Z2122 34),(R u63 Z3272 63)⟩,⟨Z491,Z1343,(R Z2380 u109 109),Z3579⟩,⟨(R Z720 u94 94),Z1522,(R Z2695 u114 114),Z3813⟩,⟨(R Z967 u81 81),(R u34 Z1912 34),(R (R Z2910 u119 119) u128 128),Z3959⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1197,(R Z2191 u59 59),Z3339⟩,⟨(R u15 Z529 15),Z1398,Z2460,Z3635⟩,⟨(R u15 Z781 15),(R u98 Z1736 98),Z2744,Z3847⟩,⟨Z1023,(R Z1979 u55 55),Z3010,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4075,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1070 u81 81),Z2025,(R u127 Z3165 127)⟩,⟨(R (R Z351 u72 72) u79 79),(R u57 Z1242 57),Z2235,Z3465⟩,⟨Z592,Z1464,Z2623,Z3722⟩,⟨(R (R Z828 u72 72) u79 79),(R Z1795 u97 97),Z2782,Z3883⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4122,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1121 82),(R Z2063 u72 72),(R (R Z3229 u94 94) u128 128)⟩,⟨(R u65 Z446 65),(R u18 Z1290 18),(R Z2354 u45 45),Z3539⟩,⟨(R (R Z668 u79 79) u109 109),Z1502,(R Z2670 u50 50),Z3786⟩,⟨(R Z941 u17 17),Z1852,Z2878,Z3938⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4157,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1176 u95 95),(R u34 Z2131 34),Z3317⟩,⟨Z504,(R (R Z1363 u31 31) u59 59),(R u63 (R u15 Z2392 15) 63),Z3596⟩,⟨(R u15 Z725 15),Z1618,Z2700,Z3827⟩,⟨(R u18 Z972 18),(R u34 Z1923 34),(R (R (R u57 Z2935 57) u59 59) u61 61),(R (R Z4024 u45 45) u109 109)⟩⟩,⟨⟨(R u8 Z307 8),Z1210,Z2211,Z3357⟩,⟨Z536,Z1402,Z2476,Z3644⟩,⟨(R u15 (R u8 Z785 8) 15),Z1751,(R Z2748 u119 119),Z3858⟩,⟨Z1037,Z1985,(R (R Z3016 u114 114) u121 121),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z4104 u45 45) u109 109),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,(R u8 Z2029 8),(R Z3198 u61 61)⟩,⟨Z406,(R u57 Z1251 57),Z2241,Z3491⟩,⟨(R (R Z617 u92 92) u108 108),(R (R Z1473 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3745⟩,⟨(R u82 Z910 82),(R u34 Z1801 34),Z2793,Z3890⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4128 u45 45) u109 109),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1132,(R u57 Z2080 57),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨(R u65 Z452 65),(R u18 Z1303 18),Z2370,Z3553⟩,⟨Z681,Z1507,Z2679,Z3793⟩,⟨Z951,Z1881,(R Z2884 u55 55),Z3946⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4163,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2152 98),Z3323⟩,⟨(R u15 Z513 15),Z1381,(R u127 Z2414 127),Z3615⟩,⟨(R (R u15 Z747 15) u31 31),(R Z1630 u31 31),(R (R Z2724 u55 55) u61 61),Z3831⟩,⟨(R u18 Z982 18),(R u98 Z1942 98),(R u57 Z2968 57),Z4033⟩⟩,⟨⟨(R u15 Z314 15),Z1217,(R (R Z2219 u108 108) u123 123),Z3405⟩,⟨Z547,Z1407,(R (R Z2486 u108 108) u128 128),Z3668⟩,⟨(R u8 Z791 8),Z1764,Z2753,Z3864⟩,⟨(R Z1044 u17 17),Z1999,Z3087,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4064,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1053,(R Z2010 u119 119),(R Z3096 u59 59)⟩,⟨Z319,(R Z1232 u72 72),Z2226,Z3445⟩,⟨(R Z560 u79 79),Z1414,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3686⟩,⟨Z815,Z1779,Z2762,Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4112,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1089 18),Z2042,Z3209⟩,⟨(R u1 Z424 1),Z1267,Z2341,Z3500⟩,⟨(R u15 Z630 15),(R (R Z1494 u94 94) u95 95),Z2652,Z3762⟩,⟨Z926,(R u34 Z1813 34),(R Z2802 u114 114),Z3928⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4136,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1153 u31 31) u55 55),(R (R (R Z2116 u97 97) u109 109) u121 121),(R u63 Z3269 63)⟩,⟨Z486,(R u82 Z1334 82),(R Z2377 u109 109),Z3575⟩,⟨Z710,Z1515,Z2691,Z3803⟩,⟨Z963,(R u34 Z1906 34),(R (R Z2906 u119 119) u128 128),Z3955⟩⟩,⟨⟨(R Z272 u2 2),Z1191,Z2172,Z3333⟩,⟨(R u15 Z524 15),(R (R Z1393 u95 95) u123 123),Z2446,Z3620⟩,⟨(R u15 Z778 15),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2735,Z3839⟩,⟨(R u82 Z1000 82),(R u98 Z1950 98),Z3003,(R (R Z4040 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4070,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1064,Z2019,(R (R (R (R Z3122 u92 92) u108 108) u123 123) u128 128)⟩,⟨(R (R Z347 u72 72) u79 79),Z1236,Z2230,Z3462⟩,⟨Z575,Z1452,(R (R Z2616 u55 55) u59 59),Z3706⟩,⟨(R (R Z824 u72 72) u79 79),Z1791,(R Z2778 u50 50),Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4118,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1109 82),Z2054,(R (R Z3225 u94 94) u128 128)⟩,⟨(R u65 Z440 65),(R (R Z1286 u81 81) u121 121),Z2345,Z3524⟩,⟨Z652,(R Z1498 u94 94),Z2656,Z3773⟩,⟨Z937,(R u98 Z1829 98),Z2872,Z3934⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4153,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1158,(R u34 Z2125 34),(R u63 Z3273 63)⟩,⟨Z497,Z1344,Z2382,Z3582⟩,⟨(R Z721 u94 94),Z1525,(R Z2696 u114 114),Z3817⟩,⟨(R Z969 u81 81),(R u34 Z1916 34),(R u57 Z2922 57),Z3960⟩⟩,⟨⟨Z300,(R u8 Z1199 8),(R Z2193 u59 59),Z3341⟩,⟨(R u15 Z530 15),Z1399,Z2463,Z3639⟩,⟨(R u15 (R u8 Z782 8) 15),(R u98 Z1739 98),Z2745,Z3848⟩,⟨Z1025,(R Z1982 u55 55),(R (R Z3012 u114 114) u121 121),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4077,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1071 u81 81),(R u8 Z2026 8),(R (R Z3175 u109 109) u121 121)⟩,⟨(R u8 Z363 8),(R u57 Z1245 57),Z2236,Z3467⟩,⟨(R (R Z614 u92 92) u108 108),(R (R Z1469 u31 31) u61 61),Z2624,Z3724⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1796 u97 97),Z2783,Z3884⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4123,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,(R Z1126 u94 94),Z2064,(R u63 Z3235 63)⟩,⟨(R u65 Z447 65),(R u18 Z1293 18),Z2367,Z3540⟩,⟨(R (R Z670 u79 79) u109 109),Z1503,(R Z2671 u50 50),Z3787⟩,⟨Z948,Z1868,(R Z2880 u55 55),Z3939⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4158,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2134 34),Z3318⟩,⟨(R Z509 u66 66),(R (R Z1364 u31 31) u59 59),(R u63 Z2399 63),Z3602⟩,⟨(R u15 Z726 15),Z1623,Z2707,Z3828⟩,⟨(R u18 Z973 18),(R u98 Z1932 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4025⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z1212,Z2214,Z3375⟩,⟨Z541,Z1403,(R (R Z2482 u108 108) u128 128),Z3651⟩,⟨(R u15 (R u8 Z786 8) 15),Z1752,(R Z2749 u119 119),Z3860⟩,⟨Z1038,Z1988,Z3071,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4105,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1077 18),(R u8 Z2030 8),(R Z3199 u61 61)⟩,⟨(R u1 Z411 1),(R u57 Z1254 57),Z2242,Z3493⟩,⟨Z618,Z1490,(R (R Z2642 u119 119) u123 123),Z3749⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1802 34),Z2794,Z3918⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z4129 u45 45) u109 109),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1135,(R (R Z2086 u33 33) u45 45),(R u63 Z3265 63)⟩,⟨Z455,(R u18 Z1305 18),Z2371,Z3559⟩,⟨Z692,Z1508,Z2680,Z3794⟩,⟨Z952,Z1882,Z2897,Z3949⟩⟩,⟨⟨⟨Z244,Z4164,Z244,Z244⟩,Z1182,(R u98 Z2160 98),Z3325⟩,⟨(R u15 Z517 15),(R (R Z1388 u92 92) u95 95),(R u127 Z2416 127),Z3616⟩,⟨(R (R u15 Z748 15) u31 31),(R Z1631 u31 31),(R (R Z2726 u55 55) u61 61),Z3832⟩,⟨(R u18 Z983 18),(R u98 Z1943 98),(R u57 Z2969 57),Z4034⟩⟩,⟨⟨(R u15 Z315 15),Z1223,(R (R Z2220 u108 108) u123 123),Z3412⟩,⟨Z548,Z1410,(R (R Z2487 u108 108) u128 128),Z3670⟩,⟨Z793,Z1765,Z2755,Z3866⟩,⟨(R Z1046 u17 17),(R Z2005 u119 119),Z3091,Z4059⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
