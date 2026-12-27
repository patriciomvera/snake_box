import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s2512262 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 95667175669776) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167038635) (lf 100344827939109294114947084) (lf 13577380161131920359472)) (node (node (lf 113809185431687) (lf 16912449571) (lf 113809185431687) (lf 113809185431687)) (lf 1466419) (lf 7852433491) (lf 14020102025498824900700)) (node (node (lf 12282159239) (lf 827488) (lf 12282159239) (lf 12282159239)) (lf 833265998702641304) (lf 1802442) (lf 3244331)) (node (lf 1417379) (lf 1876181) (lf 62129454243881) (lf 3318163))) (node (node (node (lf 9597689991) (lf 100065759117336) (lf 9597689991) (lf 9597689991)) (lf 12684992683) (lf 12322848423588720623630) (lf 203417436569682)) (node (node (lf 97317584773263) (lf 12214362166) (lf 97317584773263) (lf 97317584773263)) (lf 3825639475) (lf 52232775721043) (lf 8658067577)) (node (node (lf 32437539397651) (lf 16913309820) (lf 32437539397651) (lf 32437539397651)) (lf 12617998506) (lf 139103053652125) (lf 3211577)) (node (lf 88858040197222780681601030) (lf 127007083520135) (lf 9150666052579048063144) (lf 3309929))) (node (node (node (lf 756688309946753158) (lf 117658213859356) (lf 756688309946753158) (lf 756688309946753158)) (lf 1360112928808026126) (lf 62127843434569) (lf 1135043461982748884)) (node (node (lf 14161207443) (lf 15369453626) (lf 14161207443) (lf 14161207443)) (lf 31339772796967) (lf 118211661586583) (lf 3293443)) (node (lf 10738647182) (lf 8389107741) (lf 7181492323) (lf 3178821)) (node (lf 3288670247) (lf 14027399367) (lf 129207784521898) (lf 3506545))) (node (node (node (lf 42333143965709) (lf 13825761358) (lf 42333143965709) (lf 42333143965709)) (lf 3288702993) (lf 941365585509941392) (lf 13872528070710125199448)) (node (node (lf 47832447000599) (lf 13825212494) (lf 47832447000599) (lf 47832447000599)) (lf 3825655861) (lf 103972048106303450790821912) (lf 3277079)) (node (lf 10805813393) (lf 1441222253529727024) (lf 56631493189671) (lf 3440975)) (node (lf 8560118009301034123400) (lf 13893214411) (lf 139104127639757) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 113259361976336) (lf 1204363) (lf 1204363)) (lf 129205167022219) (lf 13758980237) (lf 132507057660081)) (node (node (lf 11745222795) (lf 11677491246) (lf 11745222795) (lf 11745222795)) (lf 3557187603) (lf 7852499029) (lf 139104664527069)) (node (node (lf 1253401) (lf 16107044960) (lf 1253401) (lf 1253401)) (lf 1531963) (lf 53332555767837) (lf 3408175)) (node (lf 1876137) (lf 56630151028807) (lf 66528037642281) (lf 3490145))) (node (node (node (lf 10134610055) (lf 10201333784) (lf 10134610055) (lf 10134610055)) (lf 15906250925) (lf 114912858300559) (lf 2007157)) (node (node (lf 7674638256168252850312) (lf 12214640694) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7852204085) (lf 48934106488855) (lf 8658034801)) (node (node (lf 33537319477275) (lf 138553901154406) (lf 33537319477275) (lf 33537319477275)) (lf 4094124077) (lf 6376054863) (lf 3440955)) (node (lf 96218610196615) (lf 963883583378350214) (lf 59930565173291) (lf 3441003))) (node (node (node (lf 1812062219) (lf 128653330300956) (lf 1812062219) (lf 1812062219)) (lf 96218744414351) (lf 62128917192781) (lf 2040039)) (node (node (lf 15944596496403) (lf 136351925076026) (lf 15944596496403) (lf 15944596496403)) (lf 1396146674501828646) (lf 1777753) (lf 3449251)) (node (lf 1228942) (lf 103916399599773) (lf 1876069) (lf 3293509)) (node (lf 7046832169) (lf 14564335817) (lf 62129722712109) (lf 3473779))) (node (node (node (lf 918828892453707914) (lf 1335392) (lf 918828892453707914) (lf 918828892453707914)) (lf 7583703057) (lf 5839167571) (lf 16712114409)) (node (node (lf 10256777027746147745798) (lf 128656685744206) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 66524279136297) (lf 119311441666201) (lf 3522841)) (node (lf 1335331) (lf 11806492700915523780640) (lf 1612345298024710182) (lf 3277139)) (node (lf 58827831877675) (lf 13893197963) (lf 132507057627309) (lf 3441021)))) (node (node (node (node (lf 1105927) (lf 126453501706256) (lf 1105927) (lf 1105927)) (lf 8633913991695749628042) (lf 14832738445) (lf 1085497268139327664)) (node (node (lf 13892706439) (lf 11677769774) (lf 13892706439) (lf 13892706439)) (lf 92484965266054652776169490) (lf 16443416787) (lf 139104597410012)) (node (node (lf 119307280507029) (lf 15436914790) (lf 119307280507029) (lf 119307280507029)) (lf 1414163272303001642) (lf 68725718491165) (lf 3522863)) (node (lf 1026919682631073954) (lf 56630151012359) (lf 136905372803303) (lf 3309923))) (node (node (node (lf 13355901063) (lf 131951596797976) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 936862535504150670) (lf 8389566549)) (node (node (lf 3422740499) (lf 131953610063926) (lf 3422740499) (lf 3422740499)) (lf 12685058227) (lf 52232641372183) (lf 1056881)) (node (node (lf 121508719730837) (lf 136355548954736) (lf 121508719730837) (lf 121508719730837)) (lf 68723570860085) (lf 53332555735073) (lf 3350935)) (node (lf 127005875364007) (lf 5436416071) (lf 1630361895557480490) (lf 3178861))) (node (node (node (lf 5033385995) (lf 11677319203) (lf 5033385995) (lf 5033385995)) (lf 96768768655502) (lf 62128917192721) (lf 1892535)) (node (node (lf 117110136283283) (lf 786499) (lf 117110136283283) (lf 117110136283283)) (lf 12416639155) (lf 53332287348761) (lf 3211529)) (node (lf 2214830097) (lf 139100905906333) (lf 958565) (lf 3260743)) (node (lf 12416524455) (lf 15638012041) (lf 68727060930637) (lf 3309941))) (node (node (node (lf 43433863553039) (lf 15435874339) (lf 43433863553039) (lf 43433863553039)) (lf 97318524493969) (lf 14430150867) (lf 16712016057)) (node (node (lf 10268893319) (lf 14362083414) (lf 10268893319) (lf 10268893319)) (lf 3825541145) (lf 1117012018962530504) (lf 3195173)) (node (lf 811043) (lf 811075) (lf 128108608413863) (lf 3408215)) (node (lf 58827831861259) (lf 1679437) (lf 1974385) (lf 3408255)))) (node (node (node (node (lf 4764852231) (lf 138548129792016) (lf 4764852231) (lf 4764852231)) (lf 4094042157) (lf 44535523139655) (lf 7852548179)) (node (node (lf 44533509398537) (lf 131953073193006) (lf 44533509398537) (lf 44533509398537)) (lf 837769598330101922) (lf 16443482325) (lf 1139544861982818492)) (node (node (lf 7969822190145161576596) (lf 16108003440) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916399648939) (lf 16980353229) (lf 3408183)) (node (lf 56628540153895) (lf 98531217821732469624815622) (lf 136905372803273) (lf 3424615))) (node (node (node (lf 9740205152083120300038) (lf 95667980976156) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 25841409253391) (lf 1712209) (lf 112434676557187076642734132)) (node (node (lf 10134659219) (lf 113262180548666) (lf 10134659219) (lf 10134659219)) (lf 12685058197) (lf 12617996333166656798742) (lf 3195139)) (node (lf 990895282853224588) (lf 4094074909) (lf 106390194929471084095471648) (lf 3473729)) (node (lf 8486285992611741450374) (lf 7047094345) (lf 129758144512202) (lf 3285391))) (node (node (node (lf 11476787339) (lf 12482723875) (lf 11476787339) (lf 11476787339)) (lf 3288719401) (lf 114912858284177) (lf 66528306077785)) (node (node (lf 954862087519273109) (lf 16107044931) (lf 954862087519273109) (lf 954862087519273109)) (lf 12282388647) (lf 53332287332377) (lf 3375377)) (node (lf 53328528744465) (lf 4094107681) (lf 2007269) (lf 3244363)) (node (lf 11879653513) (lf 58829040082955) (lf 110016824881924623227781164) (lf 3408249))) (node (node (node (lf 9731956875) (lf 16107044899) (lf 9731956875) (lf 9731956875)) (lf 132503030800529) (lf 117661972979858) (lf 68727329366109)) (node (node (lf 118207768879239) (lf 128657222615126) (lf 118207768879239) (lf 118207768879239)) (lf 101717107974297) (lf 14832787659) (lf 3326245)) (node (lf 1859747) (lf 1745097) (lf 1044962122311188646) (lf 3539287)) (node (lf 102816082665643) (lf 5167996941) (lf 62129454063665) (lf 3539327))))) (node (node (node (node (node (lf 1138823) (lf 100065222246416) (lf 1138823) (lf 1138823)) (lf 102816082649227) (lf 14027432139) (lf 111225898279994892218925104)) (node (node (lf 11745239183) (lf 16912769148) (lf 11745239183) (lf 11745239183)) (lf 32439284441139) (lf 5704933397) (lf 14020102025498824900668)) (node (node (lf 14429642887) (lf 1876064) (lf 14429642887) (lf 14429642887)) (lf 1116994424628740264) (lf 1720522) (lf 3260715)) (node (lf 1482915) (lf 125358554317000) (lf 66527500755017) (lf 3375457))) (node (node (node (lf 10134560903) (lf 102264782405656) (lf 10134560903) (lf 10134560903)) (lf 11611234445) (lf 12322848423588720590862) (lf 203417436569650)) (node (node (lf 114909770817679) (lf 113261912113206) (lf 114909770817679) (lf 114909770817679)) (lf 4094074931) (lf 48934106587207) (lf 8658067569)) (node (node (lf 32437539397643) (lf 128658296356966) (lf 32437539397643) (lf 32437539397643)) (lf 12550815914) (lf 1135028616360984732) (lf 3326265)) (node (lf 88859811084653856798556166) (lf 118211393151111) (lf 9150634525732254580904) (lf 3342697))) (node (node (node (lf 900812294115631238) (lf 10469769244) (lf 900812294115631238) (lf 900812294115631238)) (lf 97318524510375) (lf 62128917192783) (lf 1135043461982748852)) (node (node (lf 14161436819) (lf 126456320278586) (lf 14161436819) (lf 14161436819)) (lf 31339772796951) (lf 14430134423) (lf 3326211)) (node (lf 1310870) (lf 95509714816837451367415836) (lf 106993846205060452603936802) (lf 3195205)) (node (lf 3825541159) (lf 14564270279) (lf 1941613) (lf 3359091))) (node (node (node (lf 86321394720907) (lf 14362001443) (lf 86321394720907) (lf 86321394720907)) (lf 7583703085) (lf 1080978823360118928) (lf 13872528070710125199416)) (node (node (lf 47832446984211) (lf 13825253454) (lf 47832446984211) (lf 47832446984211)) (lf 3825655849) (lf 136903762043093) (lf 3293463)) (node (lf 10805780625) (lf 1441222253529727008) (lf 1612345848116297798) (lf 3457359)) (node (lf 1400875) (lf 129206509478091) (lf 139104127639725) (lf 3375485)))) (node (node (node (node (lf 1335435) (lf 117657408552976) (lf 1335435) (lf 1335435)) (lf 6862972516324592599178) (lf 14832771277) (lf 132506789224625)) (node (node (lf 13892706443) (lf 113261375242286) (lf 13892706443) (lf 13892706443)) (lf 32439284424723) (lf 7852433429) (lf 139104664527037)) (node (node (lf 84628054252200188107210772) (lf 16643981408) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 33539064487979) (lf 68725987057741) (lf 3440943)) (node (lf 1482925) (lf 56630687899719) (lf 108807456308923179341512744) (lf 3514795))) (node (node (node (lf 11208351879) (lf 15369175064) (lf 11208351879) (lf 11208351879)) (lf 12684992653) (lf 114912858267791) (lf 8389599349)) (node (node (lf 1204243) (lf 15369420854) (lf 1204243) (lf 1204243)) (lf 7852236853) (lf 52232641470535) (lf 8658034785)) (node (node (lf 51131384569877) (lf 131957099724906) (lf 51131384569877) (lf 51131384569877)) (lf 4094124061) (lf 53332690051161) (lf 3473723)) (node (lf 127005338443943) (lf 1035941177416278150) (lf 1630362445917470794) (lf 3457387))) (node (node (node (lf 2885804043) (lf 131951865233436) (lf 2885804043) (lf 2885804043)) (lf 792729753094504590) (lf 53331750395921) (lf 2040023)) (node (node (lf 10182981059645553156114) (lf 138550948364346) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1396146674501828630) (lf 53332287348821) (lf 3482023)) (node (lf 1318945) (lf 139100906021037) (lf 827491) (lf 3342661)) (node (lf 7046897705) (lf 15638077641) (lf 68726792478797) (lf 3539315))) (node (node (node (lf 918828892453732493) (lf 1876003) (lf 918828892453732493) (lf 918828892453732493)) (lf 91882494582086001678942224) (lf 5704933395) (lf 16712114393)) (node (node (lf 10268893331) (lf 131955220676686) (lf 10268893331) (lf 10268893331)) (lf 66524279136281) (lf 136903762043033) (lf 3162395)) (node (lf 319523) (lf 581699) (lf 15638257891) (lf 3293523)) (node (lf 32438747488267) (lf 129206509461643) (lf 8855504637150434525356) (lf 3539325)))) (node (node (node (node (lf 4764803079) (lf 128652524994576) (lf 4764803079) (lf 4764803079)) (lf 3288703019) (lf 15906480269) (lf 132506990543024)) (node (node (lf 113811198697607) (lf 15369355310) (lf 113811198697607) (lf 113811198697607)) (lf 102816619602099) (lf 14295916693) (lf 139104597409980)) (node (node (lf 101715631349911) (lf 15704342629) (lf 101715631349911) (lf 101715631349911)) (lf 1414163272303001626) (lf 12839492372788570325020) (lf 3211569)) (node (lf 1368103) (lf 56630687883271) (lf 132506789404873) (lf 3342691))) (node (node (node (lf 13356032135) (lf 136349643374616) (lf 13356032135) (lf 13356032135)) (lf 26941189349415) (lf 114363102478478) (lf 8389566517)) (node (node (lf 5570224147) (lf 136351656640566) (lf 5570224147) (lf 5570224147)) (lf 16443154611) (lf 12617996333166656897094) (lf 1056865)) (node (node (lf 846764701413179532) (lf 138554572243056) (lf 846764701413179532) (lf 846764701413179532)) (lf 33539064438813) (lf 53332287299617) (lf 3375425)) (node (lf 127005338427527) (lf 5973286983) (lf 130307900334251) (lf 3244397))) (node (node (node (lf 5033517067) (lf 11678277678) (lf 5033517067) (lf 5033517067)) (lf 96218677297294) (lf 132505178595533) (lf 1761463)) (node (node (lf 99516339658901) (lf 1876035) (lf 99516339658901) (lf 99516339658901)) (lf 12416639143) (lf 66526426882121) (lf 3326217)) (node (lf 53328528777233) (lf 851282596235411612) (lf 1876195) (lf 3293511)) (node (lf 11342766217) (lf 8560262142083443769480) (lf 68727060930605) (lf 3342709))) (node (node (node (lf 43433863536651) (lf 15436374118) (lf 43433863536651) (lf 43433863536651)) (lf 132503030849705) (lf 118211795902611) (lf 136905641238745)) (node (node (lf 12282175639) (lf 14362124374) (lf 12282175639) (lf 12282175639)) (lf 8120639529) (lf 977398781112287384) (lf 3227941)) (node (lf 1368227) (lf 630857) (lf 15504007367) (lf 3424599)) (node (lf 90067113590792198824411146) (lf 5436448843) (lf 62129722695761) (lf 3441023)))) (node (node (node (node (lf 2617434119) (lf 85772107743256) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 43435743043599) (lf 7852548147)) (node (node (lf 82209907429028706310520840) (lf 136351119769646) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 819754100241744018) (lf 14832803989) (lf 1139544861982818492)) (node (node (lf 7969822186296669536392) (lf 16643981413) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366643826858) (lf 14832738461) (lf 3424567)) (node (lf 30239724199943) (lf 118211393167559) (lf 136905372803241) (lf 3457383))) (node (node (node (lf 9740205152083657170950) (lf 100066027552796) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1360113478899417126) (lf 53331750412365) (lf 139104933028053)) (node (node (lf 12013707411) (lf 117660227125306) (lf 12013707411) (lf 12013707411)) (lf 16443220149) (lf 12617996332616565440534) (lf 3219847)) (node (lf 990895282651824268) (lf 8389107765) (lf 106390194929471083827036192) (lf 3506497)) (node (lf 8486322021408760414342) (lf 7047159881) (lf 129758144512170) (lf 3375473))) (node (node (node (lf 13624270987) (lf 12483584058) (lf 13624270987) (lf 13624270987)) (lf 3288719377) (lf 132505178595473) (lf 66528306077753)) (node (node (lf 1237015) (lf 16643981379) (lf 1237015) (lf 1237015)) (lf 12282290327) (lf 66526963769417) (lf 3522833)) (node (lf 6509830169) (lf 4094042145) (lf 1892455) (lf 3342667)) (node (lf 15637815465) (lf 58829174300683) (lf 139104396091627) (lf 3424633))) (node (node (node (lf 96216999387275) (lf 16107462768) (lf 96216999387275) (lf 96216999387275)) (lf 797232803100295312) (lf 1744981) (lf 68727329366077)) (node (node (lf 118209782161559) (lf 131955757547606) (lf 118209782161559) (lf 118209782161559)) (lf 101717107875993) (lf 14765670602) (lf 3162407)) (node (lf 368681) (lf 1876169) (lf 1908841) (lf 3211609)) (node (lf 96218878664843) (lf 6241787981) (lf 13577380161132188991568) (lf 83572547584016))))) (node (node (node (node (node (lf 1204359) (lf 102264245534736) (lf 1204359) (lf 1204359)) (lf 129205167055019) (lf 14832738507) (lf 132507057856721)) (node (node (lf 13892722831) (lf 100067235512366) (lf 13892722831) (lf 13892722831)) (lf 3691421747) (lf 6241853525) (lf 14020102025498824769596)) (node (node (lf 14429905047) (lf 15435874400) (lf 14429905047) (lf 14429905047)) (lf 1116994424628740248) (lf 1810525) (lf 3309867)) (node (lf 1417385) (lf 1630279) (lf 66527500754985) (lf 3408225))) (node (node (node (lf 11208302727) (lf 113259898847256) (lf 11208302727) (lf 11208302727)) (lf 15906218155) (lf 12322848423038629232654) (lf 203417436438578)) (node (node (lf 114910844690577) (lf 117659958689846) (lf 114910844690577) (lf 114910844690577)) (lf 7852171315) (lf 48934106587159) (lf 8658067553)) (node (node (lf 1270030489893355530) (lf 131956831289446) (lf 1270030489893355530) (lf 1270030489893355530)) (lf 1548349) (lf 6510338135) (lf 3359035)) (node (lf 88859811120682653817520134) (lf 127007486173319) (lf 9150666052578913616040) (lf 3359083))) (node (node (node (lf 900812294652502150) (lf 15369207836) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318524510351) (lf 53331750412305) (lf 1117027413064843444)) (node (node (lf 945853788350218387) (lf 128655343566906) (lf 945853788350218387) (lf 945853788350218387)) (lf 31339772698647) (lf 14430036119) (lf 3350935)) (node (lf 1310862) (lf 103916399665309) (lf 126459139874978) (lf 3227973)) (node (lf 7046766631) (lf 15638012103) (lf 68727060930667) (lf 3391859))) (node (node (node (lf 112710479126669) (lf 14362632278) (lf 112710479126669) (lf 112710479126669)) (lf 3288670225) (lf 1080978823225868432) (lf 13872528070710125068344)) (node (node (lf 47832446984199) (lf 15369617486) (lf 47832446984199) (lf 47832446984199)) (lf 3825655833) (lf 119311441764505) (lf 3326231)) (node (lf 88521223381137) (lf 1441222253529661472) (lf 1612345848116297766) (lf 3490127)) (node (lf 32438747504683) (lf 15772262603) (lf 139104396091597) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 9664462864) (lf 1335443) (lf 1335443)) (lf 8633859947400709554314) (lf 15906513101) (lf 132506990739664)) (node (node (lf 113811198697611) (lf 117659421818926) (lf 113811198697611) (lf 113811198697611)) (lf 3959873587) (lf 14564368595) (lf 139104664395965)) (node (node (lf 84628054252200188107210760) (lf 16912449632) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 33539064422427) (lf 53332555702301) (lf 3457327)) (node (lf 1876141) (lf 56630687948871) (lf 108807751456828358694338600) (lf 3539297))) (node (node (node (lf 13355835527) (lf 126454038577176) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 113813078204559) (lf 8121131093)) (node (node (lf 3422724115) (lf 126456051843126) (lf 3422724115) (lf 3422724115)) (lf 7852171285) (lf 52232641470487) (lf 1056889)) (node (node (lf 121506840682645) (lf 136355146301546) (lf 121506840682645) (lf 121506840682645)) (lf 8389107771) (lf 53332555800657) (lf 3522875)) (node (lf 127004935774343) (lf 1035945575462789254) (lf 1630362445917470762) (lf 3506539))) (node (node (node (lf 5033287691) (lf 136349911810076) (lf 5033287691) (lf 5033287691)) (lf 96768768688294) (lf 62128917192777) (lf 2039991)) (node (node (lf 86321931657363) (lf 13825065027) (lf 86321931657363) (lf 86321931657363)) (lf 1396146674501730326) (lf 53332287348809) (lf 3547567)) (node (lf 2214830105) (lf 139100906021021) (lf 860261) (lf 3162439)) (node (lf 7046766601) (lf 15638143177) (lf 68726792478765) (lf 3195253))) (node (node (node (lf 1171471) (lf 1335397) (lf 1171471) (lf 1171471)) (lf 97318524526737) (lf 5839151123) (lf 16712114361)) (node (node (lf 100615582834835) (lf 136353267253326) (lf 100615582834835) (lf 100615582834835)) (lf 3825639449) (lf 136903762026649) (lf 3244315)) (node (lf 352291) (lf 614467) (lf 128108608643239) (lf 3342675)) (node (lf 58827831894059) (lf 15772246155) (lf 9298226494919463764140) (lf 3359103)))) (node (node (node (node (lf 1543626759) (lf 131951059927056) (lf 1543626759) (lf 1543626759)) (lf 4094009387) (lf 8707854109071898132620) (lf 132506722107568)) (node (node (lf 13892968591) (lf 126455514972206) (lf 13892968591) (lf 13892968591)) (lf 102816485367955) (lf 14832836821) (lf 139104597278908)) (node (node (lf 119309428072601) (lf 15705350250) (lf 119309428072601) (lf 119309428072601)) (lf 1414163272302936090) (lf 16980353237) (lf 3309875)) (node (lf 30239724216359) (lf 98530627489893313900199942) (lf 132506789404841) (lf 3359079))) (node (node (node (lf 7305658333200028598407) (lf 138548666662936) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941189349391) (lf 114363102445710) (lf 68727597867093)) (node (node (lf 5570256915) (lf 138550679928886) (lf 5570256915) (lf 5570256915)) (lf 12685090997) (lf 103366625961301253300994070) (lf 3162371)) (node (node (lf 990879889489035404) (lf 138555109113976) (lf 990879889489035404) (lf 990879889489035404)) (lf 68723570860077) (lf 106390194929471084095537232) (lf 3408193)) (node (lf 6715398561535624495238) (lf 7047028807) (lf 130307900137643) (lf 3309933))) (node (node (node (lf 9597722763) (lf 12214255651) (lf 9597722763) (lf 9597722763)) (lf 1450033) (lf 114912858316945) (lf 136354878636214)) (node (node (lf 954862087250813074) (lf 15435874371) (lf 954862087250813074) (lf 954862087250813074)) (lf 12416639127) (lf 66526426882073) (lf 3211535)) (node (lf 6509830173) (lf 1135011022027194524) (lf 1908965) (lf 3342663)) (node (lf 15637749927) (lf 1663051) (lf 110016382146554406048989228) (lf 3252619))) (node (node (node (lf 43433863536647) (lf 15704342563) (lf 43433863536647) (lf 43433863536647)) (lf 132503030849681) (lf 14295916691) (lf 1121530463204868280)) (node (node (lf 14429659287) (lf 15369683030) (lf 14429659287) (lf 14429659287)) (lf 8120639513) (lf 1117012018962530456) (lf 3260709)) (node (lf 1400995) (lf 11953940565911115726914) (lf 15504007335) (lf 3473751)) (node (lf 90068884478223274941366282) (lf 6241755211) (lf 62129722695729) (lf 3473791)))) (node (node (node (node (lf 4764917767) (lf 10939990040) (lf 4764917767) (lf 4764917767)) (lf 7315365933) (lf 12322848423588720623686) (lf 7852417075)) (node (node (lf 82209907429036952849072136) (lf 138550143057966) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 837768498751226002) (lf 9003002018649834406036) (lf 1056863)) (node (node (lf 7969822190145161576584) (lf 16644874360) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103366643826858) (lf 16980353181) (lf 3473719)) (node (lf 56628540203047) (lf 127007486189767) (lf 132506789159081) (lf 3178857))) (node (node (node (lf 84122371432583) (lf 102265050841116) (lf 84122371432583) (lf 84122371432583)) (lf 1360113478899417102) (lf 62127843434573) (lf 139104933028021)) (node (node (lf 14161191059) (lf 12483035194) (lf 14161191059) (lf 14161191059)) (lf 9002857885867424759956) (lf 14564384979) (lf 3227907)) (node (lf 10805764239) (lf 4094009373) (lf 106390194929469984315408416) (lf 3522881)) (node (lf 8486322024707295297670) (lf 5973286921) (lf 129758144315562) (lf 3457393))) (node (node (node (lf 13624500363) (lf 1335363) (lf 13624500363) (lf 13624500363)) (lf 7583703087) (lf 132505178579089) (lf 66528305946681)) (node (node (lf 30238247673875) (lf 16912449603) (lf 30238247673875) (lf 30238247673875)) (lf 828762948696850582) (lf 53332287234073) (lf 3277077)) (node (lf 6509830161) (lf 3825606689) (lf 57731273482311) (lf 3375437)) (node (lf 15637881001) (lf 12175202411205714526218) (lf 132507057873101) (lf 3449251))) (node (node (node (lf 113809185431691) (lf 16643981347) (lf 113809185431691) (lf 113809185431691)) (lf 1080961229026328744) (lf 5973385299) (lf 68727329235005)) (node (node (lf 12282159251) (lf 136353804124246) (lf 12282159251) (lf 12282159251)) (lf 136901614280857) (lf 14765670602) (lf 3211559)) (node (lf 10773348927599370633250) (lf 1745101) (lf 66528037642343) (lf 3244381)) (node (lf 129204361732267) (lf 7315529805) (lf 13577380161132188991536) (lf 85771570872336))))) (node (node (node (node (node (lf 1335431) (lf 9664225296) (lf 1335431) (lf 1335431)) (lf 129204361715851) (lf 15906480331) (lf 132507057856689)) (node (node (lf 113811198713999) (lf 102266258800686) (lf 113811198713999) (lf 113811198713999)) (lf 3959857203) (lf 7852466261) (lf 14020102025498287898684)) (node (node (lf 7896026202252887867526) (lf 15704342624) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1116994424628641944) (lf 68725987057749) (lf 3359023)) (node (lf 1482921) (lf 47834058006599) (lf 66528037642313) (lf 3440993))) (node (node (node (lf 13355786375) (lf 117657945423896) (lf 13355786375) (lf 13355786375)) (lf 12685025453) (lf 114912858300615) (lf 203416228479026)) (node (node (lf 7674638247921714299016) (lf 12214599734) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094107701) (lf 52232775720983) (lf 1056893)) (node (node (lf 1286173) (lf 136354877866086) (lf 1286173) (lf 1286173)) (lf 4094124085) (lf 6510338127) (lf 3391803)) (node (lf 100617059377319) (lf 1035945575865450695) (lf 1925227) (lf 3391851))) (node (node (node (lf 1138699) (lf 126454307012636) (lf 1138699) (lf 1138699)) (lf 97318524477583) (lf 62127843434513) (lf 1135041811574325428)) (node (node (lf 1220629) (lf 131953878499386) (lf 1220629) (lf 1220629)) (lf 30239992635415) (lf 972895731106496662) (lf 3416479)) (node (lf 10738647182) (lf 139100906021045) (lf 128658163130530) (lf 3260741)) (node (lf 3825606697) (lf 13490512009) (lf 62129722712141) (lf 3424627))) (node (node (node (lf 918828891648401546) (lf 786467) (lf 918828891648401546) (lf 918828891648401546)) (lf 7583703081) (lf 1728595) (lf 13872528070709319761976)) (node (node (lf 10256632912558071889926) (lf 126457662455886) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 8120639543) (lf 136903762043081) (lf 3375385)) (node (lf 88521156264080) (lf 1441222253261226016) (lf 1612345848116068390) (lf 3162451)) (node (lf 58827026571307) (lf 15772278987) (lf 139104396091565) (lf 3416479)))) (node (node (node (node (lf 89070240874630) (lf 15369109520) (lf 89070240874630) (lf 89070240874630)) (lf 8633913990596238000266) (lf 15906611405) (lf 132506990739632)) (node (node (lf 11745222791) (lf 11677728814) (lf 11745222791) (lf 11745222791)) (lf 3691405331) (lf 14832804051) (lf 139104127525053)) (node (node (lf 84628054252200188107194376) (lf 15435874405) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 32439015923739) (lf 68725987057693) (lf 3506479)) (node (lf 1876149) (lf 47834057990151) (lf 108807751488355205353373736) (lf 3162467))) (node (node (node (lf 11208417415) (lf 128653061865496) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 114363102478534) (lf 8121131061)) (node (node (lf 1812127763) (lf 128655075131446) (lf 1812127763) (lf 1812127763)) (lf 12416622771) (lf 47834326425623) (lf 8657969249)) (node (node (lf 121508719763613) (lf 138554169589866) (lf 121508719763613) (lf 121508719763613)) (lf 33539064504349) (lf 53332555800609) (lf 3277117)) (node (lf 100617059360903) (lf 1646665) (lf 1630362445917274154) (lf 3539307))) (node (node (node (lf 2885902347) (lf 138548935098396) (lf 2885902347) (lf 2885902347)) (lf 96768768688270) (lf 53331750363153) (lf 1892567)) (node (node (lf 99516071190675) (lf 14362001475) (lf 99516071190675) (lf 99516071190675)) (lf 1396146124410372118) (lf 66526963769431) (lf 3383707)) (node (lf 53328528777241) (lf 139100905971869) (lf 893029) (lf 3211591)) (node (lf 11879653543) (lf 14564270217) (lf 59930564993069) (lf 3277173))) (node (node (node (lf 43431850270727) (lf 1876131) (lf 43431850270727) (lf 43431850270727)) (lf 132503030849709) (lf 12470386349580669698066) (lf 16712016089)) (node (node (lf 118207768879251) (lf 138552290541646) (lf 118207768879251) (lf 118207768879251)) (lf 8120639541) (lf 136903761928345) (lf 3178789)) (node (lf 417827) (lf 680003) (lf 15638257831) (lf 3359063)) (node (lf 58827026554891) (lf 1053955576194228362) (lf 9298240007367613317292) (lf 3383707)))) (node (node (node (node (lf 2617368583) (lf 136349106503696) (lf 2617368583) (lf 2617368583)) (lf 7315234859) (lf 1695823) (lf 1085497268139327664)) (node (node (lf 7600842263877932630150) (lf 128654538260526) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 102816619585683) (lf 16443449557) (lf 139104060407996)) (node (node (lf 6789122479188201341064) (lf 16107044965) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1414162721943142426) (lf 14832803997) (lf 3359031)) (node (lf 56628003282983) (lf 98531217785703672605851654) (lf 128108608430249) (lf 3408231))) (node (node (node (lf 1122313) (lf 10940022812) (lf 1122313) (lf 1122313)) (lf 26941189316623) (lf 113813011087502) (lf 68727597867061)) (node (node (lf 5570453523) (lf 12482797626) (lf 5570453523) (lf 5570453523)) (lf 16443187381) (lf 12617996333166656897046) (lf 3187075)) (node (lf 990895282853224596) (lf 68723570860061) (lf 106390194929471084095537184) (lf 3440961)) (node (lf 8486322024707362447522) (lf 5973352521) (lf 129207851638955) (lf 3342701))) (node (node (node (lf 13624254603) (lf 12215148598) (lf 13624254603) (lf 13624254603)) (lf 3288719405) (lf 132505178595529) (lf 2039929)) (node (node (lf 954862087519248530) (lf 15704342595) (lf 954862087519248530) (lf 954862087519248530)) (lf 100617327796375) (lf 66526963769429) (lf 3293455)) (node (lf 2214797329) (lf 4094107697) (lf 1941733) (lf 3162443)) (node (lf 12416589993) (lf 58829174317131) (lf 110016824868412175078228012) (lf 3375481))) (node (node (node (lf 9961593089371192508422) (lf 15704809578) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 132503030833297) (lf 14430134419) (lf 2072701)) (node (node (lf 100615582834823) (lf 126458199326806) (lf 100615582834823) (lf 100615582834823)) (lf 94300641405253634983526424) (lf 1117012018962432152) (lf 3309861)) (node (lf 1466531) (lf 1679561) (lf 15503777959) (lf 3490135)) (node (lf 90068884532266470469812234) (lf 7315497035) (lf 62129722499121) (lf 3506559)))) (node (node (node (node (lf 4765048839) (lf 95667712540696) (lf 4765048839) (lf 4765048839)) (lf 11879686315) (lf 12322785372643846045710) (lf 6644457523)) (node (node (lf 88520417992841) (lf 102266795671606) (lf 88520417992841) (lf 88520417992841)) (lf 1482805) (lf 1761367) (lf 25636634718)) (node (node (lf 7969822190145161560200) (lf 16912449637) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12617998514) (lf 139103053717661) (lf 3522871)) (node (lf 56628003266567) (lf 113812943986823) (lf 136904835670185) (lf 3211625))) (node (node (node (lf 110512261243017) (lf 113260167282716) (lf 110512261243017) (lf 110512261243017)) (lf 1360113478899384334) (lf 53331750412361) (lf 139104664330421)) (node (node (lf 12013723795) (lf 12483076154) (lf 12013723795) (lf 12013723795)) (lf 1499191) (lf 14430134471) (lf 3285391)) (node (lf 10738647182) (lf 8389107757) (lf 1859683) (lf 3547567)) (node (lf 1384489) (lf 7047028745) (lf 1062978719843958954) (lf 3482023))) (node (node (node (lf 909820592747806859) (lf 13825064995) (lf 909820592747806859) (lf 909820592747806859)) (lf 62125695688721) (lf 132505178546321) (lf 66527500640313)) (node (node (lf 30238247673863) (lf 117661569302606) (lf 30238247673863) (lf 30238247673863)) (lf 1515577) (lf 66526963769369) (lf 3162391)) (node (lf 10805813401) (lf 1441184869865881632) (lf 57731273482279) (lf 3359055)) (node (lf 15637749897) (lf 12175328511995280900106) (lf 132507057873069) (lf 3187075))) (node (node (node (lf 9731956871) (lf 16644333688) (lf 9731956871) (lf 9731956871)) (lf 1080961228892078224) (lf 6241820755) (lf 68726792364093)) (node (node (lf 14429642899) (lf 138552827412566) (lf 14429642899) (lf 14429642899)) (lf 136901614182553) (lf 1802450) (lf 3162411)) (node (lf 1384611) (lf 1876173) (lf 62129454243913) (lf 3342685)) (node (lf 102815948431499) (lf 7315628109) (lf 13577380161132188794928) (lf 10939924496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24de406825f111d 0x200249cc54f0bad 0x107249dc26904ba 0x158a49ec4430a4e) (w 0x159249fc36b06e2 0xe0a4a0c16b02e2 0x1f7438549438792 0x24142be890a928b)) (q (w 0x252626f882c928f 0x20c24a5c7ef0e65 0x2536498890909be 0x1cf24a7c4550865) (w 0x2524482473d8d9a 0x1f743ed4949924e 0x198c4a9c73712a3 0x13a41c1495586ce))) (q (q (w 0x25663f7870692af 0x256e3ed87dd0f0d 0x18024aec6650a76 0x15f4330495f84d2) (w 0x1b3c3f6869e92c3 0x25963f787d692c7 0x1fb24b3c7ef0f05 0x1a7c3c189698fde)) (q (w 0x1c924b6c53b12d7 0x1144408496f8fde 0x1f7439b4971924a 0x25d6365879a92e7) (w 0x25a43eb49778ad2 0x198a4bcc69f12d3 0x252c383497b8fae 0x9044bfc36712fb)))) (q (q (q (w 0x259438b498184ba 0x260e1f384fa92cb 0x261621a84031285 0x1fb44c3c7ef0f75) (w 0x262e34f86011313 0x115622a84590705 0x1bcc4c6c7d50f65 0x26343a2498f8bae)) (q (w 0x94a2ebc3750bae 0x67411d498d840a 0x264e4ac87ba9323 0x1a7a4cac25d06cd) (w 0x1b343fc49978fee 0xe1421b49998d3e 0x2676195884a9337 0x10da4cfc0f1028d))) (q (q (w 0x7b411e4985930a 0x268e0af88409343 0x14ec4d2c65f0c01 0x1ccc3c187bb06ce) (w 0x26a60828148934f 0xd824d5c2e70591 0x114c1c149ad865a 0x1a4a4d7c3c10756)) (q (w 0x18324d8c221044a 0x176c2dc49b38bb6 0x1f943f38784936b 0x26e607a8142936f) (w 0x3d445249bb911a 0x237a4dec14301e6 0x2540a249bf812a 0x270e432800e9383))))) (q (q (q (q (w 0x25445149c58112 0x22400749c7910a 0x272e44288571393 0x272644189c91139) (w 0x1cec4e6c78b0f11 0x1d8a4e8c539139f 0x1e2c3b247638f7e 0x1c6a387c70f0ecb)) (q (w 0x1f9c39a49d38d92 0x1f9c39349d58fca 0x22f41a6890c93af 0x276e35988bc93b3) (w 0xd924eec6a71219 0x220c00749d193a2 0x2786434800e93bf 0x1d2a4f1c85b001d))) (q (q (w 0x279637c83750d8a 0x1a7a4f3c477001d 0x266438f47f38fe6 0x27a61f085009333) (w 0x13944ab49eb8a32 0x255e365870c89cb 0x23824f6c739047e 0x3a4f7c9e10116)) (q (w 0x149443288df0116 0x14a447849f193de 0x27c64f889f38a4e 0x223a4fac42d098d) (w 0x140a4fbc8e1012a 0x25444649e793ce 0x27e64fb852511be 0x23844f083e900bd)))) (q (q (q (w 0x21be437800e93f7 0x1fbc38b49fd8706 0x19944b282cc93ff 0x1992500c90b114e) (w 0x27fc3994a0392a6 0x1a42503c2cd140b 0x1dca504c5570ab2 0x1fbc3b747738fba)) (q (w 0x3a506c7d71417 0x1efc3fa4a0f90ae 0x1c3634f870d1423 0x1b343884a13847e) (w 0x229417388fc8e23 0x285e28c8382942b 0x22ca50cc28d059d 0x286e45388a5099e))) (q (q (w 0x1f9250eca0b0f05 0x252c3b74a1f8fce 0x2886173890a8edf 0x1f843784a23914e) (w 0x522390c17d0e42 0x22c0a24a25812a 0x28a604a824e944f 0x28ae47a88650321)) (q (w 0x1a4a516c74106e9 0x642517c5570ab2 0x1be2518c9211106 0x1892362c17d0d8a) (w 0x13fa37cc6c70f8a 0x2240a24a338182 0x28de0758142946b 0x22ea51cc9cf06c9)))))) (q (q (q (q (q (w 0x222a51dc8bd0a4a 0x93251ec08b0112 0x2240a44a3f840a 0x229c50383689483) (w 0x263e4c7817c86d3 0xd92521c28d0625 0x3f40a14a4593da 0x29262928538948f)) (q (w 0x1e0c525c7ef0ebd 0x293e1cd8434949b 0x294647d859111ed 0x294e35486af1215) (w 0x295635986ad1215 0x8fc4a2c9450e35 0xcb4195884e94af 0xd944a587ec94b3))) (q (q (w 0x296e1a0894b8d3e 0x2976461832b108d 0x297e41c83411139 0xbda530c57d0acd) (w 0x3a390c91b0e42 0x21840074a6390a6 0x299e2a0890694cb 0x234534c203049d)) (q (w 0x26be4d7861494d7 0x168a0dcc1730371 0x29b6309860f0796 0x24c23fbc78b0fed) (w 0x294e52989090d56 0x29be1bd838109e1 0x29c61e483cd0c29 0x10dc1e4840308c9)))) (q (q (q (w 0x1b2c3de4a73886a 0x2234267889a94eb 0x115c2c983d294ef 0x88411685bc94f3) (w 0xde41be846494f7 0x29fe315866494fb 0x2802540c9470bf5 0xb4c45380e10c56)) (q (w 0x1e92169c2510326 0x2a0e3eb8a018fde 0x522542c3a50869 0xb540a44a878226) (w 0x135416981d7060e 0x242c16f869d1052 0x14a44708095121a 0x2540a28a870a4a))) (q (q (w 0xb4e292852911c2 0x22f418f82b50609 0x229c1658281051a 0x1c5c0a480db05aa) (w 0x61c1824a8985be 0x1f5c53f4305860e 0x20a426a8a890d9e 0x242c16f869d150e)) (q (w 0xc1e0a28525121a 0xa34192831f1179 0x1c5c3f282cb0d0a 0x1f5c3ec86cf0d8e) (w 0x1354282862b0cca 0x2fc453882909fe 0x36c16a80eb0182 0x149448582df0d3a))))) (q (q (q (q (w 0x2a1e12d836694ff 0x1a743ed86c90e6e 0x1a0a544c14b05be 0x1f9411e86210b52) (w 0x1b3c36387070f86 0xd041b387330e6a 0x20a40af884304b6 0x2a2433284d50942)) (q (w 0x242c16f869d0c56 0xd9a544c14b0a4a 0x2a2e34e825b13da 0x50c2928a89120d) (w 0x119c2814a7f94fe 0x21453f880c9513 0xc1c036809113e2 0x238448682d3111e))) (q (q (w 0xb4e24f85290a4a 0x1f1a183c4270c19 0x8942f64a7f8fba 0x183c1268a8d881a) (w 0x674484888f0c2a 0xb242bd89470326 0x1b1c3eb87190cc6 0x188c3e187c50d9e)) (q (w 0x24142a089030d3a 0x242c486862b120e 0x2a4626484c6951f 0x170c2e2860f1211) (w 0x16b454186629527 0x242c34e85c5128e 0x2a563f787c29507 0xa344d686230e66)))) (q (q (q (w 0xabc15a831f117a 0x1a7412a81d70606 0x24142a088a705be 0x242c31589070c9e) (w 0x29b254bc8f10ca6 0x24242e18a9303ba 0x240c16f8a830b5a 0x1854546860e9533)) (q (w 0x1b3c3eb86630af6 0x2a0c54c89090f4a 0xa3445e832303c6 0x18ac54b8a8f0502) (w 0x193c45389050a82 0x240c48689070ca6 0xb7c34e88f11216 0x170c3074a8385a6))) (q (q (w 0x14ac2bd8681151b 0x1f5c34e86650cc6 0x57c1aa452b8fc6 0x3d418f8143056a) (w 0x17b254bc653060a 0x77430a860f081a 0x57c0a141dd8312 0xc0a54dc0f51533)) (q (w 0xfba54ec1850316 0x2a7e27f8503080a 0x8341288aa1812a 0xc0c00481d703a2) (w 0x2a5c157829b0186 0x2a5e3298a9d02ea 0x83c02c80f50291 0x194c1828a9d152e))))))) (q (q (q (q (q (q (w 0x44c0834a9782ea 0x1640a4814505aa 0xc12551c0030012 0x5240a282d50226) (w 0x2a9614b831e85ab 0x8341088221153a 0xb5404880951386 0x2a5c46f81751546)) (q (w 0x2a5e541852705a6 0x1f94551c62b0d09 0x75c13d4aa78d8e 0x5fc0c183029553) (w 0x2ab6048800e9557 0xd52555c6531556 0x2a7427f8143025e 0xabc16880c3017e))) (q (q (w 0x7b445d83230642 0x1ccc3678707047a 0x202c0ae825b06ce 0x1a7447c89f91386) (w 0x2a0c29382d305be 0x244045806d152e 0x27d254bc2d5010a 0x11dc0a18503022a)) (q (w 0x194c555830501fe 0x45616a808b152e 0xb5634289d506c5 0x52c4eac50f0682) (w 0x2a6c3158143107e 0x23bc329830501ea 0xb7c34e88df11da 0x2a0c16981150a4e)))) (q (q (q (w 0xb4e0ce8a8a822b 0xf8421684e5098d 0x27d623b80ef0a06 0x275634e815513a9) (w 0x1c62541ca950f75 0x14f254bc7c50fce 0x12542634aab92b6 0x13fc1f0842d0a46)) (q (w 0x2abe07f84770a06 0x1f5a558c7d70ccd 0x3a559c31112de 0xfa455ac10301fe) (w 0x17b255bc5030292 0xad418f45ed8aae 0x130c55b4ab9855e 0x9444474ab78292))) (q (q (w 0x2af60c9819d1577 0x16ac2b483d51335 0x1b1c36587a70f36 0x2af416687190e3a) (w 0x52c0a2499b9526 0x2afe34e83671527 0x2ae4129821f0321 0x64c0ce88bd111e)) (q (w 0xb7c16582cd051a 0x2b060eb890310d2 0x12c431382c70ad1 0x1e543e18ac1095a) (w 0x2afc39986cf0e2e 0x2b0629282df04aa 0x522561c73306c5 0x2b044cd8ac581b6))))) (q (q (q (q (w 0x229c48288e10a82 0xb7c292890d120e 0x27cc33886490c9a 0xa6a4cdc1150c96) (w 0x2ae418f8ac1817e 0x2194192832d1176 0x7e40eb8a2a958f 0x223455c825104a6)) (q (w 0xa340c9819d1176 0x1b3c38b82cb059a 0x2a4c56383630e66 0x23fc452814901b6) (w 0xb7c34e899b11ee 0x45432586490c9a 0x2a2e0ae8a8a9337 0x7b414083231175))) (q (q (w 0x1c5c12082c903c6 0x25141644ac78e0e 0xa340f68241128b 0x214545880a9593) (w 0x23c446f88a5033a 0x192432682df11ee 0x192c4f989f900da 0x189c25585689597)) (q (w 0x1b1c36587c50f36 0xb24566c7190e3a 0x2b46110820c959f 0xa04569c31f0646) (w 0x22c56488bd159e 0x24144708541033a 0x14944348907114e 0x1b44fc82311596)))) (q (q (q (w 0x192432589f31336 0x45616f81150c9a 0x23844cdc08b15a5 0x2b42565c8690a52) (w 0x2b4618f832300b2 0x1f7c35a4ad590d2 0x5f400086ef15af 0x2b6e0f381ef15b3)) (q (w 0x1b45648ad51179 0x199256ac2810462 0x17242c74add8c5a 0x43a56fc54d02fa) (w 0x18c4310848302b6 0x5ec0e685810bb2 0xdd426c8add15be 0x7bc2d685b107b2))) (q (q (w 0x1ae4370800101d2 0x1bbc3a0879d0f62 0x1d4435b86bb0d7e 0x741ca874d0e9e) (w 0x15a42a6836b076a 0x1c6c3cc82cd0aca 0x1b9c3eb87a70f8a 0x1c2c36786c70d92)) (q (w 0x149c34e87070e12 0x2012087c5410a4a 0xc8c0bdc8b9010a 0x9040f18a8b0a4e) (w 0x2b241478285021e 0x2b54140816f00da 0x23a44cd88c4821f 0x241c43b8527051a)))))) (q (q (q (q (q (w 0x43e1408231021e 0x23c21ecc4df0cc9 0x2a3c2a0864b159e 0x8fc12a89070ab6) (w 0xb2438d86c90e16 0x1852241c06d021e 0x140c47d86318852 0x1594233825f0af6)) (q (w 0x2142a086271016 0x24d235dc25511be 0x1bbc0be862f0c66 0x72423787670d6e) (w 0x15941b785510902 0x2ac2a086270c46 0xc840bb82b10536 0xafc35d864b0646))) (q (q (w 0x1e6c38c86c70f8a 0x78c0b6871d0d96 0x1494293823f0426 0x1b2438582410906) (w 0x1b408782c90e36 0x21454588128d77 0x1afe293806d11d2 0x7b435d8a8b02f5)) (q (w 0x1b2438582410d7e 0x1b408782c90e36 0x1f12087c4830a4e 0x11dc54f44838fce) (w 0x27cc044808f13c2 0x1aee4fb888f082e 0x23c53284771541 0xb2235fca3d1116)))) (q (q (q (w 0x137c140866512ca 0x50c096881f018a 0x11dc55789f509fe 0x226c007862b01fe) (w 0x2444498853113a 0x28f432586bf012a 0x43c35d852713f2 0x2a543eb410f8d3a)) (q (w 0x137c14086650c46 0x50c096881f018a 0x11dc55789f509fe 0x3c2a0862b01fe) (w 0x224c429889d1136 0x1afc04a8091112e 0x149c4fc8a3d0c96 0xb2a370c69d0d76))) (q (q (w 0x1b823a8c623152e 0xb2a087c10f033a 0x1f5c38c8665094e 0x1f0c3e286cf0d8e) (w 0x259433246e18d3a 0x189425684a10596 0x22f2250c69d0dc2 0x1b86140828d1596)) (q (w 0x238431580950942 0x19244f988f11216 0x43c48689050c9e 0x27de04a899a92cb) (w 0x149c43288df1176 0x27dc4614a8f8a4a 0x2a3c32788e710e6 0x27de2938281051a))))) (q (q (q (q (w 0x27d41b389491405 0x2044007815d04b6 0x2540428091112a 0x239c43989110116) (w 0x1a74325864f124e 0x95430949498a4e 0x170c2d488fb047a 0x10a429e868108a2)) (q (w 0x13fc281814b0a0a 0x189406d84670286 0x1f943c382cb0c46 0x1b2438387170f86) (w 0x1f643ed86cf0d8e 0x1b434e86650fae 0x149c46f80851016 0x27544d145a98a4a))) (q (q (w 0x137c41380eb0286 0x2444e189f90b52 0x149429388df0116 0x23dc32488fd11fe) (w 0x27dc292894911f2 0x23f22d4c10f12ca 0x23fc47b862b0c92 0x249c31589289293)) (q (w 0x16a44a4864b0c9e 0x43e08789650a4a 0xa0436787c30c45 0x4b41b380c50e66) (w 0x57412d814309fe 0x3c07f8477155e 0x24431585411006 0x22cc456808b010a)))) (q (q (q (w 0x22d445188af138e 0x194c325864f10ae 0x4b6293810f0d3a 0x14ac2d4c25506cd) (w 0x1f5c331857d11f6 0x14ae292869d0e66 0x64c4b2c1ed0481 0x188c14082dd151e)) (q (w 0x14ac36787070f86 0x18ac2a081430296 0x270c47e88f701fa 0x22c048864d0ca2) (w 0x23fc46f89f9114a 0x149c292812d11f2 0x4b6087806d022a 0x12ac16e81930ad1))) (q (q (w 0x1f0c31186210502 0x1ccc543452b8f2a 0x52c29586cf0f2b 0x20344f080fd0286) (w 0x238404580850122 0x23c44fc862b0a82 0x194c485890513e6 0x241c453864d0ca2)) (q (w 0x1a74087812d121a 0x57c421410f822a 0xbd41b288290682 0x4b60a5869d04b6) (w 0x4b24cdc2971335 0x50c29586cf0e66 0x241c2a0865501fa 0x21440689f911e2)))))))) (q (q (q (q (q (q (q (w 0x2384045809113c2 0x4b632b855b13e6 0xb3a295c2eb1051 0x23c24d1c623152e) (w 0x27cc4fc82310dc2 0x15a2370c64d114e 0x1f1425886c70f2e 0x150437086231346)) (q (w 0x242c32688a7033a 0x27e44788907025a 0x1f9c3cb412d93e6 0x189c2b489f78f8a) (w 0xb3a256c4ad0962 0x12b625684b1959a 0x193437088a7033a 0x241c2a0862b1216))) (q (q (w 0x4b44f989f911e2 0x19443248a22825b 0x288a096c12d120a 0x4b4557c6530c96) (w 0x4560878115121a 0x23f2096c3cf0085 0x23da566c9270c9e 0x2b34567c6490c96)) (q (w 0x268c1468a8e959b 0x2444e180db017e 0x149429388df0116 0x22c4fa800e95ab) (w 0x23b443f88330122 0xd9256fc8fd123a 0xb9456f4ae18e66 0xd041b24ae385ce)))) (q (q (q (w 0x1b3c0af87331082 0x8fc07587070286 0xb940ae825b104e 0x22c0ce89c31016) (w 0x237c4fc8091010a 0x195c3258acd11fe 0x1494036869d15c6 0x2b8e08781150a4e)) (q (w 0x3c17a89f51041 0x228c45980910116 0x194c32588ab10ae 0x8f44be836495cb) (w 0x1a7412d832d15cf 0x50c51d814b03da 0x270c40580fd1336 0x25404880850116))) (q (q (w 0x23fc46f89f9114a 0x2b8c57288f910ca 0x43c08a85270a4a 0x1ad4000410f80da) (w 0xf041d641158d6e 0x10dc21986510d6b 0xc00483e9020e 0x40407e800e8d6f)) (q (w 0x1ade35b814895c7 0x522572c0310869 0x18ac3124a339466 0x2bae146831095d3) (w 0x2034017825b1575 0x210c05f816113c2 0xd8c1928341063e 0x1c5c3678733157e))))) (q (q (q (q (w 0x42417286b7059a 0x36c4f988e10d3a 0x2aee0a2814b0292 0x1ad621b86b50865) (w 0x3ac07889e107d2 0x52455d882915db 0x16c255dc9f311c2 0x2bb40a44aef8a82)) (q (w 0x2bc62ad89f311c2 0x1b3c3998a9306c5 0xb9407082cd0e2e 0x22f41968af11052) (w 0x23c434e8abd1576 0x83a55dc55b114e 0x1f9c3844abd843e 0x674129888e95e3))) (q (q (w 0xb9455e83690326 0x2bb40a588290d6e 0xcb40a4814501b6 0x2384434869d0612) (w 0x9542ad88a713e6 0x2424139819086d3 0x16bc0b385c5068a 0x10dc21a83d5014a)) (q (w 0x148a579c90310d2 0xddc1bc8a33025e 0x2bcc01883ad13c2 0xc8c18f81f903c6) (w 0xb2c0ce8281111e 0x1b3c38b87a5059a 0x1adc1728abf0e66 0x51406d8aed1052)))) (q (q (q (w 0x9541b488bd0292 0x2434087855b1576 0x229c4f988e1120e 0x2424183857886d3) (w 0x170c2e2857b0a02 0x1a0c33181930a0a 0x1f943ed82cd0d0a 0x1b3c36386c90e2e)) (q (w 0xd8c39987350e6e 0xc7c0a283250296 0x36c140828d117a 0x288c31581490942) (w 0x241432485471216 0x43c34e88a706d2 0x241c486890310d2 0xc1e4f988e111e2))) (q (q (w 0xda607986b715c5 0x238418387db8292 0xc1e4f9810f10d2 0x2aee1298abd04a1) (w 0x102c55ec48f0a45 0xfa421985030a02 0x57c07880eb1386 0xb2a55fc1450292)) (q (w 0x1b3c38b8af3851a 0x2bd619683630e66 0x202a57bc2e50d3a 0xd0412d884102c2) (w 0x1b3c399836306ce 0x2b4c14082cb0e2e 0x2be6432869d111a 0x1ccc57dc32506c5)))))) (q (q (q (q (q (w 0x1c5c05f86cf063e 0x64c01782cd020e 0x23ea57ec0db0d3a 0x1a1c0b385c504ea) (w 0xc9434e8505025e 0x9cc1a2819095ff 0x171405288fb02ce 0xf5401885af086a)) (q (w 0x2bfc51985011386 0x1f941658281063e 0x1b3c36387170f4a 0x9541b387330e6a) (w 0x94c12881e3043e 0x2bdc45d8af915fa 0x2afc41386b705ca 0x51406d8369114a))) (q (q (w 0x23fc46f8a930292 0x149447c88f510ca 0x43c34e89f3060e 0x5cc0ba8252860f) (w 0x20ca3d2cabb0d6f 0x2ada55dc2e505ce 0x2afe183810f0d6e 0x226a0dbc173036d)) (q (w 0x221257bc8c903da 0xa344d14af985ce 0x6742a0862b10b6 0x215c43988530646) (w 0x5dc43f888310ee 0x52455b80db02ea 0x192c329810f157e 0x2752441c3070c9e)))) (q (q (q (w 0x18ac293883f05ce 0x229c29388a29347 0x242c29388ec93ab 0x23bc293890c957f) (w 0x2c0628284fe95ff 0x18843428b0388ce 0x1b3c36387c30fca 0x52c1b187330e6a)) (q (w 0x210c0a285410682 0x268c4838a23120a 0x194c4ea864f0d3a 0x2c163258abf0c56) (w 0x1504583c28d0ea1 0x241c5118905117a 0x150455d8b069613 0x149c47488e71172))) (q (q (w 0xfbc02e83211612 0x13fc281812f0a36 0x51454d80db0986 0x27543278b050292) (w 0x192c55f862b0ca6 0x2c1e02e8502960b 0x43c4418b0515fd 0x14ac332410f860e)) (q (w 0x10da183c4c909ca 0x115c1c1452b87c2 0x103c21785ef1107 0x140c28084bf08e2) (w 0x2c260ce8240960b 0x1a12366c6cd0e59 0x1cb634e850f066e 0x2c2e46f864b11d9))))) (q (q (q (q (w 0xf9c47a85450b71 0x2b342ad8b0b156e 0x1cb4343862b0b86 0x149c34e850f066e) (w 0x2adc4204b0d8a4a 0xb944134b0f907e 0x2c443258aba9623 0x23fa589c14502be)) (q (w 0x2c3c58688ef156e 0x1494293810f1626 0x5d40a480db0596 0x1c9436787e3051a) (w 0x2c3639386c70e32 0x279a589c2e711d9 0x16e24f3c3e70122 0x252411286230a7e))) (q (q (w 0x9040ce83e70416 0x43c4fc88df0462 0x78c0ba85250a4e 0x1b1c384828d0612) (w 0x1ca436487c70e4e 0x1ca6586805900da 0x20941ecc2eb07b1 0x18ac396883f1536)) (q (w 0x192c4f38aff11da 0x1f8c58680590e52 0x1a7439286cf0fae 0x1ca60ba8527021e) (w 0x1644f3832d15fd 0x3a396c175021e 0x3fc583c4c3160e 0x5d439681490206)))) (q (q (q (w 0x2c3606084788e5b 0xc44396832d11fd 0x78c292828d0e52 0x10bc2b985448e53) (w 0x148c207840b0b72 0x30c0a1831f025e 0x140424784790182 0x237c45d83e70a06)) (q (w 0x1494293810f11ea 0x25c0b089a28e5b 0x2bfc47688b9040a 0x3fc0a4814313ce) (w 0x149c08780050012 0x5d4394872d0c96 0x209454d89a2962b 0x1b3c3eb89a387b2))) (q (q (w 0x222c0ce82410e0e 0x23b4473808f0c56 0x1644f3800f15fe 0x43c34e814900da) (w 0x193c32581e30a4e 0x2c540ba87290e5a 0x2c5c0818b06962f 0x5d4394872d162a)) (q (w 0x137c55583d88e53 0x16e41128b049557 0x228c2a283e7160b 0x5d4329864f1156) (w 0x3f4512820a960f 0x140424784790012 0x15142dc82250a06 0x22941f383090ca2))))))) (q (q (q (q (q (q (w 0x2c1c47a88df0e5a 0x1494293810f0e52 0x6742b4472982ea 0x1f8c2828680960f) (w 0x188c3e186cf0a02 0x19444a488a5051a 0x14fc2a285c30ab6 0x1cb41f385c10b7a)) (q (w 0x23d443288ff11be 0x1494293810f0d3a 0x154c2a2472d8e52 0x1f644d1494982f2) (w 0x141434087e50d8e 0x170c34e847709fe 0x18ac32989d50b76 0x2bfc293864b11da))) (q (q (w 0x193c4a485c107ce 0x268e08787290e5a 0x1b3c383825b047d 0xcb445c4b158fc6) (w 0x2c5434183250642 0x23c404888b033a 0x1b44d1800f00fe 0xfb42dd85c30d3a)) (q (w 0x239c430865313aa 0x149c32588ed0c56 0x25242e083e715fe 0x43c394872d0c9e) (w 0xf9c4308ab50292 0x25242e083ed0a4e 0x1cb408787290c9e 0x1cb64b787e28e53)))) (q (q (q (w 0xa0414683231179 0x192c315890a9347 0xf9c58285c095ff 0x223a582c64f1292) (w 0x1fc047880d05a6 0x1b4281847713c2 0x28840a5864f120a 0x192c4348ab50286)) (q (w 0x2c563948653114e 0x16a621c85a90c29 0x131c4848385083e 0x198c183857b128e) (w 0x1b1c3af87350fb2 0x1a043f187e50d9e 0x1b434e850509f2 0x242c4868aff0c9e))) (q (q (w 0x2ad40a18a210296 0x194c453864b10d2 0x1ca44818b0511c2 0x43c58a83e507aa) (w 0x194c4d188a6860f 0xb2454b86248fb3 0x23c447819d0fb2 0x13fc233847713c2)) (q (w 0x2bfc2e185b5060e 0x28843278905121a 0x43c32988a70c96 0x183a183cb150e52) (w 0x251c4478909048a 0x1c2c33182410af6 0x1c6c36786c90fae 0x242c036869d0e2e))))) (q (q (q (q (w 0x1b3c56149a383c6 0x223c19282410e0e 0xa3445e8205063e 0x1a744d182c90502) (w 0x52c4868aff00da 0x21a455a81431442 0x78c32988a70c96 0x252408783070b76)) (q (w 0x11824d1c64f0e52 0x2a5e30786130796 0x1f0c20f85610c45 0x198c3eb86cf0ebe) (w 0x2a5c4848447128e 0x91440688bd051a 0x6744478083040a 0xf9418385bb1346))) (q (q (w 0x1a745108b1507aa 0x229c4868aff00da 0x2414325890b0ca6 0x2c14470864f1292) (w 0xc1e394810f1206 0x1f0e02c805b0b81 0x43c3278949060e 0xa3431584a0860f)) (q (w 0x1924453890b1442 0xc8c2a288bd0ca2 0x243448188690b82 0xf9c28180c311e2) (w 0x238404889f1021e 0x268e394830713e6 0x102c2dc8573085d 0xc7c0978523081e)))) (q (q (q (w 0x18ac250828d117a 0x1924453890b1442 0x1404478890d0ca2 0x3040a184750186) (w 0x27c408783e70a06 0x1ca44f988e10122 0x4bc18f4aff860e 0x894207820b0a46)) (q (w 0x268c57f89490b72 0x30406184750286 0x22c4f885030a02 0x238404a809107ce) (w 0x21a4087830713e6 0x130c58643078e52 0x5242818501091e 0x27cc47049a3860e))) (q (q (w 0x268c1f683e7156a 0x1ca443483070292 0x149446f410f821e 0x27cc1f3830791c2) (w 0x180c4c9823e8e53 0x222c12f8451033a 0x1a7403f808f1012 0x26aa301c06d0a4e)) (q (w 0x2aec12e8367140a 0x222c04b819d02c6 0xd9a4c9c14b0d3a 0x1ce413489a385ce) (w 0x11442fd87bd0d96 0xa344c980831012 0x13fc34783211172 0x15f43018a6508ee)))))) (q (q (q (q (q (w 0x16ec2e185db11d6 0x149c473864b0d3a 0xc42301c14b0c9e 0x1eec36787250656) (w 0x23ac2be845112be 0x202445c8a97051a 0x1a740418205048a 0x2ac2392c1e30a4e)) (q (w 0x137c47586cf0afa 0x209430987071576 0x58c05080a30482 0x1c944458097033a) (w 0x11dc27f851d107e 0x2754087869d14ca 0x239c3258abf0ca6 0x78c036864f0a4e))) (q (q (w 0x114412f86008e4b 0xb9c545495f8d3a 0x2024445819d1327 0x16d4392807f011e) (w 0x5240a1806d0c06 0x149c43088e7156a 0xfb43278949021e 0x2afc32989d507ca)) (q (w 0x180e39483e70c96 0x2a02392c5db0b75 0x170c2ed8909088e 0x1d7c20f48618d3a) (w 0x24243dd84470d9e 0x1d7a430c5db10c2 0x9a420f8601130e 0x18344848447128e)))) (q (q (q (w 0xe141e283c110c2 0xe0c0b384e9098e 0x11dc27f85150a3a 0xb4c447808f13c2) (w 0xf54087869d101a 0x2414470890307ca 0x52c0a4806d0c9e 0x21a455a81431442)) (q (w 0xf9c4ea864b07da 0x107e30187290ca6 0x184c0f189811211 0x295a274c69d0b76) (w 0x1f6448482c904ba 0x67427485b50bb6 0x20c05080a3111e 0x1b40a58a21083e))) (q (q (w 0x241455a81490286 0xf9c4ea860310d2 0x192c329810f07da 0x107e394864f1292) (w 0x1a52274c6290d21 0x1a42301c629064a 0xb9c55f47298bb6 0x2adc04589e68ebf)) (q (w 0x2c2c325887f10c3 0x46c1e886749303 0xe0c06080bd09de 0x27ac28a868908f2) (w 0x16e44c3c5030a02 0x285458888f51292 0x2b34585855b1302 0x107c08785270a4a))))) (q (q (q (q (w 0x260617382bf05be 0x27cc2dc898711c1 0x20a4324864b0a8a 0x260443489031216) (w 0x107c08782e705ca 0x1934485498185be 0x192c4524987914e 0x194c45949e78c9a)) (q (w 0x261c29289e711fa 0x295e036823c940b 0x22ec1028149111a 0x1c1c39c83650656) (w 0x1eec3de86cf0d96 0x15f422882690bf6 0x176c405884111f6 0x58c0af81e30b86))) (q (q (w 0x209c2e085b901e6 0x23d443282f50a8a 0x1a74328865311ee 0x28140a5841f021e) (w 0x228a540c9810a4a 0x2a04452885710c2 0x2a064c085270a4a 0x8140a48a57111d)) (q (w 0x1ce41b2832b117a 0x1ef436786cb0e0e 0x251c13485fd0f76 0x176c40688431212) (w 0x58c0af81e30b86 0x20a42e085b901e6 0x229c32882f50a8a 0x1a7454088691206)))) (q (q (q (w 0x195c0a5841f021e 0x50a3dec981140a 0x5d40a28059156a 0x260632789490b82) (w 0x22c0488a371385 0x26044528b11028a 0x189a52bc41f0f7a 0x295c46f4a81851a)) (q (w 0x149c3de841f1302 0x26f44134a578a4a 0xafc3298a0505ea 0x295e3de852514ae) (w 0x20a4545c0f30285 0x2bfe50288a705ea 0x5140488a3713dd 0x1ef457f82e51052))) (q (q (w 0x1ef652b89f311c2 0x151257fc6490a89 0x2abc3de4b058ca2 0x5d42e047bd94ae) (w 0x218632788611292 0xa342ff8a830c4d 0x229447d825f14af 0x295a541c69d1016)) (q (w 0x14944538909126e 0x15cc21784391506 0x25242e185db1476 0xc8c29f8553160a) (w 0x43c34e85c10b7a 0x295e20f850308ce 0x242449b897f0479 0x196431049378d3a))))))))) (q (q (q (q (q (q (q (q (w 0x1eec3e2853d12be 0x1c2436786c70f06 0x23ec12f823d0e0e 0x24dc292880b11fa) (w 0x15cc217843908ae 0x154c57f89490706 0x27ac3de869d0a7e 0x1454282850308ce)) (q (w 0x1ef6087841f0a02 0x178c347831f0415 0x295c0f187bd0b72 0x27e44f8800d0186) (w 0x214281850110c2 0x1b40458091012a 0x105c0a5841f021e 0xe0c28a85008f7b))) (q (q (w 0xf042dc85570bc2 0x285a49bc4370866 0x25fe27d895f8a2a 0x2bfc58285730ca9) (w 0x10dc49b81790aa6 0x107c08787bd10c2 0x1ef620f85028ae7 0x1ef63de84c30291)) (q (w 0xa6a183c9f3060d 0xf4c18f85a1030e 0x23c01084630416 0x1a3c007838300fe) (w 0x12fc25e847708e2 0x155c2f185db0bc2 0x140c280817500b2 0x1ef44a485c10b72)))) (q (q (q (w 0xc1c329864b0c9e 0x118e20f810f0ae6 0x278225ec4770a05 0x131401889c30a4a) (w 0x15ce4c08306897f 0x15ca2d0c4630289 0x50a2b9c463083e 0x26044f885030182)) (q (w 0x118c20f85730122 0x19144d8441f8b42 0x147427f44638316 0x139407784c68ae7) (w 0x1ef60ce8ac88b43 0x13a2430caf10f89 0x24de31084e98b86 0xa6a4c0c4630419))) (q (q (w 0x2b4419089f1868e 0xc8428a8980942f 0x1efc3d54a5789fe 0x1a5c15d86908f7f) (w 0x884113824e9507 0x2c2e0e7824e955f 0x94c0e7802f0375 0x13140a44b0d849e)) (q (w 0x215c55b89d4898b 0x4c56d4b158ca6 0x15a415680c9039a 0x4341ec86670b62) (w 0x1f5c3d3879b0216 0x1b3c36386cb0dce 0xb3438b87190e3a 0x150426f82eb033a))))) (q (q (q (q (w 0x238c47388251116 0x2afc474885f119a 0x149c55b8573161e 0x127c20f810f0d3a) (w 0x5140a583d50c96 0x2c5407a84c301b6 0x3fc007805d161a 0x194c32781490206)) (q (w 0x22f44f883228193 0x16c42e181ed0d26 0x18a436387a70b56 0x150416587510e32) (w 0x24143ec8a21111e 0x17458680c9120e 0x194c20f810f001e 0x36c1ea864f0c96))) (q (q (w 0x2c540a4810301fe 0x7363f387a68193 0x28642d882ad8e32 0x298c42d819d03da) (w 0x21cc35b83230a82 0x2c0ba817710ee 0x3fc0818b150192 0x107c1ea814901b6)) (q (w 0x130c28140c98c9e 0x32606486e78292 0x14023a8c5410ad1 0x43c47a89f192be) (w 0xc1c21b84330782 0x240c4f84a198192 0x10cc1e08a190a4a 0x324183810f086e)))) (q (q (q (w 0x28cc25f81489433 0x2864064830707d2 0x17ac22d8166956f 0x1a5434889d90696) (w 0x13fc07884790922 0x19dc18481450292 0x229a55fca331206 0x1cac188828d0fb6)) (q (w 0x7b42d787ab0d96 0x17ac304824f111e 0xc942e1822d041e 0xf5408786950d22) (w 0x21a450c83e907c2 0x10d420f89071206 0x32451d8307156e 0x1cae24884788d97))) (q (q (w 0x10d455f86cb09fe 0x43c519800f156e 0xc1c50c83e907c2 0x107c29288690192) (w 0x6743d2888e8d97 0xa342a084b10326 0x241c1f48649120a 0xda445380db083e)) (q (w 0xc1c50c88690292 0x12c60648a3b0a4a 0xbc4f080eb02cd 0xfa42a383cb0af2) (w 0xe7421a8459028a 0xda4258841f0caa 0x257c18388690292 0x147450c85251206)))))) (q (q (q (q (q (w 0x12c6064810f0d96 0x17ac3d5c4570869 0xc8405f8225097e 0xf8420f868f063e) (w 0x240c4af830707d2 0x1b2c0a4810f0a4a 0x1f6e25880c91432 0x3c421a845902cd)) (q (w 0xc6405f89fb097e 0x1494481895f13e6 0xd2c0348149028a 0x28641f483e10962) (w 0x43c365851d060e 0x6ac2bc49fb8192 0xf2c22c816715da 0x9c40534ab7884e))) (q (q (w 0x12fc1e380eb02ce 0x2b4c2a38ab7086a 0xd1c034819113f6 0xf8420f86930696) (w 0x1474434830707d2 0x43c292890312be 0x28643658149028a 0x1f6e3ed84b10192)) (q (w 0xc7c05f82b30535 0xda425887db0d1a 0x149443486cb0292 0x12c60648307021e) (w 0x1a4c12886090bd5 0xa6c0c582b3041a 0x3c25f802f086a 0x43c18f8321017e)))) (q (q (q (w 0x23d41f483e1083e 0x2864432814906d2 0x12fe06484b1060e 0x21940a483691581) (w 0xd1c06483070962 0x3a365c10f097e 0x9423edc0f101d6 0x2c440b38afd04e2)) (q (w 0x28ac3658ad30fb6 0x12fc1a58347069a 0x5240a58369114a 0xfa420f810f028a) (w 0x12c443283071432 0x1cac34a42718192 0x210428e8a3309fe 0x1ccc1b183250656))) (q (q (w 0x2c4457987170d9e 0x9c451d810f0d3a 0x1f6c1b488a501b6 0x286418383e910ca) (w 0x5140a580c90962 0x9c62a08acc8193 0x5221b4c5c30d2d 0x1f743d440c98192)) (q (w 0x18842d584b18f8e 0x1a5c1ea84670b86 0x59a25fc50109fe 0x1c2458446cb8a3a) (w 0x2a3c3e281ed0d8e 0x13fc23380c30c42 0x67456a81430d96 0x43c5028acd04e2))))) (q (q (q (q (w 0x107c47c88f100da 0x3c04289f313f2 0xc1c04588650122 0x12c42d846cb8192) (w 0x1b3418844b18c42 0xf641468ab28f8f 0x150447b8651114a 0x30c54781ed0962)) (q (w 0x140427f83d508ce 0x23c44f989f90d3a 0x244007841f11f2 0x324183808b10ca) (w 0x1832258c1090d96 0x114447d87db8b26 0x19444528aab0872 0x59c0a149fb82b2))) (q (q (w 0x214559cae31433 0x324183808b10ca 0x1f5c3f78ac6956f 0x22941ec82eb033a) (w 0x1a3c4fd88f7156e 0x12c4282851d12be 0x1b4087869d064a 0x107c47c89f313f2)) (q (w 0xc1c042880b11ea 0x23c408486cb0192 0x164c2a385788963 0x64c0ce88f7073a) (w 0x114436788fb158e 0xf641758aab0fae 0x27cc4fc806d0d3a 0x564432841f11f2)))) (q (q (q (w 0xc1c042880b11e2 0x141408486cb0192 0x1fbe08788f512be 0x14743f78ab31149) (w 0x2140458865021e 0x1fbe08480c9060e 0x17ac2a08a7911ed 0x61c0c584bf0082)) (q (w 0x11d4322838309ea 0x13fc34b8695085a 0x195c25887ef0a02 0x23d420f88f90d96) (w 0x24400789eb010a 0x43c064808b10ca 0x15e2258c109060e 0x17ac56485930326))) (q (q (w 0x11d41168a8f0706 0x13fc34a86910186 0x3244fc806d083e 0xc1c08789eb13e6) (w 0x1040e98578897f 0x2b6a0e9ca790b26 0x8f40ca86cb8336 0x1e0c3678707158e)) (q (w 0x23ec228825f0a7a 0x14544af84f503a6 0x43c34e84bf0a0a 0x23e44f989f900da) (w 0x2ac43188cf11e6 0x4240458091001e 0xc1c042880b02b2 0x18bc32486290192))))))) (q (q (q (q (q (q (w 0x151c47884df0962 0xbac432841f11ea 0x2b3447b8651114a 0x10b41ce89f083a7) (w 0x23d408788f703a6 0x28620e9c0c9060e 0x43c280851d0182 0x3c2818109010a)) (q (w 0xc1c04588650122 0x2bc43d344b18192 0x1fbe2d8823d097f 0x2fc190834d1431) (w 0x78c0f68a8f1176 0x23c44f989f9021e 0x3c042841f11f2 0xc1c04588650122))) (q (q (w 0x1c6c16449fb8192 0x150447c4a198d92 0x1fba0e9c1d3083e 0xf544fd81d304b6) (w 0x23e403681090962 0x202c4f989f9083e 0x74e0648307010a 0xf5417382710fdd)) (q (w 0x30c4cd8503114a 0xd941958a8f1176 0x1c1c367873306ce 0x23e4036869d047a) (w 0x23c40ae8231083e 0x202c4f989f904b6 0x50c0af8841010a 0x2194048800f01d6)))) (q (q (q (w 0x209c06483070116 0x165c2bc41d383a6 0x8fc0c9819d11ee 0xd9439986cf0e0e) (w 0x28ac2a3842d12be 0x140c27f88a5064a 0x30c4cd83210696 0x7b454788bb052a)) (q (w 0x57412d81d303c6 0x244042800f1016 0x23d443282310116 0x27e418388f111f2) (w 0x107c087869d13e6 0x59a0e9c0c900da 0x239c4fa8143010a 0x230c2938321069a))) (q (q (w 0x32408789051222 0x203a258c0ff0c9e 0x4244fa8adf1326 0x324036808502ce) (w 0x3fc0a185270c96 0xd340618a9f03a6 0x107c0878ad30642 0x165e00680090462)) (q (w 0x257c4638a71098d 0x140c27f825f085a 0x22e4460817b08ee 0x3fc064810f0b2e) (w 0x9540e984b1033a 0x25cc1b148658a4e 0xc940a582c90e36 0xc843ec81431442))))) (q (q (q (q (w 0x67411f8865117a 0x192c064806d0d3a 0x1f660e984b101fe 0xd340a189f502cd) (w 0x275444f80850642 0x43c07f87d91156 0x1f660e986530192 0x215c4ea808b1559)) (q (w 0x21963298a1690af 0x219445c85271179 0x107c087800f0116 0xc8c42d49738192) (w 0x24445c485b82ee 0x32445e89730a4e 0x107c087886510b6 0xb4a432c85b0192))) (q (q (w 0x2b7c40788ab05ce 0x2140b3810913ea 0x13fc20283ef082e 0x324036841f0a06) (w 0x52c004864b0ca6 0xb4e0e980ff0286 0x2b4419080c3069a 0x216c064841f021e)) (q (w 0x74c11888650962 0x25ce2e185aa90b7 0x10a446383d50c1a 0x15ec2be84770a06) (w 0x149c2a085651172 0x227c45e88c9033a 0x192c32980c910b6 0x1c2436387a70962)))) (q (q (q (w 0x1f6438586c90f32 0x12c60e9823110ca 0x24aa3ecc1e303da 0x8fc22882550c2a) (w 0x1b243c1870b0a7a 0xf3438b871b0d9e 0x137c14684c70592 0x10b4282895f05d6)) (q (w 0x20bc0a588c50852 0x50c2cb850309fe 0x3c409847713ea 0x22c0488085156a) (w 0x248c293819d11d2 0x21dc48a88af125a 0x1a740f187d9120e 0x324036841f021e))) (q (q (w 0x74c327864b0ca6 0x1c2c1758a188b2f 0x2c240ce828d105e 0x22bc496892313ea) (w 0x194c064806d122a 0x10141f7864f0c96 0x140c004841f09fe 0x170c30647d988ee)) (q (w 0x14f42d789711327 0x1b3c36387830f4e 0x14f634e87070e12 0x95412f86151249) (w 0x257c1e6853d047a 0x1b408789111022 0x14f626485050192 0x14f24eac2550c29)))))) (q (q (q (q (q (w 0x52c2cb864f05a6 0x43c1ea85730286 0x10b42638429010a 0x107c27f840507de) (w 0x3fc28180c90012 0x1ef2169c1d308ee 0xb4c45389051442 0x194c064806d0fb2)) (q (w 0x165c0e9864f0c96 0x12c442d88c485a7 0x1a5a169c2d3083e 0x89423184b18932) (w 0x8340c682211362 0x43c004800d05a6 0x8c40e9864b083e 0x2b440c5829a85a7))) (q (q (w 0x5d402c8211041a 0x24447442118ca6 0x118e4838527001e 0x14f6482852711cd) (w 0x3c048875f0f7a 0x193c325806d08c6 0x844432865310ae 0x118e118841f0192)) (q (w 0x14f4584819d1289 0x1b4045828d0ebe 0x14f6327864b0192 0x21dc43982e70f79) (w 0x219429e846310fe 0x165c16988570422 0x324036841f0462 0x74c327864b0ca6)))) (q (q (q (w 0xb4e3ef87668423 0x15cc0b344638e82 0x2ad423b814313ea 0x2144298a631126) (w 0x1afc51e8091012a 0x74c10886bb0a4e 0x74e064841f021e 0xafc108c55b0ca9)) (q (w 0x12b229ec1d3093e 0x67429e86e10a82 0x14a4064849f13f2 0x107c0e98525120e) (w 0x1e5c2bd8562895b 0x1e9c48486c70c2a 0x1fbc2d8825504be 0x12ac28183d50852))) (q (q (w 0x214406806d08ce 0x266c51d81ed0a82 0x3c11884ad114e 0x21a4183808b0122) (w 0x27e420f8525120e 0x74c29480c9093e 0x14f612d823c8957 0x14f22cbc6c70e12)) (q (w 0x7b4042880d00da 0x12b4453899b1476 0x22c048800f0462 0x14944838869060e) (w 0x32424f89f9083e 0x1d5a35dc1d30a52 0xf743a086bf8fbe 0xc5409186e186ea))))) (q (q (q (q (w 0x257c1928843075e 0x18b428086930a3a 0xf542e183f70c52 0x1f142d885ad0c42) (w 0x1c2436387270f4e 0x15040f684ab0d76 0x2814453899b1476 0x2404468810f095a)) (q (w 0x8c420f89071206 0x21a4007852913f2 0xc1c04585250122 0x12ae0e9849f0192) (w 0x50c52b814b15f5 0x1a7456580bf0186 0x8c4481841f021e 0x1924510852913f2))) (q (q (w 0x22c0488869001e 0x229c24f80c9060e 0x149425589050ca2 0xe742bc44ad83a6) (w 0x1a54333895f0af6 0x64c3148325094e 0x2b2425083110596 0x1c6c2568a3b051a)) (q (w 0x1b3c36487330fae 0x43c34e87070e16 0x241c29489f900da 0x242c481841f0a8e) (w 0xc1c43486491442 0x1944453849f0192 0x74c29284ab120a 0x14a44fc806d0a7a)))) (q (q (q (w 0x3241838085101a 0x1c9c0e98525093e 0x26ac0df86ca894f 0x1b3c0c8862f0e2e) (w 0xa54399834b0942 0x2b2c25683210502 0x43c0f181ed1476 0x240c48088d110ce)) (q (w 0x27e4118841f120e 0x288448580ab0a52 0x244434800f0c92 0x127c06483070116) (w 0x12ac4828651114e 0x129a087c1d30a4a 0x214406810f0b2e 0x14a429289f9060e))) (q (q (w 0x32403681d3093e 0x43e31588ee8193 0x74e048809514c5 0x267a183c3e70a05) (w 0x5d4569441f8122 0x96c40a44a18646 0x8c412e84a79132 0x129e49d84a68957)) (q (w 0x522256c5c50d0d 0x17fa2cbc091005e 0x1f743cc469d8b8a 0x1b1e24a83828d77) (w 0x13fa364c0950865 0x76c2d146cb880a 0x1992367c60d0c26 0x24dc2d5470789aa)))))))) (q (q (q (q (q (q (w 0x1c2e10382528e13 0x10da38bc3e7085d 0x2074007471b812a 0x456b87408e4f) (w 0xa2c56c474186ea 0x5fc00747578506 0x1d7e03c814482ff 0x185a3b3c9e502f9)) (q (w 0x125c348479784aa 0x1e9e06081068f33 0x14ea3deca390a6d 0x1e2c3e047c588a2) (w 0x1f661f285008f83 0x1b2c28147dd8a32 0x1a7c4b486648d97 0x14da40ec62b0fdf))) (q (q (w 0x193c2a2485792d6 0x216e11686908a8b 0x2196353834106c5 0x21a63568a0306c5) (w 0x24de2bd86290cc1 0x110c2108a4d0a69 0x25a62e285aa928b 0x11601383c70089)) (q (w 0x14ea4cdc5910c29 0x18524cfc4b9143a 0x279612a89b18af6 0x27ce17a83670cce) (w 0x27d629b83590cc9 0x27e615982bb0639 0x1a124fdcb0b04a5 0x27d6267862b13ea)))) (q (q (q (w 0x16e2501c2f50ccd 0x58c0a345e18bc2 0x1e2250bc085140b 0x11342fd47898f82) (w 0x1e450247c18afe 0x287619283209433 0x14ea510c4430bf5 0x73c0dc4a3b887e)) (q (w 0x1a7c3fb8776947b 0x295e3f8869e8fef 0x20e253cc50f10ad 0x1f9c3f84a8f869a) (w 0x1a043f2c69f0fca 0x1d2e3a583748fcf 0x1e6a3f8c7e30d05 0x15f42b1869f1422))) (q (q (w 0x52c0a1479b9132 0x1fb44b385349423 0x1dde3c587768fdb 0xc5c3c5c6cd0ff1) (w 0x1cfc38f43178d3e 0x1a7c16587f90e3f 0x2aae0ad885692cf 0x2ab6219802d085d)) (q (w 0xeb2559c0851001 0x17fa55bc42f155a 0x25e44b04abf8886 0x26264c4869e92f3) (w 0x12da560c57d0ac5 0xdd23c3c7870ee6 0x214c55a47458e8a 0x1d263a4837490a7))))) (q (q (q (q (w 0x163a55ac21b0bad 0x2b1e2b18569038a 0x1a7a564c15d1565 0x52c4dd47ed8fda) (w 0x118c1ba4acb893e 0x1e2e3c5869e88c7 0x2252568c9791131 0x2b4444a479b8f36)) (q (w 0x1e2e3c5831295a3 0x2b4e333895306c5 0x24f256ac6911139 0x8841054ad7871a) (w 0x16443064adf8632 0x2bb617a886895c7 0xa72578c2e506cd 0x5cc0da429d82ee))) (q (q (w 0x6f60b981bc836b 0x1912320c5590c81 0x156432346458ab2 0x151e0bc85468c8f) (w 0x82a14dc1770535 0x5d4107420b82ea 0x8360ba820c841f 0x190a0ddc1730375)) (q (w 0x5dc14c46438ab2 0x17ae2ab85ea8533 0x17ba2d2c5550b49 0x15542d145ef8aae) (w 0x74e04581d28b47 0x2c1257ec17915fd 0x5e42a24aff82f2 0x2b7e0bb8ade8a8b)))) (q (q (q (w 0x25820fac16d03e9 0x15342c549618d52 0xe661b583988b17 0xf721efc36d07bd) (w 0x5b40fb43dd86da 0x16362a6858c83ef 0x18e22c7c54d0b1d 0x5bc14846398aa2)) (q (w 0x6860b581a08523 0x17522ecc54f0bb1 0xdbc23745d58a9e 0x7ce0b681f288df) (w 0x68a0d2c16b0349 0xdac1cb41a382d6 0xe561b58394872f 0xf622a1c1710a85))) (q (q (w 0x22438543d98d56 0x1ade35b8b0c8e17 0x1c823e2c6af0f89 0x1abc4a2472190fa) (w 0x2b6e0b68ada928b 0x1ef24cfc525133d 0x1a9c52d47bd8d66 0x26060ba898094b7)) (q (w 0x24d3c6ad134d 0x1b0c00046c18d82 0x1ae635c80008d87 0x5f2000c6bd0001) (w 0x1bc40be46bd8dde 0x1bc6379817c8ddf 0x5f2379c6f502f9 0x1d0c1ba417d8dee)))))) (q (q (w 0xdd63a383748deb 0x1a7a200c75d0801 0x1fd434f46f78ff2 0x1b6e39f86da8d3f) (w 0x1e3a374c73f0dd1 0x1f7c3a6473f8fbe 0x1b7e3ef86de8e87 0x1bea375c7df0dd5)) (q (w 0x1f7c37f46fb8fbe 0x1d1e3f087cc8dff 0x1bba35cc7e10d71 0x1f8437a46ef8fc2) (w 0x63ea80008deb 0x1d12378c7d50de1 0x7458faa 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(34,109412682498185),(100,95),(135,1135020363916157006),(138,14351864145614343323654),(150,977373487780929670),(189,837748151007264784),(190,14905419600110310195234),(191,92918531571846),(208,10846928735012546469894),(209,10847144907794660253702),(210,10847144912192706764806),(218,819750800968704134),(219,1035927981531660455),(220,1035923583082487942),(221,1035927981128999046),(222,1035927981531652230),(230,3416427),(233,113809252540462),(238,76171219020309195453202601),(249,10994520702001000833034),(250,10994736874783114616842),(251,10994736881380184383498),(261,837765199746654346),(262,1053937981860438154),(263,1053944578930204810),(264,136353804632167),(312,65977879126102),(328,11289668611578937106450),(332,102266796671155),(333,100067639189650),(334,102266662445202),(342,2974007),(361,3187027),(362,38690238436154699315347488),(386,136351858475160),(387,15772303567),(395,4722789853673566847002),(436,139102986403949),(442,14684058688820129366082),(458,12027664488512367419398),(459,12027736546106405347334),(460,12027736550504451858438),(492,13872496542762679066649),(494,1486230763086635018),(495,1486246156249423882),(512,124523344331401877609070604),(527,113810192146567),(554,1026937277300465809),(561,12507342888122402275394),(567,1522263958689046546),(577,3416435),(592,1053945129088696458),(595,131953073455153),(597,131951059410991),(598,114852675792884724251983932),(600,1139545411738575036),(606,14430060691),(607,2973999),(610,14430036110),(626,1026940026482163865),(628,139102985822317),(661,113813212414094),(670,1360112928807854094),(673,13060772241828668530754),(674,15302680791),(675,15705342179),(697,16980263069),(709,13282160193960348811304),(710,13282196222757367775272),(711,13282196226605859799080),(715,13892903047),(720,68916704763853643288092819),(721,1117020816129196200),(722,1117024664621220008),(724,96722957944719349710782496),(746,13429734148749316948012),(747,2515288693821595292415957181939756),(748,13429788193594314162220),(752,1139539913509281994),(757,1080994218401956012),(758,1135037413930401964),(759,1135039063399170220),(769,139102985822269),(792,8892375592454631850127),(796,13724936103172250435636),(800,138555110105300),(801,138555110105268),(802,136355885252788),(803,138554908508340),(846,111225898334040836727767088),(847,28455207006),(858,8486466158039661658246),(859,8486322025257252348046),(860,14499438098204019736582),(861,3449191),(862,14315123789751604543522),(863,3187019),(864,14831479491530791665670),(865,14979053444120468078598),(866,15089887040847405711394),(867,1026942225639637192),(868,114363102478511),(869,1720525),(870,3547451),(871,74962293209726508034818248),(877,3547409),(879,3186967),(880,247613398177322352499382304778),(883,14430060686),(884,3547417),(885,3186971),(887,14499591230488700059682),(888,14647165183078376472610),(889,14684058671225795575842),(890,14499591248083033849922),(891,28992077918),(892,229255959691314),(893,3186983),(895,3186987),(899,113643749955257344492765209),(900,916185046192899879411166888010),(901,129204361674891),(902,20335034462),(903,2744623),(904,3547439),(907,129206576603334),(909,113813011087535),(911,3547447),(912,614054529363309102598229131288),(914,1139543212648317098),(915,684627416971264024),(916,1139544862318485724),(917,134704537428114),(918,3121467),(926,3547457),(927,3187043),(928,2028448957264014187361744988487686),(929,3187015),(930,14647165200672710262850),(931,3219829),(932,14831632641409805779010),(933,15052993570294320398402),(936,1612347497383510054),(939,16616688732438838669006218255830958086),(943,10738606219),(945,3481935),(946,3514703),(947,2028448957264014187371642338213922),(951,2810177),(953,3449175),(955,3514711),(963,13023824702788267032598),(964,3023201),(965,4722789854223926706202),(970,15200693608278453911569),(971,1085497268139327537),(972,1139540462862541013),(973,4868347809887468241382469941116974),(978,8633913992245169733770),(979,7896156823134823178374),(981,1085481323140268174),(990,29319919527920163138961440),(991,3481963),(992,111225898279994892151955529),(993,129207784038539),(994,106389641527148872540094481),(995,1950091627960090666),(1004,15772385485),(1005,1085497268072218825),(1006,16980467917),(1010,25569525854),(1011,4722929496601989464156),(1014,4722803383716721393744),(1015,4722911482202540408888),(1016,15200693646216236204092),(1017,28186771550),(1019,23019389022),(1038,4722929499349828960312),(1065,968369587530842158),(1067,4722803383716721393696),(1069,1139544860908822701),(1072,3039535),(1074,1441220603993653277),(1076,4464634531777025081376),(1079,125903880405126),(1089,8892357580805304344780),(1179,13873055053439984148568),(1180,13429788191944845393964),(1181,95667176218673),(1182,12322934001327489499206),(1183,196819561537603),(1184,196819561537571),(1185,1026940026280878284),(1186,279803768798023862291616317454),(1187,1117019159009239136),(1188,1884387),(1189,576512433376854048),(1190,1117024659184681049),(1191,932357836364718222),(1192,3449209),(1193,3088705),(1194,38690090862208706440200224),(1195,3481903),(1196,3383599),(1197,3088737),(1198,2596448045819348736853068325781536),(1199,139103523545288),(1200,13872496542763753201752),(1201,27717009502),(1202,11142315338119445266446),(1203,4722789852024635015190),(1204,13356005721448725102666),(1205,23690477662),(1206,4722803383716452892704),(1207,3383611),(1208,8855473062466563088465),(1209,1630433364417462346),(1210,3481959),(1211,1914086473058533414),(1212,38690090862213657397018712),(1213,15200693644017212915768),(1214,2629935),(1215,1139536064144818376),(1216,626472621913321689878810157194),(1217,129207381934287),(1218,8412692695292820635790),(1219,8053850166),(1220,24764219486),(1221,4722875446808451612720),(1222,1058448728514674830),(1223,2515288693821595256373964144181282),(1224,11142297321521979711530),(1225,132506722107501),(1226,11806492730052581908512),(1227,28723642462),(1228,20871905374),(1229,1121528813870252208),(1230,1080949679992578107),(1231,316941969755201819257287737366),(1232,11142315338119512449038),(1233,11806492734450561318944),(1234,911162559004888571988586995760),(1235,1020099166546597750554042433568),(1236,14429905038),(1237,1396182408629731366),(1238,11806492736649853075504),(1239,596757225119620152176533700742),(1240,132505111232617),(1241,1139543212648366288),(1242,1139543212648317130),(1243,3121505),(1244,14429716633),(1245,783714306361049134),(1246,87971198582838),(1247,963866537121988686),(1248,13892968608),(1249,963850593868234838),(1250,7895994673756424421462),(1251,819733752497750062),(1252,9297816617319285096494),(1253,6715272446999947296814),(1254,3514721),(1255,2892097),(1256,316941969976585266139268251680),(1257,3449143),(1258,132506722107441),(1259,3416379),(1260,851266649558089786),(1261,12483305530),(1262,16912490592),(1263,1134987379708313724),(1264,80273610948704),(1265,837749804301860922),(1266,132505110650929),(1267,16710811702),(1268,14765646029),(1269,16980238541),(1270,1445681871819423758),(1271,657604169670852686),(1272,139103523389640),(1273,7626978365443625776623451535310873),(1274,63145956857342954886376628507296628823),(1275,3039591),(1276,134702725243050),(1277,96218677321870),(1278,7822338331537795268742),(1279,3383607),(1280,3383659),(1281,13872528070709319761945),(1282,84122707042446),(1283,1445686270402805782),(1284,16980418780),(1285,3383639),(1286,3088727),(1287,819735405792378934),(1288,1228833),(1289,4722789847626051534862),(1290,1117010367546572857),(1291,113809722359953),(1292,84122707042443),(1293,1117010367546597430),(1294,12550750269),(1295,3416445),(1296,111225898279994892219064399),(1297,136351656443961),(1298,13892968598),(1299,13892845707),(1300,113811266068650),(1301,963869287847886934),(1302,14315123807345938333762),(1303,16980418748),(1304,1135006073687965820),(1305,14765154446),(1306,11745362059),(1307,10738671763),(1308,1589841041232887840),(1309,871548476862227118711013711904),(1310,1035925232752582790),(1311,1058448728581857446),(1312,11745280139),(1313,1414163272303042586),(1314,38687840053155601924227086),(1315,12282232979),(1316,106390194929469984248299552),(1317,3383631),(1318,2892111),(1319,968388282987126926),(1320,9187528005075795230806),(1321,16644964481),(1322,2031745),(1323,27918336094),(1324,138548934582331),(1325,563001633689305117),(1326,1035930179346415677),(1327,1135002774078464046),(1328,13208413754460270542886),(1329,783706608773414958),(1330,927821796849270862),(1331,128649773473888),(1332,842269899086741643),(1333,932347939015483531),(1334,74962293209726508034556072),(1335,136354811551958),(1336,132505715417264),(1337,8855414550312466382990),(1338,3481969),(1339,9150548926544216793134),(1340,38690238350587407785787421),(1341,129206173802669),(1342,131955691233424),(1343,3449203),(1344,1666385743700254775),(1345,139104060407989),(1346,1040445877024571527),(1347,11806492698715896414225),(1348,1654867),(1349,12282232985),(1350,132506721845357),(1351,9334903784442620657692),(1352,968389381894357081),(1353,1163297),(1354,3383667),(1355,8892393606303452627088),(1356,10537345174),(1357,14429692057),(1358,136351858475181),(1359,128656954998922),(1360,1053957773270835338),(1361,14020102025499160313916),(1362,103366643867795),(1363,15385161086953667133500),(1364,833263249520951440),(1365,4722803383716721393689),(1366,114363102478471),(1367,103915594293390),(1368,15200693644016407478328),(1369,932340789974253584),(1370,2515288693821595292415957181939761),(1371,8486466158589753508040),(1372,12550873269),(1373,136349642858551),(1374,1135028616293875868),(1375,111225898279994891749154864),(1376,13208413754460270772294),(1377,1855553419247812640),(1378,1163287),(1379,7302553858654636807934968194465862),(1380,7637735751472508157985),(1381,968369587664306209),(1382,8053899350),(1383,16710942806),(1384,4868347809887468241392365545914414),(1385,38690090808156715087233056),(1386,9003074078440277639214),(1387,100949475365906288218857546),(1388,2028404384168011861222355525255174),(1389,2170465435547780508135207559380998),(1390,13872528070708245995576),(1391,851278747542053002),(1392,1855553419247747104),(1393,1121528814205984976),(1394,936862532081139847),(1395,38687840053155602192662542),(1396,1666400589724663858),(1397,1414163272303042602),(1398,4464634531777024884761),(1399,1630361895893024810),(1400,11806492698166207709209),(1401,1396148323836420118),(1402,38690238179429729010188310),(1403,9150422825756194070571),(1404,819750797813686318),(1405,1441255793197776928),(1406,16711975139),(1407,15302680759),(1408,1720413),(1409,761939),(1411,13208332681418425950255),(1417,1117005962520502327)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2512262,get4 s2512262 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2512262 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bca381c7b90e05 0x1ee41ba46f38f72 0x1b5e3c086d686eb 0x1d4a371c7810dc5) (w 0x1e043b5474d8f02 0x1b063c086c08ea7 0x1b4a3a4c7810e91 0x1cc437246d38e62)) (q (w 0x1c8e39887228dcb 0x3a361c7310d85 0x60c007417382e6 0x5e60bc800e8307) (w 0x3a0b4c169001d 0x5dc007417582ea 0x6060c0800e82ef 0x3a398c85d001d))) (q (q (w 0x21cc007475d90da 0x1e0643d800e8ed7 0x3a3c7c837001d 0x21dc00747b990fe) (w 0x3e3ff800e8f9b 0x642003c0070321 0x340c8400b8016 0x152c1b88542801b)) (q (w 0x150e2a985468323 0x25122a3c6a71359 0xd5c33147d58a4e 0x287c3eb85fd0d06) (w 0x1a7c52b896314ea 0x2c00381768fbf 0x1fd619583628fc3 0x1fe62c185850ecd)))) (q (q (q (w 0x1cca3ffc0090941 0x26242ff483792c6 0x199450684b690bb 0x21ce1f08ab690db) (w 0x17b243bc5e50d9d 0x21ee30686150452 0x22644b487bf0d3d 0x8b42f5487f912e)) (q (w 0xcfc36249458d2a 0x51402a8134935b 0x2c2641b8366960b 0x4e405c82b901a9) (w 0x83206ac143026a 0x9541b2413980b2 0xd9c4a986669617 0x183412a857b161b))) (q (q (w 0x1c5314b0f8c26 0x502588c00b001a 0x7a43b34b1581b6 0x21762e2885c962f) (w 0x13fa58cc05307b9 0x29fc3b04b1b88ce 0x1bc1c88422963b 0x2c7e06d84ba80df)) (q (w 0xd8a436c0e110d9 0x170c3094b21906e 0x296c50f82550d0e 0xeb421a4b2394ae) (w 0x1a52592c05b0006 0x8942f74b278922 0x2cae2dc85c11653 0x21b2596c0e1096d))))) (q (q (q (q (w 0x18a4310486d85d6 0x2cc63a487a0965f 0x1ed2599c6c30f45 0x162a59ac5d50e92) (w 0x140259bc6ef0f3e 0x1fc0a34b3987ce 0x2cf624684fe9677 0x10da59fc3d50a01)) (q (w 0x10c08d4b4187ce 0x168407c8a629687 0x2d1608081468b43 0x2d1e2e985d10ecd) (w 0x21a25a4c0db0285 0x26242fd4b4b865a 0x2d362e285fa9313 0x18ec4a2c9450d21))) (q (q (w 0x2d4631d8690969f 0x107423383d509f5 0x265c3b987650976 0xf9c5954b538fe6) (w 0x2d562ef860e9657 0x2b525abc32d1295 0x1a5a56ac6290c56 0xaec3224b598576)) (q (w 0x2c4215dc6910d2e 0x641cc4b119126 0x1fb622187ec8733 0x19845adc1cb0b15) (w 0x18645afc7ef16bb 0x2d863f989510a82 0x147e28f85210705 0x2b2c29c4b638d2e)))) (q (q (q (w 0x189a5b3c44316cb 0x1b143db4b698a7e 0x1e6624a879896d7 0x1d3c1cc4b6d8576) (w 0x14b437a8421083a 0x56c1b14b6f89b6 0x18040e3866296e3 0x2b2c40f4b738b12)) (q (w 0x2dde0e0817c96eb 0x1a04342821d0ba9 0x17563d985d496f3 0x297a4c9c57b1325) (w 0x56c5ba4b7b82be 0xf141e0860c96eb 0x184c1e5860e96fb 0x10841cc841c96ff))) (q (q (w 0x12e400a84248733 0x16bc44b4b81871e 0x10725c1c5c30bb6 0x1b0a5c2c3fb07ea) (w 0x108c20e804d002a 0x2e2658d84b2970f 0x1dcc446838d14ee 0x5f25c5c5050fe6)) (q (w 0xd9c14f833d05e6 0x95413c8b1106ca 0x16b25c6c8511122 0x9ac10983110c36) (w 0xd1c443836505e6 0x2c443148695064a 0x15ec2ca86610cce 0x1df42898b8d0c2a)))))) (q (q (q (q (q (w 0x1bd43a287490e26 0x17c428288891122 0x22125c6c6771002 0xb0e1618b8f8ca2) (w 0x11fc56e8625096e 0x225c5c68b918c5a 0x1cf444a85e70bb6 0x29fc3b986f70d9a)) (q (w 0x295c0e687f312a2 0x20725c6c4390b86 0x1bd43cf862b16ba 0x14c45c6889d0a0e) (w 0x224421f843b088a 0x29dc446889b1112 0x1fcc4a88b8b0be2 0x2e360718b8e96bb))) (q (q (w 0x12cc25c846d170d 0x1df43bf8745070e 0x22445c8877f8a26 0x1dcc44a88511112) (w 0x1d943f9895114fe 0x273429d81550cee 0x2ccc5b04b91932e 0x2c5425b4b6188da)) (q (w 0x1b40258b61162b 0x10845c08b830b56 0x225c5c8837307ea 0x17c442888890bb6) (w 0x295c0e687f30ee6 0x14ec0a585c30eca 0x1a0a5b0c997139a 0x2274315881d06b2)))) (q (q (q (w 0x226c5ae853b16c2 0x287c5c58a77111a 0x170c4cb89cd14ae 0x2d8620383ee96bb) (w 0x2d7e3f9895116bd 0x52c5c0c06d0281 0x124415d4b8381b6 0x2d7a5c8c4ff0d22)) (q (w 0x108a5afc6f50f3e 0xe1c29d84b91706 0x142c3158b5f087e 0x22244488b91113a) (w 0x29dc44685051136 0x1fcc3b98b8b0be2 0x2d744cb89cd0eca 0x141c5c8889c870f))) (q (q (w 0xe1e2828b5d070e 0x2d6e3308b5b0cc9 0x298a5aec6f50f3e 0x16c03f8b8b8182) (w 0x51427f85010286 0x17fc10c86829727 0x188c150817d0ba6 0x161c3a487910322)) (q (w 0x18ac40e8b730cc2 0x287c3f9895114fe 0x174e34f8a7514ae 0x2dce2fd86790cc1) (w 0x222444885a70ba5 0xd7440e4b9590a2 0x225c5cbc5c50bfe 0x226434f8a75172a))))) (q (q (q (q (w 0x142c2838b730afa 0x1a7c53a87f312a2 0x110c4cb89cd0a76 0xd742ff4b739132) (w 0x1dfc5ccc3ff172b 0x2144444889102aa 0x5543bf4b9b8886 0x1dfe42888891122)) (q (w 0x12dc30e82cb171d 0x1dfc1fa84211706 0x1bdc38f8b9b0fde 0x29d43b287f30ee6) (w 0x265c4e6853b0d3e 0xe1c5b988990886 0x1dfe44d888d14ee 0x144e3a2877d0a25))) (q (q (w 0x12ca3bec77f1129 0xe344b0879b0c32 0x223444d877d0ab6 0x1fcc4a8877314ee) (w 0x18923bec3871132 0x2b443f782c38586 0x1df423f8489096e 0xe1c3f9877314fe)) (q (w 0xe1e44d888d14ee 0x188c31080b708dd 0x17741f285b8816f 0x10fc5ba853a8efb) (w 0x2224448862b16be 0x156c2f88997139a 0x141c28583871136 0x1a0c10d83648eff)))) (q (q (q (w 0x14c4177817d067e 0xf7a568c8511122 0xf7e211841d009a 0x2b4405b855d0a82) (w 0x1d24516875905a6 0x19842c285830e8a 0x2224448881d0c56 0x254453f86f70e7a)) (q (w 0x1d9452b8a1f0fe6 0x2b46283850b132e 0x224421f844316be 0x18ac283850b1112) (w 0x1dfc568889496bf 0x1dfe1c3849f1136 0x22644b08b970ba5 0x18ac5af853b0efe))) (q (q (w 0x2224448850b0a0e 0xe1c24f889b10a2 0x265c4e687f312a2 0x16aa2e9c69f14ea) (w 0x193c44a8541167e 0x2e442e185db112e 0x295c0e683870a0a 0x144a3bfc5d3113a)) (q (w 0x19842c381551732 0x254444488910fde 0x14ec34f8a750fe6 0xe62568c997139a) (w 0x98c0be857d0e9a 0x161c0aa851307ea 0x170c2fd85ff0b12 0x2244568862f15aa))))))) (q (q (q (q (q (q (w 0x1d9428288511112 0x110c29d869f14ea 0x2e521ccc997139a 0x11ec56e82bb0b86) (w 0x2264221853b0732 0x127c282889b0efe 0x27343f98951070e 0x227434f8a75132e)) (q (w 0x2cfc5b743998ba6 0x135c24f88891122 0x194c57c45d38a0a 0x15041ef855d0cc6) (w 0x1d143ac852d0ba6 0x136c26b88891122 0x1d9405b862b0a16 0x1fcc4cb8a7f12a2))) (q (q (w 0x142c3158a2d05a6 0x136c24f88891122 0x193c44a455d89ae 0x2ad23a6c3870ba7) (w 0x15f42fd860107fe 0xaec24884fe8eb3 0x1d6444c85db0e52 0x226c44488910b4e)) (q (w 0x1a523bfc89d0a0a 0x2dc314865d15f6 0x22244488a2d05a6 0xfd42d54ab58a82) (w 0x2ad444d4ad187fe 0x29fc37b873d093e 0x150456888970fe6 0x29d43a6877f112e)))) (q (q (q (w 0x227452b869f039a 0x136c1c385050aba 0xe64296852f09ae 0xd3444343879136) (w 0x18a4361869503e2 0x22244488b5d0e96 0xb0c56e439990a2 0x16bc5c683990c5a)) (q (w 0xe341c78419112a 0x20e423384b3096e 0x176c44b815509fe 0x27d444e8b910b86) (w 0x273429a843f0876 0x29fc4a881cd143e 0x295c4cb88570ee6 0x2264446889b0fe6))) (q (q (w 0x20e2161c3870fda 0x227428e838f82aa 0x254450f89cd13ea 0x1fcc52b899710ae) (w 0xe1c446889b0586 0xe6636287a28587 0xe1c2aecb7510ad 0x26dc29b42c38586)) (q (w 0x273c29b46c38d0a 0x2de23bfc3630e9b 0x2d924dbc7490f6a 0x22442d389b70876) (w 0x207c26b84db1112 0x27d631585f109be 0x172c231c463016d 0x1a044fa88970a82))))) (q (q (q (q (w 0x265c53f8a1f139a 0x193c44a87f314ae 0x136c44488910c56 0x29dc1c384d7099e) (w 0x131a340c89b0586 0x13fc4af8b7d0b42 0x13e415d45a19126 0xf941f685a108e2)) (q (w 0x176c32789490b72 0xf5c2e785aa8b43 0x12c0f949f58d7a 0x10842d585b10b9e) (w 0x1c0c1ba843b07ae 0x188c05b828d0ed2 0x28b2381c8891122 0x11c08a49f593ea))) (q (q (w 0x3e44b38a63051e 0x214444480db01de 0x11c4c0832281df 0xa3c1468115110e) (w 0x119c23886270502 0x6644fa80ef098e 0x158c2b283850722 0x1c0c32c865d0c5e)) (q (w 0x22542a08653110a 0x29fc0e687650c9e 0x1fcc52b89970d76 0x224444985a1112e) (w 0x136c26488511112 0x207c53b84d7099e 0x227444d82c309be 0x2d9c53b40ef8d02)))) (q (q (q (w 0x226c16184df103e 0x22641c38997139a 0xfb428040ef81de 0xc8c1a5820c81f3) (w 0xe1e3c385368587 0xa6a1c8c4390c19 0x1a0619085a18562 0xf344d947038646)) (q (w 0x82419047878792 0x27d606187fe9303 0x2b5627f8ab588f2 0x17ea57cc38d0971) (w 0x21ea57dc43d0ba2 0x140259fc3770b26 0xfbc2804b5f880e 0x13fc23c800916cb))) (q (q (w 0x3be077888e96cf 0xd8a57cc0db15f1 0x1f4a301c7ef0c06 0x27345244b6f8d8a) (w 0x36c5c0842296e7 0xe3434f8b530ec6 0x1fcc3b98b8896a7 0xa45c54b75871a)) (q (w 0x3e427f81450286 0x20e42878b2281f3 0x134440f8b7b02be 0x2274324889516ea) (w 0x143c41c4b7981de 0x273440f853902be 0x22545ba899709a2 0x3bc5bc84390c92)))))) (q (q (q (q (q (w 0x3e607c889d111e 0x17ec2ff81c90b19 0x64423386210cf2 0x1cfc3d08b5309fe) (w 0x20e4516874902be 0x1334287850b103e 0x14ec29c84d10996 0x265c53f8a75139a)) (q (w 0x226422187f30d3e 0x195c444889101f2 0x22742d3888f01de 0x50c2338b1e81f3) (w 0xe343f9877309fe 0x192444a4b1f8296 0x2e2a58fc0ef163e 0x1084036814101e2))) (q (q (w 0x13fc28083d507da 0x2d4e0a5815b103e 0xd8a07ccb1f01f1 0x2d2425d4b1f85be) (w 0x1e840b18ac70c32 0x11143a489b71002 0x133429c881f0876 0x287c4e684d10996)) (q (w 0x265c42b87730d76 0x22541c687f314ae 0x222444885f10c92 0x26de2d380ef0cae) (w 0x22642218b73132d 0x145c1c149b7936e 0x14cc25c4b738a36 0x50c03680db0846)))) (q (q (q (w 0x1a7c3b98763028a 0x192444a838d0fe6 0x14144db814b01de 0x103c59449b7913a) (w 0x512594c5b90b82 0xe342118b7980da 0x223c4db80f896f7 0x1bc438081f481f3)) (q (w 0x26de32580ee8e03 0x22325c1c96b0a71 0x200207cc0f9136e 0x214c40f807902b2) (w 0x22340a189bb028a 0x192407748538296 0xe0c5858b7e936f 0x16e431d832507ca))) (q (q (w 0x224c2ed87290d2e 0xf7c35f8a2c9617 0x13341c683f507bf 0x2e26242844315ae) (w 0x14ec5c4864b1119 0x2c2c44c84430a72 0x1bdc3b189cd0e7a 0x22544a4869f132e)) (q (w 0x169c4448891136e 0x2a3c1054b0b81de 0x16ec1f6822102aa 0x2a3e2ed86970b72) (w 0x2a3c44c844316a5 0x26dc4a4869f0ec6 0x16644d94a8f9616 0x2c2e21c84431132))))) (q (q (q (q (w 0x273458581550a71 0x257c28e8839132e 0x224c07c8a8f0a0a 0x163207cc88f01de) (w 0xeec283850b1662 0x17fc29c853b0392 0x265c53a89cd0bf6 0x19e42d545fb8d3e)) (q (w 0x140405b83d5151f 0x14b45168b7505a6 0x150444488910a0e 0x295c0e687f314fe) (w 0x2e4a585c43b087e 0x297c5914b5382c2 0x2d4c591c839113a 0x10e422288011616))) (q (q (w 0x2a3c3104b0b913a 0x13fc280846707aa 0x110c585889896eb 0x7344e68b750a72) (w 0x1fcc52b899714fe 0x225c4db88950a82 0x3fc4464b0b913a 0xa403c838d14c6)) (q (w 0x1e840a18145158e 0x141c41c874902c2 0x10fc44488910a1e 0x1114400843b0886) (w 0x2234268881e9713 0x1e453180ff01d6 0x2e2e0a181450052 0x215c5c581611645)))) (q (q (q (w 0x227407786571712 0x226421c87f30d76 0x2c8e22288010886 0x26ec27e849301a9) (w 0xe341ea8055160a 0xa42118421012e 0x50c0a28b8b00da 0x2c2c44740d5882e)) (q (w 0x2d4c41c49bb81f2 0x11144008b0b82aa 0x14d406a838e9713 0x7343b189cd16ea) (w 0x295c34f899714fe 0x26dc44a85410fe6 0x52c44e88971712 0x35607c888f1376))) (q (q (w 0x1c221c7c5e50d21 0x13fc280846707aa 0x26ee16f87f48e13 0x295c53f81cd0e11) (w 0x22545c4c5410fe6 0x35407788970c92 0x2c8c29c40d581f2 0x50a591c997139a)) (q (w 0x52c299885315f2 0x52c5bd885295f3 0x1dcc3b18b2315f2 0x22542a087f30d3e) (w 0x214e2828897136e 0x19d44dbc2df06cd 0x183430a868904aa 0x110c26488990b32)))))))) (q (q (q (q (q (q (q (w 0x141429c88570872 0x1cf44cb89cd01de 0x147441c81550dee 0x3e406a885312be) (w 0xe0a06ac88f1126 0x138c1c140ef8b32 0x132c29a40f989ce 0x13b41c144e38a0e)) (q (w 0x102c4a1485389de 0x75c5884943892a 0x2c46196836295f3 0xd92591c47709fd) (w 0x2a3c05b4b7b865a 0x2a3e563838d0832 0x1a5a2f0c3e50bc1 0x1a525c5c5e30696))) (q (q (w 0x7ca5c6c63d068e 0x18820f9c6bd0dfe 0x16fa5c7c7f314fe 0x9dc30b45bf87aa) (w 0x1a4a5c9c5e91723 0x101c27d4b958b86 0x102c1c14b97881e 0x2d362218b4c8817)) (q (w 0x183430a85df15f1 0x2e662f3869295f3 0x2e6e04281610289 0x5125cecb290a01) (w 0x5644008b9f810a 0x14c3704ba18296 0x13b443983828dc3 0x14d440f843909de)))) (q (q (q (w 0x258c42b87831742 0x132406a888b1126 0x10bc1e18ab689db 0x2e8e24689829743) (w 0x223c324864b09d9 0x2e96112820a89db 0x9ae13586ef0e25 0x18e2389c9490b71)) (q (w 0x2e9e3108627054a 0x2ea60a58ac90289 0x2eae24c84911305 0xe0a596c4d11659) (w 0x257c27f4b4f969e 0x257c5a88382975b 0x2ebe2fc836696a3 0x258c3c187330a72))) (q (q (w 0x9c08d4bb185be 0x19d25d9c3ad0062 0x148c1a28af90c8e 0x30c18f868f1656) (w 0x298c280820b0a06 0xddc1bc83c500b2 0x2adc2178433155a 0xf9c2e085b9044a)) (q (w 0x10dc20f83ac8c8f 0x207c49d8ac908b2 0x14d429c84d10296 0x258c53a87830bfe) (w 0x223406a888b0d3e 0x192444c84390c96 0xf9c2dc85c3083f 0x224c57e80d51116))))) (q (q (q (q (w 0x2ed65b9850095f3 0x1e3439e836314be 0x19d416f815d0a72 0x181440083831756) (w 0x2be422d84570bb6 0x16e43238439081a 0x192406a888b07ce 0x13b44498afd0c96)) (q (w 0x2cbc33a4647911e 0x1fcc53f8bb11512 0x128c3e78ba694bf 0x17cc265856306ea) (w 0x158a2f9c5390a6e 0xe141e28ac914be 0x222c55b842f0866 0x1fcc35d889501aa))) (q (q (w 0x20e428e8b5294bf 0x17cc0ae81551002 0x170c2e38b51075e 0xf8443f85ab113a) (w 0x224c44c8a5f07aa 0x35444588891122 0x1aec2a0888d0cae 0x295c0e687f314fe)) (q (w 0x225c44a89630f06 0x19d40aa89b68be7 0x147434482551072 0x2df428089af10f6) (w 0x2ab41bb83790b32 0x26be4498ab7085e 0x5f431982850c45 0x11ec44e85cb0e92)))) (q (q (q (w 0xe0c5a881990716 0x15ec2cc85650ac6 0x16c42e182170c1a 0x26bc1ea83e10b56) (w 0x222444888930be6 0x223406a888b10a2 0x1fcc53f86bb0a82 0x1bdc39e8a57039a)) (q (w 0x20022e5c897112a 0x147422c883902a6 0x2e9c23384fb12be 0x171c44e87490fa2) (w 0x2244449841f0b8a 0x195c06a888b1112 0x14e43f98a7f0a82 0x10e429a84cb099a))) (q (q (w 0x192444a89630f06 0x107e44c864b111a 0x116427dc15d1001 0x16ac44e85c316a2) (w 0x107c1ea83e110fe 0x150406a888b1126 0x10e429c8a57039a 0x192444a89630f06)) (q (w 0x116c27d441f912e 0x172c21c8539083e 0x221432389630f06 0x13b4324864d0c96) (w 0x107e44780d51116 0x12dc259801d072d 0x13b602c8432872f 0x13c22e3c3eb0b82)))))) (q (q (q (q (q (w 0x172e2ed87870f32 0x298a2f9c4951745 0xf9c2e38aad097a 0x191e4ad85368b8f) (w 0xe543a784490de9 0x10e42e3495b8a72 0x258c3c185350b8f 0x224c2a280d51116)) (q (w 0x99c36249af911e 0x171c29c49b784c6 0x222c4b187831596 0x207c449854501aa) (w 0x107c44d89af09be 0x2b2c4ad4545911e 0x1e6c2be8565003e 0x35444488911132))) (q (q (w 0x258c3c18541093e 0x135c26d87f30d76 0x22542ae84df103e 0x6642b245c78c9e) (w 0xb04331479b8b0a 0x16a429c495b8aca 0x256c2bd865f1596 0x1f5c3c187330c46)) (q (w 0x1aec2e384df103e 0x258c3f98a7f0aba 0x221432788950a82 0x26c40045a98ca6) (w 0x10bc21b845b00da 0xf541f983f90426 0x173c01d85ab0b5a 0x1d5437a86ef0da6)))) (q (q (q (w 0xe1400f83950e9e 0x18bc32c85630aca 0x137c2e3879b0b52 0x7342ae84db09ae) (w 0x1fcc52b86d90d76 0x151444b854112c6 0x194c3278885112a 0x21444448891093e)) (q (w 0x226c44780d51116 0x1874165409b883e 0x25ac5d48536872b 0x26c53b80d51116) (w 0x1b1a04dc88f083e 0xf8c4a743f9880a 0x1516203860c883f 0x21ea2aec4531105))) (q (q (w 0x16a61c184570b32 0xf8e1bb83e3156d 0x176c3c387990705 0xddc1be84f08b8f) (w 0x18462e186108b9f 0x21ea32cc3cd09e1 0x1f0437045458a8a 0x21fc0e68a750b5a)) (q (w 0x22442a08a570d3e 0x22642e280d51112 0x133c29d46c7912e 0x1d562bd887a8dc3) (w 0x26c3c3c5051671 0x174a3cdc0d51116 0x142c283879b0d8e 0x174e44e888f0136))))) (q (q (q (q (w 0x14ec33083b916b9 0x13fa428c7830fae 0x133c2fd487b88ea 0x258c3c184510f8a) (w 0x224444c86c70b8a 0x16c22fdc8971112 0x115c52746c783e2 0x11c423b838303a6)) (q (w 0xf8427f88930ba6 0x35444585050a02 0x58458a45d38136 0x265c4008777010a) (w 0x17ee06a888b0bf6 0x1ffc17a8b4b110d 0x5240af81d3103e 0x189406d82810286))) (q (q (w 0x21445058a95096e 0x156c324889b0c56 0x17ec2f888891122 0x13fc23385d3111a) (w 0x222c282850107ce 0x142c287883901aa 0x223c44e809b0a0e 0x7342418b748bf7)) (q (w 0xf9c44b854114ae 0x222c04d85050a02 0x192453b47ff81aa 0x1ffc44a85fb1003) (w 0x174e447889d0ba6 0x17ee1c287f70965 0x1fde1be85e50575 0x26a3ffc43912d9)))) (q (q (q (w 0x1f14559481f9606 0x222c44c89630f06 0x73c0da483981aa 0x164c2bc8615036b) (w 0x74c04884750706 0xf8421a889309fe 0x10d43288839085e 0x222c04d8505111e)) (q (w 0x17ec3cd854301aa 0x1ffc40f864f111a 0x223c3278801111e 0x1e6c5c4889681ab) (w 0x22542e9809b0a0a 0xbbc36240d581aa 0x17ee1be85ea8ba7 0x1ccc29d8baf0ccd))) (q (q (w 0x1fcc4b189cd12a2 0x1e24300479b932e 0x3523c4c4510f8a 0x223c04d85051616) (w 0x26e06a888f09f6 0xc5206ac62b10d1 0x2cf41c143158d9a 0x26e359809a89f7)) (q (w 0x223a3e2c0c308f1 0x19cc306409b8136 0x1e12400c5e50d22 0x51a3c2c537154e) (w 0x2140a3481f81e6 0x214620480669073 0x5ca43fca230cc5 0x7da441c02f0182))))))) (q (q (q (q (q (q (w 0xc82443c6bd0dfe 0xbd4459488b8406 0x224607a8820911f 0x2242449c2050645) (w 0x22464598a1b09be 0x1a1a44ac8370a8d 0x8241914897866e 0x208426888a49133)) (q (w 0x215a44ec0eb01fe 0x18ac459494f89be 0x137c17a877e92b7 0xbbc19d83628eff) (w 0x95c12c86bc92d7 0x293e1fe85d8935f 0x297e19382ed06c5 0x298e12b825902f9))) (q (q (w 0x29de19082b10645 0x2a264b1832b15c1 0x22ac006800b141d 0x2ace2228802954f) (w 0x6d2564c2f30d89 0x2a9a0dac02b048e 0xd341904aa7800e 0x2b8610283209597)) (q (w 0x52257cc60b04a1 0x15bc57c4b0b81d6 0x27ec0dd825295f3 0x2cbe1588694962b) (w 0x9425a5c03304a5 0x25421a4b5384ea 0x140c10283ee96bb 0x13da5bac3230d96)))) (q (q (q (w 0x29c227ac4f506f2 0x22ac55344f784ea 0x2e260a58b9e954f 0x286a5cfc34d026d) (w 0x22ca5d1c6490c9e 0x2e9e26f84d113ce 0x2c3612e857d1619 0x6ea5d4c5770375)) (q (w 0x6ac1264baf83aa 0x2ede11386129763 0x22144e380831565 0x4dc1158066938f) (w 0xe741c14067826a 0x2a54313413593d6 0xe8c04084348457 0x2ace159829a8747))) (q (q (w 0x2ee605f802902ed 0x2eee0c2826f14d9 0x24325dec7110479 0x100c2304bbf92d2) (w 0x2f0e07f81489783 0xd9a5e2c2b106a9 0x2fc0bb4a07940e 0x1404247840a978f)) (q (w 0x2f261e0840b8a06 0x50a5e5c5cd0d05 0x85456c4bcd81fe 0x23c0818148979f) (w 0x2f4e101870297a3 0x2f560ba817304a5 0xb22503c2e5140d 0x7b411d4bd7851a))))) (q (q (q (q (w 0x2f6e081814697b3 0x2f76195815106c9 0x16e25a2c0911689 0x16ba5d2c5c1174a) (w 0x3fc3934bdf897e 0x2f242194be1904e 0x65c56c4bc9886e 0x97c4024be3833e)) (q (w 0x2f9e12e8a0697cb 0x8ea5f4c57b0ac9 0x9745784beb8e22 0x25f64be823a95e3) (w 0x2b661b8854b15b1 0x212a5f6c3d50b61 0x8b42f74bef866e 0x2fce0ec811a97e3))) (q (q (w 0x5225fac25b16f5 0x14742804bf78182 0x40407e89c297f3 0x2ff60f1805e97f7) (w 0x14045ffc48f08f1 0x300e1f48c018a06 0xc7a602c0fd17f6 0x2408342c38586)) (q (w 0x2fdc5ff4c078006 0x14025ffc5030a02 0x246014c098a0a 0x30360ce89049817) (w 0x2eb23d5c39f0f55 0x2c9e1bc8515164e 0xeb2607c1930475 0x10e44d84c1188ae)))) (q (q (q (w 0x2a160488a849363 0xeb2609c5410b59 0x15043114c15878a 0x30662cc860c982f) (w 0x306e2dd84070b81 0x180260ec38d0845 0x30344534c1f888e 0x30862ef85ba981b)) (q (w 0xc82510c6af1441 0x2fc660d85bb17e2 0xcb43e3c7c70ded 0x2c00389e29847) (w 0x23c0a34c259182 0x932614c0f1184f 0x2c003817502e6 0x30b60bb83229857))) (q (q (w 0xc7a612c00d1849 0xa6c18d4c2f8536 0x30ce10181749863 0xc82615c00d1855) (w 0x12643224c3583f2 0x30e634b8c378d26 0x183c30a840d0bd9 0x23c0788148881b)) (q (w 0x22404781829877 0x7ec0478174987b 0x7ee137824d04a2 0x140a323c6470cc9) (w 0xad418e4c3f8186 0x75c0e8824c9883 0x178c61b8b8a9887 0x58c59d4b8b8696)))))) (q (q (q (q (q (w 0x31161a58320986f 0x2eea258c4b10c89 0x178c2dd4bbb8bce 0x23c0a445e383fa) (w 0x7e45578320988f 0x312e4e581449893 0x190a620c2af1881 0x114447544b18962)) (q (w 0x176c3074643888a 0x20c044800e989b 0x30c54f4c4f811e 0x2a865508bc298a3) (w 0x80c5e8817508ee 0x4140a14c53840a 0x315e04b814898ab 0x111440b4c59978e))) (q (q (w 0x18ac40c4c5b91da 0x51402c832098bb 0x318614d832298bf 0x2ee60a28bb9063d) (w 0x318e18d80bf1861 0x2ee2632c5411159 0x1c44014bb998be 0x17ae20785ea98bf)) (q (w 0x2a7a633c2950635 0x31ae0a18c698182 0x1702636c1d104a1 0x150c2bc4c6f840a) (w 0x31ae0048c6a98e3 0x17ae34985eb0d29 0x942639c1b304a1 0x1a5a63ac029005e)))) (q (q (q (w 0x7f46104c7792be 0x31ee1be846098f3 0x14e263ec38d158d 0x1641074c7f8886) (w 0x6146218c8184a2 0x17f2641c1d703a2 0x321e12e8c858afa 0x108c1de80130075)) (q (w 0x4e222809d0a76 0xee2ed8b590e51 0x1a4a1dec5910c1d 0x2e0a5acc63d068e) (w 0x32441b4c898872 0x32362ed86929917 0x2c82647c6050d21 0x18f43484b2182b6))) (q (q (w 0x324e22f83829923 0x262635185c51311 0x8fa64ac1ed0b59 0x13544364c978e1e) (w 0x32661f3843290db 0x2c224eec6b313b9 0x326e0ad86b305ca 0x25de2a089770d3d)) (q (w 0x327645984d51041 0x20a22d2c3cb0b49 0x242a64fc4cf09aa 0x328664f883309a2) (w 0x328e47884df104d 0x27de2b189f70c4d 0x32966508ca311f9 0x329e41284d111bd))))) (q (q (q (q (w 0x20ba654c6531385 0x932655c90709a2 0x942656c25100b2 0x1032657c1db03aa) (w 0x9241914cb18b36 0x32ce07e82970292 0x2f1a534c08914d1 0x32d618f83210406)) (q (w 0x32de28283690bfd 0x32e645884431145 0x47a65dc05700d1 0x18fc1c140d381a6) (w 0xcac0aa89d0823f 0x3ac0788a0e93a3 0x2bf62a98afc997b 0x214257fc55315fd))) (q (q (w 0x4145fd485180ae 0x2ea60198ba897f7 0x328a5d1c6511745 0x3cc65e4c9f993e) (w 0x2dee3538b7a9947 0x1a725c9c45d1725 0x3f444e469d8d46 0x1f8600687e0913b)) (q (w 0x2a8a65ec4571831 0x1a8c2564cbf8d42 0x30de0788c36895b 0x138a5ddc18d1775) (w 0x1a844b544e38a4a 0x2b660b88ad892d7 0x2e2a63fc6af18fd 0x1aa46434b8b8316)))) (q (q (q (w 0x2dc63598b70990f 0x2c9a5a6c6af1699 0x6146584b278702 0x25e635489789963) (w 0x21ca40ec6a11039 0x1abc3f6487386ee 0xb5635382d48fdb 0x1dfa5a3c54f168d)) (q (w 0x5ac5f1477f8d56 0x1fe62a687f897c7 0x1f7a555c6b31555 0x1ab458747df8d42) (w 0x27ce35689f2961f 0x1f02009c5270025 0x1a9427147c18d5e 0x2bee3518afa89c7))) (q (q (w 0x31fa596c5251659 0x1a9c5fa4c7f8a4e 0x2f4e0048bd297eb 0x1fb2578c6b115e1) (w 0x56c3bf47ed8a4e 0x2d5e3538b568eff 0x2f9a611c6a71845 0x1ac45864be78d62)) (q (w 0x1d663548758961b 0xe3422280710845 0x15d44a44cc18a4a 0x30964608c249987) (w 0x2b12662c34105a9 0x8743b34cc780da 0x332e2be88b09993 0x2f22666c5410ac9))))))))) (q (q (q (q (q (q (q (q (w 0x15c45d74ccf87ce 0x7c0d045718066 0x23bc222881899a3 0x1ff4222883e99a7) (w 0x335e112820e99ab 0x13f266cc5b500ba 0x32b466b44fd88ce 0xddc2f64cad849a)) (q (w 0x335e1c685668bdb 0x30463648c110e35 0x336e2aa85570c1d 0x3376477838d1251) (w 0x337e0c386510371 0x1ad22d1c5ed0b45 0xf5428145ed80ba 0x24a42be893499c3))) (q (q (w 0x339607e814899c7 0x339e2dc805d0415 0xe642c64ce98b76 0x33b604887aa99d7) (w 0x33be07e810117a9 0x33c6406844711c1 0x2b9214ec29d05b9 0x306c2f74cf38126)) (q (w 0x31ac61e45ef8b76 0x33d60068bd4987b 0x1c005800d0f71 0xfac35a4cf7923a) (w 0xfa45e443eb8006 0x33ee31588fe99f3 0x93267ec51d0d29 0x257c34a41fd83fa)))) (q (q (q (w 0x1a6209806899ff 0x1a5a209c1a705b9 0x12c45cc4d018bce 0x18ac4904d038bce) (w 0x18ac4ef4921923a 0x1c005800d0f72 0x340bc49219242 0x34162a980070016)) (q (w 0x5ca683c2930fc1 0x18ac4994d09801a 0x14c10a81f29a17 0x1bcc397405382da) (w 0x1cbe64e88a483e7 0xc7a64ec57d0cc5 0xd241904c3f987e 0x1d2a686c3231a0e))) (q (q (w 0xc9418e4d0f936e 0x30e42fd86449a23 0x17ac15b85fb8bd6 0x344e14b83228c8b) (w 0x103268ac2970639 0xa4c2fd45a38b46 0x1a843f28cbe8bf7 0x345e1a3831e8fcb)) (q (w 0x2f8624f810317c1 0x346607e81010e4d 0x1a524f6c9ed06c1 0x1c3e6485b90b6) (w 0x346e48a800d0016 0x3476006800702e9 0x34005800714c9 0x6744514d1f91ca))))) (q (q (q (q (w 0x2f7c4d04d2191ce 0x12fc11f4bdf83da 0x230c2a0819d0b56 0x8ea25fcbdf113e) (w 0x19d2430c62310c2 0x2cc42c74d2390a6 0x325415682c89a4b 0xab61468541033a)) (q (w 0x163c1fb84811661 0x189c31183b50392 0x8ec2b285690b62 0x255c2a081ed055a) (w 0x120c38e87bf12ea 0x67414682c90e32 0x227c0f688ae855b 0x1c763558b828e33))) (q (q (w 0x22f441186ab129d 0x1c4f0494f8192 0x3a598c00b001a 0x34003878f02a6) (w 0x1aac4b64d278016 0x26664cc8bd69a53 0xc015820f049d 0x34b6005800e9a57)) (q (w 0x1daa598c9031661 0x2444005800d000e 0x34c60ce8bd69a5f 0x1c3e11e870f0841) (w 0x34ce2e183d50b5d 0x249a5f5cbeb0ded 0x185269ac8b3033a 0x1a8c34f4d3788b6)))) (q (q (q (w 0x8ec0258bce9a73 0xa40a14bcf847e 0x34f612e83649a77 0x2bc69fc28b059d) (w 0xc4c02781f49a83 0x18f452a41f58622 0x33f44204d4393ba 0x6744914cfd91fe)) (q (w 0x351611f89a1115e 0x2c2244ac6a71129 0x6a41284b0985ce 0x351e38f89aa8353) (w 0x19746a4c21b0d05 0x1d244b5836302fa 0x287c551850b0a5e 0x135c37b8a570e7a))) (q (q (w 0x141c3a44aa389b6 0x353617a8b709a97 0x25e24d6c33b1359 0x11246644d4f8c56) (w 0x50a6a8c6010bfa 0x8b41904bb99772 0x142c283874a9aa7 0x28ee26d8a3a9aab)) (q (w 0x6926a5c50b1a95 0x69611d823d002e 0x68a6abc295063d 0x18b433041a38036) (w 0x2b226a8cd5109ae 0xd944ca8329064e 0x196c3414ac984ba 0x1bec0d24d598bfa)))))) (q (q (q (q (q (w 0x12244b04d5b8d7a 0x135c37d8857034a 0x1bdc3a586bd0e22 0xd940f68ac90652) (w 0x6964ca82f305de 0x28aa6aec4670c41 0x2d1a6afc34b068e 0x78c5f64d6185e6)) (q (w 0x358e041814497db 0x15f45608cd10ac9 0x175e1ff85d699a3 0x93a6b2c7bf0b59) (w 0x78c6074d67811a 0x35ae04987a49ad3 0x2fb61918bed0a01 0x17526b6c3e90865))) (q (q (w 0x359469c45d58de2 0xc5437b46f18b8a 0x9cc1378a2a862b 0x2a362bd8a8c9adf) (w 0x2bcc6b8c0db1449 0x9a460f4d7393fe 0x55c51b8826983f 0x23c044880b1386)) (q (w 0x258a6bac14b0106 0x322c1b14d778192 0x35ee19686a71af3 0x210428784451705) (w 0x28dc064815f11e2 0x23c044880b1386 0x93a6bec8df0106 0x308c5ab81e304aa)))) (q (q (q (w 0x35f66be8d7f8192 0x1a9c6be80951afd 0x35ec1728827051a 0x5126bdc8a51176) (w 0x35ec6bac14b1aea 0x35f60c9824a9af7 0x32447e8ca51a51 0xf0430a4d7f91e2)) (q (w 0x360e2ca8c4c9b03 0x343a644cc890c29 0x2dfc4af4d0f8892 0x361e0158bae9b0b) (w 0x36260f181930499 0x1af231cc4810c71 0x16c4e14d8b8df6 0x2fe451b81451852))) (q (q (w 0x3ac4e24d8d82be 0x23fa4e2c143028a 0x1bda6c6cd7b1b1a 0xb946bc4d8f8192) (w 0x36464528d8d104e 0x36426c9c6b311e1 0x27126c8cd931aea 0x36560af89c59852)) (q (w 0x9546cbcc8b06cd 0x209c1728d931b33 0x111402884209b37 0x2540f188df062e) (w 0x454128824d00da 0x9945eb86bd0326 0x1c7c3b280dd01be 0x1bdc4cb89671936))))) (q (q (q (q (w 0x58406488f11016 0xb9443188f3119e 0x2d244b340dd851a 0x37414682e50192) (w 0x50c05c813681bf 0x51404780891386 0x36344138d9b01ba 0xca41928d93114a)) (q (w 0x35d445d8d91064e 0x37622885fe8173 0x58c4058c8b17b9 0x22ec47886b304aa) (w 0x36364e280b91082 0x22941728c8b06bd 0xcac6c68827029a 0x95445d80b91082))) (q (q (w 0x36462a087089917 0x2a54500864911ee 0x9cc515803b11f2 0x1ac447e88fb04de) (w 0xa43d34a018d5a 0x1e9e0a1814509fe 0x35ec47f8a011915 0x2294172835f0e66)) (q (w 0xcac6c68827029a 0x95445d80b91082 0x1bfc13881f486bf 0xb8423386bd0c4e) (w 0x120c1b184ff05ce 0x994130873d0d9a 0xa344a586f714ae 0x23cc0b180c91016)))) (q (q (q (w 0xcac11888a510c6 0x7d645d80b91082 0x1bfe5eb8d890621 0x1ccc4ff896f051a) (w 0x7d441382e506c6 0x2e4420832b114a 0x1e9a05cc35f1176 0x364c6ba80b9138a)) (q (w 0x7d6146878a8173 0x5121afc8f51b09 0x202c04a87a782c6 0x14e463f845111be) (w 0xd8c413873b139a 0x271647e8a150efe 0x28060f18083049d 0x1b3413483111016))) (q (q (w 0x322e14686f71296 0x209c478815b1b31 0xb945904d759b2a 0xc9c19480de9643) (w 0x209c47880c91642 0x209c1728d751b2a 0x37e45288bb1b2a 0x2ea412981e315d5)) (q (w 0x111446f809516ba 0x229413a82731016 0x141406489d10872 0xd94399896f0172) (w 0x210419588f102aa 0x25be12a88bb01be 0x58c41382e51ae5 0x202c46f8083028a))))))) (q (q (q (q (q (q (w 0x25bc47d84510886 0x27440aa83650e66 0x141445280c911e2 0x37c420832b0172) (w 0x2eba4b7c2551176 0x32b430a8d2b0ade 0xd7c21c85db0bce 0x23ec39d89cd0a72)) (q (w 0x23c40aa89c506c6 0x14146bd88ff0192 0x37c420832b0172 0x271650a896f1176) (w 0x32b46958baf1911 0x19241af85db0bce 0x23fc4528c8b11f6 0xcac05c85051af6))) (q (q (w 0x3244e2896f1176 0x37c42088f102aa 0xccc35e40b99b26 0xcce3548c9c81bf) (w 0x202a1afc25d16ad 0x5540ae88411736 0x233c551881c92df 0x23c4196886311e6)) (q (w 0x32447f88950d4e 0x32447f889504b2 0x2e444688fd142a 0x30dc1d648959176) (w 0x2144138599086a 0x202c1728d3708b6 0x2d5c5fa836304aa 0x1a9c37b873d065a)))) (q (q (q (w 0x271412e88fa938b 0x163a4b7c96f16ae 0x159c21189c5887e 0x350411a80e9003a) (w 0xa345218c23059e 0x26bc36286df0f46 0x96412b82e105ca 0x218c4798b5706c6)) (q (w 0x1d940ce8657065a 0x1b3438f873d132e 0x1a9c3f986bb0dee 0x6745bc823e8dbf) (w 0x274635386f70e22 0x52c4e8835d1a61 0x274635386f70e3e 0x27445ab825d0dbd))) (q (q (w 0x1b7e47b896f11be 0x15942b483b50b1d 0xa2c6a0878a92df 0x2b3a145c6f70e3e) (w 0x225447f86df0ab6 0x229445d80c911e2 0xe0a36fc0b9111a 0x22563098a71081e)) (q (w 0x274617481950591 0x34c23e3c1ed0f8d 0x23ea551c6f70e3e 0x95412e857b189a) (w 0x5400e823f0ace 0x7ac0f2817d0d82 0x1f1c18882cf11f2 0x34c417182e1051a))))) (q (q (q (q (w 0x275c388871f0d76 0x295c37b87f30516 0x32443188f3119e 0x22940ce88f10d66) (w 0x1b7c05c888d1176 0x22944cc88ba8517 0x266647886b30192 0xc44567c23306c1)) (q (w 0x295c37b89d70e7a 0x229445d8999051a 0x1acc06480b9111a 0x15724ccca1511e2) (w 0x18e43134aeb8c76 0x1f4c0c886398c46 0x2c8635e86c50e7e 0xb22644c2e305c2))) (q (q (w 0xc440f28c89159e 0x275c241873d0e3e 0xa343e38a570dee 0x229445d886311e6) (w 0x1b7c33b80b9111a 0x195c47886b30192 0x2a8a145c28b1332 0x2cc23749998d66)) (q (w 0x120c31186270c5a 0x16ba3a9c75314ae 0x1446bf8af1149e 0x3a4360810902b6) (w 0x6440f68317015e 0x1b8c39f87b70ea6 0x66c0be86bd0d8a 0x1cf438f8bd713a2)))) (q (q (q (w 0x295c37b8967039a 0x23cc4678999051a 0x2e444688a510c6 0x1acc06486df0cee) (w 0xa2c193832911e2 0x3a650a88fd1176 0x1b8e312862919f9 0x7ac00a86c10166)) (q (w 0xd5c0be823b047e 0xa345eb82cf05c6 0x1bdc24187110e3e 0x23cc467819d14ae) (w 0x1acc064867710c6 0xc9c194832511e2 0x2f6464440b38656 0xa3419482c906ae))) (q (q (w 0xda628e83688ea7 0x1b8a4ccc0510b5e 0xc5c4cc86c1016a 0x1f4c31c819103da) (w 0x5f435e86c50e7e 0x1c7c3a9819b032a 0x1bdc0e684830e22 0x233c059828d14ae)) (q (w 0x32433b886311e6 0xca419288f10d66 0x195c1958841064e 0x229445d828b01d2) (w 0x2ce36f80b9111a 0x5f40c8862f0c45 0x79411d40b98f22 0xa2e2ed861281d3)))))) (q (q (q (q (q (w 0x26f236fc4951129 0x35341b188270296 0x32415f89630e66 0x22ec19688f10d66) (w 0x1b8e47e88ff0166 0x298a3a9c7c31791 0x57c4de48959a96 0x209c3f2850f1082)) (q (w 0xafc47e86e305ea 0xcb447880c90166 0x28aa371c8bb11fe 0x1dec27049998b36) (w 0x8a42de44e18dea 0x17a40774229843e 0x324a077c6130c2a 0x3be07785e988ba))) (q (q (w 0x28aa3bdc1ed0621 0x2f02551c27904ee 0x19343714acf812a 0xafc4de46e38166) (w 0x1a4a644c0b317b3 0x27ca15bc2b7056a 0x23f44138ca50ffe 0x1acc4b187d70e66)) (q (w 0x31da3ffc0c911e2 0x9140a44c8b96fe 0x324e059820717f6 0x2dfc6578083159d) (w 0x324c1458c4d14da 0x23d42ed87250b72 0x2b3e0598aff0ca2 0x197c46f841912d9)))) (q (q (q (w 0xf544bb85651822 0x32b42d58193035e 0x7342a080b30b86 0x23e43f986bb14ae) (w 0xd4c63b441991ee 0x10645368b7f030e 0xcac544836304aa 0x1ffc3998d951082)) (q (w 0x19445dd8acf12c6 0x2cc45d88f511fa 0x1b8c47886b30192 0x1934059441991f6) (w 0x215a20cc419159f 0x258c4d34c118a0a 0x327607689c29927 0x98c1938d8b19a1))) (q (q (w 0xd9c1b1854104ce 0x258c3f987330d76 0xafc43188f311ee 0x22ec47e86b30166) (w 0x1124179898e995b 0xca41938367190a 0x252c39987bb134e 0x23cc67ec6b312c6)) (q (w 0x34c62d388bb10c6 0x58c4138ca51405 0x1f5c4058083028a 0x15f4698896304d2) (w 0x1acc064865111ee 0x2cc446867711e2 0x11346a84a0391fa 0x3342698c94b134e))))) (q (q (q (q (w 0x98c37786fd0a82 0x2cc15f886311e6 0x1fcc35d82ef05e6 0x34c447886b30192) (w 0xbcc17787bb0fae 0x23dc656857d12c6 0x32443188f3119e 0x194447e88f10d66)) (q (w 0x1b8c0598a0311f2 0x1066567888d0832 0x1c9237ec8371329 0x8c40c5894919ce) (w 0x280e20c86e30bb6 0x340a567c0710841 0x16e402e820b0442 0x8c450189490e4a))) (q (q (w 0x82e37185db0832 0x82a3edc45f0fb5 0x33f2105c0b30ca2 0x218c33b85a704ba) (w 0x23f447b88bb11e6 0x1b8c20c820b11f6 0x14da501c0c911e2 0x18b426b8b8f08fe)) (q (w 0x11343c9874b0322 0x1e0c4d38ac90892 0x280c2ad89630e66 0x169c10588fb04ba) (w 0x22ec43188f3119e 0x106447886b30192 0x2dac2ec420b91fa 0xca419382f31407)))) (q (q (q (w 0x258c399894b06ce 0x11ec1c487449593 0xe0c3d9856311be 0x17642bd845b08ba) (w 0x183c3098b7f1016 0x2b2412a825b04ae 0x32542d885c307ee 0x23cc46785f10a82)) (q (w 0x23f433b886311ea 0x295c0e688f703da 0x22ec06487f30d76 0x692564c8f10d66) (w 0x6964d38449089a 0x1f5c56488fb04ba 0x23cc46789630e66 0x32405982bf10c6))) (q (q (w 0x22ec47e88f10d66 0xfdc2ec4ac991f2 0xd9c1798d5a96d7 0x1ccc3888329064e) (w 0x23cc4b186f71296 0x32405982bf10c6 0x7b447e88f10d66 0x1852656c55b1176)) (q (w 0x26f2668c59308be 0x1ffc05982bf02c6 0x23e4656825b1016 0x9744a547ff9592) (w 0x1ccc3eb81a49593 0x69612e86b312c6 0x23ea656c3d50861 0x82c47c87ff034a)))))))) (q (q (q (q (q (q (q (w 0x218c47988cf11fa 0x32405982bf1176 0x69620c86e311e2 0x18e2105c45d16a1) (w 0x19340d244198fa6 0x15f44c541a58166 0x1b8e5c089a088bb 0x1b8a3ffc7db16c5)) (q (w 0x7342d846e38e22 0x209a4c5c54114ae 0x6940a5815b17b2 0x25ba0d2c8f10166) (w 0x20ea5b1c6c50f46 0x96c4d14b8185ce 0x133c22288ec97b3 0x34da673c5370a72))) (q (q (w 0x8841aa4cfd8b2a 0x942698c31f0646 0x18ac16a4d418126 0xdac1b784ba9aa3) (w 0x8dc128809a9ae7 0x8de12a806d0326 0xd9a639c09318e5 0x35ee1718d7584ca)) (q (w 0x27ea0f9c1f30685 0xd0441f4343811a 0x36261c68b069aff 0xef611682270779) (w 0x205a6c6c09304a5 0x339e6738537099e 0x366e4268cd50dc1 0x143c49a8cd30dc1)))) (q (q (q (w 0x10a370cce71b36 0x110c40a43d187a2 0x252a321c6431012 0x258c3ca4ce784aa) (w 0x166c13c86148f2b 0x9b41274d9b88b6 0x223c410426d83f2 0x2c68e488f9576)) (q (w 0xe0c2f286969a3b 0x6745094d9d8a3e 0x367e221896c9427 0x1334265850d0ecd) (w 0x96c0388ae69b43 0x36961a58d009b47 0x96c40b82e71005 0x18526d3c36506c6))) (q (q (w 0x16d45b04da98b3a 0x97455f4b6180ba 0x36ae1f685bc957f 0x24ca6d6c18b0535) (w 0x26526d7c84b0682 0x1d2a6d8cc7f139e 0x1b126d9c50d0a12 0x325c60e4db58672)) (q (w 0xd446804c97833a 0x15442a686609a03 0x36cc2e983629b6f 0xd8c4ca8dae9b73) (w 0x2c6838d169b5f 0x36f64d68d549b77 0x34b6003800d1a59 0x90257bcaf71259))))) (q (q (q (q (w 0x974584470d8e1a 0x9e467e4dbf8d5a 0x3706154868299fb 0x2172564c6b11591) (w 0x55452d4dc38886 0x5540ae87fc9b8b 0x372607881829b8f 0x199a66bc19d19ad)) (q (w 0x372e35982e7099e 0x2cea6e6c38d0ad1 0x5744a54dcf81e2 0x2e044264dd18d66) (w 0x2c4e58988a29703 0x374e55382e719ed 0x1e026eac2e10d89 0x30926ebc4a71432))) (q (q (w 0x2a226ecc351069e 0x343c04a8982aa 0x20fa6edc00b000e 0x1acc5444ddd82aa) (w 0x245c46c87669513 0x11a43a04ddf90f2 0x378610f8d1c8e83 0x24b26f1c19d1999)) (q (w 0x24aa6f2c8c903da 0x231a6f3c8c703da 0x56c4184be597ca 0x376e48c8dda9bd3) (w 0x23b26f5c38d1249 0x23226f6c82509be 0x137c3fd4def89be 0x14e46f68445102e)))) (q (q (q (w 0x170c61c4df18a6e 0x34b64078d2c9be7 0x37d641a84df1269 0x21326f7cdef1045) (w 0x143c4254df78a1e 0x134447f4df99266 0x37dc49a4dfb906a 0x37b4221894c9bef)) (q (w 0x20b26fec5370a72 0x176c6744dff89a2 0xc7c59387c499d3 0x24ca3e2c51d09fe) (w 0x13643a54e01903a 0x24c2701c449089a 0x25844884e059c02 0x376c67b8d071242))) (q (q (w 0x31744b04e078526 0x317640b8971102a 0x342600580071a11 0x15f4558c9631561) (w 0x24ac6858c169c13 0x3836228869c9c17 0x1f9a3c4c25f0f11 0x2af42814e0f8b8a)) (q (w 0xf945ce4abd8a02 0x205c06e8930973b 0x334c2878cd481bb 0x20c426888fa99ab) (w 0x10e421a86429c23 0x32ae65588f89c27 0x385641184d11175 0x385e40d84d11081)))))) (q (q (q (q (q (w 0x23b270cc1011675 0x52270dc81700e2 0x8bc0344e1d8116 0x8be07a8be080d3) (w 0x37625f0c0f31a31 0x14a460e4d19869a 0x30763588c1e8a53 0xc7a60fc1610ebd)) (q (w 0x1ac44ca4dd9817e 0x149e2938a3a932b 0x29b251dc6a91909 0x15346754a6d99b6) (w 0x33ae0c58d02990b 0x175259ac54f1669 0x153c2eb45d58a9e 0x280e2a78a028baf))) (q (q (w 0x1d5a4aec6ab12b9 0x634077475782de 0x340e3598db081df 0x1b823e2c34d0f89) (w 0x1aac29345258a4a 0x1b863588abe8a4f 0x2c2255fc6ad17b1 0x1a8c42e4b098d5a)) (q (w 0x1b7e66d86de90bb 0x2e72077c27701dd 0x111421042778efa 0x2f662228528973b) (w 0x5d263dc37918f5 0x25826d8c10101fa 0x387e47588e7021e 0x382e4988e0b1249)))) (q (q (q (w 0x2d9262ec45118b9 0x2a7c23c848f06fa 0x23ec685870696cb 0x3472383c8311262) (w 0x18b43b34225844a 0x1a543fb811e8ecf 0xb72710c18f12be 0x17144834e238326)) (q (w 0x389e3b185289c4b 0x7b46f3825f1025 0x38a660f89e084bf 0xb72168c2d10639) (w 0x338a66fc2b119be 0x14a2715cab1103a 0x35cc4674447888e 0x38b614b81769ae7))) (q (q (w 0x22f2715ce2b1c01 0x29b245dc8bb099e 0x133c47f45a38b46 0x2244d44a6d921a) (w 0x2e565ca8a3a9c5f 0x932718c1e30621 0x133c5984c819902 0x2422719ca2b19ee)) (q (w 0x38d649888fb099e 0x37245dc8bb1191 0x24c449a892d0b8a 0x254462e896c81bb) (w 0x353c4614c5d8fe6 0x14a271bc8cb118e 0xbd45864e398886 0x38f61928ac89c77))))) (q (q (q (q (w 0x291a71fc25d0475 0xfa42804e418296 0x20d46a7882c9c87 0x391671582f51062) (w 0x14ec3c6873d1329 0x39166528e449c8f 0xa5c07e8cb305b9 0x39260ae8c4e9967)) (q (w 0x291a725c15b1045 0x194c7224e4d82c2 0x31560b08c549c8b 0x393e6598a410f01) (w 0x52c0798e49028d 0x277a729ccb31ca3 0x10ca6a7c76b1a9e 0x387c190807d00ba))) (q (q (w 0x367c3eb8439064a 0x258c6948ac918ba 0x395e0b18a369cab 0xc9416e8d691a29) (w 0x38ac564871105be 0xa5c04d825d0dee 0x391472a8d4f01da 0x52c54546f78136)) (q (w 0x1bde72286f71a2b 0x352c4d68a631295 0x34546b4c8571aaa 0x1f5c72ac6610b06) (w 0x38044b182f305de 0x245c49989251a16 0x26c37b887911b2 0x34444a546f79c8a)))) (q (q (q (w 0xd0c13682551c0e 0x1f5c03d8e1f14d6 0x80c4b18c5d1b3e 0x34bc067811a8687) (w 0xeb453083c3078e 0x69c1368435070a 0x387c16e80870326 0x1f5c35d82df0872)) (q (w 0x38ac6948c5d1b3e 0x3b414b89630fe6 0x1bdc1a18d4f0ca6 0x28dc72840cf9c8a) (w 0x33c1a1c14b04db 0x2e3a067c6f71c8a 0xeb62a085051636 0xf1e492892b10ae))) (q (q (w 0x394a530c20517e1 0x29841e38e0105be 0x391437b80cf1a16 0x358464340cf9292) (w 0x233c47b899512d6 0x133c3298a6d10c6 0x1eec39984db09ae 0x1d2a1e3c09b12c6)) (q (w 0x1f9443888d5135a 0x15f467185890ba2 0x97430085ff0a9a 0x135c1e3852f0a66) (w 0x258c3dd809b09b6 0x14be3298e34878f 0x198a1e3c0cf078e 0x25ac2be87df1ac2))))))) (q (q (q (q (q (q (w 0x218c46788f719f6 0x1ccc3eb865314da 0x136c26b84cf12c6 0x33c1e3852f0686) (w 0x18b43a440cf9c8a 0x1134194817d12f2 0x220446e89290892 0x34541af8d291592)) (q (w 0x24946858e54878f 0xf1c43c88d91266 0x38ac6db82f305de 0x1f5c04d8e451c6e) (w 0x6921e3c0cf12c6 0xf1c2e8c4cf0ca6 0x20c50243c7819e 0x18ac2fb86828def))) (q (q (w 0x1f7e494832d16ae 0x5f44db83291295 0x25e424487490e96 0x1f7c2be893f1282) (w 0xbbc224844d1b6e 0x1f5c3f186bb05e6 0x1fcc7158d2910ae 0xf1c71b834312c6)) (q (w 0x252a1a1ce45019e 0x1a0c3fc821b1a2a 0xbbc28585070cc2 0x38ac3f287d70fc6) (w 0x249446c887912c6 0xd0c499832d1a16 0x174472280cf1c6e 0x307c3c040cf819e)))) (q (q (q (w 0xf1e58d84b68687 0x1f7e190834b1b75 0x52246ec08302cd 0x7fc6dd4a0580f2) (w 0xbd43fd47df8fbe 0x1e262be8b0d0f12 0x20b44b882f51c8d 0x170c34c47898f12)) (q (w 0x18a42828325190e 0x25e442b894b0f76 0x1bf234cc25d12c6 0x26c34c882d05ea) (w 0x2b2c0b346fd819e 0x5240a1807900b2 0x1bf43298ca498bb 0x34461a68bb88dfb))) (q (q (w 0x52c0aa815b1036 0x17ea37ec0cf0dfa 0xc8418f820903fe 0x26c71e80cf03ff) (w 0x25842748c868bf7 0xc7c14b817489d3 0xf9c47349618642 0x14ec3b5844313ea)) (q (w 0x273427f850109d2 0x1cec282895114ea 0xd943de87370e72 0x33c2fd8961064a) (w 0x3272274c09b04ba 0x2564607473981f6 0xd9417d873305ba 0xc941a581e31a3a))))) (q (q (q (q (w 0x25841918d1711ea 0x1ce465482970ca6 0x26c12e80cf0bf6 0x13a627484cf0dfa) (w 0x13a40a58a8b0df9 0xc943998b7089d3 0x300402e832112c6 0x317408282f50012)) (q (w 0x17ee27480cf1062 0x20540ff83251ba1 0x13a40048a191bae 0x7fe2fd80f3019e) (w 0x18a428085b50d21 0xbd43bf88690a0a 0x1b42558a448bf7 0xd9237ec1491cae))) (q (q (w 0x64c37e477f92fa 0x20c417d80ed05ba 0xc941a58d1d0bf6 0xb0c1918d171c6a) (w 0x1e0414b865312c2 0x2464067809b03fe 0x2a2c6f440ed89d2 0x3b627480ed0296)) (q (w 0x307c34c8a5d1591 0x33c0828ca50f12 0xe1a0ffc0ed0136 0x140c28084670a0a) (w 0x13a62678698870f 0xfa42748d9f11cd 0x3ec0d284cf070e 0x26c06780db03fe)))) (q (q (q (w 0x24ec64941ff81da 0x52403c808b0c86 0xbbc2a78cc889d3 0x112449f894105e6) (w 0x269c35d8995190e 0x1fcc56487330f76 0x17ee2be825d12c6 0x141428e8a5d0f79)) (q (w 0x7fe0ff84e88d33 0x56c545875f0ff5 0x7fe0ff814b02ba 0x17ec26b862d12f1) (w 0x13a612e845d089a 0x26a2fdc3e71749 0x59441644e989d2 0x25c44ca813705ea))) (q (q (w 0x34a4399832514ba 0x13fc05e89631592 0x1dac2e8825d0d32 0x7fc07680cf09d2) (w 0x2a2c39344e98136 0x52c0ad8a470c5b 0x212a0ffc1ff09d2 0x3cc6eb815f1512)) (q (w 0xafc267894d137a 0x1a6625b81a489d3 0x119c0a489a901b6 0x141428084ff00b6) (w 0x2446384e910ae 0x7fc07689970eee 0x20c417a8a8689d3 0x291c726815f102a)))))) (q (w 0x1e260b188308dfb 0xcac5448d4d0956 0x1ccc52386fd1096 0x13a43c088c712c6) (w 0x3b60ff80ed0136 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,32156760615999101144776266769758340247714883837966),(29,1139543212648267957),(34,109412682498185),(41,247610677466957843638193053736),(51,66498447071048940081250442),(52,130302598029450),(55,100949106390483070995275783),(77,11677712430),(89,117660227911766),(91,13652112894997371207764),(92,67133518578305132504567109716080394274),(100,95),(103,41875712499087294454457318150903701598),(105,65288783476248604570755208),(106,4612231002364838346784),(110,61149599587417054042972268799877455920),(111,960671695881713977011655163933),(116,11142099159290017587238),(118,337599989490851850719334828648005878136864),(119,1121528812594897041),(124,1121521666105204940),(135,1135020363916157006),(138,14351864145614343323654),(143,9335156008563756302517),(150,977373487780929670),(154,9335092958169510043847),(156,1053937981860438159),(180,80273610948643),(185,91819019944070),(186,94018043199622),(187,98416089710726),(188,124804368777350),(189,837748151007264784),(190,14905419600110310195234),(191,92918531571846),(192,95117554827398),(193,99515601338502),(200,194620672491619),(208,10846928735012546469894),(209,10847144907794660253719),(210,14362820694),(212,792729753027199111),(218,100067437764751),(219,1035927981531660455),(220,1035923583082487942),(221,1035927981128999046),(222,1035927981531652230),(230,3416427),(233,113809252540462),(238,76171219020309195453202601),(249,2515266397298923014271456770277404),(250,4722789854223926747162),(251,10994736881380184383498),(253,1085463729074913426),(254,1058442681200779430),(255,337599989490851850719334828648006951903326),(261,626472924403067048163498590353),(262,1053937981860438154),(263,1053944578930204810),(264,136353804632167),(274,1067478468093370536),(276,129206173704365),(277,227055728476210),(279,118207634554904),(283,51680335159311),(303,594281947880267333963476230187),(309,2271877479334687806636249575604240),(310,6752296548883684401185),(312,65977879126102),(315,138554237534413),(325,1139543212648169648),(328,11289668611578937106450),(332,102266796671155),(333,100067639189650),(334,56221839838157080735432850),(342,19940691831599649017217128282678812719),(347,139104060121269),(349,1139547061006074068),(353,9335106446426121814154),(360,846779546699489450),(361,3187027),(362,4612208486565724749856),(386,136351858475160),(387,15772303567),(394,4722789854223926640666),(395,4722789853673566847002),(409,13872496542763753201720),(417,8855144300796162654320),(431,4612194976866287083552),(436,139100838666349),(442,14794739153262386675778),(451,500166465076613036241812979734),(455,1139544862318362829),(456,132506990739537),(458,11437508292489815449622),(459,6937391252185562137352696987500616),(460,13318999609771288756258),(465,968388282986668167),(470,4722888959257205260381),(478,1121528813870096557),(483,12618563790018307612694),(488,1049431081818857606),(492,13872496542762679066649),(494,1486230763086635018),(495,454634856505791655805331191643960242651202),(497,8671005660219488985293),(501,8671005660219421343883),(508,1026942225639629000),(512,124523344331401877609070604),(517,125358352974024),(518,9298244509318241452204),(521,6789226075725204103318),(524,123324084749819051956928562),(527,1058459725644046478),(547,100949475365900790123339790),(554,1026937277300465809),(558,38690090848697360352673840),(561,7504778785666993704644188555509826),(567,1522263958689046546),(577,3416435),(592,1053945129088696458),(595,131953073455153),(597,131951059410991),(598,14020088508102268911676),(600,1117027413601517748),(606,14430060691),(607,4665414777544608130081524262756366),(610,14430036110),(624,2434136767347830231678982132613144),(625,12987070831177098764368),(626,1026940026482163865),(630,936862535503929483),(634,136354006220952),(635,1085486820698218641),(637,1026941675883823304),(638,14765604947),(649,307039356319737415769300418588),(655,1139536064882999453),(658,58491143595836943550005854831098126368),(659,12987052816778052313120),(660,12322888959833724805134),(661,113813212414094),(663,1117024661265055833),(670,1360112928807854094),(673,1917155),(674,9298244509318241714379),(675,1441220604195176496),(686,1085492868750647503),(696,128106460790951),(697,16980263069),(709,13282160193960348811304),(710,13282196222757367775272),(711,13282196226605859799080),(715,13892903047),(720,103916064104594),(721,623996742093032377854448730280),(722,1117024664621293736),(724,623997044324487280414646984908),(735,1062978719843696715),(739,9335137998015148269772),(741,9335169526511544508630),(743,136354006221005),(744,837770144125821017),(745,123617129618052972596756514),(746,277331515939561726010775109666),(747,307042076882487431396084695084),(748,13429788193594314162220),(752,139103993348301),(753,1139539913509036205),(756,1085492868750647441),(757,9335151511563211866284),(758,69521130766643865874161798),(759,9298240006267967209642),(761,129207180632271),(765,8670987641971212140682),(769,6490997537324055928356931486810144),(776,1085495067505197165),(790,6752228987191686119448),(792,8892375592454631850127),(796,112443752373287389384572978),(800,138555110105300),(801,1080977169931051089),(802,76473708756678421285118124),(803,2596448045819348736855267885908000),(812,1117020815256895700),(832,842273197890289810),(844,103371053621235555769139222),(846,13577366650333239574576),(847,28455207006),(858,8486466158039661658246),(859,8486322025257252348046),(860,14499438098204019736582),(861,3449191),(862,14315123789751604543522),(863,3187019),(864,14942159955973048975366),(865,2596457949339663019897467078934560),(866,15089887040847405711394),(867,13355924648406880313355),(868,114363102478511),(869,1720525),(870,3547451),(871,74962293209726508034818248),(873,3350793),(875,3318031),(877,3547409),(879,1085489020795486384),(880,13577312604388260962351),(881,130872123606985967155937327),(882,3350807),(883,14430060686),(884,3547417),(885,3186971),(887,14499591230488700059682),(888,4612194984015730294826),(889,14794739135668052885538),(890,14499591248083033849922),(891,96217536315537),(892,229255959691314),(893,3186983),(895,6369444191570174142607773384761394),(896,2150183021712667094620374800023562),(897,102816552403090),(899,7626810007715084128178996790558776),(900,13652221056713162055778),(901,129204361674891),(902,4722789847075960176654),(903,232756908816962640674497576974),(904,3547439),(905,129758144544970),(907,129206576603334),(908,8633913996085943459883),(909,113813011087535),(910,4464548966684787605536),(911,3547447),(912,614054529363309102598229131288),(913,3350841),(914,1139543212648317098),(915,684627416971264024),(916,1139544862318485724),(917,134704537428114),(918,3121467),(919,9150548930945954291766),(920,80273610948675),(924,6752197464743073595478),(926,3547457),(927,3187043),(928,16617114722467984875198678134427828230),(929,3187015),(930,14647165200672710262850),(931,3219829),(932,14942313105852063088706),(933,15052993570294320398402),(934,97021019827457707991564320),(936,1612347497383510054),(937,8670996659617236861067),(938,9298244509316631068777),(939,2028404386284037923462673126735878),(940,4103505916690493054526937070523963172245274690),(942,80273610948709),(943,10738606219),(945,3481935),(946,3514703),(947,20106946725781459927386829329122263074),(949,1035908187906162790),(951,2810177),(953,3449175),(955,3514711),(957,11585037196439035723823),(958,132506923581645),(959,38687840053155602192711712),(960,1080944184179867760),(962,2596457950850820294415753547317280),(963,15772278877),(964,1080952430986657816),(965,4722789854223926706202),(967,702641815480746012),(970,4722789852024097996817),(971,1085497268139327537),(972,139104060383445),(973,316949224232501754411876810784),(978,8633913992245169733770),(979,10268844174),(981,1085481323139809415),(988,1116972981198831736),(990,29319919527920163138961440),(991,3481963),(992,13577312604388663763017),(993,129207784038539),(994,139102583742621),(995,38689574254271261716135983),(998,1053922586415644778),(1002,34155733486843123370377230),(1004,15772385485),(1005,1085497268072161425),(1006,16980467917),(1007,9335079424828693086347),(1008,1026919683100868776),(1010,563016480183779388),(1011,4722929496601989464156),(1014,508960090381549647),(1015,4722911482202540408888),(1016,15200693646216236204092),(1017,28186771550),(1018,11806492700365767835677),(1019,1139547061341618381),(1020,2454431560583041301546289728946210),(1023,626470506366937860168507170961),(1024,76473745654662473696542925),(1038,563016480183746616),(1039,100616052613262),(1051,21542994014),(1052,113810192122001),(1064,111611974123661),(1065,1121521666105114777),(1067,4722803383716721393696),(1069,139104597278893),(1070,4612194984015461744688),(1072,35062464555869065940647974),(1074,1441220603993653277),(1078,316949224343168704206558650393),(1079,125903880405126),(1081,1035945575999725773),(1083,626472622171585122908373622984),(1085,14765695123),(1087,931005869658613443843792371808),(1089,116009685147786),(1091,2150183023526277184971203076702218),(1093,103366643802251),(1095,136351656902713),(1096,9150404798711757217846),(1097,129205167079599),(1098,20771215915288153484462606280923930658),(1099,114852675792881974466011165),(1100,129205167079563),(1102,680124364347875382),(1117,1117010367815032890),(1134,788218455946100879),(1168,9298276004824792498293),(1179,13873055053439984148568),(1180,13429788191944845393964),(1182,12322934001327489499206),(1183,196819561537603),(1184,196819561537571),(1185,125359158403281),(1186,9335151511563212128460),(1187,1117019159009239136),(1188,1884387),(1189,576512433376854048),(1190,1117024659184681049),(1191,6862873409089941487648),(1192,3449209),(1193,3088705),(1194,38690090862208706440200224),(1195,3481903),(1197,1116992771535577142),(1198,299616551934922587820161171488),(1199,139103523545288),(1200,846779546564903046),(1201,27717009502),(1202,11142315338119445266446),(1203,4722789852024635015190),(1204,13356005721448725102666),(1205,1441220608355901472),(1206,4722803383716452892704),(1207,891425031574052344718489354278),(1208,8855473062466563088465),(1209,1630433364417462346),(1210,3481959),(1211,4722848424660931493926),(1212,4464634545523806421080),(1213,15200693644017212915768),(1215,1139536064144818376),(1216,129205234262155),(1217,129207381934287),(1218,8412692695292820635790),(1219,8053850166),(1220,4612194984016132948048),(1221,4722848424660931526698),(1222,1058448728514674830),(1223,2515288693821595256373964144181282),(1224,11142297321521979711530),(1225,132505110683753),(1226,1441214006924009504),(1227,28723642462),(1228,75264524651110567131840598),(1229,1121528813870252208),(1230,1080949679992578107),(1231,316941969755201819257287737366),(1232,11142315338119512449038),(1233,11806492734450561318944),(1234,911162559004888571988586995760),(1235,1020099166546597750554042433568),(1236,14429905038),(1237,1396182408629731366),(1238,15089999657227509891106),(1239,14315123789751940145186),(1240,132502963167313),(1241,1139543212648366288),(1242,1139543212648317130),(1243,15089945614031377539106),(1244,14429716633),(1245,11806749443477880438813),(1247,963866537121988686),(1248,13892968608),(1249,963850593868234838),(1250,891353100192605840606174502952),(1251,6715258910908740976686),(1252,9297816617319285096494),(1253,6715272446999947296814),(1254,3514721),(1255,2892097),(1256,11437526291494759424041),(1257,3449143),(1258,132506722107441),(1259,3416379),(1260,851266649558089786),(1261,12483305530),(1262,2064513),(1263,1134987379708313724),(1264,80273610948704),(1265,837749804301860922),(1266,132505110650929),(1267,16710811702),(1268,14765646029),(1269,16980238541),(1270,38687840089184949303033870),(1271,657604169670852686),(1272,139103523389640),(1273,931027632500442595834974175257),(1274,1053958323832209555),(1275,3837386691974779158578),(1276,134702725243050),(1277,96218677321870),(1278,7822338331537795268742),(1279,3383607),(1280,96768768483371),(1281,307042983687456028022492430370),(1282,10067517579),(1283,38687655585709916623675414),(1284,16980418780),(1285,3383639),(1286,3088727),(1287,819735405792378934),(1288,1228833),(1289,38689426680315922522431502),(1290,1117010367546572857),(1291,113809722359953),(1292,84122707042443),(1293,1117010367546597430),(1294,12550750269),(1295,3416445),(1296,13577312604388730871887),(1297,136351656443961),(1298,13892968598),(1299,13892845707),(1300,113811266068650),(1301,963869287847886934),(1302,14315123807345938333762),(1303,16980418748),(1304,1135006073687965820),(1305,14765154446),(1306,11745362059),(1307,10738671763),(1308,1589841041232887840),(1309,13577348635934797389872),(1310,1035925232752582790),(1311,1058448728581857446),(1312,11745280139),(1313,1414163272303042586),(1314,38687840053155601924227086),(1315,12282232979),(1316,106390194929469984248299552),(1317,3383631),(1318,2892111),(1319,13429788193594314203180),(1320,9187528005075795230806),(1321,16644964481),(1322,2031745),(1323,27918336094),(1324,138548934582331),(1325,563001633689305117),(1326,1035930179346415677),(1327,11806492700365566509081),(1328,9298240006267967332527),(1329,14905419600110645796898),(1330,927821796849270862),(1331,128649773473888),(1332,102816149790859),(1333,932347939015483531),(1334,1135024762164027481),(1335,136354811551958),(1336,132505715417264),(1337,8855414550312466382990),(1338,3481969),(1339,12550840490),(1340,38690238350587407785787421),(1341,129206173802669),(1342,131955691233424),(1343,3449203),(1344,1666385743700254775),(1345,139104060407989),(1346,127007553347719),(1347,11806492698715896414225),(1348,436900844861259805),(1349,12282232985),(1350,132502963200105),(1351,152227352245898735853438927594419108287899711962807457989662466120),(1352,968389381894357081),(1353,1163297),(1354,3383667),(1355,8892393606303452627088),(1356,10537345174),(1357,14429692057),(1358,136351858475181),(1359,128656954998922),(1360,8634044615876420984970),(1361,8892294512816187121750),(1362,103366643867795),(1363,819754099772031030),(1364,833263249520951440),(1365,436900847076179993),(1366,114363102478471),(1367,103915594293390),(1368,4722911475605470642232),(1369,134702389682322),(1370,8634040113378721489070),(1371,8486466158589753508040),(1372,12550873269),(1373,136349642858551),(1374,138552156962972),(1375,11806461172968749006865),(1376,13208413754460270772294),(1377,1855553419247812640),(1378,1163287),(1379,7302553858654636807934968194465862),(1380,508958438966288416),(1381,139100771664029),(1382,8053899350),(1383,100948774286038799349047313),(1384,1630361895557636173),(1385,38690090808156715087233056),(1386,8634067136076064448686),(1387,100949475365906288218857546),(1388,29922832695026112912244742),(1389,2170465435547780508135207559380998),(1390,13872528070708245995576),(1391,851278747542053002),(1392,129205234262191),(1393,1121528814205984976),(1394,936862532081139847),(1395,38687840053155602192662542),(1396,1666400589724663858),(1397,76473745672688417816322255),(1398,4464634531777024884761),(1399,1630361895893024810),(1400,11806425144171730042905),(1401,1396148323836420118),(1402,38690238179429729010188310),(1403,9150639005139001606187),(1404,8892380109248801398926),(1405,13577366650333038239821),(1406,2040035),(1407,1859767),(1408,1720413),(1409,761939),(1410,990879889489035403),(1411,13208332681418425950255),(1412,544987235649716256),(1413,10268860558),(1414,36574175471422334782791712),(1415,72846488431799447536992288),(1416,11806492736649853075488),(1417,1117005969499996217),(1418,8486322025257252274310),(1419,145657470096019569166547312004427082432546),(1420,1486230763086635051),(1421,1802323),(1422,3039567),(1423,1441253594174554144),(1424,503638508511075218679651362702857299361826),(1425,14765711507),(1426,69521130771167260804972683),(1427,16980287676),(1428,9298240006267967611082),(1429,9298240006267967496396),(1430,12618009843415447429145),(1431,1139544860908757171),(1432,98967590600800),(1433,13318846477486608433158),(1434,277331515939597768003812868140),(1435,2271889873848535090615370251567138),(1436,15772385487),(1437,87970997739655),(1438,14765727957),(1439,9298244509318174605513),(1440,129206509420686),(1441,4381495706021261461097490666356870),(1442,113811735707783),(1443,2535581007851665260734022372622370),(1444,1310743),(1445,896312544523829383),(1446,111225787599529900205940815),(1447,626472924366164552817562976456),(1448,9335174027361922941128),(1449,1085463728604979342),(1450,1085496718383251629),(1451,563001634427633696),(1452,1139547610761617589),(1453,7627077366491404415415201427030088),(1454,114363102445743),(1455,15906603213),(1456,130305953980587),(1457,487304290122605574901487157182466651111458),(1458,1053959974374490250),(1459,8634067136076064604364),(1460,203424885522482),(1461,13429788193594314154028),(1462,1139547061006074073),(1463,13761721467540317995042),(1464,1441205211099496473),(1465,125359158263965),(1466,7748560355297534009482),(1467,122105197364106410166902818),(1468,1310735),(1469,1441220604195110944),(1470,132506990485703),(1471,132506990485680),(1472,1116992773615460380),(1473,4722803383716721328160),(1474,12322848430735546228806),(1475,67963555842068352477073370509482319890),(1476,13892722721),(1477,1139547060938694829),(1478,1139547609687875765),(1479,576524530555273298),(1480,8892393620597372199057),(1481,1085495067303846033),(1482,911200342474988358849300062256),(1483,15906521293),(1484,1139544862318100653),(1485,13892821137),(1486,100948885029553636389298190),(1487,9335043396030130528404),(1488,8486479672687237652682),(1489,15502876726),(1490,8670987639222433071242),(1491,819708464468508697),(1492,109413622153383),(1493,134705946730703),(1494,139103523455176),(1495,1049465169229701254),(1496,1040428282691272873),(1497,569517707961641409315949715604),(1498,125357883195549),(1499,1085497266528559277),(1500,12617998496),(1501,9335169526511208620205),(1502,1950085030084952078),(1503,109417084343102678267330634),(1504,941365585442832528),(1505,14429610126),(1506,1135011021960085660),(1507,98416425255046),(1508,125358218756238),(1509,114852675792886373519163437),(1510,14429716627),(1511,3367548648892260790728930442054176270729756678),(1512,14429839495),(1513,102816552444043),(1514,788210208669253766),(1515,1396148323836420134),(1516,100949106403997718168084494),(1517,118208238567559),(1518,11806492700365230940177),(1519,32644945066125572801159182),(1520,100615448510488),(1521,2089335797133173826439968242941962),(1522,8855274904080005603375),(1523,34154183757651457591156758),(1524,1612416766616289318),(1525,4722789847626051567654),(1526,13356433604100020330594),(1527,8855139785649448001595),(1528,9298240006267967332522),(1529,65288783458239153595138196),(1530,11806479189566281744401),(1531,14161174670),(1532,16980197533),(1533,100615448510550),(1534,909805199450791979),(1535,14362951822),(1536,14362951826),(1537,117661636903051),(1538,963884131992920150),(1539,963870386017198219),(1540,1654877),(1541,14362992779),(1542,1035927976296177703),(1544,8154037394664548139040),(1545,1630362445917511722),(1546,1049465171377447046),(1547,1666395640982986802),(1548,1121528814205796553),(1549,129207784546474),(1550,1657386792259280913),(1551,10537279627),(1552,1085496717980573866),(1553,563001634427650090),(1554,837768498281513018),(1555,96218006077575),(1556,96218006102151),(1557,8412526042313250930856),(1558,842266598605668486),(1559,846779546498138258),(1560,6936818044912748806290),(1561,842269349062525062),(1562,103366643802285),(1563,10268844167),(1564,1139547061005811892),(1565,11745304711),(1566,8634004067536856154255),(1567,111063292403859),(1568,102816753819818),(1569,101716571013289),(1570,139100771688618),(1571,11745280135),(1572,102816082665614),(1573,6715335499043997925422),(1574,1139543212648366256),(1575,96217066496016),(1576,1053955574516048010),(1577,118210050777259),(1578,118209782194321),(1579,7600842267176534622342),(1580,7600864798368811008134),(1581,9150512881256066981969),(1583,6715263404610951700495),(1584,842273197957398674),(1585,6936818044912748806295),(1586,1035927977034801206),(1587,846779546430947475),(1588,1053955572636999818),(1589,128656686186643),(1590,833262699832221838),(1591,1058470170803527855),(1592,1053969871657287846),(1593,1040445325188653191),(1594,96768768532615),(1595,1139540463399272636),(1596,1085496717980590253),(1597,117112015798416),(1598,59822521210098784730603259450071048264),(1599,12987016787981905813536),(1600,8633913992795529773222),(1601,1053944579802652841),(1602,297137347494716228791800496162),(1604,963872585577341014),(1605,9335137998564903846064),(1606,1139544862318485692),(1607,9335151512112900833489),(1608,1139547610761887925),(1610,13355929156955920621615),(1611,2089320948200596116642836349575182),(1612,129206576603278),(1613,436900844592824345),(1615,117657945710681),(1616,136349643120727),(1617,84122774093878),(1618,136353804386393),(1619,7896134288640320413774),(1621,1053959970750283865),(1622,936862535235256395),(1623,128104850071694),(1624,9298280541963685331113),(1625,842274297670394003),(1626,846779546028138630),(1627,911200340408682802216799174704),(1628,8855364996965891448886),(1629,918845935957803149),(1630,1121528814205788361),(1631,1711436585998450748),(1632,100949106403997718168330257),(1633,1859751),(1634,4612208486565456117789),(1635,188431),(1637,8855256877040266960950),(1638,1612347497450889254),(1639,129207918780558),(1640,1085494517279621265),(1641,9298086833846011830353),(1642,76169927396920719559073873),(1643,108202698242195238399959087),(1644,130305752514731),(1645,16175112368),(1646,9298194954321929101383),(1647,57128534202868602909147270),(1648,1720395),(1649,9298276032309361516649),(1650,12282126478),(1651,797207509097480224),(1652,76473450479738993033724076),(1653,1139547061341356205),(1654,132505044328583),(1655,824254949210833034),(1656,927820695659610193),(1657,936862533691826311),(1658,564555066033151200969620537478),(1659,1116991675178483832),(1660,125358218264715),(1661,1135024761962668118),(1662,1085494517682217105),(1663,1139544861445783740),(1664,1139543211641249949),(1665,34155733486838174024327200),(1666,124806650757288),(1667,8412557571359201657000),(1668,1026919682631073959),(1669,1135039055613829232),(1670,8412557571358597644445),(1671,18777373921608059924081185396179214370),(1672,139100771582109),(1673,102816619511955),(1675,139100771754162),(1676,1139514620849135674),(1677,1053941280395296874),(1678,1026919682631098536),(1679,927840490828922958),(1680,8486430115490425069607),(1681,75264635327079107953885337),(1682,2434166482744992868098160277864488),(1683,564555065922452715531917860897),(1684,4464548966684519170080),(1685,70729023428980979902242951),(1686,810742502202146832),(1687,1035926881885814886),(1688,1135009922515615900),(1689,1630433370859986986),(1690,9150620988537844391975),(1691,1085495067438088337),(1692,233104854622302),(1693,10738589831),(1694,11806492730052850343968),(1695,11437247068317056942099),(1696,932341891634348167),(1697,16443154561),(1698,747786514375139103323181146126),(1699,1950125162796302374),(1700,114852675792886370364956717),(1701,122408351372412926619615298),(1702,1441218407722090521),(1704,4612231004563861602336),(1705,130304678666410),(1706,123315045737123898500644930),(1707,103366643851411),(1708,63145794043468081231188187460934246448),(1709,411078048925814595148352666896638757109794),(1710,203423812059234),(1711,9335016375533689962582),(1713,11745362065),(1714,1914089222441812010),(1715,932341891634380939),(1716,11693407031351197074164504087702310586655271305248),(1717,70729798237268071574225031),(1718,114363101986955),(1719,8892294512816187367510),(1720,13892968471),(1721,1540348726613663766),(1722,11806492698715493761041),(1723,3383424),(1724,70372771168288),(1725,11806492698165737947153),(1726,792729753094307879),(1727,927827293534535741),(1728,1085495067035623600),(1729,9335137998015349260457),(1730,9335137998564904116400),(1731,1049465169229701263),(1732,108202661326189092844003375),(1733,10884029392041627942946),(1734,932341341542989959),(1735,3539072),(1736,13652221056713162055783),(1737,14362353750),(1738,963866538062061654),(1739,70372502667296),(1740,97315369451552),(1741,1121528812259319953),(1742,76473450448206100000374941),(1743,38689795628729638756933664),(1744,136129065544308750253478729796626371854365),(1745,38688541083473598684069905),(1746,1139543211641364653),(1747,792356585258722914493660520480),(1748,1085481872895901865),(1749,129758144053387),(1750,100067572031634),(1751,792357796324418884868403224608),(1752,100616790794378),(1753,123314123386407213708361757),(1754,123616354679154344234074141),(1755,1693423836756484184),(1756,239464121622724994918484319187753556776741702088261661),(1758,2535548817784198423396314847182882),(1759,4464621024276342235168),(1760,114852675792881972318511157),(1761,316950433158366406686995505200),(1762,563003286043885597),(1763,85771571437601),(1764,815235655328219274),(1765,13872496536165609562167),(1766,13208332681419566997542),(1767,87971199066247),(1769,9150404814659709632569),(1770,123616354661145993307029538),(1772,103366643605651),(1773,1080962878159519856),(1774,927827291655487521),(1775,594245071879327059109264850984),(1776,1026919682966642856),(1777,13208350699117684908079),(1778,9150639005135377129515),(1779,8855491099955487432747),(1780,1080947480969617441),(1781,8855473044873370263623),(1782,9150512885652569923662),(1783,9150422813660022513722),(1784,58491062362195244701993486051009331232),(1785,1139547057784520813),(1786,9298275989428407902297),(1787,9298275991627162722397),(1788,9298239962829606887517),(1789,9298122867041077305433),(1790,58491062446391488167112047417361137696),(1791,8486186877131357364311),(1793,1010193227901060130431339872281),(1794,76171477301707687473119288),(1796,38690090848697360352739384),(1797,916151800548483178192161341490),(1798,111225787599529899735777297),(1799,38690238436166247341867100),(1800,8855401009271242760281),(1801,8855328947281171587153),(1802,7896044216647773003834),(1803,7895909108658951888924),(1804,100616052547719),(1805,9150512881256066572303),(1806,13892763787),(1808,9335169526509195460789),(1809,828762948696719399),(1810,1053911039865626720),(1811,15680196381248863199246),(1812,707145415577878624),(1813,5111781310923741751129993231663160),(1814,842273747645841542),(1815,118209782341771),(1816,1414224295265525810),(1817,9150548929847785488473),(1818,1117024663345430617),(1820,100949475365906288218857486),(1821,36574175471422334178689049),(1823,1360149213027319846),(1824,12282126369),(1825,14765645963),(1828,788210208736026657),(1829,837753100084658209),(1830,100615851237521),(1831,594267742928275589939755794544),(1835,10268860561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2512262 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212c40a8a470685 0x3b40a5815502ba 0x339c12540ed83fe 0x32d4191832505ae) (w 0x14141e341ff8406 0x6944cb88570eee 0x36c0798ca503fe 0x3b404481491352)) (q (w 0x252c10e8a3a83ff 0x12243a589b70d8a 0x38244bc82f305de 0x1eec2be893f1282) (w 0x1f5c6db87f30d76 0x215c224844d12c6 0xb7c20943439a52 0xc941a58363001a))) (q (q (w 0xa5c4b087391a2e 0xf1e4e1882711ea 0xd0c26784df0ca6 0x36e2209c9630e66) (w 0x215c3998263089a 0x13a64b1894b1a52 0x13a4267865311ed 0xd2c68e8847037e)) (q (w 0xc8c68b8325069a 0x24443b5829712c2 0x104c43888d5121e 0xd0e2e883428827) (w 0x10d41c28d710971 0x10e44b888e7010e 0x265c6948d9f0eee 0x11dc5d644e9834a)))) (q (q (q (w 0x239c04384350736 0x34a46cf843912e2 0x1dac2e884e91222 0x3b406784130686) (w 0x81468940cf83fe 0x30460884fe83ff 0xb7416f8ad28687 0xd0e26782970686)) (q (w 0x18b21cdc14b1469 0x52c1cd841382b6 0x33c0a580ed148e 0x4640968116819f) (w 0x10e45ae88ea825b 0x12e46948385071a 0x1ddc06d88fb1c6a 0x2244cb81491352))) (q (q (w 0x14bc694439b924a 0x52451280830c86 0x3b41cd878101fa 0xc9458f439b819e) (w 0x52c1368de889d3 0x33e07680cf0736 0x16b403e83d517f9 0x370c2a088ed12d2)) (q (w 0x37449680630b8a 0x734192884d1302 0x295c5648dc50f76 0x974493893512c6) (w 0x17245b740639262 0x24b42a085ad0c72 0xa9c14081e30412 0xc944ca831f0642))))) (q (q (q (q (w 0x2b2439981cd0906 0x246c43e896314ae 0x18c33b87df037e 0x24c444d8927123a) (w 0x2b24192896080c7 0x18e498889b00c6 0x2faa06ec35f1269 0x2bdc49e85b10ac2)) (q (w 0xfa41f688ed125a 0x213428e850107aa 0x295c5448765039a 0x24c444d825d132e) (w 0x226c49380dd1192 0x33c03188c91262 0x24b457b898a81bb 0x23f456b88ed07ce))) (q (q (w 0x140427f83d508ee 0x1d9442689350a3a 0x9744cb8a8906be 0x3743dc88c91136) (w 0x33c493893100c6 0x1f7c6868df680c7 0x1ec63f824b034e 0x9a4535881711da)) (q (w 0x258c4a5878304aa 0x24c448e8321064a 0x1ee0318203019e 0xc941b182df1965) (w 0x1ee44b1873312c2 0x1ee03180cf00f6 0x18c48e808d19f1 0x26a40d240dd819e)))) (q (q (q (w 0x14041ea805b15ae 0x37041b140ed8a0a 0x23b40768c7e8497 0x265c3c1876501ba) (w 0x1ec498892712c6 0x3f4512407b819e 0x1ec3dc806301bb 0x1b45854063819e)) (q (w 0x110c6cf8529194a 0x265c3b2806311da 0x1ee4498892711fa 0x18e32980cf00f6) (w 0x205c5238c1f0f71 0x52c0aa815d109a 0x2a2a031c0cf00c6 0x5c4313407b82be))) (q (q (w 0x17427640cf82de 0x5be55c8cde81db 0x9b60ff82051859 0x133c26f8837078d) (w 0xbcc2c18d688737 0x18ac40e896b0cc2 0x258c39987f312a2 0x14be1798d7489db)) (q (w 0x26ca2b0c8770705 0x141421c8729126e 0x1fcc42b8d2912a2 0x1c941108cea8c5b) (w 0x69c12646fd99d2 0x1ccc301473984e6 0x884674460392c6 0x2460047df8e4a)))))) (q (q (q (q (q (w 0x2584434c05d106f 0x222c4b048778642 0x226e1f68c009117 0x2ba20ffc1ff04da) (w 0x12ca488c7f314fe 0x244447f893799ba 0xfa402e83230502 0x277a488c9970eee)) (q (w 0x1dac0b4873109da 0x36dc23389f51222 0x14143eb84ff0a02 0x244604d885712c6) (w 0x16c02e8ce7049d 0x184249dc0091802 0x18ac33086830af6 0x10e43eb87e304aa))) (q (q (w 0x18c4b689631296 0x2fb2308c88b064a 0xa5c2a08505039a 0x24a4497885714ae) (w 0xc9449d861113be 0x226a308c9111116 0x1cc4276489b8012 0x5a63ae876b02d2)) (q (w 0x6e40ea8a3d0c1d 0x140406085b505ba 0x1b0c16f850509fe 0xa5c191862b01aa) (w 0x24da0b4c09b02d2 0x13fc280846707ce 0x215c4cb85050eee 0xc9444d816911fe)))) (q (q (q (w 0x18c30881ff10ee 0x22544a541698ca6 0x33ec4b583250d0a 0x21dc43188cf11e6) (w 0x1ccc26d84cf14da 0x26a20ffc9630fc6 0x7fa276c32100b2 0x7fe0b4809b0ca6)) (q (w 0x33ec47c83ad0fc9 0xc943298a6d11ee 0x5a426781ff1116 0x8141f685c082d3) (w 0x5a40ff826d84da 0x12dc41341699292 0x16c0a480db01e6 0x5dc16141ff8eee))) (q (q (w 0x7fe23381fe875b 0x18940b883710ecd 0x11c41c183af0c4e 0xa044a5825703fe) (w 0x1741908323064a 0xbbc17982f5075a 0x180c6db846713ea 0x13fc28087f71412)) (q (w 0x14141fd87d714fe 0x25b44b189970fe6 0x18c0b4809b10ae 0x7fe0b480630c5a) (w 0x150421c828b11f1 0xb4c6d980b71706 0x197417789af0d8a 0x9643998a7f06c6))))) (q (q (q (q (w 0x258c3f9825504ae 0x210447983251296 0x1f1447b8863119e 0x136c26b84cf10ee) (w 0x5a40ff809b0ca6 0x1a3c6c241ff80c6 0x954361ccdb0c23 0x1cc619285050f7a)) (q (w 0x15ec0ea834302fd 0xbd430a8c2b078e 0x180c21c873304aa 0xd1c4b689631296) (w 0x282432983251276 0x7fc5dd888b0e62 0x24ec1cd806302d2 0x7fc44583250ca6))) (q (q (w 0x35244a5416982d2 0xdc46aa89ad0d8a 0xee42338b8f02e2 0xbcc3308db709fe) (w 0x1f5c3f1850505de 0x258c42b896d103a 0xbcc50141d58c56 0x18bc18581e906c6)) (q (w 0x2e3c31385b10b56 0x13fc280846707aa 0x29fc0e6850507f6 0x215c4b685410e66) (w 0x24bc4b187f314ae 0x75449488811196 0x111440241ff8be2 0x11dc49b81a48687)))) (q (q (q (w 0x119c1f683e713be 0x1ddc28284ff0a02 0x7fc0ea899710ae 0x7fe238855c83ab) (w 0x1744031816903a9 0x364441741d582d2 0x3ec34c439b905a 0x49c1a940fb81b6)) (q (w 0x11ec2f38cdf0a26 0x1cac23c86910d2a 0x36a21e3c5050cee 0xb742b081b9147a) (w 0xec41e380c308ea 0x194c0d284b306d6 0x141450483fb0872 0xacc59741b988ce))) (q (q (w 0xe6c07d81b88567 0x180c23382df05ea 0x25b46db850509fe 0x1ddc4b187d710ae) (w 0x7343f98a7f132e 0x7544a486fd14ae 0x5a42e8816900c6 0x290451283ee81f7)) (q (w 0x1fdc23384b701b6 0x1ddc28284ff0a02 0x133c4cb862d10ae 0x3ec0ea8653034a) (w 0x10ba07dc16900c6 0x56c3fd41698aba 0x3cc3af81b982ba 0x291c0a184130296))))))) (q (q (q (q (q (q (w 0x388a07dc0fb0296 0x13b443b41d585be 0xf1e23687408737 0x3882209c0910291) (w 0x2545ea44ed868e 0x174610183228ac3 0x18b62aa85570c19 0x1a6627f848d16cd)) (q (w 0x12b21e2c3c50755 0x6744d544ad8682 0x1d060a887fa8e63 0xc8a3aec1031675) (w 0xa144d5476798a6 0x225607a86f690ef 0x1ff60a681570ff9 0x5223a0c7411035))) (q (q (w 0x12345d64911980e 0x24ee1a08d50926f 0x18541e981d90081 0x24fe31685a88083) (w 0x1e9410781851751 0x23ec25688fe9283 0x512256c84111f2 0xc0433a49598122)) (q (w 0x63c0c485590aaa 0x1f0e3e181448603 0xc8a4b1c1030825 0x1ff43a049718186) (w 0x1aa435089328e83 0x1a8435189308ffb 0x23840ae880892fb 0x28f60ae8812937b)))) (q (q (q (w 0x2f1a569c15b105d 0x28f44834b1f8206 0x20a40ab880c947b 0x2b3c40c41b98372) (w 0x2b3e06488ef19a6 0x1c36064819d0e19 0x241a597ce251211 0xcac5614ad395a6)) (q (w 0x2cee13a8cd09587 0x1af25b7c5db16fd 0x9741b04bed85de 0x1fb40aa884a97fb) (w 0x1fb606488571bba 0x37a2607c88f06cd 0x35fc4774c118886 0x20440ce880298bb))) (q (q (w 0x324e60f8726990f 0x20940ad874d15e1 0x32447088eb1146 0x2bc6597890c8e9b) (w 0xd8a597c9cd18fd 0x6744584c9d943a 0x37744704ca9924a 0x212c0aa89089993)) (q (w 0x337e2ed8c7699a3 0x23740a44ce7945e 0x1acc3a648dd8286 0x166c306474d91c2) (w 0x43e08788ec99f3 0x12ca323c0c90c8d 0x32429d44b38192 0x14de06485368a77))))) (q (q (q (q (w 0x14d229cc0c90a71 0x32425c45358192 0x12ee06484ba8973 0x12d225bc0c9096d) (w 0x3244d344b58192 0x10860648420934f 0x1072211c0c90845 0x324212441d8192)) (q (w 0x296e0648a5a884b 0x1ef242bc0c910ad 0x32440e47bd8192 0x259e0648966903b) (w 0x1fca3f7c0c90fdd 0x32452b47f38192 0x265e064899694af 0x21b234fc0c90d3d))) (q (q (w 0x3245c3486d8192 0xc5e0648316970f 0x2e12037c0c900dd 0x3241ef4b858192) (w 0x26e064809a87bf 0x2d5a1cbc0c9072d 0x3244b64b578192 0x308e0648c2292db)) (q (w 0x25da4c4c0c91311 0x3245c749778192 0x2576064895c971f 0x326a555c0c91555) (w 0x3245c14c9b8192 0x25e606489789707 0x1f9a387c0c90e1d 0x3243f247e78192)))) (q (q (q (w 0x1e2e064878a8fcb 0x34a2584c0c91611 0x32438e4d0d8192 0x344e0648d388e3b) (w 0x1f1a378c0c90de1 0x32442e47c78192 0xd7e064835e90bb 0x262a4a5c0c91295)) (q (w 0x3245f5498b8192 0x284e0648a1297d7 0x8da64bc0c9192d 0x32418a42378192) (w 0x34560648df0862b 0x2a22694c0c91bf9 0x3246df4a898192 0x2b260648ac89a73))) (q (q (w 0x38aa0fac0c903e9 0x3247044d498192 0x35460648e049a9f 0x2e726b0c0c91c1d) (w 0x3245584b9d8192 0x29e60648a789563 0x1e126b4c0c91ae5 0x32407d47858192)) (q (w 0x1e56064879481f7 0x367a031c0c900c5 0x3243cd4d738192 0x1176064845c8f37) (w 0x180a1c3c0c9070d 0xa412940c98192 0x5de14b82d702ee 0x1b4038824f0135)))))) (q (q (q (q (q (w 0x35d63bb84b88c07 0x35fe016802107a5 0x14a26c2c02b0375 0x361c1274d9180da) (w 0x28e429c4d87849a 0x136426e874a9473 0x1f603e843489b3 0x1eec29c83ff0bfd)) (q (w 0x8ea6cfc4490f06 0x26b412541c38386 0x2eda125cd550d8a 0x293429c4bb78bce) (w 0x33162878cc4949b 0x24e26d4c1610285 0x32126dcc1ed16f6 0x70c6ad4dbb8396))) (q (q (w 0xb8419383608387 0x7940f586c102fa 0x8fc11e81950336 0x14d26dfc73d0e22) (w 0x1aac2678997139a 0x370e50f8a569b83 0xeaa6e2c1ed062d 0x34f26e8c4c70c9e)) (q (w 0xf0c38b4dd78682 0x7044d64ddd8792 0x12da6f8c36706c6 0x8ac3c14df79416) (w 0x31244fd800a8457 0x16c41b4dfd8406 0x16ec2ef8bf0906f 0x82e22f820a8bbf)))) (q (q (q (w 0x26a5f8c4390839 0x2fdc23c4e0184e6 0x945d483d29c0b 0x1c67a40258376) (w 0x15c034400b8016 0x2cc202bc433014e 0xcac42140698d66 0x1acc358890887a7)) (q (w 0x241c15688a69753 0x1acc48088d1120a 0x1a267ac09b055b 0x381e0c78189031a) (w 0x2d64349834b00d1 0x192c52a4e0993ba 0x387e2cd8e089c1f 0x83409c80030bd9))) (q (q (w 0x388e35989048bdb 0x389617f82fd1a39 0x15741c18ae307c5 0x1acc48343e3997a) (w 0xab419089da9c57 0xab616f86570c9a 0x38de2cd81d70c29 0x27745db82b500d1)) (q (w 0x7b46098e229c7b 0x229a609c9db1c56 0x2edc0344e458d66 0x2a0e4ee86971506) (w 0x33d2723c28d118d 0x320e16f89db1906 0x2eb425084750b41 0x302c280842904a2))))) (q (q (q (q (w 0xad403481d11906 0x195c30286090cea 0x383c32485f10c9a 0xde45a8885b0d2a) (w 0x18ec3948e0706fa 0x7464ee8ba914aa 0x18162cd8e370ce9 0x10d24acc16712b1)) (q (w 0x60c4ac8bb30122 0xae41a7849d08ea 0x390c3028e3d00d2 0x18ec34a885b03a2) (w 0x2954707864906f2 0x19d20e8c9dd1752 0x2fca4accd4305fa 0x18544ac80691c6e))) (q (q (w 0x1042168e049767 0x2f400280c11766 0x16642ae84ff08f2 0xf841c18cbd0bce) (w 0x7447038e0f0a02 0x7465d489dd14aa 0x17a5d9cd7f0f55 0x2361f480ed011a)) (q (w 0x181430a86c904f5 0x166465e85e70d12 0x7444af845714aa 0x3b65d48e0713ba) (w 0x3b42168ab90f49 0x9ec17e8041011a 0x181433a8069004a 0x176c30a8bb300d6)))) (q (q (q (w 0x115c2cc85e70d12 0x257c28c851d197a 0x19245d48e0703a2 0x964ee8a550c9a) (w 0x276c0348bdf1c01 0x9544ee834f069a 0x10433586948083 0x1b42e18a710a3a)) (q (w 0xf3430685e707aa 0x29545d489dd0792 0x2ee425f809a8083 0x170c12a8649012a) (w 0x1040b383d500da 0xde44c287171c56 0x193427783c306f6 0x29c41e4860d14aa))) (q (q (w 0x10601283cd1752 0x1ae52a8e371c79 0x25404d8ad5097d 0x104347864d0c92) (w 0x383c1ea8a551c56 0x18342e18a7104aa 0x2ea44c2806d079a 0x1c5c4ee837b06f2)) (q (w 0x5a401283c30792 0xde41bd83c31752 0x24dc1c14041804a 0x277402080251c0e) (w 0x1044f8402587c2 0x96703802513ba 0x12cc1c280851309 0x13fc2648467091a)))))))) (q (q (q (q (q (q (q (w 0xf542d587a90ee6 0x282407c8d931742 0x38ac2a085e50b86 0x2a0c3248e230bb6) (w 0x945d48d9b13ba 0x9c21a404194aa 0x11d40c1808100ae 0xe0c55b849d164a)) (q (w 0x19d42cc86070c96 0xd3c15c86490082 0x1a46a1869500d6 0x366c54185e70bca) (w 0x28240128a551752 0x116c5d4404193ba 0x17b41564057804a 0x1a2413a86750136))) (q (q (w 0x192430a89b30d1e 0x14542cc8cbd01de 0x15c01289dd12be 0x2ea42f88e0714aa) (w 0x295432580570082 0x2f7c63389da80d7 0x1b404081390306 0x5a44c2807d07aa)) (q (w 0x1a3c1c18e2b0786 0x27742e185e50bb6 0x3bc03482551c0e 0x26c52a8d9b092a) (w 0x10403586df04ea 0x965d4802500ae 0x1ac012866f0c19 0x9602b8a551752)))) (q (q (q (w 0x10601286b311c1 0x13ea02bc6b31201 0x317a035c95f1002 0x1c4435d89a11b12) (w 0x26c60987af0f52 0x1045d4827904e6 0x38ac71185410612 0x11b4599407d84aa)) (q (w 0x1cc00b816b06de 0x268411d84b3158e 0x1ea438887730d76 0x195c0f68c130f5e) (w 0x15c5d485f114aa 0xe3471585410612 0x51a046c0411c46 0x1bba076c0db187a))) (q (q (w 0x5ac0e2879f03d2 0x158c2b48ac70b5a 0x12e43ba89750f7e 0xa7c27b816701da) (w 0x195c326807d00d2 0x150402b8ba90be2 0x388c1c684ef1c56 0x945b3851d0082)) (q (w 0x26c4ee837906ee 0x29542738d93011a 0x179c26483af04aa 0x1ac5388c190b86) (w 0x381c5d48a5513ba 0x2004202871280fb 0x277403e85c70bb6 0x1f67038ba914aa))))) (q (q (q (q (w 0x26cc67c86731c11 0x2ea452a89dd0bb6 0x18343398e1e811b 0x1bba0b4cba914aa) (w 0x5ac0e2879f03ce 0x158c2b48ac70b5a 0x5220e2c9750f7e 0x12e406d83210272)) (q (w 0x4e604d81c50eea 0x1d1c18e82810c71 0x2b1c2d6879f03c6 0x1dc44ba87bf0906) (w 0x59c07684b90eea 0x19dc14f813909ee 0x17c432b84c9004a 0x364c1c680571752))) (q (q (w 0x27743e283af0082 0x15e7158a550a82 0xc8413988690419 0x2d9c347805700d2) (w 0x214c2f385c3004a 0x27745d485e501f2 0x29c41bc8e0714aa 0x276c046816900d6)) (q (w 0x29544ee8e2300fa 0x29543248e071752 0x674146886080af 0x1c4359880c80d7) (w 0x2cf42f4407d8082 0x381c02b89431752 0x2f04703840a811b 0xf2404680ed804a)))) (q (q (q (w 0x3244034405780ae 0x29544ee826f04e6 0x96c40b408d9752 0x5a60f187028273) (w 0x19d20e2c07d192d 0x15c4ee8d43056e 0x364c0e28e2283a3 0x71604d864b0c92)) (q (w 0xade12a8ba904e6 0x7b4711854100d5 0x1ae04d8e2b0c92 0xbf63118b1d0841) (w 0x1c942de853f07aa 0x1a4c03e862900d6 0x9bc113821f0136 0x95414682b700d2))) (q (q (w 0x2dfc722843908be 0x7444ed864d1832 0x381c27f895f0b32 0x2ea42338a5513ba) (w 0x1741008a9e8793 0xf36281834b0642 0x1276004805d18c1 0x2dbc21c845f056d)) (q (w 0x391424e8a9f1366 0x140c1e680690c9a 0x166401281d10792 0x295470384ff12be) (w 0xf264ee8ba908ce 0xab40a486b70135 0x941f7805d00b6 0x12fe32689dd0a32)))))) (q (q (q (q (q (w 0x1a2432486750a06 0x16641e485db0d1e 0x295470384ff12be 0x17c402b89dd08ce) (w 0x14fc17e43c99752 0x1c94314828d00fa 0x87c34989db0136 0x1a411383cd04de)) (q (w 0x10e422f8e45056e 0x26cc5b781d10c9a 0x257c2cc80250bb6 0x29545d48e0709fe) (w 0xade28183d513ba 0x117c12a807d0e1d 0x7b460c8b7f0872 0x295427f895f13b6))) (q (q (w 0xf544ee8e071752 0xbf615b8e2b0a06 0xf3652a864d0939 0x26c13782730015) (w 0x7441e682fd16fe 0x16c703895f0b32 0x13fc28c82b707de 0x944ee8ba914aa)) (q (w 0x12fc33a42fd8a06 0xbf434786890c92 0x257c2cc8503056e 0x17c402b89dd09fe) (w 0xade7038a551752 0x29541bc864b08f1 0x176c2f283ef0012 0x320a17ec02513ba)))) (q (q (q (w 0xad43268069093a 0x18ec3248b270cea 0x941f782fd0706 0x179c32b8e070be2) (w 0x295402b85db0bca 0x381c4f842fd93ba 0x256446e43cd93ba 0x320c15680690136)) (q (w 0x240608c3f041e 0x192c5b384790d1e 0x9432486750c9a 0x15c2ed86570be2) (w 0xf341bc8bf914aa 0x964ee85e70bca 0xbf401286890a01 0xa344fb402593ba))) (q (q (w 0x39146c989db071a 0x19342388b8d0a82 0xe0c4af80691c46 0x15ec2cc859b0b22) (w 0x17942ed8e2b004a 0x29541e48ba90bce 0x9615b89dd1c0e 0x2d444af8669071d)) (q (w 0x27747038a550b32 0x89c076861680af 0xddc28c8b930d2e 0x89c30740ed93ba) (w 0xbf64ee8697055b 0x954137822900d5 0x18a43268b7f1c8a 0xbf427c82ad0d26))))) (q (q (q (q (w 0x295470380ed16a2 0x16e2076c9db13ba 0x954139806b15fa 0xd4c3498b7f0c52) (w 0x381c4af84f90a3a 0x1a43268e4513b6 0x29544ee81d101da 0x108403e809a80d3)) (q (w 0x183c21c85e9011a 0x1f241ea87630c1a 0x18ec1a9862517f2 0x1a434886970c52) (w 0x3b43268e45051a 0x15c0e88e0713b6 0x2ea41e482b7004a 0x712034c9dd14aa))) (q (q (w 0x10e42f48255011a 0x381c5d4860d0c1e 0x29544ee86910c76 0x2ea402b864d1c8a) (w 0xc8a035ca55004a 0x381455a80c3048a 0x2bf432585b908f2 0x1ac27c85150c1e)) (q (w 0xadc012805700d2 0x9652a8ba913ba 0x19d202bcc6d1855 0x940204069991e) (w 0x1060ae8b30804b 0x35144618a13113d 0x1a7c345832112ae 0x21404d8aa90cea)))) (q (q (q (w 0x954012806d012a 0x28cc344860480d7 0x25da03ec62d001a 0x1dac3e68a0f033a) (w 0xe0c31d8604811b 0x3b631687ab000e 0x3b45ea808d0135 0x10cc1c283e900fa)) (q (w 0x21cc3268025086a 0x284a03ec5db0c96 0x1dac507800f04b6 0x1ac30a408d804a) (w 0x17b4046800d0b36 0x22c04880850136 0x18b403e806d012a 0x176c324864b0c9a))) (q (q (w 0xe0c4af887a80fb 0x5140a58d96811b 0xb7c55c820f00d6 0x166430a867504aa) (w 0x18b40128183011a 0x192432588730c9a 0x1ae03e863d0bb6 0x52203ec08b1ad9)) (q (w 0x1ac04884350062 0x32f45a8406b80fa 0x1f42f3806a80fb 0x18b4324864b10e6) (w 0x179c5c18b3080d7 0x10e45c1407d8872 0x22f43fa884281db 0x946bc41c5804a))))))) (q (q (q (q (q (q (w 0x8a62ac8aea83a3 0xc940ae82551471 0x28bc4078cdb0a0a 0xab60128a091206) (w 0x116c156845712bd 0x44c60342b78872 0x1a52089ce1d028a 0x10403e42fd8452)) (q (w 0x116c012817f001e 0x6e40e8407d8bce 0x1f4003838f85fe 0x10e41568453011a) (w 0x1a415a82df064a 0x8a434885e705fa 0x1f615b845b08ae 0x192c03e808b0225))) (q (q (w 0xadc326822900d2 0x1a4325811280fb 0x44e326808b0452 0x1a442f3860900ad) (w 0x8a403482b50cda 0xc941c74057812a 0x1043ca42b785be 0x940068007001e)) (q (w 0xb7c15a85e7056e 0x26c11480690d22 0x141417e811300ae 0x116c21c82ad00fa) (w 0x55c3ca404180d6 0x1f66bb8ac280af 0x20fc66489bb0ce9 0x13fc4af851d0b32)))) (q (q (q (w 0x188c313862908ce 0x1fcc53f88e5051a 0x19344518d770e66 0x365a089c0250082) (w 0x2e0c16f843913aa 0x16644708cc90cea 0x2394012850512be 0x1f1438482298082)) (q (w 0x295c0e687f314fe 0x10408988b9004a 0xade31482ad8c96 0x141434483911705) (w 0x19a44708cc909fe 0x2e3c23387c5055a 0x22e4012864b056e 0x3b2089c0410226))) (q (q (w 0x147460c88e11992 0x239c2a0811281db 0x8a2089c6490082 0x44c47487290a3a) (w 0x3b41c142298082 0x23940128505080a 0x9544de894a81db 0x166c67c8c4d0bd2)) (q (w 0x1a5c19282211a3e 0x8a431e863b01da 0x9447287250b72 0x10408988e90bb6) (w 0x1eea076c6491292 0x2092089c6011aee 0xe2c2b1422985ea 0x365c53a89a4855b))))) (q (q (q (q (w 0x1ddc25d42b78d3e 0xe2e012899685fb 0x295a1c7c25d1b2d 0x944a543918df2) (w 0xf363b1869e8793 0x116c30944538842 0x12fe12d894a893b 0x139e32886491429)) (q (w 0x2ec42b68b551455 0x13de1028d6f049a 0x30dc60f8e571385 0x23c40ad88270adb) (w 0x18160aa88f08bdb 0x17b630285ed1081 0x17b4405815d11e1 0x96c19287bc8bdb))) (q (q (w 0x44458285050266 0x23c444685ed0992 0x1546ca856d1016 0x28dc0a180f11386) (w 0x30c202ac15f028a 0xb7c192803701a6 0x1b6c5438365013a 0x14e43c6825b0e7a)) (q (w 0x15460485ed004a 0x16402d88df088a 0x3c403689c30116 0x1ec0a181451016) (w 0x57c6448a370ada 0xde4788d95111a 0x209a02ac5950c29 0xb41d4409d806e)))) (q (q (q (w 0x34e3df869e805b 0x17143518d770fe1 0x93c6c2824c8223 0x209c5628a068267) (w 0x974357806d0bda 0x3c460589c28753 0x202c03888df0292 0x6741d48b0b0f4e)) (q (w 0xea6036888d114a 0x14e22b6cd770f05 0xea447846059c06 0x9412e8a128753) (w 0xea61d4888d114a 0x23f2334c0251425 0x22342f686491a72 0xea61d488f7114a))) (q (q (w 0x365c42082e50139 0x22942f6809d94b6 0x19be061829a8cd7 0x14e2344cc9b104d) (w 0x1ac41c746a388a2 0x1ade1028c9c871f 0x23c4364c4430a75 0x35da36dc5ed0992)) (q (w 0x2bf42f746f9804a 0x89c27381328e13 0x81438481850642 0x285405983a90be2) (w 0x2b341388be889cf 0x352c47847098cea 0x17fc2fe817d0772 0x35843418357067e)))))) (q (q (q (q (q (w 0x1fcc35d87090c52 0x23cc27388f90b8a 0xb7c01288cf10c6 0xb8417182e7142a) (w 0x1be43f187bb114a 0x14144f444e791fe 0x1b6c47888df0a6e 0x17b427384c910a6)) (q (w 0x209c50a802511ea 0x1be43c188a505ca 0x18a453f846289cf 0x251413887f3075e) (w 0x14041f388f9169e 0x23d446788f313d2 0x23da231c0250be2 0x1edc49c89770c92))) (q (q (w 0x2884300821b136e 0x14ec27083bb0766 0x143423188df0886 0x218c47985050a12) (w 0xb8417385ed119e 0x1e0c27386770f76 0x285445282e50df2 0xe144bb4463804a)) (q (w 0x326421a88f9159a 0x237c21c880b010e 0x118c63f85390d46 0x941d485ed11e2) (w 0x1be43c188a505ce 0xb9441380371082 0xa0418f4087914a 0x1fcc4e982c908c7)))) (q (q (q (w 0x17b43998363064a 0x2cc4528025010e 0x13f2043c0251aee 0x143c25644e78a0a) (w 0x18e2256c84111fe 0x19dc32488f70a82 0x1f4c01b88f1095a 0xb8416089b7104e)) (q (w 0xd9450a82e505ce 0x218c479832506c6 0x21c2f888a50bda 0x29fc3f187330b4e) (w 0x305a36dc0250fe6 0x19242f588f70c52 0x9c2384c5a7030a 0x17dc29c42718cae))) (q (q (w 0x1a5c16085051b2e 0x16b451585c30e12 0x17b419081e303f2 0x21c1d485f1114a) (w 0x1fcc53f869f0f7e 0x17aa384c0250166 0x1c222f5c18b0c7a 0x17c42d385eb04e2)) (q (w 0x36cc224871c84e3 0xce40be86c50e92 0x99c13184d709b6 0x2854584879b06c6) (w 0x233c43188f311fa 0x112601288a50bda 0x14ea302c6051555 0x112226ec44d09ba))))) (q (q (q (q (w 0x1b6c3c1873304e2 0x584041813e84e3 0x7cc151896701b6 0x326c1b1826704c6) (w 0x210401b882705ca 0x17b443188f304e2 0x2cc1d48309114a 0x4fe33b8733004a)) (q (w 0x9a42288cb70d45 0x942f6813f1016 0x4fe36d87bb0f06 0x92a138c2691c19) (w 0x99c131860509ba 0x209c1728c9b1be2 0x23fc25685c5006e 0x233c43188f3027e))) (q (q (w 0x21c2f888a50bda 0x1e0c39985a7004a 0x946bb88f10fc6 0x92e19283c8827f) (w 0x81412682550bda 0x23e404381930166 0x2ca043c3a9027e 0xea409f88f915c2)) (q (w 0x10ac2bc4087810e 0x16540d582510c2a 0x2c2209fca2b1ade 0x27e434943a98bda) (w 0xea4452442b868e 0x112610287248753 0x4fa256c6570ca9 0x21c47d8a9d1572)))) (q (q (q (w 0x34415e44dd8166 0x4fc1a382950c7e 0x1854307855d0bce 0x23d40d9856f1386) (w 0x25412840d194d6 0x23ec32b84dd01a2 0xea412a80b3010e 0x4fe0e48b3681a3)) (q (w 0x186c3a48b771355 0x170c5c185ad0876 0x18a434a86930a0a 0x4fc558866309ae) (w 0x23cc14f88f10a4e 0x1e0c2ad88cf10c6 0x1efc6c7871f0fae 0xd8c10c83250d3e))) (q (q (w 0x13762f68d770e66 0x9442bc83c10059 0xb62ca81ab00aa 0x7e401684dd1455) (w 0x35dc3998c9d03c6 0x22942f680d111be 0x21c47d844911f2 0x941d482550166)) (q (w 0x322a068c657142a 0xc940f185ad0b86 0x1ccc3df8363193a 0x23dc2a08d770d3e) (w 0xea412a8a1501a2 0x23d42f68657004a 0x21c47d844911f2 0x266430740d18166))))))))) (q (q (q (q (q (q (q (q (w 0x7e42d685c316b2 0x348c41343a983c6 0xb942f2868b09bb 0x361c64e8c430c1e) (w 0x17b41d483210266 0x1ccc05988f5114a 0x9434f87bf1aee 0x13721d4c08711f6)) (q (w 0xb7c17285e50c0e 0x35bc1b3863d16b2 0x35dc39983a904aa 0x17b405988f70a82) (w 0x9447c88f5114a 0x23f4324808711f6 0x23ec059844901a2 0x156c56640d1810e))) (q (q (w 0xc8415888928753 0x2b82224c2050563 0x1cd450f8683064a 0x17b412a8a1506ce) (w 0x16ec2e186a10cae 0x28aa26ec0b3040a 0x81426e8bb10892 0x21c47d80b318f2)) (q (w 0x183c6a9840c8893 0x17b412a8b0889bb 0x254c64e4605914a 0x13742bd8a150cc6) (w 0x23ec05985ed0c0a 0x23fc3508657010e 0x25ea26ec8ff0892 0x18fe32b8a151aee)))) (q (q (q (w 0x7e4302840d0af6 0x1a8467d844909ba 0x21c47d80b30752 0x12b4224c0d111fe) (w 0x23c44298688895b 0x31044fc86070cea 0x95447a8c1b0b76 0xb044b744dd9ade)) (q (w 0x26b431187a30c0b 0x252c4ba8a7f05c6 0x150434f87f31b2e 0x17b443188f311f2) (w 0x81426e468991ee 0x23f447d82550d12 0xf5422988de8d13 0x1b42e084390852))) (q (q (w 0x361c1278cb10c2a 0x114e04388fb0266 0x5f436083db137d 0x6642e6828f04a2) (w 0x16b4311801f0326 0x29fc2b1829f0aca 0x15ec51589750f7e 0x15044c5869f0fe6)) (q (w 0x7e447c840d1962 0x1a2422981e3040a 0x233c43188f3004a 0x21c47d80b3114a) (w 0x112447b80d111fe 0x23c200fc4ad11fa 0x19e430984391706 0x1a7c3df85ad0b86))))) (q (q (q (q (w 0x78c10288f90a82 0x23ec2f680b308a6 0x23f401288f7010e 0x16b20ccc8ff0c56) (w 0x1a7c4a587bf0cf6 0x78c10288f90a82 0x16b2229c8f70bda 0xb8c33d85ab00a6)) (q (w 0x1a7c6cb894b0f7e 0x114c26e88f90a82 0x23f4012819904aa 0x23dc00f862b0c66) (w 0x23cc06888ff0892 0x2cc18488a50bda 0x7e118808711f6 0x23ec4a482b109ed))) (q (q (w 0x7c2a18205010e 0x11f4237401f8166 0xb4c3118621051e 0x198c1dd858b0f3a) (w 0x14e447840538cca 0x14c31487290a0a 0x25444e688fd142a 0x1cdc39d8649152a)) (q (w 0x9421c83650e66 0x360c19289b304aa 0x28ac19081bf0b2a 0x22942f6842b188a) (w 0x2cc4a4855b0a7e 0x21c47d85430bb6 0x17a413d8b6e80a7 0x15ec4aa40d198ee)))) (q (q (q (w 0x666309860d04aa 0x18f447e8a1501a2 0x9447a85ed1456 0x1a4c34b84990c52) (w 0x34604388fb0bb6 0x61c2ed86491871 0x1ca2158c5431292 0x14e428282d39756)) (q (w 0x237c4e6855d11e2 0xc941b28da30e76 0x26cc40584390562 0x23d42f6859504f2) (w 0x95401289490a86 0x28ac1a380d08563 0xac46c140d18166 0x23ec00f888d01a2))) (q (q (w 0x8040f18949010e 0x14e2a180b300a6 0x35e2158c2eb0fdd 0xc941d4842b85ce) (w 0xea601289490bda 0x23c44ae8037193d 0x33ec45282e70bda 0x23c4662884100a6)) (q (w 0xb9c47f85ed0872 0x11260298cfb114a 0x11240cc85b30641 0x150c2f682e719f6) (w 0x23ec02983a9004a 0x14e05988a5010e 0x2b321d4c3210165 0x14e4a4855b00a6)))))) (q (q (q (q (q (w 0x112630a82550cd5 0xb9426c89ad16e1 0x143c4208037104e 0x233c43188f30a16) (w 0x13a40344453914a 0x36ca034c63b0d2a 0xd8c01b88411b6a 0x23f450a8ca50a4e)) (q (w 0x95c22988ff00d2 0x233c43188f304b2 0x23d42f4888d0bda 0x141404388fb11e2) (w 0x1a447e40378992 0xdc3358b0911fe 0x35dc3c18733114a 0x2e0c28288f50bd2))) (q (q (w 0x23ec478896d0992 0x7c21c85ed010e 0x35ec64d8012806f 0xecc3a586d304b6) (w 0x2e0c4b6848507ea 0x1c4210842311e2 0x1e0c3b280371016 0x35dc4cb87330db2)) (q (w 0x17b446788f311be 0x10e400f888d114a 0x10450a87948027 0xde04388fb0bda) (w 0x1062f68325097d 0x4ec42882230751 0x124c28788410082 0x140401b84ff11fe)))) (q (q (q (w 0x2e0c4b685050992 0x10e400f888d0bda 0x116c40588f50aba 0x21c47d801311e2) (w 0x8040ed80d08027 0x2cc392828b1366 0x7c029808711f6 0x10667d863e806f)) (q (w 0x36c413803d0069 0x270c16482cf05ca 0x202c56c80ab051e 0x1d4038825904ae) (w 0x8ec2b2806d00e6 0x1c341d381b7053e 0x16442cc8a2b033a 0x10447e859b14a2))) (q (q (w 0x21c47d88a50af6 0x25d46c7871f0e22 0x7c44688df0d3e 0x824100844900d3) (w 0x21c47d80b303c6 0x346009803711fe 0x95430a83ed00d1 0x4c01b88ff0cd6)) (q (w 0x170404388fb1842 0xb22034c05301a2 0x1f9c343861b06ae 0x298c210874907f6) (w 0x1c7c6bb87e3046a 0x19ac4cb87651b1e 0x159c2b2847b0712 0x28ac0ce8383053e))))) (q (q (q (q (w 0x23f42cd8a510b32 0x218c479857b0082 0x23ec47a88a5119e 0x223434f8975010e) (w 0x2720dbc8ff003e 0x6dc04ec61504aa 0x23fc45285ed00d2 0x308400988df006e)) (q (w 0xf5460d808711f6 0x3442dd85c30b82 0x181c691403780a6 0x2e3431e8b59081e) (w 0x1c45098acc80a7 0x209c0298aa31016 0x365c47e82df05ca 0x23d42f682551612))) (q (q (w 0x13b4515405391f6 0x294402a859300d3 0x15ec2f38de311ee 0x2cc02986150c26) (w 0x4c04388fb114a 0xdc34f897511f2 0x14e00f888d11be 0x1046f18a5111f9)) (q (w 0x223404388a50af6 0x27400f869f12ea 0xdc47c805311fe 0x21c47d88a50bda) (w 0x112447d40378026 0x14e47f8013010e 0x2762bc81b50869 0xb940358853104d)))) (q (q (q (w 0x17945848d9711fa 0x23d445285ed00a6 0x185412a860d006e 0x14e009808711f6) (w 0x18a467d8d5f0d25 0x1a2035c5ed0332 0x285403580410bce 0x16542bd80130166)) (q (w 0x14c2c888fd0b26 0x1fca020c08711f6 0x1a647c8de30d76 0x1c5a035c0850869) (w 0x1a7c4ba8567070a 0x14c2bd8069006e 0x10447b88a5033a 0x9400f888d0026))) (q (q (w 0xd241a28c2a8027 0xde6e18686803f 0x200a020c14b1295 0x14e29b8b8902ba) (w 0x8fc120825f17c9 0x132c266874a80d3 0x1ccc3eb89f2810f 0x110421e874a8167)) (q (w 0xfbc2b6805281a3 0x215a029c14500b6 0x14144538199804a 0x215c45341b59746) (w 0x514651814b0e5e 0x9432785050292 0x14c45341b78c92 0x141409e8ca30e5e))))))) (q (q (q (q (q (q (w 0x10143278649004a 0x50c0a581b480a7 0x215a029c1b700a6 0x5140a588a71746) (w 0x94282805300b6 0x224c0178bc680a7 0x2f4c507413d931a 0x14da0dac10301fe)) (q (w 0x1eb44e688a7113a 0x13fc1ea85b10a0a 0x52c45686b50a82 0xc8c0f18145004a) (w 0x6d45e38a0f0182 0x2545e9813d115e 0x14c5e441b7944a 0x6dc27f82239156))) (q (q (w 0x2f4c09e8a0f0182 0x9fa0dbc095144a 0x14ea11dc60b195e 0x1eb44e688a709a2) (w 0x4c0a585410b62 0x22b401284391042 0x4f4457823b18e2 0x29421b83d5144a)) (q (w 0x1e92052c095028a 0x87c0f180a51682 0xc463a8cf31b1a 0x28942cb810301e2) (w 0x1692052c003012a 0x19242bc860b195e 0x1a942878b828477 0x2c542bb825284bf)))) (q (q (q (w 0x1744a0429f812a 0x25421a8433053e 0xf04213840a8713 0x2940db83891156) (w 0x28cc11181ba8713 0x83c50787a5030a 0x2541c4843700ba 0x28ca0dbc0a5036e)) (q (w 0x2c541f48a0f00a6 0x2541c48437036e 0x22ac6674053814a 0x2d92029c053012a) (w 0x6a2052c0050006 0xcac1e441a984e6 0xe346ba8996836f 0xe2619b87e48447))) (q (q (w 0x2ffa1d3c7770715 0x107429483d500da 0xea61c6849f1496 0x224c00d8751115d) (w 0x2ac06184bb01ce 0x23c4e587730d76 0x328c20e81490ec2 0x14045e9846707aa)) (q (w 0xe34410823109fe 0xf7a073c0531146 0x1aec3b28ac70a82 0x2f743f9899704d2) (w 0x1b943cf80e7113e 0x14142868db30dea 0xea439987831492 0x58c41d8803088a))))) (q (q (q (q (w 0x22b4410838d02be 0x2e9c26584cd099e 0x228c45088a91746 0x52c453802500a6) (w 0x11140a5896d01cf 0x14c45188a7004a 0x1f603e883a8753 0x2f4c09e8c6916c9)) (q (w 0x223c03e413d8292 0x22b4562822280fb 0x4f444f807d0c92 0x200c0b1808302c2) (w 0x228c0a580e70752 0x1f624f802500a6 0x1114073c02512d9 0x228c03e8d631006))) (q (q (w 0x312a09ec8a700a6 0xea64108a371852 0xf06453823102b2 0xf0409e8ba70751) (w 0x229c1188d631006 0x328c0a1407d80fa 0x50c07f89ca827b 0x1f40098231028a)) (q (w 0xea40478bda8753 0x35321d4c07d0026 0xf060b188210656 0x1fd413082650ba5) (w 0x111429c8db317ba 0x1e0c29383c11006 0x22844548d770e66 0xf060a5802510aa)))) (q (q (q (w 0xfb603e8bd10025 0x200c5d3844512d9 0x940af81611042 0x52c02988a3114e) (w 0x141459144058752 0x2e741ea84bc8817 0x102c29c87831496 0x1b44e380831006)) (q (w 0x2f4c0da8a0f0292 0x101441d83c1113e 0x22cc1d4814b07da 0x8c403e801313ce) (w 0x229c01280531146 0xde196803680a7 0xd8c130826517d9 0x6bc445407d86ca))) (q (q (w 0x376c15a8e4e836b 0xc8a1d4c1af034e 0xea411082d985b2 0x89c6ed41b5836a) (w 0xea615a824d1886 0x1e02168c2d105b9 0xf065208297188e 0xf0416e83a905a1)) (q (w 0xd3466842d1836a 0x1f5c17d83630e0e 0xad46bb8ddb0e66 0xb7416f8325004a) (w 0x7e40da86530c9a 0x376a15ac3c105a2 0x354217dc2f905f6 0xbec41884d50c8a)))))) (q (q (q (q (q (w 0xb4410281f9056a 0x1934329893111f6 0x6d41e082dd05be 0x4042e88780836b) (w 0x5da15ac1b501fa 0xad416b82530112 0x80c6d84177836a 0x16c20bbc177036a)) (q (w 0xb9c46440d381a6 0xad60128d96836b 0x9f60c0817f04f9 0x1a02168c3ff0ba9) (w 0x188a104c8990412 0xa3418b42d78c56 0xc5e1d0857885f7 0xf8a1d0c5c701d9))) (q (q (w 0x257c16943a98bba 0x1d4a169c4570aba 0x27d454f43c187ce 0x76c4d943e38012) (w 0x2f408d43ed8516 0xbfc32584790182 0xde41bb803f10a6 0x93c0e7898c807f)) (q (w 0x132433a41cf840a 0x101612a8d8285ff 0x1b7a205c34d063d 0x9bc3f044279286) (w 0xa4e1498739049a 0x1fea21eca671209 0x2d7c34b444989a2 0x215c58184b688a7)))) (q (q (q (w 0x1a7223ec7f30ee6 0x102465d44ad84ba 0x137670889088813 0x13a63218cf11211) (w 0x36ea276c2050b75 0x38425c44f78772 0x69c640456589a2 0x46c0b345779856)) (q (w 0x16466d6820c8b17 0x16ce1bc863b19fd 0x18522e8c4cf0a6d 0x58c0a145d38b36) (w 0x23c08081488c7f 0x19166ec81488c87 0x379a112c5570449 0x1d7c3e6466b84ba))) (q (q (w 0x1a261008c208d03 0x2c42345c5190fed 0x1ac469e469d8d4e 0x1b4e0af8a368d47) (w 0x1b222d9c3810b65 0x1aac07d46c98d5e 0x103e2078b5e81f7 0x367a358c6b11bad)) (q (w 0x2463446d98d5e 0x14be356852e8db7 0x1b3a213ccdb084d 0x28bc63b46cf8c5a) (w 0x9de2f082768dbf 0x1c02323c6ab0c8d 0x153409f46e582da 0x1bd63538af4827f))))) (q (q (q (q (w 0x29e201fc189007d 0x1a843c247018d4a 0x1176354845c8d43 0xf1a016c2730059) (w 0x2410443c786de 0x1c1e359879a8413 0x1fb2384c2171b71 0x1ff46a44713804a)) (q (w 0x32635680c88e5f 0x93a1b2c02506c9 0x195c07d424f840a 0x1aa63548d4e81f7) (w 0x35ca01bc6a7006d 0x2246fe46a78d5e 0x177e10285de8d5b 0x191a357c6570e5d))) (q (q (w 0xd1c682472f899e 0x95c09f47358696 0x191e17586468e73 0x185a19ac3351795) (w 0x1c440a459d8b3a 0x37ec12f8e168e8f 0xf34223475192da 0x111e713869e879b)) (q (w 0x22f23a9c25b1019 0x335442b476192da 0x392c45e477192da 0xace15987e08eeb) (w 0x2424485894710fd 0x6d444f478594a6 0x22c41738930836b 0x1e9e35389308f37)))) (q (q (q (w 0x1a723d4c56d1a51 0x37b471d47ab85ce 0x239c475882511da 0x15b6012856c8f5b) (w 0x296441e83411195 0x1ef61c684b28f5f 0x1e723e4c1611c31 0x17023a1c3970e86)) (q (w 0x183a112c5b9044a 0x2541278a2919b2 0x16dc121823a8f3b 0x94c2ba85ba8477) (w 0x1c6c3ce86090476 0x8ee04a8b5d15f2 0x14d2121cdeb11d5 0x20b229ac5371822))) (q (q (w 0x1ef425b88ad01c2 0x210c0a8880c8e37 0x110c46341519b8e 0x174e13985d28f3b) (w 0xf7e1fa836d07bd 0x57c0a247ed883a 0x1ff6253894a8fe3 0x14dc29d843f1aa9)) (q (w 0x13c10986e4901f 0x442372c3130622 0x268c49648418c56 0xcac41f4857915e) (w 0x218612e85fe907f 0x1e9e47687a71215 0x205a431c1551215 0x205a434c90b02ba)))))))) (q (q (q (q (q (q (w 0x1af243fc84d02c2 0xb8417189af01d2 0x7ac039870c81d3 0x22360718d3e9117) (w 0xfce1f983fd0b55 0x2dc21d4c37d0751 0x1f9a44cc8331576 0x55441446a58d4a)) (q (w 0x53442147e79036 0x23142a088c2914b 0x23ce63288ae91bb 0x264247cc4cf12d9) (w 0x1a2c2e3493783da 0x17cc6ee83829273 0x25060128d8e8be7 0x255614583ed04f5))) (q (q (w 0x20720efc1df07a1 0x5644b643d185be 0x34ec0a24959888a 0x25ee080841292db) (w 0x2424483843d177d 0x24a41a08846930b 0x26662538d968683 0x378468382f905b9)) (q (w 0x24241af890c85f3 0x308c49949a3917a 0x26ee3bb84b6934b 0x12fa4dec02915c9) (w 0x13446fd87fb065a 0x35a25fc1a51c2a 0x2bb206bc11b030e 0x30418349bf993e)))) (q (q (q (w 0x2e0c2fb80369387 0x2f1457049c796ae 0xadc68649cb9126 0x4043c742b784ba) (w 0x3fc3dc49d581fa 0x1e40a049db8206 0x27c6134881293bb 0x40c1178159001d)) (q (w 0x5844ee415981fe 0x27ce6ff890493bb 0x264a4fbc64d0f71 0x77c33a49938872) (w 0x16b430d8c2293f3 0x44468987bf0b8a 0xee458b461b865a 0x17f417183fb0c36))) (q (q (w 0x344c53a854710ba 0x4442448d8f0e7a 0x21762e28037065a 0x12cc503c64f0349) (w 0x12e2509c7770c32 0x11bc3608423002a 0x189c4b480b507ba 0xeec2bf89271426)) (q (w 0x236c43e874b076a 0x265c3bb87651236 0x295c2418d130f7e 0x44424485f112fa) (w 0x7c42e28037065a 0xf763b6875b1192 0xdcc56885411909 0x344c3df85f907ba))))) (q (q (q (q (w 0x23242e289b7006e 0x99c43e826302fa 0x28a447643739236 0x290c1b9898901a2) (w 0x26dc04d81e3051a 0x217412a825d0c36 0x1b3448d88db10fa 0x12242f8897d1b1e)) (q (w 0x171401b832d0222 0x2842068c8c9125a 0x1a74165811181b6 0x1cf406882e10506) (w 0x17c44be8d8f0e3e 0xe340d240d19192 0x6c4493865312ee 0x24b4012824d0326))) (q (q (w 0x78c12a8a2911da 0x1114485428395ee 0x5f4360801d0846 0x246c46d887d05c2) (w 0xb3c0e380af1166 0x93430181930592 0x22cc12a8a2911da 0x1a7c3b18d8f0e3e)) (q (w 0x9540208d6286e7 0x232418688171402 0x242a020c02515ee 0x20ca1eec94b02ba) (w 0x252c508815701d6 0x11be04780890f72 0xdca301c25507b9 0x9402083dd0506)))) (q (q (q (w 0x7a457b81f103c6 0x2324186830f125a 0x7c61e085fa8083 0xa0e12c82f11b2d) (w 0xf542828a4d0841 0x33aa178c50309fe 0x3492186c955176e 0xdce0e583bb0cbe)) (q (w 0x1a5a1e0c3fd131d 0x2d4c0b343dd96c2 0x1d6e2ba8c788c37 0x337a3b6c6110e51) (w 0x12a4211485d96de 0x10aa4aac6a70886 0x62c159442b935a 0x6bc14e82dd030e))) (q (q (w 0x3ea14ec00501ee 0x10d20d8c1af0362 0xace30a82510ae2 0x31bc0158baf0c61) (w 0x361a2b8ca3f049e 0x9455846078c0e 0x25f625589a08c63 0x1d14144846b0c4d)) (q (w 0x280c3d887b3022a 0x86c0e485f50bb2 0x2fac1da804d0032 0x363c3888ccd0482) (w 0x295c241869f12ea 0xa262a080d307ee 0x11ae3ae8bcd0e4d 0x176619283571729)))))) (q (q (q (q (q (w 0x17d6012888f1af1 0xa3438f86cd0dfd 0xc541ad8bea8dff 0x11ae60f846a8e8b) (w 0x324a3d8cc0713b9 0x1f9a3d9ce19148e 0xc424c4c1b91736 0x263e1468bd70466)) (q (w 0x14cc32484471059 0x20b2223c825104e 0x209c22386490446 0x2072223c0db104a) (w 0x111c4198ca11576 0x262441388210d66 0x15cc41a814500da 0x1ec44b687270182))) (q (q (w 0x52c0a181b90f66 0x1f9c23587e71052 0x3162223c14b0372 0x38445846b3860e) (w 0x11144cf47b19062 0x1aac29d47b3871a 0x1f9e25780128d57 0xb3a413c3851959)) (q (w 0x2dfc36f4989998e 0x267e53f8b208dbf 0x28924d6c09513f5 0x241918a01978e) (w 0x24c0c04a13800a 0x33dc1138aaf1ace 0x284c4d68a770642 0x1432185a08127)))) (q (q (q (w 0x31443dc45a18642 0x24d24d6c0930b42 0x2c8c282868f0d0e 0x1b4212838d11fa) (w 0x170c1168cf7039e 0x26b463784ed07aa 0x265c6bb87650fc6 0x2524049892711da)) (q (w 0xc942d087b9052a 0x1ab2049c0250642 0xc8c48e809314ee 0xc841a58cf68127) (w 0x180c5d8422d94ee 0x81419083250126 0x330c12645a1804a 0x29dc1908cf7044e))) (q (q (w 0x168640b85a1040a 0x33da301c0830291 0x81453b81cf1892 0x177c04185a08d0f) (w 0x81453b822d19ee 0x28444a5422d8d0e 0xc94191808f178e 0x2ec412a86870642)) (q (w 0x94102822d0126 0x2a92116c6870112 0xb7c5088d79064a 0x23c3dc8cb301fa) (w 0xc7a2d0c0250112 0xd1c292468798a2 0xb454c8d1d1216 0x19546bc8543111e))))) (q (w 0x1b6c3b38a1111fa 0x11bc3c182691262 0x1a1c19283191aee 0x8b404a891d03f2) (w 0x205c044808f0f72 0xb601285a10106 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,8412526041763293757582),(6,1026919682631073939),(7,657604719695413264),(9,14362787926),(15,68915745429563624255717533),(18,129),(22,9150427329909000102008),(27,68726725247035),(29,1139543212648267957),(31,1121512319182250137),(32,9150639005135377096731),(34,109412682498185),(41,12215246902),(42,1085494517749383337),(43,576491541783322641),(49,74962256289190918019350625),(51,66498447071048940081250442),(52,747788327911460538984306098190),(53,114363102445713),(55,12322888955985366491143),(61,12282208409),(62,7870367246532081557994390608412689),(67,123314123386405015691821122),(70,1139536063742148755),(73,9150620991290315456632),(77,1425454),(78,574474002033364376239985836209),(82,128657223434375),(89,124528251687765581851000857),(91,13652112894997371207764),(92,67133518578305132504567109716080394274),(100,9335043359741414146080),(103,24830951459),(104,74962034730071763123576887),(105,576519582752784426),(106,4612231002364838346784),(107,4381525416582241217224683948228744),(110,113811735830675),(111,960671695881713977011655163933),(115,53332220182560),(116,7870322672225898957079418149060642),(118,1139547611097399374),(119,1121528812594897041),(124,1121521666105204940),(125,1035928528602734689),(135,1135043459364593742),(136,270359),(137,576522881690370096),(138,14351864145614343323654),(143,9335156008563756302517),(150,455612715245090992391564951686),(153,8486322025807343861928),(154,9335092958169510043847),(156,1116971880478548015),(158,87971199008822),(159,277330306866150144393750085666),(168,10470162465),(172,7932780074412939157537),(180,102816552206379),(183,57128644883333045166456966),(185,91819019944070),(186,94018043199622),(187,1080966727188471920),(188,124804368777350),(189,837748151007264784),(190,14905419600110310195234),(191,92918531571846),(192,95117554827398),(193,99515601338502),(200,194620672491619),(204,53332488683552),(208,10846928735012546469894),(209,10847144907794660253719),(210,14362820694),(212,1085463728806281351),(216,824254950284402785),(218,1116994974383554617),(219,32438814507037),(220,10201727009),(221,1035927981128999046),(222,1035927981531652230),(225,411078048925822023393198867443441444667426),(226,11806753962473153822752),(230,3416427),(231,1058448728514699406),(232,4026990624),(233,113809252540462),(234,824256598410469415),(238,76171219020309195453202601),(239,128102769434758),(248,8670996659617236730030),(249,2515266397298923014271456770277404),(250,576493741612130330),(251,10994736881380184383498),(253,1085463729074913426),(254,1058442681200779430),(255,8892357582454706020559),(260,129205167112331),(261,76473745654671270527770769),(262,1053937981860438154),(263,1053944578930204810),(264,136353804632167),(273,4722830402015615115286),(274,1058470170803470504),(276,927825094242844729),(277,194070379642930),(278,1117021912754937976),(279,118207634554904),(283,3288653839),(285,8892389116447922110639),(289,8855473096552094556231),(293,12683968544),(295,1058448728581857422),(303,563003285104230429),(309,2271877479334687806636249575604240),(310,8670987630975894544518),(312,13577366650333239713809),(315,15772434637),(318,8855234388181939994758),(321,576486593578401817),(324,1427416490872854581979107158318139087715090466),(325,1139543212648169648),(328,11289668611578937106450),(329,596756014607177867081553363110),(332,102266796671155),(333,100067639189650),(334,5132014196879569847026981633466503),(335,7637848362908904669318),(342,13208337187768711700553),(344,4722911482202137485337),(345,72845455409661261185933454),(346,3758489632),(347,38690090848694060877996064),(349,1139547061006074068),(353,9335106446426121814154),(360,277331515939638287204440408098),(361,9335137998015148204239),(362,4612208486565724749856),(363,1666400589724794930),(364,102816619511975),(376,63473328333144050939199502),(380,37886791143605540932545076570524688534),(381,576493191587774490),(382,1932092074401251350),(383,1121530463204606041),(384,1121522215793639576),(386,136351858475160),(387,15772303567),(390,76473708761182572010389648),(394,576493741612023834),(395,8560329705973458714759),(409,13872496542763753201720),(410,114852675792886373519155245),(416,1135033560404377661),(417,6862837367098044964922),(431,563012079788089376),(434,175925887369248),(436,139100838666349),(441,277330306792439746886575341625),(442,14794739153262386675778),(451,61055476693919191173169174),(452,563016480049291293),(453,428),(455,62126165450784),(456,70376529477682),(458,11437508292489815449622),(459,846849518089030855946956030024),(460,13318999609771288756258),(461,846779546564911238),(464,76473745654670720771915854),(465,968388282986668167),(467,343),(468,75264524660125465249964237),(470,76473192009120588999245958),(478,1121528813870096557),(480,2515288693821595278891962281033762),(482,1049465170840576134),(483,247614305056154502556540813318),(484,4026925088),(486,38689795655747387625971726),(488,101713215168600),(489,85768349917243),(492,13872496542762679066649),(494,9335043406478376927403),(495,55497419007054343252594314072614830150),(497,1053955575053140115),(501,8671005660219421343883),(502,1139543212648169641),(505,1630361895557537869),(508,1026942225639629000),(512,124523344331401877609070604),(514,9335137998015349202993),(516,111611974221965),(517,139100771729565),(518,9298244509318241452204),(519,1941709),(521,13892763783),(524,123324084749819051956928562),(526,1504246261309063238),(527,1058459725644046478),(528,1504246261309063182),(529,1504246261309030414),(530,1504245711217672206),(531,132505983983792),(533,8295822478326986686158001364287520),(542,128658296299616),(547,10200817688),(548,5608458770086332391440),(553,139102986543292),(554,1026937277300465809),(558,544997684231667760),(561,12617998387),(565,7932820613957350989848),(574,4722803380417850507286),(577,3416435),(590,1085497266461343889),(592,1053945129088696458),(595,131953073455153),(597,131951059410991),(598,13577366650333239574575),(600,1117027413601517748),(601,1540279456911474758),(602,12617969311018801217558),(603,1540279456911474710),(604,1540279456911376406),(605,1540278906820018198),(606,14430060691),(607,41875022763439670562486272594660417568),(610,14430036110),(620,123314123386405014953541657),(622,1080981568514555993),(624,2434136767347830231678982132613144),(625,12987070831177098764368),(626,1026940026482163865),(627,13556752467),(628,131955220938833),(630,1062978719843836079),(634,136354006220952),(635,297137347494756763937762803746),(637,1026941675883823304),(638,14765604947),(649,307039356319737415769300418588),(655,1139536064882999453),(658,58491143595836943550005854831098126368),(659,12987052816778052313120),(660,12322888959833724805134),(661,113813212414094),(663,1441218403963764753),(666,871582328814471303771961622607),(667,12987084341976316444704),(668,12987084341976316379168),(669,12987084341976047943712),(670,1360112928807854094),(673,1917155),(674,9298244509318241714379),(675,1441220604195176496),(686,1085492868750647503),(688,932341339932147846),(690,12618009843414642122777),(694,353),(696,4888642615820090189410923829395631),(697,16980263069),(699,579424854020289055635369484460),(709,534845713499540787448108941448),(710,13282196222757367775272),(711,13282196226605859799080),(712,70728875868538639284846730),(715,13892903047),(718,8892393607402762928297),(721,623996742093032377854448730280),(722,1117024664621293736),(724,623997044324487280414646984908),(729,139104932765884),(735,1062978719843696715),(739,9335137998015148269772),(741,9335169526511544508630),(743,136354006221005),(744,106390195037559124419862560),(745,1121528812326477993),(746,277331515939561726010775109666),(747,307042076882487431396084695084),(748,911200342474686613275548295225),(751,9298217483319410811053),(752,139103993348301),(753,1139539913509036205),(756,1085492868750647441),(757,9335174029561348718773),(758,14362001441),(759,9298240006267967209642),(761,1058471271321952460),(762,1116992773347049504),(765,8670987641971212140682),(769,11745280145),(770,59822521210098784730594229708680224808),(771,72846525437937515333279914),(776,9335137994166387581104),(781,72844237739893265418879118),(790,16175112400),(792,66527433523256),(796,112443752373287389384572978),(799,10268885137),(800,138555110105300),(801,12282355847),(802,103366643572878),(803,299616551934913580619228512281),(812,1117020815256895700),(820,463901001410535438),(821,8855491099951259574315),(823,116010692018355),(832,8633796882710530146410),(836,1085496717980688557),(837,139104865886413),(844,8634067137725466263756),(846,1441220604195176480),(847,3473536),(848,37783396411922746716946464),(849,1441214007192444960),(850,563013732344275036),(851,508960090113040416),(852,544997684231733304),(853,12987052816778656350240),(855,9298240003512141021240),(856,11806479219253095694365),(857,71032140341110422501408902),(858,8486466158039661658246),(859,96722736381154323641860128),(860,14499438098204019736582),(861,3449191),(862,14315123789751604543522),(863,3187019),(864,14942159955973048975366),(865,1139543211708489904),(866,15089887040847405711394),(867,13355924648406880313355),(868,12987016787981637378080),(869,1720525),(870,3547451),(871,9150670557827942711496),(873,10537345171),(875,3318031),(876,15200626076826045120544),(877,128656686112915),(879,1139543212715114672),(880,13577312604388260962351),(881,130872123606985967155937327),(882,52174349017582079009859655311515041832),(883,14430060686),(884,3547417),(885,3186971),(887,14499591230488700059682),(888,563012083009732650),(889,14794739135668052885538),(890,4611951761595419590678),(891,96217536315537),(892,413),(893,3186983),(894,76473708761182573218447534),(895,130872714015360478022664247),(896,563003285641101341),(897,102816552403090),(899,4464621025927824343072),(900,7383589410300383433029353218596896),(901,129204361674891),(902,4722830383870988599310),(903,24181431311148993462222862),(904,3547439),(905,8855364982672240377944),(907,129206576603334),(908,8633913996085943459883),(909,846820506821127387566534443087),(910,544988887400448032),(911,3547447),(912,614054529363309102598229131288),(913,3350841),(914,1139543212648317098),(915,684627416971264024),(916,1139544862318485724),(917,134704537428114),(918,3121467),(919,36574286124867380379582496),(920,11437526317883374059567),(922,1139535512979595432),(924,277330306866150144393750110242),(926,3547457),(927,3187043),(928,85772108693537),(929,893896075285153764909821575240),(930,38687803155161106098692122),(931,8855085735304879267855),(932,14942313105852063088706),(933,15052993570294320398402),(934,594273485251992125911155195951),(936,623986463087249809726000201760),(937,79171280052271),(938,9298244509316631068777),(939,2028404386284037923462673126735878),(940,4103505916690493054526937070523963172245274690),(941,8892389116445774422183),(942,118208238592135),(943,10738606219),(944,6862765304556137431072),(945,3481935),(946,3514703),(949,1035908187906162790),(950,76473561187229983676276912),(951,2810177),(952,623984045235574551670631890976),(953,3449175),(954,102264782405665),(955,3514711),(957,11585037196439035723823),(958,132506923581645),(959,38687840053155602192711712),(960,1080944184179867760),(962,113648177709826068980858976),(963,15772278877),(964,1080952430986657816),(965,576493741612089370),(967,702641815480746012),(970,576491541783379985),(971,1085497268139327537),(972,139104060383445),(973,1117024661197946937),(974,8855274878243026100282),(978,8633913992245169733770),(979,9150666037728257966112),(980,614090802635468669987398058016),(981,11806479223651947700256),(982,5030631862445306618670890688569376),(983,138550948626493),(984,8855256894083166822423),(985,2596403474235204747070208190103569),(988,1116972981198831736),(990,12618036865563303231567),(991,3481963),(992,13577312604388663763017),(993,129207784177803),(994,139102583742621),(995,4722848401019082522671),(996,100615851221127),(998,1053922586415644778),(1002,34155733486843123370377230),(1004,15772385485),(1005,1085497268072161425),(1006,16980467917),(1007,76473450479738993235148974),(1008,1026919683100868776),(1010,68727597662268),(1011,963870381386031127),(1014,6774587281134563385326454354542662),(1015,576527280542253112),(1016,10537345166),(1017,3440768),(1018,11806492700365767835677),(1019,1139547061341618381),(1020,2454431560583041301546289728946210),(1022,8855220860889174868000),(1023,626470506366937860168507170961),(1024,76473745654662473696542925),(1031,67797767510161627584789409332214644768),(1038,68727597629496),(1039,100616052613262),(1043,936862531476611143),(1051,14362468491),(1052,113810192122001),(1055,927827290380279867),(1056,563016481458970684),(1064,111611974123661),(1065,1121521666105114777),(1067,792356587177355434948380983328),(1069,139104597278893),(1070,9335137998015148032176),(1072,13577380161132188794927),(1073,136347495178269),(1074,1441220603993653277),(1076,136349106503713),(1078,38690090862199362336251929),(1079,125903880405126),(1081,1035945575999725773),(1083,1396182408629755942),(1085,14765695123),(1087,1116981226327212048),(1089,116009685147786),(1091,2150183023526277184971203076702218),(1093,38689426612764127604891659),(1094,11437373171306787553299),(1095,136351656902713),(1096,9150404798711757217846),(1097,129205167079599),(1098,118209245290641),(1099,114852675792881974466011165),(1100,96723215838844014482128951),(1101,15772336267),(1102,680124364347875382),(1106,85768349687833),(1117,1117010367815032890),(1134,1053968769124950074),(1145,1053968768856514614),(1148,4722911471756710117408),(1160,963870386017124491),(1168,9298276004824792498293),(1179,91277847448039477437923375),(1180,9335169526511544598745),(1181,4612231004563592970269),(1182,12322934001327489499206),(1183,623997044324487271618285527244),(1184,432),(1185,125359158403281),(1186,9335151511563212128460),(1187,1117019159009239136),(1188,1884387),(1190,1117024659184681049),(1191,6862873409089941487648),(1192,3449209),(1193,3088705),(1194,826978101976098343806891646990),(1195,3481903),(1196,4722803380417313579025),(1197,1116992771535577142),(1198,36574286124865180886564896),(1199,139103523545288),(1200,846779546564903046),(1201,14430101639),(1202,11142315338119445266446),(1203,576491542320398358),(1204,13356005721448725102666),(1205,1441220608355901472),(1206,1310855),(1207,891425031574052344718489354278),(1208,116011027480723),(1209,1630433364417462346),(1210,3481959),(1211,576519583088295974),(1212,544999334170386520),(1213,13893034119),(1214,91282754466637057448337422),(1215,1139536064144818376),(1216,129205234262155),(1217,129207381934287),(1218,109417084915129658790117450),(1219,8053850166),(1220,1396146124410372111),(1221,576519583088328746),(1222,1058448728514674830),(1223,777520038636113978410867761199),(1224,11142297321521979711530),(1225,132498466873425),(1226,1441214006924009504),(1228,8855220860889174835232),(1229,1121528813870252208),(1230,1080949679992578107),(1231,573056111362946665226179782618938014498850),(1232,11142315338119512449038),(1233,9298239979321207152672),(1234,9298239938636793921578),(1235,124523824041332732282142752),(1236,14429905038),(1237,1396182408629731366),(1239,14315123789751940145186),(1240,132502963167313),(1241,1139543212648366288),(1242,1139543212648317130),(1243,15089945614031377539106),(1244,14429716633),(1245,1932092624492707862),(1246,114363102060679),(1247,64683139704580399163506713),(1248,13892968608),(1249,129206509035667),(1250,891353100192605840606174502952),(1251,38690238422646651359813664),(1252,9297816617319285096494),(1253,9298217461878128738460),(1254,3514721),(1255,2892097),(1256,11437526291494759424041),(1257,3449143),(1258,824244503850336284),(1259,3416379),(1260,851266649558089786),(1261,1117010915222438008),(1262,86321730297995),(1263,1134987379708313724),(1264,80273610948704),(1265,837749804301860922),(1266,132505110650929),(1267,16710811702),(1268,14765646029),(1269,16980238541),(1270,38687840089184949303033870),(1271,657604169670852686),(1272,1053921485226065969),(1273,1035911484024758359),(1274,1053958323832209555),(1275,824239005419749496),(1276,75264635254997320633229446),(1277,96218677321870),(1278,7822338331537795268742),(1279,3383607),(1280,932343540901560454),(1281,307042983687456028022492430370),(1282,10067517579),(1283,15503671382),(1284,16980418780),(1285,3383639),(1286,3088727),(1287,819735405792378934),(1288,1228833),(1291,113809722359953),(1292,84122707042443),(1293,1117010367546597430),(1294,12550750269),(1295,3416445),(1296,13577312604388730871887),(1297,136351656443961),(1298,13892968598),(1299,13892845707),(1301,963869287847886934),(1302,14315123807345938333762),(1304,1135006073687965820),(1305,14765154446),(1306,11745362059),(1307,10738671763),(1309,13577348635934797389872),(1310,128652524994593),(1311,1058448728581857446),(1312,11745280139),(1313,1414163272303042586),(1314,38687840053155601924227086),(1315,12282232979),(1317,3383631),(1319,13429788193594314203180),(1323,3408000),(1325,68722698223645),(1326,1035930179346415677),(1327,11806492700365566509081),(1328,9298240006267967332527),(1329,14905419600110645796898),(1330,927821796849270862),(1332,102816149790859),(1334,1135024762164027481),(1335,136354811551958),(1336,132505715417264),(1337,8855414550312466382990),(1338,3481969),(1339,12550840490),(1341,129206173802669),(1342,131955691233424),(1343,3449203),(1344,1666385743700254775),(1346,127007553347719),(1347,11806492698715896414225),(1348,53330273763357),(1349,12282232985),(1350,132502963200105),(1351,152227352245898735853438927594419108287899711962807457989662466120),(1352,968389381894357081),(1353,1163297),(1354,3383667),(1355,8892393606303452627088),(1356,10537345174),(1357,14429692057),(1359,128656954998922),(1360,8634044615876420984970),(1363,819754099772031030),(1364,833263249520951440),(1366,114363102478471),(1367,103915594293390),(1368,576527279736946744),(1369,134702389682322),(1371,8486466158589753508040),(1372,12550873269),(1373,136349642858551),(1374,138552156962972),(1375,11806461172968749006865),(1376,13208413754460270772294),(1380,62126433886240),(1381,139100771664029),(1382,8053899350),(1383,827020116169976890161529176111),(1384,1630361895557636173),(1385,128653061865505),(1387,100949475365906288218857546),(1388,29922832695026112912244742),(1389,2170465435547780508135207559380998),(1390,13872528070708245995576),(1391,851278747542053002),(1392,129205234262191),(1393,1121528814205984976),(1395,38687840053155602192662542),(1396,1666400589724663858),(1399,1630361895893024810),(1400,1135039063197065312),(1401,1396148323836420118),(1403,9150639005139001606187),(1405,13577366650333038239821),(1406,2040035),(1407,1859767),(1408,1720413),(1409,761939),(1411,13208332681418425950255),(1412,66524144861216),(1413,10268860558),(1414,36574175471422334782791712),(1415,72846488431799447536992288),(1417,1117005969499996217),(1418,8486322025257252274310),(1420,1486230763086635051),(1421,1802323),(1423,118209513709706),(1424,503638508511075218679651362702857299361826),(1425,14765711507),(1427,16980287676),(1428,9298240006267967611082),(1429,9298240006267967496396),(1430,12618009843415447429145),(1431,15827815375333176762400),(1434,277331515939597768003812868140),(1436,15772385487),(1437,1085494517279613073),(1439,9298244509318174605513),(1441,4381495706021261461097490666356870),(1442,113811735707783),(1443,2535581007851665260734022372622370),(1444,1310743),(1445,896312544523829383),(1446,111225787599529900205940815),(1447,626472924366164552817562976456),(1448,9335174027361922941128),(1451,68723436552224),(1452,1139547610761617589),(1453,7627077366491404415415201427030088),(1454,114363102445743),(1456,130305953980587),(1457,487304290122605574901487157182466651111458),(1458,1053959974374490250),(1459,8634067136076064604364),(1460,203424885522482),(1461,13429788193594314154028),(1462,1139547061006074073),(1463,1139543212648112304),(1464,1441205211099496473),(1465,125359158263965),(1466,7748560355297534009482),(1468,1310735),(1469,1441220604195110944),(1470,132506990485703),(1472,1116992773615460380),(1473,576514084792041504),(1474,1504253408134668358),(1475,8296332496021207130562548075782162),(1477,1139547060938694829),(1478,1139547609687875765),(1479,70376529608786),(1480,8892393620597372199057),(1483,15906521293),(1484,1139544862318100653),(1485,13892821137),(1486,12322861933837510909966),(1487,9335043396030130528404),(1488,8486479672687237652682),(1490,8670987639222433071242),(1494,139103523455176),(1498,125357883195549),(1499,1139543210836074669),(1500,12617998496),(1501,9335169526511208620205),(1502,1950085030084952078),(1505,14429610126),(1507,98416425255046),(1508,125358218756238),(1510,14429716627),(1511,3367548648892260790728930442054176270729756678),(1512,14429839495),(1513,102816552444043),(1514,788210208669253766),(1515,1396148323836420134),(1516,100949106403997718168084494),(1518,11806492700365230940177),(1520,100615448510488),(1521,2089335797133173826439968242941962),(1523,34154183757651457591156758),(1525,576487143736950822),(1527,8855139785649448001595),(1528,1504317179809054790),(1530,11806479189566281744401),(1531,14161174670),(1532,16980197533),(1533,100615448510550),(1534,11806492730052850417711),(1536,14362951826),(1537,117661636903051),(1538,963884131992920150),(1539,963870386017198219),(1541,14362992779),(1542,1035927976296177703),(1543,96723215973969597569564704),(1546,1049465171377447046),(1548,1121528814205796553),(1550,1657386792259280913),(1551,10537279627),(1553,68723436568618),(1554,837768498281513018),(1555,96218006077575),(1556,96218006102151),(1558,842266598605668486),(1559,846779546498138258),(1561,842269349062525062),(1562,103366643802285),(1563,10268844167),(1565,11745304711),(1567,111063292403859),(1570,139100771688618),(1572,102816082665614),(1575,96217066496016),(1577,118210050777259),(1578,118209782194321),(1579,7600842267176534622342),(1581,9150512881256066981969),(1582,1135020366264647741),(1585,6936818044912748806295),(1589,128656686186643),(1591,1058470170803527855),(1593,1040445325188653191),(1594,96768768532615),(1597,117112015798416),(1598,59822521210098784730603259450071048264),(1599,12987016787981905813536),(1600,8633913992795529773222),(1603,8486322008206566809616),(1606,1139544862318485692),(1610,13355929156955920621615),(1611,255041945181199821217651351566),(1612,129206576603278),(1613,53330005327897),(1616,136349643120727),(1617,84122774093878),(1618,136353804386393),(1619,7896134288640320413774),(1620,8855473083357954695207),(1621,1053959970750283865),(1623,128104850071694),(1624,9298280541963685331113),(1626,846779546028138630),(1628,8855364996965891448886),(1631,1711436585998450748),(1632,100949106403997718168330257),(1637,8855256877040266960950),(1638,1612347497450889254),(1639,129207918780558),(1641,9298086833846011830353),(1643,108202698242195238399959087),(1645,16175112368),(1646,9298194954321929101383),(1648,1720395),(1649,9298276032309361516649),(1650,12282126478),(1651,1139543212648104124),(1652,76473450479738993033724076),(1653,1139547061341356205),(1654,132505044328583),(1655,824254949210833034),(1657,936862533691826311),(1659,1116991675178483832),(1660,1121528814205796521),(1662,1085494517682217105),(1664,1139543211641249949),(1665,34155733486838174024327200),(1667,8412557571359201657000),(1668,1026919682631073959),(1669,1135039055613829232),(1670,544988887132012576),(1671,18777373921608059924081185396179214370),(1672,139100771582109),(1674,7140022261010161706786314215194656),(1675,139100771754162),(1676,1139514620849135674),(1677,1053941280395296874),(1678,1026919682631098536),(1680,8486430115490425069607),(1683,564555065922452715531917860897),(1684,7140022271288023457899419850735648),(1685,70729023428980979902242951),(1686,810742502202146832),(1687,1035926881885814886),(1688,1135009922515615900),(1689,1630433370859986986),(1690,9150620988537844391975),(1691,1085495067438088337),(1692,544997681010171936),(1696,932341891634348167),(1699,1950125162796302374),(1701,122408351372412926619615298),(1702,1441218407722090521),(1704,9298276037806114144312),(1707,103366643851411),(1708,63145794043468081231188187460934246448),(1709,411078048925814595148352666896638757109794),(1710,203423812059234),(1713,11745362065),(1714,1914089222441812010),(1716,188030850195478),(1717,70729798237268071574225031),(1720,13892968471),(1723,3383424),(1725,11806492698165737947153),(1726,792729753094307879),(1728,1085495067035623600),(1732,108202661326189092844003375),(1733,10884029392041627942946),(1736,12323069112615382417487),(1740,97315369451552),(1742,76473450448206100000374941),(1744,136129065544308750253478729796626371854365),(1746,1139543211641364653),(1747,792356585258722914493660520480),(1748,10537320593),(1749,129758144053387),(1751,792357796324418884868403224608),(1752,100616790794378),(1753,123314123386407213708361757),(1755,1693423836756484184),(1757,297137347494716231541116469282),(1758,2535548817784198423396314847182882),(1759,589390329183402363656569190938310137233422),(1760,544988887400505424),(1762,4722848400468722704410),(1764,815235655328219274),(1765,13872496536165609562167),(1766,13208332681419566997542),(1767,87971199066247),(1768,65289927305010855409795206),(1769,9150404814659709632569),(1770,123616354661145993307029538),(1772,103366643605651),(1773,1080962878159519856),(1775,594245071879327059109264850984),(1776,1026919682966642856),(1777,13208350699117684908079),(1778,9150639005135377129515),(1779,8855491099955487432747),(1780,1080947480969617441),(1783,9150422813660022513722),(1785,1139547057784520813),(1786,9298275989428407902297),(1787,1860035030454779926),(1788,9298239962829606887517),(1789,9298122867041077305433),(1792,132503030800430),(1797,916151800548483178192161341490),(1800,8855401009271242760281),(1801,8855328947281171587153),(1804,100616052547719),(1805,9150512881256066572303),(1806,13892763787),(1808,9335169526509195460789),(1810,9187505471138766872729),(1812,707145415577878624),(1814,842273747645841542),(1815,118209782341771),(1816,1414224295265525810),(1817,9150548929847785488473),(1818,1117024663345430617),(1820,100949475365906288218857486),(1823,1360149213027319846),(1824,12282126369),(1825,14765645963),(1827,1080966172666945587),(1828,788210208736026657),(1830,100615851237521),(1835,10268860561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2512262 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2540168971153d 0x22404787b9045a 0x11be41b8b64805b 0x1104300835d1561) (w 0x946bb87bb0b0e 0xbcc5a38d588883 0x161e012836105de 0x161a174c2e9168d)) (q (w 0x111a2c3c74b136e 0x945fe45a181c2 0x44e01281128d0f 0x1b92356c2010641) (w 0x71e0e3828d05c2 0x34820fec26f03f9 0x23aa372cc8700e2 0x941b347478e8e))) (q (q (w 0xd86012836086cf 0x14da29dc0250a75 0x943324537804a 0x199e01286668ccb) (w 0x198a330c0250cc1 0x942ff4663804a 0x17f601285fc8bff 0x14e2341c0250d05)) (q (w 0x943424539804a 0xd8e01283628d0b 0x2b72300c0250c01 0x944b34767804a) (w 0x1fbe01287ee9297 0x1fca4b3c02516b5 0x9452b47f3804a 0x1a7e012869e92e3)))) (q (q (q (w 0x297a436c02510d9 0x945734997804a 0x284e0128bdc935b 0x2e3a4bbc02512ed) (w 0x945c14a15804a 0x27b601289ec9453 0x1f1a3c5c0250f15 0x944c547c7804a)) (q (w 0x28be0128bea9317 0x2a1a51cc0251b6d 0x9418a4a49804a 0x29360128d7a862b) (w 0x3452292c0250a49 0x946944a51804a 0x29160128a4494a7 0x225a0fac02503e9))) (q (q (w 0x943ca4897804a 0x18e01280628f2b 0xe1a3bfc0250efd 0x943864387804a) (w 0x29560128c0e8e1b 0x15a52bc0251b7d 0x9417d4057804a 0x1fd601287f485f7)) (q (w 0x1f252cc0251b4d 0x94111407d804a 0x34e01280d28447 0x174235bc0250d6d) (w 0x9423e45d1804a 0x1d46012875088fb 0x1d823b8c0250ee1 0x941c84761804a))))) (q (q (q (q (w 0xf3601283cc8723 0xcd252fc0251b5d 0x943d44335804a 0x14d601285348f53) (w 0x37123fec0250ff9 0x941584a67804a 0x203e012880e8563 0x222a42bc02510ad)) (q (w 0x946cc488b804a 0xa0e012828294d7 0x266225fc025097d 0x944e34999804a) (w 0xade01282b6938f 0xbc2430c02510c1 0x944ac42f1804a 0x10ae012842a92b3))) (q (q (w 0xa2247cc02511f1 0x943a24289804a 0x9601287b28e8b 0x5f42c682171321) (w 0xffc1dd87490f42 0x29d44ab88610c02 0x97448d88db10fa 0xffe4ce88c6842f)) (q (w 0x1fca2c6c9471839 0x6140ee47b393a6 0x7766fa890c830b 0x21863dc802d0c89) (w 0x29d615f8c530e05 0x744173864b0459 0xc841928bcd0296 0x192c496422d94ea)))) (q (q (q (w 0xc9411681d105ce 0x29d45e6814b0642 0x2074064892e845b 0x3602213c4c9084e) (w 0x109c26383ab078a 0x215c17389f11256 0x1ccc325864f10c2 0x289415f8bd10df2)) (q (w 0x9140418bcd0296 0x29d418c80ff0292 0xb2116c22d040a 0xc9432581d105ce) (w 0x52c1168319863e 0x29d407f8149179a 0x8b40618318845b 0x3fc0a48bcd0296))) (q (q (w 0xb9c49d422d94ea 0xeae17281d08633 0x8b42d38aa114e9 0x283a116ca7508ee) (w 0x194c02943c58ca6 0x38bc5e9422d845a 0x1ecc167422d845a 0x2241038b14884f)) (q (w 0x10e429c48618006 0x27c644782b49277 0x47a53ac28d1295 0x63c34b86950bca) (w 0x1a7c2a08d64823f 0xc44396868294f3 0x2a0e38889408e5b 0x230a543cd471281)))))) (q (q (q (q (q (w 0xe4254ec8c512ee 0x1b34143877b0556 0x15f4666477b9282 0x17fc27b85fc9543) (w 0x10664db841889ef 0x23144618de3113d 0x2a8e2268d0e936f 0x38a2552c5050331)) (q (w 0x1f3c31c4aab8eba 0x22f435388b89563 0x1a9c4514ab5918e 0x22c41728a749587) (w 0xa345334a759062 0x4f660f813c94cf 0x26a562c7011169 0x132455246b78d6e))) (q (q (w 0x2a964538155114e 0x20ea563c14f0e01 0x1c044534aa5954a 0x32256ac83b0992) (w 0x2c8c6174add911e 0x2b244584ae5971a 0x22c22f2c3250bca 0x2b241e484390f2e)) (q (w 0x1794348867301ce 0x26c2648ae5064a 0x2a9445580f9114e 0x2084453814f045a) (w 0x53c562883b09d6 0x13242758821114e 0x139456e414f9076 0x179645984c91156)))) (q (q (q (w 0x2b243dd86290bb1 0x22c458686f912f2 0x2b5445a85e50fee 0x193c45688a702aa) (w 0x8b404d814f1166 0x53e41d84c9154a 0x1424551868b1161 0x2a240cc80e705de)) (q (w 0x215445488b303a2 0x227c19584c91142 0x22c22ecc83b02aa 0xbb455184391002) (w 0x22a40e88a8901ce 0xcac26488a110aa 0x227c284850502aa 0x176427588211076))) (q (q (w 0x13240aa8199029e 0x13ae45a88a71076 0x229c447815503a1 0xcac45580f909ca) (w 0x53e0a7889f1076 0x20ec26481550e01 0x53e453814f09d6 0x12ca275c6a71161)) (q (w 0x36cc33083b10c32 0x84c30a86c50af6 0xd942d785ab04aa 0x1a544bf832507aa) (w 0x10e41bc8497091a 0xe2c3bb86f90fae 0xbbc179869f0f7e 0x84e28284c90192))))) (q (q (q (q (w 0x29c42d5809d11e5 0xe0c32c83d50786 0x1efc34c82130a02 0x150c4a0869f0e7a) (w 0x2db42e585c3115e 0x215445488b30b9e 0x53c00988ab1142 0x14ec21c883b0a0a)) (q (w 0x23cc4b942138992 0xe0c1ea86491832 0x22bc4f488ab0a02 0x16ac32488f28787) (w 0x1e644bf85c307aa 0x1efc1e18379091a 0x27a42f988af0d3e 0x23cc63e43c39156))) (q (q (w 0x103c35d8ae3115a 0x4c45486990fe6 0x228c32b88b1029e 0x125e40085c6829f) (w 0x10fc3a487a1029d 0x228445483c31146 0x84c24b85090a1a 0x132429d84391162)) (q (w 0x53e45585051076 0x170c2fb824b0d2d 0x140447983d50b56 0x1a7c3df88af0c92) (w 0x1b1419e83c88427 0x1c1c17982ef1546 0x27a42f982131166 0x1b2422688a31b66)))) (q (q (q (w 0x2154454853b029e 0x141426488ab1142 0x53e2b6883b0a12 0x30dc51b875f141d) (w 0x5540a742139006 0x5540cc414f9076 0x229c0a7883b0992 0x52c0a98212829f)) (q (w 0x229c56387011042 0x53c45a883b0992 0x22cc447881c829f 0xf4445a41538992) (w 0x3341e78b9f022e 0x13fc246847909e2 0x66423e850501b6 0x4c0a788a70992))) (q (q (w 0xe5c50341179166 0x1b143a7874b08fe 0x22b41b283290dde 0x22c44bc86c90bf2) (w 0x227c45088551152 0x1ddc37c87830e66 0x229c0cc83fb0716 0xbcc17783b90992)) (q (w 0x14ea109c8b30cb6 0x1be439943978f06 0x283a1e7c3610787 0x52c51b807900fe) (w 0x57445343d19526 0x1a7a1e8c3d11006 0x56c45344978ec6 0xc421e8c3d11042))))))) (q (q (q (q (q (q (w 0x96c64b44f18082 0x89c0c686108adb 0x10e460c45cb9732 0x179c60c45d99452) (w 0x26c03886688bcb 0x203436f825504de 0x176448285e50bd2 0x257c346851501da)) (q (w 0x179c0c685050b96 0x20a41728a6a8b97 0x214c29b86170bb3 0x14642e584c91286) (w 0x179c282895f0b32 0x146637c8783031a 0x14622e5c45f1721 0x257c2cc85cb02a2))) (q (q (w 0x192428e85e7031a 0x74416086228a33 0x230c46288dd199a 0x172e3f98a7f0d76) (w 0x13f614684fd0c49 0x100c27e81510b95 0x18a46808bb701de 0x2d442bd87f314fe)) (q (w 0x8844a487250b32 0x179c34b8325077a 0x216c0c6863b1b4a 0x1a5c113860f0a32) (w 0x22f2077c5e70a32 0x6d40e883bd82aa 0x1cc44914403907a 0xa3418887c715ee)))) (q (q (q (w 0x250438f86cd0806 0x25245dd86fd0136 0xd441a58325057e 0xd8227ec0ef19d6) (w 0x26c57b82e7131e 0x1b34188871f0e7a 0x89c37f4361851a 0x25040778ceb064a)) (q (w 0x146417380408a33 0x7d4366831106c2 0x33ac1a583251282 0xafc201828d01de) (w 0x33ac1a8834b064a 0x15ac2dd404181de 0x13f42f3860f0442 0x3bc67582270082))) (q (q (w 0x3be431884c8083 0x20f21b0c35119d5 0x181431c43bd877a 0x1bcc36287cf0f46) (w 0x2d8a201c2e105c6 0x288c0e244fd84b2 0xb2c0d182c88a33 0x15ae26786a88347)) (q (w 0x1666223815b1149 0x172e415814d1089 0x14022f2c19b15b5 0x146e1f0814f0a36) (w 0x22cc4ad87550cc1 0x19dc26488ab01f2 0x13fa2f3c7f312a2 0xf542d586791aba))))) (q (q (q (q (w 0x29fc0e685e71742 0x6643f989710a0a 0x229c26483d111e6 0x22ac28d85f3115e) (w 0x17a63d089668bcf 0x254433083b90e92 0x1fcc07383fb0a0e 0x1924459895b0332)) (q (w 0xf4445088a90ab6 0x39a2fbc8a70992 0x17dc2f385f98872 0x229c26483d11162) (w 0x13241e885f88bcf 0x22ac27d45f9914e 0x132445381990a0a 0x2c642d544fb87a2))) (q (q (w 0x22bc45688f314f2 0x28b445886bf0b8a 0xde41d78649127e 0x228c33b88a11152) (w 0x228c2f984fb115e 0x73407383fb0bf2 0x66428388ab12e2 0x18161e884c9114e)) (q (w 0x22141b282831b79 0x22a44cd8b3b04aa 0x1ccc1e888a110aa 0x2c6c38d46118df2) (w 0x22c440184fb0c22 0x18142218445087e 0x39c0cc85050bf2 0x1dcc45384c907a2)))) (q (q (q (w 0x208407c80130fe6 0x144a27dc8ab10a6 0x2284454871b08d2 0x49c264843f0c92) (w 0x214c1fd88a7029e 0x17e645580f90026 0x17e445188ab0be5 0x39c3f9877309f6)) (q (w 0xf4426488a70332 0x11a42448a148bf3 0x17e4479851308d3 0x49c45088a9089a) (w 0x39c0cc83fb029e 0x4c45384c907a2 0x192427d88ab01f2 0xab61dc82ac8bf3))) (q (q (w 0x171c47984690a26 0x192445685f91162 0x3e400984fb116a 0x49c45588a11152) (w 0x39c0cc83fb029e 0x1aec45384c907a2 0xcd414840f98fe6 0x1984150846d0ff2)) (q (w 0x207438a8a150c46 0xab4289874912b6 0x22a445688f308d2 0x53c09388a110aa) (w 0xf44073819907f6 0x1aec4a888a70992 0x25c450f87f314fe 0x2102148c8af1166)))))) (q (q (q (q (q (w 0x1d243d089671b7a 0x207433083b90396 0x2154454850712b6 0xfec45384c91142) (w 0x200434542a19166 0xab42fb88b4855b 0x39c21c81990a0a 0x229c1e886a71162)) (q (w 0x256c2f442ad8992 0x22cc45088a91a96 0x11fc3a18966866b 0x193c00985130912) (w 0x39c4a8877307f6 0x132433b81990fe6 0xf4445088a90ab6 0x17c4453814f024e))) (q (q (w 0x1fcc4a8833489f7 0x17c427d88b50332 0x229c1e8855b0992 0xa8445744fb9166) (w 0x228c455855b0be6 0x13241e880e70332 0x3e43f98951114e 0x122410986608b8f)) (q (w 0x22844548513022e 0xfec3f98951024e 0x13d40b28707089a 0x53c07384511006) (w 0x229c45888b30332 0x171c32784c907a2 0xd3c710411781f2 0xd844018cfd154e)))) (q (q (q (w 0x22d427d83af089e 0x39c07c85c7022e 0x53c1e884c91146 0xee42894117914e) (w 0x54c44787670c62 0x53c09388a11152 0x39c1fd87f312a2 0xf4426488a70332)) (q (w 0x17cc14841539166 0x3e44558417022e 0x111409e8802822f 0x57c00981171146) (w 0x229c07388ab09ca 0x54c0a783d10992 0xd3422940f981f2 0x45e07c814f0a42))) (q (q (w 0xf544c582ad1159 0x140445188af0e32 0x221408b89eb0fba 0x3e40a788b50a42) (w 0x4f60b2813c822f 0x1da405b85410541 0x254433083b906ea 0xfc445480e71166)) (q (w 0x141c3f98a7f1142 0x1324453895b0332 0x3e42e7849f07a2 0x6443be8cca82a7) (w 0x2dc29f8153115e 0x352c1ba87910ed2 0x254453f86610772 0x6643f980e70a0e))))) (q (q (q (q (w 0x22cc2e7895b093e 0xf4445088a90992 0x45c07c83f1114e 0x3e428d8ac2816f) (w 0x54e45384c907a2 0x14fc3be85f711e5 0x54c458811701f2 0x17dc54788ac82cb)) (q (w 0x1aec05b8657115e 0x25c40e687f314fe 0x1da46a587a102ca 0x179c451843f06ea) (w 0x141c45480e702a6 0x229c1e884c90332 0x228407c83f1022e 0xf942ee8414816f))) (q (q (w 0x11144018065016e 0x54c45885e71146 0x66407385050872 0x229c0a783d10992) (w 0x196029811701f2 0x2240478e4913c1 0x228c27588a6816f 0x38457940f987a2)) (q (w 0x1fca08bc8a7117a 0x5744f0414f94fe 0xca45904153801e 0x47601e811c82cb) (w 0x84e04781b304a5 0x2032148cca711c1 0x1dbc52442a18892 0x16841c787b0855b)))) (q (q (q (w 0x92432243619296 0x172c0e843758642 0x2a1a20ac2491616 0x33dc20a83230502) (w 0xd1c68c8dd31a12 0xc240b98375064a 0x6ac0d9819317a6 0x105632880530c92)) (q (w 0x9fe13f87350e49 0x273429b842111c1 0xd94399873b1496 0x59c274811b0992) (w 0x140c1ea84ff0a0a 0x9fc0eb827303b2 0x2ec06181430296 0xc844498325178e))) (q (q (w 0x814565825517a6 0x30b4041809500da 0x28fc102898d0426 0x75e20a865117a6) (w 0xd8a0ecc08f1865 0x250439e827385ce 0xc7c0a5832504ff 0x2a7c23780c318d6)) (q (w 0x19445e98095005a 0x194458480528893 0x112420a825104aa 0x1944324805303ae) (w 0x2c2c61d87b8889f 0x2f4c549844f13e2 0x75c224825104aa 0x194420a864900a6)))))))) (q (q (q (q (q (q (q (w 0x182c0ed85a483af 0x76e54283a50af2 0x76a0ebc1d70135 0x29820edcc730366) (w 0x84c14f85750476 0x194404a8205131a 0x2c2c19285f48477 0x52c0a48bd5196a)) (q (w 0x19445e98649028a 0x8ec2a181db012a 0xbf41c541db8c92 0xa7e3378a9e8477) (w 0x194418f846f052a 0x75c0ed824d040a 0x91419040898112 0x4bc27f40898112))) (q (q (w 0xd5433780bf0286 0x194453b83230e06 0x6e217ec08903ae 0xb9c0e8814b146e) (w 0x1924029802d03b2 0x22419282fd0ca2 0x7c4e540898106 0x28c200fca6119b6)) (q (w 0x29dc6ed8d1b1082 0xc84192801f081a 0x19242ba856f005a 0x22412382490356) (w 0x220c54f401f83ae 0x944534824f0292 0x95454983c8805b 0xb60ed8325005a)))) (q (q (q (w 0x26041ba821302e5 0x5ca044c205131a 0x229a0b9c1b306ea 0x274c3c182cf0a4a) (w 0x58c14087f30df2 0xc6c06d814b02be 0x80c5208a35180e 0x5ce009819302e6)) (q (w 0x252a0d9cb0b1b91 0x6cc447805308c6 0x52406d82530406 0x38cc40e417382e6) (w 0x2a9c5188cf705ce 0x3764018817e8367 0x27ec2bc82030292 0x5cc0d981ab195e))) (q (q (w 0x76c01680890a86 0x194432481d7003e 0x8b404d402d8136 0x63c28e83528113) (w 0x155c2ac8693031a 0x273c2e841739412 0xb7c17f41ab84e6 0x15540e881990367)) (q (w 0x5545048505064a 0x1564349834d108a 0x75e0b989030aae 0x5541928dd303a1) (w 0x1564349834d108a 0x6240b989030aae 0x7660eb818d031e 0x7643298e330331))))) (q (q (q (q (w 0x554504850503ae 0x1564349834d108a 0x6240b989030aae 0x2a8a0b9c18d031e) (w 0x246429b80e70a0e 0x95433a8cdb0992 0xf243c182df05c2 0x15242ac86f903a2)) (q (w 0x240c469886b0aaa 0x6240c781731462 0x75e32688ab031a 0x95407381b30569) (w 0x15643068cdb0872 0x6ce48185570aaa 0x26420ecc5c514f1 0x2454276809b04ba))) (q (q (w 0x78c0d9891903b2 0xc9419688c10642 0x154c4a081d70e22 0x34bc0b98a310aae) (w 0x63c0c4818d0c92 0x23920d9c64d1156 0x8941ea8ad71656 0x1d8c481837f0aa6)) (q (w 0x6240c781730d3e 0x2adc47241d79232 0x15044b483d50886 0xdec48c81d7122a) (w 0x28ac6978a311206 0x63c0b98971039a 0x75e21c818d0312 0x32fc35282a705d1)))) (q (q (q (w 0x287c29684d70666 0x1fcc4b8897912a2 0x28c4469886b1242 0x63c0c6818902e6) (w 0x18b448c844d123a 0x62469789030872 0x76e0d9818f031a 0x63c32788f91455)) (q (w 0x2474481818d0312 0x161433142138366 0x194c4558dd30856 0x254447a84db0e96) (w 0x23e407385070a16 0x34bc490871d0fe6 0x234c43585490426 0x24740b98a311206))) (q (q (w 0x6340c781890366 0x193c0ed88aa8427 0x374a0edc2130ca6 0x28c40eb881d0ca2) (w 0x10e4316891d02e6 0x6240c6818f1c66 0x6ce0d9821303b6 0x22ac71982e70fdd)) (q (w 0x5cc328864f1242 0x24740c7818d0312 0x334075811883af 0x30dc07d886f0606) (w 0x21144158d2d183e 0x29bc0aa815b02ba 0x240c0c68189031e 0x75c48e81b30296)))))) (q (q (q (q (q (w 0x2f3461b89fc8233 0x57407a8d2d1432 0x6340c4837b031e 0x52c481838106fe) (w 0x1fcc4a883d91056 0x46432988ab1242 0x6240b98903123a 0x4660d9818f031a)) (q (w 0x30dc60f8a3713f9 0x5540ae88451a5a 0x6340c4837b031e 0x52c481838106fe) (w 0x13cc18041738366 0x464325864d02e6 0xf3a08cc38106f6 0x2a8c5144173864a))) (q (q (w 0x114413485fe8313 0x63e1f78abc831b 0x2fec0ad84d1070d 0x1c346518a0f0e4e) (w 0x22c014806d01b6 0x193c60041b383a6 0x1f340f681b31a5e 0x5e41918c2503e2)) (q (w 0x5d40c0818302fe 0x22c0e989ef178e 0x3040148417012a 0x199a0d9c11909f2) (w 0x231a0e9c4b7141a 0x129c1b241d7871e 0x1c0c2c884a083b7 0x89653689348427)))) (q (q (q (w 0x19e1be848f00cd 0x26f2116ca7d08f1 0x3012123c1190aba 0x4646674249820a) (w 0x2546058bd4849f 0xba608281010182 0x46422a848f1c85 0xbfe505839685fb)) (q (w 0x41406082fd0459 0x13440ad80e6845b 0x4040608be113c2 0x10e411682fd8492) (w 0x3040828c02845b 0x2a40b084088603 0x10d42198045014e 0xbf4228800f010a))) (q (q (w 0x6040bf878104fa 0xba4116830113c2 0x29e08080f30182 0x8b62048b9b10a1) (w 0x275213ec2f513ed 0x3c09580a902c2 0x2dc4524810b04aa 0x1ba43c1853706ce)) (q (w 0x12d43bc8a0b0e7a 0x36c1c28045085a 0x26c0bf80f308ce 0x56c12484d10ac2) (w 0x3040808be104fa 0x1ac02b800e808b 0x9f42b0809b008a 0x116060810117c2))))) (q (q (q (q (w 0xe1400782ad0969 0x114219842f010a 0x158404d846701b6 0x9f40ad824909a2) (w 0x116060810117c2 0x3c3c6873d1491 0x11421c845b0a76 0x26c268815b04fa)) (q (w 0x404060856117c2 0x1e0a022c0a70492 0x6e4150853b1bee 0x15e233843908b6) (w 0x112053c3e9086d 0x8ea022c1051816 0xe14124846701b6 0x1144f789e1014e))) (q (q (w 0x11606084170202 0x2642008df31219 0xe403088650256 0x1b74368874b0196) (w 0x1bcc37786c5057a 0x31c2458281015a 0xc9410c82ab077e 0x43408582cb0392)) (q (w 0x1ba438f8a5504e6 0x1de450586290e7a 0x242c25b886d03a6 0x119c06d8ca1060a) (w 0xb9448088d110ce 0x41c00888a71052 0x251201cc0c1093e 0x13e41f3848d01da)))) (q (q (q (w 0x18620b847913d6 0x105c123848d01d9 0x18639580608133 0x262a053c0c1121a) (w 0x1bd448288bd02d2 0x36c1f389070c92 0x11445383d50182 0xf5424f8039014e)) (q (w 0x20a402288a705ca 0xe426180128073 0x10e417f4039808a 0x41c65289bd096e) (w 0x30423380db0026 0x1e5400740a7808a 0x10d4035809b00b6 0x40c26081ff16ba))) (q (q (w 0x4ea056c1190182 0x3474116861b068a 0x94c0fd89c10352 0x15c3ca809b1ad6) (w 0x24412389bd0926 0x41c60384f9005e 0x30406d80ad0026 0x15e08c8039008a)) (q (w 0x84c04d84bf08f9 0x116c33a860b1a82 0x26f404c848d0922 0x41c603802f048e) (w 0x11406080db0026 0x15c16f888f0986 0xbe1f38039008a 0x1dac04d819d17cd))))))) (q (q (q (q (q (q (w 0x193c1178561141e 0x11406080db0f02 0x15e01783e90206 0x26653e8b9b0ea1) (w 0x262056cca508f9 0x29c21c847900c2 0xc40488039086a 0x15c0608045020e)) (q (w 0x96c007402f805e 0x1b404289e31342 0x158404d81450646 0x3c12d81b68073) (w 0xc8c01c89e302c6 0x2504388809b02ea 0xf9c5e385610f9a 0xbc06080f107d2))) (q (q (w 0x1e3c0af8038801f 0x1f344a08711001e 0xf9c1f48175178e 0x3e060802f01e2) (w 0x14040d981191792 0x57c51a400f801e 0x11e42498066805f 0x52c04281591a4e)) (q (w 0x5fc0c089e1001e 0x51408c80c10306 0x3a01cc00f0296 0xe4048800f9526) (w 0xe4045800e8073 0x1f340ce8976801f 0x89201cca0f0ed6 0x11633186670c56)))) (q (q (q (w 0x28bc4a086e51779 0x18608c838280af 0x257a033c11909c9 0x46400640998232) (w 0x1e08c8006801b 0x2d42053c1190b51 0x4645a740c78232 0x41e08c8b728197)) (q (w 0x147a085c11910a5 0x4645e4410d8232 0x4ee08c87e08257 0x4d20acc1191759) (w 0x4642ae41358232 0x5fe08c83f882d3 0x1ffa0c0c1191a0d 0x46468e41838232))) (q (q (w 0x6ce08c8bb48353 0x38920e9c1190415 0x46400541fb8232 0x23608c808c8017) (w 0xb4a0ffc1191bc1 0x4641d0420b8232 0x8b608c85768427 0x3672123c1190525)) (q (w 0x4641d442498232 0x9f608c885c84a7 0x7c2149c11905f1 0x4643b641f18232) (w 0xaf608c8938855b 0x37a08cc1190539 0x4843e38115065e 0x66c533828d0246))))) (q (q (q (q (w 0x6142d140df832a 0x236c26788d08247 0x193c46784b30c92 0xdbc1b5838b0eee) (w 0x1a740e38b7a830b 0xc9413e429d865a 0xb9c1b3827304aa 0xdbc1b88a808597)) (q (w 0x574468414f829e 0x95413a8807056a 0x81427686070c2a 0x252415f814f116e) (w 0x53c45b42d3830a 0x233424b841c829f 0xdac27686090ae2 0x53c21c894906da))) (q (q (w 0xb4e0c282bf05a6 0x15a4174c9750d3d 0xdac1698889033a 0xb4e0c288d506e2) (w 0xb1417cc64b1ad1 0x236c3f986bb0ad2 0x23541b8836b05ce 0xb4c1d382c5830a)) (q (w 0x10744c985aa85a7 0x1aec3b187bf0ac6 0xdb41b587f30d3e 0x235c0c288d506e2) (w 0x5741b342fd85a6 0x250439e8773058a 0x116c403860f04aa 0x158c2bd860d11a2)))) (q (q (q (w 0x170c1b587f30d76 0xdc434f87bf0b56 0x61446a82d311ae 0x61617e88cd06da) (w 0xb161b8836b160d 0x1fcc53f84630c4d 0xb9c0b9836f06e2 0x61446c825d11b6)) (q (w 0xb1432488d482e7 0x22240b987f30d76 0xb1610a888682e7 0xbe20a7c173029d) (w 0x15a431388db058e 0x1dcc35d8a7f1582 0xdbc1b8836b0fe6 0x5ce46a818511b2))) (q (q (w 0x1ddc0a78d711ad1 0x53e0b9864f0716 0x53c466893d11a1 0x61446c836d06d6) (w 0x32a0a7c38b0eca 0x194c45040cb8a2a 0xe9c2594173829e 0x5cc467836f06d6)) (q (w 0x133c32688da830b 0x233c0a788a1030a 0x5846b1414f82e6 0x53e0a788d082e7) (w 0x5220c2c4970849 0x6bc13642d380da 0xbe61a28d5684db 0x199c332862f027d)))))) (q (q (q (q (q (w 0xbfe03f814885fb 0x292c1cb43018206 0x131421b43058842 0x29dc005431b87ce) (w 0x2e10281cf1892 0x73e1c783611161 0x22c440a815d1611 0xd6c0c4432f9262)) (q (w 0x9645014189829e 0x315a1a2c21b04ba 0x3f400480051c9a 0xd6e0a687f486a7) (w 0x1ccc351879b03a1 0x2c4c1c743618df2 0x110c453436b91d6 0x97445988ad08ba))) (q (q (w 0x31fc242821686db 0xb8c51187a70886 0xe3c153836d1a72 0xd841c589cd0d3e) (w 0x1cc08a421786d6 0x231a1b6c14f00ea 0x9040f1830b143a 0x2c415189af06da)) (q (w 0x1e6c16682c91612 0x21e44588ca91262 0x274c1b58217122e 0xd8434f89570fe6) (w 0xa8e0b08140842f 0x160c2b183b30cc1 0x5c46e6887086df 0x27cc47b437182d6)))) (q (q (q (w 0x1dc422282a086eb 0x133c35542a18ea2 0xdf647c88ec86f7 0x14a21bfc4d10a75) (w 0x24221c0c8eb09d2 0x1ab21c1c5050ba2 0x129c11e43498692 0x7421c3c09b0e8e)) (q (w 0x5dc250439787fe 0xe962b983fe8743 0x1b448484e905e1 0x291c0a4814b02c6) (w 0x30c0028009178e 0xbc447543a791d6 0x52448484e900da 0x1bdc002812d0296))) (q (q (w 0x140048bc70176 0xa6415781870186 0x245e3863e85e3 0x284c42543a9800a) (w 0x2054096815f0956 0x26c37c87330752 0xa640c382af05e2 0x245e380bb074e)) (q (w 0x14d2096c8c7000a 0x141414cc90909ba 0x1be43c184ff055f 0x4b609688eb0186) (w 0x2422178c79b1aa1 0x19e26480670a6a 0xe14212806d1785 0xf542828067098e))))) (q (q (q (q (w 0x23ac365850309fe 0x1be41c587830eca 0x140048bc7025a 0x289404d40678186) (w 0xe941968932825b 0x4b449588c70f8e 0x140048bc70502 0x19e0618067060e)) (q (w 0xe9600280091401 0x8f411f82e10bc9 0x20542558795149a 0x245c0a4806d010a) (w 0x1a7c4ab86f90e66 0xe9404d8a11029e 0x2f1c05583071256 0xa5c45880050012))) (q (q (w 0x1ada1d2c0c300ce 0xb9c37c82170e66 0x193c54f88b11422 0x2f1c32589310012) (w 0x241d28297000a 0x24c21d3c0670186 0x141442583190c92 0xc664a489331162)) (q (w 0x252418c8349003d 0x2844118800b14c2 0xb943c481428633 0xc8419281db03a2) (w 0xc6437c87331162 0x284454f829709fe 0x30c03383a5074e 0x76e0028009178e)))) (q (q (q (w 0xe1c0a181630531 0xe2c34f89cd12ae 0x2f1c0ed81e3040a 0x23ac27f8505000a) (w 0x30c00483a5153e 0x13720edc3a700ce 0x1c4c359814302c6 0x13fc2828005178e)) (q (w 0x24240618009153e 0x16ec57e89308633 0x814192868f0356 0x24240aa831915c2) (w 0x14140ed85731096 0x2a7c14b88b109fe 0x19c0618009074a 0x28ca033c3a711f6))) (q (q (w 0x93c4758b0b055e 0x1934458870d00da 0x249437c87830c96 0x78c44986490136) (w 0x12ea0d5c0670646 0x90a0edc977058e 0x30431381db144a 0x12f428188fb08ce)) (q (w 0x34c3bb848307aa 0x24942a0838b12e2 0xe8425088b10c92 0x78c00481ab1256) (w 0xb20d5c0670646 0x19c118832303f2 0x10e429c8908855f 0x2ca457e8e348633))))))))) (q (q (q (q (q (q (q (q (w 0x10bc1c281350966 0x50c250814b0632 0x11d40618505012a 0x140409584670182) (w 0x1ddc47d80090a06 0xe942504349939a 0x241a483e7055e 0xe0c094884a855f)) (q (w 0x1f1c49886410a3a 0xc1c495864914ce 0xc62094c499051a 0xc661ce87171422) (w 0x16f419b86cd1c61 0x212c20789330f96 0x6cc03080990c4e 0x242fd83190a7e))) (q (q (w 0x3042338505118e 0x24ca0d9c4f908ea 0x14428e85af0cf6 0x66c06f8ad91096) (w 0x25943138219032a 0x255c3df84831342 0x1a7c4b883910ef6 0x24ac6f38a670f8e)) (q (w 0x13e4095806d0366 0x245c43c80ab08ce 0x53c04d88c7051a 0x15ec71a866080a3) (w 0x170c34985791a16 0x16bc49883250326 0xa3409487c712ca 0xabc4638de70c92)))) (q (q (q (w 0xf5404d89cd1162 0x150c32788fb1256 0x1efc4ab86f90fae 0x10b403683070d3e) (w 0xa5c1d041298a06 0x4a63288128855f 0x26a157c009055d 0x15040698de701ba)) (q (w 0x1944183892b124a 0xc1c28183d5055e 0x41c5f7893281bb 0x3704484431982b2) (w 0x192421a89310872 0x14140948319073a 0x23ec1c588c709fe 0x1a6c49941298c9e))) (q (q (w 0xf542d785c30cf6 0x1441c885010c52 0x1e0c3df812908ce 0x1f1c37c869f064a) (w 0x231c146892b1bce 0x14fc11540518136 0xc1c2fd84670366 0xa3400480511672)) (q (w 0x3045124051918e 0xc7c19287fd0253 0x2140a441b38186 0x28440d9422b8182) (w 0x24920d9c0c10456 0x4a404d80510cd2 0x1b45fb40518366 0xcde54189a08633))))) (q (q (q (q (w 0x22c21a4c09b1256 0x17ec02889490ca2 0x26c00484ab0692 0xc640d988c70252) (w 0x4a606e80518456 0x6ce02885731349 0x212c06f898912c9 0x4a4458828d0366)) (q (w 0x1a7c3f9895713a6 0x245c43c809b1bce 0x231c02883071256 0x64c21340df829e) (w 0x289404a80db0f4a 0x37c02883070012 0x22c206fc8c7051a 0x37602880df01ba))) (q (q (w 0x37e0e8814b1381 0xc9406f81ab0f35 0x14418382af063e 0x128206fc3a501ba) (w 0x37c06e800900ce 0xc7a028c051060e 0x395c06c40dd80ce 0xae424d8131012e)) (q (w 0x2400280c50292 0xeac41840c589fe 0x3146d880eb1162 0x37419280090646) (w 0x2422062c23100a2 0x3140a58a371bd2 0x3145ba809a818b 0x2562062c0510012)))) (q (q (q (w 0x2054418890909ba 0x249206ccda91532 0x25c118801f0702 0x11dc47d8009000a) (w 0x1b4028838b0eca 0xc8c11080c517ee 0xa0c6ef401f81ba 0x142412b82ed0762)) (q (w 0x2dc41bf843b0966 0x242426e8299047a 0x180c72b809b1062 0x52c06c884b003e) (w 0xc8c0a1806d03c6 0x1e0c3bb895717ee 0x1be41c5869f0e66 0x119c060847711f6))) (q (q (w 0xc9402888eb018a 0x18200fc06701ba 0x41c27f87d908ea 0x1944326806280cf) (w 0x24cc28e8136818b 0x1a7419280cd02be 0x1be439981d1072e 0x14e206cc01f118e)) (q (w 0x2a2413080e71b42 0x245c43c890909d2 0x58c425814f102a 0xb84171814302be) (w 0x37432588fa81bb 0xafc50880d90f36 0x231c37c878300a2 0x242206cc0eb003e)))))) (q (q (q (q (q (w 0x1406c88b1018a 0x95c21f8dde818b 0x2a241bf85090a1a 0xa0c42589090532) (w 0x144475809b06a6 0x291c0a589970f06 0x7c46386f90e66 0x194c47d80c51062)) (q (w 0x2424274837e81b3 0x194c47d80d90c06 0x14407e8a470296 0x31441886f90f06) (w 0x23ec325894c81b3 0x205448487b112b2 0x20c4475816114ea 0xd6c47d884b179a))) (q (q (w 0x22c453a82e50f62 0x1ccc062883101b2 0x7c46380510df2 0x1462338b68803f) (w 0x2062c14f15b5 0x53c3604001829e 0x3760a7875881b3 0x1d2206fc14f0a25)) (q (w 0x53c3a54129829e 0x4560a781148263 0x2e1a0d5c14f0d71 0x53c5a341b3829e) (w 0xabe0a78be28457 0x2cd215cc14f0ff1 0x53c6a54319829e 0xe060a78bce8693)))) (q (q (q (w 0x175a1c1c14f0ead 0x53c6d94387829e 0xe960a784d88743 0x13821d3c14f14ad) (w 0x53c04343a9829e 0xec60a7880e810f 0xa221b9c14f06e5 0x53c2c34289829e)) (q (w 0xdce2a68372829f 0x177a1d9cd2b1901 0x1d6c0fe43bf8bc6 0x3874007850283fb) (w 0x9541e443d987d2 0xb5628782d487d3 0x22bc46287ab1259 0x10e451443f9925e))) (q (q (w 0xc16038830487ff 0x92174c2e91999 0x384012c8ff1bf6 0x15b2200c8ff106a) (w 0x2de4294440980e2 0x103647f8445092e 0x10444ef8c3300bd 0x2c2c2808c3b157a)) (q (w 0x9946ea808680bf 0xf5c0e880e704c2 0x220448f892f036e 0x277a207c8cb088a) (w 0x1ebc20788611876 0x10741ea8b0b00be 0x213c1c682bf0ab6 0x1034204809b02be))))) (q (q (q (q (w 0x125c47f84450802 0x1b424b852880bf 0x17e47f844500be 0xb4e24b82d30a51) (w 0x100647f844501b6 0x100401280f305a5 0x111447f805f116a 0x6cc5c28086804b)) (q (w 0x26ea02fc0e30952 0xac44a5838b0c3a 0x19920d9c2eb01c2 0x2722158c2e7072a) (w 0x1b1a169c09b011e 0x13c18942eb87b6 0x29fc201404f8622 0xad42a0832912ea))) (q (q (w 0x2d5c1e4869f0fe6 0x21e448b892b1612 0x12dc5818536872b 0x1ccc39d8a0b139a) (w 0x102608a86bc8803 0x103604180951011 0xc42151c0eb0545 0x274c3668af306b2)) (q (w 0x103e14687f31282 0x612144c28914f1 0x81c6d54185871a 0x104672388b0840f) (w 0xa9c1ddc3bb1b75 0x1e0c1b283670d92 0x157c31144158e66 0xea61db83a8884f)))) (q (q (q (w 0x23246f786471045 0x112609f86628867 0x4361a7810d023d 0x28a2064c5050191) (w 0x1d9421d842107ea 0x9e402a411f8716 0x17fc10e841480ab 0x70413543f58c02)) (q (w 0x2c244d583270652 0x1ecc5eb444d84e6 0x114e5e68aaa889f 0x188c08a85510d79) (w 0x5b414681e503d6 0x7940f5838288ab 0x25043668313062a 0xc560ce844e8627))) (q (q (w 0x22f2227c34902f9 0x50a19bc907066e 0x26a231c14b0206 0x8bc0a144838f4a) (w 0x2f34231878f029a 0x1d7c3a0414d8296 0x5360a5814d1372 0x8be07f84731ba1)) (q (w 0x4c2068c0d11269 0x9d404d44638d8a 0x6e40ad845284eb 0x52c0a68a9b088e) (w 0x5d458f8322829b 0x36a40818161179a 0x192c3dc4473983e 0x1f3439289df0f56))))))) (q (q (q (q (q (q (w 0x1ccc12e81ed0f02 0x53437c86690e1a 0x2de43b5817502f2 0x26c3278bcd13c6) (w 0x1d745e68c1f141e 0x35f20bccc5502c2 0x36c38f82cd04aa 0x51c4a082e51936)) (q (w 0x5e444a808308d6 0x114c60f8a0f02ea 0x31540b0875d179a 0x307c3e6417988e6) (w 0x114e4b6814301d6 0x3a40f282c10621 0xd641d3836d0d7a 0x1c441ae82e305c2))) (q (q (w 0x55422988488583 0xe9e0a58ad3147a 0x114e07389b10c61 0x5e00b801912ed) (w 0x26a00cc26f0135 0xe341ba41f983f2 0x362430f82ce84df 0x3240cc446b833a)) (q (w 0x11ce21c8b0e8193 0x70a06ac32d01a9 0xca41b241c38652 0x122e28e88428913) (w 0x12da005c00b0135 0x25444e987730562 0x123639c86608563 0x26a247c5d30135)))) (q (q (q (w 0xd5c0e3449798de 0x5960b28364838f 0x110c26584cd07bd 0x2ad456b838d18fe) (w 0x231c46188b9117e 0x239c353892487bf 0x1be4399829c8937 0xd7c14ec97113ae)) (q (w 0x12a650d80f8894f 0x23b2259c3c70475 0x68a25acc7f0ba2 0x19ac11f41a39b16) (w 0x28e448d44b78482 0xd6e17a835a897b 0x60c258818704f5 0x176c675827d191a))) (q (q (w 0xd942028cf68307 0x60c192834f06a2 0xd3e146844c8307 0x290a19fc33f0891) (w 0xd464598935065a 0x23b445187ab11dd 0x207446544059172 0x1982224c8c9036a)) (q (w 0x9542bd8b7b12a6 0x113631586130c1a 0x25445bd89e50cc1 0x1a0c3f587e90e7a) (w 0x18ac196844d0b86 0x12c61dc82fc889b 0x11461348451134d 0x180225fc4cf140d))))) (q (q (q (q (w 0x17f220ac443082a 0x14e2260c54d0a9e 0xec221dc43b0a16 0x10ec17686c5074a) (w 0xab4248815885db 0x1a2c13e8b6f00c2 0x1ebc28787e4855b 0x1a0a1d2c8cb107a)) (q (w 0xea168c7e505a2 0x364382403b8132 0x131614e88ee8987 0x1f5c26d833b067d) (w 0x216437c844903a2 0x2324465862b036a 0x246c2d3829c867f 0x1eec20a44c7926a))) (q (q (w 0xc9c13381a2882b 0x122420a44d98652 0x26459c44158e66 0xe7422c842e8913) (w 0x174425a8930873b 0x227c19f8b08885f 0x247c1a7433f917a 0x28821a7c8b51102)) (q (w 0x9ca26ec54d0a9e 0x135c1d844d989b2 0x138621d85270262 0x259a272c1e90621) (w 0x18a43cf810d075e 0x1a54377883b1ba6 0xc94194832b19d6 0xbcc42a84bd0be2)))) (q (q (q (w 0xee433044bd85de 0x27430a4335866a 0x18409a809d8b26 0x1a2c2b9847502d2) (w 0x4fe09f8630826b 0x13ae0b58e3f10f1 0x342279c35f11dd 0xfa227ac79b05ce)) (q (w 0x43434a822d064a 0x194c5b383790922 0x43628e84ff1a02 0x2324116c3c30595) (w 0x135c26d80dc8787 0x135c06e43e98f76 0x110c3538c7f0a4e 0x34e426c449189ba))) (q (q (w 0x22b41468b0905ce 0x1ccc492890f10e2 0x13663f989d30df2 0x13e60f485cd0b59) (w 0xd227dc6530449 0x20d4040803d01ee 0x199c35382f511de 0x338c49a80fb09f6)) (q (w 0x36c2338a90807b 0x252c3138707008a 0xf445a828d05ce 0x2b0440c8193070a) (w 0x150467184511542 0x24a449a892f1266 0x29fc35d86f90fae 0x2dac069403d8fe6)))))) (q (q (q (q (q (w 0x1f4c31c830b0b5a 0xc9c19486c50f6e 0x16b2040c7f314fe 0xba207bc1e90436) (w 0xad404081c90382 0x88a0e4c54103a2 0x158c0d0865f0036 0x6e2a0838d12ee)) (q (w 0x28ec300821d0781 0x15f417782f306ae 0x135c09487b48343 0x6641f983b7149e) (w 0x6841c741e99452 0xfa438e421b9592 0x1102111c6f90d4e 0xba60a685ed09a6))) (q (q (w 0x22e2133c26706cd 0xb8c13343c18f3a 0x33a410f827c84cf 0x92210fc7df0e4a) (w 0x9261928a5d0b66 0x9f62ed81d30515 0xfa62ed85e1152d 0x1106489829d125d)) (q (w 0xf22269cc231251 0xfd637c87bb07ea 0x119c4a28b970d21 0x13ee31186270c52) (w 0x5c443a86f11101 0xe9c19b450782da 0xe9c48345099342 0x1c6437888b4874f)))) (q (q (q (w 0x142e47988af1162 0x10de21b8b4b1629 0x1f1a286c3d51315 0xa22198c2870662) (w 0xe4c062428983b2 0x160414782850512 0x6744db82cf153a 0x227c4618859117e)) (q (w 0x1fcc35d89d3118a 0x1dc0d586d48513 0x281a1c9c0150357 0x144e1c589cd0ba2) (w 0x12242ed8b7d0e2d 0x2254274420b8416 0x1fb2244c7a91452 0x110c63f838d09ba))) (q (q (w 0x1ee228ac4cd0996 0x5c259451b9852 0x133402f8b8507b6 0xe3456b8e3918fe) (w 0x230c4638ab50782 0xe2c4e68765117e 0x17e3f986bb06e2 0x1a9a1edc8610a35)) (q (w 0x159441884b38a2a 0x27343bb8765071a 0x146e37c87bb0716 0xc6a28fc25500ad) (w 0x252432a81f1012a 0x1486652881c8637 0x189a287c50f112d 0x1e1c29b452d8322))))) (q (q (q (q (w 0xa4229ac38b139a 0x34a150c7710542 0x29fc313846719c2 0x37bc4ac45378fe6) (w 0x14e641188051172 0x20f445c844504bd 0x198a2a4c8cb100a 0xa343158bd7084e)) (q (w 0x6ce26a81b28a9f 0x16fa26ac28d09f5 0x69c04d44fb8b86 0x6f611881bc834f) (w 0x26a102c2050135 0x23c04d41af835e 0x25e1188096811f 0x26a126c24d0135))) (q (q (w 0x8c4106425184a2 0x9ee118827a841b 0x26a101c2030135 0x25404d40838106) (w 0x916122809a812b 0x26a2a9c2311551 0x1c2c04d4555955e 0x15661188ade8aaf)) (q (w 0x26a2aec23113e9 0x8c45d2455f962a 0x15b65ea809a8ad3 0xb0a2b7cbd30135) (w 0x30a404d42c38462 0x15de5dd809a8ae3 0x26a2bccc4f0135 0x33bc04d4587996a)))) (q (q (q (w 0x168663a809a8b23 0x26a2d2ccf30135 0x30d404d43b38766 0x16ae11886fc8b53) (w 0x26a0f8c23103e1 0x8c41d645bd946a 0x87e118821e875b 0x12820b7c23102dd)) (q (w 0x358c04d44a18462 0x171e570809a8b7f 0x26a2e5c8930135 0x270404d43bf877e) (w 0x14e029809a8b9b 0x26a0bbc1770135 0x4cc04d44ed89da 0xf8e11883e28267))) (q (q (w 0x26a2e9c8950135 0x91c04d45d78c86 0x177637b809a848f 0x1ff22efcc3b0135) (w 0x7f404d45e38462 0x1796118899883fb 0x26a186c2310619 0x46404d45e794c2)) (q (w 0x24e049809a8233 0x26a2f4c6030135 0x6c404d42b38566 0x17ce619809a8363) (w 0x26a017c02f0135 0x158404d45f590c2 0x2de05b809a8ac3 0x26a2fbcc810135)))))))) (q (q (q (q (q (q (w 0x8c41a9426d84da 0x5ce0b9809a86a7 0x26a103c2070135 0x103404d45f9984e) (w 0x60e1188182881b 0x26a118c4890135 0x43404d43db87b6 0x26e21b809a821b)) (q (w 0x305221bc14d0bd9 0xfaa013c0a9004e 0x30dc3b540a98116 0x278a1f5c75f146e) (w 0x12262b886d30b7a 0x1460f880511305 0x1441f3839d020d 0xe4e026839280a3))) (q (q (w 0x88e2b584370445 0x16e40f185c30e59 0x9421cec3e70b82 0x26ac0c9819d012a) (w 0x2c2426c871f04aa 0x16e614682bf1282 0x584709894d0a75 0x9440a3803302be)) (q (w 0x1e0c1b382550b42 0x15ac46340338e66 0x9422b5c8bd1186 0x2f5c15a819304aa) (w 0x17322e0c9410e3e 0x170455d85ed82be 0xafc18d45fb812a 0xf0411188b88637)))) (q (q (q (w 0x22fc45e88c3118e 0x3740c4422385ce 0xebc2438551101a 0x234354833304d2) (w 0x20c0ba84e9003e 0x17842e0824d011e 0x13642fa8255064e 0xafc10b8b0904e6)) (q (w 0xb9c4a486770b4e 0x1be43eb87bb0e66 0x1c7c4d5816b0326 0x36c508828d1282) (w 0x88c14682e71296 0x37618d86770b4e 0x17041348083102d 0x15fc1c34189856a))) (q (q (w 0xf2408985ff0652 0x28a42428189038e 0x169c15f82170f4e 0x23b422189271236) (w 0x1be43dd89311216 0x2fe20c4c9410d9a 0x3bc56b822387aa 0xe2c3b28189086e)) (q (w 0x242c4768931124e 0x19dc18d80dd1192 0xab4122814881bb 0x19540a6822c8313) (w 0x622116c0dd057e 0x17d432a822d13b6 0x252406e85ab0e4a 0x174c40240dd857e))))) (q (q (q (q (w 0x4c2288def1a72 0x15ac37c86a9086e 0x232446388c3117a 0xe5a0c4c2bf036a) (w 0x23c48486f90066 0x8b605b856c8067 0xdea18dc21d070d 0x8b2199c4cf08e6)) (q (w 0x56c2238571146e 0x10e46e0437b8296 0x15ec39489b30a0a 0x133c3f786310c52) (w 0xebe2dc8188870f 0x243447784911251 0xcb43c187bb1266 0xb9c0c481d10df2))) (q (q (w 0xebe06e85a7075e 0x1aba239c14b0b99 0x15ae1738437099e 0x11cc2b58c0d17ad) (w 0xb9c15f89410e3e 0x16e61d780dd0312 0xeba2f0c0e501b1 0x53a2b5c0dd0ad6)) (q (w 0x2bec19686350c6e 0x251c486878505d2 0x219c480890911c2 0x1eec3eb87e30ad6) (w 0xafc0c486f90e66 0x53e2dc80dd075e 0x24c448d85a7094d 0x4408a42e9926a)))) (q (q (q (w 0x38fc07487b903d6 0x67434382a3111a 0x21f405485ed010a 0xb021d7c9271236) (w 0x67434384a7911a 0x38e403682a307b6 0x55442683af11da 0x52c0a6843710d2)) (q (w 0x1b343b2889905d2 0xcb439987110e3e 0x249c37c89410716 0x21f448d8931126a) (w 0xafc0a788c91216 0x25240f8414f81ba 0xebe06d812c85d3 0x1c7c1288193059a))) (q (q (w 0xb9c584894104aa 0x25412743db812a 0xa34315839c8ad7 0x24a21cec32d1292) (w 0xc5617388cb062a 0x20140bd845b1931 0xc541ce84170f2a 0xb9c0a780dd07b6)) (q (w 0xe760bc88ba862b 0x9942c288050c62 0x1e0c3d784e10856 0x22e458486f903a2) (w 0x216445f88c31196 0x57c0ee426585ce 0x11140128bcd1a1a 0xafc2e0834f05a6)))))) (q (q (q (q (q (w 0x1c7c37c873305ce 0x7443d781dd9282 0x53c2f888ef1252 0x37418a826505ce) (w 0xb4c196827e85a7 0x9fe06e831504ca 0x26ac00980e50705 0x222c0ce8179059a)) (q (w 0x101448f89291032 0x1ccc38f87af065a 0x25040e8825704b2 0x9fc3ca8b090df2) (w 0xb9c06e82bf04ca 0x25442a74265862a 0x1ccc39b89ff152a 0x22f4482890d0f56))) (q (q (w 0x99606e82e704ca 0xc3c0a0806d0e19 0xb4e2fa837a84ff 0x9fc3a2830b0625) (w 0x26ac16680db01ca 0x2504318871f0b0a 0x232c48f8929033a 0xc3e17384370296)) (q (w 0xc4a18ac2e71039 0x36c072827f84fe 0x1c7c0ce89ab059a 0xb9c1e782591282) (w 0x37418a830e8627 0x9941698437099e 0x28dc4f0430f857e 0x6e218ac14b0ae2)))) (q (q (q (w 0x17d418a834f8b7e 0xcb4189814b057e 0x22f44808905121a 0x9940a58437061e) (w 0xb4c263426581ba 0xafc06e88c91216 0x271421142d384ca 0x285c00e88ed0ace)) (q (w 0x2bc11a80db15b2 0x7d461182cf009e 0x1bbc3cf896f051a 0x296417182e104ae) (w 0x21f415f81d116ae 0x1be4399832d1236 0x1d944a086cd0e3e 0x8d63f986bb0716))) (q (q (w 0x36c072825904fd 0x1c7c16683cf0592 0x443dc427f9282 0x7ac05482a30356) (w 0x19a451788ed00da 0x213413f835d0582 0x21a40aa815d111a 0x8d40a5814d086e)) (q (w 0x1ccc38f86cd1132 0xb4c69a86f91282 0x246c49a8927065a 0x994464890b10fa) (w 0xafc06e814f0be2 0x37611b85288023 0x36c07085dd1045 0x9444028193059a))))) (q (q (q (w 0x1c7c15a825504d2 0x1e0c1ef414f9282 0x6ae1c587650df2 0x9a411b89550819) (w 0xad45798bd70b82 0xe2c3b289410e3e 0x1b41e6876a846b 0x3ac2b6857914ca)) (q (w 0x8de0af85711532 0x99658585df0ad9 0x238c41f81c70791 0x145213fc9410d9a) (w 0x1d9437c87bb0f06 0x1052160c6a70716 0x13741608371038e 0x195c2d3823704fe))) (q (q (w 0x1b3437c87bb0bea 0x8d43f986bb1282 0x9fe15f864b0026 0x9fc416851b1049) (w 0x4c2d3823505ca 0x20c211ac2bf0c96 0x1e042b2808f04ca 0x6ac11a801f0486)) (w 0x192c00985f50b4e 0x441c58777057e 0x357 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1787947744971800582),(3,98967590600839),(5,129205166784558),(6,98967590600851),(7,14161666199),(8,1117021915640709175),(9,14362787926),(11,58830784421895),(12,132503030833198),(13,487333201014065487681190789789440178241576),(15,16107331696),(18,623986461906437495583209160721),(19,4726370954754116574936580775616654),(22,1040449174217523246),(23,86321931575342),(25,614090801897522337046505832480),(27,68726725247035),(28,579425458335458254081504100399),(29,1139543212648104117),(30,5111781310923889784451394368397344),(31,1121512319182250137),(32,139104395567159),(34,113648325319798655489474616),(39,1414163272303001611),(40,7505073454992686058136888242749487),(41,12214255662),(42,1085494517749325969),(43,69520835506133846121111594),(47,326709291727616665645388611281109041733664),(48,14228750536),(49,9150666050926625734753),(50,14564114486),(51,129206039322771),(52,747788327911460538984306098190),(53,114363102445713),(55,12322888955985366491143),(61,12282208409),(62,960738189015586722443776229393),(64,492749472769620044640452281518257154097186),(65,9731956782),(67,15052993577442018517068),(68,14429937710),(70,139101912760467),(71,9597673518),(73,9150620991289979502638),(74,13892706350),(75,7600707155339020124207),(76,16980353224),(77,69520872489714884996612142),(78,596756922740501221188371529910),(82,128657223434375),(83,76171514199766512648708300),(84,1058472370632253579),(86,74961296707171032032870422),(89,124528251687765581851000857),(91,80273945772065),(92,67133518578305132504567109716080394274),(98,264949393471234821048244518918),(99,1139547610761756872),(100,9334597490184164933664),(101,76473745650166570382098632),(103,24830951459),(104,76171477274726773384159287),(105,58830449360938),(106,4612231002364771237920),(107,4381525416582241217224683948228744),(108,1823976541990764550),(110,100949106358957873603944487),(111,37480390175749196260900892),(115,53332220182560),(116,7870322672225898957079418149060642),(118,1139547611097399374),(119,136349911810081),(123,13355924648405873598509),(124,1080977172481114166),(125,1035928528602734689),(131,14832697501),(133,136903761952921),(134,42041724006830650125532543844251713568),(135,1135043459364593742),(136,270359),(137,62129386946608),(138,1751918947952836614),(139,93698614028637095571423257),(140,626464157661498782070537773102),(142,65288783381669163635449991),(143,436892599731879950),(145,623996742093032377855052742828),(148,1824012830304206920),(149,13893189774),(150,13892763694),(152,1837523629186318408),(153,8486322025807008301102),(154,5132063720829662211345793584177299),(156,1116971880478548015),(157,98968060395688),(158,86321931624502),(159,20106845318688828603590038584048320546),(166,1761313),(167,3772879795405732145673928142340128),(168,10470162465),(169,657604719695413281),(172,16980263112),(178,276896101591522422342230811179653151580425608327610400),(180,132505379938511),(183,57128644883333043555713071),(185,10537279534),(186,94018043199622),(187,1080966727187955758),(188,14429692049),(189,837748151007264784),(190,14905419600110310195234),(191,121510599155912),(192,842273747646120104),(193,53174251895117464725960071300658880544),(194,463918595677175822),(196,9150666050926826438711),(198,1657386792527863825),(199,9298212968725807857802),(200,194620672491619),(204,53332488683552),(208,61147003124512628533347503399548428322),(209,421967084667289578646179748031015021772834),(210,14362820694),(211,100616656707630),(212,98967590625448),(213,4868360206215700554598949474123808),(215,100616522227758),(216,824250549150687278),(217,66526292402201),(218,1116994974383554617),(219,32438814507037),(220,10201727009),(221,1035927981128999046),(222,1035927981061619759),(225,3367551376800415157656411500290138221190660130),(226,11806753962473153822752),(227,777458384895053158769477689390),(228,492749472769620044640562970988798953144352),(230,3416427),(231,594266230589977039943995088928),(232,4026990624),(233,9335174030111238922385),(234,824256598410469415),(235,8855274856800871374880),(236,563012083009773610),(237,846783329437295936797848035379),(238,23021416294084270673710499539447454155998019043360),(239,128102769434758),(244,4036603681094880910121575425590015564813008928),(248,1058470171139063855),(249,2515266397298923014271456770277404),(250,32989308706842),(251,10994736881380184383498),(252,102815948431406),(253,1121498023584948377),(254,1085496718316118062),(255,98967926169768),(257,102815813951534),(258,129205167022126),(259,129758143799342),(260,129205167112331),(261,139104396075215),(262,1053936882281431087),(263,1053944578930204810),(264,136353804632167),(265,9335174030111171772494),(267,74962256289203565623631904),(269,61147003124512628533347503398608715808),(271,9335137998015013797935),(273,16979828811),(274,1135043459901522009),(276,927825094242844729),(277,309519165997517732022256468002),(278,657601420891373601),(279,65289927318521654291882118),(280,614090802967753240651281842208),(283,569514683543951845617767735342),(285,47834259308566),(290,97318255845422),(291,72844680538322124657705006),(292,626472924403040011171027271741),(293,12683968544),(294,96768433111086),(295,15772278926),(296,96768164479022),(297,9187564045424532250829),(303,563003285104230429),(307,1441214006856851488),(309,2271877479334687806636249575604240),(310,8670987630975894478894),(311,69521130518900802700566599),(312,13577366650333239713809),(313,1441218405239021600),(314,132503030603822),(315,15772434637),(317,797231703320035375),(318,9335174030111171543185),(321,25841274978329),(324,4746653355894327890007787840069654),(325,1139543212648169648),(328,963883580156223566),(329,3793263735438554786575352534868118),(332,106394327527096638616862799),(333,100067639189650),(334,37782843023093190155943968),(335,8634004068086947668106),(336,5111697120722470868523078734503968),(337,707149264002883726),(342,1139547061341741232),(343,255045873156951779398740230154),(344,15532703494002704834582),(345,72845455409661261185663022),(346,3758489632),(347,4464621025927287398432),(348,299613227610234533879222730786),(349,1139547061006074068),(350,1139547061341741273),(353,9335106446426121519151),(354,2150183024433192946639856491315210),(357,96723400707168341942788128),(360,517249969361719401759643784000809778610210),(362,37783211944464415287672861),(363,1666400589724794930),(364,102816619511975),(372,1058472370162319407),(373,13355924648407215857675),(374,479138343840596640478122039811007288967193),(376,9298276037810811961432),(380,102816485187731),(381,32439284351002),(382,62476170250782487533876831007606669346),(383,10067517575),(384,14429593735),(386,240186966941230172021448769553),(387,15772303567),(390,76473708761182572010143791),(394,689126615732830241),(395,8560329705973458714759),(396,33853944816845430664527916),(397,37480722275694266527842365),(407,74962256072996693952176176),(408,563008781253255215),(409,871582634144947686614732570656),(410,34348054017427171135392282694402146976729989259318),(411,8633913948806540812302),(415,5111781294601472267371278598881312),(416,1135033560404377661),(417,6862837367098044964922),(418,37480722140563735369343010),(420,14942425704640249831496),(423,87971131146273),(424,94909975115754311028006938),(425,927842139089559599),(429,1441218405171699737),(431,563012079788089376),(432,9150666024530091565088),(433,175925887434784),(434,175925887369248),(435,175925618933792),(436,139100838666349),(437,74962256181103973447884832),(438,14351922699557398528015),(439,113652235457531251960594505),(441,4132543599405718667321),(442,1035945572240769113),(445,75872812253217),(446,74961001311562375147143200),(447,12986944724889504055321),(448,411077715827796721407849408258558233034758),(451,76473450479681262699864120),(452,563016480049291293),(453,428),(455,62126165450784),(456,7785300018),(457,23576820647231358261919759),(458,594281945149964563470143062048),(459,8855274910680699306016),(460,13318999609771288756258),(461,846779546564911238),(462,9150422816412022808634),(464,15052993577442286829597),(465,968388282986668167),(466,9297996768450332860474),(467,15704342561),(468,297135835857889432578336325656),(469,32989040082969),(470,76473192009105195299553327),(471,13891911703),(472,1010265462141132823407404638240),(473,8633913992795328143406),(477,297137347494792792734781767714),(478,102265050841121),(479,1058470169796780078),(480,8855364999164914704442),(481,626472622171607617806698733600),(482,968354193495605302),(483,247614305056154502556540813318),(484,4026925088),(486,4169428079254035374094),(487,4026990640),(488,12214255649),(489,85768349917243),(492,1695883),(494,9335043406478376927403),(497,1053955575052918831),(500,76473450479738994375917712),(501,1035915885494280294),(502,1139543212648169641),(505,1630361895557537869),(506,2434168957718266375670545084858400),(508,792357796619918102712984354848),(511,114905475416096),(512,11843246592869737431062),(513,4126125166683064166212123992908129399002726434),(516,247603725516224686323537100806),(517,139100771729565),(519,265742617403465750),(520,1080966177365033011),(521,13892763783),(522,68457675951880885720917219554778955808),(524,61479310120982977201619221343151464482),(526,1504246261309063238),(527,1058459725644046478),(528,1504246261309063182),(530,1504245711217672206),(531,13651113089833116254247),(533,1012672735531866478068896120864),(535,871584749913088770774127009824),(537,5030498141343689653481935330533408),(539,704545),(541,12987070831176561827872),(542,128658296299616),(544,76170960189362133862301728),(547,10200817688),(548,9298276008123997814842),(550,72845455040332550730375200),(551,2535548817784198423388617124937762),(552,15200662114420499152913),(553,72844274430684240670031904),(554,61478782627287066269870273448305115142),(558,544997684231667760),(561,247613398103517349159771635746),(564,53882311598165),(565,7261870192064704909931283600498710),(567,1053959974374490255),(569,13891911713),(574,436897548205293590),(577,8633913987295756763182),(580,6862909457682263392302),(581,139103052759068),(582,511804786775564539324742125436405281054754),(583,1121528812326428718),(584,61151627521332319459823603763085172768),(587,1058470170803527726),(589,72544035606949261717733408),(590,1085497266461343889),(592,1053945129088401455),(595,39555389699230481628396695913810458646689918238753),(596,9150666042132076609590),(597,131951059410991),(598,13577366650333239574575),(600,511804786694417569749585488951363357736994),(601,61151628041264717849776158832346128416),(602,871584748658291338996532043808),(603,91282754872004453815599118),(604,1540279456911376406),(605,1540278906820018198),(606,281379715966107550868592623128980240170321045549948982),(607,1040433776624935001),(608,202317723639856),(609,1346594981489491974),(610,5111677283456630443423591022575648),(617,9298194897142962077738),(618,916152102484763147366897770551),(620,72544035498873316356612128),(624,1010265462141227400649450840096),(625,12987070831177098764368),(626,11585037196439035723821),(627,13556752467),(628,131955220938833),(629,1360219032015683619),(630,1062978719843835950),(632,6369290704535133238451958136061979),(633,76169927203229649147912224),(634,623996742056138865518175526967),(635,61146921975065661993044060364001869858),(636,13356005718149585920045),(637,1058470168655405131),(638,3991996744684384869592982791661288652735299618),(643,138554169499683),(644,747786512751271676035192856590),(645,623994323983120692976801988655),(646,111607611711530),(647,14020088505352818483229),(649,8523233498111467552800),(650,500954136914040568625366293155679532867616),(652,96723215992000490632904736),(655,69520835506151994505420842),(656,9150548914451468197944),(658,7140032177226189398194071995605024),(659,12987052816778052313120),(661,113813212414094),(662,13652184947094119399474),(663,1441218403963764753),(666,1058459718395822112),(667,58830449164330),(668,74961001712418480406143034),(669,1585320401054597152),(670,1360112928807854094),(673,1917155),(674,9298244509318241714379),(675,1441220604195176496),(676,623984046342433248084826210336),(679,7627102180298462511951963983642679),(681,833263249386504239),(682,103915459821614),(683,129203757473838),(684,851278747340455983),(686,1053958323831988271),(687,8486322022506594091054),(688,932325396476641326),(690,12618009843414642122777),(692,8670987639222432776239),(693,15772278830),(695,102816552149038),(696,87971198984238),(697,16980263069),(699,9335169526511208603694),(707,846779544417386542),(709,534845713499540787448108941448),(710,111230326025496487155851281),(711,13282196226605859799080),(712,824241754467287086),(715,13892903047),(716,10470228001),(718,8892393607402762928297),(720,96767157788718),(721,623996742093032377854448730280),(722,936862532081082414),(724,103366643785774),(725,76473708761182573218447407),(729,139104932765884),(734,10738556974),(735,10738606126),(739,129205234262062),(741,129205167079470),(742,13892845614),(743,136354006221005),(744,12987052816778924843040),(745,118207768829998),(746,277331515939561726010775109666),(747,12282028078),(748,797220703371190304),(750,84122707042350),(751,10268762158),(752,122406949217166702147682314),(753,1080943079433035808),(754,1080943079164600352),(755,9298240006267967332398),(756,10067517486),(757,9335174029561348718773),(758,113809990819886),(759,9298240006267967209642),(761,842267148361449518),(762,1058472368484212782),(763,8633913992795328397358),(764,87970997657646),(765,74961038475251105367703584),(766,1657386792527921200),(792,66527433523256),(796,112443752373287389384572978),(802,103366643572878),(816,1693419988130267224),(818,1693419988130136120),(819,1693419987324829752),(820,463901001410535438),(823,116010692018355),(832,8633796882710530146410),(833,1711436585663037500),(834,1711436585662906428),(835,1441214007192518703),(836,1085496717980688557),(837,139104865886413),(846,1441220604195176480),(847,424),(848,37783396411922746716946464),(849,1441214007192444960),(851,508960090113040416),(852,544997684231733304),(856,11806479219253095694365),(858,8486466158039661658246),(861,3449191),(862,14315123789751604543522),(865,1139543211708489904),(866,15089887040847405711394),(868,12987016787981637378080),(869,1720525),(870,3547451),(871,9150670557827942711496),(873,10537345171),(875,3318031),(876,15200626076826045120544),(877,128656686112915),(880,13577312604388260962351),(881,130872123606985967155937327),(883,14430060686),(885,3186971),(889,14794739135668052885538),(892,413),(893,3186983),(896,563003285641101341),(897,102816552403090),(900,7383589410300383433029353218596896),(903,24181431311148993462222862),(904,3547439),(908,8633913996085943459883),(910,544988887400448032),(911,3547447),(912,614054529363309102598229131288),(913,3350841),(914,1139543212648317098),(919,36574286124867380379582496),(926,3547457),(927,3187043),(934,594273485251992125911155195951),(936,76170222544830296958304288),(937,79171280052271),(944,837717914571718688),(945,3481935),(946,3514703),(949,1035908187906162790),(952,76169927396920719559032864),(954,102264782405665),(955,3514711),(958,132506923581645),(959,2213825487468602114080),(960,1080944184179867760),(965,32989308665882),(970,30789479956497),(973,1117024661197946937),(981,11806479223651947700256),(982,5030631862445306618670890688569376),(983,138550948626493),(988,1116972981198831736),(990,12618036865563303231567),(991,3481963),(992,13577312604388663763017),(993,129207784177803),(994,139102583742621),(995,481918149437308975),(996,100615851221127),(998,1053922586415644778),(1002,34155733486843123370377230),(1005,1085497268072161425),(1006,16980467917),(1010,68727597662268),(1011,963870381386031127),(1015,66528238829624),(1016,10537345166),(1017,420),(1018,1441184320109936669),(1038,68727597629496),(1039,100616052613262),(1043,936862531476611143),(1051,14362468491),(1052,113810192122001),(1055,927827290380279867),(1067,96723216208173269390852128),(1076,136349106503713),(1081,1035945575999725773),(1083,1396182408629755942),(1085,14765695123),(1087,1116981226327212048),(1093,3800385095994014294027),(1094,11437373171306787553299),(1095,136351656902713),(1096,9150404798711757217846),(1101,15772336267),(1102,680124364347875382),(1117,1117010367815032890),(1134,1053968769124950074),(1145,1053968768856514614),(1148,544988887064903712),(1160,963870386017124491),(1179,91277847448039477437923375),(1181,1585381974309830688),(1184,432),(1187,1117019159009239136),(1188,1884387),(1189,30790016974870),(1191,6862873409089941487648),(1195,3481903),(1197,1116992771535577142),(1198,36574286124865180886564896),(1200,846779546564903046),(1201,14430101639),(1204,13356005721448725102666),(1205,1441220608355901472),(1206,1310855),(1208,416),(1210,3481959),(1211,58830784872486),(1213,13893034119),(1214,91282754466637057448337422),(1218,109417084915129658790117450),(1219,8053850166),(1221,58830784905258),(1223,777520038636113978410867761199),(1224,11142297321521979711530),(1226,1441214006924009504),(1227,1441184319908610073),(1230,1080949679992578107),(1231,573056111362946665226179782618938014498850),(1232,11142315338119512449038),(1233,9298239979321207152672),(1234,9298239938636793921578),(1236,14429905038),(1237,1396182408629731366),(1238,2213825487468602064910),(1239,14315123789751940145186),(1242,1139543212648317130),(1243,886435798775119776134115835951),(1246,114363102060679),(1247,64683139704580399163506713),(1249,129206509035667),(1251,4612194978517769216032),(1254,3514721),(1255,2892097),(1256,11437526291494759424041),(1260,851266649558089786),(1262,86321730297995),(1264,80273610948704),(1265,837749804301860922),(1267,16710811702),(1269,16980238541),(1270,2213861516815712436238),(1276,75264635254997320633229446),(1282,10067517579),(1287,819735405792378934),(1289,1441184319573041169),(1290,7785431122),(1291,113809722359953),(1293,1117010367546597430),(1297,136351656443961),(1299,13892845707),(1300,53332488618016),(1303,26391433527334),(1307,10738671763),(1313,1414163272303042586),(1314,2213825487468333629454),(1315,12282232979),(1320,871584748658467005220858331168),(1321,871584749913088801011032358944),(1322,11807033199947459985440),(1324,96723215973965194959642656),(1325,68722698223645),(1326,1035930179346415677),(1327,96723363809133159824875552),(1329,14905419600110645796898),(1331,481917599413035034),(1337,8855414550312466382990),(1339,12550840490),(1340,59380809392170),(1341,129206173802669),(1342,131955691233424),(1343,3449203),(1346,127007553347719),(1348,53330273763357),(1349,12282232985),(1350,132502963200105),(1353,1163297),(1355,8892393606303452627088),(1356,10537345174),(1357,14429692057),(1358,8634112156669644849190),(1359,128656954998922),(1366,114363102478471),(1368,120906233110589793607516210),(1369,134702389682322),(1372,12550873269),(1373,136349642858551),(1374,138552156962972),(1375,11806461172968749006865),(1376,13208413754460270772294),(1380,62126433886240),(1381,139100771664029),(1382,8053899350),(1383,827020116169976890161529176111),(1384,1630361895557636173),(1387,100949475365906288218857546),(1396,1666400589724663858),(1399,1630361895893024810),(1400,1135039063197065312),(1401,1396148323836420118),(1406,2040035),(1407,1859767),(1408,1720413),(1411,13208332681418425950255),(1412,66524144861216),(1413,10268860558),(1424,503638508511075218679651362702857299361826),(1425,14765711507),(1427,16980287676),(1430,12618009843415447429145),(1431,15827815375333176762400),(1436,15772385487),(1439,9298244509318174605513),(1441,4381495706021261461097490666356870),(1442,113811735707783),(1444,1310743),(1446,111225787599529900205940815),(1451,68723436552224),(1452,1139547610761617589),(1456,130305953980587),(1457,487304290122605574901487157182466651111458),(1458,1053959974374490250),(1459,8634067136076064604364),(1463,1139543212648112304),(1469,1441220604195110944),(1472,1116992773615460380),(1477,1139547060938694829),(1485,13892821137),(1486,12322861933837510909966),(1500,12617998496),(1507,98416425255046),(1510,14429716627),(1515,1396148323836420134),(1516,100949106403997718168084494),(1528,1504317179809054790),(1530,11806479189566281744401),(1531,14161174670),(1532,16980197533),(1536,14362951826),(1539,963870386017198219),(1542,1035927976296177703),(1548,1121528814205796553),(1551,10537279627),(1553,68723436568618),(1563,10268844167),(1567,111063292403859),(1570,139100771688618),(1581,9150512881256066981969),(1582,1135020366264647741),(1585,6936818044912748806295),(1589,128656686186643),(1597,117112015798416),(1599,12987016787981905813536),(1603,8486322008206566809616),(1606,1139544862318485692),(1610,13355929156955920621615),(1616,136349643120727),(1618,136353804386393),(1619,7896134288640320413774),(1620,8855473083357954695207),(1621,1053959970750283865),(1624,9298280541963685331113),(1628,8855364996965891448886),(1631,1711436585998450748),(1632,100949106403997718168330257),(1638,1612347497450889254),(1641,9298086833846011830353),(1643,108202698242195238399959087),(1646,9298194954321929101383),(1650,12282126478),(1651,1139543212648104124),(1654,132505044328583),(1660,1121528814205796521),(1665,34155733486838174024327200),(1670,544988887132012576),(1672,139100771582109),(1675,139100771754162),(1680,8486430115490425069607),(1688,1135009922515615900),(1689,1630433370859986986),(1691,1085495067438088337),(1692,544997681010171936),(1702,1441218407722090521),(1709,411078048925814595148352666896638757109794),(1732,108202661326189092844003375),(1736,12323069112615382417487),(1748,10537320593),(1752,100616790794378),(1765,13872496536165609562167),(1767,87971199066247),(1772,103366643605651),(1775,594245071879327059109264850984),(1778,9150639005135377129515),(1779,8855491099955487432747),(1783,9150422813660022513722),(1788,9298239962829606887517),(1792,132503030800430),(1797,916151800548483178192161341490),(1800,8855401009271242760281),(1801,8855328947281171587153),(1804,100616052547719),(1805,9150512881256066572303),(1806,13892763787),(1814,842273747645841542),(1818,1117024663345430617),(1823,1360149213027319846),(1824,12282126369),(1830,100615851237521),(1835,10268860561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2512262 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45c0e282371051 0x8dc1e942358bea 0xb940e388290792 0x22f44808909046a) (w 0x1c7c366856b0356 0x169c37c89410e66 0x4432580130bea 0x8d623981ab857e)) (q (w 0x3ac11b85dd02a1 0x52c2b8822d003e 0x4c2fa8235069e 0x52c15f80110c96) (w 0x3941c042358356 0x2644167888d02da 0x90e1858237833a 0x4411a8afd03e1))) (q (q (w 0x264402582c484cb 0x9fe42c88c30cd2 0xca411b88711641 0xe3c153827f051a) (w 0x1ccc12e8ac904ce 0x250438f87110df2 0x188a11bc7f314fe 0x238a160c5510a96)) (q (w 0x8dc2a6890f19ae 0x195c15f864b0026 0xb163f986bb0cee 0x2234169c0e50229) (w 0x3a4445864b0026 0x23ac2088bd7059e 0x245c49288c71952 0x1c4415f82c510f2)))) (q (q (q (w 0x169c13289410e3e 0x130a162c011046a 0x5b410a81f70162 0xb24166804b002a) (w 0x674334899117ae 0xc9c0ca8b2083ef 0x21c4146832917ae 0x97434381f71186)) (q (w 0xc440f28b20861f 0x9740fb86868627 0x1b8427d8ad683ef 0x1af21a7c8bd1172) (w 0x79416082cf05a6 0xb841a7828d111a 0x5b40f181f705c6 0x67433489910096))) (q (q (w 0x12e12e89490b4e 0xd6417182e10625 0x21c4487828d061e 0x195c2d3804b1186) (w 0x12e21b86770022 0x23ac169c4a717ad 0x21e448b88c71952 0x1eec39982bf0096)) (q (w 0x1b3438f87110df2 0x29fc1c587651282 0xb1421b82350fe6 0x20c402404b84ca) (w 0x53e15a814f04d2 0x2b2413382e104fd 0x22fc46381d704ba 0x250438886f90e66))))) (q (q (q (q (w 0xb3c00a811484cb 0x1af40ce8669111a 0xc440b681e51642 0xd6417182e1009e) (w 0xb0421b825d061e 0x5e44024015851a 0xb16325801284ff 0xafc1af8237846e)) (q (w 0x1fcc53f82c10cae 0x143c092430f851a 0xb8437585d5015e 0x222c0fa825704b2) (w 0x1a7407482cf0876 0x32a4475832d16ae 0xc3c4998879124a 0x1c7c53f82c105d2))) (q (q (w 0x1ccc3c187e30e22 0x1be44a087f3051a 0xafc0d589a304ca 0x6ae02580110b4e) (w 0xef40ae81731009 0x3ac05b4265917a 0x16fc0a181450372 0x3c408e42e98296)) (q (w 0x2a420f89e30216 0x138c2bf822a823b 0x22e41e08cd70dc2 0x19a403682a3023a) (w 0x201416f82e305c2 0x231c0ae81f704ba 0x230c4658775077a 0x12c2d38859117a)))) (q (q (q (w 0x6ac21b814d0296 0x1be43dd87830e66 0x1aec4a0871f0e22 0x47600882350fe6) (w 0x1be439980151265 0x2504366871f0e22 0x14b2115c7f314fe 0x1af408a879308da)) (q (w 0x6740cd83138d8a 0x252c16782e305c2 0x13c0b681e50222 0xb04115832d1846) (w 0x1b3453f811d051a 0x8d44a087f30e3e 0x195c2d381ab086e 0x452025c04b0022))) (q (q (w 0xb3c44680e5009e 0x7c42b5411d81d2 0xb8c12141ab9292 0xf2415a8991054e) (w 0x7c64a0871f0e22 0x7fc192863d1919 0x78c5b783111c02 0x1df42ed8725018e)) (q (w 0xf545f88c188457 0x1df42ed89b5018e 0x2a642ee8548846b 0x3c407589e28487) (w 0x159441182350486 0xe341c587650eee 0x6ac45e88c31172 0x192c00985f51292)))))) (q (q (q (q (q (w 0x8d615f804b0022 0x1fcc53f82c10989 0x58c2df4243851a 0x20642b28835069f) (w 0x2434494802519ba 0x8ac1608243053a 0x1fcc366877714fe 0x25242d389410716)) (q (w 0xa3415f864b0026 0x6ac0258011046a 0x15c451b876a804b 0xb9408b422b82be) (w 0x1c7c1bd8315088e 0x9421b82bf1282 0xdca012c2bf0bea 0x9543de82b50996))) (q (q (w 0x10e421f8615078e 0x107403a80730af6 0xe340c28cd70876 0x22fc46188b91196) (w 0x1be43c185f110b2 0x1aec1c587770eca 0xdb407440738fe6 0x6740c28bd7111a)) (q (w 0x1d647788811252 0x298c44685e1059d 0xb840b681eb0466 0x1d434e8c2316ae) (w 0x1be4399828d0582 0x29fc4a0871f0e22 0x1cc45e41178fe6 0x226c2b483d5022e)))) (q (q (q (w 0x4415f864b0026 0x12c4a4821f0356 0x3940094011804a 0x109403682a280e7) (w 0x15a46e783d513c6 0x22e4402889b071a 0x52c4a488c3077a 0x348208bc437029a)) (q (w 0xb3c29882390842 0x16ec2e18111006e 0xf5403a8c2303c6 0xa34160889b0ad2) (w 0x1c7c38882bf022e 0x29fc1c587651282 0x57421b814d0fe6 0x252410f815b088e))) (q (q (w 0x4402581ab004a 0x238460682d28097 0x12c45e88671202 0x1c7c15f8011086e) (w 0x6ac01289410d9a 0x230c6c488b88023 0x12e3278010804b 0x6d4025814f0025)) (q (w 0x68a025c8c7057e 0xca419381c102d6 0x1c7c0e882b517ae 0x1fcc53f82c11282) (w 0x21f40b24075851a 0xb9c17182e1038e 0x29fc160829d00ea 0x25043f987330d9a))))) (q (q (q (q (w 0x20ca08bc28d0df2 0x45c02540e181c2 0x12e008855b0b4e 0xb9c0b2c1111295) (w 0x16fc43441a3851a 0x12c132814b0346 0x4c4e783328097 0xafc2ed82cb0c9e)) (q (w 0x111459c88b88383 0x37bc219895d0a0a 0x22f40bc88051536 0x8d615f81b51192) (w 0x2ce445c81730685 0x22ec397895d0a0a 0x232445e82350026 0x20f20b9c2bf036a))) (q (q (w 0x18ac0b987af05aa 0x23240da81c11196 0x12c00882bf117a 0x15c451b87b88097) (w 0x12a0b9c15f005e 0x442ad85a7022e 0x34e4463404b85d2 0xcba08bc04b1192)) (q (w 0xe5a0e0c9090956 0xb9c15f81c102f2 0x24220e0c04b1a72 0x38d406a89330192) (w 0x12c1738d390382 0xca44cf40d5822e 0x2b243f982e305c2 0x246c498838f06be)))) (q (q (q (w 0x156c2d380d510fa 0x45c146804b0022 0x1b8402888b881ab 0x7cc1c0821d058e) (w 0xaac2c480e501c6 0x1eec3888a7f0562 0xf3c40287ef0c62 0x55437c89410fe6)) (q (w 0xef412e881d02ba 0x22fc46388bb117a 0x534025801110b2 0x14617380d5086e) (w 0x14408bc28d02c9 0x151a028c2e701aa 0x1cf438f86cd131e 0x11b43134165865a))) (q (q (w 0x1cfc0cd819101b2 0x4440be86bd059e 0x29fc188804f03ca 0xb8c170871f0d9a) (w 0x45c4a087f306b2 0x232443e891b051a 0x169c06a843700a2 0x14602580110ab6)) (q (w 0xafc1e1833f1191 0x3562f880110ab6 0x89402284b111f1 0x220440c81790026) (w 0x2afc12b87af121a 0x2c2416582730f56 0x12c2ad82bf05ce 0x1be43eb87330be2))))))) (q (q (q (q (q (q (w 0x2c82022c01101aa 0x2a2417182e104ae 0x19dc0c1884d0fea 0x1be4399855b0b4e) (w 0xa343f98a7f0582 0x1cc22a418390fa 0x1e4c057864f0322 0xb8411986c5059e)) (q (w 0x1a74611825704b2 0x60c49a835116f6 0xb04022887d1216 0x1ccc38f86cd14fe) (w 0xa3437c89410fe6 0x156c2d382bf01aa 0x116028804b0022 0x1122039c45b00d5))) (q (q (w 0x6d445e88bb070e 0x35621b814d1192 0x60e072819b059d 0x49c07789d10171) (w 0x406c86ed024a 0x13c0b681e50306 0x3234192878b0622 0x189c311846d0c52)) (q (w 0x1c7c3668a7f0582 0x156c2d389410fe6 0x87c29f828d086e 0x14402280d50096) (w 0xc4a000c2bf0022 0xb8c170804f03ca 0x24d408b832d1846 0x60c16081a310fa)))) (q (q (q (w 0x1fcc38f86cd14fe 0xa3421b85a71282 0x156c15f80d50002 0x114028804b0022) (w 0x1160b18c068003 0x38d412b8327027d 0xe3c58481d110f2 0xee4318404b85ce)) (q (w 0x12c4848e3511f2 0xb9c15f8013071e 0x14612e85fc8097 0x600886490001) (w 0x32a008c4f311d5 0x1f0422740b986f2 0x1d842518a148197 0x10d433a84390c52))) (q (q (w 0x15ec1c2882309de 0x25dc16f82e500c2 0x64c0a780b9199a 0x192c241801313d6) (w 0x1aec15f83d9012a 0x231446e88c30fe6 0x2e60008189118e 0xafc45c805f0589)) (q (w 0x17e45e8001118a 0x17a05cc1890172 0x78c1ea80830136 0x9c40ec8969100a) (w 0x231c45e80b91196 0x230c46e88c50312 0x73437c87bb057e 0xb3a02fc00112e2))))) (q (q (q (q (w 0xf642418193075e 0x44a0871f0137 0x248a05cc095051a 0x24ac49688e90922) (w 0x1be43dd8783120e 0x8c4217801281ab 0x1fcc53f84d481b3 0x49626c892681df)) (q (w 0x141428e80d90a31 0x354092854101de 0x1be43c18733057e 0x402f80b90cee) (w 0x1b2428a82c481ab 0x241c49588e91246 0x1d9437c87bb0f06 0xaa457940d98716))) (q (q (w 0x1f440098639094a 0xfcc1db81290c96 0x12042828a290332 0xafc313862301de) (w 0x25c40e689410e3e 0x1fcc53f828d0582 0xfaa09fc6570cee 0x9a4416881102c6)) (q (w 0x1d4473841505ca 0x4fc0b88541124a 0x106209fc6570df2 0x122c0e281b705c2) (w 0x242421e80ef0a3a 0x195c06c813f10ce 0x1be439982bf01aa 0x1fcc53f828d0582)))) (q (q (q (w 0x17c05c86770002 0x404a809a8173 0x189c1ea84e68137 0x4942a780d081ab) (w 0xafc70584f5007a 0x250438f86f90fae 0xa3400087f314fe 0x1e0c5808c7e807b)) (q (w 0x150431384670df2 0x34614687f314fe 0x17144e386330195 0x188c06888ef09f2) (w 0x25c40e687bb0a82 0x1fcc53f828d0582 0x32e37c873304ce 0xb845a682630775))) (q (q (w 0x126c4738929082a 0x1eec28380cb00ea 0x32e32b84410df2 0x4541d883b700dd) (w 0x120405a8ddf04d6 0xb8417186bd0d8a 0x189c31182eb03ea 0xcb434e80f70876)) (q (w 0x24cc1ca88eb0a82 0xf40658879124a 0x1d9437c87830e66 0xb044b881cd0716) (w 0x26c22087f314fe 0x2e414689410e3e 0xda01ec05f0002 0x243421e898501aa)))))) (q (q (q (q (q (w 0x1fcc53f803d15e2 0xa340008971039a 0x2d9201bc0b900be 0x5340a585bd18d6) (w 0x401b814b0b9a 0x9cc27881f4806f 0x250436686f90e66 0x204a01ec28d0002)) (q (w 0x17e4748923079a 0x314379828f1561 0x12dc71f8215002e 0x15f42c086a305c2) (w 0x231446381d7033a 0x22fc46188dd136e 0x1be439982bf10b2 0x29fc35d89410e22))) (q (q (w 0x5e01b80010fe6 0xb0415f82371255 0xdc00b8a7f051a 0x24b432b80010fe6) (w 0x401b892b1a72 0x24dc1ab8bd680df 0x26e14687c7033a 0x9741c7836909ed)) (q (w 0x26c49284d914ba 0x13ac19283270652 0xa3403781ed0f8e 0x1be43dd82bf002e) (w 0xdc4a0871f0e22 0xa9450a40178cee 0x38fc25780c50c4e 0x2c1c2c080e501c6)))) (q (q (q (w 0x23144638289033a 0x22fc46188dd136e 0x1aec4a08711057e 0xdc00087f314fe) (w 0x5417381f680df 0x1be4399892b1246 0x2504366871f0e22 0xdc00087f314fe)) (q (w 0x5c21b806f0cee 0x2d6088840e802b 0x1bc00a80b983da 0x5601b8017086e) (w 0x10e403684311171 0x12dc1c283d50836 0x6745838969095a 0x237446288c71196))) (q (q (w 0x1c4437c87bb1186 0x7343f986bb1282 0x5401b800112e2 0x24ac18783f8802f) (w 0x437c8733057e 0x1be00b8015006e 0xa340f6809b09a5 0x67408e84368197)) (q (w 0x248c0378165065a 0xb040658875125e 0xdc00a8017051a 0x1c4438f86cd14fe) (w 0x5600089410fe6 0x6d40a7864f0025 0x5e4638015057e 0x5e00b86490029))))) (q (q (q (q (w 0x2aec19581731099 0x156c03a82e7007a 0x5400b8649006f 0x5b4275401785d2) (w 0x265432481b480df 0xafc37c8733118e 0x215a068c017002a 0x1fc206ac92b04ba)) (q (w 0x268452a8b8100da 0x1be4399825d132a 0xd8419589410e22 0x5e425540d9857e) (w 0x212c4988b090096 0xd8419580d501b2 0x1be4399855b057e 0x35623c85728097))) (q (q (w 0x192402540d98b66 0x3440008017002a 0x124c06684788097 0x33628e8573026e) (w 0x8f42d786e10725 0x38c0f980c50b92 0xac42c4862f01ca 0x22ec6e586870cca)) (q (w 0x1fcc15f88c9036a 0x1be43eb87bb0e66 0x25c40e689410e22 0x97400088c5117e) (w 0x5540ae8649117a 0x19dc21b814d117a 0x1bc0258015118e 0x34600b89410e22)))) (q (q (q (w 0xca407181950811 0x1242078e3f064e 0x14240f68a670f8e 0x29fc1608711074e) (w 0x1c7c14681830fe6 0x97421b80011282 0x1246f380b48093 0x2504388806f01a2)) (q (w 0x2d60258001002e 0x22f429986490891 0x12b40258015057e 0x1eec46280b51196) (w 0x231c00080170df2 0x1240f689a4802b 0x1bc05a804b074e 0x5c00089410e22))) (q (q (w 0x33200ac015051a 0x9c035401782be 0x28a2013cd3708b6 0x1b141d081310896) (w 0xa14402883d0a5e 0x136c4d585d31536 0x64c45d8def09ae 0x95410c85f708a6)) (q (w 0x2c240e887330e3e 0x5402086f91282 0x232445f88590002 0x99445e82bf036a) (w 0x64c12a85f68093 0x44d58b090097 0x150420181c880d7 0x1ac496887d124e)))))))) (q (q (q (q (q (q (q (w 0x19dc2f8803d0652 0x1aec4a0871f0082 0x29fc1608971039a 0x4024828d0fe6) (w 0x1241748037002a 0x7cc0ce88768093 0x1ae42c88bf1186 0x2f5c06d8da9190d)) (q (w 0x19dc15f806b15e6 0x1c7c17381d10f2a 0x2c2412c82571282 0x114a035c1270092) (w 0x2d645e8805073a 0x193c09a8b2701a9 0xfbc5fc40cd857e 0x45402380cd0d16))) (q (q (w 0x8cc4d782fb015e 0x2f5c160816b0336 0x2d4193828d15e6 0x250438f879500d6) (w 0x2c2412a87f314fe 0x540e883250092 0x11e000854305ce 0xe8406281e914f1)) (q (w 0xa143628583003a 0x20f44db8a9d0162 0x216445f88c511ba 0x6745eb82cd1356) (w 0x17c400082bf14ba 0x1c7c17381d1002a 0x7343f986bb1282 0x2c2412c825712e2)))) (q (q (q (w 0x7425f8452803b 0xb9c33b8047038a 0x95400a86f90e66 0x9a00ec0491612) (w 0x133c0644027810a 0x232404d8926808f 0x1c7c3888049125a 0x1ae000801d1282)) (q (w 0x1e54579887f1691 0x2aea057c9410e3e 0xc9432780af002e 0x7402488c9007a) (w 0xf200bc12700d6 0x232400b884d0656 0xe140394017803a 0x5745838025100a))) (q (q (w 0x22f400ec8c311ba 0x421b8015022e 0x22ec5a482b0804b 0x1fcc21b814d0296) (w 0xb9c08b801700d7 0x2e446440af802e 0x5c1d380af0163 0x7ca00bc0490002)) (q (w 0xb240df8049850a 0x17dc1d981930376 0x74415a82550432 0x10433b8001057e) (w 0x1c7c00a88bf10b2 0x57c24440af9282 0x208c17280ae816b 0x5c3248127016a))))) (q (q (q (q (w 0xed41cc858e815f 0x6ec54e8ccd037e 0x9542fb83b30326 0x74415a833d0672) (w 0x216432b80410be2 0x1aec46188c5117e 0x5400b80010fe6 0x98440240b9857e)) (q (w 0x208c19e834f0792 0x237405c82e50806 0x230c3f986bb14fe 0x195c33b85f10002) (w 0x5445f8859002e 0x5c32480af107a 0x86412c8048815f 0x1c7c0e882b50592))) (q (q (w 0x95c4c840499282 0xce427e40b983ce 0x100c0e882b50092 0x19dc00a85f111ba) (w 0x67445f88590cae 0x2e43f98a7f0d76 0x230c00b89410e22 0x2bc3248001118a)) (q (w 0x13942014049802e 0x2f5c02582b4815f 0x250438f80410002 0x36442af404b802a) (w 0x15c410784450026 0x57c01788e90c96 0xd3c42488130bda 0x248c0e3882f1512)))) (q (q (q (w 0x10400082bf120e 0xe2c3b289410d9a 0x1fcc53f828d0582 0x3161728015002e) (w 0x1b342a08081015d 0x25c40e686bb1282 0x1fcc53f828d0582 0xbc11540af85c6)) (q (w 0x2b3407282ce805f 0x17dc35e8193022a 0x13c12a82610242 0x211c52e81b71486) (w 0x20b41a78811005e 0x19dc2f88001015e 0x1b3438f86570082 0x29fc14682c11282))) (q (q (w 0xb8400a80170fe6 0xbe02582e305ca 0x25dc167864b0fcd 0xbc0b580cf10e2) (w 0xafc146804b018a 0x1fcc53f89410e3e 0x5c32480170092 0x9c1bb83ee805f)) (q (w 0x5844ee824917f2 0x2044423825502f2 0x74415a819d01b6 0x2f5c57987950fea) (w 0x250438f86f90e66 0x5c0248015005e 0xd5c02740418002 0x39444681f1022a)))))) (q (q (q (q (q (w 0x21d4074864b0026 0xafc0ce809b059e 0x2504366871f0e22 0x1fcc53f828d0582) (w 0x3d407580d88097 0x26840af806d0282 0x1f1c192835714ba 0xb940258923105a)) (q (w 0x1c44000828d0082 0xbc00b80491282 0xaca017c0170c92 0x5a020c43904aa) (w 0x2e420140498c92 0x99446e88c3004a 0x542f88859117e 0x41d386570cee))) (q (q (w 0x29fc35d89410e22 0x5e01780170fe6 0x1fcc35d802505d1 0x1f1c1744025805e) (w 0x5c146802506b2 0x1240178001074e 0x37bc54d83a4802f 0x232422488bd1176)) (q (w 0x23ba012c017057e 0x24a449a81dd0bf6 0xf419687af121a 0x5c00a85f1004a) (w 0x22ec13f83a4804b 0x232422488bd157e 0x940658017057e 0x1be439982bf07f2)))) (q (q (q (w 0x5c4a0871f0e22 0x24ec30940258002 0x78c53c85c30cfe 0xad412a8cb10266) (w 0x1be43c1873306c6 0x254020825e805f 0x1ebc2a4883d0792 0xb94411834f016a)) (q (w 0x22f446188cb005e 0x400b82bf118a 0x24a2017c015004a 0x4ca020c881015e) (w 0x308c12a81e31962 0x722020c04116ae 0x1ccc34e80751102 0xb044b881cd0df2))) (q (q (w 0x1043f98a7f051a 0xafc017828d0882 0x400b80150be2 0x13f2017c0250cae) (w 0x1ccc1b182b50676 0x1063f986bb0df2 0x10417082e316c5 0x230c465819d0172)) (q (w 0x216445f88c511ba 0x250438880150be2 0x400b87f30d76 0x248c02581648083) (w 0xbc02080cb125e 0x1c4438f80250cae 0x9600080171282 0x5445e801d04c9))))) (q (q (q (q (w 0x1fcc35d8025086e 0xba401240158002 0x1c4438f80150196 0x941d380171282) (w 0x19f43f740158002 0x1ebc05a8def129e 0xafc46481b504e6 0x5c46586f90e66)) (q (w 0x21cc053401d917a 0xdc00e402582d2 0x5ec0a2401d802a 0x2014215816109c2) (w 0x2c2455f87af04b2 0x232c46488bd04e6 0x1e0c3998859117e 0xbe00e80170df2))) (q (q (w 0x2bcc40c80db1b51 0x1ebc49a82e7157e 0x250438f803d065a 0x7400b86f90e66) (w 0x761748017805e 0xb9c08b806b002d 0x41d380b1002e 0x52000c01d002e)) (q (w 0x20ba000c0010c92 0x14a00ac81302ae 0x164409640178002 0x5c00ec09507b2) (w 0xde1af821a805f 0x262a01ec0ab055d 0x229c2288077009a 0x1c440be89a10dae)))) (q (q (q (w 0x67c0cb83270652 0x97451786f91282 0x22cc45688af06c2 0x22a41e888b10e32) (w 0x105c000889f10aa 0x209a020c1ab005e 0x2b040f6898b0872 0x10f4483825d08ba)) (q (w 0x22f4484890b120a 0xbc3f986bb0356 0x24ac01b89228093 0x1be43dd8913118a) (w 0xde4a0871100de 0x12602080630091 0x22fc461803d13c5 0xa9c10a89a103de))) (q (q (w 0x37942f285e3006e 0x22c03484ab047a 0x6ac024806d010a 0xde01789410e22) (w 0xf61c781d51c7d 0xde020897b006d 0x126036808512f9 0x207c07e86810029)) (q (w 0x1f3200ac14b028e 0x52c00a808b148e 0x278460f8842802b 0x2a4c01b404b8372) (w 0x12452389e2809b 0x52c00a804d0116 0x10401b89410e22 0x52c5a2802f0356))))))) (q (q (q (q (q (q (w 0x1e5200ac041006e 0x5840af8803111e 0x208201bc0010282 0xcac1ad8a59142e) (w 0x22cc44f80371076 0xbc37c87330002 0x12e407a8012806f 0x10d405983851042)) (q (w 0x22cc4488d0d0872 0x36c1c587770df2 0x400a8037114e 0x8fc0f582ae806f) (w 0xc9c19480ab047a 0x200c52c8a0f04b6 0xdc03680850116 0x1be44a087330e22))) (q (q (w 0x445688a9113e 0x339c45a4037805e 0x200c52c8bf5064a 0x229c50d85348083) (w 0x1ccc020845b0746 0x1b3a020cced0df2 0x4a024caad1a66 0x303445988f912c6)) (q (w 0x116c401825b145e 0x1c6445780490872 0xdc0e68ced0082 0xbc000889f12e2) (w 0x3ec45e4015802a 0x268201bc0151192 0x339403680850272 0x3ec49683d90f72)))) (q (q (q (w 0x1ad2020c9410e22 0x24140f689a90a1a 0x6ac01b8041120e 0xcda024c02f002a) (w 0x14f440b404d8ea6 0x214026404f9bca 0xdc020804900da 0xde01781ab002a)) (q (w 0x5601b897b0029 0x21a43dc8e4d1099 0x278201bc0fb02aa 0xdc0a58b451c82) (w 0x52c1e88b45144e 0x1c2200ac001002a 0x196c028811307fa 0x1e4c3db81910c46))) (q (q (w 0x29fc6ad86c50616 0xbcc39987bb0e22 0x25043f983270652 0x974564838f0df2) (w 0x10619686a0806f 0xe3c38883270385 0x12612e89411592 0x22a442a8037113d)) (q (w 0xbc2d3855b0002 0x5400088b11166 0x1463288014809b 0x1414020404d809a) (w 0x227c1058b39116a 0x44598015097e 0x1440268001114e 0x140469982ba8083))))) (q (q (q (q (w 0x22d41ec8a0f10f6 0x73421c8a85089a 0x25c407388b10a0a 0x227c2ad80490a26) (w 0x5425f88a910aa 0x22bc01780011166 0xbc00088a70e32 0x10600a86510082)) (q (w 0x5442cc80f31071 0x19441e8404d8296 0x5600080150082 0x52020c3251359) (w 0x146000889f0c9a 0x6dc06982231075 0x142c38c88af04ba 0xbc00088b111e6))) (q (q (w 0x1440d580150c9a 0x144324801480a3 0x105c03280ec80a3 0x20ea032c001002a) (w 0x9c2e181610a1e 0x95412d8803093a 0x192437c8b570fc6 0x229c03288b50c96)) (q (w 0x1440178001113e 0x5600a864d002a 0x291c5138b9b02a5 0xf440a58b45009a) (w 0x37a00ac001002a 0x174c4104027890a 0x3e422884df1006 0x22c445984a90df2)))) (q (q (q (w 0x8a2017c0150002 0x18c27486a9186e 0x19441be84cf11ce 0x194c0d2801511da) (w 0xc6c1e4404d805e 0x205c134818d16ae 0x132c26680f30bba 0x1a9c47c8ca51176)) (q (w 0x1eec25a804d0886 0x69400a86f90f06 0x1362d3802f0ca6 0xc0d7808f0905) (w 0x20c2028c65100c6 0xcc27482f5186e 0x6c42ab878111f2 0x1440268931003e))) (q (q (w 0x540178653034a 0xce07985dc805f 0xbe00b864d005d 0x1360008653114d) (w 0x328441482f50ccd 0x16344a3880d0066 0x229c32880339216 0x1f5c3dd88e10002)) (q (w 0x242402681a50df2 0x229a026c02f002a 0xbc02680010c9a 0xadc32588b2805f) (w 0x22c400a802f1972 0x1b64231404d8002 0x133415381cb0652 0x2b2408986f90996)))))) (q (q (q (q (q (w 0x1340d280f9071e 0x22a44588cb904ba 0xbc000889f10aa 0x146329804d802a) (w 0xdf43d68c3709d1 0x1440d28015005e 0x1c82032c04d00c6 0xa9c45d84d10652)) (q (w 0x1a9c15b81130396 0x194221838f1592 0x97402881a50002 0x7b401b4065805e) (w 0x23b442f88e30092 0x12600a80011172 0x97415b887d07e9 0x156c02480698886))) (q (q (w 0x362024c02f00ca 0x22e4008883f06a6 0xbc5648325002a 0x160439182f68023) (w 0x44c1bf83f5010e 0xa9c36c84430d4e 0x1eec260838f1592 0x1bc008825d0df2)) (q (w 0xe2c4a089cd0e22 0x1440d280490cae 0x46026802f0002 0x30dc4ce8d4d1061) (w 0x194403140498f92 0x23e4274804900cb 0x1be43998051034a 0x54463804d1262)))) (q (q (q (w 0x46026864d0022 0x57c37181a1006d 0x229c17a882901e6 0xd7c12e88671202) (w 0x1be43dd838f1282 0x261c564832b1086 0xbc00888bd1212 0x4042fc40118002)) (q (w 0x54403d81b8805f 0x1260ad804a806f 0x111c2cc81271c9a 0x12e0a58e191516) (w 0x41e88037806e 0x298a008c011009b 0x25ac1968cbf0692 0x95c176405196ae))) (q (q (w 0x114a035cb570d3a 0x22cc447882109be 0x1be0088001114e 0x52203acdb10291) (w 0x20c13a825105b6 0xd3c13a806f0022 0x91403a406f8022 0x176c392820707d2)) (q (w 0x1a0a03ac011002a 0x25ac17982610baa 0xd941c485110c56 0x210c48681c5101a) (w 0x149445e88671216 0x1be439987830fc6 0x1ebc00885f1002a 0x3cc3298a99034a))))) (q (q (q (q (w 0x2782043c01700ef 0x111443f408b81f6 0x52404780fb11da 0x14ec23e80db0286) (w 0x23e37c8783024e 0xcb404dc62b137d 0x22f4485890d1052 0x29c04782a0814f)) (q (w 0x5432981a5194a 0x1d42d38087002e 0x1d603780171292 0x23a4409844511f1) (w 0x141408c4087925a 0x11c2e880fb05be 0x25da053c6f90f06 0xe34544844501ba))) (q (q (w 0x23b4493884d102e 0x1d8c04380a71192 0x6a043c0150d3e 0xcac179807d0df6) (w 0x24140e28907101a 0x219c470890b1086 0x69404388bd1202 0x1be439980010ca6)) (q (w 0x1ec00a869f12ea 0x3ec3dc401b802e 0xbc2de8a4700fb 0x21e00a808f02ce) (w 0x20a4086835b1085 0x329404388bd1216 0x44329868b034a 0x5437c8733002e)))) (q (q (q (w 0x6e03780750036 0x10e4669844d18b5 0x1ec652853901ce 0x1be43c180110a4a) (w 0x5c32981a5002a 0x11a415c8562810f 0xe3465f84f915a2 0x10f4483832d12d6)) (q (w 0x23844858905121a 0x69404388bd10ce 0x1f8c39980170ca6 0x1a7c3df89750df2) (w 0x1bc03a801b002a 0x1be17783448037 0x2fe441d87f51512 0x32542d883f707aa))) (q (q (w 0x16ac47988af0e32 0x1efc2938051116a 0x1a7c39987830fc6 0x229c45188b30df2) (w 0x444f88551152 0x1d600a89490022 0x30dc5028a3700f9 0xbfa03ec0f302c6)) (q (w 0x1aa043c0fb0202 0x23b441989350506 0x21c464891b10fa 0xe2c4e6807d011f) (w 0x4410f86f90e66 0xb42053c0151292 0x18ac4b5825904ae 0x242c4868b57065a))))))))) (q (q (q (q (q (q (q (q (w 0x442f888bd10ce 0x2ae37c87e30e66 0x87c05580a700ed 0x1d42d389490022) (w 0xb7c29040778036 0x52401582dd0ca6 0x3ec57481010502 0x2bc5fa8816815f)) (q (w 0x13fc1ea8467159e 0x14e452885050a02 0x29fc05580a700ee 0x1fcc3b289cd0e66) (w 0x169c10f838b0df2 0x1d400a89490022 0xd141b240778036 0x265c2d8808107ae))) (q (q (w 0x37942a08a790506 0x23b44938833125a 0x21c464891b10fa 0x1ccc00885f10cee) (w 0x5434f87bf0df2 0x273403e808f00fa 0x5437c87330716 0x71403781b680fb)) (q (w 0x22f433b8bf91086 0x11fc094406f90ce 0x1a14310836f14c6 0xcc43158b57065a) (w 0xf541eb806f121a 0x241c64a81ed0b62 0x23844858905087a 0x1ccc45e890110ce)))) (q (q (q (w 0x25d437c87e30fae 0x1fcc53f869f0f7e 0x386c027406f802a 0x194c5b2404f802a) (w 0x3ec0018005010f 0x1c44037807d009e 0x1d400a80771282 0x194400b401b8036)) (q (w 0xa1c246404f8036 0x193c31183651436 0x1a4434b8629064a 0x176c29f87db0132) (w 0x6c2ad85f1043e 0x22d43f98a7f0fae 0xe2c4e6852700a2 0x228c37c87e30e66))) (q (q (w 0x22a4453804f002a 0x4459889f10aa 0x4a4531406f8022 0x2d9c25e847b06ca) (w 0xfec28282ef00aa 0x23e42e880470872 0x6c2ad81a51436 0x14445a868b0fae)) (q (w 0x1ccc1c589cd0a4e 0x5445186f90fc6 0x215445488a7009e 0x4400088b3113e) (w 0x11e00d864f00de 0x11e02386510035 0x343438e8527004d 0x1e0c08f8b571426))))) (q (q (q (q (w 0x1c412d84450e66 0x228c45988030df2 0x444f88a9114e 0x13c0238651002a) (w 0x16f4116401b8036 0xf44013c02f148e 0xbe00d814b0002 0x25b403d8049088d)) (q (w 0x541a981270296 0x6c017800107a2 0x52c5458598805f 0xbc00d800107a2) (w 0x1fec5ec882c8037 0x193400b402f904a 0x44f340178036 0x330409e8802808f))) (q (q (w 0x1d8c45688a7008e 0x54451801b0d3e 0xf22023c0170002 0x2042d883f7068a) (w 0x23cc4578719192a 0x265c03588b5043e 0x1efc02388210506 0x1be434f87330f06)) (q (w 0x13432b85f11292 0x229c4548855113e 0x5445180110036 0x6c32480170002) (w 0xc62023c01b0c9a 0x10ec28784cd0996 0x169c10f88b50e02 0x5445180110be2)))) (q (q (q (w 0x95c37c87e30f06 0xf4444f832b0792 0x2a342b140498002 0x23cc45787190b5a) (w 0x444f3838d0092 0x25d445688a31292 0xf2412a869f0f7e 0xf4400a889f0656)) (q (w 0x6c023883b0002 0x44538001002e 0x6c324801b0c9a 0x125a008c3090003) (w 0x5600083e71292 0xa7a00bc7030001 0x453b83230ade 0x11e14a80008037))) (q (q (w 0x2024c3470001 0x814000404d8402 0x14618e8000809f 0x202ac3210001) (w 0xd34000406b863e 0x1c6191800080df 0x203ac1f90001 0xa5c00040778406)) (q (w 0x2061a5800080fb 0x2008c01113b1 0x15bc000408f8aba 0x2ae1618000814f) (w 0x2057cbb90001 0x2e2c00040b198c6 0x2d65ac80008167 0x205ccacb0001)))))) (q (q (q (q (q (w 0x161c00040c59572 0x32e0c080008193 0x2066cc3f0001 0x16a400040cf9a2e) (w 0x34e3e2800081a3 0x206ac3ad0001 0x258400040d982de 0x37e698800081bb)) (q (w 0x2071c4a10001 0x172c00040e58b8e 0x3a61df800081cf 0x2077c1770001) (w 0xf8c00040f789da 0x4366ec800081f3 0x2088c2d90001 0x91c00041138412))) (q (q (w 0x45e3228000822b 0x208cc40b0001 0x3114000411d8d12 0x4862f38000823f) (w 0x2092c2930001 0x29dc00040938126 0x4a66888000824f 0x2098c39b0001)) (q (w 0x22400041338be6 0xb601680008113 0x209ac26d0001 0xbe400041379c5a) (w 0x600580008273 0x1bc5fc851d07b9 0x3c5808a288017 0x1841cf80351c26)))) (q (q (q (w 0x140201ac12b07c2 0x6a41f78e010d86 0x1dc02780490d16 0x14042038b6680c3) (w 0x38042cd86c30c1e 0x1ac32580cf001a 0x4544a4813480df 0x2d92067c04f01ce)) (q (w 0x1dc03083ef019a 0x44412640618d16 0x19342bb865300c2 0x69c16e4061819e) (w 0x1f436d85a30246 0x1d403b865316ca 0x1de030864d019e 0xa0421e82d71219))) (q (q (w 0x24c038824d0362 0x1fcc53f806100ee 0x1aa030c0cf0c9a 0x6470080cb0496) (w 0x1ee200cc06104aa 0x20406840618116 0x22432a4077801a 0x20663580b680fb)) (q (w 0x23c43dd87d70065 0x18c47086f90112 0x175c00e801901de 0x52c013401980fa) (w 0xdd200cc07d0032 0x11f43df8cab15de 0x78c58580130d3e 0xf64044855f0ac2))))) (q (q (q (q (w 0x4ac1ea80db002a 0x169200ac12d012a 0x13fc282801507fe 0x123a00ac12d001e) (w 0x4bc29185ef18f6 0x13fc09d81430d1e 0x19bc07480f7017e 0x252413b80170106)) (q (w 0x407380e5024e 0x239a000c019009e 0x14041ea84211316 0x7c01f805f0132) (w 0x124037807709d2 0x1b6c2f484750032 0x2fdc03680c300d6 0x10c1bb818e803b))) (q (q (w 0x1dc40c384c90236 0x2a640fd801d01be 0x1b40298b2d005e 0x30c05e8bf70bd2) (w 0x4cc54f86db08ce 0x6c05381e300ea 0x1ddc3b280130032 0x5400080890716)) (q (w 0x11f41378ca6803b 0x2e2013c0130476 0x29400e400b8016 0x5604480150002) (w 0xc9400ec3ab1051 0xbe4f080c901d6 0xbc2ef85d90b41 0x76a017c3d9025a)))) (q (q (q (w 0x78c29b8a9f08ce 0x229c00d843d014e 0x4c470838d120e 0x2241c58777120a) (w 0x54453802f0002 0xbe4fc811a802b 0x17340a280010101 0x6432680150296)) (q (w 0x36093800c8003 0x1c408f81270275 0x4b42aa80b0802b 0x15d41264019812a) (w 0x47c0908055044e 0x6400d8089005a 0x224016818b00ea 0x7f401640338002))) (q (q (w 0x62c00c801b0112 0x4044802d00ea 0x600086510066 0x1c3a00cc10b005d) (w 0xf545b7843904aa 0x31c0f181a919f2 0x1c942ed8213136a 0x15200dc11d0002)) (q (w 0x255c11e402d83c6 0x11ac25d402f8d3e 0xfe036802e8067 0x286c47c83350ba1) (w 0x256c4598013114e 0x12602485ea8087 0x41ec813701c5 0x5d4086803c809f))))))) (q (q (q (q (q (q (w 0x2b24192805103c6 0x185a01ec1370002 0x5d400b405184f2 0x50c014809680a7) (w 0x1e406a405f828a 0xb12031c001028a 0xa6c055406f8c9a 0x244203ac003000a)) (q (w 0x18c06a816300f2 0x1d400080f90002 0x178a031c49f0002 0x1d614d806b064a) (w 0x404b8bc70291 0x24055800500ef 0x348203ac00100ea 0x1f639d8c0d165e))) (q (q (w 0x78c1b2877f0a0a 0x304038832509fe 0x412e8bc7021a 0x1ac0f180408103) (w 0x340c690404180e2 0x78452282df181a 0x15400a83250b3e 0x19b40f0401584ba)) (q (w 0x2d840d486930b3e 0x141400a804d0ab2 0x44c33784ff0a06 0x104023825d0082) (w 0x50c036809f0142 0x23412e80810292 0x40de8053003e 0x563ee81130c92)))) (q (q (q (w 0x974351807d0efd 0xb94200836280fb 0x242441888b11c22 0xc9427f850500fa) (w 0xa6c1bc806b08f2 0x78c5b080b5018e 0x30dc00b8c0101b6 0x1f7400a800505fe)) (q (w 0x1924037849f0002 0x45c0f1803e802b 0x156192803f80aa 0x54037804900c5) (w 0x4645858166802b 0x17c03b809700a6 0x78c02b40638002 0x18c002806f802e))) (q (q (w 0x1d2031c0010226 0x12ac32480630092 0x563268001002a 0x1e40a480450289) (w 0xa6c0c5820c808b 0x14024c0e3002e 0x97402a8ac880c7 0x303203cc01f00eb)) (q (w 0x38fc62e83410966 0xe2c4e687651592 0x1be43dd89410e22 0x24246fc829880fb) (w 0xe2c4e6807d11d6 0x78c0a2801302c2 0x5c03f8c370602 0x169c089807900a6))))) (q (q (q (q (w 0x5632480150002 0x1e4029864b0089 0xc045b240798002 0x5403c8003000a) (w 0x1c40048076802b 0x192402b81e3002e 0x15e00080150956 0x15c00284ab00dd)) (q (w 0x19340008649002a 0x15e02a83c8802b 0x20d441886b11035 0x14a037ca5f05ca) (w 0x203bc01507b2 0x1d603b801f00ea 0x19d203bc45902b1 0x46416f83cb1566))) (q (q (w 0x59c2f28a7308ca 0x14ac0a2800100ee 0x1bc3a888a680ef 0x3032037c9410e7a) (w 0x12ac53e8a2f006a 0x10e403b806f02c2 0x51400b81e3137a 0x3c400780230062)) (q (w 0x165c20989630122 0x43248075000a 0x14a007c64d002a 0x5442cc80451cae) (w 0x514014814d0252 0x27b200ac14b0286 0x56c12e82e5181a 0x192400f8a37088e)))) (q (q (q (w 0x20dc0578053064a 0x1b41e8814d0002 0x52c0a181450052 0x3ac0a94023801e) (w 0xc651380850372 0x8c079804b0371 0x3e007814b0286 0x24244858d39114d)) (q (w 0x141407a89cd14a6 0x300428081490716 0x14c00b805d00b2 0x288a011c00f0002) (w 0x156c1b5838f00d2 0x25c5854035842e 0x7a025c0091cae 0x3c0008023006a))) (q (q (w 0xc0471a82fc8047 0x2afc1b3881504ae 0x24c4458855b0a4e 0x1f5c43c89090f36) (w 0x85c1b589cd0e7a 0xe2c4a086f9006a 0x8e00780010046 0x7c12e805506c1)) (q (w 0x3c00083d900a6 0xa04035401f8046 0x223c1b081cf064a 0x104c4b180f10026) (w 0x3c0008023003e 0xc94098803c803f 0x44a08ac90e22 0x1944844023803e)))))) (q (q (q (q (q (w 0x8e00f800f0046 0x178c01783250059 0x52417f84ab00da 0x7c00080230202) (w 0x8e3288060803f 0x1f5448587e50021 0x13fc1ea85050e9a 0x3042cc8ca50a06)) (q (w 0x20dc19280530096 0x5340078001015e 0x50c0a2802900da 0xbc2008c01f0296) (w 0x3c00a80111c6a 0xdc018801f029a 0x52c0a181450052 0x1b9c600400f803e))) (q (q (w 0x5c029805d00b2 0x2d41f681fe8023 0x9f42ed872503a6 0xdd4019889c802b) (w 0x9c23e84a30522 0xe2c3bb801301b6 0x1fcc35d89410e3e 0x166c5b0800c803f)) (q (w 0x28455e86150c26 0x47400a8da90146 0x52400080f915fa 0x40a480970286) (w 0x74453400d8012 0x34086801f064a 0x3e43248afd04ee 0x3c008864b0096)))) (q (q (q (w 0x44c029400d8002 0xde424a822e802b 0xa2c591877d0a46 0x284327894901f2) (w 0x25c0bc8bcd0146 0x2607f81490012 0x13fc19280c300d5 0x66439e850506c6)) (q (w 0x24652888f1282 0x44025800d001e 0x6cc414401d8002 0x4c00e890b114e) (w 0x34008804b0012 0x2082004c00f0002 0xa441ba84d108d6 0x1c7c009802708fa))) (q (q (w 0x363f986bb1282 0x36c17f851f152d 0x19240f18001001a 0x30042da8afd0efa) (w 0x1400b800f0c96 0xa6c06f400d8012 0x9ec03681870036 0x3c454c8a970292)) (q (w 0x1df42da800d186e 0x5c02680011802 0x2bf43258009000a 0x96c643400d801e) (w 0xbc38882410c9e 0xc040a4806d1282 0x5c0f180010206 0xec0034011800a))))) (q (q (q (q (w 0xc5a003c2790fb6 0x9ec3058461035a 0xab432a8007061a 0xf94026800f0002) (w 0x5c60085b50b6e 0x36c0564007800a 0x5e00982ff186e 0x23bc40c8cd30609)) (q (w 0x2074070401b844a 0x57c4478ca508fa 0x27343eb85250086 0x17c00d838b0df2) (w 0xf540098003002e 0x1c10880051802 0x242f880010022 0x4024800d001e))) (q (q (w 0x3600480050006 0x2034485825b1611 0x229c00083010c96 0x52406d80328023) (w 0x1b43bb871f0d76 0x6141c589410fe6 0x43248905071a 0x329461b880c802f)) (q (w 0x1c486881d0f2a 0xf5400b890b1446 0x400880131802 0x1400688a711c2) (w 0xc00280490012 0x194c003c0010012 0x37c05183ec8013 0x8840a481670352)))) (q (q (q (w 0xd4c025807101b2 0x4dc06e8a4701fa 0x3632680010046 0x4942a98c7b01ad) (w 0xc340b38aff0b76 0x176c15e80b3055a 0x3c32680010016 0x614404400b8286)) (q (w 0x1982008c80b1022 0x237c14084cf084e 0x104476810f11ce 0x4412d8b9d047e) (w 0x1c443eb8a7f0ca2 0x250437c87f30eca 0x84015800b0716 0x30040a483d500da))) (q (q (w 0x34002810105fe 0x193400080091136 0x226a004c007001e 0x36007800d0ca6) (w 0x210c17a807b1051 0x2c4868a5b0f2a 0x2034010802b04b6 0x1408082ff0292)) (q (w 0x244858001001a 0x23f2002c0070c9a 0x242a004c0fb08fa 0x2441481d105ea) (w 0x36c079864d194a 0xc9432988370292 0x407c80d50262 0xc043400b8ca2)))))))) (q (q (q (w 0x3e4003800b0023 0xea2005c001000a 0x28a42a884870cba 0x4e1c881d10ee2) (w 0x4c48587e51219 0x59c1f881090c9a 0x141409782810a46 0x1c4192846708e2)) (q (w 0x16409885030a02 0xf140a18a0500b6 0xafc24f81051352 0x1944004401381f2) (w 0x243404d88288013 0x193465280091216 0x52419280db01e6 0x4c5b288370262))) (w 0x3e4005801101f2 0x1600280070002 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,46),(2,1687584),(6,129206442188934),(7,240),(10,129204831273094),(12,5050924167710443092435445660909702),(17,1116993322700849286),(18,623997044324487281514292871375),(28,579425458335458254081504100399),(31,103363958407215),(34,117659959173259),(35,12148170899),(36,1053942378161848367),(37,927825645743947823),(38,15772000427),(39,128656753483910),(40,8892393620597372166289),(43,80817326252064),(47,927829493833351215),(49,1053942377624952879),(51,129206039322771),(53,1540274),(56,1458346),(57,132505044304017),(71,128657021624367),(78,596756922740501221188371529910),(84,1058472370632253579),(85,1139539360531693615),(98,1515701),(102,13557530771),(105,16980295837),(106,9335106423883448762415),(113,128654806958127),(118,1139547611097399374),(124,128656686080047),(131,14832697501),(142,132506923581613),(156,12147990675),(166,1761313),(168,10470162465),(169,657604719695413281),(172,16980263112),(186,94018043199622),(191,121510599155912),(212,98967590625448),(220,10201727009),(239,128102769434758),(261,139104396075215),(295,15772278926),(297,9187564045424532250829),(387,15772303567),(492,1695883),(567,1053959974374490255),(673,1917155),(674,9298244509318241714379),(709,534845713499540787448108941448),(716,10470228001),(718,8892393607402762928297),(743,136354006221005),(869,1720525),(873,10537345171),(911,3547447),(926,3547457),(993,129207784177803),(1101,15772336267),(1184,432),(1188,1884387),(1213,13893034119),(1249,129206509035667),(1299,13892845707),(1324,96723215973965194959642656),(1341,129206173802669),(1436,15772385487),(1439,9298244509318174605513),(1441,4381495706021261461097490666356870),(1507,98416425255046),(1603,8486322008206566809616),(1806,13892763787)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2512262 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x173c0c380c51685 0x148c1aa837704a6 0x29ec09781670416 0x11dc23a80bd0286) (w 0xf9c59c80cd010a 0x1e12783071386 0xd5c1408c870591 0xc9401f806b04b6)) (q (w 0x250438f873d14b2 0x3c00380148013 0x244127400b800a 0xe2005c0050016) (w 0x5241c280ff07b2 0x4327808500e6 0x192c00488028023 0xf64024805704b6))) (q (q (w 0x1400880010c9e 0x2aa004c00b001e 0x1140a48011978e 0x2009c001010a) (w 0x2c00283d90022 0x5e27780ec8023 0x10b400b809d0ca9 0x564281816708ae)) (q (w 0x23c007841701a6 0x38740a4814301aa 0x1400080130022 0x4600580090a86) (w 0x41ec8bc701c5 0x59a009c00b000a 0x126428b86710032 0x5e32480250a8a)))) (q (q (q (w 0x5fc08383030b15 0x151459f859503be 0x1b2c21480170caa 0x11c05d850309fe) (w 0x402480e3011e 0x44004800b001e 0x52404281431c3a 0x18a004c0050026)) (q (w 0x400580090006 0x8c32880a88007 0x26326810501fa 0x2470e80070045) (w 0xc027800f0c9a 0x14001897b000a 0x164c02881a88007 0x16d4033813908be))) (q (q (w 0x1c42cc8503009a 0x17c5e3804b0182 0x4006889b002a 0x514014814d001e) (w 0x16001814b0286 0x19c2da845f0b39 0x4e40d482790a06 0x5d402580c10b32)) (q (w 0x1f0c02f8bc700e2 0x40028949023a 0x50c0a28029001e 0x11ba002c0030296) (w 0x40a2800501f2 0x6001814d0296 0x5440dc86d302a5 0x50c0a28029010a))))) (w 0xc000814b144e 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  intro h31 h32 h55 h57 h59 h61 h77 h79 h95 h96 h97 h109 h111 h112 h119 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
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
  have good : Claims4 f s2512262 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3900,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1058,Z1929,(R Z2884 u55 55)⟩,⟨⟨Z333,Z4015,Z333,Z333⟩,Z1235,(R u34 Z2125 34),(R Z3198 u61 61)⟩,⟨⟨(R u79 Z555 79),(R Z4133 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1441 u96 96),(R (R (R u109 (R Z2326 u77 77) 109) u111 111) u125 125),Z3521⟩,⟨(R u82 Z902 82),(R u98 Z1742 98),Z2654,Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3923,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1107 82),(R Z1982 u55 55),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨Z387,Z4036,Z387,Z387⟩,(R u18 Z1290 18),Z2171,(R u63 Z3265 63)⟩,⟨⟨Z624,Z4152,Z624,Z624⟩,(R (R (R Z1497 u77 77) u95 95) u125 125),Z2375,Z3582⟩,⟨Z938,Z1782,Z2695,Z3799⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3950,(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R Z1155 u31 31) u55 55),Z2017,(R Z3012 u121 121)⟩,⟨⟨(R u65 Z447 65),Z4058,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1343,Z2211,Z3325⟩,⟨(R (R u79 (R Z772 u77 77) 79) u111 111),(R u32 Z1516 32),(R u57 Z2499 57),Z3632⟩,⟨(R u18 Z971 18),(R u98 Z1826 98),(R (R Z2752 u119 119) u125 125),Z3831⟩⟩,⟨⟨⟨Z262,Z3994,Z262,Z262⟩,(R u32 Z1196 32),(R Z2059 u112 112),(R Z3092 u59 59)⟩,⟨⟨Z522,(R Z4105 u112 112),Z522,Z522⟩,(R u32 Z1395 32),Z2247,Z3427⟩,⟨(R u79 Z805 79),(R u32 (R Z1628 u31 31) 32),Z2610,Z3683⟩,⟨Z1021,(R u109 Z1880 109),Z2787,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3906,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1069,(R u98 Z1938 98),Z2901⟩,⟨⟨(R u79 Z340 79),Z4020,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u57 Z1245 57),(R u34 Z2134 34),Z3220⟩,⟨⟨Z565,(R Z4137 u112 112),Z565,Z565⟩,Z1447,Z2342,Z3538⟩,⟨(R u82 Z909 82),Z1752,Z2665,Z3762⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3931 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1115 82),Z1988,Z2965⟩,⟨⟨Z404,Z4042,Z404,Z404⟩,(R u18 Z1303 18),Z2179,(R u63 Z3269 63)⟩,⟨⟨Z674,Z4157,Z674,Z674⟩,(R u32 Z1502 32),(R u63 Z2399 63),Z3593⟩,⟨Z949,(R Z1794 u97 97),Z2707,Z3805⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3956,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1167,Z2025,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z460,Z4063,Z460,Z460⟩,(R (R Z1363 u31 31) u59 59),Z2223,Z3333⟩,⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),Z1534,Z2541,Z3639⟩,⟨(R u18 Z983 18),(R u98 Z1836 98),Z2757,Z3839⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4000 u112 112),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u32 Z1202 32),(R u57 Z2067 57),(R u123 Z3099 123)⟩,⟨⟨(R Z534 u15 15),Z4109,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1403,Z2258,Z3439⟩,⟨Z830,(R u32 Z1632 32),(R (R Z2620 u55 55) u59 59),Z3703⟩,⟨Z1032,(R u109 Z1893 109),Z2795,Z3876⟩⟩⟩,⟨⟨⟨⟨Z88,Z3912,Z88,Z88⟩,Z1075,(R u98 Z1949 98),(R Z2908 u119 119)⟩,⟨⟨(R u79 Z344 79),Z4026,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1256,(R u98 Z2151 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z595,Z4142,Z595,Z595⟩,(R (R Z1469 u31 31) u61 61),Z2349,Z3543⟩,⟨(R u82 (R Z916 u66 66) 82),Z1765,Z2678,Z3773⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3936,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,(R Z2006 u111 111),(R u57 Z2971 57)⟩,⟨⟨(R u1 Z420 1),Z4046,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1319 82),Z2188,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z716,Z4163,Z716,Z716⟩,Z1507,Z2450,Z3613⟩,⟨Z961,(R u34 Z1800 34),(R (R Z2726 u55 55) u61 61),Z3810⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3981,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1180 u95 95) u119 119),Z2031,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z495,(R Z4085 u112 112),Z495,Z495⟩,(R u123 Z1371 123),Z2230,Z3352⟩,⟨(R u32 Z791 32),Z1546,(R u34 (R u18 Z2561 18) 34),Z3647⟩,⟨(R u82 Z998 82),(R u98 Z1841 98),Z2767,Z3848⟩⟩,⟨⟨⟨Z310,Z4005,Z310,Z310⟩,Z1214,(R u109 Z2091 109),(R u123 Z3106 123)⟩,⟨⟨(R u79 Z543 79),(R Z4115 u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,(R u32 Z1411 32),(R Z2270 u112 112),Z3489⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1669 1) 34),Z2630,Z3718⟩,⟨Z1043,Z1905,Z2859,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3917,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1087 18),Z1959,(R u57 Z2920 57)⟩,⟨⟨Z372,Z4030,Z372,Z372⟩,(R Z1283 u121 121),(R u98 Z2160 98),(R Z3228 u125 125)⟩,⟨⟨Z614,Z4146,Z614,Z614⟩,Z1478,(R u109 Z2363 109),Z3574⟩,⟨Z926,Z1770,Z2690,Z3787⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3943,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1141,Z2011,Z2991⟩,⟨⟨(R u65 Z434 65),Z4053,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1331 82),(R Z2195 u59 59),Z3319⟩,⟨(R Z721 u77 77),(R u32 Z1512 32),Z2459,Z3617⟩,⟨Z966,(R u34 Z1811 34),(R (R Z2747 u119 119) u125 125),Z3823⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3985,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u32 Z1187 32),Z2044,Z3085⟩,⟨⟨(R Z511 u66 66),Z4095,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u123 Z1382 123),Z2236,Z3392⟩,⟨Z795,(R u32 Z1618 32),(R u98 (R u82 Z2587 82) 98),Z3665⟩,⟨(R u82 Z1008 82),Z1862,Z2779,Z3859⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4009,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1227,(R (R Z2114 u97 97) u121 121),Z3194⟩,⟨⟨Z547,Z4119,Z547,Z547⟩,Z1423,(R u109 Z2307 109),Z3496⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1736 98),(R Z2643 u119 119),Z3724⟩,⟨Z1051,(R u34 Z1912 34),Z2878,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3901,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1063,(R u98 Z1932 98),Z2885⟩,⟨⟨(R u79 Z334 79),Z4016,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1236,(R u34 Z2126 34),(R Z3199 u61 61)⟩,⟨⟨(R u79 Z556 79),(R Z4134 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1442 u96 96),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3522⟩,⟨(R u82 Z903 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2655,Z3758⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3924,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1108 82),(R Z1983 u55 55),(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨Z388,Z4038,Z388,Z388⟩,(R u18 Z1293 18),Z2172,(R u63 Z3266 63)⟩,⟨⟨Z626,Z4153,Z626,Z626⟩,(R (R (R Z1499 u77 77) u95 95) u125 125),(R Z2381 u112 112),Z3587⟩,⟨Z940,Z1790,Z2697,Z3800⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3952 u112 112),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1156,Z2019,(R Z3013 u121 121)⟩,⟨⟨(R u65 Z452 65),Z4059,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1344,(R u123 Z2212 123),Z3327⟩,⟨(R (R (R u79 (R Z773 u77 77) 79) u95 95) u111 111),Z1525,Z2511,Z3633⟩,⟨(R u18 Z972 18),(R u98 Z1827 98),Z2753,Z3833⟩⟩,⟨⟨⟨Z275,Z3995,Z275,Z275⟩,(R u32 Z1197 32),(R Z2061 u112 112),(R Z3093 u59 59)⟩,⟨⟨Z528,Z4106,Z528,Z528⟩,(R u32 Z1399 32),Z2252,Z3428⟩,⟨(R u79 Z808 79),(R u32 (R Z1629 u31 31) 32),(R (R Z2615 u55 55) u59 59),Z3684⟩,⟨Z1023,Z1881,Z2788,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3907,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1070,(R u98 Z1942 98),Z2904⟩,⟨⟨(R u79 Z341 79),Z4022,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1247,(R u34 Z2137 34),Z3221⟩,⟨⟨Z588,(R Z4139 u112 112),Z588,Z588⟩,Z1452,Z2343,Z3539⟩,⟨(R u82 Z910 82),Z1754,Z2670,Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3933,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1119 82),Z1991,(R u57 Z2966 57)⟩,⟨⟨Z406,Z4043,Z406,Z406⟩,(R u18 Z1306 18),Z2181,(R u63 Z3270 63)⟩,⟨⟨Z690,Z4158,Z690,Z690⟩,(R u32 Z1503 32),Z2436,Z3594⟩,⟨Z950,(R Z1795 u97 97),(R (R Z2721 u55 55) u61 61),Z3806⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3957,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1176 u95 95),Z2026,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨(R Z484 u2 2),Z4064,(R Z484 u2 2),(R Z484 u2 2)⟩,(R (R Z1364 u31 31) u59 59),Z2224,Z3335⟩,⟨Z777,Z1535,(R u34 (R u18 Z2551 18) 34),Z3641⟩,⟨(R u18 Z985 18),(R u98 Z1837 98),Z2761,Z3841⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4002,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1205,(R u57 Z2074 57),(R u123 Z3100 123)⟩,⟨⟨(R u79 Z539 79),Z4110,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1404,Z2259,Z3441⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1663 1) 34),(R u123 Z2622 123),Z3704⟩,⟨Z1037,Z1894,Z2802,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3913,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1077 18),(R u98 Z1950 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z345,Z4027,Z345,Z345⟩,Z1262,(R u98 Z2152 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z597,Z4143,Z597,Z597⟩,(R (R Z1470 u31 31) u61 61),(R Z2354 u45 45),Z3546⟩,⟨Z917,Z1766,Z2679,Z3774⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3938,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1130,(R (R Z2008 u111 111) u119 119),(R u57 Z2972 57)⟩,⟨⟨(R u1 Z421 1),Z4048,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1323 82),(R Z2191 u59 59),(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R Z718 u77 77),Z4164,(R Z718 u77 77),(R Z718 u77 77)⟩,Z1508,Z2453,Z3614⟩,⟨Z962,(R u34 Z1801 34),Z2733,Z3813⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3982,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1181 u95 95) u119 119),Z2040,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z497,Z4088,Z497,Z497⟩,(R u123 Z1376 123),Z2231,Z3359⟩,⟨Z792,(R Z1547 u96 96),(R u98 (R u82 Z2577 82) 98),Z3649⟩,⟨(R u82 Z999 82),Z1850,Z2768,Z3849⟩⟩,⟨⟨⟨Z316,Z4006,Z316,Z316⟩,Z1215,Z2094,Z3111⟩,⟨⟨(R u79 Z544 79),Z4116,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u32 Z1412 32),(R Z2271 u112 112),Z3491⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1719 34),(R u123 Z2634 123),Z3719⟩,⟨Z1044,(R u34 Z1906 34),Z2871,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3918,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1089 18),Z1971,(R u57 Z2921 57)⟩,⟨⟨Z376,Z4032,Z376,Z376⟩,(R Z1285 u121 121),(R u98 Z2161 98),(R Z3229 u128 128)⟩,⟨⟨Z615,Z4149,Z615,Z615⟩,(R (R Z1494 u77 77) u95 95),(R u109 Z2364 109),Z3575⟩,⟨Z934,Z1777,Z2691,Z3789⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3944,(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R Z1151 u31 31) u55 55),Z2013,Z3003⟩,⟨⟨(R u65 Z440 65),Z4054,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1332 82),(R Z2196 u59 59),Z3320⟩,⟨(R Z722 u77 77),(R u32 Z1513 32),Z2460,Z3618⟩,⟨Z967,(R u34 Z1813 34),(R (R Z2748 u119 119) u125 125),Z3826⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3986,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1190 32),Z2047,Z3086⟩,⟨⟨Z512,Z4099,Z512,Z512⟩,(R u123 Z1387 123),Z2240,Z3399⟩,⟨(R u32 Z796 32),(R u32 Z1620 32),Z2594,Z3670⟩,⟨(R u82 Z1009 82),Z1868,Z2781,Z3860⟩⟩,⟨⟨⟨Z329,Z4010,Z329,Z329⟩,(R Z1229 u96 96),Z2117,Z3195⟩,⟨⟨Z548,Z4120,Z548,Z548⟩,Z1428,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3498⟩,⟨(R u18 Z890 18),(R u98 Z1737 98),Z2647,Z3726⟩,⟨Z1052,(R u34 Z1916 34),(R Z2880 u55 55),Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3902,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1064,(R u98 Z1936 98),Z2897⟩,⟨⟨(R u79 Z335 79),Z4017,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u57 Z1239 57),(R u34 Z2128 34),(R Z3200 u61 61)⟩,⟨⟨(R u79 Z557 79),(R Z4135 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1443 u96 96),Z2329,Z3524⟩,⟨(R u82 Z906 82),Z1746,Z2656,Z3759⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3928,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1109 82),(R Z1984 u55 55),(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨Z399,Z4039,Z399,Z399⟩,(R u18 Z1297 18),Z2174,(R u63 Z3267 63)⟩,⟨⟨(R (R Z640 u15 15) u45 45),Z4154,(R (R Z640 u15 15) u45 45),(R (R Z640 u15 15) u45 45)⟩,Z1500,(R u63 Z2388 63),Z3589⟩,⟨Z941,Z1791,Z2699,Z3801⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3954,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1158,Z2020,(R Z3015 u121 121)⟩,⟨⟨(R Z455 u77 77),Z4060,(R Z455 u77 77),(R Z455 u77 77)⟩,Z1349,(R u123 Z2216 123),Z3328⟩,⟨(R (R (R u79 (R Z774 u77 77) 79) u95 95) u111 111),Z1532,(R (R Z2538 u97 97) u121 121),Z3635⟩,⟨(R u18 Z974 18),(R u98 Z1828 98),Z2755,Z3835⟩⟩,⟨⟨⟨Z288,Z3996,Z288,Z288⟩,(R u32 Z1199 32),(R Z2063 u112 112),(R Z3094 u59 59)⟩,⟨⟨Z532,Z4107,Z532,Z532⟩,(R u32 Z1400 32),Z2253,Z3430⟩,⟨Z814,(R u32 (R Z1630 u31 31) 32),(R (R Z2616 u55 55) u59 59),Z3686⟩,⟨Z1025,(R u109 Z1886 109),Z2793,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3909 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1072,(R u98 Z1943 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z342,Z4023,Z342,Z342⟩,(R u57 Z1248 57),(R u98 Z2145 98),Z3222⟩,⟨⟨Z590,(R Z4140 u112 112),Z590,Z590⟩,Z1455,Z2344,Z3540⟩,⟨(R u82 Z912 82),Z1763,Z2671,Z3764⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3934,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1120 82),Z1997,(R u57 Z2968 57)⟩,⟨⟨(R u1 Z414 1),Z4044,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1308 18),Z2183,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z710,Z4160,Z710,Z710⟩,(R u32 Z1504 32),Z2446,Z3596⟩,⟨Z953,(R Z1796 u97 97),(R (R Z2722 u55 55) u61 61),Z3808⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3959,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1177 u95 95) u119 119),Z2028,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z486,Z4079,Z486,Z486⟩,(R (R Z1366 u31 31) u59 59),Z2228,Z3339⟩,⟨(R u32 Z789 32),Z1536,(R u34 (R u18 Z2557 18) 34),Z3642⟩,⟨(R u18 Z986 18),(R u98 Z1839 98),Z2762,Z3843⟩⟩,⟨⟨⟨Z300,Z4003,Z300,Z300⟩,Z1211,(R u57 Z2080 57),(R u123 Z3101 123)⟩,⟨⟨Z541,Z4112,Z541,Z541⟩,(R u32 Z1406 32),Z2265,Z3445⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1666 1) 34),Z2624,Z3706⟩,⟨Z1038,(R u109 Z1898 109),Z2804,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3914,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1081 18),Z1955,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u79 Z346 79),Z4028,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1267,(R u98 Z2154 98),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z610,Z4144,Z610,Z610⟩,(R (R Z1471 u31 31) u61 61),(R u109 Z2361 109),Z3560⟩,⟨Z922,Z1768,Z2680,Z3784⟩⟩,⟨⟨⟨Z139,Z3939,Z139,Z139⟩,Z1132,(R (R Z2009 u111 111) u119 119),Z2977⟩,⟨⟨(R u1 Z424 1),Z4049,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1325 82),Z2192,Z3317⟩,⟨⟨(R Z719 u77 77),Z4167,(R Z719 u77 77),(R Z719 u77 77)⟩,Z1509,Z2456,Z3615⟩,⟨Z964,(R u34 Z1802 34),Z2736,Z3816⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3983,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1182,Z2041,(R u123 (R Z3068 u121 121) 123)⟩,⟨⟨(R Z509 u66 66),Z4091,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u123 Z1377 123),Z2233,Z3384⟩,⟨(R u32 Z793 32),(R Z1552 u96 96),(R u98 (R u82 Z2583 82) 98),Z3651⟩,⟨(R u82 Z1000 82),Z1852,Z2776,Z3854⟩⟩,⟨⟨⟨Z319,Z4007,Z319,Z319⟩,Z1218,(R u109 Z2097 109),(R Z3123 u128 128)⟩,⟨⟨(R u79 Z545 79),Z4117,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u32 Z1413 32),(R Z2272 u112 112),Z3493⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R Z1729 u2 2) 34),(R u123 Z2635 123),Z3721⟩,⟨Z1046,(R u34 Z1910 34),Z2872,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3921,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1094 18),(R Z1979 u55 55),(R u57 Z2922 57)⟩,⟨⟨Z378,Z4033,Z378,Z378⟩,(R Z1286 u121 121),Z2166,(R u63 Z3235 63)⟩,⟨⟨Z616,Z4150,Z616,Z616⟩,(R (R Z1495 u95 95) u125 125),(R u109 Z2365 109),Z3577⟩,⟨Z935,Z1778,Z2692,Z3793⟩⟩,⟨⟨⟨Z172,Z3945,Z172,Z172⟩,(R (R Z1153 u31 31) u55 55),Z2014,Z3004⟩,⟨⟨(R u65 Z441 65),(R Z4056 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1337,(R u123 Z2199 123),Z3321⟩,⟨(R u79 Z755 79),(R u32 Z1514 32),Z2461,Z3619⟩,⟨Z969,(R u34 Z1814 34),(R (R Z2750 u119 119) u125 125),Z3829⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3991,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u32 Z1191 32),Z2053,Z3087⟩,⟨⟨Z515,Z4101,Z515,Z515⟩,(R Z1388 u95 95),Z2241,Z3417⟩,⟨(R u32 Z797 32),(R u32 Z1623 32),Z2597,Z3671⟩,⟨(R u82 Z1011 82),(R Z1874 u45 45),Z2782,Z3861⟩⟩,⟨⟨⟨Z330,Z4013,Z330,Z330⟩,(R Z1230 u96 96),(R u34 Z2119 34),Z3196⟩,⟨⟨(R u79 Z550 79),Z4122,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1436,(R (R u109 (R Z2324 u77 77) 109) u111 111),Z3500⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1739 98),Z2652,Z3745⟩,⟨Z1053,(R u34 Z1917 34),(R Z2881 u55 55),Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3904,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1065,(R u98 Z1937 98),Z2898⟩,⟨⟨Z336,Z4018,Z336,Z336⟩,(R u57 Z1242 57),(R u34 Z2131 34),(R Z3201 u61 61)⟩,⟨⟨Z562,(R Z4136 u112 112),Z562,Z562⟩,(R Z1445 u96 96),Z2341,Z3536⟩,⟨(R u82 Z907 82),Z1751,Z2664,Z3760⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3929,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1113 82),Z1985,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z402,(R Z4041 u112 112),Z402,Z402⟩,(R u18 Z1299 18),Z2177,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z671,Z4156,Z671,Z671⟩,(R u32 Z1501 32),(R u63 Z2390 63),Z3591⟩,⟨Z948,(R Z1793 u97 97),Z2700,Z3803⟩⟩,⟨⟨⟨Z194,Z3955,Z194,Z194⟩,Z1161,Z2021,(R Z3016 u121 121)⟩,⟨⟨Z459,Z4061,Z459,Z459⟩,Z1355,(R Z2218 u111 111),Z3331⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1533,(R (R Z2539 u97 97) u121 121),Z3637⟩,⟨(R u18 Z981 18),(R u98 Z1829 98),Z2756,Z3837⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z3999 u112 112),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u32 Z1200 32),Z2064,(R Z3096 u59 59)⟩,⟨⟨(R Z533 u15 15),Z4108,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u32 Z1401 32),Z2257,Z3432⟩,⟨(R (R Z829 u96 96) u112 112),(R u32 (R Z1631 u31 31) 32),(R (R Z2619 u55 55) u59 59),Z3697⟩,⟨Z1027,(R u109 Z1892 109),Z2794,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3911,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1074,(R u98 Z1948 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u79 Z343 79),(R Z4025 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u57 Z1251 57),(R u98 Z2148 98),Z3223⟩,⟨⟨Z591,Z4141,Z591,Z591⟩,Z1464,Z2345,Z3542⟩,⟨(R u82 Z914 82),Z1764,Z2673,Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3935,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1121 82),(R (R Z2005 u111 111) u119 119),(R u57 Z2969 57)⟩,⟨⟨(R u1 Z417 1),Z4045,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1316 82),Z2185,(R u63 Z3272 63)⟩,⟨⟨Z713,Z4161,Z713,Z713⟩,Z1506,Z2448,Z3602⟩,⟨Z960,Z1799,(R (R Z2724 u55 55) u61 61),Z3809⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3960,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1179 u95 95) u119 119),Z2029,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z488,Z4081,Z488,Z488⟩,(R (R Z1367 u31 31) u59 59),Z2229,Z3341⟩,⟨Z790,Z1545,(R u34 (R u18 Z2560 18) 34),Z3644⟩,⟨(R u82 Z997 82),(R u98 Z1840 98),Z2763,Z3847⟩⟩,⟨⟨⟨Z307,Z4004,Z307,Z307⟩,Z1212,(R Z2086 u45 45),(R u123 Z3105 123)⟩,⟨⟨Z542,Z4113,Z542,Z542⟩,(R u32 Z1407 32),Z2269,Z3488⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1668 1) 34),(R u123 Z2629 123),Z3716⟩,⟨Z1039,(R Z1901 u97 97),Z2805,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3916,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1083 18),Z1958,(R Z2911 u128 128)⟩,⟨⟨Z349,Z4029,Z349,Z349⟩,Z1273,(R u98 Z2157 98),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z612,Z4145,Z612,Z612⟩,(R (R Z1473 u31 31) u61 61),(R u109 Z2362 109),Z3572⟩,⟨Z924,Z1769,Z2683,Z3786⟩⟩,⟨⟨⟨Z141,Z3942,Z141,Z141⟩,Z1135,(R (R Z2010 u111 111) u119 119),Z2978⟩,⟨⟨(R u1 Z426 1),Z4051,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1329 82),(R Z2193 u59 59),Z3318⟩,⟨(R Z720 u77 77),Z1510,Z2458,Z3616⟩,⟨Z965,(R u34 Z1810 34),Z2745,Z3817⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3984,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1184 32),Z2043,Z3071⟩,⟨⟨(R Z510 u66 66),Z4093,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1381,Z2235,Z3388⟩,⟨(R u32 Z794 32),(R u32 Z1617 32),(R u98 (R u82 Z2586 82) 98),Z3661⟩,⟨(R u82 Z1007 82),Z1855,Z2778,Z3858⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4008,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1224,(R u109 Z2103 109),Z3177⟩,⟨⟨Z546,Z4118,Z546,Z546⟩,Z1418,(R Z2274 u112 112),Z3495⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1735 98),(R u123 Z2640 123),Z3722⟩,⟨Z1048,(R u34 Z1911 34),Z2875,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3922,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1103 82),(R Z1981 u55 55),(R u57 Z2932 57)⟩,⟨⟨Z384,Z4034,Z384,Z384⟩,Z1288,Z2170,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z617,Z4151,Z617,Z617⟩,(R (R (R Z1496 u77 77) u95 95) u125 125),Z2374,Z3579⟩,⟨Z936,Z1779,Z2693,Z3794⟩⟩,⟨⟨⟨Z187,Z3949,Z187,Z187⟩,(R (R Z1154 u31 31) u55 55),Z2016,Z3010⟩,⟨⟨(R u65 Z446 65),Z4057,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1341,(R u123 Z2210 123),Z3324⟩,⟨(R (R u79 (R Z771 u77 77) 79) u95 95),(R u32 Z1515 32),Z2488,Z3620⟩,⟨Z970,(R u34 Z1815 34),(R Z2751 u125 125),Z3830⟩⟩,⟨⟨⟨(R Z244 u77 77),Z3993,(R Z244 u77 77),(R Z244 u77 77)⟩,Z1192,Z2056,Z3091⟩,⟨⟨Z520,Z4103,Z520,Z520⟩,Z1394,Z2242,Z3422⟩,⟨(R u79 Z804 79),(R u32 (R Z1627 u31 31) 32),Z2598,Z3680⟩,⟨(R u82 Z1012 82),(R Z1877 u45 45),Z2783,Z3866⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4014,(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1234 u96 96),(R u34 Z2122 34),Z3197⟩,⟨⟨(R u79 Z551 79),Z4123,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1440,(R (R (R u109 (R Z2325 u77 77) 109) u111 111) u125 125),Z3517⟩,⟨(R u82 Z901 82),(R u98 Z1740 98),Z2653,Z3749⟩,⟨Z1057,(R u34 Z1922 34),(R Z2883 u55 55),Z3899⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
