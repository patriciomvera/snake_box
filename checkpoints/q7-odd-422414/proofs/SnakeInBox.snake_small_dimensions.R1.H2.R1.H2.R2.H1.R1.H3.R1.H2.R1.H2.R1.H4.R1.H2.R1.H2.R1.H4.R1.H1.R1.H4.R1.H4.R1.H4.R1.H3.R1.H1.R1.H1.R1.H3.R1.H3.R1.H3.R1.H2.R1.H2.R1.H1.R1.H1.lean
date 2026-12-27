import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2082594 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16912449603) (lf 90119) (lf 90119)) (lf 97318524510375) (lf 16309182611) (lf 3522847)) (node (lf 1225023082331250700) (lf 93091568025198314593337364) (lf 139103053717661) (lf 3424599)) (node (lf 10404224881745549475850) (lf 33539064438813) (lf 68727060930605) (lf 9664503824)) (node (lf 6715398561535624495238) (lf 7047028807) (lf 1693419988130267192) (lf 16912769148))) (node (node (node (lf 4764803079) (lf 16912449632) (lf 4764803079) (lf 4764803079)) (lf 62125695688721) (lf 14832803989) (lf 3506479)) (node (lf 10403094675) (lf 1515577) (lf 1876195) (lf 3309923)) (node (lf 14832607389) (lf 139100905906333) (lf 62129454063665) (lf 10201333784)) (node (lf 12416589993) (lf 13758980235) (lf 207816020082746) (lf 105565330604086))) (node (node (node (lf 110511187435657) (lf 138554572243056) (lf 110511187435657) (lf 110511187435657)) (lf 106114751766673) (lf 53332287332377) (lf 3359035)) (node (lf 1677910023) (lf 101717107875993) (lf 1908841) (lf 3506545)) (node (lf 319523) (lf 581699) (lf 7852679251) (lf 10469769244)) (node (lf 11611234443) (lf 15906611405) (lf 139104597409980) (lf 12483035194))) (node (node (lf 13624369291) (lf 92487031319405306755432466) (lf 1728715) (lf 3342661)) (node (lf 10268893333) (lf 3959840795) (lf 9150666052579048063176) (lf 3309947)) (node (lf 1368103) (lf 1876173) (lf 68727597867093) (lf 1335363)) (node (lf 11879686315) (lf 7583965201) (lf 3383707) (lf 133053792796736)))) (node (node (node (node (lf 1204359) (lf 1876054) (lf 1204359) (lf 1204359)) (lf 96768768688294) (lf 6241820755) (lf 3309861)) (node (lf 14026940559) (lf 1396146674501828646) (lf 1585320401323098192) (lf 3211609)) (node (lf 10537361547) (lf 68723839311917) (lf 16175177933) (lf 133050571571216)) (node (lf 1384489) (lf 7047028745) (lf 136905641238745) (lf 11677491246))) (node (node (node (lf 10134560903) (lf 16241279077) (lf 10134560903) (lf 10134560903)) (lf 62126769446953) (lf 48934106488855) (lf 3277107)) (node (lf 12013723795) (lf 35737953558553) (lf 1892455) (lf 3457383)) (node (lf 19193348118) (lf 1581121) (lf 1657386792527724592) (lf 133051108442136)) (node (lf 15637749897) (lf 6241787981) (lf 8389566525) (lf 12214599734))) (node (node (lf 1812045835) (lf 132504104607913) (lf 103972048106303450790821912) (lf 3375425)) (node (lf 3691175955) (lf 136902151184553) (lf 108807456308923179341512744) (lf 3309941)) (node (lf 1368227) (lf 1630403) (lf 13651113095330339110962) (lf 131951865233436)) (node (lf 12550758539) (lf 183623811153990) (lf 1139544861982818492) (lf 131953878499386))) (node (node (lf 112710479126669) (lf 133603213598867) (lf 1810525) (lf 3244363)) (node (lf 12416393365) (lf 103916399648923) (lf 9150666052578913616040) (lf 3416479)) (node (lf 88859811084653856798556166) (lf 5839069255) (lf 139104933028083) (lf 786467)) (node (lf 12685025453) (lf 62128917192721) (lf 3457297) (lf 1597526)))) (node (node (node (node (lf 1335435) (lf 16643981398) (lf 1335435) (lf 1335435)) (lf 1450033) (lf 7852499029) (lf 3309863)) (node (lf 7674638247921714299016) (lf 101717107957927) (lf 1859683) (lf 3408225)) (node (lf 837755303000948874) (lf 106115557187741) (lf 15906480301) (lf 10939990040)) (node (lf 7046832169) (lf 13490512009) (lf 136905574121688) (lf 11677769774))) (node (node (node (lf 13355835527) (lf 16912449637) (lf 13355835527) (lf 13355835527)) (lf 97318524526737) (lf 1540278906820018198) (lf 3359031)) (node (lf 14161436819) (lf 35737953542169) (lf 1612345848116068390) (lf 3309929)) (node (lf 10537345169) (lf 175926223011888) (lf 132506789224625) (lf 10940022812)) (node (lf 32438747488267) (lf 6241755149) (lf 68727329366109) (lf 131953610063926))) (node (node (lf 5033517067) (lf 8855234388183685070992) (lf 119311240331416) (lf 3506497)) (node (lf 5838921751) (lf 1116998273120780456) (lf 132506789404873) (lf 3424633)) (node (lf 434217) (lf 11953940565911115726914) (lf 133605898215603) (lf 11677319203)) (node (lf 4094009387) (lf 1712209) (lf 3285391) (lf 12885450816))) (node (node (lf 96216999387271) (lf 1089973376418857106) (lf 53332555702301) (lf 3457359)) (node (lf 14564139161) (lf 103366643826842) (lf 15235375275) (lf 10939924496)) (node (lf 127005338443943) (lf 6912794631) (lf 1135043461982863588) (lf 15436374118)) (node (lf 15906349229) (lf 114912656949392) (lf 3522841) (lf 1876163)))) (node (node (node (node (lf 873787397950750854) (lf 15435874400) (lf 873787397950750854) (lf 873787397950750854)) (lf 35737416622121) (lf 16443416787) (lf 3359023)) (node (lf 3422740499) (lf 101167352135846) (lf 827491) (lf 3514795)) (node (lf 10478164998020038606860) (lf 139100906021021) (lf 139104127393965) (lf 105563317338136)) (node (lf 11879653543) (lf 8560262142083443769480) (lf 136904768684216) (lf 133052584837166))) (node (node (node (lf 7305658333200028598407) (lf 136354877866086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030849705) (lf 66526963769431) (lf 3506487)) (node (lf 116558434312338) (lf 94300641405253634983526424) (lf 127558852821158) (lf 3285391)) (node (lf 10470228112) (lf 12953559217) (lf 132506722107568) (lf 105563585773596)) (node (lf 96218878664843) (lf 13758980237) (lf 139104664527037) (lf 105565599039546))) (node (node (lf 10403045515) (lf 1466419) (lf 1810635) (lf 3195205)) (node (lf 100065692762246) (lf 4094124083) (lf 136905372803273) (lf 3539321)) (node (lf 1417385) (lf 1679561) (lf 1099011914909499570) (lf 12482723875)) (node (lf 3288702989) (lf 6510223433) (lf 3449251) (lf 12885729344))) (node (node (lf 95667176464518) (lf 3825639445) (lf 14832803997) (lf 3277139)) (node (lf 1946378251) (lf 35738222026805) (lf 129757540335786) (lf 105562780467216)) (node (lf 100617059360903) (lf 126457193447558) (lf 2039929) (lf 16241680498)) (node (lf 1360113478899417126) (lf 63227757764691) (lf 3408159) (lf 16241279043))))) (node (node (node (node (node (lf 286739) (lf 16913031292) (lf 286739) (lf 286739)) (lf 97318524477583) (lf 1089987672217763986) (lf 3178789)) (node (lf 1225023082331250696) (lf 1499191) (lf 139103053652125) (lf 3473751)) (node (lf 102814874558611) (lf 35738221977629) (lf 13429734148748914294828) (lf 15369109520)) (node (lf 8486322024707362447522) (lf 5436416009) (lf 1693419988130136120) (lf 100067235512366))) (node (node (node (lf 2617434119) (lf 15436914790) (lf 2617434119) (lf 2617434119)) (lf 35737416605713) (lf 16443416725) (lf 3522863)) (node (lf 12013707411) (lf 35737953558581) (lf 1908965) (lf 3342691)) (node (lf 8117414155484147122316) (lf 864795044787617948) (lf 1657386792527921232) (lf 15369175064)) (node (lf 11879653513) (lf 1663115) (lf 2072701) (lf 12214362166))) (node (node (node (lf 110512261177481) (lf 136355683172466) (lf 110512261177481) (lf 110512261177481)) (lf 132504104607917) (lf 66526963769417) (lf 3391803)) (node (lf 3691192343) (lf 136901614297257) (lf 66528037642343) (lf 3539313)) (node (lf 352291) (lf 614467) (lf 7852679219) (lf 10469810204)) (node (lf 102816082649227) (lf 15906480269) (lf 139104597278908) (lf 12483076154))) (node (node (lf 13624500363) (lf 102816619585683) (lf 1728667) (lf 3162439)) (node (lf 10268893321) (lf 3959775259) (lf 9150666052579048063144) (lf 3342715)) (node (lf 30239724216359) (lf 1876181) (lf 68727597867061) (lf 1597603)) (node (lf 12684992683) (lf 62128917192781) (lf 3178761) (lf 136352327729216)))) (node (node (node (node (lf 1335431) (lf 15435874390) (lf 1335431) (lf 1335431)) (lf 96768768688270) (lf 7852433491) (lf 3326245)) (node (lf 11879456909) (lf 1396146674501828630) (lf 193520556802136) (lf 3244381)) (node (lf 12550643867) (lf 68723839311901) (lf 16175177901) (lf 136349106503696)) (node (lf 3825541159) (lf 14027399367) (lf 136905641238713) (lf 13087653934))) (node (node (node (lf 13355786375) (lf 16242221170) (lf 13355786375) (lf 13355786375)) (lf 62126769446929) (lf 1540279456911474758) (lf 3309875)) (node (lf 14161207443) (lf 66524816023607) (lf 57731273252903) (lf 3506535)) (node (lf 2342938) (lf 35738222010417) (lf 1657386792259289136) (lf 136349643374616)) (node (lf 8560118009301034123400) (lf 7315529805) (lf 8389501021) (lf 12214640694))) (node (node (lf 2885787659) (lf 132503030800529) (lf 103972048137830297449857048) (lf 3408193)) (node (lf 5838659603) (lf 136902151184537) (lf 108807751456828358694338600) (lf 3342709)) (node (lf 1400995) (lf 1663171) (lf 134706483716307) (lf 133051376877596)) (node (lf 6862972516324592599178) (lf 22415016010) (lf 3162371) (lf 133053390143546))) (node (node (lf 918828891648401546) (lf 837769598262853778) (lf 68725987057749) (lf 3342667)) (node (lf 14563877013) (lf 103916399583387) (lf 15906660555) (lf 3383707)) (node (lf 88859811120682653817520134) (lf 6912811079) (lf 136905641320661) (lf 1335392)) (node (lf 11879686285) (lf 132505178579089) (lf 3490065) (lf 786499)))) (node (node (node (node (lf 1597579) (lf 16912449622) (lf 1597579) (lf 1597579)) (lf 35737416622125) (lf 6241820693) (lf 3326247)) (node (lf 1812111379) (lf 101717107957911) (lf 13060808269526108487714) (lf 3440993)) (node (lf 1286173) (lf 139101174472891) (lf 139104396091597) (lf 95667712540696)) (node (lf 3825541129) (lf 14564335817) (lf 136905574121656) (lf 15369355310))) (node (node (node (lf 11208417415) (lf 16913309820) (lf 11208417415) (lf 11208417415)) (lf 132503030849709) (lf 1777753) (lf 3408183)) (node (lf 29139004497941) (lf 66524816023605) (lf 1612345298024710182) (lf 3342697)) (node (lf 12953297049) (lf 175926222979120) (lf 132506990739664) (lf 95667980976156)) (node (lf 10994466657705893576714) (lf 14027432139) (lf 68727329235005) (lf 133053121708086))) (node (node (lf 9597722763) (lf 8855301943827497320592) (lf 136354006204568) (lf 3522881)) (node (lf 100615582834835) (lf 1116994424628641944) (lf 132506789404841) (lf 3449251)) (node (lf 10773348927599370633250) (lf 1646787) (lf 134156727894226) (lf 11678277678)) (node (lf 3020251149) (lf 6510223437) (lf 3293443) (lf 13087801408))) (node (node (lf 783705509597364358) (lf 3825639475) (lf 68725987057693) (lf 3490127)) (node (lf 7969822186296669536392) (lf 103366643761306) (lf 15839543498) (lf 95667175669776)) (node (lf 100616656707719) (lf 98531217821732469624815622) (lf 1117027414004498644) (lf 16107044899)) (node (lf 15906218125) (lf 131955422757008) (lf 3244315) (lf 15436636262)))) (node (node (node (node (lf 1105927) (lf 16107044960) (lf 1105927) (lf 1105927)) (lf 62125695688745) (lf 14832836821) (lf 3408175)) (node (lf 5570224147) (lf 101167352135830) (lf 860261) (lf 3539297)) (node (lf 12684861595) (lf 106115557073053) (lf 9298240007367613317292) (lf 10201096216)) (node (lf 12416524455) (lf 1663051) (lf 1024115) (lf 136351119769646))) (node (node (node (lf 9740205152083657170950) (lf 138553901154406) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 106114751783057) (lf 53332287348761) (lf 3522871)) (node (lf 116558702747794) (lf 106115288719529) (lf 1044962122311188646) (lf 3375473)) (node (lf 12886179992) (lf 12953526449) (lf 1085497268139327664) (lf 10469531676)) (node (lf 11745468587) (lf 14832771277) (lf 139104664395965) (lf 12482797626))) (node (node (lf 11476787339) (lf 32439284441139) (lf 1810587) (lf 3227973)) (node (lf 1253401) (lf 4094124075) (lf 136905372803241) (lf 3187075)) (node (lf 1876137) (lf 1745097) (lf 133605831098546) (lf 12483584058)) (node (lf 7315267629) (lf 5436416017) (lf 3482023) (lf 15369502784))) (node (node (lf 95667109314694) (lf 7852204085) (lf 16980353229) (lf 3293523)) (node (lf 3959660571) (lf 35738222026797) (lf 15168258218) (lf 13087408144)) (node (lf 127005875364007) (lf 1646665) (lf 66528306077753) (lf 16643981347)) (node (lf 166029477404714) (lf 12470512451469814947906) (lf 3440927) (lf 16241942642))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 786518) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218744414351) (lf 1744981) (lf 3195173)) (node (lf 9731956873) (lf 31339772796951) (lf 1135028616360984732) (lf 3490135)) (node (lf 10537361555) (lf 68723839311925) (lf 13429788191944442740780) (lf 126453501706256)) (node (lf 8486285992611741450374) (lf 7047159881) (lf 13872496542763149099064) (lf 102266258800686))) (node (node (node (lf 4764917767) (lf 16107044965) (lf 4764917767) (lf 4764917767)) (lf 62126769446957) (lf 9003002018649834406036) (lf 3211569)) (node (lf 14161191059) (lf 66524279136309) (lf 1941733) (lf 3359079)) (node (lf 19193348118) (lf 1135011022429847708) (lf 1657386792527921200) (lf 126454038577176)) (node (lf 15637815465) (lf 1679437) (lf 8389566573) (lf 13087719478))) (node (node (node (lf 756688309946753158) (lf 138554706460786) (lf 756688309946753158) (lf 756688309946753158)) (lf 132503030833297) (lf 53332287234073) (lf 3277117)) (node (lf 5838675991) (lf 136901614297241) (lf 62129454243881) (lf 3359091)) (node (lf 417827) (lf 680003) (lf 64329148424243) (lf 15369207836)) (node (lf 12550791339) (lf 8707854109071898132620) (lf 139104060407996) (lf 15369453626))) (node (node (lf 7453250302387237781643) (lf 133603213631667) (lf 1663131) (lf 3211591)) (node (lf 12416393367) (lf 11584825526706189451290) (lf 8855486620552901755048) (lf 3375485)) (node (lf 56628540203047) (lf 1026937276964864194) (lf 112434528969722038816768052) (lf 704547)) (node (lf 11611234445) (lf 53331750395921) (lf 3211529) (lf 138551351017536)))) (node (node (node (node (lf 1597575) (lf 16107044950) (lf 1597575) (lf 1597575)) (lf 96768768655502) (lf 6241853525) (lf 3162407)) (node (lf 14026940557) (lf 1396146674501730326) (lf 193520556802128) (lf 3318163)) (node (lf 12550627475) (lf 95509714816837451367415836) (lf 16980484301) (lf 138548129792016)) (node (lf 7046766631) (lf 14564270279) (lf 136905641107641) (lf 11677646894))) (node (node (node (lf 10134610055) (lf 16643981413) (lf 10134610055) (lf 10134610055)) (lf 91882494582086001678942224) (lf 1540279456911474710) (lf 3326259)) (node (lf 12013756563) (lf 66524279136297) (lf 1612345848116297798) (lf 3539303)) (node (lf 2342934) (lf 1441187618913452080) (lf 132507057856721) (lf 138548666662936)) (node (lf 1400875) (lf 5436448781) (lf 8389500989) (lf 15369420854))) (node (node (lf 2885902347) (lf 132504104607889) (lf 136903762026649) (lf 3440961)) (node (lf 3691175943) (lf 136901614182553) (lf 108807751488355205353373736) (lf 3252619)) (node (lf 1466531) (lf 1728707) (lf 134706483716275) (lf 136349911810076)) (node (lf 1417261) (lf 22415016006) (lf 3187075) (lf 136351925076026))) (node (node (lf 918828892453707914) (lf 1089973376620322978) (lf 53332555767837) (lf 3359055)) (node (lf 12416393353) (lf 102816351084699) (lf 15906660523) (lf 83572547584016)) (node (lf 100617059377319) (lf 6912925767) (lf 139104664576213) (lf 1876003)) (node (lf 15906250925) (lf 132505178546321) (lf 3391763) (lf 1597536)))) (node (node (node (node (lf 1335443) (lf 827488) (lf 1335443) (lf 1335443)) (lf 26941189365777) (lf 7852433429) (lf 3162411)) (node (lf 3422724115) (lf 101717107859607) (lf 16309346531) (lf 3473761)) (node (lf 51131384569883) (lf 103916399599773) (lf 139104396091565) (lf 100065759117336)) (node (lf 7046897705) (lf 15638077641) (lf 136905573990584) (lf 126455514972206))) (node (node (node (lf 13355901063) (lf 131956831289446) (lf 13355901063) (lf 13355901063)) (lf 106114751783081) (lf 53332287348821) (lf 3424567)) (node (lf 86321931657363) (lf 66524816023593) (lf 128108608643239) (lf 3244397)) (node (lf 12953297041) (lf 106115557171377) (lf 132506990739632) (lf 100066027552796)) (node (lf 10994520700901422022666) (lf 14832738507) (lf 14020088509751603462204) (lf 136351656640566))) (node (node (lf 11476770955) (lf 8855301943827497287824) (lf 136354006106264) (lf 3547567)) (node (lf 100615582834823) (lf 1116998273120665752) (lf 136904835915977) (lf 3473785)) (node (lf 1384611) (lf 1679555) (lf 134156727894194) (lf 12214255651)) (node (lf 7315234859) (lf 7583965261) (lf 3326211) (lf 12885606464))) (node (node (lf 79174434898054) (lf 7852171315) (lf 12839492372788570325020) (lf 3539279)) (node (lf 1269787) (lf 102816283967642) (lf 15839543466) (lf 100065222246416)) (node (lf 127005875314855) (lf 127007083520135) (lf 1135041812513980628) (lf 16107462768)) (node (lf 8707709976289488486540) (lf 131955422724240) (lf 3391773) (lf 16107044931)))) (node (node (node (node (lf 1543577607) (lf 16241279072) (lf 1543577607) (lf 1543577607)) (lf 35737416622097) (lf 16443449557) (lf 3440943)) (node (lf 5570453523) (lf 101167352037526) (lf 893029) (lf 3162467)) (node (lf 14832345243) (lf 139101174472877) (lf 1974385) (lf 13087473688)) (node (lf 11342766217) (lf 1486229663507824650) (lf 1024059) (lf 138550143057966))) (node (node (node (lf 84122371432583) (lf 133057014022256) (lf 84122371432583) (lf 84122371432583)) (lf 132504104607919) (lf 66526426882073) (lf 3211577)) (node (lf 1237015) (lf 106115288719513) (lf 127558852591782) (lf 3457393)) (node (lf 12886179984) (lf 106115490054320) (lf 1990771) (lf 13087506460)) (node (lf 102815948431499) (lf 15906513101) (lf 139104127525053) (lf 13087752250))) (node (node (lf 13624270987) (lf 32439284424723) (lf 14832787659) (lf 3260741)) (node (lf 10330573028832560988180) (lf 4094124059) (lf 132506789159081) (lf 3219847)) (node (lf 1876141) (lf 1876169) (lf 2007157) (lf 12885426211)) (node (lf 4094009357) (lf 7584096337) (lf 3514795) (lf 126456722931776))) (node (node (lf 1187857) (lf 7852236853) (lf 14832738461) (lf 3342675)) (node (lf 3959644179) (lf 35738222026781) (lf 1941613) (lf 9664380944)) (node (lf 127005338427527) (lf 5436416071) (lf 66527500640313) (lf 16644333688)) (node (lf 166029477404710) (lf 12470512450370236071954) (lf 3473695) (lf 16643981379))))) (node (node (node (node (node (lf 1138823) (lf 827478) (lf 1138823) (lf 1138823)) (lf 792729753094504590) (lf 5973385299) (lf 3260709)) (node (lf 11879456911) (lf 31339772698647) (lf 53332555800657) (lf 3539287)) (node (lf 102814874558603) (lf 35738221912093) (lf 16980517101) (lf 131951059927056)) (node (lf 8486322021408760414342) (lf 5973286921) (lf 1693419987324829752) (lf 105564793733166))) (node (node (node (lf 4765048839) (lf 16108003440) (lf 4765048839) (lf 4765048839)) (lf 35737416572945) (lf 48934106587159) (lf 3162419)) (node (lf 10403111059) (lf 35737953558569) (lf 2007269) (lf 3424615)) (node (lf 19193348118) (lf 1135012671898615964) (lf 13577312604388730732592) (lf 131951596797976)) (node (lf 15637881001) (lf 6241755211) (lf 8389566557) (lf 12214517814))) (node (node (node (lf 1138699) (lf 138555109113976) (lf 1138699) (lf 1138699)) (lf 106114751733905) (lf 66526963769369) (lf 3350935)) (node (lf 47832447000599) (lf 106115288604825) (lf 66528037642313) (lf 3277173)) (node (lf 811043) (lf 811075) (lf 7718199347) (lf 126454307012636)) (node (lf 11745452171) (lf 5436432455) (lf 1139544861982818492) (lf 126456320278586))) (node (node (lf 95118293082253) (lf 133602945163411) (lf 120960373571738) (lf 3162443)) (node (lf 14563877015) (lf 103916399648939) (lf 9150634525732254580904) (lf 3391869)) (node (lf 88858040197222780681601030) (lf 1630279) (lf 112434676543674628493180980) (lf 1335382)) (node (lf 15906218155) (lf 62128917192777) (lf 3326217) (lf 704579)))) (node (node (node (node (lf 1204363) (lf 16241279062) (lf 1204363) (lf 1204363)) (lf 96218677297294) (lf 5973385237) (lf 3211559)) (node (lf 14026940553) (lf 1396146124410372118) (lf 193520556769360) (lf 3375457)) (node (lf 12550627467) (lf 106115557187757) (lf 16980484269) (lf 85772107743256)) (node (lf 3825606697) (lf 15638012103) (lf 136904835801273) (lf 11677728814))) (node (node (node (lf 11208351879) (lf 16644874360) (lf 11208351879) (lf 11208351879)) (lf 106114751783085) (lf 1540279456911376406) (lf 3375413)) (node (lf 14161240211) (lf 66524279136281) (lf 1612345848116297766) (lf 3211625)) (node (lf 19193348118) (lf 175926223011896) (lf 132507057856689) (lf 10469269532)) (node (lf 32438747504683) (lf 7315628109) (lf 8389369917) (lf 126456051843126))) (node (node (lf 5033385995) (lf 7084346957107568115856) (lf 136903761928345) (lf 3473729)) (node (lf 5838659591) (lf 864792845495894168) (lf 136905372803303) (lf 3375481)) (node (lf 1859747) (lf 1859779) (lf 134706483585203) (lf 138548935098396)) (node (lf 3288703019) (lf 22414966854) (lf 3227907) (lf 138550948364346))) (node (node (lf 96216999387275) (lf 1089971177395601554) (lf 68725987057741) (lf 3440975)) (node (lf 14563877001) (lf 103366643826858) (lf 15906463915) (lf 85771570872336)) (node (lf 96218610196615) (lf 5839052807) (lf 139104933028053) (lf 1876131)) (node (lf 12684992653) (lf 131955422757064) (lf 3424537) (lf 1876035)))) (node (node (node (node (lf 1597587) (lf 1876064) (lf 1597587) (lf 1597587)) (lf 62125695688749) (lf 14564368595) (lf 3309867)) (node (lf 1812127763) (lf 100617327796375) (lf 8929260084949279064226) (lf 3490145)) (node (lf 10478164998020038606868) (lf 139100906021037) (lf 132507057627309) (lf 102264782405656)) (node (lf 7046766601) (lf 15638143177) (lf 1121530463204868280) (lf 131953073193006))) (node (node (node (lf 13356032135) (lf 133056342933606) (lf 13356032135) (lf 13356032135)) (lf 97318524493969) (lf 53332287348809) (lf 3473719)) (node (lf 117108525703317) (lf 66524816023577) (lf 127558852821190) (lf 3309933)) (node (lf 12953264273) (lf 12953559225) (lf 132506990543024) (lf 102265050841116)) (node (lf 102816082665643) (lf 15906480331) (lf 139104664527069) (lf 138550679928886))) (node (node (lf 13624254603) (lf 8855301943827363070096) (lf 1810643) (lf 3178821)) (node (lf 83573018345606) (lf 1531963) (lf 136904835915945) (lf 3506553)) (node (lf 1417379) (lf 1745091) (lf 134156727763122) (lf 12215148598)) (node (lf 4094042157) (lf 5436448785) (lf 3350935) (lf 12885688384))) (node (node (lf 95667176464522) (lf 4094107701) (lf 16980353237) (lf 3162451)) (node (lf 1946378259) (lf 1548349) (lf 15839346858) (lf 102264245534736)) (node (lf 127004935774343) (lf 109964519030918) (lf 1135043461982748884) (lf 16241279011)) (node (lf 1433647) (lf 1728595) (lf 3359007) (lf 16107724912)))) (node (node (node (node (lf 2617319431) (lf 16643981408) (lf 2617319431) (lf 2617319431)) (lf 62126769446959) (lf 16443482325) (lf 3457327)) (node (lf 82814444134824463330082835) (lf 100617260679318) (lf 958565) (lf 3260771)) (node (lf 103914386186381) (lf 139101174472861) (lf 62129722499121) (lf 10201251864)) (node (lf 15637749927) (lf 1679563) (lf 942139) (lf 102266795671606))) (node (node (node (lf 92919001391241) (lf 136355548954736) (lf 92919001391241) (lf 92919001391241)) (lf 132503030849681) (lf 66526963769429) (lf 3277113)) (node (lf 1677910035) (lf 136902151184567) (lf 127008761233574) (lf 3482023)) (node (lf 12886147216) (lf 1597507) (lf 7852679267) (lf 10469687324)) (node (lf 12550774955) (lf 14027432077) (lf 139104597410012) (lf 12482953274))) (node (node (lf 11476885643) (lf 63225878470707) (lf 14832787611) (lf 3293509)) (node (lf 10330573028832560988168) (lf 3959840811) (lf 136904835670185) (lf 3277179)) (node (lf 125355869667490) (lf 1745101) (lf 68727597867123) (lf 12886237248)) (node (lf 7315365933) (lf 6510223377) (lf 3547567) (lf 131954281152576))) (node (node (lf 1225023080250834952) (lf 7852171285) (lf 16980353181) (lf 3359063)) (node (lf 3959644171) (lf 68723839311931) (lf 68727060930637) (lf 9664462864)) (node (lf 127005875298439) (lf 5973286983) (lf 1693419988130267224) (lf 16912449571)) (node (lf 166029410254886) (lf 16309199059) (lf 3490079) (lf 16644595832))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x212637f82210f1d 0x1e1a425c49d0a09 0x1be2426c2210456 0x213642686f3043e) (w 0xd92427c3dd0791 0x1bac35248518726 0x215637585f690a7 0x216609488578c92)) (q (w 0x1a9c42dc6d30c39 0x2064261881e90bb 0x2186375864890bf 0x20fc40d84470e4d) (w 0x219602d807290c7 0x1b52433c0a705e1 0x21a635485810bb6 0x1942435c5df0ca5))) (q (q (w 0x21b62ff83330bba 0x1b42437c0f505e1 0x21ce32688718da6 0x21de19988758b02) (w 0x18042c185df0db1 0x21ee24a84b690f3 0x1a4a43ec6eb0c31 0x2206368887f8da6)) (q (w 0x22162c18883891e 0x1a3a443c4c30afd 0x222e096888990aa 0x1bac367488d891e) (w 0x2246375868e911f 0x1b3a449c889091d 0x130c44384ad10a6 0x19063758640912b)))) (q (q (q (w 0x54c32f868d0c11 0x176c354489786a2 0xa7c0cd829a9133 0x227644981289137) (w 0x18c2430c8610c31 0xd3c279489f911e 0x13a2451c34b1143 0x1bac35d48a5833e)) (q (w 0x22a64408582914f 0x1784455c68f091d 0x22be2ef8600915b 0x1b3435a48b18256) (w 0x14161a885050cb6 0x83a2f5c6990bd5 0x5940fc46b5838a 0x22d60d682f29167))) (q (q (w 0x186409581fb01ea 0xa6a30cc5e10bee 0x5e414e48b784ca 0x152c27948b981aa) (w 0x22f643e86ba9177 0xbba45fc0f505e5 0x87c19948c184ca 0x187c35f85fc9187)) (q (w 0xa6a463c129118b 0xfa424748c981a6 0x20d40ba87b09197 0x123c2be852a919b) (w 0x192434786bb0666 0x53413480188afb 0x189e36d8626919f 0x1a92468c2ab0511))))) (q (q (q (q (w 0x13da469c523114e 0x4aa46ac20b00ba 0x23660ff88d7918a 0x21ba46dc2db05ba) (w 0x30c096486f85ee 0x78c0f385c091bb 0x2386283853291bf 0x238e2ed861f03f9)) (q (w 0x12e2472c12d0bfa 0x15a42ab48e782f6 0x23ae28384f291d3 0xcc4476c8570259) (w 0x1f9418887ce91df 0xc7c18c87b891e3 0x13642c848f191e2 0x1fa43b3801891e7))) (q (q (w 0x23de34c869691eb 0x23ee24688f98ca2 0x1afc33848fd8662 0x19ce34c867291ff) (w 0x176431a49018c42 0x2416444848c9207 0x42400c4907824e 0x1ba43214109820a)) (q (w 0x1ef43ad81088c87 0x200c00c41098216 0x1d7c00c49098f02 0x1fb400c475f8fa6) (w 0x1d6c00c476b8ed6 0xb1c0af475b8f7a 0x24360bd82089217 0x187a487c8f90661)))) (q (q (q (w 0x238c32749118bb6 0x244e150828c91c7 0x245600980170221 0x18c23b7c76f0031) (w 0x21cc2c149178dd6 0x246e43583309233 0x196248ec9170c91 0x247e1a886890dba)) (q (w 0xa34490c5dd0c71 0x129c2df49238bfe 0x1b4c3404925894a 0x10bc494c5fb124f) (w 0x24b6375867e9257 0x229c2fb492f8d9e 0x240c2fd45f78a56 0x14ac2ef86c29263))) (q (q (w 0xa3a329c6531267 0x36249ac5ff1242 0x1d5c00c4937814e 0x177c31147578f4a) (w 0x24e6493866e8bbf 0x204249dc3cd085e 0x24f63ea87a70556 0xd9249fc17b053d)) (q (w 0x10e43da494188f6 0x1a3a4a1c7a90f4e 0x251e2178945925a 0x1ba43734949891a) (w 0x17762ee85fe8dcf 0x207a2ffc19f02bd 0x252e3d487d70556 0x54c31e86dd0c09)))))) (q (q (q (q (q (w 0x1e3411a815e8c7b 0x25360f488090ece 0xc4c41987811215 0x1744314494f861e) (w 0x57a2e8c60704c2 0xd423b3c8090ece 0x53417749518cae 0x129c2e049538296)) (q (w 0x254c4858955894a 0x20cc3c0815e9217 0x254e163890b0f03 0x175e0a985d70c15) (w 0x64305c059041d 0xbcc17780ad0522 0x19b41e64957836e 0x256e2b4859492b3))) (q (q (w 0xbba4aec10f05e5 0x257e187833d03c2 0x16542cc84a70bfd 0x129c2aa45ff8292) (w 0xbc24b1c4a112c3 0x17c17749658626 0x1a3a4b4c2f112cf 0x70c3b5496b90fa)) (q (w 0x714104496d8f1e 0x25662f0895892df 0x1a3a4b8c1c509ed 0x8f419e497392b2) (w 0x25de2b4855492eb 0x1c9a4bcc25905e1 0x125427a497b8a56 0x25fe471833092fb)))) (q (q (q (w 0x1a3c4c0c6eb0cd9 0x49649881249307 0x261641d84cf1081 0x16424c3c6a70961) (w 0x23fc2fe49898ad2 0x261a4c6c3cd1317 0x133c40545d98bb2 0x144c29b4987901a)) (q (w 0x18d642d8634931f 0x4b242dc98d0259 0x187c2ed898d8bfa 0x2646495812c8c3f) (w 0x5ec25e49939012 0x265e0bd820e932b 0x266617f82fd0e9d 0x266e3a582fd0f95))) (q (q (w 0x26761a4834f097d 0x4b24cfc4c30961 0x19c41e649a190da 0x18f415c49a38bb6) (w 0xbca4d2c82d0c7b 0x62305c1c30c16 0x1f524d3c7530f16 0x129c2a9493b9276)) (q (w 0x70c10549a98942 0x6160a481849357 0x14dc29a839509cd 0x1f1c07d8746935b) (w 0x128c2538592935f 0x34c131829a9363 0xe4c1cb85389367 0x26de2ed86bc936b))))) (q (q (q (q (w 0x26e63c684390f35 0x26ee0f181f109ed 0xcca4dec15905a5 0x22f429249bf843a) (w 0x1b1637586c4917b 0x60a4e0c15905a1 0x96417741838336 0xbc43df49c3835a)) (q (w 0x271e324832e938b 0x172a4e4c63503fd 0x1430189cb8db6 0x13042c049cd82a6) (w 0x27462238582939f 0x274e0fd88610661 0x172e2e685cb0009 0x17362f086310515))) (q (q (w 0x1786146889f0b0d 0x1caa4eac1210909 0x1e1a4ebc2a90556 0x22d24ecc7830556) (w 0xabc2c149db85ee 0x274615789d093bb 0x125a4efc1650965 0x13ea24bc14f0942)) (q (w 0xfc2030c05f00c2 0x278629a8537072a 0x278e02d805d09f5 0x13d24f2c2ab0665) (w 0x229c33649e78a0e 0x193a4f4c52b114f 0x170a2edc6bd0bb6 0x16fa4f5c55d05ee)))) (q (q (q (w 0xaac3ff49ed8a0e 0x11dc4a049ef8fa6 0x22f645e81fa9283 0xcbc48ec91d0515) (w 0x496092828a93e3 0x82a4f9c55d0b85 0x82a4fac1e303d2 0x106420149f78332)) (q (w 0x27ee15d833c93f3 0x27f617b84fd0b89 0x17124ffc4d10a65 0x1b6c33b4a01883e) (w 0x280e26084ac8cef 0x161a333c6db0ccd 0xc4c2e14a058982 0x28261088528940f))) (q (q (w 0x1c1a505c5390fbd 0x87c506c797043a 0x21345064a0f83ee 0x284649686ba941b) (w 0x1a9a509c2af0fc5 0x106c1b246a78da6 0x223e447866c942b 0x14cc29b81a509cd)) (q (w 0x18d631a81f8942f 0x94a50cc43d0b05 0x1aea129c25502b2 0x13042cc4255922e) (w 0x16540d384e49437 0x24440fd4a1d8b22 0x188e4998622943f 0xa6c499c19b0309))))))) (q (q (q (q (q (q (w 0x1c7438880189443 0x288e481828a8e23 0xd4400289cb0cad 0x28962dd85769397) (w 0x15520aac1550031 0x99414f4a278922 0x28ae13282f49453 0x1712516c30f05e5)) (q (w 0x10742df4a2f85ee 0x28ce1c683769463 0x1b02487c90f0915 0x10ec2454a358d32) (w 0x16440d38594946f 0x150c2e881529473 0x24a421645d184ea 0x22242454a3b8252))) (q (q (w 0x2b41748110947b 0x29060628128947f 0x12f2521c2650ab5 0x154a522c3950716) (w 0x24c40964a47892a 0xc2c1974a498516 0x29362a785729497 0x15fa48cc919065d)) (q (w 0x12dc2a984c10aba 0x29461248534949f 0x123a529c4cf0a71 0x295e2178a55928a) (w 0x161c10884c10a71 0x4aa52cc2b70666 0x29761ef8a5b9126 0x161a52fc0fb0251)))) (q (q (q (w 0x220e26184471106 0x2904062843b1255 0x27de4fb820e94c3 0x1a5a531c50d09e5) (w 0x9942aa4a35946a 0x57c28584e894cb 0xe8c27d4a678ad6 0x9aa535c49514d3)) (q (w 0x1254535855b0392 0xf22536c00f0ea6 0x1a12537c48f1306 0xa2a490c28b1242) (w 0x22b435249319262 0x142c0af48ad895a 0xa2a538ca39143a 0x12b426085930542))) (q (q (w 0x1a1434c86390d56 0x9643c18a73885e 0x1134063871294eb 0x10cc3c6836d14ea) (w 0x154c2ab849114e2 0x1e0c3c987530ad6 0x21fc2454a758f2a 0x29de217887f8d02)) (q (w 0xdb44dc8a7981a2 0x119c3c6878f08d2 0x1e0c536879514ea 0x29ee494812c94eb) (w 0xf742914a7d885a 0x1c4c0638a7294ff 0x9645388433089a 0x1e4c3a9856b0aae))))) (q (q (q (q (w 0x4a2539c7830f2a 0x2a0e0688a819256 0x1e3c3c689b901ea 0x1e0c3c6836d14e6) (w 0x29d402f84fb0922 0x28aa536ca6d0f2a 0x134c25c4a738392 0x146c542c17514eb)) (q (w 0x154c0e0856d02be 0x1e4c3a9849514d6 0xf642474a8786be 0x2a2e2ce879c9513) (w 0x1e14546c46708ee 0x2a465368a73151f 0x1c4a549c0c51139 0x29c4226878f14c2))) (q (q (w 0x3d43c987530ad6 0x2a56543879506da 0x12cc256818d02cd 0x10ac34286990d56) (w 0x191c308867d07fa 0x142e985d50d1a 0x1d443c480cf0196 0xdb407a80471502)) (q (w 0x14f43c789b90f1a 0x13ec2488283080a 0x2a54543879500be 0xe8c536878d1522) (w 0x156c27682f494db 0x2a1e3c58a8f119e 0x434547c59d0f09 0x2b42ab856d0f3a)))) (q (q (q (w 0x1e2c5368019150e 0x233c5474a878ea6 0x154c2b6879d0ab6 0x29b4543878b09d6) (w 0x119c07a8a6094db 0x1c4c3c6836d0f1e 0x15ac538844d0836 0x29c63ca87930ea6)) (q (w 0x2a1e0b982c10539 0x2a462458a350a45 0x26ec0af4a9587ba 0x28a4276817305de) (w 0xd4254bca4304ca 0x2a661e986618cc2 0x42c0af82bb064d 0xbd42b682991376))) (q (q (w 0x13b42ab803305de 0x2a5e5218265152e 0x1bca545c56d1515 0x298452e87130262) (w 0x1c54680f50222 0x1e0c54b87850012 0x1e341b687930ea6 0x2a3607a81288223)) (q (w 0x119a54bc4690915 0x1a3c2fd8a97151a 0x19fc34086eb0da6 0x26e408880d1085e) (w 0x29c43c7878d06da 0x1e12088c79514da 0x1a062a98a431516 0x276423983110e65)))))) (q (q (q (q (q (w 0x1b3c37285830b6a 0x10bc17b867f0dd6 0x1e0c13580d105e6 0x1e3c1b689b90d02) (w 0x1e6c3ce84650f1a 0x156c2ae856b0ada 0x44427584ef0aa6 0x2427e87530f2a)) (q (w 0x5dc53a411194da 0x12e233fc15f0a36 0x299c25b8681806e 0x154c2b6867f02b2) (w 0x29b4088835f092a 0x13ea088c7930ea6 0x2244318467f8922 0x30c318c28b0916))) (q (q (w 0x234e46984ac8dcb 0x295a533c0d10259 0x1a3c2464a6d818e 0xf744694a718dd6) (w 0x1a643424a8b8986 0x2a760e488ce9537 0x2a7e135800f0395 0x2a8634d886b1495)) (q (w 0x122a31dc6550c75 0x9945474aa19542 0x10bc35f86829547 0x2a9e17681ca954b) (w 0x148a554c0d11139 0x2aae1ee884f114e 0x1232556c63b051d 0x22240954aaf87ba)))) (q (q (q (w 0x2ac6219848a9113 0x612559c3dd0a51 0x2ad614c829b0066 0x12cc2198aa50d51) (w 0xa6c0b085ff017a 0x2a960af82c30532 0x156c27d805f154d 0x2ade0858732954f)) (q (w 0x1e0a554c0f51551 0x28742198aa91546 0x1e343c787930a9a 0x234e26088d29547) (w 0x10ec38982cd0b32 0x57c3c18aa90866 0x2a2c3cd8aa3154a 0xdb41ee8aa70922))) (q (q (w 0x1d4c233878d0f1e 0x14441e083b709fa 0x1e54286879d0f2e 0x1e2c08883650a12) (w 0x2a7454f4aa38f26 0x12dc25c803702ea 0x13ec0af857709ae 0x2a8c24a85530ab6)) (q (w 0xd941db850d0a22 0x1e2c3c987530222 0x1afc34a848c8223 0x10aa54ec5230d7a) (w 0xf741b685231422 0x1afc34a848e9423 0x10aa35ec5230d7a 0x234a54fc3dd14aa))))) (q (q (q (q (w 0xb3435085990926 0xd4432f815f0d1a 0x10dc21d84350e26 0x2a9e06881289547) (w 0xd4434e86db0cad 0x2aa61ff83648caf 0x2a8c4dc4ab98a12 0xf741b68a9f0866)) (q (w 0x1d443c483a50a22 0x14f43c987910ea6 0x1e5408883f709fa 0x1b22551c78d0f2e) (w 0xd442b3865f0d1a 0x1e4c5518aa89577 0x12b2551c1110f16 0x68414e4abd8986))) (q (q (w 0x2ae4551878e957f 0x2a8e08887930f16 0x2b0625f8035053d 0x135c25c819b0b31) (w 0x2b160ba84b89587 0x122a32dc65b06a1 0x135c0af4ac78d1e 0xfdc54f8367096e)) (q (w 0x1e4c0888aa3092a 0x2b0c0af4ac98ea6 0x1e3c2888ac90866 0x1d4c1ff878d06ca) (w 0x1254088878b0f26 0xdda564c7971546 0x2b2e25b84b9006e 0x229625b88a5097d)))) (q (q (q (w 0xfdc3c689b9153d 0x22941b387970222 0x1e4c55184951592 0x133c2c84a9f8f1e) (w 0x1e4c55c8a9e9547 0x16fa088c1110f16 0xe6c27b4a9f8ad2 0x2b264a08a9e9573)) (q (w 0x67c2724acd8f3a 0x2b460628712959f 0x13042568a710d49 0x1c4c0af82cd0b32) (w 0x1d4c4a484330876 0x119a538c7950f26 0x29c42348473156e 0x3442ce8785037e))) (q (q (w 0x1e541b6879707ba 0x9940df8aa494e3 0xdb45388783151e 0x1e3c27984f70922) (w 0x1e2c1b28753073e 0x1e54088878d0f26 0x1e4c3c58111159a 0x197e32f835094e3)) (q (w 0x1824256868d06d6 0x63c2a981530922 0x14ac2ae85610ac6 0x1aac36088870b0e) (w 0x140434b86990dae 0xf742618a910912 0x14062bb855286d7 0xf743ca84c31159)))))))) (q (q (q (q (q (q (q (w 0xadc19745618f2e 0x14160ed85048d83 0x148c2958443087e 0x1e443c486bb1156) (w 0x22042bf4a8f8986 0x2a3c2d88488954b 0x225435286eb0d1e 0xdb41ee84ad1516)) (q (w 0x1e3c27989b90922 0x1e6c261878d073e 0x1e54088879714e2 0x1e4c3c58365074a) (w 0x2a3e1f5853694e3 0x12b4259818d0999 0x2f4300812c831b 0x260c24646018caa))) (q (q (w 0x2b361ef83cb156f 0x14dc26d81e102bd 0x2b4e3c987530a66 0x19c435f85fd0255) (w 0x3d456ac3cd0ce3 0x2b4c1e883bb08ce 0xe7c27b878d06da 0x2b5e4b9848e95a7)) (q (w 0xf4421c8ad986da 0x1e6c50b878d0f1e 0x1e4c1b28a7115a6 0x29c63ca81110f16) (w 0x2a7a569c3310f0d 0x11a42464adb88ee 0x2b7e18e878695bb 0x1c4c570c0c514ad)))) (q (q (q (w 0xf74219844d15c7 0xdb43c98797143a 0x1aac5014ae58f2a 0x1a141e886990a66) (w 0x1c4c062842f14ae 0xa2a342c433089a 0x9943c18a0381a2 0x18dc12c859d0f0a)) (q (w 0xa8425686a90d7e 0x1a142c885950982 0x1e343c7836d15ca 0x155c2488adb0f3a) (w 0x1e54088856b0aa6 0x223c443468594e2 0xf4453746a9909e 0x2b6e27f8a90911f))) (q (q (w 0x1e5a572c4770b7d 0x2b6a573c795157a 0xdae261836b07ba 0xdac54585b11129) (w 0x12442b0436b86da 0x15863ca836d0aa6 0x1a9244ac5bf0f39 0x130445646a59122)) (q (w 0x57a448c7950a6a 0x2246448824b048a 0x158450b83d107e2 0x1d4c1b6878f1372) (w 0x1e6c3ca835f0f26 0x1a142a984910f1a 0x13ca2b0c11114e2 0xdac35484910736))))) (q (q (q (q (w 0xe6c537436b86da 0x124444846a989e6 0x285c1e883f10d52 0x1e241b6836b0f2e) (w 0x1e4c3c887530ea2 0x1e743c789b90f2a 0x1e342b0855d0ada 0x444538835f0f36)) (q (w 0xdb4541436b8d0a 0x1a1618882f08ac3 0x224610884c10a69 0x1a6436b85a5110d) (w 0x169654884890d2e 0x72a34bc36d109d 0xd9234cc2e703c6 0x13042bf48ad873e))) (q (q (w 0x1e6c3c58acb1372 0x19b437586cf14e3 0xd9c3cb839b109e 0x123a336c793114a) (w 0x1a4c29b86eb87a2 0x1b440af86d303c2 0x2b2c4dc8a7109a6 0x19b43a9878b0f26)) (q (w 0x154c2ae878f0ad6 0x44424a84f312fa 0x1e2c3c988ad06d6 0x4441b5849509e6) (w 0x19b6267853286d7 0xbd2368c92f0855 0xadc48c475381ea 0x2b6e1b383cc94e3)))) (q (q (q (w 0xa62574c2a90665 0x1652575c29b0066 0xd3c24b4aed857e 0x2bbe05180ba892f) (w 0x602138c14d04e1 0x129c2b941818292 0x15d625385748ae7 0xdda1bcc34906f1)) (q (w 0x53413743778692 0x72e0a581ca84df 0x61a201c34d0805 0x129c2b841878292) (w 0x9b60a6826c8ae3 0x15da135c14d04d5 0x128c2714577894e 0x138625184e089c7))) (q (q (w 0x13a2272c4a309c9 0x129428d44e98946 0x139e25184e68a37 0x60a506c3291419) (w 0xd344fc41838292 0x28ce1a48a3293f3 0x2892526c4a71499 0x53434c4a25883e)) (q (w 0x6ce0a181b28d33 0x159a264c49b0991 0xd041b94567893e 0xe761a1839c86e7) (w 0x132a0dac1430369 0x126c26644cb8936 0x159624f8564899b 0x59a130c14504c1)))))) (q (q (q (q (q (w 0x127428141678282 0xff61a283fc8a07 0x5aa1fdc34507f5 0x5040b4416b8282) (w 0x51e0a3849282d3 0x254a249c0d5150d 0x1dec4d24953929e 0x174624f85d0934b)) (q (w 0x29b24abc15712ad 0x174c0024a6d8876 0x17562ea80048ba7 0x27a002c5cf0009) (w 0x180c0a9409f8bda 0x17b630281528b9f 0x54a301c60702a5 0x18bc14041538c12))) (q (q (w 0x181632c83508503 0x16821a8c65d06a1 0x1b842d046078dbe 0x168637185a08c13) (w 0x27a2fac6e90be9 0x1b4c2f7409f8dd2 0x17a635f85e88bdf 0x1a722f8c6550be1)) (q (w 0x1b6c331462f8db6 0x183636d860c8cab 0x17b230ac6db0c29 0x1b7430245ed8dba) (w 0x1636680048c0b 0x1a7a32cc6cd0cb5 0x1ae4301465b8d72 0xd4635c83508c07)))) (q (q (q (w 0x174a32ec68d0cf5 0x1a3432f45d38d1a 0x179e32385e68cbf 0x18b2309c6470c25) (w 0x191c2ea462d8c8e 0x5260a480188bab 0x620a7c14f0031 0x53400c414b8296)) (q (w 0x55e0ab8018829b 0x62323c7610031 0x1de400c46638ee2 0x1a363ba80188cf7) (w 0x6234ec7310031 0x1bc400c469f8efa 0x2e005815e8033 0x57a008c01102bd))) (q (q (w 0x1d8c0af4015802a 0x12641a3814682bf 0xd1e3f8876e828f 0x289224cc4191499) (w 0xd3c0a746b9894e 0x191e19f8646829f 0x198a0afc7f102bd 0x1fec33d46638fe6)) (q (w 0x1a363fb868c8cf7 0x1a7a34ec73d0d39 0x1bec00c469f8ffe 0x1afe189890a8033) (w 0x2aa22e8c1450ba1 0x1b361b587930f16 0x2aa2368c6d1110d 0xdac3c9878b073e))))) (q (q (q (q (w 0x1b6e24a84f30da7 0x1b76008800b0299 0x14da36fc2fd065d 0x176c29446e18782) (w 0x24bc21645db8662 0x21c42c346e38b06 0x18ec14546e98bf6 0x1cc649c83ce8de3)) (q (w 0x10662aa84190ab5 0x175239ec671079d 0x1d8609680cf0196 0x2a8a3b1c3090bad) (w 0x26dc294476f8ad6 0x1dd62ea86a28ee3 0x130419988730b0d 0x1de629b85330422))) (q (q (w 0x4400a800b134d 0x1fc60b084bc8efb 0xf84338c6710795 0x242e12c8a2690e7) (w 0x1712497c17f134d 0xbdc48c4a258626 0x31451d4a278aba 0x2a1e1b883cc949b)) (q (w 0x1b8a551c86b065d 0x215c19746e3818e 0x282627e8a0895e3 0x492579c4fd09e5) (w 0x79c28d4af584be 0x52257cc4fb15ef 0xabc3714afb805e 0x2bf632f86b08dc7)))) (q (q (q (w 0x2bfe21e80c514f9 0x2c0619789eb0b05 0x1a1c496886b0d9e 0x140c32f86b69607) (w 0xa2c2a285828a07 0x21c43248a58960b 0x1df2583c5fb10aa 0x15bc51c85bf0a1e)) (q (w 0xa845254b098f26 0x2c362b785be9617 0xcca587c50b0a69 0x157c44a46538ca6) (w 0x3d44bc48958aba 0x2c4e26085329623 0x1df258ac5730b7d 0x2c5e0f4877d8f26))) (q (q (w 0x1e1a0cac1950991 0x120c1b24b19865e 0x106c51844818902 0x2c6e122877c9463) (w 0x134425b4b1d8496 0xe3c1c58532963f 0x14dc1ca85349643 0x2c9612685389647)) (q (w 0x13ca593c4950a01 0x9ec2b34b29892a 0xf22595c57f0b0e 0xfc2596c3a9074e) (w 0xd7c2998535163a 0x15fc2608b1506b6 0x2cbe3cd85bf0aba 0xff2598c24b0ef9))))))) (q (q (q (q (q (q (w 0x26e215842f0136 0x2cce08884d110f5 0xd942698b2110f5 0x78c2b6839f0efa) (w 0x17142df897d1652 0x2cd63c9878b0a0e 0x19e41b5837b06a1 0x1e44215809b07ee)) (q (w 0x269a33cc7990f12 0x2c743794b3786ea 0x123c1e883df0a6e 0x141c59786d711ee) (w 0x2c764dc84690f3a 0x6562bf81950b05 0x14ca59cc4eb08cd 0x16c42bf4b3b8dd6))) (q (q (w 0x1a2c23a45b18a46 0xe7c27944758cb2 0xf74247468b8a12 0x2cfe0008372967b) (w 0x148c29583af0a09 0x134436d45058986 0x10aa36dc87b1666 0x21fe1b383f710fe)) (q (w 0xcbc47cc8f90915 0x2a8e551869a9683 0x1e4c593835b06d5 0xa2c2a3842c9687) (w 0x24be4d9892e968b 0x15fc15084c1097a 0x1fc44684b478b06 0x160c2c385430982)))) (q (q (q (w 0x1fc63c3878313b2 0x21c42158541110d 0x221e3478693125a 0x14dc37984d31635) (w 0x141c1e883df11c2 0x1e642cd8b1c9637 0x2d260df877c963b 0x2c8427b84bd0332)) (q (w 0x250422c84d11646 0x12243498871165e 0x1e2c2838b1b163a 0x166c3ce89b90f26) (w 0x2c6e3cc859f0f0a 0xb040ba803f0355 0x1df42608211109a 0x143c18985230a52))) (q (q (w 0x157444a85c309fa 0x167c3c2859b0f3a 0x43c1d18466912b 0x1e1444a8b46963b) (w 0x13bc1794b2f8b3e 0xc4c54685c508ce 0x2cbc3c187f101a2 0x1e1458e859b0f3a)) (q (w 0x21c456d8b2f8b3e 0x22bc31d8981136e 0x1a6c34786950d26 0x2d2e1ee8469091e) (w 0x160c150892f0539 0x2f406885410f06 0x2cbc1b389490856 0x22bc2cf8785163a))))) (q (q (q (q (w 0x1a3c496869b0c76 0x1a4c4388695136e 0x13b425b492f8912 0x16f429182f30982) (w 0xb0414d4b2f89fa 0x10b434c80bd0efa 0x2d1c2ae85410b82 0x6fc0e4859b0f3a)) (q (w 0x17025a6c59f0f0a 0x2d343f883130ae6 0x1e743cd8b2f09ee 0x1e642cf87850b36) (w 0xa6c57780f28fe3 0x15043c185830542 0x252421580bd01a2 0x1fc41b3838d0722))) (q (q (w 0x250423f845908b6 0x26dc438892f08ee 0x1a54349863b125a 0x2d2c244869b0d1e) (w 0x1e343cd87930f16 0x1e642cd879d1372 0x1fc658d879707ba 0x2232497c8af0259)) (q (w 0x15225a5c3dd018a 0x13ec17a849104b2 0x1e0c44a8b470392 0x10b421580d106ce) (w 0x24b436289b710e2 0x123c34786950d26 0xfdc22b846108c6 0xf745a587130fe2)))) (q (q (q (w 0x1e343cd8b1b0f2e 0x1e642cf87851372 0xd6c22c8b148a93 0x1e5c2838a1709e6) (w 0x125c3c983d107ba 0x1aa628386a88d8b 0x1aa43cb8887091d 0x1e5424b836d0d8a)) (q (w 0x26e43c6879b0a92 0x15263cc859b0f3a 0x10b2354c39b0795 0x72459b46c58a82) (w 0x125459484fb0222 0xe8c59b86cc8fe3 0x10043c287f1073e 0x2cd43ce8b430b3a))) (q (q (w 0xd6428d47f18db6 0x2ca427d811103ce 0xdd425f4887892a 0x285e260887a912b) (w 0x225258dca550859 0x99c4d3889582fe 0xd9c5274b35892a 0x1a4c4c08871109e)) (q (w 0x119c1cd848f0d1e 0x12542ad83dd015a 0xe8c02f8466966f 0x2cdc1358b3514d6) (w 0x29ae24a836b0ab6 0x10ac2918367142d 0x1a3c34a892d136e 0x118459484fd091e)))))) (q (q (q (q (q (w 0xf745358a1787ee 0x1b640b08aac94d7 0xdd40688a4f097e 0x2c7412c88cf0f06) (w 0x1e2c1b5855b1486 0xf745358a17092a 0x1e343cd87f10f2e 0x221a3f8c5491372)) (q (w 0x117443f8b291666 0x11a44dc878d1686 0x12fc1c784b8942f 0x16dc22c8b28871f) (w 0x1e5a527c4950aa6 0x1b6c27e84c1152a 0x117443f8b2910f6 0x1fc42348a17149e))) (q (q (w 0x11762a489b90f1a 0x1b6e3c389d91605 0xbc23f8c31305e5 0x2c5a43fc5570b76) (w 0x23842e28b2309ba 0xf441ee87970a0e 0x293e07a812a942f 0xe6c34d8467115e)) (q (w 0x285e50b8a6f091e 0x1e142ce879d06d6 0x15da535c79506da 0x155c1b5835b142e) (w 0x29ac3ca836d04ca 0x1e344dc854908ba 0x13ac58984ac942f 0xdac1ad85010922)))) (q (q (q (w 0x141c2e24a958f26 0x1b6c589c313155b 0xf243cb83d1152a 0x2a34233839b0d2e) (w 0x1a0c45788ff1132 0x1e0c068842f0d0e 0x26e43cd8a6b142e 0x11743ca836d0a92)) (q (w 0xbf448746db8f1a 0xf744b98488942f 0xbc254ac36d14d7 0x121435c8b178216) (w 0x9941ac835b0aae 0x1e742ce878506d6 0x90c124877c9667 0x2c8c1088a170f0e))) (q (q (w 0x29e43c14a178a0e 0x11a44dc878d1666 0x1e0c068842e94f3 0x21fc3478265125a) (w 0x1ccc50b87850916 0x116c53c894108fe 0x1b6c2348a950f2e 0x15244dc87930f16)) (q (w 0x1e3422e879506da 0x21fe239848a8db7 0x2cea399c10b0e66 0x13b457384ad0982) (w 0x15dc17a85550922 0x285e3ca879b04ca 0x1bcc4ec84c11649 0xf441ef85830afe))))) (q (q (q (q (w 0x1a4c245848f0b4e 0x1e6c49686cf124e 0x130c2d88a9493b3 0x285c4ec879707ba) (w 0x1e742ce87850e66 0x22642a483ff0f36 0x249c3498683136e 0xfdc215892d0d9e)) (q (w 0x1e541b689b90db6 0x27b22d8c78d08ba 0xf32399c5071176 0x2bcc29148bb87ba) (w 0x2b9c1ee84c30922 0x11843ca87330f2e 0x22642a4879b0b62 0xfdc2158683136e))) (q (q (w 0x1e541b689b90db6 0x1a4c54b878d08ba 0x1b6c1fb842b124e 0x1e3422e879506da) (w 0x9bc17a445d9372 0x16c61ee889c8a93 0x1b6e1c9839711c1 0x7243cdc10705e5)) (q (w 0x27661b6842a9373 0x146a50bc87b0f29 0x29e627d84f3037e 0xc3c54ac1bf05e5) (w 0xf5427f8522952f 0x2b9e2898b1489ff 0x238258ac2650531 0x27ac1974b3389a2)))) (q (q (q (w 0x117622e878e93d7 0x2cd623e847906c9 0x13cc27d83c115ed 0x29441088ad295ef) (w 0xd943be84d91646 0x15bc17b839f03c6 0x27b42e284f309ea 0x2b4e3c9878b0a0e)) (q (w 0xf3259bc66712a1 0x13644704b3b86da 0x2d0e1e883dd0f2e 0xcf2265cafd0995) (w 0xdc0c04afd857e 0xa7a01bc4b9096e 0x10cc2474b4784e2 0x2d3e2198594969b))) (q (q (w 0xf3a5a8c4d906c9 0xe345654b5386da 0x11341b24b55896e 0x2a4a5acc44f16af) (w 0x1134233871301ea 0x2142549c433082e 0x1df2428c41b0776 0x16640f48b5b8342)) (q (w 0x141c26785c50a6a 0x143c4dd85c496bb 0x1a6c48d878696bf 0xf443be848f14a2) (w 0x14cc17b821103d2 0x141c26785c50a6a 0xb2c2cc4b618866 0xe140c884ca96c7))))))))) (q (q (q (q (q (q (q (q (w 0x2d4a0c8c5230a52 0x1ac40c64b658ce6 0xe7c531418d8cbe 0x143c18b85c494c7) (w 0xd9c536878c96cf 0x66c3898783097a 0x135c2cc82cd0586 0x1e5c1ee8b670efa)) (q (w 0x10ec3724b5d96ba 0xb3416187130f06 0xbc40df82590efa 0xa8422c845b09ee) (w 0x16ec3c6845d08d2 0x13542cc85910b6e 0x1e4c3c58b5d1282 0xe6c5b246e588ba))) (q (q (w 0x141c56984f30ca2 0x29b43c14ad388ba 0x2d7616682c30e26 0x166426f8a6306c9) (w 0x2d743c9878b1612 0x1e5c3c6836d07ba 0x1b943ca849715a6 0x1e3c5b3877d0f1a)) (q (w 0x2c263ce878508ba 0xbbc17980ad04dd 0x2c225b2c5b916bb 0x2c263cc859b0b3e) (w 0x26043728b3b0f29 0x25045a1848d0d1e 0x11a422e878b0f26 0x2da605e812c8dcb)))) (q (q (q (w 0x1e3c58486e50f19 0x166c3ce859f0f0a 0x16e445f46e58f32 0x66c0628593113a) (w 0xe3422784bd0e26 0x13ac2768a9306ca 0x10cc3c9878b0a1a 0x2a4e5b3877d09ae)) (q (w 0x2ac068829b0f05 0x119c1fb8403085a 0x1aa427b82eb05ce 0x123c3478981125a) (w 0x16fc2e28a310b1a 0x1e5c5aa83dd1526 0x10cc3c58b6109ae 0x1e3422e8b670efa))) (q (q (w 0x113c5318b569527 0x1e5c1ee8ae10e26 0x1e5424b836d15a6 0x1e4c3c5878d1526) (w 0x13da549c43308ba 0x1df422c8ad3837e 0xa3c3c18175165e 0x151c3ca84bd02c2)) (q (w 0x26dc216836d151a 0x2b84457863b125a 0x1a6c3478695018a 0x12243cb87130f1a) (w 0x1b6c1c6844f072e 0x2a4c23489411686 0x1e743c286e50866 0x1e2c3c7859b0b3e))))) (q (q (q (q (w 0x1b963cc845d0f26 0x294a549c263053d 0xc842e24b0987a2 0xb0c2cc4b2f8a1e) (w 0x14d40d085989687 0x23825abc50709b6 0x31c3c14b618982 0x2dae16182cd0e26)) (q (w 0x28ca5b6c3d10a71 0x12545aa4b6f806a 0xf4429b4b718f16 0x2dd60df82ee96e7) (w 0x1b4c4434b7784ca 0x10042ad46d389aa 0x1e2c0888ac8910f 0x91429d478b8f26))) (q (q (w 0x7c42e147938a2e 0x2dee061812896f3 0x13ca5bec26505e1 0x1a0c44c84ad0922) (w 0x2ca43ca836d0856 0x44436683f7073e 0x10cc260839706d6 0x2b8a5bfc78d0dca)) (q (w 0x2b8e219836b089e 0xfdc21589a30d05 0x10cc3c783dd15c6 0x2dfc5b8879506da) (w 0x2b8e3c686e508ba 0xfdc1b5844f15a1 0xdae219842b085e 0x14e4379850b1661)))) (q (q (q (w 0x2d341e883df0a66 0x1e5c1b589270d26 0x2dc43ca836d15c6 0x1e34372878f08ba) (w 0xdb450b436b96fe 0x285e1e686f386ce 0x1bcc50b84870cf1 0x195c0a34a178a7a)) (q (w 0x1aec25684ff0caf 0xf3433789810d4e 0xdb45358437086a 0x14741ee86d30f2a) (w 0x1e7429e87890f22 0x13da27fc78d0982 0x1b34088839f1692 0x1aea366c4db09b2))) (q (q (w 0x16ac1b6852312b2 0x1b4c1ee84ff0f2a 0x13043c686cd0f2e 0x13fe3ce859d0f0a) (w 0x13fc3c686f31175 0x2adc22e86e50f1e 0x2ae2366c78f07ba 0x1df41e4850b037e)) (q (w 0x25243478b6b1302 0x142c5ad46d38912 0xbba3cac5330a72 0x13d429a854d03d2) (w 0xb343be850b037e 0xf44369843b0e26 0x1e5c2c885990f2a 0x1e143c686f30d9a)))))) (q (q (q (q (q (w 0xdac27f879d0b3a 0x1b3622e86e50f1e 0x1e0a369c3dd1345 0x175c15082a3162a) (w 0x12cc112832f02c2 0x6440a38787098a 0x1a845b185230a52 0x197c38986a70d76)) (q (w 0x10ec33789810cc2 0x1a0c33c8a17086e 0x1e441ee86d30c9e 0x14f42bc87510f12) (w 0x16ac2d7859d0f0a 0x1e34379846f08d6 0xdac27f879d0d9a 0x646372845d0f1e))) (q (q (w 0x2c62262ca550cf1 0x1c4c33a8b6310d6 0xf44262843b079a 0x1e5c2cc82a10f2a) (w 0x11bc3c686f30322 0x13fc36685af08d6 0x1174372853d0f3a 0x2a720c8c36b0f1e)) (q (w 0x2b7c3be44c589fa 0x21ac2e082f7065e 0x1224548869b09fa 0x23ec19744898542) (w 0x170227fc2a105ee 0xb2c3c384ff098a 0x1e34244843b0e26 0x165451c878f07ba)))) (q (q (q (w 0xdac2b485910982 0x122622e81910dca 0x1e2a262c5150b81 0xdac2b4859109b2) (w 0x13fe22e81910dca 0x25041b28513153d 0x13fc3cb452387fe 0x7c43be44898912)) (q (w 0x12242348a9f0b86 0xdac0c885691472 0xcf20c8c45d0dca 0x99455a436b861e) (w 0x51c31785ce88bb 0x13fe0d284e48913 0x72a33cc50906c9 0x15bc50e46cd83ce))) (q (q (w 0x133c0c246d386b6 0x143c2e046e589b6 0x142c12285368de7 0x1d4606889128e27) (w 0x1e164a08b0d06c9 0x1d8609580f90ec1 0x122a3c4ca350a51 0x8a42eb478b9102)) (q (w 0x15141454791844a 0x197c36485648a8b 0x1e5e1da8a148f2b 0x29ca440c47f0b85) (w 0x15ac2a948bb821e 0x25261ff85529227 0x141c36d8a3106c9 0x164c0d085389347))))) (q (q (q (q (w 0x285e2698a50942b 0x233a518c26905e9 0x197c3644a519372 0x29ae21c848e94ab) (w 0x2b9a548caa5091d 0xb342cc4a9d86be 0x9f42c04aa589ae 0x2ae651a852a956f)) (q (w 0x1642568c55f1231 0x2b5256fc5bf10a2 0x30c5244ae386da 0xd941e0853295cf) (w 0x14cc2c485be961b 0xb242cc4b198a26 0x2d2620e85749663 0x1e244654b4d8b26))) (q (q (w 0x12542aa478987d2 0x2dae24884ae96b7 0x14aa1dcc3b900d5 0x12544524b718982) (w 0x173c30a81b4914b 0x2e060e482f296ff 0x7ea5c1c1c305e5 0x11cc5504b85835a)) (q (w 0xc2c239890e9543 0x2e2615b87b4970f 0x13ea5c5c1c505e9 0x23dc4654b8d892a) (w 0x2e462ce879e971f 0x2d0622382b71681 0x2e4e07e80ff0ba9 0x2e5610982190b9d)))) (q (q (q (w 0x54a4c7c3eb131d 0x1d5a5cbc2130432 0x2e663d680150022 0xbca5cdc2b50bad) (w 0x2c5cc4b9d8216 0x119c07a8a5c9733 0x107420b8552973f 0x2e8e0cf82089743)) (q (w 0xbca5d2c0710419 0x125c27d4ba7838a 0x2eae24a8ba09753 0x26425d6c2330415) (w 0x260c1e54baf818a 0x114c1ad84549307 0x115652a8b2a88a7 0xbc252ac7ad1731))) (q (q (w 0x67c0c34b2b84d2 0x169626185a49733 0x2be6594849515f1 0x2eac5aa839706c9) (w 0x233c4434bb1892a 0x8225d9c7a50eae 0xc3c52a4bb582e2 0xbcc05682ee976f)) (q (w 0x9842ce85669773 0x18ae13a862b0d92 0x166c3e082651039 0x5840fe46c98b3a) (w 0x28762ba8a1c9777 0x14a25dec5df1775 0x5842f04bbf89fa 0x2f0625b84bf0982))))))) (q (q (q (q (q (q (w 0x2f0e0ac82331359 0xfc2311c62303f9 0xaa44f84bc58766 0x2f26054814c978f) (w 0x15225e5c26b0ab5 0x5ec14e4bcd8386 0xbdc17f89c4979f 0x52c0a4820e938b)) (q (w 0x12fc0cf818097a3 0xf0428d4181896e 0x13ec36684f297a7 0x2f5623f873e8d9b) (w 0x2ba25ebc9b1105d 0x21840fc4ae9843e 0x2f66121836a90c3 0x2f6e32489170511))) (q (q (w 0x146a5eec5bb0ae9 0xc425f4bdf83e2 0xbdc4e94be1805e 0x6bc0d889cc97c7) (w 0x2f960b28818939b 0x7e25f3c4cf0971 0xc2444b4be982c2 0x2fb628c85c497d7)) (q (w 0x170a33cc9b50cf1 0x118427d82e708ae 0x15542a980b104d6 0xedc27d4bef8ad2) (w 0x167442043b789ea 0xf8456a4bf18f92 0x2fd62ce87e497e7 0x22f25fbc59d0e19)))) (q (q (q (w 0x28443ee48bd843e 0x22f645e87d50fae 0x59430fc61f03fd 0x20343d8883501a2) (w 0x13cc27e8111117a 0x154c260843307ee 0xf742954111872e 0x28461f0852a917b)) (q (w 0xb9c19e839f0221 0xd942c781ad038a 0x694251834d1742 0x2c41cb84e504d6) (w 0x1af2088c5550aa6 0x2f943d446bd87ba 0xf744c1848e97cb 0xe5c1db83649307))) (q (q (w 0x128c2a9834d1742 0x2fee10f89a097f3 0x20345fec36d175d 0x10b25ffc8350e4e) (w 0xc2c3a04c0181a2 0x4460888bf89807 0x1b7428881bf09f1 0xd841cf8451059a)) (q (w 0x118453c44f986b2 0x2e841a68bef09f2 0x2c4088859304d6 0x1d22088c5550aa6) (w 0x208227cc7c901f6 0x30163e08bf98b3a 0x129428884d70db9 0x11845948af916aa))))) (q (q (q (q (w 0x154c058834d17de 0x164a088c1110aaa 0xd9426f89b50342 0x13ec0df84a50dba) (w 0x1a2c230826b09e6 0x2c41a68ba10222 0x13d2088c5550aa6 0x3445244af98a16)) (q (w 0x13ec2308552980f 0x28e436e826b037e 0x2c408885910946 0x4462aa8553069a) (w 0x20d2604c3dd0795 0x30366048c0b96a6 0xedc27a8bdf05e5 0x1a5c2ec866e97bf))) (q (q (w 0x174c30b45d986da 0x44005867a8c2f 0x8bc00546979056 0x8bc36e4c0f846a) (w 0x2c3ad4c11846a 0x8223adc7c50022 0x44005814b0292 0x16457d4c1382be)) (q (w 0x1d6a57dc20b0412 0x57c0a5475b802a 0x305e5dc8afa982b 0xbca609c0151825) (w 0x30660db8c17982e 0x15ca60dc1e912ad 0x171460ec5c1083e 0x4400a875e983f)))) (q (q (q (w 0xa7a610c7db0016 0x15da611c17901aa 0x1232612c5550832 0x1e2c2c14c2787be) (w 0xbd40f182f08f17 0x66c14882d09853 0x30b61c783769857 0x1f52617c495097d)) (q (w 0x12e2618c7dd06da 0x66c1044c33892a 0x30745b34c358342 0x12fa60ec3170a1e) (w 0x214c2574c3786ce 0x30ee18b8b5c9873 0x79c500ca010ae5 0x2de42df4c3d91be))) (q (q (w 0x30fe0dd820e96f3 0x13d2620c5151785 0x31160dd8c438a1e 0x311e0db89f505e5) (w 0x26b22b8ca010ae1 0x14d2500c15d0a16 0xb240054c498a0e 0x31361ef848e9897)) (q (w 0x1c22627c1bd05e5 0x1702628c70d0abe 0x71427d4c538ad2 0x315e0e28c3498ab) (w 0x5c00488cf1849 0x111c3c44c59801e 0x2f840be820c8f13 0x2e960b78ba498b7)))))) (q (q (q (q (q (w 0x81a62ec32705e5 0x317e11b816f00e2 0xfba196cbdb0659 0x14b61de83950a5a) (w 0x2f2401680330419 0x318614e829917b7 0x79c631c9410b89 0x6ec57c4c6583c6)) (q (w 0x99c00a849718cf 0x16541cb8ace98d3 0x2b3c2cc4c6b8b26 0x31ac2ba841d06b6) (w 0xfcc1ac83f498db 0xfd61af83f087e7 0x87c637c4c30a49 0x10ac49c83c898e3))) (q (q (w 0x24e618c8b9c8793 0x14a25cec3130679 0x21ac4db833113fa 0x27f6247869b0d2a) (w 0xf341c380210075 0x861ef8083091e 0x2e72639c4cf0a69 0x141c2e04c758592)) (q (w 0x31e61f6836498ef 0xe361cb838d10f5 0x7f263dc4d70971 0x10f437149019202) (w 0x31f623485c48dc7 0xdaa63fc4d506c9 0xc842e44c81857e 0x10f438a45c98902)))) (q (q (q (w 0x10f434f4c838f6a 0xafc2cc4c858e22 0x205c21c8bd6990f 0x10e421e87209913) (w 0x1cac21d881e9917 0x111c38f4c8d9916 0x2c41384c8f900a 0x323c4084c918a9e)) (q (w 0x10ec40e4c8d991a 0xc7419e4c938e52 0x16c1044c95845e 0xa64054827080b7) (w 0x10e43f14271853a 0x23560e388d4992f 0x1aa02dc05b0419 0x107433c4c998786))) (q (q (w 0x83233cc5990b26 0x323264dc1a5033e 0x164264ec4330b32 0x129c1b184a308a2) (w 0x70c5e44c9f86ba 0x132a650c2f105e6 0x132e24d834106d2 0x296a651c0fb0e69)) (q (w 0xbf447e4ca587ba 0x2f7620f8bdc91fb 0x2b3a02bc0570771 0x322c64743b98946) (w 0x1e5e1a58796959f 0x1e4a572c56d15c9 0x5436e479387d6 0x18ae2a1862a8dbb))))) (q (q (q (q (w 0x1402620c15d1881 0xd8c36945019352 0x1b4e24f879486c7 0x148a3cac43b15c1) (w 0x26c46354523869a 0x17260ae85c895c3 0x1e2265c36d0995 0x1b7203bc077000e)) (q (w 0x5745e1407982be 0x2f0e0078bcc8dbb 0x2f361b683df0799 0x1d6a635c3130aed) (w 0x1a041bb475b8f8a 0xcf2340c87b092a 0x304c3be4c8b937a 0x14e429b84a303e2))) (q (q (w 0x9e0138166991f 0x1bba0b3c3df0e19 0x5c3af4ca787be 0xdb42584ca98026) (w 0x32b62ce88129957 0x14d2657c2bb0ef9 0x20ea658c4a3094a 0x5b44d64cb386da)) (q (w 0xb414e4cb582f6 0x30840dc8156996f 0x2bea0dccca904ce 0xe3c2744ca980be) (w 0xd9c4ca4cb98972 0x20ec26188469977 0x13cc03181ca997b 0x7840e54cbf89ea)))) (q (q (q (w 0x33064be8b2900c6 0x1bfa661c3350b81 0xedc28d4cc587c2 0x545e84cc789ea) (w 0x57c60780111993 0x1a7a665c22f046a 0x20bc0058011002a 0x30b661684be999b)) (q (w 0x2562667c1bb0411 0x3346347895986da 0xbca036c3c300d9 0x90c64043c380b2) (w 0x27ee12489fa9903 0x3092669c4ed0a69 0x14542e24cd584ca 0x14542b884c499af))) (q (q (w 0x336e0f382ee99b3 0x117622e81991629 0x20bc415855f1065 0x24242af869699bb) (w 0x2c00880150d3e 0x540a74cdf99ba 0x3386250800b0022 0xdaa671c0150291)) (q (w 0x180c3224ce5845e 0x339e11a833c8c8b 0x130c2c04ce98592 0x33b60e28c1699d7) (w 0xd3c1a5835514f1 0x3e407b85d499df 0x30606085d499e3 0x33ce03c831505e5)))))))) (q (q (q (q (q (q (q (w 0xbd267ac23f0415 0x33de0b68cf399e6 0x1e267cc071041d 0xbd267dc241048e) (w 0x33fe14d8cfd814e 0x99458a80330535 0x5cc03c829a9a03 0x13045084d038066)) (q (w 0x6fc4608c1c9a0b 0xbdc1774d07861e 0xfa44424d0984b2 0x15bc20d85949a17) (w 0x343e06a80f29a1b 0x166265bc02f196d 0x15d21c9c3950726 0x5e4107439584ca))) (q (q (w 0x33fe1318cfe9a23 0x13d2689c9e30d69 0x345e6638d1583da 0xa6268cc1a51971) (w 0x5d403c4d1b82f6 0x30b268ec29b053a 0x13c42334d1f82ea 0x348e1e883cc9a43)) (q (w 0x2ed25a6cb4d190d 0x43457d4d25846a 0x34a655885989a4f 0x34ae2c98b490b31) (w 0x3492696c2c909ae 0x31c2f04d25838a 0x33822f0c2af087a 0xb0c6704d2f986a)))) (q (q (q (w 0x4400a87109a63 0x1c8e391800b0e46 0xec40ee8193112d 0x20c1988333091a) (w 0x17a4324868f0102 0x17f442a8437086a 0x34ce1ef812b14ba 0x64c1c38435112d)) (q (w 0x123c24683b103ba 0x20404183310666 0x21542f486490d1e 0x5b414e43878bfa) (w 0x6dc5dc4d358582 0x54005814a9a6f 0xa6c0cd815f1a73 0x33846124d3b853e))) (q (q (w 0x14e428983f09a7b 0x92419e4d3f8a6a 0x4c1a586cc9a83 0xd942898c628d9b) (w 0x15a42b784970d9a 0x170429785929a87 0x217642e81fc9a8b 0x351e14e80d50271)) (q (w 0x279a6a2cd450679 0x440058d498296 0x129c670815f002a 0xcf41218d411a8a) (w 0x35162cf875a9a83 0x1e44bb86970626 0x15e45eb801519c2 0x164a6a0cd41063a))))) (q (q (q (q (w 0x136c6244d4b8ad2 0xd926a0cd410492 0xc4c1774d4d87d6 0x57c6708d489a9f) (w 0x279a6a4cd410592 0xb2467082d70396 0x17026a8c1f71a82 0x35443e28d538626)) (q (w 0xb246a4800b094e 0x31226a4c5071a82 0x4425384a31986 0x350416485071a92) (w 0x128c19a8c489987 0x35041648cc3002a 0x330c00a84a70b82 0x330e6a082c90a0e))) (q (q (w 0x1df411e8cb11825 0x330e6a082c91986 0x35042e0858b1891 0x141c661831d0486) (w 0x1f1c2cf88369987 0x1e7c2cf87b29a93 0x344061871e9aa3 0x355e23f81389aab)) (q (w 0x4400a800b0ed5 0x1c5c06287be9ab3 0x1c5406287a69ab7 0x4400c4d559aaa) (w 0x356640b8d589abb 0x198a4b5c96b03f5 0x208c00880150016 0x358600a86969abf)))) (q (q (q (w 0x20e26b1c16511c9 0x2aba6b2c7b502ca 0x21e45bd4d679116 0x35ae068828c9ad3) (w 0x2f225bdc0fb16f5 0x15744854d6d81aa 0x1a9c2c088d1095e 0x310a485c8711206)) (q (w 0x215c5534c43837e 0x35c610f83309adf 0x35626b9c2a9065d 0xa726bacc5f0462) (w 0x9741474d779a06 0xafc14c425d812e 0x35ee26b8b309af3 0x2e126bec59f1039))) (q (q (w 0x166c40e4b859222 0x26826c0c8211aff 0x3444024d83843a 0x18b631686ca9b0b) (w 0x220640988810e7d 0x361e25384a30b21 0x2136507884d0fbd 0x283e17782910411)) (q (w 0xd3c1a683570a01 0x362e13285569b13 0x2476154891d15d1 0x3636283824d0a6d) (w 0x2bd63d38d5515e9 0x1efa6c7c16f0419 0x166c4074d918b3a 0x36562b184889b27)))))) (q (q (q (q (q (w 0x1d8a6cbc46b0cbd 0x71449c4763860a 0x167c17d84889b33 0x35de06a8d768913) (w 0xf8c6cdc5050919 0x10fc22186611b3b 0x1a846ce865e9b3f 0x10fc221853f028e)) (q (w 0x26dc47b85870b02 0x1934327865110e2 0xacc17c84c3065e 0x159c3c886ca8a7f) (w 0x161c2c0843f04fa 0x364c4094d9d865e 0x8c411b87669b43 0x11bc23586609b47))) (q (q (w 0x2a262218a889b4b 0xa726cbc46f1b2d 0x9c26d3c17f01aa 0x5ec68c4da98a7a) (w 0x43c47a4d1991ce 0x7560ea884a9b57 0x2e6a425c3a31ad9 0xcc446182fb05f2)) (q (w 0x326c65c4b9b843e 0xa942eb4d6d8972 0xe3c1b24dad855a 0x14a42d5848c9b5f) (w 0x194447b864f136e 0x1adc0ea81fa9b63 0x131c21f83af0cbe 0x14ac294848f091a)))) (q (q (q (w 0x193c32889b711ee 0x1ade0e4895c83ab 0x12ba4aecd911025 0x9e2618abd004e) (w 0x367a55ec1c70415 0x23dc01385870c26 0x19444298871136e 0x130c324864d0c9e)) (q (w 0x214c30680269b67 0x367417c86cf0b9e 0x87c1128db3065e 0x123a6cec4c30452) (w 0x214c47b86bb1b3e 0x173c30680270d56 0x8946ce82b30f22 0x203a6cec229043e))) (q (q (w 0x36d624a8db38b3e 0x1cfa4d5c06f1355 0x4cc39f4db7826a 0x36ee5f08c2c9b73) (w 0x16d26dec4730e7d 0x198428185d70ac6 0x123424583d3087e 0x23dc544864b0dce)) (q (w 0x125453a4dbf8ca2 0x29d60b081651016 0x164a6e0c0ff0b95 0x5c463d4dc3899e) (w 0x37163b38c7b892a 0x1d9a6e3c0fb0e7d 0x13da6e4c2390466 0x37362848dcb873e))))) (q (q (q (q (w 0xa3a6e7c22b1421 0xb1c3b34dd182c2 0x21543478aae9ba7 0x20146468d0a9bab) (w 0x1c7c6aa8bc69a17 0x3342e54bc78f4e 0x2d643b783649baf 0x1dbe52983eb07da)) (q (w 0x20326ecc3210ecd 0x24f41158d4b09b6 0x1f5419783310542 0x37762698c489bb7) (w 0x103422183af08e9 0x204424688cb0a52 0x352c4db88f707d2 0x6843278651101a))) (q (q (w 0x37641988239034a 0x204c40387e705ee 0x1d9a6efc2110226 0x13f463e4de18472) (w 0x26dc47b8529091a 0x2d6263ec64f0ca2 0x165462985c30782 0xccc150893d0ad2)) (q (w 0x20346f1c3e918fa 0x20241088ddf1b92 0x1f546c888130fd2 0x379e2ae89ce9bcb) (w 0x16fc29a8811127a 0x204c2838de9953e 0x103423a4deb9b22 0x14ac24683af070a)))) (q (q (q (w 0x8ac1f488cb0a52 0x26dc47b8deb101a 0x1934327865110e2 0xbdc0908dd91bb6) (w 0x364440988070fce 0x204a1c2c7d50226 0x204c23f8d91155a 0x1bf46f283851b22)) (q (w 0x378a6edc8050262 0xe146ed880d0456 0x4c440286fd1bca 0x204c3ea87e91012) (w 0x2d6c40543859b22 0x28e42868b5896b7 0x5c424a838e9bb7 0x26dc53f4de39016))) (q (q (w 0x378c26185810daa 0x1fa4404850d06ca 0x198236ac80509fa 0x10cc59e4de3887e) (w 0x37ae42a812a9bcb 0x37be07d8ded8c92 0xcc26f8c2fd0662 0x1f5417e8df39bda)) (q (w 0x1efc1c2873f01f6 0x27b44094df58422 0x2244fa4df79b22 0x37e62dc83230a6e) (w 0x16f46fdcb231281 0x4f46fc8df71bfb 0x364440987e91012 0x37fe0f883229bf3))))))) (q (q (q (q (q (q (w 0x16fe6c888130b7e 0x25f41ee8d9b1015 0x193c32889b711ee 0xcbc0f18443087e) (w 0x204449e83231232 0x1f9c2ae85690b72 0xbf46c88813100e 0x20143ea87bf0e7e)) (q (w 0x38061ee88fc9b37 0x16fc2348dd50255 0x1cfc07d88051b36 0x37d46fc880d0f7e) (w 0x141c6fd45bf870a 0x1fa44048d9b955a 0x37e628787669bab 0x15b4408893d0daa))) (q (q (w 0x170c2e2855d0ad2 0x380e22b85568dab 0x23dc5574e058daa 0x24f41978e078ca2) (w 0x11a44028e050ad2 0x1f5439f82fd0daa 0x2e62702cdd5101a 0x16fc7024b99805e)) (q (w 0x1efc1c28d911026 0x377c37e43859bea 0x20144098dd9046e 0x2ab436a880c8b7f) (w 0x1b6416c86f08dab 0x15742b4881113a2 0x377e402871f0f4e 0x37d642a82e10251)))) (q (q (q (w 0x35541978649178e 0x38163d3871f0552 0x4a42fd82d91445 0xaa47028a2385ba) (w 0xe1438f8d550f4e 0x31ca1c2c7bf0faa 0x36cc3df4e058a0e 0x136c5ac85989c13)) (q (w 0x1d9a705c2cd0a26 0xe146d94e0d8a2a 0x16fc36a4e0f8f7e 0x16fe6d987d51026) (w 0x1cfc36ac0fb0255 0xcc432488550b7e 0x20322dfc2110faa 0x20142778c091bd2))) (q (q (w 0x2b4233839b0412 0x23440b0826b0162 0x193448b898110e2 0x204449e832f0c92) (w 0x204c12c87d50f4e 0x376c6ec4de99b22 0x37a42b48a9f0b86 0x204c3f488091c12)) (q (w 0x1efc6c88e0f0b7e 0x376e6f6832e8b7f 0x37a607d87d5127a 0x15a454f8dff0b85) (w 0x16fc39f8db31bd2 0x16fe3df8d911026 0x48c09881f31931 0x2f2c00780ad0146))))) (q (q (q (q (w 0x170c2e2854d1922 0xbdc17e873f04da 0x204c3df8e0f0b7e 0x203a2dfc7d51b22) (w 0x1efc12c825f070a 0x377c2e143858f4e 0x1c7c1548d551026 0x1f545e382f70f4e)) (q (w 0x1efc6c883850b7e 0x185a2dfc7bf1b66 0x297c0d980c9019a 0xb9408c81d30096) (w 0x192c42a86410bea 0x2d62025c0fb0c92 0x20242b4859508f6 0xa8449e8db30fd2))) (q (q (w 0x1cfc02587d5065e 0x1e9c3b287e708fe 0x2f52025c46903ee 0x12e3ea804b05fa) (w 0x11fc39f82fd13e1 0x12c38f8d550552 0x1e9c3df83850b7e 0x12e3ea8d911026)) (q (w 0x170a0d9c55d13d9 0xb343b341d38ad2 0x16fe11a8766870b 0x69c6244641845e) (w 0x20344f98d0a8c97 0x26f437e87670c96 0x4cc19e81350542 0x20446c88813063e)))) (q (q (q (w 0x192c70649f38096 0x1c7c6468d68978f 0x17142ae8df9058e 0x3ec40887a70b86) (w 0x364440989f30e7e 0x12c19e82a10f7e 0x342e1ee88829933 0x377e3f488091bf5)) (q (w 0x1a6c4578b7b17a9 0x1e9c38f8c8d0916 0x318a6f4c80508d2 0x383628a8dff9646) (w 0x1fa707c7e91012 0x846d6803b03b2 0x13044058581150e 0x15742dc8535142e))) (q (q (w 0x6243b2880713da 0x110c1ef831d0ece 0x17a42fd887114ba 0x215434785fd11fe) (w 0x2cfc1ce407f8256 0x20344398ad50a0a 0x19942f2866900fe 0x11c430286590cc2)) (q (w 0x21544db868f091a 0x4ac221843f0bfa 0x4dc37e83df14ba 0x3ec40387e701b6) (w 0x2d6a03fc8130f7e 0xa2c40684c304b2 0x21c44818df70b0e 0x35a42fd880f0aba)))))) (q (q (q (q (q (w 0x35541578b7b15ea 0x3ec03f871f191a 0x1e9c4f98c990e7e 0x1efc6c8804b0c82) (w 0x1b5203fc811100a 0x4cc34d873f115e 0xfa42348de9091a 0x1bf411e880d100a)) (q (w 0x222424645e58476 0x1bf44f9c3e90ccb 0x16f46ef880d026e 0x4cc39f80fb08d2) (w 0x27cc4064a878f7e 0xb1c37e87671c1e 0x3ec543833d026e 0x11a46f481330e7e))) (q (q (w 0x204c025807f0bca 0x1fe40287bf1b22 0x31ec2768ae10411 0x203c5f78a9f0ad2) (w 0xc743b382c90b3e 0x204c03f86411986 0x179602587bf1b22 0x1efc2f281d31b65)) (q (w 0x17966c8881300fe 0x25024f9c31d0ecd 0x2a1e4ad8d4b072e 0x1d9c164859f101e) (w 0x17943f48809063a 0x3644409804b00fe 0xf744834af58f7e 0x355423f873f01f6)))) (q (q (q (w 0x190457a833d0596 0x330c40687bf100a 0x1794234804b00fe 0x314a025cd911026) (w 0x1fe2cf880f0a1e 0x19e463945e58ece 0x1fa4404880d130e 0x51c25946419016)) (q (w 0x12cc1c084cc95eb 0x13542cc4381895e 0x26d41e08364899b 0x21c44e74b3f8a6e) (w 0x33042978036939f 0xa1c096452f892a 0xab40b1828896b7 0x32660b281fe96f7))) (q (q (w 0x36e26b4c0fd1b81 0x3246eb4d9181f6 0x37060a384ae9b73 0x32621c0c1470701) (w 0x21f448b88d105be 0x24f40b2832f0c92 0x375e3d387d51022 0x236602588d90f19)) (q (w 0x203429184d91891 0x377e4048211043e 0xcbc26082a11a95 0x21f43538649095e) (w 0x155c6ef81f90c3a 0x1e9c0b2825905be 0x203c5f784910ad2 0x25743ea8dd70b3e))))) (q (q (q (q (w 0x377e3df804b0f1a 0x141c62484d91591 0x2024108821f101a 0x14345644de98fd2) (w 0x1c7c6fbc44f16b2 0xcb415082a912b6 0x167c4078ddf1bd2 0x1fa440481651bae)) (q (w 0x12c3c687a70f7e 0x2362196c7d512ba 0x23443df82e105be 0xcbc32489170f4e) (w 0x23663ea893d1022 0xe3c1b2856d1291 0x298c46c894982c2 0x20242cf880f092a))) (q (q (w 0x202c4ae87bf0fd2 0x12545f748d9865a 0x23642cf880f1baf 0x25743df832d1016) (w 0x31c412a88d0865b 0x18d4468425582ca 0x202c24a838f02c2 0x20341b2821f04aa)) (q (w 0x15b427e85070a1a 0x203c23f85c30b8a 0x20442cf82d905b6 0x1e343d387e91012) (w 0x1cfc17b895d0096 0x1f543df832d05fa 0x22042b4880e84ab 0xbdc17e82550b3e)))) (q (q (q (w 0x168c3df87d5065a 0x29144ff425592ba 0x18d6292880c865b 0x14dc5918ae51a99) (w 0x1bf446cc5071103 0x202410b8215101a 0x312210bc2110fd2 0x1304261880d0492)) (q (w 0x51c0128774948b 0x1d9a012c4af0962 0x1b1c2b34775948a 0x161c0a3843f0cb6) (w 0x3122522c4af0b02 0x130c3ba880d0486 0x1a9c52247758982 0x187464c4d4d90e2))) (q (q (w 0x59440885a31a9a 0x231c0ff425b84b6 0x96c14282e102ca 0x9542cf877505be) (w 0x12c3c6895d100a 0x96e3d388110f7e 0x1d943f380c90049 0x12c3c687a702ca)) (q (w 0xdc404f85d29a9b 0x7fc0d882e31a9a 0x9fc350865d07f6 0x161c5228147087e) (w 0x1b3c25784b10b02 0x18cc48b89111132 0x1d943f382890c6e 0x1e9c0b288050b46)))))))))) (w 0x167c3ba804b0f1a 0x257412a88110f7e 0x9f84b6 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,125355869667463),(8,125355869667467),(10,125355869667475),(12,657604719695413264),(16,7140235206648326674794322409488401),(18,59485265263592462049229243023200763914),(19,7261830583424573286802588852142120),(27,8560329705972183711912),(37,102266796630102),(43,111611974123661),(45,96768768655499),(48,15167873163),(54,1067447680156934282),(59,11678122127),(60,125356339462312),(63,9335174000969951920187),(77,103375628089503363965288518),(79,9150422830153099558968),(96,123615100178949695544115210),(132,86322065752122),(136,1121530463943147702),(146,252231819058167830),(163,23757471843),(164,873790146729820294),(165,873792345753075846),(166,873796743799586950),(167,124804368777350),(169,14905419600110310195234),(170,873791246241448070),(171,873793445264703622),(175,13087637672),(179,1134986279256858705),(180,10847144907794660253702),(181,10847144912192706764806),(192,8523413684433464967302),(193,1035929631336022183),(194,1035923583082487942),(195,1035927981128999046),(198,487304290122605574901487301315249060757570),(200,1425454),(202,931039717331005828323848421448),(217,139104395952245),(218,1342104577746755594),(220,4929100957977402469016370397888576),(229,837765199746654346),(233,1139547611231649980),(234,436972739998644274159333499076065559445551),(267,9335146923288772861997),(297,1080969475564880016),(298,105565600006230),(301,9150422830153099558963),(302,11437247068317056983059),(304,11289920815357093109778),(309,102266796662930),(310,133053390700723),(311,133053122240658),(312,1089973376754573478),(320,124523639335178673135697940),(406,1085497268072161446),(419,125903880405126),(424,14794739153262386675778),(433,9335174029561080512725),(437,869297544769175725),(441,12027736550504451858438),(443,13423403142),(444,15436669062),(448,7302553929377092452842147573727270),(450,1121498023584800854),(451,390660774542793824806364689483518691262481),(454,133606166700233),(455,127008761258150),(457,136903225057464),(458,9298262511619103187123),(462,181424519471114),(475,15168282794),(476,1080992019110232231),(481,846779545692528779),(484,3247018815225808371782),(505,16107839632),(506,117112015749264),(510,1522279351851835410),(513,133055135768722),(524,133605831123122),(553,16644776088),(554,511805285337479959051515661745160391819330),(558,73450729886136926427553966),(570,307039356319737415769300418588),(576,9335079443521531822237),(580,247617931169462998650493141026),(585,100616656593031),(587,16242229475),(588,136355885244595),(610,1139544862318100653),(612,13282160193960348811304),(613,36271648796553706417479720),(614,1121523315305423032),(624,1117024664621465800),(625,1117024664621465768),(626,1080992019110232232),(627,1117020816129196200),(628,1117024664621220008),(636,1080966175620202523),(639,1080992019110232241),(640,9298276039463033012434),(641,277331515718236839119298248748),(642,500916249596007452038377671161135122415682),(653,1135039063399170220),(657,76473745663681218561597640),(662,15906709713),(663,601711705396560126660692000936),(671,168800160858389055817941404188388348092469),(674,93696068076206599713513494),(676,8929066404872709161106),(688,463919145969704986),(690,13724918087124272185396),(691,13724936101522781667380),(696,1117027414004564156),(697,136355885498580),(698,138554908754132),(699,138555110105300),(702,124523824041332732282282032),(720,224308694499386),(722,309521583996816496009782427728),(728,508960090112606230),(735,869292046607024214),(740,76473561164692741804105885),(741,14351864145614343323654),(742,1860017436120989718),(743,14315123789751604543522),(744,4316799350066922192914),(745,14942159955973048975366),(746,15089733908562725388294),(747,15089887040847405711394),(748,34155991790804699544371238),(749,4169450593402942357552),(750,3514655),(751,3547439),(752,4464580488031405129753),(754,9335174000969616375867),(755,3350793),(756,3481873),(757,3514641),(758,14499591230488700059682),(759,3449113),(760,3547417),(762,3416349),(763,1292595222442278960),(767,1121515066820493479),(768,3547287),(769,14794739135668052885538),(770,14499591248083033849922),(771,219910647988282),(772,222109671243834),(773,846779546028261515),(774,3186983),(777,3350823),(778,3186987),(779,11031450212346624032774),(780,1860090012746776623),(783,25841342136342),(785,4169432579003291918374),(787,3186995),(789,1819518576525467666),(790,3055923),(791,3187043),(792,29319845722911877269700630),(794,13577884561541406834736),(797,3547447),(798,2434136757675242939008448914014232),(800,9187307307803333148758),(801,3416379),(802,11695686131284848214050),(803,80273610948675),(805,1139543209292464297),(809,4169432579004432842800),(810,3187015),(811,34458075653734221088358466),(812,14647165200672710262850),(813,3285347),(815,14942313105852063088706),(816,15052993570294320398402),(817,1035908187906162790),(818,53332488618010),(819,3187019),(822,1121528814205984976),(824,5369315354),(825,3514703),(827,3187027),(828,616566986089552809716763525296),(829,1089951383434608754),(831,13557383267),(832,133606233923784),(834,869297544366366874),(837,16175087821),(838,1080944184179867760),(843,1089965679099134066),(844,851278747542053002),(846,702641815480746012),(847,1116972981198831736),(850,2941281),(851,3449191),(852,22416023632),(858,102816082608270),(859,12617998475),(860,136355885326525),(862,508966138500882520),(863,9334921798841869369497),(864,1441218405574606873),(866,12618099930801560543254),(868,100617327452256),(870,124257901691054),(872,299616552525258930575983132742),(873,297140974714950986839901093940),(874,19193618461),(877,139104395927753),(878,9150670557827942441133),(879,1441187618846343197),(880,1085489020191482032),(881,4464634531228745654297),(882,9187564044322335940742),(883,3416445),(884,1292599620488855608),(885,193528073035864),(888,1950089428668399638),(889,139104597016749),(904,684627416971264024),(905,132505111208081),(913,94569275523096),(920,23018946630),(921,9335147008512400974026),(926,4966629402),(936,1396217595149344806),(937,102816283967515),(939,819735405792378934),(941,102266125484090),(943,864771402066083904),(944,15090724729621026455581),(945,123617277192009961460531234),(947,11544100950),(949,80273610948704),(951,5050921703014662684847307614265489),(952,1914091971287842864),(954,9334921762552616378454),(956,72846488431799447537066040),(958,95669055717422),(960,138550009200764),(962,76473745632148872733720770),(964,36574175493945280184918033),(965,4464634536726975152184),(968,123616834470152191827386402),(969,1085495067303846033),(970,436896997980028953),(971,1026942225639629000),(973,846779545692643467),(1016,1139516821147566234),(1060,783705507583754289),(1061,7490251892871115514007),(1062,8855301942176215605295),(1063,1504264404458881094),(1064,1026942225639678146),(1065,3383655),(1066,3383583),(1067,2629919),(1068,21542158358),(1069,5369282582),(1070,197365558796326),(1071,1117019159009239136),(1072,1445681871819456550),(1073,1117024659184681049),(1074,783720353071489158),(1075,846779546229465235),(1076,1616858794464968760),(1077,3547457),(1078,157784281120816),(1079,102816283074587),(1080,3449209),(1081,62127373238289),(1082,1445722008624889912),(1083,4464634540573453647920),(1084,1292599621294161976),(1085,133606233923782),(1086,3383599),(1087,1585335794821431325),(1088,626471111014337626218729701521),(1089,36574175471427284195803161),(1090,4464634536726706651192),(1091,133605830836371),(1092,2891802),(1093,2891798),(1094,53332220182550),(1095,941305654340567110),(1096,132506989699121),(1097,157786428866640),(1098,1040455772226904199),(1099,2028448957264014187371642338213922),(1100,3481959),(1101,100617260703894),(1102,436897547735482390),(1103,3088695),(1104,15839346883),(1105,1933507),(1106,74962367014717751138255046),(1107,3023183),(1108,1589837196700614712),(1109,226505905602640),(1110,1026937276897755330),(1111,3547423),(1112,3547162),(1113,11142297321521979711530),(1114,103366643630123),(1115,1094477526137757846),(1116,828762948495417479),(1117,133603213631627),(1118,1657386792259428400),(1119,103366643761179),(1120,1094478076094898346),(1121,1441214007528063023),(1122,2482463),(1123,20334198806),(1124,828762948696744083),(1125,1585329197751664657),(1126,8855198355534348337206),(1127,8965991420966902775942),(1128,11437526296992653131814),(1129,70424098443158198967468102),(1130,129754184671371),(1131,2482202),(1132,76473524293737985684668561),(1133,33539064455206),(1134,19193585689),(1135,139104596893867),(1136,139104396050640),(1137,176474837868582),(1138,26391433494550),(1139,1044962122311065775),(1140,1139547611231568050),(1141,139104396001482),(1142,2629654),(1143,35738154827798),(1144,851266649557827642),(1145,1121530463808848073),(1146,80273610948694),(1147,3514721),(1148,176478126571608),(1149,176478126571600),(1150,29319845686888028321480733),(1151,3481935),(1152,184171419263014),(1153,3449143),(1154,157786428899408),(1155,436899746758737942),(1156,1134987379708313724),(1157,8539496118570289373311757392994342),(1158,1040432131049119914),(1159,3579082729848245289008),(1160,3481903),(1161,1121529913046376658),(1162,107214867234971),(1163,3383607),(1164,4464634531777360658488),(1165,238048629981232),(1166,34154552728568326877552662),(1167,12728703817006916894786),(1168,1544765462205054998),(1169,1292563883072208918),(1170,16980418780),(1171,3449175),(1172,2810143),(1173,1292581477405999126),(1174,3383639),(1175,3547158),(1176,1292563883072307222),(1177,1035929630799093894),(1178,1292563332980850710),(1179,100065961238662),(1180,139100771664029),(1181,7083946085056839680022),(1182,1116998272918667321),(1183,1040432131183337622),(1184,1139536064882999490),(1185,136351656386614),(1186,2892119),(1187,1589819052812451862),(1188,626471110645366714848679313447),(1189,1116998272918749241),(1190,869298643810304046),(1191,7121294495598213537916),(1192,14315123807345938333762),(1193,7121285487298574753916),(1194,16980418748),(1195,480377561656164984347566645382),(1196,227056064061520),(1197,1139547611231617208),(1198,16912957526),(1199,869297544769192109),(1200,133606032556210),(1201,16309330098),(1202,1139516821147631770),(1203,846779546229497995),(1204,103366643826827),(1205,194067023913002),(1206,6899852479376994861102),(1207,102816149790886),(1208,129755929600175),(1209,23690084422),(1210,1085473625686343855),(1211,1139547611231699122),(1212,103366643630131),(1213,111230030526305587991805976),(1214,133606502359210),(1215,292766964349526054),(1216,3383631),(1217,62128917250122),(1218,9298280537558256320614),(1219,1121524407836917846),(1220,1139547611231748312),(1221,2744607),(1222,3473430),(1223,1139543210634641553),(1224,48384350666774),(1225,125899987533846),(1226,1044962120432017583),(1227,1040432130981970062),(1228,1134992872366907451),(1229,8929061886975671803965),(1230,15503745190),(1231,13208413754460270542886),(1232,35737886392342),(1233,9335137994166119268546),(1234,614054529363309102598229131288),(1235,783706608773414958),(1236,16309330130),(1237,842269899086766219),(1238,74962293209726508034556072),(1239,1035930179346415643),(1240,16711983288),(1241,842274297670213779),(1242,132505715417264),(1243,3481969),(1244,103366643654795),(1245,13557538989),(1246,1116994424628682904),(1247,1441187618644942865),(1248,1116998273120780461),(1249,103366642786347),(1250,6567734513308464062525),(1251,226503757889592),(1252,170977212579878),(1253,2028448957264014187361744988487686),(1254,16616688732437931827063051094646210566),(1255,1896143544348737592),(1256,13872496542762679066649),(1257,292766964349526058),(1258,1135028616360984765),(1259,1116976274834137143),(1260,1540287703315832914),(1261,102814672461867),(1262,13872496542762075086873),(1263,13208332681418425950255),(1264,1085497266260017296),(1265,15167774859),(1266,1441218405574565936),(1267,139104396001450),(1268,1508768004556062768),(1269,11807055738833969094712),(1270,139104597450972),(1271,1116999922856960055),(1272,2398346976349900914710),(1273,1139516821281767510),(1274,103915594293390),(1275,96218677321870),(1276,134706416476306),(1277,1085473625686335657),(1278,626464154967882281909660164144),(1279,1085497268072218825),(1280,9150670554525783662760),(1281,1396163716999209010),(1282,1693481561116835896),(1283,1139544860908855483),(1284,1657454966879428688),(1285,8560226104488653357120),(1286,1080959577744744497),(1287,56826413437437686773571754),(1288,1657386792259026961),(1289,9150449786876590481433),(1290,9187577559523157213353),(1291,1085497268072095913),(1292,13872496542762007986201),(1293,136903694680169),(1294,5111783787408652626005325860470984),(1295,233649442512938),(1296,69519986937908557633470598),(1297,274752016621166614),(1298,1139540462862344379),(1299,9039755842973612908600),(1300,1094477526070509718),(1301,1094477526070542490),(1302,869297544030929050),(1303,139104060407869),(1304,1094477525197996179),(1305,14564253830),(1306,3023201),(1307,1585320401323089945),(1308,136905573990569),(1309,396364601467551766),(1310,157786428899416),(1311,851278746333962378),(1312,157236001456153),(1313,1094498968359362743),(1314,511844165317221230834765295247666440470566),(1315,134156727935186),(1316,30790016974870),(1317,1441220604597829661),(1318,396364601467551769),(1319,2343067),(1320,73449401725068867966050438),(1321,1121528813870252208),(1322,100067102228534),(1323,3579064714900986707990),(1324,931027632500442595834974445593),(1325,53332220182554),(1326,53332219740177),(1327,157234122432534),(1328,436896997308579865),(1329,16980394189),(1330,1099011914909311159),(1331,19193847863),(1332,15167996043),(1333,1585333595798167632),(1334,3579060207452397428761),(1335,436897547735875654),(1336,4464634531777360658457),(1337,1094477526070411403),(1338,73451135633387870084259879),(1339,3579082729849721765910),(1340,9298240001318688735419),(1341,2809878),(1342,48384350765078),(1343,1657386792527921249),(1344,396364600662245398),(1345,396364600662482970),(1346,1085494518957400233),(1347,76473745663674071266115768),(1348,193522167455817),(1349,36574175493948582075834438),(1350,19194404886),(1351,1085497266327126161),(1352,4464634540575601393744),(1353,842273746773524627),(1354,103366643785882),(1355,106115422855322),(1356,123314123386402266510065730),(1357,3514711),(1358,9335169527061703000269),(1359,1139547611231781084),(1360,4612122915974116999197),(1361,194068164870200),(1362,1121523315305160857),(1363,157236001693722),(1364,8966144556550051135682),(1365,4169450606599229489222),(1366,139104395952316),(1367,193521630584924),(1368,193528609906780),(1369,1657386792527863856),(1370,8486331036855090659496),(1371,13872496536163193389109),(1372,1589832797848731696),(1373,2515308503280075497729613917339700),(1374,96768768458891),(1375,824256049930616982),(1376,8523413676186859257991),(1377,1121523315976634537),(1378,1044962122311065769),(1379,226505905635416),(1380,76473745663678469782438082),(1381,1044962122311205058),(1382,53332488568849),(1383,10201538649),(1384,37783396492985339442855992),(1385,129755929600173),(1386,5369282586),(1387,53332220182598),(1388,463924093839401040),(1389,22415990864),(1390,193528878342224),(1391,626472924513747514806054297794),(1392,9187577558973266985127),(1393,56630687957018),(1394,139104530301141),(1395,30790016974873),(1396,11806425149669825175577),(1397,101167352135815),(1398,1121530462130938039),(1399,116560246309013),(1400,157784281153592),(1401,15168258157),(1402,13209463093723203682342),(1403,1135039062661112010),(1404,132506319167658),(1405,7158129430352400441490),(1406,1121502422705299632),(1407,66526292623385),(1408,931027632943218496799532130360),(1409,103674724075314193145274424),(1410,7626953570371634206016490371997718),(1411,86749319824808420141703193),(1412,1121528813869989969),(1413,1441253593973268509),(1414,596757225045801650684908077250),(1415,132506721845421),(1416,103366642786331),(1417,1139543211641413819),(1418,1094477526137757862),(1419,103366643826845),(1420,76473745654662473696542925),(1421,3579064714901121007638),(1422,120960373448843),(1423,1085494518957547718),(1424,132506990485703),(1425,132506990485680),(1426,1085495067505336465),(1427,76171477315283916290687186),(1428,133606502359242),(1429,1094478076094660755),(1430,183624683593798),(1431,139102986281117),(1432,1121523865061171369),(1433,1139543212379734217),(1434,1026942224498704541),(1435,12212194982943049449538),(1436,1067477921022230682),(1437,183625354764368),(1438,193521630584920),(1439,596756015861709604625290117296),(1440,4464548965583463874585),(1441,1121523865061089449),(1442,846844682865367743344960528406),(1443,8929061901822569136274),(1444,138554908754137),(1445,508960090113105945),(1446,76171514204269011489194167),(1447,136905573728345),(1448,75264524651118265860980930),(1449,183625354764362),(1450,1044962122311344322),(1451,1139547611097399465),(1452,9187505488733100589209),(1453,157233988427815),(1454,1089974476467519658),(1455,139102986518701),(1456,139104395853929),(1457,1121523865061171353),(1458,76473598085222827482857642),(1459,139102986395821),(1460,2343063),(1461,1612413468148555814),(1462,132506721845329),(1463,14564253847),(1464,1657452763560935472),(1465,132506990280785),(1466,103366643826861),(1467,1094478076094898349),(1468,139104597278893),(1469,11437526291494759424041),(1470,1094478076094898330),(1471,247605539200120032794440384522),(1472,103366643630219),(1473,846779546028163211),(1474,233657696911407),(1475,4612122915974116933661),(1476,9150404751430072582169),(1477,102816284008602),(1478,133606166577322),(1479,1932106369059192849),(1480,102266796220470),(1481,15089733922307694616582),(1482,117269494144196338226946082),(1483,122105197422654854925770786),(1484,1049465169229701263),(1485,8296297846092851304669252933771298),(1486,1139516821147680944),(1487,8117513259411135201297),(1488,133605831155925),(1489,1049435481946013865),(1490,792729753027223687),(1491,103366643802266),(1492,133056343654570),(1493,133606166700245),(1494,1085463729074946190),(1495,48384350666777),(1496,8966158076695654531266),(1497,73450582312183234219262006),(1498,1040428282691272873),(1499,7121294495598012334134),(1500,103366643761299),(1501,166037463367727),(1502,238055474987055),(1503,1657454962584191024),(1504,571996609764109550677930729494),(1505,8929066404873044705419),(1506,114912589840528),(1507,9335137999111773880406),(1508,873796744135131270),(1509,8966135548799832473746),(1510,1504258906900848657),(1511,1040432681274695830),(1512,7158124910807975280774),(1513,1135039063399309484),(1514,139103052677148),(1515,15369437304),(1516,1085473625619234989),(1517,7158142941701373878410),(1518,134706416558269),(1519,9298240001317547622554),(1520,127008760782983),(1521,851216066922537002),(1522,1035927976296177703),(1523,1121528813870399654),(1524,1360178899908419626),(1525,170157800514327138535910310766060564185122),(1526,1139531665762648237),(1527,1139547611231699126),(1528,138554572750960),(1529,62127104802833),(1530,138551350526011),(1531,138548129259536),(1532,16912220219),(1533,508942495779250198),(1534,56630755123225),(1535,1080990364607578200),(1536,1540279456911474743),(1537,702630267789516861),(1538,16912957536),(1539,47832514355250),(1540,183626025934922),(1541,12323506031599903498314),(1542,12323506031598896865354),(1543,1026926829792256135),(1544,68915929924027608517173394),(1545,1026917483809177768),(1546,6346450169261141868678),(1547,7158183480145401471146),(1548,7158183480145401471149),(1549,480377259350914093897645138054),(1550,1139547061408456877),(1551,1139547061408858300),(1552,105564660367424),(1553,824256600088977543),(1554,1135043461848514738),(1555,193520556802065),(1556,102816283992218),(1557,1116998273120755879),(1558,127008760971398),(1559,133606166544550),(1560,126456722677824),(1561,133606233923750),(1562,101716571013289),(1563,127008760971335),(1564,1860043827621675046),(1565,9335142475223409205418),(1566,9335169527058145845419),(1567,96218878623886),(1568,9335169526511208620205),(1569,139103389049005),(1570,139103388950701),(1571,842269349196808334),(1572,139104396050608),(1573,9187505475537685807239),(1574,193520556769297),(1575,846779545893945483),(1576,9298248963432396005392),(1577,1139547611231781052),(1578,124258371461295),(1579,102816753770665),(1580,9298276039463032807571),(1581,1040455770549117063),(1582,76169411027713642202366106),(1583,788223404620783751),(1584,58639691477384140665700490),(1585,9335115476166841483452),(1586,9335079431976256905387),(1587,132506319184045),(1588,596756620582720688440323932307),(1589,9150688559029829476539),(1590,623997044361407791260415492263),(1591,13577348635934797389872),(1592,111225640025577860217970735),(1593,1121528814205984944),(1594,9335174003719671251113),(1595,139104597450940),(1596,72846193301957052991029393),(1597,1121529913381609641),(1598,97025631923314147166126128),(1599,75264229494205887253414082),(1600,9187564022332975931565),(1601,9150404799260976144438),(1602,74959009283906837427200087),(1603,1121523865061171383),(1604,125906430140503),(1605,74960522106096258035064984),(1606,16644243545),(1607,8892267496166158303278),(1608,134704335896755),(1609,1089954680358510679),(1610,1139516820946280621),(1611,9150449805020680085568),(1612,1360143716006092842),(1613,128104850071694),(1614,127555698098265),(1615,16711983256),(1616,58639839069350577686372486),(1617,819740898048262171),(1618,62128917250074),(1619,702640713217220636),(1620,7158129430351393734795),(1621,1612345848116207654),(1622,16912138299),(1623,7121276478999942758446),(1624,16175112368),(1625,1135033558256771143),(1626,614091105974070521880817033383),(1627,101167351849095),(1628,9150666051479267508390),(1629,1044962119425318983),(1630,9298276032309361516649),(1631,1062973769357050028),(1632,8966180596340978229422),(1633,139104932995265),(1634,79172421288017),(1635,1135039062660710570),(1636,564559297273519852171732009094),(1637,1026926829792256142),(1638,136350985945208),(1639,96768768712870),(1640,194070715228240),(1641,1085495068780265643),(1642,9298276039463032807607),(1643,1139543211641372845),(1644,9335169527061702738093),(1645,1067456478330634413),(1646,1135043461781430389),(1647,9298276038909652959349),(1648,15235121320),(1649,68915929829445968357048454),(1650,869297544769167533),(1651,869298094524981417),(1652,1121502422705234089),(1653,13872496542763753201720),(1654,873801694353686703),(1655,138554572824763),(1656,15089733908563463725062),(1657,8412557564211637756058),(1658,1085463728873414798),(1659,564557181948496943650100715674),(1660,788223404419457159),(1661,1026926829926490257),(1662,842270998262898835),(1663,842274297670353043),(1664,1094477526137757831),(1665,8412544060559849742471),(1666,1657452763560673297),(1667,9335169500120043937965),(1668,102815746203699),(1669,4464621029226963206169),(1670,1139547609755197624),(1671,65288783485251954930679943),(1672,824254950485901447),(1673,1017916331868340363),(1674,124256693625002),(1675,1135039062660751530),(1676,74962256293718160435454127),(1677,1040432681274720431),(1678,8523422683936205406358),(1679,1040455771018829958),(1680,1022438075786420378),(1681,22416072774),(1682,1040437629345456297),(1683,7158178970498392998043),(1684,12987629351754437238876),(1685,1135044011537268920),(1686,9298280542513239957673),(1687,1022418831984132266),(1688,1121521114201645228),(1689,16617317556464519133319463504135274513),(1690,824254950418882710),(1691,846779546028318867),(1692,8412589090508742393994),(1693,68915524028100143802925194),(1694,9298276039459811459240),(1695,9335137996364001443984),(1696,1139547611097211064),(1697,42041886293352739263515781840498016430),(1698,102266125484147),(1699,6789226069126859063431),(1700,133056343523430),(1701,1139547611231748280),(1703,1139516821147631786),(1704,133053390700598),(1705,1139544861982597307),(1706,12215058455),(1707,139103053217936),(1708,11544100960),(1709,102264782405655),(1710,68915118154680230455853072),(1711,126455381295206),(1712,1089996465693327474),(1713,463901001410535446),(1714,9150620988537844391975),(1715,62128917282838),(1716,14351864159359312551942),(1717,1396163716999208998),(1718,74962256293718159898493070),(1719,176477455179802),(1720,1441214007528095791),(1721,1441187618913443865),(1722,6530935625496191361120),(1723,8412544060559849627783),(1724,1121502422369714342),(1725,1121523315305357481),(1726,16241131579),(1727,16241369184),(1728,16913416288),(1729,292764765258956817),(1730,6442901527),(1731,16711983320),(1732,138555110088899),(1733,1099011913835569335),(1734,1139543210836107409),(1735,792729753027199111),(1736,869278846493876251),(1737,16241369174),(1738,2535600817311252396811032652480546),(1739,122408351372412926619615298),(1740,139100771704989),(1741,9335137994164575633584),(1742,760208341633376096142681461848345097184805923440791265314),(1743,555401974442492904691687169419960656797762),(1744,16913416278),(1745,97318524297302),(1746,123315045737123898500644930),(1747,1040432681274515591),(1748,837770698042949747),(1749,842258352268427350),(1750,123617129618052973334986786),(1751,69823878815972524104892582),(1752,11843372707403870634032),(1753,16241049659),(1754,127008827424827),(1755,106112603570204),(1756,14351864157160289263626),(1757,127008760971407),(1758,702630267856855126),(1759,3579439765654470797188003737521231648277200930),(1760,13209463093723271061542),(1761,1121530463808970936),(1762,9187573050422146203734),(1763,85767678812187),(1764,132503030849622),(1765,15839371434),(1766,16174915754),(1767,1657386792259166225),(1768,1396207697397170198),(1769,869296444452053078),(1770,1139543209493790806),(1771,1139547611231740086),(1772,1139514620849135702),(1773,35738154893338),(1774,1139543212379472041),(1776,1085464828720808022),(1777,1010195645752699359689353789506),(1778,193528610037857),(1779,1693488165703065656),(1781,3383322),(1782,2629658),(1783,21542428701),(1784,35738087718941),(1785,35738154827802),(1786,227053110976534),(1787,76473745663674070997680281),(1788,139104127090774),(1789,76473450484243694521696432),(1790,76473450448211047400054960),(1791,76473450484243692709707952),(1792,34155733486830477644267549),(1793,134156727853234),(1794,1139547611097522352),(1795,176479200354396),(1796,16241868886),(1797,626472924403071551762119073945),(1798,76473450448196203590320301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082594,get4 s2082594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa3c12e80ff0049 0x190c48186a705ca 0x1f9c64c861b0c3a 0xa3a012c1650eca) (w 0x12bc356863b1b72 0x36b42e786a3028e 0xab401281b1035e 0x1dd412d809f054a)) (q (w 0x1d9440387e702ca 0x2574025878d0f4e 0x1efc2cf881104aa 0x27e0ff878c804b) (w 0xb1c07981330175 0x2f443d80370722 0x274414684c10e3e 0x187443889030b02))) (q (q (w 0xd941c687a7013e 0x1fa4404849514c6 0x12c04f425b9016 0x100412d8285118e) (w 0x15542ad84190aba 0x1e9c12c82e105be 0x1254402895d0096 0x1efc2cf880f1016)) (q (w 0xa942e7409f84aa 0x18ec09782891b72 0x86c6048675115e 0x2e344f3839b101a) (w 0x85c0d681b105c6 0x201c3f381fd03fe 0x203c24a88050eca 0x3644172412f8b3e)))) (q (q (q (w 0x3346aa80c9139a 0x2dec144828f054a 0x186c30e86431206 0x201c3f3809f025e) (w 0x25743c687a70eca 0x9440582551022 0x298c4a4804b0f7e 0x203c012880b092a)) (q (w 0x1efc3f488090b3e 0xe6c604402592ba 0xb244f985e4813f 0x13f435d8a7e825f) (w 0xe5c2578ac910a6 0x4bc4ad8d4b0982 0x375c248880b02ca 0x20342cf880f17de))) (q (q (w 0x1fa440480251986 0x12c3c687a70f7e 0x9612a880512ba 0x6be0eb81af03f1) (w 0x6c629e87751b81 0x170a10bc0b104d5 0x86e4a083650ada 0x11fc35d8aad0c69)) (q (w 0xc040d7873f10fa 0x6be17b81d703be 0x22643678ab71489 0x75e1448637122e) (w 0x6c435685df03fd 0x6bc0eb8dad0d46 0x1d9440381650eea 0x6be40785a30f4e))))) (q (q (q (q (w 0x236c0b0838f0435 0x6bc405849514c6 0x12c3c687e91012 0xbdc12a880512ba) (w 0x203c01282db05b2 0x74a025c7bf0b3e 0x12c408812f150e 0x9417b859f101e)) (q (w 0x1efc3f4880904aa 0x141c29b402592ba 0x12542b68dae8097 0x90c1248766825f) (w 0x6c620d8b3e835f 0x30b20ebc8c503f5 0xb0c3b341df892a 0x27e04f84f68437))) (q (q (w 0x112212ac1bb09ed 0x13da12dc6050d12 0x2d4212ec1e103da 0xa1629b85390a2e) (w 0xa14152c3eb18f1 0x21f45dd829c855b 0xcc44778649017a 0x92c122876685bf)) (q (w 0xa6402d8bda8603 0x31821b8c17b179e 0x192a1c8ccb511aa 0x32d410443fb8472) (w 0x1d9c224c2330376 0x941fd88090a0e 0xe442248de087f7 0x943f488090a0e)))) (q (q (q (w 0x112602d8c608723 0x257440683fb0721 0x12342348b788723 0xbf4197865111ee) (w 0x162c1e885c90e7e 0x2f1c29a85371646 0x1fa4150821b1b92 0x1e121fdc0250f7e)) (q (w 0x256c24b85178d16 0xa6c05e889d0866 0x23d439f8c6901f6 0x318463181791bb2) (w 0x235459183d109b6 0x37241b8804b1892 0x1efc3f488090a0e 0xe4440683fb004a))) (q (q (w 0xe464ae87d5100a 0x7a437e83e918f9 0xccc0d087670462 0xfee40282a10422) (w 0x1d9c28781bb013d 0xf74441871f0582 0x27e15080251302 0x89417c85d71b3d)) (q (w 0xccc19785870452 0x192434786bb0d9e 0x1f9c40584c3013e 0x20143df8765100e) (w 0x27e40882a10b46 0x1d9c0d38db511cd 0x27c0bd82090376 0x27e01283fb0f7e)))))) (q (q (q (q (q (w 0x1f52112c0d311e9 0x1e341c8895d013e 0x12243078026813f 0xad415982fb0bda) (w 0x1b0c43583330662 0xf742be852b10a6 0xa0c3df8765100e 0x1e42013c4c3004a)) (q (w 0x36740a386a30a7e 0x202c013859f07ba 0x1efc3b288070fce 0x9e40880250506) (w 0x9c1b88db51a31 0x1e3440287bf0fd2 0x27c2d1851d004a 0x1e341c8895d0faa))) (q (q (w 0x13dc22c8a9e804f 0x31f204fc50f0376 0x8440f4833307ba 0x27c24b817b0412) (w 0x86c28781bb09ea 0x13fa114c0250542 0xbee4ad8d4b072e 0xfee28e87bf1b66)) (q (w 0x352c0e983970901 0x6ec3b3448992b6 0x13fe106820b02da 0x5b41028df909e9) (w 0x13fc3f489e318c2 0x15a4570844889ff 0x1fa41fd84ff092e 0xfee11480250a3a)))) (q (q (q (w 0x5ec138809f1b89 0x94402822907f6 0x8a62198a1a813f 0x1e341c8809f004d) (w 0x2b12013c95d0faa 0xe9c1e5409f834e 0x123c221843f08ea 0x19444c088f7091a)) (q (w 0xc8c19881130c92 0x201440387e705ee 0xf444ae85a30faa 0x11a447e8bd48723) (w 0x23841e883910b8a 0x20143df8767034a 0x8444ae85070faa 0x1cfc1ef88fc87f7))) (q (q (w 0x171437e846908fe 0x8441fd81e9048a 0x141c3ea88050f7e 0x8741c843fb92ba) (w 0x15b41b283eb0dfa 0x318c191848113da 0x12c4d68b2302b2 0x20443f4880907f6)) (q (w 0x9c4ae85070faa 0xfee0f18cd88723 0x279c27980630396 0x9c0fb8391092e) (w 0x27fa031c95d0a0e 0x78c631439187da 0x25f46ee8b230ece 0x141c3f488091982))))) (q (q (q (q (w 0x7dc3df80631b66 0x22f2031c95d004e 0xbdc198864f136e 0x9c3ea821f100a) (w 0x380439f44ff8986 0x7ea29fc46908fe 0x177c19885c985b6 0x13f463886c310d6)) (q (w 0x87c27f853f0b8a 0x20144ae80270f7e 0x2034408880b0faa 0xf740ea44ff80c6) (w 0x201c3f3864910fa 0x170c286812e83ab 0xbf439f84810b8a 0xe3c0ea833105ee))) (q (q (w 0x1fa4404876702ea 0x125410f85a30f7e 0xf9c6f1412f804a 0x15f42458b9b07c6) (w 0x21f423488f70c92 0x78c0fc85c50c42 0x32e44be8161035a 0x125409781590a1e)) (q (w 0x1efc3b288070fce 0x36cc406821f1022 0x20143df806309fe 0x18e013895d0faa) (w 0x4be26883ed0a71 0xf440eac1e90095 0x23dc4ad848d0436 0xcc448786510866)))) (q (q (q (w 0x314c54f82f708d2 0x1efc6d98507004a 0xe3e1f5878483f3 0x8740258b230dfa) (w 0x202428381f90422 0x2a7a0fcc8050fd2 0x243c292846909fa 0x256c6a584330982)) (q (w 0x2a7c2348aae8903 0x203c240821b0a1e 0x26dc40680250b3e 0xcc432888f70c9e) (w 0x13fe40287bf05ee 0x13fa29fc1e312f9 0x18c0fc880d043e 0x13fe4ae80270faa))) (q (q (w 0x167c4db8481101d 0x36ca240c3310c9e 0x120417e873f0912 0x1efc3f488090436) (w 0x1efc03f8025100a 0x13fc0fc880d043e 0x9c3ea895d00c6 0x13542278598804f)) (q (w 0x99c4434063858a 0x7e60b6827080ff 0x12060b080bd0539 0x17412e44ff825a) (w 0x183e33c85348bcb 0x186e3f088d10f65 0x18ce3f2821d03f5 0x1edc31ac2ab065d))))))) (q (q (q (q (q (q (w 0x169c48c465d8fca 0x1a261ef88aa8cf3 0xbcc0b8831514a9 0x2cec0e287af0412) (w 0x22bc4c08a6707be 0x1ba2350c69b0d1e 0x1a8462647758982 0x220e42a86888d43)) (q (w 0x42c350488794ce 0xa9c11181528d43 0x88e19783310546 0xc142eb8227070d) (w 0x36946cb82230612 0x21543478649091a 0x211c1ef822394ce 0x1ff4416877b0fc6))) (q (q (w 0x1a8421c84371286 0x8744f24227827a 0xcc44ed81fa8d43 0x123c34d886b0bbe) (w 0x1e8410e88ab87be 0x2faa45ec8870216 0x23bc1f282a3054e 0xf9606882231342)) (q (w 0x1dec3f18847043a 0x10d44a187fd105a 0x64445e8439086e 0x246a113c13d044e) (w 0x123c179869b05ee 0x42c10883df038a 0x22aa462c8870f42 0x64444387a10216)))) (q (q (q (w 0x211a455c211118a 0x20b43bd87e307ca 0x10dc21a89430ffa 0x89c10888ab0872) (w 0x6dc03c4227827a 0xd1c455ccf307cb 0xa6c14e8d3502f2 0x4ac09680f5017a)) (q (w 0x6b45f443479366 0x3d405e82f3053a 0xcc4095812d05ee 0x231643585df115e) (w 0x17cc3b687ef0009 0x70c69a810119e6 0x2f406780cb008e 0xb5c095812d068e))) (q (q (w 0x1db6441810b0226 0x1fbe462869b1899 0x1db63b68191043a 0x34743f081bf1719) (w 0x1f742cd839b017a 0x26045e683cb025a 0x123c34d868f115e 0x1db63b687db07be)) (q (w 0x220e00681790891 0x70c0838cf700b5 0x231e41988831212 0x1a6c46dc167091d) (w 0x231c0c8821d118a 0x1db64d9876d0fca 0xd1c3cdc1c30f35 0x30845b48d34868f))))) (q (q (q (q (w 0xd1c17b81e90662 0x313434d886b115e 0x2f447743478422 0x1e6c67982f71a6a) (w 0x33ca463c1c3020e 0x1fba473c24f03c2 0x1db41a381910422 0x23f62cd87e08fdf)) (q (w 0x42c4738199162a 0xd1c3f787db0fca 0x41c67943478eda 0x112434f816d0386) (w 0x23ba3b6c7ff1106 0x12341e684290b5e 0x231433a869b07be 0x32243b68191043a))) (q (q (w 0x231c34f476d8872 0x1fbe10889b31172 0xf3441c83670979 0x6940cc83df1676) (w 0x231433a810b11ce 0x1db410887ef0322 0x10e464487e3108e 0x4f411389b3068e)) (q (w 0xcbc2d9848a8edb 0x192434785b38b06 0x1fbe2fd885510e2 0x23dc32486cf0b65) (w 0x299a2d9c639122e 0x1bd448dc2ab0fde 0x252621c86f90e1a 0x166c05e88b70e11)))) (q (q (q (w 0x22de34d88af025a 0x273658a859b0e11 0x33cc0f38d031ab9 0x14dc29c89cd033e) (w 0x123c1e883dd0e0e 0x22de0858703116e 0x1c0c45c88c70031 0x2732463c2111366)) (q (w 0x231c08588e70332 0x1be4381813d116e 0x10e44a488b79366 0x1db63b6870d0e16) (w 0x89c463c9490e15 0x2f4462c882a844f 0x34ec568815f19c2 0x337c1ef88849293))) (q (q (w 0x82451481b7139b 0x8140e1894893b7 0xbc417a82f7062a 0xa844ed829102f2) (w 0x8cc41e49498216 0x276e5498a290d2e 0x5e4100810905e9 0x232c2af89db0522)) (q (w 0x194443888f70b06 0xb5c10883330c9a 0x122a084c9490542 0x23dc4a4c5830b4e) (w 0xccc326865110e2 0xa840848191043a 0xc545074109827a 0xa7a4edcc13036e)))))) (q (q (q (q (q (w 0x5400580110292 0x19424f2c07902be 0x8cc1998841171e 0x20cc15089db0422) (w 0xf44473853893b7 0x123c07a84c11082 0x23dc09585871196 0x1934328885510e2)) (q (w 0x64410e83330c92 0x42441989e513b6 0x42609e82a10872 0x6dc473c10b19e5) (w 0x33cc0f2812293b7 0x215409580f5148b 0x64410e83330c92 0x20bc666831513b6))) (q (q (w 0x276e09e82a10212 0x42c522c3151489 0x276c3ed8c21150f 0x33544e649db827a) (w 0xa846668ce10872 0x3a407289da939b 0x276e3b682270582 0x1c0c4f28a870279)) (q (w 0x3a411382c113b6 0x1d5a113c76d01ca 0x2ee462f876d80de 0x276e11b81c50416) (w 0x276c15587ef154d 0x276e21c8ba701ea 0x2a9c2458115065d 0x245c2ee88f70c92)))) (q (q (q (w 0x28140d54a878c72 0x35ac2fd816110e2 0x1d3c1558a8714ce 0xfc19389db0f6e) (w 0x276e21c8159046e 0x28165538b110515 0x34415587ef0b66 0x2a4e21c832714aa)) (q (w 0x434518859b0f65 0x233a55bc2ab0eae 0x964568861b1b12 0x293c17982f505ee) (w 0x58455b87ef0b66 0x82c104807100de 0x10e45498231036e 0xbd40f183268b67))) (q (q (w 0x14e4420461b85e2 0xccc26085210422 0xf4443886490b0e 0x4a444e85fb10aa) (w 0x192442a8a669527 0xbc417b865d156f 0xa2c12c8a9301ea 0x1d3c15580d1150e)) (q (w 0x276c2d98ac58f6e 0x22bc53345b38872 0x122c568c69b13b7 0x211c23987b51623) (w 0x8dc1938cec96a3 0x3ca5bdc7ff02b2 0x21434f8bc90146 0x3334623807100de))))) (q (q (q (q (w 0x2dec3ff81310c36 0x16cc3a68b510866 0x225a5bdc2270262 0x3d408c81d9075a) (w 0x1a3c198848d16f6 0x17e442a85f50c92 0x1ff415382a314ce 0x11cc3da877b105a)) (q (w 0x10d421b88470616 0x4c42d9874d16a2 0x2adc52541d9844e 0x1d343da81d916a3) (w 0x89c09885b3108e 0x2c462398b1083b3 0x1f8c39c87a10872 0x3e42e94b7b8fca))) (q (q (w 0x4b409580cf0196 0x1a6c0a98b8f915e 0x122c10c82130566 0x11cc5c38b9b9542) (w 0x1eac3aa87a30e6a 0x17cc0804bbb8872 0x1fbc0964005800a 0x10e448d8bba8203)) (q (w 0x3d412c861a8be7 0x2a1c549891b8516 0x17cc5624a8781a2 0x166c2b24a938872) (w 0x197c36583ab0b6a 0xa9c1518b970bae 0xcc42468a4b0426 0x215437386490d1e)))) (q (q (q (w 0x10dc21a8a670bf2 0x1ed4239830b1622 0x20b43bd88470e9a 0x7640c88a930ffa) (w 0x766113813116f6 0x1e42b2c10f05e9 0x83c105816d0462 0x1a74365c1c300de)) (q (w 0x16c33d4a938e8a 0x1bc6234ac5962a 0x186c13286970cf6 0x166c562816d149e) (w 0x122c108869b115e 0x26cc5498473170e 0x1b2c4844a939172 0x26cc21c8a931066))) (q (q (w 0x2f454646cb9172 0xa6c17a8855151b 0x8c419880790c92 0x83c105816d0422) (w 0x1a7c18581c300de 0x1b2c41788470e9a 0x1d2a365c9b31172 0x2b161328a938b36)) (q (w 0x6b430f4b118c36 0x5845e3c0bd1777 0x2f4614c829b05ea 0x2a4a562c191158a) (w 0x2b14087869d1a02 0x19ea562c6cb1366 0x56424983271702 0x12d4425829c9703)))))))) (q (q (q (q (q (q (q (w 0x13dc4d68535069e 0x1e428581bf15f2 0x994415883d1702 0x166c527861b1366) (w 0x84410f869b115e 0x2b142398b870916 0x1b2e21c86cb0322 0xbca425c2650c35)) (q (w 0x2f560f88ac583ce 0xbcc19383a31375 0x2be45ef4bdb8392 0x5fc0df849717d3) (w 0x354249829d00f2 0x212c30d8bdb1212 0x25ca5f5c8331366 0x25ce1b48a8907b2))) (q (q (w 0x2ea25f5c6cb17d5 0xa6c14e82ed02fe 0x11944848d0101aa 0x26cc3658beb021e) (w 0x340453981488d97 0x210a5d4c7ff162a 0x26cc5d48beb8b36 0x2ea609886cb108e)) (q (w 0x2c54680810f0291 0x211c5d48beb0ffe 0x1b2e4d981310d96 0x186a5d4c26511f9) (w 0x22bc5d4829b151a 0x11cc21c848b0d36 0x1b2c3f187e50e72 0x89c09881d90d97)))) (q (q (q (w 0x1fbc533873483b3 0x2a3615084391542 0x2a345278aa11621 0x2a3621c82a10fde) (w 0x157c3f084631b15 0x1a4c43885830aba 0x11cc5d4848b0c36 0xa84546873916f6)) (q (w 0xa845434a8d8872 0x2a1e3a787e50872 0x21ac19782f71529 0x2f5429b4b118d36) (w 0xf441ee8841048a 0x2c463f28b11091e 0x14e426086e90255 0xf441ee8841048a))) (q (q (w 0x2c4407a8889091e 0x2a1c3db82c113ca 0xa8421c8a8d1066 0x2a1e53387b48dd3) (w 0x2fac1328a4f0c35 0x292c3248855150e 0x1ba43f188470e9a 0x4c40ec82a101ca)) (q (w 0x96460341d9844e 0x2a3655b832e844f 0x301c12c82f105ee 0x1f5c3d4894b0216) (w 0x58410e88e49623 0xa6c14c896d017a 0x356416084931366 0x313617a82f1062a))))) (q (q (q (q (w 0x42c3eb86ff0d92 0x4f40ec88211622 0x245c48d8aa698b3 0x344525864910aa) (w 0x1f5c3a087a91296 0x1b2430d491b9042 0x43c3b54c619042 0x31a64d9829b01aa)) (q (w 0xbba638c8210d92 0x1b240df84651376 0x318463882c11ab2 0x208462c81311236) (w 0x136c3d841d983b2 0xf7c37a4c5994aa 0x1bd41158c5898c3 0xd041a2843098e3))) (q (q (w 0x5140a0828e98f3 0x32660e281908283 0x31c462c8db10661 0x8744e94c7198c2) (w 0x1bd40e28191196b 0x337e5338cc1835a 0x1c040e2821d0321 0xc5cb8c988e03)) (q (w 0x365c4a8867707fa 0x123c237846b06fa 0x31e42458c01085e 0x1c0419782a301a2) (w 0xeac28140038662 0x16d424681db0a3e 0xeae1098c9883b7 0x36941d581410bad)))) (q (q (q (w 0x10d42ca855d03b6 0x1c040018433086e 0xcc4197818f0546 0x249c324868f18f2) (w 0x17ec42a86e71206 0x33040688cdf0bf2 0xbd417882f70b36 0x63e26d85388283)) (q (w 0xc1e88209141a 0xcc4108859b091e 0x136c4b78a0c8007 0x84400184330b32) (w 0x1a3c147833102c2 0x215448189270c92 0x1e453380d10bf6 0x2a52001c2591362))) (q (q (w 0xe00183ab862a 0x2f7c345834b16b1 0x164c2cc854d09f6 0x3304179831518e2) (w 0x5044d880030f66 0xf7c38340038b36 0x166426084db0a4a 0x1234245832b0866)) (q (w 0x240c4db868f0516 0x299c2fd85fd10aa 0x21ac4df43fd81a2 0x18fc34d81910572) (w 0x3184301848d038a 0xff43d587550dea 0x299a15cc5790312 0x6fc03c43fd83ae)))))) (q (q (q (q (q (w 0x16b417982b90a07 0xbdc18483050b5e 0x9644d880db0006 0x42c0ec81310282) (w 0x3444988aa68283 0x192406885cc8a3f 0xbdc18a832f14aa 0x1e41b0806a8a4b)) (q (w 0xbcc09181e500aa 0x29520f2c2590a4a 0xbdc18a832f156e 0x3a408581e505e2) (w 0x7640a082a1059a 0x191418641418262 0x153426d8cc6861b 0xff2292c5950b32))) (q (q (w 0x373c4c243fd843a 0x123c21985990982 0x26dc47f868f1676 0x59c53385fd10aa) (w 0x1edc098870d03b2 0xc5417845cd8282 0xb3407481e50f02 0x50408585cd0542)) (q (w 0x1e2074c13103b2 0x291403c41418466 0x39c075829d033e 0xb144d885950b26) (w 0x124c522800a81d7 0xbcc02a812283cb 0x82450688ee80ab 0x69426d829d017a)))) (q (q (q (w 0xc541738079033e 0x7940a6805505ee 0x2d241ab80b70b32 0x4c413280eb072a) (w 0x15616289b31362 0x16640cf80111829 0xa6418a80e701aa 0x15417a82f10536)) (q (w 0xb144d989b10216 0x2bba05bc0e903b2 0x3a62ca80f30ad6 0x13da075c495076d) (w 0x17365ac81e58a22 0x1654301c54d09f5 0x1e400689b10b9a 0x9bc23282ed1362))) (q (q (w 0x56429245cd815a 0x19161518b968c7f 0x1cd432f89f10662 0x11ac2d787430e5e) (w 0x10bc245837d08e6 0xd1449386490d1e 0x227451d85fb10aa 0x14243d847018252)) (q (w 0x1cd45c384f7043e 0x2d641d2870101a2 0x317c0c8863f0866 0x9644d880f50b9a) (w 0x2b4137846505da 0x53c27d43a5801a 0x2b417683a50b9b 0x2dc09e810f08ca))))) (q (q (q (q (w 0x11944dd43a583b2 0x3ca31fc2ef064e 0x29fc3a447018866 0x76a498c30b0b5a) (w 0xcc451dc5b5093a 0x166426084db1262 0x122c2198437086a 0x26dc324868f18f2)) (q (w 0x17f442a86e7124e 0x34455385f90bf6 0x1ec462c860e9263 0x6444e98211043e) (w 0x24c439a830b038a 0x6b44d881bf0016 0x1a9c1b689de9263 0x12542fd81910e8e))) (q (q (w 0x11cc39a8aa7038a 0x1574248834f1262 0x24c62ad8557029e 0x92c55bc4db0c1d) (w 0x1a5c1ee883d17bf 0x34400681bf120e 0x1d2c3d9867b08e6 0x118c08689310b36)) (q (w 0x26c407a863f00be 0x2dc09e81d9074a 0x10cc4c28598874b 0x3a2498c48b155e) (w 0x12e425f8589006a 0x16c44c24c158a9a 0x30542ca85930866 0x33e40c881651076)))) (q (q (q (w 0x964176828f02c2 0x6322d8c03d01ea 0xf641e9843506da 0x241c2458aaf1262) (w 0x63641888010af2 0x241e0db821f0321 0x10dc60ac65f0c11 0x3166418880105ae)) (q (w 0x10bc1ee836d1309 0x31662cc8c59113a 0x12f43c981770f01 0xf741b38cb31082) (w 0x16245ac889d085e 0x11b42388c590866 0x156c2ab8491031a 0x1d3c4d8853d0b62))) (q (q (w 0x1a9c493890301a2 0x2a9c42a868f0bf6 0xc9a0c6c00d01ea 0x6aa2d8c2ef1376) (w 0x594108821f130a 0x1e040ff81fb02c2 0x6b40e281bf0322 0x2a9c2fe89110c7e)) (q (w 0x63413780f50f6e 0x118c0868909007a 0x7641d287b7021e 0x1d220c6c0b7027a) (w 0xbdc15682ef120e 0xd3c670856b0422 0x155c5258333065e 0x215412c86490ab6))))))) (q (q (q (q (q (q (w 0xe964d48aa70a3e 0x1cd43c9cded1495 0x3d423183a5120f 0x19245258a92874b) (w 0xe944838aa710aa 0x31cc41d43a581ea 0x64410f81651082 0xbdc17781b703ce)) (q (w 0x35ac199832f0422 0x215412c89030c92 0x1e04553851f0bf6 0xa8416683a50f6e) (w 0x4f407a81d9031a 0xcac50f418d816e 0x4b452483a58bfa 0xbcc0d681c50322))) (q (q (w 0x1b4c0ed490785ee 0xf641e9843503b7 0x1a3c198848d0916 0x17e442a86e70c92) (w 0x31660e28c5c8da7 0x1b4e15186d314cd 0x1cec3a1890713e2 0x317630d825901a2)) (q (w 0x10d42ca855d1475 0xcc42458433086e 0x249c324868f18f2 0x17e42fd88550dce) (w 0x31c60f884f49477 0x299a64cc1bf05e6 0x3174660c30b1476 0x3442bc853d18bb)))) (q (q (q (w 0x166c660874a99bf 0x33e2660c0d119be 0x1dbc3a44cdf838a 0x6440b2821f0e8e) (w 0xcc40b0821119be 0x21544818649051e 0x1a74533800d0bf6 0x186c5ed825904d2)) (q (w 0x166c2d7874b01a2 0x4f40c68cc108e6 0x33060ec89b1016e 0x442679ca3b0259) (w 0x119c67bc54f0aa2 0x2f40748b59073e 0x1d5c006803d19e6 0x26c430d8bdb04d2))) (q (q (w 0x1ecc39a830b08e6 0x6340ec8cc10b36 0x1e2660c0b7027a 0xcbc3a282f7152a) (w 0xa2c48b86491496 0x1ec267cc25901a2 0x12341e883dd0e26 0x3466525865111ee)) (q (w 0x33e439a8a5508e6 0x330415082cd0c36 0x63405b81d9027a 0x33e65ac85949983) (w 0x26ec27a839f0a9a 0x26c4179832703e2 0x137c2cc4d4d8c36 0xe7c5ac83651b23))))) (q (q (q (q (w 0x26c42b5854f08ce 0x7c40f48c729b3b 0x29241d28a669b3f 0x8dc5d243a581a2) (w 0x9640688906974b 0x2abc0b2822c9b5b 0x240c347828f1262 0x23bc31285fb10aa)) (q (w 0x20c40e685ed14ce 0x34a2116c0d10efe 0x210442a84db0d1e 0x8b43c08d6714ce) (w 0x36b44f882a70546 0x1f4068861b04b2 0xbdc4bc8906845b 0x10dc1ec8a568c4b))) (q (q (w 0x2e5c477436986d2 0xc9c17981c50322 0xa9c1518153039a 0x186c12c8dad13e2) (w 0x54e068877f1062 0x54a0e6c39f16b1 0x11b423883690cbe 0x1d3c4188801045a)) (q (w 0x89c30d415381a2 0x1edc09e81530542 0x76405b818d1982 0x53401e8d0e82a7) (w 0x16541ca83570846 0x1a720c6c2c51366 0xd92483c74b1a02 0x34249800b0a22)))) (q (q (q (w 0x19ec27b844f089a 0x26c413282ed031a 0x28ea498c2c51366 0xa6c05e812908e6) (w 0x1194483830b1262 0x26cc07a813d021e 0x26ea483c59b058a 0x634179800d039a)) (q (w 0x4f45ed81bf0cf6 0x212c30d8b8100f2 0x26cc4d8859b120e 0x43c48441cd858a) (w 0xb144d9829b01aa 0x369c24b4907839a 0x43c23284fb1212 0x26cc483826505da))) (q (q (w 0x792483c1cd058a 0x1e41cf8931837e 0x634006849316b2 0x186c5ed813d1212) (w 0x26c44d981cd120e 0x76405b8153058a 0xf7c568848c816f 0x2a940f38c2082a7)) (q (w 0xe6c2198b29171a 0x2cec1e5848f0fba 0x17f442a88ff0d1e 0x166c3f083df14ce) (w 0x1e843f281310df2 0x10ba0e6c13d031b 0x30c42a68927169e 0x2e3427d85fb0542)))))) (q (q (q (q (q (w 0xbb423281290a3e 0x241e12c80d101ea 0x359c2c984db0fbd 0x35340df8c211b3a) (w 0x25e63f2873908e6 0x25e45a7c2a1180d 0x241c5ed875f001a 0x241e068825904d2)) (q (w 0x1f7461889df0321 0x124424a86a7038a 0x4a42ad85fb0b62 0x186c07a846508c6) (w 0x3442cd87e1120e 0x1f940ec87a1031a 0x2914610418d816e 0x16643af819f020e))) (q (q (w 0xa6407380e101aa 0xb144d987db0536 0x1f940ec813d1752 0x1d7a070c0b7031a) (w 0x1f84680884b021e 0x26cc07081310b36 0x2dc3f2818d058a 0x240c6e840b783b2)) (q (w 0x63610e88ee81c3 0xbd410482591ba1 0x8440c88903038a 0x299c477818d0bf6) (w 0x361409e810b0c4a 0x2dc3d487d70dfe 0x14e40448cf48b63 0x18bc57a4625838a)))) (q (q (q (w 0x20645ca816506da 0x206c525876f0546 0x84410f86a70c92 0x299c47785fb10aa) (w 0x1fb440b8769102a 0x1da640e80d10616 0x43c6938d75119d 0x9644f882a11a9a)) (q (w 0x1f5c3a0830b0fda 0x20840e2859b103a 0x1dbc31f82f48edf 0x166c3b48191038a) (w 0x16c4098874101a2 0x20843eb81d90f52 0x3543b545b1816e 0x26cc626829b020e))) (q (q (w 0x1f5c37f86c9027a 0x16c416280b71042 0x34043b5463f83b2 0x1b2430d881d021e) (w 0x208431f81310b36 0x76416289b3016e 0x3842fd40b78b62 0x7662198d7a81c3)) (q (w 0x12e22d8cccb0419 0x1c2a31fcdc30a9a 0x241e613848b0872 0x25e63a68ca714d5) (w 0x11cc423816714d5 0x2ada4efc90712f2 0xf743834a458492 0xf7c3824ab787be))))) (q (q (q (q (w 0x10cc5b18ab7099e 0x30da57ac48d0916 0x1d1c1e68b81892a 0x2bd42398ca70e96) (w 0x1a3c147816102ca 0x17f442a890311fe 0x2ea60688a670bf6 0x2a5c43d84d700f1)) (q (w 0x2f3407a83670f5e 0x22bc4c0812b079a 0x11cc246869b0d1e 0x1cd437a8c610f66) (w 0xb2c2bc8bd71752 0x136c03c4ba984b2 0x2adc2198b63186f 0x2e32626c48d0916))) (q (q (w 0x7141e587af0736 0x299c63087b31676 0x1a6c34788af1302 0x10cc29280789983) (w 0x329c3a5848f038a 0x33946608c4d08e6 0x2f5c2cd8ba90322 0x26125d4c2cb0af2)) (q (w 0x8425e81690442 0x62c41d836706de 0xa3c59d83cd02c2 0x240c2f488ff0d1e) (w 0x17f442a85e70c26 0x11b423886610bf6 0x54c1b48a67180e 0x1edc386816701a2)))) (q (q (q (w 0x2ea440088310e9e 0x32aa309c0db04b2 0x10cc0b28b630982 0x1a9c347848b15ea) (w 0x2bd653385fb10aa 0xbc443d84d7176d 0xf3407a87af06ce 0x22bc4c0812b179a)) (q (w 0x1ecc246869b0d1e 0x2bd657a86f518c2 0x25d45b184db191d 0xf4455b8433047a) (w 0x2ea6165848d0916 0x4ac3a9c1c50ea5 0x2ea434d88af189b 0x2bd62cd8af50322))) (q (q (w 0x2ea63db81530e19 0x17fc25f4af595ea 0x1d1c1b38433092a 0x1a3c59d83cd091e) (w 0x299c2fe885511fe 0x11cc39a8ca70e96 0x35ec3c04c8f8b36 0x2cec247883b0866)) (q (w 0x17f442a88ff0d1e 0x323c3db816714ce 0x4cc309895f15ea 0x12fa309c2cb026e) (w 0x1e424a887b033e 0xf3454b87af06ce 0x1ecc52e80f51676 0x1eb44a186f518c2))))))))) (q (q (q (q (q (q (q (q (w 0x1eda57ac59b14ce 0x12546124c8f94ce 0x31843d98b3b0f5e 0x323c2cd8af514ce) (w 0x1a6c34788af1302 0x4dc099861313be 0x2bd66408c368c27 0x30de1b581e11459)) (q (w 0x30dc05e8d1d106d 0x293c630c12d1676 0x1a6c34788af1302 0x1c241ef8473091a) (w 0x9944d8859b0e96 0x2f468e883a9903 0x33060968b3b186e 0x1a3c4578981149e))) (q (q (w 0x31b2687c9b10d36 0x2c744848d4702fe 0x2d8c5768af513f2 0x59c687848f0866) (w 0x4dc09982651902 0x184c15e89b11366 0x39c2ff4c81816e 0x320414d829912be)) (q (w 0x320605b8613057a 0x22bc4c080f518c1 0xf7c34d868f14ba 0x1c2441589df0872) (w 0x3186132859b1086 0x22bc4c080f51981 0x59c34d868f14ba 0x1c34423843913be)))) (q (q (q (w 0x277a630cc611066 0x330614d80bd1116 0x4dc0998c8118c2 0x320605b8613057a) (w 0x18fa687c439107d 0x30444b7463f899e 0x12e44248d049aeb 0x206431f84951036)) (q (w 0x58437f878f02ca 0x1fb440b82691aea 0x82231fcd7f02c2 0x25d611e897505ce) (w 0x240c4db863f051d 0x208453385fb0bfa 0x18fe12c87a901a2 0x3cc59384230aa5))) (q (q (w 0x10bc218843307ee 0x12fc1b380350056 0x206a015c495185a 0x2cec0c88cc512ea) (w 0xaa4bac16102ca 0x25d440c8d7f102e 0x249c47f828f02c2 0x299c2fd85fd1206)) (q (w 0x1ea406888210c7e 0x1ea412c8b4f04b2 0x12e426b8d588057 0x6b433f463f892a) (w 0x2d4c0ff84b30736 0x2d5233fc16506da 0x18fc08885ff0b12 0x112a31fc7ed092a))))) (q (q (q (q (w 0x10bc2188407123e 0x2cec1b683db07ae 0x206431f881c87af 0x249c47f83d70b36) (w 0x15e453385fb0bfa 0x20843f5881501b6 0xf5e4af87a901a2 0x71411e8d2708cd)) (q (w 0x64440d839b07ee 0x19fc66283cf0862 0x3443f68b3b06da 0x118c63582f087b7) (w 0x12542ad85550832 0x244447f83db1032 0x17ec2fe89270d4e 0x20841eb8d7f14ce))) (q (q (w 0xac1edc7a90dfe 0x101e05b81371902 0xcdc17781bf1ab1 0x4dc0158407058e) (w 0x2082203c0b71902 0x2f444b6444b8d92 0x35463482f50c7f 0x112c15e89b30536)) (q (w 0x2de05b8c81080e 0xae2203c4d70979 0xc18483050b5a 0x26c412c80db00f2) (w 0x7345d48469037e 0x48408e82f308d2 0x18c2001c0b7027a 0x211c06884390556)))) (q (q (q (w 0x6420e6c7e50f6e 0x299c4a181c5117a 0xbcc613869b115e 0xc09e8121023a) (w 0xc46380b708d2 0x116c2348c5c8007 0xae6068859b0af2 0x1e46b38bdf0fbd)) (q (w 0x1d7c0068d4d037e 0xae43f0826917b6 0x26c422d846901a2 0x2cfc3d842b98b36) (w 0x106c4288211043e 0x2f40c880e913a6 0x353467981ad038a 0x2f6c3ab800d007a))) (q (q (w 0x1cd43d9830b04d2 0x11a42cd82b90f42 0x2dc001813108b6 0x8b43db40e99362) (w 0x116c23480e90fca 0x3a605b80030262 0x2dec2f985b30321 0x27c42cd86d2845b)) (q (w 0x1d343da830b01a2 0x73411687fd105a 0xc09880e916f6 0xe12c80b708d2) (w 0x3a6090811d05e1 0x3a6074845b0c35 0x2952001c0b70006 0x4741798227037e)))))) (q (q (q (q (q (w 0xa8405b813d0242 0x29520e6c003059a 0x89c3d087351a32 0x8b460387b6845b) (w 0x11a412c81cd0262 0xc16682a1016e 0x6420e6c0b701d2 0x1bd44a188bd12de)) (q (w 0x9641508131180e 0x73416881a11856 0x301c3da422d8006 0x964116813d0dd2) (w 0x73400180e50542 0xe52001c0b701d2 0x67c28141cd883e 0x16542c980e7053a))) (q (q (w 0x7342bc82c517ae 0x47409082f30006 0x10e41a3422d816e 0x1e6c00c869f0573) (w 0x1a6c48342d19172 0x10e4385821d118a 0xc1a388b68a07 0x140c3f143478262)) (q (w 0x64423483470872 0xc090813105a2 0xae442342d1816e 0x4c400182d10e1a) (w 0xb461328bea8573 0x4242458c511151 0x4c423482d10872 0xb0407282a1016e)))) (q (q (q (w 0x98c11682650572 0x6fc61042d18006 0x47409082f305a2 0x8b415c82c1016e) (w 0x211a168c00304c6 0xb443f2870d0212 0x8b415c80e50582 0x42600182630262)) (q (w 0xa740cf893100f1 0x15e45eb859301ce 0xb142ca841b090a 0x42422c8003039a) (w 0x1b2c001422d816e 0xae61168109027a 0x1ba4168cbeb108d 0xc13282b901ca))) (q (q (w 0x3a41168109027a 0x34741dc4003816e 0x39c2278af5053a 0xaf42ca85931362) (w 0x30dc09b81cd18c2 0xaf405b813308b6 0x3302084c0030c26 0xa6c14c80e70bfe)) (q (w 0xaf422d8c370212 0xc09981370c26 0xff43c74003816e 0xbcc37f81ad038a) (w 0x1f5c0908131023a 0x1e3a084c0b70006 0x1d042cd876f0ed2 0x3443eb8821027a))))) (q (q (q (q (w 0x1ea2084c1090006 0xc41081090d92 0xc588891a8213 0xc41081090d92) (w 0x7362ab8d7e8213 0x3a605b810901d1 0x732015c44b0055 0x115c41083d70d72)) (q (w 0x18fa084c45b05e2 0x356408489b30926 0xbd4178830f066e 0x4dc37f845b0056) (w 0xe05b800301d2 0x2de15480c713e1 0x164c20d839708a1 0xc09f40e98b2a))) (q (q (w 0x137c6778364839b 0x92c29c422d89b6 0x82a1a3c4db0573 0xf5e0db83b98462) (w 0x2d242288353119d 0x363c2cc8593083a 0x26c403c82371936 0x23ba1ebc79b07ae)) (q (w 0x1c9c10f8d55074a 0x2a521fec7190e2a 0x1a41b245038216 0x2e423381230696) (w 0x28742ca82690a9e 0x1a608589b108a2 0x1ecc3f0891d1079 0x16b60c88d550b36)))) (q (q (q (w 0x15ac1ff8d210aa5 0x135c03483fd0b5a 0x64412c84df09b6 0x1a608582f3035a) (w 0x1ec22d9c9c9051d 0x5846aa85b31306 0xe6c04585390356 0x10c05c84670246)) (q (w 0x1144134854f0726 0x16642c9841d1692 0x6b40c88259193a 0x140c03c810b05e6) (w 0x10e4d88003039a 0xff43db83dd14d9 0x135c03488411966 0x64412c804309b6))) (q (q (w 0x1e408582f3035a 0x26c400181cd0a06 0x11e423e822c8087 0x2bdc1258b3e80d3) (w 0x166422883530726 0x11e42ba854d00d2 0x1e402180e908b2 0x7344d880030a06)) (q (w 0x1edc48e88408087 0x23ba034c5ad0fca 0x1c643938d55043e 0xff62288524845b) (w 0x122c53f85ab1965 0x26dc47f868f1816 0x2ebc09685fd10aa 0xff41ff84670736))))))) (q (q (q (q (q (q (w 0xbdc1168d550876 0x135c1168d5500d2 0x96426084df09b6 0x331a034c2f70322) (w 0x11442a683930572 0x16642c9841d1692 0xc54173807900d2 0x26c400180430242)) (q (w 0x2e9a021c1cd0216 0x8dc5d140698216 0x1a418a82e700f2 0x1c40a640699362) (w 0x82a116c79b07ae 0x317c11b815500de 0x8b418a82e700f2 0x2d24228826906a6))) (q (q (w 0x1a42cc8593083a 0x73400189b10086 0x1e845fd87b08087 0x1c52034cd55180e) (w 0x355409641cd980e 0x1a6c1ebc8af045b 0xf440e6843b091e 0x642034c0690a72)) (q (w 0x6840d3806918ae 0xc02182a1059e 0x2e2438a404384b2 0x284c38c406993ae) (w 0xff660381cd93ae 0x1ed415b8d550201 0xff438a87a10f6e 0x9640018043191a)))) (q (q (q (w 0x10c001813a8087 0xff60df8af88087 0x324c23cc59b0e59 0x10c13280030876) (w 0x140e2cd872888fb 0x1496001804304ca 0x23bc19782b1172d 0x16b62d78d970a9f)) (q (w 0x2154324868f0916 0x1ddc4148369025a 0x994062859b0ff2 0x16ce13288fd0322) (w 0xa722f9c0c51115 0x8dc0b6888301ae 0x14942d988ab0586 0x10c131813f0216))) (q (q (w 0x149623e8003193e 0xea423a83f914f9 0x17cc1b4848b091e 0x1cb44188801018a) (w 0x10c13288450006 0xfe6089847d0a4a 0x4ea23ec0c50259 0x1cb21fcc00307f2)) (q (w 0x1fbc23e45038a06 0x210c3f08525856e 0x2c1c42045b38b36 0x11f424783d107ba) (w 0x1f94318c8470be6 0x140e64685030b66 0x16ce11b816d0419 0x10c13283f90a05))))) (q (q (q (q (w 0x2afc10640438006 0x166c3c043f982da 0x57c0088d388a07 0x48c286806a8c7f) (w 0x9bc0f3800f016a 0x3ca035c1d30b8a 0x15bc1378aef0152 0xfc1668a3912b6)) (q (w 0x3ca364cd8700f2 0x3562365c03f059a 0xa844df46d3862e 0x1ba610e886b118a) (w 0x2a3b4c507107d 0xb044f2476f8926 0x1e6e18b8cda8f1f 0x20aa3c7c78f0535))) (q (q (w 0x11a43c547ef9352 0x17042e288158aba 0x22ae10f881a9153 0xc64085806b05e1) (w 0x1ae09e893908fe 0x79c5bc845b05e5 0xdb442d48b7862e 0x1a341ee866301a2)) (q (w 0x4c00b81810eae 0x2d641a7800d0692 0x143c283850d0d92 0x22f60018131094a) (w 0x154c463c34f16b1 0x11ec36489a911fb 0x314c54f831708ae 0xc5c54a49078ad2)))) (q (q (q (w 0x25041cf84669237 0x113c07889b116b2 0x434058891b0d92 0x22f4483826f002e) (w 0x3c6001806b0262 0xcc432789b71565 0x136c0af48bd843e 0x24762ca859316b2)) (q (w 0xb429681a50121 0xfc3658599126e 0x158433146cb859a 0x341a484b70eae) (w 0x1b2c2198b590b12 0x170c31f856f0176 0x3d422d810d00da 0xbbc178896909da))) (q (q (w 0x1b6286879b094a 0x165426b815f16b1 0xcbc41a82a10b26 0x244447f86490cfe) (w 0x17ec2fe88550d4e 0x16e445e87b114ce 0x141c286806d05ee 0x4c425284fd0f36)) (q (w 0x3c4001819100d6 0x171422d82f08ac3 0x15a47018a9e8d97 0x136c12585348eaf) (w 0x24c64158d60923f 0x4b41e68429091d 0x21544c088f707ba 0x87c19886490ca2)))))) (q (q (q (q (q (w 0x338431f84f4926f 0x5842a3828e92db 0x135c21981ab1802 0xa844b6803f154a) (w 0x192433f832f106a 0x249c353891111fe 0x17f442a82111206 0x34453388ef0bf6)) (q (w 0xfe41387b1107a 0x25b427984591249 0x24dc01f891f19c2 0x1b2c17b83170eae) (w 0x64403580f10ac2 0x2d64364403f8006 0x1f6c078c50f0a1a 0x2a9461045618fa6))) (q (q (w 0x143433f8b590fba 0x4c400185610f36 0x17ec35387d30fb6 0x299c2fe88ff1222) (w 0x28cc20345618f42 0x246c3648c21126f 0x4340b081650fba 0x241c137828f0012)) (q (w 0x2a924bac7a104b2 0xf743ee848f0866 0x308448f87df0cfe 0x15844ba86cb062e) (w 0x1a9c48888ff0d1e 0x17ec2fe88551206 0xfc3d080d114ce 0xc0c8806b0262)))) (q (q (q (w 0x1fb440b80f0807f 0x1b2449b8d5881e3 0x9bc004810d1236 0x59440c80f1120e) (w 0x361412c828f02c2 0x1ea453385fb1206 0x1b4c552881881e3 0x1434036867f16b2)) (q (w 0x17ec35387ed102e 0x299c2fe88ff1222 0xc09880f10f52 0xcc448f88aa80db) (w 0x1b436582f70da6 0x299c42a864901e2 0x4c401f87d70f52 0xfe001819100d6))) (q (q (w 0x1b610f83dd13f9 0x1232078c3171589 0xbcc23481ad12d6 0x7846ff45618b8a) (w 0x1b2618b80f105e6 0x247a455c31719ad 0x116c45549079c16 0x1bd24b5c6c9126f)) (q (w 0x119a4bac70b0556 0x171424c89c989de 0xc6408585c305e2 0x17f224cc93908fe) (w 0x87c1ee87718ee2 0x21e24ebc83f150e 0x1b43d88aa70556 0x35bc19748798872))))) (q (q (q (q (w 0x1b43d84a138556 0x170c17b8a1300db 0x3d422d88790aba 0x31f446148798872) (w 0x301a509c21f07ba 0x21f40fd4a1d8556 0x1ec410f83dd0afa 0xbc40d68259143a)) (q (w 0xaac546457d85e6 0xbdc2de806d143b 0x275c21c88790afa 0x1b60c8850709fa) (w 0x359c4778469145d 0x1ed441f80d1043e 0xcbc23488f893af 0x243c23489fc91f3))) (q (q (w 0x28743d8821f07ba 0x10e443c857d05ee 0xe446b2457d93ae 0x171412c8941051e) (w 0x1ed43ff882f0d96 0x134c59d883890f3 0x84429b853507a2 0xbdc18b88ef199a)) (q (w 0x17f448188ff10f2 0x1ed454380d10bf6 0x275e17b8a1c90f3 0x27f621c82ab1152) (w 0x21c40fd88910afd 0x1a6c34981ad0bbe 0x116c2ae848b05e6 0x22462e285c108d2)))) (q (q (q (w 0x134c2478cd10f5d 0x92c29b853507a2 0x27f4448831714aa 0x1b42be88790872) (w 0x544264406d8322 0x6542a0856708aa 0xd4430286c70d5e 0x10241b683dd07a6)) (q (w 0x3004217848f0916 0x215443889270d1e 0x299c4b984390bf6 0x1f443f187a101a2) (w 0x1b62d1806d0fb2 0xcbc17b85070d95 0x87c42a881b0c92 0x29244d08a6704b2))) (q (q (w 0x1f5c3d4894b01a2 0xfc24c813d00da 0x272201fc1910006 0x170c0e985c513f2) (w 0x24e423f83190216 0x54610f8ab280db 0x26dc0a8876f0d19 0x3d4087812b0bfa)) (q (w 0xd4616289b31362 0x87c0a888c50d85 0x15f40e4868c8afb 0xbc403c84930c0b) (w 0x26cc4d8835105e6 0x141c28784fd058a 0x67c4f243518322 0x16542c980e7053a)))))))) (q (q (q (q (w 0x26c41a883170b72 0x6f45e44351858a 0x137c079807901aa 0x2d641b285990082) (w 0x2284020c2c51362 0x11ec20f82f30176 0x1704365845908b6 0xb144d9806d0b8a)) (q (w 0x1dbe1d184f68d8f 0x23dc2958229091d 0xcc43278651136e 0x1a32114c21f07ba) (w 0x21e608782e915d6 0x1e4249876f0d19 0x26c443c8bd105ce 0xa6243cc2c51366))) (q (q (w 0x2c00888918292 0x247c03c815f1143 0xbdc18b822910f2 0x26cc4d883510d8e) (w 0x35da1a8c191058a 0x1d7a43cc2c51362 0x26cc28788790d6e 0x1af43ef491f858a)) (q (w 0x164c48384330982 0xc5c2dc8c210b2a 0xb144d884fd123e 0xb9c3b7491f8fa6) (w 0x21e43af810f17a2 0xd4448f86c7062e 0xd460c882c51366 0x21e4363c6b70ed5)))) (q (q (q (w 0x10243cc2c51366 0x11ec20f82f30176 0x17142e086cb08b6 0xb144d988790a1e) (w 0x87c16f40418fda 0xbdc36989071036 0xd443f687d70082 0x26cc036813d1362)) (q (w 0xc0c8803f058a 0x9940788c1e8083 0x3c64aa82f100f2 0x53401e8cb70121) (w 0x15cc1ad835707de 0x7cc28c81ed1182 0x26cc0f388ab0f36 0x55201ec5c50b86))) (q (q (w 0x1e4681857306ae 0xd4614d829d04ca 0x3542be85070d19 0x171427e803d06a2) (w 0x26cc22d810f0b86 0x13f4302435192aa 0x3c42498507183e 0xbcc1788265183e)) (w 0xd464d9819106a2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,138551015710807),(2,163425615864559321056148537350),(5,125355869667463),(8,125355869667467),(10,125355869667475),(12,657604719695413264),(16,7140235206648326674794322409488401),(18,12483739734),(19,12886425686),(21,623980117370516576429813792855),(27,8560329705972183711912),(30,344406965854454692199205210048464340263050),(31,7084391997502022426711),(32,9187343342651827232855),(33,9298023807094419628119),(37,139104395854000),(42,41875732731966300582354351766927253569),(43,111611974123661),(45,96768768655499),(48,15167873163),(49,1121523314298642585),(52,1116992773347090489),(53,76473745433967947664269456),(54,1139547607473037458),(59,11678122127),(60,125356339462312),(63,133605830877331),(77,103375628089503363965288518),(79,1040455771153162409),(91,3210026235790281293849),(96,123615100178949695544115210),(112,1292624905967648790),(116,1121530462466408600),(117,133606166601898),(120,76473708522465401802915994),(128,37783396411920546150154262),(132,343041349694657628168838814846519440236561),(136,1121530463943147702),(146,252231819058167830),(151,1085494517279621265),(160,8892357562661214740648),(163,23757471843),(164,873790146729820294),(165,873792345753075846),(166,873796743799586950),(167,124804368777350),(168,13577312604388260847663),(169,436899747228737553),(170,873791246241448070),(171,873793445264703622),(175,13087637672),(179,1134986279256858705),(180,10847144907794660253702),(181,10847144912192706764806),(192,8523413684433464967302),(193,1035929631336022183),(194,1035923583082487942),(195,1035927981128999046),(198,292766964282212369),(199,1121528812326486185),(200,1425454),(202,931039717331005828323848421448),(215,132504104607830),(216,72846193342493847952310448),(217,139104395952245),(218,1342104577746755594),(220,4929100957977402469016370397888576),(229,837765199746654346),(230,1116998270905163831),(233,1139547611231649980),(234,1139543210836074669),(235,157783140196394),(236,1121523313761656921),(237,2329656631206557130897185341535330016580838901740256788529),(239,133606166282374),(242,112713499254954),(252,8929061902373466005673),(267,116010960470195),(269,1121498024323154006),(273,170157800778025700482319309307364327571473),(274,6752197464743073595478),(275,98412129615927),(276,75262421181789879809835055),(278,19194626200),(297,1080969475564880016),(298,129755929501869),(301,2434136767347830231678982132613144),(302,13557440685),(304,11289920815357093109778),(309,102266796662930),(310,133053390700723),(311,133053122240658),(312,1089973376754573478),(320,124523639335178673135697940),(322,616566985757421333402327842989),(338,8892357580805304238225),(342,616566985757421325704538464401),(348,1085495067505139857),(360,138555110080632),(367,6789226013595078623279),(381,76473745663680668939780273),(384,132503030603862),(390,2515266397298923014271456770277404),(406,1085497268072161446),(419,1121528812326428817),(424,344406965205415108095541886979090900852801),(433,9335174029561080512725),(436,53332153016342),(437,869297544769175725),(440,8523269561548874842287),(441,12027736550504451858438),(443,13423403142),(444,15436669062),(448,7302553929377092452842147573727270),(450,1121498023584800854),(451,390660774542793824806364689483518691262481),(454,133606166700233),(455,5132066196709925258555380452573329),(456,1085497268072161425),(457,136903225057464),(458,9298262511619103187123),(462,181424519471114),(466,26296534928097583986761770),(469,102815948316826),(475,15168282794),(476,788225053955334286),(481,846779545692528779),(484,3247018815225808371782),(491,29059629208),(493,343041183541158155054354701870640126492759),(498,8412557569159909957800),(505,16107839632),(506,117112015749264),(508,824254950418858126),(509,9335169527061702615211),(510,132506319282349),(513,133055135768722),(515,1121523314097201318),(524,133605831123122),(548,7158165463547868733606),(549,138550747488352),(553,16644776088),(554,511805285337479959051515661745160391819330),(558,73450729886136926427553966),(570,307039356319737415769300418588),(572,138548666589208),(574,19193847833),(576,101167350997015),(580,626472924476817976968210743453),(585,100616656593031),(587,16242229475),(588,139104865443997),(610,1139544862318100653),(612,13282160193960348811304),(613,36271648796553706417479720),(614,1121523315305423032),(624,1117024664621465800),(625,1117024664621465768),(626,1080992019110232232),(627,1117020816129196200),(628,1117024664621220008),(636,1080966175620202523),(639,157242512302119),(640,9298276039463033012434),(641,138550009200755),(642,500916249596007452038377671161135122415682),(651,626472924403067048164639441090),(653,1135039063399170220),(655,391843957598208026),(657,76473745663681218561597640),(658,37783396411920547626623001),(662,15906709713),(663,601711705396560126660692000936),(671,1094504467326804141),(674,93696068076206599713513494),(676,8929066404872709161106),(679,8194885791725961331987755015806998),(688,5132033994248828614527219843596335),(690,102816283967627),(691,13724936101522781667380),(696,1117027414004564156),(698,138554908754132),(699,138555110105300),(702,463045192032451792870035693615),(720,224308694499386),(722,309521583996816496009782427728),(726,3568289389565677743199059641352936864568516630),(728,1026926829657964686),(729,824254950418817166),(735,869292046607024214),(740,1360120626530353199),(741,14351864145614343323654),(742,909820593016225926),(743,14315123789751604543522),(744,4316799350066922192914),(745,14942159955973048975366),(746,15089733908562725388294),(747,15089887040847405711394),(748,34155991790804699544371238),(749,4169450593402942357552),(750,3514655),(751,3547439),(752,4464580488031405129753),(754,97318390063243),(755,3350793),(756,3481873),(757,3514641),(758,14499591230488700059682),(759,3449113),(760,3547417),(761,23690141721),(762,3416349),(763,1292595222442278960),(767,1121515066820493479),(768,3547287),(769,1103515512926003370),(771,219910647988282),(772,222109671243834),(773,846779546028261515),(774,3186983),(775,75264524646614665025487024),(777,76169447921207286038274135),(778,3186987),(779,11031450212346624032774),(780,1860090012746776623),(781,9298023807094353002650),(783,25841342136342),(785,4169432579003291918374),(786,8892375581457703624849),(787,3186995),(789,1819518576525467666),(790,3055923),(791,3187043),(792,623996737775877193386164756505),(793,91283197404676953634848785),(794,1441218405574606903),(797,3547447),(798,2434136757675242939008448914014232),(799,125355869692072),(800,9187307307803333148758),(801,3416379),(802,1000285777286411092848720338978),(803,80273610948675),(805,1139543209292464297),(809,4169432579004432842800),(810,3187015),(811,34458075653734221088358466),(812,14647165200672710262850),(813,3285347),(814,96723363592974675926261820),(815,14942313105852063088706),(816,15052993570294320398402),(817,1035908187906162790),(818,53332488618010),(819,3187019),(822,1121528814205984976),(824,5369315354),(825,3514703),(827,3187027),(828,37783396393906147640705080),(829,1089951383434608754),(831,108211184640694267270324271),(832,133606233923784),(834,869297544366366874),(836,226505905602577),(837,16175087821),(838,1080944184179867760),(843,1089965679099134066),(844,851278747542053002),(846,702641815480746012),(847,1116972981198831736),(848,11806461178466844139537),(850,2941281),(851,3449191),(852,22416023632),(858,102816082608270),(859,12617998475),(860,136355885326525),(862,508966138500882520),(863,9334921798841869369497),(864,1441218405574606873),(866,12618099930801560543254),(867,846779544081842272),(868,76473450448196203523186842),(869,1139540460714811570),(870,124257901691054),(872,299616552525258930575983132742),(873,1139514622124294240),(874,19193618461),(877,139104395927753),(878,9150670557827942441133),(879,1441187618846343197),(880,1085489020191482032),(881,4464634531228745654297),(882,9187564044322335940742),(883,3416445),(884,15975722641572466384913),(885,193528073035864),(888,1950089428668399638),(889,139104597016749),(896,6789090952341407989849),(904,684627416971264024),(905,132505111208081),(913,94569275523096),(920,23018946630),(921,9335147008512400974026),(926,4966629402),(936,1396217595149344806),(937,102816284008475),(939,1139547611231781042),(941,102266125484090),(943,864771402066083904),(944,15090724729621026455581),(945,123617277192009961460531234),(947,11544100950),(948,1139547061072363632),(949,80273610948704),(950,55012581810496695578968118),(951,15839084683),(952,1292595222710714416),(954,1292661194280861752),(956,72846488431799447537066040),(958,95669055717422),(960,138550009200764),(962,76473745632148872733720770),(964,36574175493945280184918033),(965,4464634536726975152184),(967,8412539554211443187862),(968,123616834470152191827386402),(969,562985691307548698),(970,436896997980028953),(971,1026942225639629000),(973,1139541010403442861),(1015,15369650290),(1016,1139516821147566234),(1034,9039899958162292932664),(1060,783705507583754289),(1061,76171292618135405923106970),(1062,8855301942176215605295),(1063,1504264404458881094),(1064,1026942225639678146),(1065,3383655),(1066,3383583),(1067,2629919),(1068,21542158358),(1069,5369282582),(1070,197365558796326),(1071,1117019159009239136),(1072,1445681871819456550),(1073,1117024659184681049),(1074,783720353071489158),(1075,846779546229465235),(1076,1616858794464968760),(1077,3547457),(1078,157784281120816),(1079,102816283074587),(1080,3449209),(1081,62127373238289),(1082,1445722008624889912),(1083,4464634540573453647920),(1085,133606233923782),(1086,3383599),(1087,1585335794821431325),(1088,626471111014337626218729701521),(1089,828762948562706567),(1090,4464634536726706651192),(1091,436897548205482001),(1092,2891802),(1093,2891798),(1094,53332220182550),(1095,941305654340567110),(1096,58639691477385238230941830),(1097,157786428866640),(1098,1040455772226904199),(1099,2028448957264014187371642338213922),(1100,3481959),(1101,100617260703894),(1102,436897547735482390),(1103,3088695),(1104,564559297605610790593976664210),(1105,1933507),(1106,74962367014717751138255046),(1107,3023183),(1108,76473265800571343117942840),(1109,1139543211641364653),(1110,1026937276897755330),(1111,3547423),(1112,3547162),(1113,11142297321521979711530),(1114,103366643630123),(1115,1139544862049657005),(1116,828762948495417479),(1117,133603213631627),(1118,4169450602748791193647),(1119,103366643761179),(1120,1094478076094898346),(1121,1441214007528063023),(1122,130873119884330116646830127),(1123,9187505494231531225241),(1124,828762948696744083),(1125,1585329197751664657),(1126,8855198355534348337206),(1127,8965991420966902775942),(1128,11437526296992653131814),(1129,70424098443158198967468102),(1130,129754184671371),(1131,2482202),(1132,76473524293737985684668561),(1133,12987642814170781196376),(1134,19193585689),(1135,139104596893867),(1136,139104396050640),(1137,176474837868582),(1138,26391433494550),(1139,1026923530787553437),(1140,1139547611231568050),(1141,139104396001482),(1142,2629654),(1143,35738154827798),(1144,851266649557827642),(1145,1121530463808848073),(1146,80273610948694),(1147,3514721),(1148,8153897778126350942264),(1149,176478126571600),(1150,616567893005260429128409645209),(1151,3481935),(1152,184171419263014),(1153,3449143),(1154,157786428899408),(1155,626472924403031000672097214609),(1156,1134987379708313724),(1157,8539496118570289373311757392994342),(1158,1040432131049119914),(1159,3579082729848245289008),(1160,3481903),(1161,1121529913046376658),(1162,107214867234971),(1163,3383607),(1164,4464634531777360658488),(1165,139100771688602),(1166,616567892931473445685000765593),(1168,1544765462205054998),(1169,1292563883072208918),(1170,16980418780),(1171,3449175),(1172,2810143),(1173,1292581477405999126),(1174,3383639),(1175,3547158),(1176,133052451061874),(1177,1035929630799093894),(1178,1292563332980850710),(1179,1139543209426657435),(1180,139100771664029),(1181,7083946085056839680022),(1182,1116998272918667321),(1183,1040432131183337622),(1184,1139536064882999490),(1185,136351656386614),(1186,2892119),(1187,1589819052812451862),(1188,113652014114619514331791416),(1189,1116998272918749241),(1190,869298643810304046),(1191,7121294495598213537916),(1192,14315123807345938333762),(1193,7121285487298574753916),(1194,16980418748),(1195,480377561656164984347566645382),(1196,227056064061520),(1197,1139547611231617208),(1198,16912957526),(1199,869297544769192109),(1200,133606032556210),(1201,16309330098),(1202,1139516821147631770),(1203,846779546229497995),(1204,103366643826827),(1205,9335137994164575625389),(1206,129757674307752),(1207,102816149790886),(1208,129755929600175),(1209,66526963753033),(1210,9150404794861318774800),(1211,1139547611231699122),(1212,106394622413788640529014812),(1213,111230030526305587991805976),(1214,133606502359210),(1215,292766964349526054),(1216,3383631),(1217,62128917250122),(1218,9298280537558256320614),(1219,1121524407836917846),(1220,1139547611231748312),(1221,2744607),(1222,3473430),(1223,1139543210634641553),(1224,48384350666774),(1225,125899987533846),(1226,1044962120432017583),(1227,1040432130981970062),(1228,1134992872366907451),(1229,8929061886975671803965),(1230,15503745190),(1231,13208413754460270542886),(1232,35737886392342),(1233,9335137994166119268546),(1234,614054529363309102598229131288),(1235,783706608773414958),(1236,16309330130),(1237,842269899086766219),(1238,74962293209726508034556072),(1239,1035930179346415643),(1240,16711983288),(1241,842274297670213779),(1242,132505715417264),(1243,3481969),(1244,103366643654795),(1245,13557538989),(1246,1116994424628682904),(1247,1441187618644942865),(1248,1116998273120780461),(1249,103366642786347),(1250,6567734513308464062525),(1251,226503757889592),(1252,1067474072060125338),(1253,2028448957264014187361744988487686),(1254,41875712367852049874907503207843029009),(1255,1896143544348737592),(1256,13872496542762679066649),(1257,292766964349526058),(1258,1135028616360984765),(1259,851246855865507895),(1260,1540287703315832914),(1261,29058850871),(1262,13872496542762075086873),(1263,106394770402078996147478615),(1264,1085497266260017296),(1265,15167774859),(1266,1026921331898515606),(1267,139104396001450),(1268,1508768004556062768),(1269,11807055738833969094712),(1270,139104597450972),(1271,1116999922856960055),(1272,2398346976349900914710),(1273,1139516821281767510),(1274,103915594293390),(1275,96218677321870),(1276,134706416476306),(1277,1085473625686335657),(1279,1085497268072218825),(1280,9150670554525783662760),(1281,1396163716999209010),(1282,767609269489856209101072556054),(1283,1139544860908855483),(1284,1657454966879428688),(1285,8560226104488653357120),(1286,1080959577744744497),(1287,56826413437437686773571754),(1288,1657386792259026961),(1289,76471494575357098660921391),(1290,9187577559523157213353),(1291,1085497268072095913),(1292,13872496542762007986201),(1293,136903694680169),(1295,233649442512938),(1296,69519986937908557633470598),(1297,274752016621166614),(1298,1139540462862344379),(1299,9039755842973612908600),(1300,1094477526070509718),(1301,1094477526070542490),(1302,869297544030929050),(1304,1094477525197996179),(1305,14564253830),(1306,3023201),(1307,1585320401323089945),(1308,136905573990569),(1309,47691105124374883174325268776204337174),(1310,157786428899416),(1311,851278746333962378),(1312,157236001456153),(1313,1094498968359362743),(1314,75264524628581574751223977),(1315,134156727935186),(1316,30790016974870),(1317,1441220604597829661),(1318,396364601467551769),(1319,2343067),(1320,73449401725068867966050438),(1321,1121528813870252208),(1322,100067102228534),(1323,3579064714900986707990),(1324,931027632500442595834974445593),(1325,53332220182554),(1326,53332219740177),(1327,157234122432534),(1328,436896997308579865),(1329,16980394189),(1330,1099011914909311159),(1331,19193847863),(1332,15167996043),(1333,1585333595798167632),(1335,436897547735875654),(1336,4464634531777360658457),(1337,1094477526070411403),(1338,73451135633387870084259879),(1339,3579082729849721765910),(1340,9298240001318688735419),(1341,2809878),(1342,48384350765078),(1343,1657386792527921249),(1344,396364600662245398),(1345,396364600662482970),(1346,1085494518957400233),(1348,193522167455817),(1349,36574175493948582075834438),(1351,1085497266327126161),(1352,4464634540575601393744),(1353,133051376967708),(1355,106115422855322),(1356,123314123386402266510065730),(1357,3514711),(1358,9335169527061703000269),(1359,1139547611231781084),(1360,4612122915974116999197),(1361,194068164870200),(1362,1121523315305160857),(1363,157236001693722),(1364,8966144556550051135682),(1365,4169450606599229489222),(1366,139104395952316),(1367,193521630584924),(1368,193528609906780),(1370,8486331036855090659496),(1371,131951059804241),(1372,1589832797848731696),(1373,2515308503280075497729613917339700),(1374,96768768458891),(1375,824256049930616982),(1376,8523413676186859257991),(1377,1121523315976634537),(1379,226505905635416),(1380,76473745663678469782438082),(1381,1044962122311205058),(1382,53332488568849),(1383,10201538649),(1384,23690141751),(1385,129755929600173),(1386,5369282586),(1387,53332220182598),(1388,463924093839401040),(1389,22415990864),(1390,193528878342224),(1391,626472924513747514806054297794),(1392,9187577558973266985127),(1393,56630687957018),(1394,139104530301141),(1395,30790016974873),(1396,11806425149669825175577),(1397,101167352135815),(1398,1121530462130938039),(1399,116560246309013),(1400,157784281153592),(1401,15168258157),(1403,1135039062661112010),(1404,132506319167658),(1405,7158129430352400441490),(1406,1121502422705299632),(1407,66526292623385),(1408,931027632943218496799532130360),(1409,103674724075314193145274424),(1410,7626953570371634206016490371997718),(1411,86749319824808420141703193),(1412,1121528813869989969),(1413,1441253593973268509),(1414,596757225045801650684908077250),(1415,132506721845421),(1417,1139543211641413819),(1418,1094477526137757862),(1419,103366643826845),(1420,76473745654662473696542925),(1421,3579064714901121007638),(1422,120960373448843),(1423,1085494518957547718),(1424,132506990485703),(1425,132506990485680),(1426,1085495067505336465),(1428,133606502359242),(1429,1094478076094660755),(1430,183624683593798),(1431,139102986281117),(1432,1121523865061171369),(1433,1139543212379734217),(1434,1026942224498704541),(1435,12212194982943049449538),(1436,1067477921022230682),(1437,183625354764368),(1438,193521630584920),(1440,4464548965583463874585),(1441,1121523865061089449),(1442,846844682865367743344960528406),(1443,8929061901822569136274),(1444,138554908754137),(1445,508960090113105945),(1446,76171514204269011489194167),(1448,4612077867332855586845),(1450,1044962122311344322),(1451,1139547611097399465),(1452,9187505488733100589209),(1453,157233988427815),(1454,1089974476467519658),(1455,139102986518701),(1456,139104395853929),(1457,1121523865061171353),(1458,76473598085222827482857642),(1459,139102986395821),(1460,2343063),(1461,1612413468148555814),(1462,132506721845329),(1463,14564253847),(1464,1657452763560935472),(1465,132506990280785),(1466,103366643826861),(1467,1094478076094898349),(1468,139104597278893),(1469,623996740285017230763056881728),(1470,1094478076094898330),(1471,247605539200120032794440384522),(1472,133606166282311),(1473,846779546028163211),(1474,233657696911407),(1475,4612122915974116933661),(1477,102816284008602),(1478,133606166577322),(1479,15976704373514742022173),(1480,102266796220470),(1481,15089733922307694616582),(1482,117269494144196338226946082),(1483,122105197422654854925770786),(1484,1049465169229701263),(1485,11419330872861255675190215436300003478606811775005),(1486,1139516821147680944),(1487,8117513259411135201297),(1488,133605831155925),(1489,1049435481946013865),(1490,96218610016391),(1491,103366643802266),(1493,133606166700245),(1494,1085463729074946190),(1495,48384350666777),(1496,8966158076695654531266),(1497,73450582312183234219262006),(1498,1040428282691272873),(1499,7121294495598012334134),(1500,103366643761299),(1501,94011398602774),(1502,238055474987055),(1503,1657454962584191024),(1504,571996609764109550677930729494),(1505,8929066404873044705419),(1506,114912589840528),(1507,94018377998374),(1508,873796744135131270),(1509,8966135548799832473746),(1510,1504258906900848657),(1511,1040432681274695830),(1512,6899911046516069056559),(1513,1135039063399309484),(1514,130304678666394),(1515,15369437304),(1516,1085473625619234989),(1518,134706416558269),(1520,127008760782983),(1521,851216066922537002),(1522,1035927976296177703),(1523,1121528813870399654),(1524,9298176929481348169882),(1526,1139531665762648237),(1527,1139547611231699126),(1528,138554572750960),(1529,62127104802833),(1530,138551350526011),(1531,138548129259536),(1532,16912220219),(1534,56630755123225),(1535,1080990364607578200),(1536,1540279456911474743),(1537,702630267789516861),(1538,16912957536),(1539,47832514355250),(1540,183626025934922),(1541,12323506031599903498314),(1542,12323506031598896865354),(1543,1026926829792256135),(1544,68915929924027608517173394),(1545,1026917483809177768),(1546,307043587818360484003345612858),(1547,7158183480145401471146),(1548,7158183480145401471149),(1549,480377259350914093897645138054),(1550,1139547061408456877),(1551,1139547061408858300),(1552,105564660367424),(1553,824256600088977543),(1554,1135043461848514738),(1556,102816283992218),(1558,127008760971398),(1559,133606166544550),(1560,126456722677824),(1561,133606233923750),(1562,101716571013289),(1563,869297544769151130),(1564,1860043827621675046),(1565,9335142475223409205418),(1566,9335169527058145845419),(1567,96218878623886),(1568,9335169526511208620205),(1569,139103389049005),(1570,139103388950701),(1571,842269349196808334),(1572,139104396050608),(1573,9187505475537685807239),(1574,157242713587887),(1575,846779545893945483),(1577,1139547611231781052),(1578,124258371461295),(1579,102816753770665),(1580,76169411027715291604025498),(1581,1040455770549117063),(1585,9335115476166841483452),(1586,9335079431976256905387),(1587,132506319184045),(1590,623997044361407791260415492263),(1591,13577348635934797389872),(1592,124257498931370),(1593,1121528814205984944),(1594,9335174003719671251113),(1595,139104597450940),(1596,188022327369750),(1597,1121529913381609641),(1598,97025631923314147166126128),(1599,75264229494205887253414082),(1601,9150404799260976144438),(1602,74959009283906837427200087),(1603,1121523865061171383),(1604,125906430140503),(1605,74960522106096258035064984),(1606,16644243545),(1607,1288168044107890775),(1608,134704335896755),(1609,1089954680358510679),(1610,1139516820946280621),(1611,9150449805020680085568),(1612,124257364713626),(1613,128104850071694),(1614,127555698098265),(1615,16711983256),(1616,58639839069350577686372486),(1617,819740898048262171),(1618,62128917250074),(1619,702640713217220636),(1620,7158129430351393734795),(1621,1612345848116207654),(1622,16912138299),(1623,7121276478999942758446),(1624,16175112368),(1625,1135033558256771143),(1626,292766964282376209),(1627,101167351849095),(1628,9150666051479267508390),(1629,1044962119425318983),(1630,9298276032309361516649),(1631,1062973769357050028),(1633,139104932995265),(1634,79172421288017),(1635,1135039062660710570),(1636,564559297273519852171732009094),(1637,1026926829792256142),(1638,136350985945208),(1639,96768768712870),(1641,1085495068780265643),(1642,9298276039463032807607),(1644,9335169527061702738093),(1646,1135043461781430389),(1647,842269348726972551),(1648,15235121320),(1649,68915929829445968357048454),(1650,869297544769167533),(1651,869298094524981417),(1652,1121502422705234089),(1653,13872496542763753201720),(1654,873801694353686703),(1655,138554572824763),(1656,15089733908563463725062),(1657,5050775591026233901190488646975510),(1658,1085463728873414798),(1659,1121529912039489715),(1660,75264635309051514633781401),(1661,1026926829926490257),(1662,842270998262898835),(1663,842274297670353043),(1664,1094477526137757831),(1665,8412544060559849742471),(1667,9335169500120043937965),(1668,102815746203699),(1669,4464621029226963206169),(1670,1139547609755197624),(1671,9150665986049667965015),(1672,824254950485901447),(1673,1017916331868340363),(1674,124256693625002),(1675,1135039062660751530),(1677,1040432681274720431),(1678,8523422683936205406358),(1679,1040455771018829958),(1680,1022438075786420378),(1681,22416072774),(1682,1040437629345456297),(1683,7158178970498392998043),(1684,12987629351754437238876),(1685,1135044011537268920),(1686,9298280542513239957673),(1687,1022418831984132266),(1688,1121521114201645228),(1689,16617317556464519133319463504135274513),(1690,824254950418882710),(1691,846779546028318867),(1693,68915524028100143802925194),(1694,9298276039459811459240),(1695,9335137996364001443984),(1696,1139547611097211064),(1697,42041886293352739263515781840498016430),(1698,102266125484147),(1699,6789226069126859063431),(1700,133056343523430),(1701,1139547611231748280),(1703,1139516821147631786),(1704,133053390700598),(1705,1139544861982597307),(1706,12215058455),(1707,139103053217936),(1708,11544100960),(1709,102264782405655),(1710,68915118154680230455853072),(1711,126455381295206),(1713,463901001410535446),(1714,9150620988537844391975),(1715,62128917282838),(1716,14351864159359312551942),(1717,1396163716999208998),(1718,74962256293718159898493070),(1720,1441214007528095791),(1721,1441187618913443865),(1724,1121502422369714342),(1726,16241131579),(1728,16913416288),(1729,292764765258956817),(1730,6442901527),(1731,16711983320),(1732,138555110088899),(1733,1099011913835569335),(1734,1139543210836107409),(1736,1121515067961442473),(1737,16241369174),(1738,2535600817311252396811032652480546),(1739,122408351372412926619615298),(1740,139100771704989),(1741,9335137994164575633584),(1743,1121528813870096557),(1744,16913416278),(1745,97318524297302),(1746,123315045737123898500644930),(1747,1040432681274515591),(1748,837770698042949747),(1749,842258352268427350),(1752,11843372707403870634032),(1753,16241049659),(1755,106112603570204),(1756,14351864157160289263626),(1757,127008760971407),(1758,702630267856855126),(1759,3579439765654470797188003737521231648277200930),(1761,1121530463808970936),(1763,85767678812187),(1764,132503030849622),(1765,15839371434),(1766,16174915754),(1767,1657386792259166225),(1769,869296444452053078),(1770,1139543209493790806),(1771,1139547611231740086),(1773,35738154893338),(1774,1139543212379472041),(1777,1010195645752699359689353789506),(1778,193528610037857),(1779,1693488165703065656),(1781,3383322),(1783,21542428701),(1784,35738087718941),(1785,35738154827802),(1786,227053110976534),(1787,76473745663674070997680281),(1789,76473450484243694521696432),(1790,76473450448211047400054960),(1791,76473450484243692709707952),(1794,1139547611097522352),(1795,176479200354396),(1796,16241868886),(1798,76473450448196203590320301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbac1748aeb0b99 0x2f42175c10f08ca 0x125c53443ef84ca 0x129427a45739a3a) (w 0x5322e6c9e519c2 0x125c27d834b0746 0xa742e6849302ea 0x173617383171366)) (q (w 0x264c616836d1045 0x181603c8ce11912 0x10b41b68541106d 0x21e621c857f085e) (w 0x125c43c89e7107d 0x10e4362857e923f 0x247c269883d107e 0x21c449381ab0982))) (q (q (w 0x23bc2fd8211043e 0x35414b8605025a 0xb9c2e680bd01c6 0x2f44001831705ee) (w 0x6441a882eb07de 0x307a1a8c9b30006 0x2bac68080790a1e 0x26cc35b875f0926)) (q (w 0xddc25e45cd8fb6 0x1af40ba835b0982 0x119c3ef84970806 0x13f42de850709f6) (w 0xb9c3af876f0746 0x30845e883ef0926 0x10e42e6831705d6 0x4f40c883510fc6)))) (q (q (q (w 0x26cc00180410932 0x43c01e4351807e 0xf60ac80f108b6 0xf46ac84930d8d) (w 0x205c2b9403d9366 0x206c283876e87df 0xfbc05e88ef043e 0x2f443b5826505ce)) (q (w 0xc5c36982eb0926 0xd443eb803d05ee 0x4f401f81911366 0xf600180410932) (w 0x2794175c45b16cd 0x23e21a8c95501e2 0x333461089250872 0xbdc18b86d313ca))) (q (q (w 0xa8407282c106a2 0xc01f8041007a 0xfe085813c807b 0x1065578a3514fd) (w 0xd461ee8ab9155d 0x76a1f7c30b11dd 0x103c13c83ad07b2 0xcc4197848d0916)) (q (w 0x1a3c2cd81170232 0x21542fa86e70c92 0xc2c239812b0bf2 0x20143ea88130e7e) (w 0xfc09887e7100e 0xfe2bc803d01ea 0xd4208bc13d0756 0x108c5774119843e))))) (q (q (q (q (w 0x9e6300869a83b7 0xf44047848d01e6 0xeb61808536811f 0x76c08c808f101a) (w 0x4c42cc85950982 0x87c156880c811f 0x10cc2268b870422 0x204c39f8473011e)) (q (w 0x2f543f488050faa 0xfc08b81310c36 0xfe0ae8191007a 0xf444068bd50759) (w 0x4ac2468aaf01ea 0x1924328885511ee 0x204c39f84731496 0x45c09888050faa))) (q (q (w 0xfe01e803f0542 0x22bc4df8b5b03f9 0x23e10e886b0bbe 0xe9c235837f04b5) (w 0xf2c1e6848d091e 0xf7c04786750d36 0x1f543d388130dfa 0xf406d87e7100e)) (q (w 0xf440281910af2 0x203426d8766822f 0x11cc2cc84c10232 0x4ac02681b484b7) (w 0x177c457816503fe 0x2e5434d86410c2a 0xa8c108821f0426 0x10cc5508b870916)))) (q (q (q (w 0x11cc3b2880704b6 0x1e9c39f83851026 0x4c440282d70faa 0x64401e803f022e) (w 0x32d402885d4807f 0x2a2424685af1b4a 0x1a6c06480cd0796 0x23c1ef8d830cea)) (q (w 0x204c37e8811127a 0x1d9440287d50f4e 0x272a047c7e7100e 0x3dc07c80cd07a6) (w 0x23dc095812d091a 0x194421f844310aa 0x292c2398aa10c92 0x204c408893d0e7e))) (q (q (w 0x201c3b287d50f4e 0x23c09888050fce 0xfe0c8803d007e 0x744186406b80d6) (w 0xcc40fd82b50566 0x23e43585df137e 0x1ac064c4990279 0x1864324406b807e)) (q (w 0x241c4b5876681ef 0x7f208bc8090fd2 0x359c34d82870bbe 0x1dc212dc3dd091a) (w 0x4542e2812b09fa 0x31f4198825b08d2 0x96e10f83dd1426 0xd9c26084bd1015)))))) (q (q (q (q (q (w 0xf34295816102ca 0x21f44c089b703fa 0xbdc19886490c9e 0x20341ee821f04b6) (w 0x1f543d3873f022e 0x22aa143c8050262 0xc3628a82451bf6 0x378a07bc0f70665)) (q (w 0x122c678838587a6 0x23dc0958a89091a 0xeb6324865110aa 0x203407b82111b35) (w 0x1e9c3f4880904b6 0x11b4330440f8322 0xe14245444388e2 0x33c42218385891a))) (q (q (w 0x4b40958a89019a 0x1924328885511ee 0x1cfc20782f7065e 0x1f543d38811127a) (w 0x1f9c4038765100a 0xfc0358131050e 0x2b7201fc03d0322 0x1ba45e880550d36)) (q (w 0x20141ef82c50216 0xf43ea86fd027a 0x4f202ac191007e 0x15416289b300da) (w 0x34046d54055807e 0x204c6c9884b00d7 0x1b609882c51366 0x13f42e2845b0ac1)))) (q (q (q (w 0x8a42be821f05ee 0x1b408b880d07ba 0xf40c888050faa 0x15602a803f058a) (w 0xad40d687631969 0x1b610e80f705e6 0x193c0c485e90041 0xbdc18a83310ece)) (q (w 0x12346d285e700da 0x1ba433a869b1512 0x201c3f380db0216 0x87440283df0eca) (w 0x1b637e87d5027a 0x45e34d8bbd0539 0xfc03680c91025 0xf40c880551022))) (q (q (w 0x6c24a893280db 0xeb45148c250536 0xc2c1f78331017a 0x2f42064c26508e6) (w 0x292c15089b300d6 0x87c10982191b7e 0x166c40782650192 0x1f9c409830b08e6)) (q (w 0x6444088765100e 0x1a6c544838480d7 0xa8415a88c50bae 0xbdc181830701ee) (w 0x21f401181fc8193 0xcc44778649075a 0x8446ea40c98192 0xa1e0c8821f101a))))) (q (q (q (q (w 0x23404483a300c9 0x43c5e882e70096 0xb0424989b311ea 0xc3414380658ece) (w 0x324108821f101a 0x1d9440488070fce 0x644098873f0fd2 0x1a3c5448442811b)) (q (w 0x4ac15a88550bae 0xc0c183811501ee 0x175422140c985ee 0x2a2404b80f90046) (w 0x21f447b812b03fa 0x23bc324865110aa 0x2a22011c0c90662 0x4ac32f88550d1e))) (q (q (w 0x11c41818115172e 0x19455640c988da 0x84410f880d061a 0x1ac04684690046) (w 0x204403681310e7e 0x1d943f488050faa 0xfc3f388071012 0x8e02a803d0322)) (q (w 0x1e3a01ec21d011d 0x3440c6403f80f2 0x1ea437f87c105fe 0xa8c1c340559042) (w 0x17f416d8a1e80cb 0x1b62ce87c080d7 0x3441ef83690445 0x1eec3e186f70f9e)))) (q (q (q (w 0x632046c79f0eb2 0x2444386863305b6 0x34453385fd0b3a 0x3de2ce87b6811f) (w 0x9c02a808d011e 0x8740328d8280ab 0x1bdc0688a6707be 0x1f043ac87bb0f86)) (q (w 0x17240c640658f3e 0x375c382408d843a 0x23fc04687090cfe 0x17f42cf86a71222) (w 0x23e0688a670bf6 0xbdc27e88bd0f61 0x15a40e98a9f13da 0x11fc047859f0f66))) (q (q (w 0x45404787a8822b 0x154013813d00ca 0x2cea02ac0230322 0x2c2a047c1651202) (w 0x4b442a8a3b0c92 0x1cdc06884730616 0x1a0208ac79f0f9e 0x19fc4c2883b025e)) (q (w 0x1a9c48888ff1082 0x17f4108821f108a 0x23bc2ce859f0bf6 0x2664097c0d114ce) (w 0x34a207bc11501ee 0x175c3e38443099e 0x26840b181650542 0x1f0c3dd875911ca))))))) (q (q (q (q (q (q (w 0x123458487c6822b 0x175c6b5844302ca 0x45410882190656 0xc0c183825b0f92) (w 0x1f0c3dd875905ee 0x17ec48180d106d2 0x45653388550d1e 0x122c24684351531)) (q (w 0x86415185d70886 0x454477832f0426 0xda442a86490d1e 0x1f0c39b80d114ce) (w 0x4563cf87590f76 0x63616d82d90749 0x24442fd86a70cfd 0x88e53385fd11fe))) (q (q (w 0x2fbc4ad83eb118d 0x96e41a88370096 0x96c6eb8e051079 0xa844d8822304b7) (w 0x23bc1978211043e 0x167c42a8649031a 0x2cea111c0d114ce 0x96c025828787a2)) (q (w 0xa843d887ad0b3e 0xcc41978211043e 0x17f442a88ff0c92 0x1cd417e80fb0256) (w 0x64407b81150446 0xbf409740f78262 0x1ea43e087410446 0x154098819101ee)))) (q (q (q (w 0x18d202ac023004e 0x1924046870b031a 0x299c2fe88551222 0xb7465a408d81a2) (w 0x1bd44a18a5d05c6 0x9c032808d0f52 0x19602a80230322 0x160c600809d0ba1)) (q (w 0x84c10c8871124e 0x299c4d08c070bf6 0x3443e684390556 0x211c324865c811b) (w 0x2664533859d10aa 0x2204421409d811a 0x27bc5eb883f0ed2 0x87c19782a10556))) (q (q (w 0x215447786490422 0x274533859f031a 0x271a046c0d1011a 0x1f046038a231bea) (w 0x236068808d1296 0x84c04ec5d70885 0xcc424582b50566 0x2154324868f065e)) (q (w 0xbf407d89730256 0x1e7c3da89430e6a 0x1eac3aa87a30f52 0x1940988027011a) (w 0x156011819100aa 0x23fc6eb867f0fb9 0x1f943f086a71222 0x16742cf85fb0bfa))))) (q (q (q (q (w 0x2363d08a6700cb 0x2343f18439110d 0x1be43dc87a10322 0x8c02a87d7004e) (w 0x3ec0328aa6811b 0x6cc3ef40658f42 0x1ac41b683dd032a 0xdf4234846d0cbe)) (q (w 0x2a0c44e848b0752 0x1943f18b7b0872 0x21c406887d10fb2 0x2a9c42a868f0bf6) (w 0x4c43d0873901f6 0x1543eb87b9011a 0x15601180270322 0x19611485af0231))) (q (q (w 0x1a2c279834b06c9 0x1d6c55a850b0a9a 0x1f2426d84cf09b2 0x1654260856b00ca) (w 0x1f2c4d881910b32 0x45c24740658b36 0x1d6a046c43301ce 0x11fc138819f165e)) (q (w 0x165403287cf0ad2 0xb1409e808d0b32 0x1bdc02a83df043a 0x6d2046c0230322) (w 0x4ac02680f78c2e 0x5842ef88af03fe 0x33c06582130d36 0x33cc5c3848b053a)))) (q (q (q (w 0xc2c032843301ce 0x1eec3ac82c508e6 0x1d8454c404d8322 0x10a42ee8673079a) (w 0x10dc0fe88e50c42 0x341564065886a 0x84410f87c90dca 0x5840cf875b00ca)) (q (w 0x16544ad856f04e2 0x26c40c884330b32 0x1f0c3dd8759058a 0x122c1ec844280cb) (w 0x177447b8761091e 0xc1c0c5863c822b 0xcc419981fd0606 0x32aa08bc6210ca2))) (q (q (w 0x133c13887c702c2 0xb142cc895b0982 0x154c5b587c68233 0x352c2918dc30982) (w 0x125a097c9b10ad2 0x4bc62489e7099e 0xa740b081ff035a 0x1f2408c80e7089e)) (q (w 0x1aac08b8211043e 0x1f3c03281150c42 0x15e414180db009a 0x1f0c3dd8759058a) (w 0x2340c881310e6e 0x13602a8023004e 0x2ad46a1832100f1 0x165426c84db099e)))))) (q (q (q (q (q (w 0x19616289b10b32 0x1c34046c2dd1a65 0xbe440088310efe 0x45e16282df05fe) (w 0x45e08b821d17ed 0x1e0208cc99905bd 0x14dc29c850b09b6 0x1a02097cb3b07a2)) (q (w 0x4bc41d898500c6 0x3ec09585fd11fe 0x167c3a78841108a 0x464108821f0b3a) (w 0x64416281170262 0x1fe4414808c80c7 0xbe40e987090eee 0x23616f859f05ee))) (q (q (w 0x162408bcb7900f1 0x113c14d8d3f09b6 0x844506806501ce 0x26c409e847f011a) (w 0x1340318191058a 0x196011802700aa 0x15a422b847b11f9 0xbdc4cd81d312b6)) (q (w 0xb144d882df0b3e 0x67c2348116811b 0x1a3c14e829b0916 0x352c42a843301ce) (w 0x20f4095895b0ad2 0x45e16289b109f2 0x11a458c8b791239 0x10cc247848b07a2)))) (q (q (q (w 0xb144d8895b0ad2 0xf4459d88368233 0x464283804b18e6 0x17f442a88ff0d1e) (w 0x113c0068ac88233 0x256c6a585070dca 0x3ec05e874b053a 0x45c08c812b025a)) (q (w 0x234108821f0b3e 0x64403180650262 0xb144d88023004e 0x2072026c04d00aa) (w 0xb7c2cf82f70912 0x26c437f813d043a 0xfac5ac40638fda 0x167c40e895b0096))) (q (q (w 0xb7c108821f1036 0x18c098874105fa 0x26c40c8859d1042 0x1f043f68055058a) (w 0x9c2026c023009a 0xb8c6f5406382ea 0x19619889d30c92 0x7f409682a10901)) (q (w 0x21ac2ef88af137e 0x1bdc1ef848f0d36 0x2365c387370262 0x4c439b84731735) (w 0x1d64046821d0dee 0x23621c87c30f76 0x44c247803d0d35 0x1d6437b813d07be))))) (q (q (q (q (w 0x222c245403d8f86 0xa7422180bd022f 0xa8415a81610bae 0xccc0fe8303060e) (w 0x260469141198662 0x1324347853906da 0x161c24586af0982 0xc0c19580c90bda)) (q (w 0x10e408a86d712e6 0x864109821f0422 0x122c5c7869a8193 0xacc5cb85d70886) (w 0x8643e480c9065e 0x188408c821f0426 0x4c439b81150ca2 0x10e44b9808d007a))) (q (q (w 0x1f343ac87bb0f86 0xb74095403d804e 0x2a42032c06500d6 0x12c2ae84c107a2) (w 0x1c3423f89ed1892 0x283438584390b3a 0x4f40328211043a 0x154026803d004e)) (q (w 0x3122035c0230322 0x10e416e812b0eea 0xbf4195874d0e92 0x23610f82111332) (w 0x13dc5918ae51159 0x167c0d688430ed2 0x9cc2ce82e5108e 0x190c324832f134a)))) (q (q (q (w 0x3ec09585f910aa 0x20bc3ff874d107e 0xacc04e848a8193 0x194442a832f0d1e) (w 0x25cc07d81150256 0x2004418877f0e9e 0x12c3a4409d8872 0x197c1a0809a822b)) (q (w 0x4665ca8b970cee 0x4be24f849b0afd 0x50c0a280fb05c9 0x454236812f0232) (w 0xacc1e883a912e6 0x1a3c197848b091e 0x190c43889270c92 0x8442fc85fb10aa))) (q (q (w 0x2a8a08cc439043e 0xf445ca848f0566 0x1d0c39781151ad2 0x4ac06780fb0e76) (w 0x167c04e8119025a 0x23406484390b3a 0x84410f82130432 0xf4035813100ca)) (q (w 0x8c013819101b6 0xf602680550506 0x2072026c8d703f5 0x16742cf882111b2) (w 0x87c10e881b0dfe 0x1fb43e080650422 0x8c0c8803d102e 0x39c3728598807b)))))))) (q (q (q (q (q (q (q (w 0xb1414d829915d6 0x2366fb895a80d7 0x16742cf87e50fc2 0x1f4c3ed8055058a) (w 0x156011803d0f72 0xf340b08b810fb9 0x177c4c081ff179a 0x167c34d868f0fc2)) (q (w 0xf7c52e848f05c6 0x2d843ef409d8872 0x11b41e883dd08aa 0x1a3c245848f08e2) (w 0x17ec42a87e510e2 0x3ec095859d0b3e 0x27437c81310e72 0x1543f1843912e6))) (q (q (w 0x1f443ec80270322 0x8c01e87b90fae 0x12c5918bc48047 0x166201ec50709ee) (w 0x143c6704055899e 0x172c0c985ce813b 0xbbc3cd863e8193 0xd3c1a484b6822b)) (q (w 0x12c122896c8233 0x2dc42cc41438a0e 0x19e20a2c433090e 0xc54627418d8b5e) (w 0x65652882f08327 0x6ce00580151ab9 0x6d65918bc50a6d 0xd2c1aa848508cd)))) (q (q (q (w 0x7d2111c34d06ae 0x136c2cc422985ee 0x9ce1a786cc84b7 0x2fb2159c0ad1191) (w 0x9c215ac3210906 0xb662cc895b033e 0x224216dc0791141 0x2f5403c42df829a)) (q (w 0x191419742e58a6e 0xd041a1873c85f3 0xc2e24a8d1e85ff 0x12e2186c3950b29) (w 0x96a190c1a70336 0x1424547425b859a 0xd562d385828657 0x161a1bec1651955))) (q (q (w 0x2e521c2c2ab0872 0x381c19843878c5e 0x2c00a869c874b 0x5434643ad8022) (w 0x225a1f7c0110016 0x103e3b988250fea 0x26c42dc850d19f1 0x13d40f18cbe88ab)) (q (w 0x154c10b85548903 0x141c56f88e08907 0x91437c4489899e 0x127e1e883df0a6e) (w 0x13261778259051d 0x2292291c3f708cd 0xe6c1b38a7906b2 0xf7424a8c09079a))))) (q (q (q (q (w 0x15f622c85c48ae7 0xbd22e4c4f30902 0x2bcc53f45cb88ca 0x1f7c28a849e8b9b) (w 0x167c3dc449f87ba 0x17562ce87b88ba3 0x33622f6c1e10c7d 0x33ac3e645f5863a)) (q (w 0x33822fcc7c70f92 0x18161248601863a 0x69430ac1990971 0x186618e8ccc8c2f) (w 0x4564aa81150d95 0xb6a30dc0791a79 0x119a16dc15f002a 0x2b742e2462f8736))) (q (q (w 0x18f609b80228c67 0x1cfc320c4731acd 0x190e05e880d1026 0x191609986d50e81) (w 0x20ea32ec4a50901 0x1edc422808f0a5e 0x2fdc1ef859d0b3e 0x54a297c2110322)) (q (w 0x1bdc39b87cf08e6 0x12f45b18d648cf3 0x123c1b384330872 0x23fc34781fd079a) (w 0x19fe2fe88551222 0x120466384a50c7d 0x344320469d99c2 0x17c2a584668c83)))) (q (q (q (w 0xfc40e589ed153a 0x2c8c27881e31282 0x9cc01e804b067a 0x141c2e484a11986) (w 0x9241218ce08d5f 0x1ac628385c90d5e 0x6d628581b51375 0xc9233cc6790f3d)) (q (w 0x4dc0998339036a 0x9429786788d6f 0x8c09981370492 0x4dc35886b7067a) (w 0x120c34b452f8046 0x120425285b9002a 0x297235bc31d0c02 0x172407d849703b2))) (q (q (w 0x23422a874b0e12 0x2b444bc408d82b6 0x88450841d98e6a 0x10e4265870b107e) (w 0x123424783a7081a 0x23fc34783cb079a 0x4ac2fe8855136e 0x62404681d901f6)) (q (w 0x2adc0c8859f0d6e 0x179c010408d84e6 0x23fc34780218886 0x17f442a83690bd2) (w 0x34411081530312 0x1d6c39b87c914ce 0x1e7c3dd87c30dee 0xc740c880db011a)))))) (q (q (q (q (q (w 0x4dc2978133004a 0x19fa046c023067a 0x17142878251034a 0x7f4246816108d2) (w 0x17f442a89110d1e 0x84409b8ab70322 0x328c3cf40db8672 0x4cc06d8a670256)) (q (w 0x14bc0468023004a 0x3ec1cd8872811b 0x21043a789bb0673 0x19e45fb859d064a) (w 0x132c2954443804a 0x2b544db81630872 0x11c42fe88e5113a 0x3440a980fb08da))) (q (q (w 0x1edc420874f191e 0x19e455b859d17ee 0x110c19e8211004a 0x4dc099852f011a) (w 0x2fe2046c0230322 0x149a0a9c7c10d62 0x206427e84bd0982 0x5840b2836709ee)) (q (w 0x7f456a839b035a 0x2124662887303f6 0x26dc48881531036 0x1bfc32280fb0bfa) (w 0x2343d487c10e82 0x8c0c88133026e 0xf45918c64811b 0x4dc19d84a119c2)))) (q (q (q (w 0x9cc16385070b92 0x1d6c2ce878082a7 0x167c2ce884482c7 0x1f3c2cd87ca8677) (w 0xcec33c44438676 0x2c8c4d68bc51652 0x58c28580250a6e 0x4dc1638cb10266)) (q (w 0x8c04681530596 0x1154121816288ab 0x8c0468153058e 0x8c0468153180a) (w 0xc746a286b682a7 0x1a3419c801888ab 0x5400883ad09f6 0x32fc252863f0016))) (q (q (w 0x76200cc75b19c2 0x17e4012888901f6 0x2adc246869310e2 0x217c2fb864483b3) (w 0x1f0440d8849198a 0x15742b8849503b2 0x17242e285c108d2 0x115409980190a1e)) (q (w 0xb2c0a982c70542 0x6631e8023011a 0x22bc6478a671721 0x301401289df0d36) (w 0xb2c31e80190266 0xf200cc023011a 0x4dc5ce86bf037e 0x25c06680f6807b))))) (q (q (q (q (w 0xf2c0e7808d80a2 0x7f40ff812b025a 0x1a3c2ef88af1302 0x203c2468a750d36) (w 0x1f9c239859b07be 0x204c3d386fd0eca 0x1d9c09b82d70e7e 0xf41b580030266)) (q (w 0x3de01e8003100a 0x1a5a0a9cb8d1359 0x253c30d80150b36 0x73e16382cb061e) (w 0x142c232815316b9 0xc3b38a97037e 0xb2c16381cf1962 0xf6658803d01ee))) (q (q (w 0x25b207bc0030ecd 0x90c189850712aa 0x64400c803d0492 0x92412180f70046) (w 0x8c0c88019007a 0x209c3208744807b 0x1e04663863f0ece 0xc3c5db8ce11ab2)) (q (w 0x119412e40f78626 0x4dc1288153952e 0x8c09980f7067a 0x3da0e7c03d0032) (w 0x184c3b340f78622 0x2a2a0ecc6bf1ab2 0x2044402880b06ce 0xc03b8039101a)))) (q (q (q (w 0x13f409b80e501da 0x13dc0c18491029e 0x43c5b38b8d09f6 0x2d745dc845b08ca) (w 0x3dc0ec8a97037e 0x6401181cf0596 0x153417a4039807a 0x3d40fd81ad198e)) (q (w 0x123c34d88890bbe 0x2d8c2c984331692 0x2adc0ac8211034a 0x6aa03bc137058e) (w 0x2d8c0fe80ef02c2 0xd4434d84c10bbe 0x1bf42398221091a 0xc406873f1026))) (q (q (w 0xb1c0998ab700ee 0x11cc5574077826e 0x26042b9880a81cb 0x3b6407868f0986) (w 0x166c110848d06a2 0x204c40886fd08e6 0x1dc001880d0e7e 0x4dc099815b156e)) (q (w 0x4241ed40ef8626 0x3bc37f88050056 0xb1c01e81910626 0x8c01c81370032) (w 0x203406d8a668057 0x180c2e140db8f62 0x2d74177845b08ca 0x13f42b040ef8fe2))))))) (q (q (q (q (q (q (w 0x36c095852901ea 0x1aec31085dd156e 0x3bc0d681fb10fa 0x36e19e82110322) (w 0x12341a8859b01d9 0x1cfc409881108e6 0x36c0018077101a 0x844099815b156e)) (q (w 0xb1c09b802b067a 0x64400c803d0072 0x2e142fe403d8046 0x20140018a6701de) (w 0xcf4108803d0f52 0x6401c82c70056 0x172200cc0230322 0xb6a015c5070c02))) (q (q (w 0x1e201cccb1036a 0xe40f48ce10cba 0xf65dd84fa8073 0xcec34789df0f7d) (w 0xf424a812d10aa 0x644099806b180a 0x58405e8ab50056 0xa6457581490746)) (q (w 0xe4139829b01a6 0x8c00c82bd026e 0xf610888e48073 0x18042e484a505b5) (w 0x34c0a4406b863a 0x1de14d829915d6 0x36e14e8d471791 0x88437b80fb0ddd)))) (q (q (q (w 0x24041e540ed89f2 0x36c0b0867101da 0x1dbc1cd834b00ee 0x1a740f881e31376) (w 0x4dc0998039156e 0x6415e806b0322 0xaf40358c050046 0x172201cc0230032)) (q (w 0xcf4121850719c2 0x3de0b088e481df 0x84414d8299017a 0xaf401c8191067a) (w 0x13ea084c0230032 0x8440fd81ad19c2 0x17f448883a30486 0xa7406d80bd025a))) (q (q (w 0x1efa0c1c137057a 0x26c403c41b59b8e 0x6d20ecc2bd039f 0x177447b812b13be) (w 0xb1c31081fc858f 0x60c0b081d9180a 0x9cc12180ef0212 0x4dc19e82110266)) (q (w 0x8c00c82bd0072 0x2adc1e540ef8322 0x1f02084c673026e 0x18842ee81090c8a) (w 0x1dc06d816103fa 0x9743b7839b0696 0x3bc12881e103da 0x4cc19e81370422))))) (q (q (q (q (w 0x6415e81910072 0xb9c55a40398046 0x128c2528acb09ea 0xb6c670815f06ba) (w 0x23944d340db861e 0x2bac4b480bd02c2 0xa077c29b0532 0x54c03c876712aa)) (q (w 0x36c19e821101de 0x6415e80391366 0x2aa42ab40398046 0xd3c24b85b90a1a) (w 0x55206dc4fb09ee 0x36a084c34b0746 0xde41cc81091776 0x38c0b0819f02ea))) (q (q (w 0xa6405e80d301ce 0x36e249815b0536 0x196424e8a7f1049 0xf2c1d3839d0cd2) (w 0x2adc076815385fe 0x14ac27c81528307 0x1234247840d0306 0x21544db88ff0d1e)) (q (w 0x2f24023812d0bfa 0x1304270835306f6 0x38c18582d90356 0xa7413880bd01ce) (w 0x1962023cab70926 0xe740c186690936 0xf2c1e683a706fe 0x10340768ab705fe)))) (q (q (q (w 0xf2c028848d091e 0x19d4361891103fe 0x4ac45888890bfa 0x26ba071cab701da) (w 0x19cc09581b51676 0x38c0fe86210bba 0x36c023816102ea 0xfcc0ac8325156e)) (q (w 0x167c185881c808f 0x3ec56a836d1032 0x206c4028741198a 0xaf435780470f82) (w 0x4cc19281370926 0x56401180190322 0x2f3441a40478072 0x13f42948707101a))) (q (q (w 0x23fc0fd81ad09ee 0x4b42fe89b71222 0x3ec57140db956e 0x20143a08819198a) (w 0x42406d87c11036 0x9c405e80d30616 0x8441248199053a 0xaf4099804701b7)) (q (w 0x64401c81370926 0xcf2023c0230032 0x644023813301b6 0xe409b8493057a) (w 0x364a023c0230032 0x204c47a810f14e6 0xaf44d984930006 0x343c40640db8626)))))) (q (q (q (q (q (w 0x26dc3478529091e 0x2adc09685fd10aa 0x38e60f84fd0d8e 0x38c00186431009) (w 0xa7405e80e716c6 0x9240d28199162a 0x4cc06d833d0422 0x124c09b80471366)) (q (w 0x8c00c82bd0072 0x6618e82da8007 0x170a011c2430679 0x352c138403981d2) (w 0xb6a023c17509ae 0x2bf409c82470482 0xcf4126813881b7 0x39e4aa82da81c7))) (q (q (w 0x22a2076c82707dd 0x20d20a9cccd0a0e 0xdb441e88cd185e 0x13e4530859f06ce) (w 0x296a0c1cb4b0f92 0x1c9c38b83dd01f6 0xa0c0c141d98e1e 0x7dc0018c8d03b2)) (q (w 0x20340da8ca48307 0xc6468183058f 0x924025418383ee 0x125c2b689ec85ff) (w 0x9cc240894106ca 0xce60ad8ddd0a0e 0xce219dc1b50255 0x4e44c782ff07da)))) (q (q (q (w 0x7dc00181830492 0x7dc189806b0626 0x1f242cf883c80d7 0xa6c43380ee8307) (w 0x3be19e821119f6 0x4e4120824701cd 0x7dc001806b067a 0xbfe1b6883480d7)) (q (w 0x76419ccb4b175e 0x10cc16381f70006 0xc4c00c82d9008e 0xc0358c9f1a82) (w 0x1ac64f80db03ee 0x3b200cc1f70006 0x27cc3918b4b0056 0xc6468313063a))) (q (q (w 0x1574523402b83ee 0xdb450c883d106a 0x2984438859f07ee 0x1f2427c85fb149a) (w 0x7645a5847d107e 0x37fa035c1f70006 0x574121851504e6 0x1ae0fb806b02a6)) (q (w 0x45422d8b6700f1 0xa84035895501e2 0xac0fb8003191a 0x1ae00c82bf0576) (w 0x203206dcd070ecd 0x11a41ee85c50a2a 0x2154347848b091e 0x1d9c06d81b50256))))) (q (q (q (q (w 0xaec646802b00d6 0x7dc0018019057e 0x4d455b88848033 0xae18f85c30aba) (w 0x1cac4088b4b107d 0xc646802b191a 0x11fc2e2850703ee 0x90c4f0402b863e)) (q (w 0x1ae15a81350a2a 0x6415082bf0055 0x36e08e85c48057 0x177c45784ff03f9) (w 0x7b455b863281e3 0x39a035c31f00d6 0x4d434d806b063e 0x218a035c31f067a))) (q (q (w 0x11a42cc85c5177e 0x2adc247848d0866 0x1b0c0358249034a 0x4d410880f10d36) (w 0x7dc001802b067a 0x1f5200cc019063e 0x1a6c015c8af08fa 0x12342348b2e80d7)) (q (w 0x282a035c49f00d6 0x1c62073c3d107ba 0x7dc001801900d6 0xd94202847480d7) (w 0x92c073898f09ba 0xf7c1ec87df0df2 0x123c24583d307ba 0x1f643e887db0b46)))) (q (q (q (w 0x10ec3ea40e78fa6 0x3084015869b01ce 0x6438c811300d6 0x6409d81f70006) (w 0x353a00cc1f70006 0xae4aa80790c7e 0x2ca2035c7030365 0x1bb2073cb8d03ce)) (q (w 0x11f43964153826a 0x16742f987168367 0x6d634d88af0366 0x59a139c1350e15) (w 0x17ec438813506aa 0xf7c139815308fa 0x6d4245848f0542 0x7dc00182bf12ba))) (q (q (w 0x9ce6de881282a7 0x122c34d88af0675 0x31452f42b584e6 0x32340da82b4858f) (w 0x1c3a0dac1f70006 0xc0d9847308fa 0x11cc3a6435183ee 0xdee389884086ab)) (q (w 0xdec239859d0e6d 0xdfe1e883dd02c6 0x6d4247848b13be 0xc6468153056a) (w 0xb6a0a9c2bf03ee 0x1a6a1d6c9b10486 0xfbe10883db81e2 0x1bda206c3df0df9))))))))) (q (q (q (q (q (q (q (q (w 0x126e1ef84558b3a 0x32342478167026a 0x127609a81f70006 0x12340a283ad1019) (w 0x3c420686c3091e 0x126c0b341458422 0x2adc4bd449b891e 0x10ec64e83ad0982)) (q (w 0xc07886c30936 0x12740a2821103ee 0x54c19e813507de 0x2104239874881e3) (w 0x122c0ec8b4b028b 0x1c5c2cf872883b3 0x76421d87228937 0x2fc224ec1f70006))) (q (q (w 0xfbc24e8273155e 0x3c407181390482 0x7dc0018153067a 0x10cc6438c8c81c7) (w 0x123a078c1f70006 0x3c41ed8153956e 0x8441238249034a 0x38e07182bb067a)) (q (w 0x3c616d83df0e05 0x3c424783ad1919 0x42c61b40f18486 0xc09c80f104a2) (w 0xf7441340f183ee 0xcf4126848f01de 0x32346c380ee875b 0xc07883ad0866)))) (q (q (q (w 0x3be19e80e303ee 0x3c6396843b1025 0x2792172ccb105c9 0xb9412189cd0e06) (w 0x277c08582f10526 0xf4415f8153081a 0xd5442342e5891e 0x169c592884086ab)) (q (w 0xd542c385830982 0xf741a885fb10e2 0xf44172813504e6 0xc646848f0916) (w 0xafc15080e303ee 0x11f43b340ef81de 0x293c54b42e58e46 0x22bc0fb800305ca))) (q (q (w 0x3be07180ef0d36 0x177c0fd810b1169 0xc646848f0d36 0x2c545a68ab703ee) (w 0x9240cc81a50272 0xaec19e8211048e 0x38c0fb800301de 0x123c5b981d881c7)) (q (w 0x3be0fb8003056a 0x39638780e50e4d 0x10ec4068273155d 0x88a072c0f101ca) (w 0x15ac54941d9922a 0x764246836508e6 0x14dc59183d107d6 0x7dc00180f101ca))))) (q (q (q (q (w 0x26c4077843315da 0x3be0fb80030272 0x11f438780fb0e2d 0x1a6c457833b0256) (w 0xc6c0fb800301de 0xb6c07181f103d2 0x338432e40ef9362 0x122a0ecc1f705b6)) (q (w 0x6d4646848f06fe 0x6d609c81f70006 0xc07781d90636 0x20aa077c0e303ee) (w 0x33842538a650b36 0x3bc18782db0f02 0xc6c0b140ef81c6 0x7dc00181b483b3))) (q (q (w 0x166c49841b583b2 0x1e046708cd503b3 0x3bc15f81b5061e 0x9240c740ef81c6) (w 0x123c0a983d1031f 0x4840848466836b 0x164c5a68c9104ce 0xa7414d819f02e6)) (q (w 0x4ac09680f5017a 0x1a6c45783110576 0x3bc09a80e3036a 0x23fc3548466836b) (w 0x2f4648898d156e 0xa7414c81210236 0x2bb4643819f09b6 0xc4415d81b50866)))) (q (q (q (w 0x486077813501c6 0x15fc0dac59d0f99 0x119c27585530aba 0x21c4493842d07ee) (w 0x59c05e812d0bf6 0x4d414e8271081a 0x14e4260819f0236 0x3bc15d82490a6e)) (q (w 0x123c1e880e30622 0x484646848b08d2 0x4d40a981f70006 0x7dc0018121191a) (w 0x58417181fe8243 0x4ac05e8d5b053a 0x1a6c2ef88af025a 0xc440fb80030242))) (q (q (w 0x48607782bb01c6 0xf741e8818f0289 0x9ca0a9c48b091e 0x6cc409418f86a2) (w 0x34b4636829c8367 0x2f440968265017a 0x4ac07a8223148a 0x56c0a9869b115e)) (q (w 0x56409083250576 0xa720a9c0e301de 0x67c26d80e504f2 0x7dc0018153193a) (w 0x39607781210576 0xa7458a80bd10f1 0x2c94260819f09a6 0x21c449381450576)))))) (q (q (q (q (q (w 0x63c1e889df0bf6 0x123c1ee827306aa 0x56409083250916 0x39464680e301de) (w 0x1ca2072c1f70006 0x2f44132880f08fa 0x3d40d982bb0b36 0x39434d88af0256)) (q (w 0x3bc0ac8121064a 0x38e0fb800301c6 0x1f92072c43b0e49 0x3be00c80e30baa) (w 0x1f5421d8a3d08f9 0x4860fb80030e32 0x42c3ea804305e1 0x1f942398739062a))) (q (q (w 0x640718c210242 0x134c43d404381de 0x1f7c1b38c310fc2 0x10ec5a58baf0b36) (w 0x38c02187190fca 0x1f540fb80030032 0x25da00cc01901c6 0x137c228404380f2)) (q (w 0x38e6a5895b1742 0x32fa077c3290031 0x18c24b41218a0e 0x1ef42ce8802828b) (w 0x63e0ec878082a7 0x211a0d9c3df0e11 0x166c41e42238b3a 0x11cc6db42799082)))) (q (q (q (w 0xb8e1ee888c856b 0x166c40942e5901a 0xcee0e484fa8653 0x338a011c31d0045) (w 0xd46008815f0016 0x2b821bfc31d0de5 0x351449843ad8ad2 0xfae2cf884287b7)) (q (w 0xa6c14e819900f1 0xfbe1898955173a 0x1cb2206c1350e1d 0x1bb224ec7170b3a) (w 0x7b4128440d881a 0x127e23f8b2e84a3 0x12e21f5c3eb0f99 0x3d402644cb834a))) (q (q (w 0x10ec40644e1835a 0x10ec3df44ff8e4e 0x10ec39f45278e2e 0x7dc426452b8e1e) (w 0x64e08381928a5f 0x219a2b0ccc30be9 0x32c44d645718152 0x17260f18d3a8ae7)) (q (w 0xb622f3c15d0d91 0xb0c02342d98586 0xa160ae8284808f 0x31b2156c15d0559) (w 0x32c430745f39362 0x6c665881b08beb 0x2912156c2450559 0xf7c1e545f782b6))))) (q (q (q (q (w 0xfd61ad83f48bf3 0x1a220f3c1e70c7d 0x3bc6c046019302 0x183e2cf87c08c07) (w 0x1cb4309ccb3175d 0x18ce08586848c37 0x1c8231ec36d0f8d 0x167c37b464197fa)) (q (w 0x1c5a322c7090c87 0x23fc59d46598b3e 0x19a61a685528cbb 0x2cea33cc30f1999) (w 0x31e43f3467f87c2 0x1a5e0f88cc68d13 0x4400a81491859 0x25ba00ac15f0016))) (q (q (w 0x98c0a6469d82da 0x1ac60bd8cb88d5f 0x1ade3df84390f81 0x1afe0e28cef182d) (w 0x1b1e39382c70e91 0x1b260bd899d06e1 0x1b1e40686c70f91 0x1b3641084391025)) (q (w 0x1c1236bc59b1081 0x642372c8350442 0x8bc19e46038c06 0xaec03146e98636) (w 0x1e74077882080c7 0x1bce15d81f88ddf 0x3562381cd7d0f81 0x1c4e3b38ccd0872)))) (q (q (q (w 0x1f22397c59f0f8d 0x10e440d47378b3e 0x1f3239dc83f101a 0x36cc35b47438b3e) (w 0xfae38183eb0872 0x1f323a2c2bb1825 0x3bc03647758d6e 0xbba036c6ef0322)) (q (w 0x80603c82990402 0x16a377c06f1579 0x52c663478f82da 0x1d7c15b87108f37) (w 0x1f0e47b8b3c8f3b 0x20061328a211451 0x212e2d485a7121d 0x213617983170021))) (q (q (w 0x422b2c1c30ac9 0x171a426c84d037a 0x6b45f145c789fa 0x52a431c2f505e2) (w 0x219e17982f104c6 0xcc23e1c7c30ca1 0x434346486190c2 0x22062cf87e090f3)) (q (w 0xbd2443c1c714d1 0x22460e2888984c6 0x37ca44bc47f0e99 0x1bc67a48a1843e) (w 0x13ec1a5814c914b 0x224644881c505ea 0x279a3c7c2390f1d 0x8221fdc12107f6))))))) (q (q (q (q (q (q (w 0x22b611c88a982da 0x219a45ac50b0db9 0x167431e48bd9706 0x11cc39c48c59966) (w 0x2bc2ad48c78fca 0xe6c39e40af815a 0x233608581229193 0x235e25184a50a65)) (q (w 0x2366461821f11c5 0x1712471c2110411 0x55c3cd48f9944e 0x5c5e5479b829e) (w 0x1e8247ec34f069a 0xaa44d04901839a 0x2f02487c0c3120f 0xf7c3324915855e))) (q (q (w 0x9741dd86e08ccb 0x30c6b346e1876a 0xeee1dd8532923b 0x2c8a48fc9230251) (w 0x2bc452f49338a0e 0x37d437842fd85fa 0x253e34d868f0de3 0xf9617983e505e1)) (q (w 0x2576122824b0eb5 0xbba203c171080d 0x41c46781030296 0x41e0c980108207) (w 0x8220c9c68f1679 0xbdc60b4969834a 0x25c24b5c32f0422 0x242a1dac3c1076a)))) (q (q (q (w 0x248c096490b8556 0x25ce11589a09247 0x242a4bbc5ef0c99 0x248a4bcc64d0986) (w 0x25ac199497b8186 0x305c11a807892d7 0xc4c4aa81c51a9e 0xbee0d082fa931b)) (q (w 0x14ca021cce10085 0x17c460498f89b6 0xbdc477405f96fa 0x5b461a829c9327) (w 0xb4107499993ca 0x26961318297029a 0x2cc24d3c02d1a21 0xd3c33449ad89b6))) (q (q (w 0x10c649484308cd3 0x26fe4058c070f5d 0x82a0c3c02f030d 0x202a4e3c2091732) (w 0x1c224e6c7a71ac6 0x8ac47749d38262 0x1104222866093c3 0x8441b8819093df)) (q (w 0xcc46b8832f0542 0xf3c1ea839c93e7 0x5ac000836f079a 0x175c2e7866b0c1a) (w 0x244447f81fb03a2 0x26842fe818b04ee 0x31423e88e511de 0x8c4667416b843e))))) (q (q (q (q (w 0x269402e897083a3 0x9c40f081ed132e 0x5ec5e783710532 0x22bc5b4829c87ab) (w 0x284431186c302c2 0x244033813a8baf 0x18361f4808280cf 0x48a361c98b1811)) (q (w 0x6840fc41f383e6 0x75e0eb812c9343 0x27f6003800f01ad 0x24e20980931395) (w 0x104e461897701b9 0x1240ee801d0191 0x204041812b012e 0x294a00ec277025a))) (q (q (w 0x31ca041c66d03da 0x34b441b40978a16 0x7760078ca88193 0x286213bc1c513ed) (w 0x2154438864913d6 0x2c024bbc2b70bf6 0x17ec42a88710c92 0x27ae45788dc9397)) (q (w 0x230a4fbc5830db2 0xf8c55d47c38f86 0x131c425841104fe 0x161c2c1848f0916) (w 0x1934328887111ee 0x87c15b88c30826 0x104e1ee8ad684ff 0xcc40a882f70b8d)))) (q (q (q (w 0x1a6c34a886b136e 0x131e1ee821f091e 0x159e2b3862d04c1 0x1f820fdc22103f5) (w 0x16b451b45c7826a 0xda442a86490d1e 0x64394847d018a 0x1fe441487990006)) (q (w 0x1a722d6c81d0eee 0xf74473883d0472 0x18b643f848f0e96 0x1ca464980c51116) (w 0x212e0e2881d1056 0x110c0e2882b0c59 0x107c58e462d8b46 0x26cc4fc867b0aea))) (q (q (w 0x210c16285951172 0x107e40784330872 0x2f3c33d8497110d 0x1f822bac8b91366) (w 0x15d415082bd1496 0x2f469a88e70e96 0x18b434d888b10d6 0x714407884b083e)) (q (w 0x107e41585a30886 0xb1461a8c1d1261 0x844477462d838a 0xdc417b87e11097) (w 0x43c24b82f30fe2 0x15d433d80bd110e 0x1fec31688b91366 0x11b432f4371838a)))))) (q (q (q (q (q (w 0x222c1b48a3708e2 0x1d2c1b88729018a 0x20a449c8609101e 0xb5c20f88450ff2) (w 0x116c48d4371838a 0x207222dcb67083f 0x1bcc498437186e2 0x3144bb812c88db)) (q (w 0xb0c39488430aeb 0x1f8449881f90582 0x203c23f8b2f08da 0x376a304c3710886) (w 0x266c49881f90542 0x1d2c07d846d0fc2 0x11b61b887cb0c12 0x82427a817b092d))) (q (q (w 0x110c23681bb0a1e 0x7a42be446d86e2 0x24c42bec50f04ba 0xdc4221846d1342) (w 0x11b60bc86b486e3 0x83a304c26319f9 0xa5c03c82090bca 0x229c1e545e58386)) (q (w 0x1bce161829a8c5b 0x1f5a473c17b097d 0x40c0ca49398032 0x6560bf8ac08207) (w 0xc2cc839308a1 0x136c29a82390342 0xe3e1f6838e92ef 0xd9c1b684bd1031)))) (q (q (q (w 0x27e626d8a149337 0x97e12f80fb0a3d 0x3322505cb5904b5 0x2eb2506c0110016) (w 0x18fa509ca0d0376 0x133424b4a15859a 0x28762678118899b 0x24ea480c0691201)) (q (w 0x464565493b9862 0x288607a873c943f 0x1fea28bc5070a2d 0x318a511c7bd0b3e) (w 0x3062513c5071146 0x5b42244a2f8466 0xe2c25b4a358586 0x31421644b79596))) (q (q (w 0x326c25c4a3b887a 0xee225cccb91b76 0x21bc52043b98376 0x21be43588af065e) (w 0x339a51ec1bb18e1 0x80419e4a418576 0x822100cce51482 0x2400780751b46)) (q (w 0x293627e8970948b 0x294614e8b6f0b31 0x14c629884b50411 0x1d9a534c48d1009) (w 0x8245da84b5161e 0x4aa536c1c51b92 0xc543b3486d90da 0x29d6269853894e7))))) (q (q (q (q (w 0x161c1998521091d 0x215443886490d1e 0x108405d45218bf6 0x192417c88ee8843) (w 0xbca17cc12d10aa 0x10cc3754a798622 0x15a43b3898913f2 0x8bc60b46eb9156)) (q (w 0xdda543c1b7061e 0xc3c3b34a8b8062 0x2a3e0018450951b 0x135c3f48b551585) (w 0x2a5616785989527 0x14fa54ccd9f145d 0x1254549876703e2 0x2a4e24a8a928a7f))) (q (q (w 0xdc075856b18fd 0x9424a81bf0222 0x2a4c3b388090fd2 0x2a760f6897c81d7) (w 0xf9469b81b715f6 0x14fc549876701d6 0x3ae01288090fd2 0x69429fcadb0979)) (q (w 0x2e72549c171176a 0x310c3b383210c2e 0xc38f4321892a 0x309412c8ae70c2f) (w 0x9fa190c321092a 0xc646871f1aaa 0x20443f38807100a 0x1e9c19087d50f1a)))) (q (q (q (w 0x9fe01280eb0a7a 0x9fc190c2af0c2d 0x3ae07588110f4e 0x7c462181ed0d7d) (w 0x5c42658bb484ff 0x25f413f87670997 0x9424a80eb038a 0x238c63740eb8a3a)) (q (w 0x193c48589b702c2 0x24f4261896b0c9a 0x2fbc4c688110faa 0x71427a8cc709fa) (w 0x147401287a70fd2 0x2012485c0eb1016 0x130c3298aad87d2 0x8ac3ea8811127a))) (q (q (w 0x5644854ab38faa 0x82c0c382089217 0x1d9c0db8d15030f 0x242e07580251216) (w 0x7a412e846507c9 0x2ad63b380251012 0x2e2c177811b064d 0x2acc6a585930a9a)) (q (w 0x56461a8235034a 0x202c6d186fd156a 0x94075890b038a 0x7146938b8a9567) (w 0x16ac53f4ab58fd2 0x23dc35d8805155e 0x16ae25786ab10a6 0x2044570854d1569)))))))) (q (q (q (q (q (q (w 0x202c28e85ab0986 0x71410481610922 0x20444bc896a8b57 0x26341d687d5127a) (w 0x1e9c3f485ab1026 0x66c0b0880b0a3a 0x2acc0c381590412 0x3ac012890b038a)) (q (w 0x242e5ac895a8b57 0x273409580f91b71 0x256e3d387e70eca 0x4c439f83070b9e) (w 0xa8c310871f0bba 0x7f44bf82a9054e 0x201c3ea821f11b2 0x1e9c0b284a90eca))) (q (q (w 0x11cc48e42a38f1a 0x27341088b9d1026 0x4dc39f871f1aaa 0x941518805026a) (w 0xa8e3c687a70952 0x188c0cb83890075 0x18842f583e90c1a 0x178c402822103fa)) (q (w 0x7f431085dd12b6 0x273406180cd02ca 0x1e3415186fd0442 0x7201dc7a70952) (w 0x1f5446c897f155a 0x355401d873f0266 0x1f9c3b28807139a 0x18842ee85eb0952)))) (q (q (q (w 0xa8c37e822103fa 0x763c687a702ca 0x7440580eb1b25 0x28c38088ca8077) (w 0xbc447b826f100a 0x3d405e8d550c42 0x1340eb81fb0346 0xc4c5ae81ad0bda)) (q (w 0x88401d8813173a 0x3ac3c688090dfa 0xee00e880b004a 0x2e7412382410ecd) (w 0x94075803b1b42 0x241a00ec01d1016 0xee3d3871f1aaa 0xea026c0b104dd))) (q (q (w 0x743ea821f0006 0xc116401d8f1a 0x230c32488550077 0x2c600e82a10f1a) (w 0x188a066cc3d16b9 0x1bf42618221155a 0x65e16581371022 0x65c0d1cd551245)) (q (w 0x1e9c075880b02ca 0x1f5400e82a10f1a 0x274440241978162 0x4b42a185fb10e2) (w 0xa843d3881115ce 0x1c7c00e8197101e 0x6fc31f41fb9aaa 0x2d7440481fb0592))))) (q (q (q (q (w 0x1f54189801d032e 0x254a0fdc0250162 0x65c0fd82cb019a 0x1f5418985a3003a) (w 0x3552058c0250162 0x68c3d340cd826e 0x8841f48622832f 0x130c09b88050dfa)) (q (w 0x3ac5ae41a38f1a 0x204401281a31016 0x940df801d0596 0x36820d1c01d1ba6) (w 0x3ae0b2880b01d6 0x2c43c687a70346 0x1e3407587a68347 0x355414640b18162))) (q (q (w 0x68c058819681d7 0x16020d1c01d0542 0x226436784af1b2a 0x68a0fdc637122e) (w 0x23620d1c01d066e 0xa840d187d50162 0x203a00ec78d003a 0x25aa058c01d0b56)) (q (w 0x8b632481a3838a 0xa8e286839f12e1 0xa9e27a84cd0f09 0x2d641538b650b29) (w 0x20243f481c50546 0x24f4150853d003a 0x1f543d382a90e3e 0x2c429e8da1004a)))) (q (q (q (w 0xc1e2608dce8163 0x1f5405887e90459 0x3132116c025003a 0x215448b828904b2) (w 0x9400e87a7045a 0x16ac00e40b18162 0x331c6928496845b 0x2a1c0e28313151a)) (q (w 0x8b46d043378fd2 0x8b419b8b5c8713 0x7428e80b1038a 0x16fc10440b1804a) (w 0x743f481c5150e 0x8b60588161004a 0x2914095826f0ea5 0xbdc198864910aa))) (q (q (w 0x6840d28d4b16ba 0x8b43ea8b670ece 0x71410482110d6a 0x740588161004a) (w 0x16641ba8a32866f 0x34341b284d5097a 0x1fa424b845b1a5e 0x2c40b081c51012)) (q (w 0x741c48337076a 0x116427d4375804a 0x7401281c506ea 0x742d58389066e) (w 0x1ad4522826e866f 0x2c40b08025038a 0x7145ae40b1803a 0x293c0588b8a86eb)))))) (q (q (q (w 0x24f40d1864910aa 0x7411687d5066e 0x742d580250fd2 0x2c60e289e6803b) (w 0x83425d838b1515 0x8b6269817114ea 0x7440680b10049 0x24f443a8a4a866f)) (q (w 0x36821c4c5790faa 0x29b424b4337866e 0x744068025066e 0x19244c086a8866f) (w 0x8443ea83d10662 0x377450b82f711c2 0x30ec3b38b5d09a6 0x141c01284f7092e))) (q (q (w 0x21da1c5c01d101a 0x14dc29982110982 0x307c4288b56876b 0x134c47085070b8a) (w 0xbdc65a445b892e 0x1fa412586fd08b6 0x1d9c6ee87d51012 0x7440683370f1a)) (w 0xe2c0df81ad092e 0x24b804a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1425561),(2,163425615864559321056148537350),(5,125355869667463),(8,125355869667467),(10,1040456873416163496),(12,100611824025647),(14,12214739030),(16,32156760615971851342098072645891680512663043112977),(17,1139543209829400749),(18,12483739734),(19,12886425686),(21,9334921799391759401128),(27,8560329705972183711912),(28,9335174031757284933784),(29,19194626222),(30,97309933486102),(31,8412539550912639869078),(32,508966138500882524),(33,9335174031210213376168),(35,9335174024610325127337),(37,139104395854000),(38,133055068422323),(42,1121528813870317752),(43,111611974123661),(45,96768768655499),(47,1094478076094898315),(48,15167873163),(49,8929264569304701395113),(50,35738087718959),(51,515041091276092816812334497928),(52,1116992773347090489),(53,94569275457552),(54,1135013221453193390),(59,7158165463548002771082),(60,125356339462312),(63,133605830877331),(65,1121528813870252205),(70,1521344145890514676434587000987671),(71,3800421136335905357871),(73,16617236399593237087901235419493253126),(75,1121528813869990061),(77,103375628089503363965288518),(78,139104127574184),(79,1040455771153162409),(87,133605830647955),(88,1139543212044017839),(91,3210026235790281293849),(96,123615100178949695544115210),(100,76171514204247569401266278),(102,106115087081495),(109,1139540460714565787),(112,1292624905967648790),(113,76473745663672969271255192),(114,8486186877131357364311),(115,133606166577325),(116,1121530462466408600),(117,11437801064398745690150),(118,131952939434096),(119,106115153797167),(120,1134990677303369817),(123,91812442529814),(128,37783396411920546150154262),(129,8965991421517195616390),(131,1026923530653245579),(132,111611772813446),(136,1121530463943147702),(138,1139514072368562344),(139,53332488683542),(140,15571148995),(144,9335137993064527020204),(146,252231819058167830),(151,206716307021912),(160,8892357562661214740648),(161,9335137994165514993809),(162,8929246551057766998185),(163,23757471843),(164,873790146729820294),(165,873792345753075846),(166,873796743799586950),(167,124804368777350),(168,13577312604388260847663),(169,16913031354),(170,873791246241448070),(171,873793445264703622),(175,13087637672),(177,138550948757672),(179,1134986279256858705),(180,10847144907794660253702),(181,2292164855207008492080339393724441),(192,8523413684433464967302),(193,133057014612080),(194,1035923583082487942),(195,8486322025807343861928),(198,4612231005115496538168),(199,138554706854056),(200,1425454),(201,226506979418200),(202,1040455771018903687),(203,819738700836962342),(209,11806790008317904691256),(215,132504104607830),(216,8892326058356624605360),(217,1089950282312065105),(218,136351925117048),(220,4929100957977402469016370397888576),(229,837765199746654346),(230,1116998270905163831),(231,1121497474298904744),(232,96218878623889),(233,1139547611231649980),(234,1139543210836074669),(235,26391433527318),(236,133052451061885),(237,134702188167317),(238,873795096478441611),(239,133606166282374),(242,112713499254954),(243,130307430113448),(249,71636972226331059042861204),(252,8929061902373466005673),(253,3467936039661858256204866447614162264922570786),(256,68915893008025861477556399),(267,116010960470195),(269,1121498024323154006),(273,138555109081147),(274,6752197464743073595478),(275,98412129615927),(276,8707655931444491026493),(278,8892371099298552996009),(293,9335142497214312923222),(296,8855504605810728960144),(297,1080969475564880016),(298,129755929501869),(301,1121528812863299737),(302,13557440685),(303,4243142982560129671197),(304,11289920815357093109778),(309,102266796662930),(310,133053390700723),(311,133053122240658),(312,1089973376754573478),(313,1134992874514653270),(315,102816082632846),(316,138554707411056),(319,8855504632749636313261),(320,124523639335178673135697940),(322,75264524556531677361733805),(323,183632468435031),(337,139101979762863),(338,8892357580805304238225),(339,42041886285923587796687964613694128298),(342,9187564032778806075537),(345,828762947153240211),(346,7121096303123842703446),(348,1085495067505139857),(355,1288077326143430681),(360,138555110080632),(364,9335174016363987919017),(365,1026921882392559784),(367,7158165463545855164550),(369,62128917250070),(370,1080917242789150742),(373,139100771688603),(380,1000285777286424603647468126230),(381,76473745663680668939722921),(382,292766415130435606),(383,1080990361923018823),(384,132503030603862),(387,1657452763560812561),(389,1094501715326345350),(390,623997043402050974995499638963),(400,783692861387776055),(404,16912375894),(405,132504909906065),(406,1085497268072161446),(411,133053122207830),(412,8855473036627100229657),(413,124258371461259),(419,1121528812326428817),(424,125355869667495),(426,9298275991627162722397),(433,9335174029561080512725),(436,53332153016342),(437,869297544769175725),(440,133053189316722),(441,12027736550504451858438),(442,1089974476467519663),(443,13423403142),(444,15436669062),(445,9298095856989594681456),(446,13208337187767973240879),(447,139104597057709),(448,7302553929377092452842147573727270),(450,113643491624268673533354039),(451,107295856132375647535620130),(452,475423985822609508949667004445),(454,133606166700233),(455,626472924403067048163498541201),(456,1085497268072161425),(457,136903225057464),(458,9298262511619103187123),(462,181424519471114),(466,4169401060404111048752),(469,102815948316826),(470,76473745663680668939780263),(474,72846488431799449416114232),(475,15168282794),(476,96218878451854),(477,1085497268139434189),(481,846779545692528779),(484,3247018815225808371782),(490,73148535356246613944557741),(491,29059629208),(493,133053390618792),(498,8412562077157583814810),(501,136355683713113),(503,76471679376112044857458838),(505,16107839632),(506,14295900304),(508,824254950418858126),(509,76473708765689471380701358),(510,132506319282349),(513,133055135768722),(515,1121523314097250473),(518,869278292845461520),(519,594245071879327059109264850984),(521,62128917250118),(524,133605831123122),(527,139103053504685),(528,121506505072786),(536,1292580927314640918),(545,16913416378),(548,7158165463547868733606),(549,138550747488352),(553,16644776088),(554,102264246083600),(558,73450729886136926427553966),(566,842273747377438855),(570,307039356319737415769300418588),(572,138548666589208),(574,19193847833),(576,1062973769558474926),(577,1099011914909302966),(580,76473745668184818390433986),(585,100616656593031),(587,16242229475),(588,139104865443997),(589,133053390454808),(590,138550948593688),(591,16979959965),(603,1044962122311278786),(604,9150666051479267565734),(610,1139544862318100653),(611,626471412470475264000929570863),(612,93698687838172068329078806),(613,1040455770481967273),(624,94018646442031),(625,1117024664621465768),(626,1080992019110232232),(627,1117020816129196200),(628,1117024664621220008),(636,1080966175620202523),(639,1080947480969617497),(640,9298276039463033012434),(641,138550009200755),(642,500916249596007452038377671161135122415682),(651,76473745654666872346968258),(653,1135039063399170220),(655,391843957598208026),(656,86744892178375571109584952),(657,120959836307539),(658,37783396411920547626623001),(659,837753100084912186),(661,702645111263797276),(662,15906709713),(663,1080969473349263407),(664,72846377854976078946623658),(671,1504329834394075216),(674,93696068076206599713513494),(676,8929066404872709161106),(679,8194885791725961331987755015806998),(688,1139543762806513837),(690,102816284008587),(691,307044495029234019142147137554),(696,103366643605651),(697,9150670557827942449320),(698,9335043359741347110937),(699,138555110105300),(702,16979992749),(720,224308694499386),(722,309521583996816496009782427728),(726,8929048386073132941399),(728,1026926829657964686),(729,824254950418817166),(739,1089957431218159680),(740,68915745411550324989280394),(741,111612981035178),(742,13577821562824274280545),(744,105565599457344),(745,14942159955973048975366),(746,105565599539264),(747,455617246982699889450912440337),(748,34155991790804699544371238),(749,4169450593402942357552),(751,3547439),(752,4464580488031405129753),(754,564557181948514960797456326795),(755,9335137975472408076442),(756,3481873),(758,125356205236392),(759,3449113),(760,3547417),(761,76171514204273412018733223),(762,9187564043773922443440),(763,9187564022883134406825),(764,183624952004625),(767,1121515066820493479),(768,184174707933201),(769,1135040159957835950),(770,9335137993614752719025),(771,219910647988282),(772,842273747041968275),(773,846779546028261515),(775,12483190880),(777,9298194909239536443417),(778,1044962122311016617),(779,11677646872),(780,9335169500120178032760),(781,9298194924635115159639),(783,25841342136342),(786,8892375581457703624849),(787,3186995),(789,1819518576525467666),(790,24763826250),(791,120960373178443),(792,623996737775877193386164756505),(793,106115422896285),(794,1441218405574606903),(797,3547447),(798,1035930174715650106),(799,125355869692072),(800,684603774652317783),(801,102264246001680),(802,133053390389264),(803,80273610948675),(805,1139543209292464297),(809,4169432579004432842800),(810,3187015),(811,34458075653734221088358466),(812,102264782872600),(813,3285347),(814,233653133828176),(815,14942313105852063088706),(816,15052993570294320398402),(817,1035908187906162790),(818,53332488175633),(819,3187019),(820,16376553667),(822,1121528814205984976),(824,5369315354),(825,3514703),(827,3187027),(828,9150454359204419666040),(829,1089951383434608754),(831,1504264404861640721),(832,133606233923784),(834,869297544366366874),(836,22951780374),(837,16175087821),(838,1080944184179867760),(843,9298240007367478976682),(844,851278747542053002),(846,842273747444818089),(847,1116972981198831736),(848,11806461178466844139537),(850,2941281),(851,3449191),(852,22416023632),(855,7158178974346951868550),(856,74962256293718160435437736),(858,102816082608270),(859,102262702284858),(860,136355885326525),(862,508966138500882520),(863,9298239980426826743983),(864,1441218405574606873),(865,157787502682186),(866,12618099930801560543254),(867,10552618576337484054640),(868,1040432681274704047),(869,1139540460714811570),(870,138546787590233),(872,299616552525258930575983132742),(873,1139514622124294240),(874,19193618461),(875,138554572169328),(877,139104395927753),(878,9150670557827942441133),(879,1441187618846343197),(880,132505983885485),(881,4464634531228745654297),(882,8855473062466562695215),(883,3416445),(884,869295894897729693),(885,58491163880733612980421334529420828758),(887,96768768483467),(888,15976740386917927280662),(889,1121496924475957398),(897,16241868896),(904,684627416971264024),(905,136350985945177),(913,94569275523096),(919,126456320385126),(920,23018946630),(921,9335147008512400974026),(923,131953878524016),(925,136355548889177),(926,4966629402),(929,136351925076083),(930,68915892994512863035252908),(936,1396217595149344806),(939,1139547611231781042),(941,102266125484090),(943,864771402066083904),(944,15090724729621026455581),(945,123617277192009961460531234),(947,11544100950),(948,1139547061072363632),(949,80273610948704),(950,55012581810496695578968118),(951,15839084683),(952,1292595222710714416),(954,136351924822074),(956,72846488431799447537066040),(958,95669055717422),(960,138550009200764),(962,76473745632148872733720770),(964,36574175493945280184918033),(965,4464634536726975152184),(967,1085468127255666827),(968,123616834470152191827386402),(969,562985691307548698),(970,436896997980028953),(971,1026942225639629000),(973,9298239983722609852550),(974,58034047809302028981575737),(993,4169401058205087760431),(1015,15369650290),(1016,1139516821147566234),(1024,73450729886136376067539078),(1034,9039899958162292932664),(1060,783705507583754289),(1061,97311141625878),(1062,9335079424827686338699),(1063,1504264404458881094),(1064,1026942225639678146),(1065,3383655),(1066,3383583),(1067,2629919),(1068,21542158358),(1069,5369282582),(1070,197365558796326),(1071,1117019159009239136),(1072,2398346971951317467174),(1073,6899884008967802060847),(1074,783720353071489158),(1075,58639839069354975732777094),(1076,1616858794464968760),(1077,3547457),(1078,35737886392346),(1079,130873119857255742324539417),(1080,3449209),(1081,62127373238289),(1084,8855279413732316332144),(1085,133606233923782),(1086,3383599),(1087,1585335794821431325),(1088,133053792387131),(1089,828762948562706567),(1090,4464634536726706651192),(1091,15168037003),(1092,842273747041992851),(1093,2891798),(1094,53332220182550),(1095,941305654340567110),(1096,68311208714765065155330182),(1097,157786428866640),(1098,1040455772226904199),(1099,1139547059998621724),(1100,3481959),(1101,100617260703894),(1102,436897547735482390),(1103,3088695),(1104,508942496047685658),(1105,1933507),(1106,1085463728873414795),(1107,3023183),(1108,824255500577489065),(1109,1139543211641364653),(1110,1085468127255675049),(1111,3547423),(1112,3547162),(1113,11142297321521979711530),(1114,1117025214175502509),(1115,1139544862049657005),(1116,828762948495417479),(1117,133603213631627),(1118,58639839069354977142194310),(1119,103366643761179),(1120,1094478076094898346),(1121,1441214007528063023),(1122,1135033562417520711),(1123,9298023790046486437952),(1124,13623672858),(1126,8117414171977022865548),(1127,8965991420966902775942),(1128,11437526296992653131814),(1129,70424098443158198967468102),(1130,129754184671371),(1131,16175112400),(1133,12987642814170781196376),(1134,19193585689),(1135,139104596893867),(1136,139104396050640),(1137,96218677297201),(1138,26391433494550),(1139,1040455772025577647),(1140,1139547611231568050),(1141,139104396001482),(1142,2629654),(1143,35738154827798),(1144,851266649557827642),(1145,1121530463808848073),(1146,80273610948694),(1147,3514721),(1148,626471715292707876371197075512),(1149,176478126571600),(1150,133603750527158),(1151,3481935),(1152,1116998272919207993),(1153,3449143),(1154,157786428899408),(1156,1134987379708313724),(1157,626472924476817982466171535513),(1158,1040432131049119914),(1159,35737819283481),(1160,3481903),(1161,1121529913046376658),(1162,571996609764109550677863374870),(1163,3383607),(1164,4464634531777360658488),(1165,139100771688602),(1167,252231818252861462),(1168,1544765462205054998),(1169,30790016876566),(1170,16980418780),(1171,3449175),(1172,2810143),(1173,1292581477405999126),(1174,3383639),(1175,3547158),(1176,133052451061874),(1177,139104395796656),(1178,1292563332980850710),(1179,1139543209426657435),(1180,105565397712943),(1181,8486367013418729734166),(1182,1116998272918667321),(1183,1040432131183337622),(1184,1139536064882999490),(1185,136351656386614),(1186,2892119),(1187,1589819052812451862),(1188,113652014114619514331791416),(1189,1116998272918749241),(1190,869298643810304046),(1191,1589803107813351446),(1192,14315123807345938333762),(1193,7121285487298574753916),(1194,16980418748),(1195,480377561656164984347566645382),(1196,227056064061520),(1198,1085469776657129530),(1199,869297544769192109),(1200,133606032556210),(1201,16309330098),(1202,1139516821147631770),(1203,846779546229497995),(1204,1049434931854647462),(1206,129757674307752),(1207,102816149790886),(1208,129755929600175),(1209,508942495779045393),(1210,9150404794861318774800),(1211,9187564045974153863337),(1213,30790016876569),(1214,133606502359210),(1215,292766964349526054),(1216,3383631),(1217,62128917250122),(1218,9298280537558256320614),(1219,1121524407836917846),(1220,1139547611231748312),(1221,2744607),(1223,1121528814205796521),(1224,48384350666774),(1225,103908211294230),(1226,1044962120432017583),(1227,1040432130981970062),(1228,8412539552562175885462),(1229,1044926379458224199),(1230,15503745190),(1231,13208413754460270542886),(1232,8929061901823307538601),(1233,9335137994166119268546),(1234,480377259277109102104450097290),(1235,824254950485975175),(1236,16309330130),(1237,842269899086766219),(1238,1121528812863496361),(1239,1035930179346415643),(1240,16711983288),(1241,842274297670213779),(1242,132505715417264),(1243,3481969),(1244,103366643654795),(1245,13557538989),(1246,1116994424628682904),(1247,1035927976698904626),(1248,1116998273120780461),(1249,103366642786347),(1250,6567734513308464062525),(1251,8597218666330316988586),(1252,1067474072060125338),(1253,86749762600709384699387960),(1255,1896143544348737592),(1256,13872496542762679066649),(1257,1089957431755030544),(1258,1135028616360984765),(1259,851246855865507895),(1260,1540287703315832914),(1261,29058850871),(1262,13872496542762075086873),(1263,106394770402078996147478615),(1264,508942496047480849),(1265,15167774859),(1266,1026921331898515606),(1267,139104396001450),(1268,1508768004556062768),(1269,29058588697),(1270,139104597450972),(1271,123314123386405014953541657),(1272,2398346976349900914710),(1273,96722588838731328396992572),(1274,103915594293390),(1275,4464634531776756637721),(1276,1121530463808782505),(1277,1085473625686335657),(1278,10201784459),(1279,1085497268072218825),(1280,9150670554525783662760),(1281,1396163716999209010),(1282,767609269489856209101072556054),(1283,1139544860908855483),(1284,1657454966879428688),(1285,75264524628587072376348825),(1286,8412589092158076944526),(1287,56826413437437686773571754),(1288,1657386792259026961),(1289,8892357570907417673870),(1290,9187505471138766872729),(1292,13872496542762007986201),(1293,136903694680169),(1294,136905372786883),(1295,127558852821192),(1296,10402480198),(1297,16241942714),(1298,1139540462862344379),(1299,1139543212178342076),(1300,1094477526070509718),(1301,1094477526070542490),(1302,869297544030929050),(1303,8892204445222357557421),(1304,1094477525197996179),(1306,9187352347652193116329),(1307,1585320401323089945),(1308,136905573990569),(1309,1540297598853333017),(1310,124257498947757),(1311,851278746333962378),(1312,869298094457872553),(1313,1094498968359362743),(1315,134156727935186),(1316,30790016974870),(1317,1441220604597829661),(1318,111063225196653),(1319,2343067),(1320,9187523493234663153830),(1321,1121528813870252208),(1322,100067102228534),(1323,3579064714900986707990),(1324,931027632500442595834974445593),(1325,53332220182554),(1326,53332219740177),(1327,157234122432534),(1328,436896997308579865),(1329,16980394189),(1330,1099011914909311159),(1331,19193847863),(1332,193520221208656),(1333,1585333595798167632),(1335,436897547735875654),(1336,4464634531777360658457),(1337,851283145185796182),(1338,1085494517749383337),(1339,3579082729849721765910),(1340,869297543829495962),(1341,2809878),(1342,48384350765078),(1344,396364600662245398),(1345,396364600662482970),(1346,1085494518957400233),(1347,873804443132747949),(1348,193522167455817),(1350,869298644482064470),(1351,119311240331438),(1352,4464634540575601393744),(1353,12323465468970580385872),(1354,75264192533143952200892568),(1355,106115422855322),(1356,75264524642092373230608557),(1357,3514711),(1358,1094501714923724970),(1359,1139547611231781084),(1360,4612122915974116999197),(1361,194068164870200),(1362,1121523315305160857),(1363,157236001693722),(1364,8966144556550051135682),(1365,4169450606599229489222),(1367,193521630584924),(1368,193528609906780),(1371,131951059804241),(1375,824256049930616982),(1377,1121523315976634537),(1379,226505905635416),(1380,76473745663678469782438082),(1382,53332488568849),(1383,10201538649),(1384,23690141751),(1385,129755929600173),(1386,5369282586),(1388,463924093839401040),(1391,626472924513747514806054297794),(1392,9187577558973266985127),(1394,139104530301141),(1395,30790016974873),(1396,11806425149669825175577),(1397,101167352135815),(1401,15168258157),(1403,1135039062661112010),(1404,132506319167658),(1405,7158129430352400441490),(1406,1121502422705299632),(1407,66526292623385),(1409,103674724075314193145274424),(1410,7626953570371634206016490371997718),(1411,86749319824808420141703193),(1414,596757225045801650684908077250),(1417,1139543211641413819),(1418,1094477526137757862),(1419,103366643826845),(1420,76473745654662473696542925),(1421,3579064714901121007638),(1422,120960373448843),(1423,1085494518957547718),(1424,132506990485703),(1425,132506990485680),(1428,133606502359242),(1429,1094478076094660755),(1430,183624683593798),(1431,139102986281117),(1433,1139543212379734217),(1434,1026942224498704541),(1435,12212194982943049449538),(1436,1067477921022230682),(1437,183625354764368),(1438,193521630584920),(1440,4464548965583463874585),(1441,1121523865061089449),(1442,846844682865367743344960528406),(1443,8929061901822569136274),(1444,138554908754137),(1448,4612077867332855586845),(1450,1044962122311344322),(1451,1139547611097399465),(1452,9187505488733100589209),(1454,1089974476467519658),(1455,139102986518701),(1459,139102986395821),(1460,2343063),(1462,132506721845329),(1463,14564253847),(1466,103366643826861),(1467,1094478076094898349),(1468,139104597278893),(1470,1094478076094898330),(1471,247605539200120032794440384522),(1477,102816284008602),(1478,133606166577322),(1480,102266796220470),(1481,15089733922307694616582),(1482,117269494144196338226946082),(1486,1139516821147680944),(1487,8117513259411135201297),(1489,1049435481946013865),(1490,96218610016391),(1491,103366643802266),(1493,133606166700245),(1495,48384350666777),(1496,8966158076695654531266),(1497,73450582312183234219262006),(1498,1040428282691272873),(1500,103366643761299),(1501,94011398602774),(1504,571996609764109550677930729494),(1505,8929066404873044705419),(1506,114912589840528),(1507,94018377998374),(1508,873796744135131270),(1509,8966135548799832473746),(1510,1504258906900848657),(1511,1040432681274695830),(1513,1135039063399309484),(1514,130304678666394),(1515,15369437304),(1516,1085473625619234989),(1518,134706416558269),(1520,127008760782983),(1522,1035927976296177703),(1523,1121528813870399654),(1524,9298176929481348169882),(1527,1139547611231699126),(1528,138554572750960),(1529,62127104802833),(1530,138551350526011),(1532,16912220219),(1534,56630755123225),(1535,1080990364607578200),(1536,1540279456911474743),(1537,702630267789516861),(1538,16912957536),(1539,47832514355250),(1540,183626025934922),(1541,12323506031599903498314),(1542,12323506031598896865354),(1543,1026926829792256135),(1544,68915929924027608517173394),(1545,1026917483809177768),(1546,307043587818360484003345612858),(1548,7158183480145401471149),(1549,480377259350914093897645138054),(1550,1139547061408456877),(1551,1139547061408858300),(1552,105564660367424),(1553,824256600088977543),(1554,1135043461848514738),(1556,102816283992218),(1558,127008760971398),(1559,133606166544550),(1560,126456722677824),(1561,133606233923750),(1562,101716571013289),(1563,869297544769151130),(1564,1860043827621675046),(1565,9335142475223409205418),(1567,96218878623886),(1568,9335169526511208620205),(1569,139103389049005),(1570,139103388950701),(1571,842269349196808334),(1572,139104396050608),(1573,9187505475537685807239),(1577,1139547611231781052),(1578,124258371461295),(1579,102816753770665),(1580,76169411027715291604025498),(1581,1040455770549117063),(1585,9335115476166841483452),(1587,132506319184045),(1593,1121528814205984944),(1594,9335174003719671251113),(1595,139104597450940),(1597,1121529913381609641),(1601,9150404799260976144438),(1602,74959009283906837427200087),(1605,74960522106096258035064984),(1606,16644243545),(1609,1089954680358510679),(1610,1139516820946280621),(1611,9150449805020680085568),(1612,124257364713626),(1613,128104850071694),(1614,127555698098265),(1615,16711983256),(1616,58639839069350577686372486),(1619,702640713217220636),(1622,16912138299),(1623,7121276478999942758446),(1624,16175112368),(1625,1135033558256771143),(1626,292766964282376209),(1627,101167351849095),(1628,9150666051479267508390),(1629,1044962119425318983),(1630,9298276032309361516649),(1633,139104932995265),(1634,79172421288017),(1635,1135039062660710570),(1637,1026926829792256142),(1638,136350985945208),(1639,96768768712870),(1641,1085495068780265643),(1644,9335169527061702738093),(1646,1135043461781430389),(1647,842269348726972551),(1648,15235121320),(1650,869297544769167533),(1652,1121502422705234089),(1654,873801694353686703),(1658,1085463728873414798),(1659,1121529912039489715),(1661,1026926829926490257),(1663,842274297670353043),(1664,1094477526137757831),(1665,8412544060559849742471),(1668,102815746203699),(1669,4464621029226963206169),(1673,1017916331868340363),(1675,1135039062660751530),(1677,1040432681274720431),(1678,8523422683936205406358),(1680,1022438075786420378),(1683,7158178970498392998043),(1685,1135044011537268920),(1687,1022418831984132266),(1688,1121521114201645228),(1690,824254950418882710),(1698,102266125484147),(1700,133056343523430),(1701,1139547611231748280),(1704,133053390700598),(1705,1139544861982597307),(1706,12215058455),(1707,139103053217936),(1708,11544100960),(1709,102264782405655),(1711,126455381295206),(1714,9150620988537844391975),(1715,62128917282838),(1718,74962256293718159898493070),(1721,1441187618913443865),(1724,1121502422369714342),(1728,16913416288),(1729,292764765258956817),(1730,6442901527),(1731,16711983320),(1732,138555110088899),(1733,1099011913835569335),(1734,1139543210836107409),(1736,1121515067961442473),(1739,122408351372412926619615298),(1740,139100771704989),(1744,16913416278),(1747,1040432681274515591),(1748,837770698042949747),(1752,11843372707403870634032),(1757,127008760971407),(1761,1121530463808970936),(1764,132503030849622),(1765,15839371434),(1766,16174915754),(1769,869296444452053078),(1771,1139547611231740086),(1774,1139543212379472041),(1778,193528610037857),(1779,1693488165703065656),(1783,21542428701),(1784,35738087718941),(1785,35738154827802),(1790,76473450448211047400054960),(1794,1139547611097522352),(1796,16241868886),(1798,76473450448196203590320301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082594 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x92c6618313183d 0x7440680250a0e 0x370c5a480548497 0x116e4e7864c8717) (w 0xcba125c24b1b41 0x1c7c15489ef0ec6 0x11bc239873f0262 0x1e9c3f38765100e)) (q (w 0xc646891888df 0x1bf41c78811127a 0x15743ea82f7196a 0x944f68b130b8a) (w 0x141c3c688090fd2 0xe3e0d6801d101a 0xa944028acd0df9 0xe6c1c7846908ee))) (q (q (w 0x36844f3850709e6 0x7440688090fd2 0x1d9a19bc24b066e 0x12c47081bf034a) (w 0x744068da113ce 0x92e19b80250496 0x94189864b0679 0x1d9c00e880d0492)) (q (w 0x8c00189bc866f 0x9418987e9145e 0xe3e00e880d1986 0x117e503845f0aad) (w 0x33b219bc38f066d 0x203401287e91b92 0x21444fc438f803a 0x2a8c37544cd9472)))) (q (q (q (w 0x352c26682a1100a 0x1f5440487e909b6 0x744f6880c8b57 0x14dc1e88a688b7f) (w 0x23dc2df84690b7a 0x16ac49e832f0ca2 0xbdc19b87d50496 0x7440680251b92)) (q (w 0x14d422d832e8b57 0x15a42dc8811127a 0x1d9c6e485ab0aba 0x74406838f05ee) (w 0xe3e19b87d50496 0x87424689d10041 0x23dc37e88051512 0xa944c088710bd2))) (q (q (w 0x1934327865107a2 0xcbc39f83b50c92 0x201c17b83190b72 0x157440487e70fd2) (w 0x201447d86a08043 0x11a41e882a50dfa 0x20243f485c5076a 0x16ae0018c8c88b7)) (q (w 0x157432688710b06 0x14e22dec5691022 0xccc37e8211054a 0x13742de85bf8d42) (w 0x8422d851306ca 0x15a42b68811127a 0x20243d387e90aba 0x94125801d101a))))) (q (q (q (q (w 0xe3c3c683370faa 0x1fa42df40218312 0x16ac24545139012 0x144c32888f7100a) (w 0x20243f4836509ba 0x17042e183c108d2 0x170c23b85790f1a 0x1fa4266881088ef)) (q (w 0xaac23b44cd9012 0x1c7a23bc5c3099a 0x192442a800311ba 0x203423b82f7065e) (w 0xcdc3ea87a7003a 0x24f426d8d4a88ef 0x1d9c01084770542 0xcdc125801d101a))) (q (q (w 0x24f422d4021871e 0x15742b6878d1022 0x14542628a2f18a6 0x1e9c3f48021062e) (w 0x94125801d101a 0x1562010c3370faa 0x964248868b1552 0x245c4298289095e)) (q (w 0x202c19781650c92 0x136c26984dd127a 0x92c40487a70fd2 0x1f54260801d101a) (w 0x51c32d8628866f 0xa34257809904c2 0x2aa21c7c1650512 0x134424a8a470d16)))) (q (q (q (w 0x1d9c0f18af888b7 0x202c0b284af0922 0x130440487e908b6 0x204c525864910a6) (w 0x116e539873f0faa 0xcdc22d82a90c2d 0x8412587a70faa 0xbdc012801d101a)) (q (w 0x7dc190433783ee 0x7440684db1022 0x7dc01d43218f4e 0x16042b1838e8077) (w 0x116e43889030d4e 0xc8422d85fb0075 0x92c29e82d70f4e 0x204426080211026))) (q (q (w 0x134c405802509b6 0x2a3401dc01d101a 0x271a190c025066e 0x2a342698337838a) (w 0x64400e880d129a 0x61a23bc0250642 0x71400e880d1b92 0x131601283210322)) (q (w 0x131424a8a3d064d 0x644010824b14e6 0xc9e23b80250642 0x71419382391745) (w 0x203401283210322 0xe2439f4321803a 0x134c4088a8d14e6 0x2034012880b130e)))))) (q (q (q (q (q (w 0x13040108813003a 0x1932193c3210aba 0x1f5449e832f08b6 0x92c29e82d70f4e) (w 0x204401280211026 0xd6c01d84e688ef 0x12a419080210aee 0xecc142403b864e)) (q (w 0x1d9c1b281e91376 0xec26d84d90ad6 0x7440688090fd2 0xcda01dc3210496) (w 0x203401d81911b92 0xc9c2548025003a 0x374c51780028077 0xec00e880d0fd2))) (q (q (w 0xec19e82d3004a 0x4c435086fc8643 0xe2436c873f10d6 0x8440987a70b02) (w 0x2be2193c7d50982 0x193422d880b092a 0x24bc36c43378a7a 0xcbc2d485810713)) (q (w 0x844098d5511da 0x24f43ea88110982 0xcbc0df83368767 0xecc19387670b52) (w 0x204c12582d70f4e 0x9400e880d0042 0x24f43ea88110982 0xcde6768190864f)))) (q (q (q (w 0x943f48321064e 0x21a41c743218076 0xc2418285a903f6 0x33b43c6816508ee) (w 0x202c19e87d5127a 0xc840c484d3034e 0x1fa43b288071022 0x92c29e82d70f4e)) (q (w 0x7440680211026 0x7ee01d84c1004a 0x189c4358b950665 0x2641c782610d5a) (w 0x2660b2828d0512 0x2be432484911871 0xc143b3832f037e 0xccc1c3814684c3))) (q (q (w 0x245c44c8649095e 0x201c13080990c6e 0x2660b282d70eca 0xaa438f81f70005) (w 0x7ec26d89870132 0x14f401088130982 0x1e9c00e880d0496 0xefc0fa4099804a)) (q (w 0xd940df850b050a 0x20243f4856b0ece 0xb2c31d80ea83eb 0x12bc19e86ad0542) (w 0x44404c84910faa 0x1304012824b03ea 0x203426c84db0076 0x7ec4c387a702ca))))) (q (q (q (q (w 0x943f48337003a 0x2174257403b8076 0x17b457c81650922 0x261c6e4878d0ece) (w 0x84426088090f4e 0x74406803b034a 0xc9c12187668133 0xec0d2801d101a)) (q (w 0x37240c840998132 0x74406803b0132 0x746e4880c8077 0x202c24a80368133) (w 0x740d7880c81d7 0xec075824a8223 0x1a841c040eb8132 0x1a9c32486a30d66))) (q (q (w 0x62430e887d0ec6 0x6b42f688b310c2 0x1d94403816505de 0xc0437e82111012) (w 0x125430a41af901a 0xec125880b01d6 0x6bc17b897e81d7 0x5943ea82111026)) (q (w 0x74010824b0a7a 0x1e9c0758111004a 0x20120d7c0990f1a 0x204415085991562) (w 0x240c47b88d10512 0x7f42d7861d0c42 0x5940d7825912fe 0x1e3408887d501d6)))) (q (q (q (w 0x204c3d382110132 0x17d204cc03b0042 0x234414488110542 0x1fa40fe861d1206) (w 0xec00e880d02ca 0x3ae12c87a70132 0x1a3c247846f0919 0x44601088130c92)) (q (w 0x4b40ff808d0795 0x215443e89810256 0x14e41e888050222 0x84c10e82190dfa) (w 0xb5c3f3876501d6 0xec00e880d004a 0x2363d381650132 0x3363d380cd051d))) (q (q (w 0x20141e882b50919 0x33431c88f70a72 0x7440680211026 0x2dfa066c0990076) (w 0x7f40ff8051042a 0x1b9c2da827b0bf2 0x123434786911302 0xbdc188873f08e6)) (q (w 0x18ec14482a1067a 0xb5c3b288070bbe 0x1460b283d10dfa 0xcf46468c4b119d) (w 0x1cfc18881331372 0x1a6c246848f08e6 0x142c3b3818900a2 0x14e41e8853509fa))))))) (q (q (q (q (q (q (w 0x2343ea80cd100a 0x92c40487e904b2 0x7440680211026 0x59404c803b004a) (w 0x8744bf40518f4e 0xaa40cb408d82ca 0x23437e81310e3e 0x1cfc08586850faa)) (q (w 0xf4424685af08e6 0x84409869b0a72 0xec012801d101a 0x2363d381650132) (w 0x293c17a81ad03fd 0x9404685df115e 0x14440287a702ca 0x1fa424a84b680a3))) (q (q (w 0x264028880b0a72 0x74406824b0076 0x26401d862480a3 0x1443c6801d101a) (w 0x77403a408d804a 0x275423340cd8416 0x278c02e855107ea 0xef40668b8b119e)) (q (w 0x23429a8ced0a72 0x714104820b005e 0x1fa412580210076 0x1e3404c801d101a) (w 0x198200ec02500a2 0x2962010c435086e 0x26a012c6490d9e 0x19f4215840b0a82)))) (q (q (q (w 0x14621d848e8077 0x1a32046c59f0f3d 0x22f45dc8099821e 0x21e2066c1790fee) (w 0x1fdc45e80cd0386 0xc5c07640cd82f2 0x3360b680cd01d7 0x1e4a088c16d01d9)) (q (w 0x3d4174829b0542 0xc3c3ef80cd1082 0x65e08883150e92 0x78c0cb8a2b04f1) (w 0x22f2088c0cd0222 0x65e08881790fee 0x33408888c104f1 0x259c43c40cd836e))) (q (q (w 0x5b441380cd00f2 0x3360bc81970222 0x7a40764111853a 0x1d120cbc209186a) (w 0x98c6088449150e 0x6be3fb8827019a 0x192442a88bf0255 0x8240cb82110666)) (q (w 0x1f7c08880cd0542 0x33414f81c5035e 0x3b40d0869c819b 0x83c03782568223) (w 0xcba0d7c1c300b6 0x65c17741f590b2 0xa541498111036e 0x262088c299019a))))) (q (q (q (q (w 0x182417a811102f2 0x23bc3ef4099819a 0xa5c10482111822 0x209c3fb82f70132) (w 0x2660668609017a 0xa5c10780591349 0x26417782f30223 0x2660e280cd0fee)) (q (w 0x3363e682ab0f71 0x65e0ac85150ae5 0x283a0fdc2391769 0x339411781b7061e) (w 0x85607d874a83ff 0x19210cc4df07b5 0x18b4294421d843e 0x90c12489308497))) (q (q (w 0x9860e28cf484af 0x238213dc95d0095 0x23b2142c04b034a 0x2932144cd730186) (w 0x35411242958736 0xad61548ae6844b 0xbba042c08501e5 0x3772180c86309c2)) (q (w 0xbdc45043058422 0x87c431830101ea 0xc263628a188603 0x31da190c55d0f15) (w 0x1b8a193cb13102a 0x299a19bc5430a8e 0x12b21c0c0d10862 0xf341ec83d30cae)))) (q (q (q (w 0x6c21c3c8ff1132 0x69434e41b190a2 0xf0c039438f9a56 0x339418781e119f6) (w 0x26c4016807906d6 0x1643f843b38526 0x31d467d886500e6 0xef6077844a80e7)) (q (w 0x26c403983bf8322 0x1ce01683b30526 0x1cc11a8b9d071d 0x1ce14982650766) (w 0xa5c13284971a25 0xe541af851a871f 0x135c5b7859709ee 0x564456838f080e))) (q (q (w 0xe3e02e81c30526 0x4c1c583d5035d 0xd6c1cb830c835f 0xc361328d2b09ca) (w 0x8cc0e743b38526 0xe3c0d783b30412 0x70c14b829304ca 0x504104407380e6)) (q (w 0xc06b41af915a 0x53c62a8263039f 0xe3e131814d0696 0x269c2f685b3027d) (w 0x32dc14b88830b62 0xa4c4d8838f01aa 0xc6423f88cc8767 0x22e123813b0116)))))) (q (q (q (q (q (w 0xf0e40c86411009 0xf0c47080ef04a5 0xe4c0d5808b0322 0x4ea045c3970866) (w 0x7b417985c5023a 0x19e18b80670bda 0x19e0338cfb1739 0x2e7412880db0271)) (q (w 0x36e18b8cc3186e 0x19e0058067027e 0xe5c25e8d2b0116 0xa465b829704ca) (w 0xe4c1d989b1006a 0x3541ad80b90526 0x19a045c263071e 0x16542cc839509be))) (q (q (w 0x26c40148cb70116 0xd6c14983930766 0x2ff2014c38f01aa 0x20dc394880f1926) (w 0xd94219836280cf 0x22e4108a630786 0x15bc21984c717fd 0x298c4a0836506c6)) (q (w 0x204c65984128173 0x6405c884101e2 0x186c409408b8116 0x22a05cc82101e2) (w 0x6442cd80b90a2e 0xa41d9800d00ce 0x125c14980d51362 0x2d9a033c265071e)))) (q (q (q (w 0x5ac396408b9282 0x16b209fc8310efe 0x9e46d0813f0b36 0x22c6c080190506) (w 0x135c67084cf0322 0x19c25484bf097a 0x9944d883b30052 0x35400682970526)) (q (w 0x19c200cc38f006a 0xbdc17940298736 0x22e0e181ae80cf 0x125c1d089a300a9) (w 0x7244f3850709ee 0x26c400c801304ca 0x2d6406b413f8526 0x125c0de8af882d7))) (q (q (w 0x26c426d80790716 0x99409f8d2b0032 0x13fc40d413f8526 0x1c08788bc8357) (w 0x94e0c880190026 0x265c10381a50619 0xa4c1328d2b00e6 0x640e1813f052e)) (q (w 0x640e1820e80e7 0x14c1e24207852e 0x2f742dc820700ba 0x16642c983f302d6) (w 0x98c13281a5046e 0x213409f8013000e 0x6414989b105d2 0x28d40c8807304a6))))) (q (q (q (q (w 0x4c12982e9109a 0x1cc00c82931362 0x1c0e740538322 0x98c00c805303ee) (w 0x4b44c583ce8033 0x1ce60187d680a7 0x4fe55b8cc51035 0x6120b5c0f500cd)) (q (w 0x34aa103c29d0716 0x63a129c2c309b6 0x41c09d427982ba 0x81c16282bf04f2) (w 0x99400c800704a6 0xd841f888d6840f 0x2f6409e427986ba 0x22c4cc81070522))) (q (q (w 0x81c0e188a504f2 0x41e00c826504a6 0x99414e82c3031d 0x34742f941c38032) (w 0x70c14889b1040f 0x1dba0e1c01904ca 0x70c0de810f17aa 0x81c14e4107820e)) (q (w 0x99403c82c304a6 0xb1464f41bd8032 0x99430141c39362 0xafc60e420783fe) (w 0x36c60f425384ca 0x94c1b581ed19f6 0xc3c0ae815904ca 0x36e10381ff0006)))) (q (q (q (w 0x64103c4990271 0xc19e83ef19f6 0x255403c8a410576 0xef4129c0db0626) (w 0x130c3898a9084f3 0x1ac35883e91046 0x12844178cdd102e 0x80411d82350132)) (q (w 0x36c13282790322 0x1df2100c33d04a6 0x27ec11e8d5901de 0x80606d833d0402) (w 0x9940c782351151 0x36c10082e7077e 0x71427a420184a6 0x80415d818e84f3))) (q (q (w 0x80612980db04ca 0x15e415f8bd70379 0x36e06d82530402 0x33fa0dec16d05b5) (w 0x6f40c881cf1776 0xa640b08aeb12be 0x6f606d829b017a 0x257c2508a6503b1)) (q (w 0x12946a9883302b6 0x6f606d81bd094e 0x12945328d53031d 0xaec25084a702ba) (w 0xcd4177418f837a 0xaec0ff8c130c7e 0x35640778cae83b3 0xc3c5ba41ff8576)))))))) (q (q (q (q (q (q (q (w 0x36c0c781d903fe 0x325416d40db837a 0x63c1508320831f 0x11a40c782bd191a) (w 0x255452085c10b8a 0x6f622b8552831f 0x8d40b682bb0891 0x19a40de8ce103b3)) (q (w 0x1122100c31d0b76 0x8d40b682bb1146 0x304c19a82da84a7 0x249410083da8527) (w 0x63c129831d0526 0x19a4224418f81b6 0x8d40b682bb03f2 0x129418e85b90526))) (q (q (w 0x1ac3c487228403 0x8f411d82bd01da 0x8ee60982db0422 0xa4e1a7834b09f5) (w 0x290427e84a50475 0x143c06d818f0402 0xb1c44b418f831e 0x122c34d88af1022)) (q (w 0x11a439580db0f9a 0x143c2e28c8d031e 0x8ee64a82bd063a 0xa5e30c820104a5) (w 0x8ec14b8a411999 0x88c0c7c0db031e 0x1122111c0db0f9a 0x5b415d81f91b12)))) (q (q (q (w 0x32f42ec423b846a 0x204c1cd88411076 0x104a14bc59d1376 0x1dd43e482bb86da) (w 0x15cc14b87c70f7e 0x63c11d833d03e2 0x29da14bc22f01b6 0x1f1c3df8d5b06da)) (q (w 0xdc42488c24861b 0x214c1b6859f0966 0x1c92190c48b0d1e 0x1a6c457832108fa) (w 0xa5c14882bd0916 0x8bc21c8ccf02c2 0x63c656818f0446 0x11240b082968523))) (q (q (w 0x1ef43ba830d057a 0xa4606d822f0522 0xa4414bc17b199d 0x8bc6674291845e) (w 0x2aa4233430d82f6 0x235402e83990a22 0x1d41f9804503ba 0x262c605404582ba)) (q (w 0x1c9a0eec9830d8e 0x22141ee83c7175e 0xe6c4dd833d0542 0x10042ab855d03ba) (w 0x1bc139879b04ce 0x32342298045026a 0x138c24b834f08d2 0x5e41bc823b116a))))) (q (q (q (q (w 0xc3411781bb0412 0x36c0c782230522 0xc3646a8074808b 0xc8619e813703e2) (w 0x8240bc8045057a 0xc82022c22f0376 0xc8611782bd1172 0x221c104817900e9)) (q (w 0xcd6022822f0376 0xc8427d839b03b9 0xa4413980450872 0x4d406d818f0446) (w 0x6ec104817b116a 0x22c43564045845e 0x267c1b6880483bb 0x206440d80fb03ba))) (q (q (w 0x1143e0881f0e82 0x8240b0817b116a 0x4d411780db0376 0x8bc0dd820b066a) (w 0x2245e289ba808b 0x2260f88b230a6e 0x6aa0eecc0d04e5 0x774245848d07ba)) (q (w 0x26ec03a839b026e 0x17f447f808911aa 0x220c37488550d1e 0x27d415f8c9503e2) (w 0x2bf40f1820902f6 0x1d3a044c045045e 0xc320eec7cf0daa 0x16740968d5b026e)))) (q (q (q (w 0x27d40ee81f1045e 0x2bf44418c950dd2 0x22411780db057e 0x32545fc4045808a) (w 0x1143e082bf0113 0x2243e041dd81b6 0x2fe2044c04501b6 0x2b3c2c34223863a)) (q (w 0x2012139c5fb10e2 0x2082148c7c1058e 0xa443a0859d093e 0x207c3e0885f04e6) (w 0xa8415e82970e42 0x114117881b0112 0x3832044c1dd01b6 0x2242ce8821063a))) (q (q (w 0x8bc02287ed0f82 0x3562022c0db02ba 0x3562044c0451482 0x2084044820104a6) (w 0x36c3e080450b3a 0x1f1c2ce883a8113 0xafc0e182da83bb 0x8ec0b141c3808a)) (q (w 0x22402280db031e 0x5c09980d68113 0x8041928883053a 0x8d40b6825303b2) (w 0x22415f81c31482 0x1b2022c0db008a 0x9c2036c04501b6 0x226023819905f6)))))) (q (q (q (q (q (w 0x28fc2a88b39153d 0x15a44fe80e301d2 0xc6bc829d04e2 0x22419e831f008a) (w 0x15e45eb82db1986 0x63e03682bf01b6 0xeb42dc81450901 0x22419e818f15c2)) (q (w 0xb6c0368cc3008e 0x15e45eb80db008a 0x23fc354406d857e 0x4b457e85fd04ba) (w 0x206c09c8cc50636 0xc3908805018a 0x88c19e4089808a 0x1f0415f80890482))) (q (q (w 0x2fe2044c06d01b6 0x36c3e080890046 0x644077806d057e 0x1164073406d808a) (w 0x208418e850f0b8a 0x32341e187030b3a 0x51600180898f82 0xf0c1b38175185d)) (q (w 0x249c6468805085e 0x356409487030bf6 0x64403680ef028a 0x63e022800301b6) (w 0x1c840c780c51009 0x4d43a080fb0006 0x1140c880ef0f82 0x5d44cd413581b6)))) (q (q (q (w 0x175c1e18baf0982 0x1bfc6628c8d100a 0x7fc6ac81351092 0x3bc390881b028a) (w 0x1140c8806d0006 0x1254542413581b6 0x2246ac406380c6 0x36c036813500c6)) (q (w 0x32341e180450006 0x3bc022806d0006 0xf32022c0450322 0x66c31f406387c2) (w 0x30b45f08c3e80db 0x28743fb408982f6 0x10744da845081b7 0x10ba077cdc300aa))) (q (q (w 0x51621d8135818e 0x218200cc0190539 0x33844b0418f843e 0x99451581e300da) (w 0xd3452141c38336 0x15c40ecc14b029e 0x286438c41ff9182 0x21c4324832f0fc6)) (q (w 0x2df2100c5fb10aa 0x99414d829f0386 0x55e08781568387 0x122a111cc9305c5) (w 0x8fc29c423b8872 0x6600c829884a7 0x62138c92d0d89 0x4aa0b9c1730586))))) (q (q (q (q (w 0x7fa139c22b0ee2 0x12940f3405f80be 0x7fe20080d683cf 0x2c5a148cd1b0005) (w 0x15a42a942978632 0xaf63b482d0853f 0x9e215fc15b1415 0x287454c427f84fe)) (q (w 0x6c665881b0858f 0x318a186c11916a9 0xb242fb431992aa 0x50e14281428637) (w 0x12da18eca1d0911 0x57c50643218232 0x4461768110864b 0x9ca116c2390459))) (q (q (w 0x714105427387c2 0x9fe1fe827e866b 0x159a1bcc1c517d1 0xa2c13a8415012a) (w 0x31c15789dd01ba 0x1a1c31d85f1087a 0x18aa13ac92d0d9e 0xbc204ac0950cbe)) (q (w 0x1e2a1c5c31308be 0xc5c670438f8872 0xe56361812c8727 0x170a07bc21101ed) (w 0xc4c01543998726 0x214c46284ac8057 0xeb621d8a6e8743 0x1f321d9cd170415)))) (q (q (q (w 0x61a1dec717056e 0x66455f43bf8376 0x2400780748333 0x336066879e8787) (w 0x1ec43ef82ab107d 0xf5620e8576878b 0xfa60e981f1153d 0xfbe1e58c091989)) (q (w 0x2c521f9c2310ddd 0xfd60b6869d0342 0x13ea0a0c2390281 0xf6a205c4f303ce) (w 0x64a20ac15b02ba 0x101c1ed441d925a 0xe7c23d8a8f16be 0x10c6221835906be))) (q (q (w 0x1c0c21bc0d105c5 0x25dc1ed44498866 0x11ec54781bb1632 0x1b6c283835f1b9a) (w 0x110c20a87fb1346 0xdc410e81908897 0x1ecc02287e10f96 0x112c704883d0892)) (q (w 0x1f246ad82e2843b 0x105422189a316b2 0x8742cf87bd0866 0x2e7c322421d8e06) (w 0xddc0048ba50806 0x2d7c24b83db0862 0xe7c23d8a63151e 0x1c0c10e835906be))))))) (q (q (q (q (q (q (w 0x72a10ec4330886 0xddc0038031041a 0x16640cd81a1097a 0xf6c531849709ae) (w 0x11ec2e284f703c6 0x110c1ac839f0a1a 0x101c6a4420d843a 0x10ec5d7836706da)) (q (w 0x137c2cc8a150936 0xf6c51c856f06ca 0x87420a84430376 0x1c0c7048a23041a) (w 0x19140a1818286bf 0x1a3c24783d107be 0x31423e82e310aa 0x110c001849b0876))) (q (q (w 0x60e3818e09082a 0x21ac6b985c70e95 0x227434d82dd01f6 0x20f41ee8b3d06ef) (w 0x2372201c59f0286 0x101e38181b31126 0x100c1e88377091d 0x167c1b88d51080e)) (q (w 0x60c38184150886 0x1c0a1bbce09018a 0x9ec3224403911a 0x9ee1ee83df0f92) (w 0x3141bb840307a2 0xdde3818e090886 0x9ee381827b0885 0xb6416d850f054d)))) (q (q (q (w 0xf4413d4407858a 0x50c41e427b8806 0x5a2201c3dd0366 0x280c14786110316) (w 0xdb41b7863b0ba6 0x1a6c07f82e101fa 0x344247889d14ae 0x3f62cf87770ff2)) (q (w 0x167c07e83d10805 0x101c6a880d104f6 0x105422183770936 0x3824511820d043a) (w 0x5a60c181f70e06 0x15bc287821906c9 0x110c2cc8595054e 0x288c106821d082a))) (q (q (w 0x19d460487c88317 0xb8448f4219925e 0xe6c0b08a490432 0x2d7c2c582091892) (w 0x30d41ed8b790afa 0x3544068818b0542 0x5a421d849b080e 0x3824511820d082a)) (q (w 0x110c10e81830e06 0x2720b4c18306be 0x62c27b84fb186a 0x1164221818306be) (w 0x22043dc409d82d2 0x2744d1898882d3 0x13641ae835906a6 0x62e5c887b68307))))) (q (q (q (q (w 0xab41f682b902c5 0x83626c835b06a6 0x58c0ae879704b9 0x19a42c981b10342) (w 0x21445864219813a 0x86610c84a70836 0x15ac24283c10775 0x8646c38591166a)) (q (w 0x1b840b14219813a 0x128c04e856b06ca 0x7210cc21909b6 0xc8a013c027008a) (w 0x327c4aa8bd70596 0x15e423f894102ba 0xa7a10ec5690cd2 0x28e4021427b99c2))) (q (q (w 0xb3402142a78ad2 0x1154386435f86ba 0x125425681dc86df 0xf743ef43778922) (w 0xf6e46280268777 0xfb604e836710f6 0x4b406580cf0009 0x13c246869b115e)) (q (w 0x100e3328acd07be 0x32c067804f0009 0x2604095812d0796 0x123434d868f115e) (w 0x1bdc10687c907ba 0xd6c24281130806 0x1d643dd8c0506b2 0x28da002c469004e)))) (q (q (q (w 0xa740c540cb928e 0x10bc0b080bd01a2 0x7744628a150966 0x13cc59481bb0922) (w 0xf04496885309ee 0x2a3c24583650d1e 0x11a4219841b08a2 0x1422c809d004e)) (q (w 0x44e60287c50f7a 0x16541e0c54d0815 0xc162829b1a6a 0x2f40688d5b0316) (w 0x2aba201c09d004e 0x1f2457b83770d4a 0x16542cc82190982 0x1422c8469013a))) (q (q (w 0x101e0898c050f7a 0x58c0dd825d030d 0x10c600182cd058a 0x9c24e85270195) (w 0x10c424a840a8197 0x11a420380cb059a 0x44c2018c05013a 0x133c57b40cb88b2)) (q (w 0x32c4628681092a 0x2740138459000a 0x15a424a81bc800b 0x314a065c09d000a) (w 0x18f2089c50f1376 0xd7a065c0270196 0x1e5438b890b0226 0x1f040c187c907ba)))))) (q (q (q (q (q (w 0x9c065847b043a 0x27400287c50f7a 0x28e413d400588b2 0xb2409d40cb8ad2) (w 0x32c5ac80e904f6 0x6f425086690226 0x116423d847f0ad2 0x2102065c09d08ae)) (q (w 0x1e540b383dd041a 0x142ce849d08a2 0x115c52388c5180a 0x106c065809d004e) (w 0x4ee1d08ac68227 0x44c21885930982 0x116401384690866 0x7740de8491180a))) (q (q (w 0x32c22b809d148e 0x1304078813a8227 0x44c2ca85910862 0x6f4523849103ba) (w 0x167404e802708d2 0x301422c8457000a 0x135443d41138196 0x1d3c1b388c5166a)) (q (w 0x22bc4968a5f085e 0x314245869b0d1e 0x9c234849d01e2 0x16744198153013a) (w 0x160658c05000a 0x4ee24a8ac30815 0x32c0a984d90431 0x19cc1e641838226)))) (q (q (q (w 0x2bdc1ee83770d56 0x1664260818317e2 0x9c09d88c50862 0x2740658c0508b2) (w 0xaec0ee4183800a 0x162410c868117e2 0x140c1844f0866 0x32c0a98c050226)) (q (w 0xf02002c09d004e 0x3440c5829b1a6a 0x2740018027017a 0x16345ac839f14ae) (w 0x12742198153094e 0x301401383dd0f2a 0x11844d48b588197 0x32c2c98431073e))) (q (q (w 0x30141ee8795093a 0x54c04e8027118a 0x56c0ae81628197 0x2a3c0dd81e48227) (w 0x2d641cf844d089e 0x26420c1c11302a6 0x22e40c581e581a2 0xacc541818a8433)) (q (w 0x14200846701ea 0x27463d88c5059a 0xf74469421d82c6 0x373427e8bf10196) (w 0x221c0e3849109ee 0x231410c821d02aa 0x2745478c7b03ba 0x9c226844f0866))))) (q (q (q (q (w 0x54c5ac839f180a 0x60c0b182cd0226 0x60e20e89d88197 0x130427283770d15) (w 0x12742198bae8433 0x32c2288bab118a 0x2ff40ee421d813a 0x27410e838d04f7)) (q (w 0x9c21980cb093a 0xe6c1d6849c8197 0x8345f8421d980a 0x8361ef83dd06de) (w 0x8760138c05043a 0x9c46284d507d9 0x9c068805286bf 0x8721c6c35f0736))) (q (q (w 0x16641c6818b058a 0x58a10ec35f0196 0xddc00184f50376 0x1e5427e86a7093a) (w 0x213c1ee8aab0cde 0x130426c84df17e2 0x274013835f043a 0x10ba10ecc050736)) (q (w 0x127454d80c50876 0x9ac25682c50d56 0x28c0ee83db0982 0x12542ab85950b22) (w 0x244c2b584250922 0x1184602821d06ca 0x32c0138113073e 0x28e04e800502a6)))) (q (q (q (w 0x133c1ff821906c9 0x2fc4233889909b6 0x10bc1ee80f50d06 0x44c062879514c2) (w 0x54c013843b0146 0x1274602809d000a 0x2fc41ee87948433 0x9c602821909b2)) (q (w 0x8343ca4219893a 0x15ac1b2420d804e 0x2fc429985910a12 0x54c04e83d107ba) (w 0x8343ca80cb0226 0x12740138c050432 0x86609d88c4841b 0x28c04e80cb004e))) (q (q (w 0x9c10c820c843b 0x836051809d0196 0x1a9c35d83770b99 0xf741e6866f1302) (w 0x96c2cc8bf10982 0x28c065809d059a 0x866602820d043a 0x97457d82b3030d)) (q (w 0x152c0b184670376 0x102c24a84310b2a 0x28c10680030432 0x1404e81530196) (w 0x9ac05684668147 0x176c17f885a8197 0xb4048813f0a5e 0x119c0e7852d023e))))))))) (q (q (q (q (q (q (q (q (w 0x24e414e8323017a 0x644065804504ce 0x13ac27688e90412 0x6a422880e3082e) (w 0x163c0d284d7033e 0x74c17b84fd072e 0x14345ac8507004e 0xfa40218a39153e)) (q (w 0x15a43348005124a 0x23a2048c09d0146 0xb0c5f784eb0196 0x10c0488d4b153e) (w 0x28c002892507d2 0xeec49d40cb813a 0x1a1c435832f0fae 0x32c1fb8d55085a))) (q (q (w 0x66c16482c31866 0x2d640488d4b0542 0xbdc54f85070a1a 0x10cc013866903a6) (w 0x24941f480431472 0x2740518569000a 0x2462b48a38800b 0x12e2012c43d0049)) (q (w 0x92453a409d82e2 0x32e0ba80188147 0x13d2071cdb10665 0x47e29a85370a62) (w 0x6a63a686d50f99 0xa4a01fcd35007d 0x8360d181cf838a 0x24b448b85450859)))) (q (q (q (w 0x365c2d782f88433 0x1f5c6f887c0843b 0x361c02142938e82 0x125405740438122) (w 0x27e04f8cb88123 0x4b41ef865d0bf9 0x1f942af89f68567 0x111c24783d111c2)) (q (w 0x123c2c384c10776 0x111c4f5869b0db2 0x1c6448087a10fc6 0xd7e47083ba85f3) (w 0x93a049c3830125 0x1f52127c04b050a 0x4ac2fe88ff1676 0x2984001871886ef))) (q (q (w 0xddc1ef86f900e2 0x30bc61887dd0faa 0x27621c1c02f0062 0x19ac010839d0e62) (w 0x27640028c968043 0xf4c59d866f124e 0x1ee45c980ff0042 0x1f641c087a11452)) (q (w 0x1be2010c75d0fa2 0xacc002800319be 0x10ec21387e30e32 0xf7c56c43818872) (w 0x1c6400180710df2 0xe0c0108381175e 0x1f743ea802d0036 0xbc0188c2f1862))))) (q (q (q (q (w 0x4143af401b8fae 0x233c5c5402180b2 0x1ee40258bf48703 0xf441dd810d047e) (w 0xddc3af807b00ea 0x6c3eb80f500b2 0x8fc02587e48707 0xeec00186f90b3a)) (q (w 0xddc38c83d107be 0x30c43eb80fb14c2 0xf441af43778952 0x23fc2568b3b0982) (w 0x17ec2fe81470d4e 0x168430387610cb6 0x30c43ae87d10fca 0x1bc1c041478952))) (q (q (w 0xf7c38c86f90006 0x23fc3478b3b146e 0x6c3e985fd10aa 0x2f40e1435f8fae) (w 0xe06533812d0f42 0xe040a3847306bd 0x1ce41c183770f72 0x1be20a3c7d70a7a)) (q (w 0xf7c1dd84c10572 0x11ac59d838707a2 0x17f41af8c2111fe 0x40c1c088f1062a) (w 0x1f643e9853d0f72 0x30c43eb801b0fa2 0xf4456c41038952 0x104c61087df050a)))) (q (q (q (w 0x1f8c23f8b2f0872 0xb5c2ce80050fca 0x12a461887d70206 0x8600d81470042) (w 0x25f4610850f17e9 0x9a410281710f72 0x10042ad8c2d00f6 0x1f7424a89e30ebe)) (q (w 0x6e3ea801b0042 0x31d2010c3e90085 0x15a41c5807905f6 0x15a448580e88087) (w 0x3a621c842a80f7 0x202c41c8a6b1031 0xcbc10882288207 0x2b3c53841478666))) (q (q (w 0x53c0868888840b 0xd9c0a2422989f6 0x2f840be8d6c84d3 0x5fc04f829c8573) (w 0xbee34b84f4813f 0xc561a88ce117cd 0x14fa072c0e51031 0x332c19a42038406)) (q (w 0xdde4538a1086bf 0x1ea439085e1103d 0xbec68b86be8703 0x6b40eb42fb838a) (w 0x4e40618a790707 0x1e6411080030e52 0x1c2405680450f66 0xc4418d89de8443)))))) (q (q (q (q (q (w 0xcf45ce880f1262 0x2154150868f17b2 0x1ecc3fd812d1492 0x203a12bc257008a) (w 0x1ecc12b838781a2 0x20f412c881d008a 0x59406442218442 0x240c123828f173a)) (q (w 0x237454b85fb1262 0x2b9c15082af1086 0x88409b87290186 0x1143d98799015a) (w 0x10e443f40c984b2 0x114064826e8443 0x203c111881c8193 0x1ca402287b30186))) (q (q (w 0xf9c1f180948447 0x122c24780dd0822 0x256157844713a2 0x88e41e80030445) (w 0x11f212bcc93101d 0x122c34d880f115e 0x11cc5898844871b 0x207412b838d08d2)) (q (w 0x1d2c00182230e52 0x6ca064c0c90c66 0x123c41e83d11b1a 0x1a3c421844705c6) (w 0x237442a8443000a 0x88e02287b30186 0x32411180030e51 0x1f0c3cc40c9903a)))) (q (q (q (w 0x111c06487e1056e 0x141c47c89ec8447 0xe5e234818d108a 0xbdc2d48c771089) (w 0xe5c3c58b410aba 0xadc2238223107a 0x88e06487e10e52 0x95e39482570719)) (q (w 0x2cf449884331685 0x211426088f716ce 0x230c07186530ca2 0x1e6406487e1043e) (w 0x314472438d87ba 0xa8400c8161101e 0x1f843cc821f071a 0xe3600284690192))) (q (q (w 0xf440b0803d14a5 0xd9c267848f097a 0x21545d788370d1e 0x10ec062847d17fa) (w 0x1e641c6883d101e 0x8447028836807b 0x8744878165108a 0x203c6aa892306d2)) (q (w 0x1e6441487f90eee 0x1ca401e87b30552 0x210c12b80c90fc2 0x111460a421d8446) (w 0x2cf407183af0882 0x20a43fc83dd02a2 0x1e6406487e1043e 0x193c32889b711ee))))) (q (q (q (q (w 0xaa410e883d15d2 0x1416b803d0f66 0x1e64111884304ae 0x207406487e10e52) (w 0x8441c1403d8006 0x10ba064c04b13ce 0x3362071c36d0872 0x1f2a0a8c24f03aa)) (q (w 0x2f245c541d5974e 0xcc01686b4843b 0xce157828c805b 0x27b209ac43d0269) (w 0x24cc51342239bfa 0x125c01484f2849f 0x78c298402989a6 0xa42b98931188a))) (q (q (w 0x312402583d1049e 0x14283803d1056 0x8cc11c89308053 0x211416b803d0052) (w 0xb1414d40298b3a 0xe0e16b800484af 0x1eca1c6c3eb1679 0xe1e01e8371070e)) (q (w 0x215434780050719 0xa441e881d0256 0xf40e280298f96 0x47c604883c871b) (w 0x26ec0f481f10736 0xf413f8b5d092e 0xf7454989308743 0x7ec49843ad807a)))) (q (q (q (w 0xeb601e83ad107a 0xebe01e8c351261 0x125c1b688c909f5 0x23fc1d083ad106e) (w 0xdc41c381290bfa 0x203c1c6881d007a 0x7141d740298052 0xa407d87cb007a)) (q (w 0x964070812c871b 0x3860e28b8b0412 0x19ec4d987b301a2 0xf44d580f5174a) (w 0xa407d87cb101e 0x274c3a5838d1262 0x10d459b438d8e12 0x13c1d383a1873a))) (q (q (w 0x1a3c1e5848d091e 0x4b42fe885511fe 0xe1c40781b306d2 0x20a43fc838d00fa) (w 0xe82027c81d0052 0x123424780490762 0x23fc34780810796 0x4b42fe88550bd2)) (q (w 0x8dc498404987be 0x203c1b480490e12 0xf441487f9070e 0x1f6108881d0052) (w 0xb740ea404f809e 0x20617b80f5007a 0x6ca0eac2150f95 0x3f43a580b70b8e))))))) (q (q (q (q (q (q (w 0x2e9c3e580fb05c2 0xdc43d9880f1926 0xa407a803d03ee 0x1eca05bc729103a) (w 0x2da07ec04511ba 0x2060148081009e 0x27c400282591715 0x28d43d980c30552)) (q (w 0xa407a803d0ff6 0x24c403e804f0e52 0x1ecc04a828a816f 0x21c42f788f7107a) (w 0xe5c1b88387122e 0x111c324864d0ca2 0x210c3608b41056e 0xf441487f9016e))) (q (q (w 0xbdc0278729103a 0xc7c0ea40958102 0x20404a87e10626 0x6ce22180958052) (w 0x203c649888b10fd 0x20740d983110e96 0x1ecc0618095108a 0x6ce0278729008a)) (q (w 0x111c438868f1291 0xa8442185fb10aa 0x6cc19e8ce901fa 0x13c394881d007a) (w 0x254422893100fa 0x3f65d3844280fb 0x2d0415b84470319 0x20417b80b71086)))) (q (q (q (w 0x254422807d0fc2 0x13e40e804f0e52 0xe6c08f83951079 0xdc41c389bb030e) (w 0x78c0f48159103a 0x1f601e804f03e2 0x3ec3a5849f01f9 0xf43fd8c190f96)) (q (w 0x1f4027802901ea 0x16742be8844807b 0xf40f082f30f96 0xa407a804f00fa) (w 0x7ec2698cd28053 0x133c190403d845a 0x8e401e404f8106 0x1f621181f2807b))) (q (q (w 0xe72040c31319d9 0x199c1b983cb0002 0x14144a883cd0caa 0x1234544843f08e2) (w 0x26044db88f7091e 0xf74324864f0ca2 0x2560f48d2e8003 0x1140fd82331841)) (q (w 0xbba05bc17b0412 0x5ec1048d1b012a 0xf2c26089e8812b 0x1be401883e1097a) (w 0x97411889570736 0x1f6c0d0807903d2 0x1f4c10482110d6a 0x71405b87df02f6))))) (q (q (q (q (w 0x262c5494031808a 0x179437c83e1025a 0x32dc05e82df00de 0x1f4c1318031179e) (w 0x1f7c0bd86b50fb6 0xc602281c5016e 0x29c4d380610ebd 0xc449f8b8b012a)) (q (w 0x3082018c045038a 0x5ec104804504ba 0x265c02e8d1b186a 0x2844260820280bb) (w 0x11402e875e80c3 0x3c043807480bb 0x5ec4cb820900ba 0x1f5c445823a80bb))) (q (q (w 0x13c43f1846708d2 0x2f468d8c2d1a62 0x2ac0bd87d50376 0x1740e3875f014e) (w 0x5a202ec045127e 0x24fc02e8035185e 0xd6018817b008a 0x82462d81a70371)) (q (w 0x1760bd80450d92 0x6942f68a9d1841 0x1f6c619849500ba 0x5a401a817b008a) (w 0xc602287870062 0xb8a01ac37700c5 0x1c643eb805d8876 0x12543458bb0810f)))) (q (q (q (w 0x2ae6178028812b 0x255403640b786ce 0x21c42c2406d8626 0x2a0c48f85fb0956) (w 0xe2c3f9855d024e 0xa8403682ed097e 0x4c64287ff0692 0xd3c1a6829f001a)) (q (w 0x254c38e80c7002e 0x74189833d0b46 0x3d402280810f4a 0xbbc61a807880db) (w 0x259412c8ae681fb 0x254c38e80fd00da 0xcf415089550b46 0x20402287a50626))) (q (q (w 0x3d412c851e80db 0x5640db83e505de 0x1b402287a50542 0x11400e833d0102) (w 0xaa036c31312aa 0x1b60368235045e 0xc4c036804506e9 0x1140df8c3a80db)) (q (w 0x7842b48c8a8103 0x3f6189804511be 0x28940e982511915 0x49e0ac8313008a) (w 0x4e20b4c06d0005 0x8c1208127023a 0x3f4516806d173a 0xdfa011c08102d2)))))) (q (q (q (q (q (w 0x8c0ac82d30ad2 0x8e022808102d2 0x25540228dd70085 0x10e66180230626) (w 0xac63a82471aad 0x42c09c40818046 0x31d4123831305e2 0x272207ec0230056)) (q (w 0x2d7407e804d05da 0x1140218081144a 0x270c52440818626 0xabc39240fd83ae) (w 0x239407e8d6502ca 0x594481875081fb 0x84437285fb067a 0x3f602280fd025a))) (q (q (w 0x17ec0d689030991 0x4760b2812d0c3e 0x206440d84c30701 0x2922093c81f17ca) (w 0x3f4123833d0542 0x59617187b081fb 0x3234189825901fa 0x355409380230056)) (q (w 0x74040806d0322 0xb8c17f40fd808a 0x3f417880f51502 0x49c64683131aaa) (w 0x74040806d0322 0x1146aa40fd808a 0x2a6c1b6842e824f 0x1c84157828d0c72)))) (q (q (q (w 0x207c5f288190f52 0x740408c8d0322 0x6ce093806d008a 0xc4c41c82af064d) (w 0x10bc4f58686836f 0x323407e81b706da 0x49c022801d0102 0x47439240fd8366)) (q (w 0x1b40c8831301fa 0x32345fe406d824e 0x1ebc38a8081003a 0x295a036c04500da) (w 0xaa07ec36d07be 0x1a3c24783d10146 0x4b417188550f62 0x7464187a91aaa))) (q (q (w 0x1b40408023008a 0x22bc31d8a04824f 0x12ec1b3842f0d0e 0x30cc5ae8c1f09da) (w 0xcf4150819b034e 0xac0228313048e 0x8c00e8c8d1aaa 0x49c03680450102)) (q (w 0x8c04082068047 0x23c41c402382d2 0x129c03c406d8f6a 0x49e2ad80288103) (w 0x307a0b4c17702a9 0x4643f941b38a7a 0x6de47480288233 0x6645e78c1b1999))))) (q (q (q (q (w 0x23fc03041b98ffe 0x2f409685fd136e 0x22c41f83e10372 0x8440bd8007105e) (w 0x2042030c06f0e16 0x20fc4f0808b81a2 0x30440a0870b0fc6 0x1ffc107820900de)) (q (w 0xbcc17b82f51462 0x6e651587b5105e 0x96404589350259 0x28ac0b087b505ea) (w 0x5bc10441b98372 0xcd20e9cc0f0cf2 0x22c477402f805e 0x1ed401788e30117))) (q (q (w 0xbe17982f71456 0xbdc01782110115 0x1f8c51582f30f6a 0x233c179882f03a6) (w 0xbe3ff82f50372 0xf842ed84fd09e9 0x20fc23680710e16 0x5e43f181af11c6)) (q (w 0x20bc17b826f008a 0xbcc004802f092e 0x34411b80e08117 0x333413b80751022) (w 0x1ed401782d11876 0x221c045869f04c6 0xbe17a802f092e 0x22e17983171999)))) (q (q (q (w 0x714017849505a1 0x9dc6238ccc81c3 0x33340708378835f 0x9ba045c1c50116) (w 0x1d41e1802d179e 0x30cc61a81af05ea 0x2ed411b8171034a 0x3860e2808b005e)) (q (w 0x30cc07080611785 0x22c5da8171034a 0x71401782f5035e 0x33b44178140805f) (w 0x1863ff802f05d2 0x1f8c439829504e5 0x20bc030883f1822 0xba467680ad01ea))) (q (q (w 0x1c438587ff005e 0xbc02c80ad0d3e 0x303c6f987e280c3 0x1d41e18afb0422) (w 0x16407a87ff105e 0x18417782f7005e 0x43434f4061838a 0xbc02c806100e2)) (q (w 0x186518802880b3 0xfe450983bb15b1 0x1f543ed87d3017a 0xeec13087b88117) (w 0xacc52b80fb0df2 0x30c400d808b1502 0x6443eb87d50e72 0x22e49c80310fba)))))))) (q (q (q (q (q (q (w 0x6c61083b90279 0x16642b5836509be 0x1f8c38c82c50b2a 0x22c21984390876) (w 0x1f6c3e989390322 0xbea070c7d70faa 0x2a946eb827f062a 0xacc3ee8005092a)) (q (w 0x1f543d080d10fb6 0xb3464d8598827b 0x4f437c83b91842 0x1c64001813d8036) (w 0x10cc21c843b0fc6 0x6963ea80e10fae 0x2a041b3887b1861 0x326c13b87b901f6))) (q (q (w 0x84402441af8faa 0xee444e820b0df2 0x284c61083bb0376 0x1f6c3e987d90fa2) (w 0xda400d8049835e 0xf4406441af8faa 0x122c2478495118e 0x1f7c5fe868f0fba)) (q (w 0x4b4171871910aa 0x6940d781910006 0x1f5c07087a101a2 0x1f72064c7d50e72) (w 0x1f7c5fe85091652 0x1f5400182e30e32 0xe7c1b480490fae 0x22c3d080d10036)))) (q (q (q (w 0x1f5c06487d50e72 0x326c50984e48093 0x4f409d82c50b32 0x1f6c3e9801b073e) (w 0x1f8c38c800306b2 0x12421984390876 0x12606487d50fae 0x306403d8003059d)) (q (w 0xe642e081ed0a32 0x12841a78ce10726 0x8c419240438086 0x8cc667407b846e) (w 0xf7c482812c8117 0x3864be80288193 0xa209ec5550051 0x155c01441a58aa6))) (q (q (w 0x6e624a8028835f 0xa20e9c8cf0051 0x14f413741d58aa2 0x7b62b4802883c3) (w 0xa20f9c56d0051 0x100401441fb87fe 0x81e13280288407 0xa210ac53d04d9)) (q (w 0x99c014422d8ad6 0x90629e8496845f 0xa2123ca430051 0x21ec01442518a02) (w 0x99620c802884c3 0xa2133cae50051 0x1ccc014426d9652 0x9ce29e8b4684df))))) (q (q (q (q (w 0xa214ac53d0a91 0x14f45ee429f9766 0xb465958028859b 0xa2169c53d1839) (w 0x1a0401442e9984a 0xbd622e802885db 0xa2188c53d19b1 0x2994014431f9a02)) (q (w 0xd364608028864f 0xa21accb150051 0x3624014436998a6 0xdce6c5802886e3) (w 0xa21bacbcb0051 0x2ddc01443779592 0xdfe6eb802886f3 0xa21c0cb8d0051))) (q (q (w 0x14f415e43878eae 0xe2e29e8b5c857b 0xa21c6c4830051 0x39c014430b8616) (w 0xe5e523802881cf 0x15821ccc53d0885 0x14f40fc439d8a7a 0xe7e400802883f3)) (q (w 0xfea03fc07f0051 0x14f41f543a18a7a 0x2be0578028874f 0xa21d6c8fd0051) (w 0x28ac01443af99ee 0xf0629e89a08763 0xa21edc6690051 0x2df401443e19866)))) (q (q (q (w 0x6f60de802887c7 0xa20ecc1d90051 0x17c01441c38386 0x7fe0ff802880bf) (w 0xa21f2c9630051 0xa9c01443e787d2 0x4ee09d8028854f 0x288a1f4c53d0829)) (q (w 0xfd401443eb8a7a 0x246048802887db 0x54200dc01b0051 0x8401441518a7a) (w 0xfd645d80288043 0xa2026c53d0099 0x25401441df83be 0x1260248028812b))) (q (q (w 0x1be2014c0430051 0x8c3db404392ea 0x11f421d889287f3 0xffe0dc82fa87f7) (w 0xe3c54883df0085 0x252c1da44018872 0x14cc26084010fae 0x1c2c1ef806c876b)) (q (w 0x8444ff83b5103e 0x6e403643b59646 0xe3c00181cc80db 0x23dc0dc8102839b) (w 0x252c0a38651011e 0xf4403681cd0fae 0x17042ae801d076a 0x17b40f481eb0322)))))) (q (q (w 0x84412282430466 0x14540ac82831646 0x1b60ae894108d2 0x5740ac85ed13cd) (w 0x1b40ae89411266 0x65a036c5151146 0x145403685c503d2 0x1b42e281e301c2)) (w 0x6d8a2a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6510960528476104438311728362045469),(1,1425561),(2,2039994),(5,125355869667463),(8,125355869667467),(10,1040456873416163496),(12,1121499123901980838),(13,105562713768000),(14,1491030),(16,1139547609688113266),(17,16980123835),(18,124528251687765581784162329),(19,1523798),(20,626472924513706957667308994674),(21,1139516821147582632),(22,102816082485383),(23,1116995523670392952),(24,127005874454574),(25,11437526291493953937430),(26,508963937195524113),(27,8560329705972183711912),(28,9335174031757284933784),(29,15054083459546891345990),(30,132506654728361),(31,8412539552562175746198),(32,508966138500882524),(33,9150449851753615007760),(34,1581239),(35,9335174024610325127337),(36,105563586183232),(37,139104395854000),(38,116010692010099),(39,1121528813870399661),(40,1585320400987488281),(41,4966629398),(42,1121528813870317752),(43,111611974123661),(44,1116995523670302840),(45,96768768655499),(46,508960090045489174),(47,6936818045460558168178),(48,842266599142613106),(49,183626025713681),(50,35738087718959),(51,102815746965565),(52,1116992773347090489),(53,94569275457552),(54,9335169526507382915127),(57,864776898751496253),(59,7158165463548002771082),(60,125356339462312),(61,1026918033564770446),(62,606662256222175263997708968090),(63,124257096065138),(64,134702188298408),(65,1121528813870252205),(66,65288783350142316842197135),(67,7084234333576074100758),(68,1040455771018879149),(69,132502896615590),(70,102266796138550),(71,3800421136335905357871),(72,127003996086386),(73,136128400686889749762659555718424179056646),(74,8892371100400816242802),(75,1121528813869990061),(76,1080966727188471920),(77,103375628089503363965288518),(78,9150666051479267565737),(79,74962256293718160435232903),(81,1085494517749522601),(85,127006881923186),(87,124255217016946),(88,1139543212044017839),(91,127004734013511),(92,138553901383804),(96,123615100178949695544115210),(100,53332488142865),(101,9187518983037966016681),(102,9150449853955188408377),(109,136904701403248),(112,129757875617906),(113,12618117938603604238358),(114,1035911484024758359),(115,127007150415986),(116,12618117935304398225478),(117,9335133469124001595504),(118,131952939434096),(119,9187564043223495475352),(120,1134990677303369817),(123,97317986623510),(126,3800466176732372844561),(128,37783396411920546150154262),(129,1585403423712133200),(131,9298280512273448853643),(132,111611772813446),(136,58639802157850232190361751),(137,16913309882),(138,1139514072368562344),(139,53332488683542),(140,15570853990),(142,6936818001473649893398),(143,8892393620045468917930),(144,9335137993064527020204),(146,252231819058167830),(147,124258908258418),(151,206716307021912),(154,12618117929805699014681),(157,1121523315305431154),(158,134155586650226),(159,16107307089),(160,1085492866535792815),(161,1139543212178407569),(162,12618009843414642122777),(163,96722773211589328304087096),(164,873790146729820294),(165,873792345753075846),(166,873796743799586950),(167,124804368777350),(168,626472622171486023923079970931),(169,16913031354),(170,873791246241448070),(171,7158178968847783182470),(175,13087637672),(177,138550948757672),(178,8855256863844986175510),(179,1134986279256858705),(180,8523269553301463646346),(181,102815746203675),(185,1121499123834757255),(192,8523413684433464967302),(193,4169428084752198066258),(194,1035923583082487942),(195,8486322025807343861928),(197,138550948839478),(198,4612231005115496538168),(199,4169256927622641041446),(200,1425454),(201,226506979418200),(202,1040455771018903687),(204,100617193595030),(209,11806790008317904691256),(210,134155586912370),(212,1288165845353332856),(213,131951596798041),(215,134154512908402),(216,1085489020795371696),(217,1139547061005811827),(218,136351925117048),(219,1139547609016713330),(220,15504007282),(222,134155587002482),(225,842273745968218226),(229,837765199746654346),(231,13087760559),(232,96218878623889),(233,7158178972145177116786),(234,124808731189362),(235,26391433527318),(236,56524034345510701504708722),(237,134702188167317),(238,138553901662310),(239,127004734177394),(240,100067571810419),(242,48384350666807),(243,15906201768),(246,139104933027954),(249,139104664330354),(250,292766964886224918),(252,6863017558368448749683),(253,14295916658),(255,950343094393421938),(256,710652543034858720026270597176),(257,14161174642),(258,5608355197738652499993),(259,102816619585650),(262,1441254696840339512),(266,102266796662899),(267,116010960470195),(268,1022573837773095336522956595222),(269,1121498024323154006),(270,58639802121807689665298566),(272,12987070844371909402653),(273,76473561187226133103878320),(274,824242854582894678),(275,98412129615927),(276,7453326879525700714630),(278,136905641074802),(279,100617327632498),(285,1585333595798208599),(288,15436898419),(291,1017928977057505394),(293,508966136890081328),(295,1139543212178243760),(296,9298276030116244635762),(297,1085495067505189009),(298,129755929501869),(299,1121496924475826326),(301,1121528812863299737),(302,13557440685),(303,4243142982560129671197),(304,127558852591730),(306,124259109585010),(307,139104060350578),(308,12618469216075332902937),(309,102266796662930),(310,129757875880050),(311,9335137989767670087794),(312,15237537589268316872726),(313,6863013045421294633075),(314,849264348114804446113095409689),(315,102816082632846),(316,129757540212911),(317,9298194943324396904473),(319,124257364730029),(320,124523639335178673135697940),(322,139104395853993),(323,183632468435031),(324,35738154885145),(328,1040432681274720409),(329,864793393506287664),(330,6899902032168378056819),(331,139100771729565),(335,68311208710241123220471862),(337,139101979762863),(338,8892357580805304238225),(339,9335174022963070861426),(342,9187564032778806075537),(345,463924093771759633),(346,35737819299865),(348,9150666051479267565703),(349,508963389251977303),(350,1117023007769780336),(351,9187564028380759531673),(355,9187564043223696793773),(358,134705007009907),(360,846779544618819698),(361,1139547057717354611),(364,9335174016363987919017),(365,1026921882392559784),(367,7158165463545855164550),(369,62128917250070),(370,1080917242789150742),(372,1135043460707270770),(373,139100771688603),(374,127558852608114),(378,69520134538887693547716722),(380,74960485185570016083058752),(381,1135039062660833455),(382,292766415130435606),(383,1080990361923018823),(384,842270994436988975),(386,1139543212379414577),(387,1657452763560812561),(388,7627032798534148470356282938957846),(389,1040432130579021938),(390,127558852821209),(392,9335169526508390031475),(394,9187564043226448232616),(396,1139540461520175292),(397,1121528811387101353),(398,9335174031760842088676),(399,842274297670066290),(400,127558852821201),(402,1026916933852004494),(403,1099002566443196530),(404,16912375894),(405,132504909906065),(406,1085497268072161446),(410,102816149790862),(411,4464630027627306311705),(412,8855473036627100229657),(413,124258371461259),(419,1121528812326428817),(422,846779546565165170),(424,125355869667495),(426,9298275991627162722397),(428,842274297670320242),(431,1026926830463344782),(433,9335174029561080512725),(436,1139547610761625714),(437,869297544769175725),(439,138550948528144),(440,138555109695602),(441,1098993770350174322),(442,8338874179505261527154),(443,76473745632148872465236082),(444,846779546565189746),(445,9298095856989594681456),(446,13208337187767973240879),(447,1139547610426032242),(448,127007150391410),(449,2039867),(450,113643491624268673533354039),(451,1139547610761543794),(452,3088406),(453,846779546498056307),(454,1099002566376079474),(455,4464634536726975143992),(456,1085497268072161425),(457,1139535512979595432),(458,62128917135382),(459,134155922456690),(460,16912957555),(462,1139543209829310579),(463,69520134534379144305754226),(464,76473708761177622731669619),(466,4169401060404111048752),(467,136351925035097),(469,102815948316826),(470,107214867447922),(471,1121512317907263602),(472,842273747041992818),(473,9298240001316742316174),(475,15168282794),(476,96218878451854),(477,1080969470195408960),(478,9150422813657874776121),(479,8486322025807343886504),(480,6863013051470286495859),(481,9866182799),(482,9150666030035837517881),(484,3247018815225808371782),(490,138555110105305),(491,29059629208),(493,16376160370),(496,127558852329586),(497,846779546565034098),(498,15369388146),(499,1139547609687761010),(500,15369453683),(501,13087752307),(502,842273747377660018),(503,183628106440778),(505,96218878451851),(506,102816619257970),(508,869297544634531894),(509,53332153073689),(510,132506319282349),(511,9298240004066326732914),(517,15168258216),(518,869278292845461520),(519,594245071879327059109264850984),(521,62128917250118),(527,139103053504685),(528,121506505072786),(539,508960090113105975),(570,307039356319737415769300418588),(572,138548666589208),(574,19193847833),(585,100616656593031),(588,139104865443997),(590,138550948593688),(604,9150666051479267565734),(613,1040455770481967273),(628,1117024664621220008),(636,1080966175620202523),(641,138550009200755),(656,86744892178375571109584952),(657,120959836307539),(658,37783396411920547626623001),(659,837753100084912186),(661,702645111263797276),(679,8194885791725961331987755015806998),(690,102816284008587),(697,9150670557827942449320),(698,9335043359741347110937),(699,138555110105300),(702,16979992749),(720,224308694499386),(722,309521583996816496009782427728),(740,68915745411550324989280394),(741,111612981035178),(744,105565599457344),(746,105565599539264),(755,9335137975472408076442),(760,3547417),(762,9187564043773922443440),(767,1121515066820493479),(768,184174707933201),(770,9335137993614752719025),(773,846779546028261515),(775,12483190880),(777,9298194909239536443417),(783,25841342136342),(791,120960373178443),(792,623996737775877193386164756505),(793,106115422896285),(794,1441218405574606903),(797,3547447),(799,125355869692072),(801,102264246001680),(803,80273610948675),(812,102264782872600),(816,15052993570294320398402),(817,1035908187906162790),(818,53332488175633),(822,1121528814205984976),(824,5369315354),(825,3514703),(827,3187027),(831,1504264404861640721),(836,22951780374),(837,16175087821),(838,1080944184179867760),(844,851278747542053002),(851,3449191),(855,7158178974346951868550),(858,102816082608270),(859,102262702284858),(860,136355885326525),(862,508966138500882520),(868,1040432681274704047),(869,1139540460714811570),(870,138546787590233),(872,299616552525258930575983132742),(873,1139514622124294240),(875,138554572169328),(877,139104395927753),(878,9150670557827942441133),(879,1441187618846343197),(887,96768768483467),(888,15976740386917927280662),(889,1121496924475957398),(904,684627416971264024),(905,136350985945177),(913,94569275523096),(919,126456320385126),(920,23018946630),(923,131953878524016),(925,136355548889177),(926,4966629402),(929,136351925076083),(941,102266125484090),(944,15090724729621026455581),(947,11544100950),(949,80273610948704),(950,55012581810496695578968118),(951,15839084683),(954,136351924822074),(956,72846488431799447537066040),(960,138550009200764),(962,76473745632148872733720770),(967,1085468127255666827),(968,123616834470152191827386402),(970,436896997980028953),(973,9298239983722609852550),(974,58034047809302028981575737),(993,4169401058205087760431),(1015,15369650290),(1061,97311141625878),(1062,9335079424827686338699),(1063,1504264404458881094),(1064,1026942225639678146),(1066,3383583),(1067,2629919),(1071,1117019159009239136),(1073,6899884008967802060847),(1075,58639839069354975732777094),(1077,3547457),(1078,35737886392346),(1079,130873119857255742324539417),(1080,3449209),(1087,1585335794821431325),(1090,4464634536726706651192),(1091,15168037003),(1093,2891798),(1094,53332220182550),(1095,941305654340567110),(1096,68311208714765065155330182),(1097,157786428866640),(1098,1040455772226904199),(1100,3481959),(1101,100617260703894),(1102,436897547735482390),(1103,3088695),(1105,1933507),(1109,1139543211641364653),(1110,1085468127255675049),(1111,3547423),(1114,1117025214175502509),(1115,1139544862049657005),(1116,828762948495417479),(1121,1441214007528063023),(1122,1135033562417520711),(1133,12987642814170781196376),(1134,19193585689),(1136,139104396050640),(1138,26391433494550),(1139,1040455772025577647),(1141,139104396001482),(1142,2629654),(1145,1121530463808848073),(1146,80273610948694),(1147,3514721),(1151,3481935),(1152,1116998272919207993),(1153,3449143),(1156,1134987379708313724),(1158,1040432131049119914),(1159,35737819283481),(1160,3481903),(1162,571996609764109550677863374870),(1163,3383607),(1164,4464634531777360658488),(1165,139100771688602),(1168,1544765462205054998),(1169,30790016876566),(1170,16980418780),(1171,3449175),(1172,2810143),(1173,1292581477405999126),(1174,3383639),(1175,3547158),(1177,139104395796656),(1179,1139543209426657435),(1180,105565397712943),(1184,1139536064882999490),(1185,136351656386614),(1186,2892119),(1189,1116998272918749241),(1191,1589803107813351446),(1192,14315123807345938333762),(1194,16980418748),(1196,227056064061520),(1202,1139516821147631770),(1204,1049434931854647462),(1206,129757674307752),(1207,102816149790886),(1208,129755929600175),(1209,508942495779045393),(1211,9187564045974153863337),(1213,30790016876569),(1216,3383631),(1217,62128917250122),(1218,9298280537558256320614),(1223,1121528814205796521),(1224,48384350666774),(1225,103908211294230),(1226,1044962120432017583),(1228,8412539552562175885462),(1230,15503745190),(1233,9335137994166119268546),(1235,824254950485975175),(1237,842269899086766219),(1238,1121528812863496361),(1239,1035930179346415643),(1241,842274297670213779),(1242,132505715417264),(1243,3481969),(1245,13557538989),(1247,1035927976698904626),(1248,1116998273120780461),(1250,6567734513308464062525),(1253,86749762600709384699387960),(1259,851246855865507895),(1260,1540287703315832914),(1261,29058850871),(1262,13872496542762075086873),(1264,508942496047480849),(1266,1026921331898515606),(1267,139104396001450),(1270,139104597450972),(1273,96722588838731328396992572),(1278,10201784459),(1280,9150670554525783662760),(1281,1396163716999209010),(1284,1657454966879428688),(1292,13872496542762007986201),(1293,136903694680169),(1295,127558852821192),(1296,10402480198),(1302,869297544030929050),(1303,8892204445222357557421),(1306,9187352347652193116329),(1307,1585320401323089945),(1308,136905573990569),(1309,1540297598853333017),(1310,124257498947757),(1316,30790016974870),(1320,9187523493234663153830),(1321,1121528813870252208),(1322,100067102228534),(1323,3579064714900986707990),(1325,53332220182554),(1326,53332219740177),(1327,157234122432534),(1328,436896997308579865),(1329,16980394189),(1331,19193847863),(1333,1585333595798167632),(1338,1085494517749383337),(1341,2809878),(1342,48384350765078),(1344,396364600662245398),(1345,396364600662482970),(1347,873804443132747949),(1348,193522167455817),(1352,4464634540575601393744),(1353,12323465468970580385872),(1354,75264192533143952200892568),(1355,106115422855322),(1357,3514711),(1360,4612122915974116999197),(1362,1121523315305160857),(1363,157236001693722),(1367,193521630584924),(1377,1121523315976634537),(1384,23690141751),(1385,129755929600173),(1386,5369282586),(1388,463924093839401040),(1391,626472924513747514806054297794),(1396,11806425149669825175577),(1401,15168258157),(1405,7158129430352400441490),(1407,66526292623385),(1409,103674724075314193145274424),(1410,7626953570371634206016490371997718),(1411,86749319824808420141703193),(1421,3579064714901121007638),(1422,120960373448843),(1423,1085494518957547718),(1424,132506990485703),(1430,183624683593798),(1431,139102986281117),(1433,1139543212379734217),(1436,1067477921022230682),(1437,183625354764368),(1438,193521630584920),(1440,4464548965583463874585),(1441,1121523865061089449),(1442,846844682865367743344960528406),(1448,4612077867332855586845),(1451,1139547611097399465),(1452,9187505488733100589209),(1459,139102986395821),(1460,2343063),(1462,132506721845329),(1468,139104597278893),(1477,102816284008602),(1481,15089733922307694616582),(1490,96218610016391),(1491,103366643802266),(1495,48384350666777),(1504,571996609764109550677930729494),(1506,114912589840528),(1507,94018377998374),(1508,873796744135131270),(1510,1504258906900848657),(1511,1040432681274695830),(1513,1135039063399309484),(1522,1035927976296177703),(1523,1121528813870399654),(1528,138554572750960),(1529,62127104802833),(1534,56630755123225),(1536,1540279456911474743),(1538,16912957536),(1539,47832514355250),(1541,12323506031599903498314),(1545,1026917483809177768),(1552,105564660367424),(1553,824256600088977543),(1556,102816283992218),(1558,127008760971398),(1560,126456722677824),(1562,101716571013289),(1567,96218878623886),(1568,9335169526511208620205),(1569,139103389049005),(1570,139103388950701),(1571,842269349196808334),(1572,139104396050608),(1578,124258371461295),(1579,102816753770665),(1580,76169411027715291604025498),(1587,132506319184045),(1593,1121528814205984944),(1595,139104597450940),(1606,16644243545),(1612,124257364713626),(1614,127555698098265),(1616,58639839069350577686372486),(1619,702640713217220636),(1624,16175112368),(1625,1135033558256771143),(1628,9150666051479267508390),(1629,1044962119425318983),(1630,9298276032309361516649),(1635,1135039062660710570),(1639,96768768712870),(1647,842269348726972551),(1648,15235121320),(1650,869297544769167533),(1663,842274297670353043),(1665,8412544060559849742471),(1668,102815746203699),(1669,4464621029226963206169),(1677,1040432681274720431),(1678,8523422683936205406358),(1680,1022438075786420378),(1683,7158178970498392998043),(1687,1022418831984132266),(1688,1121521114201645228),(1690,824254950418882710),(1698,102266125484147),(1706,12215058455),(1708,11544100960),(1711,126455381295206),(1715,62128917282838),(1729,292764765258956817),(1730,6442901527),(1734,1139543210836107409),(1736,1121515067961442473),(1739,122408351372412926619615298),(1740,139100771704989),(1747,1040432681274515591),(1748,837770698042949747),(1757,127008760971407),(1765,15839371434),(1766,16174915754),(1774,1139543212379472041),(1778,193528610037857),(1779,1693488165703065656),(1783,21542428701)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2082594 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e1426c8adf0a75 0xda423d83db03d2 0x57403683e703da 0xff4002406d8a2a) (w 0x2a520cbc06d0482 0x31cc42882330006 0x56414181970cda 0x574451894109b2)) (q (w 0x65e036839d0a2a 0x120e6c0f50a45 0xe820cbc1971156 0xc4418b82411882) (w 0x47a0f5c06d032e 0x7a40f5851503c6 0x47e03681970622 0x34409680030401))) (q (q (w 0x228c111855d05ee 0xc440f4815d0a2a 0x1b41ce811f032e 0x33208fc283003a) (w 0xc5c08f82830b3e 0x1b41ce81970622 0x33618b81b280db 0x48208fcb21163d)) (q (w 0x4866248c770c0a 0x76c05d80a5024d 0xf744ac40a58846 0x104c00289428177) (w 0x1540cd8a54832f 0x4aa027cbe7009e 0x2e4c33b809b1252 0x156067866112a2)))) (q (q (q (w 0x11ac1b28b330f6d 0xea41e88055080a 0x1eac11d8a89091e 0x1eb43d287a30eaa) (w 0x1560dc868b003a 0x141c133811f06c9 0xbb204dc1b90d16 0x15fc12884c106b6)) (q (w 0xfdc1cb855d0136 0x1a4c49688710856 0x1ed44a180550d1e 0x1e940dc8095009e) (w 0x23ca027c01d0f5a 0x141c1bb81ed0db6 0x1e84032878280ab 0x1bd4108824d047e))) (q (q (w 0x2b641e883df0096 0x1ebc0c580551286 0x1e940cb87b1009e 0x1ea400e879f0f5a) (w 0x4f4101826a809f 0xf74548855d072e 0x62c1bf87b50f52 0x13040dc84290f62)) (q (w 0x741b687af04c2 0x60202ac04f06ce 0xdd4040800918ce 0xd940fd8265072e) (w 0x67c02a868b09a2 0x1ebc0dc80ab04c2 0x1e94027836706da 0x62a027c01d0f5a))))) (q (q (q (q (w 0x1e941b687af0136 0x287a02ac01d0f5a 0x304a032c35d0946 0xb04067c17b199e) (w 0xd4c2748118823f 0x261412988408233 0x1920cbc3d102ce 0x24e401840658942)) (q (w 0x33e03280ce8337 0x76e11c82330629 0x1941618d310029 0x357c10f808e802b) (w 0x1d9c3d6819107ba 0x44c193827905da 0x129c1ae84a10a06 0x56c61084a50946))) (q (q (w 0x196413881702ba 0x128c0ad84a1006d 0xbdc23483a4806f 0x56c6108955124a) (w 0x64410f881702ba 0x308425284a104f2 0x194413815d02b6 0xbb40c18d5e80cb)) (q (w 0x1fbc3b3871307ee 0xd74032800507d2 0x205c0ae815b0946 0x11644f64065904e) (w 0x56c25085030816 0x102a047c15d094e 0x19404787ef08c2 0x1fba032c15b0942)))) (q (q (q (w 0xac6a283e5042e 0x56c0ae8065008a 0x1b442d385a48057 0xdc6af836d07ba) (w 0x9e441787670e26 0xf943f783f7075e 0x11425284a10a06 0x56c015878100ca)) (q (w 0x56c0b1882702ba 0xfc2015c02b02ba 0xd742998cb1049a 0xac25284a306c2) (w 0x35a015c81700ca 0x211a01bc00d002e 0xac1b240658d9a 0x44e0158940811f))) (q (q (w 0x2a008c02b0021 0xac3c2400b8056 0x57601589a282b7 0x1e20f1c02b16b1) (w 0xac60940798056 0x7ee0158d0283d7 0x3472100c02b0b91 0xac4f242178056)) (q (w 0x8ee015896c843f 0x18fa0a1c02b0285 0xac16d42438056 0x936015831c848b) (w 0xa92128c02b1099 0xac4cc42538056 0x996015832484c3 0xfa135c02b06a1)))))) (q (q (q (q (q (w 0xac153403f8056 0x5060158140854b 0xc52127c02b049d 0xac1af42a78056) (w 0x88e015822285b7 0x25203dc02b00f5 0xac04d40958056 0x47e015811e8137)) (q (w 0xca015c02b03b5 0x34417e4033818e 0x2f94154897a83b7 0xbb63d487210fae) (w 0xea406e809301bd 0x1f9c06886888127 0x84417b824e81bb 0xbf615583330c6a))) (q (q (w 0xc461a183410e61 0xf3a18ac0050ff9 0x3a218ec3430682 0x372074c3450682) (w 0xd0c1e7866f124e 0x34453d40dd8682 0x132c1358cb8864b 0xffc0e2837f1886)) (q (w 0x2f412b43278372 0x10e4344871b0ffa 0x19bc1e489270876 0xd0c1a0884f07ba) (w 0x1f9c06e87a3068a 0x1fac06e87a3040e 0xf2421c831486a3 0xd141a1834107ba)))) (q (q (q (w 0x1fd43f387eb06a2 0x9562858254862b 0x95427d88ad19c1 0x90c11c8a3486a3) (w 0x1e8c19f825506a2 0x314029425581ba 0xd0c1a080030e36 0x22e4117864680a7)) (q (w 0x2f438d82c504ae 0xc4421586890876 0xd141a082550746 0x1fac06e87a300a6) (w 0x3a212ac7e7062a 0x3a63f587e70622 0x3a607482550ff9 0x98212ac3110d11))) (q (q (w 0x167c3dd81c504fe 0x2f407480dd0f46 0x956074824104aa 0x954029c0530fcd) (w 0x1cf40b5833084ab 0x82433a821110d6 0xd040bd81c5063a 0x95402287d10686)) (q (w 0x1e8c074859f0f76 0x522029c05301ba 0x221c0e78891021a 0xf7430740dd82f2) (w 0x12c435586731676 0x1d0c01384c306da 0x9040b080dd000a 0x150454840e98952))))) (q (q (q (q (w 0xe9c1ee816b8306 0x143a184c30c1e 0x130c0b54179804e 0x2884448416b87ba) (w 0x4fc402807106da 0xe6c108824b07ba 0x315435a820909fa 0x3a40bc81c504f2)) (q (w 0x12a4120851d110e 0x208401187d681d3 0x1f7407787de82f3 0x21c15089010422) (w 0x248c472843b17fa 0x1c6406187d70faa 0x5840c889390f42 0x14c05f80c0810f))) (q (q (w 0x3061298536817f 0xd32061c1730015 0x2643e440ef8236 0xcc408880668133) (w 0xa843248299053a 0x844095886d10aa 0x7dc01881c50412 0x262033c17b133a)) (q (w 0x3a6397859f01d2 0x22c283803d0475 0xcb418c411182f6 0x7f4198816105ee) (w 0x31cc066823a8307 0xaf2066c5071bba 0xf445298537004a 0x204c23c882107f6)))) (q (q (q (w 0x7dc001859b019a 0xc0c0598280804b 0x102420784750562 0xf6453e85410a8e) (w 0x123c24580c507a6 0x6ac40687271036 0x1a3c2cd8025104a 0x2ce02981f70006)) (q (w 0xad20fec1c50529 0x372a125c2891a12 0x311c13242558a1a 0x5641df425784ee) (w 0x9e626b83e084ef 0xa060dc830d1585 0xa746aa428989b6 0x294425e4299817a))) (q (q (w 0xa7626b82c302ea 0x26d418d835708a1 0x2b0a124c249135a 0x25a42cc42b18372) (w 0x56462b81c50bfe 0xba60dc82e8857b 0x6e41f08de70279 0xa2c146825902c2)) (q (w 0xd209ec90310e2 0x7244f340358456 0x11945d380048517 0xc13b825d03d2) (w 0x331c11f807483d3 0x338400581eb0022 0xa9415e81c504ca 0xc0f480050023))))))) (q (q (q (q (q (q (w 0x39440541e98866 0xa4c11a8d5881cb 0x301400182110afa 0x6e40b884be8527) (w 0x2fcc33f810306ce 0x17f447f881b027e 0x1bfc09588550d1e 0xa141438818854b)) (q (w 0x17f447f82a5007a 0x26c2b942878256 0x6e420542a58a0e 0xfbc33f81030736) (w 0xa1c152881b027e 0x1a3c602860f0526 0x4ac2fe885511fe 0x1d0437f800501f6))) (q (q (w 0xc01387ed0f82 0x6ec62283b28207 0x80c0d281270102 0x221c65c80750292) (w 0x12a40dc82b90232 0x26bc21c8a5a8103 0x29ac0d441199072 0x19d44c088af0d1e)) (q (w 0x46659d8118850f 0xa4e09f8027050e 0xa4c0dc809d0101 0x47a040c1030006) (w 0x27600181f90782 0x47e27c8a5d0e0d 0x2344ca83070061 0x190c0318a6706ce)))) (q (q (q (w 0x1a5445789b7023e 0xe9c0fb848f0d36 0xa1c013813f0232 0x4fc0818003004e) (w 0x141c13640318102 0x464338839b0e86 0xf7c332828706aa 0x1f343a6870b01f6)) (q (w 0x18e0188103004e 0xd9c02a817b0155 0xe64088808c80ab 0x299c08c83cd00aa) (w 0x1a3c4c0869b115e 0xc40018439091e 0x15601380630206 0x1bec321809b06dd))) (q (q (w 0x141c620823a8103 0x1bd405e8d3506de 0x1c141b68a831502 0xf7c37b80fb0102) (w 0x18c21c8055194e 0xc40818003004e 0x4e402ac0050063 0x2d0c0cf801880c7)) (q (w 0x1fc47a40818586 0x11941c040ab853e 0x74c10181268207 0x90c13c81770d1a) (w 0x7240df87f70372 0xf0c12b4119800a 0xbac005411f83fa 0xbfc530413982e6))))) (q (q (q (q (w 0x5de09b806282e7 0xa6c1508def0dbd 0x2b405380450fbe 0x4143a4810d0f92) (w 0x344071881a820b 0x249c002883f101a 0x43407a812b0bf6 0x24408287b1106a)) (q (w 0x2eba048c10d0e6e 0xbfc00187270356 0x18440681191716 0x2400781d30122) (w 0x1ae46904105802e 0xb440d781050233 0x240e9812700c2 0x80c048800f002e))) (q (q (w 0x7260998176820b 0x20fc1e282af0e4e 0x227c2c141f78f62 0x8bc3d881f71406) (w 0x1cec41f880d04b2 0x7de082855d000a 0x1d2439381330789 0x1b3c52f89dd0b06)) (q (w 0x38c343892d115e 0x7e641f828301a2 0xa8415b80770e4d 0x1143ef800f002e) (w 0x11a459c85c483fb 0x7f448c838f05ee 0x7e43d880450fbe 0x7dc09381b9106a)))) (q (q (q (w 0x203410180910aba 0x20fc5f887c91036 0x7de08280050e76 0x2264501857b0959) (w 0x38c34386830c76 0xbfc3d880d103f2 0x9641178491106a 0x7dc0d781a5072e)) (q (w 0x1f24002883f0e76 0x80c406881b020a 0x69601186d6820b 0x4141e28215020a) (w 0x15042c141f78506 0x245c54d86cf1802 0x1cec0fb8a030c72 0x203412c8105107e))) (q (q (w 0x7e6603880c83ef 0x1b5a0d2c1a50e6d 0xaa439380030546 0x7e408281a50fbe) (w 0x1c9c0f1873704b2 0x16540d287df0552 0x5c0fb81f90542 0x30fa0d2c259020a)) (q (w 0x33c0bd82310786 0x1ec43578736819f 0x3c00b8105034a 0x2cc17f41a58012) (w 0x2ebc108821310aa 0x1f7c431818908fa 0x203407687270356 0x644614800312ca)))))) (q (q (q (q (q (w 0x41404886d71716 0x84419e87de8167 0x1c9c0eb82a1056a 0x1ec40018d5503f2) (w 0x2400b800f10ce 0x64417981ad04b2 0xbc40488ba70122 0x78c39340918122)) (q (w 0x1f7c26f82a90b32 0xc4c07585b902b6 0x7e415086d704aa 0x1abc17387b103ee) (w 0x2440598259034a 0x41400780170012 0x2460828737001f 0x1982059c05308e9))) (q (q (w 0x14c6cb40eb80a6 0x56e0298760820b 0x24a000c0530001 0x3bc1d8405380a6) (w 0x3be23481168127 0x24e208bc2d7004d 0x1140cd4189808a 0x69621d8bfc8337)) (q (w 0xf441ee837b02c5 0x2a0405e8ad91a6a 0x20843a7803101f6 0xc600182d7004e) (w 0x9c098816715b1 0x1cb4018882105ae 0x1f942bc82b70d9a 0x2c1c0964031808a)))) (q (q (q (w 0x75e1e880c5108e 0x1f941ee8841000a 0x9c39680f1008a 0x1cb407880c5111a) (w 0x15920fbc2d7004e 0x644d98149020e 0x7e600182c51172 0x200c0fc83830f9d)) (q (w 0x294c07b84bc83fb 0xd9c1b68841130a 0x2ebc17180b907a2 0xc39680f107f6) (w 0x1edc06888210322 0x2b4402840f79026 0x184c21b84a9032e 0x65e409872d01e2))) (q (q (w 0x71411f825b030d 0x7a4120818785f6 0xacc38681e50866 0x1edc068883b1966) (w 0x12d40e885028427 0x1f940d182a10b32 0x68e5528803026e 0x43457d8a0912e1)) (q (w 0x68c1f7811f0736 0x21544db88ff0c92 0x299c1ff81c50bfa 0x3dc0cb880305f6) (w 0x21041ee88130f6e 0xb1c3c0411f9042 0x3dc0cb8aa5023e 0x210208fc8210f6e))))) (q (q (q (q (w 0x21546e6868f167a 0x20844098a67038a 0x84c08f843303c6 0x1edc00280f7032e) (w 0x3de41088131006 0x2e414e80830f01 0xfec17183d11082 0x7f439680f1018a)) (q (w 0x20e410881301ee 0x204c00186310e59 0x14205cc82100ca 0x75c04c40f79116) (w 0x1cb40fb83fb07ba 0x47e02287e51026 0x130465e8cbb0075 0xccc2c3827d0f22))) (q (q (w 0x1dfc4188885065e 0xee02287e5108e 0x227430582dd0f9d 0xa4417b80bd1792) (w 0x200c0bd89f3179e 0x21c401d82a11172 0x21ac347892d0d26 0x204c1ee8b3d0d36)) (q (w 0x1143f280b9023e 0xee410808300ca 0x1a3c01d80bb1075 0x20c0328813167a) (w 0x504500403b9042 0x15040d7820702c6 0x28ba05dc3f70aba 0x1f3c03c86dd03e2)))) (q (q (q (w 0x200c15080310536 0x20ec01d8841108e 0x47c69a88131966 0x1f9405c882100ca) (w 0x2ca0a0c083008a 0x10241ec80eb02b6 0x5041c78885165a 0x276405e8d350176)) (q (w 0x21544c0892d01c6 0x47c423877f1062 0x19402287e50172 0xec42088210106) (w 0x2ce4098cb31076 0x1f3c06989ab05bd 0xa8401881411172 0x8fc29c84c10b0e))) (q (q (w 0x1b3c24783d102ce 0x47c42388030d1e 0x19402287e50172 0xec42088210106) (w 0x2cc4098cb31076 0x34d404587808063 0x8fc46d408b82f6 0x242442a805b0d1e)) (q (w 0x22c06980d516d2 0xec420803102f6 0x1143f280b9023e 0xc604180651042) (w 0x14e426083890709 0x3441e88167047e 0xc43db88211026 0x4f201dc083108e)))))))) (q (q (q (q (q (q (q (w 0x221434786930432 0xaac01d805b891e 0x20c03288471042 0x204c01887b701a2) (w 0x1edc068805a8077 0x4dc0b3405b9026 0x22c568848e8117 0x22e40987b71042)) (q (w 0x13042c389db0db1 0xabc02d83d10a72 0x1f9411e808b0e5a 0x211c41088130076) (w 0xc43db808300ca 0x301c2a3813c8077 0x237415785fb14fa 0x16e06880030e5a))) (q (q (w 0x16c01d84371081 0x19442388211026 0xee01887b70106 0xec41d832501c5) (w 0x211c01887b701a2 0xc640988210106 0xa6a01dc2af00a5 0x14e103831f00be)) (q (w 0x2c1202dc0d10565 0xb45e7405f8556 0xdb44d7812a805b 0x33842054083879e) (w 0x2ce0e281808117 0x52a05cc3ad0295 0x39c0e540bb87d6 0x53c05d80b911ce)))) (q (q (q (w 0x2e60a5834b0692 0x5d40af40bb837e 0x52c0a78349097e 0xd2405940bb8176) (w 0x2e405d814b029e 0x1c440d288f48167 0x2cc331876b0006 0x2ee21c88928173)) (q (w 0x2e60a581cf0171 0x130c35e843911e9 0x1ffc3b584fd0d1a 0x54c00288a311d6) (w 0x52c1a5814f0172 0x4d2059c0b30cc6 0x1dba05cc72705fe 0xf4452d40d5838e))) (q (q (w 0x11c16180ca81cf 0x133c11f870a808f 0x32e4ca86c90132 0x7aa075c08105b1) (w 0x8e4035411f94ea 0x142035c11f047e 0x21fa08fc3d111ee 0x2b4c002412b8d1e)) (q (w 0x50664685b708b2 0x5040a5cb670009 0x506646872101e2 0x149c36582591491) (w 0x14ac64e82a104be 0x44c23f8d5509be 0x1c8438e85b7059a 0x3ac38a871f03da))))) (q (q (q (q (w 0x23a0a9c433191a 0x56e1518c571b22 0x1340f080ad0c5d 0x56c0c88301072a) (w 0x8c38c8b570356 0x3ac0a98d55000a 0x7b42b781410e46 0x3c438e8c8d0866)) (q (w 0x2de4391404d8e42 0x2bcc02040ad9472 0x136426a81ab0482 0x130438e84590226) (w 0x13405684690b22 0x10cc646872101e2 0x5060028c8c8083 0x170401481e70699))) (q (q (w 0x504014c1bd0726 0x10cc51c80ad0082 0x323439080f1009a 0x13608386ae8083) (w 0x2b602085a308f1 0x30a423289bb06f1 0x2043914107840e 0x2b46468433020e)) (q (w 0x359c0d541538282 0x1c7406486ed055a 0x54c6aa8c8d0e42 0x58e08583aa82bf) (w 0xb3c2ca822d02bd 0x1c8c0b1852b08e6 0x2b40a081530866 0x57e3908041191a)))) (q (q (q (w 0x4741fe81b901c9 0xc3c0c88d670356 0x14ac239815f150e 0x1c8438e872302c6) (w 0x54c38a8d550082 0xd1a020c0ad0282 0x123437681ab07a2 0x1a3c39080c91ace)) (q (w 0x3554020812d10aa 0x4ea020cc8d02a6 0x2cec1e580e50736 0x17f447f8041090e) (w 0x10cc0a98d55025a 0x2b464687210e3e 0x2b649b85e68083 0x246a064c10f04a1))) (q (q (w 0x32447a81398272 0x3c418b811504c6 0x7401380810ece 0x10cc64680410876) (w 0x30a4086815681e3 0x166c078404d809a 0x98c09c814c81e3 0x1b4c0648115822a)) (q (w 0x32343f681411ab2 0x166c018413981e2 0xe2a09cc1390277 0x20843698d59037e) (w 0x323409c80050b36 0x2ba40c8413981e2 0x2d5c324815b1036 0x5e43d488550ade)))))) (q (q (q (q (q (w 0x166c040847d1042 0x201409c8a39000a 0x323421980f10fda 0x7b401440f18082) (w 0x20408387668053 0x10cc21d801d004e 0x4e60788041191a 0x7d2010c0290041)) (q (w 0x3d408582a100e6 0x1343eb8c29063e 0xc43f68045040e 0x1ce1548b508053) (w 0x644081811d01c9 0x1f5c5438a2d061e 0x58c3a081bf00e6 0x356401880290f52))) (q (q (w 0x10406287ed0042 0x3c40a08139100a 0x286a010c433191a 0x394176837d0592) (w 0x6442fd86a70562 0x2043d482bd08fa 0x323421981410042 0x4e440280f10082)) (q (w 0x3bc4e5812c8043 0x44614029856e 0x64424c880d0e7e 0x87c0cc8c571bba) (w 0x2f44038027042e 0x1f5440982b70052 0x802020c811008a 0x2c422c85c50d32)))) (q (q (q (w 0x23ac283828b13ce 0x202c1208d0b101a 0xb4c01480bd0082 0x1f5415b859b1026) (w 0x1144088027100a 0x32c0a181508083 0xd9c1e883df107e 0x1a3c2178051167a)) (q (w 0x1142fd8855124e 0xc1441f40738b3e 0xa8459e833305aa 0x215403986490d1e) (w 0x114010881f08fa 0x1ce0cd859b0062 0x28dc1c782710d1d 0x21c449383088197))) (q (q (w 0x3942fd847c81cb 0x1cc072c021056e 0xdb449540738336 0x2c0a078c83908fa) (w 0xef407180cb08d2 0x8430785d10e5e 0x39407840cb8b3e 0x2c41dd411d8042)) (q (w 0x62461881910f2a 0x3c4065811d0fae 0x11401080730482 0x104062859b0062) (w 0x249c5a240418042 0x17ec48080739206 0x1f343da847d0046 0x32e2cf8d55003a))))) (q (q (q (q (w 0x23419b82af180d 0x39417c87d6823b 0xc4065811d0046 0x10400e8d550b36) (w 0x47c32840418042 0x32e28382fd0ef2 0x9ac28781c101c1 0x1e00381df0616)) (q (w 0x28642ae83f706e5 0x21bc34386d91476 0x20fa070c2b7040e 0x3963ff809b05c6) (w 0x31407281a51071 0x10401080e59022 0x4742ce8030823b 0xbdc2a7411d8f9a))) (q (q (w 0x42c0e283e30322 0xf641aa81050126 0x192434780510916 0x1dec416847d10aa) (w 0x204406280450fc6 0x8408e80e50062 0x65405540938082 0xfd410382830372)) (q (w 0x3e407340ab804e 0xa428380bf0ef2 0x168c14b873f0b42 0xadc3b28117004e) (w 0x8142d38b408053 0x2a8439f810b138a 0x342c40680290062 0x81c01080ab1016)))) (q (q (q (w 0x1f5415b8041004e 0x160a014c093008a 0xfdc1cb855d0712 0x2ae06282b715fe) (w 0x27b205fc0210336 0x2214031855d08fe 0x99c3bc83d104a6 0x172072c5071146)) (q (w 0x11fc581405d818a 0xbfc0b984f9085e 0x174073c0c5056e 0xadc07280bf00bb) (w 0x8402080930052 0x4166188bae81f3 0x2fc022802101f2 0x2fe02080930052))) (q (q (w 0x2fc01885250ba9 0xa404980450042 0x6440858256817f 0x3840c480490036) (w 0x24c0228041017e 0x225404740298052 0x1fc53181f30ed6 0x1fb40dc8007072e)) (q (w 0x3ec23f8740811f 0x20142178a811606 0xdb404788188127 0x301457f83f70126) (w 0x8406280e10f82 0x207c15b88050082 0xa602280290fae 0x2a9c0a282e11241))))))) (q (q (q (q (q (q (w 0x4f448a85fb06ce 0x23e15780c70372 0x24e36c86f10d9d 0x1b6036823d0241) (w 0xea05fc1b91781 0x37c146848b003e 0x3fc2f8863b0d1e 0x2a0c3ca8687125a)) (q (w 0xfe43d0401f828a 0x3941ee80e68077 0x1a40c580f70156 0x355400e80410042) (w 0x592063c0290f6a 0x1ec206fc3ad0136 0x1bd41e883dd1b1a 0x3861b680fd0f2a))) (q (q (w 0x1e8407080df0f5d 0x35540c58041018e 0x31e0108029003a 0xc43858143107d) (w 0x16741e883df07ba 0x17206fc7cd01ee 0x149401880cb0156 0x10403480df0042)) (q (w 0x31c0148d55003a 0x26c21b883e80bb 0x20fa055c59d0062 0x1c2c1e883dd1b1a) (w 0x20e41b680fd0f2a 0x1f342ce80310156 0x9d413440ab8fc6 0x23e157808f017e)))) (q (q (q (w 0x1f643dc8c31003d 0x1f1a06fc2af0eba 0x88a070c27501c6 0x7a036cc7700da) (w 0x7e15782ff0ee6 0x1b400f894f1679 0x4bc2c3855d0982 0x37c070809313ba)) (q (w 0x7e2d182af011e 0xabc05f8367175d 0x174055801f04f6 0xeb46aa801d0042) (w 0x7e06380290082 0x3bc29285750061 0x1ed46aa801d0042 0x134c19080a280bb))) (q (q (w 0x6e40b283fd14aa 0x1b40d287ae80db 0x7c020805d0f42 0x84014801d1aaa) (w 0x1b603d833480bb 0x26c42a8193107d 0x168c04787ff08fa 0x1ec11382e880f7)) (q (w 0x2e42908a66811f 0x149401882750196 0x84034808f01e2 0xa46aa801d0082) (w 0x1a602e801f05ae 0x74020802100f5 0x1ee02e80291aaa 0xa3c0a28161016d))))) (q (q (q (q (w 0x9642fd8903124e 0x10403d82e908fa 0x1740148d55003a 0x9d4618814480f7) (w 0x23e16b85a30046 0x1a3c31982210e8d 0x6944df885504b2 0xbfa049c01d08fa)) (q (w 0x24c08240a3967a 0x740478031055e 0x84034807b01e2 0xa46aa801d0082) (w 0x206200fc05d003e 0x161c01981350956 0x21c44818927027a 0x17ec0964033855e))) (q (q (w 0x7c3d4881f0066 0x7402080211aaa 0xb45e4401f8052 0x8440c140299a36) (w 0x244432480250a0e 0xb8c2fe88550e4e 0x27f40148191025a 0x1c8438e8021042e)) (q (w 0xf440a140258cb2 0x3f43938a570dda 0x84392816b06da 0xa600f871f0e56) (w 0x5ec0e28d2f0971 0x44a016c2d30222 0x272c37685070722 0x1f0c0968d830e4e)))) (q (q (q (w 0x94150802d0322 0x8432c82d30052 0x7c390872b0e3a 0x249c02f842c804b) (w 0x17ec014c8711206 0x9423c4033825a 0x1c7c01080330e2a 0x38a012c01f0e56)) (q (w 0xb8c393403394f6 0xcc39280418136 0x1cac38f871d0042 0x33fa02ec01f0e42) (w 0x91c1b980a70232 0x14c14d81ff0e22 0xfd4103801f063e 0x122c4a280e280bf))) (q (q (w 0xa84174818d0e4a 0xc424e820700be 0x1c7c395802100ba 0x176012801f0e42) (w 0x26c3498b3d0e4d 0x1c740198725027a 0x1a4080803080d3 0x9402e87151202)) (q (w 0x1c8438f872b0042 0xcea012c01f0e32 0x98c12086af0212 0xa6c10b81fb00f2) (w 0x1766aa80bd0532 0x1c9c066819905a9 0x8401681910f86 0x355405e87190e42)))))) (q (q (q (q (q (w 0x1964169805d0542 0x1a600f871d004a 0xa2c0d982e70401 0x5ac393850713ce) (w 0x196403487250482 0x1c84395871f0042 0x946aa80bd003e 0x1c0bf879c80d3)) (q (w 0x1bb40a1872680f7 0x2b641e883df07ba 0xa6c117807b0e4a 0x1c7c01082a10532) (w 0x2f400f87210e56 0x1ee03480251aaa 0x1c03f809f0e21 0x7c38e81b90136))) (q (q (w 0x17c44d82d4800f 0x1cac01080e5040e 0x2f400f87190e42 0x1ec03480251aaa) (w 0x1ec15d872680f7 0x8403480070e4a 0x2f400f87210e3e 0x11e2003c0251aaa)) (q (w 0x17c24e4069803e 0x7c6aa80690542 0x127408581c280bf 0x1a402f8aa10e1e) (w 0x2f46aa80070062 0x1c640108721004a 0x19640204007803e 0x846aa80330e4a)))) (q (q (q (w 0x11438f872b0e3a 0x7c00380230e42 0x8841ef840c804b 0x4b442a868f091e) (w 0x1c846aa872d0e56 0x1c022871f0042 0x1d9a003c01f004a 0xa743f48027015a)) (q (w 0x1c01082e5003a 0x86c10b401f900a 0x2a8439f4025803a 0x61202fc2a10083) (w 0x298c058815d0102 0x2b410d80c30032 0x1fa4013801d000e 0x8400f82e50482))) (q (q (w 0xc5c08a401f900a 0x1c02380250192 0x963f48027003a 0x904621821b00b9) (w 0x1c00f80bd004a 0xca43f48027003a 0x960028006803f 0x11c00ac0150489)) (q (w 0x17620f814a808f 0x10ba034c1a51abd 0x2154493868f0146 0x3ac23e815d0bf6) (w 0x11c1208a6300d2 0x1a606280070042 0x5c1a580b30451 0x17406180690026))))) (q (q (q (q (w 0x1a6012801f000e 0x1740238bfd1031 0x1c010802500d2 0x3b2034c13b003e) (w 0x5a203dc2a7167a 0x135c14284bd0122 0x2cf402e80db00f6 0x1a3c02883d10042)) (q (w 0x1ee003847d10aa 0x302c6af8507131d 0xf1c58e807b06da 0xfdc1b3846907a2) (w 0x10bc51b8051167a 0x249c47f868f085a 0x11f42fd85fd10aa 0x1c02e80c50042))) (q (q (w 0xaa403985fa80a3 0x1440bc87a908fa 0x31403480250b46 0x7e09d8021003e) (w 0x22dc0e180c301ad 0x6dc1c384630406 0x9c103800703da 0x187c0c84051803a)) (q (w 0x35c67f81ad038a 0x30c00c829b02c2 0x9c10380070436 0x42c02f4069803a) (w 0x1a40268c29063e 0x8440280510062 0x9c10387e9000e 0x104018404d803a)))) (q (q (q (w 0xa8440280510216 0x13405e81c30536 0x7401387d5040e 0x357a020c01f0042) (w 0x356200ac007002a 0x24200ac015034a 0x33fc2fa81ad031e 0x21c0cf803701ae)) (q (w 0xe7c17a82f702c2 0x30c02980190322 0xa74161800507da 0x7c0208007002a) (w 0x540838024802b 0xc5c01c4015803e 0x102a012c00703da 0x338403c82430b96))) (q (q (w 0x1ec414487ae806f 0x1a3c2178b3d06da 0x11f42fd8855124e 0xe606280070042) (w 0x243a026c4d70501 0x8b422889b50422 0x1c26d85930b32 0x1c02680210672)) (q (w 0xce45b683fa80a3 0xe402881a1034e 0x1401b804d020a 0x7c0208007002a) (w 0xdb40f240398042 0xe4028c7a91032 0x1400f8037009a 0x840038041002a))))))))) (q (q (q (q (q (q (q (w 0x215409587348073 0x14e010847d02c6 0x6fc0b1824b0091 0x94018805300bf) (w 0x1401c8159059e 0x7c0038041002a 0x9402f87a8804b 0x7c00a80050072)) (q (w 0x5b41224015800e 0x17401840198032 0x8cc13b40258b36 0x1c01180048073) (w 0x6fc0818c988083 0x1402681b9006e 0xc200fc007003e 0xce202ec59b0046))) (q (q (w 0x11400e80210492 0x49202fc007002a 0x97412c836b0542 0x6fc07a846505de) (w 0xdc54b8053061e 0x3554003800500be 0x1040188045003a 0x7c0288015003e)) (q (w 0x54022801d0042 0x1c8c2b78976802b 0x9412688e10a0e 0x133c00a800508f2) (w 0x11c1eb401f800e 0x1423c869b004a 0x8400f8727167a 0x7e00a8721000e)))) (q (q (q (w 0x141c0ae8b570475 0x11e4003871d0d16 0x104c3934037802a 0xdb40028025006e) (w 0x8400f87250482 0x54390871f000e 0x1c8c2328c98803f 0x1402681b90816)) (q (w 0xde00f8015000e 0x6440b08bc719fd 0x30c1ac87110de6 0x141fa82070032) (w 0x5400387230586 0x6408380048033 0x2642003c01f000e 0x1c941b680071aaa))) (q (q (w 0x5438f8021006e 0x417b89f2800f 0x1cec07a8da71942 0x444033802d04c2) (w 0x201c3ea88050e7e 0x7140e7801d1022 0x166c0328d9905a6 0x60038003074e)) (q (w 0x2f465082111325 0x98448680f51b4e 0x73c0cd8067005a 0xb4c0038003038a) (w 0x43c0be8148802b 0x16401786b5021a 0x252c1064019839e 0x7e53388550c92))))) (q (q (q (q (w 0x1c00180151286 0x1f5c2cd8065074e 0xe9c00080190872 0x9a000c0070006) (w 0x166c018801d002a 0x9cc067875a8033 0x1a6c457812d017a 0x26404e860f167a)) (q (w 0xc0bd8111002a 0x166c018859f000e 0xbf459e87c8802b 0x1744014864d0d26) (w 0x862cf808d0e86 0xb61e883df00d5 0x83459e848f078a 0xeea01bc6490d1e))) (q (q (w 0x1a3c01b848f005a 0x84169812d10aa 0x2952010c59b0062 0x2a4c52a402d807a) (w 0x260401687b107ba 0xec0e282d3006e 0xc401080d1011a 0xa432640218b36)) (q (w 0x1ea43e0820d01a2 0x8440f87d71296 0x40038003002a 0x294a000c0190b3e) (w 0x56267802b0642 0xac00a809719c1 0x36ea00ac007154a 0x2a941328ce104d6)))) (q (q (q (w 0x9401882a303c6 0x4002859b039e 0x832000c0070006 0x2c6a00cc12d10ae) (w 0xfa010c89d039a 0x1d6a012c007044a 0xa60038da90582 0xa2012c0250039)) (q (w 0x1ad2014c75b02da 0x37401f89a700ea 0x221c0038029038a 0x1e7c02d86f68053) (w 0xf0c14a402b8f8e 0x71462a846504ae 0xa4120802b005b 0xae1208887004a))) (q (q (w 0x5c1a580b309f5 0x9fc6228398802f 0x90400380030056 0xb2015c0010b3e) (w 0x1c00187c10052 0x1c00188b50b3e 0xa6000802b0482 0xa440d885f0069)) (q (w 0x1f5c40c86ff06da 0xa6000802b100a 0x23ac025839b111d 0x1f3435b836d0732) (w 0x221c45a80250f8e 0x9600380030482 0x2c4693813118b1 0x8fc00381c5039e)))))) (q (q (q (q (q (w 0x943e0402b916a 0x90411f802b0b3e 0xa400380030002 0x119466f821c804b) (w 0x9fc62a80dd007e 0x3a44438007039e 0xae12080070006 0x1f3435b816b0f91)) (q (w 0x260c00740358f8e 0x119401782950872 0xd40e28c550736 0x7412080070006) (w 0x401480250056 0x1f0400f87a8801f 0xac00e800f0fae 0xa400080070006))) (q (q (w 0xb2007c59f004a 0x2c40f181f9030e 0x9043458007039e 0x965e686f4803f) (w 0x1c00182bf03d5 0x3600680168053 0xc007801f0009 0x1a3200bc001000e)) (q (w 0x7e04880ed174a 0x1e2015c005001d 0x78c5c5836302b6 0x315417d83b708ca) (w 0x5c01581c504fe 0xc443800f001a 0x60008241000e 0x1a007c137000d)))) (q (q (q (w 0x30b200bc00102ee 0x5a005c00b04d6 0x17400380010266 0x76c3a040018002) (w 0x2ca00bc7a91296 0x124c3c788ad01a6 0x9da015c0071a6a 0x8fc060402d8462)) (q (w 0x2a1c1658370805f 0x8c000800719ca 0x49c0548084806b 0x311405283d50292) (w 0xd2c23083b91382 0xe3444384b90572 0x102c005808918ce 0x15400180010372))) (q (q (w 0x99c0174037800e 0xee670800a805f 0x40b88ba503bd 0x15401b80070006) (w 0x15da01bc005000e 0x13d4232845900fa 0x2241c68a3d188a 0x40dc840b0376)) (q (w 0xdc01d80070006 0xf425c4037800a 0xc0b880010372 0x1401b803b800e) (w 0x22c2308126806f 0xf60008ce100f2 0x192442a89810105 0x1dc0f782a1028e))))) (q (q (q (q (w 0xe6c22c822f0b8a 0xd3c27b8071029e 0x311428783b907e6 0x154024803d0376) (w 0x9c00380030002 0x2cbc01e403f806e 0x82201fc03f08fe 0xc11b86ef0166)) (q (w 0xacc3854041800e 0x8421c80479072 0xacc3ee4021827e 0xb7456a404b8df2) (w 0x1bfc40d836d13c2 0x843eb87c11032 0x104031813f08fe 0x5b405e80d30212))) (q (q (w 0xfc69a84930056 0xdc01380070006 0x16743ba8412807f 0x22d46028bf1118a) (w 0x9c0038003007a 0x13601f8031006e 0x3546028bd30041 0x34c3cd81090082)) (q (w 0x124c015816d017a 0xdc402681591a6a 0x1c0018001007e 0x119a015c037004e) (w 0x93c5e2826f0236 0xc11c82851266 0x11fc597803d000e 0x13a01fc00100c6)))) (q (q (q (w 0x8ac021404181a2 0x23b40258331065e 0x24405a812305ee 0x84232810900ae) (w 0x9c00080070082 0x10e031802b006e 0x82417b884b0035 0x13ac27885c5041e)) (q (w 0x240b7846106ea 0xc02080430042 0xac01b8027000e 0x18c23f8b2f007a) (w 0x25ca004c03f0002 0x252c37f881b0082 0x401f80090fae 0xba004c02b004e))) (q (q (w 0x1c00180010a0e 0xc2be82768043 0xac01e802f800e 0x38c4d7403f806e) (w 0x402081290352 0x24b434d88af004e 0x2bc23340438d1e 0x410184ef09da)) (q (w 0x29c6f280848097 0x80c00384670142 0x13655784690002 0x104026839b0729) (w 0x82c0008043004e 0x11a42e2804b186a 0x8400f8043155e 0xeb411b86ef02aa))))))) (q (q (q (q (q (w 0x1c0018009174a 0xbc01f83230002 0x1f0200fc0370056 0x4024801f002e) (w 0x24098802b004e 0x38c0ee4009800e 0x9c0da892f0d0e 0x9c00080410062)) (q (w 0x3014004802b006e 0x4c00640098012 0xe401e400d869e 0x4e003800304b6) (w 0x8fc13b832b0051 0x3600680070006 0xec2002c0050011 0x53c0ec824708c6))) (q (q (w 0x4340e140098002 0x1594611800901a6 0x1c0018001040e 0xec13f800a8013) (w 0x1c00180010372 0xf7c05d812c8017 0x1b4038876c802f 0x8602c806c803f)) (q (w 0x1b4038806f03a5 0x2c00240278002 0xc9c04a80148017 0x1c0018001039e) (w 0x2e002800b0012 0x5600480330039 0x26041ef868f14d5 0x182014c0250dea)))) (q (q (q (w 0x40e2801f021a 0xa400fc0070006 0x2400e87b50f5e 0x1c12014c00b000a) (w 0x740238017002a 0x275c00d40158012 0x9c036802105de 0x40e781c5002a)) (q (w 0x34400580070006 0x14004801d0052 0x252c6c28018802b 0xc00a87d70f52) (w 0x560028009000e 0x5e01286010de9 0x7a400b8009003d 0x7400080070f5e))) (q (q (w 0x5400280090016 0xf7c0068704802f 0x2cf4247836d106a 0x249c34781e9085e) (w 0x453385fb10aa 0x34400a800b000e 0x14004801d002e 0x23fc33f86fe801b)) (q (w 0x442fe881b005a 0x7942198a670026 0x3440c87a906da 0xc000800b002a) (w 0x14004801d000e 0x1a004c00f000b 0x3ca005c0050392 0x2c742108bd30362))))) (q (q (w 0x36444380d503aa 0x5bc0ce8b8b00ea 0x8d41e1896f1a4e 0xf416d8c350266) (w 0x8c0228001038a 0x1c0018005006a 0xc0e7800b0012 0xb000e)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h7 h15 h39 h55 h59 h61 h79 h80 h90 h95 h107 h109 h117 h119 h123 h125 h128
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have good : Claims4 f s2082594 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4101,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1156,(R u109 Z2109 109),Z3467⟩,⟨(R (R Z377 u7 7) u16 16),Z1311,Z2374,Z3719⟩,⟨(R Z643 u45 45),Z1508,Z2768,Z3910⟩,⟨Z964,(R u34 Z1802 34),(R (R Z3093 u59 59) u64 64),Z4016⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4140 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1192,(R u98 Z2161 98),Z3542⟩,⟨(R u65 Z437 65),Z1394,(R u98 (R u82 Z2577 82) 98),Z3773⟩,⟨(R u80 Z713 80),Z1546,Z2878,(R Z3931 u112 112)⟩,⟨(R u82 Z1007 82),(R u117 Z1888 117),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4035⟩⟩,⟨⟨⟨Z185,Z4164,Z185,Z185⟩,Z1222,Z2236,Z3589⟩,⟨(R u15 Z517 15),Z1428,Z2647,Z3831⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1663 1) 34),(R u61 Z2918 61),(R Z3952 u112 112)⟩,⟨(R u117 Z1059 117),(R u98 Z1948 98),(R (R Z3225 u125 125) u128 128),(R Z4056 u112 112)⟩⟩,⟨⟨(R u65 Z238 65),Z1260,(R u111 (R u109 Z2313 109) 111),Z3641⟩,⟨(R u80 Z592 80),(R u61 Z1466 61),Z2694,Z3871⟩,⟨Z917,(R u98 Z1740 98),Z2977,Z3991⟩,⟨(R u82 Z1103 82),(R u39 Z2021 39),Z3341,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4117 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2122 34),Z3495⟩,⟨(R u80 Z388 80),(R (R Z1363 u31 31) u59 59),(R (R Z2456 u47 47) u64 64),Z3726⟩,⟨(R u109 Z653 109),Z1515,(R u117 Z2782 117),Z3915⟩,⟨Z970,(R u34 Z1815 34),Z3111,Z4020⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4147,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1200,Z2179,Z3559⟩,⟨(R u65 Z446 65),Z1400,Z2594,Z3789⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z1606,(R (R Z2883 u55 55) u64 64),Z3937⟩,⟨(R u82 Z1012 82),(R u34 Z1916 34),(R u61 Z3184 61),(R Z4041 u112 112)⟩⟩,⟨⟨(R u1 Z199 1),Z1226,Z2247,Z3614⟩,⟨(R u15 Z524 15),Z1438,Z2670,Z3848⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R u65 Z1689 65) 98),(R Z2936 u59 59),Z3957⟩,⟨(R u117 Z1069 117),(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z3229 u128 128),Z4061⟩⟩,⟨⟨Z288,Z1280,Z2329,Z3665⟩,⟨(R u80 Z603 80),Z1479,Z2699,Z3875⟩,⟨Z940,(R u39 Z1751 39),Z2992,(R Z3999 u112 112)⟩,⟨(R u82 Z1113 82),Z2031,Z3395,(R Z4082 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4122 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1182,(R u34 Z2134 34),Z3505⟩,⟨Z402,Z1369,Z2488,Z3759⟩,⟨(R Z665 u79 79),Z1529,(R u117 Z2789 117),Z3921⟩,⟨(R u18 Z983 18),(R u98 Z1829 98),(R (R Z3118 u123 123) u128 128),Z4026⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4151,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1211,(R (R Z2196 u47 47) u59 59),Z3572⟩,⟨(R u65 Z452 65),Z1406,(R (R Z2619 u55 55) u59 59),Z3799⟩,⟨(R u80 Z814 80),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2904,Z3942⟩,⟨Z1037,(R u34 Z1923 34),Z3194,Z4046⟩⟩,⟨⟨(R u1 Z213 1),Z1231,(R (R Z2271 u107 107) u112 112),Z3618⟩,⟨(R u15 Z531 15),(R Z1442 u90 90),Z2679,Z3860⟩,⟨(R u18 Z891 18),(R u34 (R Z1729 u2 2) 34),Z2958,Z3981⟩,⟨(R u18 Z1081 18),Z2011,Z3324,Z4065⟩⟩,⟨⟨Z332,(R Z1286 u90 90),Z2344,Z3684⟩,⟨(R u80 Z610 80),(R (R Z1496 u95 95) u125 125),(R u117 Z2745 117),Z3899⟩,⟨Z950,(R u39 Z1765 39),(R Z3013 u90 90),Z4006⟩,⟨(R u82 Z1120 82),(R (R Z2059 u103 103) u112 112),Z3439,Z4090⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4135 u112 112),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1187,(R u98 Z2151 98),Z3536⟩,⟨(R u1 Z420 1),(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3763⟩,⟨(R Z695 u16 16),Z1536,Z2799,Z3925⟩,⟨(R u82 Z997 82),Z1850,(R (R Z3122 u123 123) u128 128),Z4031⟩⟩,⟨⟨⟨Z139,Z4156,Z139,Z139⟩,Z1215,Z2229,Z3578⟩,⟨(R (R Z509 u66 66) u90 90),Z1418,(R (R Z2642 u119 119) u123 123),Z3823⟩,⟨(R (R u80 (R Z825 u79 79) 80) u112 112),(R u80 Z1646 80),(R (R Z2910 u119 119) u128 128),Z3946⟩,⟨Z1052,(R u98 Z1938 98),Z3221,Z4050⟩⟩,⟨⟨(R u65 Z231 65),Z1235,(R u111 (R u109 Z2304 109) 111),Z3633⟩,⟨(R (R Z564 u79 79) u107 107),(R u61 Z1454 61),Z2690,Z3864⟩,⟨(R u82 Z906 82),(R u98 Z1735 98),(R Z2963 u125 125),Z3985⟩,⟨(R u18 Z1088 18),(R u39 Z2016 39),Z3333,Z4071⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R u18 Z1302 18),(R u109 Z2362 109),Z3703⟩,⟨(R u15 Z620 15),Z1501,(R (R u117 Z2751 117) u125 125),Z3903⟩,⟨Z960,(R (R Z1798 u103 103) u107 107),Z3071,Z4012⟩,⟨(R (R Z1151 u31 31) u55 55),Z2067,Z3462,Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4102,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1161,(R Z2114 u107 107),Z3488⟩,⟨(R (R Z378 u7 7) u16 16),Z1341,Z2375,Z3721⟩,⟨Z650,Z1512,(R Z2776 u53 53),Z3911⟩,⟨Z965,(R u34 Z1812 34),(R (R Z3094 u59 59) u64 64),Z4017⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4142,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1196,(R u98 Z2163 98),Z3543⟩,⟨(R u65 Z440 65),Z1395,(R u98 (R u82 Z2583 82) 98),Z3774⟩,⟨Z722,(R Z1547 u90 90),(R (R Z2880 u55 55) u64 64),Z3933⟩,⟨(R u82 Z1008 82),(R u117 (R u109 Z1898 109) 117),Z3177,Z4036⟩⟩,⟨⟨⟨Z186,Z4165,Z186,Z186⟩,Z1223,Z2240,Z3591⟩,⟨(R u15 Z518 15),Z1429,Z2652,Z3832⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1666 1) 34),(R u61 Z2919 61),Z3953⟩,⟨Z1063,(R u98 Z1950 98),(R (R Z3226 u125 125) u128 128),Z4057⟩⟩,⟨⟨(R u65 Z239 65),Z1273,(R u111 (R u109 Z2315 109) 111),Z3642⟩,⟨(R u80 Z596 80),(R u61 Z1467 61),Z2695,Z3872⟩,⟨Z922,(R u98 Z1742 98),Z2978,Z3992⟩,⟨(R u82 Z1107 82),Z2025,Z3351,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4118 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2125 34),Z3496⟩,⟨(R u80 Z393 80),(R (R Z1364 u31 31) u59 59),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3745⟩,⟨(R u109 Z654 109),Z1516,(R u117 Z2783 117),Z3916⟩,⟨(R u18 Z972 18),(R u98 Z1826 98),Z3112,Z4021⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4148,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1202,(R (R Z2191 u47 47) u59 59),Z3560⟩,⟨(R u65 Z447 65),Z1401,Z2604,Z3791⟩,⟨(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),Z1617,(R (R Z2884 u55 55) u64 64),Z3938⟩,⟨Z1021,(R u34 Z1917 34),(R u61 Z3185 61),Z4042⟩⟩,⟨⟨(R u1 Z200 1),Z1227,Z2249,Z3615⟩,⟨(R u15 Z525 15),Z1439,Z2671,Z3849⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R u65 Z1692 65) 98),Z2946,Z3958⟩,⟨Z1070,(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),Z3317,Z4062⟩⟩,⟨⟨(R Z296 u66 66),(R Z1282 u90 90),Z2341,Z3670⟩,⟨(R u80 Z604 80),Z1481,(R u117 Z2732 117),Z3881⟩,⟨Z941,(R u39 Z1752 39),Z2994,(R Z4000 u112 112)⟩,⟨(R u82 Z1114 82),Z2053,Z3397,(R Z4085 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4123 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1184,(R u34 Z2135 34),Z3506⟩,⟨(R u1 Z411 1),Z1370,(R Z2513 u53 53),Z3760⟩,⟨Z671,Z1530,Z2793,Z3922⟩,⟨(R u18 Z984 18),(R u98 Z1836 98),(R (R Z3119 u123 123) u128 128),Z4027⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4152,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1212,Z2223,Z3574⟩,⟨Z471,Z1407,(R (R Z2620 u55 55) u59 59),Z3800⟩,⟨(R u80 Z815 80),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z2906 u119 119) u128 128),Z3943⟩,⟨(R Z1046 u53 53),(R u98 Z1932 98),Z3196,Z4047⟩⟩,⟨⟨(R u65 Z221 65),Z1232,(R (R Z2272 u107 107) u112 112),Z3619⟩,⟨Z541,(R Z1444 u90 90),Z2680,Z3861⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1730 98),(R (R Z2959 u123 123) u125 125),Z3982⟩,⟨(R u18 Z1082 18),(R u39 Z2013 39),Z3325,Z4066⟩⟩,⟨⟨(R Z347 u79 79),(R u18 Z1290 18),Z2345,Z3686⟩,⟨Z615,(R (R Z1497 u95 95) u125 125),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3900⟩,⟨Z951,Z1770,(R Z3015 u90 90),Z4009⟩,⟨(R u82 Z1121 82),(R (R Z2061 u103 103) u112 112),Z3445,Z4092⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4137 u112 112),Z88,Z88⟩,Z1189,(R u98 Z2154 98),Z3538⟩,⟨(R u1 Z421 1),(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3764⟩,⟨(R u80 Z700 80),Z1540,Z2805,Z3926⟩,⟨(R u82 Z998 82),Z1852,(R u63 (R u61 Z3125 61) 63),Z4032⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4157,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1216,Z2230,Z3579⟩,⟨(R (R Z510 u66 66) u90 90),Z1425,(R Z2643 u119 119),Z3826⟩,⟨(R (R u80 (R Z826 u79 79) 80) u112 112),(R u80 Z1649 80),(R Z2911 u128 128),Z3947⟩,⟨(R u117 Z1053 117),(R u98 Z1942 98),Z3222,Z4051⟩⟩,⟨⟨(R u65 Z232 65),Z1236,(R u111 (R u109 Z2306 109) 111),Z3635⟩,⟨Z565,(R u61 Z1456 61),Z2691,Z3866⟩,⟨(R u82 Z909 82),(R u98 Z1736 98),(R (R Z2964 u123 123) u125 125),Z3986⟩,⟨(R u18 Z1089 18),(R u39 Z2018 39),Z3335,Z4072⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u18 Z1303 18),(R u109 Z2363 109),Z3704⟩,⟨(R u15 Z621 15),Z1502,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3905⟩,⟨Z961,Z1799,Z3086,Z4013⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),(R Z2085 u45 45),Z3463,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z4115 u107 107) u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1167,Z2117,Z3489⟩,⟨(R u80 Z384 80),Z1344,(R Z2381 u112 112),Z3722⟩,⟨(R u109 Z651 109),Z1513,(R Z2778 u53 53),Z3912⟩,⟨Z966,(R u34 Z1813 34),(R Z3095 u59 59),Z4018⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4145,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1197,Z2166,Z3546⟩,⟨(R u65 Z441 65),Z1398,(R u98 (R u82 Z2586 82) 98),Z3784⟩,⟨(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31),(R Z1551 u90 90),(R (R Z2881 u55 55) u64 64),Z3934⟩,⟨(R u82 Z1009 82),Z1905,(R u61 Z3182 61),Z4037⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4166,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1224,Z2241,Z3602⟩,⟨(R u15 Z519 15),Z1430,Z2654,Z3833⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1668 1) 34),Z2922,Z3954⟩,⟨(R u117 Z1064 117),Z1955,(R (R Z3227 u125 125) u128 128),Z4058⟩⟩,⟨⟨Z244,Z1274,(R u111 (R u109 Z2317 109) 111),Z3644⟩,⟨(R u80 Z597 80),(R Z1468 u31 31),Z2696,Z3873⟩,⟨Z935,(R u98 (R Z1745 u66 66) 98),Z2989,(R Z3995 u107 107)⟩,⟨(R u82 Z1108 82),Z2026,Z3352,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4120 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2128 34),Z3498⟩,⟨(R u80 Z394 80),(R (R Z1366 u31 31) u59 59),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3756⟩,⟨(R u109 Z663 109),Z1525,(R u117 Z2787 117),Z3917⟩,⟨(R u18 Z974 18),(R u98 Z1827 98),Z3113,(R Z4023 u107 107)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4149,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1205,(R (R Z2193 u47 47) u59 59),Z3561⟩,⟨(R u65 Z449 65),Z1403,(R (R Z2615 u55 55) u59 59),Z3792⟩,⟨(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),(R (R Z1628 u31 31) u64 64),Z2897,Z3939⟩,⟨Z1023,(R u34 Z1918 34),(R u61 Z3186 61),Z4043⟩⟩,⟨⟨(R u1 Z211 1),Z1228,Z2265,Z3616⟩,⟨(R u15 Z529 15),Z1440,Z2673,Z3854⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R u65 Z1694 65) 98),Z2947,Z3959⟩,⟨Z1076,(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),Z3318,Z4063⟩⟩,⟨⟨(R Z298 u66 66),(R Z1283 u90 90),Z2342,Z3680⟩,⟨(R u80 Z608 80),Z1490,(R u117 Z2733 117),Z3895⟩,⟨Z948,(R u39 Z1763 39),Z2997,Z4002⟩,⟨(R u82 Z1115 82),Z2056,Z3403,(R Z4086 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4133 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1185,(R u34 Z2137 34),Z3517⟩,⟨(R u1 Z414 1),Z1375,(R u117 Z2525 117),Z3761⟩,⟨Z681,Z1534,Z2794,Z3923⟩,⟨(R u18 Z985 18),(R u98 Z1837 98),(R (R Z3120 u123 123) u128 128),Z4028⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4154,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1213,Z2224,Z3575⟩,⟨Z486,Z1412,Z2624,Z3813⟩,⟨(R u80 Z817 80),Z1643,(R (R Z2907 u119 119) u128 128),Z3944⟩,⟨(R Z1048 u53 53),(R u98 Z1936 98),(R Z3203 u64 64),Z4048⟩⟩,⟨⟨(R u65 Z226 65),Z1233,(R (R Z2274 u107 107) u112 112),Z3620⟩,⟨Z546,(R Z1446 u90 90),Z2681,Z3862⟩,⟨(R u82 Z901 82),(R u98 Z1731 98),(R (R Z2960 u123 123) u125 125),Z3983⟩,⟨(R u18 Z1083 18),(R u39 Z2014 39),Z3327,(R Z4068 u107 107)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u18 Z1297 18),(R Z2354 u45 45),Z3688⟩,⟨Z618,(R (R Z1499 u95 95) u125 125),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3901⟩,⟨Z952,Z1782,(R Z3016 u90 90),Z4010⟩,⟨Z1126,(R (R Z2062 u103 103) u112 112),Z3452,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4138 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1190,(R u98 Z2157 98),Z3539⟩,⟨(R u1 Z426 1),(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3765⟩,⟨(R u80 Z701 80),Z1541,Z2859,Z3927⟩,⟨(R u82 Z999 82),(R (R Z1877 u45 45) u53 53),(R u63 (R u61 Z3128 61) 63),Z4033⟩⟩,⟨⟨⟨Z172,Z4162,Z172,Z172⟩,Z1217,Z2233,Z3582⟩,⟨Z512,Z1426,(R (R Z2645 u119 119) u123 123),Z3829⟩,⟨(R (R u80 (R Z827 u79 79) 80) u112 112),(R (R Z1654 u95 95) u128 128),Z2912,Z3948⟩,⟨Z1057,(R u98 Z1943 98),Z3223,Z4052⟩⟩,⟨⟨(R u65 Z233 65),Z1247,(R u109 Z2307 109),Z3637⟩,⟨(R Z588 u16 16),(R u61 Z1457 61),Z2692,Z3868⟩,⟨(R u82 Z912 82),(R u98 Z1737 98),Z2965,Z3987⟩,⟨(R u18 Z1093 18),(R u39 Z2019 39),Z3337,Z4073⟩⟩,⟨⟨Z353,(R u18 Z1306 18),(R u109 Z2364 109),Z3706⟩,⟨(R u15 Z630 15),Z1503,Z2753,(R Z3907 u107 107)⟩,⟨Z962,(R u34 Z1800 34),Z3091,Z4014⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),(R Z2089 u45 45),Z3464,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4116 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1176 u95 95),(R u34 Z2119 34),Z3493⟩,⟨(R u80 Z387 80),Z1349,Z2446,Z3724⟩,⟨Z652,Z1514,(R u117 Z2781 117),Z3914⟩,⟨Z967,(R u34 Z1814 34),(R (R Z3096 u59 59) u64 64),Z4019⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4146,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1199,Z2174,Z3553⟩,⟨(R u65 Z443 65),Z1399,(R u98 (R u82 Z2587 82) 98),Z3787⟩,⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),(R Z1552 u90 90),(R Z2882 u55 55),Z3936⟩,⟨(R u82 Z1011 82),(R u34 Z1910 34),(R u61 Z3183 61),(R Z4039 u107 107)⟩⟩,⟨⟨⟨Z194,Z4167,Z194,Z194⟩,Z1225,Z2242,Z3613⟩,⟨Z522,Z1437,Z2664,Z3847⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1669 1) 34),(R u61 Z2931 61),Z3955⟩,⟨(R u117 Z1065 117),(R u39 Z1959 39),(R Z3228 u125 125),Z4059⟩⟩,⟨⟨Z287,Z1277,(R (R u109 Z2327 109) u125 125),Z3661⟩,⟨(R u80 Z598 80),Z1478,Z2697,Z3874⟩,⟨Z938,Z1746,Z2990,(R Z3996 u107 107)⟩,⟨(R u82 Z1109 82),Z2028,Z3359,(R Z4081 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4121 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2132 34),Z3500⟩,⟨(R u80 Z397 80),(R (R Z1367 u31 31) u59 59),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3758⟩,⟨(R u109 Z664 109),Z1528,(R u117 Z2788 117),Z3918⟩,⟨(R u18 Z981 18),(R u98 Z1828 98),Z3117,(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4150,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1210,(R (R Z2195 u47 47) u59 59),Z3563⟩,⟨(R u65 Z450 65),Z1404,(R (R Z2616 u55 55) u59 59),Z3794⟩,⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2898,Z3941⟩,⟨Z1025,(R u34 Z1922 34),(R u61 Z3187 61),Z4044⟩⟩,⟨⟨(R u1 Z212 1),Z1229,Z2269,Z3617⟩,⟨(R u15 Z530 15),(R Z1441 u90 90),Z2678,Z3858⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R u65 Z1695 65) 98),Z2948,Z3960⟩,⟨(R u18 Z1077 18),(R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55),Z3321,Z4064⟩⟩,⟨⟨Z329,(R Z1285 u90 90),Z2343,Z3683⟩,⟨(R u80 Z609 80),(R (R Z1495 u95 95) u125 125),(R u117 Z2736 117),Z3896⟩,⟨Z949,(R u39 Z1764 39),Z3003,Z4004⟩,⟨(R u82 Z1119 82),(R (R Z2058 u103 103) u112 112),Z3434,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4134 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1186,(R u98 Z2145 98),Z3524⟩,⟨(R u1 Z417 1),Z1381,Z2538,Z3762⟩,⟨(R Z694 u16 16),Z1535,Z2795,Z3924⟩,⟨(R u18 Z986 18),(R u98 Z1839 98),(R Z3121 u123 123),Z4030⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4155,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1214,Z2228,Z3577⟩,⟨Z498,Z1413,(R (R Z2641 u119 119) u123 123),Z3816⟩,⟨(R u80 Z820 80),(R u80 Z1644 80),(R (R Z2909 u119 119) u128 128),Z3945⟩,⟨Z1051,(R u98 Z1937 98),Z3220,Z4049⟩⟩,⟨⟨(R u65 Z227 65),Z1234,(R u111 (R u109 Z2303 109) 111),Z3632⟩,⟨(R (R Z560 u79 79) u107 107),Z1447,Z2682,Z3863⟩,⟨(R u82 Z902 82),(R u98 Z1732 98),(R (R Z2961 u123 123) u125 125),Z3984⟩,⟨(R u18 Z1087 18),(R u39 Z2015 39),Z3328,(R Z4070 u112 112)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u18 Z1299 18),(R u109 Z2361 109),Z3697⟩,⟨(R u15 Z619 15),Z1500,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3902⟩,⟨Z953,(R (R Z1794 u103 103) u107 107),(R Z3017 u90 90),Z4011⟩,⟨Z1129,Z2064,Z3460,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4139 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1191,(R u98 Z2160 98),Z3540⟩,⟨Z429,(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3771⟩,⟨Z705,Z1542,Z2875,(R Z3929 u107 107)⟩,⟨(R u82 Z1000 82),(R u117 (R u109 Z1886 109) 117),(R u63 (R u61 Z3137 61) 63),Z4034⟩⟩,⟨⟨⟨Z184,Z4163,Z184,Z184⟩,Z1218,Z2235,Z3585⟩,⟨(R u15 Z513 15),Z1427,(R (R Z2646 u119 119) u123 123),Z3830⟩,⟨(R (R u80 (R Z828 u79 79) 80) u112 112),Z1659,(R u61 Z2917 61),(R Z3950 u107 107)⟩,⟨(R u117 Z1058 117),(R u98 Z1944 98),(R (R Z3224 u125 125) u128 128),(R Z4054 u107 107)⟩⟩,⟨⟨(R u65 Z237 65),Z1248,(R u109 Z2309 109),Z3639⟩,⟨(R Z590 u16 16),(R u61 Z1465 61),Z2693,Z3870⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u98 Z1739 98),Z2966,Z3988⟩,⟨(R u18 Z1094 18),(R u39 Z2020 39),Z3339,Z4075⟩⟩,⟨⟨(R (R Z375 u7 7) u16 16),(R u18 Z1308 18),(R u109 Z2365 109),Z3716⟩,⟨(R u15 Z632 15),Z1504,Z2767,(R Z3909 u112 112)⟩,⟨Z963,(R u34 Z1801 34),(R (R Z3092 u59 59) u64 64),Z4015⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R u109 Z2096 109),Z3465,Z4100⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
