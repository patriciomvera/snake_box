import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2501412 : Store4 := (node (node (node (node (node (lf 90119) (lf 58827831861259) (lf 1008921229322191048) (lf 3522863)) (node (lf 25840603750407) (lf 102816619585683) (lf 136904298930389) (lf 3457393)) (node (lf 963870386017198214) (lf 103916399583387) (lf 136904835915945) (lf 10469531676)) (node (lf 88521223381137) (lf 5973286983) (lf 2039929) (lf 15436529718))) (node (node (lf 10134560903) (lf 7315267629) (lf 7852499029) (lf 3506497)) (node (lf 7674638247921714299016) (lf 1499191) (lf 68725987057749) (lf 3375485)) (node (lf 32437673615379) (lf 4094009373) (lf 1062978719843958954) (lf 13825064990)) (node (lf 1417379) (lf 12175328511995280900106) (lf 2072701) (lf 1884227))) (node (node (lf 110511187435657) (lf 1360113478899417126) (lf 119311441748167) (lf 3490127)) (node (lf 14161207443) (lf 100617260679318) (lf 12986944728738600517712) (lf 102264245534736)) (node (lf 846763051944411276) (lf 175925887434800) (lf 1925295) (lf 13825761358)) (node (lf 100616656707719) (lf 7315628109) (lf 3326211) (lf 128657222615126))) (node (node (lf 86321394720907) (lf 97318524493969) (lf 66526963769429) (lf 3539297)) (node (lf 47830836371475) (lf 101717107875993) (lf 860261) (lf 10201096216)) (node (lf 2214846493) (lf 125358554317000) (lf 203417436569682) (lf 113261375242286)) (node (lf 11879653543) (lf 936862535504150670) (lf 3522847) (lf 16913309820)))) (node (node (node (lf 1204359) (lf 102815948431499) (lf 5839167571) (lf 3424567)) (node (lf 96216999387275) (lf 3825639475) (lf 123709622395033) (lf 3391859)) (node (lf 119307280507029) (lf 103366643826842) (lf 1925227) (lf 10469810204)) (node (lf 88521156264080) (lf 7047159881) (lf 66527500640313) (lf 113262180548666))) (node (node (lf 13355835527) (lf 11611234445) (lf 16443449557) (lf 3195205)) (node (lf 1204243) (lf 1396146674501828646) (lf 68725987057693) (lf 3383707)) (node (lf 10537361555) (lf 103916399665309) (lf 7315742765) (lf 1875998)) (node (lf 1876137) (lf 129206375243915) (lf 1711436585662906428) (lf 117661569302606))) (node (node (lf 5033287691) (lf 11879702699) (lf 118761685926086) (lf 3342675)) (node (lf 7748434236364146507923) (lf 3825655833) (lf 123709622460577) (lf 15369109520)) (node (lf 18144022421519) (lf 581699) (lf 128658297176238) (lf 15033720928)) (node (lf 127005875364007) (lf 15906513101) (lf 3482023) (lf 15369764960))) (node (node (lf 112710479126669) (lf 1466419) (lf 53332287234073) (lf 3342691)) (node (lf 47832447049751) (lf 136901614182553) (lf 1908965) (lf 10201374744)) (node (lf 53328528793625) (lf 12027664485213765386246) (lf 2007157) (lf 15369355310)) (node (lf 12416589993) (lf 6510223439) (lf 3260709) (lf 136355146301546)))) (node (node (node (lf 1335443) (lf 6862972516324592599178) (lf 118211795902611) (lf 3359035)) (node (lf 783705509597364358) (lf 12416622771) (lf 8265118743802991411352) (lf 3252619)) (node (lf 7969714099905612644488) (lf 4094124085) (lf 58830516477995) (lf 136349911810076)) (node (lf 417827) (lf 13490512009) (lf 1693419987324829752) (lf 15369453626))) (node (node (lf 7305658333200028598407) (lf 15906250925) (lf 48934106587207) (lf 3211591)) (node (lf 3422773267) (lf 101717107957927) (lf 6510338079) (lf 3506559)) (node (lf 12550627475) (lf 139100906021021) (lf 110016824868412175078228012) (lf 16912449566)) (node (lf 1026919682631073954) (lf 1053955576194228362) (lf 16980476092) (lf 15436726350))) (node (node (lf 13624254603) (lf 3288719401) (lf 1777753) (lf 3539287)) (node (lf 117108525703317) (lf 3825639449) (lf 15101198496) (lf 138548129792016)) (node (lf 10551681742394114621454) (lf 630857) (lf 7047094321) (lf 15704342563)) (node (lf 1384489) (lf 1695823) (lf 3244303) (lf 138553498501216))) (node (node (lf 17043571204107) (lf 32439284424723) (lf 136903762043093) (lf 3342697)) (node (lf 118207768879251) (lf 33539064422427) (lf 128108608413863) (lf 136349643374616)) (node (lf 2214830105) (lf 118210990497927) (lf 8389566517) (lf 138550143057966)) (node (lf 8560118009301034123400) (lf 6510223377) (lf 3309863) (lf 8560118009301034123400)))) (node (node (node (lf 2617368583) (lf 3288703019) (lf 1744981) (lf 3350935)) (node (lf 114910844559501) (lf 12685090997) (lf 14094516378) (lf 3473785)) (node (lf 1269787) (lf 68723570860077) (lf 1630361895557480490) (lf 11677319198)) (node (lf 1466531) (lf 8560262142083443769480) (lf 136905574121656) (lf 138550948364346))) (node (node (lf 110510650499207) (lf 1433647) (lf 12617996333166656897094) (lf 3244363)) (node (lf 12013707411) (lf 828762948696850582) (lf 1843297) (lf 9663922192)) (node (lf 6936696433977169445004) (lf 4094107697) (lf 1135037413930598604) (lf 12215148598)) (node (lf 10846892702916925472774) (lf 7315497035) (lf 3162371) (lf 123159664394326))) (node (node (lf 13624369291) (lf 401453) (lf 66526963769431) (lf 3318163)) (node (lf 30238650343447) (lf 8120639513) (lf 126459139874978) (lf 10939990040)) (node (lf 10551960965571011592206) (lf 1876169) (lf 202317119488048) (lf 16912769148)) (node (lf 3825606697) (lf 12322848423588720590862) (lf 3244315) (lf 15705350250))) (node (node (lf 43433863553039) (lf 92484965266054652776169490) (lf 123709622509721) (lf 3285391)) (node (lf 118209782145171) (lf 1414163272302936090) (lf 8121032777) (lf 10940022812)) (node (lf 2214797329) (lf 963883583378350214) (lf 136905641074869) (lf 117659958689846)) (node (lf 58827831877675) (lf 114912858284177) (lf 3359023) (lf 58827831877675))))) (node (node (node (node (lf 548871) (lf 90067113590792198824411146) (lf 941365585509941392) (lf 3277107)) (node (lf 43432789794823) (lf 819754100241744018) (lf 123709622493337) (lf 3482023)) (node (lf 963870385950048390) (lf 102816351084699) (lf 136904835670185) (lf 113260167282716)) (node (lf 123705863938201) (lf 7047028807) (lf 66528306077785) (lf 128655075131446))) (node (node (lf 11208302727) (lf 7315365933) (lf 14564368595) (lf 3522881)) (node (lf 7674638256168252850316) (lf 31339772796967) (lf 53332555767837) (lf 3391869)) (node (lf 32437673615371) (lf 8389107757) (lf 1941613) (lf 14362001438)) (node (lf 1482915) (lf 13893214411) (lf 68726792364093) (lf 15704342595))) (node (node (lf 900812294652502150) (lf 1360113478899417102) (lf 119311441748119) (lf 3539279)) (node (lf 12013756563) (lf 1515577) (lf 12986944728738600517664) (lf 113259361976336)) (node (lf 846764701413179532) (lf 175925887434784) (lf 1892559) (lf 14362001443)) (node (lf 127005875314855) (lf 14027432139) (lf 3350935) (lf 136353804124246))) (node (node (lf 95118293049483) (lf 97318457409704) (lf 53332287332377) (lf 3162467)) (node (lf 47832446984211) (lf 136901614297257) (lf 893029) (lf 113259898847256)) (node (lf 53328528793629) (lf 1630279) (lf 203417436569650) (lf 117659421818926)) (node (lf 12416524455) (lf 1712209) (lf 3178789) (lf 15705358442)))) (node (node (node (lf 1335431) (lf 102816082649227) (lf 5839151123) (lf 3473719)) (node (lf 113809185431691) (lf 4094074931) (lf 136904298930329) (lf 3424627)) (node (lf 101715631349911) (lf 103366643761306) (lf 59930565173323) (lf 15369207836)) (node (lf 123156108116120) (lf 14027399367) (lf 1693419988130267224) (lf 117660227125306))) (node (node (lf 11208417415) (lf 15906218155) (lf 14564368533) (lf 3227973)) (node (lf 1812127763) (lf 1396146674501828630) (lf 12839366271999003951132) (lf 3408255)) (node (lf 102814874558603) (lf 139100906021045) (lf 68726792478765) (lf 1884190)) (node (lf 1482925) (lf 15772278987) (lf 1711436585126035516) (lf 123159127523406))) (node (node (lf 2885902347) (lf 792729753094504590) (lf 118761685926038) (lf 3359063)) (node (lf 86321931657363) (lf 8120639543) (lf 15101264080) (lf 15436218384)) (node (lf 17044242358287) (lf 614467) (lf 7315726417) (lf 1876003)) (node (lf 127005875298439) (lf 14027432077) (lf 3514795) (lf 15436873824))) (node (node (lf 918828891648401546) (lf 32439284441139) (lf 66526963769369) (lf 3178857)) (node (lf 47832446984199) (lf 1531963) (lf 1941733) (lf 15369175064)) (node (lf 2214846481) (lf 118211393167559) (lf 8389599349) (lf 15436464174)) (node (lf 15637815465) (lf 5436465169) (lf 3309861) (lf 138554169589866)))) (node (node (node (lf 89070240874630) (lf 8633913991695816810658) (lf 14295916691) (lf 3391803)) (node (lf 82209907429036952849072140) (lf 12685058227) (lf 9150562459341049888920) (lf 3375481)) (node (lf 7969822186296669536392) (lf 4094124077) (lf 1630362445917470794) (lf 138548935098396)) (node (lf 811043) (lf 14564335817) (lf 136905641238745) (lf 15436562490))) (node (node (lf 22541666230281) (lf 12684992653) (lf 48934106587159) (lf 3293511)) (node (lf 5570256915) (lf 101717107957911) (lf 6376054863) (lf 3539327)) (node (lf 12550627467) (lf 139100905906333) (lf 139104127639757) (lf 11677319203)) (node (lf 1368103) (lf 1679437) (lf 139104597409980) (lf 128656685744206))) (node (node (lf 10403045515) (lf 3288719377) (lf 53332287348821) (lf 3211609)) (node (lf 954862087250813074) (lf 8120639541) (lf 123709555343520) (lf 85772107743256)) (node (lf 10551960966121102983190) (lf 11953940565911115726914) (lf 202317388120144) (lf 16643981347)) (node (lf 3288670247) (lf 44535523106831) (lf 3490065) (lf 1884261))) (node (node (lf 17043571204103) (lf 3959873587) (lf 119311441764505) (lf 3391851)) (node (lf 100615582834823) (lf 11584825526706189451290) (lf 15503777959) (lf 138548666662936)) (node (lf 53328528777241) (lf 127008023109831) (lf 112434676557187076642734132) (lf 102266795671606)) (node (lf 1400875) (lf 123709085573325) (lf 3195179) (lf 1400875)))) (node (node (node (lf 4764852231) (lf 4094009387) (lf 6241820755) (lf 3375425)) (node (lf 114910844690577) (lf 12416622741) (lf 1720474) (lf 3539321)) (node (lf 17044376608787) (lf 68723570860061) (lf 15906726091) (lf 12214255646)) (node (lf 1859747) (lf 1663051) (lf 136905573990584) (lf 13825065027))) (node (node (lf 92919001325703) (lf 26941189349415) (lf 12617996333166656897046) (lf 3342667)) (node (lf 14161191059) (lf 101167352135846) (lf 53332555800657) (lf 10939924496)) (node (lf 720662262378037388) (lf 4094107681) (lf 1067481769849749676) (lf 12482723875)) (node (lf 10846928731713944436742) (lf 5167996941) (lf 3187075) (lf 14362124374))) (node (node (lf 13624500363) (lf 401449) (lf 53332287348761) (lf 3375457)) (node (lf 47830836387863) (lf 94300641405253634983526424) (lf 128658163130530) (lf 95667712540696)) (node (lf 1318945) (lf 1745101) (lf 1657384043480219696) (lf 100067235512366)) (node (lf 7046832169) (lf 12322848423038629232654) (lf 3359007) (lf 16643981413))) (node (node (lf 25840603750411) (lf 102816619602099) (lf 136903762043081) (lf 3375473)) (node (lf 118209782145159) (lf 1414162721943142426) (lf 8121032745) (lf 95667980976156)) (node (lf 53328528744465) (lf 1035941177416278150) (lf 1135043461982748884) (lf 123157516910646)) (node (lf 32438747488267) (lf 123709085573265) (lf 3408175) (lf 32438747488267))))) (node (node (node (node (lf 9518817198302440800262) (lf 90068884478223274941366282) (lf 1008921229187940496) (lf 3359031)) (node (lf 43433863667727) (lf 837768498751226002) (lf 136903762026649) (lf 3539313)) (node (lf 1253401) (lf 846779546229620890) (lf 1049465172316979368) (lf 117658213859356)) (node (lf 123705863938193) (lf 5973352521) (lf 66528306077753) (lf 136351656640566))) (node (node (lf 10134610055) (lf 11879686315) (lf 16443416787) (lf 3547567)) (node (lf 7674638256168252850312) (lf 31339772796951) (lf 68725987057741) (lf 3416479)) (node (lf 10404224881745549475850) (lf 8389107741) (lf 8389501035) (lf 15033171998)) (node (lf 1417385) (lf 15772262603) (lf 1711436585663037532) (lf 16643981379))) (node (node (lf 1812062219) (lf 1360113478899384334) (lf 119311441649815) (lf 3162451)) (node (lf 14161240211) (lf 3825655861) (lf 12986944728738600452128) (lf 117657408552976)) (node (lf 18144022454295) (lf 175925887369248) (lf 1892527) (lf 14362632278)) (node (lf 127004935774343) (lf 15906480331) (lf 3416479) (lf 138552827412566))) (node (node (lf 112710479093899) (lf 97318457409680) (lf 66526426865689) (lf 3260771)) (node (lf 30238650327047) (lf 136901614297241) (lf 958565) (lf 117657945423896)) (node (lf 18144022437905) (lf 47834058006599) (lf 203417436438578) (lf 123156980039726)) (node (lf 11342766217) (lf 53331750412365) (lf 3195173) (lf 16644882552)))) (node (node (node (lf 1204363) (lf 129205167055019) (lf 12470386349580669698066) (lf 3522871)) (node (lf 96216999387271) (lf 4094107701) (lf 136903761928345) (lf 3539315)) (node (lf 119307817394327) (lf 102816283967642) (lf 59930565173291) (lf 15436316700)) (node (lf 319523) (lf 14564270279) (lf 1693419988130267192) (lf 123157785346106))) (node (node (lf 13355901063) (lf 12685025453) (lf 16443416725) (lf 3293509)) (node (lf 3422740499) (lf 1396146674501730326) (lf 12839492372788570325020) (lf 3441023)) (node (lf 10537361547) (lf 103916399599773) (lf 8389501005) (lf 15704342558)) (node (lf 1876141) (lf 13893197963) (lf 16980541676) (lf 13825253454))) (node (node (lf 5033385995) (lf 1450033) (lf 118761685827734) (lf 3424599)) (node (lf 117108257235091) (lf 66524279136297) (lf 123709555343520) (lf 128652524994576)) (node (lf 52228882915351) (lf 680003) (lf 7315726385) (lf 1884195)) (node (lf 6715398561535624495238) (lf 15906480269) (lf 3547567) (lf 128657893703776))) (node (node (lf 918828892453707914) (lf 3691421747) (lf 103972048106303450790821912) (lf 3211625)) (node (lf 84023517438318590189256710) (lf 33539064487979) (lf 2007269) (lf 15436283928)) (node (lf 53328528793617) (lf 113812943986823) (lf 8121131093) (lf 128654538260526)) (node (lf 15637881001) (lf 6510223437) (lf 3326245) (lf 138555109113976)))) (node (node (node (lf 1105927) (lf 8633859947400709554314) (lf 14430134419) (lf 3522875)) (node (lf 82209907429036952849072136) (lf 12148170901) (lf 14161633435) (lf 3424633)) (node (lf 7969822190145161576584) (lf 4094124061) (lf 1630362445917470762) (lf 286750)) (node (lf 1368227) (lf 15638077641) (lf 136904835801273) (lf 128655343566906))) (node (node (lf 84122371432583) (lf 15906349229) (lf 48934106488855) (lf 3342663)) (node (lf 5570453523) (lf 101717107859607) (lf 6376054815) (lf 83572547584016)) (node (lf 837755303000948874) (lf 1135011022429913260) (lf 139104127639725) (lf 11678277678)) (node (lf 30239724216359) (lf 5436448843) (lf 139104597409980) (lf 136353267253326))) (node (node (lf 13624270987) (lf 401455) (lf 66526426882133) (lf 3244381)) (node (lf 954862087519248530) (lf 3825541145) (lf 123709555343520) (lf 10200793112)) (node (lf 10551960966121102983182) (lf 1679561) (lf 202317388120112) (lf 16644333688)) (node (lf 3825541159) (lf 12322848423588720623686) (lf 3522833) (lf 1884389))) (node (node (lf 25840603766799) (lf 3691405331) (lf 123709622509769) (lf 3457387)) (node (lf 118207768879239) (lf 1414163272303001642) (lf 1044962122311188646) (lf 10469228572)) (node (lf 2214830097) (lf 118211393151111) (lf 139104933028053) (lf 12214362166)) (node (lf 32438747504683) (lf 114912858316945) (lf 3244331) (lf 32438747504683)))) (node (node (node (lf 2617434119) (lf 7315234859) (lf 7852433491) (lf 3440961)) (node (lf 6493974569610265067656) (lf 16443187381) (lf 1654938) (lf 3187075)) (node (lf 17044376608779) (lf 4094074909) (lf 130307900334283) (lf 12482723870)) (node (lf 368681) (lf 58829174317131) (lf 1121530463204868280) (lf 14362001475))) (node (node (lf 110511187370119) (lf 26941189349391) (lf 12617996333166656798742) (lf 3359055)) (node (lf 10403111059) (lf 101167352135830) (lf 53332555800609) (lf 95667175669776)) (node (lf 846764701413228692) (lf 4094042145) (lf 1925351) (lf 12483584058)) (node (lf 100617059377319) (lf 6241787981) (lf 3227907) (lf 15369683030))) (node (node (lf 15944059559947) (lf 401425) (lf 66526426882121) (lf 3490145)) (node (lf 47832447000599) (lf 101717107974297) (lf 1876069) (lf 100065759117336)) (node (lf 18144022470681) (lf 1876173) (lf 7852548179) (lf 102266258800686)) (node (lf 3825541129) (lf 114912858300615) (lf 3440927) (lf 16644874360))) (node (node (lf 43432789794827) (lf 100617462112403) (lf 119311441666201) (lf 3408241)) (node (lf 963853893275631750) (lf 103916399648939) (lf 13282196222757233557544) (lf 100066027552796)) (node (lf 6509830169) (lf 1646665) (lf 1117027413064843444) (lf 12214640694)) (node (lf 58827831894059) (lf 123709085556881) (lf 3440943) (lf 58827831894059))))) (node (node (node (node (lf 1138823) (lf 102816082665643) (lf 1728595) (lf 3408183)) (node (lf 81605370723237347941498886) (lf 1482805) (lf 136904298930377) (lf 3359091)) (node (lf 48930482233367) (lf 103366643826858) (lf 1117020815994978472) (lf 123155772080156)) (node (lf 123705863905425) (lf 7047094345) (lf 66528305946681) (lf 138550679928886))) (node (node (lf 11208351879) (lf 12684992683) (lf 14295916693) (lf 3178821)) (node (lf 7674638256168252833928) (lf 31339772698647) (lf 53332555702301) (lf 3359103)) (node (lf 102814874558611) (lf 95509714816837451367415836) (lf 7315742797) (lf 827422)) (node (lf 1482921) (lf 13758980235) (lf 1711436585663037500) (lf 16912449603))) (node (node (lf 2885804043) (lf 1360112928808026126) (lf 118211661586583) (lf 3293523)) (node (lf 14161436819) (lf 3825655849) (lf 12986944728738332016672) (lf 123154966773776)) (node (lf 18144022454287) (lf 175925618933792) (lf 1695919) (lf 15033172003)) (node (lf 100617059360903) (lf 13758980237) (lf 3449251) (lf 15033213024))) (node (node (lf 95118293082253) (lf 97318457376912) (lf 66526963769417) (lf 3309923)) (node (lf 47830836371463) (lf 136901614280857) (lf 1876195) (lf 123155503644696)) (node (lf 2214846489) (lf 47834057990151) (lf 203416228479026) (lf 11677769774)) (node (lf 15637749927) (lf 53331750412361) (lf 3227941) (lf 16913318012)))) (node (node (node (lf 1335435) (lf 129205167022219) (lf 14430150867) (lf 3211577)) (node (lf 113809185431687) (lf 7852204085) (lf 9150593986187843240136) (lf 3342709)) (node (lf 6789122479188201341064) (lf 1548349) (lf 59930564976683) (lf 128653330300956)) (node (lf 352291) (lf 15638012103) (lf 1693419988130136120) (lf 12483076154))) (node (node (lf 13356032135) (lf 11879686285) (lf 1761367) (lf 3342661)) (node (lf 5570224147) (lf 1396146124410372118) (lf 6510338127) (lf 3473791)) (node (lf 12550643867) (lf 139100906021037) (lf 8389500973) (lf 16643981342)) (node (lf 1876149) (lf 15772246155) (lf 16980541628) (lf 15369617486))) (node (node (lf 9597722763) (lf 3288719405) (lf 118211594469526) (lf 3490135)) (node (lf 99516339658901) (lf 66524279136281) (lf 15101264032) (lf 136349106503696)) (node (lf 52228882882575) (lf 811075) (lf 7315529777) (lf 1884323)) (node (lf 8486285992611741450374) (lf 1062963875027697804) (lf 3383707) (lf 136354475212896))) (node (node (lf 1171471) (lf 3959857203) (lf 123709622509781) (lf 3309929)) (node (lf 100615582834835) (lf 33539064487963) (lf 15638257831) (lf 128653061865496)) (node (lf 6509830175) (lf 127008023060679) (lf 8121131061) (lf 136351119769646)) (node (lf 15637749897) (lf 6510223433) (lf 3162407) (lf 15637749897)))) (node (node (node (lf 1543626759) (lf 1417261) (lf 117661972979858) (lf 3277117)) (node (lf 82209907429036952849055752) (lf 16443154611) (lf 1720522) (lf 3449251)) (node (lf 7969822190145161560200) (lf 8389107771) (lf 1630362445917274154) (lf 1335326)) (node (lf 1400995) (lf 15638143177) (lf 136905574121688) (lf 136351925076026))) (node (node (lf 92918464454791) (lf 15906218125) (lf 47834326425623) (lf 3195211)) (node (lf 10134659219) (lf 100617327796375) (lf 6375989279) (lf 85771570872336)) (node (lf 1286173) (lf 1135011022027194524) (lf 139104127393965) (lf 12214255651)) (node (lf 30239724199943) (lf 6241755211) (lf 3129438) (lf 138552290541646))) (node (node (lf 11476885643) (lf 3288719377) (lf 53332287348809) (lf 3342685)) (node (lf 1237015) (lf 8120639529) (lf 13060772240729089523746) (lf 10200834072)) (node (lf 10551960966121102950414) (lf 1745097) (lf 202317387923504) (lf 16912449571)) (node (lf 7046766631) (lf 12322848423588720623630) (lf 3293463) (lf 15704342629))) (node (node (lf 43432789811215) (lf 3959840787) (lf 136904298930391) (lf 3342701)) (node (lf 118209782161559) (lf 1414163272303001626) (lf 1908841) (lf 10469269532)) (node (lf 6509830173) (lf 127008023044231) (lf 139104933028021) (lf 113261912113206)) (node (lf 58827026571307) (lf 123709085573321) (lf 3309867) (lf 58827026571307)))) (node (node (node (lf 4764917767) (lf 4094042157) (lf 6241853525) (lf 3473729)) (node (lf 7674566190327676371080) (lf 16443220149) (lf 14094516378) (lf 3219847)) (node (lf 32437673631771) (lf 8389107765) (lf 130307900137643) (lf 548894)) (node (lf 10773348927599370633250) (lf 12175202411205714526218) (lf 136904768684216) (lf 1876035))) (node (node (lf 92919001391241) (lf 25841409253391) (lf 12617996332616565440534) (lf 3457359)) (node (lf 12013723795) (lf 101167352037526) (lf 53332287299617) (lf 100065222246416)) (node (lf 846764701413228684) (lf 3825606689) (lf 1925327) (lf 13825064995)) (node (lf 96218610196615) (lf 7315529805) (lf 3293443) (lf 15436791894))) (node (node (lf 24740957921293) (lf 97318524526737) (lf 66526426882073) (lf 3514795)) (node (lf 30238650327059) (lf 136901614297269) (lf 827491) (lf 102264782405656)) (node (lf 18144022470673) (lf 1876181) (lf 7852548147) (lf 11677491246)) (node (lf 7046897705) (lf 14027448523) (lf 3490079) (lf 16912449637))) (node (node (lf 43433863536651) (lf 102816485367955) (lf 136903762043033) (lf 3441009)) (node (lf 963870386017198226) (lf 103916399648923) (lf 136904835915977) (lf 102265050841116)) (node (lf 6509830161) (lf 5436416071) (lf 1135041811574325428) (lf 15369420854)) (node (lf 58827026554891) (lf 123709085524113) (lf 3457327) (lf 58827026554891))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1af2298c4e30a61 0xf523f7c25d04aa 0xd823f8c3e9095e 0x1d412147f38726) (w 0x176e35485da8feb 0x1bb22fec6970bf9 0x1aa430d47f788d6 0x188e2e686228ff3)) (q (w 0x1fde3f287f70f95 0x177c1a385cb0c41 0x1ff634b86948ff7 0x1a5634a86970cfd) (w 0x17842c785cd0d35 0x11f623e83608fff 0x131a400c6a90bf1 0x16da401c16f0962))) (q (q (w 0x1a9a2e7c5cf0d4e 0x16dc32d88058d52 0x1842404c4c7100f 0xfc436546118d52) (w 0x201640286929017 0x125a2fcc7f90bf1 0xf0c3f9480d8756 0x1a9c354867a8fe7)) (q (w 0xfd41fc8360901f 0x204e2e685e09023 0x19ea2e9c65f0ba5 0x46418548159002) (w 0x206612a8346902f 0x1aca358c6b10b6d 0x178440dc5b70b9a 0x207607a844c8bc3)))) (q (q (q (w 0x1c7440fc1fd0485 0x5ac36348218e32 0x16242ac482382de 0x19ec1a384c7104b) (w 0xaa2413c61b0cb6 0xc5c1a048298596 0x10e01180429057 0x20b61c583930899)) (q (w 0x1a562c886950aa9 0x133c26884230fe5 0x18aa417c49d0936 0x12ac1a986550d22) (w 0x20ce19883089063 0x43a41ac7450025 0x197c32e483785c2 0x20e6341863e8cbb))) (q (q (w 0x1822320c65f0c81 0x4b400945c78b8e 0x1a94309483b8252 0x4bc39e883a907b) (w 0x20ee3ac80128e7b 0x18ba3a4c7490025 0x20fe2f683530b86 0x1342356c6ad0b6d)) (q (w 0x1224241836107e6 0x206c3064841899e 0x210e1d1849c9037 0x17fa23ec47308f9) (w 0x187c12288458b92 0x21261f98360908f 0x212e39084b50f51 0x212c25b84b30e45))))) (q (q (q (q (w 0x181635486049097 0x138c289484d8c36 0x1ffc0a8484f89be 0x13ac27685ac8fff) (w 0x193634b864c90a3 0x1772429c6a90c95 0x1ce400945dd8b8e 0x17fc34186ae8e73)) (q (w 0x173430045ff8b6e 0x1de416587c28c03 0x215e13982ae90ab 0x177a42cc6a50d45) (w 0x1fe432545cb8b96 0x183c34f85e48bbf 0x1d140d845e5833e 0x189c1a9464b8f7a))) (q (q (w 0x1f843ac81b08e8b 0x67c2e185ec8eb3 0x171434485648b87 0x17b61d6849c8b8b) (w 0x82442dc1330615 0x217e20a844a90bb 0x21860ca81990581 0xd12431c27305ed)) (q (w 0x1aa431e4847908e 0x542432c65b0c7b 0x17f430445dd8bba 0x1c6425a87628bfb) (w 0x1d8425b87188c13 0x21a61d6849690cf 0x21ae18b83150e25 0x16dc1a287f90d4d)))) (q (q (q (w 0x1c323fcc3250d4f 0x1dc2436c793062a 0x1faa437c6fb064a 0x1ed2438c70f064a) (w 0x55a439c72f096e 0x179416d47fb8ff6 0x1cd400945e58fb6 0x218643080128e6b)) (q (w 0x1caa3a0c7410025 0x35243ac7cb0962 0x6540e74295852a 0x1cac08f870c839f) (w 0x17840ab48778f26 0x13a4276859890f3 0x3bc14082bc90f7 0x21fe2e4868090fb))) (q (q (w 0x22063b184590edd 0x10161ab835b0809 0x220e18d81fd05f1 0x1a1a345c6970d15) (w 0x15ac2d446878d52 0x1aa620783608d2f 0x181e34486a50c0d 0xc3c0f98269060d)) (q (w 0x221e0f68398910b 0x852444c61b0685 0x89e184830d044e 0x178c445c69d0b71) (w 0x7fc446c19f000a 0x15b42c7488f83ee 0x224e2b5872e9123 0x126a344c6a50d11)))))) (q (q (q (q (q (w 0x1a1c3494895882a 0x158c30382aa912f 0x22660fe82468c0f 0xd12449c8930e61) (w 0x122fcc2430bf2 0x15922dcc5bb0b72 0x9cc17a45bb8ad6 0x184c35285fa9137)) (q (w 0x227613982aa8c27 0x227e16482cb0de1 0x22863cb81fd0edd 0xbea451c5250a25) (w 0x173430a48a584e6 0x185616587b48b9b 0x13660cd84e709b1 0x229e3d584b70e49))) (q (q (w 0x1c822e4c5c90c3d 0x229e45384af0962 0x16ba2e4c5c90d01 0xd1a340c569061e) (w 0x10a42be48a98c36 0x3642ee82aa9157 0x4c424d45dd859e 0x19d63418674915b)) (q (w 0x15f2457c2970af9 0x22c62d885ad053e 0x105a339c6a50ce5 0x7f444d48b3884a) (w 0x22d629185b09137 0x90a45bc5cd05e9 0x1a743224815902a 0x22e62b587b68c8b)))) (q (q (q (w 0x89a45dc3ab093d 0x105a113c30d032e 0x22f624e84970262 0xd8245fc5250b55) (w 0x230623784750746 0x112c1b5846f06c1 0xdea461c415089e 0x2316227844b071a)) (q (w 0xf82463c5250aad 0xd82464c027005e 0x11d41b048cb8852 0xdd4227447588de) (w 0x17f62fe8240919b 0x1592243c48706c1 0x225e2b5858f112e 0x1484467c53d09b1))) (q (q (w 0x167c14e857e91a3 0x69413248d38b2e 0x7b4282426584ce 0x622133c5970b36) (w 0x212246ac12f01ea 0x2114121484987ee 0x23660f181ce91af 0x4a46dc2c1057a)) (q (w 0x19ec2ab46d98db2 0x14445862691bb 0x9c4446462786a6 0x13b4469427184d6) (w 0x1fcc267488b8b2e 0x20fc0cf48df89a2 0x13441c984ce907f 0x238e18785b091c3))))) (q (q (q (q (w 0x125a472c4290b59 0x108c20b48e78846 0x1d84259876291d3 0xde61c6837891d7) (w 0x20721c6c3a50939 0x7b42cd481d88fa 0x21341a348ed8b2e 0x1d435f48ef8556)) (q (w 0x36c0a948f18eb6 0x20142c748f3896a 0x23d62b588058b6e 0x16b247bc8070985) (w 0x1641d848f9846a 0xd0a47dc49b092e 0x61420148fd864a 0xd6c1ab84cb099e))) (q (q (w 0x1224241836091ff 0x121e24084869203 0x154a481c11f02a5 0xf9c263490587d2) (w 0x242635585b6920f 0x1aaa485c4a911ed 0x1a8e2db86a30d4a 0x18bc1a946a58b4a)) (q (w 0x8de11b81428c5f 0x193a355c6a10b4d 0x61c201464f8cbe 0x1aca32fc4cb099e) (w 0x16dc17d890d8b9a 0x1836312860c921f 0x24462db82ab0d66 0x244e224802d0895)))) (q (q (q (w 0xf8c48ac15b09a1 0x244c1bd8448922f 0x246e1f485569233 0x73a48ec4770995) (w 0x247e15d82bd0056 0x132a490c0e902a5 0x109413349238792 0x16da492c361090e)) (q (w 0x61c36d480f901e 0x16443f782d9124f 0x164633d86930aaa 0xaf2494c1870d79) (w 0x18ac1a9492b8182 0x24b643783428c57 0x1412497c3a5092d 0x18b41a941e783ce))) (q (q (w 0xb640b883428c5b 0x24ce0b787189263 0xaaa486c90d0b6d 0x243417b493581d2) (w 0xfac49484cc921b 0x16b43b8492987c6 0x24e61f18558926f 0x55249dc3730891)) (q (w 0xd8c1ec493d80ee 0x35c341844d0c7e 0x18fe2db88790d5e 0x18fa341c2c9068d) (w 0x794021493f80ee 0x2e605c82948087 0x7320f2c1990509 0x13b42bd41cd832a))))))) (q (q (q (q (q (q (w 0xa56276857c850b 0x136a2bdc4ed0afd 0x664141419b8336 0x8460cb82108507) (w 0x852109c1970425 0x13ac29d4215832e 0x1416274850489b7 0x14e2283c4e90a0d)) (q (w 0x13b4455453989d6 0x15f627688ae8a77 0xda2102c18f0409 0xd2c1d043698692) (w 0xe7e1a5839e8743 0x15ca27ec4e109f9 0x64413c457389ca 0x10361a6840c84f3))) (q (q (w 0x6ea101c18f0405 0x6340dc41bb831a 0x135e0c984d68373 0x223a2bfc7530bc9) (w 0x16fc00245e5831e 0x17062e080048b7f 0x67a002c5bd0009 0x179c0cf45bd8bc6)) (q (w 0x179e2f4819e8bc7 0xd4a0cfc5eb033d 0x1acc2db43538c52 0x16de35785b68bd3) (w 0x198a2eac6250ba9 0x1a742f745eb8d3a 0x17ce34f85f28bdf 0xd4a312c69f0c6d)))) (q (q (q (w 0x1a4400243538d3e 0x178e34885e2800b 0x1992314c6910c55 0x19e42f3462b8cf2) (w 0x175e32c85d68bcf 0x191a319c6590c65 0x19642df46378cb2 0x18b632c862c8b7f)) (q (w 0x4a2e0c6190b81 0x68c0094195832a 0x65e0cb80128347 0x4a0ccc1990025) (w 0x1c5c00941a18342 0x191e3a780128c33 0x4a32cc6f90025 0x1aec00946638eaa))) (q (q (w 0x2e00581b08027 0x6c2007c00f0361 0xd3c26b40118022 0x139c0cd41b189be) (w 0x135e212857c8337 0x18b2273c4b51241 0x66222ac45d08aa 0xd0a22ec00f0016)) (q (w 0xe1441f457d862a 0x19e616c83468ccb 0x89a348c0570429 0x186a34ec00d018a) (w 0x203c2ab469f8b9e 0x1ace11a84da8d5f 0x1fbc2ab46bb8b5e 0x1c5e19185c28df3))))) (q (q (q (q (w 0x1d3e3f7886f0689 0x1d5618b85c90689 0x19a2447c69f068d 0x61426848ab8b82) (w 0xd12490c3fd115f 0x9341a249418c36 0x4400587349287 0xb5c4464945801e)) (q (w 0x1c4070831d0642 0x54c1a28347002e 0x173c2e5861b02aa 0x20fa4a3c7ef0d62) (w 0x1494357494983f2 0x252e3f786a68d5f 0x1bec18b812f0eb9 0x1c624a6c8fd0686))) (q (q (w 0xb644a6894f82ce 0x2546203849a929b 0x36c479843b0232 0x172c32789538e32) (w 0x125a4aac15b0d62 0x178447949578786 0x1ac42e5815292b3 0x24b6311892c92b7)) (q (w 0xd1a4aec69f0685 0xb6406d843b0bbe 0x1fbc36d871908be 0x177e0ad81850306) (w 0x1c624afc4250b5d 0x35c226496182a6 0x259616c88f492c7 0x163a4b3c62d0cdd)))) (q (q (q (w 0x188c34983430d02 0x6c2429c65110a6 0x4644a348ab9156 0x1ccc3af87670936) (w 0xc944a549698d7a 0x1c4455494b82b6 0x5542b080e701c2 0x156c08c858302a6)) (q (w 0x176c343887f093a 0x186c30f85090756 0x8d4291834509b6 0x1dc42d785ad061e) (w 0x25a420384251296 0x1af420187190df6 0x1b6c0c381830fde 0xd84399875f08be))) (q (q (w 0x156e1f1815b0ed2 0x1cd2455c69f1299 0x25362258913017a 0x103c24b849b00b2) (w 0x25ae3b4836112d3 0x10ec32888531259 0x256408c849b080e 0x1c6436d80db05b2)) (q (w 0xd8420188ff030e 0x1d8c2ad815b0ed2 0x194626784cb12d6 0x60c38c89470df5) (w 0x56c399875f0ece 0x255436d48538d7a 0xfec24d811910a6 0x8d429f84da90a7)))))) (q (q (q (q (q (w 0x252c3b885af0b5a 0x101c2ef86fb07f6 0x1944429842510a6 0x132c4b587630ab6) (w 0x1dbc3b48361099e 0xc3c4a7895c8ab7 0xb6445587710b5e 0x59447945df8936)) (q (w 0x10a42ef86da8ca3 0xd842ad84230906 0x219a2adc76f0ed2 0x214e265849707be) (w 0x1822455c523126d 0x1822429c853081e 0xd842ad885308de 0x14b441f455b8ed2))) (q (q (w 0x203c2a946098a5e 0x214e2928552901f 0xd842ad8481099d 0x100c265492d8ed2) (w 0x249424b49478902 0x16b24a5c54307be 0x253e2ba86bb8d76 0x23cc4aac1190935)) (q (w 0x1b6c38c89251026 0x56c32f853d0bd2 0x12044b48763125a 0x197e3b483610ab6) (w 0xe6c492c1190939 0x154c47e88aa92b3 0x56c4a381850df6 0x166c16184cb07c6)))) (q (q (q (w 0x156c240859709ee 0x186c33d876906c2 0x197c47d84250b9e 0x197e3b48361125a) (w 0xd84240894b0995 0x156c3b4865f1157 0x23f61cd84968cbf 0x24b616185690b35)) (q (w 0x23aa4a3c3170d4d 0x1da41b0848112d2 0x156c32f87691156 0x15a42b589368cbf) (w 0x1fbc33c86da9157 0xa5233cc15b0306 0x61433c48eb853e 0x24de13483088cf3))) (q (q (w 0x16c2227c029089d 0x25124a5c5ad11d6 0x6c1b449458ed2 0xfa449984c492d7) (w 0x2396472894a9267 0xf5c1ea863112d5 0x25b623384bb06a6 0x13ec2ac81d90b19)) (q (w 0x25c629285a492df 0x25ae1eb896b07a9 0xf524b9c0f70899 0x17024bac3bd076e) (w 0xf641ea8049002e 0x10e421e840b12ef 0x195432b862906ca 0x52438c4979895a))))) (q (q (q (q (w 0x25ee1e283b08293 0x14bc2ab821f0b4d 0x6c42b18289033e 0x162c27c862d0cce) (w 0x1a2c2b588f512de 0x242442c86ad0ffa 0x14244bec5b710fe 0x25fe399875f0ece)) (q (w 0x14942ab833f11e9 0x21fc4bf876d1303 0x131c25284a10b6e 0x260e1f486b10cba) (w 0xf044c2c33f0aad 0x1d9c0bb8979130f 0x26261f487330ebe 0x1d7c3b3817712f1))) (q (q (w 0x157421d49798e66 0xedc1eb85130292 0x262440289790782 0x242433986ad0c9a) (w 0x131c2db887f0c82 0x5261f486b10cba 0x144e31486550959 0x1dac29e81490ed9)) (q (w 0x1dbc3b188811306 0xa9415e875a8293 0xb0c06b856504d2 0x195621d88050abb) (w 0x1a2c0a4841b0842 0x1d8c44086ad0c9a 0x2d420641498ede 0x253205ac5630ac2)))) (q (q (q (w 0x126c1d783a508fa 0x1cd2440c769092e 0x125c24e8415025a 0xf5402483a0929b) (w 0xf1c04f497987b2 0x131c4c0897c9307 0x1d9c25284a107d2 0x19743b787330ebe)) (q (w 0x25f62db887f0d62 0x13e40bb89870a25 0x1d7c3b388050b16 0x16dc43f86ad0ffa) (w 0x2606358865d098e 0x9640cf863312d5 0x13e40bb8513076e 0x148c2a9855709f6))) (q (q (w 0x1d9c4c0856f1156 0x21fc32087330ebe 0x19741f484c70b6e 0x148c4c248ab8d62) (w 0x22ac20c88911296 0x10bc3b783e9098e 0x197435687fd0292 0x1dc42db887f0d62)) (q (w 0xdbc40e48ab92fa 0xe941d783610e6a 0x41b4497d8ed2 0x18c431c83a112f2) (w 0x119c1a9862912da 0x2532000c4bb08c2 0x25d437d8363103a 0x25f400083b3094e)))))))) (q (q (q (q (q (q (q (w 0x1da42848881082a 0x1b6c217875f0ece 0x11443b5896908d6 0xe8606b89608003) (w 0x9dc2b38511121d 0x1c643ae895b12ee 0xd8c1bb87350266 0x105408c83a1089a)) (q (w 0xe6c24b849d080e 0x1d7c3b3862f12da 0x119c228842f0e66 0x204c25d84bd08c2) (w 0x1904356868b0bd2 0x80a1d0c76b0d62 0x15942f9819f04de 0x18c431980470432))) (q (q (w 0x145c203858309f6 0x154c2ab83d712d6 0xecc1e083b711f6 0x1d9c000876d0742) (w 0x119c21783d10e66 0x19cc356868b0976 0x21fc35886411212 0x5243b788ab0b6e)) (q (w 0x5262ae843a8003 0x11221d0c5c30ce1 0x1974499455d86de 0x25c2000c0010d62) (w 0x23f43f845838ad6 0x12722f9c44906c6 0x44a314c133075e 0x4bc18446318172)))) (q (q (q (w 0x19c61bb844c8c67 0xc3418582930505 0x1f425386269103 0xd82455c4bd02aa) (w 0x4ac18548fd86e2 0x105a4b0c20f1267 0x24bc4b5c49d018a 0x1be24b6c35b074a)) (q (w 0x132c4bf83ff0a5a 0x177c36d89011252 0x156c2db887f0ed2 0x10243b780010eca) (w 0x19342b588050292 0x1dbc3b186ad0d16 0x14b418c85a68293 0x199c33484550b86))) (q (q (w 0x15842b281b104de 0x24a41ea896f0862 0x1d9c228845f0db6 0xc662b587330ebe) (w 0x2164320887f0292 0x1ac42db868b0ffa 0x125c1cd86ad1212 0x1d94284876f0ec6)) (q (w 0x259436d41498002 0x21fc18c86548863 0x1a2c3fe88590c82 0x242435885b70c9a) (w 0x31424e839b0d5a 0xa140a48407082e 0x1d944b6855b06ae 0x1dc42b587630002))))) (q (q (q (q (w 0x169a0a4c5090ede 0x1dbc2b58525062e 0x5243b6890910b2 0x21ba0a4c75d0ee2) (w 0x134426584930306 0xa141e188bc850b 0x25b43b685250b4e 0xd6c3b787710ad6)) (q (w 0x52400087650cbe 0x1a72142c90910b2 0x23ec20b8319818e 0xd5c1aa876b0a7a) (w 0x5260a483d1050a 0xa1637d886f1261 0x1af437d81750e9d 0x156c14289268ab7))) (q (q (w 0x156e12c819e850b 0x10c2142c6790509 0x133a218c45108f2 0x17a43118431050a) (w 0x1dc400087650292 0x101c2b241498ede 0x10c61cd849c850b 0x197c1e4835b1295)) (q (w 0x1d940a488e109a2 0x15bc2ad45df8002 0x224440283470c5a 0x164416c84fb09f2) (w 0x56c399875f0ece 0x188c35687fd0b9e 0x105c23c86db0bd2 0x127426580c508a2)))) (q (q (q (w 0x148c1e283c9092e 0x43b281491296 0xecc1ad85df0ede 0x156e00087650cbe) (w 0xffc2db887f0df1 0x252c29184cb07c6 0xd5c00087650292 0xec424e45918ab6)) (q (w 0x105c00680c50cab 0x1a041a1467991f6 0x188c16c8681900a 0x56c0a4876f0bd2) (w 0x164422884890db6 0x156c2ef80010eca 0x45c05b80d48003 0xb0c1a140b7822a))) (q (q (w 0x178c2fa82048293 0x164640384c48ab7 0x15922efc3710899 0x259c27e45f584ee) (w 0x76c1c484a1094a 0x154c2ab84c5098e 0x16dc358887f0cba 0xafc14881e483b7)) (q (w 0xfa426242918582 0x11ec23883608d3b 0x15e02b82108df3 0xd82108c0fb0ce1) (w 0x1daa242c48d090a 0x47c17c474f8a7a 0x20164b584968edf 0xfa4358865d1005)))))) (q (q (q (q (q (w 0x5bc0ed480788a2 0x76e2c0875f0ece 0xafa437c3170685 0x3dc2cf844d09e2) (w 0x1054094849a9123 0x25341d38735117b 0xfa429281da8e6b 0xd120edc0010ee2)) (q (w 0x76c3b64771862e 0x76e3a787190eca 0x1fc43ae84351205 0x20144a2839b065e) (w 0x16c428985750aee 0x154c29185270b5a 0x1d7c3b384f70a02 0x115c20f83e90b42))) (q (q (w 0x238c1a149278ec6 0x15d44a286790a6e 0x165c161829d05d2 0x1c641e889270b3e) (w 0x116c36d80010eda 0x19ec30d87650ec6 0x131435886410b96 0x196c0ed83e9098e)) (q (w 0x249e3b2874f0b9e 0xcbc37d876f0eb9 0x15844a2850d0666 0x16c42b48577061e) (w 0x14042a985230b5a 0xad40e6475d89ee 0x113427a802b03c6 0x4641c488aa839b)))) (q (q (q (w 0x12742a986fb04ea 0xe6c28587350eb6 0x111c3f883610582 0xd8c1bb836f09e6) (w 0x15842b28269039a 0x1d742cf85970ad2 0x18fc2f98083080e 0x131420f892712d2)) (q (w 0x1d7c3b38769098e 0x173c33d865b0e66 0x1a2c35886410b96 0xfa4484883d0d5a) (w 0x1d3c3b6819b03b6 0x5bc00087650e32 0x76e3b587650e32 0xad62bb82df0b31))) (q (q (w 0x1c643b2880703b5 0x142e0e6859e83b7 0xcbc2d845f386de 0xcac2d7463f8a6a) (w 0xc0429047338aee 0xe941c685330b62 0xc2c06182828e6b 0x233c39a475b860e)) (q (w 0xd5c1ca88d28ebb 0x1d9e1cd88048ecb 0x1af4402893f0e31 0x56c1ad83fd0786) (w 0x76c26583e3099e 0x1ab434585608d7b 0x167c0e6876a8e33 0xd5c1ca838b0cf2))))) (q (q (q (q (w 0x1d3c0cd86bd0cbe 0x76c00083d10996 0x13440ad89528cbf 0x120422888050fe6) (w 0x193c2e5848b0db6 0x11dc3b187690d62 0x60ed80010cbe 0x16c20edc2810581)) (q (w 0x167a29ac5350666 0x1af6280865f85c6 0x24723a7c03f0229 0x1d542ac47698786) (w 0x14140d3857a8eab 0x1dbe34586ac8edb 0x125a0a4c1490579 0x19c04e4807878a))) (q (q (w 0x2036211880c9157 0x99a467c3a31009 0x1d82493c3570aea 0xd82000c0010a86) (w 0xd6c4674761929e 0x6000876a919f 0x1dae2b482c30b39 0x24a61b085331295)) (q (w 0x3222d9c4d70b65 0x96c2e140cd819a 0x3a40ab493184b2 0x2516349858a927f) (w 0x1aca4a6c5690ac9 0x1ace2d785ad0792 0x136a4a9c2d30b85 0x173417c496586b6)))) (q (q (q (w 0x25a6063841692cf 0x15ea4b5c3f3090d 0x141a4b7c5990852 0x11324b8c39703d6) (w 0x82c185497d86ea 0x260623c844c92ff 0x18224c2c2d90f09 0x231a4c3c4f909f6)) (q (w 0x15ac3c249898b92 0x48409185c09317 0xb4c18f8342931b 0x93c12885bc931f) (w 0xc4416883429323 0x93c128819e9327 0xc2c149830c849f 0x173c18a8940932b))) (q (q (w 0x440078738932f 0x4bc18547398efe 0x1ce600587389333 0x125a4cdc2930b5d) (w 0xf5a4cec49d018a 0x1dfc39c499f90ca 0x26861fd84d08e73 0xc1a4d1c9211201)) (q (w 0x1aa061c30b0186 0x1ae09d813d0466 0xf824d2c5430e55 0x21d24d3c375011e) (w 0x99a43ac8a70a86 0x90a3b6c8d30eda 0x7f440a48a78c02 0xa4c19b4815918e))))))) (q (q (q (q (q (q (w 0xc324d4c22d066f 0xb2447749ab856e 0x26b620a88c491df 0x22024d7c21b1119) (w 0x26243b849b18416 0x72415f498984ba 0x26ce13982a88393 0xbe24dac1fd0481)) (q (w 0x108c22649b78c26 0xbd24dcc375119a 0xaf2309c2430c26 0x73c0d381e303ca) (w 0x180412041e38522 0x26f62a187d49377 0x1132341c2550d05 0xaa24dfc397071e))) (q (q (w 0x15924e0c61b0c0a 0x171c34582ab125a 0x78c0138290925b 0x27161f185569387) (w 0x9024afc95f0935 0x10a42cc49c78366 0x272e42484d29393 0x7924e6c5370b61)) (q (w 0x17c44649cf8526 0x21435c405d80ba 0x1d4361405f80f2 0x202fc05f0e42) (w 0xfac2ac49d190ce 0x2756042887893a7 0x267e1f4899f098d 0x1e24390811f0e05)))) (q (q (q (w 0x27661f483d693af 0x17a24edc2550aa9 0x277618b88b7916e 0x80e10185bf0bed) (w 0x65a182c2830609 0x3c30c49df8416 0x1ca400887290016 0x71c07982c093c3)) (q (w 0x127e063849e93c7 0x136a4f2c32f0eb5 0x14f40cd49e78456 0xcc02e49e989ea) (w 0x17606381e48067 0xb024f5c1c70521 0xf1423a49ed838e 0x2941e5806c93df))) (q (q (w 0xcac18349f1813a 0x27d6060849a93e7 0x92a4fbc5250e59 0x9840df89f9811a) (w 0x27064e08340837f 0xffe1fe83ff06c1 0x16642cd839703cd 0xd5c0f3859e93f7)) (q (w 0x27f64fd857b0852 0x76414683bd0cc9 0x169c2d28553043e 0x4b424e45a58aaa) (w 0x4424ffc3af0ccb 0xcc44cc4a018082 0x280e097849a9333 0x141a407c525101d))))) (q (q (q (q (w 0x7b62ca81ed072e 0x1412283c59f0e5d 0x117c36f45958a86 0x117c3734a058f2e) (w 0x116c3e74a0788b2 0x1b92503ca070de2 0x172235c7b908d6 0xd6c201405d852e)) (q (w 0x234e46984cb06ae 0x11ae503846b0f85 0x2462503c2970575 0x792504c449071e) (w 0x282e15f82bb017e 0x16d2506c3e30995 0x6ea507c35b09b6 0x19b42f783530006))) (q (q (w 0x13840eb84fd0cd6 0x1ae40bf87248007 0x22d42ab41d79046 0x1dda336c67b0cd7) (w 0x11d4269482387d2 0x284e04287769423 0x11720f3c4e903cd 0x3ec4f6445d8022)) (q (w 0x24f625b893c93db 0x249a49fc4b5127d 0x63c101492786be 0x27ee43d89fa8407) (w 0x261a304c4e30c11 0x24080498789c2 0x12bc4ec40ff81fe 0x1a76257869c8203)))) (q (q (q (w 0x26c24cfc4af133d 0x174404349b1801a 0x942274087800a 0x1c0048134889f) (w 0x79400481ce826b 0x276614982bc8ba3 0xafc15d80bf139d 0x28561f487ca939f)) (q (w 0x282a4d6c0f91359 0xe8427e4a178386 0x1b1c1f587aa8743 0x3c00886629433) (w 0xc2250dc7dd0016 0x3dc15e4a1d817a 0x2886099830c943f 0x288e3ee856b0fc1))) (q (q (w 0x44331856b1075 0x198e511800b001e 0x65241dc27b08b9 0x10942bd4a238022) (w 0x185e2f38616944b 0xe8c513c4870995 0x4c424f83089453 0x47408d85c0893f)) (q (w 0x28ae097849c823b 0xc3441d832d0615 0x70441d82bc945b 0x24c43174a2f8056) (w 0x28ce26b85ae9463 0x16bc2d889650529 0xa762d7829d12cb 0x28d60138025057d)))))) (q (q (q (q (q (w 0x28de1ca83930b3d 0x16c251cc27b0af5 0x1ae2118c9650462 0x9ec4b24a3b84ae) (w 0x1a5e3518696947b 0xc22351c0fb057d 0x12dc36a4a3f8656 0x23e42d74a418dc6)) (q (w 0x44005819691f3 0x3c00587409487 0xaea522c7af0022 0x364372427d84fa) (w 0x2c3a44a4781d2 0x26ca524c00f0022 0x36c3bc481b9036 0x1b1a525ca470dba))) (q (q (w 0x4a526c16502d2 0x1f245244a4f801e 0x4400586469493 0x145a528c7d5001e) (w 0x26ec2f44a538736 0xab607482ac9377 0x9141208047135d 0x295e12a834494ab)) (q (w 0x296616481670685 0x296e07880f5032d 0x1f1252ec0850f55 0x122c2674a5f8b5e) (w 0x212c08f890c94c3 0x13a42cb4a638e46 0x20ac3f54a6589da 0x29a60f4826294cf)))) (q (q (q (w 0x29ae37681670e55 0x15a447c2cb111d 0x15e29087350a82 0x18b2290c0750e45) (w 0x12f42d447358942 0xc7c38b45a98ad6 0x1294250862e863f 0x241e23389068e2f)) (q (w 0xafa39ac4a50e69 0x29be0e58a6d81e6 0x6ea538c0d1082d 0x29ce12082430032) (w 0x1c8a53ac01d0371 0x6f43254a77810a 0x29ce2f78a7294f3 0x18045394a7b8b7a))) (q (q (w 0x7f418985e90b7a 0x206416b82d3068a 0x16f42f781b894e7 0x29fe13e8a0a94fb) (w 0xda2540c6750a29 0x16e21b4c5c10c6a 0x122c2cd46358246 0x149454085b69507)) (q (w 0x259e4b385e89503 0x2572542c183105d 0xbda258c4b102de 0x134a0a6c89d029a) (w 0x974362495d87f6 0x25764d1895c950f 0x268e4908901099d 0xd0a544c6c50e0a))))) (q (q (q (q (w 0x2434488861b028a 0x18440a64a8b8b9e 0x29820a6c2730c0a 0x29641a186e502b6) (w 0x58454487b8951b 0x1ef40ad816f02d6 0x274a544c1670dca 0x3942dc49d384ba)) (q (w 0x2a461f98900951f 0x187e30f887f0cd5 0x2402335c3ed1461 0x21242654a318792) (w 0x107620e85729527 0x1efa2b9c5ef0b79 0x61c5434a958a8a 0x298c1a288751082))) (q (q (w 0x186c41e87bd1212 0x1c8c08f82f70c22 0x1c1418a877904e6 0x1de4139878a950f) (w 0xa162b48284952f 0xffa54cc42b0285 0x2a6e26784d10906 0x251a54ec2731219)) (q (w 0x1c8c5448a9f84aa 0x2a543c587630f8a 0x14fc44d87c09543 0xc5c3b8861b0c22) (w 0x2a8442582551512 0x1d8c3bc878b0e46 0xaa244dc7c5152a 0x18d2166c2cd036a)))) (q (q (q (w 0x14942aa46358242 0x2a8e31a85bc9543 0x22da547c0df151d 0x95c46348b783fa) (w 0x2a9e12a8244954b 0x21d43bc881b0f15 0x2aa611d83409037 0x17a441e862305ea)) (q (w 0x1e2c40d82731212 0x21d454a87630ef2 0x2aae0b787229037 0x159a40dc8551035) (w 0x6c420ec563083a 0x16f42e185eb0d1e 0x2abe16382c5155b 0x7d45578aa90551))) (q (q (w 0x1a24311860d05ea 0x22dc48485e9107a 0x1e2c3a187bb04e6 0x168454a87630ef2) (w 0x206c2c088751136 0x15b4057840c9037 0x242434485630ace 0x5f434146378c6e)) (q (w 0x243c31a80ab01da 0x17ac31b81b103fa 0x6dc0cf85bd0bae 0x188c30689b3059a) (w 0x1e7413985e91222 0x1d8c3bc87430f76 0xc4c3dc8875152a 0x1f0c3c5881b0622))))))))) (q (q (q (q (q (q (q (q (w 0x17f4414463790aa 0x15942b48a5e8bfb 0xce44da8aae94bf 0x26d613983130552) (w 0x2aa602688b50a2d 0x2aa42df80b314bd 0x10740d881fd121e 0x16f42e185eb0d1e)) (q (w 0x26d40db81b5033e 0x19cc34486010c1a 0x1e7413989090bd2 0x21d42d087430f76) (w 0x16041888313061e 0x1de43c5881b0c6e 0x107644d8a950ec6 0x67c0d8856f0ac5))) (q (q (w 0x1ec2df456f8cce 0xe1c27e46378102 0x87c11185570aaa 0x1a3e12a89c089fb) (w 0x7ec0fa85bf0add 0xaac17b82f50156 0x186c30286110d0e 0x1eec3ce82550682)) (q (w 0x1a3c0da81b70e86 0x206e12a83408d1f 0x7f417a86110c36 0x1f0c42a8a970d1e) (w 0x1e2c3bc8a950ec6 0x41c05580ec8d1f 0x90c17d858f029e 0x17343498607068e)))) (q (q (q (w 0x1a1c3b786230c02 0x17ac0d885630d1a 0x6d40cf85bd0bae 0x1d0c3dd85fd036e) (w 0x245c1a340ed8ad2 0x181443f861b0aae 0x2a3c39141078c16 0x41c16682ab0b7a)) (q (w 0x16bc29180ed03f6 0x1eec3ce82550b62 0x292c39140ed8e86 0x136a166c183029f) (w 0x2404249842b046e 0x134447084cf0792 0x148c08382ab059a 0x1de428487bd0b62))) (q (q (w 0x1c1454b80ed04aa 0xc3c18983150622 0x1de43c588550d1e 0x107444d8a950ec6) (w 0x17840ac40ed8f86 0x16f2083c7231096 0x28c44724237951e 0x8da166c4d1099e)) (q (w 0x243c08381fb03ea 0x212c3a187bb0f3a 0x41e3d48723010a 0x2a2c0a6861b1519) (w 0x60c267414d84e6 0x23ba11bc48b03f7 0x1b94525816704aa 0x53418a8705046e))))) (q (q (q (q (w 0x5363bc82730e46 0x46408f8a850e09 0x60c54342fb8f7a 0x1ef408388411512) (w 0x1c8c17d877904e6 0xb1c16282c90dca 0x1d8c3bc878b029a 0x3b6076841d152a)) (q (w 0x192a083c7f31009 0x11b20a6c2df05c6 0x12c217dc3530ca6 0x2a7c3b1441d8586) (w 0x21d4215c78b152a 0xa5c4fe45d78f8a 0x2aac2eb45e193f6 0x29e450545d78f72))) (q (q (w 0x18162e788268bfb 0x2062303c0ef1069 0x60409f460b8d3e 0x1a3e12a86a68d1b) (w 0x9542e7861b14e5 0xc3c2e7866c8edf 0x1ea412a83e90d4e 0x19b62a0853f0ec6)) (q (w 0x1dba3bcca950ec5 0x3b415087430f76 0x1dbe3bc878b0f86 0x1de63c58a77103d) (w 0x1ee4336876f0f81 0x6f4505476f90ea 0x2a54347876290ab 0x282a44dc30f10ea)))) (q (q (q (w 0x16bc2bb85ff138e 0x187c40c82c304aa 0x150c3d4825507d2 0x1d8c0fe889b0f7e) (w 0x19b43e0876f152a 0x1ee443a80ed0f16 0x175e3dc8aab0bae 0x100a2ffc9010995)) (q (w 0x134447089a30a66 0x1b940c185b11082 0xc3c18a82d90e0a 0x1a7c3de8345068e) (w 0x18dc127461f84aa 0x148c5298804849f 0x19b62d785b10aea 0x536076814d0bf9))) (q (q (w 0x166a2fec42511f5 0x35c0a4469f9166 0x5264ad861b04d2 0x212c372c5430f7d) (w 0x10ae3e2842b0edf 0xafa3dcc487099d 0xff43dc489b81ae 0xc3c45a48ef89a2)) (q (w 0x17a43008778922f 0x1d8c30f87c28ef3 0x1de43d4461f952a 0x1d8c30f87c10dca) (w 0x10ac2eb878b152a 0x1b960c38a9a8c3f 0x187c54a82550ec5 0x19e429b814c8c3f)))))) (q (q (q (q (q (w 0x16bc2d885750aee 0x151c2a086a7061e 0x20120a6c42b0c3e 0x16bc2d885750a36) (w 0x187c353830f0ef3 0x19cc33647c38856 0x207c2fc85fb061e 0x7f42a187a914ee)) (q (w 0x1d8c3e187c10f7e 0x187c215878b029a 0x173c0a48a62829b 0x1c8c08f831501da) (w 0x151c0c287050f16 0x954362876311de 0x1ef430f814d04ba 0x207a076c76f0bae))) (q (q (w 0x1c8a0a4c1fd136e 0x3b6076814d9512 0x24ca215c2cb0df9 0x4bc51645d78416) (w 0x142ec81248bf3 0x4964a180a0800b 0x16f2193c617064d 0x20c00245d9858a)) (q (w 0x1dc43c400580fa 0x187e22c86ce8c2f 0x19b61f883e90d85 0x1c6a30fc0750c3d) (w 0x261436e476f9426 0x37436a47c3913e 0x55a06ec42f1496 0x23be06d889f810a)))) (q (q (q (w 0x166a499c00f1485 0xd82173c57705ce 0xba408949438a06 0xfa44044985807e) (w 0x1b3c16586be936b 0x16c28f897a936f 0x246e12a891a8a3f 0xa0a4bdc1950575)) (q (w 0x10b405c49c18356 0x129c251862e8173 0x27544eb895a894f 0x1394270858a9427) (w 0x129c4a98342945b 0x6cc16182be9463 0x4fa521c245068e 0x20ec51f4a5380ce))) (q (q (w 0xc7c38b4a5f801e 0x2c0088a4e94c7 0x29ce2ba859a949f 0x4ea529c33314a5) (w 0x33c0874a7781a2 0x4b40948740821f 0x25ee0cc897a94f3 0x1d3a450c8a10fd1)) (q (w 0x954447474f85c2 0x26442f781ba950b 0x28e651c859a8bdf 0x1ada543c1770ff1) (w 0x1eca0bfc17702fe 0x10ac3884a898a4a 0x185630a87768857 0x1ce639c82cb1435))))) (q (q (q (q (w 0x4ea4cbc177132d 0x189a19ac3350466 0x8944994a8b8812 0x1cbc08f8882951b) (w 0x220e3cb87ed0e22 0x18c607b8631143d 0x2a5e3c480850e39 0x2a6e38e88150e61)) (q (w 0x1c1a554c2570d85 0x5f436a415f82be 0x58c369417d82de 0x5cc37a4aab82d2) (w 0x293a555caab0daa 0x116c3e24a4f8d92 0x5ec36a4aaf8de6 0x5a435a417b82da))) (q (q (w 0x1bb20bdc17b0d72 0x2a243db4ab188b6 0xc244af89689513 0x5024afc12f1406) (w 0x220c3f4406380c6 0x220e042899e8283 0x11324b4c1a7142d 0x2c511437386e6)) (q (w 0x14dc2fe499f801e 0x17f62d785b1052a 0xde6016844506f1 0x111643d89fd1415) (w 0x174648f85d11415 0x1a92448c47f1121 0x12a42c14a178a4a 0x2ace1d6897a9447)))) (q (q (q (w 0x1c120f2c41503c9 0x2a9255ac6d308b6 0xa8406e4aa590fe 0x2fe05f8a1c81bb) (w 0x1d92257c4af120d 0xa644ec476586b2 0xe8627083a08533 0x268a483c18112b9)) (q (w 0x12cc477495d8302 0x224617288908967 0x9c20cec19d09f9 0x12dc4ea42718322) (w 0x23be198895e89fb 0x17824afc87b13f9 0xe4c3b245e190f6 0x15e29980568727))) (q (q (w 0x126c20b835b0ca9 0x1d960d982b88cab 0x8524d1cab30939 0x14943e64225844a) (w 0x1b3c22f86b493ab 0x27f606d890293b3 0x1f9a0a4c31b0291 0x2a642674a1d91ea)) (q (w 0x1cc40ae87129533 0x41e08384d09567 0x1e3255bc2810331 0x1c923c5c78b08b2) (w 0x57e0bf86c702be 0x1bb438689fd0e55 0x1f120bfc7bf0f26 0x1c1a363c7d108b2))))))) (q (q (q (q (q (q (w 0xd8c4b1415d82ba 0x178c31c839e92c7 0x18e60d388548bc7 0x2a6a2d2c6090b49) (w 0x28ec35c872107d6 0xbda42ac05f0e5a 0xc6e18d89fd823e 0xd8254dc601103d)) (q (w 0x2084396455d8aba 0x286c22c8a489043 0x1e2c3cb4a1b8c96 0x292640588088f17) (w 0x217a50ec7f71439 0xc3c3474ab981f2 0x2af612a82409577 0x1bb255fc6231031))) (q (q (w 0x12e450e8ac185b2 0xa0407c88da943b 0x21f446c81da91b7 0x1cf4030868c83b7) (w 0x20fa346c90b0e1a 0x1a343f3473d8f4e 0xbac3478a49061e 0x3bc0ed468d8002)) (q (w 0x1e9e0b7872a83b7 0x28740ed86470d1a 0x20fe2a387b08d1b 0x1e9c34688d9936a) (w 0x1d443d186088d1b 0x14fc4b087028c13 0x18265438a170c12 0x88c30487570e79)))) (q (q (q (w 0x161c16b855509c6 0x12ec1f483ed0b12 0x209c40c830f051a 0x119c23082550d1e) (w 0x173c33d861b0002 0x20d407b88608977 0x76e22c81db0976 0x1d343d0831f0c5d)) (q (w 0x1f9c27d852d0d2e 0x9542ac855709c2 0x11840ed84bd097e 0x173c33d800108ce) (w 0x160a0edc68d143a 0xd1c3f189310e2e 0x137c1348a1f0586 0x15842b28193069e))) (q (q (w 0x1efc07b844b080e 0x1164228898f0ad6 0x173c350861b08ce 0x1f9c1a7c9090d12) (w 0x285c3f144bb8a82 0x12f40b787310ad6 0x1a340ed84bb0a82 0x2a7c3f341db943a)) (q (w 0x76c00087930f4e 0x15ac2a785a68977 0x1a843f38317128e 0x1e4c3d385cf1012) (w 0x15041a744bd83b6 0xb040638290869f 0xd3c18b85a8897f 0x173c35087e70f26))))) (q (q (q (q (w 0x12ec0ed84bd143a 0xc2c1978a5e83b7 0xd3c1048a5e869f 0x25841048964869f) (w 0xc24140827b0332 0x55a0ccc3310616 0xfa404288270bb6 0xb6430544bb84aa)) (q (w 0xd8225ec0010dda 0x12f21b5c36b1086 0x82451e44bd82fa 0x76c1858309041e) (w 0x65a2b0c0011576 0x161e18583090502 0xfa418c83ab0f61 0x126c24e84c70c8e))) (q (q (w 0xc3c1a286210cba 0x412a85610b0e 0x191a2d4c1330757 0xeac2d486098262) (w 0x16a607b86068757 0x186c15c8801138d 0x7cc499834505c2 0x28fc3de830f065e)) (q (w 0xa0446d8587061a 0x76c2b085a910c2 0x116425e800104aa 0x4c443045618756) (w 0x11642b081330b52 0x1bd21d5c4bd0756 0x5bc0bb81db0332 0x4ac37a41998756)))) (q (q (q (w 0x1bd40938618897b 0x5dc0b78199097a 0x21b434741998756 0x17b425d87b08757) (w 0x12ee06b80010e56 0x12741d689b50f61 0x158612a8604897b 0xe6c1d688830f61)) (q (w 0xfa42b045a9893a 0x1134207836b0f62 0x114422c80ed0896 0x12ec3ea872b0b52) (w 0x12ee3d381990002 0x4f416c81810dd9 0xc3c436880b1032 0x173c34788090c36))) (q (q (w 0x217a05dc49b0176 0x11643fb80ed01de 0x12e405d80ef88a2 0x425d81990c8e) (w 0x4b41d540bb8f4e 0x12ee00081990176 0x114422c844b01d9 0x191c09483aa8ac3)) (q (w 0x12ec00081990176 0x5dc09686f48333 0xeae05d819902de 0xeac30c81290de9) (w 0x2ec0cc816f02ee 0x22443c86b88177 0x35c15b824b00de 0xfbc49884a68113)))))) (q (q (q (q (q (w 0xafc0de8a508333 0x186c04483430586 0x1a9c2e7824d04ba 0xc3c195832f0416) (w 0x226105830b061a 0xdac3d884310fe1 0x1584226840f06c6 0x3b43ea87f701ee)) (q (w 0x190425e845108b2 0x76c04484b90d62 0xfa441f40898176 0x129c4a984b086d7) (w 0x96c12c870d10da 0x173c2c88827025a 0x1cac3e987a10e9a 0x4cc1b5880908ce))) (q (q (w 0x28c2044c0890176 0x23dc30d825907de 0xdae2e786a71012 0x1fdc3df82e1143d) (w 0x1c340e8836b08b2 0xc3c198832f1266 0xa042c3830d147e 0x1e843e987d50c8e)) (q (w 0x23621d5c4b90e9a 0x12e41d5864701de 0x2ee04480bb03b6 0x3be05d80890c11) (w 0x21b44cb825b06d5 0x2f42b081290e1a 0x1d3405d8647018a 0x2243c987d30f42)))) (q (q (q (w 0x5bc37a408981de 0x5bc30c40bb82ee 0x3be0b78720818b 0x2220edc82d06f5) (w 0x1cba1b5c7e50f4e 0x64c2b343ab82de 0x80417c44318322 0x173c30d86808963)) (q (w 0x12f602d849c8977 0xc2a2b0c97f0b0d 0x24aa25ec587097a 0xa5c4cd4587818e) (w 0x18161d184988b53 0x1d92303c16f0e51 0x102c54546098586 0x21d423b82108c17))) (q (q (w 0x18842a1884a8c43 0x1cac25a87be8c43 0x16c2340c621096b 0x21d41b0876d1246) (w 0x1cf600482908d1b 0x1a3439e82ff0581 0x103c017837114ca 0x3ec23b844b089a)) (q (w 0xbe31088750d02 0x2622310c3a3090d 0x1da424e468d87c6 0x2994207837106c2) (w 0x3ec23b844b089a 0xbe01788750d02 0x12d2340c8e90935 0x1d96425873d8a86))))) (q (q (q (q (w 0x1da61d189c307c1 0x1ef643a87d508e9 0x243de83f30ed1 0x3ec1ba844d10ea) (w 0x1eba3b4c5470eca 0x23f23f8c729096e 0x11d4489844d081e 0x12dc3d8480b90ea)) (q (w 0x1da63b4882d8e56 0x28ca41fc9a70311 0x20fc2a489ed05fe 0x11e4268849d025e) (w 0x201c49183c9078a 0x2144405835b1296 0x1d9407d802f10ea 0x225c3f347698ed2))) (q (q (w 0xb0416182690fca 0xe8c1f088c9146a 0x1da401787bd07e6 0x1144466840710ea) (w 0x1d9407d8375089a 0x7b415f402f905a 0xddc0cd81ed89ea 0x3ec01781cb0422)) (q (w 0x14fc416402f8eca 0xbe017853d005e 0x1da630c84b70e81 0x202e39884b70f6d) (w 0x1aea05ec0bd13e9 0x4cc24e483f9166 0x21862a381e290bf 0x125c20784431525)))) (q (q (q (w 0xbc32348d990ea 0xe8c3ea88c291b7 0x3e420a88c5133a 0x12d4017887511b6) (w 0x6ac11a85fc81f3 0x23ec207894b09b6 0x4b419980628bfb 0x197c0c480d3001e)) (q (w 0x1132031c00d056a 0x2362069c91d03b6 0x127409988610faa 0xeb400684b5005e) (w 0x11dc53240f981f2 0xcce1d3849683b7 0x12d639684b70f65 0x28207cc0f91059))) (q (q (w 0xb0c55f426384c6 0x8d429d85ae90c3 0x201211ac8e50356 0x100a461c35b078a) (w 0xe9c42f43938726 0x23662a180f8918b 0x5243c448db9096 0x12dc4eb87031552)) (q (w 0x202c02f84b510aa 0x23a620a88ac8293 0x3a47ec8c50ed2 0x12fc3b482990386) (w 0x201c29b899d0886 0x3e42d685af078a 0x21d4265847511fa 0xbc46d88d90fe2)))))))) (q (q (q (q (q (q (q (w 0xa642b5880a8533 0x18743fe858f0ad2 0x290412a82d9068e 0x1344228847902b6) (w 0x21cc46d88750996 0x236407c854510ce 0x1e2425b871c8533 0xcce19988fa8c3b)) (q (w 0x236c43a891d0531 0x1b0c25b86b88533 0x23ec1d784968ffb 0x52425b8a7891b7) (w 0xe5427a414990aa 0x91420181b306de 0x1a1430e8601118a 0x17c12b8557102a))) (q (q (w 0x149420783ff0ffa 0x219c25a819b0666 0x2ae42a287690a7a 0xf8c07c88750992) (w 0xbc3f8884b0532 0x23f40a444039016 0x219c237847507fe 0x151441784cf0a7a)) (q (w 0x212c14c80f910ea 0x526201802f0fe2 0x148c458889100c5 0xf8c2ac855709ee) (w 0x103c1ff87fd04ae 0x132455c87690666 0xbc14c87f10a7a 0x52443a854510ce)))) (q (q (q (w 0xd3a031c0f91096 0x231409985fd0d7a 0x1a14300881f0c3a 0x1ff402f825700c6) (w 0x1da4199840f07fe 0x1fc414c84c91572 0x219c29e84b5005e 0x212c0a488750a8a)) (q (w 0xf24472402f81f2 0x133c031c47708ea 0xa6443a8149005e 0xbe46c87f11096) (w 0xbc38d84b70eed 0x1514341886681f3 0x15ac2c7869b0c46 0xb3c0ad84511016))) (q (q (w 0x212c43a84791482 0x1a0a0a4c0f910e6 0x229430882998c36 0xcce0ad80f903fa) (w 0x714013802304c5 0x95434a84f709ea 0x187447e812f0312 0x4642a288670666)) (q (w 0x201c1e6849d0882 0x8d44a58523078a 0x134425a819b0292 0x1fc423a846f08a2) (w 0x132c23c8a41059e 0x212c43a891d10e6 0x526416853d01f2 0x239420388971015))))) (q (q (q (q (w 0x1fcc1e482cf092e 0x11bc23a88731482 0x21d4228847708f2 0x71607c87f11096) (w 0x12d211ac95711f5 0x103c1ff87fd0d1a 0x21d43f8884b046a 0x248c2fe426382b6)) (q (w 0x16ba199c8751296 0x17ec1878689129a 0x17c12b881f0c26 0x3e413987fd03fa) (w 0x27442a2882c8807 0x133c131880b0806 0x12d407c8273038a 0x8d420783ff080e))) (q (q (w 0x1fc40a488751096 0x219c5528698838b 0x15ac16785450b1e 0x11e44398a41105a) (w 0x212c43a845108ee 0x22142d3426381f2 0x1a1c42c82430aca 0x1a1433d867d0c02)) (q (w 0x219c02f8257118e 0xf8c439856b0a8a 0x21d429283ff0ffa 0xcc37a44038fe2) (w 0x25404987270e3e 0x219c02f825702a2 0x17540c8826d04ea 0x19fc49685451026)))) (q (q (q (w 0x4bc06b8a410d0a 0x19c407a85530232 0x23f427b849d002a 0x100c1c988d30786) (w 0x98c267882d02b6 0xf8c07c85a10a4a 0xffc3fe8407096a 0x1fc44258235081e)) (q (w 0x71430e88750292 0x127446a86708067 0x133c42583c311fa 0x73451b409390ea) (w 0x24c1b0836f072a 0x1fc41ff884b0a8a 0x18c199882d10ea 0x71430e80331016))) (q (q (w 0x212c11a840f0336 0xce43a81490fe2 0xce019853d1059 0x24e39585dd0dd9) (w 0x1ef204ac0d90ffd 0x25207cc5430746 0x1cac376856b059e 0x1bc2a1802f0f02)) (q (w 0x13440ad87e50fce 0x1274220811907c2 0x11e422880f9092e 0xcc43a891d0a86) (w 0x1e041398092812b 0xbe08c815b005e 0x191a049c12f0311 0xbc3c98093134e)))))) (q (q (q (q (q (w 0xf8403780530fca 0x267424b849d0882 0x25442884d11182 0x21d423c891d0a86) (w 0x1cf443a84cb0066 0xf7c24b402f8066 0x2122049c033005e 0x150c049840f0faa)) (q (w 0xbe0198875005e 0x1d92019c3ad10bd 0x3740a7402f805e 0x25619288be8127) (w 0x294036c22f00d9 0xe2c22440dd813e 0x5261e183b081f3 0x11320a7c02f0b9d))) (q (q (w 0x1ada0a8c029004a 0x1c920c8c16b02c2 0x5ee0bd86e7149a 0x1f32077c0ef0f55) (w 0x73639681c582de 0x99a11ac1670da5 0x58411a426394ca 0x99e1b8881c846b)) (q (w 0x2ec38381610e49 0x32c07881108177 0xcce1f4872084db 0x1bd21b7c0fb0bbd) (w 0x8d611a86d502e2 0x100e03080670429 0x24f2220c9d50fa1 0x9743fd444982d6)))) (q (q (q (w 0x1ae2237c02f00ee 0x1f3a25ac6f502ea 0x5bc38d43ab8756 0x64425a44b78ef6) (w 0x12d645c87b48323 0x55a0a9c02f02a5 0xbc21c4157805e 0x131e01784c68873)) (q (w 0x552261c02f0985 0xbc0ac4155805e 0x131601784c482b3 0x10f2260c02f0981) (w 0xbc21f443d805e 0x10ee017843a887f 0xf5a264c02f104d 0xbc1ec43d7805e))) (q (q (w 0xf5601783d487b3 0x21e21edc02f07b5 0xbc3fc45cf805e 0x177601788f68bab) (w 0x240a2efc02f11e9 0xbc48845fb805e 0x17a601785e88bfb 0x2422308c02f0d59)) (q (w 0xbc3584613805e 0x16de01785b68c3b 0x25da338c02f12f1 0xbc487467d805e) (w 0x1a1e017895a8cff 0x2346c02f12e9 0xbc4a34001805e 0x1a6601788088d2b))))) (q (q (q (q (w 0x203a34dc02f13b9 0xbc38c46ad805e 0x164601785908d63 0x1a5a352c02f0d49) (w 0xbc4864697805e 0x1cf6017888e8e33 0x22da3b2c02f1501 0xbc3574769805e)) (q (w 0x1ef60178a9e8d5f 0x26ea353c02f0d4d 0xbc4b347f1805e 0x185e01786168ff3) (w 0x2a123fdc02f132d 0xbc34747fd805e 0x1ffe0178a9c8d1f 0x5fa403c02f142d))) (q (q (w 0xbc509417f805e 0x202e017890a9013 0x2221b5c02f06d5 0xbc4da4089805e) (w 0x2056017889e901f 0x10f2017c02f0975 0x24c38d44bb8c9e 0x148436240939496)) (q (w 0x1b1603b81568a43 0x15642ab82230741 0x20b64b183d8904f 0x18ba425c0610275) (w 0x2231c46308d2 0x219e52b88558a8a 0x21ce16f8a070b35 0xf6243ac0fb12f9)))) (q (q (q (w 0x26ac1254879810a 0x1412442c20b0266 0x47c0aa488f937e 0x176c32d84c69123) (w 0x227e40a83e9112f 0x106e20d80b30c4d 0x26ba313c1d50481 0x2ac025801d03aa)) (q (w 0x55c0aa82450486 0x7614688130c02 0x14c60fe87710a61 0x29ea452c1df0741) (w 0x741a246278c4e 0x290a00ec623068e 0x50a458c6230c02 0x204c2f440998132))) (q (q (w 0x23420acc159116f 0x216430948b98792 0x22fe0a788dc90b3 0xf6233fc1fd0cfd) (w 0x21961f484c710ca 0x1fd2460c32514ad 0x87c2e1425784ae 0x71c1408194843f)) (q (w 0x28820cac2bf057a 0x204c0aa47f58416 0xcbc18548d38c86 0x85402d885e91ab) (w 0x236617f849a90bf 0x165a46ec185099d 0x234c1eb45979412 0x125c24d839b0232))))))) (q (q (q (q (q (q (w 0x84e42f821291a7 0x55242fc14f1151 0x53c44448a980ea 0x23d613489349113) (w 0x156447bc14f0cf5 0x117c06d843a91fb 0x242612e85569207 0x16dc42f887f1049)) (q (w 0x23ce0b388f2904b 0x273221fc64f087d 0x95442f490b865e 0x17162e28612921b) (w 0x14660c781930a31 0x72606b81c90001 0x243e391852102a9 0xee01d80f3106d))) (q (q (w 0x131a41bc01d0bd1 0x32c09d491187d2 0x1aae0a786aa923b 0x53c32d492b8a4a) (w 0x251e187868e925b 0x15d43b0880d0b35 0xa0a406c35b06ae 0x1eec41b494d818e)) (q (w 0x1c8c0a6879d0e86 0x1ea23a1c76304aa 0x1d8c3a180850a86 0x21223a1c7bf0e46) (w 0x1d8e26585af0aea 0x1d0a3cec5770b5d 0x53c3494743952a 0xc2434883068f77)))) (q (q (q (w 0x16ae42c85aa8d23 0x22321dac3b5073d 0xbe4023801703f2 0x18742e5868702aa) (w 0x18ba17cc613107a 0x55242cc45308ae 0x12a42c8488d916e 0x254e12e86a6916f)) (q (w 0x187225dc4bb0c39 0xc5c2d549578c9e 0x1a962b586a48b57 0x167a2bec1610af9) (w 0x5842ea495b92de 0x259e165879692c7 0x21ba4b7c3171255 0x246a426c89d109a))) (q (q (w 0x2a8c0aa45c98b92 0x39416282c70626 0x173c42f86a71026 0xc442de49758bd2) (w 0x25de0a58a8f05ee 0x1a1c2fe86350bb1 0x17a42e6827112ee 0xb1c03e808304e3)) (q (w 0xd141a389750626 0x260a2ecc14f0c36 0xc6424d49758786 0x172452b43198262) (w 0x25de0c08a008b93 0x2712200c8ff0801 0x49c09c497984ba 0x120c244892892fb))))) (q (q (q (q (w 0x26604d80988907 0x127204dc08507b5 0x28e21edc05300aa 0x256c2828357072e) (w 0xfa4357448984f6 0x25fe343872a9253 0x5f437381670e49 0x105c211859a82fb)) (q (w 0x116c4054983944a 0x1b5439187310dea 0x280c0be80d70d0e 0x9ec4c1849b0232) (w 0x2adc07980fb0502 0x4644bf49898566 0x263e4aa868692ff 0x8e42a4880d082e))) (q (q (w 0x146c2d6499790f6 0x146e24d849d1166 0x146e28d82ff0ef1 0xbfc3b088c30b61) (w 0x13d42a184ff0caa 0x265c39547798336 0x5f44c4851b0ef2 0xadc06b828110f6)) (q (w 0xb407d80f30566 0x254421d451b956e 0x231a3bcc6110c9a 0x150c3e548c784aa) (w 0x35c0b384fd0f56 0x146c07986e70e4a 0x25fc32a451b956e 0xa040be85470a8a)))) (q (q (q (w 0x150407d80f301ae 0x146e55b851b0002 0x1ee649081850f71 0x254639889f70aa9) (w 0x8d40a7867b0d0e 0x99418581190f72 0x1224546822d0a8a 0x35c12681eb0016)) (q (w 0x13dc55b887b01e6 0x9ec159851b12b6 0x122612a800084cb 0x154c1f18915131d) (w 0x25564aa88f29313 0x262429287c10dde 0x262647b85e91026 0x8a605082290429))) (q (q (w 0xc3c36883e30616 0x95434780750ab2 0x15143f3498f8002 0x1a1c2e78119131e) (w 0x23dc4c486f302ce 0x840798a3501ae 0xa0455b80fb1306 0xacc28d895b09ee)) (q (w 0x1caa132c26504f6 0x9544c1c0010a8a 0x16dc4fb887f0aaa 0x256c27b82650e62) (w 0x249a132c27b0566 0xf82424c84912d6 0x21ec2a488491452 0x2c485876092d7)))))) (q (q (q (q (q (w 0x26264f4850109fe 0x7c43438249102d 0x248c268859302b6 0x23642d785b10792) (w 0xd6c20b890b08ba 0x121c493867883e3 0x25ac2a3872b03e2 0x9ec14082651312)) (q (w 0x3ec51a82b701ae 0x146c43d802d0042 0x132a0f8cab70566 0x121c4938361146e) (w 0x4940c4426590f6 0x8d41e188df078e 0xbf4198862311a2 0x14cc2d885e9061e))) (q (q (w 0x49643d826506b6 0x7c2132c3c31171 0xf0e55b80fb12da 0x23f40f885410911) (w 0xf0c24384cb07c6 0x14f4092895b09ee 0x3cc51a827b03e2 0xacc28d887b0042)) (q (w 0x46432a4125956e 0x121407e41f18d0e 0xf6c09243c38df2 0x167c46283c2878f) (w 0x2214116845d03d6 0xa040998561078e 0x21ec092800704f6 0xd3a1e3c0010566)))) (q (q (q (w 0xacc43d81250266 0x167c0f780b687b7 0x8d4541848b0aea 0xf344f340b782b6) (w 0x4ac2d8813f0616 0x9ec1ed80b712c2 0x2de159815b024a 0x1841e1839309a9)) (q (w 0x1c095813f00ca 0x194530823480cb 0x21ec0928281016e 0x12f2032c2b302b6) (w 0x1c03280bb0256 0x27a42a44065824a 0x16c42c98533016f 0x1c1e183790b5e))) (q (q (w 0x117435e854883df 0x8e443d827b0a6e 0x25fa1c9c2b3078e 0x279c1b0830b09fe) (w 0x15d403280d70726 0x8e40f7859f0b36 0xadc092887b078e 0x1172032c2b30502)) (q (w 0x19431f85331286 0x166c2ba859f0b62 0xf1c11c827b03de 0xa0415b812510f6) (w 0x14042a440658566 0xacc4ad83c70472 0x1172032c06504f6 0x49413d806510ba))))) (q (q (q (q (w 0x216a032c2b310f6 0x1960928065041e 0x1af42cd834f1449 0x18a424d85490786) (w 0x7be43d8007118a 0x7ba107c3a911a1 0x8e403282ff04f6 0xa041598125078e)) (q (w 0x7be2408a7280cb 0x2ec0eb812b1095 0x21439542b782b6 0xea630387c88727) (w 0x1c921e1c66d1431 0x4cc4d143c78d0e 0x49403282b3000e 0x95455040658502))) (q (q (w 0xace37786f3024b 0x4963e281250f81 0xaca1e6c25512a1 0x4961e681250966) (w 0x105a158c2b10bc1 0x9a438c42b3884e 0xf621e6c0d7057a 0xe1c45243db87d6)) (q (w 0x12160c289a08903 0x1482259c5430ba1 0x1a1a25ec07513b2 0x13c40f343cd879a) (w 0x13c603282be89ab 0x146e24387630cf1 0x2792290c5a90505 0x279c26d85338356)))) (q (q (q (w 0x181e4e082148ba3 0x8440e5837703d9 0xc320f6c0fb0a92 0x231402d86bb09ae) (w 0x846099849b093a 0x130a314c5750b5d 0x13c415d466d88b2 0x1af6207849a89e3)) (q (w 0x3cc0e082e10571 0x70417184f08ec7 0x10a403181068f83 0x23ea031c4cf09a2) (w 0xffc1fd8107881e 0x205e40c80008f8b 0x26b2319c3310c65 0x21a446d484b8012))) (q (q (w 0x99e1aa826690b7 0x156a02bc3a500ad 0x534487455b831e 0x120e245848290bb) (w 0x106a29cc5d10a71 0xd34305441b869a 0x10061ab8400869b 0x14c22e8ca650ed9)) (q (w 0x176c4a0421d843a 0xde432f453182ae 0x150c17182bf09ea 0xdaa1bcc5010386) (w 0xd6413345018b02 0xd660b5846e84cf 0x222200c35b0801 0xb2c38d40898b02)))))))))) (q (q (q (q (w 0x23944f7849c88df 0x161e2c384168c17 0x257a1c7c38f09a9 0x1744fd44d5834e) (w 0x2abc45b8ab48cbf 0x574373476d8d32 0x16a422e415d9556 0xcd619a813c88bb)) (q (w 0x1dca237c46f0e5d 0xb1449845a992ce 0x2216165886e90d3 0x55245cc25d0d71) (w 0x11f41364897912e 0x234652e872484db 0x1e62064c0f10191 0x1bfe43586ff064a))) (q (q (w 0x21ae3c080e90e55 0x10ea0d0c36f0341 0xf9c38b436f90d6 0x156a1f3c4c3098e) (w 0xbdc17a804b0432 0x1b5416c872e8097 0x130e097882e85ef 0x24aa2adc7290dc9)) (q (w 0x32c4be48d98ad6 0x100620083fe91b7 0x232e46e88e11195 0x284423a83fb0801) (w 0x22e435344019242 0x45414d811091bf 0x238618a87028537 0x1afa487c1fd0ff1)))) (q (q (w 0xa5435d494182d6 0x242214ac35506ae 0x121c0d0494387d6 0x15d4099851b0ec2) (w 0x18fc47c890b035a 0x16c4115830b0186 0xf7c47d40c3865e 0x135c31f890b092e)) (q (w 0xcbc2d8822b060e 0x23e4061853b0996 0x9542ab40c38356 0x1a3c48b85548343) (w 0x49627b812504aa 0x1c09281f10e41 0x17a440980010012 0x92c14f0cf6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(1,36271648783038509220282407),(2,1602473784304346536324238242103311),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(14,8782530966338077492384473463119886),(23,1139477232084254752),(25,13893066891),(29,6752269527285920596103),(33,109962371203209),(37,52174349017582079009859655311515041832),(43,9335110971468037849243),(46,134704335896755),(47,113259361722383),(49,1139545411201802400),(50,1121499123834839191),(53,61661120465599488792330378),(54,918831641232777354),(67,1582191371073917348503010435743750),(68,8486326506313602572320),(73,117659959230487),(74,1711436585058926621),(76,7711585796857854591121),(77,12322780866295170981919),(90,13652112894997371207764),(91,8634121174872606752934),(92,134702188167317),(93,15033663521),(94,1237139),(95,103366643605651),(97,1139534413333717165),(98,657601420891791393),(100,64987511238522682488291475),(102,64383048328715367900954771),(105,616563661100754946977445363846),(110,515044717463179285298995609736),(118,14362820694),(119,123159127375905),(124,972895731106586825),(127,117659959230615),(128,1504255607157899278),(131,1053960524600557772),(135,55617266144289887205113992),(142,123615100178952994481725446),(146,4746660791997930058062696080998422),(154,102265051635847),(160,777502516148493539412450148399),(164,1053957225595887754),(166,14362001441),(167,413),(168,118761685377159),(169,1288047087694594070),(170,1288047087694594062),(171,1288047087694561294),(172,17044175241230),(174,1008892088638775327),(175,123155772473377),(189,123155504037921),(190,15033630753),(191,86446682568592477694132256),(200,10470162465),(202,6899911046515867697290),(203,94018043199622),(204,2028481148843302382014290815369245),(205,1917155),(206,1657522583018905645),(207,14905419600110310195234),(208,202317387923503),(209,99515601338502),(216,23757406307),(220,1324083581899038726),(221,1324087979945549830),(223,788223404620783751),(226,1053965465220816927),(228,1040432681273638935),(230,128657893703713),(231,1035923583082487942),(235,15033565217),(237,136904567431383),(241,69520097640890996886749318),(242,968389930845110451),(243,128108541313191),(246,70730499344164305302306951),(247,1139547610023633080),(253,123709554925721),(257,163425616307353245215308726278),(258,10994736874783114616842),(263,1062978718434410635),(264,1139547060871585931),(265,128654538801323),(266,1053937981860438154),(270,7383589410300383433029353218596896),(271,123616354679158742884614178),(274,1053939631262097546),(275,8633918497494601515146),(276,4746598883509989897574609851596936),(280,9335169522660099391665),(282,10470228001),(283,136904298438809),(295,2028404384168196360188290884845583),(299,1360112928807968785),(305,1121530463070650568),(306,129206643695786),(307,118210990121095),(310,564565645203929936007949082760),(312,1115127104275570395223909618900013957127421958),(316,11289668611578937106450),(318,828762948898177171),(321,100067639189650),(322,203426094538802),(328,837770147146154130),(330,1139547060871700660),(332,1855513286200786969),(333,7969808679346279465096),(334,9335169522660099432620),(342,11437373169657520111647),(344,9298280535912948850855),(345,117661905363090),(346,1139547610493149365),(347,1008909130801438753),(358,9335169519364047372441),(371,1139547609419391129),(379,136349642858526),(380,1193225992035504769351963476334033625973735442),(381,2434136767347830231678982132613144),(386,56826413423925238221193362),(396,128655411232915),(397,11585118260681968443421),(399,15089999657227509891106),(403,2515266397298923014271456770277404),(409,113256207884318),(410,76169189635252962353954964),(411,1135011021960085660),(422,247614305056154502556540813318),(423,76472970648196653763477643),(425,14499591248083033849922),(428,355815158968401937),(436,212947450041573385342862573574),(437,1117019163707097185),(439,12618608874393092939858),(441,1040450275608486038),(444,1121523315976364201),(454,15772262554),(455,15637995687),(457,126449139179535),(463,1486230763086635018),(464,36271648728982117673140258),(468,15369764897),(469,136354475212833),(474,1486232412488294410),(481,123159127916625),(483,1008859095236821014),(486,55617339480852335115362330),(490,1504246261309063238),(491,1504246261309063182),(492,1504246261309030414),(493,1504245710948802574),(499,8276094665860160089353458796740640),(511,1026944424327389329),(512,8412728725735952588945),(513,8633859946850014077069),(514,123159598211216),(518,1522263958689046546),(525,2028471242300489109506482273075206),(526,101711335620639),(533,1116992773615460380),(536,24830951459),(540,1540279456911474758),(541,1540279456911474710),(542,1540279456911376406),(543,1932092074401251350),(544,1135035763991093344),(546,76171514150200526589321396),(548,1288072926217846801),(551,118211594018951),(554,122408203798455938494070850),(558,1139536062064197800),(561,123314123386405014953541657),(565,1117015867252736089),(567,136351656124446),(570,1026944424662982860),(574,1026940026482163865),(576,36271648769517263635447842),(577,9335110972568892022937),(578,123708950945937),(579,1121521666642092236),(580,1425457),(591,111063292403859),(595,123314123386407213708361757),(599,12987052816778052313120),(600,11585037196439035527179),(601,62568774182615428575379624),(602,1135043459364593742),(603,123157516566561),(605,48384350666774),(606,614082942625356764696279244815),(607,950361788238839958),(608,1585320401323098192),(609,1026944422649266333),(610,1585320401323032608),(611,1585320401054597152),(612,15200662105623265411104),(618,9298280535913015877799),(619,136355885244595),(620,1884387),(621,130307833036972),(627,10551929453568162258970),(632,1121499123901980838),(638,355810211233259542),(640,1035928528602734689),(642,128108541313192),(643,1044953873154768926),(645,616564265785070719723181228206),(649,307039356319737415769300418588),(652,199018785882147),(655,130305953980587),(656,139100436193426),(664,2213825479221526577166),(665,1139513522277163178),(666,139103992914077),(668,1067481768238997686),(669,136355885293748),(685,123705326968862),(686,69823878770938177635631308),(688,6936818045462168944774),(695,8195009592078263236151727312142370),(697,10884029392041627942946),(701,138554908508340),(702,1441184320109928477),(703,614054529363309102598229131288),(705,1711436585998573660),(707,963886882651308215),(712,53332488618016),(714,128106997809320),(715,75264635318065312367788238),(722,284383374490713565741235274140450503101979439223078946),(724,1116994974383554617),(725,68726725247035),(729,9335169523761154588851),(731,424),(732,14351864145614343323654),(733,1666400589724663858),(734,14315123789751604543522),(735,14942159955973048975366),(736,15089733908562725388294),(737,15089887040847405711394),(738,7785300018),(739,3449143),(740,3984933612519854301216),(741,3514655),(742,3547451),(743,17594266599438),(744,9298280535915163713736),(745,3514641),(746,68722698223645),(747,846779546028187787),(748,2028436574840827119644608366379039),(749,3383583),(750,53332488683552),(751,68727597629496),(752,9298280535913015959719),(753,2028434101983653380217992707850250),(754,2170465435547780508135207559380998),(755,14794739135668052885538),(756,432),(757,3187043),(758,13892796555),(759,2028374673607253511064992377749510),(761,616564265785070719723181252782),(762,1666395639304904723),(764,8412557571358597644445),(765,10551803340134145040406),(766,30790016974870),(767,1026944424058912921),(768,3547439),(770,115462614130842),(771,70728875868538639284846730),(772,824256598410469415),(773,76473708702630279900749978),(774,3547447),(776,420),(777,416),(778,1117005969499996217),(779,355801964828868625),(780,80273610948638),(782,428),(783,614061784394123961498654203919),(784,9187505493132019622091),(785,3547457),(786,3219787),(787,50180385222982426264936842372453842978),(788,139104932765884),(789,3285347),(790,14942313105852063088706),(791,15052993570294320398402),(792,534855084556336815274632355976),(793,139100771729565),(794,117570471193471488694116358),(795,122406174417886809864421391),(796,837770698043023529),(798,3383631),(800,3514703),(802,3187027),(803,126453636219014),(805,963869287847886934),(806,3449175),(807,3514711),(808,10551929440373620023313),(810,8634040110076361064586),(812,702641815480746012),(814,3514721),(815,75264118723646360825258151),(817,9298276004824792498293),(818,13557276811),(821,2028481146123219314910669719347234),(822,12987052816778924843040),(824,100957481266335730660638790),(825,3416427),(826,3481963),(828,1053959974777635020),(830,8296332496021207130562548075782162),(831,481917599077490714),(832,119311374172306),(833,1441182120482701337),(835,17594266632214),(836,3416435),(837,3449203),(838,1504253408134668358),(839,4026916896),(840,8633923006042299809964),(842,68723436552224),(843,68727597662268),(844,53332220182560),(845,68723436568618),(846,1585320401323024416),(847,9187451443888774381714),(849,968375087236694151),(850,68727597793372),(851,4026925088),(852,1026938926702100680),(853,68727262249020),(854,68726658236496),(855,68726658039856),(856,7785431122),(857,139104597393617),(861,139104597393612),(862,14430150810),(866,10551893412126692392977),(867,9298167937122211668057),(876,684627416971264024),(882,125359426314385),(892,1121521666105204940),(895,138550948626493),(907,123315045737123898500644930),(908,32989308665882),(921,139104932552885),(922,122408351372412926619615298),(924,9150404814659709632569),(926,66524144861216),(928,927821796849270862),(929,1753174),(930,14315123807345938333762),(932,1008886590141939808),(935,65288746528717261354746001),(938,4612154436773059362848),(940,1135006073687965820),(941,846779546498138282),(942,139103993176251),(944,9335174026262411313352),(945,824256599686324359),(946,68726658187306),(947,14363033675),(948,481918149437308975),(949,1121523865060548665),(950,76170222544830296958304288),(951,927841582420713487),(952,1441220604195110944),(956,84668301631510),(965,9150593984536695742522),(974,139104932561077),(979,15435833377),(988,1121521666641600657),(989,377),(990,68723436544032),(992,1121499123834757255),(993,136351656902713),(994,70730573176181545961619601),(1015,11678122033),(1016,26391433527334),(1017,1026940026280878283),(1018,102816284008587),(1019,1117019166458708057),(1020,32989308600346),(1021,53330273763357),(1022,66524144853024),(1023,32989308706842),(1024,3383599),(1025,1585320401054597151),(1026,14363033802),(1027,68727262240860),(1028,62266542601536204991356950),(1029,563003285641101341),(1030,9335174022962869821624),(1031,53332220174368),(1032,1026937277300465809),(1033,3547423),(1034,10551893420373096783894),(1035,175933537845280),(1036,175925618925600),(1037,175925887434799),(1038,8412683683694915035271),(1039,11142315338119512449038),(1040,91282533294896190184472590),(1041,927841585306673206),(1042,544984488548368416),(1043,7464223863934416205465929726099490),(1044,1396182408629731366),(1045,1441220604195176496),(1046,100953275899579284265820174),(1047,125359426371738),(1048,247617025508219547944967749660),(1049,1139513522008596634),(1050,963850593868234838),(1051,247607956904198815313656274958),(1052,3481935),(1053,8412557571359201657000),(1054,3416379),(1055,9335106461271743627410),(1056,1026944423991443609),(1057,13893214362),(1058,3481903),(1059,2213825487468333629454),(1060,76473745605127276378857679),(1061,1035946125621125267),(1062,4611951761595419590678),(1063,199018786103370),(1064,2072805),(1065,1657393389530579024),(1066,1892398),(1067,1396148323769171990),(1068,123314123386405015691821122),(1069,14094532747),(1070,10552501459652729757722),(1071,3758489632),(1072,238056682938400),(1073,1414163272303042586),(1074,3579064710502268796942),(1075,175937363083296),(1076,15089887043596923052066),(1077,126456051720215),(1078,126456320720957),(1079,1441220604195176480),(1080,1135035759427665981),(1081,1121515066753458342),(1082,972895730905047175),(1083,126456320720923),(1084,12322785372643577421855),(1085,16711983288),(1086,842274297670213779),(1087,3481969),(1088,842273197286178962),(1089,29319698108436786014584863),(1090,11806479223651947700256),(1091,65289669010057027776749704),(1092,4026990624),(1093,1135044010866049236),(1094,17594266632206),(1095,1049465171444301974),(1096,10551803340134145040398),(1097,138555109056542),(1098,14429667475),(1099,29319698112917294823981070),(1100,11142315338119445266446),(1101,101167352037399),(1102,1396148323836420118),(1103,29319698108421941600968726),(1104,9150639005139001606187),(1105,1630371791766306890),(1106,36271648728984866989113378),(1107,1950085030084952078),(1108,10551749296938616569873),(1109,53199119357155448965939336),(1110,14094393491),(1111,123709018054801),(1112,130872972157180921396854798),(1113,134704537428114),(1114,16980082797),(1115,563003285104230429),(1116,9664077854),(1117,129206710821018),(1118,14429692051),(1119,7248412720),(1120,1441220603389673501),(1121,15906554061),(1122,13758849163),(1123,1657393389530382383),(1124,936862535503896711),(1125,74055119180115725589389457),(1126,968389382498336903),(1127,14362992845),(1128,1008919572671488015),(1129,7747992842361058353166),(1130,1139513521673158810),(1131,1914056233065988110),(1132,68727597785148),(1133,56826413324833400894414988),(1134,123709554925713),(1135,79168863993886),(1136,927827290380279867),(1137,16980475965),(1138,139104865845465),(1139,14564368586),(1140,14429937811),(1141,136355885252797),(1142,136905573990569),(1143,139102583742621),(1144,6715398548333900587023),(1145,1288077324264357913),(1146,11437787517865735675935),(1147,369),(1148,16980541613),(1150,6979977264),(1151,1013428677710037149),(1152,1026944424662892697),(1153,12618117929806504124441),(1154,1657384043480358991),(1155,8412728721337704718481),(1156,202317387923473),(1157,139101979762861),(1158,3758481440),(1159,481918149437284378),(1160,1585320401054588960),(1161,118761685926023),(1162,15101198369),(1164,8486475169637500305608),(1165,1657384043010449455),(1166,5903665253401217884300),(1167,8486331036855090659496),(1168,123708816728209),(1169,130307229155533),(1170,1654811),(1171,1139547610359202005),(1172,563008783803605040),(1173,68727262240828),(1174,353),(1175,15772303565),(1176,1842027226665984034),(1177,1026919682631098536),(1178,11437373169657520209951),(1179,103366643630131),(1180,202324166115376),(1181,1040450275608510671),(1182,10551893412126692425745),(1183,10551929453568162258958),(1184,819734300642779167),(1185,202317387915281),(1186,1855549574715605080),(1187,12683960352),(1188,145657470096019569166547312004427082432546),(1189,139104865845460),(1190,116010692018355),(1191,1139547610627612876),(1193,4026794001),(1194,1288144947987603481),(1195,343),(1196,614427),(1198,1026944420635943057),(1201,68722698215453),(1202,9335169522660099391660),(1204,1040433780853498025),(1206,15772336333),(1207,68727262240827),(1208,136355079987377),(1209,972895730301067417),(1210,7564079388915934544008),(1211,65289410557456870878118033),(1212,202324166148113),(1213,828762946549137542),(1216,1013428126947156118),(1217,376862),(1218,75263602025642968384438417),(1219,309521583849251543470790049826),(1221,1116992771535577142),(1222,123615100291544634567647238),(1224,14315123789751940145186),(1225,1441184319908610073),(1226,102816485294234),(1228,139100771664029),(1231,1026919682631073959),(1232,123708950970513),(1234,1695774),(1235,7933036814230610911367),(1236,1135011021960126620),(1240,842273197621723275),(1241,1396148323836420134),(1243,1116992772810154000),(1244,968391031765778567),(1246,1876175),(1252,1121523865128444088),(1253,8412728726289198473376),(1255,851282596503937190),(1257,202317119479825),(1261,202317388120111),(1263,842269349062525062),(1264,98967590600734),(1265,824256600088977543),(1268,127558852591782),(1269,6863013050369096958087),(1270,968374537145409671),(1272,435806883542358030672054009992),(1273,1139513522210095274),(1275,128651249950750),(1276,6494042137350181625991),(1277,1121530463070388391),(1278,11584825526706189361181),(1279,15771869323),(1281,14094393501),(1282,9150422813659485626426),(1284,8597218685024632193230),(1285,837770698043064486),(1286,15101263953),(1287,9335151508263267696812),(1290,126458870243407),(1293,74961665921321318558793817),(1295,968375087236792473),(1297,14020088512500315463709),(1299,1121521666642018508),(1301,13557522589),(1302,206716307021912),(1303,68915671629080378624761991),(1305,1139547059328090291),(1306,101167351849095),(1307,136903225057464),(1309,79168125919262),(1314,927840490828922958),(1315,963853886832238615),(1317,963870386016215063),(1319,810742502202146832),(1320,126455918198952),(1321,9334831712004035788945),(1322,3367548648892260790728930442054176270729756678),(1323,175925887361056),(1324,1441184869798633497),(1325,968367938397724810),(1328,136904298463385),(1329,2535548817784198423396314847182882),(1330,16711983320),(1331,96723363782084074471358512),(1332,101716705263788),(1333,15436283937),(1334,828762947891437703),(1335,1040432681274515591),(1336,7896156809390994923666),(1338,1324083581899038743),(1339,7859033637662647066764),(1341,50180385215554181418736295569766285346),(1342,247603725590029680316829155334),(1343,837770698042949779),(1348,1135035762783133774),(1350,1026919682966642856),(1351,117570471175457090184601610),(1352,8412728726838752960665),(1353,1026944424595849423),(1355,927843781712404495),(1356,8301994203254759858316),(1357,15975362285431414972430),(1363,166029410222094),(1366,61479310120980861581227729059322331170),(1368,1035911483689214039),(1369,1134992876326101017),(1371,842273747645841542),(1374,166029410254886),(1376,126454038732857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2501412,get4 s2501412 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2501412 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5f412a893909a1 0x27a427b812502b6 0x29bc15f80d7005a 0x150c0cd81ed0396) (w 0x53c33d85450002 0xb9453741258a7a 0x7c616c86d283db 0x146e0ad84d103ad)) (q (w 0x1fc430d82a31055 0xc5c0fe814f0ed2 0x23e41e284da8547 0x1c6a26dc5ad078b) (w 0x88c2f145759282 0x1c321dcc4e30772 0x145426f86270642 0x1240c681d50772))) (q (q (w 0x17a430082430fe2 0x12614685b70cea 0xe7c36583bb012d 0x179431d81dd076a) (w 0x159c272840b0b82 0x7fc18382690ac6 0x1240c781f30a22 0x217c14686130d12)) (q (w 0x1261a586a7061e 0x12204bc0750039 0x25c39540498322 0x16dc33a85190bd2) (w 0x774454871e83bb 0x644024884f0d96 0x19d408c812f10ba 0x138c31340498b6e)))) (q (q (q (w 0x7cc10a8517042e 0x1a9c146830f0616 0x180400082a110be 0x16dc33a85190bd2) (w 0x126c159806a83bb 0xe8c0ee815b0322 0xa84024849d0736 0x18742e585d3002a)) (q (w 0xf442a380010a86 0x25a00ac5470fde 0x1cb40b5804984a6 0x1e8c3eb87510d9a) (w 0x151c00085e9002a 0x20fc24b40158a7e 0x7761fa86ba812f 0x205a159c6990f95))) (q (q (w 0x44c01882c3038e 0xacc23580f3006a 0x10a42168a030176 0xf8c04781dd1166) (w 0x150c2f4862307f6 0x14fc1fa87611022 0xf7404b41dd87f2 0x21441fa853f03ba)) (q (w 0x44c216859c812f 0x1bb4079803505ca 0x116422d84f70fca 0x1f8c3df87e710a6) (w 0x187432e84c708a2 0x1f54408814f0cf6 0x20eec54307c6 0x11040d082b38a8e))))) (q (q (q (q (w 0x34421181108643 0x2ec07980351406 0x20440ee815b02fa 0x53c33d83210faa) (w 0x25c1f183fb0a86 0x1a0426640978a7e 0x56c2a1812f0f96 0x233c01a80dc83bb)) (q (w 0x56c3d381dd046a 0x5404b8543011e 0x17a4430800083bb 0x8a611282288643) (w 0x28a1dac8c9057d 0xc3c18582250806 0x23c2a380010d1e 0x10c01082be8147))) (q (q (w 0xc3c18582290072 0x440c868f0586 0x17a4311808f0a8e 0x14fc09780a30302) (w 0xe60ee8015012e 0x10e3f383250e19 0xed204ac4a90129 0x132a051c3e1005a)) (q (w 0x3740c584db0a76 0xaec079802104f6 0x1172112c007057e 0x44a1dcc0c310a2) (w 0x1aec1b0842d0a76 0xee40c5829510a2 0x8c48f80dd04f6 0x1c11281c10056)))) (q (q (q (w 0x151c05183a30a86 0x12340894225811e 0x37405c83610316 0x8c4fd880d0772) (w 0x13c443d891f0056 0x14fc47782250f82 0x28c2a383a30a86 0x5404780970586)) (q (w 0x1a3a00ac0070012 0x540ee80390086 0x242a185470002 0x20641594015800e) (w 0x774011c5e90c46 0x560048007002a 0xae05180250769 0x1f2a01cc7ef10bd))) (q (q (w 0x1242f440438f4e 0x28e1728a6c812f 0x27ec05cc2970965 0x28c0e581c1057a) (w 0x151c00a80f305ca 0x5405c859a8147 0x3762a18547123e 0x44e3c687bd0fa1)) (q (w 0x77624885951391 0x7741cb80b90b31 0x151c00a891f01ba 0x205cc0a30a86) (w 0xc8405c40dd921a 0x2e6051817d0a8e 0x69c0e082e31415 0x27aa05cc0150172)))))) (q (q (q (q (q (w 0x11dc43a41a78012 0x89648a834483bb 0x1bfc4218851144d 0x22bc1fd8135044a) (w 0x1884015413587f6 0x132c42f82c310f6 0x17a431181350a36 0x1112015c1dd002a)) (q (w 0x56c2bc885f0586 0xd8442484cf04c6 0x8961f983f7090e 0x1b24161816b068d) (w 0xaa14ac87b0e52 0x188c09a8295044a 0x77400a85430bd2 0xac2a384888057))) (q (q (w 0x4d6161890c8057 0x233415f865f0579 0x2e605c854301f6 0x1be20eec13510f5) (w 0x21d451785e11216 0x543e084f1123e 0x4d40ee80b90a86 0x151c000802b0472)) (q (w 0x28c23f88748173 0xae01580b902fa 0x20744088975134d 0xea401a808f06ea) (w 0x28e07989b902b6 0x26205cc2dd021d 0x8b404f881101a2 0x123a04cc8ab00ce)))) (q (q (q (w 0x1d3c01880d106da 0x26400581c10076 0x28c05d83a90172 0x56c0eb808f006a) (w 0xe62018c0f30056 0x233201dc36d007a 0xc40be403d81f6 0x1ca40b0870a8063)) (q (w 0x28e0b086588133 0x64411a86e50175 0x153c2d540998132 0x1a6205cc6950b22) (w 0x1692087c255104a 0x70616982d70b12 0x196c260854b0d49 0xc7c2d341dd829e))) (q (q (w 0x77c37b87090a96 0x155c146821e844b 0xa242b7421f8b4e 0x87c292852f130e) (w 0x13e438b8735044a 0x1bdc384858b03be 0x19ec250856b0e02 0x1a2c0a786a10d26)) (q (w 0x119c0e0421f8c22 0x53c33d86a1043e 0x15ac38086f70e12 0x177c388421f8942) (w 0x6c418f892a844b 0x13ec308868b016a 0x19140a786930b1a 0x1c5c39a87450cce))))) (q (q (q (q (w 0x87c112845908ce 0x1bdc38484a1094a 0x1c1c388856b0e02 0x261c145856e816b) (w 0x14bc2b5858d09f6 0x1a2c296862d0382 0x1a5c352867b0d42 0x1bdc384814f0c22)) (q (w 0x7062b588070e02 0x1184233814f0d26 0x87e05a87070e22 0x87c0a781dd1289) (w 0x1c442b58707016a 0x24bc23e855c816b 0x1ac420384090e0a 0x170c20c86690362))) (q (q (w 0x1a94146852f130e 0x1bdc384870b0d2e 0x15ac403870f0e02 0x163c2c581df03e2) (w 0x1c4438687bb0ad6 0x163419c855883bb 0x1bea10fc4f9070a 0x1bd435b80490a82)) (q (w 0x1b4c267815b030e 0x1a4c10f81c108ca 0x53c2f486970cf6 0x201c38781dd08a2) (w 0x15ac38086f70e12 0x1c320e0c0b50e22 0x1adc02486fb0a8a 0x1c240ad81870dea)))) (q (q (q (w 0x7762f487010dee 0x1b9426889790d6d 0x53c33d85a30e16 0x11e44b6421f83ba) (w 0x24ac38784cf1202 0x7040ee870b043e 0x706388856b016a 0x56c40c85450df5)) (q (w 0x177c3868451099e 0x53c30d81c103e2 0x246205ac0b50e22 0x2ac43e540f981f2) (w 0x14542af869a8383 0x24ac2db86750a4a 0x51415541dd862e 0xb14135886f0e32))) (q (q (w 0xc5c2f4860d0c46 0xfbc18d84aa828b 0x24c432b862f04e6 0x16ac1de85e90b9a) (w 0xe1c4a441f1828a 0x155416383bd03ba 0x16dc43f882b0d5e 0x24ac21085e90c46)) (q (w 0x87e29285ab062e 0x14441ea85430f69 0x5c21e42258c82 0xe7c20685bf07b2) (w 0x8942b388a30166 0x18bc1c183890fca 0x19043ed87a50ea6 0x16dc33a861d0c9e))))))) (q (q (q (q (q (q (w 0x24ac21086130d12 0x80429285ab062e 0x2ce324863b0f2e 0x154405983510741) (w 0x1d4c12c819f1262 0x1cba059c7db04b6 0x218c05986ad03e2 0x1d4c10f81dd04e6)) (q (w 0x17a42e687db0f4a 0x16ac18b892b0842 0x2ce3cb87e90a4a 0x1e5c05981450e5d) (w 0x54c03986348167 0x614200407382ae 0x2a640338a0e828b 0x134449083ff1196))) (q (q (w 0x94416a885e82a7 0x7c628f85b083bb 0x36434382ef0555 0x22da100c5e90c1a) (w 0x10d41ec421f87d2 0xba112c80f07d2 0x1b12128c2d908be 0x150c376426b82ca)) (q (w 0x14f437642898dc6 0x8d404288368517 0x1ba437086d70daa 0x84410a899904aa) (w 0xa2c2a286db1216 0x11dc37584750512 0xb0c09287c28423 0xc6446286d90bbe)))) (q (q (q (w 0x1bc4375847508a2 0x844379828b08ee 0x236437841258a8a 0xc5c14586ef08ee) (w 0x182a108c1250dbe 0x243c42a421588ee 0x5144a186b4852b 0xc542d886d30a46)) (q (w 0x53c33d8295061e 0x49436f82890dde 0x1bcc10a81190516 0x1ad2092c6eb0422) (w 0x4943764211828a 0x85620788d2824b 0x1b4a144c15b099d 0xf34145c145023e))) (q (q (w 0x1bac1a2825d0d6a 0x28342ac42958daa 0x1ffa16ac1250672 0x97436e86b50516) (w 0x13dc16a8345052a 0x49437582c30b3e 0x53c33d861b0daa 0x1b4c12e82108517)) (q (w 0x1b54375857d10be 0x1cc02481c88423 0x16f437681450d6a 0xa5418a83130da6) (w 0x1bc43e182d305ae 0x1b5c10882c30516 0x1b5437586e90dc2 0x17a4409814f0c36))))) (q (q (q (q (w 0x12636f81250512 0x1aea039c5410ddd 0x15142a080f9084a 0x1b8c10a80850002) (w 0x1bac1fd83ff07fa 0x132c1f182890daa 0x97445f40f9824a 0x72419888b48393)) (q (w 0x133c35a818907c6 0x49402480f90996 0x1abc03980008093 0x1b8436b825d012e) (w 0x150408340738dd2 0xff436988c10002 0x1ad41fd814507fe 0x1bac2f4862300e6))) (q (q (w 0xf8c02486f30daa 0x494267815b0996 0x26cc11d82f48093 0x1ce19e833f04e6) (w 0x3e635f80770eed 0x16ba083c6990e49 0x122092c965052e 0x3a43a1418981b2)) (q (w 0x15e02b838c8393 0x217a0c4c189148d 0x21444642119172 0x8ee0b586ca842b) (w 0xa2e398882b0e39 0xa5635c81670d69 0xa540bc816b0da9 0x9cc162804a82f3)))) (q (q (q (w 0x1e43d8429583b2 0x8641a242978d96 0xa942de831305e6 0x173431182c7058a) (w 0xb76164888885ab 0x986130825f001d 0x1552177c2730bf9 0x19aa179c5570902)) (q (w 0x203c3c4431b87de 0x9cc33f43218f1a 0xcf640587868673 0x1dea19fc5410001) (w 0x177c40587c308f2 0xd463c286fd08a2 0x114440785470eed 0x58423c877b06db))) (q (q (w 0xba1bac6fd0e36 0x1e1c1ba83858f86 0x11443c2816106a2 0xdb21bac71b0dfa) (w 0x1dec38d847f02ba 0x1a420aec37508ee 0x23a414185b10a6e 0x1dfc37c875d0e66)) (q (w 0x5cc0ae8001128e 0x11fc36e84770ef6 0x1dec0b9833d0dfa 0x114423f84770dba) (w 0x150c3bb415d8dfa 0x1bf40bb8451101e 0xd44017878682e7 0x11e402481710f86)))))) (q (q (q (q (q (w 0x1bf422881730ef6 0x5763c0815d0f0a 0x177434c82d30331 0x1df43c288890ff6) (w 0xc5422887750e6e 0x5ce37e81770ee6 0x1fec34c82d10635 0x1dd439b877d1112)) (q (w 0x128c0bb831508a2 0x11fc36e86fd0ee6 0x5dc2ee815d02e6 0x22220b9c6fd08a2) (w 0x11e402487c302e2 0xc540b9877b08ee 0x5760ae87730dfa 0x1e020b9c8e71009))) (q (q (w 0x24443bb81998a86 0x5dc4968451067b 0x240436e43518dfa 0x1e1447282511186) (w 0x1dec0ae87430efe 0x122c049436d86a2 0x5741a8877b0127 0x1bf40b8836c86eb)) (q (w 0x239446189010dba 0x1dfc1a8877b02ba 0x91a1bac37506db 0x6cc00081ff00fe) (w 0x10ec4f4834d0a8a 0x18041b1836706ca 0x17a425d87810c9e 0x16b43c185930c3a)))) (q (q (q (w 0xecc461896d0eee 0xdd41b684870c42 0x1df41a8877b02e6 0x1d0c228877f0e6e) (w 0x1a1c38d407f82ba 0x10ec203849b0232 0x193c24586dd02e2 0x5743a184510c3a)) (q (w 0x58c38d41ff8dfa 0x7fc0b1c77b1016 0x1fc3c386fd08a2 0x1bf4228816283ff) (w 0x1fc0ff80930f0e 0x15342d3409382ba 0x162c38d832512c6 0x1a8404987851316))) (q (q (w 0x1fc3c3814f0d26 0x6c203fc4510dfa 0x17ac2dc86350962 0x24c29785bc8127) (w 0x2362049c3170b4e 0x18ac2f381b10646 0x1ac404982790c06 0x1cdc3be84370b76)) (q (w 0x184434586a10eea 0x162c0ef85e90b9a 0xb4c2b5814f0d26 0x38407384510bbe) (w 0x1e0c4b787728127 0x10e44b684071406 0xc7c34b415d8e86 0x10ec204862f1062))))) (q (q (q (q (w 0xecc0ae83830126 0x1df423c89010e86 0x4dc3bf87750e6e 0x193c38d84b900fe) (w 0x1a4c2c581df0c3a 0x11442ef856b029e 0x11442c085df0f86 0x46430287768127)) (q (w 0x1ee435f865104d6 0x172c327843b080e 0x1d0c52586dd0c3a 0x1e1423b84870916) (w 0x1fc228877f0126 0x233c07c40938e36 0x1ee4243871b0b9e 0x59423b807f0efe))) (q (q (w 0x11dc3dc8a4b0d7e 0x1b7403f871b0efe 0x240c203895482bb 0x1d0c30e85cb0c9e) (w 0x5743c286dd0e36 0x1e14228838482c7 0x51435f816502ba 0x24c3c3877f02c6)) (q (w 0x57636e871b00fe 0x57424581830599 0x1fc3bf80930f0e 0x24e46c878680ff) (w 0x1dec0a7865b0679 0x1dec0b7845100fe 0x186a0aec71b00fe 0x1b720b1c341029e)))) (q (q (q (w 0x5d435f81710dca 0x1dfc37e81770ef6 0x1dfc4ae84b682e3 0x16da0b8c57502e2) (w 0x59c36e41759072 0x23720b8c71b02e2 0xc5c444417780fe 0x7fe3b981710f0e)) (q (w 0xf5a03fc07f0995 0x1afc07c893d12b2 0x172c3bb871b02e2 0xf8c30e81770c82) (w 0x28aa03fc19900fe 0x77c5314177874a 0x9ae18a87fe8333 0x9e61558a750551))) (q (q (w 0x1dda154c1190271 0x203c3bd42ab8a7e 0x22c218fc1710eee 0x13c44b4433d81ae) (w 0xb2c1a141c38386 0xd4621f861c869b 0x1f821b2c94d0935 0xc3c18b83678b6a)) (q (w 0x1f621b6c4eb09da 0x21ec39c437591b2 0x6b40d481af0586 0x1e441b68888870b) (w 0x76c3ee82cb070f 0x126c0f28a1e872f 0x222416182d90dd6 0x1e441b681db0fba)))))))) (q (q (q (q (q (q (q (w 0xb0c1e641e5835e 0x79444481190733 0x6a43c8836d13c2 0xdd20f2c1ad035e) (w 0x1a9c12a80010a82 0x21443ac81db0fba 0xdd60d681a9035e 0xc2420382690b89)) (q (w 0xc94385812f1406 0x1d643318375061e 0x6bc0d481e510a2 0x28aa0f2c1db035a) (w 0x15042eb89bd0762 0xc3c19280010e16 0xd7439e888904aa 0x76c3ac83850fba))) (q (q (w 0x7943bf839710a2 0x76e0d681a9035e 0x7961508385070d 0x278407489370bf9) (w 0xc3c192870b025e 0x79442887591112 0x76c32582a1070a 0x7960d481af035a)) (q (w 0x6a40d7854514a1 0x37606e8325835a 0xcfa1bac35f0b0d 0x543d78679042a) (w 0x216c4f0811912f6 0xd7c1ae88ad0936 0xdd40d481af035a 0x1dfc0ed80dd0586)))) (q (q (q (w 0x1a3c00040dd83ca 0x3743c8836d064a 0x6a40d68a5081bb 0xf8c35741db835e) (w 0x56c29e84d10fb2 0x954428875901ba 0x6b40d781a90002 0x1a9a06ec32503b6)) (q (w 0xea20edc0dd0752 0x3ec0d341e581ba 0x412a81da834f 0x21443ac8317064a) (w 0x1e440d681af0352 0x1ce443a808883b7 0x1ebc2ce85430fba 0x13b42ee869d08a2))) (q (q (w 0xb0c06e87c909d2 0x6b40d781a9121a 0x40a7865b03ca 0xfbc0cc4089864a) (w 0x13742d181a10aaa 0x3743e4879f0e96 0x794486868f04aa 0xc94000814f0cf6)) (q (w 0x1a3c18783670112 0x13b40f283250002 0x216434c408989d6 0x1a9c147831b1262) (w 0x1e7c3a584dd1112 0x129425080890c96 0x6bc0d681a90eb2 0x79442880dd0f92))))) (q (q (q (q (w 0x1d642a087d91256 0x6bc0d681a910a2 0x41d4868e8333 0x24220ccc0dd0332) (w 0x36c3bc41a187e2 0x4bc044864b08b6 0x1d64254870b13c2 0x76c06e87c910a2)) (q (w 0x36e0d781ad0352 0x4f406584171405 0x293c06d86eb0302 0x66418785a30342) (w 0x1c2c097814f0cf6 0xd7c42887590952 0x2240ed80dd0f92 0x36e0d481af035a))) (q (q (w 0x6bc2288a651435 0x22406e81ad0352 0x36c06e87c90bba 0x1b94044c0dd0752) (w 0x376062874881b7 0x10ea0ccc405082d 0x1cbc22c81a192ae 0x20441f041a98e46)) (q (w 0x95435741ad8116 0x1aec1b587d10f9a 0x14fc000842504c6 0xfec40883f507f2) (w 0xf842a1854707c6 0x173a0d7c08910ea 0x1bc04586d902ce 0x21d406080d7035e)))) (q (q (q (w 0x75a045c0f70886 0x173c044815b1396 0x2694045844301ae 0x35c2e741af80de) (w 0x6420edc06f134a 0x13c0ed815b0276 0x109c4d2808b00a6 0x151c048404f835e)) (q (w 0x22c2218875009e 0x1d42e7404f934a 0x17203ac17900a7 0x167c0f382bb09e2) (w 0xb64367859b146e 0x150c16180750d6a 0x269406b817910be 0x412a80f70886))) (q (q (w 0x22c02783e10a8e 0x59c011404f934a 0x21d44d280c10db2 0xeb416180f70886) (w 0xeb40274023809e 0x110c43a802312f6 0x4d44bd40238182 0x132a027c0c101e6)) (q (w 0x114425e846b07f6 0x173c308864d0876 0x3f4015801501da 0x35c2a38001009e) (w 0x8c06089a5080e 0x8d424281788047 0x4a02ec17d009f 0x3cc0518749120e)))))) (q (q (q (q (q (w 0x8c0b7816b00ba 0x4e04489a50182 0x262011c0891081 0x4ea02ec3ad0cca) (w 0x6b2028c05100b2 0x249434340598112 0x269402e80d700eb 0x4e009805d875a)) (q (w 0xd8c20383511069 0x4c223802d00ba 0x1a1a009c0d70182 0x1274267811902b6) (w 0x17604483df1522 0x1741f083a30bfd 0x9401680ff01ae 0x22400980c10206))) (q (q (w 0x89a02ec5430e56 0x1fb2045c8810c0e 0xd6c03540918d8e 0x29c2051c41700d7) (w 0x6641f040fd8182 0x57c07e80a3092a 0xb402e800701fe 0x4c0608103004a)) (q (w 0x11643e540a382b6 0x1874327843b0fca 0xfe4211842504c6 0x3f604484071022) (w 0x109c08bca69022d 0x11440d041358846 0x101c06b81170277 0x3fc010815b0e86)))) (q (q (q (w 0xea0afc0c10206 0x42401dc00b03d6 0x4d41b0815f019e 0x2941d1806d045e) (w 0x28c07e83e1013e 0x3fc3a180d702b6 0x940168021000e 0x151c02e80c10206)) (q (w 0x28e04480130a86 0x8bc1b080cf0075 0x27c05283a300da 0x109c084881107c2) (w 0x94010802d000e 0x8bc08b403b8112 0x3f2036c09f014a 0x4ec03640fd8a86))) (q (q (w 0x101c06b803b01fa 0x9401080ff0e86 0x151c02e80c10206 0x8cc050403b8026) (w 0xc3418589a9066e 0x50422c811280db 0x17ec388406d80da 0x89c0d484590f16)) (q (w 0x1b435d84d70f96 0x17342e582290002 0x1874327843b0bd2 0xe8c34f8743080e) (w 0x14fc00383e1092a 0xf1a036c5430a8e 0x98c08c80750352 0x20441fc8425093a))))) (q (q (q (q (w 0x42c0c0806d07be 0x101c06b803b021a 0x94016802101fe 0x150c02e80c10206) (w 0x8604480a30026 0xfc4357883f0e61 0xee39686b90e4a 0x166c3bc861f0b9d)) (q (w 0x95401d87cb1166 0x6641f084950746 0x1d0c06b810d0216 0x94016853f01fe) (w 0x402e80c10206 0x28c00985430a8e 0x1cf40a0402d8042 0x1734478808b00d6))) (q (q (w 0x17a42e78263092a 0x108c21386bb00ea 0x105c459835706b6 0x14fc003800104aa) (w 0xb439585430a8e 0x35c2a180a30042 0x8600980c10206 0x18643a480c502ad)) (q (w 0x30406b806f004a 0x5ec03a872a804b 0xf84408864701ea 0x150c30e85cb004a) (w 0x111c20780c101ae 0x14a012c0890042 0x1cac36587cb02da 0x1642a380010a86)))) (q (q (q (w 0x103c22380d7004a 0xb3c3f240258042 0xb0c2b486ed0b36 0x1e4c139889d0aca) (w 0x151c045864701ea 0x18443c0860d0d16 0x30420380d70bd2 0xeb42a184950886)) (q (w 0x84009853f004a 0x56c02880ba8027 0x2242078a92804b 0x4e00980210886) (w 0x512010c46f1219 0xa5c453402d8112 0x2241b0403b8bd2 0x14e04487f280a3))) (q (q (w 0x1aa202cc08908f9 0x224243405d8112 0x46044801080d7 0x2a007c089001d) (w 0x2243b0400b8112 0x1d604483fe80db 0x28ba045c0891075 0x22416640a18112)) (q (w 0x306044895c8147 0xd3a062c0891265 0x2242fc40fd8112 0x40e044882e81ff) (w 0x2042084c0891519 0x2243e2410b8112 0x45e044899e821b 0x120a031c08900c5))))))) (q (q (q (q (q (q (w 0x22426141358112 0x50604487b88277 0x9820a2c08902a5 0x22413641538112) (w 0xcec47a83088113 0x22e41a2415f861e 0xb7c05084f082db 0xa9c42f417b8356)) (q (w 0x24ec00983728303 0x21bc14a87708333 0x5d404d41a1862e 0x26e3cd834b0692) (w 0x27f20d4c16b10bd 0x17424d41ad862a 0x150c3d0405d874a 0x1d7a04dc71f0136))) (q (q (w 0x26e3d0809b0a8a 0x6be0bd87c10189 0x7c1c1804d06d1 0x227c43288970156) (w 0x26c1f480851106 0x2ae3e0800a803f 0x76e37188f30f51 0x1b2a0f2c25f13f1)) (q (w 0x6a20f3c7b10892 0xe4c3d841a984ba 0x8be016817883d7 0x10440664233846a) (w 0x1f4401686d0819b 0x1cc4559816902ca 0x5a630a890c82cb 0x6340c0877d0039)))) (q (q (q (w 0x17a427e8085048a 0x60604d85b7108a 0x2aa12fc2e30c71 0x147c4a540ab82f6) (w 0x2c04589f282f7 0x5d60ba887884c3 0x98e25d83d30d31 0x211444c824f0fe1)) (q (w 0x2132127c09b0b6e 0x9b616480d902ce 0x20c2df85f10371 0x13f434385cf0246) (w 0x60c011428f8136 0xa5e04d8454852b 0x144a166c09b0b7d 0x26c31742cf8136))) (q (q (w 0xcde04d8352864b 0x19f21a4c09b0b71 0x26c4c6434b8136 0x80e04d8202869f) (w 0x295208ec09b0239 0x26c31b43518136 0xd5e04d8a8e86a7 0x129a1aec09b0c69)) (q (w 0x26c002435f8136 0x7604d801c800b 0xbe21b0c09b08c5 0x26c13842f98136) (w 0xd9e04d85d884e3 0x216217dc09b05f5 0x26c04343698136 0xc6e04d831a810f))))) (q (q (q (q (w 0x25a1b6c09b07cd 0x26c53140978136 0xdce17882428137 0x18040aa8375868a) (w 0x18742f485cb0c46 0xe1e08f87f8870b 0x150c006800703c5 0xeb424b80130066)) (q (w 0x9744db400d8a8e 0x17a431186a70686 0x1e5444287e88027 0x1cc2019c7eb0f06) (w 0x78e39286f5116e 0x1e4a006c00d0f01 0x9ac38743938672 0x46400683930f2a))) (q (q (w 0x14fc2a38001025a 0x362a185ed0266 0x1a3422b8453059d 0x16dc41c85911006) (w 0x2135c14f0cb6 0x35c0ab439389fa 0x1cc40b787d0872f 0xe8e23c84ce873f)) (q (w 0x56c1cf81650de6 0x94c03c824282cb 0x77c188882684a7 0x23f442f86a70cf6) (w 0xef420d41df829e 0x98c2e7437f86fe 0xe9606b853084c7 0xa9638c82a50d0d)))) (q (q (q (w 0x1c721d4c3490b79 0xcec17a43ad82de 0x17a42e385cd113a 0x141a1d8c2730c22) (w 0x1324161845109ee 0x53c42f880f11fa 0xa341c488a48767 0x196c1a283471222)) (q (w 0xccc1d943b58c36 0xf5c1db85908773 0xede30e864107ca 0x15642ab82230769) (w 0xeee00e85e88447 0xa6e07a80350535 0x1b021e3c0490dcd 0x2d438943cd85de))) (q (q (w 0xf4613985c4816b 0x1272173c47f05cd 0x2a6c2f443d3874e 0x2721eac7cd0f1a) (w 0x155a052c0a50796 0x12541e78523142a 0xa4013844f13d2 0x23c077814f0cf6)) (q (w 0x1a4053809f049a 0xd40ad80bb00b2 0x25c448a81d702fa 0x16403480a708fe) (w 0x5f401a815b0176 0x592013c91503ae 0x5dc19881cd11b2 0x402014c30f0176)))))) (q (q (q (q (q (w 0x190424e83d50736 0x4fc014861d071a 0x93400080ef004e 0x29c037808d011e) (w 0x1641d58069013e 0xd405d815b08fe 0x9e48a817d03ae 0x1440058371110d)) (q (w 0x27a014c06900ce 0x454068802902a2 0xd4013829b0222 0x5f405d81d701ea) (w 0x1e32013c15b122a 0xe8c0eb4029875a 0x8d2047c15b02f2 0x23c01a817d005a))) (q (q (w 0x56c1d18232806b 0x1abc13281cc811f 0xf241f185b102ca 0x2c1168109049a) (w 0x29414d811503d2 0x3440a8826700a2 0x5f401a80f50222 0x56c0eb80270176)) (q (w 0x14c24b4035811e 0x23c0be803508e6 0x14f40e640a5804e 0x16b40b2804311b2) (w 0x1641e4847f0756 0x23c013817d006a 0x11cc23f88eb061e 0x29e047817d006a)))) (q (q (q (w 0x9c23980531455 0x23c0be80350176 0x5c41e885a880a7 0x27a405281cb080e) (w 0x162c02184f706ee 0x59434985df0ad6 0x14c29d85b5029e 0xf240538143019e)) (q (w 0x11fc02c83ab0796 0x5f405d803508a2 0x9e0ad8027011e 0x73409f830f11b1) (w 0x56c03089ff025a 0x126201ac1d70176 0x372029c4150252 0x2ec01380530cca))) (q (q (w 0x23e45e80ba80a7 0xe2c0a981e1016d 0x10404f809d072a 0x3445298051001e) (w 0xebc02a83a7019e 0x184012800d025a 0x56c047839f01ba 0x75c05d817d004e)) (q (w 0x934357402580a6 0x10404f809d07c6 0xe9c53b81cd00a2 0x56c03083af00aa) (w 0x23e0eb80bb02fa 0x32409e82930669 0x23c06e80cb082a 0x2ec0be802702b6))))) (q (q (q (q (w 0x4a406e408f8b42 0x14c012808f025a 0xe8a012c0270176 0x94117802502b6) (w 0x8d406d8190811f 0x96012808f013b 0x1fb2047c1750f65 0x92c000409f8166)) (q (w 0x167c1c78290814b 0x29e07b897305ca 0x2ce06783290271 0x4ac10480ff0609) (w 0x19c19688db01ba 0x9c0ad81ab034a 0x75c05d817d004a 0x2de0ad813e80cf))) (q (q (w 0x5f409583d300b1 0x1aaa064c0bb004a 0x23640e6820f0a46 0x23b41d540f58ad6) (w 0x15ec033800f01ea 0xada07ac39f06b6 0xcc40be857b01a2 0x140c2ce41098176)) (q (w 0x14401a83ab05d2 0x3d408482b701a2 0xc3c198839f0192 0x4ac059800f016e) (w 0x56c012817d0176 0x16c029400f80ce 0x49c48e400f801e 0x9c0ad800f01ba)))) (q (q (q (w 0x3e05d817d004a 0x144008827f0199 0x3c40658977007e 0x37402c8089024e) (w 0x19c007806100d2 0x56c0be80bb03ae 0x8ca007c025004e 0x122008c00f020a)) (q (w 0x46007801101b6 0x3c008813b0321 0x11ba007c15b004a 0xa62008c9b702d6) (w 0x9541dd4025829e 0xd625c81cc804f 0xfe07084350695 0x3f2029c2070001))) (q (q (w 0xb0c44440598266 0x19e18b82dc80b7 0xd12034c3130c4d 0x1cfc1bf40898626) (w 0x98c2ee86990f5a 0x1a1c2e780450036 0x12ec30e864f0876 0x2ce04d82dc8037)) (q (w 0x2de0dc82cd0be1 0x1f92064c0e910ad 0x1ec2066c80f08b2 0xfbc34c40d1901e) (w 0x3c604b86c281bb 0x20f40a7861b0341 0x3f63de80f58c26 0x4260c7818d048d))))))))) (q (q (q (q (q (q (q (q (w 0x9e2088c33303c5 0xfc1b441158ae6 0x49e51687da807f 0x2152094c0db0311) (w 0xd5c2de412b842a 0x4fe0c183a28273 0x50e1f483b50ab1 0x54627084e30aa9)) (q (w 0x13120a9c1fd0c4d 0xdb20b2c3e5094a 0x59416885c306c2 0x81416685f682ef) (w 0x17602e849c8343 0x17d20a1c67b0285 0xc9434380af0ada 0x16f42e1835d0692))) (q (q (w 0x20403d83130d12 0xb4c16b83ed07de 0x43c013868f0c26 0xfa408741ab921a) (w 0xc4412d8114821f 0x5941b441b98626 0x1a1c041865b069e 0x72e2e78263029e)) (q (w 0x96c03e808304e1 0x7861b385cf04b2 0x22630d80890285 0x1f0a0f1c6ff1111) (w 0xc54009888901b6 0x36c35b40138dfa 0x36c502802e83d3 0x81e13a8004840b)))) (q (q (q (w 0x1a1c2e785fd026e 0xd64360820503c6 0x1e243b985a901d2 0x441e641e38e76) (w 0x111c25f401182e2 0x1c4413981ac840b 0x90a104c7970f0a 0x21412a80891002)) (q (w 0x1ed43cb87cf1142 0x1e32107c0010ea6 0xe12087c789021e 0x6aa10ac08504aa) (w 0x6ae10a87ad0e7e 0x1d1c3e388d1004d 0x83c08781ab042b 0x43e29e85450002))) (q (q (w 0x83e1af831d1261 0x8be27084e31209 0xf520dcc1b90699 0x1514000808504aa) (w 0x14f408780ef02de 0xd442f881ba81df 0xe14353808106a6 0x43c2f7824e821f)) (q (w 0x43e0fe82d705a6 0x15f2077c54301dd 0x186c08f8315054a 0x3940ab41bb829e) (w 0x1a1c08c87788467 0x92e0c68abc848f 0x1ed4127c085004d 0x9a131c7db0ea6))))) (q (q (q (q (w 0x9963c7873b152e 0x55c404802d00bd 0x3c2133c61d0b96 0x5d421880750f5a) (w 0x112c1b18407081e 0x1a2c26583e3089a 0xb6402440f18c22 0x3c42288479005e)) (q (w 0x17a078c26701ae 0x172c0ab880911ba 0x43c40c42678c3a 0x10c40ba808f0f5a) (w 0x3840738433086a 0x114426583e304ce 0x1a2c0a7861b01de 0x98c2f486010c22))) (q (q (w 0x1b8a047c53d04ca 0x13f402f80e181b6 0xd744c8410f82ae 0x5d60aa83750212) (w 0x52c04280db03b5 0x43c073817500be 0x23c093802f05a6 0xa8407880ed04a2)) (q (w 0x172c0a786930c36 0x98c2f486010c3a 0x3bc2a2800104ca 0x2143de87b6811f) (w 0x55412a837481cf 0x4132808f01ce 0x186c2e586010a8a 0x23e0a7861d0bd2)))) (q (q (q (w 0x18e03186b309a1 0x40c0b9812d0291 0x2d4078c4d1099e 0x56c031800f02c2) (w 0x150c04780ef0a7a 0x36c0dd80f8811f 0x16a43e1842b1122 0x3bc30e88890b96)) (q (w 0x81c3c440f9811e 0x17f42e786870e76 0x624081c13705de 0x248c086410f8f86) (w 0x3b436084510996 0x16a40f18943005e 0x8240a7867b0f12 0x148c04785e90b9a))) (q (q (w 0x14f407c830f0b62 0x4a435b402f81de 0x250c37b870903c2 0xbc47083150026) (w 0x3e418785b10a46 0x3bc047814f0cf6 0x1fc0c1810e8027 0x23c07780630026)) (q (w 0xd3404940138a7a 0x24e37f8209005f 0x3a40c4813f01d9 0x1fc04f82cb0206) (w 0x173400980330126 0x14f40a785e90c36 0x4e2a1808f01de 0x1b7a019c2cb013d)))))) (q (q (q (q (q (w 0x44177809381b6 0x56c03181710066 0x534074816b02ce 0x4c0478171001e) (w 0x5e2008c53d01de 0x4e0ad82951342 0x1402047c315070d 0x443c9409f834e)) (q (w 0x1ec406680ec81df 0xc4453e409f813e 0x20a412c825b01ca 0x9cc39e81e1069a) (w 0x1ec43e9874d0f02 0x18442e3814f0c36 0x1f940d58001013e 0x14fc04fc01101de))) (q (q (w 0x33410a833e819b 0x1d340a940cd8a7e 0x39618987e30fa6 0x1a3c12a890d0622) (w 0xa842a3800101de 0x3e600885e90c02 0x1cf416587fd0371 0x1f4c3a6878104e6)) (q (w 0x18442e3814f0c36 0x1e4c086c7e50207 0x44066809f01f2 0x16f204fc0110f96) (w 0x287c07640cd86ba 0x7e4295851481f3 0x49e00887e4821f 0x1c34094c13503f5)))) (q (q (q (w 0x206419f412d9582 0xc54096814f0c36 0x4d612e81e8825b 0x11c00b82770341) (w 0x6b40c7823d0432 0x172c04785fb1122 0x4de2f485cd0c3a 0x2b0409b81290269)) (q (w 0x142409688890d4e 0x3bc04f8011024e 0x4b60c180628253 0x4fe16c86ed10da) (w 0x1b2c0a2c1850289 0x4fc187886d0352 0x9dc3e982f8827f 0x23c0d68137031e))) (q (q (w 0x17a42e68135023e 0x1a9c44482d705a6 0x222416c86ed025a 0x27c0778129027e) (w 0x443f38011024e 0x9a414b80f8811f 0x15340cf804b0b16 0x138c18b874d0f7a)) (q (w 0x4dc05a807f0442 0x17a42e686930b42 0xb4c16582c303b2 0x169c34b83c11112) (w 0x15ac18b814f0d42 0x1bb429286950fca 0x222435082d90b4e 0x1e4c18b856b029e))))) (q (q (q (q (w 0x23c008809f0fca 0x23e07d85008097 0x1f412d825904e1 0xd5c16a409f86ce) (w 0x1a1c2f481a900e2 0x3be06d86ca80e3 0x1c407cc7cb0dda 0x1f4c3a6878101b2)) (q (w 0x18742e581550d0e 0x236046800080e3 0x12093c3991111 0x162fe85cf0162) (w 0x154a058c0c114d5 0x1b02060c527077a 0x30419240938126 0x59c0b580f88183))) (q (q (w 0x4402580f982de 0x274058823a8097 0x1804084801c8163 0x195c1db84ac8213) (w 0x4b647b822e8253 0x1e2209ac25b068d 0x214c338413787d2 0x189419b83810712)) (q (w 0x4d61638134827f 0x1daa041c0830465 0x1ab4495886f09ee 0x20b40ab4153862e) (w 0x196c31e86611026 0x59e132885482af 0x282c30d82c31031 0x110c40a88730bb6)))) (q (q (q (w 0x1054277829101ae 0x404283e911a6 0x17ca0b9c04b0a8a 0x13cc102417588f6) (w 0x211c29b88e2830b 0x61427a81b3022e 0x1b41f488d304aa 0xde40b982b502ea)) (q (w 0x4042853d0336 0x1a120b9c04b0a8a 0x1d542ac87df0212 0xfa40c2c08504aa) (w 0x59c27b85450002 0x114428541a182e6 0x198443c891106c6 0x61427081090c86))) (q (q (w 0x404283e904aa 0x14f40d0819b0a8a 0x4260b3804b02e6 0x4042822509f9) (w 0x3b430e86410a82 0x15141c941738212 0x203c117826b086a 0x53c33d85a107d2)) (q (w 0xf0428b41a181da 0xbc416787eb073a 0x8bc2298457062e 0x68440788670d3a) (w 0x53c33d865b0c36 0x5cc076812b023e 0x59c08486130ce6 0x16c429b8a448213))))))) (q (q (q (q (q (q (w 0xde403689470f3a 0x13fc0ba411f8336 0x66c2a28001023e 0x1edc3de8854823f) (w 0x291208fc53d023e 0x19e429a851d06f2 0x16c440285771186 0x23843db86290b5e)) (q (w 0x186c433830f062e 0x12c084811f029e 0x11c448c410982ce 0x52c093411f881e) (w 0x1f4c3f383170396 0xe8406041278e9a 0x264c23487e31262 0x405386ed0a82))) (q (q (w 0x114420f825b04b2 0x344044824f0d3a 0x212c2c087d30e9a 0x53c33d865b0c36) (w 0x29e02581090f26 0x187432082250b9d 0x19e41aa85048183 0x49c2a089270b3e)) (q (w 0x11440e082e50182 0x93c000825f01a2 0x29c076874d0fa6 0x1ec4084804b0f26) (w 0x93c42a40a78212 0x1eac3e387470183 0x29e05387cb014e 0xa3a002c0050d0d)))) (q (q (q (w 0x32449a812103aa 0x172c13980e909ce 0x42630885c70c3a 0x49e3eb80f50fd5) (w 0x1e02095c69b0fcd 0x1a9a0a5c74d0212 0x5ce0a7867b0446 0x1ddc3be87370181)) (q (w 0x27c1a781548183 0x5d630e85cb0106 0x151400082550301 0x20418982708343) (w 0xce4013868f0246 0x6a60a7861b026a 0x1eb439f87b310aa 0x59c060853d0342))) (q (q (w 0x6863c980c1814e 0x27c0ba841f0251 0x196c096880f0d3a 0x172c04181bb029e) (w 0x1ec42d080838c3a 0x29c3c081a10e9a 0x1284001409f8182 0x211c296869d0712)) (q (w 0x9542e48157003e 0xc5c2178085030a 0x5743c3882310aa 0x16043bb87730e6e) (w 0xe02580a7013e 0x49a00fc7570105 0x186c127808302a6 0x20e09683e9029e))))) (q (q (q (q (w 0x64c3a887650ead 0x114404140c1831e 0x59c29e880f0182 0x20e025809f0006) (w 0xb1423f831b02a5 0x1a5443784a10dc6 0x1edc13680fd0172 0x20c3d687890e7e)) (q (w 0x27c001814f0c36 0x59401f40038096 0x1e1c18f88230396 0x1ddc3be87730e6e) (w 0x1874320814f0cb6 0x144348368807f 0x4dc10f816502e6 0x196c3c7873b0f32))) (q (q (w 0x422002c0e9029e 0x171c00280c9031a 0x16074801b0c22 0xc5c4a98019010d) (w 0x1edc06480e70242 0x11400287890e7e 0x171c01f893f09ce 0x3b430e86110b96)) (q (w 0x29c02585810006 0x46402e4003813e 0x11b4137837d0e32 0x194c0bb878305b6) (w 0x7640a982590c1e 0x1a540b284a1027e 0x7fc41183170172 0x1cdc0ae8787063e)))) (q (q (q (w 0x16043bb877d0ee6 0x53c33d865b0c36 0x16217861d0c82 0x6e20f80b305f5) (w 0x6c1be811f0ba1 0x59422881350d3a 0x1e3c39d87990642 0x53c32d861b0b02)) (q (w 0x3f200dc005085e 0x7c0a7861b02a6 0xfa4096880f08a2 0x163d880050036) (w 0x3b43c9814b0f61 0x12c04f8003000a 0x63405b4003814e 0x227409082af03aa))) (q (q (w 0xd41ea400584e6 0x51c1b9401b903e 0xd623380dc803f 0x1f40aa804d0201) (w 0x1361998106807f 0x451d805f1041 0x1f60de800080bb 0x2041c20d0001)) (q (w 0x82c0004087838e 0x2de11c85488167 0x73a05cc2490001 0x26c400040dd8472) (w 0x3b60df800081cf 0x207ec9e30001 0x1584000410193da 0x42611c8226820f)))))) (q (q (q (q (q (w 0x208fc2390425 0x8e43484121832a 0x4b611c83188253 0xe209bc7f50001) (w 0x8e411440398472 0x51e4ef8000827f 0x20a5c1e50001 0x8e402e4001834e)) (q (w 0x536007814c80bb 0x28220a9c04b0e55 0x55e2cf859b050a 0x9cc189874d1559) (w 0x4d4486828d0f26 0x1a2c0a7861b0d1e 0x137c2b141658c22 0x1f4c0b2416789ca))) (q (q (w 0xcfc28485a10b02 0x6d4556416582a6 0x9cc18989b30622 0x5d640d87930e9a) (w 0xb1417a81f51559 0x9cc0ba833b058e 0x14243c9874d0fa6 0x186c2d081530b02)) (q (w 0x17a42e6860d029e 0x59419f86110d16 0x640c680cc82cb 0x33649f80c909ce) (w 0x5d637a82370da9 0x1ac0bc89210469 0x24a0bbc2890916 0x1e3c38e8025012e)))) (q (q (q (w 0x11dc0ab40258e76 0x55e29f80028127 0x1f420c2c78d0e3a 0x59c07a873102ae) (w 0x59428486110d16 0x1cc207ac18504e6 0x14fc00181578f7a 0x3d43c981650226)) (q (w 0x44e3de87e681eb 0x64207ac04301e9 0x1ac267418580ea 0x3d4007815b12da) (w 0x59408940f582a6 0x3d607a833f0f26 0x1bcc164820114b1 0x44e0a7861b0e62))) (q (q (w 0x45207ac53d01e9 0xc4c18881d3031a 0x1834444885f1366 0x184434581670bd2) (w 0x6dc157411584e6 0xc38e40eb81d6 0x48c00241658f1a 0x183440980e909ce)) (q (w 0xc3e540058bd2 0x48e02182b30e56 0x1bb4038829510ed 0xa8408a872b0592) (w 0x1bb20c6c1230972 0x1c443b82c90306 0x12e415081150e56 0x1e4c09180f500c6))))) (q (q (q (q (w 0x124066874280e3 0x19c08785710daa 0x17a430688130226 0x158c0b386130ce6) (w 0x12613986110d16 0x1e4a033c04b1125 0x24c0e440cd831a 0x1ec408682c303c2)) (q (w 0xa840c981150e56 0x1844345827302ce 0x1cc418b816c8127 0x32400c8004821b) (w 0x165c3a1810d127e 0x4d402480db0916 0x1834409814f0c36 0x15a42b384070bd2))) (q (q (w 0x1a2c09380930ac6 0x158c03382730c22 0x3d4308868b0126 0x1c43c982730246) (w 0xc3c0a24005819a 0x48c058872a8093 0x3d43f14005800a 0x1c645a82f280cf)) (q (w 0xc4c0818255121a 0x1da4125830f0622 0x1e4c139806703fa 0x18040a7867b0542) (w 0xec2049c0050bd2 0x1e4c03381fd10d6 0x141508093029a 0x9cc0fe812a80cf)))) (q (q (q (w 0x1403387930fc6 0x150c0b2400581ea 0x21540024067800a 0x56c03180288127) (w 0x4600880208163 0x852064c5430009 0x224390409f813e 0x32404f87150e4a)) (q (w 0x442c0814f04aa 0x19c15080050126 0x1ef40d487ea8113 0x1a2c13981670182) (w 0x19c04fc1570c22 0x19e07a80930112 0x9603380250125 0x5d2044c18f0495))) (q (q (w 0xc541898aad0352 0x20643478683058a 0x16040a7861b026a 0x1a2c13981670b42) (w 0x1400880250c22 0x180404480670542 0x92002c0930bd2 0x3d40498005013e)) (q (w 0x149419182f2800b 0x96421806c8023 0x4f421380cb082d 0x2c400240678936) (w 0x6d41d4406d81ea 0x2af4188831301c6 0xce43b480450762 0x18040e6801b03fa)))))))) (q (q (q (q (q (q (w 0x3ac308868b02ce 0x3d42f4860d04e6 0x18c00dc255029a 0x22403680f502b6) (w 0x1404985e90c02 0x24540148004808b 0x1e543cc88c707c6 0x114002814f0cf6)) (q (w 0x12036c09301ea 0x17a430080890036 0x1bba00dc06d0126 0x299c01982c914c2) (w 0x56c07a814f0c36 0x6c0368045000a 0xa8c00f87308037 0x1400d83390ed2))) (q (q (w 0x9cc2f48601008a 0x1b4039809300da 0x17a430685cd000a 0x19ec17940058126) (w 0x1a3c0a782c50646 0x6e3fe8255121a 0x1e41f5850f07ad 0x253a00fc2531286)) (q (w 0x182455e403386b6 0xefc10e4045921a 0x158c2c289db11fa 0xbb433486770362) (w 0x18043458a7b0b86 0xc4c16b861b0cf6 0x53c2f486110622 0x1b612a868f121a)))) (q (q (q (w 0x2434300831100d1 0x1a612a85e90d1e 0x8e0ad8023009d 0x1e4a027c0050f01) (w 0x2434300828d01ca 0x95400285e90d1e 0x42039c53f0566 0x150c0394011851a)) (q (w 0x1cc2a1804280e7 0x4e03980990026 0x1438d80030ef5 0x9541d940038026) (w 0x1c9439083e900e7 0x4c053898280f3 0x1c941f480730006 0x4c00180a70e42))) (q (q (w 0x1a40fe806c8007 0x1ce23b80d280db 0x185c43b802d0d95 0x4c3d8872b0d0e) (w 0x403980d70006 0xc0098153009e 0x50406d817e8003 0xf6c1c181de805b)) (q (w 0x97403b83eb13a6 0x1d343d8802d0d96 0x1604001872b0f26 0x204c2db883910fe) (w 0x4c0a980010bd2 0xb604382ba8003 0x14451b82c30071 0x15c03588ff0996))))) (q (q (q (q (w 0x50400080130a6a 0x99438e40398006 0xe402e404f8026 0x17c0278385021a) (w 0x4001814104aa 0x186c2db884509b2 0xe60098153029e 0x238418a824f0de9)) (q (w 0x13c12a868f02a2 0x21fc42280390112 0x600080130b6e 0x1d201cc55b0d71) (w 0x1bfc16184d103de 0x1460a0868f121a 0x1b2000c8550001 0x1cbc38e87270e2a))) (q (q (w 0x15e000804b000a 0x50402881870da5 0x7740ea824500be 0x9542db88450026) (w 0x7f41768aad121a 0x1a418883150626 0x224347869502a2 0xc0028255009e)) (q (w 0x16dc422887f0b02 0x402b86110d16 0xb4c18881628003 0x23f429484fb14f6) (w 0x215412a891b03fa 0x7342db887f108a 0x1439283330a7a 0x1c5438e80010e5e)))) (q (q (q (w 0x4c02587210e4e 0x14f40a9400382a6 0xd04024828a809f 0x53c30d823505ee) (w 0x95406d804b0002 0x54c001804f10aa 0x211402e88548007 0x54c001804f0b6e)) (q (w 0x2001c04b0026 0x21c15f40138086 0x36c11a404981e6 0xc009804b8282) (w 0x29840bc40138002 0x4001815b03ae 0x13c42a8012809f 0x13c29e801280a3))) (q (q (w 0x184154867e80af 0x29fc06781a304d2 0x6cc4e78a0b0576 0x15c0e681fd157a) (w 0x13c009815b03da 0x5f417280290176 0x2114028800502e2 0x12c00180010b6e)) (q (w 0x60008003009e 0x1eac381880b0f6d 0x1617580008007 0x419881250c65) (w 0x135c29c85b48027 0xcc4319849b1086 0x1a72014c001025e 0xd34257804b841e)))))) (q (q (q (w 0x1f4c38687b10e7a 0x101c21887810fca 0x53c32d861b0936 0x4e2027c6110d16) (w 0x4d4343803f04b2 0x1d343e987b10e7a 0xa1c3c0872b0fca 0x13c08c830112ca)) (q (w 0x17a4409814f0c36 0x400985b71072 0x147c2d940138f96 0xcc451586330936) (w 0x1cf201fc001025e 0xacc009404b8096 0x4e0008053067e 0x4c05d8029007d))) (q (q (w 0x12c1a64013867e 0x1d343e9870d0f62 0x186c3f280350f02 0x44cc814f0cb6) (w 0x44cc80bb0f96 0x1ec2009c0130566 0x26a014c7e7043e 0x23643c087d3026a)) (q (w 0x186c01a87e70b06 0x101c218814f0d42 0xa405a812f0936 0x1f8c3f286110d16) (w 0xacc3e580430002 0x9c33f0026 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,186),(1,76170591704893950937120800),(2,59),(5,98967590600839),(6,1695883),(7,1761313),(8,911161652273603335876816273442),(9,1117019166458953774),(10,963884132261617799),(13,4612172437426868076576),(14,1072086298937728802744458010638),(15,111233499189733038693408785),(16,1116992766300389406),(17,15101190177),(18,9335174026261001994394),(19,3689560502618242146318),(21,136903090692231),(22,828762948696596526),(23,96723363547905143406559264),(24,1008920128266493985),(25,139104932937941),(26,66526963638304),(28,123705326026768),(29,8486430094597690875946),(30,968389382498607239),(33,15436873761),(34,91280651690958680584699936),(36,828762947018874926),(38,8265069139877337235486),(41,102815948431406),(44,1139513522344231051),(45,12415631392),(47,113259361722383),(49,139103926231200),(50,1121499123834839191),(51,7896053228249101320345),(56,7464553188627634115630718217715746),(60,1008919569383030814),(62,100616656707630),(63,123707273224246),(65,129205167022126),(67,100616522227758),(68,20267261987),(69,842273747646120104),(70,79724190687278),(71,8486470648441726771297),(72,9298276029016866521177),(74,1711436585058967581),(75,3689560502618242146321),(76,1277985),(77,309515236545922659105659748386),(78,15100772385),(80,6899911046515666509959),(81,1139547060267384985),(82,792727004046802990),(85,1121499123834781831),(89,102815813951534),(90,138555109376028),(91,128658297176111),(92,11879669806),(93,15033663521),(94,1237139),(95,103366643605651),(97,1139534413333717165),(98,98967590625448),(104,1035941170503155744),(109,15100747921),(110,1035920284480225327),(112,1013423175587446808),(115,842273196212314158),(118,765704855117422638),(119,126458937942032),(120,8634089654073798426781),(124,15435309087),(126,824256598612434990),(127,842273747042107549),(128,968374537145081902),(131,6936818045460759494702),(132,8633918497493259206703),(133,116562259992721),(136,76170591704893951540723742),(139,98967590600871),(142,15089589791726120427526),(143,128654404575279),(144,6899911046514189877294),(148,8633923006042299793455),(150,128655411011631),(154,175925551767584),(155,102816283713582),(157,123707608793245),(159,579418808837617502599097942063),(160,136904298438801),(161,1020098863724765946453566963744),(163,842267148361449518),(164,1053957225595887754),(165,6383339152709354840110),(166,704545),(167,413),(168,24696889392),(170,1288047087694594062),(172,17044175241230),(174,14564114486),(175,767579347320991775760293568543),(180,9150512902143968927776),(184,12214255649),(185,36271353617120579014639648),(187,16711950369),(189,9335169510566679634091),(190,15033630753),(192,6714970653592272502815),(194,1013426478417936417),(196,1013393482733314071),(203,94018043199622),(204,127008090284239),(205,1917155),(206,1657522583018905645),(207,14905419600110310195234),(215,9187320822454533054599),(225,1121523313157791913),(226,1053965465220816927),(235,15033565217),(243,10552573551335520329754),(245,126457662005263),(248,1139523969047036075),(257,17531121683048928624328710),(264,79168595558430),(266,8265069139324829958175),(271,563003285037121565),(279,202316918300751),(280,9335169522660099391665),(282,10470228001),(291,396364598112149526),(295,3689704624953277808671),(299,1360112928807968785),(304,76471457997162163891142791),(318,828762948898177171),(321,100067639189650),(334,9335169522660099432620),(341,129204830715958),(342,11437373169657520111647),(344,9298280535912948850855),(345,1695790),(358,1823976541990764550),(371,1139547609352282265),(379,136349642858526),(386,56826413423925238221193362),(403,2515266397298923014271456770277404),(414,130872971697813208642543630),(415,1925166),(422,1441218405239021600),(424,411077715827796721407849408258558233034758),(425,14942074387581001416719),(434,100067639189658),(436,15052993577442018517068),(437,1117019163707097185),(439,12618608874393092939858),(444,1121523315976364201),(459,1288112508703596558),(463,138553498501153),(466,5571186952628353622030),(469,136354475212833),(476,7600495450966120988702),(481,123159127916625),(482,1139544862050042059),(483,118207701319704),(526,101711335620639),(565,1117015867252736089),(591,111063292403859),(602,1135043459364593742),(618,9298280535913015877799),(619,136355885244595),(627,10551929453568162258970),(632,1121499123901980838),(638,355810211233259542),(652,199018785882147),(655,130305953980587),(656,139100436193426),(665,1139513522277163178),(703,614054529363309102598229131288),(731,424),(733,1666400589724663858),(737,15089887040847405711394),(738,7785300018),(739,3449143),(741,3514655),(743,17594266599438),(746,68722698223645),(752,9298280535913015959719),(756,432),(768,3547439),(774,3547447),(776,420),(780,80273610948638),(782,428),(785,3547457),(792,534855084556336815274632355976),(793,139100771729565),(800,3514703),(803,126453636219014),(807,3514711),(810,8634040110076361064586),(814,3514721),(822,12987052816778924843040),(826,3481963),(828,1053959974777635020),(833,1441182120482701337),(835,17594266632214),(837,3449203),(839,4026916896),(844,53332220182560),(849,968375087236694151),(851,4026925088),(862,14430150810),(921,139104932552885),(928,927821796849270862),(929,1753174),(941,846779546498138282),(945,824256599686324359),(947,14363033675),(950,76170222544830296958304288),(951,927841582420713487),(974,139104932561077),(1019,1117019166458708057),(1022,66524144853024),(1027,68727262240860),(1031,53332220174368),(1033,3547423),(1036,175925618925600),(1049,1139513522008596634),(1058,3481903),(1066,1892398),(1077,126456051720215),(1080,1135035759427665981),(1086,842274297670213779),(1088,842273197286178962),(1092,4026990624),(1093,1135044010866049236),(1095,1049465171444301974),(1098,14429667475),(1101,101167352037399),(1112,130872972157180921396854798),(1117,129206710821018),(1120,1441220603389673501),(1123,1657393389530382383),(1128,1008919572671488015),(1130,1139513521673158810),(1131,1914056233065988110),(1132,68727597785148),(1135,79168863993886),(1138,139104865845465),(1140,14429937811),(1158,3758481440),(1161,118761685926023),(1172,563008783803605040),(1182,10551893412126692425745),(1183,10551929453568162258958),(1187,12683960352),(1190,116010692018355),(1202,9335169522660099391660),(1213,828762946549137542),(1216,1013428126947156118),(1218,75263602025642968384438417),(1226,102816485294234),(1228,139100771664029),(1261,202317388120111),(1264,98967590600734),(1272,435806883542358030672054009992),(1275,128651249950750),(1277,1121530463070388391),(1297,14020088512500315463709),(1301,13557522589),(1305,1139547059328090291),(1306,101167351849095),(1309,79168125919262),(1314,927840490828922958),(1320,126455918198952),(1321,9334831712004035788945),(1323,175925887361056),(1325,968367938397724810),(1335,1040432681274515591),(1348,1135035762783133774),(1363,166029410222094),(1371,842273747645841542),(1374,166029410254886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2501412 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1f9c3d8821f0e19 0x26541b2830c8053 0xb14156403f8002 0xda408e85c30032) (w 0x14a4273893f048e 0x1f4c386886b0a4e 0x204c28b85190f02 0x16dc33a85e90c1a)) (q (w 0x9ec00040198e86 0x13e19580008097 0x2028c3290001 0x4cc00040578106) (w 0x186098800080bb 0x2034c12f0001 0xbfc000406b8606 0x1ce183800080db))) (q (q (w 0x203ac30b0001 0xcc400040778612 0x24e18680008107 0x2029c0530001) (w 0xa04000409f8166 0x2c617e8000814f 0x2059c32f0001 0xc0400040c1865a)) (q (w 0x32e43e80008193 0x2066c7330001 0x1410140cf81ce 0x38e182800081a7) (w 0x2072c9990001 0x284000408b8116 0x39e24f80008143 0x2002c005064d)))) (q (q (q (w 0x42400040eb820e 0x40e515800081eb 0x2083c1210001 0x3fc00041098eb6) (w 0x436094800081ff 0x2087c12d0001 0x23a400040bf817e 0x45609b80008227)) (q (w 0x208ec6330001 0x194000412189e2 0x48e440800080cb 0x2092c5330001) (w 0x4ec00040c38186 0x5600a8000824f 0x2094c9950001 0x57c000412b828e))) (q (q (w 0x4be55b8000825b 0x2098c1af0001 0x235400040ab8156 0x4de13080008267) (w 0x209cc8330001 0x296c4c2400180b2 0xdc06a89f10316 0x1484062811d0172)) (q (w 0x103c0468053019a 0x27c08981971226 0x16619f87e2806f 0x2e604181f10205) (w 0x1b2c01b87670031 0xfa4228817304ba 0x1d343d880d1026a 0x16040a7861b0f02))))) (q (q (q (q (w 0xcfc019805903e6 0x1cac15980130172 0xe6c08140198f96 0xa43f385250a2e) (w 0x1f2c014c5b70cea 0xacc0f980590032 0xb9c52840198086 0x191c0f386ed01da)) (q (w 0x4942f4881301b2 0x464343806100ba 0x1a1a01bc781007e 0x86c353405990d6) (w 0x37c3c040d58432 0x11c06a80d281b3 0x16401b8742808f 0x2ec159803f0232))) (q (q (w 0x3b446f403781ca 0x334084800b061e 0x17403080370c32 0x39409280bb007e) (w 0x1c3c10f87b28017 0x11c01440378fd6 0x1a400587cb006e 0x17a44098155002e)) (q (w 0xfc08c868701b2 0xa408887248053 0x2c159803f00d2 0x10c19f80130032) (w 0xe40780028017 0x22c17087f701a1 0x195408080fb057e 0x21c004809f00a6)))) (q (q (q (w 0xa7415c401386d6 0x1a1c235804c8033 0x40400c80d701e6 0x4c08c806b0192) (w 0x661b5808700a6 0xdc0488a230fc9 0x1a408080b50006 0x1a8400c801300d6)) (q (w 0xacc3e5836b029e 0x1a62009c00b067e 0x1d8c076846b0786 0x4da00cc36b0202) (w 0x25404840298166 0xa405a8003006e 0x24c08080690032 0xdac0a786a100e6))) (q (q (w 0x23c02d82be8033 0x1f9403a8655061e 0x11e11880a4806f 0x1bc04681550421) (w 0xd1a026c5e91026 0x13602680a5049a 0x24202cc14f0c36 0x2d400180fb0baa)) (q (w 0x29402382bf049a 0x1b402c82c3146a 0x12c01b811900d2 0x1c00480870032) (w 0x4c15987cb06d6 0x482001c33f0016 0x27ea003c2e300fa 0x31416f827d053e)))))) (q (q (q (q (q (w 0x4c4095806101d6 0x2c001800700a6 0x186420e897a8027 0x52c1e1876c8033) (w 0x21c08080fd0052 0xc3c00380190156 0x1cc049811500c2 0x4c159800701fe)) (q (w 0x48200cc00b0006 0xc3c44482c30bc2 0x1c04580750266 0x21c161804c8053) (w 0x46402e812f020e 0x4c0a7861b0052 0x2c001801900ca 0x1f9a001c0430f96))) (q (q (w 0x1eb2005c7e50ad6 0x4c40954013845e 0x2432a401980a6 0x14406080c48053) (w 0x2254095403781fe 0x1e041a687e4808f 0x31c30d8077061e 0xfc095849b029e)) (q (w 0x1360bd849c807f 0x1dc13485bb0fcd 0x1f8c3f2802f061e 0x1844345814f0c36) (w 0x1954203840f009a 0x2409180570936 0x2606782b3007e 0xbe24e81490995)))) (q (q (q (w 0xfe2d683c50939 0x1a1c49e80ef0311 0x1ec4395861d0b96 0x46400180518f02) (w 0x2362004c2b30012 0x53439587e5025a 0x3c40c284d280af 0xdbc228800f02b6)) (q (w 0x195424d84070826 0x5340078003019e 0xacc30e864f0012 0x1a404e405b867e) (w 0x24001805b00db 0x11dc1b787428013 0x126c203802f08a2 0xcfc30e864f0566))) (q (q (w 0x16e06780030012 0x16c159811900a1 0xc00481770006 0x9a400585c48013) (w 0x13424d8101080e 0x2e00486bd008e 0x1f41c880370c61 0x11e44c082bf06f6)) (q (w 0xb641e3804901ee 0x1d418788890586 0x3c35e800b0fca 0x2e00480030972) (w 0x1274017851f11c9 0x1b3201bc09f0006 0x36c2bf86d111b2 0x124c0174047820a))))) (q (q (q (q (w 0xbc1aa8678805f 0x1f40628287008e 0x76412c825d0572 0xc44486a70586) (w 0x4bc029800b0542 0x126c0958413017a 0x24075830f013e 0x49c04e402f806e)) (q (w 0xbc024c15b006f 0xa419f82b30006 0xcfc159800b013e 0x126c26b803e8017) (w 0x1bcc46c86ee8053 0xb4c12c825d008e 0x222435382d705b2 0x24c18780290092))) (q (q (w 0xc00587e500ea 0x2e004833f0542 0x22c16f80bd0579 0x1c0298019018a) (w 0x223c44540198012 0x292014c4770d7a 0x127432a80550562 0x22c061822d0052)) (q (w 0x1d404980a700ca 0xc0058019000e 0x1e19f82b30012 0x172c0aa80170d0d) (w 0x35c160400b8c3a 0x4ac043806d0d0e 0x1ac08c800300c2 0x5e004872b000e)))) (q (q (q (w 0xd0c161802d12f5 0x188c00b8073061e 0x17403080090bd2 0x1c001806d000e) (w 0xb0c44d86868033 0x4ba014c08700b2 0x5c08c802900ba 0x2400c872b000e)) (q (w 0x2154003800300da 0x1e09c809c8007 0x1b2a004c0690131 0x211401d8a3b04ae) (w 0x43c09140178b6e 0x1e00380ba8033 0x20c003868f0005 0x7c2003c30f0162))) (q (q (w 0xa0c4a680e71176 0x2592003c00700ee 0xa64a385b10456 0x18c08f8a530175) (w 0xc003802902b6 0x8401181d6800f 0x5c42286cb04ae 0x7cc00380030b6e)) (q (w 0x9540f58242800f 0x14fc2db8845002f 0x8e0f980030043 0xa63f287fd0f01) (w 0x1f8c3c080570fcd 0xc01486110b8e 0x24a003c0070046 0x3e43954023929a))))))) (q (q (q (q (q (q (w 0x1c011849a8053 0xc29f8016800f 0x38c05483508047 0x4d401181f3047e) (w 0x2434146830f0c36 0x17a400e80810d1e 0x5442db88450112 0xc0a7867b04aa)) (q (w 0x8e12a81810556 0x4fa016c72b0006 0x34012810b0082 0x5c37686cb0066) (w 0x74037809703e6 0x16dc42280890bd2 0x1a0c33d825502a2 0x5e001814f0c36))) (q (q (w 0x96337819d033d 0x5c07180a9059a 0x186c0038581026a 0x1a3c486828d061e) (w 0x7403d8081005a 0x16dc42280890bd2 0x53c33d825502a2 0x5e39587810006)) (q (w 0x1f9a00ec0230e55 0x224011c7e30022 0x19ec12a868f121a 0x742db8845029e) (w 0x1c00180170b02 0x760418066802f 0x56c0be800f0176 0x504386402d82ee)))) (q (q (q (w 0x5840b586cb0f96 0x1c00b872b02de 0x4a40f98020800f 0x1f9200bc003000e) (w 0xb2c18780230f3a 0x1d3412a868f1032 0x1e040a7867b0c36 0x1e0038003002e)) (q (w 0x1a00bc8d70b6d 0xa9c1a840078052 0x295c12a8135058a 0x1d343e980219032) (w 0x16dc422814f0c36 0x46434380030016 0x1c08c868701b2 0x82005c7810e56))) (q (q (w 0x1a1c06f85430f5a 0x53c30d80850102 0x862f486010112 0x46c07180b90e05) (w 0x1e7401283530152 0x1a3c09a82c5061e 0x1eb40b488190ffa 0x53c33d861b010a)) (q (w 0x4642f486010112 0xc00580210a86 0x17a43008aa68043 0xa9c40c40238006) (w 0x173c0a7861b0046 0x8601080238006 0x7dc06d81430e49 0x7c36a82430d72))))) (q (q (q (q (w 0x1c5434182550ffa 0x53c33d861b0006 0x187432085e90c02 0x1c82012c0210e5a) (w 0x8400580250a86 0x36c1dc88d0804b 0x186c34182550daa 0x1c84001805f029e)) (q (w 0x2c2a18021004a 0x1df439b80268043 0x8438d80258006 0x9c2a1876e804f) (w 0x14f400580030042 0x14f400540218016 0x1edc544801a804f 0x8401180850e7e))) (q (q (w 0x6a011c0270006 0x9c38a800313ee 0x150c01180210e62 0x1dbc012401b8016) (w 0x8e00d871b0006 0x9603f88c10df9 0x4427d809b0cd9 0x206434789db07de)) (q (w 0x187432e8255118e 0x53c33d85e90c46 0x1df439b877b0a4a 0x1e1c0ae81990e86) (w 0x188c01380250f06 0x843c380030bd2 0x2e00d800b0046 0x13f200dc2e30385)))) (q (q (q (w 0x8604285e9067a 0x843d8402384aa 0x14f4005800304aa 0x9605082be8043) (w 0x1caa013c24f0f61 0x1c2010c53d0042 0x4843ce8117042e 0x19ec161830f051a)) (q (w 0x1cfc0a7890d0d1e 0x160405b83790046 0x2c01082550336 0x69400040298006) (w 0x43402589648003 0x29bc06587410002 0xb64161830f0dc6 0x8c3da890d0d1e))) (q (q (w 0x4c04480268003 0x53c10a86010cf6 0x2c01480010bd2 0x42000c0210006) (w 0x53c486868f0cf6 0x1edc12a87b30023 0x4e00580230e7e 0x160400080210006)) (q (w 0x201c16b809a804f 0x1ecc486868f006a 0x1edc3d587b5096a 0x9c01187ad0e7e) (w 0x401080030016 0x2141d282c08003 0x13c522811704aa 0x30c045810d061e)))))) (q (q (q (q (q (w 0x204c1cb88b0804f 0x6c01380128053 0x160400080210006 0x8400180b70016) (w 0x1b0c16c80e08027 0x1cfc3da8097121a 0xc00580230f5a 0x1e4000c0130002)) (q (w 0x3344f040138006 0x4439840238186 0x1c542c0801b0046 0x412a80210e5a) (w 0x46009800b0006 0x19ec17b801f0071 0x53c48686010c82 0x4c00885e90c3a))) (q (q (w 0x4010872d0e42 0xc01080b70006 0x2b405785c48003 0x17a412a80288023) (w 0x46c00886868027 0x74410d8351000a 0x27ec06e8abd0ad2 0xb0c14681210366)) (q (w 0x224486868f04aa 0x276a002c5e90c02 0x20400284e109c6 0xc2d085430026) (w 0x40a7867b0056 0x150c00040058016 0x48426a80dc8023 0xac001890d0586)))) (q (q (q (w 0x2c00080050022 0x3409780f4800b 0x2fc02240138006 0xc3c03981f3032e) (w 0x3409780030d1e 0x2c00085e90c02 0x28cc2868870801b 0x1f942c280ff13b6)) (q (w 0x9042b3856503e6 0xaf40d281b304d2 0xb0c18780250d46 0x1804486868f04aa) (w 0x1844345867b0bd2 0x5401e840701f6 0x4429f800d029e 0x1400580010006))) (q (q (w 0x4008872a8003 0xb403480ba8003 0x1a400e400582ee 0x28c09382348017) (w 0x5f2006c00102b6 0x56c00680bb0016 0x40028001001e 0x5c0f98018800b)) (q (w 0xdc05d88d100d2 0x14f40b7815b04aa 0x1ec2005c0030002 0x5c40748159010a) (w 0x4640018001029a 0x712005c00b000e 0xc3c1d588d90a7a 0x7cc07f80750036))))) (q (q (q (w 0xe7c4688255002e 0x2401b816f0176 0x2c000815b000a 0x27402140098006) (w 0x10c09380090002 0x26004800102b6 0xc4009400b8a86 0x1a400580070a7e)) (q (w 0x1e00480010176 0x56c0938001013a 0x1cb2003c0070002 0x1439889290a7a) (w 0xc00382550e4a 0xe2a180070e42 0xe00180430001 0x180490001))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h51 h55 h56 h57 h59 h61 h79 h95 h96 h97 h109 h110 h111 h119 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u120 := (R u56 Z2859 56)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2501412 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1043,(R Z2058 u120 120),Z3543⟩,⟨Z317,Z1273,Z2261,Z3829⟩,⟨(R Z563 u79 79),Z1481,Z2682,Z3947⟩,⟨Z814,(R u34 Z1801 34),Z3071,(R Z4044 u51 51)⟩⟩,⟨⟨(R u65 Z116 65),(R u18 Z1089 18),(R u34 Z2134 34),Z3618⟩,⟨Z402,Z1341,Z2341,Z3873⟩,⟨Z630,(R u32 Z1514 32),(R Z2751 u125 125),(R Z3969 u79 79)⟩,⟨(R u82 Z902 82),(R Z1877 u45 45),Z3177,(R Z4091 u51 51)⟩⟩,⟨⟨Z185,(R (R Z1151 u31 31) u55 55),Z2198,Z3686⟩,⟨(R u65 Z447 65),(R (R Z1393 u95 95) u123 123),(R Z2456 u64 64),Z3902⟩,⟨(R Z722 u110 110),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u127 (R u119 Z2847 119) 127),Z3994⟩,⟨Z951,(R u34 Z1922 34),Z3327,Z4119⟩⟩,⟨⟨Z275,Z1214,Z2235,Z3764⟩,⟨Z525,Z1428,(R u34 (R u18 Z2557 18) 34),Z3926⟩,⟨(R u32 Z780 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4022⟩,⟨(R u82 Z997 82),(R Z2006 u111 111),Z3467,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1057,(R u57 Z2067 57),Z3575⟩,⟨Z329,(R u18 Z1290 18),Z2267,Z3835⟩,⟨Z595,(R (R Z1496 u95 95) u125 125),Z2700,Z3953⟩,⟨(R (R Z824 u79 79) u96 96),(R u34 Z1813 34),Z3091,Z4053⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1108 82),(R u98 Z2157 98),Z3633⟩,⟨Z406,(R (R Z1363 u31 31) u59 59),Z2345,Z3881⟩,⟨(R u109 Z651 109),Z1532,(R u56 Z2757 56),(R Z3974 u79 79)⟩,⟨(R u82 Z909 82),Z1888,(R (R Z3200 u61 61) u64 64),Z4103⟩⟩,⟨⟨(R u1 Z207 1),(R u119 Z1159 119),(R (R Z2217 u111 111) u123 123),Z3706⟩,⟨Z455,(R u32 Z1400 32),Z2479,Z3911⟩,⟨Z729,(R u34 (R u1 Z1663 1) 34),(R (R u119 Z2855 119) u120 120),Z4000⟩,⟨Z961,(R u98 Z1943 98),Z3335,Z4134⟩⟩,⟨⟨Z288,Z1235,Z2241,Z3774⟩,⟨Z531,Z1440,(R u98 (R u82 Z2583 82) 98),Z3932⟩,⟨Z784,(R Z1770 u51 51),Z2965,Z4027⟩,⟨(R u82 Z1007 82),(R u56 Z2019 56),Z3493,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1070,Z2094,Z3589⟩,⟨(R Z347 u79 79),(R u82 Z1316 82),Z2271,Z3854⟩,⟨Z613,(R u32 Z1501 32),Z2719,Z3959⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1829 98),(R (R Z3096 u59 59) u64 64),Z4058⟩⟩,⟨⟨Z139,(R u82 Z1115 82),Z2172,Z3644⟩,⟨(R u1 Z423 1),Z1369,(R u63 Z2392 63),Z3885⟩,⟨(R u109 Z663 109),Z1536,Z2778,(R Z3980 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1901 u97 97),(R (R (R Z3227 u110 110) u125 125) u128 128),(R Z4108 u51 51)⟩⟩,⟨⟨(R u65 Z227 65),(R u32 Z1187 32),Z2223,Z3724⟩,⟨Z498,(R u32 Z1406 32),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3917⟩,⟨(R Z745 u31 31),(R u34 Z1719 34),(R u56 Z2878 56),Z4007⟩,⟨Z970,Z1958,Z3385,Z4140⟩⟩,⟨⟨Z302,Z1247,Z2252,Z3800⟩,⟨Z542,Z1455,Z2630,Z3938⟩,⟨(R u32 Z789 32),Z1781,(R u57 Z2972 57),Z4033⟩,⟨Z1021,(R u56 Z2031 56),Z3505,Z1021⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1077 18),Z2117,Z3613⟩,⟨Z395,(R u82 Z1325 82),(R (R (R u109 Z2324 109) u110 110) u111 111),Z3862⟩,⟨Z618,Z1509,(R (R Z2726 u55 55) u61 61),(R Z3963 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1850,(R (R Z3119 u123 123) u128 128),Z4064⟩⟩,⟨⟨Z174,Z1129,(R Z2191 u59 59),Z3665⟩,⟨(R u65 Z440 65),(R Z1388 u95 95),Z2435,(R Z3897 u79 79)⟩,⟨Z718,(R u32 Z1617 32),(R Z2800 u120 120),Z3984⟩,⟨(R Z940 u51 51),(R u34 Z1911 34),Z3317,Z4115⟩⟩,⟨⟨(R u65 Z238 65),(R u56 (R u32 Z1197 32) 56),Z2229,Z3756⟩,⟨Z518,(R u32 Z1413 32),(R (R Z2538 u97 97) u121 121),Z3921⟩,⟨(R Z750 u31 31),(R u98 Z1737 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4016⟩,⟨(R u18 Z981 18),(R Z1983 u55 55),Z3445,Z4144⟩⟩,⟨⟨Z310,Z1256,Z2256,Z3823⟩,⟨Z554,(R (R Z1471 u31 31) u61 61),(R u56 Z2664 56),Z3942⟩,⟨(R u32 Z794 32),(R Z1794 u97 97),Z3007,Z4039⟩,⟨Z1032,Z2044,Z3536,Z1032⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1044,(R Z2060 u120 120),Z3559⟩,⟨Z318,(R Z1285 u121 121),Z2262,Z3830⟩,⟨(R Z564 u79 79),Z1490,Z2693,Z3949⟩,⟨Z816,(R u34 Z1802 34),Z3085,Z4045⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z1094 18),(R u98 Z2145 98),Z3619⟩,⟨Z403,Z1343,Z2342,Z3874⟩,⟨Z632,(R u32 Z1515 32),Z2753,(R Z3970 u79 79)⟩,⟨(R u82 Z903 82),(R u109 Z1880 109),Z3197,Z4093⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1153 u31 31) u55 55),Z2200,Z3688⟩,⟨(R u65 Z449 65),Z1394,(R Z2458 u64 64),Z3906⟩,⟨(R Z723 u110 110),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u127 (R u119 Z2849 119) 127),Z3995⟩,⟨Z952,(R u98 Z1932 98),Z3328,Z4122⟩⟩,⟨⟨Z281,(R (R Z1230 u96 96) u120 120),Z2236,Z3765⟩,⟨Z528,Z1429,(R u34 (R u18 Z2560 18) 34),Z3928⟩,⟨Z781,Z1746,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4023⟩,⟨(R u82 Z998 82),Z2011,Z3488,(R Z4153 u51 51)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1063,(R u57 Z2080 57),Z3577⟩,⟨Z330,(R u18 Z1293 18),Z2268,Z3837⟩,⟨Z597,(R (R Z1497 u95 95) u125 125),Z2706,Z3954⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1826 98),(R (R Z3092 u59 59) u64 64),Z4054⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1109 82),(R u98 Z2158 98),Z3635⟩,⟨(R u1 Z417 1),(R (R Z1364 u31 31) u59 59),(R Z2351 u45 45),Z3882⟩,⟨Z652,Z1533,Z2762,(R (R Z3975 u51 51) u79 79)⟩,⟨(R u82 Z910 82),(R u109 Z1892 109),(R (R Z3201 u61 61) u64 64),Z4105⟩⟩,⟨⟨(R u1 Z211 1),(R Z1176 u95 95),(R (R Z2219 u111 111) u123 123),Z3716⟩,⟨Z486,(R u32 Z1401 32),(R (R (R Z2482 u110 110) u111 111) u128 128),(R Z3912 u51 51)⟩,⟨Z735,(R u34 (R u1 Z1666 1) 34),(R u56 Z2871 56),Z4002⟩,⟨Z963,(R u98 Z1944 98),Z3337,(R Z4135 u51 51)⟩⟩,⟨⟨(R Z296 u66 66),Z1236,Z2242,Z3793⟩,⟨Z532,Z1447,(R u98 (R u82 Z2586 82) 98),Z3933⟩,⟨(R u32 Z785 32),Z1777,(R u57 Z2966 57),(R Z4028 u51 51)⟩,⟨(R u82 Z1009 82),(R u56 Z2021 56),Z3495,Z4161⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1071,(R u109 Z2097 109),Z3591⟩,⟨Z377,(R u82 Z1319 82),Z2273,Z3858⟩,⟨Z615,(R u32 Z1502 32),(R (R Z2721 u55 55) u61 61),Z3960⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1836 98),Z3111,(R Z4059 u51 51)⟩⟩,⟨⟨Z158,(R u82 Z1119 82),Z2174,Z3649⟩,⟨(R u1 Z424 1),Z1370,(R u63 Z2399 63),Z3886⟩,⟨(R u109 Z664 109),Z1546,Z2787,Z3981⟩,⟨Z917,Z1905,(R (R Z3228 u110 110) u125 125),Z4109⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1190 32),Z2224,Z3726⟩,⟨(R Z509 u66 66),(R u32 Z1407 32),(R (R Z2486 u111 111) u128 128),Z3918⟩,⟨(R Z747 u31 31),(R u34 (R Z1729 u2 2) 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4013⟩,⟨(R u18 Z971 18),Z1965,Z3397,(R Z4141 u51 51)⟩⟩,⟨⟨Z305,(R u57 Z1248 57),Z2253,Z3803⟩,⟨Z546,(R Z1468 u31 31),(R u119 Z2639 119),Z3939⟩,⟨Z790,Z1789,Z2991,Z4034⟩,⟨Z1023,Z2039,Z3519,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1081 18),(R u34 Z2122 34),Z3614⟩,⟨Z399,(R u82 Z1328 82),(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3864⟩,⟨Z619,Z1510,(R u119 Z2729 119),(R Z3964 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1852,(R (R Z3120 u123 123) u128 128),Z4079⟩⟩,⟨⟨Z175,Z1130,(R Z2193 u59 59),Z3670⟩,⟨(R u65 Z441 65),(R (R Z1389 u95 95) u123 123),Z2446,Z3899⟩,⟨(R Z719 u110 110),(R u32 Z1618 32),(R Z2802 u120 120),Z3985⟩,⟨(R Z941 u51 51),(R u34 Z1912 34),Z3318,Z4116⟩⟩,⟨⟨(R u65 Z239 65),(R u56 (R u32 Z1200 32) 56),Z2230,Z3758⟩,⟨Z519,Z1418,(R (R Z2539 u97 97) u121 121),Z3922⟩,⟨Z777,(R u98 Z1739 98),(R (R u56 Z2885 56) u64 64),Z4017⟩,⟨(R u18 Z983 18),(R Z1984 u55 55),Z3460,Z4149⟩⟩,⟨⟨Z314,Z1262,Z2257,Z3826⟩,⟨Z558,(R (R Z1473 u31 31) u61 61),(R u56 Z2665 56),Z3943⟩,⟨Z795,(R Z1795 u97 97),(R Z3012 u121 121),Z4041⟩,⟨Z1037,Z2046,Z3538,Z1037⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1046,(R Z2063 u120 120),Z3572⟩,⟨Z320,(R Z1286 u121 121),Z2265,Z3832⟩,⟨Z565,(R Z1494 u95 95),(R Z2696 u120 120),Z3950⟩,⟨Z818,(R u34 Z1810 34),Z3086,Z4048⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1103 82),(R u98 Z2151 98),Z3620⟩,⟨Z404,Z1344,Z2343,Z3875⟩,⟨(R Z643 u45 45),(R u32 Z1516 32),(R u56 Z2755 56),(R Z3972 u79 79)⟩,⟨(R u82 Z906 82),(R u109 Z1886 109),(R (R Z3198 u61 61) u64 64),Z4099⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1154 u31 31) u55 55),Z2205,Z3697⟩,⟨(R u65 Z450 65),(R u32 Z1395 32),(R Z2459 u64 64),Z3907⟩,⟨Z725,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u127 (R u119 Z2850 119) 127),Z3996⟩,⟨Z953,(R u98 Z1937 98),Z3331,Z4123⟩⟩,⟨⟨Z282,(R (R Z1232 u96 96) u120 120),Z2239,Z3771⟩,⟨Z529,Z1430,(R u34 (R u18 Z2561 18) 34),Z3929⟩,⟨Z782,Z1751,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4025⟩,⟨(R u82 Z999 82),Z2013,Z3489,(R Z4156 u51 51)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1064,(R Z2086 u45 45),Z3579⟩,⟨Z332,(R u18 Z1299 18),Z2269,Z3841⟩,⟨Z598,(R (R Z1499 u95 95) u125 125),Z2707,(R Z3955 u51 51)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1827 98),(R (R Z3093 u59 59) u64 64),Z4056⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1113 82),(R u98 Z2163 98),Z3639⟩,⟨(R u1 Z420 1),(R (R Z1366 u31 31) u59 59),(R Z2354 u45 45),Z3883⟩,⟨(R u109 Z653 109),Z1534,(R u56 Z2767 56),(R Z3976 u79 79)⟩,⟨(R u82 Z912 82),(R u109 Z1893 109),(R (R (R Z3224 u110 110) u125 125) u128 128),Z4106⟩⟩,⟨⟨(R u1 Z212 1),Z1182,(R (R Z2221 u111 111) u123 123),Z3719⟩,⟨Z489,Z1403,(R (R Z2483 u110 110) u111 111),Z3913⟩,⟨Z737,(R u34 (R u1 Z1668 1) 34),(R u56 Z2872 56),(R Z4005 u51 51)⟩,⟨Z964,(R u98 Z1950 98),Z3339,Z4136⟩⟩,⟨⟨(R Z298 u66 66),(R u57 Z1239 57),Z2247,Z3794⟩,⟨Z534,Z1452,(R u98 (R u82 Z2587 82) 98),(R Z3934 u51 51)⟩,⟨Z786,Z1779,(R u57 Z2968 57),Z4029⟩,⟨(R u82 Z1011 82),(R u56 Z2025 56),Z3496,Z4167⟩⟩⟩,⟨⟨⟨Z88,Z1072,(R u109 Z2103 109),Z3596⟩,⟨Z378,(R u82 Z1322 82),(R u109 Z2320 109),Z3860⟩,⟨Z616,(R u32 Z1503 32),(R (R Z2722 u55 55) u61 61),(R Z3961 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1837 98),Z3117,Z4060⟩⟩,⟨⟨Z172,(R u82 Z1120 82),Z2179,Z3651⟩,⟨(R u1 Z426 1),Z1375,(R u63 Z2401 63),Z3895⟩,⟨(R Z665 u79 79),(R Z1548 u96 96),Z2788,Z3982⟩,⟨Z922,(R u34 Z1906 34),(R (R Z3229 u110 110) u128 128),Z4112⟩⟩,⟨⟨(R u65 Z233 65),(R u56 (R u32 Z1191 32) 56),Z2226,Z3745⟩,⟨(R Z510 u66 66),(R u32 Z1411 32),(R (R Z2487 u110 110) u128 128),(R Z3919 u79 79)⟩,⟨(R Z748 u31 31),(R u98 Z1735 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4014⟩,⟨(R u18 Z972 18),(R Z1979 u55 55),Z3399,(R Z4142 u51 51)⟩⟩,⟨⟨Z308,(R u57 Z1251 57),Z2254,Z3806⟩,⟨Z547,(R (R Z1469 u31 31) u61 61),(R Z2644 u123 123),(R Z3940 u79 79)⟩,⟨(R u32 Z791 32),Z1790,Z3003,Z4036⟩,⟨Z1025,Z2041,Z3521,Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1083 18),(R u34 Z2125 34),Z3616⟩,⟨Z400,(R u82 Z1329 82),(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3866⟩,⟨Z620,(R u32 Z1512 32),Z2732,(R Z3965 u79 79)⟩,⟨(R u18 Z890 18),Z1855,(R Z3121 u123 123),Z4081⟩⟩,⟨⟨Z176,Z1132,(R Z2195 u59 59),Z3680⟩,⟨(R u65 Z443 65),(R (R Z1390 u95 95) u123 123),Z2448,Z3900⟩,⟨(R Z720 u110 110),(R u32 Z1620 32),(R u127 (R u119 Z2843 119) 127),Z3986⟩,⟨Z948,(R u34 Z1916 34),Z3321,Z4117⟩⟩,⟨⟨Z249,(R u56 (R u32 Z1202 32) 56),Z2231,Z3762⟩,⟨Z522,Z1423,Z2541,Z3923⟩,⟨Z778,(R u98 Z1740 98),(R u57 Z2920 57),Z4018⟩,⟨(R u18 Z984 18),Z1985,Z3463,Z4150⟩⟩,⟨⟨Z315,Z1264,Z2258,Z3827⟩,⟨(R Z560 u79 79),Z1478,(R Z2671 u51 51),Z3944⟩,⟨(R u32 Z796 32),Z1799,(R Z3015 u121 121),Z4042⟩,⟨Z1038,Z2052,Z3539,Z1038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1051,Z2064,Z3574⟩,⟨Z323,Z1288,Z2266,Z3833⟩,⟨Z572,(R (R Z1495 u95 95) u125 125),(R Z2699 u120 120),Z3952⟩,⟨Z821,(R u34 Z1811 34),Z3087,Z4049⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1107 82),(R u98 Z2152 98),Z3632⟩,⟨Z405,Z1349,Z2344,Z3880⟩,⟨Z650,Z1525,(R u56 Z2756 56),(R Z3973 u79 79)⟩,⟨(R u82 Z907 82),(R u109 Z1887 109),(R (R Z3199 u61 61) u64 64),Z4101⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1155 u31 31) u55 55),Z2211,Z3704⟩,⟨(R u65 Z452 65),(R u32 Z1399 32),(R Z2460 u64 64),Z3909⟩,⟨Z726,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u127 (R u119 Z2852 119) 127),Z3999⟩,⟨Z960,(R u98 Z1938 98),Z3333,Z4133⟩⟩,⟨⟨Z287,(R (R Z1233 u96 96) u120 120),Z2240,Z3773⟩,⟨Z530,Z1436,(R u98 (R u82 Z2577 82) 98),Z3931⟩,⟨(R u32 Z783 32),Z1764,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4026⟩,⟨(R u82 Z1000 82),Z2016,Z3491,(R Z4157 u51 51)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1069,(R u109 Z2091 109),Z3582⟩,⟨Z333,(R u18 Z1303 18),Z2270,Z3849⟩,⟨Z612,Z1500,Z2710,Z3956⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1828 98),(R (R Z3094 u59 59) u64 64),Z4057⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1114 82),Z2170,Z3641⟩,⟨(R u1 Z421 1),(R (R Z1367 u31 31) u59 59),(R u63 Z2390 63),Z3884⟩,⟨(R u109 Z654 109),Z1535,(R u56 Z2768 56),(R Z3979 u79 79)⟩,⟨(R u82 Z914 82),(R u109 Z1898 109),(R (R (R Z3226 u110 110) u125 125) u128 128),Z4107⟩⟩,⟨⟨(R u65 Z221 65),(R u32 Z1184 32),(R (R Z2222 u111 111) u123 123),Z3722⟩,⟨Z497,Z1404,(R (R (R Z2484 u110 110) u111 111) u128 128),Z3916⟩,⟨Z742,(R u34 (R u1 Z1669 1) 34),(R u56 Z2875 56),(R Z4006 u51 51)⟩,⟨Z966,(R Z1955 u110 110),Z3341,Z4139⟩⟩,⟨⟨Z300,(R u57 Z1242 57),Z2250,Z3799⟩,⟨Z541,Z1453,(R u119 Z2627 119),Z3935⟩,⟨(R u32 Z787 32),Z1780,(R u57 Z2969 57),Z4032⟩,⟨(R u82 Z1012 82),(R u56 Z2028 56),Z3498,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1076,(R (R Z2114 u97 97) u121 121),Z3602⟩,⟨Z379,(R u82 Z1323 82),(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3861⟩,⟨Z617,(R u32 Z1504 32),(R (R Z2724 u55 55) u61 61),(R Z3962 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1839 98),(R (R Z3118 u123 123) u128 128),Z4063⟩⟩,⟨⟨Z173,(R u82 Z1121 82),Z2185,Z3663⟩,⟨(R u65 Z434 65),Z1381,(R u63 Z2402 63),Z3896⟩,⟨Z671,(R Z1552 u96 96),Z2799,Z3983⟩,⟨Z934,(R u34 Z1910 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4113⟩⟩,⟨⟨(R u65 Z237 65),(R u56 Z1192 56),Z2228,Z3749⟩,⟨Z512,(R u32 Z1412 32),(R Z2511 u51 51),Z3920⟩,⟨(R Z749 u31 31),(R u98 Z1736 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4015⟩,⟨(R u18 Z974 18),(R Z1982 u55 55),Z3428,Z4143⟩⟩,⟨⟨Z309,(R u57 Z1254 57),Z2255,Z3817⟩,⟨Z548,(R (R Z1470 u31 31) u61 61),Z2647,Z3941⟩,⟨(R u32 Z793 32),Z1792,Z3004,Z4038⟩,⟨Z1027,Z2042,Z3524,Z1027⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1087 18),(R u34 Z2128 34),Z3617⟩,⟨Z401,(R u82 Z1332 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3868⟩,⟨Z621,(R u32 Z1513 32),Z2736,(R Z3967 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1874 u45 45),(R (R Z3122 u123 123) u128 128),Z4088⟩⟩,⟨⟨Z184,Z1141,(R Z2196 u59 59),Z3684⟩,⟨(R u65 Z446 65),(R (R Z1392 u95 95) u123 123),Z2453,Z3901⟩,⟨(R Z721 u110 110),(R u32 Z1623 32),(R u127 (R u119 Z2846 119) 127),Z3993⟩,⟨Z949,(R u34 Z1917 34),Z3325,(R Z4118 u51 51)⟩⟩,⟨⟨Z261,Z1211,Z2233,Z3763⟩,⟨Z524,Z1424,(R u34 (R u18 Z2551 18) 34),Z3924⟩,⟨Z779,(R u98 Z1742 98),(R u57 Z2921 57),Z4020⟩,⟨(R u18 Z985 18),(R u119 Z1987 119),Z3465,Z4151⟩⟩,⟨⟨Z316,Z1267,Z2259,Z3828⟩,⟨(R Z561 u79 79),Z1479,Z2681,Z3945⟩,⟨(R u32 Z797 32),(R u34 Z1800 34),(R Z3016 u121 121),Z4043⟩,⟨Z1039,Z2055,Z3540,Z1039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
