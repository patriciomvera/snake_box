import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2394478 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3441021) (lf 90119) (lf 90119)) (lf 4362346513) (lf 35737953509409) (lf 66528037642343)) (node (node (lf 43433863553039) (lf 15369224222) (lf 43433863553039) (lf 43433863553039)) (lf 3154468875) (lf 8560262142083443769480) (lf 203416228479026)) (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 1080978823360118984) (lf 3244315)) (node (lf 1946378259) (lf 66524279136309) (lf 136903762043033) (lf 3424585))) (node (node (node (lf 9740061028098951421958) (lf 100065222246416) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 1482921) (lf 598083) (lf 136905372803273)) (node (node (lf 96217938911371) (lf 1335397) (lf 96217938911371) (lf 96217938911371)) (lf 11879686315) (lf 5436448781) (lf 66527500640313)) (node (lf 47830836387863) (lf 3691421747) (lf 7852433491) (lf 3260709)) (node (lf 85837127663781805736280084) (lf 106115288719541) (lf 761941) (lf 3490135))) (node (node (node (lf 9597722763) (lf 105563317338136) (lf 9597722763) (lf 9597722763)) (lf 88859811120682653817520134) (lf 47834057990151) (lf 7584194605)) (node (node (lf 114908697059469) (lf 136351119769646) (lf 114908697059469) (lf 114908697059469)) (lf 1360113478899384334) (lf 12322848423588720623686) (lf 208914994790492)) (node (lf 118208171548823) (lf 7852236853) (lf 48934106587207) (lf 3408183)) (node (lf 52229017165851) (lf 7084382990303170461848) (lf 6241787937) (lf 3211625))) (node (node (node (lf 112710479093899) (lf 113260167282716) (lf 112710479093899) (lf 112710479093899)) (lf 7046766601) (lf 7047028807) (lf 1657386792527724592)) (node (node (lf 1812127763) (lf 131954281152576) (lf 1812127763) (lf 1812127763)) (lf 62125695688745) (lf 62127843434569) (lf 3514795)) (node (lf 84122774184073) (lf 1396146674501828646) (lf 1777753) (lf 3375425)) (node (lf 2214846493) (lf 499765) (lf 1908965) (lf 3359091)))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (lf 352291) (lf 1441187618644951072) (lf 66527500754985)) (node (node (lf 25840603750407) (lf 11677319203) (lf 25840603750407) (lf 25840603750407)) (lf 96218878664843) (lf 12175202411205714526218) (lf 8121131061)) (node (node (lf 99516339626131) (lf 15436914790) (lf 99516339626131) (lf 99516339626131)) (lf 106114751766673) (lf 1080978823225868432) (lf 3490077)) (node (lf 10404098780955983101962) (lf 66524279136297) (lf 977398781112287384) (lf 3359055))) (node (node (node (lf 110512261243017) (lf 117657408552976) (lf 110512261243017) (lf 110512261243017)) (lf 1876149) (lf 11953940565911115726914) (lf 9150634525732254580904)) (node (node (lf 783713206245908618) (lf 16107462768) (lf 783713206245908618) (lf 783713206245908618)) (lf 11879686285) (lf 15906480331) (lf 1693419987324829752)) (node (lf 47832446984211) (lf 3691405331) (lf 7852433429) (lf 3211559)) (node (lf 103914386137229) (lf 106115288719513) (lf 761885) (lf 3375457))) (node (node (node (lf 11476787339) (lf 10201374744) (lf 11476787339) (lf 11476787339)) (lf 127005875364007) (lf 98531217785703672605851654) (lf 7584194605)) (node (node (lf 97316510998665) (lf 117659958689846) (lf 97316510998665) (lf 97316510998665)) (lf 97318524477583) (lf 114912858300615) (lf 3129438)) (node (lf 118209782145171) (lf 16443154611) (lf 12617996333166656897046) (lf 3522871)) (node (lf 10551960966121102983182) (lf 4094058523) (lf 1585318752055590944) (lf 3391851))) (node (node (node (lf 112711552966797) (lf 126454307012636) (lf 112711552966797) (lf 112711552966797)) (lf 15637749927) (lf 5973286921) (lf 132506789224625)) (node (node (lf 5570453523) (lf 1876035) (lf 5570453523) (lf 5570453523)) (lf 35737416605713) (lf 7583965261) (lf 3211529)) (node (lf 119309428007063) (lf 101717107957927) (lf 5973401625) (lf 3506497)) (node (lf 35736342749201) (lf 4362575917) (lf 57731273482279) (lf 3252619)))) (node (node (node (node (lf 2617319431) (lf 3506559) (lf 2617319431) (lf 2617319431)) (lf 1400995) (lf 12953551032) (lf 108807751456828358694338600)) (node (node (lf 81605370651179753903570950) (lf 12885426211) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 3288703019) (lf 13893197963) (lf 8121131061)) (node (node (lf 117110136316053) (lf 16644874360) (lf 117110136316053) (lf 117110136316053)) (lf 132504104607913) (lf 12470386349580669698066) (lf 3440927)) (node (lf 10537361555) (lf 66524279119897) (lf 1810643) (lf 3539279))) (node (node (node (lf 1006739467) (lf 131951059927056) (lf 1006739467) (lf 1006739467)) (lf 56628003282983) (lf 1745101) (lf 6644391979)) (node (node (lf 927837191354310794) (lf 105564793733166) (lf 927837191354310794) (lf 927837191354310794)) (lf 8707709976289488486540) (lf 14027432077) (lf 136905573990584)) (node (lf 47832446984199) (lf 98968060313746) (lf 14295916693) (lf 3408175)) (node (lf 990878240020267148) (lf 136901614297241) (lf 778319) (lf 3514795))) (node (node (node (lf 13624500363) (lf 136349643374616) (lf 13624500363) (lf 13624500363)) (lf 1035927981531652258) (lf 127008023060679) (lf 130307430383788)) (node (node (lf 792713258540826760) (lf 131953610063926) (lf 792713258540826760) (lf 792713258540826760)) (lf 96768768688270) (lf 936862535504150670) (lf 3227907)) (node (lf 963870386419859607) (lf 12685058197) (lf 119311441748119) (lf 3309881)) (node (lf 87421510402190) (lf 172627352502298) (lf 843875) (lf 3285391))) (node (node (node (lf 1171471) (lf 10940039198) (lf 1171471) (lf 1171471)) (lf 12416524425) (lf 15638012103) (lf 132506722107568)) (node (node (lf 14161191059) (lf 117661569302606) (lf 14161191059) (lf 14161191059)) (lf 62126769446929) (lf 7583965201) (lf 3211535)) (node (lf 828746454143238280) (lf 828762948696850582) (lf 8120901705) (lf 3195205)) (node (lf 35736342732825) (lf 105565801316524) (lf 1612345298024710182) (lf 3449251)))) (node (node (node (node (lf 2617434119) (lf 86871082516496) (lf 2617434119) (lf 2617434119)) (lf 1384611) (lf 581699) (lf 132506789404841)) (node (node (lf 113809185431691) (lf 13825761358) (lf 113809185431691) (lf 113809185431691)) (lf 3288702989) (lf 6241755211) (lf 2039929)) (node (lf 1237015) (lf 8855301943827497320616) (lf 14430134419) (lf 3293473)) (node (lf 1286173) (lf 66524279021593) (lf 1728667) (lf 3342675))) (node (node (node (lf 5033287691) (lf 10200834072) (lf 5033287691) (lf 5033287691)) (lf 56628003266567) (lf 47834058006599) (lf 199018181902378)) (node (node (lf 82209907429036952849072136) (lf 11677769774) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 26941189316623) (lf 1695823) (lf 7852630109)) (node (lf 87421443301523) (lf 4094074931) (lf 16443482325) (lf 3522863)) (node (lf 990895282651824268) (lf 106115288604825) (lf 6375989279) (lf 3424615))) (node (node (node (lf 86321394720907) (lf 95667980976156) (lf 86321394720907) (lf 86321394720907)) (lf 7046766631) (lf 126458200129735) (lf 62129722499121)) (node (node (lf 936845489248256136) (lf 117660629778496) (lf 936845489248256136) (lf 936845489248256136)) (lf 35737416622125) (lf 1712209) (lf 3350935)) (node (lf 48929945346057) (lf 1499191) (lf 972895731106496662) (lf 3473723)) (node (lf 87421510402190) (lf 4362575925) (lf 860261) (lf 3457393))) (node (node (node (lf 25839664226311) (lf 10603749406) (lf 25839664226311) (lf 25839664226311)) (lf 1400875) (lf 14027399305) (lf 7852417075)) (node (node (lf 12013756563) (lf 131955220676686) (lf 12013756563) (lf 12013756563)) (lf 97318524526737) (lf 114912858284177) (lf 3162391)) (node (lf 972878684850667656) (lf 101167352037526) (lf 136903762043093) (lf 3342661)) (node (lf 4362346525) (lf 1581121) (lf 1044962122311188646) (lf 3219847))))) (node (node (node (node (node (lf 548871) (lf 3506557) (lf 548871) (lf 548871)) (lf 87045020344130017658339344) (lf 1441187618913452080) (lf 62129454243913)) (node (node (lf 25840603750411) (lf 126454441230366) (lf 25840603750411) (lf 25840603750411)) (lf 385067) (lf 1663051) (lf 2007157)) (node (node (lf 46732801187861) (lf 131955757547606) (lf 46732801187861) (lf 46732801187861)) (lf 106114751783057) (lf 941365585509941392) (lf 3277083)) (node (lf 1946378251) (lf 35737953558569) (lf 136903762026649) (lf 3162443))) (node (node (node (lf 9740205152083657170950) (lf 105562780467216) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1876137) (lf 630851) (lf 136905372803241)) (node (node (lf 113810124955787) (lf 15435874339) (lf 113810124955787) (lf 113810124955787)) (lf 12684992683) (lf 7315628109) (lf 1693419988130267224)) (node (lf 47832447000599) (lf 434227) (lf 6241853525) (lf 3309861)) (node (lf 85837127663781805736280076) (lf 101717107974297) (lf 6241820701) (lf 3539287))) (node (node (node (lf 10403029131) (lf 10201096216) (lf 10403029131) (lf 10403029131)) (lf 100617059377319) (lf 56630151012359) (lf 893005)) (node (node (lf 97316511015049) (lf 105565330604086) (lf 97316511015049) (lf 97316511015049)) (lf 1360112928808026126) (lf 12322848423588720623630) (lf 208914994790460)) (node (lf 118209782161559) (lf 12416622771) (lf 48934106488855) (lf 3424567)) (node (lf 18144022421519) (lf 9150418326558640242840) (lf 5973352481) (lf 3309929))) (node (node (node (lf 112711552835723) (lf 117658213859356) (lf 112711552835723) (lf 112711552835723)) (lf 11879653543) (lf 5973352521) (lf 1657386792259289136)) (node (node (lf 5570224147) (lf 136352327729216) (lf 5570224147) (lf 5570224147)) (lf 35737416622097) (lf 7583965263) (lf 3547567)) (node (lf 101715094462613) (lf 1396146674501828630) (lf 5973401685) (lf 3408193)) (node (lf 18144022437905) (lf 499757) (lf 1941733) (lf 3391859)))) (node (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (lf 417827) (lf 106115557171377) (lf 66528037642313)) (node (node (lf 43432789794823) (lf 11678277678) (lf 43432789794823) (lf 43432789794823)) (lf 95669055742114) (lf 13893214411) (lf 958549)) (node (node (lf 117108525670547) (lf 16107044965) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607917) (lf 1728595) (lf 3522845)) (node (lf 87421711769747) (lf 66524279136281) (lf 1117012018962530456) (lf 3440975))) (node (node (node (lf 109962438246537) (lf 9664503824) (lf 109962438246537) (lf 109962438246537)) (lf 1026919682631073954) (lf 1679561) (lf 9150666052578913616040)) (node (node (lf 927828394321764490) (lf 16643981347) (lf 927828394321764490) (lf 927828394321764490)) (lf 15906250925) (lf 13758980237) (lf 136904835801273)) (node (lf 30238650327047) (lf 417811) (lf 14564368595) (lf 3309863)) (node (lf 121508719730837) (lf 136902151184567) (lf 14832803997) (lf 3408225))) (node (node (node (lf 13624270987) (lf 15369175064) (lf 13624270987) (lf 13624270987)) (lf 819750800968704162) (lf 98531217821732469624815622) (lf 7315497005)) (node (node (lf 114908697043081) (lf 12214640694) (lf 114908697043081) (lf 114908697043081)) (lf 96218744414351) (lf 114912858267791) (lf 3162371)) (node (lf 118209782210711) (lf 12685090997) (lf 12617996333166656798742) (lf 3178809)) (node (lf 10551960966121102950414) (lf 4093992987) (lf 1585318751787155488) (lf 3441003))) (node (node (node (lf 774704907479523466) (lf 131951865233436) (lf 774704907479523466) (lf 774704907479523466)) (lf 12416589993) (lf 99135754527527676485877768) (lf 132506990739664)) (node (node (lf 10134659219) (lf 15435874371) (lf 10134659219) (lf 10134659219)) (lf 62126769446957) (lf 62127843418129) (lf 3227913)) (node (lf 101715094446217) (lf 101717107957911) (lf 66526426882073) (lf 3522881)) (node (lf 2214846481) (lf 4362575901) (lf 1612345848116297798) (lf 3375481)))) (node (node (node (node (lf 1543626759) (lf 3539327) (lf 1543626759) (lf 1543626759)) (lf 1466531) (lf 12953551024) (lf 108807751488355205353373736)) (node (node (lf 81605370723237347941498886) (lf 12886237248) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 4094009387) (lf 113263389532298) (lf 136905641074869)) (node (node (lf 117110136348821) (lf 131956831289446) (lf 117110136348821) (lf 117110136348821)) (lf 132503030800529) (lf 14430150867) (lf 3473695)) (node (lf 10537361547) (lf 35737953443865) (lf 1810635) (lf 3162451))) (node (node (node (lf 1812045835) (lf 136349106503696) (lf 1812045835) (lf 1812045835)) (lf 56628540153895) (lf 1876181) (lf 199018853187658)) (node (node (lf 1187857) (lf 11677491246) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 15906611405) (lf 1121530463204868280)) (node (lf 84022336846697872777953286) (lf 100067571941522) (lf 14832836821) (lf 3440943)) (node (lf 990895282651873428) (lf 106115288703129) (lf 778271) (lf 3539297))) (node (node (node (lf 7453250302387237781643) (lf 86871887822876) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288670247) (lf 127008023109831) (lf 1974385)) (node (node (lf 936828446616682632) (lf 136351656640566) (lf 936828446616682632) (lf 936828446616682632)) (lf 96768768655502) (lf 114363102478478) (lf 3260675)) (node (lf 963870386419851410) (lf 16443220149) (lf 119311441649815) (lf 3359035)) (node (lf 10671571094) (lf 172627352436762) (lf 15302680738) (lf 3375473))) (node (node (node (lf 17043571204107) (lf 95668115193886) (lf 17043571204107) (lf 17043571204107)) (lf 15637881001) (lf 13490512009) (lf 1085497268139327664)) (node (node (lf 10403111059) (lf 13825253454) (lf 10403111059) (lf 10403111059)) (lf 91882494582086001678942224) (lf 132505178595533) (lf 3244303)) (node (lf 972861642219094152) (lf 101167352135846) (lf 5973286937) (lf 3227973)) (node (lf 2214830105) (lf 105565801316508) (lf 128108608413863) (lf 3506553)))) (node (node (node (node (lf 4764917767) (lf 9663963152) (lf 4764917767) (lf 4764917767)) (lf 1417379) (lf 614467) (lf 136904835915977)) (node (node (lf 96217938927759) (lf 14362001443) (lf 96217938927759) (lf 96217938927759)) (lf 7315267629) (lf 7315497035) (lf 66528306077785)) (node (lf 17044108140563) (lf 8855234388183685070992) (lf 117661972979858) (lf 3178789)) (node (lf 33537319477275) (lf 94298575369917379513745432) (lf 1663131) (lf 3359063))) (node (node (node (lf 2885902347) (lf 10939990040) (lf 2885902347) (lf 2885902347)) (lf 56628540137479) (lf 56630151028807) (lf 1941613)) (node (node (lf 82209907429036952849055752) (lf 15369355310) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 25841409253391) (lf 44535523139655) (lf 7852630077)) (node (lf 100615582834835) (lf 4094107701) (lf 14832803989) (lf 3178801)) (node (lf 1302559) (lf 136902151184553) (lf 6376071249) (lf 3457383))) (node (node (node (lf 95117487743115) (lf 100066027552796) (lf 95117487743115) (lf 95117487743115)) (lf 3825606697) (lf 1646665) (lf 62129454063665)) (node (node (lf 936845489248239752) (lf 12885729344) (lf 936845489248239752) (lf 936845489248239752)) (lf 26941189365777) (lf 5436465229) (lf 3416479)) (node (lf 48932092846089) (lf 31339772796951) (lf 118761685926038) (lf 3506491)) (node (lf 18144022470681) (lf 4362575917) (lf 893029) (lf 3482023))) (node (node (node (lf 43431850270727) (lf 113260301500446) (lf 43431850270727) (lf 43431850270727)) (lf 3154485291) (lf 15638143177) (lf 203417436569682)) (node (node (lf 14161240211) (lf 136353267253326) (lf 14161240211) (lf 14161240211)) (lf 132503030849709) (lf 132505178595473) (lf 3211543)) (node (lf 972878684850651272) (lf 100617260679318) (lf 119311441764505) (lf 3162439)) (node (lf 35736342700049) (lf 35738222010417) (lf 127558852591782) (lf 3375485))))) (node (node (node (node (node (lf 155659) (lf 3539325) (lf 155659) (lf 155659)) (lf 1335331) (lf 1441187618913452064) (lf 62129454243881)) (node (node (lf 43432789794827) (lf 131951999451166) (lf 43432789794827) (lf 43432789794827)) (lf 3154468875) (lf 5302231115) (lf 991349)) (node (node (lf 86321931657363) (lf 136353804124246) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607919) (lf 1080978823360118928) (lf 3293467)) (node (lf 2080595987) (lf 35737953558553) (lf 136903761928345) (lf 3244363))) (node (node (node (lf 92919001391241) (lf 9664225296) (lf 92919001391241) (lf 92919001391241)) (lf 1482925) (lf 630857) (lf 9150666052579048063144)) (node (node (lf 113811198697611) (lf 15436374118) (lf 113811198697611) (lf 113811198697611)) (lf 15906218155) (lf 6241755149) (lf 1693419988130267192)) (node (lf 30238650327059) (lf 3691405331) (lf 5973385237) (lf 3326245)) (node (lf 86322065875085) (lf 136901614297269) (lf 761933) (lf 3211609))) (node (node (node (lf 11476770955) (lf 113259898847256) (lf 11476770955) (lf 11476770955)) (lf 127005338443943) (lf 56630687883271) (lf 892973)) (node (node (lf 114908697059465) (lf 12214362166) (lf 114908697059465) (lf 114908697059465)) (lf 97318524510375) (lf 12322848423588720590862) (lf 208914994659388)) (node (lf 100615985488019) (lf 12685058227) (lf 12617996333166656897094) (lf 3473719)) (node (lf 17044242358287) (lf 9150449853405299277976) (lf 1585318752055656528) (lf 3342697))) (node (node (node (lf 95118293082253) (lf 10469810204) (lf 95118293082253) (lf 95118293082253)) (lf 12416524455) (lf 7047094345) (lf 132507057856721)) (node (node (lf 3422773267) (lf 13825065027) (lf 3422773267) (lf 3422773267)) (lf 62126769446959) (lf 5436465169) (lf 3383707)) (node (lf 119307280507029) (lf 1396146674501730326) (lf 5973401673) (lf 3440961)) (node (lf 35736342749209) (lf 499741) (lf 2007269) (lf 3424627)))) (node (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (lf 811043) (lf 106115490054320) (lf 66528037642281)) (node (node (lf 43433863536647) (lf 12214255651) (lf 43433863536647) (lf 43433863536647)) (lf 94569476931722) (lf 113813212455051) (lf 958517)) (node (node (lf 99516339658901) (lf 16108003440) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833297) (lf 5839167571) (lf 3359007)) (node (lf 87421711769739) (lf 35737953542169) (lf 1117012018962432152) (lf 3457359))) (node (node (node (lf 109962438312073) (lf 15369109520) (lf 109962438312073) (lf 109962438312073)) (lf 1368103) (lf 1745097) (lf 7315677259)) (node (node (lf 927837190414786698) (lf 16644333688) (lf 927837190414786698) (lf 927837190414786698)) (lf 12684992653) (lf 14832771277) (lf 136905574121688)) (node (lf 47830836371463) (lf 100617462112403) (lf 14832804051) (lf 3326247)) (node (lf 121508719730829) (lf 101717107875993) (lf 14832738461) (lf 3440993))) (node (node (node (lf 11476885643) (lf 126454038577176) (lf 11476885643) (lf 11476885643)) (lf 1035923583082487970) (lf 118211393167559) (lf 132507057627309)) (node (node (lf 114910844559501) (lf 15369420854) (lf 114910844559501) (lf 114910844559501)) (lf 792729753094504590) (lf 113813078204559) (lf 3187075)) (node (lf 819742003801809042) (lf 12416622741) (lf 12617996332616565440534) (lf 3211577)) (node (lf 10551960965571011592206) (lf 3422904347) (lf 1585317652275527712) (lf 3457387))) (node (node (node (lf 918828891648401546) (lf 136349911810076) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879653513) (lf 14027399367) (lf 132506990739632)) (node (node (lf 10403094675) (lf 16107044931) (lf 10403094675) (lf 10403094675)) (lf 35737416572945) (lf 7583965257) (lf 3244301)) (node (lf 119307280490633) (lf 101717107859607) (lf 8120901717) (lf 3547567)) (node (lf 4362346527) (lf 106115557138589) (lf 1612345848116297766) (lf 3408249)))) (node (node (node (node (lf 2617368583) (lf 83572547584016) (lf 2617368583) (lf 2617368583)) (lf 1859747) (lf 12953518256) (lf 136905372803303)) (node (node (lf 87420906365067) (lf 1335363) (lf 87420906365067) (lf 87420906365067)) (lf 7315234859) (lf 1679437) (lf 136355885383892)) (node (node (lf 954862087250813074) (lf 136354877866086) (lf 954862087250813074) (lf 954862087250813074)) (lf 132504104607889) (lf 118211795902611) (lf 3490079)) (node (lf 10671579283) (lf 66524816023593) (lf 1810587) (lf 3277139))) (node (node (node (lf 1812062219) (lf 85772107743256) (lf 1812062219) (lf 1812062219)) (lf 30239724199943) (lf 125358554317000) (lf 199018853187626)) (node (node (lf 44533509529617) (lf 113261375242286) (lf 44533509529617) (lf 44533509529617)) (lf 26941189349415) (lf 14832738445) (lf 136904768684216)) (node (lf 84023517438318590189256710) (lf 1482805) (lf 16443449557) (lf 3457327)) (node (lf 990895282651873420) (lf 136902151184565) (lf 6376054863) (lf 3359079))) (node (node (node (lf 1155085) (lf 10469269532) (lf 1155085) (lf 1155085)) (lf 3825541159) (lf 117661570236615) (lf 62129722695761)) (node (node (lf 7674638247921714299016) (lf 12885450816) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 96218677297294) (lf 114363102445710) (lf 3293443)) (node (lf 1253401) (lf 16443154581) (lf 118211661586583) (lf 3391803)) (node (lf 10671571086) (lf 172626681348122) (lf 1876069) (lf 3408241))) (node (node (node (lf 25839664226315) (lf 100066161770526) (lf 25839664226315) (lf 25839664226315)) (lf 15637749897) (lf 14564335817) (lf 7852548179)) (node (node (lf 12013723795) (lf 15369617486) (lf 12013723795) (lf 12013723795)) (lf 91882494649641645356941328) (lf 114912858316945) (lf 3490065)) (node (lf 972878684850667668) (lf 101167352135830) (lf 8120901657) (lf 3260741)) (node (lf 35736342732817) (lf 105565801250972) (lf 127558852821190) (lf 3539321)))) (node (node (node (node (lf 4765048839) (lf 10939924496) (lf 4765048839) (lf 4765048839)) (lf 1482915) (lf 680003) (lf 136904835915945)) (node (node (lf 113810124972175) (lf 14362632278) (lf 113810124972175) (lf 113810124972175)) (lf 7315365933) (lf 6241787981) (lf 66528306077753)) (node (lf 17044108140551) (lf 8855301943827363070096) (lf 1744981) (lf 3195173)) (node (lf 51129237069837) (lf 94300641405253634983526424) (lf 120960373571738) (lf 3408215))) (node (node (node (lf 5033385995) (lf 95667712540696) (lf 5033385995) (lf 5033385995)) (lf 88858040197222780681601030) (lf 56630687899719) (lf 925805)) (node (node (lf 79724190736521) (lf 126455514972206) (lf 79724190736521) (lf 79724190736521)) (lf 1360113478899417126) (lf 44535523106831) (lf 7852499005)) (node (lf 118207768879251) (lf 3825639445) (lf 9003002018649834406036) (lf 3211569)) (node (lf 18144022454295) (lf 136902151184537) (lf 6241853521) (lf 3539303))) (node (node (node (lf 112709673787531) (lf 105563585773596) (lf 112709673787531) (lf 112709673787531)) (lf 7046832169) (lf 5436416071) (lf 1657386792527921232)) (node (node (lf 1204243) (lf 15369502784) (lf 1204243) (lf 1204243)) (lf 35737416622121) (lf 62127843434573) (lf 3449251)) (node (lf 84628054252200188107210772) (lf 31339772698647) (lf 118761685827734) (lf 3522875)) (node (lf 18144022470673) (lf 4362575901) (lf 958565) (lf 3506545))) (node (node (node (lf 25840603766799) (lf 117658348077086) (lf 25840603766799) (lf 25840603766799)) (lf 3154485291) (lf 14564270217) (lf 203417436569650)) (node (node (lf 14161436819) (lf 14362124374) (lf 14161436819) (lf 14161436819)) (lf 106114751783081) (lf 132505178579089) (lf 3293463)) (node (lf 1269787) (lf 1515577) (lf 136903762043081) (lf 3211591)) (node (lf 2214797329) (lf 35738222010401) (lf 127008761233574) (lf 3391869))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3359103) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 319523) (lf 1441187618913386528) (lf 66527500755017)) (node (node (lf 43433863536651) (lf 136350046027806) (lf 43433863536651) (lf 43433863536651)) (lf 352267) (lf 5302214667) (lf 8121131093)) (node (node (lf 117108257235091) (lf 15435874405) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849681) (lf 1080978823360086160) (lf 3391773)) (node (lf 2080595979) (lf 66524816023607) (lf 1117012018962530504) (lf 3342667))) (node (node (node (lf 110511187435657) (lf 113259361976336) (lf 110511187435657) (lf 110511187435657)) (lf 1876141) (lf 827477) (lf 8855486620552901755048)) (node (node (lf 113811198828687) (lf 16107044899) (lf 113811198828687) (lf 113811198828687)) (lf 12685025453) (lf 14027432139) (lf 1693419988130136120)) (node (lf 47830836371475) (lf 450611) (lf 7852499029) (lf 3162407)) (node (lf 103914386186389) (lf 106115288719529) (lf 6241755165) (lf 3318163))) (node (node (node (lf 10403045515) (lf 117657945423896) (lf 10403045515) (lf 10403045515)) (lf 127005875314855) (lf 98530627489893313900199942) (lf 7584194637)) (node (node (lf 114910844559503) (lf 113261912113206) (lf 114910844559503) (lf 114910844559503)) (lf 97318524510351) (lf 12322848423038629232654) (lf 208914457788476)) (node (lf 118208171532435) (lf 12148170901) (lf 103366625961301253300994070) (lf 3506487)) (node (lf 10551960966121102983190) (lf 4094058539) (lf 1585318752055656480) (lf 3359083))) (node (node (node (lf 112710479126669) (lf 15369207836) (lf 112710479126669) (lf 112710479126669)) (lf 11342766217) (lf 7047159881) (lf 132507057856689)) (node (node (lf 5570256915) (lf 14362001475) (lf 5570256915) (lf 5570256915)) (lf 62125695688721) (lf 62127843434513) (lf 3178761)) (node (lf 101715094462601) (lf 1396146124410372118) (lf 8120901719) (lf 3473729)) (node (lf 2214846489) (lf 4362575925) (lf 1892455) (lf 3539315)))) (node (node (node (node (lf 10872832138) (lf 3473791) (lf 10872832138) (lf 10872832138)) (lf 1368227) (lf 106115490054320) (lf 108807456308923179341512744)) (node (node (lf 43433863667727) (lf 12215148598) (lf 43433863667727) (lf 43433863667727)) (lf 1417261) (lf 13758980235) (lf 8121131093)) (node (node (lf 117108525703317) (lf 16643981413) (lf 117108525703317) (lf 117108525703317)) (lf 106114751733905) (lf 5839151123) (lf 3408159)) (node (lf 10671595675) (lf 66524816023605) (lf 1117012018828214424) (lf 3490127))) (node (node (node (lf 1138699) (lf 126453501706256) (lf 1138699) (lf 1138699)) (lf 30239724216359) (lf 1876169) (lf 7315480619)) (node (node (lf 927837191354318991) (lf 100067235512366) (lf 927837191354318991) (lf 927837191354318991)) (lf 15906349229) (lf 15906513101) (lf 136905574121656)) (node (lf 47832447049751) (lf 100067639189666) (lf 16443416787) (lf 3359023)) (node (lf 846763051944411276) (lf 136901614297257) (lf 778327) (lf 3490145))) (node (node (node (lf 13624369291) (lf 131951596797976) (lf 13624369291) (lf 13624369291)) (lf 1035927981128999074) (lf 127007486189767) (lf 131957302001836)) (node (node (lf 114910844559497) (lf 126456051843126) (lf 114910844559497) (lf 114910844559497)) (lf 96768768688294) (lf 114363102478534) (lf 3195139)) (node (lf 963857191877664914) (lf 16443187381) (lf 119311441748167) (lf 3277113)) (node (lf 87421577519247) (lf 172627352502314) (lf 1859683) (lf 3539307))) (node (node (node (lf 918828892453732493) (lf 10603487262) (lf 918828892453732493) (lf 918828892453732493)) (lf 15637815465) (lf 14564270279) (lf 132506990543024)) (node (node (lf 12013707411) (lf 16643981379) (lf 12013707411) (lf 12013707411)) (lf 62126769446953) (lf 5436416017) (lf 3326221)) (node (lf 119309428007061) (lf 100617327796375) (lf 5973385241) (lf 3178821)) (node (lf 18143888220177) (lf 106115557073053) (lf 1612345848116068390) (lf 3424633)))) (node (node (node (node (lf 4764852231) (lf 85771570872336) (lf 4764852231) (lf 4764852231)) (lf 10773348927599370633250) (lf 106115490054320) (lf 132506789404873)) (node (node (lf 96216999387275) (lf 13825064995) (lf 96216999387275) (lf 96216999387275)) (lf 4094042157) (lf 5436448843) (lf 134705476960436)) (node (node (lf 954862087519248530) (lf 136355548954736) (lf 954862087519248530) (lf 954862087519248530)) (lf 7084346957107568115856) (lf 14295916691) (lf 3522847)) (node (lf 10671579275) (lf 66524816023577) (lf 1728715) (lf 3293523))) (node (node (node (lf 2885804043) (lf 86871619387416) (lf 2885804043) (lf 2885804043)) (lf 56628540203047) (lf 1630279) (lf 199018852991018)) (node (node (lf 82209907429036952849072140) (lf 117659421818926) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 26941189349391) (lf 8707854109071898132620) (lf 1121530463204868280)) (node (lf 84023517546404981246148614) (lf 3825639475) (lf 14564368533) (lf 3506479)) (node (lf 8117414155484147122316) (lf 136901614280857) (lf 6376054815) (lf 3408231))) (node (node (node (lf 9887797121271134789642) (lf 10940022812) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 2751782921) (lf 126457663258823) (lf 62129722695729)) (node (node (lf 936845489248256140) (lf 113262583201856) (lf 936845489248256140) (lf 936845489248256140)) (lf 1450033) (lf 113813011087502) (lf 3326211)) (node (lf 31338296188951) (lf 9002857885867424759956) (lf 118761685926086) (lf 3440955)) (node (lf 10671538318) (lf 1548349) (lf 827491) (lf 3441009))) (node (node (node (lf 17043571204103) (lf 105563719991326) (lf 17043571204103) (lf 17043571204103)) (lf 8560118009301034123400) (lf 15638077641) (lf 7852548147)) (node (node (lf 14161207443) (lf 126457662455886) (lf 14161207443) (lf 14161207443)) (lf 106114751783085) (lf 132505178595529) (lf 3522833)) (node (lf 7969822186296669536392) (lf 828762948696850582) (lf 103972048106303450790821912) (lf 3293509)) (node (lf 2214830097) (lf 103915929829532) (lf 127558852821158) (lf 3187075)))) (node (node (node (node (lf 22541666230281) (lf 95667175669776) (lf 22541666230281) (lf 22541666230281)) (lf 1417385) (lf 811075) (lf 128108608430249)) (node (node (lf 113811198713999) (lf 1876003) (lf 113811198713999) (lf 113811198713999)) (lf 7315234829) (lf 7315529805) (lf 66528305946681)) (node (lf 30238650343447) (lf 1466419) (lf 6241820755) (lf 3227941)) (node (lf 51131384569883) (lf 94300641436780481642561560) (lf 1810525) (lf 3424599))) (node (node (node (lf 5033517067) (lf 100065759117336) (lf 5033517067) (lf 5033517067)) (lf 88859811084653856798556166) (lf 56630687948871) (lf 7584194637)) (node (node (lf 97316511015053) (lf 131953073193006) (lf 97316511015053) (lf 97316511015053)) (lf 1360113478899417102) (lf 43435743043599) (lf 7315628093)) (node (lf 100615985504407) (lf 7852204085) (lf 1761367) (lf 3359031)) (node (lf 18144022454287) (lf 136901614182553) (lf 6241853473) (lf 3178857))) (node (node (node (lf 95118293049483) (lf 10469531676) (lf 95118293049483) (lf 95118293049483)) (lf 7046897705) (lf 5973286983) (lf 1657386792527921200)) (node (node (lf 1543675923) (lf 126456722931776) (lf 1543675923) (lf 1543675923)) (lf 26941189333009) (lf 5436465225) (lf 3482023)) (node (lf 84628054252200188107210760) (lf 30239992635415) (lf 118211594469526) (lf 3350935)) (node (lf 35736342749213) (lf 532541) (lf 1876195) (lf 3539313))) (node (node (node (lf 43432789811215) (lf 10604027934) (lf 43432789811215) (lf 43432789811215)) (lf 368683) (lf 15638012041) (lf 203417436438578)) (node (node (lf 7748434236364146507923) (lf 15369683030) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318524493969) (lf 132505178546321) (lf 3424537)) (node (lf 2080612379) (lf 35737953558581) (lf 119311441666201) (lf 3342663)) (node (lf 4362346521) (lf 35738221944865) (lf 1908841) (lf 3416479))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x246617382f11161 0x246440f82e51045 0x246e2d884c09233 0x107c2f5491d89c6) (w 0x8342f6491f8832 0x11d421a4921840e 0x135c23684d29247 0x249e03e82be924b)) (q (w 0x1c32494c8090f69 0x24ae3b0870d9012 0x2132399c7f10e65 0x20243b0492d8aea) (w 0x24c64958406925f 0x24ce48b8575109d 0x24d604f84f509a5 0x24523b5c6e30ed5))) (q (q (w 0x1b843b4492d925a 0x1fba49bc7150812 0x1d963b289398fe2 0x1f5e3f787f10fad) (w 0x1cba3f7c57f0869 0x16cc2e5493b9012 0x1804351493d83da 0x250638687a8927f)) (q (w 0x201c36449438396 0x20243f549458dca 0x252640487a8928f 0x1ea44a5c809100d) (w 0x253e2e5894d8d92 0x24fc2f589290fd5 0x20243a949518c02 0x244c278882e8ea7)))) (q (q (q (w 0x2214278881892a7 0x255e36f87ba92ab 0x252c3f549598be2 0x1cba4adc6c91297) (w 0x251c39f472f925e 0x25761be8374928f 0x248a4afc2690c55 0x1f4a4b0c4d5094e)) (q (w 0x259640389639012 0x10d24b3c6c90cc6 0x1c5a4b4c4f509f2 0x1ec437a496b8dc6) (w 0xaf24b6c7dd0deb 0x24ec3e9496f846e 0x25ce40886c892e3 0x1c5c36486e31025))) (q (q (w 0x1cd43ed87128e2f 0x25d61ee886a8e27 0xdea4bbc43709a9 0x135a4bcc5f1045a) (w 0xa0c15f496192c2 0x198a4bec87312f7 0x10242e5897f8d42 0x26063b087a90fa6)) (q (w 0x260e4148453105d 0x133a4c2c14b03b1 0x100a246c4f3091a 0xf84361498787be) (w 0x12bc33649898d22 0x11d42ae498b8ce2 0x1144126498d88da 0x1ed64b187b4931f))))) (q (q (q (q (w 0x11b422b84f30869 0x264e38981c89323 0x26560f3811f0395 0x19b24cbc7530ec1) (w 0x9242fb49998c2a 0x230c46f86151337 0x267647188e11162 0x8aa4cfc5810d69)) (q (w 0x1ffc3d549a18766 0x5040e949a38ffa 0x269e0a081d6934b 0x26a643989a5116d) (w 0x74c09f81411191 0x26b605381d49357 0x231a4d7c89d001d 0x3a4d8c8af014e))) (q (q (w 0x26ce457888f0142 0x1eba372c6e50ff5 0x26de3b489b58f62 0x10523c6c7db0f19) (w 0x1ec43c749b98622 0x1b7636e87428f1f 0x1d8a4ddc9410b91 0x1d524dec7fd0ffe)) (q (w 0x270638789bf8ffe 0x1de24e1c893001d 0x271639284290db2 0x1b224e3c453099d) (w 0xee44d0480d901a 0x15ee2bd87ee9343 0xb043f7c6df0e69 0x28c00749c98ece)))) (q (q (q (w 0x16bc44e88f11397 0xdf41b249cd8b62 0x27462d788d8939f 0x16bc47880a7116d) (w 0x6540cb800e93a7 0x16d44ebc89d13ab 0x1cfe404873e93b3 0x1d824edc7650d4d)) (q (w 0x277e1b289dd8e7e 0x1e7a4f0c6e10e8d 0x152c388879f8fe2 0x2796404879a93c7) (w 0x279e33186e30fbd 0x203a4f4c88f001d 0x1b2439a89eb8fb6 0x1ce24f6c2c10e6b))) (q (q (w 0xa2416849ef8dc6 0x27ce17b841293e3 0xd9a4fac24906f5 0x159c46949f7864e) (w 0x27943d449f99192 0x27f63ff87fc93f7 0x1ac2370c6e10e29 0x24bc3cd47158b02)) (q (w 0x1d343fc871c8f37 0x29c0ec49ff842e 0x280e05181d49403 0xb42502c2f70455) (w 0x22741154a07814e 0x1dbc214489d91fe 0x85c36c87249413 0x10a419e87790db3)))))) (q (q (q (q (q (w 0x1b6c3f1867e867b 0x7523cec79d0e4b 0x4e40e94a0b8142 0x281617e8a04941b) (w 0x270a507c5190ab5 0x84c1bd4a118146 0x2840ec4a13841e 0x284650888d6942b)) (q (w 0x1d0250bc305081d 0x28661b383d1137e 0xf4250dc9a30b99 0x27242034a1d864e) (w 0x287e0ca81d29393 0x6540074a21828a 0x289640487889447 0x18544804a278f52))) (q (q (w 0x1ccc3a14a299206 0x1d0e18584128e67 0x28ae107821306e5 0xd4429d81ab022d) (w 0x133c02580a88357 0xd141b94a2d89aa 0x278e4f181ca945f 0x28ac1248a2f1409)) (q (w 0x28ae12482d4940b 0x1354269845900a2 0x24bc4034a2f814a 0xfac497c6c9080e) (w 0x28ce30085ee9463 0xe7249bc9370395 0x28d6487839d93fe 0x3a51bc88b001d)))) (q (q (q (w 0x22640074a139426 0x16bc2d9887c9133 0x28ee2d988829473 0x220208bc347022d) (w 0x16cc4384a3d8b66 0x29062d681b0947f 0x290e16087130395 0x156a522c9910ce1)) (q (w 0x83c12645158a2a 0x19b423b8628849b 0xd241984a478cde 0x220c0bf88689493) (w 0x20463d888109497 0x1aba526c7170395 0x19c2527c5e10bca 0x1f62528c47508f6))) (q (q (w 0x159c4604a538dbe 0x10c42844a55916e 0x20243e34a57885a 0xf4a52cc7eb0f8f) (w 0xf0a52dc3e50506 0x102252ec21f044a 0x142c2ac4a5f85c6 0x1fc43f24a61886e)) (q (w 0x11402480d08fcb 0x202640487e094c7 0x1942532c63b0cd9 0x9cc338866d095e) (w 0x1a143624a678446 0x29ae135831694d3 0xfac36289bd0809 0x1fea1f5c1f90b52))))) (q (q (q (q (w 0x29b631989bd8f8e 0x1d02537c8090fa5 0x1f82538c7e30ffe 0xf9433e86c50dca) (w 0xd2c1fb46e5864e 0x29ce3f586a88fc3 0x194253ac147001d 0x265c1e84a778bc6)) (q (w 0x1ccc1b04997880a 0x29e619382830586 0x1c6c53dc7f70d95 0x1a9a53ec217000e) (w 0x1a144434a7f8aea 0x1f8e3ff87e29503 0x2a0e33e8a7106c5 0xb0a542c2d70cdd))) (q (q (w 0x8b42f84a878506 0x2a2e06181709513 0x18ca546c47d0055 0x1cbc2034a8f8906) (w 0xb8c1ef872f857e 0xdc618f83709523 0x1b2e36686cb000d 0x752366c46d08b1)) (q (w 0x15d42e64a93831e 0x2a5e342867e952b 0x1b3626b86cd09a5 0xd8a54cc2a10519) (w 0xe1c4284a9b864e 0xfdc2074a9d870a 0x2a7e10f82210622 0x231a550c2831181)))) (q (q (q (w 0xc9c5414aa38b62 0x2a9624584d69507 0xf52553c4f70869 0x8dc1614aa9864e) (w 0x1b8e371875c9557 0x1d762d483e50d89 0x17c253fc38b14fd 0x1d4c3fd4aad846e)) (q (w 0x1d1636f8744955f 0x23c2558c63b0d85 0xb9c3314ab38b5e 0x1a0c33e4ab589e2) (w 0x1e264b18788956f 0x21ea36fc6df0ecd 0x2aa23b3c5b10b66 0x1b7c3ec47558eaa))) (q (q (w 0x1f6627886628dbf 0x21da4b1c5b3106d 0x1c415f4aa9870e 0x2aee2d988749573) (w 0x2aca55ec3270d01 0x28fc0074ab38b62 0x10144ee8362947f 0x15ec09e8558957f)) (q (w 0x2b0e2ff84809583 0x1f32562c5b310e5 0x1f6e3ac87cd8fb6 0x2b1e15182a705a1) (w 0x1eea564c26305a1 0x1ffc3e447458e8a 0x2b2e2d888988f93 0x1f6e1e987db0c69))))))) (q (q (q (q (q (q (w 0xf3a566c52f0a35 0x25c415f4acf8dc6 0x223c4e58aa292e3 0x272e31d866a911f) (w 0x1b6e39886db0ea9 0x1e4a398c5b111ed 0x1e4e3b787558fee 0x1dbc3c1c7f70f05)) (q (w 0x28da551c4290912 0x17fc3544ad1814e 0xb5c3304ad38ce2 0x22fc171883095ab) (w 0x2b6615982e515af 0x1b1a56bc91915ad 0xe2c4714adb8c7a 0x2b7e0a281d295bb))) (q (q (w 0x157c2ad846f08ad 0x27564ea81d295c3 0x1ee2571c63d0cc1 0x114c26b47b98fe2) (w 0x2b9e1f2885c95cb 0x156c574c5330869 0x133a4c6c4ad131a 0x6540ec4aeb889a)) (q (w 0x2bbe2cb855695db 0x18a2578c2250639 0x2bce335866f04de 0xdea57ac63b1509) (w 0xd3c34b4af7863e 0x21da57cc6ad0d6a 0x275644985b313aa 0x28c57dc19703a9)))) (q (q (q (w 0x235c43b8a7515fb 0x275444985b10b66 0x27562e888de9127 0x1ad257fc4c90aad) (w 0x189a580c37d0bfe 0x2c0e35686b104e6 0x1b1a582c26f0d69 0x224c4e84a6d94da)) (q (w 0x27463f782be9127 0x1ce2583c0a709ad 0x994126473993ce 0x3e44f3c37b06ea) (w 0x3a584c14503a6 0xb5c20a483b9076 0x10541a584129617 0x1c53d876e961b))) (q (q (w 0xd14208476f8852 0xc841928a7c94f7 0x17c1f781ae864b 0x86610c800e961f) (w 0x2c4635685e515f1 0x1f6a589c09503a9 0x17fc3574b158506 0x2c5e1b285ed06fa)) (q (w 0x10424e2c9c5042d 0x115258cc415054e 0x13c42e54b1b88de 0x1f763d887dc963b) (w 0x2c7e35682730d61 0x2c86457807d1041 0x2c8e2db8121038d 0x1a9a592c32d06e9))))) (q (q (q (q (w 0x1a144a5c6c91296 0x2ca64a685c6964f 0x7e00f839902bd 0x57e23b846d0bf5) (w 0x19424edc9db0809 0xf3434046518966 0x154c29e4b2b8c72 0x18f43194b2d8aaa)) (q (w 0x2cc6239802c965f 0x19c2599c6150ce1 0x1aa459ac2d70bfe 0x194259bc3970812) (w 0x2ce6338866b0556 0x91400782890455 0x19b432684349677 0x25042e54b3d94a2))) (q (q (w 0x250603f84e50392 0x157a59fc17f038d 0x2b2416a4b4188a6 0x13c02384d29593) (w 0x9c6138802a9687 0x19723d7c7dd0f5d 0x1e823eec60309da 0x138c32e49e193c2)) (q (w 0x2d1e02c8052968b 0x10525a4c4df0b95 0x79c41e4b4b861e 0x1b2440887a0969b) (w 0x202c36448118a96 0x2d462d48b28969f 0x1ff63fe87ff1015 0x2d4e360880b8d92)))) (q (q (q (w 0x1b0a3bcc7790851 0x27ac3dd4b558ff6 0x22fc30085eb0d92 0x27ae03881ca8f77) (w 0x17125abc4d90b91 0x17aa403c8071292 0x1e823dac65d0f6a 0x1ff436347a18f62)) (q (w 0x4bc40847fd8d92 0x2d6637188129293 0x10525adc6c907aa 0x1f5c32e49a19342) (w 0x1d223ebc601127e 0xd8c40987498eda 0xec43594b5d8d92 0x2d861ef88b096bf))) (q (q (w 0xd9a5b1c37d0829 0x115c2ab4b658e92 0x207c04e887296cf 0x2dae22c84ce96d3) (w 0xdca5b6c95b127d 0x7ac4394b6f849a 0x2dce09781c696e3 0x17aa4b2c9650d91)) (q (w 0xc544d04b758c02 0x79c458881f107a 0x22ec44581ed03d6 0x2dde07b83749343) (w 0x18742fb82650d69 0x2dee12385f696f3 0x1dcc2144b7d8c3a 0x2dfe22a85f48ee7)))))) (q (q (q (q (q (w 0x257e2fa895f0bf9 0x21ca5c0c6150d59 0x3c53a813d169a 0x9a43134a759116) (w 0x2e0e34186c4969b 0x19ba3bbc7770851 0x9643094b8589fa 0x2da25c3c5eb0be2)) (q (w 0x20f25b4c1ed0402 0x15842ba855b027a 0x201e40386c89713 0x21640c6818b001d) (w 0x7b40fc89a910e6 0x10a2445c53f1116 0xc5440f47938f26 0x2e2e0f681eb1162))) (q (q (w 0x1b225c6c5830d61 0x4bc1b14b5996b2 0x2e465b688be971f 0x22f23ddc7bb1179) (w 0x2d641e84b919722 0x2e4e21f891c96b3 0x155a5cac5ff0d45 0x18543354b9788a6)) (q (w 0x74c02381d69733 0x2e7603f81c89737 0x45a5cfc4370989 0x84c198411781de) (w 0x92e107824a8663 0x1a52128c20f04a1 0x179434b46958bca 0x174e10a85d28d2f)))) (q (q (q (w 0xa32145c2110515 0x83c127428d8422 0xcce1098332849f 0x1892197c213065d) (w 0x178431346258bc2 0x18ae2f0862a8c4f 0x18a2327c5e30c9d 0x84c52446298bc2)) (q (w 0x2b5e1fc8ad69493 0x2a62568c0a315a1 0x83c4c74a998422 0x183e2ec860e931f) (w 0x1222225c4190895 0x176430844898836 0x184e2ec86128c23 0x144211ec2070479))) (q (q (w 0x81c1204511883a 0x8fe103823e8483 0x111a224c4190891 0x16cc4ca44478832) (w 0x274e4e98a38932b 0x2aea4e6c9cd1471 0x22b4511488f911e 0x102e2058a049447)) (q (w 0x2cea502c8ab1469 0x16e44a04a358422 0x1b5636a80069283 0x1a36bc6d7000d) (w 0x1b4400346cf8d9e 0x1e36980068da3 0x85a369c71b042d 0x1c7c10b471b8e3a))))) (q (q (q (q (w 0x1c7e39082168e3b 0x10a210bc723042d 0x1dd421447218ee2 0x11ae3c0846a8853) (w 0x1b22391c8130d91 0x1ffc38346c9901e 0x1bfe3f886fe8e0f 0x1c22235c7f108d5)) (q (w 0x1db437b47098f62 0x1c2e3b6870a8def 0x1be23b6c7f70ef5 0x1fdc39346f98fee) (w 0x1b3e3fc86ce8e4f 0x1c8238dc7f90e35 0x1fa437547218ff2 0x1b463f486d08dd7))) (q (q (w 0x1dca38ec7e90e39 0x1f4400347718fd2 0x1c7e3e8871e800f 0x1bf2214c7d10851) (w 0x1e9c38246fd8f4e 0x1c663d387188e0b 0x1b523b9c7a70f2d 0x1e9c3bb46d58f4e)) (q (w 0x1bbe3af86ee8eeb 0x1b5a396c75f0e59 0x83c00746d78ebe 0x87610e800e841f) (w 0x3a10ac215001d 0x8440074205840a 0x84e109800e8423 0x3a10dc21b001d)))) (q (q (q (w 0x2284007475f912a 0x1dee438800e8eef 0x3a3c0c8a5001d 0x215c00747979152) (w 0x1ec6456800e8f4f 0x8aa007c81d001d 0x34115400b8016 0x8ae2ef85d2801b)) (q (w 0x2dca2e9c5b113a5 0x7ac4a047d18b6e 0x1fc62db89488fd3 0x19c23fbc437099d) (w 0x29dc155821f0c52 0x1b0c1fd86a48ff3 0x294c4fe87eb0cbe 0xfee3648b4f128a))) (q (q (w 0x27123ffc3dd0809 0x18244e2480f88c6 0x3dc4f348138c0e 0x215e4a28760903b) (w 0x1982438c9650cc1 0x122c5b548958dbe 0x19c41558a769143 0x1f3436448a58cd6)) (q (w 0x1b5a454c8bf165e 0x72c456c12d024e 0x25261f486d89283 0x274e22084390edd) (w 0x6340ea80410361 0x2dce1f784129677 0x1b7e1ef86df080d 0x4525d0c8570811)))))))) (q (q (q (q (q (q (q (w 0x6c40da80eb06a2 0x22542034ba383a6 0x2e9612e86d8912b 0x28da5d3c6d70f31) (w 0x2eae0058ba9801a 0x104c1dc83b30616 0x27125d6c8bb0822 0x18f43fe4baf84fe)) (q (w 0x185459c47fd917e 0x257618f895c9763 0x21c25d9c63d117d 0xa9c18b48718c7a) (w 0x2ede0c78872976b 0x71a5dcc48b09a5 0x104a5ddc9730dc2 0x13125dec2d707ae))) (q (q (w 0x10425dfc07b0886 0xeec5d54bc186fa 0x10125e1c8bb076a 0x18ec337485790ae) (w 0x28c44fe82d70d8e 0xb5c5b14bc5969e 0x2f265858660978f 0x15725e5cad103a9)) (q (w 0xa5c4e24bcd8232 0x1b0c4c4860b0c1a 0x1f4c3fd865d0cc2 0x2f463ba87c2979f) (w 0x2f4e38d87c10c1d 0x2cba5eac04b146d 0x1a142e8893f14b2 0x152c038897694b3)))) (q (q (q (w 0x2ea61f68ba892ef 0x1054208830f054e 0xc445d44bd79176 0x22ec20a84110616) (w 0x1c408c81d69753 0x192432389c497b3 0x1044153831a8c8f 0xf5c208431b882a)) (q (w 0x2f76006833097b7 0x2f662628bd90a95 0x2f7e0cb8195146d 0x19725f0c9650cb9) (w 0x18545bf4be38c7a 0xdf434186b097cb 0x156a5f4c6c517cf 0xf7c4974beb86da))) (q (q (w 0x2fbe1d586b497db 0x104240ec0fd1039 0x17fc3354bf18752 0x2fd65ed88b097e7) (w 0x2eaa5fbc95b0d45 0x5c2254bab9176 0x2fe6045876e8897 0x183a5fdc4e3100d)) (q (w 0x252c3518bfd84be 0x30062e8863297ff 0x5e2601c1410ab5 0xc345d54c0584ea) (w 0x13043be844a980f 0x15c42de87210986 0x302e0ff84049813 0x1834331825b0d49))))) (q (q (q (q (w 0x303e31e86c0981b 0x22c2445c88b1079 0x185c2fa4c11975a 0x17fc4e54c1388a2) (w 0x92a60ac6a30d82 0xc542094c178286 0x222e0ff888a9833 0x17d260dc22b0be9)) (q (w 0x112c2604c1d88a2 0xc54338444b8986 0x308644588b0983f 0x11042a58013098d) (w 0x30960a1855c9847 0x22c21aec35d0479 0x1dd410b83e90822 0x97c30383d70676))) (q (q (w 0x2c9c35186c306fa 0x22e431d85a50d0a 0x27f449c88891166 0x1e7c2a2851f169e) (w 0x13021f4c43f101a 0x1b5a613c49d0932 0x130440f803900f6 0x19ac26c84ff098a)) (q (w 0x2bca03dc8891166 0x30a62f388bb09b2 0x130401c80130dad 0x1ec6144c2b898a) (w 0x152c2a280e31856 0x222445b843f14aa 0x17fc30387791166 0xfa461386850d46)))) (q (q (q (w 0x24e43c785450a3e 0x10fc40689730f3e 0x22dc46088b31172 0x63c0e8407b94aa) (w 0x124a0e1c1c310e6 0x24e45ff43e98952 0x1c40e14bff901a 0x1f045ff41c38232)) (q (w 0x70c2624bff8e42 0x137c21c85cb0a96 0x1694342885917fe 0x230445988b90b52) (w 0x1ec3298a55116e 0x26d43c7880d0f3e 0x1a9a03dc5a112e6 0x1f040e1c6a317fa))) (q (q (w 0x1a145e74bfd8e42 0x22cc45c8c298c7a 0x168445f89451112 0x1ec45f84e30b4a) (w 0xdd4457407b9182 0x46433f831f06b6 0x3a4288435b86fa 0x28da616c67d0cf6)) (q (w 0xfb40054c2f8326 0x1044188830b1863 0x222c45884151752 0xdf45ff84df0b96) (w 0x22e445d8b270d0a 0x194c4b989b51166 0x169403d88c10bce 0x222e2d488590b42)))))) (q (q (q (q (q (w 0x30b2619c3150829 0x181c50487550ba2 0x22cc45c86850d46 0x169440689390fca) (w 0x138c5ff8c358b42 0x169445988b909be 0x22f25ffc6850b42 0x14fc460888b186a)) (q (w 0x30a445f488b80f6 0x16942d08bff1116 0x230444488b31172 0x222e4a2807b0a7e) (w 0x30425ffc519146d 0x1b0c608c3d707be 0x22e42e88c090c5a 0x16942b6853f1166))) (q (q (w 0x30a62ba883d0d0a 0x2224604862d179d 0x22e42d285bd0a7e 0x22fc2e8856d1166) (w 0x27f43c78c2d1852 0x2d3c4b989450fca 0x1a145048755101a 0x14fc45988b90b4a)) (q (w 0x15725e7c56d0ae2 0x30a62f58c09886e 0x128e25184990c65 0x23044458bcf00f5) (w 0x22c418a841680f7 0xd6c2a4441787ae 0x222e36c87c486b7 0x1b141be83fd082d)))) (q (q (q (w 0x1a145a789fd1296 0x1714272881f1652 0x2fec45f8973136a 0x2d8220bc07b1182) (w 0x139440f866f062a 0x30b4316844b09b2 0x1c84504877d0eaa 0x1b04362863b0c86)) (q (w 0x25cc3f289fd0f1e 0x22e42f3880d169e 0x15b42b385711166 0x1e4c6164b618d0a) (w 0x27f436085d10c86 0x22f44068b4f0fca 0x22cc45c868516c2 0x1ec2b685670ae2))) (q (q (w 0x2e9a20bc8c1082e 0x19ec33e8c2d01d2 0x17c4017869b0476 0x10dc51b88af0bd6) (w 0x2e242ad85570286 0x159c2b088891166 0x3a62ba883d0ada 0x303a3c9c02f0d95)) (q (w 0x27f44608b618d0a 0x105c45f807b169e 0x105e012827680f7 0x2e262fe84710bed) (w 0x1dba5d3cbf30bd5 0x26ec0e34bcf810a 0x2fce3b084089377 0x19ca607c0f906e9))))) (q (q (q (q (w 0x1a7c36246738c76 0x204621f8810986b 0x19ca61bc43f0a95 0x185c45246738bfe) (w 0x142c33f4c398856 0x27f449c8c149877 0x30f618f8c3a982b 0x216261bc119186d)) (q (w 0x16ac21a4c3f831e 0xef46194c418b5a 0x7cc458881f107a 0x1722621c1f903ee) (w 0x7f440f4c45929a 0x75453a883d012a 0x22dc43981d31352 0x3126195867e988f))) (q (q (w 0x16945e8cbd10c21 0x172c12e84670b42 0x26d432e86610b92 0x312e364897314a6) (w 0x313645f84e30c7a 0x1672627c6b90c65 0x12a457c8c518a9e 0x19ac4528b7f0862)) (q (w 0x8ac30a85f51872 0x2be4297859c98a7 0x13042b084831702 0x25cc3c689b50b96) (w 0x314c26c86150d92 0x18542fa843717be 0x8ac03d84b91176 0x17244d186c698ab)))) (q (q (q (w 0x31324d1c5a907ca 0x22cc45c85e718aa 0x22da626c07b0d32 0x25421f8a37028e) (w 0x1f0c0e981d5170e 0x22cc45c85a10eea 0x207c26d84e309be 0x15a441e4c5589ca)) (q (w 0x28dc0a38139116e 0x315e0e981d5012a 0x1ec34c8c551652 0x139440f880d0f72) (w 0x22c418a866e98ab 0xf943638bc50c76 0x31540c788590b52 0x138c27288bf103e))) (q (q (w 0x2f165a789fd09b2 0x26a42ce85311745 0x10fc24180411676 0x1c426284c3015a) (w 0x63c25c81d518ae 0x16a442c89a990e6 0x26d45e285c90b96 0x174436489730f1a)) (q (w 0x2e8e4398c4d117a 0x74c45e81191021 0x21640c78c4718a6 0x170c27188bf1886) (w 0x1ec25c88bb09b2 0x1c4262481190e6 0x63c21b81d5189b 0x310c30a88590bea))))))) (q (q (q (q (q (q (w 0x2f7c03881d498ab 0x17fc2fa8437098a 0x315445f863d0cba 0x1b2462ac78d14a6) (w 0x2f6262bc87300f6 0x63c4d48c47087e 0xf943fe49a990e6 0x26a442c85a91886)) (q (w 0x2034364879f0f1a 0x2e8c4088c57117a 0x17da408c22b00f6 0xd0c19849a98496) (w 0x22fa5d1c37b06f2 0x22ec26c84e31762 0x26d462a85c89763 0x1ec43986c912e6))) (q (q (w 0x2f662cf807b1762 0x25cc4da8bc50b91 0x311c61b81d2978b 0x22fc6218859031e) (w 0x170e43985c309c6 0x311c0ea843f1899 0x2f142e18bdf10e6 0x2034364879f0f1a)) (q (w 0x1ec5ec88bd0ba2 0x15722e1c59f10e6 0x1ac25e2c4510afa 0x2ca41be8bd98ac2) (w 0xdf42044c37880a 0x8ac2e188109887 0x15740388b9e8b87 0x301c281481183b2)))) (q (q (q (w 0x2e7e336866b04d6 0x1532603c3bd1161 0x10d2626c50f024e 0x136c5e74c558c42) (w 0x1304263850d09be 0x10fc6118c4d0a8a 0x15f42bc8434979f 0x315e2a0867a9847)) (q (w 0x307262cc61b0be9 0x158c2e24c1d8c36 0x11bc5bf4c5b8b42 0x160c21a4c5d8bea) (w 0xd2434b4c5f8b0a 0x22bc1d886af06ea 0x464090812f107a 0x318e1de841498c3))) (q (q (w 0x2fe2632c83d1162 0x2f3c2638563010a 0x136c26f843f189a 0x2fe629c8af8979f) (w 0x248a633c6151702 0x2be2491c533095a 0x1042634c42d0c42 0xef435a4c6b877a)) (q (w 0x20f445885ff18db 0x31be0f381ed0cba 0x17dc4d4851317d5 0x2de457c8b7f0d6a) (w 0x31ba5f5c61518d2 0x22e44a28c4b0fa6 0x31be2f386991166 0x72a5ffcbff0aad))))) (q (q (q (q (w 0x1012638c0b902b2 0x18f46374c7387be 0x2fac45f84e318df 0x31d603d84b91176) (w 0x314c617c191185d 0x16a42e5885909b2 0x22ec4a28b290f52 0x101a629c07b0972)) (q (w 0x79c6294c7787be 0x185462e8581107a 0x31d42b0807b0972 0x1f4c5e44c538456) (w 0x20f445883bd128a 0x138c03d81e703da 0x30be617859c9793 0x138c31e8bc91895))) (q (q (w 0x22e42f38c53117e 0x2f2603d86991166 0x2eec07280850d95 0xf1c3614c53949a) (w 0x2e7c33e863b0c6a 0x1ad421886930d06 0x22ec6348af90d5a 0x2eec25f8b2a973f)) (q (w 0x20343f285d1149a 0x282225fcb4f0f92 0x125425f8a750f26 0x1a0421a868b0656) (w 0x142c28981190cf6 0x10ec45b85570aba 0x17ac21b843f0886 0x22ec6348b9f0bfe)))) (q (q (q (w 0x12e444488b31172 0x25143fd85d100f6 0x1f2440687e50f72 0x12fe5e488bd169e) (w 0x1b6434683230cf9 0x1b023c9c8891172 0x1e4c3bc85a10d16 0x197433082910c0a)) (q (w 0x18f424287dd0c6a 0x22e445f88a909c6 0x1fec3e985d11166 0x1f2440687e5128a) (w 0x313c6164793969e 0x12ee5c3843f0976 0x1dd450487c30eaa 0x2ca426f84db0b42))) (q (q (w 0x25143d485d10b96 0x1f2440687e50f72 0x2e2c6324b2b969e 0x158459581e703da) (w 0x22f43c98653097e 0x1a6445988b91792 0x130225fc5c300f6 0x10fc3d0878f179e)) (q (w 0x9941b6824a8983 0xdc22fcc55d0bf2 0x1b54395437186fa 0x121c12c8019047a) (w 0x17c462687f10a96 0x22e421f84c10bd6 0x1e842e888891166 0x2fac63788be9657)))))) (q (q (q (q (q (w 0x1ec25c88bb1762 0x1f0c5c34b9f8456 0x12142b285630eea 0x22e421f84c11656) (w 0x13062e888891166 0x110c2ae811918a5 0x137c2f58a09086e 0x172434585ff092a)) (q (w 0x19ec3408af9086a 0x2164285852d03c2 0x22dc6348c4116ce 0x1ea43dc87e50982) (w 0x25144b9880d0ca6 0x2e7c45e85d10f26 0x222445988b91176 0x167c03d86990972))) (q (q (w 0x1ec5d888068887 0x22da296c5610b3e 0x79c260883d0b02 0x20345948bfb0f72) (w 0x158429688bd12e6 0x167c03d86990886 0x110e2fc86b480f7 0x1ee2e1807b097d)) (q (w 0x12fe216847715f1 0x130640687e50cf5 0x1ad2296c3530d2d 0x1b7c33145c3875e) (w 0x189c11086968bf3 0x1e4e3f2880c8dbf 0x26a2595c4d90cdd 0x7fc2e54b7996f2)))) (q (q (q (w 0x2ec61d886b0973f 0x20f44588569173d 0x2f8a5cfc3b10756 0x1940684bc989c6) (w 0x2fae04e81d4979f 0x7cc4398c3f188d 0x20f45948c3f83ce 0x313e2b0853f0b02)) (q (w 0x216440f8b3b17ad 0x14cc29b88731162 0x79c0ff81f303fa 0x1ff229bc83d0b12) (w 0x134c30a8b6917ea 0x160c21a848b1142 0x1ec45a88bb0a6e 0x1364594847b0d56))) (q (q (w 0x15844a287a90b8a 0x13644034537989e 0x2f5e22985f4900f 0x207c5fac18f17d5) (w 0x7cc0fe887310b2 0x14b42084c4f83ce 0x2da445883bd0d5e 0x160c21a848b09a6)) (q (w 0x22ec627883d0b0a 0x2ca403d88b518a7 0x25143d485c509b2 0xfc5514c658ac2) (w 0x2f7c63088729547 0x2294254859d0862 0x31be45d866b1672 0x2daa29bc53718c9))))) (q (q (q (q (w 0x17aa632c4cf08de 0x271c21b88bd0ba2 0x1a4c3584c75899e 0x2f0e1858bc31756) (w 0x31e6179871b0e79 0x308263dc52f0869 0x305c2fe4c2198da 0x114c5eb861d0aba)) (q (w 0x30862ff8c2098fb 0x31fe31186150499 0x17fc30a8be3117d 0x1ad45cf8b789903) (w 0x11142f54c819902 0x39435686cb0bfe 0x174433d86810d06 0x321619388ae9907))) (q (q (w 0x1a0434186b1173e 0x301c3584c878cf6 0x122c5ab8c749913 0x17fc3d487b9187e) (w 0x2514406883d086a 0x8ac63e8c1d17ae 0x22ec45b8b970a26 0x2de25abc07b116a)) (q (w 0x301a5bcc6b50762 0x1a3436c86b105de 0x1b043bc82970d06 0x1ff431e84e90cbe) (w 0x2de42ff8615117e 0x15942b18569107a 0x1fec44488b31172 0x25143d487d31902)))) (q (q (q (w 0xffc3418c88980f 0x1ff431e865f0d82 0x2de42ff8615117e 0x301c5948c4f107a) (w 0x1fec3e9807b116a 0x14dc5ab822b128a 0x1b044528bb28ffb 0x1ab457c86830862)) (q (w 0x10dc5ff4b579176 0x174463a85eb0922 0x2ecc2ff8b569767 0xbc19486d697ff) (w 0x29d43bf8681115e 0x1574223850b0286 0x10dc22f801d0aae 0x222445985eb0bda))) (q (q (w 0x20f46108329916e 0x22dc2e485c5187e 0x301c26c8bfe980f 0x1ea43fd87b90fca) (w 0x22dc2e88945101a 0x315a5ffc07b116a 0x2da42038b290d76 0x19bc16b8bc31162)) (q (w 0x31a4311863b086a 0x120c24588a90c66 0x17ac21b84cf09aa 0x22d445d8b570bfe) (w 0x1fec3b085d100f6 0x20343f287b9128a 0x22f45ff8b4f0f92 0x2e7c642867c96af))))))))) (q (q (q (q (q (q (q (q (w 0x17fc35686b50d06 0x171464385410bd6 0x1ee43f28b5709b2 0x17444a2880d0f52) (w 0x14dc3fe88bd17fe 0x271c5ea84d48a6f 0xdf435947fd88a6 0x1a0c35b4b578d06)) (q (w 0x2f0e3d78660973f 0x15242a2801b0891 0x1ff407b855c8037 0x15723fecb9708a6) (w 0x30543d64a7594ea 0x1242694bd58f56 0x157460b883c97ff 0x2d02603c5610aea))) (q (q (w 0x28dc12585130292 0x11ec2458491086a 0x9a445d87fd138e 0x305634286a28ffb) (w 0x13642e287ad1272 0x17fc1348c070ffa 0x23042298bd70bfa 0x1ec45a822b0a6e)) (q (w 0x25143fd8b608f5b 0x12545fe4c17917e 0x14342ff8465114a 0x279449c85450d46) (w 0xf5c36287fb1002 0x2da441e88b1175a 0x2f542e385c5189e 0x179c45988b90d0a)))) (q (q (q (w 0x134c21b8c170ca6 0x22dc03d88b5099e 0x20f460886c49843 0x171c3f68c4f13fa) (w 0x1a142ff8bd50d46 0x122c60b87ed914a 0x201c03d88b51842 0x14dc46087ad14aa)) (q (w 0x743be84468f5b 0x13a434385ed0e42 0x1eec5c8860109da 0x1ec45988b9117e) (w 0x1eee40687b9117a 0x122c248857b14e9 0x30fc41e88bb099e 0x2f7c62348078a7e))) (q (q (w 0x17fc3388b8b10e6 0x1eec40384370bd6 0x1ec45a8b290b8a 0x1ee44a287a90ba2) (w 0x14fc46088bd101a 0x19ec34d8bb28f77 0x1eec2b080e90a16 0x1ee42e8807b116a)) (q (w 0x230445e880d0fca 0x207c6018b7081d3 0x22fc33d84fb0a16 0x20f419486010d36) (w 0x17142e485610aea 0x22d429f80e909b2 0x25143d485d100f6 0x22f440687e50f72))))) (q (q (q (q (w 0xa4431a40e99182 0x95410b86410cbe 0x1a2435485ed0eea 0x180427684e90d0e) (w 0x22cc45c88bf1722 0x1fac3e985d11112 0x1f2440687b9128a 0x1fb2194c8bd169e)) (q (w 0x171426c84cf0916 0x125c01f876e8f77 0x19ac31d86330c6a 0x143c00c85ff0c0e) (w 0x15142a585eb0a1a 0xca43dd84370be2 0x22dc52a85c509b2 0x222445988b901d2))) (q (q (w 0x1ea42e8807b116a 0x1ee44b987a1128a 0x22f45a787c9101a 0x1c843be403f9182) (w 0x14dc3d6803e81d3 0xbac17786d8807f 0x182411985ec8653 0x182609781ca8a6f)) (q (w 0x10423d6c1391795 0x5c22447bb8756 0x29d60a4855a8fdb 0x2a9a5b8c4a90cd5) (w 0x18844524aa789e6 0x2baa5c8c43509ee 0x10c42c34bb389ee 0x12a43fc4bcb8856)))) (q (q (q (w 0x2f5615784128ff3 0x2bca5b8cb711149 0x1ebc2e547f98ff2 0x17fc3fe84d90cba) (w 0x1ff62298bd70bfa 0x294c31a87dd1545 0x2d3c36488a90f92 0x1ec45988b90ba2)) (q (w 0x27aa454c8bf0c7a 0x4643ef84d712d6 0x155c2ae865d0b2e 0x1ff42ff85610b7a) (w 0x22d401f845317ae 0x1fb452647fd80f6 0x1fb6406879f0a96 0x61c31b80390391))) (q (q (w 0x22b43f649eb850e 0x13b43bc8a090eda 0x1fb62d285a10b7a 0x312c456c5670b95) (w 0x25ac3d489eb0fda 0x2d3c39189450f92 0x22a445e87fd116e 0x22cc45c88bf0c7a)) (q (w 0x16942d0807b1112 0x18545eb47ed807e 0x2a8e2ff88a48ffb 0x134c21b848b0bd6) (w 0x13342ce4af389aa 0x18d2601c55f17bf 0x19ec34086b9079a 0x4640be8c030a16)))))) (q (q (q (q (q (w 0x2bcc0388a4d0392 0x13643fe88bd0ba2 0x1ee44b587a90b96 0x1c8c4a287c90fc6) (w 0x1fb42cf8b4f101a 0x1ec45a803f0456 0x27ac24486329823 0x2ff431d87830ba2)) (q (w 0x119426c866b1412 0x1ea435185cb0bfe 0x25143e4893912d6 0x194c5a7880d0e46) (w 0x30444f5c8c10d0a 0x16942d088b31172 0x1ec01f822b0fda 0x144c57f859c9823))) (q (q (w 0x5f457984f31722 0x1ee45268bbb00e2 0x17fc63a4aff901a 0x144c2cb8af91322) (w 0x2bfc08c855b0aba 0x203445e87b90ba2 0x22d411588bb0ffa 0x18646034aff80f6)) (q (w 0x301e2298bd70bfa 0x22f42e887931859 0x15c45048755180e 0x158457f88c10d0a) (w 0x22cc45c88b71822 0x22d42d285a10b3e 0xfc11587ed00f6 0x10dc630854a8f27)))) (q (q (q (w 0x185445285f50862 0x11942f54aff8456 0x61c36b877908ba 0x29340e4812d024e) (w 0x22f42e88af300e2 0x1ea42e584d915fe 0x25143cf87b912d6 0x22cc45c880d0e46)) (q (w 0x2bfe03d88b51112 0x27aa603c0c30055 0x168445988b915fe 0x8ac3f6807b0b4a) (w 0x320a4f5c793007e 0x15042a18bbb030e 0x320445e85d1170e 0x1f8c3dc8a530f52))) (q (q (w 0x2d3c40686c9128a 0x158444488b31172 0x159429f8a550ace 0x159450487750f86) (w 0x194c3c989eb0b7a 0x22cc45c822b0fda 0x150601f85a50b42 0x1e4e351846517f9)) (q (w 0x1fb63d487eb0b96 0x2b440a385191805 0x312a4f5c18f03aa 0x1ea42788b1d0ace) (w 0x22fc454863d128a 0x31ba52ac8b31172 0x152c2a284d90a16 0x25cc3d487a10b96))))) (q (q (q (q (w 0x2ea257fc615128a 0x10dc57f4ba98146 0x295411586150bea 0x22dc0c78beb103e) (w 0x21642a0887313d6 0x1ec45a859f0b52 0x2bfe01f85a10b4a 0x4642ce84cd03b1)) (q (w 0x17d42a58c118a16 0x1a9c2ff846106b6 0x22cc45c86a317fa 0x2b7c125435b8bce) (w 0x17f426a861915a2 0x305e115818f0bea 0x10dc2a58c110a89 0x26d42e584d9182e))) (q (q (w 0x2794404835b0fe6 0x2bfc46086850fda 0x8ac45988b90bce 0x2fac40f8a550ca6) (w 0x21cc4f588b7031e 0x167c2d488590a82 0x16842d2807b116a 0xa1c31c435b807e)) (q (w 0x133c36b84830fdb 0x2c9a3f9c437088a 0x2e1c00c825906ba 0x1fcc2f885eb0a96) (w 0x2b4439687c301ba 0x13bc57987790eea 0x1f243dc85cb09b2 0x2d3c40687a90f42)))) (q (q (q (w 0x22f42e8894512e6 0x222445988b906b6 0x2fac40f8a550ca6 0x21cc4f588b7031e) (w 0x167c2d488590a82 0x16842d2807b116a 0x1eb40e9435b807e 0x22dc1ad8569107a)) (q (w 0x1ec45a859f13d6 0x21642a08873031e 0x2e5a1adc03f0b52 0xd76229855d01ee) (w 0x3ee07d80f31681 0x15062fa847b12bd 0xefe30e83bf0d69 0x253a3d6c44f18b1))) (q (q (w 0x98c12547f389b2 0x27ae25784349113 0x1b6211ec6050479 0x196c2044a558526) (w 0x24e43b085cb0d52 0x25cc4068945136a 0x20f46298b7895ff 0x22c2608c22b189e)) (q (w 0xdf41fe83d7081a 0x23043428b270d86 0x19842ff82d71822 0x25143e987fb0cba) (w 0x22d41ad85c10b7e 0xfc45f863d00f6 0x15142858c2e982f 0x17d445b84370992))))))) (q (q (q (q (q (q (w 0x1f4c32e85ff17ae 0x305c4b989450f42 0x16fc2cf88bf0c7a 0x8ac2d488590b82) (w 0x1ec45a803f06b6 0x304630a8c10917f 0x1672403c453100d 0x142c2458b8b176e)) (q (w 0x17fc2a288a51316 0x24e45fe86a308c2 0x22e44b9880d0f42 0xd6c2df859f1166) (w 0x16a442c85a50b42 0x194c01f807b116a 0x1b45f588729173 0x6c40d982ad1342))) (q (q (w 0x12442458435021e 0x313c41e88bb0b3a 0x201c45c88b69177 0x179c60888c10d0a) (w 0x22fc03d88b506b6 0x22ec07b8ad0900f 0x21cc0c781d503a6 0x13ec27b881f03d6)) (q (w 0xd6c2cf88bf100e 0x22d401f85a910b2 0xee45d4480780f6 0xfbc4d08bab10e6) (w 0x2da44588bad07da 0x7ac54988729173 0x22e457984fb103e 0x22a42e8880d0f72)))) (q (q (q (w 0x16942d08807117a 0x313c41e85a910b2 0x1ec45a803f06b6 0x1ee0c581d0807f) (w 0x10421adc6010cc5 0x1a144ed48078772 0x216628d859c903f 0xf4a439c31f06e5)) (q (w 0x1d241b248a98dc6 0x10d4259866a9173 0xd8c3a285ea9177 0x22f630a85f48e8b) (w 0x2bea45fc3bb0d69 0x14d434b49a1812a 0x2c725b4c6af13b7 0x1aba5c5c4f11786))) (q (q (w 0x4fc0eb4ba986a6 0x2eb604e81d69757 0x1a3e348868f0c8d 0xcf2348c0f7041d) (w 0x96c14c84a10a4a 0x27a214cc1a30342 0xe5c469433d8316 0x2ede0a0883e8a4b)) (q (w 0x2eda5e1c04d0421 0x2ede46989f90aea 0x1b1a5fec30305a5 0x9e41684c1187ca) (w 0x182c3068646982f 0xcf60c6833c9843 0x1b5a617c68511a5 0x101261fc185030e))))) (q (q (q (q (w 0x1b12623c38f07ce 0xb743694c4b867e 0xe342024c4f85b2 0xb7410b4c5387b2) (w 0x2c4f44c5785b2 0x208262cc8cd001a 0xb244444c6189ca 0x22263428b948593)) (q (w 0x7625cac30705a1 0x135a637c1950272 0x93c16a4c75814a 0x2a6416a4c7d9592) (w 0x4844f14c8185a6 0x320e18382d293c7 0x1352642c2450bed 0x10b42c64c87814e))) (q (q (w 0xee420a458b8b16 0x1042644c30f0b1b 0x32361f68c8b8766 0x1042647c30916e5) (w 0xfb462c4c9187da 0x9a41274c9387de 0x325e12282ce992b 0x22bc4d8809b18c1)) (q (w 0x208404e88c69363 0x1b2630c4f109c6 0x32660d881b3055a 0x326e1d983b918b1) (w 0xb5264ec44f0869 0x2a641694c9f845a 0x328616a8ac49533 0x28fa651c22b0bf9)))) (q (q (q (w 0x3ec22984d7008e 0x214a652c7671472 0xdec55d4ca783ee 0x257c52c8a3a9953) (w 0x155c2b08c23110e 0x22143b384830992 0x28e451e84350a26 0x1f5c51d4cab8456)) (q (w 0x16744438a81194a 0x28f42b089231846 0x224a3ebc4d91472 0x1b941f58abb0756) (w 0x28fc0c988530b52 0x14e41be859d01e6 0x221c58186b50d06 0x17443da85ff0c02))) (q (q (w 0x156c5cb84371476 0x18f465587d70aae 0x13ec21a88850a26 0x28f426c84f509f2) (w 0x28fa1f5c7671472 0x2643ebc59d01e6 0x28f458184d30a72 0x28e42ad8767138e)) (q (w 0x25442dd87b49957 0x221c30085d11502 0x28ec3dac63d0b77 0x28e41f58767138e) (w 0x155c6558437110a 0x28f421a83eb1472 0x308c3fb87b492a3 0x1d9c4e38a3b12a2)))))) (q (q (q (q (q (w 0x28f44428a3907d6 0x6441f288528f6b 0x18f41418a3f0fb6 0x16740be8b430ba2) (w 0x28e43b389c71476 0x2b6c4de86348fef 0x17441f2863d0506 0x26f61f28b1492a3)) (q (w 0xf9452d8aaf15b5 0x31044a88852955f 0x24d456287f70b3e 0x271c51d8a3d0f6a) (w 0x28e43b383eb110a 0xfac3b38a3915d6 0x1d9c04c84d28f6b 0x2bd431a47f787d6))) (q (q (w 0x1edc4f787c9057e 0x17fc14185eb0f7a 0x28ec2ce8b390ba2 0x134c0388437138e) (w 0x28f451c8767099e 0x18ec4ab8ba695d7 0x174452d89bd0eb2 0x2bac0be819110a6)) (q (w 0x134c21b809f158a 0x28ec28c87b5099e 0x28e41f58767138e 0x1ed43fb8a3e8f6b) (w 0x9e41418ca08f6b 0x1f240a48639192a 0x2bcc2bc87b70ab6 0x10d42e887f9114a)))) (q (q (q (w 0x1354229844d1476 0x14642458483147a 0x1ed424883eb147e 0x17f23fbca390ece) (w 0x8ac3fc8a79045a 0x2a043f58a7e937b 0x28ec11b83650e7e 0x1c44de847b1836)) (q (w 0xe2c08c809f158a 0x258c2ab8c23110e 0x2aec51e848b1582 0x1fdc266855f0292) (w 0x28e41f58a3f0a32 0xfae3b387b50922 0x1fde51c8149147d 0x8dc5628a9918f9))) (q (q (w 0x1fdc2f88abb045a 0x15e43e5855b0f72 0x14642e885bb165e 0x133451d8a3f086a) (w 0x28f421b8453089a 0x124424584831472 0xfac442863d0ece 0x296444345bb8f6a)) (q (w 0x14642ab85611846 0x120c51c8a3d147e 0x1ed43b384910916 0x26f62dd83eb110a) (w 0xd74611822b0a81 0x1d9c51c8a3d147e 0x29644de8a3a94b3 0x122c24883eb0b76))))) (q (q (q (q (w 0x2a0a1f5c7670f6a 0x2aec1c585d11502 0x221c2af81190fee 0x155c2bd89631846) (w 0x16722ddca3d1472 0x133c26b8923008e 0x28f42dd87b58922 0x16ee51c85570ece)) (q (w 0x133c3da89230fad 0x155c2af85bb0916 0x16ee3b38a39147a 0x26f63d589fd15b5) (w 0x136427985cd110a 0x13c450d8ada9477 0x15431d84b69437 0x1c2c4fe81a30d8e))) (q (q (w 0x1aa02ac7b30f56 0x1ae33784b70552 0x1dc408182590e39 0x1e140d085f10bd6) (w 0x1fec244870b1252 0x1b1c143827f100a 0x1ac31d8a6d0fb6 0x28ec02a85cd09de)) (q (w 0x21e443784b9092a 0x16a450d888510fe 0x206442983e503ee 0xdec4948a8880ab) (w 0x1b943ae8abb0ff6 0x16a402a8c231502 0x3e40c885d110a6 0xfac51e859d02fa)))) (q (q (q (w 0x15843b38a3f086e 0x15651c85bb0aa6 0x224c3de876b18ed 0x17fc16b83050bd6) (w 0x286c442866b0cde 0x12cc0fb85d107ca 0x134c21a88530152 0x167c4c685331882)) (q (w 0x28f42b0855300aa 0x113421b83eb1032 0x1563b38a390b76 0x1ac42ff837d0e89) (w 0x1b943418a810d5a 0x310442985d1064e 0x1fdc3eb8abb0b3e 0x28f402a855b0232))) (q (q (w 0x1d9c2dd844d086e 0xef40a640559472 0xdf420288930756 0x1d743418a810d62) (w 0x1ef43db876b13fa 0x2fe4356406b87ca 0x136454a89628207 0x200c59c8143136a)) (q (w 0x1b943ae88851576 0x40c4438a810c02 0x154c03585eb0bfe 0x214c0fb859f086e) (w 0x28e43b3844d1882 0x17441f58819147a 0x22145758ac48dcb 0x15842698a1b014a)))))))) (q (q (q (q (q (q (q (w 0xf94372855b131a 0x7dc2cf80550012 0x16ec2268c4110a6 0x206451e8a390ece) (w 0x1b944c6470b87d6 0x16ec51e870b1686 0x1540048a390ece 0x1c2e3418b2c8dcb)) (q (w 0x1fec0d0875d0202 0x1d6c3a989910e12 0x2b144a88a5b110a 0x1ac2f8822d05aa) (w 0x10dc2f38a3d0aa6 0x20640fb83e51472 0x1d72035c5a907d6 0x1eac61189fd1502))) (q (q (w 0x156c2b085cd1476 0xf940fb85a900d6 0x11c2e8885309b2 0x5f40c98b43009a) (w 0x15400486e50b3a 0x20643b38a39147a 0x1d7202ac5bb07d6 0x156c4fe80eb0e16)) (q (w 0x1fe45798c230f6e 0xf94536863d110a 0x132424185e70b52 0x11342458435099a) (w 0x42e0858c9880d7 0x164c2e8806b10a6 0x124421a8a3f0b36 0x16ec22680550916)))) (q (q (q (w 0xfac3b38a39147a 0x2be436f8b0280ab 0x19ec537865c80d7 0x16ee4438a810c02) (w 0x8b418f83271951 0x24a440485ed0d02 0x27122e6c65d0fa6 0x19ec13f868d0d16)) (q (w 0x1b7e3e388090c6a 0xb9c56280a5147d 0x180c36f87d315c6 0x15444b085cd0c0a) (w 0x10d424a806b0a9e 0x21e44378767147a 0x144c28c85e710fe 0x2064278863d0b76))) (q (q (w 0x28e42e8888507d6 0x133a2e6c0550a16 0x1734226857d097e 0x2214278863d0b76) (w 0xfac40c8767147a 0x165c51c85d10a16 0x13dc26744bf80aa 0x25f459a85ea8b77)) (q (w 0x1f3c3e589ef0f72 0x173431d86348b9b 0x10456284b70506 0x10dc0388a3f014a) (w 0x10d427984cf09a6 0x16442cb84bf1766 0x144c28c8767147a 0x15651c80550ba2))))) (q (q (q (q (w 0xd9225fc71d0f09 0x1a0c1be867b14e2 0x15022e6c6ad0d6a 0x8ac61184351826) (w 0x220c2298a3d0916 0x28e4289876700aa 0x155c348855c8dbf 0x1fd41c588b88dcb)) (q (w 0x4643fb86a31576 0x2d044438a8112c6 0x158436f8c230af6 0x17f42ff822d0dca) (w 0x114c51e822b0bea 0x122c51c80551106 0x167236fc7670922 0x1b944918a3f0a32))) (q (q (w 0x28e422989c7147a 0x220c36f8ca50ece 0x1d9c2298ca300aa 0x1c2e51c80551106) (w 0x28e43a2c4531945 0x1d763b380551106 0x1f4c2468ab51109 0x17fc23b893b086a)) (q (w 0x8ac14185f50586 0x271c1f58819147a 0x1c2c0528ac500e2 0x28e422986df09ae) (w 0x8b43b380551106 0x1ed45cb43eb8eba 0x114c38583eb0a26 0x28e451e80551106)))) (q (q (q (w 0xb0202ac5b30ece 0xa0c4b843eb8e72 0x51c50f46df95c6 0x29c2e98acb0e17) (w 0x174e02a82b30142 0x2b2a39cc14715d9 0x2acc39c875d832e 0x2afa3b3c5d300aa)) (q (w 0x1d9c0ea4771870a 0x10222e9c5d300aa 0x3d4109476793be 0xb540268c808f57) (w 0x1ede32286c28f6b 0x15439c875d03a9 0x146457047399566 0x1ef61498a7c8ebb))) (q (q (w 0x1540cb81951595 0x1f2e249859c8f8f 0x1f3e2c784310a66 0x174a3ebc24906f1) (w 0xb523edc055135a 0x6543fac211041e 0x29c3ed81970fef 0x1d9a2e9c0550ba6)) (q (w 0x9a41254767870a 0xd823edc5f50bfa 0x7d420347f9864e 0x173c31c480387ba) (w 0x1b6e36d82be9013 0x1b7415f8bc706c5 0xf3c3ac87570fde 0x1ccc1b3475987ca)))))) (q (q (q (q (q (w 0x74a399c2371556 0x51c41d4929828e 0x52c56f89cc92a3 0x17f24b1c055039e) (w 0xf9450c497188a6 0x2a4c0be87a7064e 0x114c3c0823703aa 0x1dc61ef8770931b)) (q (w 0x218a4c8c9d703a9 0x113c2ce8c410eb2 0x2a443ed8893099a 0x211c39981fd1202) (w 0x46409c80f7064e 0x65456f81d31192 0x1c404e8829139a 0x22dc11582831322))) (q (q (w 0x174c02a8ab311fe 0x114c3ed48ff8b5e 0xc9c3998781139b 0x174c08c8963111e) (w 0x2b44141821500e2 0x15447f870b0146 0xb8c209889293af 0x223c36d83f705ae)) (q (w 0x5f40c7821b043a 0xa0c4eb81d31426 0x2b44051809d001e 0x1c402a88ff0e16) (w 0x21823e3c7c70db7 0x11442ce8c410eb2 0x1dc43ed88930aaa 0x209c39981fd0e62)))) (q (q (q (w 0x211404a804b064e 0x258c0a08899111e 0xa0c3e381d30232 0x1b6c47a88b50456) (w 0x1c2c2d885d300e2 0x27a236dc05511fe 0x52c51b84d7131a 0x75c0cb859b0232)) (q (w 0x1c2c36d873903aa 0x1562e9805511fe 0x884132833106e9 0x29f22e9cba3049a) (w 0x2aba36dc2390462 0x293c48847318b52 0x106407484468e67 0x1ce6256850881d3))) (q (q (w 0x24223acc9ef0579 0x1dc62ef85e117ae 0x1f1e295854f12c1 0x223e20f85d714f9) (w 0x1572449c4830c71 0x302245ac47b08e2 0x1a1435248ff8ac2 0x26361718c7692c7)) (q (w 0x275e0ca80f703b1 0x21ca4efc145135d 0x1b8c15e83cf045a 0x1eac1b9487393de) (w 0x11c426a4a1b86f2 0x17da50fc4f7114a 0xf841e74a378c2a 0x174431a4a398642))))) (q (q (q (q (w 0x8b457b4a3b8506 0x28fe2388458947b 0x116252cc3450661 0x6340ea4a6d88de) (w 0x29c62e8867c94df 0x206253cc6210cd5 0x209a541c081011e 0x2a0e541887b00fa)) (q (w 0x198a544c43f0989 0x23c5264a9189ce 0x2a660978548952b 0x2aae43b81eb1045) (w 0x2ace43d817f10c1 0x2aee442817f10d5 0x235a55fc4e30985 0x197432f84e305ca))) (q (q (w 0x2b1656787229583 0x23c43b4acb87be 0xa8c1464ad191ae 0x2bb60ca8a0c95d7) (w 0x2c108820f059d 0xb3c023820e95eb 0x3457a4af785a2 0x2204005877a95eb)) (q (w 0x270a57cc881001a 0x2c5646e800b001a 0x19b433884af14ed 0x2e9e050821c965b) (w 0x8425e3c0a11385 0x2fe617d82cf0512 0x115260dc4371945 0x3e456f4c999712)))) (q (q (q (w 0x10fc46c4ca186f6 0x6544e14ca591be 0x9ac13282ce9953 0x32b621b85fc9957) (w 0xb3264ccc991945 0x23e2657c26b04ca 0x284a658c4e509e2 0x20d2659c14b032a)) (q (w 0x32ca65ac86d0aea 0x22d43144cb3832e 0x157c23787ce996f 0x3f419847cf8a32) (w 0x32ee28c8b409973 0x32f61678265049d 0xa32494c18b1251 0x32be0ea8caf009a))) (q (q (w 0x32fe04d80a1001d 0x284a660c14b1425 0x20ca661c14b012a 0x233a662c8fb09ca) (w 0x2044104cc78ba2 0x6cc25a806c9993 0xeec20a406d835e 0x332e04b877a896b)) (q (w 0x1abc358847b1699 0x10b45a686b4999b 0x333e66686970a6a 0x96c19d849d101d) (w 0x1b0c360865d052e 0x44011480f8cbe 0x10ac283401188d2 0x10c428145058a0a))))))) (q (q (q (q (q (q (w 0x334604c877a8a0f 0xa32669c4e30b91 0x32ac66ac2d30092 0x32ae1358265043e) (w 0x5ca66bc6010cbd 0x1db43694cd9804e 0x33763f2868099b7 0x1eaa66fc4ff0869)) (q (w 0xb4c1b98379014a 0x2f8631e8be099c3 0x1aac139847b0c55 0x3396141863499c7) (w 0x15842b386b5110d 0xfcc11283f499cf 0xfd61d5837287e7 0x33a60ff83851741))) (q (q (w 0x25662e889590d91 0x2142675c4770c55 0x211a676c5670ad2 0x15d441b4cef8aea) (w 0xbf41d3841499e3 0x32860a28ca099e7 0x83a67ac3491971 0x241267bc195032e)) (q (w 0x23c2677cced19de 0xdca67cc8450ad2 0x1f4c32e4cfb8692 0x155c2388b6699fb) (w 0x3406005820e99ff 0xcc2681c049059d 0x34161bc837301ea 0x2be2683c14310f9)))) (q (q (q (w 0xb4a684c3ef07da 0xed457c4d039a06 0x9a41694d0b8776 0x10ac50f4d0d84de) (w 0x343e3118b2c943f 0x34462ab84710d69 0x344e2b086b519dd 0x176420c843917a1)) (q (w 0x7b4100881897a3 0xc441858c589a2b 0x234427188c69a2f 0xc241878c589a33) (w 0x347604788c69a37 0x162268fc13913d1 0x1942690c42b0862 0x17845a646518bc6))) (q (q (w 0x277e0a589de969b 0x2aaa64dc3a91935 0x95c0084aab9a2a 0x95e04e8cd08023) (w 0x29e2668c13f1a3d 0x16dc54c44f789ee 0x2a662dc8b9c94f3 0x31a25cec5af18b5)) (q (w 0x16dc626442f885e 0x316e02a803e989b 0x223a304c5b70c11 0x15f4688488f841a) (w 0x33365278ccc98d3 0x2f42687c21f1a1d 0x89c59e4bd1887e 0x228621588a0967b))))) (q (q (q (q (w 0x3082323c5db0c8d 0x176c3474c218bb2 0x1b6e10386da8d1f 0x278a409c5d91025) (w 0x16dc4a049e38b6e 0x25062d88abe8b6f 0x2fea55fc5b119a5 0x2042624bfb8b62)) (q (w 0x334e2d7843f09ca 0x24e36886f30125 0x1b2368ccab15e9 0x241f681090316) (w 0xed45d4841080db 0x34462e885ec8de7 0x218268ac5f31929 0xa3268fc81709ca))) (q (q (w 0x348e1678d03054a 0x2e22692c3a1081d 0x349e65184550456 0x3412694c9a310c5) (w 0x34b61a28d2b849a 0x34be2f085e30cd9 0xb3c698c2a30825 0x34d65ea8a469a67)) (q (w 0x34de1248243148d 0x2b7a66accd5059d 0x9246664d398316 0xdcc07a8a589a77) (w 0x34ec1bc4d3d86f2 0x35060f9885c9a7f 0x18aa6a1c04d15ed 0x8ac315c5f71712)))) (q (q (q (w 0x1c6c3a6839a9a8b 0x5146078ade9a8f 0x352e0508a6e9a93 0x74a3aec1490eb9) (w 0x91c6824d4d827e 0x35461168d109a9f 0x1aba445c88b0c21 0x83c50d4d538c2a)) (q (w 0x35560a287f49437 0x1dea6abc09b03ad 0xcb41b94d59814a 0x1abc1a483749ab7) (w 0x357e68484109abb 0x35126b0c3530821 0x343fa4d458492 0xbdc17e8d638016))) (q (q (w 0x2c00687809acb 0x35a617e82f71acf 0x35ae005800d0f61 0xe841d58d6d9222) (w 0x303a6b7c26b05ee 0x2df418e4c0f828a 0x35ce0a281d89ae3 0x76257dc0a115f5)) (q (w 0x2aa6bac0a1032e 0x285a6bbc2d31a06 0x348c3374a1787ae 0x2da65b48bee9af3) (w 0x20da6bdc14306e9 0x1a144884d079a0e 0x3434287b09afb 0x2e26becd7d0016)))))) (q (q (q (q (q (w 0x3410a496d92da 0x83a6bfc5df0016 0x1a5a6c0c00b001a 0x17fc35b4d838a5e) (w 0x361617e840e8d6f 0x1aa5bac5d116e9 0x26f455f4d878a72 0x362e08e86d69b13)) (q (w 0x1b6234ac5350d29 0x4ca6c6c7790d1a 0x2b8a6c7c6cf0df6 0xca43bc47af8f5e) (w 0x157c2378ae89b23 0x50c41b4d938ab6 0x365e17388189b2b 0xdca6ccc14906e9))) (q (q (w 0x202c5344d9b8492 0x17b26cec5a91017 0x2da26cfc5d10c02 0x10fc43d4da18c46) (w 0x1abc4ed86b49b47 0x276e1dd861d0d5f 0x20ea6d2c14b0fad 0x3441d4da7828a)) (q (w 0x8426d4c84b0016 0x2c44c4dab801a 0x231a6d6c8f5001a 0x26a26d7c8f7046e) (w 0x13f421a4db18c2a 0x36d66978af49b67 0x36de097811f108d 0x20526dcc1190ab5)))) (q (q (q (w 0xb426ddc1f703e6 0x4844644dbd851a 0x3a6dbcdb7107e 0x24246b34dbf8016) (w 0x370624186369acf 0x1c8a6e1c31f16dd 0x39c34047598eb2 0x371e27d86709b8b)) (q (w 0x250e55f808f1285 0x1ef26e4c12f06c9 0x372e16082bd006e 0x85a6e6c2e5080d) (w 0x373e2ee8255067e 0x27da45fc61d117d 0xc9c5654dd18dba 0x375634682169ba7))) (q (q (w 0x1ab25ecc68317b1 0x23826ebc5e50bc2 0xc6248ccad91232 0xe1c5d04ad984d6) (w 0x376618184129743 0x104a6edc09b1729 0x139c4384ddd8612 0x256e4ad86a49bbf)) (q (w 0x302a6f0c5a10ee9 0x1a143614de3872e 0x1a142df86c49bcb 0xf9e1f389489bcf) (w 0x26ba4a4c68516d9 0x204a6f4c1d5031a 0x170456d4deb8b4a 0x1fec3b083df18ee))))) (q (q (q (q (w 0x1de26f6c7d315c6 0x1b0a6f7c5a50b42 0x15c45a44df187ce 0x37862d28de09693) (w 0x1a8a6f2c63d1bc9 0x541204df388ca 0x8fa6fac2bd057e 0x34343154df78032)) (q (w 0xe0436c4df98bee 0x378436043818712 0x197c34e86c28d83 0x37f602c81ae9bf7) (w 0x28326ffc6bb0cf9 0x1c9c6fa4e018316 0x1c426a4df58da6 0x224e13c88929c07))) (q (q (w 0x381633086bf0b91 0x3412703c09b03a9 0x1f3431a4e099ab6 0x383605282d09c17) (w 0x2c4a707c6d71bdd 0x12443484e11831a 0x385624884d29c27 0x61c3654e178132)) (q (w 0x386e16b8bec9c33 0x2cb270ec17f10c5 0x1b2270fc999054a 0x1c8a710c63d1c16) (w 0x7b442b48a99152 0x13dc5b54e238b66 0x29962ff8a6489ef 0x14425b5c3df1c45)))) (q (q (w 0x1a0438f868b0f2a 0x1f8c13f81850cfa 0xf7c5a78acb16b2 0x21f45b588d88e3f) (w 0xd9c00a8a4c96d7 0x9fc0c2888f0256 0x1c7c0f68749050e 0x1543918acb16b2)) (w 0xc9c1ef889b11fa 0x21f45b5838306fe 0x5b5c8d91192 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(5,1026919682631073931),(6,1026919682631073939),(7,80274013634576),(8,1188999232510689289),(13,6937391252185562137352696987500616),(15,693282995252667918627511648273),(31,11677712430),(42,95),(53,75264487744119319828267208),(54,58337349292467098156687504),(61,716158662482223246),(73,1582191371073917348503010435743750),(116,247614002861602096447494873094),(125,1040449725315375251),(129,1121523865866707160),(133,544758000112440531846423511178),(139,116560246309013),(175,127007620407462),(213,121508719665298),(225,931039717331005828323848421448),(258,9799024675),(263,11208376458),(264,11476811914),(265,12013682826),(266,15234908298),(267,14905419600110310195234),(268,11342594186),(269,11611029642),(270,12147900554),(277,227),(286,727942899128487870845396770822),(287,10847144907794660253702),(288,10847144912192706764806),(293,100067236446375),(294,126455515512999),(295,126456052383911),(296,126456052433063),(299,932325396946477086),(312,109963579097225),(325,11678351531),(326,11544125578),(332,212523165492200682788326650029407069528578917757329434),(356,100067437764751),(397,8855306451275415355536),(402,2028404385074964498368057458114566),(404,123616834470152191827386402),(407,12215287987),(408,12081062034),(409,12215279762),(414,819742553893199926),(429,13577348635934461657136),(430,1040450275608486035),(440,824250001340702771),(448,123617129618052973334986786),(462,2434136757675242939008448914014232),(479,1121523315305160857),(499,15089887047995372142626),(500,130305953980554),(501,34155991687194967395319822),(505,12886450332),(506,1121502422369714342),(509,36574286196933771651694657),(517,69823878667341090608521391),(523,70124486732194071539032209),(532,14794739153262386675778),(535,136905372664009),(545,616564265785070719723181228206),(547,12027664488512367419398),(548,12027736546106405347334),(549,6775131975356348764950071230414920),(565,127243279833567804797796360),(580,1486230763086635018),(582,1085481323408703627),(593,199018182058061),(602,136902151110825),(605,2268364313928764102658378553999834012620274266463930015816),(607,12212194965348715659298),(608,63778251849810),(635,616566986052650306674447999178),(642,131955422773392),(643,959381633421082768),(648,1522263958689046546),(650,972895731307430035),(658,9150404751430072582169),(662,16443408573),(667,13208413748962376736809),(672,74962256293719262833090758),(701,1026940026482163865),(709,136354006220952),(710,106114684625049),(731,8296213655892576140887563882840074),(733,1085481323207401670),(737,1121523865061089449),(742,616564265231091863081573466134),(745,1035928531287326866),(764,4169432579004432777248),(772,10551929453568162258958),(775,13282160193960348811304),(776,13282196222757367775272),(777,13282196226605859799080),(786,1117024664621465768),(787,1080992019110232232),(788,1117020816129196200),(789,9150666051479267508390),(803,279807395206457740615961870370),(807,16108069036),(808,15906611372),(825,1085481871217631337),(839,299616854756740847033538379810),(840,116009685147786),(842,16645005529),(843,16443408564),(855,136904768422068),(859,1121530462130864233),(864,122417759283954160312582210),(868,3473502),(869,14351864145614343323654),(870,1035945575932575886),(871,14499438098204019736582),(872,8412548562510478172332),(873,14315123789751604543522),(874,14942159955973048975366),(875,15089733908562725388294),(876,15089887040847405711394),(877,2089335797133173826439968242941962),(878,3449143),(879,508950741579587598),(880,3514655),(881,3547451),(882,972895730300936330),(885,3252489),(887,3350797),(889,136904768495797),(890,3514641),(891,3547409),(892,3186967),(894,3318039),(895,3449113),(898,3318043),(899,3416349),(900,3514653),(901,14429708435),(902,3383583),(905,2482463),(906,1121530462063755417),(907,2351198),(908,3318049),(909,14499591230488700059682),(910,14647165183078376472610),(911,16617337856211327964083285545762177055),(912,14499591248083033849922),(913,3539038),(914,229255959691314),(915,3186983),(918,3350823),(919,19647258394225192691040270),(920,62125561323546),(921,15369437304),(922,2482270),(924,1080985420631179408),(927,3383607),(929,132504104698029),(930,127008023109798),(932,3547447),(937,3383611),(938,3187027),(940,423364756406353958),(942,1035946125621125267),(943,9799024707),(946,3088705),(947,19647073926779507122053142),(949,3547457),(950,3187015),(951,2028448957264014187361744988487686),(952,125908511481958),(953,3318099),(954,14942313105852063088706),(955,9799024741),(956,15052993570294320398402),(957,86871217618974),(960,126453636218982),(961,3187019),(964,3023183),(966,3481935),(967,3514703),(969,511804786775564539325184919369362681987138),(971,131951194357872),(973,2810177),(974,188574029463602),(975,3449175),(976,3514711),(979,85771705991196),(981,12013723786),(982,1121523315976560841),(983,194071386259504),(984,136349240868984),(986,96218408771726),(987,208914994397229),(988,3449191),(989,136902151209143),(990,16616688737389691836617105506075492358),(995,8412692696942356586638),(996,3416427),(997,8117513261617339646090),(998,3481963),(999,5030574912670027676660826580869258),(1000,10551929453568162258970),(1003,1040432681274695830),(1004,1657386792259026961),(1005,1040455772025569454),(1006,1657386792527913033),(1008,103916265373852),(1009,3416435),(1010,3449203),(1012,396360199998488593),(1014,199018181902347),(1015,3481903),(1016,396364600662482975),(1017,114905274056736),(1018,96217066487946),(1019,788217356367282314),(1020,170428060852262),(1022,9187564043226314367183),(1023,1441187618644819997),(1025,1441187618107924497),(1027,106115489931417),(1028,199026838945834),(1029,66526762467388),(1030,3440734),(1031,4237642502641024136902981601790237691821367330),(1032,6774859662702258768415708425093199),(1033,2454431560583041301546289728946210),(1038,1035943925054292115),(1039,4464508418343074988064),(1053,83572682735640),(1067,423374103127719968),(1068,8117531279314249793682),(1080,62128715857968),(1081,130873009199294453656182826),(1092,206723823378520),(1093,2434149150677748454006948261855266),(1095,29922832695026112912244742),(1097,199025229127778),(1098,34156139261156903793066016),(1100,113259496685646),(1102,963869287847886934),(1104,1035945575999725773),(1106,132506722107596),(1108,51681073381402),(1110,12987052815129321799712),(1114,128107534688406),(1116,1950089428668301334),(1117,72846340947973834312122568),(1118,1121528813870399686),(1119,1121523315305357481),(1151,118207567044679),(1164,8855301942176215605295),(1165,1504246261309063238),(1166,1504264403250921542),(1167,196819561537603),(1168,196819561537571),(1169,125359158403281),(1170,113813011112078),(1171,11142049619144025038865),(1172,118208171581587),(1173,2629919),(1174,1117019161626460249),(1175,423374103127654432),(1176,1292568831210160160),(1177,1117024659184681049),(1178,932357836364963985),(1179,232752374496471756036974493710),(1180,3449209),(1181,3383599),(1182,1585315452715278367),(1183,13872496542763753201752),(1184,1504264403250921486),(1185,279802862029813605686598426646),(1186,3383390),(1187,3088695),(1188,544997684231782488),(1189,544999332895195192),(1190,2891870),(1191,51682952740896),(1192,7932816107608877383704),(1193,1080990364070625361),(1194,1080950781651853342),(1195,3481959),(1196,56631157637158),(1197,544999333566332984),(1198,100615380738099),(1199,74962256293719262832951494),(1200,8412692695292820635790),(1201,206716307046456),(1202,3022942),(1203,508963938806399024),(1204,1026937277300465809),(1205,3547423),(1206,111526358554691710335696904),(1207,11142297321521979711530),(1208,1040455773166624934),(1209,3506270),(1210,1080949679992610877),(1211,846813858651195502013163159567),(1212,108205613165563492789141574),(1213,166029477404686),(1214,11142617133720371707918),(1215,111225640025567413313937456),(1216,1020099166546584232057572294688),(1217,7637848342013284106256),(1218,968374535870169230),(1219,175926222979120),(1220,208915330334773),(1221,132506722082992),(1222,1441187618040840209),(1223,7933005284633293947047),(1224,117658415644758),(1225,11179150264627227738126),(1226,1288059732078305294),(1227,2398346976349565222938),(1228,1121528814205984944),(1229,1044962122311065775),(1230,559606930624056423382736355374),(1231,1121523864993988761),(1232,10671497355),(1233,486440442171490333),(1234,118208171557017),(1235,118208171548814),(1236,8560329705972183711912),(1237,716157013415608374),(1238,113811198828698),(1239,117657543196758),(1240,6715330993791546343470),(1241,6715330995444974534702),(1242,3514721),(1243,2892097),(1244,132504104665257),(1245,28413151322158912619364374),(1246,194071386357820),(1247,3416379),(1248,2580767),(1249,105562915291200),(1250,2028448957264014187371642338213922),(1251,1040449725382910154),(1252,19647258394225192422604814),(1253,132506722107501),(1254,8523413693780991590574),(1255,1396217593001721878),(1256,1914056233065988110),(1257,16617114724944771795730637837180223498),(1258,126456722907200),(1259,116009148244110),(1260,963857741834346575),(1261,1121523313761747113),(1262,2629943),(1263,824246153117778006),(1264,2810167),(1265,26599578080260235488075790),(1266,3383639),(1267,1035928531555958934),(1268,100065357152310),(1269,1067478470241165512),(1270,423364756406321166),(1271,3547439),(1272,792729753295634571),(1273,106115489980589),(1274,1040432131183337622),(1275,170427993604118),(1276,1117010367546597430),(1277,2892119),(1278,3416445),(1279,11548112178695171801122),(1280,932341340804694166),(1281,113810125045899),(1282,614054529363309102598229131288),(1283,932341891634380959),(1284,14315123807345938333762),(1285,96217939001483),(1286,87421510426771),(1287,118761685434515),(1288,7084265876919165763648),(1289,100615381467274),(1290,788217356300238987),(1291,1085473625417834557),(1292,2213857014314992615446),(1293,101167351873674),(1294,172627352543258),(1295,132505044328590),(1296,12282224787),(1297,1116980129165295736),(1298,3383631),(1299,2892111),(1300,9187528005075795230806),(1301,1040432130981970062),(1302,7674777888649368551568),(1303,64685206127272410331078795),(1304,423374102322216989),(1305,13208413754460270542886),(1306,69823878608786598065922194),(1307,1121528813870399654),(1308,172627016982570),(1309,199018853228591),(1310,100615380688935),(1311,128108541427911),(1312,923324245609709708),(1313,232747236229651964539936358414),(1314,72846340956984881857487024),(1315,74962293209726508034556072),(1316,16443138194),(1317,1035914786183626779),(1318,423355959239426062),(1319,16711983288),(1320,132505715417264),(1321,3481969),(1322,123616354679158742481960994),(1323,131955691233424),(1324,12685041810),(1325,172626479915034),(1326,1116994424628682904),(1327,11806208971939372072977),(1328,972895727079022663),(1329,792727552393306248),(1330,132502963200105),(1331,1085469226834428073),(1332,208915330203708),(1333,7084382987553988771984),(1334,126458401571015),(1335,87421711663243),(1336,203417436610610),(1337,1855549573910167608),(1338,972895731106373779),(1339,15906472108),(1340,12617969311018801094687),(1341,106115221594291),(1342,2028404384168011861222355525255174),(1343,1693419988129865753),(1344,136350046003230),(1345,927828394320977935),(1346,132506990542897),(1347,166029410222094),(1348,100949106390486919353589774),(1349,55617118538808251510825103),(1350,119308287082633),(1351,199025228611682),(1352,13577312602188029493265),(1353,10671595662),(1354,3468343696068628963350),(1355,203417771982898),(1356,10551893412126692425745),(1357,170428060852246),(1358,1116976274834137143),(1359,1085473625417785500),(1360,136351119769643),(1361,132505111461993),(1362,113813212414094),(1363,1085492868750647503),(1364,7084261359569871495198),(1365,105563720646689),(1366,13208332681418425950255),(1367,508957338582097946),(1368,208923115028540),(1369,927828395126538267),(1370,1657386792259018769),(1371,203426093613106),(1372,1360165705768886314),(1373,1080950782457413659),(1374,203416228479031),(1375,1585329197416046624),(1376,111228776327857510518947887),(1377,7969930299079226622057),(1378,51681073446954),(1379,103915594293390),(1380,96218677321870),(1381,51681408991274),(1382,134704537428114),(1383,238048294354986),(1384,7600923336362504347663),(1385,113647919311264158063460408),(1386,1657421977235587152),(1387,1080959577744744497),(1388,8855301948225745174700),(1389,208914793332796),(1390,9150449786876590481433),(1391,100615985512595),(1392,1035946125889749142),(1393,202317723467824),(1394,1040449725315760270),(1395,105563585773629),(1396,1026942225639637192),(1397,12684976266),(1398,10671562899),(1399,118761685868742),(1400,8855301946026721869968),(1401,108207753123015370616922210),(1402,8412526042313250930856),(1403,792729753094414482),(1404,810742502202261534),(1405,11745353867),(1406,13892837515),(1407,36574175430889938740510752),(1408,136903694032953),(1409,75264635363109006095352008),(1410,1121515066820534441),(1411,932356186829086879),(1412,1035928531287400595),(1413,12953518129),(1414,12953493680),(1415,7121222421509420777611),(1416,136904768684244),(1417,87421510361227),(1418,864790096045736000),(1419,7261870236196289693586831184281622),(1420,12953518253),(1421,119311374598343),(1422,12987016786332369551377),(1423,136905573990569),(1424,6715398548333900587023),(1425,10551929440923711389721),(1426,828762948898046099),(1427,66526762434616),(1428,51683221241888),(1429,132506990280785),(1430,132506721845420),(1431,199019188731978),(1432,109412682498185),(1433,1121528813870252208),(1434,132505110650929),(1435,7626978365443625745080110658355225),(1436,1085495068847743184),(1437,990879339733221515),(1438,8892375597952793968813),(1439,10551960966121103007766),(1440,1040449725517127830),(1441,114363102093451),(1442,1657386792527921231),(1443,61057026490673648194666635),(1444,12987052815128784871456),(1445,106115221495953),(1446,1080992019110232231),(1447,3407966),(1448,51682952347677),(1449,63778922938460),(1450,226507180834876),(1451,1121523865060548665),(1452,51681073446938),(1453,51680402292762),(1454,423369154989801494),(1455,9187577554574280941721),(1456,208915330375772),(1457,12953452601),(1458,1950088878576943126),(1459,8486475169637500305608),(1460,9187523489936128270516),(1461,963875885588660310),(1462,4464634545523806421080),(1463,8486331036855090659496),(1464,132506722107595),(1465,106114684657821),(1466,1612355194636263494),(1467,950360688727310483),(1468,75264192600716640590872729),(1469,1044962122311065769),(1470,1121523315976364201),(1471,8560329705974331457736),(1472,1121530463808970968),(1473,208923651702844),(1474,1085497266327126161),(1475,7302553858654636807934968194465862),(1476,127008761258150),(1477,34156139324219942154534929),(1478,1121530461929537689),(1479,11437373169657520209951),(1480,9187564041576107335884),(1481,12322934004626561294410),(1482,1085463728873414798),(1483,1040450275608510671),(1484,1121528814205984976),(1485,10671538315),(1486,193519885656144),(1487,1121523865061097589),(1488,4464535439940503601184),(1489,100616455241874),(1490,123616539322239865447612450),(1491,815247750492995727),(1492,1121523863249158325),(1493,100615985504398),(1494,113810125013137),(1495,2028448957264014187371642271105058),(1496,1121530462130856089),(1497,1085485721589465289),(1498,7084401001952498221200),(1499,9150404803113427607606),(1500,114363102503054),(1501,423355959239458838),(1502,12952510513),(1503,100949106390483070995275783),(1504,12953550905),(1505,11476885650),(1506,1121523315238314134),(1507,7084337941660231131200),(1508,202317723664463),(1509,136354006221005),(1510,118761685827607),(1511,6494033123002691993736),(1512,297137346941367964621597106216),(1513,2271889873848535090615370251567138),(1514,130305081344173),(1515,1044962122311327951),(1516,136901546647641),(1517,12953518141),(1518,1026919683100868776),(1519,8117513262166759915663),(1520,62129387061328),(1521,202317723664464),(1522,75264524642109967228846280),(1523,136903694131257),(1524,14020647011079904788537),(1525,113810125045905),(1526,51681408974880),(1527,1121523865061171383),(1528,106115490046105),(1529,1855518784363036704),(1530,113810125070481),(1531,544999333566333016),(1532,1085463729074913426),(1533,62128581705807),(1534,869290946491195534),(1535,936862535503929483),(1536,199018853228618),(1537,66498853124626031253307535),(1538,8597155617034575487126),(1539,900817243528618121),(1540,118761685434439),(1541,1441187618913452057),(1542,113652604392412726822567977),(1543,828762947421692051),(1544,208914457788445),(1545,1085494518957662409),(1546,206716307046488),(1547,96768768458795),(1548,132504104698001),(1549,15503507527),(1550,1121523315976626377),(1551,1085495067505336465),(1552,299615645683329272013247643682),(1553,1121521666105204940),(1554,972895730301067417),(1555,12322848430735546228806),(1556,108206830817305543899406434),(1557,67963555842068352477073370509482319890),(1558,13652112894997371207764),(1559,136351656615990),(1560,68915893012521213693763723),(1561,132504104665233),(1562,14020070482157679116345),(1563,792356889777348883518696423456),(1564,132506654998729),(1565,203423812059186),(1566,203423812575348),(1567,15089733908563597942790),(1568,125359158263965),(1569,1441253589946597408),(1570,51683221176352),(1571,1441218405574549536),(1572,203417436438547),(1573,1711418439962665013),(1574,1540278906014392339),(1575,117269494144196338226946082),(1576,8117544791762399715482),(1577,1441187618443493401),(1578,9187564044325960188108),(1579,122105197422654854925770786),(1580,819754099772031030),(1581,1425454),(1582,8560329705974532849870),(1583,1121521666105114777),(1584,6715330993793694048310),(1585,136902151110809),(1586,8486479672687237652682),(1587,9187564043226448634072),(1588,1121514518809747640),(1589,136902151209113),(1590,1121523865061171353),(1591,87421443268750),(1592,389328223416177169592316521737857825644558),(1593,175926222979104),(1594,932356186829086859),(1595,175926222913568),(1596,2271877479334687806636249575604240),(1597,1103507267192979656),(1598,1035927981598785678),(1599,1121528814004191399),(1600,96218408665226),(1601,1085463728604979342),(1602,1044962122311000233),(1603,936862535235526815),(1604,106114214731921),(1605,106115490029721),(1606,106115020071065),(1607,106114483200145),(1608,106115221594269),(1609,7121294492848293650486),(1610,128108541165735),(1611,1040428282691272873),(1612,1040455773099507878),(1613,869296444452053046),(1614,8523422699330979070151),(1615,96218677100583),(1616,100616455315603),(1617,15503769766),(1618,8486466149785069477952),(1619,711654505246343185),(1620,864778550032547904),(1621,12416573609),(1622,127008760971335),(1623,6826083531776666624142),(1624,131955220422673),(1625,118209782210715),(1626,1116978479696125980),(1627,9150634525731381903510),(1628,14161445043),(1629,1040449725315334291),(1630,8486335539904828006570),(1631,788217355763310608),(1632,968374535870103690),(1633,7932924197847889485967),(1634,1117005966950203473),(1635,126456051818550),(1636,6715263404610951700495),(1637,6457072074813548388382),(1638,9187577558973266985127),(1639,75264487744119317680521383),(1640,716156463526002742),(1641,12322888959833657434129),(1642,96768768704678),(1643,13577348635934797389872),(1644,7969898747490334834833),(1645,12064621012759039246370),(1646,231453774987314),(1647,8892357580805304320145),(1648,7637780809464317075622),(1649,131957033476281),(1650,199018853187631),(1651,8560117999400060117022),(1652,423374102792110105),(1653,1117024664621293736),(1654,136349643120727),(1655,136353804386393),(1656,711652312129151006),(1657,106115154436265),(1658,16443400371),(1659,11208482971),(1660,963883580156223566),(1661,1103483076057931942),(1662,1855545176132223056),(1663,8597218685024632193230),(1664,8412526040113757872274),(1665,96768768655499),(1666,101167352152230),(1667,6752219982737719935000),(1668,7121294485151041167390),(1669,9187347845151808798750),(1670,128104850071694),(1671,136905372336297),(1672,196819561537574),(1673,1044952773643403353),(1674,128106460790951),(1675,8892199938323725557814),(1676,1080977172481056822),(1677,7121262966551994310710),(1678,7600878243190485016591),(1679,927827294809628700),(1680,119311374590104),(1681,130303940485286),(1682,869298094457921712),(1683,127007955992742),(1684,64683287219974100801421344),(1685,8486331036855224877224),(1686,69520208325863988520140968),(1687,16175112368),(1688,106114684657835),(1689,869291496851218598),(1690,614091105752709598493860536488),(1691,614091105974070521880817033383),(1692,100615985537171),(1693,75264635363083714307678375),(1694,103916198355110),(1695,75264635363083714307678358),(1696,864776894657339417),(1697,792729752087707787),(1698,9150666051476381884584),(1699,2028399433919380983149711151349784),(1700,101167351980179),(1701,96217939026059),(1702,100615985512601),(1703,1040432681274736809),(1704,196823789404263),(1705,1121530463808970936),(1706,6752296548333794738314),(1707,96217938968721),(1708,7637740263321761865758),(1709,828762948898177171),(1710,9187523484988258820246),(1711,7121271967152904314910),(1712,134703127920821),(1713,8412526041763293757582),(1714,8412584591307564245134),(1715,1035926881885814886),(1716,69521647212432485109850214),(1717,9150611980242568675448),(1718,1116991675178483832),(1719,7121276479000144109688),(1720,5050914272351927793952714355212432),(1721,824246153319178382),(1722,96217938968715),(1723,7600851288121161269392),(1724,1085481871218172070),(1725,968375087236792473),(1726,1116991675178483829),(1727,124806650757288),(1728,1026919682631073959),(1729,16443400372),(1730,869298094524981417),(1731,616568195126043881590753001672),(1732,508957340729835552),(1733,1012654900665982928595003260938),(1734,2373289537025348956958684753494050),(1735,1338772741642229448518014897045510),(1736,18777373889419200718953653516160606242),(1737,8412710711340798935190),(1738,7932924197298468274200),(1739,5829819707764255350814),(1740,968375087236792467),(1741,1040432681274720431),(1742,66526762205213),(1743,1612355194636263462),(1744,75264524470950089563996329),(1745,7600770183740147687454),(1746,8523364137141049614495),(1747,6752224486891466080280),(1748,810742502202212376),(1749,8412526040113959207050),(1750,927840490828922958),(1751,8486430115490425069607),(1752,75264524642109965081100456),(1753,8892357580805304287377),(1754,8892141388229699272872),(1755,963870386016215063),(1756,118761685925911),(1757,83572547657757),(1758,792729753228525706),(1759,68915413320611903080366096),(1760,199025228611626),(1761,8486331036854822174771),(1762,1666385741552508947),(1763,1085495067438088337),(1764,11437373169657520111647),(1765,3367548648892260790728930442054176270729756678),(1766,11806425149670160719904),(1767,14905496164052754554914),(1768,231450888945686),(1769,51681409032234),(1770,14905496187692254560290),(1771,16711983320),(1772,106115489980561),(1773,1085463728873529489),(1774,106115489964177),(1775,508958440241365009),(1776,1824012830908153922),(1777,1441218405574606873),(1778,208915330375740),(1779,1711434384827449377),(1780,7895922622209901838422),(1781,2454431560583373378968413519839266),(1782,226506979156016),(1783,1837523629790265410),(1784,1012749804368435523479396483106),(1785,13872496542762075299913),(1786,411078048925814595148352666896638757109794),(1787,10847144907794660253719),(1788,74962256293718159898493070),(1789,940945655496914586780666634288),(1790,6936682921528617214091),(1791,1666391792087965746),(1792,87421711753363),(1793,114363102445583),(1794,911230258555553512701020209184),(1795,96217939001489),(1796,101167352037523),(1797,233653469462570),(1798,932341891634380939),(1799,247616118039010497990624362502),(1800,87421711687819),(1801,950373334453117079),(1802,114363101986955),(1803,114363102011531),(1804,117570471080879848473903110),(1805,97313087823904),(1806,963856087935868955),(1807,9187564043776405405867),(1808,62128984408106),(1809,35738154893343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394478,get4 s2394478 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394478 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7d44238e0110c5 0x28441489af03f6 0x4e403d4e258136 0x28457689ae80f7) (w 0x9e416b82d09c4f 0xd9a714cacb17da 0x38b608c8e2b845a 0x38be08c817d03a5)) (q (w 0x1cfc3a98a9b07a2 0xc9c1ef84050ec2 0x1547138e288e7f 0x236439f8385108e) (w 0x26ba39fc8c9064e 0x286411682d5009a 0x75408c817d01e6 0x1cfc7128a1983ae))) (q (q (w 0x23641ef8b6b064e 0xfbc44e473f9192 0xf4c0388c1696d7 0xee444e4c178392) (w 0x3234209841507de 0x38a611682ce9c4b 0x305e4b586e3182d 0x104c58684b516d5)) (q (w 0x105456387e09c63 0x2272719c4131c4a 0x389464682fd05ee 0x13c45298ae29c6b) (w 0xb3271bc0550d92 0x26d47024e39845a 0x1b244b984f114a6 0xfb45b54e0580aa)))) (q (q (q (w 0x240c71b882896d7 0x38de16b83050606 0x104c20a8cab16d5 0xd841518e289c77) (w 0x104c20a837d0fc2 0x5fc1e887570dba 0x38dc71d875790c6 0x20a23f0c8c9064e)) (q (w 0xc1418189031c0a 0xf944318e3b05ae 0x1f8643e873f0fc2 0x7744238c8d10c5) (w 0xbdc414889d03c6 0x1d5a71bc2fd0606 0x21f4712841307ae 0xf440e08b5c8eaf))) (q (q (w 0x36dc54d8741137e 0xf5c1be83270eae 0x1f8471b8413082a 0x70639f88c910fa) (w 0x5f43a0ce2703a9 0x154677894e8eaf 0x13c42d48c448fc3 0x27643a04e2580aa)) (q (w 0x27661da8c908e83 0x389427888630fc2 0x1b45d38a929923 0x29c4c8406d913a) (w 0xf945ac874111e2 0x324464688630eae 0x240c414889d064e 0xc1417e830305ee))))) (q (q (q (q (w 0x1d060e0873f1192 0x20a447884e50fc1 0xeec169809b014e 0x104c20a8b6b04ca) (w 0x1f867138e328eaf 0x26644148e251205 0x2b1c52e8cbd0136 0x218c1fb82a3055e)) (q (w 0x105458687e10eae 0x70439f87410826 0x28645768ba68e83 0x1d5e646886307ca) (w 0x211c0f7806d10c5 0x227419387571052 0x232417e830305ee 0x1b63a081c10e7e))) (q (q (w 0x26c3abc1fd1051 0x10545b5826505a6 0x20a24c8c8470826 0xfdc0f78ac70136) (w 0x1f84423899110c6 0x1b458684130382 0x1b2a036c73f0e82 0x22c36541c18256)) (q (w 0x1dba39fc185030e 0x14a406f801308c6 0x172436284a10062 0x6840e481c70b8e) (w 0x1b844da87fb0346 0xf443ad87530e12 0x16cc1f2817f0b52 0x37e15481ae8063)))) (q (q (q (w 0x5c20d0c4e91b21 0xd440d1c175151a 0x305c39144a18696 0x1c2639386d28a53) (w 0x24ba3a0c6831875 0x1ec6f447e185ae 0x264604d8a9280f7 0x1d8450cc0551289)) (q (w 0x2a361938b5894bb 0x1ce6492873909a5 0x2cb435a85351679 0x240c5148b3d9aa6) (w 0xb945f64a299202 0x305e1418dd2974f 0x30da61dc0711525 0x184a61bc7230ed6))) (q (q (w 0x184e2f685f108c2 0x305a648c5ff1b8d 0x22dc4648c1780aa 0x10d26c8c8d900da) (w 0x374e3378a510966 0x371a648c3151921 0x8bc1b04de9862a 0x7141b34e278712)) (q (w 0x61470c4e338586 0x8bc71bc6d31c33 0x28e471983e3046a 0x1d244f78b5b079e) (w 0xa0c71dc7230dc6 0x23f444d887d064e 0x22dc464805511ce 0x4940e04e3d80da)))))) (q (q (q (q (q (w 0x2d7411a81348383 0xb5c1be86f9057a 0xf8c20984110da6 0x26fc51c83cf07ae) (w 0xa0c39189ef169e 0x6ec44d88fd01ce 0x15439187491c4e 0xa0c5ad46f9864e)) (q (w 0x1fac33f8a7f0df2 0xc9c5a789450fc6 0x22dc46489050d0a 0x1546c88e3d00da) (w 0x22741da84108df3 0x38f6188830b16d6 0x38c2562c2831589 0xc9c5624e319c7a))) (q (q (w 0x7f47024e3d80aa 0x227442383091052 0xb5c1da83bd0776 0x38c420984111206) (w 0x38f41eb83e510c6 0x1b445b88c90df2 0xb84347406d9b22 0x1be60c781d28d1f)) (q (w 0x752464c11903a5 0x7b443e4d9182fa 0x38c607185109c0b 0x1b5271ec2d70581) (w 0x21f271fc0890106 0x14cc6e94e419b6e 0x6340c58a129ba7 0x7e409f89ab10c6)))) (q (q (q (w 0x1d846f18405108e 0xf7c02a8359128a 0xf7c711887d00da 0x378462b4e43920a) (w 0x218c0c789aa9c8b 0x37cc4a74e478b52 0xa6c36c8def0ae2 0x2fb43f587fb0d86)) (q (w 0x7b41ef880b128a 0x15444d88fd11ce 0x391c4054e49920a 0x211c3428e4910fa) (w 0x390c1cb8395071e 0x1540368359120a 0x1e942bb4e4387be 0x193462a45778e42))) (q (q (w 0x337a390c66f0ce2 0x315639087a589fa 0x1f8266fc283079d 0x391e1ef87e180aa) (w 0x1f0a5c1cb83186d 0x184c2308c379bc2 0x39262e889590bda 0x34146818d5b135d)) (q (w 0x1ee45c18e49045a 0x28a44a2880d0ff6 0x101463b837d04b6 0x23f44738e4714ba) (w 0x390c34c83df00aa 0x2e0e329806d116e 0x356e02a837d10ad 0x19406b4e4787be))))) (q (q (q (q (w 0xf7c1be8e229c93 0x1544a28dec9c97 0x1eaa6f6cb831206 0x9243eb83731a06) (w 0x1b0c346871e9c9b 0x388429487fb079a 0x393448085d1128a 0x15444d88fd1c96)) (q (w 0x18f403688b707be 0x240c6f682ef05ae 0x174471045299706 0x92413c89010e3f) (w 0x21f404d82d305a2 0xb5c17888290a52 0x22dc5c189031bda 0x2fb2294c05500da))) (q (q (w 0x370c56248b780aa 0xb5c6878a290bce 0x1544818e47116e 0xacc0368e4307be) (w 0x1542948ba70a52 0x5f44d5452991b2 0xd641ef805516b2 0xec409f8375063e)) (q (w 0xd246674a2980da 0x28a44234b83999a 0x14a40f681ff10fa 0xb3a294c8d91c86) (w 0x4ec4d74a299a6e 0x2dee1398b7a999b 0x13fe30b84ff0ce1 0xec430d85850d69)))) (q (q (q (w 0x2d3c3e486388b0b 0x90c6824d378ba2 0xd141a583729b87 0x390e71f8c569bdb) (w 0x2272250c2210941 0xe841d38b6b1bba 0x2daa6eec06d0a52 0x37742088415061e)) (q (w 0xe1c42d4ddd8a52 0x159c27288fa9c9f 0xb0a728c5c70b92 0x2342389c1cb0e26) (w 0x1532729cc590c46 0xfa72ac419083a 0x1c411682b905a6 0xbb42044e5785ae))) (q (q (w 0x2ab621f8aac9cb3 0x266272dc37f0da5 0x293272ec2af054e 0x2b445264e5f80fe) (w 0x38aa730c877007e 0x1f45264e638dba 0x398e73187109ccb 0x39442e385671065)) (q (w 0x21b468f88ac9ca3 0x2342456ce510b52 0xaa728c8cf0c2a 0x138c418447f88fe) (w 0x245a658ccb1104e 0x17242e384f10ace 0x25143b08a5e9ccf 0x39ae2b488409cd3))))))) (q (q (q (q (q (q (w 0x13ec31183130ce1 0x347668e88749cdb 0x149654e8525107d 0x2b7654e8add1081) (w 0x14fc6db8123106d 0x39c604781ca9cdf 0x90c1694e738242 0xb944974e7585fe)) (q (w 0x36ae0058daa9cef 0x27b273cc4f112cd 0x138c4a74e7b846e 0x253a73fc8851cfb) (w 0xe1c4104e819962 0x10141718e839066 0xe1c42b4e85880e 0xfa602883e890af))) (q (q (w 0x3a1e46b80811045 0x140a744c2e515a1 0x168c3bc4e8b895a 0x215c44345a38b4e) (w 0x2acc5dd45a790ea 0xa0c4544857952a 0x17742ec86a29d1b 0x3a46131866c9d1f)) (q (w 0xde2375c6eb0dd9 0xb04204822d06fa 0x3a4e30a86b48ddb 0x36a724c30d1c91) (w 0xf9c6f74e9589b2 0x36fe0068dbe9d2f 0x3a662d5810f0361 0x3a6e0c981911131)))) (q (q (q (w 0x4da74ecc3f1bdd 0x1cd416141378df6 0x1cd61728ba08df7 0x3a7e62787270481) (w 0x205a750c33f0d85 0x1dea751c1f90402 0x10fc2f84ea58276 0x3aa601b86d49d4f)) (q (w 0x6c2755c63d11f1 0x393c4364ead9246 0x231c1c388fa9c9f 0x2c00687a69d5f) (w 0x160c08781749d63 0x28c60fc8a309d67 0x3ad62b284df129d 0x3ade005800d0f2d))) (q (q (w 0x229c48588ed1389 0x1d4c3fd8a68938b 0x2b4e26c8ad29d73 0x3aee33682af1659) (w 0x3af61f882ad0361 0xe7a75fc4370fb5 0x14343b749ff93fe 0x15140718d8e9d83)) (q (w 0x78442e4d8f8a96 0x3b16157866c9d87 0x3442763c2a11b55 0xef44cf4ec9846e) (w 0x3b362b3894a9d97 0x3b3e0f081eb102d 0x296a6cbcd971109 0x3b46436888702fe))))) (q (q (q (q (w 0x2b3e3d98283159d 0x329e7678ca71031 0x2cfa769c6df1109 0x7ac4134ed583c2) (w 0x38944144ed790f6 0x2102712c90310c6 0x20da76cc1ed03ce 0x20a276dc1ed03fe)) (q (w 0x78441a4edd9cca 0x7cc4294edf83ce 0x3ada76fcedf106e 0x10fc4894eb7921a) (w 0x3b8e0908a949dc3 0x3b96422857511f5 0x139441985751029 0x3b9e2e385c91dca))) (q (q (w 0x31c64b586f718e1 0x36fa3abc757108d 0x7f440b4ee9905a 0x29326ddcdbb106a) (w 0x16a44364eeb9506 0x3bbe2d488609ddb 0x3ada778c5a910d5 0x221a779c309062a)) (q (w 0x3bbc2e34ef5964e 0xc3c25a4ef799f2 0x3b9427189329df3 0x20da77dc5c70b92) (w 0x205277ec1eb03fa 0x3bfe77e881903ce 0x35b2780c3a71371 0x94c1204f03964e)))) (q (q (q (w 0x6d429d81149e0b 0xfb46d64f07835e 0xc241858cb09e13 0x3c367718af89e17) (w 0x21ec20783151dd5 0x2240c28e0e9dd7 0x29345dd84ed0106 0x239444b88f311f2)) (q (w 0x3bac1f78f089c1f 0x21ec77b81211c1e 0x2062775c1550a7e 0x3b8c4294f099dc6) (w 0x30cc77188849e1f 0x3bac27284e31e12 0x3c2c5b94ee38b96 0x14fc77b8dad1dd7))) (q (q (w 0x3bac7864ef782aa 0x3b8c1d08ef71e1e 0x3b8e4a685a90b96 0x25da775c3090819) (w 0x25de4068a4d0f3e 0x204c33583e31561 0x25da558c6a30bfe 0x357c4294ef78242)) (q (w 0x3b8c2d484d91dee 0x136477b4f09929e 0xeac77a8ee3129e 0x3bd2771cf0906fa) (w 0x79c6af837d0756 0x3b8e0aa8ee31dbe 0x19543514ef59652 0x3bde406893916a6)))))) (q (q (q (q (q (w 0x25143d485c51502 0x1eec4438c19110a 0x3bf40f38d091032 0x5547718ef51dbe) (w 0x253c26c89769dc7 0x3bd662e8bee92ef 0x172c2328c370c1d 0x1bfc3d486a3003e)) (q (w 0x72c388870d1272 0x2da200fc1e700fa 0xeac6a986151ac2 0x35862b48ee2986f) (w 0x2ca44a78b2d1c1d 0x2a54682826904c6 0x884090856903ce 0x79c4bb83a7043e))) (q (q (w 0x25de6b081210ad2 0xc420783ef10c5 0x226c47388fd0616 0x2dac2074d61913a) (w 0x138c36f8d2905ae 0x23c4481808f0c7a 0x240c6778e7c96d7 0xb9c36f4d2991e2)) (q (w 0x103a707c07d09e2 0x3c2618480d5055a 0x3baa06fc3ef01bd 0xacc18d4eeb87de) (w 0xc2c762840e9e17 0x15742f9898a9e1b 0x304c185858f086a 0x383c419498b844e)))) (q (q (q (w 0x3402787c5751266 0x3406775841107da 0x1572788cceb1459 0x17c0db4f138a82) (w 0x10c42c74f1587de 0x2dac30a8ef49e2f 0x154c5f74ef58756 0x1c4a78cc615117a)) (q (w 0x218278dc283011e 0x23e47778ab3155e 0x3c647858d011e36 0x2dbc5278ef51b32) (w 0x8ac11683ab0566 0x1cc277ac11907ea 0x20a46ee88631c3a 0x1cc661b89031c1e))) (q (q (w 0x2aba78dc3ab0635 0x1e5c3d385a902fe 0x124404c8ae49e3b 0x3c6478d8d011e3a) (w 0x8ac77a87311b32 0x79c15983f516de 0xfd61d58a4f12ee 0x3bd619883450f75)) (q (w 0x3b921fac3f501ea 0x3c660f38155152a 0x30c2478ca9511e1 0x2c2c5214c3187de) (w 0x4640f38c331506 0x1a1400f8b289487 0x23f44828cef1052 0x7e0f3815511ce))))) (q (q (q (q (w 0x2f5c51686690829 0x25dc159801f08a6 0x194c2f3822b0232 0x29dc24584ce91fb) (w 0x19bc20785f3055e 0x23f427d83151bd2 0x23f611683f51486 0x215a47aca9511e9)) (q (w 0x52478588f51a02 0x4644bb81e716d6 0x114c7888bd691eb 0x2eea521c2b31dba) (w 0x271a5b5cddd1c3a 0x15042ab8ceb0b2e 0x2dac2298bd70ee2 0x179c47e88f51486))) (q (q (w 0x79c159837316de 0x8ac1fa811912ee 0x86c0c98f1491eb 0x172c08085a91a3e) (w 0x167c78c815d1e06 0x1c3437f87a91dce 0x2a0c0a481cb0e22 0x25dc0f3815511e2)) (q (w 0xe841be83f50232 0x25c400f410191ea 0x20ca00fc22b0bce 0x5760e5807d164e) (w 0x3c0c113830b1a69 0x15d473288328dff 0x79c080801f0dfe 0xdf41fa811912ee)))) (q (q (q (w 0x194c47a836d0742 0x3c0c6478856803f 0x4640f38f190203 0x11345288aee8dff) (w 0x2dac4b886291766 0x7c18a86ff1bd2 0xfd408c897703ce 0xdb41d0837d0456)) (q (w 0x554787401f91ea 0x1bfc38b815c8dff 0x3bb20aec11903ce 0x24446b58943191e) (w 0x4042ba8ee51266 0x352080c1e702aa 0x253c26c84d11662 0x3c74248809900b6))) (q (q (w 0x16e7818309191e 0x24cc4968aa10e3d 0x4044b8805b0aea 0x7c0ae8b6b0292) (w 0x23d41be83a106da 0x79c0aa82b30456 0x7e1fa811912ee 0x104202dc1930b39)) (q (w 0xdac1b783311bda 0x2da200fc01f01ea 0x31fa080c3ab1aba 0x3f477a415d8566) (w 0x1cc41d583750abe 0x4040ae8b830be6 0xeac527837506f2 0x349416b89ec8203)))))))) (q (q (q (q (q (q (q (w 0xde41168375068a 0x10cc5ee415d9506 0x304c2f9858f1e1a 0x1464126855f0ab6) (w 0xacc0ae83311ac2 0x5540f389770202 0x7c1bc8375063e 0xa0c3ac415d8456)) (q (w 0x8b41a28d2505ae 0x14645a0824c86d7 0xacc1b583311ac2 0xdae1ba831f06f2) (w 0x7c1b58c3302b9 0x2a9a0aec1e712ee 0x1dc4516855d0a56 0xdae2f38b4108a6))) (q (q (w 0x24141b6ccef164d 0x8ac4b887ca86df 0x1326264859c87eb 0xfd45708cb70ce2) (w 0x10cc2188bdd0616 0x156c237858f0a66 0x2407c80fd0abe 0x3c0a1facba306f6)) (q (w 0x19c2237cd6d0aea 0x144c281855f0be6 0x11bc185898b0862 0x304c0aa82b306d6) (w 0x1fcc60f436b8456 0x157c2ad85f30ac2 0x554237898b0a26 0xfd41be836b0456)))) (q (q (q (w 0xfd412681550742 0x5741be83a106de 0x25dc00f81010566 0x3c220aec15503ce) (w 0x10cc2188bdd0a02 0x156c598898f0b1e 0x2407e80b10abe 0xdd21b5c3750662)) (q (w 0x3bb21b7c3a114f6 0x3a021fac5c7164e 0x7c080815d0dfe 0xdaa219c1e712ee) (w 0xacc694837906de 0x25dc00f810102ba 0x3bb21b5c15503ce 0x253477d83f50aea))) (q (q (w 0xdf41d0846f191e 0x25dc00f810106d6 0x10cc0ae815503ce 0x16a46ee886286d7) (w 0x240c7078b291052 0x1dc4789436f99de 0x179c1b5843388a6 0x4040ae836f0456)) (q (w 0x5540f38977003e 0x20cc707891686d7 0x1bfc18d837d164e 0x5744bb801f0202) (w 0x24fc434436f8566 0x9341bc45038d0a 0x3bb4557458f8566 0x15d44998cb502fe))))) (q (q (q (q (w 0x11bc647894d07ea 0xdbc2c7837d0742 0x7c080815d06d6 0x7e4bb81e702aa) (w 0x33ac5cb8e13138d 0x114c3b88bd70a82 0x245a080c62b0bce 0x57648a8aa10e3e)) (q (w 0x174a1b5c5e70865 0xfd62ad836f903a 0x19c2219c2211a9d 0x79c68282690fe6) (w 0x7c1d383110442 0x20c431e8a3a8a83 0x163c03e8a868b1f 0x2d3c4a989ef0f92))) (q (q (w 0x79c5a5894f0e46 0x341411684330a82 0x150600f83a70442 0x1f4526811907e9) (w 0x9a46898bef1066 0x10cc11082b31a0a 0xe9c5a58561074e 0x55400f85410aea)) (q (w 0x2c9c48b401f83ce 0x20c4342893e8a83 0x10ca2c7c83312a6 0x8846d046ff874e) (w 0x114c2ae4711874e 0x1c7e4a28a728e2f 0x30cc40c47318c02 0xeac4a787f389ca)))) (q (q (q (w 0x1fca42bc01f10f6 0x221c593894f06fa 0x39fc00f887b10ae 0x34223f9c01f10f6) (w 0x215e6198c19074e 0x23c63dd8ef91a11 0x2fec4a286b919f9 0x23d6271860116da)) (q (w 0x34246108ad50819 0x1f4c3f584330d46 0x25141be83910b42 0x220c5408b2717f6) (w 0x138c478888711ea 0x3bf440c8857110a 0x21e40aa87f31dbe 0x1fce00f887b10de))) (q (q (w 0x18545b78cf516cd 0x311247ac6230c42 0x1ac447a888509c6 0x15d444383ab17de) (w 0x1fcc2b0856910fa 0x23f600f887b0566 0x214c4788d9712cd 0x138c2ff88fd0b52)) (q (w 0x2fbc35888f5110a 0x21f42ba88870756 0xacc3f985610ad2 0x206247ac01f10f6) (w 0x23f676f8efd11e2 0x1fcc2ba888711ea 0x10423f9c01f02aa 0x30dc3888b6f1a5a)))))) (q (q (q (q (q (w 0x3c2a388c3ab0566 0x26f42e348f58756 0x23c442985a907ca 0x22141d5843311ea) (w 0x206247ac01f0e22 0x250e4428d971716 0x16a41f28acf0b8d 0x23c45b78853063e)) (q (w 0xacc31e89431696 0x7c38888850756 0x29d4524471191ea 0x30dc3118b6f19ea) (w 0x23c61d586b117de 0x10d44e384f51e35 0x186c5cb85130b2e 0x13d64788bef117e))) (q (q (w 0x17fc6cb8e791031 0x21f4478888517de 0x23f438885610ad2 0x23d600f82b302aa) (w 0x2dbc3138cf518d1 0x23c427a88f51696 0x15a45f786b110fa 0xeac47e87110ac2)) (q (w 0x7c44081550566 0x186459644f58fe6 0x13642298a2c8e23 0x1bfc771894f10fa) (w 0x13d444385750566 0x2fda37fc7f3003e 0x1bfc6f485ff1502 0x13d444385750fe6)))) (q (q (q (w 0x2a0455846ff803e 0x1fac3fd8b270722 0x251426c85a50b42 0x1bfc441894f1652) (w 0x221c2ba886f10f2 0x206237fc01f09ea 0x1bfc76f8efd10ae 0x85a37fc01f02aa)) (q (w 0x378432386c307c6 0xe4427685a10ff6 0x253c59489450732 0x21bc43c8a81164e) (w 0x2214443857510fe 0x26d477b85c48fe7 0x191c330485792e6 0xb5c42b85a10b82))) (q (q (w 0x1a8c684860b081a 0xe443e987eb0866 0x2c9c4a2837d0732 0x15d443788791502) (w 0x1fcc76f8885110e 0x55400f84f50dfe 0x220c5408b6c8723 0x15d437f88850722)) (q (w 0x7e00f84f5110e 0xe4664683ef1d6d 0x36fa1ccc5531635 0x7ac767882d191a) (w 0x1706271884489eb 0x1eea37fc07112c1 0x21cc39147f386a6 0x10541eb82d70506))))) (q (q (q (q (w 0x4ec59248578822 0x5d4298811690e7 0x45e0a18d7b0ab6 0x23c617389651521) (w 0x23d65278ccf1a09 0x2ad247ec34516dd 0x18f466b49438c02 0x29c24a9c831129b)) (q (w 0x379448949618d0a 0x1d0e1f7874292cf 0xea41d383a11b52 0x1b024bbc857003e) (w 0x2622360c2170c8e 0x1a9430686c10c7a 0x15b42b887eb0ff6 0x25dc4278b27128a))) (q (q (w 0x20e4424837d0d0a 0xa3c1d588511086 0xea41d383a11b52 0x3a32360c01f10ae) (w 0xf94405497787ca 0x214436088350b52 0x7c42b83a90756 0x1b0631e8b52803f)) (q (w 0xafa4adc68512b5 0x219c758498b9326 0x163c2788ef0931f 0x25143f58b29129e) (w 0x163c2b38e248b1f 0x124450d458f8d32 0x26f62d48d1e9327 0x240a4f6cb29129e)))) (q (q (q (w 0x21aa521c84f0ad2 0x32c2538c81709e2 0x280a539c4d909aa 0x15a44314a75831a) (w 0x16a45384a7b906a 0x36ec538cb29129e 0x1e9c6ce87b0955f 0x75a558c7a707ca)) (q (w 0x286a55accc30296 0x74c0eb80471a92 0x29c256ac13f159f 0x104a538cdbb19de) (w 0x284a577c30b1d8a 0x3ee02380ad01f6 0xb2126c24d1941 0x11e606880d708f2))) (q (q (w 0x3bb258dcb270f61 0x2ca44a787eb15a6 0xdf41b64ad3928a 0x6340e9436d9ada) (w 0x1d0c1b6814b1426 0xeac1d483a11a72 0xc2c569436d874e 0xe9c1d08cef1e06)) (q (w 0xdf41d483ab1b76 0x3ec0eb4ad390ae 0x2b4a07dc14b03a6 0x7c07d885706da) (w 0xfbc781436d8566 0x6340ea80411e0e 0x2abc58dcd391636 0xacc07d8cef06da))))))) (q (q (q (q (q (q (w 0xea41d0837d003e 0x3ee42b83a70756 0xdf43a1846f1b51 0xeac1d383a90742) (w 0x174a1b6cad310ae 0x29c2126c14b049a 0x934677836d1636 0xdf400f82b301f6)) (q (w 0xe9c1d583a90742 0x1c2c55a40fb90ae 0x2c6c55a8cee849b 0x288400f436d9a72) (w 0x11e41848f0288df 0x2ac404a81d50086 0x3ec1b68cef08de 0xeac00f83a1074e))) (q (q (w 0x93442b837d0752 0x23ea00fc01f01f6 0x762021c8330102 0x29c6ac40fb8146) (w 0xdb61598918849b 0x369a237c14112a1 0x81c6e74857827e 0x25461ac8e6e9233)) (q (w 0x35a2538c30f1de5 0x16d454449099212 0x2abe2d98ed49513 0x276a558c3a51ab9) (w 0x16c45a449db8442 0x291e6978a468b63 0x39ca445c5d91115 0x34bc52245b58b6a)))) (q (q (q (w 0x16ce2d989ba948b 0xc92018c1e10061 0x89c39043258416 0x26ee1138c548e43) (w 0x399a2dcc5b91529 0x87c6574a958b5e 0x2c6e5278cce95a7 0x31c22d7c5af1159)) (q (w 0x34bc6e948ad83c6 0xc3618689ba964b 0x141a4ddc4e51511 0x25844894507885a) (w 0x7cc41d4b41922e 0xa946d54b498f4e 0xdd465c8ae096d3 0x2b3e0a58ace96d7))) (q (q (w 0x191428683231025 0x3394260867d0c86 0x1b243e686850ba2 0x220a5c1c80d0fca) (w 0x15ac4a54b8b9b46 0x36a46be8d6d113a 0x2fde295859c97df 0x2fba60cc04b0b39)) (q (w 0x21aa610c37d074e 0x75261bc88503b6 0x139c5444c5599ee 0x245402188fb18e3) (w 0x139c36f4c7f9066 0x32de72a88e6995f 0x20cc54a84f10f5d 0x18aa3d7c905122e))))) (q (q (q (q (w 0xf944b34cb98492 0x333e51f86709987 0xbf41be83a117dd 0x36ec2c74bef85ee) (w 0x21440f987ae99af 0xb5c66b8eed10da 0xe842084cd78606 0x32e42ef8d7f0816)) (q (w 0x1eba205c2f705fa 0x4fc653858f1dda 0xea420883f70942 0xc0c17b840b19ae) (w 0x3bb456d44a185ae 0x25142a087fb164e 0xdf41d48cef07ae 0x12862508413082a))) (q (q (w 0x35b46be8b6d1211 0x2fbc20883ed1d6e 0xbdc17e84a119de 0x159c5b6458f8816) (w 0xe446b68d7d1212 0x163c5f88e35191a 0x128417e82f70816 0xfbc1d48c208723)) (q (w 0xe445868413082a 0xe4600f8c5b0942 0xfc1828b0d1b69 0xa8c514440b9e02) (w 0xc2c209803f055e 0x7c1c8840b044e 0x12861f789f28723 0x213a2c7c26919a9)))) (q (q (q (w 0x253475b47af986e 0x27ce17e82d71212 0x28a64428d9f1105 0x2f324f9c2f713e5) (w 0x98c6954bcd886e 0x88447e4bef9a0a 0x23f620a841117de 0x21a24b2c96513e5)) (q (w 0x1dfc22349f39986 0x1dc61f85ed08c2 0x20c42e889591cbe 0x20343dc88ed1226) (w 0x229c3d78bbb149a 0x8b408c8a29129a 0xfb46f6896706ea 0x2b3c20883d7068a))) (q (q (w 0x20343e987fb0f72 0xb5c29f8965128a 0x111e1c888fd0606 0x181438e87850911) (w 0x18cc275827f050e 0x38843e987cd0cbe 0x18f44388ddf066a 0x20cc2e889450d92)) (q (w 0x243c48b89151ada 0xc0c17b84471156 0x111e47e82d705fa 0x1f8c4f9894d1681) (w 0x25145a787d30ff6 0xc7c16b8965191a 0x105447e84471af6 0xd1464544eb8722)))))) (q (q (q (q (q (w 0x111c6bd84eb1ada 0x23f420a82fd05ee 0x7c01f43918722 0xe441d08965088f) (w 0x13ac6b7815c89d7 0x18044ad44eb8722 0x24b4499839106fa 0xe441d4837d164e)) (q (w 0x128c2938d8c8753 0x1dfe1f28c110d86 0x180c3bf8b7310d9 0x243c47788ab0c0a) (w 0x1fec14785d10c7a 0x181636487cd128a 0x9e43028e290bd9 0x17444ab87cd0c6a))) (q (q (w 0x5746b686c90c7a 0x13ac1d48917122a 0x5761c883a1074e 0x1a94331868f0cb9) (w 0xe46300891f1242 0x103a1d4c2211b85 0x203a275c3ef05ee 0x9a408046058c8e)) (q (w 0x4065eb897106d6 0xf42134c2e7195d 0x191e1f2836b82fe 0xe9e1d382fd1c99) (w 0x576223815d1a8a 0x33cc5238bd50815 0x57422383050566 0xe846988af48817)))) (q (q (q (w 0x92416783a71c9a 0x111c1828d2f0816 0x18c25b415d82ba 0xf5c13c83ce80c7) (w 0x22742b38d6c8743 0x245c2b38902874f 0x111e17e84148817 0x2cfc2e881191851)) (q (w 0x1a3e2b08cb5106e 0x10dc3408a3d0be1 0x1dfe2ad855d0a16 0x1ebe21b822d12b1) (w 0x2c7247ec22d1901 0x1f644a9494d83d6 0x17443bf47d98c02 0x256e1218d0292a7))) (q (q (w 0x24cc3f5860112c5 0x258e5938945125a 0x2a224b2c149141d 0x3b6c43b496789c6) (w 0x7f441149f39db2 0xaf474482c29453 0x237c4a488e0947b 0x213c4a4884c948f)) (q (w 0x32fa567ca47072e 0x258a5b9cbc70402 0x18f44074acf959e 0x24cc48f89211092) (w 0x1a7c2ba856d125a 0x1f4c3fd87b90d42 0x25144068963159e 0x2dcc0eb480f82ba))))) (q (q (q (q (w 0x25243c0491f827e 0x25264a488829243 0x37841f38c57125d 0x279a4b1cb291bde) (w 0x1a140a1855b187a 0x50c5094acf91b2 0x159c2b08ace978f 0x180431e83fa959f)) (q (w 0x37bc5b043fb9202 0x35ec1be84090652 0x83420f85d7063e 0x156c285867b0cfe) (w 0x311c34283fb0286 0x1d842b885670ac2 0x2d3c3f189450ff6 0x254e0a1895287f7))) (q (q (w 0x74c0eb80471241 0x7b44a4813f1a72 0xb945188503174e 0x22140be8d4c9243) (w 0x9ec5eac1ed07a6 0x1684303881312c6 0xf7c36286a30b4a 0x229c47689130d0a)) (q (w 0x3a3c1ca838f1242 0xfc4078a47164e 0x1b8c4a287fb0fd6 0xdc2490c15d0e46) (w 0x1a1433f86a5045a 0xdc646f86011466 0x159c294814307e9 0x203c0ae89210ac2)))) (q (q (q (w 0x1a1432c86c287eb 0x253c3fd83df17da 0x34e448f4921928a 0x7e40f685031292) (w 0x291c4a289210fd6 0xfd60ae880f07ea 0xa6c14a8bd5125d 0x168435186c31026)) (q (w 0x1fec371838f0b4a 0x1c8c593880b0fd6 0x244c47688a7128a 0x57452383df0d0a) (w 0x2e8a1fac80f07ea 0x379a281c37b01fa 0x1ee41b883fb07be 0x20343f587fb0fc6))) (q (q (w 0x10dc2858945169e 0x50c2b0855b0aba 0x203c0ae85670a52 0x2564489437187ea) (w 0x10dc281822d06e2 0x14a40a1855b0aba 0x5741fa85610ace 0x2540ec4371901e)) (q (w 0xfee0a18ccc87eb 0x2102407c13f1d49 0x3534589891f9452 0x21040a18a0e9243) (w 0x15842b385750a52 0x283e08281709293 0x20ec3bd880f03a5 0x4fc0f988409453))))))))) (q (q (q (q (q (q (q (q (w 0x11c0c681d710ba 0x2f567618876948f 0x15842b3855b0a51 0x6544ef8a1297df) (w 0x3cc1fd883a93bf 0x63409f883497e3 0x4645dd8d069843 0x2f1e5e3883a9853)) (q (w 0x86410e81550789 0x214a5e3cbc71436 0x2f565ea81f903da 0xd141a38b131bfa) (w 0x7b443d43318662 0x7b44414c3791ae 0x7fc5144c3d91be 0x270c0f6877a9453))) (q (q (w 0x85c0098ea89917 0x245c5d388c0995f 0x23061b8815d11c6 0x167c3bf85550b39) (w 0x253c62285d10ac2 0x1b3426984d709b2 0x1f8c46080a50922 0x245440687b9169e)) (q (w 0x3a84202477f86e2 0x2fb41ef863d0652 0x3ad421f8c270ef2 0x25cc3c787fb0ec2) (w 0x25143d48abf0a46 0x15cc74e4cc39cfa 0x29345dd88510116 0x23bc45581190286)))) (q (q (q (w 0xd1c0db4ccd921e 0x33341ba8b6b068a 0x238c1ef840506fa 0x23ec4a2876102ba) (w 0x384402c88870b3e 0x14a45f682f11066 0x39f455f8eed1986 0x25143d4877f11f6)) (q (w 0x238c48788ef1156 0xdc448b891502ba 0x1dfe0a28a00868f 0x27c26a87af1901) (w 0x2a5426c87af9066 0x24544a287a9188a 0x136427887ae952b 0x2d6419b83288f5f))) (q (q (w 0x28c40bf85a31c46 0x2bac0d94a3187ba 0xbc4419809f05a2 0x21b45f6810505ae) (w 0x253c67785651462 0x221c54a859f0f5e 0x243c47788ab0efe 0x1ec4460815d11c6)) (q (w 0x245c48a8905068e 0x330c47d47af86e2 0x23bc45589050f5e 0x24540ae88e3121e) (w 0x30023d7c371122e 0x16745f684830cb2 0x1584594894f0b3e 0x52447185190ab6))))) (q (q (q (q (w 0x245c5a787c902ba 0x24541a387b10f5e 0x15846dc434786e2 0x2d6408c895c8f5f) (w 0xf744438bbb1c46 0x23060ae88e310da 0x5f41b881970326 0x6444604905868e)) (q (w 0xdc448287b1032a 0x1ec21a3c34702fa 0x221c69c88c19c22 0x8040f6886d1066) (w 0xdc4471834703f2 0x834340434782ba 0x13cc03743718416 0x24160288bfe80df))) (q (q (w 0x21024aec0971729 0x21024a9c8df12a6 0x237a518c575159e 0x181c4b14a9592b2) (w 0x2c9c62386a3072a 0x1d8440689390d0a 0xe5472c4963928a 0x256e180895a959f)) (q (w 0x1a8c361829b1025 0x1a141ef8bed188e 0x1fec3f587610b42 0x253c594849d128a) (w 0x202c2b88e4495d7 0xf7c4b18bed188e 0x13025b5c9450ec2 0x258a5f6c8df0ba2)))) (q (q (q (w 0x152465b89011136 0x1a8c33986c29137 0x18d25ffc68512c7 0xa0c26c85ff1396) (w 0x28c44a786a30ba2 0x2d3c3f587e50f92 0x237c4a28685101a 0x1af44a549cb807e)) (q (w 0x1d8459483971bc6 0x20e45b54a31928a 0x28c44268c019086 0x25143f58e8f0286) (w 0x31dc6238e449463 0xf7c3624cb79146 0x175c5b54cc38d0a 0x2a5c33d820b083e))) (q (q (w 0x107c2eb8cb696d7 0x1a14661867b16d6 0x25143fd87610ae2 0x226a5b5c80d0fca) (w 0x20742e981191462 0x1e8401f859d0a16 0x25143f58e8f12e6 0x2dc244dcb290b3e)) (q (w 0x136444d88899112 0x1fac1a389cb129e 0x300244dc15d128a 0x174c0a1892d1092) (w 0x159c2ba852912ca 0xfc4e5889b0ac2 0x167244dc34702ba 0x142c4e5c5ff16e2)))))) (q (q (q (q (q (w 0x167c26c84c10d46 0x2ca44a785d10fd6 0x28c634288df128a 0x50c5f7850b17d9) (w 0x159c2ba85291082 0x37c2518c6851462 0x107c3358def0c76 0xe5410585ff08ca)) (q (w 0x2c9c54b86a30982 0x20343f287fb0d0a 0x25143f58e8f09b2 0x2ca42cf859d0a16) (w 0x1fac26c8889129e 0x2dda444c945129e 0x22245184b7781fa 0xb42444c15d068e))) (q (q (w 0x2fb602580511c36 0x31d43148e1b1489 0x1b0a522c5131766 0x23dc22583df0c5a) (w 0x175c504876d0ba2 0x25143fd84c1083e 0x142c52289730f1e 0x167c2de85a50b3a)) (q (w 0x15b43428bed1986 0x25143fd895b0ae2 0x14a42b08965178e 0x226c51888890ace) (w 0x1302225c15d068e 0x24b434785d10d36 0x20343dc89730dc2 0x329446b462d8aea)))) (q (q (q (w 0x1a6e55384ce8d1f 0x3a32444c5a910b9 0x226e594888907be 0x253c4f684d91685) (w 0x64c44d803f12ba 0x2baa44dc17d009a 0x270c3af8781040a 0x24bc16b8bfe93db)) (q (w 0x1fec44484d907be 0x2514594894f0fd6 0x226e44d89ed0322 0x25de5b5897710b9) (w 0x2bdc16b8c43022d 0x18b44bb803f12a6 0x1ee43f28bef0a16 0x25144068c290ec2))) (q (q (w 0x14a42ba856102fa 0x64c0ae804d0ace 0x159c2948965032e 0xdda08bc56102ba) (w 0x83c4e1877b1c96 0x45c4ef8bf10426 0x159c2ba852912ca 0xd1c0ae889b0ac2)) (q (w 0x11c36641178896 0x7fc40a404f809e 0x4fc58983778402 0x381446c444b9242) (w 0x18b62b38cef1a9a 0x74c2258a291385 0x3082225c1bb15be 0x291c0eb81f903fe))))) (q (q (q (q (w 0x7e43d3489b808e 0x254e4e1818f1243 0x112e510844b1136 0x226e27d8491099d) (w 0x202a4bbc4370d1e 0x181c1cd8def07c2 0x1a1459386a304be 0x1b5c3a689450fd6)) (q (w 0x152c626812d0d9e 0xbc294856712ee 0x1e7c44888db11aa 0x50c4f3474d901a) (w 0xd6443b874d12ef 0x27cc61e8155068e 0x112c5558c8b0662 0x21ea3a6c15d022e))) (q (q (w 0x226e21b843f1136 0x17c420086750d4d 0x363c00982390582 0x159c44d854b0a8a) (w 0x7b44378879005e 0x226c4bb85289137 0x1fac3cf87b913de 0x1d344a2880d0e46)) (q (w 0xd1c1ac8c8b0662 0x30f44f981551556 0x57408b844b007e 0x32c06489628663) (w 0x31040d981b107ae 0x2c9c1be8a0f004e 0x25143f587fb0d0a 0x4ec55588dd1292)))) (q (q (q (w 0x112c5ea89f3020a 0x5741a381170662 0x2a045c186a28197 0x25143f5886f10f2) (w 0x167201fc567007e 0x15ec2cf8ae10916 0x14a4405851912ca 0x7b4440803f07be)) (q (w 0x27cc198813b0196 0x57408b844b187a 0x64c0c88c8a807f 0x112c5ea803f0197) (w 0x208a01fc11702ba 0xcc6751885d03ee 0x1d3644081ed11b9 0x3a6406b80271b65))) (q (q (w 0x257402c809714c6 0xc7c4b04881860e 0x226e082813b01fe 0x25de04f84fb09a9) (w 0x14a42a284370d1e 0x1f9444d850b0a32 0x25240ae880d0f3e 0xa546f5489b82ba)) (q (w 0xe3c286880b0d86 0x1a8c33f83df1596 0x21bc43c8a811d9a 0x1f944a287fb0fd6) (w 0x13ec5704295901a 0xa541ef852912c6 0xc1c07f831f1502 0x1fec3f581050276))))))) (q (q (q (q (q (q (w 0x322c44d81ed128a 0x2aac5ea874d1102 0x30f41a3803f13e6 0xa560ae81170896) (w 0x10dc21f897710f5 0x142c28c85290a8a 0x7b4406879f052a 0x1d344408c8b1136)) (q (w 0x27cc5558bd5187a 0x45c2258347007e 0x2594316429582ba 0x220464582950ac2) (w 0x27cc5558bd50e9a 0x45c01f844b068e 0x112c5ea80cb02ba 0x3b0208bc15d022e))) (q (q (w 0x13ec70b42958a1e 0x16662cc855a8897 0x3ea316c3df19bd 0x29c3fa40fb832e) (w 0x251602584d49137 0x2a4a4c2d71a05 0x6da4b1cd6513e2 0x8b46814977822a)) (q (w 0xdec09f83c493bf 0x86410782131436 0x178c33543c5843a 0x11c422b49ed8bc2) (w 0x1b9410a897093e3 0x21821aec45306ba 0x1672372c87b0c8e 0x10ca514cc81009a)))) (q (q (q (w 0x3cc3e5443396f6 0xdf454d47cb8012 0x25447204a318232 0x29166c38b0292a3) (w 0x2052134c08104d1 0x5046ab4a4783ea 0x7c40fd881695d7 0x291e523883495ef)) (q (w 0x2c4e41881fb109d 0x2dae10782190c55 0x317252dca5b10b5 0x18f431b4b7b8c2a) (w 0x2f1e4f68b909707 0x18542fb82631a1d 0x243421a4bed9b62 0x3c6078811497e3))) (q (q (w 0x230a523caf7148d 0xaa418e4af795ba 0x7a40ef881697ff 0x19845de8ada9803) (w 0x30a631e87d30ff6 0x217442081db10ed 0x310e0f2883483b7 0x235a62ec3110969)) (q (w 0x27f461a4ca598ee 0x1545a78b291c46 0x15411b86fa986b 0x32de1de8efe8df7) (w 0x35ea2e1c6230b85 0x375c5814ccd8762 0x335e31e88849607 0x2c161dd8b050969))))) (q (q (q (q (w 0x302a621c1df1885 0xbf425a4c0b870a 0x33ce1dc8446896b 0x15457b8b5d1185) (w 0x13fe18384fe99fb 0x340643d84e31109 0x100a683c38f0da5 0x25c6454d1385ca)) (q (w 0x247e1bb891e9a3f 0x2382692cdd91dfd 0x7c4429497592ea 0x76e0ed8c43106e) (w 0x310e41782371041 0x20ea388c21f0e21 0x3aac31a4d299c22 0x213c08f8e709a5b))) (q (q (w 0x34c602a88d1110a 0x34d6489823711a1 0x20626a2c5391605 0x221a6a7c85303ea) (w 0x7b443a4d5983da 0x30066008d4e9abb 0x8426a7ceb907a1 0x265a6b0c37b0292)) (q (w 0x1f5c1bd837d063e 0x1540e349978492 0x72e02a81ca838f 0x172a2a2c0550a89) (w 0x1542e345cb80aa 0x72602a81c88b8f 0x17220e6c0550399 0x1542e245c980aa)))) (q (q (q (w 0x152e02a854a8b8b 0x15222a6c0550a99 0x1542a3454980aa 0x260602a89808a8f) (w 0x1312261c0550985 0x15426344c580aa 0x293602a8a4c898f 0x2ca249bc055126d)) (q (w 0x15458e4b2980aa 0x2c9e02a8b26963b 0x2d7259fc055167d 0x1544a54b5d80aa) (w 0x1c8e02a87229297 0x2d3a406c0551019 0x1544b94b4f80aa 0x1b2602a86c892e7))) (q (q (w 0x2d6a615c0551855 0x1545dd4b5b80aa 0x2efe02a8bbe9777 0x2042613c055184d) (w 0x1544d1481180aa 0x6e02a801a9347 0x2b2a4a7c055129d 0x1545f04acb80aa)) (q (w 0x256602a895897c3 0x33a2260c0550981 0x1546224ce980aa 0x2db602a8b6c988b) (w 0x202a5a9c05516a5 0x1545ac480b80aa 0x2e8602a8ba096b3 0x38826b4c0551bbd)))))) (q (q (q (q (q (w 0x1545624d6b80aa 0x21c602a8870958b 0x24ba5d3c055174d 0x15471d492f80aa) (w 0x34de02a8d369adf 0x169a3acc0550eb1 0x15473d45a780aa 0x363602a8e569b0f)) (q (w 0x22a26c7c0551cc1 0x15472a48a980aa 0x368602a8e5e9b3b 0x3bea6d1c0551dcd) (w 0x1544564da780aa 0x1cd602a8734915b 0x2a326d4c0551ced 0x1544c54a8d80aa))) (q (q (w 0x7e02a801e9317 0x1502398c0550e61 0x154360454180aa 0x23c602a88f08d83) (w 0x1c7a389c0550e25 0x1545a8471f80aa 0x57602a815c96a3 0x45a01fc055007d)) (q (w 0x154734411780aa 0x2a5602a8a949b63 0x39f21a3c055068d 0x15457f4db380aa) (w 0x36d602a8e7095ff 0x316a02ac0551299 0x1e842a5494d85a2 0x36dc4a888749b73)))) (q (q (q (w 0x278e0f189e292a3 0x337a6dbc1e31045 0xb3a6dfc85d07ca 0x8b43094dc3992a) (w 0x374e03f81ca9b9f 0x198c330829d1115 0x377e03e81ca853b 0x13126f1c48b138d)) (q (w 0xd3c6c14bcd979a 0x6c26f2cb811d26 0x15cc3bc4de780b2 0xd3c1e0456f8ade) (w 0x37a621b84c48783 0x316a6f5c9b70b95 0xdf416b8df19c9a 0x101c6e684051bfb))) (q (q (w 0xa841158d709b9b 0xe9467d86b08543 0x340c1508a2a9ae3 0x24ac0e442a18492) (w 0x1352401c17f1006 0xcb46cc492b8132 0x14560a485149c0b 0x1ad4358862118f5)) (q (w 0x31ee04784c48c43 0x1402031c64d00c5 0x33418e44a7894e 0x19362a986b48a03) (w 0x72245ac8b50c4d 0x46c36b4e0f82fe 0x385e13583a89c27 0x33ee1d28cfb1aa5))))) (q (q (q (q (w 0x1dba70dc009029d 0xaf23b7c51f01ce 0x9543de4e1d84aa 0xafc070803b0032) (w 0x27bc0e581c90582 0x105a3dec33b12d6 0x105e1238619075a 0xaae5cc82ab1665)) (q (w 0x297a710c81d15c1 0x97c4454deb9bd6 0x37d670e8df49c4b 0x1dac20487bd080d) (w 0x1dac4f786ec8f7b 0x11c45a683788ddb 0x16041d8855d0d6a 0xdfc1ec84029c53))) (q (q (w 0x9ec14086d5042e 0xb0415f822f046a 0x171271ac76b13de 0x38ee2b38973136a) (w 0x39060d8892302f5 0x39160b9892301b5 0x1c8a725c0cd0371 0x7360e68e5592d6)) (q (w 0x350a72bc9fd169d 0x5b406d4d438012 0x6c20b6c0670362 0x2d6a72cc059031a) (w 0x289c2624e5f8506 0x249a513c4e30b96 0xa5c36c492785ce 0x27964f285489cc3)))) (q (q (q (w 0x14a732c11711c5 0x146a037c4d300de 0x9242fe4e678862 0xa9c15680da9cd3) (w 0x2c7c1518daa855b 0x14a58fc6b10696 0x12445a18905014a 0x2bde2928af69687)) (q (w 0x266a737c2e31065 0x244c46887d70d56 0x16d60f285b49ce3 0x2fca67fccff0d59) (w 0x1c45264bf39432 0x39de0388c809ce7 0x101270ac0a31c29 0x7ec6d84e7994ba))) (q (q (w 0x39f63f2880c9cf7 0x7943b34e7f8cfa 0x28643e94767823e 0x17d2744c6631d03) (w 0x235a5bfcb7f08da 0x294c4bf4e8d9d5e 0x29324bfc6c917e6 0x1e842a64e9d83c6)) (q (w 0x3a8e1728bf29d43 0x17ea392c725169d 0x1e3436445fb886e 0x3aa627d866e9d4b) (w 0x572755c2e3125d 0x218a757c4150756 0x26844d74eb183c2 0x21f40ae83ab1a92)))))))) (q (q (q (q (q (q (q (w 0x14a40368ddd1d62 0x7ac03d887c9a93 0x1d5c41481f710c6 0x3534036407b9a92) (w 0x380403d89af008e 0x7dc43181eb10fa 0x1ee6a487571052 0x19c2060c0c11d59)) (q (w 0x13f406d47578c32 0xd2c5d444fd80ce 0x1ab41e086b490c7 0x26be3e686c88783) (w 0x18f45aaca1916a9 0x352612782ce9753 0x4d600280010269 0x134c26a848b1939))) (q (q (w 0x13c42e44c9d92d2 0x3ab627185ca9bbb 0x252a5e9c25d17a5 0x13644a74eb18716) (w 0x3ae604e84d49d6b 0x29f2760ce570d8d 0xf4c01b801304fe 0x25cc3708bbb0392)) (q (w 0x1de201bcb4f137e 0x2cda53ec5630aca 0x1de259bc7610fd6 0x72226ec4e109ba) (w 0x16a462244e19caa 0x3b16178892e9d87 0x10fc6dccdb912e5 0x3b3e1f2880a9d9b)))) (q (q (q (w 0x74a76ac2f1116d 0x33440e94edd867a 0x3b061ef8ec09dc7 0x341a5a9c68516a5) (w 0x101c20282e905da 0x3b9e1bd88d09dcb 0x3ada779c1df0ffd 0x1e5a1d6c3a3075a)) (q (w 0x1fcc69d4ef58292 0x26bc31c47f391ea 0x86c10c8318935f 0x34ee1eb880a8633) (w 0x2d6a77bcb650e45 0xb9415e4efb864e 0xafc0e58d96857b 0x191a77ec9ef12d6))) (q (q (w 0x277463946479382 0x11d428449c19536 0xf6c71b81c88a13 0x25ac095837f0706) (w 0x1c8c5268bf3125e 0xf441ec86d293bb 0x396a780c1c50382 0x3c045dd8b5d1c32)) (q (w 0x396e39186e3064a 0xf6c1c180850116 0x1d84203840913ba 0xf1c20249dd9432) (w 0xf1e129825b06c2 0x262a6e0c63d1b81 0x187c2404f0180fa 0x5d423e8ae88c3f))))) (q (q (q (q (w 0x7a46ef447d82e2 0x2c964918b2495d3 0x2f726efc92f10ed 0x174473f4bdd85f6) (w 0x3c0e27188709cff 0x21323cec79d0a91 0x2212784c88303ce 0x2052785c87b1792)) (q (w 0x335c32f4f0d8ad2 0x3b344144f0f910a 0x7fc2e04829905e 0x3c466d488848b83) (w 0x377a23bc477094d 0x1c404c8a4d06da 0x377e73f8882894f 0x1052789c3051a5d))) (q (q (w 0xc7c5ac4f158612 0x131278cc11906ea 0xc0c20a44e789ce 0x14d452885889e37) (w 0x2932528cd531d26 0x242c10b8f1d9c7e 0x14fc62d82e514a2 0xdf410582d702aa)) (q (w 0x3c7e090833704b6 0x1cfe526873f1775 0x10dc790ceb509a9 0x231c04f85690a96) (w 0x234417888210e7e 0x393446586d314a2 0xb5c0aa853f1e3e 0xcdc12d837d0416)))) (q (q (q (w 0x1cfe09083851b3a 0x393410b8f1d18b5 0xb5c39f88d3121e 0xcdc12d837d0416) (w 0xe141cb81211b3a 0x234c52888d08e7f 0xbac16c8c5b1c9a 0x14fc1cb83850e7e)) (q (w 0x1cfe1be82d702aa 0x29462b481230a95 0x18aa6cec4910fe9 0xa8612484330542) (w 0x3c760268a2b009d 0x5741d582490fe5 0x1fcc69e87ba8fe7 0x2cfa0aec15d0756))) (q (q (w 0x7c62d43ab8c8e 0x3c020aec15d003f 0x3c645dd464782fe 0x7c1828eae8f77) (w 0x17cc5a6401f82ba 0x1fce285854482bb 0x22125a6c1490abd 0x39fc46f4eaf95c6)) (q (w 0x24fe2b3893e9cff 0x172a780c5670b8d 0x188c3384f198ace 0x2da62f18b688c47) (w 0x1032495c92b1459 0x208a516c30f0772 0x300442e887703ba 0x30060aa8ed883bb)))))) (q (q (q (q (q (w 0x215a439c3a310e5 0xc4c20b4c219842 0x105e6978b248627 0x40a4f6c9ed1671) (w 0x3dc3e541039bae 0x2c9607e855a8f97 0x2f4a401c1df1005 0x11c78e4b398bb2)) (q (w 0x1dbe20e876e97a7 0x1aa14ac41d0529 0x375c522406b9bae 0x24c649881ca948b) (w 0xfa08bc699022d 0x375c58f403f8d32 0x3d607a8b24963f 0x2202592c1491c41))) (q (q (w 0x50c71448818326 0x129e05184a69baf 0x29da710c08f18b5 0x2aa443a4e29855e) (w 0x24944f584d29553 0x1ede1f187b693d7 0x2b1e17b8ac70825 0x57276cc0411e0d)) (q (w 0x1eac3eb415d88e2 0x18f44d14d9b9b36 0x29ea783c4e31347 0x31c253dc94f1d86) (w 0x26f45944c719d4a 0x167c2ce49bd929e 0x3af675e81b29e3b 0x98e12582630e21)))) (q (q (q (w 0x186630c8e910bed 0x1c46642826f192d 0x238a642c0090155 0x2aa44434c979ab2) (w 0x23841c389169553 0xe1c6394d5991a2 0x221417888189d23 0x283a791c8771e3f)) (q (w 0x23c47c4f25827a 0x4f407f4f27910a 0x3cae2ba88409e53 0x15125eec30117b9) (w 0x32346534f2d887e 0x270a798ceff1e5f 0x12e469c8a1114de 0x32a60cb8ca89423))) (q (q (w 0x1532799c0a703aa 0x2aaa4f0c36713c2 0x208c0fb885d1422 0x3b8677088f89423) (w 0x22ea79ac6030529 0x1b245dc5331246 0x235a294c529003e 0x351279bc8e109c6)) (q (w 0x16042ad45338a66 0x3ce66798aaa9a8b 0x24ba311c3010c45 0x137c6f74ad795ae) (w 0x221a79dc5c70b96 0x52c79ec837072e 0x35ee1be83751af6 0xa626cac14b1b29))))) (q (q (q (q (w 0x25145d9429988c6 0x4ca4a2c44d154e 0x3bfa000c0050002 0x1a145d440059e72) (w 0x3c7e78f892e8267 0x319e30a88bb18cd 0x238446f835b11c5 0x2dd621f8b7486b7)) (q (w 0x3ce60bc834d02e5 0x1d5a79fc2831151 0x125421447578622 0x20c40f487bc9e83) (w 0x229c48588ed06da 0x3c7c43b4f4391c2 0x22140ef886a9e3f 0x216c00f885c83bf))) (q (q (w 0x171a7a2c38b072e 0x101c20285c90532 0x1c3438387610f52 0x20ca14cc3dd0e1e) (w 0x3d1441a45c78402 0x1c3e2178b668e0f 0x125e24b849f0c65 0x127e12f82550bd9)) (q (w 0x12be4cc84af1665 0x119c234896d0cc5 0x20d40fc884088d3 0x3d162b3894e92db) (w 0x2f0a4b7c28312dd 0x355c7038ddb0272 0x3d1e3c784c69787 0x203431887b91559)))) (q (q (q (w 0x10fc75284c70df6 0xcc45498aaa955b 0x74c0c589c29e93 0x9d613a847e9e97) (w 0x238441881e91109 0x74c5f587ca88ff 0x7f44a74f4d831e 0x17445974f4f89ca)) (q (w 0x7c4e14f5191be 0x23841b68ae29ea7 0xb8c03e87bc9eab 0x3d6629581729eaf) (w 0x3d6e418807d1109 0x24064808f191229 0xfc278cc1ed1109 0x3d5c39142ad855a))) (q (q (w 0x3d7670c8b229eaf 0x15227afc37d18e5 0xf7c7554f618f42 0x14a42b488151d57) (w 0xac425981b49ec7 0x2c74470406980d2 0x14c47ac42b19046 0x2cb464a8d028967)) (q (w 0x3d6600f8bd4992b 0x22dc62286591d81 0x30860ff8c208cb3 0x2bc27b2c9a10f4d) (w 0x25fc4a74af18442 0x9cc315497f85ca 0x1a8430242738bee 0x1b62302c38f072a))))))) (q (q (q (q (q (q (w 0x1954361833b07c6 0x195612f885510ca 0x1b0c330833b1cc1 0x37bc32a863d0d43) (w 0x2194351825f0c16 0x1f4c342885f10aa 0x182e50c87fb0fd6 0x192400f838110b5)) (q (w 0x181460686a110ba 0x182c2b885bd1bde 0x28643e987eb0ff6 0x1a1442f885510ca) (w 0x2c9c436460b8b42 0x2a5c71883628c93 0x1b6400f833910b6 0x21c41f3829710ba))) (q (q (w 0x20343a487e51752 0x1fac352860d0e46 0x37bc50487551432 0x19242b385710b7a) (w 0x21942d085a50c16 0x21b4342885f10aa 0x21b434286c08673 0x2f8444243398672)) (q (w 0x6340c587b08b7b 0x11bc0fe800e8c17 0x35fc51b4649828e 0x2a9421a46559b02) (w 0x1e5c5d389c28d43 0x114c3b886a08eab 0xfb41f7800c8d43 0x2a961248c988ee3)))) (q (q (q (w 0x30362fa83990781 0x370a3c4c7891521 0x2b2a718c2a31cba 0x1f3431e86350cee) (w 0x39861ef8ba90d92 0x31cc5ac81bd06c5 0x1d243b5837f0642 0x1de27b3c3df0e46)) (q (w 0x3b0424e832909da 0x11945d74f699ece 0x197c1c1849d1cc2 0x1b24529898710e2) (w 0x2ea429387230ed6 0x197e31e8ec107be 0x23ec5d7c1010a51 0x18c433a891b0a8a))) (q (q (w 0x152a318c7a10f1e 0x144436a84c50026 0x1a0459780e70912 0x119c30189150c62) (w 0x23bc455877908c2 0x25cc3d0878f121e 0x2d3c3f186c90f9a 0xf7c5d485270ca6)) (q (w 0x1e1c143863d1d82 0x174444546318f32 0x196c31884250946 0xca476086c90f9a) (w 0x22ac17582170c7a 0x23ea212c90f05de 0x3da426e8887140e 0x2874115842517c2))))) (q (q (q (q (w 0xca462d8279064e 0x197c16b82e51cc2 0x1b8c48788ef1156 0xf7c5d485270e46) (w 0x221a212c63d1d82 0x3d9c1b18b591c5e 0x1d24212837f0642 0xd9a190c3df0e46)) (q (w 0x5f4167822d1192 0x1c8c3a488d305ae 0x32ac57683c2884b 0x2843d88415161a) (w 0x1376550827905a2 0xb5c1828d69122d 0x13740be89ad11f6 0x20ca26ec01f1542))) (q (q (w 0x5f426e86319c0e 0x18c226ecaa1110e 0x18c6550888702fa 0x74c0fd813910a1) (w 0x75405087b1125e 0x281e44382d703f7 0x10940508adf0f61 0x18c450381fb05a2)) (q (w 0x9e444384dd11c6 0xf2c1e6817d1542 0x71c03b8e1883f7 0x83431a40778396) (w 0x16c424441c78412 0x10963c385a51bde 0x2f0226ecc531c6d 0x1b3c374463187ae)))) (q (q (q (w 0x281e0c789a48dd3 0x2dbc35880f51491 0xe4c5f940f59d26 0x129405d4bc185ba) (w 0x31144a7815b0ade 0x37aa05dc9730dea 0x56e0ff83970aea 0x163a252c2c51659)) (q (w 0xec41ba458f843e 0x138c2a184c49bd7 0x2dfc3384e2f9b66 0xaac30a8b7e9c6f) (w 0x3d9e1a189f49cc3 0xb327b4c13f0fad 0x384c2b742cd84f2 0x2ea419f8e789c27))) (q (q (w 0x387a1f3c32907ce 0x92408b4e1f8c2a 0xb4c68a84d49ed7 0x132c2fa4f6d8ce2) (w 0x2d727b7cb330c2a 0x3dc65dd8e790792 0x72a7b9c69d1cf1 0x132c3374f7583c6)) (q (w 0x393412482731cd2 0x1e3459584c49eef 0x9cc7bb88d70d92 0x1c473484370492) (w 0x7c4588e4d0456 0x9244b28c989657 0x3dd27bbc01f1162 0x208c43b88d90242)))))) (q (q (q (w 0x3ddc04f80a712e2 0x1aac420872312d6 0x266c1248b2b0762 0x22c4726822b00e2) (w 0x348c146821b003e 0x22c412482c70092 0xe646b842c7803e 0x35c21ccce690492)) (q (w 0x25c446c8db90ac2 0x8ac73484370732 0x46400f88b10492 0x78e0f18dd28733) (w 0x50c4b588771082 0x235c64c8723130a 0xc1c33488231686 0x2e8c08c83990c56))) (q (q (w 0x3b1c004804d008a 0x10cc16382d31902 0x8ac4cd824911ba 0x36da163c01f1162) (w 0x3bfa1ccca4d013e 0x326443b8da10286 0x28ac05280a111ae 0x18ac18388230232)) (w 0xb1c167822b0e22 0x2cae00f88b10492 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10256632915856673923083),(2,788222854126764065),(3,14794586003383372562438),(5,1026919682631073931),(6,1026919682631073939),(7,80274013634576),(8,1188999232510689289),(13,846849518089030855946956030024),(15,1581239),(24,3689646079807389425693),(27,16616688734913811647338857817616629778),(31,126456119541881),(33,9150512881256066572303),(39,1035945575932190859),(42,1585329197147217937),(45,990907380299702411),(49,72845898136035275971076235),(52,61964385023750113577902234),(53,9187559539076260069576),(54,14362787926),(55,40047192331988312521137636160897663115),(59,963203791195251657568768147473),(61,14362001441),(73,1582191371073917348503010435743750),(93,8275470730478690228267340691349521),(96,564566249851293671611146838159),(101,864778000411090977),(111,7121240444704224657556),(116,247614002861602096447494873094),(120,954879131560116373),(122,616566985314712973237302968488),(125,113810125013131),(128,9150666051479267893455),(129,136904768725208),(133,544758000112440531846423511178),(139,15436537977),(153,8121098300),(154,10256777031044749778955),(155,118477903405421912725274630),(173,4464472389545183354897),(174,131957033328807),(175,127007620407462),(182,4462667441652123926058495919726737),(208,18777373889420711876228171802628988962),(209,6789158507985220305040),(213,121508719665298),(224,117570471175457090184601610),(225,931039717331005828323848421448),(227,24294293539),(228,1288047087694594062),(229,1288047087694561294),(230,17044175241230),(237,864778000343957537),(238,864778000343892001),(239,8855148809891133005857),(241,10551893411576533925905),(253,1116958681171476507),(258,9799024675),(263,11208376458),(264,11476811914),(265,12013682826),(266,15234908298),(267,14905419600110310195234),(268,11342594186),(269,11611029642),(270,12147900554),(277,227),(286,727942899128487870845396770822),(287,10847144907794660253702),(288,10847144912192706764806),(293,100067236446375),(294,932341339932188702),(295,126456052383911),(296,126456052433063),(299,932325396946477086),(305,1085494516004536487),(308,62127708954641),(312,109963579097225),(313,9150666051479267647654),(314,15637545097),(325,11678351531),(326,11544125578),(330,247614305056154502556540813318),(332,5821299172063615601834711247462426),(334,500915584819723041118006952914951292125218),(336,4868350301485943929640145283825803),(341,1121528813870252205),(342,7674710329707558215816),(344,106394327428013047157358624),(350,11142342363015744405542),(355,1040432130712666158),(356,100067437764751),(358,792729752825872427),(390,1121528812594897041),(393,8892371075658583056529),(396,8855301943827497107594),(397,8855306451275415355536),(400,1116958685869383735),(402,247607957162471252242194317318),(404,123616834470152191827386402),(407,12215287987),(408,105563586428961),(409,12215279762),(412,136349911752732),(414,819742553893199926),(419,136355549855927),(429,911198831170329078187952701488),(430,1040450275608486026),(437,1414163271698866205),(438,1080969473349263407),(439,1035943925054292118),(440,24830951459),(443,83572547919905),(448,123617129618052973334986786),(456,62481180615026832144998639187232489519),(460,4198934209826762028975169864908814),(462,2434136757675242939008448914014232),(464,172636010537010),(467,9150548929847785488473),(468,101167352111273),(469,225197575635181590),(470,8855270421928506237040),(479,1121523315305160857),(480,75264192533143952200892568),(482,9150449852304378183818),(483,792375319291987964199147216928),(499,1012669107979486753800077983776),(500,130305953980587),(501,34155991687194967395319822),(505,12886450332),(506,716157013214765195),(509,824242854582894678),(517,1117024663345430617),(523,132505983983792),(530,8276094664651234251717283414278154),(532,14794739153262386675778),(535,136905372664009),(537,127008761110697),(545,616564265785070719723181228206),(547,106115221545129),(548,12027736546106405347334),(549,132505043869835),(564,279801350429790208583092281358),(565,127243279833567804797796360),(567,968361341193633816),(571,1080992017700995275),(572,6494010602255776071820),(574,68916926097749931902288020),(575,8855301933380123099169),(580,1486230763086635018),(582,1085481323408703627),(587,199018181959757),(591,1612345298024603689),(592,106114617548957),(593,199018182058061),(594,8892375574860365389991),(595,4868290870086380785521766571442198),(599,1121528813870227632),(601,959382729375531144),(602,136902151102633),(605,2268364313928764102658378553999834012620274266463930015816),(607,12212194965348715659298),(608,7785431122),(609,1504246261309063182),(610,1504246261309030414),(611,1504245711217672206),(612,8117513263266808783002),(622,3568255355679117508831707553333015094325616646),(624,17594266632206),(627,12322933991431280402446),(629,869295894897729693),(634,58337017233056073467043871),(635,616566986052650306674447999178),(638,8892253978219175354504),(639,1085494517279613073),(640,72543260780689007853240461),(641,116010759012502),(642,131955422773392),(643,117112015798416),(644,1080983221607956624),(648,1522263958689046546),(650,972895731307700371),(658,1116992773347090489),(660,1753174),(662,16443408573),(665,9187559539076595622088),(667,13208413748962376736809),(672,1117024656500129848),(674,1540279456911474758),(675,12617969311018801217558),(676,1540279456911474710),(677,1540279456911376406),(678,1540278906820018198),(695,15052993573043099418649),(699,2434136767347830231678982132613144),(701,1026940026482163865),(706,1121523314298642585),(709,136354006220952),(710,106114684625049),(711,128104917229737),(716,118761685475478),(721,15052993575241854238749),(723,74960116142554318387806238),(727,106394622638975222121422880),(728,1585333594590093344),(729,3394561215127013769238),(730,86441406191734919298015257),(731,8296213655892576140887563882840074),(732,355810211233259542),(733,1085481323207401670),(734,1080950778967490590),(736,7600743167639538901025),(737,1121528812863414441),(738,193520221225040),(739,1116971880478679073),(740,193520221159456),(741,193519952724000),(742,616564265231091863081573466134),(745,1035928531287326866),(764,4169432579004432777248),(765,127558852329543),(770,34714767388441415629828555067799001901058356617250),(772,10551929453568162258958),(773,1116980129299652728),(775,13282160193960348811304),(776,13282196222757367775272),(777,891425031574052344718489354278),(780,1085497268072366249),(783,69823436013043914066174088),(784,75264524628593670587252920),(785,1121528812326477993),(786,1117024664621465768),(787,1080992019110232232),(788,1117020816129196200),(789,9150666051479267508390),(790,172627688046639),(792,12952510521),(803,14508844018487257410543633),(804,7932816107058651807777),(806,9187523502031762817175),(807,16108069036),(808,15906611372),(810,75264524642111064458494120),(812,62128581517344),(815,279804674459249289802069442594),(825,1085481871217631337),(839,8486466157489234174016),(840,116009685147786),(842,16645005529),(843,16443408564),(845,8892357580805170086086),(848,69823399137573463825432678),(855,136904768422068),(859,1121530462130864233),(864,7785554012),(868,424),(869,14351864145614343323654),(870,1035945575932575886),(871,14499438098204019736582),(872,8412548562510478172332),(873,14315123789751604543522),(874,14942159955973048975366),(875,15089733908562725388294),(876,15089887040847405711394),(877,2089335797133173826439968242941962),(878,3449143),(879,508950741579587598),(880,3514655),(881,3547451),(882,11585483106684724953138),(884,9777071615334374522886),(885,2203913),(886,1072111387911702669827462397966),(887,3350797),(889,136904768495797),(890,3514641),(891,3547409),(892,10671595670),(893,463901001343385614),(894,3318039),(895,8412692695292820635663),(898,3318043),(899,702645112874147868),(900,10884029392041627942946),(901,14429708435),(902,3383583),(903,75264524637600870110478542),(904,1040455770481967273),(905,14206428078128464511811598),(906,1121530462063755417),(907,1040450275608486038),(908,3318049),(909,14499591230488700059682),(910,14647165183078376472610),(911,66527433523256),(912,9187564032779745624237),(913,432),(914,7785300018),(915,3186983),(918,3350823),(919,19647258394225192691040270),(920,544997684231733304),(921,15369437304),(922,4464621008333423632416),(924,8855432564711244300430),(927,465544661170952692415603704812632377860114),(928,203426094538802),(929,132504104575133),(930,127008023109798),(932,3547447),(934,125906967576609),(937,3383611),(938,8855301926782650146848),(939,1085494517749522601),(940,26391433527334),(942,1035946125621125267),(943,9799024707),(946,3088705),(947,2398324453952576544793),(949,3547457),(950,3187015),(951,2028471242300489109506482273075206),(952,8412584596254762442899),(953,3318099),(954,14942313105852063088706),(955,9799024741),(956,15052993570294320398402),(957,86871217618974),(959,7637776301465502171283),(960,126453636218982),(961,3187019),(964,12359827493323199086609),(966,3481935),(967,3514703),(969,511804786775564539325184919369362681987138),(971,131951194357872),(973,2810177),(974,4280040989702083723286),(975,3449175),(976,3514711),(978,1085492868750647441),(979,85771705991196),(981,12013723786),(982,1121523315976560841),(983,118211593576471),(984,136349240868984),(986,96218408771726),(987,25502318637),(988,3449191),(989,6789226010844420366362),(990,71946493676246668789299004826024402958),(995,8412692696942356586638),(996,3416427),(997,990905181410615443),(998,3481963),(999,5030574912670027676660826580869258),(1000,10551929453568162258970),(1003,1040432681274695830),(1004,111230030490286139036721200),(1005,1040455772025569454),(1006,1657386792527913033),(1008,97311141625888),(1009,3416435),(1010,3449203),(1012,396360199998488593),(1014,199018181902347),(1015,3481903),(1016,396364600662482975),(1017,1540347076943732806),(1018,96217066487946),(1019,788217356367282314),(1020,170428060852262),(1022,9187564043226314367183),(1023,1441187618644819997),(1025,2398292919408732020750),(1027,106115489931417),(1028,199026838945834),(1029,8120926268),(1030,420),(1031,824242854582894622),(1032,827009236169709322316370542671),(1033,2454431560583041301546289728946210),(1038,1035943925054292115),(1039,4464508418343074988064),(1044,69521130482871455388450832),(1053,83572682735640),(1067,824246153117777944),(1068,8117531279314249793682),(1073,136904768463029),(1080,7583957040),(1081,100617461899411),(1088,72846193135295276053045387),(1092,105563586011200),(1093,297137347494716228791800496162),(1095,29922832695026112912244742),(1097,199025229127778),(1098,34156139261156903793066016),(1100,113259496685646),(1101,932341340804628618),(1102,963869287847886934),(1104,1035945575999725773),(1106,132506722107596),(1108,4026875930),(1110,1072082975572320985181528924174),(1114,8855486620552029077654),(1115,4362469408),(1116,1950089428668301334),(1117,8892375604000712237256),(1118,1121528813870399686),(1119,1121523315305357481),(1120,9150301219222151372920),(1124,10671570967),(1144,508963937799495697),(1146,9187559539074112348340),(1150,96216798019623),(1151,118207567044679),(1152,106394622747093496196890656),(1154,114363102224523),(1156,8486371567602402451558),(1164,1819518574713471015),(1165,1504246261309063238),(1166,1504264403250921542),(1167,105563317993505),(1168,702641815480180769),(1169,125359158403281),(1170,113813011112078),(1171,11142342353119804121105),(1172,118208171581587),(1173,7674777888649368551563),(1174,1117019161626460249),(1175,35738154827808),(1176,19647258394216945615552526),(1177,1117024659184681049),(1178,932357836364963985),(1179,19647110820264355939139598),(1180,3449209),(1181,3383599),(1182,1585315452715278367),(1183,13872496542763753201751),(1184,1504264403250921486),(1185,13577348635934461386769),(1186,72846193315469501341966475),(1187,3088695),(1188,96218408640561),(1189,66528238829624),(1190,96768432914478),(1191,5906235424),(1192,963870386419859479),(1193,7084265881867169906721),(1194,1080950781651853342),(1195,3481959),(1196,6912786470),(1197,1085468127255666827),(1198,1085463728873414795),(1199,74962256293719262832951494),(1200,203417772154930),(1201,68915892971990466314748043),(1202,118761685704851),(1203,12322934004626561294350),(1204,1026937277300465809),(1205,3547423),(1206,864776900562919448),(1207,1360143716006101039),(1208,1040455773166624934),(1209,428),(1210,1080969474155085885),(1211,4462655056206179551408873255616652),(1212,108205613165563492789141574),(1213,166029477404686),(1214,11142617133720371707918),(1215,4464621016580431929376),(1216,124523824041323385426673696),(1217,7637848342013284106256),(1218,968374535870169230),(1219,175926222979120),(1220,208915330334773),(1221,14508844018487257410519054),(1222,1441187618040840209),(1223,810742502202245148),(1224,96217939026065),(1225,932356735645442194),(1226,1288059732078305294),(1227,571983612963129057768741535770),(1228,1121528814205984944),(1229,1044962122311065775),(1230,559606930624056423382736355374),(1231,1121523864993988761),(1232,10671497355),(1233,62127775940637),(1234,118208171557017),(1235,118208171548814),(1236,8560329705972183711912),(1237,716157013415608374),(1238,113811198828698),(1239,6577274922),(1240,6715330993791546343470),(1241,6715330995444974534702),(1242,3514721),(1243,2892097),(1244,132504104665257),(1245,12322888959833657188366),(1246,927827294809686048),(1247,3416379),(1248,292764765795909654),(1249,105562915291200),(1250,594245071879327059109264850984),(1251,1040449725382910154),(1252,19647258394225192422604814),(1253,8892321550908706209897),(1254,8523413693780991590574),(1255,1396217593001721878),(1256,1914056233065988110),(1257,16617114724944771795730637837180223498),(1258,126456722907200),(1259,116009148244110),(1260,136902151151773),(1261,136904701386921),(1262,2028436574841048480573492880998431),(1263,96768768434215),(1264,26297162157928486757777430),(1265,26599578080259685329543182),(1266,1860035030454779926),(1267,1035928531555958934),(1268,100065357152310),(1269,8744783628215493673102),(1270,132506722214096),(1271,3547439),(1272,128108541362375),(1273,105563720712225),(1274,1040432131183337622),(1275,170427993604118),(1276,1117010367546597430),(1277,2892119),(1278,3416445),(1279,2434136759790973803798492227059736),(1280,932341340804694166),(1281,113810125045899),(1282,614054529363309102598229131288),(1283,118208171581593),(1284,14315123807345938333762),(1285,96217939001483),(1286,87421510426771),(1287,6789108968389319221384),(1288,7637816838259187646497),(1289,100615381467274),(1290,788217356300238987),(1291,1085473625417834557),(1292,413),(1293,101167351873674),(1294,172627352543258),(1295,132505044328590),(1296,12282224787),(1297,1116980129165295736),(1298,3383631),(1299,4169360520860974448654),(1300,66498668621138906093764750),(1301,1040432130981970062),(1302,869298093518168209),(1303,64685206127272410331078795),(1304,170436718682167),(1305,13208413754460270542886),(1306,69823878608786598065922194),(1307,1121528813870399654),(1308,172627016982570),(1309,199018853228591),(1310,747778050492341194612722188326),(1311,128108541427911),(1312,923324245609709708),(1313,1080981568514555993),(1314,9187559539076595646664),(1315,702645114417717281),(1316,16443138194),(1317,1035914786183626779),(1318,17594266599438),(1319,16711983288),(1320,1540278906014588953),(1321,3481969),(1322,123616354679158742481960994),(1323,131955691233424),(1324,12685041810),(1325,11585375019187311075354),(1326,321),(1327,11806208971939372072977),(1328,972895727079022663),(1329,792727552393306248),(1330,132502963200105),(1331,1085469226834428073),(1332,208915330203708),(1333,7084382987553988771984),(1334,126458401571015),(1335,87421711663243),(1336,869293696008462448),(1337,1080972771884908625),(1338,113810125070475),(1339,15906472108),(1340,12617969311018801094687),(1341,963856092365455392),(1342,15052993573043837698114),(1343,1693419988129865753),(1344,136350046003230),(1345,927828394320977935),(1346,132506990542897),(1347,166029410222094),(1348,12322888959833724805134),(1349,55617118538808251510825103),(1350,4026982426),(1351,199025228611682),(1352,13577312602188029493265),(1353,10671595662),(1354,1035933472109625382),(1355,203417771982898),(1356,10551893412126692425745),(1357,170428060852246),(1358,1116976274834137143),(1359,1085473625417785500),(1360,136351119769643),(1361,132505111461993),(1362,8523413693231168676015),(1363,1085492868750647503),(1364,9150449851754554531870),(1365,105563720646689),(1366,3800421135786149535758),(1367,157232243384342),(1368,1121523862846480534),(1369,927828395126538267),(1370,968374535870103697),(1371,203426093613106),(1372,1360165705768886314),(1373,1080950782457413659),(1374,203416228479031),(1375,1585329197416046624),(1376,111228776327857510518947887),(1377,7969930299079226622057),(1378,4026941487),(1379,106114617548942),(1380,96218677321870),(1381,4362485802),(1382,134704537428114),(1383,11806461178465904492561),(1384,7600923336362504347663),(1385,833262149673672846),(1386,101167351980185),(1387,8855220860884947009568),(1388,8855301948225745174700),(1389,208914793332796),(1390,1116998270905163831),(1391,100615985512595),(1392,1035946125889749142),(1393,202317723467824),(1394,1040449725315760270),(1395,105563585773629),(1396,10551830369978246414353),(1397,968370137823649937),(1398,10671562899),(1399,132506721984685),(1400,1080969475833340048),(1401,108207753123015370616922210),(1402,8412526042313250930856),(1403,1116998272919207993),(1404,810742502202261534),(1405,11745353867),(1406,13892837515),(1407,4464621020978478514208),(1408,136903694032953),(1409,9187577558973267247304),(1410,136903694753961),(1411,932356186829086879),(1412,1035928531287400595),(1413,12953518129),(1414,12953493680),(1415,7121222421509420777611),(1416,136904768684244),(1417,8855121781696299016225),(1418,864790096045736000),(1419,7261870236196289693586831184281622),(1420,12953518253),(1421,9187559539074112323751),(1422,1585329197147226129),(1423,1121530462130905259),(1424,6715398548333900587023),(1425,10551929440923711389721),(1426,8486470661088258408595),(1427,8120893496),(1428,6174736416),(1429,74961924036110816909983790),(1430,132506721845420),(1431,199019188731978),(1432,109412682498185),(1433,1121528813870252208),(1434,132505110650929),(1435,1020135437826175646525613670425),(1436,277330306866150144393750085666),(1437,990879339733221515),(1438,9187564043776405471408),(1439,1288047087694618646),(1440,13651707639209487368242),(1442,1657386792527921231),(1443,61057026490673648194666635),(1444,702645114552533025),(1445,106115221495953),(1446,968389381894627475),(1447,416),(1448,5905842205),(1449,8121057372),(1450,7785513020),(1451,1121523865060548665),(1452,4026941466),(1453,3355787290),(1454,30790016974870),(1455,9187577554574280941721),(1456,208915330375772),(1457,12953452601),(1458,1950088878576943126),(1459,8486475169637500305608),(1460,130304208887976),(1461,9150666051479267328138),(1462,544999334170386520),(1463,8486331036855090659496),(1464,132506722107595),(1465,7084337941660231131169),(1466,13208413754460270682191),(1467,116010826260627),(1468,75264192600716640590872729),(1469,75264524642109967430238414),(1470,1121523315976364201),(1471,8560329705974331482318),(1472,1121530463808970968),(1473,199019188535338),(1474,1085497266327126161),(1475,7302553858654636807934968194465862),(1476,127008761258150),(1477,8486430102296889712670),(1478,1121530461929537689),(1479,11437373169657520209951),(1480,9187564041576107335884),(1481,12322934004626561294410),(1482,1085463728873414798),(1483,1040450275608510671),(1484,1121528814205984976),(1485,10671538315),(1486,193519885656144),(1487,1121523865061097589),(1488,544971292731113504),(1489,100616455241874),(1490,123616539322239865447612450),(1491,62126769430560),(1492,7785553980),(1493,100615985504398),(1494,113810125013137),(1495,9150666051479267827798),(1496,1121530462130856089),(1497,1085485721589465289),(1498,7084401001952498221200),(1499,9150404803113427607606),(1500,114363102503054),(1501,17594266632214),(1502,12952510513),(1503,12322888955985366491143),(1504,292759817054060569),(1505,1085463728135282833),(1506,1121523315238314134),(1507,9187564032779745878220),(1508,202317723664463),(1509,136354006221005),(1510,100953275899579284265820174),(1511,6494033123002691993736),(1512,297137346941367964621597106216),(1513,7896138809287613046923),(1514,105563720744993),(1515,1044962122311327951),(1516,136901546647641),(1517,12953518141),(1518,8892357563211104788655),(1519,8117513262166759915663),(1520,7584153680),(1521,202317723664464),(1522,75264524642109967228846280),(1523,136903694131257),(1524,14020647011079904788537),(1525,113810125045905),(1526,9187564043226314096814),(1527,945861484931391577),(1528,1080980472493310064),(1529,35737886392352),(1530,113810125070481),(1531,990911229328965786),(1532,1085463729074913426),(1533,62128581705807),(1534,869290946491195534),(1535,8855301943827094438029),(1536,105555331112985),(1537,66498853124626031253307535),(1538,8597155617034575487126),(1539,900817243528618121),(1540,118761685434439),(1541,1441187618913443865),(1542,41376927459830163791246613628914434199),(1543,828762947421692051),(1544,208914457788445),(1545,1085494518957662409),(1546,206716307046488),(1547,4362526767),(1548,990907377078362251),(1549,15503507527),(1550,1121523315976626377),(1551,1085495067505336465),(1552,55314223010125684112891932),(1553,1121521666105204940),(1554,972895730301067417),(1555,1504253408134668358),(1556,1855589156932780112),(1557,8296332496021207130562548075782162),(1558,13652112894997371207764),(1559,136351656615990),(1560,8412584596254762442891),(1561,132504104665233),(1562,4464526432741584273439),(1563,927847086958428193),(1564,132506654998729),(1565,10671595535),(1566,1035933478015516705),(1567,15089733908563597942790),(1568,125359158263965),(1569,8486322008206566809616),(1570,6174670880),(1571,1441218405574549536),(1572,203417436438547),(1573,1711418439962665013),(1574,1540278906014392339),(1575,117269494144196338226946082),(1576,8117544791762399715482),(1577,1441187618443493401),(1578,11208482958),(1579,122105197422654854925770786),(1580,819754099772031030),(1581,1425454),(1582,136905372475561),(1583,1121521666105114777),(1584,6715330993793694048310),(1585,136902151110809),(1586,8486479672687237652682),(1587,9187564043226448634056),(1588,1121514518809747640),(1589,136902151209113),(1590,1121523865061171353),(1591,87421443268750),(1592,4169428079254035374094),(1593,175926222979104),(1594,932356186829086859),(1595,175926222913568),(1596,2271877479334687806636249575604240),(1597,12322785372643577421855),(1598,1035927981598785678),(1599,6774938895399978805198602399047727),(1600,96218408665226),(1601,1085463728604979342),(1602,927828394523099279),(1603,936862535235526815),(1604,106114214731921),(1605,864777999672754209),(1606,106115020071065),(1607,106114483200145),(1608,1085481322602963049),(1609,7121294492848293650486),(1610,72846266953807215119925387),(1611,1116998271308333089),(1612,1040455773099507878),(1613,869296444452053046),(1614,8523422699330978586766),(1615,96218677100583),(1616,100616455315603),(1617,15503769766),(1618,11806844054255702507552),(1619,86871888756769),(1620,105563787845696),(1621,12416573609),(1622,127008760971335),(1623,16616688715104353277841031299877453839),(1624,131955220938833),(1625,118209782210715),(1626,1116978479696125980),(1627,9187347845150869159969),(1628,74962256293718160435437736),(1629,1040449725315334291),(1630,8486335539904828006570),(1631,788217355763310608),(1632,968374535870103690),(1633,208915330203713),(1634,1117005966950203473),(1635,126456051818550),(1636,6715263404610951700495),(1637,6457072074813548388382),(1638,1121514516997619865),(1639,8892366589104003539120),(1640,716156463526002742),(1641,12322888959833657434129),(1642,96768768704678),(1643,131951999426590),(1644,7969898747490334834833),(1645,12064621012759039246370),(1646,231453774987314),(1647,172627352502319),(1648,7637780809464317075622),(1649,131957033476281),(1650,199018853187631),(1651,8560117999400060117022),(1652,35737819283481),(1653,1117024664621293736),(1654,136349643120727),(1655,136353804386393),(1656,711652312129151006),(1657,106114617516185),(1658,16443400371),(1659,11208482971),(1660,963883580156223566),(1661,9187564043223428407462),(1662,74960485185570012660121622),(1663,75264635318065312367788238),(1664,1080977170870444062),(1665,96768768655499),(1666,101167352152230),(1667,960678044181140015910979174434),(1668,7121294485151041167390),(1669,9187347845151808798750),(1670,128104850071694),(1671,136905372336297),(1672,196819561537574),(1673,11806425149670160793647),(1674,128106460790951),(1675,8892199938323725557814),(1676,1080977172481056822),(1677,7121262966551994310710),(1678,7600878300365559554063),(1679,58034896413577013934284833),(1680,119311374590104),(1681,130303940485286),(1682,7121289985399704453153),(1683,127007955992742),(1684,5866771764153817374744),(1685,8486331036855224877224),(1686,13356523686532559257642),(1687,16175112368),(1688,5801363412875189371982506428325920),(1689,869291496851218598),(1690,8855473083357954695207),(1691,6912819242),(1692,100615985537171),(1693,12684566620),(1694,103916198355110),(1695,75264635363083714307678358),(1696,864776894657339417),(1697,96768768565387),(1698,1121514518809354390),(1699,2028399433919380983149711151349784),(1700,8486322025807343861928),(1701,96217939026059),(1702,100615985512601),(1703,544986136473649178),(1704,196823789404263),(1705,1121530463808970936),(1706,6752296548333794738314),(1707,96217938968721),(1708,9150666030035837517881),(1709,101709188136992),(1710,819741997962543137),(1711,7121271967152904314910),(1712,7932924208294927843466),(1713,8412526041763293757582),(1714,8412584591307564245134),(1715,1035926881885814886),(1716,62127708962833),(1717,7584104490),(1718,1116991675178483832),(1719,247607957162466750291968802847),(1720,1121515066753458342),(1721,824246153319178382),(1722,96217938968715),(1723,7600851288121161269392),(1724,1085481871218172070),(1725,74961333740315296645193758),(1726,1116991675178483829),(1727,124806650757288),(1728,1026919682631073959),(1729,16443400372),(1730,869298094524981417),(1731,463901001410535438),(1732,508957340729835552),(1733,1012654900665982928595003260938),(1734,3288653839),(1735,62266764043590907841478678),(1736,10671472667),(1737,8412710711340798935190),(1738,968374535332282392),(1739,8855148803289835233310),(1740,968375087236792467),(1741,1040432681274695818),(1742,932356735041159310),(1743,1612355194636263462),(1744,355801964828868625),(1745,106394622638973023098208288),(1746,8523364137141049614495),(1747,106394622792125097779626016),(1748,508942496047685664),(1749,1026919682631098536),(1750,927840490828922958),(1751,8486430115490425069607),(1752,292764765259038737),(1753,62128313196576),(1754,10551893420373096783894),(1756,48384350666774),(1757,85772108693537),(1758,792729753228525706),(1759,11585420055184255893551),(1760,199025228652586),(1761,8597218666330316988586),(1762,1666385741552508947),(1763,1085495067438088337),(1764,11437373169657520111647),(1765,3367548648892260790728930442054176270729756678),(1766,96722588789153246367678496),(1767,891425033308082321392344514600),(1768,231450888945686),(1769,10551893412126692392977),(1770,14905496187692254560290),(1771,9187559539076192723097),(1772,106115489980561),(1773,1085463728873529489),(1774,1585329197415661585),(1775,1035914783498846238),(1776,1824012830908153922),(1777,1040449725382910157),(1778,1121528813870317779),(1779,8117274542246028517515),(1780,1504311682318065678),(1781,1121496924475826326),(1782,103916131229862),(1783,1837523629790265410),(1784,1040432681274703918),(1785,13872496542762075299913),(1786,411078048925822023393198867443441444667426),(1787,10847144907794660253719),(1788,74962256293718159898493070),(1789,940945655496914586780666634288),(1790,1040432123062132782),(1791,1666391792087965746),(1792,87421711753363),(1793,114363102445583),(1794,968375087236817043),(1795,96217939001489),(1796,101167352037523),(1797,233653469462570),(1798,932341891634380939),(1799,1288047087694618638),(1800,87421711687819),(1801,16617155269953007911884985071055224838),(1802,114363102126219),(1803,100617193644201),(1804,14351864145615215878150),(1805,963857191877664907),(1806,11142090152090762821673),(1807,1121528813869990059),(1808,95662813470735),(1809,35738154893343),(1810,297137347494716231541116469282),(1811,11437526291494759424041),(1812,15906472125),(1813,1396207697397170198),(1814,1396207703839662130),(1815,100949475293838794884833294),(1816,616566985941785177053134708909),(1817,6288294709540321106910483858055195),(1818,71946493676246669047557932604545187854),(1819,72846340961487382107504816),(1820,792729753094307879),(1821,66526628208720),(1822,1360184397399375886),(1823,122406174417886809864421391),(1824,4624906904185382819165433150668936),(1825,16616688747293212372292601788047179791),(1826,4624936612328326437093035213947016),(1827,12415672352),(1828,8892267487368790024334),(1829,66498631664601462463430801),(1830,1040432681274704047),(1831,9150404801458388541468),(1832,9187527987483609186358),(1833,75264229273503114548084790),(1834,287),(1835,381),(1836,8117283551094550700171),(1837,1115127105272491392062596523577869252337680390),(1838,1121528813870096557),(1839,3355828250),(1840,75264524642109967228846253),(1841,1292624905967648790),(1842,1117019164311478336),(1843,117661905821842),(1844,1040455772025577647),(1845,864774697312247872),(1846,1121528812259319953),(1847,9150233644881339097135),(1848,5050914270840438401461761145094198),(1849,78617229123606),(1850,824254950418817166),(1851,96218408632335),(1852,35738154893344),(1853,292764765258981393),(1854,371),(1855,1035933475196633138),(1856,369),(1857,9150404794861318774800),(1858,792356585258722879859044245536),(1859,7600923328665922953231),(1860,62129386946608),(1861,995410430440046736),(1862,9150512907648506642489),(1863,206716307021912),(1864,1441218405574565920),(1865,1121528813870317752),(1866,792713258406576209),(1867,247616118039010515035940519970),(1868,959353042628714636),(1869,113260235022414),(1870,139625333820366862),(1871,138851822372180542020913183647253517320198),(1872,1932092074401251350),(1873,508942495779250208),(1874,335),(1875,13208332681419566997542),(1876,1085497266461343889),(1877,35737282281489),(1878,1585329197147611168),(1879,13577884589027586605086),(1880,544999332492271641),(1881,9187437916593593720982),(1882,14026473504),(1883,1080962878159519856),(1884,936862535235395729),(1885,132506721951920),(1886,8117432182527241699476),(1887,1040455770951761991),(1888,7248511041),(1889,5368971293),(1890,508942496047562769),(1891,1026919682966642856),(1892,1612345848115945519),(1893,1121523864994062489),(1894,463919145969901590),(1895,8120926237),(1896,11585672257869074858031),(1897,72541378708319404323749902),(1898,62126769307665),(1899,927828394321231905),(1900,465519862226156918735029526667),(1901,86871619674145),(1902,819742553893158966),(1903,86871888822305),(1904,8855473096552094556231),(1905,716157013416034358),(1906,7870367244415686452791706793541649),(1907,8855238887383789076534),(1908,810742502202146832),(1909,869295894763380881),(1910,136349911810141),(1911,113260167405646),(1912,131951865233501),(1913,1441187618644811805),(1914,8855405529915917942896),(1915,30239925518358),(1916,136902151053457),(1917,3691331610),(1918,8782877617357913024864466516492302),(1919,86871620321313),(1920,1585333595462623264),(1921,7583948848),(1922,10847144912193310744582),(1923,62127708831773),(1924,1035914785915191329),(1925,13577884615421100621854),(1926,684626314170916880),(1927,13577884589029197217822),(1928,72541378640772006982975518),(1929,132506520658095),(1930,106115221528721),(1931,1117012018358452376),(1932,1080950779504238625),(1933,106115221545105),(1934,115462278168669),(1935,72542633438249964938723358),(1936,932353984047022112),(1937,8855301933380122583070),(1938,7932928700348475007112),(1939,8855364983772758269967),(1940,64987511238522682488291475),(1941,864774699459747904),(1942,12618036865563303231567),(1943,7121258450856128413729),(1944,869294244489199649),(1945,932350687727312960),(1946,18777475348516194578546800924689514502),(1947,1080977173152145472),(1948,972877035583225992),(1949,123323420558928413895180320),(1950,9150296712868308394014),(1951,4026916890),(1952,14795212040019890470978),(1953,1072128616654514500039738646542),(1954,66526292607008),(1955,1932087675817869326),(1956,105562781106209),(1957,7084265882966949969984),(1958,8117486214177897996433),(1959,48383813427217),(1960,13356478642840710758464),(1961,100615112966208),(1962,111230030706471563319312431),(1963,247607957531388113819781029905),(1964,100615918420001),(1965,8855148803294063091727),(1966,7890565463819542732408618857209862),(1967,175934276116512),(1968,1932092624492707862),(1969,64683139808148347521720352),(1970,716158112457957404),(1971,8523229028602338467990),(1972,8523224525002308313241),(1973,100617059360889),(1974,72845455409661261185933454),(1975,75264524642109966758838415),(1976,2398328961400091959318),(1977,4464639044722836865056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394478 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210443b856b13c5 0x52409d814511b2 0x208c58a8b2b043a 0x238c315830705f6) (w 0x9241678e69086e 0x28ac038822b0e22 0x278e00f88b1058e 0x3264420839910ed)) (q (w 0x7c0a4813b028a 0xe6608c80710492 0x208c3c4c78909cd 0x270c052809711ae) (w 0x278c34c899d0732 0x266c2ff85e706b2 0x1c41158e69086e 0xb1c16782d71456))) (q (q (w 0xe6600f88b10492 0x21dc46c81211d39 0x1e2446b80a712e2 0x9cc41183b11082) (w 0x2c545ee82f911c2 0xe643eb89f50686 0xb3c388807105ae 0x17fc21b82c71456)) (q (w 0x2374115899b1cd2 0x9ce00f88b10492 0x25ea163ced903a9 0x7a445b439986da) (w 0x2fa463941e985e2 0x2f346e9471187be 0xc1c6e3478980fe 0x6340c582109163)))) (q (q (q (w 0x2676494883a91b3 0x26724f1cb091569 0x34e4694499d9c22 0xfe45fa896c9613) (w 0xf3a595c3771db6 0x2d0e19387f9056a 0x20f42e082e510e1 0x63c1bb8b2b1c0e)) (q (w 0x17061fc896d1db6 0x2134217822b17c9 0x21144238561155a 0x21341158ebe979b) (w 0x20fc41e8aad1b72 0x20fc5e68119108a 0x2c9a556c847107a 0x2ab44288ced15ba))) (q (q (w 0x381c41f85c1109e 0x2a4c0388b2b108e 0x63c0e983771612 0x17061fc896d1db6) (w 0x1702423c3271595 0xddc76d896d133a 0xa0c6b7437787f2 0x1b424b6c3270b83)) (q (w 0x20f41818415161a 0x20dc64783270b82 0x21244218839133a 0x210400f883f1096) (w 0x328c42646d186ee 0x13141168237086e 0xc9c3a4878f06ce 0x20f4272872312e6))))) (q (q (q (q (w 0x74c50588450232 0x63c41d80710146 0x3bfc40a870b1526 0x210400f883f0da2) (w 0x1c2c41d46d186ee 0x1b4476f8dbb1342 0x208403f88c68da3 0x20cc03f88fa907b)) (q (w 0x221c0f58832955b 0x213c09188d095bb 0x208414186469613 0x2fb2323cc5b10b6) (w 0x184a595c01f0456 0xd2419747bf8f7e 0x2f7667a855a979b 0x33225f4c3151d51))) (q (q (w 0x2fd600f88c71a36 0x20ca664c07118f9 0x1a541ab4ced8606 0x25d40ef892e8d2b) (w 0x23c2704cf591c2 0xdde1bb884089c3 0x2be2694c1fd1075 0xc0c6314db789ea)) (q (w 0x3a764c388769ba7 0x2d1a75fc05f0369 0x7844d14b47812e 0x1244620805a9db3) (w 0xb5c55c81d49db7 0xaec77b4ab98826 0x397a7bacefb064e 0x1d6411783251b22)))) (q (q (q (w 0x20ac41283258506 0xb5c0408087011a 0xc24541828f00e2 0xc926c8c22517ea) (w 0x23cc4728a8300e2 0x3644413807500f2 0x2fd4184828f05ae 0x4647ba4079844a)) (q (w 0x1c40ea81d702fa 0x3a242b086b6851f 0x216c2d484e317f6 0x4647ba88c711a2) (w 0xb5c0ea81d702fa 0x10441a989d900e2 0xc9600f8315076a 0x1ade68e83270dc9))) (q (q (w 0x34741938bdb16b1 0x3a225edc01f076a 0x1fe410b825f09c6 0xf941e782bb04f6) (w 0x214c5ed81810daa 0x221443f887910de 0x1adc043808d011e 0x1c8c36e86e313b2)) (q (w 0x347419a8327101a 0xb5c18a8325003e 0x7c1478820810f 0x20414788c6811b) (w 0x21c541801f011a 0x2366788886810f 0x2f720c0ca83150d 0x1c5466681430b02)))))) (q (q (q (q (q (w 0xf7473c427b8762 0xc961ef8e78851f 0xd760048c2306b9 0x299a35bc6dd1019) (w 0xe1473c4a67843e 0x1ace2b086b297b7 0x30325eeccc113d1 0xc9c1158cfd0c2a)) (q (w 0x2fd679981410232 0x32a45fa8e070639 0x2a5fdc221044a 0x2fd217fc2ff05f2) (w 0x235c6b488e10602 0xbfc41182d71e66 0x203246ec8dd17f6 0x2374169822d1ba2))) (q (q (w 0x23766ba80a10232 0x237646e870b1385 0x83a5fac3e51519 0x1345054bfb942a) (w 0x1adc1b3822d05aa 0xe1441d80a1064e 0x1ade0a081470232 0x1adc606c32716b9)) (q (w 0x174470546b78232 0xc1464a4ccd8d92 0x19dc3614c95803e 0x325446f8acb07be) (w 0x1fec3e686350ba2 0xa2c3278a190d92 0xa9413c863b051a 0x29dc733859c8cef)))) (q (q (q (w 0x13400482a50ca2 0x199c6b88cb899e3 0xb4c5d1855316d2 0x9244cd8e690866) (w 0xa2c02480090456 0x27bc3914553854a 0x33f61be8a1696d3 0x35a651b82c51c3d)) (q (w 0x2d52423c84711a5 0x12942fb4b5587be 0x211c3428b54894b 0xdf450b88e2908f) (w 0xc9c3fc8a97079e 0x1a9467e86c2942f 0x285c61788d31186 0x1b8c49c87e50ff6))) (q (q (w 0x1c8c4068a190e92 0x199c681822d108e 0x142c6b484a50bfe 0x193c678859d0aa6) (w 0xfa413c863b0ca2 0xa2c02686770456 0x199c2fb43e9854a 0x44c0db45539a46)) (q (w 0xa941f4828c8ca3 0x13cc482828c87d3 0x199e1f482a514ee 0x193a33bc95910d1) (w 0x1982152c2a50cce 0x220a333c88512aa 0x104c1b648479476 0x9bc2c74a1785ae))))) (q (q (q (q (w 0x308c7a087948b1f 0x331a51dc5290a22 0x13b40d04b55864e 0x230c1938e7e8343) (w 0x237c76488c299e3 0x35d66d988c699fb 0x213c46883851819 0xc9c72f4d9191c2)) (q (w 0x38446688edc9ba3 0x387e0f98b509c17 0x3c5a733c5611651 0x36cc4684edd8856) (w 0x3d062d48ece9e2f 0x27a27bbca190f51 0x20847bccaed1342 0x7dc43a883f1ef7))) (q (q (w 0x21d27bec1e103e6 0x20fc0f081f71ef6 0x216c2b08e1f16a2 0x3dee3cf880c83ef) (w 0x7b441f8c6b1185 0x167c7334c6b83ce 0x346c01280da9ccf 0x20840d683ed1926)) (q (w 0x7ac635883f1186 0x7dc73381e703da 0x6b6466892310ea 0x97c1f183e11a8d) (w 0x30bc593880b0d46 0x234c2b0888d1196 0x2ca43f581e703da 0x15842cf81ad1432)))) (q (q (q (w 0x345c20a41ad90ea 0x31ac09988d098d7 0xdf420883d707da 0x7dc2b088c3164e) (w 0x173c5d74c6b91a6 0x1de428f84c10036 0xf6c38d86d90efa 0x196c46788c7080e)) (q (w 0x232c4688b6d1d5a 0x1ea43b088c5111a 0x12744b987a11432 0xe3c23285611652) (w 0x147e469869d072a 0x15843f58c1511a5 0x2e945f9465b9432 0x3dcc34e877907b6))) (q (q (w 0x37ba3bec6870d12 0x231444688cb0db2 0x101c16b867096db 0xe5428f8b6d07b6) (w 0x11943be894b071e 0x136424e865b0bfe 0x31ac0f6893d1652 0x234c50c87610f52)) (q (w 0x1584462888d1196 0x324c209451f90ea 0x196e0ff88c31df2 0x27a2338cc8f1935) (w 0x33423bec9291c22 0x164668493d9c22 0x216a5b6c1d101a6 0x29742014ba59efa))))))) (q (q (q (q (q (q (w 0x230c6468d1a975f 0x2e940b88cd11aba 0x31ae6ae88c2982b 0x4340d28d1b16da) (w 0x34c06c8059182a 0x4144f441a5974a 0x30565d2805916db 0x345e6ae84151185)) (q (w 0x16460a817119a2 0x346a066c0cd174a 0x39646684f7387da 0x392c7b988c31aba) (w 0x23340bd81711246 0xcf40ea4e59974a 0x346c7bec8c31aba 0x3340688e59021a))) (q (q (w 0x27a20d2cba5034a 0x41468b8e59812a 0x345e5d281a5018e 0x3dfe02380f313d1) (w 0x33468b8e4102e2 0x3360d28ba5119a 0x2e9406d8f73035d 0x2fc631851e9a2f)) (q (w 0x3cc6ae88c31a2e 0x5ec0668cd113d2 0x6c205fc1a502e2 0x25402c8047035a) (w 0x6945d2817b017e 0x3ce68d8c6a817f 0x2fc0668c1501b5 0x2e9408680f2819b)))) (q (q (q (w 0x2fc0828e59019a 0x6e205fcba5034a 0xee468d8c931c8a 0x5a45d288cd0766) (w 0x1e9456c40cd82de 0xab2079c0d101a6 0x7440d780c10696 0x35740b781690316)) (q (w 0x230c05f8ba5119a 0x248c1538e4a8183 0x396406880d301e6 0x10c40608d5d1aae) (w 0x5bc0b48ba5119a 0x234a060c8c3017e 0x304079cc5f164e 0x2fc2b0837d119a))) (q (q (w 0x30403380f28183 0x15841be8ba5119a 0x19406640c1817e 0x2fc5d280c11936) (w 0x33445b681728183 0x35745d280590182 0x2e940328c9b1186 0xa9c1f840cd817e)) (q (w 0x2e9449e8d5c81e7 0x3447bf81ae82d3 0xecc1dc8d1b1926 0x230a0d2c163174a) (w 0x33405f81a502d2 0x3340eb8d5c819b 0x5a472c8d5c82d3 0x3040668173020a))))) (q (q (q (q (w 0x19c405f40c1974a 0x2fe5d280c11186 0x10d44f4848f096d 0x6d40878105055e) (w 0x2e94466859f0362 0x27a402480688183 0x6bc0878105086a 0x30469d8ba5119a)) (q (w 0x167c69d404991a6 0x316408681af0362 0x1264698ba50092 0x230c64986710819) (w 0x2e94024833d1aba 0x30c0628025004e 0x2832024c0bf017a 0x230c6ae8e59067a))) (q (q (w 0x30c5d2804918c6 0x324c7be4049817e 0x12405f8025174a 0x230c0b38410804b) (w 0x2fc0128f791aba 0x6b433881748093 0x1247bc8d5d1186 0x346c2064049974a)) (q (w 0x1a65d2810d02d6 0x1940648c9b0819 0x230c03480490372 0x2fc0128f791aba) (w 0x33440b84025974a 0x1262c68b3b04da 0x124034c1eb10e9 0x20845d284111926)))) (q (q (q (w 0xaa42094049804a 0x12464d83ef0372 0x8044614049974a 0x944108049017f) (w 0x9405f88208093 0xcf450189e8817f 0x7ac43a8e010183 0x30e5d280251042)) (q (w 0x234c63889db119d 0x16341888e3b11a2 0x1c402081af1926 0x167c0c68a6f1356) (w 0x231c27281eb10ea 0x2e9402480bf0186 0x74a05fc0251042 0x21d405f8cd10b2a))) (q (q (w 0x94410804903d6 0x2e9466886f88093 0x941008820817f 0xc4413488d08187) (w 0x230c20884151926 0x22bc0e981630186 0x2e9405f8d4b031a 0x231c02480251042)) (q (w 0x1a6012882100d2 0x1a40f580c110e9 0x944108049020a 0x33bc5934025974a) (w 0x10541be88d30efa 0x7f44108d1b0cb6 0x7fc46181e710ea 0x1265d28025107e)))))) (q (q (q (q (q (w 0x1a601281ff107d 0xed44698575164d 0x230c1f6841106fa 0x9441f8ba500d2) (w 0x12619280258092 0x1a608c871712a1 0x2fe3868a250f11 0x3063b189fd0d85)) (q (w 0x345453b84a909a1 0xb4c27d8dc71d52 0x7ec1e740c3813e 0x3362e388e2818b) (w 0x21820b4c07d1b0d 0x2d3a0d2c8d7051e 0xa2470641ad937e 0x1a943b2840483f7))) (q (q (w 0x1722156c38704d3 0x238c2048769136a 0xed632586c68623 0x12a61b18df706c1) (w 0x2a2c6cf311555 0x1e9a2cac3b30772 0x7ac00745c783c2 0x196e6798af88c97)) (q (w 0x732338c5670e61 0x38444e147639eea 0x6ba4d5c9290efb 0x7fc6a04a0382fa) (w 0x7d44364a7786ee 0x346c18d41f59066 0xef464689db082a 0x233c4e385890b0e)))) (q (q (q (w 0x18f45d38ccd1186 0x10c421580250506 0x122c0fb8653115e 0x2fb44e38bca8637) (w 0x6444f4458789e6 0x22842a78edb0b3a 0x13cc34d822b0b0e 0x10ac21885ad0916)) (q (w 0x1a8a2c3c1f7119a 0x308c4698c2f1546 0x203449c8561119a 0x120c1418d369547) (w 0x161c4678aa318ca 0x1f0c0e145878566 0x168449c87929547 0x2ca4406894f093a))) (q (q (w 0x179c5f688d3185e 0x158401288c51196 0x161a3c9c22b11a2 0x9446887931d6a) (w 0x3ad22c3c2b30ac2 0x2ea256cc561004a 0x21d433a8b230796 0x120c7a68b2f0c6e)) (q (w 0x6c4f481910b3a 0x1e84370863d0bce 0x20845a787c912e6 0x13b4504876d09e2) (w 0x232c4a7849d0b42 0x20fc611806d118a 0x10d42958edb18be 0x2ca42cf81f7119a))))) (q (q (q (q (w 0x6e25c80250ac2 0x333431982870911 0x6c319c8cf198e 0x1e0c5a787c90c7a) (w 0x12742d084ed1412 0x1584012894f1652 0x6e46288cb0972 0x23443c1863d0c65)) (q (w 0x116c3d68bc71412 0x231c46288cb085a 0x3d7450446338456 0x29c21e844510ea) (w 0x39446638af30bd6 0x22bc45285ff0c2a 0x18cc00d88d10b0e 0x231444688cb118e))) (q (q (w 0x1ee44a7849d15b2 0x1b845a787c9101a 0x20fc611806d12e6 0x2ca42d088cd18be) (w 0x2e1a00dc0250ac2 0x18ce467843f198e 0x1b440687b91196 0x944a784df09c6)) (q (w 0x2fcc46146758ac2 0x354c16b831506fa 0x10d429a86751666 0x2334611869915b2) (w 0x139441084e311a2 0x6c26f87750f86 0x12742d088c51196 0x1584012894f1652)))) (q (q (q (w 0x101c5e08e968ceb 0x307c16b88af1186 0x22344658b3309fe 0x28643b08025118a) (w 0x1f0c33a847b0c66 0x137c46888210eea 0x168400d84e309ca 0x127456c88c51196)) (q (w 0x1584012894f1652 0x1b434c880d0f72 0x233462f883f1846 0x143429384c08037) (w 0xcdc3db881288f7 0x30bc593867d0d46 0x22344678cc708f6 0x253c594849d118a))) (q (q (w 0x1f9449c8561004a 0x234c5a789fd101a 0x3a5c19d839a866f 0x1d443e181c30266) (w 0x1a8c232825f0eea 0x232c2d08c2f164e 0x12742b088c5111a 0x30bc551439b91a6)) (q (w 0x234c46288cb1bc2 0xe6c0aa858a88f7 0x1a8c2ff822b17ae 0x2ca446385e7185e) (w 0x24e42b08025129e 0x13fe00d88d3101a 0xcda293c01b0a3d 0xcde00d84b909fe)))))))) (q (q (q (q (q (q (q (w 0x231c2728e0b1041 0x23342bd806d066e 0x7dc0128561129e 0x30645ee43378a4e) (w 0x24a454981d30aa2 0x149c0c783370b16 0x1584594801b0b3e 0xe6a00dc1f7004a)) (q (w 0x30b476e81550ba2 0x1a8c23284290f2a 0x232c4a788d31272 0x20343f288c5092a) (w 0x15846178b290b42 0x6c5e5853f004a 0x6c18d8d74866f 0x1584012894f09b2))) (q (q (w 0xc6c3c98cc68637 0x1e4c25d88ce8737 0x1f943dc83370d32 0xe6c5a787c9101a) (w 0x10a43ca8de10f86 0xc6c2c388c709be 0x1684465894f115e 0x125401285611652)) (q (w 0x394218dc8c50036 0x12ba19bc5ff1792 0x122c49a439b860e 0x23441cd88208977) (w 0xe6e46384e309ca 0x13fe0c8819313d1 0x2344410830702da 0x2ca42cf8db309ca)))) (q (q (q (w 0x1584012894f09b2 0x1de40968c3e82db 0x1684277854b0392 0x134c410843700e2) (w 0x231c2458935099e 0x231444688cb02da 0x21d418d849503ee 0x6c218842b0b12)) (q (w 0x1b84406879f1652 0x1b44a784d912e6 0xe6a0b6c561004a 0x7da1cdc4d91bc6) (w 0x93c6bc44ef89fe 0x231a293c623060e 0x149c4688db30976 0x314426744bb804a))) (q (q (w 0x208427288c70916 0x13641cd84ef0976 0x15840b685ad129e 0xc6c00d81f7004a) (w 0x24a45ee416d8a3e 0xc6c0b681f71a96 0x12ee19e81d88737 0x253c6a589b119a2)) (q (w 0x942b0839b0b12 0x6c218842b03ee 0x6e18d816d0566 0xd820b6cd0d1ac5) (w 0x3bec1fe8279193e 0x26fc40686dd143a 0xcba0fbc327169e 0x3c5c463431b868a))))) (q (q (q (q (w 0x24844e1439b804a 0x3c10089c289df 0x149e1cb8db08a3f 0x19522c3c79b14bd) (w 0xbec7498b81069e 0xe1c202434f8602 0x162e75089728b13 0x188e5f28b7b085d)) (q (w 0x2b9a319c7fb0d89 0x395c56d467587be 0x1e0e31e8ccc8edb 0x2eba3c9c3d70265) (w 0x1e4c0da479b86fa 0x22961be87329027 0xc1c4168201116d 0x88c58a8d2f05ae))) (q (q (w 0x1d32416c229044e 0x3d0445b88671526 0x89c1118b151222 0x1e6c52748af8452) (w 0x88c58a83df115e 0xc5c0638229044e 0x17843358d2f05ae 0x20b411382230bc6)) (q (w 0x23346a6884a818f 0xc9c0be81ff0e9a 0x2c545628f3f125e 0x316c11382290446) (w 0x219c4c88ee88bc7 0x1e6e0fc82010e9a 0x89c1148223162a 0x177c4cd8346905b)))) (q (q (q (w 0xdf447a80c70bc2 0x2c545d38c7318b6 0x31c4868a190ec2 0x219e1148223044e) (w 0x1d3441689e31dd1 0x88c58a88670402 0x361a433c2270452 0x74462d807105ca)) (q (w 0x1d34416884b0282 0x8a41118b1503fe 0x1d36063890d044e 0x1d3463985891149) (w 0x219c4668a8d02fa 0x28643b08b1507be 0x8a411182271ace 0xf9c3ee8dee8e9b))) (q (q (w 0x23a444f85d50c7a 0x8a41118b1505de 0x31dc063890d044e 0x31c4868b150cb2) (w 0x1e6c11482270446 0x359c50c87610fa6 0x8a41138223162a 0x1ccc6be893e8f37)) (q (w 0x316c689837d149e 0x1fac3a6889d0f36 0x24346b38a190ec2 0x88c58a83df018e) (w 0x172a3a6c2270452 0x20b40d0837d0d66 0x8b4193865f06c2 0x177c4cd85f7119a)))))) (q (q (q (q (q (w 0x227c2f085d50bca 0x25cc4da874d11d2 0x1a342d081331222 0x1db439187491752) (w 0x31c4868b1507be 0x179611482270446 0x179462d82e50bc5 0x2c541ef80c7121a)) (q (w 0x31e11382290446 0x31a2f1c3b1133d 0x1e4c20845e59e26 0x1cce063837d0e66) (w 0x9fc33e8de11ba9 0x18f43c185d10fba 0xc9c474889f0baa 0x20343f28a190fa6))) (q (q (w 0x8b42fb8d670466 0x88c11385df0bc2 0x31c00f88cd0452 0x85c07186d48e9b) (w 0x1a341f182870d02 0x1b043b687830ba2 0xc9c474889f0baa 0x1f94063801f119a)) (q (w 0x359c119874d101a 0x177c2f0822d0bee 0x1ccc54d87f90032 0x7c3918749119a) (w 0x31c11482270446 0x26a44b78d668bab 0x34bc2f282d718b6 0x1c8c4f785d5121a)))) (q (q (q (w 0x7c46685e10bbe 0x8a41138223018e 0x5a61738168818f 0x1d2454686311535) (w 0xb8c4e842238e46 0x95c43b88190d92 0x264645422780e2 0x295477e42299556)) (q (w 0x2f044aa838d0176 0x1a6c73d8723094e 0x21e443f80710a26 0x804171804b10de) (w 0x31c00f88771032 0x1dec08c85551b2a 0x2ee07b824d18b6 0xcec16082310739))) (q (q (w 0x36c449782930fde 0x53c11381550d92 0x1c4441803f0176 0xb8c437887f06b2) (w 0x80407b824d18b6 0xfe00f88771032 0x1124149825519b5 0xafc1608565003a)) (q (w 0x1fbc19d85490a9a 0x1b246d8892f0f3e 0x142c10082e3101a 0x21dc40c886f10fe) (w 0x46443e85e7003e 0xfaa05dcc5b00e2 0x2f5c11688850bfe 0x221c11589710ffa))))) (q (q (q (q (w 0x271c26c8d9502b6 0xfc05d877b0096 0x206400f887705c6 0x12e407b824d18b6) (w 0x3dc0a7403f80e2 0x135c12b803e8177 0x20343cf854d086e 0x3dc28581190922)) (q (w 0x53e05d880f10fa 0x12443bd415b8a26 0xfc26b422781ee 0xfe0a78555044e) (w 0x95e04c896909a1 0x1dec0ad8227007e 0x31c07b814f0aaa 0x20ec0f28a4c807f))) (q (q (w 0x135c03880991386 0x50c00f80f70232 0x4645558a4c829f 0x1c401f814f003e) (w 0x56e08c8a4c829f 0xb3c1be82d7126d 0x1f452642279436 0x53e0a784d6873b)) (q (w 0x2aac1ce8491001d 0x3dc01f814f003e 0x3dc6ce43eb8232 0xfae0a783eb18b6) (w 0x8444e182270151 0xfac038804b0d22 0x7c07b81191556 0x3bd2113c14f007e)))) (q (q (q (w 0x1fd427d8c5b1d46 0x7c4e1837d09aa 0x20ec0f28e7301ee 0x7c07b81191386) (w 0x12441138143007e 0x12440a74227829e 0x53e07b82271436 0x189c5af40bb8176)) (q (w 0x13ec27c83a70a5e 0x3c26a854912d2 0x20347ab80710f3e 0x8647a9850b149a) (w 0x86c3af82050eee 0x1fd2113c0c7043a 0x14ac37f43a79ce6 0xe9c62d8227149a))) (q (q (w 0x3dc08c80bb07f6 0x328c063814f007e 0x3dc7a981ed0d22 0x8a426b40bb807e) (w 0x95a0a7c01f0922 0x1c426b4227818e 0xfc0a78119149a 0xfe07b80bb0922)) (q (w 0x3d640c980591d31 0x4642c585288177 0xfc2aa84370a16 0x53e2cb84d6807f) (w 0x95e01f80f702a5 0xe9e4108ec9105d 0xf3a1f5cf4511c5 0x295c28d43fb8d76))))))) (q (q (q (q (q (q (w 0x221427885bc8893 0x192c3bd44a79032 0x17566cb866689a3 0x27a43c085d11579) (w 0x17322efc0f70a16 0x1f942ef45cd8bfe 0xfc3488971101a 0x221a2efc2570456)) (q (w 0x3a242e882370b9a 0x25546cb88831286 0x173643a8819110a 0x17fc2608b9f1065) (w 0x5a41d385d11b3e 0x5a611b880d0f72 0x20c47ad81eb0395 0x8dc4e781688bc3))) (q (q (w 0xe720b4c7230e92 0x29321cec82f03d6 0xe740b480251642 0x1f4c37085cd0bc2) (w 0x316c4e68a1912e6 0x1a6c2ef822718ea 0x154401f850b0232 0x95c11585130aaa)) (q (w 0x337201fc597018e 0x1e042e8880d064e 0x25b2113c9e902d3 0x95e412882b1036) (w 0xe7601f814b0a51 0x7522a8ce170639 0x3dc05387f517a6 0x23822e6c03f0296)))) (q (q (q (w 0x29ea2efc85d1346 0x384453b814b09b2 0x112401f813f003e 0x112601f814b01ee) (w 0x3d4c2b481ff129d 0xe7401f80f710ae 0x112626c84490bc3 0x17962e589fb0a8d)) (q (w 0x189e01f84491c29 0x27426a8b3101b1 0xc642f084f1001e 0x112431382190f2e) (w 0x4fc00f80f70b9a 0xdf41b94319807e 0xb5c06c800e8893 0x1e8c3b5840914be))) (q (q (w 0x10dc59884cd0a8e 0x86409f850b0232 0xe742b4889b18b6 0x3d4c3d5844903fe) (w 0x3dc01f869110ae 0x3ae473d800e8b9b 0x112444d8c5b0b9a 0x1a4442b8f530f56)) (q (w 0x151a2e6c0f7007e 0x27421b800f0b0e 0x4642e684d3099e 0x15a444d8c5b0a16) (w 0x1eac22481ff073a 0xfc34888571ea6 0x1dac52f454781ee 0x13ec2e5800f0f66))))) (q (q (q (q (w 0x7fc224854709b2 0x3d4c3d58c5b0ad2 0x3dc44d869110ae 0x151e18c839d007e) (w 0x2cc26c8f630b95 0x161e70a8f770402 0x3c342e589e50f51 0x142c26c84fb123e)) (q (w 0x4fc00f81191c2a 0xfc2a38319073a 0x178624884d68b9b 0x11642f28b8119dd) (w 0x28bc26c85e1086e 0x146c216852b0a5e 0x464100858718b6 0xc641ce813f0a16))) (q (q (w 0xfc0a585470146 0x1792100c5cd01ee 0x134c26b84d9086e 0x247c42085690922) (w 0x28c2e680b30402 0x7c28581190a8e 0x8061ce803f027e 0x10dc2c543198fb6)) (q (w 0x8ac28581190632 0xfc4d6820100da 0x155458389cc8633 0x165c100803f0632) (w 0x153403643198456 0x142c08c84370aaa 0x135c0518226873b 0xc644b987a1073a)))) (q (q (q (w 0x80401f80f70a16 0x73c0a742278b2e 0x1b201fc227007e 0xfc21b85550b16) (w 0xfe100850b0232 0x31c6478c8d0015 0x11342bf8556829f 0x54c01f80c71db6)) (q (w 0x29020e7c01f029a 0x64c063857b00c2 0x7c0a6815302ca 0x806136841482cb) (w 0x59c100422782f6 0x30c218cc01f029a 0x14be208839d818e 0x7c0a681670632))) (q (q (w 0x5ec587859482cf 0x59400f814d02ce 0x2da44bd4167818e 0x14a2a3cc5b0633) (w 0xb5c2a3428b8516 0x1034086800b05fa 0xb022c3c0c702c6 0x1e3c4f784c51b5e)) (q (w 0x161a2e6c9730e46 0x28b417e8c5b1506 0x73c2068b190016 0x5340b3810d02c6) (w 0x17322c3c0c7003e 0xb5c1378481086e 0xad4493426f803e 0x129c1d385cd9a6a)))))) (q (q (q (q (q (w 0x1ee4541818112f6 0x17fc39189ef101a 0x7c128826f04ee 0x141462d8a83073a) (w 0x114430f41819962 0x606282839d0302 0x60421a848f0515 0x33cc06383ef015e)) (q (w 0x58c0b281cf02a6 0x7c0a6810f02c2 0x59c2c381a9073a 0x58c2c3839d1696) (w 0x2be00f814d02ce 0xe740d38595044d 0x29320b0c0c707de 0x30320b1c875004a))) (q (q (w 0x104408c816786fa 0x5340b280af02c2 0x7c08c8163003e 0xbdc2ca841082c7) (w 0x58a0c0c0c705a2 0x5840c08c5b1506 0x2bc023804d039e 0x53c00f814d02ca)) (q (w 0x5940578161100e 0x26e2057c01f029a 0x1d0c2ca414f8772 0x534057814f0a5e) (w 0x2bd2057c0c7003e 0x13f20b0c0c70942 0x31c21a4163862a 0x606063857a82cb)))) (q (q (q (w 0x257a0d4c0c71469 0x31c00641cf818e 0x2e063800a801b 0x308a113c0c71721) (w 0x31c491426f818e 0xa2e0638c4084ef 0x1f1a21ac0c718bd 0x31c55344fd818e)) (q (w 0x14be0638af48a0b 0x364a2bdc0c71ac9 0x31c6d54587818e 0x1796063869a8bc3) (w 0x258a30fc0c71101 0x31c3d24627818e 0x188606386208c63 0x11f2325c0c71d8d))) (q (q (w 0x31c4b4447d818e 0x1a6e0638d808d23 0x2512360c0c713d5 0x31c45d46ff818e) (w 0x1d360638c9c8e67 0x19523afc0c718cd 0x31c3b84655818e 0x1dc60638eda8edb)) (q (w 0xbfa1aec0c706b9 0x31c51d42ff818e 0x165606385948f27 0xd3a0b6c0c702d9) (w 0x4340d740c7818e 0xf5c0be8f3e869f 0x1054655852e8f37 0x1f1e3a187a5961a))))) (q (q (q (q (w 0x1ff643b8f23080d 0x196e2508c8d0cb5 0x15a2a7c54f14d9 0x1b8405b81c9033a) (w 0x1bbc4b980578dea 0x176c320863f0ef2 0xb9c23485230cc2 0x3843748010833b)) (q (w 0x72405c82070032 0x1bdc45682c10396 0x6743ef89ef12d6 0x3ddc1738b1d0b92) (w 0x1cdc37a80b6833b 0xa144c589270066 0x1bac011403385ce 0xa7c130815900ae))) (q (q (w 0x2c742e486610cc6 0x1f4c05b80b90396 0x24ec37a86e1136a 0x15a011c2e70e6e) (w 0x17240ac80110dd6 0x1b844da81cb163a 0x9f44b986f50172 0x108401182c1124e)) (q (w 0xb9c0ce84230006 0x26ba001c0710066 0x107c20d8c5b0506 0x8e25087a48023) (w 0xce5cb803f0e2d 0xc146798c8d02c1 0xa2c0c881b280af 0x107420f8abc816f)))) (q (q (q (w 0x39f434040b99cfa 0x1be20b0c31f02b3 0xc04169419d827e 0x9f62cf85c484c3) (w 0x2e4462814b0df1 0x10647bd8544850b 0xa14473829f883a 0x4fc0b08dea85cf)) (q (w 0x159c2b488ef1086 0x231420e841f05ce 0x58614288e70172 0x56620e841f02b1) (w 0x4fc6f58285863e 0x159c2b488ef1086 0xa7e05c88c5053e 0x231400f828f11a9))) (q (q (w 0xa141ba837d0172 0x7e414f88e70296 0x7c46a816110be 0xdaa0b0c0b9118a) (w 0xf24497429f87ba 0x56446a887903da 0x2e4462801f02c2 0xae416988b285cf)) (q (w 0x17c411682e705ae 0x29345dd87b900e2 0x7b420f8419101a 0x7c46a816110f2) (w 0x46447580b9118a 0xc7c3dc897882c3 0x23ac0b08159101a 0x2e4462841f0832))))))))) (q (q (q (q (q (q (q (q (w 0xcc13b89c682b3 0x107420c858a82c3 0x4615980108573 0x1c44768c831049) (w 0x246c263891d09ca 0x924752841b0832 0x4445980b9118a 0xa144fa42e782b2)) (q (w 0x23140ac80111166 0x1d1447342858172 0x239414281190572 0x44459824905ce) (w 0x460ac80b9118a 0x2e6008811b1b15 0x26ba0acc24504c1 0x34e43be426193aa))) (q (q (w 0xae6318866e850b 0xb9e2f58a610d01 0x22643bd87f51c41 0x24a4460436b80e2) (w 0x106e4948ab48833 0x1b220ec2a30bc1 0x107e21b84530fe2 0x1b32210c1491975)) (q (w 0x26bc241859d0a32 0x1ffa211c5e70ba2 0x3a4448b41f183e2 0x3a8a234c8e111a2) (w 0x2c5a374c8f91d1a 0x1a8a375c12b0476 0x181e30385eb08be 0x1672377c22b0c45)))) (q (q (q (w 0xebc1d446f58a06 0x17642eb85ea8753 0x83475388a2875f 0x139478646f7840e) (w 0x221a38bca7b137a 0x15a42e547379e8a 0x2d6a3ffc4e50efb 0x444e9480784f2)) (q (w 0x11145a68528904b 0x3b943094445886e 0x111436786cb0f82 0x2ddc704822d0be2) (w 0x1422222c01101ba 0x135c26785570132 0x17c678c88e08a13 0x20b601985810201))) (q (q (w 0xda421cea518f5 0x33d4779825b18a6 0x234400f88e112ea 0x2eec391811f0ed6) (w 0x21ac442890b114e 0x25d473c484b8022 0x32bc707485791c2 0x1b84191829104b6)) (q (w 0x2d64454885719ea 0x242c45389731776 0x77c4ba886b110a 0x7c0efc01111c2) (w 0x6440ca817d01ba 0x21ac0be8bf490af 0x215e42b88d10322 0x217e43581e11109))))) (q (q (q (q (w 0x12f66dc84bd129d 0x213c0908a4d1486 0x245a433c1ed1206 0x16b423e880b0762) (w 0x21ac75e83df0b3e 0x22145a789bf053e 0x1eac077831f10ae 0x7c470832d0012)) (q (w 0x217c1d5429f9442 0x5c401380b710d6 0x243d580ef063e 0x2214097832d910a) (w 0x243d5885703a6 0xcbc11083430346 0x3bc14f88d10636 0xa7e48180090f56))) (q (q (w 0x2c241a184111b21 0xa7c481831b065e 0xda473b84c690f3 0x190c3178d3f104a) (w 0x29a4363868b122e 0x242c45380dd0d8a 0x23841ef80090f56 0x2d021b4c287003e)) (q (w 0x11547348d211606 0x167c2ce84930856 0x1f8c1158acb06d2 0x25cc5a787fb0f1e) (w 0x2418f88571432 0xa7c48188f901fa 0xda643c801f11c2 0x1b842da8a211109)))) (q (q (q (w 0x23841b48c5b12e6 0xa7c4278879003e 0x32e21b4c8f91206 0x2b2c1418c5b1ce2) (w 0x23842f3822b0866 0xd6400f875d12ca 0x16d600487ab063e 0x213a2a0cd590a81)) (q (w 0xf7c2a085811816 0xfe4468855b0ac2 0x150420888e08a83 0xcbc1a18a190ec2) (w 0x1eac1b485b50636 0x16721b4c0fd0012 0x17ac245846504fa 0x15843c9843704de))) (q (q (w 0x3742ad855f1682 0x28643d4853f1216 0x1a0429086c912ae 0x32ec48985d10cfa) (w 0xda45a787e3063e 0x243d580fd10ae 0x8ec36a427d8022 0x4bc5c783671232)) (q (w 0x2aec0ef45418022 0x2f7a2afc0dd03bf 0x32e430d8c810516 0x10cc4cd82491cd2) (w 0x213a317c22b0012 0xdf41d88e7903ca 0x2d3c3f18b411a7e 0x28042af88850c5e)))))) (q (q (q (q (q (w 0x23841ef8ac518b6 0xda400487ab063e 0x3352363c0fd10ae 0x11fc57886091cc6) (w 0x22140978071013e 0xcb44274793844a 0x8b416b831d0ece 0xa343c98c8105a2)) (q (w 0x4bc11082250686 0x1b1c468831b065e 0x2b1462d8a01110a 0x1eac18f88e107be) (w 0x240c42b83690012 0xd0c208427d84fa 0x9f400f831b065e 0x9242668c8084fb))) (q (q (w 0x8b44f0431b9cd2 0x4bc26b84371902 0x27d44688327065b 0x2403885970d9a) (w 0x146448180fd0a16 0x3dc42b8a01110a 0x27d419688d0865f 0x142c00485970d9a)) (q (w 0x221428c890301fa 0xcb642b80f71402 0x1a4426a4343864e 0x25640e4843708fe) (w 0x25cc11683cd0dc2 0x27d44898c810846 0xcb41a188d1003e 0x3f428b80090b22)))) (q (q (q (w 0x3dc42b8a01110a 0x1a1448b432d865e 0x2934090884f1bd6 0x244c44285d10982) (w 0x142c00f89f508fe 0x280428c890301fa 0x27c19780f710ae 0x7ac5264343865a)) (q (w 0xcb404f8831065e 0x22141a188d1025e 0x240c07b88571402 0x275c7ad432d8a32) (w 0xcbe1968c5b00e2 0xcb462d836d0a8d 0xcb42a34343865e 0xf5c50b432f865e))) (q (q (w 0x2344193832f158a 0xcb462d8343003e 0x8b40978ee6865f 0x10dc54388850a9a) (w 0x134c2678071013a 0x1d621a1c50b0b2e 0x1b243f78a871c86 0x1fbc1a143698022)) (q (w 0x3dc4b986c90f42 0x316c28c890301fa 0x145c1978691065a 0x1c46b9888481ef) (w 0x229c06e8a8706d2 0x215c36487ef1216 0x7c4708acb0646 0x213c6008c72865b))))) (q (q (q (q (w 0x51409d837d110a 0xcb4116837b06e6 0x7c4708acb063e 0x28643b08c5b0506) (w 0x229c2e08884865b 0x2382197c0111216 0x1b243f78acb1572 0x316c42b8ac507ae)) (q (w 0xcb44688327065e 0x3bda196cc5b0506 0x29c08c8c81045a 0xcb442b80091402) (w 0x7b4526432f864e 0x203436e8367002a 0xe0c1bf86d31c32 0x2384442890b114e))) (q (q (w 0x9fc1938c0d0022 0x4640d683d1079e 0x23841ef832f064e 0x47c0f289c0835b) (w 0x9f65e6827c83cb 0x213c0f2c38503c9 0x23840d680ff020a 0xd6413e832f110a)) (q (w 0x30320d6c85701ee 0x3fc082884f023e 0x215c07b835904fa 0x3ada1a1c32f110a) (w 0xe2c48b84eb096a 0x414427834306fa 0x3dc42b80ff0212 0xcb40d6835904fa)))) (q (q (q (w 0x155c2668c7c8213 0x1674245826f06ba 0x31a4275828b051a 0x213c0a8838b122e) (w 0xd6442b80f70012 0x42419681ad065e 0x33cc3b6415186fa 0xdf40a883438822)) (q (w 0x46460681ad065a 0x2aec42541098212 0x9e46648e0e82a3 0x6b64b98b5b0dc2) (w 0x20b4481812f0755 0xc9c1ac822b035a 0x2aec0a8884f10d6 0xcbc442810910be))) (q (q (w 0x157a084c32d01ba 0x7c42b832d0efe 0x135a0a8c10911a2 0x10dc04f82d11126) (w 0x8b422289591062 0xdf43dd8ce1030e 0x24bc73c82d704b6 0x1dfc442890b114e)) (q (w 0x174400f88e107be 0x255c4898a190ec2 0x54431786c90f9a 0x3dc196810911a2) (w 0x7c3bf85f110ae 0x215c196810911a2 0x238414f886681ef 0x23e413e801f0b6a))))))) (q (q (q (q (q (q (w 0x2eea084c88501ee 0x12f44ca41519576 0x238400f88d11caa 0x219c521812103ce) (w 0x240c44288f9109e 0x10fc6138c44835b 0x1cac53e823f09b6 0x22c25e86d50dae)) (q (w 0x16e45dd8a4d030e 0x9f600889730f1e 0xa7e793834318b5 0x1032197c3d7079d) (w 0x17121aec2cf0742 0x10e414a84db1bde 0x242c4538db90a92 0xdee00889730f42))) (q (q (w 0x22fc1cf83351d6d 0xdec2b0840b0ace 0x34d470c8c3f0e96 0x61c1a18c5b046a) (w 0x20c4775829f039a 0x9f40f681eb11c2 0x2abc1b3886b04aa 0x1ea437086dd06fa)) (q (w 0x28644b9880d16ba 0x23e448588a701ba 0xd6407b81ad02aa 0x2214481812f064e) (w 0x2f3c1d6427d8022 0x1ef40138a0f05ae 0x316c0588f271e86 0x221448588a70012)))) (q (q (q (w 0x4400f88e10276 0x27d46f583468163 0x3d0c0338a40853f 0x316c05881651e4e) (w 0x41407f829f0a2e 0x23840f6872303be 0x9f4468801f0276 0x3dc42b80dd035a)) (q (w 0x31ca058c109110a 0x3664082837d13e6 0x3bd447081df01fe 0x215c06e8009003e) (w 0x1d8405885190212 0x3c6c62d41ad9432 0xdf40f38d3104fb 0x78c5ae8d911062))) (q (q (w 0x1b84442884f023e 0x78e468832712e6 0x20c462d83d71bb1 0x77c54c84e116b2) (w 0x3ca4082885f1576 0x6b4468832703c6 0x215c06e89730dc2 0x42444280f711f2)) (q (w 0x2834058c0b10a32 0x2884058410990ae 0x1044223876c835b 0x4645ae8d9106fa) (w 0xc9c084885703a6 0x6b605881ad11a2 0x381c481871711f1 0x42407b88570e16))))) (q (q (q (q (w 0x20c20f1c1ad0162 0x21ac0f181ef1c0e 0x213c0588857035a 0x742058c32d0212) (w 0x4f42ad4109813a 0x1e0088006835b 0x1b5a0f1c0110da9 0x442db41ef8022)) (q (w 0xcb60088428853f 0x28221a1c0110ee9 0x443bc437b8022 0xeae00886ca8743) (w 0x30aa1d6c0110d9d 0x4461f44238022 0x10e600886da8853 0x372a222c0111bc1))) (q (q (w 0x446f744478022 0xc6008803088ff 0x38fa260c0111add 0x440e044cd8022) (w 0x13ae0088e188383 0x1ef22a3c0110b45 0x442b7455f8022 0x165e0088e348adf)) (q (w 0x396a01bc011006d 0x444ee45a38022 0x15de00885768b6b 0x24a2dbc01114f9) (w 0x440d040938022 0x17160088f3a8343 0x3d5a14cc0110531 0x4432f462f8022)))) (q (q (q (w 0x181600886048cbf 0x109226ec01109b9 0x4403b44258022 0x1b1e008896c80ef) (w 0x1702365c0111c25 0x22e439140118022 0x1b3e00f8c928b83 0x3d62057c009015d)) (q (w 0x7c14246d58376 0x1b5e00f8bee850b 0x9421e2c01f0789 0x194c3ec425184c6) (w 0x1b6e1ac88dc84c7 0x2a1a163c009058d 0xf7c62d8f3f038a 0x23845d1822d0492))) (q (q (w 0x1b243f78885003e 0x1c404c8f428ecf 0x10dc63a84d718b6 0x7c24887671b72) (w 0x240c391888501ee 0x3aca3b6c0f70f2e 0x290c20581df0762 0x1d3426b8437189a)) (q (w 0x1d9c57488310132 0x238407d88850eda 0x25ac406879f003e 0x3dc24889030e46) (w 0x2ec3b8815081f7 0x20c404c874d124a 0x12444428e1b15d2 0x1c8c4b5801f11c2)))))) (q (q (q (q (q (w 0x2bf407d803f0232 0x217472a8e0e8177 0x101c1e582be81f7 0x1b843b589ef0392) (w 0x134a0a8c9730e46 0x2944cd8d030cd2 0x379402d41df8492 0x172c3af88890ac2)) (q (w 0x26d44c683eb188a 0x3d24391876b12e6 0x134c57284d90a52 0x112c00f8491124a) (w 0x15ac4c48d4680b7 0x19bc35186a50c76 0x14a426585ff0d0a 0x25c42fe85f711c6))) (q (q (w 0x8b41038f6f11b6 0xb5c17182db05be 0x16c03882bf150e 0x316c141801f06b2) (w 0x1fec3f5872313de 0x8ac24881df1432 0x1dc4285858a80b7 0x205c00e80190a52)) (q (w 0x5fc0f189711712 0x2a1c40c8c57045a 0xbc03880a312f6 0x27bc225882b1036) (w 0x159422242db8e46 0x101c622894f18ae 0x134c4c184d91e92 0xc8c19582db09ae)))) (q (q (q (w 0x28645628f3f0ec2 0x208c40d882b07be 0x179c225801f00b6 0x124411581df18b6) (w 0x77e26c8c4480b7 0xb6e00f84cf0452 0x132c22c847113d9 0xfc2ce859f05b6)) (q (w 0x1b3405180a50ba6 0x1244004853f009e 0x2064171897c85b7 0x174a16fcc5b10ee) (w 0x2aac0e5840b8232 0x1c8c37089ef05be 0x1c405180a512e6 0x16c225801f0012))) (q (q (w 0x11c62b085ca85bf 0xb5c1be8d4301e9 0x167449784050b86 0x31142cf88891dda) (w 0x1c8c3b5801f022e 0x144c4b989b508e2 0x1dc4198801f0cea 0x134c26c85050a26)) (q (w 0x14a45d9844b003e 0xb7c248805b05b6 0x3d6788887680b7 0xb5c116892f1529) (w 0x28ac6a182d5086e 0x13400f849118ea 0x3cfc62d42db808e 0x5f400f867505b6))))) (q (q (q (q (w 0xb6e00f819717aa 0xb7e00f81d517a9 0xb7c04c80a303b9 0x19d407a41dd803e) (w 0x7c6d480fa81eb 0x21ac401883081f7 0xdb407a80fb11c2 0x26405180a518b6)) (q (w 0xb6c0ee805b00e2 0x21c207ac01f0cea 0x7c1b684d309b2 0xa8600f82a081f7) (w 0x193216fc01f0aa1 0x22a2238cab1074a 0x8b433b8f1f02fe 0x9e414482df1a06))) (q (q (w 0x38322a8c437003e 0x15440298ac917fe 0x31d415086cd130a 0xa86115801f0922) (w 0x316c07d8ad711c1 0x77402d84910542 0xb6c07a801f0cea 0x36a44448c4481f7)) (q (w 0x2b9426980bb09b2 0x7c33a81dd0922 0xb6c07a805b18b6 0xa8624886cc8177) (w 0x144c2ce8533068d 0x249426986910a67 0x16c24880bb0542 0x2ee07d82db01ea)))) (q (q (q (w 0x59424885330541 0x9243f08d028a67 0x24d4492853304e6 0x3d407d80bb0566) (w 0x124433a82db03ba 0xd1a05dc05b003e 0xa842a7851300d6 0x1dc401f85030492)) (q (w 0x12440528c75124a 0x142207ac0bb00b6 0x12443b8842b089a 0x3ec01f836e81f7) (w 0x25f411481ca83bb 0x1b844f7836d0232 0x1c404c80a30ba6 0x77415089730e46))) (q (q (w 0x77662d801f0012 0x1eb42678ceb0be9 0x1c454342db889e 0x134c6f38a5686df) (w 0x140c298822d06de 0x1dc4145803f0a36 0x10cc39189ef05b6 0x64c24880090456)) (q (w 0x2ec07a81dd18b6 0x29640da42db80b6 0x8ac5eb8ce306ea 0x58407d8041007e) (w 0x77416d8ae50066 0x2405d819301ea 0x93a02dc05b0922 0x2a3446140bb843e)))))))) (q (q (q (q (q (w 0x31f207dc92f01eb 0x1244572805b009a 0x202c18841dd814a 0x14ec081835706fa) (w 0xfcc2cf82770a72 0x17843b8859d0cea 0x19a464a8f490a26 0x249422585050602)) (q (w 0x2419984d309b2 0x16c0ee8c7d0512 0xb5c052849115ca 0x2f5433a892e85b7) (w 0x2914181835b03aa 0x249414582770e72 0xb5c24884d309b2 0xc060528a190fa6))) (q (q (w 0x3bb413189a310d1 0x1f4c6538c451de2 0x2b8c49942639432 0x15ec646858d0b96) (w 0x1f4c4b989b505ae 0x2b8c23443119432 0x1ac13183111556 0x144c2a78a010d22)) (q (w 0x1f4c180859d007e 0xb6c3918a190ed6 0x134c26c892518ea 0x12440ee805b15ca) (w 0x295a131c2d7014a 0x99c02284d301a2 0x340c68a8b2d049e 0x98c63e828918ea)))) (q (q (q (w 0x16c052849115ca 0x10141788e8284cf 0xf7c391876b125e 0x1c8c3b58469152a) (w 0xfc5008005082a 0x59434884ad0b3a 0x8845968b1b04ce 0x8b41278d1504ca)) (q (w 0x31f414482631a06 0x31d421b892503ba 0x2942488ae509a6 0x9c40ba400580b6) (w 0x77629585310966 0x3ea127ced910b5 0x64c0be8bd50cea 0x350c16b805b032e))) (q (q (w 0x2eec3e98eae81f7 0x1f4412742639432 0x253c3708ef119ce 0x25442ca8973188a) (w 0x15ec2c6806d04c6 0x3ec182830305ee 0x350c16a82d71a2a 0x5f40268193032e)) (q (w 0x134c26c8c7500b6 0x3ee0028491014a 0x3764586802307ed 0x1ce442c42638606) (w 0x294269800914ae 0x99607d80050922 0x99418181fb04c5 0x99e68a8b2c84c7))))) (q (q (q (q (w 0x98c1828d0303f6 0x98e2488c7500b6 0x230a133c2671a05 0x1d242048e9d1b92) (w 0x2a5c44342718ed6 0x15344fc812f064e 0x1b43d187e70a8a 0xdf40bb8af685b7)) (q (w 0x28046f282db04e2 0x44c285803f0a56 0x17dc037822d0ee2 0x99c16b8669094a) (w 0x1b463a84370016 0x134c282822b00b6 0x1436681590056 0x112c1318f49124a))) (q (q (w 0xae052849101f6 0xae01582fb03f5 0x1be14482a900a5 0x1bc0298ac90a01) (w 0x9dc5fb4159814a 0x19d449785de83f7 0x3ce41a681af03b6 0x54c0fd8b1f0d62)) (q (w 0x1a44067869303aa 0x37e430e816d063a 0x56402282c50bee 0x136400482d700de) (w 0x16c00286cd09a6 0x29407d84910456 0x2f52037c02b04c6 0x5660ea84791d32)))) (q (q (q (w 0x44e14581131bcd 0x54c23c811102e9 0x177c73c837d1416 0x7ec0ac81130cea) (w 0x134c26c89250d22 0x91402d802b04c6 0x1b340048d030352 0x1bc1688045000a)) (q (w 0x994052849101f6 0x95c40c40058056 0x1a1449389168057 0x1a1441940459502) (w 0x250c4434045808a 0x1be44288191106 0x22146cb895515c5 0x2d5439240fb83d6))) (q (q (w 0x14c13c80450cf6 0x1ac25889ef0fca 0x14140b28723101a 0x316c572851309fa) (w 0x124449284d3000a 0x2542022c50b00b6 0x1b4285858b03ba 0x2401f80450a36)) (w 0x124449284d7086e 0x4580b6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,10256632915856673923083),(1,43223267375697462215041041),(2,13892968587),(3,1805962143481282566),(5,98967590600843),(6,98967590600851),(7,80274013634576),(8,3689596540212360790047),(13,14564114486),(15,1581239),(17,106114684674205),(18,12214255649),(21,711647909653110800),(24,450387452809699357),(25,127008090284239),(27,2028389528887392835683770656047122),(31,14161666199),(33,9150512881256066572303),(34,63778474648371617904836747),(36,100059920662582),(39,1035945575932190859),(42,1585329197147217937),(43,1085473624813707417),(45,13893034123),(49,72845898136035275971076235),(52,69823436008529866393845783),(54,14362787926),(55,911198831170329059500549857310),(59,117578587648272830700896273),(60,7600927850414807048207),(61,14362001441),(67,75263233198863280224198671),(70,1116979579207753758),(73,193132550029904561722414415878),(87,869281600038428811),(88,16107331696),(91,900823290104414355),(92,15089589791725851959306),(93,126456052424871),(95,1022603762376443580140264611857),(96,176479401771068),(97,72845418403579824480551057),(98,94909826965273894141018139),(99,9187564043225642967215),(101,864778000411090977),(102,1116998270368808993),(111,7121240444704224657556),(116,247614002861602096447494873094),(120,954879131560116373),(121,105565801316529),(122,864791188308721690),(123,131955288072304),(125,111230030553349173773869073),(128,9150666051479267893455),(129,136904768725208),(132,932332544376094865),(133,544758000112440531846423511178),(139,15436537977),(153,8121098300),(154,10256777031044749778955),(155,118477903405421912725274630),(167,132504104542361),(168,2398292928205026484238),(173,83015275634702),(174,131957033328807),(175,127007620407462),(176,1040453024387555530),(177,8892253987565024190600),(178,14228750536),(179,12415590422),(180,1035908187905736759),(192,119311441690777),(206,100615985537177),(208,279804675123404139547209375778),(209,6789158507985220305040),(210,7600923335263932317728),(213,121508719665298),(214,972895731106128019),(224,14351814606019314769930),(225,931039717331005828323848421448),(227,24294293539),(228,1288047087694594062),(229,1288047087694561294),(230,17044175241230),(231,9150666051479267770566),(239,14026506272),(241,1823976541990764550),(242,35737819144217),(244,62126769299473),(247,1841990940500246534),(248,1441187618644795417),(250,9150287701274698194977),(251,6456999972683248836634),(253,977398231155163290),(256,106115221495945),(258,9799024675),(263,11208376458),(264,11476811914),(265,12013682826),(266,15234908298),(267,14905419600110310195234),(268,11342594186),(269,11611029642),(270,12147900554),(273,106106563280918),(275,1121528812595175628),(276,7637816824515427164193),(277,227),(286,727942899128487870845396770822),(287,10847144907794660253702),(288,10847144912192706764806),(293,100067236446375),(294,932341339932188702),(295,6715317466499922706463),(296,132503366385831),(304,1035933472378060842),(308,36574286156377732552261664),(311,136903762043084),(313,127005874454574),(314,15637545097),(317,136903627563161),(318,106115221299246),(322,824246153520488512),(325,14832697501),(326,11544125578),(327,35737886261277),(330,247614305056154502556540813318),(332,710607809089792305753646931994),(334,500915584819723041118006952914951292125218),(335,1012721393541430119660534218762),(336,1035945575932084363),(338,1941675),(341,1121528813870252205),(342,36574286156377732552253472),(344,106394327428013047157358624),(348,1085497266796888209),(350,11142342363015744405542),(355,56826155065912769400471691),(356,100067437764751),(358,792729752825872427),(367,8855261411430918094992),(371,7505377983709173423876106913333298),(383,810745251450986635),(390,1121528812594897041),(393,8892371075658583056529),(396,3221610510),(397,69823804943422887134879882),(400,1116958685869383735),(402,4362534944),(404,123616834470152191827386402),(406,1805998431794724936),(407,172636009545770),(408,105563586428961),(409,12215279762),(411,111230362932533367010877494),(412,136349911752732),(414,819742553893199926),(417,1824012830304206920),(419,136355549855927),(423,6936791009569344266380),(430,94907798111719942306185266),(436,2028401908288043979935647336226834),(437,927828394455941135),(438,1080969473349263407),(439,166035852746790),(440,24830951459),(443,105563317084184),(445,1747451636638908488),(448,123617129618052973334986786),(456,62481180615026832144998639187232489519),(460,11142914389993918423054),(461,1080977172481114166),(462,869298643206905995),(464,1837523629186318408),(467,108207347177517521528283152),(468,136901480013993),(469,1751918947952836614),(470,1769933346462318598),(471,196819494412358),(474,1711418441103540269),(479,1121523315305160857),(480,75264192533143952200892568),(482,1116993323573330058),(483,792375319291987964199147216928),(499,1012669107979486753800077983776),(500,15906488491),(501,9150449799522517778464),(506,716157013214765195),(509,1414194611739836458),(517,1035928531287293975),(523,132505983983792),(524,9150553421901533945976),(525,968374535870193809),(526,103915929821352),(527,69823103931107737904537631),(528,1040449725315604627),(529,1012735900393213761052850970642),(530,1010265461993558868617832169482),(532,1841990941372801030),(535,136905372664009),(537,127008761110697),(538,136903761952921),(540,255045873156951779398740230154),(545,616564265785070719723181228206),(546,222657816272968),(547,411077715827796721407849408258558233034758),(548,100617260679225),(549,132505043869835),(564,96723216235200369814011936),(565,127243279833567804797796360),(567,968361341193633816),(568,9187523502031762809013),(571,1080992017700995275),(573,7626800084242770950576950026502198),(574,8154379716068944035988),(575,224307083714632),(580,1486230763086635018),(582,1085481323408703627),(587,199018181959757),(591,1612345298024603689),(592,106114617548957),(593,199018182058061),(595,1080950781652041758),(596,767611684168065468537604784168),(599,1121528813870227632),(602,136902151102633),(605,6715331001492758970422),(606,3247018813573319278607),(607,12212194965348715659298),(608,30225174857419660128960543),(609,1504246261309063182),(610,1504246261309030414),(611,1504245711217672206),(612,8117513263266808783002),(614,14942074387581001416719),(616,711649015138172961),(622,435578046327214119732859204997215586295814),(624,355810211233259546),(627,12322933991431280402446),(629,1751918948825391110),(631,864776900161126433),(634,58337017233056073467043871),(635,616566986052650306674447999178),(639,100066095489078),(641,116010759012502),(642,132505379938511),(643,117112015798416),(648,1522263958689046546),(650,972895731307700371),(655,864771402468769825),(658,1116992773347090489),(659,4464404825654161514513),(660,1753174),(662,16443408573),(663,810744701695393960),(667,13208413748962376736809),(672,421969577030705656456758333513648002187274),(674,1540279456911474758),(675,1837523629790265373),(676,1540279456911474710),(677,1540279456911376406),(678,1540278906820018198),(681,8892398123648451731622),(687,8782530966035846037480816169443342),(695,1837523629521862681),(699,297135835857889432578000748568),(706,1121523314298642585),(707,995413729243398294),(708,11806461178467179749408),(710,99516406693921),(711,15637799081),(714,869296444452053131),(715,8782530966036104296408594690228238),(716,118761685475478),(721,136123747861482616841628892061897515417606),(723,74960116142554318387806238),(727,106394622638975222121422880),(728,1585333594590093344),(729,3394561215127013769238),(730,247611886540337897858333409311),(731,1837523629521952844),(732,355810211233259542),(733,1085481323207401670),(734,1080950778967490590),(736,30790016876566),(737,1121528812863414441),(738,15054128486197316149280),(739,702641815479918623),(740,193520221159456),(741,193519952724000),(742,6125881981041610913950252172304401),(745,1035928531287326866),(746,111230030553349177867624478),(752,98967590625448),(753,1121523864993980569),(754,1085484072322023622),(760,1080969474289303585),(764,4169432579004432777248),(765,127558852329543),(770,4237642503471852493875556038549682849183113250),(771,113652235457531251960594505),(772,10551929453568162258958),(773,1116980129299652728),(775,13282160193960348811304),(776,13282196222757367775272),(777,891425031574052344718489354278),(780,1085497268072366249),(783,8892118859784725340299),(784,9187564034978970435768),(785,9187564043226314358990),(786,1117024664621465768),(787,7121253956603356496011),(788,1117020816129196200),(789,9150666051479267508390),(790,172627688046639),(791,30225543778783187941187601),(792,132505379938449),(793,226507180703804),(803,450662768329064355466137829407),(804,7932816107058651807777),(805,98967926169768),(807,16108069036),(808,66498779238556251163148428),(810,9187564043223227007144),(812,62128581517344),(813,7121231429258632699934),(815,34155844045692231934672930),(819,111230030553349177867632670),(824,544997684231725112),(825,1085481871217631337),(826,12886179901),(827,1035913680900112412),(839,8486466157489234174016),(840,116562259992721),(842,74961407549812895940755604),(843,16443408564),(845,98967590600871),(848,69823399137573463825432678),(855,136904768422068),(857,1121530463204606041),(859,7932888169051205410871),(864,1067469673812541582),(867,450390202461208607),(868,424),(869,2028461336663004930983957629059078),(870,1035945575932575886),(871,869298643206905910),(872,118207700803608),(873,14315123789751604543522),(874,100615783194655),(875,945856537129066585),(876,15089887040847405711394),(877,69823399047483876339875895),(878,3449143),(879,508950741579587598),(880,3514655),(881,3547451),(882,11585483106684724953138),(884,5030631855191235327246594361122848),(885,7261870236196289693586831184224263),(886,1072111387911702669827462397966),(887,1121528813870301390),(889,136904768495797),(890,8117477220173386825878),(891,1612415116274950179),(892,10671595670),(893,463901001343385614),(894,3318039),(895,8892299034010014261387),(898,3318043),(899,702645112874147868),(900,10884029392041627942946),(901,14429708435),(902,3383583),(903,75264524637600870110478542),(904,114859759901112006355722272),(905,14206428078128464511811598),(906,1121530462063755417),(907,529900602249921688370739273760),(908,3318049),(909,14499591230488700059682),(910,14647165183078376472610),(911,66527433523256),(912,9187564032779745624237),(913,432),(915,3186983),(918,3350823),(919,19647258394225192691040270),(920,544997684231733304),(921,1085495068377948360),(922,4464621008333423632416),(923,9150296677135186919454),(927,465544661170952692415603704812632377860114),(928,203426094538802),(929,132504104575133),(930,127008023109798),(932,3547447),(934,1040448076047851662),(937,3383611),(938,8855301926782650146848),(939,1085494517749522601),(940,26391433527334),(942,1035946125621125267),(943,1121528813870358728),(945,247723820109217814),(946,3088705),(949,3547457),(951,2028471242300489109506482273075206),(952,945869734624338059),(953,3318099),(955,9799024741),(957,86871217618974),(958,1585314902959194137),(960,126453636218982),(961,7584145450),(964,6775032974612055878588697816588305),(966,3481935),(967,3514703),(971,131951194357872),(973,12684845103),(974,4280040989702083723286),(975,3449175),(976,3514711),(978,106114684674220),(979,85771705991196),(982,1121523315976560841),(983,118211593576471),(984,136349240868984),(986,96218408771726),(987,25502318637),(988,3449191),(989,6789226010844420366362),(991,960749673774033640112840310822),(995,1085473624880963741),(996,3416427),(997,990905181410615443),(998,3481963),(999,5030574912670027676660826580869258),(1000,10551929453568162258970),(1003,1040432681274695830),(1005,1040455772025569454),(1006,1657386792527913033),(1009,3416435),(1010,3449203),(1012,396360199998488593),(1014,199018181902347),(1015,3481903),(1016,396364600662482975),(1017,1540347076943732806),(1018,96217066487946),(1019,788217356367282314),(1020,170428060852262),(1022,792354167776081625900378226718),(1023,12986899684491962556433),(1027,11476025370),(1028,199026838945834),(1029,8120926268),(1030,420),(1031,824242854582894622),(1032,827009236169709322316370542671),(1033,8117274542245491449969),(1038,1035943925054292115),(1039,4464508418343074988064),(1044,69521130482871455388450832),(1046,8855477611153751400601),(1053,83572682735640),(1054,7600878292668978028559),(1057,360331405596942367),(1059,13356478624148677320734),(1071,1080950782457413665),(1073,136904768463029),(1080,7583957040),(1081,100617461899411),(1092,105563586011200),(1093,297137347494716228791800496162),(1095,29922832695026112912244742),(1098,34156139261156903793066016),(1100,113259496685646),(1101,932341340804628618),(1104,1035945575999725773),(1108,4026875930),(1112,1085495067438080145),(1114,8855486620552029077654),(1115,4362469408),(1118,1121528813870399686),(1119,1121523315305357481),(1124,10671570967),(1132,94018915770523),(1144,508963937799495697),(1146,9187559539074112348340),(1150,96216798019623),(1151,118207567044679),(1152,106394622747093496196890656),(1154,114363102224523),(1156,8486371567602402451558),(1164,1819518574713471015),(1165,1504246261309063238),(1167,105563317993505),(1170,113813011112078),(1172,118208171581587),(1173,7674777888649368551563),(1174,1117019161626460249),(1175,35738154827808),(1176,19647258394216945615552526),(1180,3449209),(1181,3383599),(1182,5866771764703908732982),(1184,1504264403250921486),(1187,3088695),(1188,96218408640561),(1189,66528238829624),(1190,96768432914478),(1191,5906235424),(1192,963870386419859479),(1193,7084265881867169906721),(1194,1080950781651853342),(1195,3481959),(1196,6912786470),(1197,1085468127255666827),(1198,1085463728873414795),(1200,203417772154930),(1202,118761685704851),(1203,12322934004626561294350),(1205,3547423),(1207,1360143716006101039),(1208,1040455773166624934),(1209,428),(1211,4462655056206179551408873255616652),(1213,166029477404686),(1214,11142617133720371707918),(1215,4464621016580431929376),(1216,124523824041323385426673696),(1217,7637848342013284106256),(1218,968374535870169230),(1219,175926222979120),(1222,1441187618040840209),(1223,810742502202245148),(1225,932356735645442194),(1227,571983612963129057768741535770),(1228,1121528814205984944),(1229,1044962122311065775),(1230,7932816110357723619352),(1232,10671497355),(1234,118208171557017),(1235,118208171548814),(1237,7932964730245274017856),(1238,113811198828698),(1239,6577274922),(1241,6715330995444974534702),(1242,3514721),(1243,2892097),(1245,12322888959833657188366),(1246,927827294809686048),(1249,105562915291200),(1250,594245071879327059109264850984),(1251,1040449725382910154),(1252,19647258394225192422604814),(1253,8892321550908706209897),(1254,8523413693780991590574),(1258,126456722907200),(1260,136902151151773),(1261,136904701386921),(1263,96768768434215),(1267,1035928531555958934),(1268,100065357152310),(1270,132506722214096),(1271,3547439),(1272,128108541362375),(1273,105563720712225),(1274,1040432131183337622),(1275,170427993604118),(1276,1117010367546597430),(1278,3416445),(1279,2434136759790973803798492227059736),(1280,932341340804694166),(1281,846763051541692443),(1282,614054529363309102598229131288),(1283,118208171581593),(1285,96217939001483),(1286,87421510426771),(1287,6789108968389319221384),(1288,7637816838259187646497),(1289,100615381467274),(1290,788217356300238987),(1291,1080967274326007855),(1292,413),(1293,101167351873674),(1294,172627352543258),(1295,132505044328590),(1296,12282224787),(1297,1116980129165295736),(1298,3383631),(1299,4169360520860974448654),(1300,66498668621138906093764750),(1301,1040432130981970062),(1302,869298093518168209),(1303,64685206127272410331078795),(1304,170436718682167),(1305,13208413754460270542886),(1307,1121528813870399654),(1308,172627016982570),(1310,747778050492341194612722188326),(1311,128108541427911),(1313,1080981568514555993),(1315,702645114417717281),(1316,16443138194),(1317,1035914786183626779),(1318,17594266599438),(1320,1540278906014588953),(1321,3481969),(1325,11585375019187311075354),(1326,321),(1329,792727552393306248),(1330,132502963200105),(1331,132503567728809),(1332,208915330203708),(1333,7084382987553988771984),(1334,126458401571015),(1335,87421711663243),(1336,869293696008462448),(1337,1080972771884908625),(1338,113810125070475),(1339,105563586494497),(1340,12617969311018801094687),(1341,963856092365455392),(1343,1693419988129865753),(1344,136350046003230),(1345,927828394320977935),(1346,132506990542897),(1347,166029410222094),(1348,12322888959833724805134),(1349,55617118538808251510825103),(1350,4026982426),(1351,199025228611682),(1352,13577312602188029493265),(1353,10671595662),(1354,1035933472109625382),(1355,203417771982898),(1356,10551893412126692425745),(1357,170428060852246),(1358,1116976274834137143),(1359,1085473625417785500),(1360,136351119769643),(1362,8523413693231168676015),(1364,9150449851754554531870),(1365,105563720646689),(1366,9150512881256066441231),(1368,1121523862846480534),(1369,927828395126538267),(1371,203426093613106),(1373,1080950782457413659),(1375,1585329197416046624),(1376,111228776327857510518947887),(1377,7969930299079226622057),(1378,4026941487),(1379,106114617548942),(1381,4362485802),(1382,134704537428114),(1383,11806461178465904492561),(1384,7600923336362504347663),(1385,833262149673672846),(1386,101167351980185),(1389,208914793332796),(1390,1116979578671136801),(1391,100615985512595),(1392,1035946125889749142),(1397,968370137823649937),(1398,10671562899),(1399,132506721984685),(1401,108207753123015370616922210),(1403,1116998272919207993),(1404,810742502202261534),(1405,11745353867),(1407,4464621020978478514208),(1408,136903694032953),(1410,136903694753961),(1413,12953518129),(1414,12953493680),(1416,136904768684244),(1417,8855121781696299016225),(1420,12953518253),(1422,1585329197147226129),(1424,6715398548333900587023),(1426,8486470661088258408595),(1427,8120893496),(1428,6174736416),(1429,1121528813870129326),(1431,199019188731978),(1432,109412682498185),(1433,1121528813870252208),(1434,132505110650929),(1435,1020135437826175646525613670425),(1436,277330306866150144393750085666),(1438,9187564043776405471408),(1439,1288047087694618646),(1440,13651707639209487368242),(1441,94912114091320857795633199),(1442,1657386792527921231),(1443,61057211016662830317445259),(1444,702645114552533025),(1445,106115221495953),(1447,416),(1448,5905842205),(1449,8121057372),(1451,1121523865060548665),(1452,4026941466),(1454,30790016974870),(1456,208915330375772),(1457,12953452601),(1458,1950088878576943126),(1459,8486475169637500305608),(1460,303),(1461,9150666051479267328138),(1463,8486331036855090659496),(1464,132506722107595),(1465,7084337941660231131169),(1466,13208413754460270682191),(1468,75264192600716640590872729),(1469,75264524642109967430238414),(1470,1121523315976364201),(1471,8560329705974331482318),(1472,1121530463808970968),(1473,199019188535338),(1474,1085497266327126161),(1476,127008761258150),(1477,8486430102296889712670),(1478,1121530461929537689),(1479,11437373169657520209951),(1481,12322934004626561294410),(1482,1085463728873414798),(1484,1121528814205984976),(1485,10671538315),(1486,193519885656144),(1488,544971292731113504),(1489,100616455241874),(1491,62126769430560),(1492,7785553980),(1493,100615985504398),(1494,113810125013137),(1496,1121530462130856089),(1497,1085485721589465289),(1498,7084401001952498221200),(1499,9150404803113427607606),(1500,114363102503054),(1501,17594266632214),(1502,12952510513),(1503,12322888955985366491143),(1504,292759817054060569),(1505,1085463728135282833),(1506,1121523315238314134),(1508,202317723664463),(1512,297137346941367964621597106216),(1514,105563720744993),(1515,1044962122311327951),(1516,136901546647641),(1517,292766964819165209),(1520,7584153680),(1521,202317723664464),(1523,136903694131257),(1524,1085497266461483153),(1525,113810125045905),(1526,9187564043226314096814),(1528,1080980472493310064),(1529,35737886392352),(1532,1085463729074913426),(1533,6457112614357624340626),(1534,869290946491195534),(1537,66498853124626031253307535),(1538,8597155617034575487126),(1539,900817243528618121),(1540,118761685434439),(1542,3758546966),(1543,828762947421692051),(1544,208914457788445),(1545,1085494518957662409),(1547,4362526767),(1549,15503507527),(1550,1121523315976626377),(1551,1085495067505336465),(1552,55314223010125684112891932),(1554,972895730301067417),(1555,1504253408134668358),(1556,1855589156932780112),(1558,13652112894997371207764),(1561,132504104665233),(1562,4464526432741584273439),(1563,927847086958428193),(1564,132506654998729),(1565,10671595535),(1566,1035933478015516705),(1569,8486322008206566809616),(1570,6174670880),(1571,1441218405574549536),(1572,203417436438547),(1573,1711418439962665013),(1574,1540278906014392339),(1575,117269494144196338226946082),(1577,1441187618443493401),(1578,11208482958),(1579,122105197422654854925770786),(1581,1425454),(1582,136905372475561),(1584,6715330993793694048310),(1585,136902151110809),(1590,1121523865061171353),(1591,87421443268750),(1593,175926222979104),(1595,175926222913568),(1596,2271877479334687806636249575604240),(1597,12322785372643577421855),(1598,1035927981598785678),(1599,6774938895399978805198602399047727),(1600,96218408665226),(1601,1085463728604979342),(1602,927828394523099279),(1603,936862535235526815),(1604,106114214731921),(1605,864777999672754209),(1606,106115020071065),(1607,106114483200145),(1608,1085481322602963049),(1611,1116998271308333089),(1612,1040455773099507878),(1616,100616455315603),(1617,15503769766),(1618,11806844054255702507552),(1619,86871888756769),(1620,105563787845696),(1621,12416573609),(1622,127008760971335),(1624,131955220938833),(1625,118209782210715),(1626,1116978479696125980),(1627,9187347845150869159969),(1628,74962256293718160435437736),(1629,1040449725315334291),(1630,8486335539904828006570),(1631,788217355763310608),(1632,968374535870103690),(1633,208915330203713),(1634,1117005966950203473),(1635,126456051818550),(1637,6457072074813548388382),(1638,7248601130),(1639,8892366589104003539120),(1641,12322888959833657434129),(1642,96768768704678),(1643,131951999426590),(1644,7969898747490334834833),(1647,172627352502319),(1650,199018853187631),(1652,35737819283481),(1654,9150454352606544199696),(1655,136353804386393),(1656,1035933479626244160),(1657,106114617516185),(1659,11208482971),(1660,963883580156223566),(1661,9187564043223428407462),(1662,108207347222574408523055151),(1663,75264635318065312367788238),(1664,1080977170870444062),(1665,96768768655499),(1666,101167352152230),(1667,960678044181140015910979174434),(1668,7121294485151041167390),(1669,9187347845151808798750),(1671,136905372336297),(1672,196819561537574),(1676,1080977172481056822),(1678,7600878300365559554063),(1679,58034896413577013934284833),(1681,130303940485286),(1682,7121289985399704453153),(1683,127007955992742),(1684,684627416970436625),(1685,8486331036855224877224),(1686,13356523686532559257642),(1689,869291496851218598),(1691,6912819242),(1692,100615985537171),(1694,103916198355110),(1697,96768768565387),(1698,1121514518809354390),(1700,8486322025807343861928),(1701,96217939026059),(1702,100615985512601),(1703,544986136473649178),(1704,196823789404263),(1705,1121530463808970936),(1706,6752296548333794738314),(1708,9150666030035837517881),(1709,101709188136992),(1711,7121271967152904314910),(1712,7932924208294927843466),(1716,9187564043226314039467),(1717,7584104490),(1718,1116991675178483832),(1720,1121515066753458342),(1721,824246153319178382),(1723,7600851288121161269392),(1724,1085481871218172070),(1725,74961333740315296645193758),(1727,124806650757288),(1729,16443400372),(1730,869298094524981417),(1732,508957340729835552),(1734,3288653839),(1735,62266764043590907841478678),(1739,8855148803289835233310),(1740,968375087236792467),(1741,1040432681274695818),(1743,1612355194636263462),(1744,355801964828868625),(1745,106394622638973023098208288),(1746,8523364137141049614495),(1747,106394622792125097779626016),(1748,508942496047685664),(1750,927840490828922958),(1751,8486430115490425069607),(1753,62128313196576),(1754,10551893420373096783894),(1755,477899263172476097389095157793),(1756,48384350666774),(1757,85772108693537),(1758,792729753228525706),(1759,11585420055184255893551),(1760,199025228652586),(1761,8597218666330316988586),(1762,1666385741552508947),(1763,1085495067438088337),(1766,96722588789153246367678496),(1767,891425033308082321392344514600),(1768,3691372570),(1769,1121502421832638609),(1771,9187559539076192723097),(1772,106115489980561),(1773,1085463728873529489),(1774,1585329197415661585),(1775,1035914783498846238),(1777,1040449725382910157),(1779,8117274542246028517515),(1780,1504311682318065678),(1781,1121496924475826326),(1782,103916131229862),(1784,1040432681274703918),(1785,13872496542762075299913),(1786,411078048925822023393198867443441444667426),(1789,940945655496914586780666634288),(1790,1040432123062132782),(1791,1666391792087965746),(1792,87421711753363),(1793,114363102445583),(1794,968375087236817043),(1795,96217939001489),(1796,101167352037523),(1799,1288047087694618638),(1800,87421711687819),(1805,963857191877664907),(1806,11142090152090762821673),(1807,5905817625),(1809,35738154893343),(1810,297137347494716231541116469282),(1811,11437526291494759424041),(1812,15906472125),(1813,1396207697397170198),(1814,1396207703839662130),(1815,100949475293838794884833294),(1816,616566985941785177053134708909),(1817,6288294709540321106910483858055195),(1819,72846340961487382107504816),(1820,792729753094307879),(1821,66526628208720),(1822,1360184397399375886),(1827,12415672352),(1828,8892267487368790024334),(1830,1040432681274704047),(1831,9150404801458388541468),(1832,9187527987483609186358),(1833,75264229273503114548084790),(1838,1121528813870096557),(1839,3355828250),(1840,75264524642109967228846253),(1842,1117019164311478336),(1843,14832836640),(1844,1040455772025577647),(1845,864774697312247872),(1846,1121528812259319953),(1847,9150233644881339097135),(1850,824254950418817166),(1852,35738154893344),(1855,1035933475196633138),(1856,369),(1858,792356585258722879859044245536),(1859,7600923328665922953231),(1860,62129386946608),(1861,995410430440046736),(1862,9150512907648506642489),(1863,206716307021912),(1864,1441218405574565920),(1865,1121528813870317752),(1866,792713258406576209),(1868,959353042628714636),(1869,113260235022414),(1870,11806780985167745253406),(1871,138851822372180542020913183647253517320198),(1873,508942495779250208),(1876,1085497266461343889),(1877,35737282281489),(1878,1585329197147611168),(1880,544999332492271641),(1881,9187437916593593720982),(1882,14026473504),(1884,936862535235395729),(1885,132506721951920),(1886,8117432182527241699476),(1887,8117414164280441520267),(1888,7248511041),(1889,5368971293),(1890,508942496047562769),(1892,1612345848115945519),(1893,1121523864994062489),(1894,463919145969901590),(1895,8120926237),(1896,11585672257869074858031),(1897,72541378708319404323749902),(1898,62126769307665),(1899,927828394321231905),(1903,86871888822305),(1904,8855473096552094556231),(1905,716157013416034358),(1906,7870367244415686452791706793541649),(1908,810742502202146832),(1909,869295894763380881),(1910,136349911810141),(1911,113260167405646),(1912,131951865233501),(1916,136902151053457),(1917,3691331610),(1919,86871620321313),(1920,1585333595462623264),(1921,7583948848),(1922,10847144912193310744582),(1923,62127708831773),(1924,1035914785915191329),(1925,13577884615421100621854),(1926,684626314170916880),(1927,13577884589029197217822),(1930,106115221528721),(1933,106115221545105),(1934,115462278168669),(1936,932353984047022112),(1938,7932928700348475007112),(1939,8855364983772758269967),(1940,64987511238522682488291475),(1941,864774699459747904),(1942,12618036865563303231567),(1943,7121258450856128413729),(1945,932350687727312960),(1946,18777475348516194578546800924689514502),(1947,1080977173152145472),(1950,9150296712868308394014),(1951,4026916890),(1952,991261),(1954,66526292607008),(1955,1932087675817869326),(1957,7084265882966949969984),(1959,48383813427217),(1960,13356478642840710758464),(1961,100615112966208),(1962,111230030706471563319312431),(1967,175934276116512),(1968,1932092624492707862),(1970,716158112457957404),(1971,8523229028602338467990),(1972,8523224525002308313241),(1973,100617059360889),(1974,72845455409661261185933454),(1975,75264524642109966758838415),(1976,2398328961400091959318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2394478 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc42cf8ca71889 0x134c26c80450b3a 0x1160ea8491124a 0x30a442f40539342) (w 0x136450c8c4517aa 0x16743b8859f09a6 0x14c022844b0922 0x30a2089c59100d7)) (q (w 0x379c4428bd50b7e 0x1b42a68545025e 0x136434885310a26 0x44c26b84d3086e) (w 0x944b98a190f42 0x114225805b0922 0x44e035850b00a6 0x3bb45bc85ff17c5))) (q (q (w 0x8ac6228f451de2 0x25446f38a190fa6 0x1e8403682a10a9a 0x25cc0fd85310a26) (w 0x134c21b84d90d22 0x112c02d849109ae 0x142c0298005008a 0x1ac089859100d6)) (q (w 0x146a022c491124a 0x14e22c842d0012 0x6ac4f68a170631 0x3bfc02981730b3a) (w 0x116451f8a6d08e6 0x1462d84910996 0x240a9809900e2 0x14e02280a300b6)))) (q (q (q (w 0xa2c24084d91c75 0xfbc31281b50b3e 0xef42ca83b915ba 0x16c036815302f2) (w 0x3a642f280090452 0x28c04c8eff194e 0x14c24880450082 0x6bc0b5841080d7)) (q (w 0x1dc2014c029073a 0x24aa089c0090a36 0x44c014806b08ea 0x8a477f8ca71d32) (w 0x10404c80050012 0x14e02980450146 0x5e41dc824b02bd 0x113c267802908ea))) (q (q (w 0x3bfc6538e990226 0x240a980530452 0x264002805b0922 0xa602280a30082) (w 0x6d420a83ef0b29 0xae07d802a80a7 0xb5c029828b0dfe 0x28644f787d312f6)) (q (w 0x3bfc6538e990e46 0x1462d80090452 0x28c020809900e2 0x16c0128029008a) (w 0x1e1c24486368053 0x81c15a801903de 0x29340e480e1150e 0x1f244b986e1108e))))) (q (q (q (q (w 0x1c8c4f7897b169e 0x365c2e68c4280d7 0x3ee051809906de 0x59431d849500d5) (w 0x3ec2828bb30cde 0x1c8c4f7897b05ae 0x12e4289822b139a 0x1462d805b005e)) (q (w 0xa402280a300e2 0x18ec423406b8922 0x132c08c866f0396 0x3ec20b85570ab6) (w 0x27bc3e4897b05ae 0x25cc3918b4f0dc2 0x1244035859d02c2 0x1c40028c5b00b6))) (q (q (w 0x1ae01480450146 0x3b420a9c4cb199d 0x1dc42cf810316a6 0x16ec37180a30b3a) (w 0x199431d85e503f6 0x124416b8153099e 0x27bc038897b01f6 0x316c022806b0e46)) (q (w 0x3b42081c05b000a 0x14c435681b71e8a 0x38a40818acd0b22 0x28c02080090cca) (w 0x7ec24686e30052 0x54c26784d90bca 0x27bc4bd82d701f6 0x1c402d806d0e46)))) (q (q (q (w 0x114035800518b6 0x299c54f41038922 0x18841de8a7a82b3 0x14c40d881590c52) (w 0x167c2e4415f8b22 0xb8c67e815f0b3a 0x40c33685ff074e 0x133c24681fb09b2)) (q (w 0x3ec0a985e50b76 0x27bc3dc897b05ae 0x25cc391880d136a 0x1c40028c5b0922) (w 0xa402280410132 0x191a07dc05b00d6 0x25cc4be86e10c12 0x2c1ce86508207))) (q (q (w 0x2ed40db41538616 0x1dc4089853102a6 0x10404c80050516 0x40a089c06b008a) (w 0x19bc16b811316d2 0x28c04c80710c32 0x113c035806d0052 0x1407d87db0996)) (q (w 0x40e022822b00b6 0x208446884f10005 0x17dc2ff84a70c12 0x1b844f7836f045a) (w 0x1c462d89730e46 0x2d4a001c0a30132 0x234c14f8637084a 0x182444688cb0506)))))) (q (q (q (q (q (w 0x1f244b989b50dc2 0x159c3514099969e 0x1fac04c8a81110e 0x40c2ff863b1432) (w 0xc1288bed0bee 0x316c017822b01f6 0x1140518071000a 0x16c035806d0052)) (q (w 0xa676188528007 0x1b840e48dd11641 0x296a022cc5b12e6 0x1c8c371819302fa) (w 0x1462d805b0006 0x1462d817d1ba2 0xf9445440038006 0x1662d828310b6))) (q (q (w 0x1ad470485ff1aa1 0x1ae08c81ca80b7 0x137c1a082971671 0x252c38f8e2317e6) (w 0x131204cc1ed1e8a 0xd546c140fb91fe 0x3fe18f80fe8207 0x44e39888ff1465)) (q (w 0x54e1718081057d 0x1b220afc24919f5 0x16da0b0cd1112ae 0x4a42a18423184e) (w 0x97c1ec829c82db 0x3a245f9892f0fa6 0xd0c3e141a99432 0x198412f863f0c22)))) (q (q (q (w 0x19e47b041ab8cc6 0x48c7588b5d12e6 0x12743b741238716 0x19e41b141db88ba) (w 0x29320eec3870d4e 0xf5c54641fb897a 0x91624387ec8453 0x92e1e7803b07a1)) (q (w 0x2132128c34f05fd 0x3a12bc82f03fa 0xeac369425f9a52 0x26c053882684c7) (w 0x32340a78db684cb 0x2212133ceff0e86 0x3ba2138c83103d6 0x9de64684a119e6))) (q (q (w 0xa761f783ed1dd1 0x2f5406b80591915 0x2aac3188aab1a3e 0x1c411682c281af) (w 0x39a462d84d70bfa 0xaa608c83668543 0x2ee14680bb1901 0xb1621f8f4712e5)) (q (w 0x389216dc32711a1 0x3ab419d830188ce 0x1d843d484070812 0xc462f4867c8617) (w 0xc66257826f1701 0x1f5a18ec6151679 0x8b41b043419ece 0x9e420782cf06fa))))) (q (q (q (q (w 0x1d6c50e83d507ae 0x31121a1c3270e8e 0x1e3c26d84c30932 0x46c0f1434d92e6) (w 0x4de1d6813686af 0x2aaa1adc55f0e45 0x35a17cc2f905ee 0x79c44340d7860e)) (q (w 0xe2c593436190a2 0x23400f802506c7 0x3d921b0c1e706c2 0x15d4758439d8e16) (w 0xf4641983a78d0a 0x941e883a70831 0xd861b081fd003e 0xd8465a836310d9))) (q (q (w 0xd8600f802503e6 0x342a1b1c38b1819 0x3c221c5ceff191e 0xe9e11682370e8a) (w 0xc9c3fc815706cd 0x55e1d387230e92 0x9f21d3cef91abd 0x3bfc76f838b02ae)) (q (w 0xd840f3801f004a 0xe2e0be822282af 0x2eb40ea83d18232 0x29d400743d5813a) (w 0x55c1ea8dbb1252 0x55e0fe801f004a 0xb5c53884e30dbd 0x10521f9cc5b13b2)))) (q (q (q (w 0x46403883f302ce 0x59e0e981d51c0e 0x27646478dad031e 0x3be40ab801f004a) (w 0x7cc1ce415786c2 0x29bc324415782ae 0x310c5b241f383ae 0xa744ed8723064e)) (q (w 0x74c12f8119058e 0x7cc65f8c5b031e 0x55c6dd89d91252 0xd840fe801f004a) (w 0x323c68583a682af 0x55c77f8edf03e7 0x10320abc1e706c2 0x1b420f3c30f0776))) (q (q (w 0x2bc10c415782ae 0x97e644815683fb 0xdf41de8b271ad9 0xfb41f785bf082a) (w 0xa7612f81570826 0x6f43a48b631535 0x35b45348d4f100a 0xfbc684832718c6)) (q (w 0x940ab83d707da 0x104c14e825f003e 0x6bc07c8694853b 0x3c940ba80c90b02) (w 0x1a52064c10d027a 0x2bc0ba85810666 0xecc08680c9043a 0x1b1c01240c9803e))))))) (q (q (q (q (q (q (w 0x2c1028777003e 0x32457c82c7801a 0x316c184825f02ae 0x3422064c29d0606) (w 0x316c06483ed058e 0x97c14e83030612 0x2be400685c68193 0x104c20883090b2a)) (q (w 0x78457c429d945a 0x32414e42c7931e 0x1ebc54d429d82ae 0x4641b2430f964e) (w 0x221a089c2370226 0x55c1de83339e82 0x3c541b0c0c910a6 0xe745a58af8873b))) (q (q (w 0x97c163436186c2 0x38ac167425f8192 0x1c8c62d81bd0e92 0x2194193801116b2) (w 0x7c01281e110aa 0xa8c184836107ae 0x97e14e825f0192 0x55c12f83b31865)) (q (w 0xd4c38a8338853b 0x217c0ab825f0766 0x104406481e1053a 0x7860ab825f0766) (w 0x1c543418a190c65 0xecc1f285a90666 0x97c0f0885302ae 0x55c79780c98192)))) (q (q (q (w 0x4f405784d083c3 0x97e0648ca702ae 0xfbc1dc84f51a11 0x9b4206429d994e) (w 0x1342136c3b902e2 0xb1e65381930322 0xa740d1820102e1 0x806064815704be)) (q (w 0x329c10082c70365 0x37c2ca42018192 0x156428c841309a2 0x11f40b9829d08e6) (w 0x16b42bf825f058e 0x32465381570516 0x99c65340df8402 0x80600584d082e7))) (q (q (w 0x5920b9c0c902e5 0x7f4602426788a2 0x7f62c08c6d077a 0x86a0bcc27502f1) (w 0x7f41008179015e 0x7842c083bd18da 0x329c0ab80df020a 0x2c6410041798192)) (q (w 0x329c0f080df020a 0xaa0fec1570192 0x85a163ca190fa6 0xb1c62d4309888a) (w 0x5cc00f802519e6 0x7f60fe81570192 0x20bc037c1eb00dd 0x131474d81b483d7))))) (q (q (q (q (w 0xb1e6588a830b5a 0xb1c019806f1305 0x1e3c3a487b90226 0x25cc391880d0fa6) (w 0x329c29f81651432 0x1be21b827115ba 0x1ee43e9839103d5 0x13143c58a251272)) (q (w 0x11446588a831dae 0x17c037845b089a 0x942ae843709a2 0x5e456e810f003e) (w 0x5bc14e837d04be 0x128462d817304e2 0x4140fe83b90402 0x329c0f0815701be))) (q (q (w 0x69c0d1405f8192 0x15fc603406f8822 0x10441a8817502e2 0x17c0a089a7161a) (w 0x3260ab83b30442 0x380407683f704d9 0x11c0a0821f0432 0x2a2a06fc9a5134e)) (q (w 0x37c1fb806f034e 0x104420a82a7134e 0x17a037c9a50282 0x16a46a740df8e16) (w 0x5f43d3832707ca 0x1bc1de87b10df2 0x37c00f80250192 0x5044d289a7008e)))) (q (q (q (w 0x316a02fc15700be 0x9ac325406f9902 0x204a064c2d305aa 0x2aac5ea80590326) (w 0x14640c8859c81bf 0x5ac74a8be081db 0x160458887150bfe 0xae42f880df192e)) (q (w 0x14b407983f1055e 0x379c74c81b5021a 0x3b464580590326 0x17c5558bd513e6) (w 0x1c416b897a81bf 0x35c06980db18b6 0x2f5464580590c62 0x17c55589f3004e))) (q (q (w 0x198c21b8ac281af 0x36c03882d7098a 0xad415440db81a6 0x224446d84c10aba) (w 0x30dc78182e510ee 0x3ce391874900be 0x298c1e783d704a1 0x3cc62d8b4704f2)) (q (w 0x17c427180db08da 0x1e3c4f786e301ae 0x28644b987230fa6 0x2f546458059064e) (w 0x30dc55589f3004e 0x16442c340d780be 0x16ac06b80250286 0x27cc14585ad0302)))))) (q (q (q (q (q (w 0x322c0c980df0006 0x336206bc05f17aa 0x4f4082828b0302 0x37c2d680d701b7) (w 0x17c5558bd513e6 0xb5c43885f081af 0x34c06884d90c62 0x123c74c8165004e)) (q (w 0x2f544f980590096 0x36a013c05f1556 0xd1475e40d18b5a 0x146479480d10366) (w 0x27cc0138c8b020a 0x32c02f8aab17aa 0x9e02f8bd501ae 0x270c0ff846f0df1))) (q (q (w 0x32e013870b00be 0x32c50389a1123d 0x13ba065c02700be 0xcc40a081d1012a) (w 0x1c2c02f80cb14ee 0x65c4a940cb804e 0x17c013870b0196 0x17e33a8a8c804f)) (q (w 0xca065c69109a5 0x5f411440d18ac2 0x35e1ef880a81a7 0x238a06dcddb18b5) (w 0x1e5a06fc85d1d9e 0xff460640f38162 0x43c6f34113951a 0x4f604f8c5a821f)))) (q (q (q (w 0x2e8a0abc6d90741 0x30941d886b502ba 0xc1c62d415d8286 0x106c1ea89e882d7) (w 0x27a41b187b082df 0x5c41c5816682e3 0x106c4f4846f0232 0x3844494816f1132)) (q (w 0xe142e041678df2 0x1e0408c846f046e 0x2744e68c5b03ae 0x5be10a89e91136) (w 0x30ec3c082830df5 0x117c26241719252 0xb942718db30352 0x5ce4b9878f0e6a))) (q (q (w 0x86c32a8e910f61 0x5cc3cb821d0432 0x2a4c0388a190ec2 0x9c62d81710bce) (w 0x5bc44c820513d2 0x24a470881671356 0xb5c71c416f8836 0x33a408c874906ca)) (q (w 0x26740eb8723070a 0x26ac0b78aeb0136 0x38444f4821102ce 0x36ca0b3c41b1252) (w 0x235c79b80fb81f6 0x5be4b9878f004e 0x45406a8047036d 0xd6a004c009005a))))) (q (q (q (q (w 0xe24352411585ca 0xf8c1da832c82e3 0x5ce1cf89ff0e9e 0x5ce0b9833b1895) (w 0x143434585630f39 0x68e6e98c5a82f3 0x16dc2a5845d0b95 0x36120d3c5a508fe)) (q (w 0x51c2ad41a98772 0x22c21441d18a32 0x1c447e836683c3 0x7ae3918a4d0e92) (w 0xc146b48f6f05a1 0x846181802283fb 0x256210ccd2318b5 0x26ba10fc015002e))) (q (q (w 0x387201dc03b007a 0x150c211422184b6 0xbec62d4229824e 0x97e1ef8bda84a3) (w 0x37d2136c3df103d 0xf6c203427187b6 0xa9e4db8dcc853b 0x1522154c39704d9)) (q (w 0x24e436e879f03ba 0xb1e01d81c883bb 0x253c479889703b5 0xd400b81fb1652) (w 0x1e842a48bbb149a 0x1e842a5801792e6 0x8b41b241db92e6 0x76c5c58db885f7)))) (q (q (q (w 0x72401e82c483b7 0x137c7968295010a 0x25ac3cf878d184e 0x1b24594894f025a) (w 0x10fc7668723101a 0xcce16b8bf2865b 0x8fc19cc1e30e55 0x2140c381cc868b)) (q (w 0xe2411f8729075a 0x1d241938a9b06ce 0xf6c77241cd8e46 0x4b40f183ab042e) (w 0x1dac4b58acf0396 0x172c0c281870f66 0x20f441084e50fd2 0xd4e463888d1196))) (q (q (w 0x1fe21adc4331971 0xd862ff86a9128e 0x27da1b1c6151161 0x2bfc4424365825e) (w 0xe2e43b88871552 0x4bc446832d118d 0x244a1c8c12f1196 0x76a1cec8f71b66)) (q (w 0x17641bd41db8722 0x174404585eb0756 0x309c62684871512 0x2afc21f8b9309c6) (w 0x13b44a743918dee 0x33345328160874f 0xe821d9c279045a 0x81c16143b58c06)))))))) (q (q (q (q (q (q (q (w 0x27e41cd42c38412 0x806006820087ab 0x3da2064c0c90fad 0x3c1c46843ed8762) (w 0x234a1f8c8c710b6 0x14a446189f906a6 0x159c00b87f086a7 0xd4c0978609155a)) (q (w 0x5e29489730dc2 0x32921a9c3df0b4d 0xfce391876b1e06 0x311c4698aad0c11) (w 0x1dac4b986e1002e 0x5e1a985290e46 0x235c41184e507d5 0x23ea00bc529002e))) (q (q (w 0x12a21a9cabf1e02 0x8a42db43f78e12 0x103e6238c4e880f 0x32220bce8f121d) (w 0x7c2064c2490682 0x320c55641f1872e 0x1c4064434180e2 0x1b845dd81c90232)) (q (w 0x15b41d0439792e6 0xf6415682408833 0x313c394860f0d0e 0xeac1d687c50742) (w 0xab616e801903de 0x52449889490f61 0x9244cb83410232 0x234c1ef8a1c8293)))) (q (q (q (w 0x32145d1441b91c6 0x10961248d268847 0x231a068c0d10a51 0x10ae46b88fb1d22) (w 0xdba225c20f12e1 0x17f426a844d845a 0x31dc3b286a288b7 0x19bc33582d70bfe)) (q (w 0x2cd4351445d8d0a 0x20043b5893918ee 0x117431d86c3100a 0xd8222ec68507be) (w 0x25c45eb8561045a 0x6ec61b43618066 0xc1c72480c288bf 0x316a061c4fb013e))) (q (q (w 0x2602236c4e1072e 0x14a2237c2f109e2 0x11ce2b085670066 0xc2e271830b0cc5) (w 0x2bfa23ac6d90b6d 0x37b41a7447993f2 0xbfc02680591c36 0xb4c6408a2b0192)) (q (w 0x322026c09f0492 0x172217fc2490846 0x17121a7c4db0b4a 0xd3c1c686d90ade) (w 0x90462b89c88847 0x171223ec393071a 0x26d41a784818d96 0x1ca423e8c730ed2))))) (q (q (q (q (w 0x47405c83ad03c6 0x108c502447d87be 0x3d7c72644878646 0x103c45b448d860e) (w 0x224479889709d6 0x70403b440f811e 0x1e3c2b087888383 0x1c8c4b9894f12d6)) (q (w 0x13940dd80170923 0xc2e3e9830a802f 0x2eec07186871891 0x1b6427583ab0742) (w 0x20c1ed87e30da6 0xe5427484ed0112 0x4546d48b4f071e 0x1812250cea312fe))) (q (q (w 0xe1c34f88cb111a 0x129e1ad8c5a894b 0xf6c1ec82ef07ed 0x2642758d06895b) (w 0x1fac4f784170586 0x1c8c09682dd05b2 0x7ec27081511432 0x16da04cc567011e)) (q (w 0x22c3d48429069e 0x29340fd8a191776 0x159c6d980988963 0x1d8414e830a8133) (w 0x77609781dc853b 0x3b42185c59f1985 0xdf47268c5b1016 0x24bc73c86e305ae)))) (q (q (q (w 0x167c33a81bb0e46 0x5fc405841a8967 0x1c8c73c86e31c9e 0x12ce259859f0cea) (w 0x3c0447d808f150d 0x286439187a913de 0x14a44cd822d18b6 0x8ac60986171712)) (q (w 0x234c09784b0897b 0x10ac780890f1156 0x14a450c87610f52 0x12f61158c13097a) (w 0x11446d3857f1849 0x3c041a9891688a3 0x1ea4228852906a7 0x2afc23444519432))) (q (q (w 0x28643b087a90856 0x12cc14584bd08a2 0x35c64b44518b3e 0x35e0dd859f08a2) (w 0x140a228c019026d 0x46417f44698aaa 0x1dac4b5848d0396 0x167424184c70f22)) (q (w 0x5f421b834108d2 0x6ec0a48e690492 0x1ea42118c728293 0x11f422843418ec2) (w 0x316c04785b9150e 0xf7c0c381850292 0x243c45588fb08da 0x27bc1ac822b0bce)))))) (q (q (q (q (q (w 0x32020a4c53f0e46 0x2e12028ca2b00a2 0x12c0558493060e 0x11a42ce855300a2) (w 0xe5c7348f6b02fa 0x902055c22b0376 0xce612980190672 0x61c0c2897b0586)) (q (w 0x11b404785b9150e 0x1c8c4f783590bce 0x123600c8a4c88a3 0xcac20784eb06d2) (w 0x311c56588a9189e 0x225c14183df116e 0x28643b0845111e6 0x103c0558c5a881f))) (q (q (w 0x1712055c0d70292 0x71414f80d78b6e 0x11b4258834f030e 0x1ea448788ab11f6) (w 0x5264b986e11432 0x103c62d84551cd1 0x8ac05585290292 0x185c5bf8c388157)) (q (w 0x2ae11580ab1826 0x9fc63c80b3002d 0x2b14565825b06fe 0xc9c2da83df18e6) (w 0x194c48788ab11a6 0x2ac50c87610856 0x5262728490802f 0x232c446839518f1)))) (q (q (q (w 0x3a446398c470f6e 0x109c616440f8d0a 0xab43ca85dd0bae 0x640c38185000e) (w 0x2a1c27082c3069a 0x524207808f0b72 0x1fec3d487610b62 0x27bc40687e51432)) (q (w 0x5c45b853f0e46 0x1d8432985e70856 0x103a00cc0ab1432 0x1d8404c8f4509ca) (w 0x5c45b8a190ff6 0x1d8400c85290856 0x179c32980ab1432 0xa7449d82be802f))) (q (q (w 0x245c550808f05ca 0x6662d88ab11f6 0xb9448582ad150d 0xb0c1a68187030a) (w 0x11b42dc85b102a2 0x1c8c4f785e7011e 0x23e204cca190f52 0x26447988970942)) (q (w 0x179c1ad8c5b0032 0x245a00cc0170456 0x12a204cc8d30642 0x1b4c39384eb09c2) (w 0xf6c1ec812b04a6 0x2e842c48f710ff2 0x242c4688d5905b6 0x28643b088f9114e))))) (q (q (q (q (w 0x2d12055c80d0dba 0x31ca156c5d90bb6 0x2afc6d98523094a 0x1f4c3d487610b62) (w 0x179c0558a190ff6 0x102419384ac85b7 0x3a3446386e91c46 0x1d8416d88f3112e)) (q (w 0x2ac40686dd1432 0x12b42c440ab8bce 0x64055809885b7 0x46459f4017802e) (w 0x5fc2d489970532 0x7b400b401987be 0x25ec19c8a86802f 0x2b442dc8187030a))) (q (q (w 0x6ec1ac827308da 0x27bc46b88910bce 0x3d0442e40ab8e46 0x3c042948c130516) (w 0x15b42e243398b3e 0xd6e1a785b10742 0x1a943fc82590951 0x441ad872d0702)) (q (w 0xe0619386850f6e 0x203436e80ab1186 0x28643d487eb0ff6 0x224446d88e311ae) (w 0x3262207c0170bce 0x2b445438427845a 0x1c8c4f7822b04e6 0x110400881cc8857)))) (q (q (q (w 0x4bc53c87f10a1e 0x1ec4b987a1064e 0x10ac0124441804e 0x9c03d85670882) (w 0x236c47188d7081e 0x179c0dd80171122 0xc8c39f8a04802f 0x393462d8ac505b2)) (q (w 0x31cc16b837d04b6 0x1d843d083df116e 0x10842948a1912e6 0xc1ac87b101ba) (w 0x46465d87b0881f 0xc4b8822d06ce 0x9fc1e7442b91a6 0x541c185a307b6))) (q (q (w 0x1f443048b8f030e 0x1b8c215852906ca 0x1c8c19386e10dba 0x103c4698973101a) (w 0x103e115890f1156 0x1334223872b0481 0x108410742418112 0x24ba210c00312e2)) (q (w 0x1672120c1510482 0xc6c21b817d0fe6 0x1e840018e69072e 0x3a7c1b4431b92e6) (w 0xa0c1ca838f0482 0x9041058aca8483 0x31346dc812d18e6 0x316c22d8283086e))))))) (q (q (q (q (q (q (w 0x105c26c859f0636 0x179c2b38f451e02 0x1ea439189ef0ed6 0x25cc3d08a190fd6) (w 0x1084294840f06b2 0xd82105c22b002e 0x906019801b070e 0x7743428df308f5)) (q (w 0x179c7a28f010ace 0x1fac3d4880d0ca6 0x8ac12085291432 0x90600b840f0416) (w 0x1d3428e81a118ed 0x1fac2b384170ec2 0x316a18dcf451432 0xc6c038809f022a))) (q (q (w 0x11e4237838f1042 0x105c0ee888d11a2 0x28643f5880d0ace 0x404294820b0132) (w 0x26600b822b0482 0x594562851701fd 0x6c422783d700ce 0x27bc185845b0366)) (q (w 0x316c50c87230ff6 0x9c115804d0276 0x322c0c889f3020a 0x2f540018aab09f6) (w 0x2660f6809881ff 0x1a140c889cb0d45 0x10dc2a2850b1112 0x1364594833908b6)))) (q (q (q (w 0x27bc3d487eb0f42 0x28644b98f450ace 0x10844e185290e46 0x6ce001822b04e6) (w 0x253c0c084d91bc5 0xcc1b0856115ee 0x136420f8e028303 0x14a41f585670c12)) (q (w 0x8ac391896b0302 0x26446188e3002e 0x26447180170366 0x6f41eb8f3e8303) (w 0x10dc227854b016e 0x25cc4f787a108b6 0x1ec11582730e46 0x4462d41b3804e))) (q (q (w 0x6cc01283270186 0x159c27d8c8b020a 0x1ec4f98bd51556 0xc0dd8181004e) (w 0x238c46d8891002e 0x61c0e441818132 0x151409682950106 0x13a422d84370a96)) (q (w 0x22441f584d909da 0x1e84471856711b6 0x13220dec27312e6 0x73c14581dd8a2e) (w 0x6440d984f90d22 0x6f44f98bd5020a 0x8ac00181bb1ea6 0x208c391896b13de))))) (q (q (q (q (w 0x1ea4471856700aa 0x328a0d9c8e11432 0x230c20f8365045a 0x1c8c2b387490366) (w 0x238c0c081010a52 0x5e11580170132 0x229a04cc12b0395 0x2eea0c0c207057a)) (q (w 0x7ba0d9ca4d03c2 0x6f60d9812b024a 0x313a0e7c3cd06cd 0x2e9c79341e189d6) (w 0x2e9c079420b8376 0x35641c383208483 0xc2e7a28528857b 0x722166c2cd18b5))) (q (q (w 0xcac21c431b810a 0xe1c39a82da8673 0x228c46783271742 0x28643b08913120e) (w 0x3a216dc80d0dba 0x311428e85710946 0x1364348894f1e8a 0x13ac36943618972)) (q (w 0x1edc243867c872f 0x18d2207c8ab121e 0x2812215c27f0c8a 0x243c20784230d1a) (w 0x4840d3440f9156 0x366450286d90a52 0x19f4362831f0646 0xd641be88ab121e)))) (q (q (q (w 0x13ac08e80768883 0x28143698c79006e 0x1ec406e84410d1a 0x1f94455890f0566) (w 0xde1ac825b101a 0x614191843906d1 0x2a8479f8ac5030e 0x1106455890f18b6)) (q (w 0x103c47d8003006d 0x96c40687e506b2 0xde45b83df1cf2 0x61c36981c118f1) (w 0xdc469841b06fe 0x96c21584410566 0x26d43fd86e30f92 0x22dc73c86e10f42))) (q (q (w 0x28642e88723169e 0x243c455891512e6 0xde00b83df0ca6 0x232c446860702ad) (w 0xe543db8cc7119e 0x16942d08387071e 0x39e43f587fb0f72 0xf7c50c880d186a)) (q (w 0x5c01b81170d0a 0x7063ee847e806f 0x2b6c207c3e70c7a 0x243c4558915122e) (w 0x106e50c87fb0fa6 0x244c4e285d10c0d 0x16942d0829b0266 0x1a146238c350d86)))))) (q (q (q (q (q (w 0x22dc639825b0836 0x1fac3fd87b907be 0xdc50c880d0ec2 0xa6c31a4037802e) (w 0x1cc0e4429b84fe 0x47408d84dd03c6 0x85c3698c7900ee 0x18ec060840480ef)) (q (w 0x96c1c680768183 0xb3616b82cc80ef 0x238c342811719e1 0x1eea01bc017006e) (w 0x1b0a1c6ce7906fa 0x722202c5dd0bb6 0x127432e42998532 0xda20dc3a10c7e))) (q (q (w 0x399401241ed83da 0x1ec47185670fe2 0x7b400b80270d1e 0x27c6404441806e) (w 0xd94116823718b6 0x1ec0dd8aab11be 0x39944618003004e 0x1b740f68017006e)) (q (w 0x29aa01bc441101a 0x2dec5998e93018e 0x7b630a8b7f1cc2 0x11064f782c30abd) (w 0x1022223ce810559 0x22c0e5445185de 0x72e0c384290172 0x262228c38308a1)))) (q (q (q (w 0xe9470240998116 0x61c0c28438874b 0x31cc2ff8b5688ab 0x121e1ef8be11752) (w 0xc641378d830ab5 0xdf418e4319895e 0x1d8463b8c7305ae 0x127601b84919432)) (q (w 0x2aec250c29910d5 0x2afc33a82a6894b 0x17e2153c59f0516 0x1c402844a985ca) (w 0x64c14589310b3a 0x340c08c886b05ae 0x1e5c5d183df0032 0x186c05888a71216))) (q (q (w 0x25ac03540198492 0x13142b087910ab6 0x28a2035c4e3144e 0x1ac0388a2b00a2) (w 0x10dc2348019054e 0x186c11582491cd2 0xa2c2524019806e 0x242c45381bb0b3e)) (q (w 0x2aec77884a080a3 0x1ae48588a70376 0x193c15782250011 0x16742898bf1096e) (w 0x1640c980d50096 0x11a42fe4009805a 0x35608d847c8097 0x1674025822d0e26))))) (q (q (q (q (w 0x9ec427800908ee 0x1ac079802f0326 0x1cbc16b836d00a2 0x229c485828307be) (w 0x8ac5be85e706b2 0x316c04780370c36 0x12a2004c49d0032 0x6462d800909c6)) (q (w 0xd02004c49d0bfe 0xb7416c8db50e1a 0xf7c017872f01aa 0x242c14180f3109e) (w 0x23c2f38359114e 0x10dc2b084428033 0x1e443d98c7b1d5a 0xb9425485d90882))) (q (q (w 0x178c047801909c6 0x24115899b18b6 0x35a004c49d006e 0x12c41a7812d0852) (w 0x373200cc8a71216 0x1d8400c805187be 0x14a42368a190f52 0x682004c49d0012)) (q (w 0x14200cc5a10d1a 0x2447c8a190ec2 0x292c14c4009893a 0x6ec48388a310d2) (w 0xc1c15282b880a3 0x1ae417878112ba 0x164459485610e1d 0x15e45b340d58b3e)))) (q (q (q (w 0xd44078411b8a26 0x1842ce81b50362 0x21a2030c48f0326 0x592028c0510b52) (w 0x1863c0811b00c2 0x142078c57d085d 0x46c030806b00fe 0x17fc0b04051806e)) (q (w 0x1364031800b1562 0x90c2478561129e 0x2e8c509855d045a 0x362005ca4d0232) (w 0x108a030c631060e 0x22dc639842b04b6 0x20ac40d88150ba2 0xdac4ad802d00c2))) (q (q (w 0x5243e4800b00e2 0x28643b087a9169e 0x9ec06a845700a2 0x46c0b2875d0376) (w 0x2e01b800901e2 0x2c62d840b0b71 0x1c42005c0090eba 0x1fec3b08b290ac2)) (q (w 0x241c06b40519432 0x120c11686f480c7 0x18c21f82c512b2 0x5f421480510b3e) (w 0x29340e48119025a 0x1b8450c87a9069a 0x20343dc86f712e6 0x12c40e2838c80c7))))))))) (q (q (q (q (q (q (q (q (w 0x1ee437b890707be 0x16dc196406b901a 0x31340f783af01ab 0x144035843f184e) (w 0x1e3c031808b010a 0x1ee437b89730f42 0xdc0058529101a 0x222c20d400b8012)) (q (w 0x213462985730652 0x148c17782eb02ba 0xe7414e8abf0ac2 0x1a6448388a31226) (w 0x1f4c3d487610eba 0x30244ac40519432 0x2712031cb290ac2 0x19ec21d825d067e))) (q (q (w 0x22dc63985a10856 0x1d842e8895902c2 0x35e40687e51432 0x18c06b84e301f5) (w 0x2b845d1850b045a 0x1d741a68a4d0232 0x1cea031c9730f1e 0xe3412d82f309d6)) (q (w 0xf7c45b8c730856 0x28643b088a70ba2 0x36cc2b0848681af 0x1d840a480d709c6) (w 0xacc031808b1432 0x2c0288b4f0f92 0x1372028c0370012 0xb64485884f023a)))) (q (q (q (w 0xb0c0a882e505ba 0x375c04784e10b72 0x1d844f7805118b6 0x2c01b8a190e46) (w 0x38bc52640518012 0x1ac031c9730f1e 0x242c06a406b9226 0x724031812d0852)) (q (w 0x25cc370834d149a 0xd3c20280d481af 0x22c04281ef07be 0x1ea421f8c4d01ae) (w 0x25cc3d08a190ff6 0x20343dc86f700d6 0x2400580510a52 0x174421580768017))) (q (q (w 0x9ec42288b718e6 0x1d8444b88f30566 0x194c4b986e11432 0x2a1c191845480a3) (w 0x72416c83df158a 0x27bc4b986e102a2 0x1f240288c5b0e46 0xdc47988f7169e)) (q (w 0x22a419181e080d7 0xf7c45b82b71596 0x14462d806b0112 0x1f2444b88f311ee) (w 0xde2028c037169e 0xa7c08c87c51b9e 0x1ee44b986e1149a 0x13ac3df406b901a))))) (q (q (q (q (w 0x61c035821f1b1a 0x17441c6837d093e 0x225c1ef88b718e6 0x20343dc8a190ec2) (w 0x1a6402885290ca6 0xdd2028c8f7006e 0x1a0418f83c91ab6 0x72408c8ae10a16)) (q (w 0x1f944b986e1149a 0x614049406b901a 0x87c1ef81e9071a 0x226401785d100d6) (w 0x23e444b88f70566 0xd5c5dd406b8eba 0xf641ed84dd042e 0x211404480830726))) (q (q (w 0x375c08a8ea31b52 0x23cc01b806b18b6 0x23e450c8761112e 0x13b4235406b80a2) (w 0x842db843d0c06 0x196417785a508fe 0x10a437388b703d2 0x724096812109d6)) (q (w 0x225c47988f7149a 0x23e44b986e1101a 0x61410f80928043 0xf7c0f4838d030e) (w 0x23dc44b82b30042 0x1ac294805111f2 0x452010c0090016 0x23e40108c5b0416)))) (q (q (q (w 0x2c479889700a2 0x3044cc40098012 0x31c1ef837d0d06 0x2e00d8e931702) (w 0xc34729833518f1 0x2c4445b842b093e 0x6c0248821198e 0x194c46788cb111a)) (q (w 0x86159880d0f72 0x96c028c37f18f1 0x22dc63985d10856 0x1d84417882b1036) (w 0xa44028406b9432 0x31cc565840504b6 0x18ec0e383df116e 0xc9c03583070572))) (q (q (w 0x1fec3b086530042 0x1572010c2b31432 0x14600d8b1113e2 0x142035c2831595) (w 0x316c2dc8119182e 0x3c408d81490042 0xdf434187148043 0x794639867d108a)) (q (w 0x23dc46385d1064e 0x1f9450c87610042 0x10142584021901a 0x28643fd812f07be) (w 0x10a418d81ee80a3 0x12c42db8c4d025a 0x232c0ed843f069e 0x6ec37b8051119e)))))) (q (q (q (q (q (w 0x1e843708a190f52 0x1de40687b912e6 0x1c41168daf0599 0x18241b288b71596) (w 0x14a403b88c7064e 0x1b8436e87c90042 0x12744b9880d169e 0xa72010c009006e)) (q (w 0x242a03bc2f1017e 0x20e50c85b5053a 0x3062bb80b90365 0x1f2c0a6810f0925) (w 0x594289855b0b3a 0x2f9c36140c78516 0x1f543b589fd18e6 0x2c442ff8bc90fbe))) (q (q (w 0x31c218863d07be 0x8ac60e824f09fe 0x234468c80771042 0x1a64463888d0036) (w 0xdc00485e70042 0x61413140778376 0x92c1c1837f0522 0xf7c6398acb151a)) (q (w 0x1d84453890b0106 0x26439186e31432 0x20e19389730dc2 0x31e50c8761090d) (w 0x8346b540d789c6 0x158406b40d98412 0x1a6404180d79b66 0xdc01080770bce)))) (q (q (q (w 0x16040d084868107 0x31cc2d0884506fe 0x23e40f28659116e 0x1d8404188f3112e) (w 0xdc01080771432 0x12c41a7840680ef 0x232c446839b1a32 0x1e3c50c87a9118e)) (q (w 0x81c028408392e6 0x14640686dd06ca 0xf7c76280150125 0x23e41b2820b030a) (w 0x1f4401a8051112e 0x1b8436e80830c12 0x1dc2948973101a 0x121a028c0210012))) (q (q (w 0x1d8400d88d11a32 0xa441cb40779432 0x2b2c546838306fe 0x242c2da83df18e6) (w 0x26450c8761114e 0x35c19389730dc2 0xf9c0e0408380ee 0x22dc228840e8127)) (q (w 0x225c47c80d78cb2 0x1dc04188f711e6 0x14450c87d30ec2 0x8600480370042) (w 0x14612a82070689 0x208203bcdd3107d 0x34642728615183e 0x20e00f88c709b2))))) (q (q (q (q (w 0xc0c556882b0701 0x82413c807105a2 0x1fac3d48efb0392 0x25cc3708a190ff6) (w 0x3ee62d880d0dba 0x177426f868b06f5 0xdc433f84c509d6 0x156c2ae850b086e)) (q (w 0x20343f289730f1e 0x215402b8838821f 0x10a423f4115914e 0x2ca420b84df022a) (w 0x43c2b08db3129e 0x3ec0e2817f069a 0x4ac08c85e718b6 0x1fac0a48327023e))) (q (q (w 0x111c36340fb9432 0x25ec117829705ea 0x13ac39d8ac5150e 0x43e04782c309c2) (w 0x1c8c0a489ef01f6 0x14a409583f9064e 0x144c13340fb825e 0x33b20a6c55b0aba)) (q (w 0x8b410382d3039a 0x22c0c28c5b06ce 0x16e436e807100fe 0xc9c4068a4d1776) (w 0x32c203fc0fb0bce 0xdf42b0894f1e36 0x15c285830f0ab6 0xc9c47d86e5152e)))) (q (q (q (w 0x1b8c40687e50dba 0x23cc008408b8e46 0x316c07dc327112e 0x47c29488450116) (w 0x1fc0dd8119025e 0x1ca407d823e8117 0x6141c48015075a 0x2eec5ae8367006a)) (q (w 0x203436e808b149a 0x1fc47d8897064e 0x1d042ad407f8bce 0x22e1de85810e2a) (w 0x3ee10882771029 0x212441c80311069 0x156c08181748063 0xc41de85810e2a))) (q (q (w 0x43c62d403181f6 0x27bc1fc83270062 0x25cc37080990e46 0x4bc08f85290292) (w 0xd9a018c07f0232 0xc9c54d818500a2 0x2eec2dc808500a3 0x179c04c8031149a)) (q (w 0x203436e89730dc2 0x14a404588448063 0xc9c08c812f023e 0x79c0438dac8117) (w 0x3bac1e783d7081a 0x540288a830576 0xd9c01a8ab306fa 0x22c5268bbb1536))))))) (q (q (q (q (q (q (w 0x1f943718031064e 0x6ec40687230dba 0x20fa018c07f0bce 0x216c05c85ad00a6) (w 0xc0c6a18f4106b6 0xbc00f888d1196 0x14c598407f80ba 0x1d5c18a81630b5a)) (q (w 0x5f426c8d1910b6 0x34742708c7b1c1e 0x27a402e807f18b6 0x156c41084370a32) (w 0x6ec0a4814d0aba 0x1ea4469801b118e 0x25cc3c786e11432 0x11ea029c119003e))) (q (q (w 0xf544fc8f010ca6 0x1fac2f380530a52 0x231c50c87a90b62 0x14e018801f11a6) (w 0x1ea402981b306b5 0x232c46388d31432 0x14e00f8031111a 0x1f4c18180bf1041)) (q (w 0x39442f98bc91a06 0x179c00f8b110bfe 0x1f4c19b8b1080bb 0x17462d8c7b144a) (w 0x10c421b851913d2 0x179c0a6855d0ab6 0x176041801f118e 0x150c1148c270741)))) (q (q (q (w 0x253c3c785630aca 0x1742948973188a 0x223446588c70232 0x7c02980830036) (w 0x1b3c6ec407f8062 0x5fc2d485b2810f 0x1f2c25581b68117 0x2bc4f480eb01da)) (q (w 0x216c27f86cf0516 0x6ec1158c1d0116 0x7c00d88bf0106 0x7c029801b00ba) (w 0x316a02ec07f0062 0x16e42b4882100ee 0x17429481fb1b42 0xc4463805300fe))) (q (q (w 0x8542254031803e 0x4bc29480031976 0x3c82029c0310232 0x114c02eca4d00e2) (w 0x1de01880330ac2 0x1fe001832703d5 0xc2041c41f00b9 0xe7a03fc05300fe)) (q (w 0x884266833b0ea2 0x61414188ab158a 0x159c2b483271536 0x1b744f780830a52) (w 0x20343918a4d1776 0x1dc018801f07f2 0x1de03f8c5b00a6 0x179c01985790d41))))) (q (q (q (q (w 0xeac3a5839e8117 0x2b1410382550676 0xc9c54d818506ca 0x15a403f8c5b0112) (w 0x1eb404585290106 0x2eec03880350456 0x203436e8053149a 0x7c1fc80770d32)) (q (w 0xdf40ba40538062 0x41c29e86830d4e 0x122c22781650a2e 0x1c426984d513d2) (w 0x1364001801f0036 0x5d41dc86ce80ef 0x27a42278105016e 0x1fe001801f09aa))) (q (q (w 0x20e4bd8f05150d 0x15c410805511a1 0x1fc0418c5b013e 0x61c42d83ad0e52) (w 0x167c03b81c91c1e 0x27e47a28f0109b2 0x464096812700d2 0x1ea444685e70376)) (q (w 0x25cc3708a190fd6 0xcc294872313de 0x7c46980310036 0x10dc02e405580a6) (w 0x1544fc805d9b72 0xc400d80330a52 0x104202ac01f00a6 0x5fc00240778d9e)))) (q (q (q (w 0x17cc539400590b6 0x146e98c81049e 0x7c00185e71ca2 0x1dc42d8e0f00e2) (w 0x1a41de8c6d1d26 0xc44b986e10376 0x14c00d8055117e 0xef403b4005803e)) (q (w 0x20fc2b4805c80d3 0x1459f885b00d2 0x25cc3708055117e 0x14c00d80330a52) (w 0x3352002c031003e 0x7f45f640318546 0x802029c01f0456 0xbf418182f70b1a))) (q (q (w 0x1761be8055882a 0x4bc0dd832716ba 0x9c03d801f004a 0x17454d4069800a) (w 0xad4197840c80bb 0xd944bd807785ae 0x1b744f786e306fa 0x20343918b5d037e)) (q (w 0x9409783270ec6 0x14013807b003e 0x1fe24c876e800b 0x16002806918b5) (w 0x139c11685ff0bf5 0xd72034c2c11522 0x2d741b3837d045a 0x1c8c371880d0dba)))))) (q (q (q (q (q (w 0x23441418d6a8107 0x241c0084089998e 0x37447198207046e 0xa0c0448099864e) (w 0x1c8c4f7880d0dba 0x2be62d801f000a 0x2b6c05bc50b1e39 0xf341e584830d02)) (q (w 0x233c6638783165e 0x28643fd88d102fa 0x2d3c3e4880d0fca 0x31f205fc01f000a) (w 0x233c057878304f2 0x1c4002801f11a2 0x25cc37080bf0392 0x8c6468908817f))) (q (q (w 0x6ec525884d01d7 0x148428840ed800a 0x174407dc6810cfa 0x47c214879901da) (w 0x20343f2812f0256 0x3b606c8327030a 0x2464320827f1999 0x78c02885d10cfa)) (q (w 0x293454d8367002a 0x1b7415980d901da 0x6140c3880d0fca 0x1bac00340ed864e) (w 0x1a0c29085110f2a 0x10ac340867d0a82 0x244c4538b410ba2 0x1ee436e832701da)))) (q (q (q (w 0x2d3c3e4880d0fca 0x2bc0c28187000a 0x22d476540ed817e 0x18340b84103922a) (w 0x1b4c0d481030d0a 0x14a4483884d07c2 0x3ec2e8891307ae 0xa1c1d580070f2a)) (q (w 0xc9c77d82930412 0x1f9450c87eb151a 0x494095811f101a 0x3b43e88bbb0232) (w 0x2fc4b986e1015e 0x6ec02e40bf800a 0x94013807b025e 0x203436e80af003e))) (q (q (w 0x126c244405d817e 0x2fe2b883a6815f 0x3b611b81cf0df5 0x174452580571099) (w 0x454214879901f6 0x6ec097812b023e 0x5fc19380050ca6 0x277c1b34103830a)) (q (w 0x1b743f2810303d6 0x40e1938305101a 0x201c168410f80ba 0xd0c37081c900e2) (w 0x1741828327021e 0x3d3c0e5856e821f 0x232c463883d069a 0x25cc3708821111a))))) (q (q (q (q (w 0x333405789ae822b 0x1e1c3cc80fb079a 0x20343f281210172 0xb42057c185030e) (w 0x2bc52680710176 0x20fc08a84b90006 0xc140bf885b00ae 0x7c663888d119e)) (q (w 0x150c0744057800a 0x253c28e849b08c2 0x33344d789591a22 0x9e411684d90a0a) (w 0x20f416882d31eda 0x72454c80710026 0x1b843dc80571776 0x331c4108973101a))) (q (q (w 0x7c08788cf1196 0x15e02e8305000a 0x72403888071729 0xc9c08183430dc2) (w 0x32ac04340af860a 0xecc5ca40879866 0x216c70780711906 0x233c4b986e1010e)) (q (w 0xc14002801f015e 0x13ec04f8f6c810f 0x1740438056815f 0x1b74141809880af) (w 0x1439189ef101a 0xf84562408798b6 0x324459040998646 0x7c5438d111a3a)))) (q (q (q (w 0x4da05ccc5b0376 0x16e42e280d50d96 0x61421487870912 0x1ea444688cb030e) (w 0x233c666849b1432 0x2ee002801f0506 0x13840228be9118d 0x27bc05c82390176)) (q (w 0x1c8c4d7863b0f72 0xa0c6638ccd101a 0x1404388cf18b6 0x1602e8057003e) (w 0x4bc02e83050105 0x14012802700f6 0x941938087003e 0x2502002c01f000a))) (q (q (w 0x11604281c9007a 0x4c04883ad0de1 0xc0c5638dbc8027 0x3840094057813e) (w 0xf45c14013806a 0x85c39e81e305ea 0x337c14b8a390e36 0x2a1c129823506be)) (q (w 0xfe4070801312fa 0x1c8c37189ef0972 0x21fc0598b4f0f92 0x316c141800510de) (w 0x2d741be80768027 0xc9c02ec7230dc6 0x1c8c4f7897d150e 0x24203bcc5b000a)))))))) (q (q (q (q (q (w 0x8bc11a871b0de2 0x1d2466f836707c6 0xc9c37182831472 0x21fc3918077006a) (w 0x316c0028beb10de 0x4c25c80b302fa 0x5f45f5800300ae 0x1de2cf8c448027)) (q (w 0x3742041cb2b19ad 0xc02b8c5b0026 0x32ac1a586268027 0x9f404f80571bb2) (w 0xb2c6a4405798b6 0x2c1457983051af2 0x31142b084d912aa 0x20343dc801f1652))) (q (q (w 0x216002888318b6 0x167c35c8a8f0b39 0x1a04540850b010a 0x1f9444185d10cfa) (w 0x145a787c9101a 0x214c32d8836810b 0x221c5408f4114fe 0x8e16b8022810f)) (q (w 0x255466b86670052 0x316c042808700a6 0xc9c50c87eb0fa6 0x17446ff4085800a) (w 0x4d2048c883108e 0x18dc02e86bf1e02 0x1d401e897d150e 0x39c37e87050312)))) (q (q (q (w 0x389c54b8a7f042e 0x25cc4da88871502 0x28643f5874913de 0x2d3c3e4880d0fca) (w 0xa0c159886f10fe 0x337c1f183e50132 0x1439186e3064e 0x14c04185d480bb)) (q (w 0xacc66f809100ba 0x1c8c3718327010a 0x20343f28a190fa6 0x1440c8b4f0f92) (w 0x3c04068405d82fa 0x1d64b989b51652 0x21a009c01300b9 0x104c20882f71a16))) (q (q (w 0x37445468c5b07ae 0x140098a190fd6 0x26b405387f68027 0x74c518841080bb) (w 0x374466f817d07ae 0x1b8c3a48085864e 0x17462d809f8e46 0x74a009c0130006)) (q (w 0xdf408c841101a6 0x2e619387f906ce 0xb5c0ea879b0825 0x27bc543875900e2) (w 0x75205dc2830e46 0x27a45f0819518c2 0x173c04485f70bfe 0xa0c05d8d6b045a))))) (q (q (w 0x2344001805d18b6 0x22600f800510ea 0xe479f8bbd12f5 0x190c3c28489007a) (w 0x333421586390e3a 0x22344658cc70132 0x2d3c3e4872313de 0x233c118801f119e)) (w 0x316c05d82830972 0x1443a800300ba 0x39803e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,10256632915856673923083),(1,1695883),(2,1581087),(3,1805962143481282566),(4,7600923350106466680863),(5,616566985867966671705164136480),(6,98967590600851),(7,80274013634576),(8,3689596540212360790047),(9,113812405936160),(11,136354945564703),(12,289712125036950791642419699746),(13,14564114486),(15,1581239),(16,927847080716927007),(17,106114617417777),(18,12214255649),(19,1761313),(20,711654508400476190),(21,111230030553349174310854689),(24,851277098341720230),(25,127008090284239),(27,16644571167),(28,126457730310198),(29,6576889867),(31,14161666199),(33,9150512881256066572303),(34,100955857984381888701390859),(36,100059920662582),(37,8523413693781260034214),(38,571992983318971371129677258897),(39,1035945575932190859),(40,6287799533524459308782093082902534),(41,1121528813870244033),(42,869295894897606689),(43,113812406673454),(45,108208048306936705356816487),(46,113811198828682),(47,105563585699866),(48,8892285502866005803144),(49,4169356017258796933134),(52,61151262878699353175269125449089949710),(53,4362485807),(54,14362787926),(55,91268995694638),(58,1040445321496985632),(59,14831714336),(60,7600927850414807048207),(61,14362001441),(63,2028471242300452216018334853971974),(65,75264155536063116136521758),(66,11585951500287626108975),(67,113648177498126648313569310),(68,131955288449078),(69,9187518998432672448654),(70,1116979579207753758),(72,916185045344070403551641591838),(73,500914421643817163223842260061577468461088),(76,434223),(79,106113542840367),(85,69823067006094941238853663),(87,8892262988718240293009),(88,16107331696),(91,111061009932371),(92,1396221998027694118),(93,106113542774822),(95,66528037380128),(96,37360973785110853858293901973575008529541769715722),(97,8892262988718173036689),(98,94909826965273894141018139),(99,9187451388354644942880),(100,1040432130981806222),(101,954876934013198478),(102,1116998270368808993),(107,7464719049924912243176682822058016),(108,925731),(109,1085460979356147758),(111,1116998271173886016),(117,8486371564852281024614),(118,93695551297136765048111118),(120,136905372655817),(121,16107257968),(122,864791188308721690),(123,131955288072304),(127,4888632705347197956885256562286625),(128,9150666051479267893455),(132,932332544376094865),(133,544758000112440531846423511178),(137,292764214563651606),(139,15436537977),(141,9187514494833447780552),(145,544983939262373913),(153,8121098300),(158,113809185431598),(164,968317352741691409),(167,132504104542361),(168,2398292928205026484238),(169,11142189240628413808657),(171,247613398103517349159771635746),(172,1085473624880914588),(173,83015275634702),(175,9187564043223428407471),(178,14228750536),(179,118208171581585),(180,1035908187905736759),(181,132503030603822),(182,55497297295264351977437296352259489815),(183,594276206220710150237466394638),(185,517249138168232004924917344083040216039448),(188,47834460471318),(192,11142914320168420458531),(206,100615985537177),(209,1121502420356177966),(210,7600923335263932317728),(211,1010265470147019749198259290134),(213,61146921975063848530649274710114115632),(214,972895731106128019),(222,123615579888876152573648906),(224,123324010913296564483817565),(225,931039717331005828323848421448),(228,1288047087694594062),(232,118761685508243),(238,66498779333146139807662227),(239,14026506272),(241,1823976541990764550),(245,52895596157229839673450518),(246,616566985868164851538708660368),(247,1841990940500246534),(248,1441218405574352921),(249,9187347830307395084318),(250,9150287701274698194977),(251,6456999972683248836634),(258,9799024675),(263,11208376458),(265,12013682826),(266,15234908298),(267,14905419600110310195234),(268,130303940411438),(269,11611029642),(270,12147900554),(271,6912335879),(273,106106563280918),(275,1121528812595175628),(277,227),(286,727942899128487870845396770822),(288,1080939781233696800),(290,199018181943307),(293,172627352502283),(294,932341339932188702),(296,132503030833198),(299,1035911486843437089),(303,35737819152409),(304,1035933472378060842),(305,247603725516224686323537100806),(306,788217355561451536),(308,36574286156377732552261664),(310,544983937785987104),(311,136903762043084),(312,3367551376800496292246586264113355109792301090),(313,127005874454574),(314,15637545097),(317,136903627563161),(318,106115221299246),(322,824246153520488512),(325,14832697501),(326,11544125578),(327,35737886261277),(330,247614305056154502556540813318),(333,199018181697581),(334,8356649896469834601656662165307424),(335,1012721393541430119660534218762),(336,747785607533313108377456795690),(340,544983937785790489),(341,1121528813870252205),(342,202317723639887),(344,106394327428013047157358624),(350,74962256118053577792364599),(355,10551978980519612366859),(356,100067437764751),(365,72544035498873316356661280),(367,8855261411430918094992),(371,7505377983709173423876106913333298),(380,797233352923136033),(381,1396207697464320022),(383,69823066965558152855208080),(384,297137347494792792734781767714),(388,30226576909051202770370594),(389,117655864999968),(392,13651113089833116254247),(393,8892371075658583056529),(396,75264524642103917632946326),(398,1121528813870055600),(400,1116958685869383735),(402,4362534944),(406,255045874485297515932040822815),(408,105563586428961),(409,97311141593120),(412,255045873156969795446852870154),(414,819742553893199926),(419,136355549855927),(422,43435876941838),(423,193519348719648),(425,106394622792125093753053216),(429,15054128497742993547296),(432,60151806345425610737686818250308190214),(433,9187564043225038971025),(434,1396163716931960863),(436,2028401908288043979935647336226834),(438,1080969473349263407),(439,166035852746790),(443,105563317084184),(453,614090802119094960404421672990),(456,32705024531995672066382211095845675929178109902879),(459,247603725516224686324409655302),(460,11142914389993918423054),(461,1080977172481114166),(462,8855473096551423475744),(464,1837523629186318408),(466,1121514516997644435),(468,136901480013993),(469,1751918947952836614),(474,123314603037787426613002316),(479,1121523315305160857),(480,75264192533143952200892568),(482,1116993323573330058),(483,792375319291987964199147216928),(488,106113275191351),(490,9150666042132076609590),(499,1012669107979486753800077983776),(500,15906488491),(501,9150449799522517778464),(502,9187518980838338584729),(504,8855364996969850650656),(505,927847083938283552),(506,716157013214765195),(507,421967084667289578646179748031015021772834),(509,1414194611739836458),(514,25502195772),(524,15053088154683460649032),(526,103915929821352),(528,1040455773166624951),(529,58488060251110836929595731314622070809),(530,1040449175492681903),(531,1040455773099507751),(532,1841990941372801030),(533,24294211629),(535,136905372664009),(537,127008761110697),(538,136903761952921),(540,255045873156951779398740230154),(546,222657816272968),(548,100617260679225),(550,166037464145967),(552,11806425149669825126432),(557,91282422794594435391340591),(558,8892267458776856535072),(559,927847081589350431),(567,15200662114418351669265),(568,9187523502031762809013),(569,127007485534297),(570,247614909666638251466359636002),(572,5030567475053017821370536084029472),(575,224307083714632),(576,4549831154689824248077142873904381947168243718),(579,96723253020558688621436960),(580,1486230763086635018),(582,175657979733983239),(584,1121528813869080608),(587,199018181959757),(591,1612345298024603689),(593,199018182058061),(595,9150666051479267631150),(602,136902151102633),(605,6715331001492758970422),(607,12212194965348715659298),(610,1504246261309030414),(614,14942074387581001416719),(624,355810211233259546),(629,1751918948825391110),(635,616566986052650306674447999178),(641,116010759012502),(642,132505379938511),(643,117112015798416),(648,1522263958689046546),(650,972895731307700371),(655,864771402468769825),(658,1116992773347090489),(659,4464404825654161514513),(660,1753174),(663,810744701695393960),(667,13208413748962376736809),(672,421969577030705656456758333513648002187274),(674,1540279456911474758),(675,1837523629790265373),(677,1540279456911376406),(695,1837523629521862681),(706,1121523314298642585),(708,11806461178467179749408),(711,15637799081),(714,869296444452053131),(715,8782530966036104296408594690228238),(716,118761685475478),(721,136123747861482616841628892061897515417606),(727,106394622638975222121422880),(728,1585333594590093344),(731,1837523629521952844),(734,1080950778967490590),(737,1121528812863414441),(738,15054128486197316149280),(740,193520221159456),(745,1035928531287326866),(752,98967590625448),(760,1080969474289303585),(772,10551929453568162258958),(773,1116980129299652728),(777,891425031574052344718489354278),(783,8892118859784725340299),(785,9187564043226314358990),(789,9150666051479267508390),(790,172627688046639),(791,30225543778783187941187601),(805,98967926169768),(810,9187564043223227007144),(812,62128581517344),(815,34155844045692231934672930),(824,544997684231725112),(825,1085481871217631337),(826,12886179901),(827,1035913680900112412),(839,8486466157489234174016),(840,116562259992721),(843,16443408564),(845,98967590600871),(855,136904768422068),(857,1121530463204606041),(859,7932888169051205410871),(864,1067469673812541582),(867,450390202461208607),(868,424),(870,1035945575932575886),(871,869298643206905910),(873,14315123789751604543522),(874,100615783194655),(875,945856537129066585),(876,15089887040847405711394),(877,69823399047483876339875895),(880,3514655),(881,3547451),(886,1072111387911702669827462397966),(887,1121528813870301390),(889,136904768495797),(891,1612415116274950179),(892,10671595670),(894,3318039),(898,3318043),(899,702645112874147868),(901,14429708435),(904,114859759901112006355722272),(907,529900602249921688370739273760),(908,3318049),(909,14499591230488700059682),(910,14647165183078376472610),(911,66527433523256),(912,9187564032779745624237),(913,432),(918,3350823),(921,1085495068377948360),(923,9150296677135186919454),(929,132504104575133),(932,3547447),(934,1040448076047851662),(937,3383611),(938,8855301926782650146848),(940,26391433527334),(942,1035946125621125267),(943,1121528813870358728),(949,3547457),(951,2028471242300489109506482273075206),(953,3318099),(957,86871217618974),(958,1585314902959194137),(960,126453636218982),(961,7584145450),(966,3481935),(967,3514703),(971,131951194357872),(975,3449175),(976,3514711),(978,106114684674220),(982,1121523315976560841),(984,136349240868984),(986,96218408771726),(987,25502318637),(988,3449191),(995,1085473624880963741),(996,3416427),(998,3481963),(999,5030574912670027676660826580869258),(1000,10551929453568162258970),(1006,1657386792527913033),(1010,3449203),(1015,3481903),(1016,396364600662482975),(1018,96217066487946),(1020,170428060852262),(1022,792354167776081625900378226718),(1023,12986899684491962556433),(1028,199026838945834),(1030,420),(1031,824242854582894622),(1032,827009236169709322316370542671),(1038,1035943925054292115),(1044,69521130482871455388450832),(1046,8855477611153751400601),(1053,83572682735640),(1057,360331405596942367),(1073,136904768463029),(1081,100617461899411),(1092,105563586011200),(1095,29922832695026112912244742),(1098,34156139261156903793066016),(1100,113259496685646),(1101,932341340804628618),(1104,1035945575999725773),(1108,4026875930),(1115,4362469408),(1118,1121528813870399686),(1124,10671570967),(1132,94018915770523),(1144,508963937799495697),(1146,9187559539074112348340),(1152,106394622747093496196890656),(1154,114363102224523),(1164,1819518574713471015),(1165,1504246261309063238),(1167,105563317993505),(1174,1117019161626460249),(1175,35738154827808),(1181,3383599),(1182,5866771764703908732982),(1190,96768432914478),(1191,5906235424),(1195,3481959),(1196,6912786470),(1200,203417772154930),(1202,118761685704851),(1203,12322934004626561294350),(1205,3547423),(1207,1360143716006101039),(1208,1040455773166624934),(1209,428),(1211,4462655056206179551408873255616652),(1213,166029477404686),(1215,4464621016580431929376),(1218,968374535870169230),(1219,175926222979120),(1222,1441187618040840209),(1225,932356735645442194),(1229,1044962122311065775),(1232,10671497355),(1234,118208171557017),(1238,113811198828698),(1241,6715330995444974534702),(1242,3514721),(1245,12322888959833657188366),(1246,927827294809686048),(1249,105562915291200),(1250,594245071879327059109264850984),(1251,1040449725382910154),(1258,126456722907200),(1267,1035928531555958934),(1268,100065357152310),(1271,3547439),(1273,105563720712225),(1274,1040432131183337622),(1276,1117010367546597430),(1278,3416445),(1279,2434136759790973803798492227059736),(1280,932341340804694166),(1281,846763051541692443),(1285,96217939001483),(1286,87421510426771),(1287,6789108968389319221384),(1288,7637816838259187646497),(1289,100615381467274),(1290,788217356300238987),(1292,413),(1293,101167351873674),(1295,132505044328590),(1296,12282224787),(1297,1116980129165295736),(1301,1040432130981970062),(1303,64685206127272410331078795),(1307,1121528813870399654),(1308,172627016982570),(1310,747778050492341194612722188326),(1311,128108541427911),(1313,1080981568514555993),(1315,702645114417717281),(1316,16443138194),(1318,17594266599438),(1320,1540278906014588953),(1321,3481969),(1326,321),(1332,208915330203708),(1335,87421711663243),(1338,113810125070475),(1339,105563586494497),(1341,963856092365455392),(1343,1693419988129865753),(1344,136350046003230),(1345,927828394320977935),(1346,132506990542897),(1347,166029410222094),(1348,12322888959833724805134),(1350,4026982426),(1353,10671595662),(1354,1035933472109625382),(1355,203417771982898),(1357,170428060852246),(1358,1116976274834137143),(1362,8523413693231168676015),(1364,9150449851754554531870),(1365,105563720646689),(1368,1121523862846480534),(1371,203426093613106),(1375,1585329197416046624),(1376,111228776327857510518947887),(1378,4026941487),(1381,4362485802),(1384,7600923336362504347663),(1385,833262149673672846),(1386,101167351980185),(1391,100615985512595),(1392,1035946125889749142),(1397,968370137823649937),(1398,10671562899),(1399,132506721984685),(1401,108207753123015370616922210),(1403,1116998272919207993),(1404,810742502202261534),(1405,11745353867),(1408,136903694032953),(1413,12953518129),(1414,12953493680),(1417,8855121781696299016225),(1422,1585329197147226129),(1426,8486470661088258408595),(1427,8120893496),(1428,6174736416),(1431,199019188731978),(1435,1020135437826175646525613670425),(1436,277330306866150144393750085666),(1440,13651707639209487368242),(1441,94912114091320857795633199),(1442,1657386792527921231),(1444,702645114552533025),(1447,416),(1448,5905842205),(1452,4026941466),(1454,30790016974870),(1456,208915330375772),(1461,9150666051479267328138),(1463,8486331036855090659496),(1464,132506722107595),(1465,7084337941660231131169),(1466,13208413754460270682191),(1468,75264192600716640590872729),(1470,1121523315976364201),(1476,127008761258150),(1477,8486430102296889712670),(1478,1121530461929537689),(1479,11437373169657520209951),(1484,1121528814205984976),(1485,10671538315),(1486,193519885656144),(1489,100616455241874),(1491,62126769430560),(1492,7785553980),(1493,100615985504398),(1494,113810125013137),(1496,1121530462130856089),(1499,9150404803113427607606),(1500,114363102503054),(1501,17594266632214),(1503,12322888955985366491143),(1504,292759817054060569),(1505,1085463728135282833),(1506,1121523315238314134),(1508,202317723664463),(1512,297137346941367964621597106216),(1514,105563720744993),(1516,136901546647641),(1520,7584153680),(1525,113810125045905),(1526,9187564043226314096814),(1529,35737886392352),(1532,1085463729074913426),(1533,6457112614357624340626),(1534,869290946491195534),(1537,66498853124626031253307535),(1543,828762947421692051),(1544,208914457788445),(1547,4362526767),(1549,15503507527),(1550,1121523315976626377),(1552,55314223010125684112891932),(1561,132504104665233),(1563,927847086958428193),(1565,10671595535),(1566,1035933478015516705),(1570,6174670880),(1571,1441218405574549536),(1575,117269494144196338226946082),(1578,11208482958),(1579,122105197422654854925770786),(1581,1425454),(1582,136905372475561),(1591,87421443268750),(1593,175926222979104),(1595,175926222913568),(1596,2271877479334687806636249575604240),(1598,1035927981598785678),(1599,6774938895399978805198602399047727),(1601,1085463728604979342),(1603,936862535235526815),(1605,864777999672754209),(1606,106115020071065),(1612,1040455773099507878),(1616,100616455315603),(1620,105563787845696),(1622,127008760971335),(1624,131955220938833),(1625,118209782210715),(1626,1116978479696125980),(1627,9187347845150869159969),(1630,8486335539904828006570),(1632,968374535870103690),(1634,1117005966950203473),(1635,126456051818550),(1637,6457072074813548388382),(1638,7248601130),(1641,12322888959833657434129),(1643,131951999426590),(1647,172627352502319),(1650,199018853187631),(1655,136353804386393),(1656,1035933479626244160),(1659,11208482971),(1660,963883580156223566),(1662,108207347222574408523055151),(1663,75264635318065312367788238),(1664,1080977170870444062),(1665,96768768655499),(1666,101167352152230),(1669,9187347845151808798750),(1671,136905372336297),(1676,1080977172481056822),(1682,7121289985399704453153),(1685,8486331036855224877224),(1686,13356523686532559257642),(1689,869291496851218598),(1691,6912819242),(1692,100615985537171),(1694,103916198355110),(1698,1121514518809354390),(1700,8486322025807343861928),(1701,96217939026059),(1702,100615985512601),(1705,1121530463808970936),(1706,6752296548333794738314),(1709,101709188136992),(1712,7932924208294927843466),(1720,1121515066753458342),(1721,824246153319178382),(1723,7600851288121161269392),(1725,74961333740315296645193758),(1727,124806650757288),(1732,508957340729835552),(1735,62266764043590907841478678),(1741,1040432681274695818),(1743,1612355194636263462),(1745,106394622638973023098208288),(1746,8523364137141049614495),(1748,508942496047685664),(1753,62128313196576),(1756,48384350666774),(1759,11585420055184255893551),(1760,199025228652586),(1761,8597218666330316988586),(1762,1666385741552508947),(1763,1085495067438088337),(1768,3691372570),(1774,1585329197415661585),(1775,1035914783498846238),(1780,1504311682318065678),(1781,1121496924475826326),(1784,1040432681274703918),(1789,940945655496914586780666634288),(1790,1040432123062132782),(1792,87421711753363),(1795,96217939001489),(1796,101167352037523),(1799,1288047087694618638),(1800,87421711687819),(1805,963857191877664907),(1807,5905817625),(1811,11437526291494759424041),(1814,1396207703839662130),(1815,100949475293838794884833294),(1816,616566985941785177053134708909),(1819,72846340961487382107504816),(1821,66526628208720),(1822,1360184397399375886),(1827,12415672352),(1838,1121528813870096557),(1839,3355828250),(1842,1117019164311478336),(1843,14832836640),(1845,864774697312247872),(1846,1121528812259319953),(1847,9150233644881339097135),(1850,824254950418817166),(1852,35738154893344),(1855,1035933475196633138),(1858,792356585258722879859044245536),(1859,7600923328665922953231),(1860,62129386946608),(1861,995410430440046736),(1865,1121528813870317752),(1870,11806780985167745253406),(1873,508942495779250208),(1876,1085497266461343889),(1877,35737282281489),(1878,1585329197147611168),(1881,9187437916593593720982),(1882,14026473504),(1884,936862535235395729),(1885,132506721951920),(1887,8117414164280441520267),(1888,7248511041),(1892,1612345848115945519),(1894,463919145969901590),(1897,72541378708319404323749902),(1898,62126769307665),(1903,86871888822305),(1904,8855473096552094556231),(1905,716157013416034358),(1910,136349911810141),(1911,113260167405646),(1917,3691331610),(1920,1585333595462623264),(1921,7583948848),(1923,62127708831773),(1925,13577884615421100621854),(1926,684626314170916880),(1927,13577884589029197217822),(1941,864774699459747904),(1945,932350687727312960),(1946,18777475348516194578546800924689514502),(1947,1080977173152145472),(1950,9150296712868308394014),(1951,4026916890),(1952,991261),(1954,66526292607008),(1957,7084265882966949969984),(1959,48383813427217),(1960,13356478642840710758464),(1961,100615112966208),(1962,111230030706471563319312431),(1973,100617059360889),(1975,75264524642109966758838415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2394478 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x74c08c8c1b1b71 0x14a44fc89e9032a 0xe4029801b0066 0x316c05d8089045a) (w 0x1443a800300ba 0x2be2009c01f0026 0x20dc3a18c8d029e 0x2a047a08a7f10a6)) (q (w 0xe650c87eb110e 0x214a029c09b17f9 0x340439b408983e6 0x2bbc379865481a3) (w 0x6b2069cc5d0c2a 0x190436c40d58a32 0x148c5a283a10d12 0x2fc29b84a30cfa))) (q (q (w 0x17446d98abf0c02 0x220c4428887064e 0x26d443f886f10f6 0x1ee450c87d312e6) (w 0x2d3c3e4880d0fca 0x2e6c1e88a0a817f 0x23dc4b088fa81c3 0x1e043008bc881d3)) (q (w 0x21462d40fb8f62 0x28643e980fa8207 0x20343f2832701d2 0x24b40768dd081f7) (w 0x269408c8c5b00e2 0x65c5cd8afb03aa 0x2d040748db301f6 0x1c8c3a4870b064e)))) (q (q (q (w 0x1405f880d0fca 0x2a2461d8eec81db 0x36cc27185671202 0xd4c1938b4101d2) (w 0x26d43c780ed0a52 0x2fc40687e512e6 0xa5205fc013000a 0x14a44b38565043e)) (q (w 0x1a04341850b19fe 0x158412284a30cfa 0xc9c6d98abf0ba2 0x21bc43d8883110a) (w 0x25cc4da878f10fe 0x2d3c3e4880d0fca 0x13b401d876e81d3 0x253c59484950446))) (q (q (w 0x2b842b0826f0232 0x1a04341850b19fe 0x2e42e8823b0cfa 0x23cc44b88f9064e) (w 0x1f94391874911ee 0xee00280e9101a 0x142c2e88ab719fd 0x1c2c57d81690f02)) (q (w 0x20343f28db30ac2 0x1e5a076c00501d2 0x316c07680b101c2 0x1d2401d8327010a) (w 0x2fc07487230dc6 0x98a01dc0050026 0x34b4215868d050e 0x8ec33e86810a1e))))) (q (q (q (q (w 0xc9c05c85d10466 0x1d2447b88f3112e 0x1f2440687e50e46 0x6aa070c529169e) (w 0x75416b80711512 0x88c1be817d082a 0x148c2b2816d1536 0x36cc27182ad157e)) (q (w 0x1d244b989b50f1e 0x3b650c87d30e46 0x316c0768afb01e5 0x14a407086f7010a) (w 0x2fc34c80e90076 0x1c8c3718749000a 0xee009880d0f72 0x10444298ebf0b29))) (q (q (w 0x37441eb819f02fa 0x1dec0438c5b19be 0x1fac39186e301aa 0x2342cf83271432) (w 0x22146d98abf0ac2 0x2364b989b510f6 0x8b42fb858f0c55 0x8ac04280b918b6)) (q (w 0x2fe39186e30e92 0x4c01d8005011a 0x14a405f80d0811b 0xec009808d000a) (w 0xa40118f02811b 0x1e47694023800a 0x104c20882d71a16 0x8c62d8cdf07ae)))) (q (q (q (w 0x340419387230dc6 0x8e002887b110a 0x752014cbe111f1 0xa426280710f6a) (w 0x14c2ff84371962 0x316c11685f70bfa 0x1e3c11580850172 0x1c8c371874912e6)) (q (w 0xec009808d0046 0xa600280388047 0x7c1828cbd0829 0xe401884128073) (w 0x2e462d822d060a 0x1b8c3a48029010a 0x38c468540318e46 0xc1420a84131d76))) (q (q (w 0x24466f403b803e 0x14193803b18b6 0x2c3420e84128077 0x40c01cc3050072) (w 0x1f240188c5d0076 0x2d3c3a486e30fca 0x1e92018c723101a 0x8b41828d33060a)) (q (w 0x1b8c04280b918b6 0x34c01487230e92 0x2b12011c0230062 0x20343f283270122) (w 0x2eda014cb4f0f92 0x63c36781d30776 0xe6c16b84150826 0x7c46888c71e06)))))) (q (q (q (q (q (w 0x4c002887507e2 0x2082018c01f0046 0x253c1be84e51866 0x63c0e98bb7164e) (w 0x7c4698f4110b6 0xcac6e28e5e8077 0x91405d80990872 0x233c6638c5b0856)) (q (w 0x232c62e80d30072 0x1f2440687e5003e 0x231c018803b169e 0x4c011800510ea) (w 0x16a46084013803e 0x1b12018c63d0047 0x16a41f28b5117b2 0x333201dca190ff6))) (q (q (w 0x343c6a4827907f6 0x316c33e8305010e 0x7c01485d1064e 0x1fac39186e31106) (w 0x14e40687e51432 0x205c65a8f4f10c1 0x16a46d14079906a 0xc44352407980f2)) (q (w 0x21619386850ff2 0xc9c54d811905cd 0x1ee439187490ba2 0x1ec2043c80d0fca) (w 0x3cc44c878116ea 0x1ee404f8c5b15f6 0x3cd2046caed101a 0x1a042f584850bba)))) (q (q (q (w 0x8ec59782450cfa 0xc9c05c85d11682 0x1f243f287230e92 0x20343dc86f7169e) (w 0xc0c62d4091887e 0x21a40758c5a8177 0x34610a8b6a817f 0x2a2056c2b30159)) (q (w 0xb3c62d40a98566 0x3a61698c5a81a7 0xc5a075c30518b5 0xb5462d40ed8566) (w 0x40e1248c5a81f7 0x316a050c0a118b5 0x29462d409b8136 0x29e0538c5a814b))) (q (q (w 0x316a04bc09718b5 0x28bc62d410f8512 0x496159881c822b 0x316a093c2b316f1) (w 0xacc2e9412b98fa 0x4d615989e6825b 0x316a09bc7f518b5 0x2fe462d414d95a6)) (q (w 0x5762978c5a829f 0x316a0b0cd0318b5 0x280462d4163849a 0x5b66aa8c5a82d3) (w 0x316a0b8cc8718b5 0x266c62d41759456 0x64e6d28c5a82ff 0x316a0cfc2b316dd))))) (q (q (q (q (w 0xacc6c741a19cea 0x6ae1598d2a8353 0x316a0d6ca0b18b5 0x187c62d41b3942a) (w 0x6de1598bec836b 0x316a0dfcd2518b5 0x381c62d41c59b86 0x72e1598b24838f)) (q (w 0x316a0e6c9ad18b5 0x352462d41cf93ea 0x7865758c5a83b7 0x316a0f2cf3318b5) (w 0x2a9462d41e79996 0x7ce5e18c5a83d3 0x316a0fdcc8318b5 0x3dac62d41fd9a96))) (q (q (w 0x82e5fd8c5a8403 0x316a0fbc1f718b5 0x1b6c62d420d8d6e 0x88644d8c5a8423) (w 0x316a111cb7318b5 0x1ed462d42298f8e 0x8c616f8c5a845f 0x316a0afc15f18b5)) (q (w 0xd8c62d423787da 0x7ae0f58c5a8473 0x316a11fc2f918b5 0x18462d424384ca) (w 0x20e159808280c3 0x316a057c0af18b5 0xea462d424985fe 0x93e6bb8c5a849b)))) (q (q (q (w 0x316a064c0c918b5 0x17462d42659b36 0x99e2128c5a80bb 0x316a005c00b18b5) (w 0x30c62d405580aa 0xe601c8c5a8187 0x316a13bcafb18b5 0x12d462d404d809a)) (q (w 0x1ee013807a84ff 0x19c41be8ec900a9 0x1ee444188850c02 0x221c009807b101a) (w 0x140294287800a 0x32dc02a4053850e 0x14c009802900ae 0x2c2c4b74029800a))) (q (q (w 0x294441b83bd00aa 0x1e7c02980291716 0x220c391880d13de 0xa6009807b000a) (w 0x232029c00300b9 0x2c340a683c30072 0x14c05d809b04fa 0x24412b4057803e)) (q (w 0x14c01380e1011a 0x4c03d802900ae 0xe4114815880af 0x2d2202bc05701d6) (w 0x68c0e38195031e 0x7bc1da408d84ee 0x148428780f3090a 0x1a042f5891b0bba))))))) (q (q (q (q (q (q (w 0x10fc11d82450cfa 0x1f943dc82770ba2 0x1e3c5a787c9101a 0x2fa048c32712e6) (w 0x2ee48982570062 0x38405c86f70121 0x20343dc87230e92 0x23465880bb00a6)) (q (w 0x9fc50c80390ff6 0x14c03d802700ae 0xa201cc0130052 0x2c9a014c039013e) (w 0x6fa01cc07b0ace 0xef46858edf07de 0x1541be8039110e 0x2e202ac013000a))) (q (q (w 0x9dc02e822b084e 0x1543918749004e 0x25ea02ac0290026 0x10340c482d7006a) (w 0x1c74287837d0e02 0x2643db8a97164e 0x1fec43f886f1502 0x1f9439189ef1432)) (q (w 0x2b141eb8887101a 0x37445628e270336 0x159c3918749064e 0x2b1202bc07b110e) (w 0x152046ce5f0336 0x15e009800500ae 0x1fec04180230111 0x6dc01580051432)))) (q (q (q (w 0x7c0418ce50b9e 0x2d3c3e48a190fa6 0x15c009800500aa 0x1602a809f0052) (w 0x4a011cd7f1931 0x1600f8005004a 0x270a009ce010661 0x19f200fcf4b0272)) (q (w 0xe5a014c5dd0bae 0xd943e88015040e 0x2e9c442402b8c12 0x15e0be810880ab) (w 0x29c0e6817d03ed 0x22609c82228107 0x592048c16b015d 0x27e137842f0236))) (q (q (w 0x16fc2b2825502e5 0x1fc41b28b8f02f2 0x55403d8877025e 0x1d2450c87fb13e6) (w 0x20343f280290e46 0x1c38140af864e 0x92c09481310312 0x1c8c3718b5d16b2)) (q (w 0x2e60f28876800f 0x2ee44385670715 0xfda00fc1fd003d 0xf6c1ec8253040e) (w 0x1d2473c8bf30ff2 0x20343f280290e46 0x28343d840bf864e 0x165a070c1fd0c16))))) (q (q (q (q (w 0x2d6477d83ff0576 0xa410381d302fa 0x1f9408c81290ff2 0x1c8c4068b5d0e92) (w 0x261a075c32700f6 0x1dac3a486e31686 0x8d41b3410987be 0x424391411b8262)) (q (w 0x4a60ca81688213 0x3a4c1df83b70ca9 0x1140de4139886a 0x25cc3c7872312d6) (w 0x15843008086829b 0x2ec1c5888500da 0xdc44388831552 0x35a043c359000a))) (q (q (w 0x270c3c08797040a 0x2ee50c87d30ec2 0x213206ac58101a9 0x97c45b8ec10126) (w 0x1f4c3b084510c7a 0x1f9419380291432 0x7aa06bc0d9101a 0x35c42080b9023e)) (q (w 0xa405d80f701aa 0x20343f28005064e 0xc2205dc003010e 0x1a3421580d58fba) (w 0x17446ef8cd70cb2 0x95436940d79106 0xd945c784eb0d1a 0x2754678842b0fa2)))) (q (q (q (w 0x25ac1ac88910172 0x2d3c3e487230e92 0x20343f283270052 0x168c2e8842a81ef) (w 0x18243e8818700a2 0x1c8c3a4896b025e 0xc9c0148b4f0f92 0x35c0acc80d0fca)) (q (w 0x1f4c3b080d908a2 0xa45a787c91432 0x35e40687e5064e 0x22dc56583c702b1) (w 0x3dc06b88a7110a 0x1c8c3a48a190ec2 0x7ac44140d7864e 0x35c09883670476))) (q (q (w 0xc05d806d064e 0x1c8c3a48359000a 0x5340e08abe8177 0x238446b88770c7a) (w 0x1f4c3d4889111be 0x1401040d79432 0x36cc2b080c681ef 0x3dc442887b1a02)) (q (w 0x2ec193802901ae 0x21c40687e5000a 0x27fc0c38112810f 0x2e3c10382550a82) (w 0x1c8c3a4812f06ca 0x1f94193802900f6 0x100400340bb901a 0x221443783df0cbe)))))) (q (q (q (q (q (w 0x10ac34680bb10ee 0x19f45a787c90d0a 0x1744340850f0052 0x1ec193880d0fca) (w 0x2f544f9819902aa 0x21e0028087187a 0x17a06bc2db1229 0x17e002817d031e)) (q (w 0xc0b48e2d00dd 0x120c05b4113814e 0x27545978abf0d02 0x28643d488e111ae) (w 0x2d3c3e4880d0fca 0x35c04283208263 0xd640028b41057a 0x1c8c3a48a190fd6))) (q (q (w 0x216193880d0fca 0x18f432c868d01a9 0x1f4c2e8867d0856 0xc9c0148b4f0f92) (w 0x1d84228880d0fca 0xbac18040d59432 0xa741bf8bc901af 0x35405f839d11ee)) (q (w 0x1a6450c87d301b2 0x17142318bbe81ab 0x39c4e28c790756 0xe0c36986d90a42) (w 0x19f41228a8d06fe 0x31cc14d834f0d02 0x22dc47c85d107be 0x21406a88a71226)))) (q (q (q (w 0x1e3c50c87a90ec2 0xa45a787c912e6 0x44c098880d0fca 0x21c02f87230e92) (w 0x247a042c005064e 0x71c0ea81d30112 0x21c042808980be 0xdc5404085800a)) (q (w 0xf7c3fe4087800a 0x44e76a882e81ab 0x1d842c480c51519 0xc9c39186e31432) (w 0x96411d8262818b 0x1a344ac85eb0a1e 0x1a3c21582450d02 0x237c46b89d519e2))) (q (q (w 0x1f243dc83591122 0x1f941938029169e 0x17c4644131901a 0x25bc32b8ce4829b) (w 0x237c47089d519fa 0x1c8c4f7800506b2 0x2d3c3e4880d0f72 0x2160428c17010a)) (q (w 0x22c2b0813d0561 0x5402841598066 0x4bc30487d1030e 0x384436401586ca) (w 0x31454e8aa907ba 0xe1c1ac8005002e 0x205200bc5e7017e 0x1584427813d163a))))) (q (q (q (q (w 0x3074019882d0116 0x88c009891e80a3 0x119c23f40138136 0x2afc02281bd0117) (w 0x56446b8b451d5a 0x25ac50c87d30f52 0x22444b9878f0e46 0x540368c1d11c2)) (q (w 0x238443b863d006e 0x179c1158359000a 0x1c8c3a4896b010a 0x20343f283270052) (w 0x3c2c06b8eac81c3 0x21bc442887b116e 0x1ea404285e701ee 0xdfc1c38a190fa6))) (q (q (w 0x1d343418b8c81af 0xf7c31e813d0d86 0x5406a8837110a 0x1406b805100da) (w 0x1ea43b0822b06b2 0x1d244b58a190ff6 0x2fc1c2837d0e46 0x21407080170bce)) (q (w 0x7c3be8840802b 0xc405c885d1e6e 0xd64470821100da 0x3c1c0c440518376) (w 0x82c382824301ba 0x5f40698217129a 0xb5c17582f104f2 0x22dc5658a8d0496)))) (q (q (q (w 0x1c8c37180d907be 0x1f9419380290376 0x2fc1c1837f101a 0xb5c13c894c817f) (w 0x1e5c45b8acb0142 0x83405f80d58162 0xd9a05fc5e7064e 0x8b403882431c5e)) (q (w 0xbc413c80d3129a 0x1d2445b8acb05ae 0xc9c4b9878f0e46 0x14405f806d01aa) (w 0x1ea40428359000a 0xc9c00a8a190ff6 0x8b465680ae802b 0x21dc01b83650d32))) (q (q (w 0x1ec11580051122 0x1a028c7230e92 0x1a3432f8401171e 0x1c8c3a4807b1752) (w 0x66440687e50052 0x2b2c10483df17aa 0x1402885f1064e 0x222057c015010a)) (q (w 0x38b464c4089800a 0xc9c02f80b903a6 0x9c042822b000a 0x2bc0dd87230e92) (w 0x5341b3405f802a 0xc9c0418c99045a 0x1c8c3a480af00be 0x5401380850456)))))))) (q (q (q (q (q (q (q (w 0x236c3638876802b 0x17e00a80051122 0x42041c2090301 0x20c19380550052) (w 0x1f9439189ef00be 0x3d52008c015101a 0x156470882309e2 0xd3c75682e108e9)) (q (w 0x1b45f588d707e6 0x1ea41ac805502ce 0xa40088a190fa6 0x36fc448880d0fca) (w 0x5f404c87230dc6 0x23841938ac507c6 0x4600a80051ba2 0x5f45b080b7152d))) (q (q (w 0x18b400840838906 0x5439186e3064e 0x294438c82028023 0x2e7412e8bd1042e) (w 0x3cdc5608f03090a 0x236c448807b11ae 0x15405988e10c7a 0x1f4c3d4805517d6)) (q (w 0x6ec4b987a11432 0x5f41f186370106 0x2b1404680990c7a 0x17c19382831ba2) (w 0x28643fd800511c2 0x2d3c3e4880d0fca 0x540358011002a 0xbec1174011864e)))) (q (q (q (w 0x4c0eb81d50232 0x8bc0b44015800a 0x28fc75c405f814e 0x882035cdc709f6) (w 0x20e053800318de 0x2b12042c1f30661 0x236075832707fa 0x2a6c116811900bd)) (q (w 0x1a1473f405f8ff2 0xf7c06240af91c6 0xdc19380af0167 0x1cc16340af800a) (w 0x2102039c72312d6 0x46408f806d1a8a 0xc9c1ac8a9b171e 0x2eec0c28510816f))) (q (q (w 0xac10b811f0ee6 0x142c05b849f13fe 0x1a2c346842b0d02 0x39fc46f89d510ee) (w 0x1c8c3a4896b1122 0x1a645a787c90f72 0x20343f283270052 0x9e468781da8057)) (q (w 0x2de45b8acb05ae 0xae19383590056 0x8cc071824504c5 0x1fe454d88d70476) (w 0x14215889100be 0x92c07381e280bf 0x2244193835901ea 0x125c2b740b9800a))))) (q (q (q (q (w 0x2e435e8b290b92 0x1b643e086130476 0x127c4ff82170e36 0x1a34215868100be) (w 0x224473f88df13aa 0x1d2450c87a90ca6 0x1f243dc87230dc6 0xc9c0148699169e)) (q (w 0x2bc015880d0fca 0xc9c05b80050022 0xae057801106b2 0x275456286bb19c9) (w 0xc9c5a787c91cfe 0x14015805f982e 0x246438281888057 0x2ec0038959151a))) (q (q (w 0x1bdc122843f07be 0x4c4342868d0a1e 0x10ac33e8681186e 0x17440cc80c302aa) (w 0x30f45ea8aab13e6 0x441ac80050112 0x1ee4015807b004e 0x2d3c3e4880d0fca)) (q (w 0x1e002805f064e 0x89a015c2510e41 0x33202fc5051142 0x541c38a9d03e6) (w 0x13940e38822815f 0x79444488d7031e 0x28643d483eb1e02 0x84403680b791c6)))) (q (q (q (w 0x1401b800710ee 0x5e003801706b2 0x253c35184650385 0x1f141ad88d708e6) (w 0x1a1471387b70db2 0x179c0088653064e 0x1fec3f587a9000e 0x236c44887491432)) (q (w 0x1c8c37182831472 0x5c00288e3000a 0x1401b80b2802f 0x7c0424017802e) (w 0x441ac801515ee 0x1d24002803710ee 0x221a00ac0170e46 0xdc1ac8aa90072))) (q (q (w 0x2ba00fc017000a 0x5400f8011000a 0x5600b87230e92 0x80c35f80b51c75) (w 0xd438c863712f6 0x1edc4478217007a 0x2b14713811b0cfa 0x2a5c7a0812301ce)) (q (w 0xdc6e883270d0a 0x1d244f78a190ff6 0x2d3c3e4880d0fca 0xa0c51c88db1122) (w 0x159c39186e3002a 0x5c03d800511c6 0x541c38108803f 0x2344434035803e)))))) (q (q (q (q (q (w 0x5c0028037006a 0x235a00ac01f002a 0x13945cc8b710d82 0xb244a7882309b2) (w 0xc742b0853502d6 0x1fe41be8e931aa6 0xd641158a37045a 0x5439187490c2a)) (q (w 0x5e0028011000e 0x5c003808900a1 0x7e11581b6802f 0x1c0088359002e) (w 0x1c0088491002a 0x8e45554017802a 0x5c01380890c46 0x5400380050456))) (q (q (w 0x1c008801f0022 0x1412003c01506b2 0x83c51b401183ba 0x45c4434015842a) (w 0xdc0038875002f 0xd840b84035800a 0x17ac410801d086e 0x331c2378d9f0c02)) (q (w 0x232c46888d3119e 0x286400380051186 0x2d3c3e4880d0f72 0x149201cc347006a) (w 0x234c43a84790106 0x129c08088c311a2 0x1401b80070456 0x127c04940398072)))) (q (q (q (w 0xf631e88b70cb2 0x20343e987b90092 0x23444678cc71432 0x14461888d1196) (w 0x3ad42694051800e 0x25942b0826f0916 0x14401c8003026e 0x25947338c02810b)) (q (w 0x4640be8a130a32 0x1c40528a4d0392 0x144391896b010a 0xa3411288f4810b) (w 0x31cc16b837d129a 0x3d4450c8761116e 0x1f24002800301e6 0x1443668483169e))) (q (q (w 0x3772044c0850072 0x3d4441184890b4a 0x196420281c0811b 0x234089863d07be) (w 0x1ea406c829f0f0e 0x1f2450c87fb0fa6 0x25ac0e48187169e 0x4f405280f30e46)) (q (w 0x214294808900e2 0xc92042c4b9000a 0x21bc43f85d1007a 0x214442888310ee) (w 0x286440687d30f72 0x4a409b403d800a 0x216053800302da 0x2ea201ec051007a))))) (q (q (q (q (w 0x22dc32c84870032 0x223450c876107be 0x230c00d88d11196 0x6601c8007000a) (w 0x444067858302f5 0x192c11886910762 0x3a408789051c36 0x934064817500de)) (q (w 0x146081822b12e2 0x1440528e4704c9 0xe401e801904e6 0x14611781cc8073) (w 0xe405380190206 0xd1c0124019807a 0xf600c8039800e 0x1a6a044c04f0359))) (q (q (w 0x253407d8873047e 0x120c69b82791326 0x30f409e83b10d9a 0x2360138aab13e6) (w 0x226013808900b9 0x2aac09e81a10119 0x94002803d0112 0x2f5201ec0070032)) (q (w 0x940138aab009a 0x142026c005000e 0xf4081804d0026 0x1c0028019004a) (w 0x6611584a68027 0x190c2448323097d 0x10ac6668639079e 0xf413c81da807b)))) (q (q (q (w 0xf7c12d82d71a1e 0x12437187c918ee 0x1c8c5a780730ec2 0x22344618cc71432) (w 0xdc00388cf1196 0x12e40488821000a 0x21d201ec0070026 0xf6003803d00a6)) (q (w 0x27e40418af704d9 0x21d4469801b0066 0x4c461800b006e 0xce01e8007000a) (w 0x3c4137851502c9 0x9d40838176807b 0x21cc09d86af0d2e 0x1261d884351762))) (q (q (w 0x13ec024810b14f5 0x164c2cd84d509b2 0x89c01e86cd08b2 0xd40018137143e) (w 0x2ee2028c0330026 0x146009805109e6 0x58c107815b1745 0x14e03880330006)) (q (w 0x10b40c8828b0215 0x484707883480e7 0x20e4b98a4d0dc2 0x20dc42985691c3d) (w 0xf429480730106 0x12600182270092 0x17c01583a50019 0x14c024843109e6))))))) (q (q (q (q (q (q (w 0x9340288071027a 0x360198013006a 0x3600680850065 0x9941ef837d04d1) (w 0x17fc1398003010e 0x34019822b02fe 0xae0028037110e 0x1260b086690229)) (q (w 0x12403780a70055 0x8ac0bf89711712 0xcc00681030026 0x1461158a368057) (w 0x3408180130056 0x22401a400d8066 0x174026402b801a 0x8ac0bf8b890092))) (q (q (w 0x9c009802b0206 0xae003800d004a 0x93400280890119 0x1c00680250056) (w 0xcc08180508067 0x3401280130056 0x2e9c468400d800e 0x1400388c3004a)) (q (w 0x2741cc4013801a 0xd1c009402b80e2 0x12600384ba8067 0xf7479f80571d09) (w 0x14461804910b6 0x3450c8761000e 0x152c0a0806c8093 0x135459b8437107e)))) (q (q (q (w 0x234c5db894f09b2 0x4644b987a11432 0x230c01a80330092 0x10e2019c007000a) (w 0x37415f82c10502 0x27a417183d907b6 0x27405188211d0a 0x1d844f7803300e2)) (q (w 0x230c01a8a190e46 0x1c46788cb000a 0x147324033801a 0x39bc4bd40498066) (w 0x35cc038809d009b 0x45c0018a230f62 0xcc01a872313de 0x21b2019c00d0092))) (q (q (w 0x45c0fc87b11a72 0xdc00b40499cca 0x1c0198025000a 0x28c02781d4802f) (w 0x9c01280170092 0x5e00380050066 0x3a8c4f783d904e1 0xce17287231b52)) (q (w 0x271c22d84831011 0x622024c28308a6 0x1bf438281a70002 0xb7462b80e50db2) (w 0x2d446238f3f05b2 0xf7c45b82a91596 0x1f2426c80490a52 0x1e844da876113de))))) (q (q (q (q (w 0x1c8c5a78075129e 0x21fc43789731432 0x1c00688770506 0xdc443801708e6) (w 0x1a745d44001800a 0xb947878e9d07be 0x1d8443b8887110a 0xdc0068a190fa6)) (q (w 0x3fc43b4049800a 0x124000800710ea 0x1401b8887002e 0x12626c845c8003) (w 0x179c019894f11a2 0x232c44680051186 0x1c469801708e6 0x13e0068283001a))) (q (q (w 0x33dc6b989ef06dd 0x18ac0688723045a 0x41158433001a 0x25ea028c003002e) (w 0x1c44f784651672 0x1fac3fd87b70d46 0x2646b98723129e 0x32a44e18a190d0a)) (q (w 0x179c00680051122 0x14432984730006 0x14e00b8001009e 0x1440298049129d) (w 0x5e027801708e6 0x1c404e89ef0099 0x288c3d88d730e46 0x14001801711c6)))) (q (q (q (w 0x5e0278001001a 0x2741428bab14ed 0x4fc5d640499422 0xf12027c33114ee) (w 0x940278d3914ea 0x1c0028001002e 0x22dc16b8ea88003 0x333431d862f1042)) (q (w 0x233c01288cb111a 0x3414180051186 0x4006801f000e 0x4e00388750026) (w 0x1446f82830f05 0x5e00180f3001a 0x3cc00b8ba70019 0x37ac73540178006))) (q (q (w 0x142c01f80fd0a8a 0x644150859d086e 0x18dc42e84830516 0x14a47a9863d0062) (w 0x8ac3d684210006 0xa0c47080170026 0x145a789fd0f92 0x1c8c4f789730f42)) (q (w 0x90201fc001001a 0xfe01f800d0006 0x3414187830be1 0x32a028c03f000a) (w 0x3acc50781b1017a 0x322c09d81050322 0xec455580030516 0x3704079405393e6)))))) (q (q (q (q (q (w 0x30f43d6800300a6 0x8ac5a787c900a2 0xa0c00986d50002 0x14e002803f001a) (w 0x1401f80511879 0x17dc2ff8f0e807f 0x1d643e9822d007e 0x2214172822b1432)) (q (w 0x34141800510ee 0xf4366403f80a6 0xf627d84f30152 0x19bc03882d7057d) (w 0x120c31d803d15e6 0x275413089c3199a 0x1c8c4f7800311be 0x3a028c80d0f72))) (q (q (w 0x2634417400f931a 0x3c01e84831a6e 0x3aa201ec28309f6 0x22dc66682d70c76) (w 0x28643b08781001e 0xb5c0a8400f8506 0x2bcc31d80710cde 0x20343dc85d1199a)) (q (w 0x123427540538506 0xda46278f3f099a 0x26445b83df18ae 0x37402988a3120e) (w 0xa0c028803d001e 0x4c0028a190ec2 0xc0068001007e 0xb5c6e3882280a3)))) (q (q (q (w 0xa0c543875900fa 0x1c8c4f7800d000a 0x8ac51b822d0922 0xfc02880010c2a) (w 0xf454288b680a3 0x18ec50c87610006 0x401f8013199a 0xa0c441800510ee)) (q (w 0x21da01ec051001a 0x14028803d0922 0x13da01ec03f0002 0x333469b863b0906) (w 0x9c61e828300a3 0x6e2029caab09f6 0x19541aa806710c6 0x3a4c6a987330272))) (q (q (w 0x14c30a82ab0b0a 0x2aac1d884fb1cda 0x4c00289f317aa 0xf4000803f001a) (w 0x154142885c8027 0x3400288e10062 0x303c6b940318026 0x3a8c376837d00e2)) (q (w 0x23441418032807b 0x14461888d1196 0x3400b85e7000e 0xc0028754802f) (w 0xf43914033801a 0xc201ec2e5028a 0xf4a018c7d30ff6 0x35cc0be818b0cea))))) (q (q (q (q (w 0xc449d87530056 0x4c00680050506 0xcc058800d007a 0x208200bc013002e) (w 0x22dc16b82e300d6 0x27a400d81d08057 0x7c01540318006 0x1c00288c30062)) (q (w 0x400b8013001a 0x32cc56f8cc0803f 0x1672015c0030026 0x49424184d900ee) (w 0x32a44e1826100a2 0xc002828311be 0x4009802b001a 0x3a015c017003e))) (q (q (w 0x3e00b800d0006 0x51409a831f0c59 0x1c8c371802b001e 0x3e009801f001a) (w 0x2747b782ab01d9 0x83c3af8d730022 0x2df445e87ad19ee 0x8ac001800f146e)) (q (w 0x5c00f800d000a 0x1d62000c0010026 0x30845f54003845a 0x34e453a851f175a) (w 0x9402780490332 0x1c00280130002 0x230c01088748003 0x360008007000a)))) (q (q (q (w 0x158421b855d0a51 0x36cc42180630232 0x2b4446b88770352 0x11fa007c001000a) (w 0x18f43ee83910182 0x1ee42518523008a 0x1b843c787a10f92 0x1f4c5a7880d188a)) (q (w 0x28644b9894f0f52 0x224413988df13aa 0x3cdc46b88e111b6 0x21dc01b86990002) (w 0x238479b800f000a 0x3e000800d000a 0x36cc2de83e70115 0xbbc271887f10de))) (q (q (w 0xf7c6c48895110a 0x221443d84e319ae 0x14000800f0012 0x32a44084009801a) (w 0x1e3c00088d70296 0x1400388c312e6 0x1cb410f823c801b 0x16dc4b38a950bd6)) (q (w 0x128c00685290d1e 0x1ee43e4856113aa 0x2d3c6d98c450f1e 0x9cc46f8973101a) (w 0x238446b88c31e6e 0x4003800511b6 0x78441f400d8012 0xe6c23785751042))))))))) (q (q (q (q (q (q (q (w 0x234446983d51432 0x340048001000e 0x3c00c8346801f 0x346400d80c7001f) (w 0x1c00688d10002 0x33e40ce8eee8023 0x26c5498eee8027 0x42718cb10cb2)) (q (w 0x32cc10540178012 0x140c00fc14b0eba 0x860a5800115c2 0x156a015c0110012) (w 0x64c0bf804b0d56 0x240a5802b0206 0x3e115800f0022 0x44a780131889))) (q (q (w 0x44004800d002e 0xbbc1f34013801e 0xab42b28f0308fe 0x4c37b8db3157e) (w 0x20343d487d30f72 0x3c29481e91432 0x4400680010456 0x2e8c081801e801b)) (q (w 0x3b32007c0010296 0x2e8c08c813f1486 0x244c7708959045a 0x3c294800111f2) (w 0x24008800d0162 0x34058800f04ce 0x3600480010022 0xb947518b011d11)))) (q (q (q (w 0x34644bf88d30036 0x144618001001a 0x2612008c00711a2 0x36cc03885610b32) (w 0x240a588d702de 0x4e00080050022 0x2614002818f0ce9 0xb946d486ed00e2)) (q (w 0x52c00687230026 0x2222009c0090022 0x15a4420813f0df2 0x235c79b8db3188a) (w 0x240088001000a 0x32008c0130a52 0x20c2008c011174e 0x238414181531342))) (q (q (w 0x1c8c4f788f9000a 0x2c400687970002 0x84a004c0110012 0x3606481cf0142) (w 0x2dd2008c19707e9 0x237c47186c912ae 0x14a4000800511ae 0x34e40fe83c48027)) (q (w 0x28844d089c2802f 0x7c4788822803f 0x235c46f88e30c02 0x7e000800511c2) (w 0xae51089a10789 0xc64118e8700d1 0x21ac5d581f1109d 0x22019ce11012a))))) (q (q (q (q (w 0x6401240398072 0x37ea00cc009000e 0xb9474e8cd707be 0x294c4fe87610032) (w 0x221c3648b4f1432 0xe4002803710ee 0xe6115817e8033 0x1c004802b0049)) (q (w 0x7c012402b8032 0x7d200fc009000e 0xf66a681330c16 0x4cc69c81fd0f61) (w 0x4c1ef803d148e 0x1c0048025004e 0x4ca009c02b0032 0x1b243c68c7f07be))) (q (q (w 0x7c004800100f6 0x4e00c802b0026 0xf1200fca210789 0x3201ecd391c22) (w 0x5c6508a47027e 0x2b2006c10304e6 0x46a68bab008e 0x9400c8013001a)) (q (w 0x5e0158009000e 0x4002803111ad 0x29bc038897a8063 0xc45238d39078a) (w 0x1b2452987ef0f1a 0x64009800d06da 0xac0048007004a 0xca006c017000a)))) (q (q (q (w 0x245c470879714ba 0x1401b88850162 0x4e0038009004a 0x35345d580470f2d) (w 0x2c447080131626 0x940028037110a 0x3600680070012 0x46452486b31d99)) (q (w 0xde41b98e090bfe 0x25642e8822d0bd6 0x30dc21f89f30762 0x1461e86c912ae) (w 0x94006800100f6 0x2aaa009c0070012 0x99a00bc009000a 0x4c01380198002))) (q (q (w 0x4e0038009004a 0xc7c02c8a031cbd 0xdcc704810d043a 0x28f41168d3d1a0a) (w 0xec45ea80170506 0x4c003802513e6 0x17c400086c90fde 0x4e00680050012)) (q (w 0xa1200bc3b115a9 0x5c1bb8a7703fe 0x6341d88a1a8057 0xcc448f8d391a9a) (w 0x1c01280050056 0x2400680130057 0x29a42228c568013 0x3645b8c4707be)))))) (q (q (q (q (q (w 0x19407c80ef035d 0x17841518d6103ce 0x99c07481610746 0x8040b58df101a6) (w 0x21d418988870002 0x240038005006e 0x1fec2d8800c8027 0x25cc50c89b50ec2)) (q (w 0x21bc4438013001b 0x443d887710fe 0x4e0028037006a 0xdc43b8f3d0649) (w 0x55a009c013000a 0xe541ed85710ada 0x50c1244031871e 0xc2c00388750002))) (q (q (w 0x443d888709ca 0x1401b80131032 0xb5c1274033806a 0x1443b80010812) (w 0x297400388750206 0x4c43b80331e7a 0xce0028037006a 0x2fcc1a68031125d)) (q (w 0x21fc4378887129e 0x4541887b09ca 0x206443b803305c6 0x4e00280370026) (w 0xf7473c8dfd125d 0x4c429803510ee 0x1c002803710ea 0x2ca426d84188063)))) (q (q (q (w 0x1b642d88547188a 0x26d41c7839505b2 0x221c4b98e79125e 0x21dc1ee887f10de) (w 0x4002803710f6 0xc4002803710a6 0x144f940138026 0x21d400c80348063)) (q (w 0x9c0038005006e 0xb5c71b40198026 0x1c7c20185ff0456 0x1d8400488770002) (w 0xdc44385671432 0xc64c4033800a 0x9c000822b0506 0x21dc01984010007))) (q (q (w 0x1401b802700f6 0xcc1ff80028067 0x4c002803710ee 0x3412001c0350032) (w 0x17fc2f7822d1ae2 0x255c19685610d6a 0x9ec294868f0d92 0x235c46188df0762)) (q (w 0x1c002889111b6 0x407b40138002 0x4e00180130033 0x10c4016809700c1) (w 0x27c07888231386 0x4c12681490eba 0x230c004800111ae 0xb60018007000a))))) (q (q (q (q (w 0xb429485690659 0x210446b88db1122 0x1446f80010026 0x10a4240402d8032) (w 0xd344da811d030e 0x22444b981a909c2 0x456888d711b6 0x6400980051082)) (q (w 0x127c2114013805a 0x21bc2e88c730856 0x28643d4876110fe 0x2d3c3e486c912ae) (w 0x443d800510ee 0x21d413d88371106 0xb60098003000e 0x22dc63982d90845))) (q (q (w 0x17fc10c866c8067 0x17444ac85eb045a 0x1443b88b705ae 0xd600486c912ae) (w 0x256401bc2450671 0xb642e88099158a 0x21dc43f83df116e 0xd40028b4f0f92)) (q (w 0x220c000887b1716 0x4e009802d0a52 0x1c00282731185 0x1c05588c2805b) (w 0x6400980050002 0x24003800a8033 0x2430a8039005a 0x4c24880088017)))) (q (q (q (w 0x6400288770006 0x8b47048c8a8027 0x30f421f8959036a 0x9401883b117aa) (w 0x2aac03d8003000e 0x14009800108be 0x19cc2f540198012 0x25ec2e88ce505ae)) (q (w 0x10fc54484d90012 0x1f244b9878f187a 0x27bc3648957169e 0x117c047807b0e46) (w 0x400c80050026 0x8b440783788033 0x2f545558959036a 0x2400280310762))) (q (q (w 0x220c0018007004a 0x4c03d80191716 0xdc56240318002 0x17444ac80990856) (w 0x21ec43b887f07be 0x2d3c3e48b8b1106 0x1ec00280010032 0x1bba00cc0310026)) (q (w 0xc00980270002 0x71a001c0090032 0x3154074401391b2 0xc004809b02d6) (w 0x2edc2cc88108033 0x1e347a2894f0a52 0x6c41086c909ca 0x400388c711a6))))))) (q (q (q (q (q (q (w 0x353408b860a8063 0xde08b87b0806b 0x2dc26c845d1989 0x16bc01a8cef129e) (w 0x28643d48009000a 0xc401085290002 0x234a00cc0030032 0x223446588c7001a)) (q (w 0x400380051186 0x445768036801b 0x2f040194031827e 0x22ac47d88510067) (w 0xc408b890f11c6 0x1d840028973136a 0x132018c0011432 0x400288e30086))) (q (q (w 0x1c8c4f78031022e 0x660018019001a 0xc64228527104d 0x40c42d8af7051d) (w 0x26c0f981fb0026 0xb4001800501b6 0x55a009c009000e 0x169462385a10ae2)) (q (w 0x31143b582ed05d2 0x139439188b7129e 0x232c46388d31042 0xd60008007111a) (w 0x8ac0f48ca1001d 0x400980350206 0x3e00c802d0006 0x222406f400d801a)))) (q (q (q (w 0x4400f4013800a 0x1c1c73c4019827e 0x1f3c0e8401f9e82 0x52c6598011078a) (w 0x4600180190002 0x33bc594801f1dd9 0x19d400980190022 0xc002800d007a)) (q (w 0x230c7558820801b 0x253a008c007000a 0x32a42728d4d1e56 0x1446b88e31046) (w 0x2a5a009c0110002 0x39e46bd850b063e 0x26f433a85290dae 0x1409f86f90b5e))) (q (q (w 0x28643d481bb0002 0x2e8a00fc80d0fca 0x27bc0a58985089a 0x13941548814805b) (w 0xb42948cef1e8a 0xc403c818f1a72 0x286439187a9003e 0x4600980110002)) (q (w 0x4c0088eab1065 0x36007800d0006 0x247a007c14b0259 0xa140028ca91a9a) (w 0x340018007004a 0x35340ff83768023 0x140038025031e 0x46008800d0006))))) (q (q (q (q (w 0xc53b80190661 0x140068007004a 0x7f4771400d8022 0x7bc1958aca8023) (w 0x331c13c84a30742 0x27a44d9802f0256 0x15cc2948811028e 0x148c008883f0efa)) (q (w 0x13944a78c45177e 0x230c19e81c71042 0x231c465888d000a 0x1ea4467801b0002) (w 0x1f343c680071432 0xcca008c00b0d92 0x84c10e815d0892 0x7f44e1821b041e))) (q (q (w 0x4412680051a72 0x46001800d0056 0x235c42087ff1045 0x2132009c001000a) (w 0x6642288151376 0x157404084e51bd1 0x14a40b381411042 0x7e0038001118e)) (q (w 0x334c410893d03a5 0xc19e801b003e 0x231c364878d119e 0x7e00880070002) (w 0x1ea400f8033107d 0x230c0158a190ec2 0xc465888d000a 0x1c00088c7001a)))) (q (q (q (w 0x8ac093401f8022 0x24003801b0c2a 0xf041358d0e805b 0x7c30a8e93005a) (w 0x240068011000a 0x25da00fc0070036 0xaac72e85071d16 0x76455880410caa)) (q (w 0x63430a8bc5048e 0x52c660812d1746 0x469c800902ce 0x1e042b48ecc805b) (w 0x209a017c8991076 0x1ea40098761131a 0x4e29480011432 0x62018cf0d1051))) (q (q (w 0xc404084e50efa 0x1ea40178e110026 0x4364878d1432 0x34e409681190a52) (w 0x8ac0f64013805a 0xb400980151c22 0x240158005002e 0x400f8d39001a)) (q (w 0x1fa008c0110006 0x18e4388801d0876 0x331c2f6867b0bd6 0x71413c88a90306) (w 0x1ac435a86830bfe 0x1fec4ab87cd0fca 0x203416b837d0ec2 0x24bc73c8a190d92)))))) (q (q (q (q (w 0x216c00583dd119e 0x232c01288c70036 0x1c00288c3111a 0x16c43440138002) (w 0x6cc01d85610426 0x7cc0008cf7137a 0xac09f8deb06f2 0x2436489570762)) (q (w 0xc0088013046e 0xdf401d4015801a 0x218400281a5002f 0xfa433740198002) (w 0x1c5c26c80db02d6 0x14a4004800114f6 0x4c01580210032 0x5400680030022))) (q (q (w 0x8c650814e802b 0x2c081815f004e 0x4009824d002a 0x4400680030012) (w 0xf7400b8e788017 0x94006801110b6 0x4e00380051186 0x1ac40cf83490355)) (q (w 0x3a00ac0090b86 0x5e000800f8396 0x17fc335888903bd 0x18ec00b868f0bd6) (w 0x237c14189d50c6a 0x1f344ab8009000a 0x4a00bc0010d92 0x40058003001e)))) (q (q (q (w 0x665a88860801f 0x3b3442680290845 0xdcc08c813f063e 0x19da00ec37d06f2) (w 0x8b45a88869087e 0x158400c86f7003a 0xb7416c837d002a 0x14a433a892f1cf2)) (q (w 0x28643d48005001e 0x20343f286c912ae 0x2c00980170002 0xac001800d0022) (w 0x3a4a007c00d0006 0x6c42d83dd1ab6 0x2400380051186 0xc640388e3c800b))) (q (w 0x11c40a589ef130a 0x188c391822d19ee 0x41158a37117a 0x3c00686150016) (w 0x3c00280090006 0x34015800d0022 0x6 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h29 h31 h48 h53 h55 h57 h59 h61 h62 h67 h80 h95 h97 h109 h111 h112 h125 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u117 := (R u53 Z2700 53)
  have u121 := (R u57 Z2912 57)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2394478 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3876,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u48 Z797 48),Z1623,Z2652⟩,⟨⟨Z310,Z3974,Z310,Z310⟩,(R u29 Z1037 29),Z1850,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z459,Z4118,Z459,Z459⟩,Z1215,(R Z2058 u112 112),Z3445⟩,⟨(R u29 Z624 29),Z1398,Z2259,Z3654⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3901,(R Z162 u2 2),(R Z162 u2 2)⟩,(R u82 Z907 82),(R u34 Z1714 34),Z2690⟩,⟨⟨Z340,Z4003,Z340,Z340⟩,(R u82 Z1103 82),(R u34 Z1918 34),Z3091⟩,⟨Z519,(R u29 Z1236 29),(R u34 Z2125 34),Z3493⟩,⟨Z694,Z1421,(R u62 (R u48 Z2341 48) 62),Z3722⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3925,(R u65 Z221 65),(R u65 Z221 65)⟩,Z941,Z1764,(R u53 Z2757 53)⟩,⟨⟨Z383,Z4032,Z383,Z383⟩,(R (R Z1154 u31 31) u55 55),(R Z1979 u55 55),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨Z545,(R u18 Z1306 18),Z2172,Z3574⟩,⟨Z728,Z1441,(R u48 Z2450 48),Z3794⟩⟩,⟨⟨⟨Z282,Z3949,Z282,Z282⟩,(R u18 Z986 18),(R u34 Z1802 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4075,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1189,Z2017,Z3337⟩,⟨Z593,(R (R Z1363 u31 31) u59 59),Z2223,Z3614⟩,⟨(R u48 Z781 48),(R u62 (R u29 Z1507 29) 62),(R u98 (R u82 Z2583 82) 98),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 (R u1 Z836 1) 18),(R (R Z1631 u31 31) u64 64),Z2656⟩,⟨⟨Z317,Z3981,Z317,Z317⟩,Z1052,(R Z1874 u45 45),(R u57 Z2969 57)⟩,⟨⟨Z491,Z4142,Z491,Z491⟩,Z1222,(R Z2063 u112 112),Z3456⟩,⟨(R Z640 u45 45),Z1403,(R Z2271 u112 112),Z3680⟩⟩,⟨⟨⟨Z187,Z3907,Z187,Z187⟩,(R u82 Z914 82),(R u34 (R Z1729 u2 2) 34),Z2697⟩,⟨⟨(R Z347 u67 67),Z4010,(R Z347 u67 67),(R Z347 u67 67)⟩,(R u82 Z1114 82),(R u98 Z1937 98),(R (R Z3096 u59 59) u64 64)⟩,⟨Z528,(R u57 Z1251 57),(R u34 Z2137 34),Z3500⟩,⟨Z714,Z1426,(R u62 (R u48 Z2345 48) 62),Z3758⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3932,(R u65 Z232 65),(R u65 Z232 65)⟩,Z961,Z1769,(R u62 Z2768 62)⟩,⟨⟨Z391,Z4039,Z391,Z391⟩,Z1161,Z1985,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z554,(R u82 Z1323 82),(R Z2193 u59 59),Z3579⟩,⟨(R Z748 u31 31),(R u29 Z1453 29),(R (R u48 Z2459 48) u64 64),Z3803⟩⟩,⟨⟨⟨Z293,Z3955,Z293,Z293⟩,(R u82 Z1000 82),(R u34 Z1814 34),Z2904⟩,⟨⟨(R u1 Z426 1),Z4088,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1196,(R u48 Z2025 48),Z3352⟩,⟨Z601,Z1369,(R u48 Z2230 48),Z3618⟩,⟨Z785,(R u62 Z1515 62),Z2598,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3885,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 (R u65 Z862 65) 82),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2671⟩,⟨⟨Z322,Z3987,Z322,Z322⟩,(R u18 Z1077 18),(R u109 Z1893 109),(R u62 Z2978 62)⟩,⟨⟨Z501,Z4150,Z501,Z501⟩,Z1226,(R Z2086 u45 45),Z3463⟩,⟨(R u109 Z651 109),Z1410,(R u125 (R u109 Z2308 109) 125),Z3688⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3914,(R u1 Z195 1),(R u1 Z195 1)⟩,Z924,(R u98 Z1739 98),(R u53 Z2719 53)⟩,⟨⟨(R Z352 u67 67),Z4019,(R Z352 u67 67),(R Z352 u67 67)⟩,Z1126,(R u98 Z1944 98),(R (R Z3120 u123 123) u128 128)⟩,⟨Z532,(R (R Z1286 u93 93) u121 121),(R u98 Z2152 98),Z3538⟩,⟨(R Z719 u80 80),Z1430,(R u63 (R u48 Z2390 48) 63),Z3763⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3938,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z969 u67 67),Z1780,(R (R Z2804 u117 117) u126 126)⟩,⟨⟨(R Z400 u80 80),Z4046,(R Z400 u80 80),(R Z400 u80 80)⟩,(R (R Z1179 u95 95) u119 119),(R Z2006 u111 111),Z3321⟩,⟨(R Z563 u67 67),(R u82 Z1331 82),Z2200,Z3586⟩,⟨(R (R Z772 u80 80) u111 111),(R (R (R u29 Z1470 29) u31 31) u61 61),(R u57 (R u53 Z2499 53) 57),Z3823⟩⟩,⟨⟨⟨Z300,Z3962,Z300,Z300⟩,(R u82 Z1010 82),(R u98 Z1828 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4103,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1202,(R u48 Z2031 48),Z3384⟩,⟨(R Z612 u80 80),(R Z1388 u95 95),(R u48 Z2240 48),Z3633⟩,⟨Z789,(R (R Z1548 u93 93) u126 126),(R (R Z2620 u55 55) u59 59),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3897,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z901 82),(R u34 (R u1 Z1663 1) 34),Z2680⟩,⟨⟨Z330,Z3994,Z330,Z330⟩,(R u18 Z1088 18),(R u34 Z1910 34),Z3071⟩,⟨Z512,Z1230,(R u109 Z2103 109),Z3473⟩,⟨Z671,Z1414,(R u125 (R u109 Z2321 109) 125),Z3706⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3920,(R u1 Z207 1),(R u1 Z207 1)⟩,Z936,Z1751,(R (R (R u53 Z2726 53) u55 55) u61 61)⟩,⟨⟨Z378,Z4026,Z378,Z378⟩,Z1135,Z1958,(R u62 Z3194 62)⟩,⟨Z539,(R u18 Z1293 18),(R u98 Z2160 98),Z3543⟩,⟨(R Z723 u80 80),Z1437,(R u63 Z2402 63),Z3787⟩⟩,⟨⟨⟨Z275,Z3943,Z275,Z275⟩,(R u18 Z974 18),(R (R Z1796 u67 67) u97 97),Z2875⟩,⟨⟨(R Z404 u80 80),Z4068,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1184,Z2011,Z3328⟩,⟨Z574,Z1341,(R Z2218 u111 111),Z3594⟩,⟨(R (R Z776 u95 95) u111 111),(R u29 Z1501 29),(R u34 (R u18 Z2557 18) 34),Z3829⟩⟩,⟨⟨⟨Z306,Z3967,Z306,Z306⟩,Z1023,(R u98 Z1838 98),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z449 65),Z4110,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1211,Z2044,Z3422⟩,⟨(R Z616 u80 80),(R (R Z1392 u95 95) u123 123),Z2252,Z3641⟩,⟨(R u48 Z793 48),Z1606,(R Z2644 u123 123),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3878,(R u1 Z11 1),(R u1 Z11 1)⟩,Z798,(R (R Z1628 u31 31) u64 64),Z2653⟩,⟨⟨Z314,Z3975,Z314,Z314⟩,(R u53 (R u29 Z1038 29) 53),Z1852,Z2965⟩,⟨⟨Z478,Z4120,Z478,Z478⟩,Z1216,(R Z2059 u112 112),Z3446⟩,⟨(R u29 Z626 29),Z1399,Z2265,Z3661⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3903,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z909 82),(R u34 Z1715 34),Z2691⟩,⟨⟨Z341,Z4005,Z341,Z341⟩,(R u82 Z1107 82),(R u34 Z1922 34),(R (R Z3092 u59 59) u64 64)⟩,⟨Z522,(R u57 (R u29 Z1242 29) 57),(R u34 Z2128 34),Z3495⟩,⟨Z695,Z1423,(R u48 Z2342 48),Z3724⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3926,(R u65 Z225 65),(R u65 Z225 65)⟩,Z948,Z1765,(R u62 (R u53 Z2761 53) 62)⟩,⟨⟨Z385,Z4035,Z385,Z385⟩,(R (R Z1155 u31 31) u55 55),(R Z1982 u55 55),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨Z548,(R u82 Z1316 82),Z2179,Z3575⟩,⟨Z729,Z1444,(R u48 Z2453 48),Z3799⟩⟩,⟨⟨⟨Z283,Z3950,Z283,Z283⟩,(R u82 Z997 82),(R u34 Z1810 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4077,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1190,(R u48 Z2019 48),Z3339⟩,⟨Z594,(R (R Z1364 u31 31) u59 59),(R u48 Z2224 48),Z3615⟩,⟨Z782,(R u62 (R u29 Z1509 29) 62),(R u98 (R u82 Z2586 82) 98),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 (R u1 Z838 1) 18),Z1643,Z2664⟩,⟨⟨Z318,Z3982,Z318,Z318⟩,(R (R Z1071 u93 93) u117 117),(R u109 Z1880 109),(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z492,Z4145,Z492,Z492⟩,Z1223,Z2064,Z3458⟩,⟨Z645,Z1404,(R Z2272 u112 112),Z3683⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3910,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1735 98),Z2699⟩,⟨⟨(R Z348 u67 67),Z4013,(R Z348 u67 67),(R Z348 u67 67)⟩,(R u82 Z1115 82),(R u98 Z1938 98),Z3117⟩,⟨Z529,(R u57 (R u29 Z1254 29) 57),(R u98 Z2145 98),Z3505⟩,⟨Z716,Z1427,(R u109 Z2362 109),Z3759⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3933,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z964 u67 67),Z1770,(R u62 Z2773 62)⟩,⟨⟨Z392,Z4042,Z392,Z392⟩,Z1167,Z1991,Z3317⟩,⟨Z557,(R u82 Z1325 82),(R Z2195 u59 59),Z3581⟩,⟨(R Z749 u31 31),(R u29 Z1455 29),(R (R u48 Z2460 48) u64 64),Z3805⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3957,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1007 82),Z1824,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4091,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1197,Z2027,Z3353⟩,⟨Z605,Z1370,Z2233,Z3619⟩,⟨(R u48 Z786 48),(R u62 Z1516 62),(R (R Z2615 u55 55) u59 59),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3886,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 (R u65 Z864 65) 82),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2673⟩,⟨⟨Z323,Z3988,Z323,Z323⟩,(R u18 Z1081 18),(R (R Z1901 u97 97) u117 117),Z3007⟩,⟨⟨Z504,Z4154,Z504,Z504⟩,Z1227,(R u109 Z2091 109),Z3464⟩,⟨(R u109 Z653 109),Z1411,(R u125 (R u109 Z2310 109) 125),Z3697⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3916,(R u1 Z199 1),(R u1 Z199 1)⟩,Z926,(R u98 Z1742 98),(R (R (R u53 Z2721 53) u55 55) u61 61)⟩,⟨⟨Z353,Z4020,Z353,Z353⟩,Z1129,(R u98 Z1948 98),(R Z3121 u123 123)⟩,⟨Z533,(R (R Z1287 u93 93) u121 121),(R u98 Z2154 98),Z3539⟩,⟨(R Z720 u80 80),Z1432,(R u63 (R u48 Z2392 48) 63),Z3764⟩⟩,⟨⟨⟨Z244,Z3940,Z244,Z244⟩,(R u18 Z971 18),Z1789,Z2859⟩,⟨⟨(R Z401 u80 80),Z4048,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2008 u111 111) u119 119),Z3323⟩,⟨(R Z564 u67 67),(R u82 Z1332 82),Z2205,Z3589⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R (R Z2539 u97 97) u117 117) u121 121),Z3826⟩⟩,⟨⟨⟨Z302,Z3963,Z302,Z302⟩,(R u82 Z1011 82),(R u98 Z1829 98),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z443 65),Z4106,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1205,Z2040,Z3385⟩,⟨(R Z613 u80 80),(R (R Z1389 u95 95) u123 123),(R u48 Z2241 48),Z3635⟩,⟨(R u48 Z790 48),(R (R Z1549 u93 93) u126 126),Z2630,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3898,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z902 82),(R u34 (R u1 Z1666 1) 34),Z2681⟩,⟨⟨Z334,Z3995,Z334,Z334⟩,(R u18 Z1089 18),(R u34 Z1911 34),Z3085⟩,⟨Z513,Z1231,(R (R Z2114 u97 97) u121 121),Z3488⟩,⟨Z674,Z1415,(R u125 (R u109 Z2322 109) 125),Z3716⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3921,(R u1 Z211 1),(R u1 Z211 1)⟩,Z937,Z1752,Z2753⟩,⟨⟨Z379,Z4027,Z379,Z379⟩,Z1141,Z1959,(R u62 Z3195 62)⟩,⟨Z541,(R u18 Z1299 18),(R u98 Z2161 98),Z3545⟩,⟨Z724,Z1438,(R u48 Z2440 48),Z3789⟩⟩,⟨⟨⟨Z276,Z3944,Z276,Z276⟩,(R u18 Z981 18),Z1799,Z2878⟩,⟨⟨(R Z405 u80 80),Z4071,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1185,(R u48 Z2013 48),Z3331⟩,⟨Z585,Z1344,(R (R Z2219 u111 111) u123 123),Z3595⟩,⟨Z778,(R u29 Z1502 29),(R u34 (R u18 Z2560 18) 34),Z3830⟩⟩,⟨⟨⟨Z307,Z3969,Z307,Z307⟩,(R u29 Z1025 29),(R u98 Z1839 98),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨(R u65 Z450 65),Z4112,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1212,Z2047,Z3424⟩,⟨(R Z617 u80 80),(R (R Z1393 u95 95) u123 123),Z2253,Z3642⟩,⟨Z794,Z1617,(R (R Z2645 u119 119) u123 123),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R u1 Z12 1),(R u1 Z12 1)⟩,Z830,(R (R Z1629 u31 31) u64 64),Z2654⟩,⟨⟨Z315,Z3977,Z315,Z315⟩,(R u53 Z1039 53),(R u53 Z1855 53),(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z486,Z4122,Z486,Z486⟩,Z1217,(R Z2061 u112 112),Z3447⟩,⟨(R u29 Z630 29),Z1400,Z2269,Z3665⟩⟩,⟨⟨⟨Z184,Z3904,Z184,Z184⟩,(R u82 Z910 82),(R u34 Z1719 34),Z2695⟩,⟨⟨Z342,Z4006,Z342,Z342⟩,(R u82 Z1109 82),(R u34 Z1923 34),(R (R Z3093 u59 59) u64 64)⟩,⟨Z524,(R u29 Z1247 29),(R u34 Z2132 34),Z3496⟩,⟨Z702,Z1424,(R u62 (R u48 Z2343 48) 62),Z3726⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3928,(R u65 Z226 65),(R u65 Z226 65)⟩,Z950,Z1766,(R u62 (R u53 Z2762 53) 62)⟩,⟨⟨Z386,Z4036,Z386,Z386⟩,Z1156,(R Z1983 u55 55),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨Z550,(R u82 Z1319 82),(R Z2191 u59 59),Z3577⟩,⟨Z735,Z1446,(R (R u48 Z2456 48) u64 64),Z3800⟩⟩,⟨⟨⟨Z287,Z3953,Z287,Z287⟩,(R u82 Z998 82),(R u34 Z1811 34),Z2897⟩,⟨⟨(R u1 Z423 1),Z4079,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1191,(R u48 Z2020 48),Z3341⟩,⟨Z595,(R (R Z1366 u31 31) u59 59),(R u48 Z2228 48),Z3616⟩,⟨Z783,(R u62 (R u29 Z1510 29) 62),(R u98 (R u82 Z2587 82) 98),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 (R u1 Z840 1) 18),(R (R Z1653 u80 80) u95 95),Z2665⟩,⟨⟨Z319,Z3983,Z319,Z319⟩,(R (R Z1074 u93 93) u117 117),Z1882,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z497,Z4146,Z497,Z497⟩,Z1224,(R u57 Z2067 57),Z3460⟩,⟨Z646,Z1406,(R Z2274 u112 112),Z3684⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3911,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z917,(R u98 Z1736 98),(R u53 Z2706 53)⟩,⟨⟨(R Z349 u67 67),Z4014,(R Z349 u67 67),(R Z349 u67 67)⟩,(R u82 Z1119 82),(R u98 Z1942 98),(R (R Z3118 u123 123) u128 128)⟩,⟨Z530,Z1264,(R u98 Z2148 98),Z3506⟩,⟨Z717,Z1428,(R u109 Z2364 109),Z3760⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3934,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z966 u67 67),Z1777,Z2795⟩,⟨⟨Z395,Z4043,Z395,Z395⟩,(R Z1176 u95 95),Z1997,Z3318⟩,⟨(R Z559 u67 67),(R u82 Z1328 82),(R Z2196 u59 59),Z3582⟩,⟨(R Z750 u31 31),(R u29 Z1464 29),(R (R u48 Z2461 48) u64 64),Z3806⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3959,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1008 82),(R u98 Z1826 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4095,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1199,(R u48 Z2028 48),Z3375⟩,⟨Z606,Z1375,(R u48 Z2235 48),Z3620⟩,⟨(R u48 Z787 48),Z1538,(R (R Z2616 u55 55) u59 59),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3895,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 (R u65 Z866 65) 82),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2678⟩,⟨⟨Z328,Z3991,Z328,Z328⟩,(R u18 Z1083 18),Z1905,(R (R Z3012 u121 121) u126 126)⟩,⟨⟨(R Z509 u66 66),Z4156,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1228,Z2094,Z3465⟩,⟨(R u109 Z657 109),Z1412,(R u125 (R u109 Z2312 109) 125),Z3703⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3918,(R u1 Z205 1),(R u1 Z205 1)⟩,Z934,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R (R u53 Z2722 53) u55 55) u61 61)⟩,⟨⟨Z373,Z4022,Z373,Z373⟩,Z1130,(R u98 Z1949 98),(R (R Z3122 u123 123) u128 128)⟩,⟨Z534,Z1288,(R u98 Z2157 98),Z3540⟩,⟨(R Z721 u80 80),Z1433,(R u63 Z2399 63),Z3784⟩⟩,⟨⟨⟨Z247,Z3941,Z247,Z247⟩,(R u18 Z972 18),(R (R Z1794 u67 67) u97 97),Z2871⟩,⟨⟨Z402,Z4065,Z402,Z402⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2009 u111 111) u119 119),Z3325⟩,⟨Z565,(R u82 Z1334 82),Z2211,Z3591⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R (R (R u29 Z1473 29) u31 31) u61 61),Z2541,Z3827⟩⟩,⟨⟨⟨Z303,Z3964,Z303,Z303⟩,(R u82 Z1012 82),(R u98 Z1836 98),(R u57 Z2920 57)⟩,⟨⟨(R u65 Z446 65),Z4107,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1208,Z2041,Z3397⟩,⟨(R Z614 u80 80),(R (R Z1390 u95 95) u123 123),(R u48 Z2242 48),Z3637⟩,⟨Z791,(R (R Z1550 u93 93) u126 126),(R (R Z2641 u119 119) u123 123),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3899,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z903 82),(R u34 (R u1 Z1668 1) 34),Z2682⟩,⟨⟨Z335,Z3996,Z335,Z335⟩,(R u18 Z1094 18),(R u34 Z1916 34),Z3086⟩,⟨Z517,Z1234,Z2117,Z3489⟩,⟨Z680,Z1418,(R (R u109 Z2324 109) u111 111),Z3718⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3922,(R u1 Z212 1),(R u1 Z212 1)⟩,Z938,Z1754,(R u62 (R u53 Z2755 53) 62)⟩,⟨⟨Z380,Z4028,Z380,Z380⟩,(R (R Z1151 u31 31) u55 55),Z1965,(R u62 Z3196 62)⟩,⟨Z542,(R u18 Z1302 18),Z2166,Z3546⟩,⟨Z725,Z1439,(R u48 Z2446 48),Z3792⟩⟩,⟨⟨⟨Z277,Z3946,Z277,Z277⟩,(R u18 Z983 18),(R u34 Z1800 34),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z406,Z4072,Z406,Z406⟩,Z1187,Z2014,Z3333⟩,⟨Z588,Z1349,(R (R Z2221 u111 111) u123 123),Z3596⟩,⟨Z779,(R u29 Z1503 29),(R u34 (R u18 Z2561 18) 34),Z3831⟩⟩,⟨⟨⟨Z308,Z3970,Z308,Z308⟩,(R u53 Z1027 53),(R u98 Z1840 98),(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨(R u65 Z452 65),Z4116,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1213,Z2053,Z3428⟩,⟨Z618,Z1394,Z2257,Z3644⟩,⟨(R u48 Z795 48),Z1618,(R (R Z2646 u119 119) u123 123),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3880,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R u1 Z833 1) 18),(R (R Z1630 u31 31) u64 64),Z2655⟩,⟨⟨Z316,Z3979,Z316,Z316⟩,(R u53 (R u29 Z1043 29) 53),(R u53 Z1868 53),(R u57 Z2968 57)⟩,⟨⟨Z489,Z4141,Z489,Z489⟩,Z1218,(R Z2062 u112 112),Z3452⟩,⟨(R u29 Z632 29),Z1401,(R Z2270 u112 112),Z3670⟩⟩,⟨⟨⟨Z185,Z3906,Z185,Z185⟩,(R u82 Z912 82),(R u34 Z1726 34),Z2696⟩,⟨⟨Z346,Z4009,Z346,Z346⟩,(R u82 Z1113 82),(R u98 Z1932 98),(R (R Z3094 u59 59) u64 64)⟩,⟨Z525,(R u57 (R u29 Z1248 29) 57),(R u34 Z2134 34),Z3498⟩,⟨Z703,Z1425,(R u48 Z2344 48),Z3756⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3929,(R u65 Z231 65),(R u65 Z231 65)⟩,Z952,Z1768,(R u62 Z2767 62)⟩,⟨⟨Z389,Z4038,Z389,Z389⟩,Z1158,(R Z1984 u55 55),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨Z551,(R u82 Z1322 82),Z2192,Z3578⟩,⟨(R Z747 u31 31),(R u29 Z1452 29),(R (R u48 Z2458 48) u64 64),Z3801⟩⟩,⟨⟨⟨Z288,Z3954,Z288,Z288⟩,(R u82 Z999 82),(R u34 Z1813 34),Z2898⟩,⟨⟨(R u1 Z424 1),Z4081,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1192,Z2021,Z3351⟩,⟨Z599,(R (R Z1367 u31 31) u59 59),(R u48 Z2229 48),Z3617⟩,⟨(R u48 Z784 48),(R u62 Z1513 62),Z2594,Z3841⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z3884,(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,(R u82 (R u65 Z859 65) 82),(R (R Z1654 u95 95) u128 128),Z2670⟩,⟨⟨Z320,Z3984,Z320,Z320⟩,Z1076,(R u109 Z1887 109),(R u62 Z2977 62)⟩,⟨⟨Z498,Z4149,Z498,Z498⟩,Z1225,(R u57 Z2080 57),Z3462⟩,⟨(R u109 Z648 109),Z1407,(R Z2275 u112 112),Z3686⟩⟩,⟨⟨⟨Z194,Z3912,Z194,Z194⟩,Z922,(R u98 Z1737 98),(R u53 Z2710 53)⟩,⟨⟨(R Z351 u67 67),Z4017,(R Z351 u67 67),(R Z351 u67 67)⟩,(R u82 Z1120 82),(R u98 Z1943 98),(R (R Z3119 u123 123) u128 128)⟩,⟨Z531,(R (R Z1283 u93 93) u121 121),(R u98 Z2151 98),Z3536⟩,⟨(R Z718 u80 80),Z1429,(R u63 (R u48 Z2388 48) 63),Z3762⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3936,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z967 u67 67),Z1778,(R (R Z2801 u117 117) u126 126)⟩,⟨⟨Z398,Z4044,Z398,Z398⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2005 u111 111) u119 119),Z3319⟩,⟨(R Z560 u67 67),(R u82 Z1329 82),Z2198,Z3585⟩,⟨Z761,(R (R (R u29 Z1469 29) u31 31) u61 61),Z2488,Z3809⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3961,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z1009 82),(R u98 Z1827 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4099,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1200,(R u48 Z2029 48),Z3380⟩,⟨Z607,Z1381,(R u48 Z2236 48),Z3632⟩,⟨Z788,Z1540,(R (R Z2619 u55 55) u59 59),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3896,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 (R Z900 u2 2) 18),(R (R Z1658 u80 80) u128 128),Z2679⟩,⟨⟨Z329,Z3993,Z329,Z329⟩,(R u18 Z1087 18),(R u34 Z1906 34),(R (R Z3016 u121 121) u126 126)⟩,⟨⟨(R Z510 u66 66),Z4163,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1229,(R u109 Z2097 109),Z3467⟩,⟨(R u109 Z659 109),Z1413,(R u125 (R u109 Z2319 109) 125),Z3704⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3919,(R u1 Z206 1),(R u1 Z206 1)⟩,Z935,Z1746,(R (R (R u53 Z2724 53) u55 55) u61 61)⟩,⟨⟨Z377,Z4023,Z377,Z377⟩,Z1132,Z1955,(R Z3123 u128 128)⟩,⟨Z536,(R u18 Z1290 18),(R u98 Z2158 98),Z3542⟩,⟨Z722,Z1436,(R u63 Z2401 63),Z3786⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3942,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z973 18),(R (R Z1795 u67 67) u97 97),Z2872⟩,⟨⟨(R Z403 u80 80),Z4067,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1182,(R (R Z2010 u111 111) u119 119),Z3327⟩,⟨Z571,Z1337,(R (R Z2217 u111 111) u123 123),Z3593⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1500,(R u34 (R u18 Z2551 18) 34),Z3828⟩⟩,⟨⟨⟨Z305,Z3966,Z305,Z305⟩,Z1021,(R u98 Z1837 98),(R u57 Z2921 57)⟩,⟨⟨(R u65 Z447 65),Z4108,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1210,Z2043,Z3399⟩,⟨Z615,(R Z1391 u123 123),Z2247,Z3639⟩,⟨(R u48 Z792 48),(R (R Z1551 u93 93) u126 126),(R (R Z2642 u119 119) u123 123),Z3866⟩⟩⟩,⟨⟨⟨⟨Z158,Z3900,Z158,Z158⟩,(R u82 Z906 82),(R u34 (R u1 Z1669 1) 34),Z2683⟩,⟨⟨Z336,Z4002,Z336,Z336⟩,(R u18 Z1095 18),(R u34 Z1917 34),Z3087⟩,⟨Z518,Z1235,(R u34 Z2122 34),Z3491⟩,⟨Z681,Z1420,Z2329,Z3719⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3923,(R u1 Z213 1),(R u1 Z213 1)⟩,Z940,Z1763,(R u53 Z2756 53)⟩,⟨⟨Z382,Z4030,Z382,Z382⟩,(R (R Z1153 u31 31) u55 55),Z1971,(R u62 Z3197 62)⟩,⟨Z544,(R u18 Z1303 18),Z2170,Z3572⟩,⟨Z726,Z1440,(R u48 Z2448 48),Z3793⟩⟩,⟨⟨⟨Z281,Z3947,Z281,Z281⟩,(R u18 Z985 18),(R u34 Z1801 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4073,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1188,(R u48 Z2016 48),Z3335⟩,⟨Z590,Z1355,(R (R Z2222 u111 111) u123 123),Z3613⟩,⟨Z780,(R u62 (R u29 Z1504 29) 62),(R u98 (R u82 Z2577 82) 98),Z3832⟩⟩,⟨⟨⟨Z309,Z3973,Z309,Z309⟩,(R u53 (R u29 Z1032 29) 53),(R u98 Z1841 98),(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨Z455,Z4117,Z455,Z455⟩,Z1214,Z2056,Z3434⟩,⟨(R u29 Z621 29),Z1395,Z2258,Z3651⟩,⟨(R u48 Z796 48),Z1620,Z2647,Z3875⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
