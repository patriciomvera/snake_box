import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s2563224 : Store4 := (node (node (node (node (node (lf 90119) (lf 132503030849705) (lf 14832803989) (lf 3547567)) (node (lf 14295441557) (lf 11511025036863824265240) (lf 123709890978005) (lf 3383707)) (node (lf 2214846493) (lf 56630687948871) (lf 9150666052578913616040) (lf 113261912113206)) (node (lf 1400875) (lf 12322848423588720623686) (lf 3187075) (lf 1400875))) (node (node (lf 2885902347) (lf 133602945179827) (lf 118761685827734) (lf 3342675)) (node (lf 14429905047) (lf 32439015923739) (lf 6376054815) (lf 85772107743256)) (node (lf 123705863938193) (lf 5973286983) (lf 7315742797) (lf 14630469699)) (node (lf 128655344107691) (lf 53331750395921) (lf 3244315) (lf 128655344107691))) (node (node (lf 25840603750407) (lf 4094074901) (lf 119311441666201) (lf 3539297)) (node (lf 32437673631771) (lf 4094124077) (lf 128658297356515) (lf 113260167282716)) (node (lf 30239724216359) (lf 58829174300683) (lf 1666395641519685682) (lf 126458467762266)) (node (lf 15906250925) (lf 8855446076609906966728) (lf 3326245) (lf 15906250925))) (node (node (lf 7674566190327676371080) (lf 1396146674501828646) (lf 120960977617098) (lf 3359091)) (node (lf 121508719763613) (lf 175925887434800) (lf 128108608643239) (lf 15435874334)) (node (lf 3825541159) (lf 5436448781) (lf 16712114361) (lf 16108011622)) (node (lf 96218744414351) (lf 14698602707) (lf 3309875) (lf 96218744414351)))) (node (node (node (lf 2617368583) (lf 1080961229026328744) (lf 48934106488855) (lf 3342661)) (node (lf 17044108140551) (lf 136901614297257) (lf 121510733389981) (lf 3506559)) (node (lf 53328528793625) (lf 98530627489893313900199942) (lf 1630362445917470794) (lf 12214640694)) (node (lf 58827831894059) (lf 114912858300615) (lf 3285391) (lf 58827831894059))) (node (node (lf 95118293082253) (lf 12550856883) (lf 53332287348809) (lf 3490135)) (node (lf 101715094462601) (lf 1414162721943142426) (lf 12986944728738600517664) (lf 113259898847256)) (node (lf 352291) (lf 14564270279) (lf 132507057873069) (lf 123159127523406)) (node (lf 7315234859) (lf 114912858316945) (lf 3490077) (lf 7315234859))) (node (node (lf 113811198713999) (lf 16443154611) (lf 123709622395033) (lf 3424615)) (node (lf 50029859659787) (lf 4094124061) (lf 860261) (lf 128653330300956)) (node (lf 56628003266567) (lf 120410416455883) (lf 134156727894194) (lf 126458870415456)) (node (lf 8707709976289488486540) (lf 63228026200147) (lf 3162411) (lf 8707709976289488486540))) (node (node (lf 1237141) (lf 828762948696850582) (lf 120410617757850) (lf 3309941)) (node (lf 8117414157133615939732) (lf 581699) (lf 127558852821158) (lf 2031646)) (node (lf 7046832169) (lf 15906480331) (lf 1121530463204868280) (lf 16242311282)) (node (lf 96768768655502) (lf 6241820755) (lf 3522871) (lf 96768768655502)))) (node (node (node (lf 92919001391241) (lf 63225610018867) (lf 12617996333166656798742) (lf 3162443)) (node (lf 47832447000599) (lf 1116994424628740264) (lf 1008927826794610844) (lf 9663922192)) (node (lf 53328528777241) (lf 127007486189767) (lf 130307900137643) (lf 16107618358)) (node (lf 90068884478223274941366282) (lf 114363102478534) (lf 3449251) (lf 90068884478223274941366282))) (node (node (lf 17043571204107) (lf 1089973376620331187) (lf 12691760790363645214744) (lf 3473755)) (node (lf 6789122479188201341064) (lf 846779546229620890) (lf 15101305041) (lf 10201374744)) (node (lf 1417385) (lf 15638077641) (lf 1080994217999302828) (lf 16644685902)) (node (lf 7315365933) (lf 132506252353743) (lf 3473695) (lf 7315365933))) (node (node (lf 79724190736521) (lf 12685058197) (lf 1794139) (lf 3309929)) (node (lf 14698127515) (lf 103916399665309) (lf 1908965) (lf 12214255646)) (node (lf 100617059377319) (lf 119860593524939) (lf 7852679253) (lf 16644833376)) (node (lf 26941189316623) (lf 12470512453668838203458) (lf 3359023) (lf 26941189316623))) (node (node (lf 1269911) (lf 101167352037526) (lf 6510321755) (lf 3219847)) (node (lf 18144022421519) (lf 11953940565911115726914) (lf 1908841) (lf 15435874339)) (node (lf 11342766217) (lf 14027432077) (lf 208914994659388) (lf 11342766217)) (node (lf 3288719401) (lf 5973385237) (lf 3506491) (lf 3288719401)))) (node (node (node (lf 1006739467) (lf 11289920813158069854242) (lf 118211661586583) (lf 3490127)) (node (lf 10256777044238889312262) (lf 1531963) (lf 6376087639) (lf 123154966773776)) (node (lf 6509830169) (lf 126457663258823) (lf 1062978719843958954) (lf 123157785346106)) (node (lf 129205167038635) (lf 1712209) (lf 3383707) (lf 129205167038635))) (node (node (lf 43433863553039) (lf 7852171315) (lf 123709622509769) (lf 3375457)) (node (lf 7969822190145161576584) (lf 846779546229620890) (lf 106993846205060452603936802) (lf 16644243480)) (node (lf 1876141) (lf 1663051) (lf 64329148555315) (lf 16107880534)) (node (lf 11611234445) (lf 132505178579089) (lf 3195173) (lf 11611234445))) (node (node (lf 114908697059465) (lf 31339772796967) (lf 12765570287955624935450) (lf 3244397)) (node (lf 1286173) (lf 103916332482716) (lf 1612345848116297798) (lf 14630469662)) (node (lf 100067236446375) (lf 5436448843) (lf 136905641320629) (lf 1966309)) (node (lf 1360113478899384334) (lf 133605361361107) (lf 3522863) (lf 1360113478899384334))) (node (node (lf 1728667) (lf 3825655849) (lf 6241869853) (lf 3473789)) (node (lf 10551960966121102950414) (lf 125358554317000) (lf 136904835915977) (lf 16107552814)) (node (lf 15637815465) (lf 1695823) (lf 2040033) (lf 15637815465)) (node (lf 11215841098488869093392) (lf 16443416787) (lf 3408193) (lf 11215841098488869093392))))) (node (node (node (node (lf 1161964990027087878) (lf 132503030849681) (lf 1761367) (lf 3178821)) (node (lf 99516339658901) (lf 101717107974297) (lf 123709890977997) (lf 3408255)) (node (lf 53328528793629) (lf 47834057990151) (lf 1925227) (lf 117659958689846)) (node (lf 32438747504683) (lf 12322848423588720623630) (lf 3195139) (lf 32438747504683))) (node (node (lf 5033385995) (lf 12550840499) (lf 118211594469526) (lf 3359063)) (node (lf 1253401) (lf 1414163272303001642) (lf 6375989279) (lf 10200793112)) (node (lf 123705863905425) (lf 7047028807) (lf 7315742765) (lf 1966147)) (node (lf 1417261) (lf 53331750363153) (lf 3293467) (lf 1417261))) (node (node (lf 43432789794823) (lf 7852236853) (lf 136903762043033) (lf 3162467)) (node (lf 50029859676187) (lf 4094124061) (lf 133056343867619) (lf 119857237147676)) (node (lf 56628003282983) (lf 58829979607051) (lf 1666395090623021106) (lf 16107913306)) (node (lf 12684992653) (lf 1728595) (lf 3162407) (lf 12684992653))) (node (node (lf 7674638256168252850316) (lf 1396146674501828630) (lf 990912328639266970) (lf 3391859)) (node (lf 121508719730829) (lf 175925887434784) (lf 128108608413863) (lf 15704342558)) (node (lf 7046766631) (lf 7315496973) (lf 16712016057) (lf 16644882534)) (node (lf 792729753094504590) (lf 16309215443) (lf 3359031) (lf 792729753094504590)))) (node (node (node (lf 4764852231) (lf 1080961228892078224) (lf 47834326425623) (lf 3162439)) (node (lf 30238650343447) (lf 136901614297241) (lf 123709890928797) (lf 3539327)) (node (lf 2214846481) (lf 98531217785703672605851654) (lf 1630362445917470762) (lf 15369420854)) (node (lf 58827026554891) (lf 114912858300559) (lf 3293443) (lf 58827026554891))) (node (node (lf 112710479126669) (lf 133603213631667) (lf 53332287348761) (lf 3539287)) (node (lf 119307280490633) (lf 103916399648939) (lf 12986944728738600452128) (lf 117657945423896)) (node (lf 417827) (lf 15638012103) (lf 130307900154029) (lf 13825253454)) (node (lf 4094042157) (lf 123709085573321) (lf 3359007) (lf 4094042157))) (node (node (lf 11678122127) (lf 12685090997) (lf 136904298930329) (lf 3457383)) (node (lf 50031738740763) (lf 499765) (lf 893029) (lf 16107405340)) (node (lf 56628540137479) (lf 129206509478091) (lf 134156727763122) (lf 128657893703776)) (node (lf 1433647) (lf 63228026216531) (lf 3244331) (lf 1433647))) (node (node (lf 1269909) (lf 101167352135846) (lf 1810525) (lf 3252619)) (node (lf 8117414157133615939724) (lf 614467) (lf 1044962122311188646) (lf 12214255651)) (node (lf 7046897705) (lf 13758980237) (lf 7852630077) (lf 2031856)) (node (lf 96218677297294) (lf 7852433491) (lf 3211577) (lf 96218677297294)))) (node (node (node (lf 110511187435657) (lf 63225878454323) (lf 12617996332616565440534) (lf 3244363)) (node (lf 30238650327047) (lf 1116994424628740248) (lf 6510338139) (lf 100065222246416)) (node (lf 2214830097) (lf 127008023060679) (lf 129207851638955) (lf 16644489270)) (node (lf 90068884532266470469812234) (lf 114363102478478) (lf 3482023) (lf 90068884532266470469812234))) (node (node (lf 17043571204103) (lf 1482805) (lf 123709622509781) (lf 3490139)) (node (lf 7969714099905612644488) (lf 103366643826858) (lf 1013430876934635680) (lf 126454038577176)) (node (lf 1482921) (lf 14027399305) (lf 16175145137) (lf 119861129461846)) (node (lf 90673421238059478307651596) (lf 123709085573265) (lf 3490079) (lf 90673421238059478307651596))) (node (node (lf 97316511015053) (lf 16443220149) (lf 51133398278171) (lf 3342697)) (node (lf 120409073885339) (lf 103916399599773) (lf 1941733) (lf 12482723870)) (node (lf 127005338443943) (lf 128656686547147) (lf 7852679221) (lf 15435874405)) (node (lf 25841409253391) (lf 120410953392339) (lf 3440943) (lf 25841409253391))) (node (node (lf 1466519) (lf 100617260679318) (lf 53332555816989) (lf 3375485)) (node (lf 17044242358287) (lf 1679561) (lf 1621353596925313064) (lf 1966115)) (node (lf 15637749927) (lf 15906611405) (lf 208914457788476) (lf 15637749927)) (node (lf 3288719377) (lf 7852433429) (lf 3522875) (lf 3288719377)))) (node (node (node (lf 1812062219) (lf 11289920815357093109794) (lf 118761685926086) (lf 3539279)) (node (lf 12282175639) (lf 33539064487979) (lf 6376087631) (lf 126453501706256)) (node (lf 6509830161) (lf 126458200129735) (lf 129758144315562) (lf 16107651130)) (node (lf 129205167055019) (lf 53331750412365) (lf 3244303) (lf 129205167055019))) (node (node (lf 25840603750411) (lf 4094107701) (lf 136904298930391) (lf 3408225)) (node (lf 7969822190145161560200) (lf 102816283967642) (lf 106994141352965631956762658) (lf 10469228572)) (node (lf 1876149) (lf 50033081294923) (lf 64329148424243) (lf 16644751446)) (node (lf 15906218155) (lf 123709085524113) (lf 3227941) (lf 15906218155))) (node (node (lf 114909770817679) (lf 31339772796951) (lf 12765570287405265141786) (lf 3309933)) (node (lf 85837127663781805736280084) (lf 103915929829532) (lf 1612345848116297766) (lf 15033171998)) (node (lf 126455515512999) (lf 6241755211) (lf 1103514964915290292) (lf 16241279077)) (node (lf 1360112928808026126) (lf 14698586323) (lf 3211569) (lf 1360112928808026126))) (node (node (lf 1728691) (lf 3825655833) (lf 6510321749) (lf 3506557)) (node (lf 10551960965571011592206) (lf 1630279) (lf 136904835915945) (lf 16644423726)) (node (lf 12416524425) (lf 44535523139599) (lf 1974497) (lf 12416524425)) (node (lf 97318524526737) (lf 14832836821) (lf 3473729) (lf 97318524526737))))) (node (node (node (node (lf 1006706695) (lf 132503030833297) (lf 48934106587207) (lf 3195205)) (node (lf 117108525703317) (lf 136901614297269) (lf 123709890977949) (lf 3441023)) (node (lf 18144022437905) (lf 56630151012359) (lf 59930565173291) (lf 119858981978166)) (node (lf 58827026571307) (lf 12322848423588720590862) (lf 3227907) (lf 58827026571307))) (node (node (lf 15944059559947) (lf 133603213615283) (lf 1777753) (lf 3408215)) (node (lf 84628054252200188107210772) (lf 1414163272303001626) (lf 1843297) (lf 10200834072)) (node (lf 123156108116112) (lf 5973352521) (lf 13429720636300764741676) (lf 2031683)) (node (lf 3288703019) (lf 123709085573325) (lf 3326235) (lf 3288703019))) (node (node (lf 43433863667727) (lf 12416622771) (lf 123709622493337) (lf 3309923)) (node (lf 50031738724379) (lf 499771) (lf 133056612303075) (lf 123155772080156)) (node (lf 30239724199943) (lf 99740291179273090748661770) (lf 134706483716307) (lf 133055537627226)) (node (lf 15906349229) (lf 50033618231379) (lf 3211559) (lf 15906349229))) (node (node (lf 7674638256168252850312) (lf 1396146674501730326) (lf 120960977617050) (lf 3424627)) (node (lf 6936696433977169445004) (lf 175925887369248) (lf 127008828350631) (lf 1966110)) (node (lf 3825606697) (lf 14027432139) (lf 16711884985) (lf 16108044394)) (node (lf 96768768688294) (lf 16309248211) (lf 3424567) (lf 96768768688294)))) (node (node (node (lf 2617434119) (lf 1466419) (lf 12617996333166656897094) (lf 3211591)) (node (lf 47830836387863) (lf 136901614280857) (lf 123709890863261) (lf 83572547584016)) (node (lf 6509830175) (lf 98531217821732469624815622) (lf 1630362445917274154) (lf 126456051843126)) (node (lf 58827831861259) (lf 114912858267791) (lf 3326211) (lf 58827831861259))) (node (node (lf 112161730035853) (lf 16308953267) (lf 53332287332377) (lf 3211609)) (node (lf 119309428007061) (lf 103916399648923) (lf 12986944728738332016672) (lf 119856968712216)) (node (lf 811043) (lf 13490512009) (lf 1080994218402152620) (lf 126457662455886)) (node (lf 3288702989) (lf 132505178595529) (lf 3408159) (lf 3288702989))) (node (node (lf 13825605775) (lf 12416622741) (lf 136903761928345) (lf 3178857)) (node (lf 10404369013426366930954) (lf 499757) (lf 958565) (lf 16644276252)) (node (lf 88859811084653856798556166) (lf 129207314784459) (lf 133605831098546) (lf 16107962464)) (node (lf 26941189349415) (lf 12470404365078758056002) (lf 3309867) (lf 26941189349415))) (node (node (lf 1466517) (lf 101167352135830) (lf 53332555817045) (lf 3449251)) (node (lf 8117414157133615890572) (lf 680003) (lf 127558852591782) (lf 13825064995)) (node (lf 11879653543) (lf 14832771277) (lf 208914994790492) (lf 16644980850)) (node (lf 1450033) (lf 6241853525) (lf 3359035) (lf 1450033)))) (node (node (node (lf 109962438246537) (lf 63225878470707) (lf 119311441748167) (lf 3359055)) (node (lf 47830836371463) (lf 1116994424628641944) (lf 6510338135) (lf 113259361976336)) (node (lf 6509830173) (lf 127008023109831) (lf 129758144512202) (lf 113262180548666)) (node (lf 102816082665643) (lf 114363102445710) (lf 3514795) (lf 102816082665643))) (node (node (lf 25840603766799) (lf 3825639475) (lf 136903762043093) (lf 3539291)) (node (lf 7969822190145161576596) (lf 103366643826842) (lf 1859683) (lf 128653061865496)) (node (lf 1876137) (lf 15638143177) (lf 1085497268139327664) (lf 123159664394326)) (node (lf 11879686315) (lf 132505178595473) (lf 3522847) (lf 11879686315))) (node (node (lf 114908697059469) (lf 9002857885867424759956) (lf 12765570287955625001034) (lf 3391851)) (node (lf 14698373275) (lf 103916332548268) (lf 2007269) (lf 13825064990)) (node (lf 127005875314855) (lf 128657491853515) (lf 13724904574675183108148) (lf 15436914790)) (node (lf 1360113478899417126) (lf 133605092925651) (lf 3457327) (lf 1360113478899417126))) (node (node (lf 1728663) (lf 1515577) (lf 6241869909) (lf 3391869)) (node (lf 10551960966121102983190) (lf 1745097) (lf 132506789404873) (lf 2031651)) (node (lf 12416589993) (lf 15906480269) (lf 3129438) (lf 12416589993)) (node (lf 3288702993) (lf 14564368595) (lf 3350935) (lf 3288702993)))) (node (node (node (lf 2885804043) (lf 102816619602099) (lf 972895731106496662) (lf 3162451)) (node (lf 14429659287) (lf 33539064487963) (lf 6376087583) (lf 16107307024)) (node (lf 88521223381137) (lf 1646665) (lf 129207784521898) (lf 133053390143546)) (node (lf 102266259734699) (lf 53331750412361) (lf 3211543) (lf 102266259734699))) (node (node (lf 43432789794827) (lf 3825639445) (lf 123709622509721) (lf 3490145)) (node (lf 1269787) (lf 1548349) (lf 106994141370980030466244642) (lf 100066027552796)) (node (lf 125356406571176) (lf 58829979639883) (lf 1666395641519816786) (lf 123159932829786)) (node (lf 12685025453) (lf 132505178546321) (lf 3260709) (lf 12685025453))) (node (node (lf 114908697043081) (lf 31339772698647) (lf 121510733439179) (lf 3285391)) (node (lf 85837127663781805736280076) (lf 4094107697) (lf 1612345298024710182) (lf 827422)) (node (lf 126456052383911) (lf 6241787981) (lf 1117027413064843444) (lf 2031717)) (node (lf 97318524510375) (lf 16309199059) (lf 3162419) (lf 97318524510375))) (node (node (lf 945853788618670228) (lf 3825639449) (lf 6510321741) (lf 3539325)) (node (lf 1318945) (lf 47834058006599) (lf 132506789159081) (lf 102266795671606)) (node (lf 15637881001) (lf 44535523106831) (lf 16644964576) (lf 15637881001)) (node (lf 132503030849709) (lf 16443449557) (lf 3506497) (lf 132503030849709))))) (node (node (node (node (lf 1543626759) (lf 132503030800529) (lf 48934106587159) (lf 3293509)) (node (lf 1237015) (lf 101717107875993) (lf 121510733455517) (lf 3473791)) (node (lf 2214846489) (lf 56630687883271) (lf 58830516477995) (lf 123157516910646)) (node (lf 58827831877675) (lf 12322848423038629232654) (lf 3260675) (lf 58827831877675))) (node (node (lf 24740957921293) (lf 16308936883) (lf 53332287348821) (lf 3424599)) (node (lf 84628054252200188107210760) (lf 1414163272302936090) (lf 53332287299617) (lf 100065759117336)) (node (lf 319523) (lf 14027399367) (lf 132507057873101) (lf 119860592590926)) (node (lf 4094009387) (lf 132505178595533) (lf 3391773) (lf 4094009387))) (node (node (lf 81605370723237347941498886) (lf 12685058227) (lf 136903762026649) (lf 3342691)) (node (lf 32437673615371) (lf 4094124077) (lf 827491) (lf 15369207836)) (node (lf 56628540203047) (lf 99740291233316286277107722) (lf 134156727894226) (lf 16644784218)) (node (lf 15906218125) (lf 63227757764691) (lf 3309863) (lf 15906218125))) (node (node (lf 7674638256168252833928) (lf 1396146124410372118) (lf 120960977551514) (lf 3539315)) (node (lf 8117288054694580748428) (lf 175925618933792) (lf 127558852821190) (lf 16241279006)) (node (lf 3288670217) (lf 14832738507) (lf 136904835801273) (lf 16644915306)) (node (lf 96768768688270) (lf 5973385299) (lf 3506487) (lf 96768768688270)))) (node (node (node (lf 4764917767) (lf 32439284441139) (lf 12617996333166656897046) (lf 3342663)) (node (lf 30238247673863) (lf 136901614182553) (lf 995415378645057692) (lf 85771570872336)) (node (lf 2214830105) (lf 118211393167559) (lf 1630361895557480490) (lf 128655075131446)) (node (lf 90067113590792198824411146) (lf 113813078204559) (lf 3350935) (lf 90067113590792198824411146))) (node (node (lf 1171471) (lf 16308986035) (lf 53332287234073) (lf 3391835)) (node (lf 119309428007049) (lf 103916399583387) (lf 15101305049) (lf 123155503644696)) (node (lf 10773348927599370633250) (lf 14564335817) (lf 1067481769849749676) (lf 16107814990)) (node (lf 7315267629) (lf 114912858284177) (lf 3440927) (lf 7315267629))) (node (node (lf 1187857) (lf 16443187381) (lf 9150593986187708924056) (lf 3211625)) (node (lf 12550643867) (lf 499741) (lf 1876195) (lf 286750)) (node (lf 88859811120682653817520134) (lf 129207314800843) (lf 2007157) (lf 133055940280416)) (node (lf 26941189349391) (lf 12470512451469814947906) (lf 3457325) (lf 26941189349391))) (node (node (lf 1728661) (lf 828762948696850582) (lf 53332555817037) (lf 3187075)) (node (lf 18144022454295) (lf 811075) (lf 127008761233574) (lf 14630469667)) (node (lf 12416524455) (lf 15906513101) (lf 208914994790460) (lf 12416524455)) (node (lf 3288719405) (lf 7852466261) (lf 3391803) (lf 3288719405)))) (node (node (node (lf 109962438312073) (lf 11289668611578937106466) (lf 119311441649815) (lf 3457359)) (node (lf 47832447049751) (lf 1116994424494424216) (lf 6510338079) (lf 119856431841296)) (node (lf 2214797329) (lf 117661570236615) (lf 129758144512170) (lf 119859250413626)) (node (lf 129204361732267) (lf 113813011087502) (lf 3547567) (lf 129204361732267))) (node (node (lf 43432789811215) (lf 4094074931) (lf 119311441764505) (lf 3318163)) (node (lf 7969822186296669536392) (lf 103366643761306) (lf 63229100089443) (lf 16107372568)) (node (lf 1482925) (lf 14564270217) (lf 1990771) (lf 14362124374)) (node (lf 12684992683) (lf 123709085556881) (lf 3178789) (lf 12684992683))) (node (node (lf 97316511015049) (lf 1499191) (lf 12765570287955625000986) (lf 3457387)) (node (lf 119859250954395) (lf 103916332548252) (lf 1892455) (lf 14362001438)) (node (lf 127005875364007) (lf 1679437) (lf 136905641320661) (lf 1966181)) (node (lf 1360113478899417102) (lf 14430150867) (lf 3506479) (lf 1360113478899417102))) (node (node (lf 1466523) (lf 3825655861) (lf 6241869901) (lf 3416479)) (node (lf 10551960966121102983182) (lf 1745101) (lf 132506789404841) (lf 100067235512366)) (node (lf 11879653513) (lf 8707854109071898132620) (lf 2040049) (lf 11879653513)) (node (lf 3288670225) (lf 14832804051) (lf 3375425) (lf 3288670225)))) (node (node (node (lf 5033287691) (lf 12282405043) (lf 118761685926038) (lf 3293523)) (node (lf 118209782161559) (lf 33539064422427) (lf 6376054863) (lf 16644177936)) (node (lf 123705863938201) (lf 5436416071) (lf 1941613) (lf 16644522042)) (node (lf 128654538801323) (lf 53331750412305) (lf 3522841) (lf 128654538801323))) (node (node (lf 43433863536651) (lf 7852204085) (lf 136903762043081) (lf 3514795)) (node (lf 17044376608779) (lf 4094124085) (lf 133606435250403) (lf 102265050841116)) (node (lf 1368103) (lf 50033081278475) (lf 1666395641519816754) (lf 14630559834)) (node (lf 11879686285) (lf 132506252353681) (lf 3309861) (lf 11879686285))) (node (node (lf 6493974569610265067656) (lf 30239992635415) (lf 121510733373595) (lf 3482023)) (node (lf 121506572230797) (lf 3825606689) (lf 128108608643271) (lf 1875998)) (node (lf 1384489) (lf 7315529805) (lf 16712114393) (lf 2031845)) (node (lf 97318524510351) (lf 133605361377491) (lf 3277107) (lf 97318524510351))) (node (node (lf 10537345173) (lf 3825541145) (lf 6510321693) (lf 3359103)) (node (lf 18144022470681) (lf 56630687899719) (lf 8855486620552901755048) (lf 12214362166)) (node (lf 8560118009301034123400) (lf 43435743043599) (lf 3162371) (lf 8560118009301034123400)) (node (lf 97318524493969) (lf 16443482325) (lf 3522881) (lf 97318524493969))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbe23b7c3df0835 0xc9c1c94771865e 0x1a042d54773872e 0x3d43bbc5f70eeb) (w 0x174e33685d28ef3 0xb923bdc6810bed 0x32c07a477d8eee 0x1e0603882b48eff)) (q (w 0x1e0e02483a90725 0x17f22ffc5970bfd 0x1e162d982e70b2a 0x139a3c3c0cb0e31) (w 0x110417c4789897e 0x1e3634085d08f17 0x15d23c7c7750c71 0x1e4e2ca87918d12))) (q (q (w 0x1e5e07c87958b66 0x1e662cc867f0ae9 0x15d431c86810cfd 0x17b23cec4ad0f37) (w 0x18dc2df45ed8d02 0xbc43cfc12f0c0e 0x192e2c9864a8f43 0x5bc13647a389ba)) (q (w 0x17463bd85d08f4b 0x14023d3c34f08c1 0xf7c23047a982e6 0x1eb61b287708f57) (w 0xebc17c47af872a 0x8b413647b18752 0x1dcc18d47b38136 0x165c2da47b5872e)))) (q (q (q (w 0x1ede0cd81ea8b6b 0xaca3dcc14703a9 0x165c34547bb8456 0xb0c36547bd8aea) (w 0xb8c16186c28f7f 0x1a1634285748f83 0x4343e1c0cb01ed 0x1ebe3d783968f8b)) (q (w 0x554276817d04d5 0x1f260c481d68f8f 0x1f2e086810b0d31 0x8642db866f0bb9) (w 0x93c2ae4219825e 0xc9c19784208bbb 0x1f3e2f685f68f9b 0x13a23d6c3f50f59))) (q (q (w 0x1ddc07c47d182ae 0x19dc31d47d385ca 0x1664339463b8cea 0x18f631f863c8b33) (w 0x18623eac65f0c2d 0x1f5e2eb86198c7e 0x16aa2c8c5910bc9 0x1e3c25545998b32)) (q (w 0x19d433b85f88b57 0x1f6e2ca85f08fb3 0x16b43eec6770bdd 0x1f6e3ed86328fbf) (w 0xe423f0c3ab05f1 0x120c3f047e3862a 0x1ef63de85e88fc3 0x17523c5c4370f15))))) (q (q (q (q (w 0x17ec0ec85938b26 0x1f961d282f88bf7 0xb922f1c6810bc5 0x178c2fb47e78bfe) (w 0x179a3f5c2650fd3 0x16cc13287ed8b2a 0x189e33686268fdf 0x1fce20887f18b5e)) (q (w 0x16ba311c6810c45 0x1fb413347f58b22 0x197c34347ed8b66 0x7642eac5750baa) (w 0x17662cb85d88fef 0x18e23fcc15704e5 0x19dc33a46238c46 0x16562ca85b28ff7))) (q (q (w 0x4bc2f586710b71 0x17ae145826c8b67 0x16f410d85890bbd 0x16f630182f08b13) (w 0x163e097858f0b81 0x8f6178823d0f3d 0x170615b80770565 0x13542a4479f832a)) (q (w 0x1ffe1f0841e8ffb 0x145a400c19b0a35 0x17ec1724803897e 0x185634086148bf7) (w 0x19dc31748058c72 0x1532312c625100f 0x13dc2764809897e 0x174c2f2480b82a6)))) (q (q (q (w 0x17960ab81ea8ba7 0x15d4172877b0cfd 0x3e23bdc2cf0cff 0x16cc140480d8f0a) (w 0x30c39e42818eba 0x14ac28c45b38d8a 0x107a28cc34b032e 0x1a22295c43707ae)) (q (w 0x8a413646898c7e 0x1cf2408c09b101f 0x146a409c6c508f2 0xa9a40ac1b7038a) (w 0xa4a40bc2c90312 0xb9a149c2950266 0x19b4332429583e6 0xe5c1b283548ccb))) (q (q (w 0x1a043304819872a 0x4c409b82908cc3 0x11a41b383528d03 0x1f64171481b88ca) (w 0x207616787d98ae2 0x14ba40fc3990729 0x92c15a452f89a6 0x1f3c1524821848a)) (q (w 0x174c0ed47cf85c6 0x208e337857e8ba7 0x209609780030b6e 0x198a413c1850316) (w 0x6240ed46638cee 0x20ae19b80149053 0x17460eb85d105c9 0x15fe2c0857f0005)))))) (q (q (q (q (q (w 0x1ae22c0c1b50341 0x62437d482d84f6 0xeb417c482f8e3e 0x165e2cb85f29063) (w 0x130a2f9c14709b9 0xf8423444c3899e 0x27420e483381aa 0x354232441d8f16)) (q (w 0x195e32f8656906b 0x20de0db81bd03cd 0xa9241cc16d03cd 0x19dc32a483b842a) (w 0x20f60ff81e88cab 0x187241fc5970545 0x184230ec6030cde 0x12043f046118cde))) (q (q (w 0x21061a784688fc3 0x210e196832b02fd 0x1be4422c1f30d39 0x107c1948318908f) (w 0xc3c21048498846 0x93c14b484b8872 0x19263368648909b 0xe5a336c7a502b5)) (q (w 0x120c17c47a5862a 0x21462418460909f 0x107a429c3fb05f1 0xd9c23248558652) (w 0x1eb63d6842090af 0x10ce219843905f1 0xbe242cc131052d 0x1204427485b87ee)))) (q (q (q (w 0x217e1c4841a90bb 0x1f92430c15909d1 0x164c0eb47e58756 0x21960b7815a90c7) (w 0x180a433c66d04e5 0x180e17880031046 0x1572107c20f1049 0x8ac139482384a6)) (q (w 0x21ae11582ba90d3 0x107a260c4cf0981 0xffc2a3486d87be 0xe42437c3d908ca) (w 0x21542114871869e 0x21ce01a869290ab 0x12a22c4c589025d 0x215c23448758f1e))) (q (q (w 0x128404680f490af 0x21e6115854c90ef 0x9b243dc4e50985 0x19dc2d6487d843e) (w 0x22063cd84a890ff 0x1154441c8070d05 0x124c23888858aea 0xcec19f8602910f)) (q (w 0xcc419384ec8677 0x222625f8546867f 0x222e13187f501f1 0xaea446c2cf05c5) (w 0xcb400b488f8a26 0x104431184ac9123 0x18be43f862e8c47 0x15d243fc3c50c05))))) (q (q (q (q (w 0x224e32f86878d0e 0x1116224844505f1 0x225619e80c308b1 0xaca3c9c7930c65) (w 0x3d244bc24904a6 0x5c03348998182 0x226e18a8422802f 0x7aa44ec47108b1)) (q (w 0x1a0c2ba48399072 0x227e11585488d07 0x185a3dec7bd04c5 0x1e5407a48939126) (w 0x25c3f980f49143 0x55427b84e88fe7 0x229623888809147 0x1a0a453c16d02b5))) (q (q (w 0x19d633a88a98cee 0x1a262ba86890c51 0x1e543bf48ab8822 0x22b623f88808f2b) (w 0x107a304c60905e1 0x1cc20f48af8142 0x1be62bb86f89163 0x22aa314c63f0c51)) (q (w 0x165c34548ab812e 0x2232154c5750552 0x17a2459c6410bfe 0x48c25945e98c02) (w 0x22de18d8390916b 0x3d20adc15b04d5 0x1d413648b9812e 0x22f618b84e69177)))) (q (q (q (w 0x1ea627387a909dd 0xa9c2f7c8a90bdd 0x22fe12982b49153 0x13fa428c34d10a1) (w 0x153c2b844ff82e6 0x230e06584589183 0x1182303c60705e1 0x9242ae48c5869a)) (q (w 0x13ca463c5470a9a 0x58e26c84dd02c6 0x3da3cdc79b0955 0x185e30b865f0b62) (w 0x18ca30ec61d05e1 0x25c13146338c7e 0x17be2f782a49193 0x1452459c8b30951))) (q (q (w 0x220c22b48cb86a2 0xc041c048838aea 0x233e18a841a919b 0x156a468c03701ed) (w 0x13542ee455b89aa 0x157626a855c8bbb 0x14c2280c4d10a01 0x134c296453189a6)) (q (w 0x208e1ff88228a5b 0xc320c8c1290321 0xbac1a3430d85d2 0xd161758344868f) (w 0x13ca0c9c1290325 0x13342aa44c98992 0x86e095821a89e7 0x149210bc12b042d))))))) (q (q (q (q (q (q (w 0xbb41e845258996 0xf3617683cc87a3 0x63a1e7c2ed079d 0x49c0a7418f8252) (w 0x536093814c829f 0xc22185c2e90615 0x4b425d430985d2 0x12e609684b88977)) (q (w 0x14aa25ec12d0979 0x12743bf452b813a 0x1dfe249889c8aab 0x8623e2c4970f89) (w 0x1bd414042198256 0x209e09488268503 0xcea24ac4950c45 0x124c452433b85d6))) (q (q (w 0x21fe176887e8c47 0xa2c5c58b0005 0x160c001458d8b1a 0x16162c280028b07) (w 0x4ba001c5870005 0x16e409745878b6e 0x16e62dd812e8b6f 0x6ca097c5bf025d)) (q (w 0x181417841b38b9e 0x15d6345857485e3 0x6ca2d3c6770b4d 0x18fc2d441b38cbe) (w 0x167e300859e8b53 0x182a2ddc66f0c85 0x19bc2e145bf8cde 0x172633785c88b87)))) (q (q (q (w 0x16da2c1c6710b05 0x19c417845b78ce2 0x1616335858485e3 0xa2dcc66b0b71) (w 0x18dc2d140038cba 0x173e31b861e8b47 0x181a2c5c6370b15 0x17d42d246018c6e)) (q (w 0x16362fa858c8b4b 0x12e225dc2ef0975 0xbbc25e44b985de 0x12ee26384ba897b) (w 0x12f225cc4c70971 0x133c26244bd898e 0x135626a8822898b 0x22aa2fac4a11171))) (q (q (w 0x3cc1c346058942 0x189c3ea845b0826 0x1a0c3428687100e 0x182e19e88cc8c0f) (w 0x152230fc2c305c5 0xc943d0463780f6 0x190e03a88668c7f 0x67a32ec1b705b5)) (q (w 0x197e15d82b5036e 0x1e642fb466b80f2 0x19c62c585e08cdf 0x19de16180c10549) (w 0x17d2345c349116d 0xfe42a647a18186 0x185c1c348238a92 0x22761aa83908c2f))))) (q (q (q (q (w 0x229607c80950b19 0x180a455c2cd0b1d 0x225245cc30305fa 0x19bc17348cd88f2) (w 0x224e449838291a7 0x188246ac1ed05c9 0xf0c2a548d78b1a 0x236e3c9845891b3)) (q (w 0x103c05e83c308c9 0x237e1f1842291bb 0xb8a33ac6750ae1 0x1f541c3466f8cde) (w 0x238e29d857091c3 0x1474472c1bb0a61 0x23a6043842091cf 0x23ae18182fd0675))) (q (q (w 0x6c429286010cb5 0x1194038841e8cb7 0x23be106853e91db 0x23c62c6860f0615) (w 0x19fa479c3c3083d 0x1ec32148f5858a 0x23de17d84228c87 0xf3a442c33d1109)) (q (w 0x1d420d43cf8c3a 0x149247cc4210c3b 0x13d427345258cb2 0x23ee25f86598626) (w 0x231a47ec2cd025d 0x12fc28a48c7897e 0xd741ad838091ff 0x240e12d82169203)))) (q (q (q (w 0x2416293834d0a29 0x23b2483c0d108c9 0x18ec254490987be 0x5fa485c5710c77) (w 0xcac274490d8022 0x94c2ae490f89de 0x16ae2d580f49223 0x119a489c5f705cd)) (q (w 0xd34428891580f2 0x25420948518906 0xcee04a833a922f 0x19aa48cc3010819) (w 0x21c479466b80f6 0x2476115826a9237 0x247e05c80690175 0xbe2490c1810545))) (q (q (w 0x2392491c489090e 0x239628a851d06e6 0x6462dc85cb0321 0xbe2492c5270a29) (w 0x139a493c43f086a 0xca445e44f989f2 0x111c17c48bd89ce 0xdb43b84447889a)) (q (w 0x2454230444d87f6 0x24a616282e28ee3 0x24ae21084e304e1 0x14f2496c2c505c9) (w 0x9ca497c6850cca 0x94c2ad49318452 0x24d619c845a9267 0x159e2b384e104e1)))))) (q (q (q (q (q (w 0x1a2634483cb1231 0x246611581990565 0xbe249bc3e50a99 0x8ac15a493986da) (w 0x1564112854a9277 0x1be637c86fa927b 0x56a31bc6370a8d 0x23943b8415b8456)) (q (w 0x250618a84e6927f 0x250e1c88329116d 0xbe24a2c3f50f4d 0x6ec0ce49478696) (w 0x7e42db85da9293 0x16f4308834483f3 0x176e1a7893e868b 0x14fa308c92308cd))) (q (q (w 0xc2a49fc5530422 0x252e207840d001e 0x233c18a80750841 0x253e18788f8929b) (w 0x24924a2c3fb1289 0x14ac17c49258696 0xd3c48a87a692a3 0x206040807c922b)) (q (w 0x3e24a9c09d083d 0x8d410c4955812e 0x256619c839292af 0x13ce300866909e5) (w 0x13ca334c36710a5 0x22ba1f7c24307de 0x155c2a348af87c6 0x15cc1f7856c8aaf)))) (q (q (q (w 0xf9406a846887df 0x20c61d3883092b7 0x22724aec3550fc5 0x8bc15d495f861e) (w 0x216e1b3885a92c3 0x12d44b1c1810a1d 0x108c1c7846292cb 0x25a617d881e92cf)) (q (w 0x233a4b5c3e5120d 0x1c444d496d80ea 0xcd43d4496f80f2 0xc4427c47a989ce) (w 0xdbe1b782f889f3 0x10324b8c3cb081d 0xf8c20d49738796 0x8bc15a4975861e))) (q (q (w 0x1154312841292ef 0x1f6e3ed82a692f3 0x992445c08b1115 0x5e4280497b8bd2) (w 0x4dc298497d866a 0xfc411e497f8aba 0x36c0b281ad06c2 0x43436841ad81ba)) (q (w 0xfc621e8420847b 0x1af2459c47f1165 0x66c15d4981859e 0x261625f851c9307) (w 0x15c24c3c0c70b19 0x262616582e3047e 0x262e0f781f10b0d 0xbe24c6c0c90b15))))) (q (q (q (q (w 0x4ba245c48d0916 0x1e0a4c7c1ef03e2 0x91c15d49918696 0xfd42a34993856e) (w 0x66c15b499587fa 0x266625f8994932f 0x266e41c815d03d5 0x213a4cec53710f5)) (q (w 0x16040f5484f87f6 0x54c274458183d2 0x116c312840c933f 0x145c1b483508c4b) (w 0x22424d1c51d1343 0x2246030806302ee 0x2696075806b01d9 0x239a4d3c17302b9))) (q (q (w 0xbe2473c8ff097e 0x12fc4cc88bd066a 0x26a61178936917b 0x26ae11285590a91) (w 0xbe24d6c15303c9 0x15dc37449af8622 0xbe41fd84649363 0x26d609f81d89367)) (q (w 0xe424dbc9b10dc9 0x17644da49b9875a 0x26544588822936b 0x26ee2bb874c932b) (w 0x125c4dec5770ea1 0x26dc24b874d136e 0x27062ec81d6937f 0x6f44e1c24705b5)))) (q (q (q (w 0x1fae3f582e6938b 0x11a423383f71271 0x1eb41ca4939864e 0x271e291856e8f5b) (w 0x15324e4c3e11091 0x69c41249cb87be 0x215c19489b2834f 0x26ca4e6c423083e)) (q (w 0x55c13849b390ae 0x1fae13d87ea939f 0x139c277817302b1 0x274e1da869893a3) (w 0x252628e89490a29 0xe4a4eac31509dd 0xbe249cc3971272 0xc544e849d78626))) (q (q (w 0x5240a1882493b3 0x276e2e485868287 0x7524eec6630a81 0x85413049df8bb2) (w 0x13444a0875493c3 0x1eb444d4755899e 0x1eba3d2c3150f4a 0x20921fac3f5082a)) (q (w 0x13b2177c2ef098e 0x178c13047ad862a 0x71429849e38bee 0x107c18989b293cb) (w 0x1f344af49b38846 0x7cc49647cd85e6 0x25661cc895892bf 0x152a4f3c1470e91)))))))) (q (q (q (q (q (q (q (w 0x4fc0ea49e980ea 0x27b6195831a93d7 0x20924f7c3290635 0x1472012c025004e) (w 0x1a42013c51706d2 0x1a5201cc039008a 0x27c601c86d5006a 0x76a4f9c3010709)) (q (w 0x1143cb49f58baa 0x279e4f3870693ef 0x1b2a4fcc2cf0d89 0x27ee38d86e50182) (w 0xe1a4fec5290a2d 0x27fe39787610602 0x9c28b89e5056d 0x20fe41f857493cb))) (q (q (w 0x162c2e64a01858a 0x1b7c09e418f831e 0x152441185dc9407 0x281e03d8468940b) (w 0x13ba504c90f062d 0x92c1594a0b897e 0x283e03c854a941b 0x28460ba816f03c9)) (q (w 0x284e0f581970b01 0x28560ca8837056d 0x1cba506c2451419 0xf8c4244a17873e) (w 0xbec47086309433 0x11fc361463188aa 0x12dc38648e188e2 0x268e0cd89a29437)))) (q (q (q (w 0x236250ec19b0a39 0xbd424748d98a9e 0x23844094a1f85e6 0x238650789769027) (w 0x283e1db83bb05f1 0x2842510c19713f9 0x2ca511c1310342 0x8d44814a258026)) (q (w 0x126c19e88929207 0x289e19e86d89127 0xbe2514c33d08b1 0x34c23243bd877a) (w 0x28b618c88f89457 0x1e22517c1890a15 0x13a2518c3350652 0x14044304a3389f6))) (q (q (w 0x28d6098819710c3 0xd423ebc7d703b1 0x13d417c4a3785ee 0xd3c1c94a398a4e) (w 0xecc02483929477 0xb5c09b82d8947b 0x46413d88d285af 0x12dc3d1868685b3)) (q (w 0x234e1e589788f47 0x1402062c0c511b5 0x10ac3a848db8662 0x15324bcc73b0d72) (w 0x1cc1354a3f8982 0x27c2521c2711483 0x7a24f8c3b1077e 0x1dca522c17902e6))))) (q (q (q (q (w 0xad2523c2f306aa 0x1cc15a4a498446 0x11ac23288129497 0x293e1968014949b) (w 0x1f2c348811b0db5 0x294604180ba8f97 0x2942529c0450e01 0x213a52ac447051a)) (q (w 0xffc49944398872 0x13fe26884fe909f 0x25c2461c49d1185 0x126c44a49718932) (w 0x182e24d860a912b 0x2332468c4a311a1 0x12743e148cd8936 0x255625089548f87))) (q (q (w 0xbba52bc4970f21 0x134c51c42ef825a 0xf3e17683ce89a7 0xd12279c4cd09e5) (w 0x126c34442eb85d6 0x63e094818e868b 0x1a2a344c13b14a9 0x1264312468b85e6)) (q (w 0x50e09381428c4b 0x181a452c4a11149 0x12644b946078946 0x253e21f894e92e7) (w 0x2212470c22f11c1 0x126446948858936 0x16142cd80468933 0x166e22f8354808f)))) (q (q (q (w 0x234e411855d0a91 0x1e2251cc46b08c9 0x12dc26d4a55862e 0x296e27189a694b3) (w 0x153252ec24704d9 0x291c18d4a5f80f2 0x13a4487850094c3 0x145c013853094c7)) (q (w 0x299e3af813c94cb 0x1cd2504ca0909dd 0x1cd63a7873d12e2 0x1702534c33d0a1d) (w 0xda42974a6b8336 0x29be04f826c94db 0x14f2538c22b1409 0x133c09e453d8796))) (q (q (w 0x29d610e813c94e7 0x1d1a1fcc3f90ab5 0xad253bc6cd08f2 0x151a503c0d5140e) (w 0x2242c64a7987be 0x29f6069846694f7 0xada53fc1550985 0x2a0615d8a7505a6)) (q (w 0x107c211832910a5 0x2a1603882ba9507 0x2a1e53281c10a2d 0x9aa544c0a104d9) (w 0xf0c51c4a8b82ae 0x115c46c85709473 0x2a3651c854091b3 0x98a547c3010da9)))))) (q (q (q (q (q (w 0x28445394263842a 0x22fc44f4a91941a 0x2a4e2bd89be917f 0x2a5620d845d0721) (w 0x9c254bc66b0a95 0x3043614a9982a2 0x22c3554a9b8196 0x23438146ab812e)) (q (w 0x1aca355c6ab0d4e 0x15d2381c1470116 0x51c3b149df93be 0xf7c4e64a9d8e26) (w 0x185e2518616939b 0x2a7e1808045070d 0x1fb2550c09704c9 0x144c43c47ed812e))) (q (q (w 0x3544ad83e50576 0x29c42b0889e9547 0x2a961da8534913f 0x2a9e13d810705c5) (w 0x2aa611689e904d9 0x14c24f4c07313d1 0x18a439a437586ea 0xccc02c80148e6b)) (q (w 0x2aae0ba82088667 0x18c03081770411 0x2ab6115854a82ef 0x2162458c07b1161) (w 0x1f6c22c4859826e 0x2abe23d86008fb7 0x1702455c2cb1155 0x66c28b8a65038a)))) (q (q (q (w 0x24862cb89209563 0x64a559c07510f1 0x11ec3044ab5803a 0x2ad40ec447b88fa) (w 0x11f45574ab583aa 0x55c52089ce955f 0x2ade27b899e9483 0x20d2524c0cf1491)) (q (w 0x195c2854ab987ca 0x1ce42bb873a9577 0x2afe063857e957b 0x12fc519c1531465) (w 0x14962dc85249583 0x16e624b810d0cdd 0x149e293834d0a35 0x23663fd880711b1))) (q (q (w 0x4ba561c02f03d1 0x4fc0f14aaf955e 0x2b16049857e83c7 0x180a563c0130915) (w 0x641f98007064a 0x12a4255857106c2 0x37406d80f701ea 0x16a42ca863d0ce6)) (q (w 0x11fc15285f10bda 0x6624b82c90182 0x132206dc2150bdd 0xd8626d84dd0646) (w 0x20fa1f9cabf0b0d 0xec2c545ed8312 0x60c0ea45f18082 0x20fe35586d68307))))) (q (q (q (q (w 0x2822564ca0504d9 0x65c28d4acb897e 0xbc43168430959b 0x6d40e0851a85e3) (w 0xef61dc83bc8863 0xa8a316c1890545 0x21c2aa4acf92ae 0x2b4e014806295a3)) (q (w 0x143a56ac4b70a85 0x2b5e25b86830caa 0x3dc3cb800d157d 0x1e442ca804503b6) (w 0xd8256cc6870b26 0x2b762c78adb8ca6 0x2b7e123824b04d5 0x290a570c5f1131d))) (q (q (w 0xa0c5284ae382a2 0x86e338821a95cb 0x2a82338c4710e8d 0x197415d47f58fea) (w 0x1684066465d856a 0xd7c2b945a18b0a 0x2b9e13b898f0c02 0xf4406685a50c41)) (q (w 0xba417684128b4b 0x2ba62ca8a568c43 0x744575c1e90df1 0x2bb60f6802f027e) (w 0x15d210dc12b0435 0x7dc17349c19382 0x11c42b84aef84f2 0x2bce18085f295e3)))) (q (q (q (w 0xaea57ac2770b0d 0x270e0cd82b71386 0xbf4214839d0929 0x2bde01081da892b) (w 0x1a7257cc02f12a9 0x10241c24afb942e 0x1e443ce87970c32 0x13b627d84ec95fb)) (q (w 0xa5257fc0411319 0x19d2580c7990bee 0x7ec0f3467588e2 0x1b42582c1951607) (w 0x20b43894a5394a6 0x2c2637785a0960f 0x100c35580910d45 0x27f60cc89fc9617))) (q (q (w 0x234586c04501f1 0x7fc0a881e8961f 0x1e8423988749623 0x18cc20384568f43) (w 0x251e4a3851490eb 0xa523fbc1470fed 0x21d4450429584ea 0x103a43ac8810f22)) (q (w 0x2204450862908a6 0x11c434b44538f22 0x2c4e16786ca8d2f 0x1b2c58ac0c30e85) (w 0x26d64da8270962f 0x27ca43ac0cb10e9 0x26d23ebc1470fae 0x26d63cb8575010e))))))) (q (q (q (q (q (q (w 0x1f0a58cc1551485 0x23d44548595039e 0x2c6e06582c50f22 0x2ba407b829f1381) (w 0x26d42fb82949383 0x29fc52142958f32 0x4fc13a8270936b 0x2ba614f81d694ff)) (q (w 0x29fe0ec8a7f05cd 0x1cce39980970e09 0x15b42b8835f0cb5 0x196e3f48aa08adb) (w 0x1162569c20515a5 0x1a0c3cd880706b2 0x2c4c1714b1d88de 0x2c8615e81c8963f))) (q (q (w 0x39a591c0cb0df9 0xd414a4b258056 0x121c04280e6852b 0x1d1c2388874810b) (w 0x20be4178766964f 0x2624e0c10d1381 0x49c0ed40998b3a 0x20c05a459d8252)) (q (w 0x3dc14f8ad89653 0x295c4e085951316 0xa7e15f8045021a 0x99a14ac1f30529) (w 0x14a40e445d38ba6 0x13720e4c0290332 0x742c549c1896a 0xb4c1688a0295b3)))) (q (q (q (w 0x10a41ce879c9657 0xb540e180e6965b 0x2cc61e38602965f 0x116a44ac4731129) (w 0x4f21a1c0c90686 0x30440b4b33836a 0x205e38f86cd0dd2 0x2cd638d81890ec9)) (q (w 0x1e8259bc1031131 0x46435b47a18206 0x43408c86a29673 0x10ac04684529677) (w 0x42408186a088a7 0x1a8c08886ba967b 0x1d6409e4111967a 0x2cfe1808760967b))) (q (q (w 0x1b2a5a0c47f0d99 0x189c46e4b4388fe 0x237604686851142 0x23725a2c34f1291) (w 0x10ac084888108d6 0x2d1e272842291bb 0x113a5a4c7a90841 0x205c3b34b4b85ee)) (q (w 0x1d7400c86cc969b 0x2d3e38f87250dea 0x2d2618a87551691 0xc543aa87a912d9) (w 0x135c5a447a989ae 0x1afc061871692db 0x21f604d887c9693 0x27c537806d0169))))) (q (q (q (q (w 0x1b340818b4e94df 0x1adc2158738969f 0x166e1b3859a8857 0x29220e3c1c706e9) (w 0x95c585437585a2 0x27ce24f89f29617 0xd0a59bc497166d 0x1cc3c04343893a)) (q (w 0x2a7e24f8a9e8f03 0x2a8a45fc21d117d 0x8140e44aa3845e 0x8161258a5c8393) (w 0x149252ec22f152d 0x127c58745258996 0x1fce25087f2893f 0x1e82390c7211611))) (q (q (w 0x125c2d547a18926 0x660818018892f 0x27da081c12b041d 0xb4c0e4420f8946) (w 0x126e24d8a288393 0x22ca249c4930ce9 0x2a3c37045ab822a 0x22ce04688988ceb)) (q (w 0x27de37280ff0d95 0x1b2a514c1c514c9 0x1c6c35b86e51166 0x27dc35b48b38e72) (w 0x3fe07f86c493ef 0x25b2474c2fb11d1 0x109447947a98f52 0x25b61148a8891e7)))) (q (q (q (w 0x2a22532c1950279 0x2843ff4a8f845a 0x130445f88d28fff 0x8ac3368868917f) (w 0x2c260508866952f 0x21944984b0f8452 0x1b92432c09b1022 0x18ec5784b51821a)) (q (w 0x1ec139463b88e2 0x1296252857c96a7 0x19b6114866d1261 0x2c25aac2290569) (w 0x24c25abc07f023a 0x4740724b598142 0x2d7611482ba96b7 0x43435d4b5f8336))) (q (q (w 0x43436a4115822a 0x2d8e08686e096c3 0x20ae05a882b0161 0x1825b2c0cf0229) (w 0x1c56c4b678026 0x8b449b4ad9825e 0x22044798456926f 0xa5a479c7910c66)) (q (w 0x1f40a8824d015a 0xf8c54788af04e6 0x1ba2056c0a1045a 0x4b42a1424d821a) (w 0xf2c56a4b698256 0xaec0cd88be95ab 0x221437148bf8456 0x5440f24b6b8daa)))))) (q (q (q (q (q (w 0xa0c1364b6d8402 0x22ee03d88ba96df 0x23ca5b8c8310721 0x1dc52f48f388e2) (w 0x1b8c24d86d494bf 0x2dd625b8a6896e7 0x1bea5bbc3b50729 0x2dda4afc71f12be)) (q (w 0x104c398802f05f6 0x1e44314820f0f2e 0x2dee58d871e96f3 0x8fc10983c70a81) (w 0x229414083590c12 0x23454f8afd165a 0x18643ae87250dea 0x2c3402286850cca))) (q (q (w 0x24d22a0c7910b2a 0x24d639d87b50796 0xf2c5bc80870cd9 0x2c3c14a873b0d3e) (w 0x1db4374810d094a 0x4343a38b7b0df6 0x1ae214ac6fb0dd2 0x2c3c39d88dd10ca)) (q (w 0x2a9246ec2950dd2 0x27b40eb8aa583da 0x147c3da8391005e 0x12dc56b8a2f0672) (w 0x1d8c37d8767105e 0x27b61da871f0eda 0xc3c2318923102d 0xf8428784230672)))) (q (q (q (w 0x20bc4f684b70142 0x130c3af8b450ece 0x15d42cb85d90eda 0x1d8c37d86830caa) (w 0x15044e48abc902f 0x21c063816503de 0x83c07b85b90cfe 0x205c3988045053e)) (q (w 0x237438f895f0d3e 0x1e443cc85950bee 0x1c9437a84a504ae 0x1bec374810d0eba) (w 0xa5614a876d0ec6 0x219439d84530d71 0x2c9c39d429f961e 0x8b4584810d08a7))) (q (q (w 0xa543a3829f0e3e 0x2a7a14fc6e9021a 0x1d8c39d87910c32 0x205e05089cc8a83) (w 0xce41a787310a82 0xf942a684690982 0x1bec14a822d053e 0x245a14ac6e90ebe)) (q (w 0x85c2ef8003060e 0x19941a185430472 0x1a1449786290c66 0x2d7c3b384b70f22) (w 0x1c9437a82570532 0xbc49a40038796 0x32c2ca86330f8a 0x1cec001871f14ae))))) (q (q (q (q (w 0x1db414a86e90ec6 0x7841fa40038e8e 0xbec15884230842 0x4fc2dc87a3057a) (w 0x25b4498876704ea 0x2843af822916be 0x28408688f2842f 0xc10b871f0196)) (q (w 0x1d1c3b182950eda 0xcec20940038dd2 0x2cb418084270c0e 0x1e4431483cb068a) (w 0x2d54162871e842f 0x22ec13a85b9057a 0x85c39d80a11092 0x1bd43b680030e62))) (q (q (w 0x1ba408687630eba 0x114c38f40038e8e 0x43400188bf015a 0x24e2001c2950dd2) (w 0x2a4c37240ad869e 0x1b9210bcabd0942 0x1f1a11ccabd0942 0x1d6421942958456)) (q (w 0x128c397429f937e 0x41c35442b18dca 0x7ac0ba8a648677 0xb3c35f43f583d2) (w 0x1b9424e874288a7 0x1286162862c893b 0x118220ac4150721 0x1d6417c44a390be)))) (q (q (q (w 0xda61b487708a83 0x237a2dcc0a11391 0xf8441a45df8142 0xac654982b08df7) (w 0x10ca24eca930939 0x26fc3ac87c58692 0x1f1c20a84608f8f 0x23b220ac2b11526)) (q (w 0x105610b841507c2 0x128c1e987590fc9 0x10541d283b1053e 0x8e214fc9bf0562) (w 0xac44df84150762 0x20fa11cc49d053e 0xc3c2a0429f9616 0x120c2bd84af152a))) (q (q (w 0x8e415889bf0902 0x26fc25882388563 0x85e24e82170562 0x1dba11cc1bf0059) (w 0x153c3ec42b193ae 0x10561aa8396874b 0x1a3a24ec2170f31 0x1b62251c10b0202)) (q (w 0x2d8439444b196d6 0x1a3e086874a8a83 0x1b623ccc1070d5d 0x1a3c37147c7821a) (w 0x1f6610b88f48d1f 0x126c3c9c2170f25 0x1b6408086c2907f 0x1a8608386a090bf))))))))) (q (q (q (q (q (q (q (q (w 0x1de2432c2171101 0x1de610b8aa70116 0x220610b814713e9 0x234a3e3c7c70e79) (w 0x1e6a45fc13b099e 0x404350479b842e 0x1b5408586948d43 0x1b1408086da8d2b)) (q (w 0x80c0f44115822a 0x1fc04e80b291bb 0x19fe10b867e91bf 0x1aea337c2170cdd) (w 0x43e35086a3021e 0x1a8636581010dc9 0x1d0a476c2751481 0x9ec38848f38af6))) (q (q (w 0x11444048f58d6e 0x8961128a64922f 0x1b4a2eac2170ba9 0x89415a46d3821a) (w 0x2841394225856e 0x10841e18630926b 0x18c62128217083e 0x1c624afc0cf1275)) (q (w 0x15ec3a846d38da6 0x25da4dfc24d0e33 0xcf43b249c9819e 0x13b60a984ec93af) (w 0x275e10b89d7070d 0x1c0e0a387030dc1 0xfde1fb83ff1559 0x1c42468c10b11a1)))) (q (q (q (w 0x1b924f6c761028e 0x245e3b08711122e 0x2c32342c2170d09 0x1a423f7c2170fde) (w 0x44e25186bb0226 0x1c1a126c24d0ea1 0x85c441423d847a 0x9d410687ce8947)) (q (w 0x1f3e0ab89cf04e6 0x3e207ac21701e9 0x85c20640f9842e 0x12b610b84ac881b) (w 0x3da254c2170951 0x85c07d40f7842e 0x116610b845881f7 0x115222bc21708ad))) (q (q (w 0x85c2554455842e 0x104610b84108957 0x103a209c2170825 0x85c22d440f842e) (w 0xe0e10b838288b7 0xe021c2c2170709 0x85c1c34381842e 0x1f4e10b87d2870f)) (q (w 0x20323cbc2170f2d 0x85c3bd480d842e 0x220e10b88988ef7 0x15d23dec2170f79) (w 0x85c3414575842e 0x1e4610b87908d07 0xaa2343c2170d0d 0x85c45042a9842e))))) (q (q (q (q (w 0x228610b89009133 0x27fa480c2171295 0x85c3ce494b842e 0x27d610b8a008f3b) (w 0x1e8a062c2170189 0x85c49747a3842e 0xb6610b82d8925f 0x1f6a2f7c2170bdd)) (q (w 0x85c2f647db842e 0x236610b88d88bdb 0x277a4ffc21715ad 0x85c43a49df842e) (w 0x1fde10b87f690eb 0x16aa3ebc2170fad 0x85c58e45ab842e 0x22a610b88a89403))) (q (q (w 0x2c6a310c2170c41 0x85c4454a57842e 0x36e10b80da9117 0x22b2459c2171165) (w 0x85c58048ad842e 0x18ee10b863a94cb 0x1e52485c2171215 0x85c5864795842e)) (q (w 0xe10b80029527 0x1be210bc7931199 0x18a4208479383ce 0x1aac14f86d0919b) (w 0x18dc2ac813c853f 0x1fc63f884128d57 0x115a54ac3010825 0x79254fc5ad100e)))) (q (q (q (w 0x4fc1b049a7934e 0x2bf601b80f895af 0xe12580c3490fc5 0x1e3c25548e991d2) (w 0x10b421786088f1f 0x2c2e52086f89613 0x12aa586c21f1511 0xfe258dc39b08de)) (q (w 0x926136841f0492 0x2a021fcc0c101ed 0xfa43014b1d81a6 0x340b081a687d3) (w 0x3dc0ec81d70042 0x8ec2da85d901f2 0x8ee1f0889a834f 0x75c00680210b19))) (q (q (w 0x1e3454980f703b2 0x24320ebc0450eea 0x24360aa84f7050e 0x2122402c8050955) (w 0x9d42d54b278c86 0xb9c0d382e48b57 0x176453f41a78bfe 0x9242b44a7f8bfe)) (q (w 0xcac27f82708493 0x110c14584210492 0x13fe08686e68657 0x19a596c44d0175) (w 0x15d25b0c0b3089a 0x2de607d8b6b8b6a 0x1da2199c3330165 0x13fe27f874f0af6)))))) (q (q (q (q (q (w 0x1a0a3a7c49d0bed 0x2ac0334b7b8ff6 0x12cc222802b01ce 0x2dfe0f6867e96fb) (w 0x2e060768063057a 0x19fa154c1890551 0x21ec1ca4b83857a 0x66c02481eb0a2e)) (q (w 0xcbc194887090f7 0x19863308542865f 0x116a542c2291509 0x1d440d4b85900e) (w 0x198431c4b8781aa 0x2e262b0854a8cc3 0x13ba5c5c28904d9 0xf2c2514b8d82ae))) (q (q (w 0xe061cc8380971f 0x1d9a5c8c3cb08b5 0x80437c4b93896e 0x2e5e317845a972b) (w 0x2e6630d85b501ed 0x2e6e147828d0279 0x1be25cec7df0be9 0x41c24f4b9f83d6)) (q (w 0x2e665cc83829743 0x2e5e0658b970f85 0x115a489c49d1225 0x126438b4ba38796) (w 0xf2c20944998e3a 0x2e9e05e8898974b 0x1de25d4c2751225 0x16ce38386af0b66)))) (q (q (q (w 0x12aa3bcc6650d09 0x18a43c84bab88d6 0x12dc3bc8542975b 0x2ebe10a87bc8ef3) (w 0x2c0a5d8c47911b1 0x41c43b4b03832e 0x2ece5d6841290ef 0xe1a5dac0971131)) (q (w 0x3ee30c80fb0816 0x180a4eec9dd0d05 0x201c23b84750686 0x1a0c442830305fa) (w 0x24ba17ec33d0c0e 0x143a181c4cd098e 0xbf223bc129025a 0xf2c303830305d2))) (q (q (w 0xcf4341865508ee 0xbf63ea868685d3 0x2c92181c2750cdd 0x11c42544607891a) (w 0xac1dc8066976f 0x2ee603f80e68773 0x11ac5ddc42510c9 0x2efe03c893c977b)) (q (w 0x7925e0c6570d0d 0x192c3434bc382ba 0x2fe05f8ac4978b 0xe4c1ca8349135d) (w 0x8dc2c449af8f62 0x2f1e1cc879c846f 0x3da3a7c74f1119 0xd3453e4bc996d6))))) (q (q (q (q (w 0x2f36238879a9797 0x2f3e16982d10279 0x2f461e5833d08b5 0x2f4e38287010e1e) (w 0x1b643718bd10dcd 0x2dec2b94bd18daa 0x148c290863e97ab 0x15cc3cd88650aa2)) (q (w 0x18fe24e86730ae2 0x7400381871049 0x165444c80f7054e 0x1e34187dd0f22) (w 0x7621384290c11 0x1a0a153c2fd0c15 0x11fc3cd460b8fba 0x2336466879097af))) (q (q (w 0x9044124bd98602 0x2940b380050356 0x1607c80a705ce 0x16f2052c2c517a9) (w 0x19a2053c3a10746 0x59e1c983950652 0x1d32120c4b70ec1 0x40430f43a3821a)) (q (w 0x2f56252874c8c3f 0x29d459e824b04d9 0x1d3a5edc1510eb2 0x1b94080826d04ea) (w 0x2f6c16986cb055a 0x1d34526863e855b 0x14fc2bc83c30aa6 0x9b4106876b0a86)))) (q (q (q (w 0x136c171816904ea 0x1dec32486650bfe 0x1d9425b86850aea 0x4fc3ab86f30e46) (w 0x1da436582bd0ec2 0x21ac26185170d42 0x7140db82d3055a 0xab63cf815717b6)) (q (w 0x2cf440782850ed5 0x19fa156c151055a 0x41c372463f8216 0xa0c1438b3c8e9f) (w 0xab61568930949b 0x2cf2002c00505c5 0x2f6e3b582850512 0xab45ed81951509))) (q (q (w 0x1d4260887897b7 0x2f760cd891d02ae 0x1b2a5efc2e90e85 0x5442158bcf115a) (w 0x1cc525826b0136 0x2f45ed82ad0eb2 0x15e43a6810d1132 0x1dac15680870806)) (q (w 0x1b9415680a10e72 0x2df4563806484d7 0x1c6c16287da855b 0x2b944cd83750302) (w 0x121400983110e86 0x1114259846b0916 0x7ec59e80830c0e 0xe5419c82ad03fe))))))) (q (q (q (q (q (q (w 0x1b2c1d98a3d0092 0x41c080869d0d6e 0xab63ac80fd0216 0x294406588210e35) (w 0x122c24280130e86 0x20c30384450966 0x2cf408082ad0d96 0x182156c3b30dca)) (q (w 0x1f6e1b38013005a 0x292e05a824500f9 0x292c054807304a9 0xc6c444887b05ae) (w 0x1241ca83550a56 0x1b2623c86c885af 0x2d2287cbc10a1d 0x26440cd8445141a))) (q (q (w 0x15344b2889690f7 0x116427f86c90a96 0x189431986570796 0x10f455e87910d0e) (w 0x21ec2cd84b3084a 0x4f403b806b00f2 0xce442f80d700e2 0x1241ca82fb147a)) (q (w 0x12ca312c3b3017a 0x117c1a486c9888a 0x104439986d892cb 0x13fc5d6899192e6) (w 0x94c43e80790a96 0x18407680af048e 0x10f42228abd0056 0xe5417d8425095e)))) (q (q (q (w 0xecc51e89650092 0x2d9c24540ed8106 0x3b425980df81be 0xab44b28625027a) (w 0x3b60248a3d0766 0x35c038806b10f5 0x12cc2cd813d01be 0x37e1d98049147a)) (q (w 0x2602156c7f30dd1 0x21f4156867f1702 0x2af405780ab027a 0x11140b3836b00c2) (w 0x37c212843d0896 0xe5417d8a3d017a 0x37e07683b30092 0x1ba20b3c77b0d79))) (q (q (w 0x181c0b3c1670c0a 0x2bc055813d10fa 0x11141b58061157a 0x28f4212843d0896) (w 0xecc024839505f6 0x182055c0df01da 0x216c1ff840105ae 0x1243ed848f005a)) (q (w 0x2ea4528402d86ce 0x14c4016848b0026 0x2ac2598367027a 0x3b41d98a3d01be) (w 0x7b40ff81fb0406 0x12143ed885c805b 0xecc1a484450966 0x28f402481fb005a))))) (q (q (q (q (w 0x112c2128166805b 0x4fc2ea81d88157 0x112c3b540af84e6 0xb0c17040df8af6) (w 0x230c35f40ed8932 0x1d120b3c6bb0d86 0x1f02156c54308aa 0x1c7216bc71710be)) (q (w 0x101c16b8973018a 0x1f410680ed055a 0x18a406b82750152 0x12742fb86850cca) (w 0x2a63c8863302ce 0xb0c062885f0cfd 0x2a405a80870932 0x12d43c8863302ce))) (q (q (w 0x6d40de85170b82 0x8e40bb80610382 0x14ac55e831b1112 0x216c17c83ff0802) (w 0x11ac19c81ed0916 0xbec259836706aa 0x2ec0df8aaa8153 0x287c009807f00c2)) (q (w 0x15ec016838f0152 0x2a61d980df0966 0x2cc555809b0d01 0x1fc24740c58176) (w 0xe5402b80c50802 0x12cc2bc83670152 0xb41d980df0af6 0x31403680ae8153)))) (q (q (q (w 0x2aac34086f90136 0x4c030891f005e 0x15e4242885d0472 0xd24222857b0966) (w 0xb40f683b30152 0x9cc03b84688153 0x1a04453809b0c86 0x217448f83111556)) (q (w 0x1dc42bd8579095e 0xecc1c9839100ae 0x181a06bc0a9005a 0x2aac5ab807f00e2) (w 0x12cc22283770382 0x12bc03f80c481bf 0xe4c02b805301be 0xb41d985790af6))) (q (q (w 0x2bc34040df8152 0x1a403680b91556 0x15e40f684af018a 0x13fa057c6f90af6) (w 0x1e4405586291322 0x12fc4da843d084a 0x2aac296816d09d2 0x27bc1bb81c10412)) (q (w 0x10f4222897d157a 0x14c17d80af0966 0xe4c1c8802f00ae 0x7b41d9857b0af2) (w 0x37c06b80a9005a 0x14e08086cc805b 0x15e3a180cb0e35 0x1d42054c9830df1)))))) (q (q (q (q (q (w 0x1f7c33b40ab9376 0x31610089ac815f 0x35e13187e91251 0x1f0a06fc0970f2d) (w 0xfcc07b40ed96d6 0x24c13b82790582 0x1e5c489867f0b6a 0xafc2c341678aea)) (q (w 0x5de0798ac5054a 0x22643de8abf15e9 0x15d42cb810302ee 0x9e401e80430207) (w 0xb9417381670582 0x206a0b3c49d0bee 0x28920bbc0d50cd6 0x5b43db41b5823a))) (q (q (w 0x268a0b6c19b03ce 0x7fc02489ad0986 0x222a0e0c16d0336 0x214a11cc27b020e) (w 0x98e05880b5066e 0xe1a156c0cf01c9 0x87413642bf808a 0x1fc44aa42c38506)) (q (w 0x7f409e42d7812e 0x8745b681e505c3 0xd5619e850e866f 0x2cec35781070db5) (w 0x219451c840e86d7 0x10ac1bbc6850c4e 0x101e1808ba487e7 0xb92215c42b0e99)))) (q (q (q (w 0x83c372444b9626 0x12662388726891f 0x145a257cafb0e99 0x8845b744ff8336) (w 0x14b623888748443 0x166e0b788210279 0x4bc2eac5f10f2d 0x4ac37c85770eae)) (q (w 0x1896046823502ca 0x2904340c5770e21 0x9ec31082750c4a 0x175437c4625811a) (w 0x1c4c3ae8a41025e 0x59413a812b0c4a 0x9ec0468621046a 0x188634087128bab))) (q (q (w 0x17540f786f91482 0x24c22eac27504f6 0xd941ca462582aa 0x2bc4414365872e) (w 0x1afe1e1840c872f 0x17e2361c5770e61 0x1d1c5a082e311b2 0xb4c15e80bd16ca)) (q (w 0x29cc3cf8b5f1546 0xa0c1438a970982 0x1ecc04d8275113e 0x207436647178456) (w 0x33c5b2854f1682 0x1fe425f865f14ba 0x1ecc04d8275113e 0x284211471d8456))))) (q (q (q (q (w 0x177e18a85de8e8b 0x1c762bb871d0d71 0x15dc38e87170d71 0x4541d28aac8e2f) (w 0xaf406a80791026 0x9d43cf898305a6 0xb0c260816f027a 0x2b24139826d152e)) (q (w 0x26c2bb822b117e 0x20721d2c7170d5e 0x153c36281151026 0x197c52e80cf01aa) (w 0x2b2413684bf04ea 0x1abc1d2809b0ff2 0xe962bb822b0e2e 0x27a4554859b04e5))) (q (q (w 0x24ec43581b70456 0x18ec55c87468d8b 0x18ee15e854f09aa 0x1b1655680790d89) (w 0x1e0436685ab04d9 0x16ae115863b12be 0x16ac21288af12f1 0x46411588bf0d8a)) (q (w 0x15dc1d280a30156 0x6dc3c040a38af6 0xcec36a4119950a 0xe96051872e8677) (w 0x166c2d5ca730ff9 0x5bc115886b036e 0x139420a463b8496 0x151441b8a971012)))) (q (q (q (w 0x3540b7824f14e6 0x177417b82730c76 0x9b426786c50ac2 0xecc44e44158456) (w 0x1c5e3fc88090096 0x3dc36c8bb10d75 0xb8c2fb85f90eea 0x3f419984b28e3b)) (q (w 0xff420a802f0e3a 0x354035857d0bba 0x18ec26a82d3017a 0x158414b8275057a) (w 0x133c362824f14e6 0x8ac139826d02de 0x177417b8716852f 0x139440c85610afa))) (q (q (w 0x1e7c48c80d5152e 0x151453982971276 0x5bc26786c5049e 0x227c115827304da) (w 0x39a14bc22b04da 0x16c3d8805507ee 0x3e4086879880b7 0xbd42ae85790dca)) (q (w 0x175c2ca805b116e 0x1ed4017804b03b6 0x55437c819f0a26 0x21c48e8bdd027e) (w 0x604034809b0142 0x197408c8a73150a 0x1b1412980710456 0xa5c3c08ab3099e)))))))) (q (q (q (q (q (q (q (w 0x22dc1d9804a80b7 0x67c25f85130f6a 0x15742be82f504d6 0x464129805b0ac2) (w 0x133c05086c5150a 0xe9414b87811566 0x18ec49d405b8146 0x1a6115826d04e6)) (q (w 0x4f2051c3010d7d 0x2d1c26041198b56 0x21f20cfc9cb07be 0x81c48642978506) (w 0x4860908606840f 0xb2199c37306d1 0x27dc459402d8246 0x64609481908247))) (q (q (w 0x26421b4c2ed07d1 0xbb459843a58806 0xb7616e8ae685db 0x2c9a1f4c19b03cd) (w 0x27c19543f78142 0x7cc3be80f68657 0x7142974415806a 0x144e09280ba899f)) (q (w 0x2a822d5c0971529 0x7b456145d795da 0x1dcc1b783928c0f 0xb1e16389c686df) (w 0x3e21c0c3390701 0x234356463b810e 0x1b165bd85708d7f 0x3fe08880ff0d5d)))) (q (q (q (w 0x3da088cb630e91 0x232a22bc4570c5e 0x22c382462f8a62 0xb1422946af8d5a) (w 0x1c5e59780e888a7 0x26b2289c0150a25 0x1be20bcc99f02f2 0x32c38a471d960a)) (q (w 0x15323b9c6d50e4e 0x86a3bec3e3045e 0xe8c3724799846a 0x3f407581148f67) (w 0x1f0e1fe855c8f83 0x237a3edc09d16ad 0x2cec00887e98f16 0xb6435447f381fa))) (q (q (w 0x11439747fd8e02 0x27403e481d8dca 0xb8610082e090a7 0x3aa206c3010819) (w 0xd6417540eb8056 0x216e2df864c85d7 0x5fe0a9820102fd 0x12a243acb3f0e5d)) (q (w 0x7ec3e5487b9672 0x12b41ce847a90fb 0x6bc2c3488b8952 0xb8c0b285731312) (w 0x6940c8489d85ca 0x64615282a30042 0x280a0d6c3250359 0x2c20fdc1fb03fe))))) (q (q (q (q (w 0x1cc03682ab1422 0xe1c5048674914f 0x1e442878619096a 0x1b5c36a802f03c2) (w 0x111c37446758302 0x1b7c032805f06e2 0x19d202fc1fb0022 0x12436a8b87144e)) (q (w 0x2d5c3ed80bb00be 0x1b8c15d807f0022 0x1b6202fc0cf1306 0xcf402a83bd010a) (w 0x1fcc29786750a6a 0x15f402483b90daa 0xa3c0b7817d07ea 0x260c15d86e300be))) (q (q (w 0x4c436f80cf114e 0x7ec08a86db0022 0xf2c258405581fa 0xd4c36b8a070db2) (w 0x394235802b0fe6 0x2724373807f01d2 0x1b6c36f804916ca 0x17e53580fd022a)) (q (w 0x1fc0b78b2d01d1 0x19436f81e9019e 0x15402f81fb0022 0x1b9202ac0fd022a) (w 0x15602a805f8af6 0x4cc02a805f06d5 0x21602f811480ab 0x1540428b2b1491)))) (q (q (q (w 0x7ec3cf8a0283f7 0x15604280551656 0x25c2042c07f0559 0x177c51f41fb975a) (w 0x24aa156c22d07c6 0x2e3a1a9c09f0516 0x153c36243b9817a 0x1b7c08086c687eb)) (q (w 0x1a1c3ea83868963 0x19d619e83828bbf 0x3d2362ca9b1691 0x165407d46c7953e) (w 0x6260c488a881f7 0x1c1236bcb110df1 0x42c0d346df9646 0x1d5c39188450d3a))) (q (q (w 0x3ec5c246e38de6 0x11419e86830f22 0x70c0dc87ba81f7 0x262c0c185868373) (w 0x14220c1c27704f2 0x136a0e1c35906be 0x1fe20b5c16b02c2 0x297a373c22d00e2)) (q (w 0xf544ca47f3897e 0x22fe50d870e9167 0xcbe4a2832f05f1 0x2bca264c6530991) (w 0x220434285070c92 0xbf618082fd070e 0x260a283c5cd0325 0xc143014653845e)))))) (q (q (q (q (q (w 0xc7c1e48a690042 0x12dc24d83870386 0x1f5419e8675110a 0x1e4431986870cae) (w 0x1a7408586e4860b 0x11241d584b28793 0x266451882f88757 0xf6c49189068893)) (q (w 0xf2c065845a8937 0x7cc01a81a688b7 0x1d6c29e87368c07 0x14f626684c70e7e) (w 0x1b9239bc5790f95 0x1cd23adc69d006a 0x29d239ac7910f3a 0x1344138827302fa))) (q (q (w 0x1ae408386e884e3 0x1d3e3a786b689a3 0x2522461c57906d5 0x180c2ba490d8696) (w 0x15c43b86b68c07 0x1ddc2aa49198dca 0x7b459047779252 0x1a248fc2e705c6)) (q (w 0x21e643c807900ea 0x130a495c0d516b9 0x1c442046258c4a 0x25424afc0751293) (w 0x45408983bb076e 0x128a1dbc4b1021e 0x1e403d865d0d8a 0x29bc14183c308d6)))) (q (q (q (w 0x27c42e885f083e 0x10f41db84b10966 0x12c608a80fd021e 0xc3c50f83130b71) (w 0xfc421e84b30962 0x45407e83b7013e 0x159445743b7821e 0x15e408a44b1951e)) (q (w 0x22be04b8bb28d8b 0x146a4a8c5770d95 0xbc16b49658a52 0x14cc274497185f6) (w 0x13a40be8a628a67 0xb9c2eb895482fb 0x175e2ff85b50bd2 0x145a4a8c9510d99))) (q (q (w 0x157c444497d9452 0x1d541b282f89113 0xbc1f44755862a 0x1d2c41f87289303) (w 0x3d40198abe8e97 0xf14442499181f2 0x15dc3b643c588ea 0xe7430447698ed2)) (q (w 0x2c24432879d08da 0x1db63c8863d1636 0x26560f8827f1225 0x39a412c2791049) (w 0x2cc0da80511246 0xe0a028c11d00fe 0x119419c846b100a 0x2eac23040b388d2))))) (q (q (q (q (w 0x2e643ba83390c72 0x2ce05980bd01ee 0x2f5c33785a90359 0x6b623f8791115a) (w 0x11fe33b87df07f1 0x3da12ac28d04a9 0x19fc2da81ed1302 0x20c12a45a98aea)) (q (w 0x1f7e12287f884ab 0xe52402c58d1611 0x26e24c0c1e914b6 0x25a425649998622) (w 0x1dd431386390822 0x6f454845af8b5e 0x19bc14e87bc92d3 0x25a4159429d9132))) (q (q (w 0x25a60ab81e51516 0x6860d0809b10b1 0x15862a585611099 0x1ada426c1e50df1) (w 0x83454548598af6 0xdc4748afc936b 0x26e616485ee91d3 0x16f24ddca0b0ed1)) (q (w 0x2242236c46d08de 0xd961d483650056 0x122424389270561 0x11be4e587688753) (w 0x1cc2448c4491211 0x1c42484c69f006e 0x2162048c6b70122 0x14bc29a49c78116)))) (q (q (q (w 0x272e2a687688a5f 0x1d9c3d1807911ed 0xedc48948f78336 0x1ba44b680cf04ea) (w 0x4fc47b81e703da 0xde402d876916b2 0x16a21dbc96f0ec6 0x16a637485c1057a)) (q (w 0x206452383b70635 0x165407b802f1336 0x1c405e85a90f22 0x14c26b86e901aa) (w 0x1c4a18dc0cf0dd2 0x25bc3fc873b176a 0x1ba4029831b0ec6 0x2f40388077019e))) (q (q (w 0xede5bf81e68637 0x16a601780f90dd1 0xedc01787970dd1 0xede18d82b7057a) (w 0x42c0f68b830b81 0x12434f86e903ca 0x19c443248f79072 0x1e2c21e88570ea2)) (q (w 0x229c05b80fd084a 0x25c045873b0d72 0x229e036807b0ebe 0x3f408280b10d71) (w 0x99c2f385950b52 0x834039806d114e 0x1ba450885c10576 0x5c409f80490d3e))))))) (q (q (q (q (q (q (w 0x54438988390636 0x25c39d410591ee 0x2f0c029889b076e 0x1c4c0de82d30dd2) (w 0x8a4039807b14ce 0xc6c2e082bb1326 0xff44884105820a 0x1d9c449874682a3)) (q (w 0x1cec08288488637 0x1d8c03d807315aa 0x1a1433289610ed2 0x206c3a343b7841a) (w 0x41403d8767076e 0x1bec2358572876f 0xbc1c383010e76 0x147c0e28a6702da))) (q (q (w 0x28744d184ff0672 0x127430c8673076e 0x4143b187310f22 0xaf411189610986) (w 0x15c21dbc2bb0b82 0x299c15e82d314ee 0x180227fc993056e 0xe1c1c18357063e)) (q (w 0x1da419c83510aa2 0x7160e28803102a 0x102c18f800f0619 0xc6c19e8885070e) (w 0x4bc2df81c50ece 0x13fc11f82790b0e 0x17a4339826704c2 0x1e442ba849d0c32)))) (q (q (q (w 0x1cc437a875d0e4a 0x1d1c0d184d7020a 0x285401782bb041a 0x1c4c09f82d314ee) (w 0xadc0de81e502ae 0x5b450a8a668347 0x25520e2c19b1326 0x26cc029873b0fda)) (q (w 0x1cc389807b0dd2 0x68c0f2813f02ae 0x1d7c53381bd05a6 0x8344c982b7076e) (w 0x714017819b0576 0x7fc02681c48347 0x4140d183b7135a 0x14c07b41a38336))) (q (q (w 0xbc06787910b2a 0x7160d186e9017a 0x255413a82690e25 0x1114028423f85c6) (w 0x14c268824d0242 0x7842fb8595047e 0xaec24e8791057a 0x1ec037873b056a)) (q (w 0x13440d8b8707c2 0x1ba43af802f01aa 0x25843b44051838a 0xd5e4df876a847f) (w 0xc1427fca190ed1 0x102c39d830d09ae 0x1bd43ae8725110a 0x1f541c3800f010e))))) (q (q (q (q (w 0xc16398833d0d0e 0xc141ae84750b79 0x3242bf858d0c1e 0xe1c07b831f001e) (w 0x1e443cb87d50b2a 0x1d74392831b0d0e 0x1d9c3a3833d0dea 0xbc02883570e62)) (q (w 0x1e02028c6e9038a 0x106c211854b02a2 0x1daa182c22f07c6 0x137c48882f70a5e) (w 0x25da186c54d0982 0x297c2a488231222 0x1514186431b845e 0xf0c08582d6861b))) (q (q (w 0x4140ca830d0a96 0xde402d871305f6 0x14c44c42d78e76 0xb5c4bb89c9017a) (w 0x1ba439d80970636 0x16c389822f0d3e 0x13043be405386f2 0xbc1c68053062a)) (q (w 0x4140ef8049038a 0x42c3cb405380a2 0x16c389809705af 0xc1439d83790dd2) (w 0xbc024869f00a6 0xa0c09e405380a2 0x1ae41148269050e 0x1d7c04b808d0e26)))) (q (q (q (w 0x14d43b54269810e 0xbec1c684d909e2 0xe9c1eb841c860b 0xc141c8876b16e2) (w 0x22c35c81df0ebe 0x1a143248b590e26 0x195c285851f0672 0x1da425b850f0d0e)) (q (w 0x9a439d89d50ec6 0x13140f086e9032a 0x6040e2876700a6 0x1a7c16b8051020a) (w 0xbc37480510092 0x1efc350867e80a3 0x19cc47140538e36 0x71624e85ef0946))) (q (q (w 0x1a82134c3e90df1 0x2f2216bc1150af6 0x295c38a4305808a 0x1a6a186c3050e4e) (w 0x2f7c3b243578216 0x6bc292438d8dca 0x1a44083868c87d3 0x45c08586a28817)) (q (w 0x49c2e941178816 0x115a205c1290256 0xb14152441d8186 0x23ac1c144578196) (w 0x13661688a7288eb 0x59410a82770321 0xe7c3c78afc89e3 0x152640187688a8b)))))) (q (q (q (q (q (w 0x1da21efc3df0ed1 0x15643b44227844e 0x151e2a387688a9b 0x1da22a5c54b0ed1) (w 0x14dc2ad44bf897e 0x8be11787688ab3 0x1da2262c5370989 0xf643b443d587aa)) (q (w 0xf761ee876887b3 0x1da21f2c3e50ed1 0x8ac3b443e387c6 0x8c629b82308457) (w 0x130a116c22d0ed1 0x21bc3b444c38a6e 0x16a643487688ab7 0x1da22e9c8c70ed1))) (q (q (w 0x1e243b445e791f6 0x1a3641187688c03 0x1da234dc8ff0ed1 0x18dc3b447158ede) (w 0x56e0ad87688c6f 0x1da23afc95b0ed1 0x25ac3b4476f92ea 0x200e47387688f13)) (q (w 0x24ca40ac9ab0ed1 0x14dc42748238a6e 0x21a645e8768909f 0x1da2437c9770ed1) (w 0x28143b4489391c2 0x22f65388768914f 0x1da2463c8d30ed1 0x29e43b448d394aa)))) (q (q (q (w 0x1eee3dd876891c3 0x1da2471c91d0ed1 0x24f43b448e7955a 0x21b6436876891d7) (w 0x1da247bc9cd0ed1 0x2a8c3b4489f913e 0x23fe4d4876891f7 0x1da248ec9e90ed1)) (q (w 0x26143b448d991b2 0x24f655c87689267 0x1da24adcac10ed1 0x205c3b44937926e) (w 0x258652f8768902f 0x1da24b5c9c90ed1 0x8943b447ab8f56 0xac61588768844b))) (q (q (w 0x922435c86b0ed1 0x14dc19542498a6e 0x25d65c487688657 0x1da2355c6ab0ed1) (w 0x14dc0e04977977e 0x202640487688383 0x2f4249dc93b0ed1 0x16c3b449858a6e)) (q (w 0x46608c876880b7 0x1da2034c0690ed1 0x155c3b4419f833e 0xa5614a87688aaf) (w 0x1da2156c2ad0ed1 0x6e43b4477d8efa 0x1fce3f987688373 0x14f2224c4490ed1))))) (q (q (q (q (w 0x14dc312453d8a6e 0x194e32987688c4b 0x1da2459c8b30ed1 0x12c43b446e78dce) (w 0x21e643c87688963 0x1da229bc5370e69 0x2b2c3b447359112 0x15862b087689113)) (q (w 0x1da21d4c3a90ed1 0xc6c3b448919122 0x88611087688637 0x20fa3b4c7bf0e35) (w 0xf7c40d483f88f2 0x26ae58389129353 0x272634384b71575 0x273604387f90e65))) (q (q (w 0x84c316824313b9 0x207a121c5750b2e 0x9ec5d7462d805e 0xaa240fc6b70e22) (w 0x60428742a9842a 0x27be1798b4a93d3 0x2e424fbc57b0e21 0x27dc11e401f803e)) (q (w 0xa461258290847b 0x122c015805d0d91 0x8342a5405d8026 0x1658380048d93) (w 0x280e11e8b071251 0x14d2502c2c50cdd 0xed41c9898114da 0xbc3fb4a0b8092)))) (q (q (q (w 0x28660f88adc941b 0x286e09881951785 0x11bc4b0807311ed 0x1bda513c70b144b) (w 0x185c0178a530b02 0xd241a68701033e 0xbec19483fd05f2 0x1b44211886d0a96)) (q (w 0x2f449e807100ee 0x8f43d584650672 0x1b220cfc3df0e16 0xb2448582a50a9e) (w 0x122435e823d0dfa 0x1b4407a80871506 0x165c2da83df017a 0x10e438384a90c82))) (q (q (w 0x11ac212823d0e16 0x1e2c5014329833e 0x1bf41948857124e 0x12a432085ff07be) (w 0x8f438584390e0e 0xca60cf846b084a 0x3d407c801b0009 0x249c3c580870d4e)) (q (w 0x1c2422f836711ee 0x16d42ff86ff0dd6 0x1c1c25486410b3e 0x109411e870b0872) (w 0x1d7c368819f08d6 0x252426040058652 0x21b451383df119e 0x10b42b64329800a)))))))))) (q (q (q (q (q (q (w 0x18e433984ab0952 0x1bfc384849d08bf 0x140c0cf846b047a 0x1c5425f8319063a) (w 0x289c04e86a70652 0x21b4039854b0a9e 0x1c1a254c3df000a 0x1b42254c4a913ee)) (q (w 0x15c433e85b51106 0x21b4043846b047a 0xc4c49186bd0592 0x1438a8a270982) (w 0x1b422b6c19f0e16 0x153c2a5820d0032 0x1bac38486fd0ada 0x248c35e83df0dfe))) (q (q (w 0x1304189885d0e0e 0x1c2c0028715144e 0x12a45c384a9033e 0x16194800510da) (w 0x4f200cc3cb1201 0x91c118419f948a 0x12a60438a7e8653 0x28aa2b6c6710ea1)) (q (w 0x15dc533459f890a 0x1d6409a813b0272 0xa2c2218248826b 0x41c3cb4139813e) (w 0x185e37185748277 0x22d2364c3c31765 0x1a5c25546f78766 0x10dc3d746998d32)))) (q (q (q (w 0xbe220bc135082e 0x4d43c542f9826a 0x1c2e09a87e48dff 0x1112219c1350865) (w 0x4d42e94445826a 0x4f609a813c8ba7 0x113238ac135124d 0x4d4491444d826a)) (q (w 0x111e09a84468eb3 0x24e23c5c1350f49 0x4d44d947a5826a 0x1f9609a88688f5f) (w 0x1f82434c135141d 0x4d441847e1826a 0x19a609a86689063 0x2a0a45ac1351501))) (q (q (w 0x4d447b48cf826a 0x240609a894691ef 0x2dc2308c1350c21 0x4d440b490b826a) (w 0x1f1609a87c4902f 0xac2112c1350449 0x4d442e42b1826a 0x122e09a848a90bb)) (q (w 0xef2491c1351735 0x4d45b043bd826a 0x1aae09a86aa924f 0x2f3a49cc1351639) (w 0x4d40164947826a 0x252609a8b32805b 0x1ec2131c13504c5 0x4d419b47b1826a))))) (q (q (q (q (w 0x166e09a859a866f 0xb821b7c13506dd 0x4d44d742e1826a 0x2b609a80ac935f) (w 0x126a224c1350891 0x4d4197449b826a 0x224609a8890865f 0x1721d4c1350751)) (q (w 0x4d43f4405d826a 0x26ce09a8a248fd3 0x67a21cc1350871 0x235c1e84135826a) (w 0xc045ec8bb307ce 0x1e5c44c801b0086 0xf4645582e2833f 0x1f2a1c2c4750709))) (q (q (w 0x974489447580aa 0x1c962bb872491af 0x152a501c7151299 0x3440744a0f89aa) (w 0x13c44964a258eb2 0x1122278c2c51252 0x242a513c4bf124a 0xffc448490b928a)) (q (w 0x179c48288e105f2 0xc5448545e7897e 0x2532448c34f129a 0x12fc4ec443b8876) (w 0x1c8e392872291c3 0x29ca392c5291599 0x1476392851d16da 0x2102392c20103d1)))) (q (q (q (w 0x21c03a80f5017a 0x253422687e29217 0xb9c30380f8889b 0x2d7a303c5ff0b6a) (w 0x7841ca494581aa 0x18dc1a8897f0a2e 0x236c17982f51006 0x5cc2bd85790a02)) (q (w 0x12fc4e889bb0c02 0x8b409b88c682e7 0x55c25f8879033a 0x14062bc89bb02e6) (w 0x18da46dc22d0d19 0x152401384d312fe 0x5cc46d85790a02 0xd420b9c4bf0c02))) (q (q (w 0x9c49982f90622 0x2182269c173097e 0x14c454381e70262 0x8b41a8838f0af6) (w 0x5cc01389330a92 0x12fc269868d05ea 0xd2c17c40278af2 0xf8c18b43518622)) (q (w 0xbcc269c5790ba6 0x5cc25f83511196 0x4d44cf43518d36 0x89c51a819d027a) (w 0xe3c1178579045a 0xbdc34688cb0af6 0x12fc34d835105ea 0x200a09ac02702e6)))))) (q (q (q (q (q (w 0x144417b819d8af6 0x5ca1a8c027026a 0x6720b9c35109a6 0x9c09a851105e6) (w 0x4cc2bc855c833b 0x784486887902b2 0xdbc25f863705f2 0x4d4288819d02e6)) (q (w 0x15720acc351004e 0x298a269c13309f6 0x18dc27484d30d56 0xbe40b9892502b2) (w 0x4d40dd8351033a 0x3da013c4bf004e 0x29ea09ac03d0192 0x54c39241598e46))) (q (q (w 0x67626c822482e7 0x5e00b81bd0411 0x1c6a0ddc78501ed 0x1214259420984d6) (w 0xf8405087ae86a3 0x21a425943f787ee 0x28544c9813c89a7 0x20226cc19b02da)) (q (w 0xda4207408187ae 0x140630386f887af 0x99c550801b0f31 0x16d42f485f512aa) (w 0x9ec50245118e46 0xc543028abc8a93 0xcd44a0455d85f6 0x28411d4335929a)))) (q (q (q (w 0x143c19c87708c6f 0xf8c20f469b896e 0x219423987428e4b 0xf8c45985d28f0b) (w 0xf8c39a45d3897e 0x69a2e9c5d30e4a 0x76409388d70e12 0x164c2ba820f008a)) (q (w 0x2b1239ac7230d0e 0x1e6639183050042 0x2af4401c0870f15 0x1040e8851090c3) (w 0x25c3cb85751226 0x3e457f80f49167 0x2c47848cb8e46 0x22645d984290036))) (q (q (w 0x1c8c1e581fb0f2e 0x22e639188b891b7 0x80609882010a5d 0x21bc2e084b713d1) (w 0x15fc0a583608a5f 0x15bc01085050297 0x153c2f782a30c9e 0x151c10685b70b0e)) (q (w 0xf9438889cb04ee 0x165c24e8673126e 0x1bcc34286490aea 0x52a282c7230eae) (w 0x9dc2db85870c9e 0x1c8c3ab86f30e22 0xc1c3a28abc8297 0x193c1b0430785f6))))) (q (q (q (q (w 0x4fc26e83070b06 0x52c39188bb1486 0x141425b850f031a 0x7d434286490e36) (w 0x1bcc337827503ee 0x2f426c414b8cfe 0xc1e4aa85f5005e 0x47c46f817b0169)) (q (w 0x17020bdc07f087a 0x132282c2d30332 0x15ca0b6c16d0382 0x1a8458980f70b32) (w 0xd8c29241c18dca 0x1bcc0e080dd1312 0x16b43fd85a71626 0x112c365888d02ca))) (q (q (w 0x1b9407b87750bee 0x17dc22581c1035e 0x37637280f70eea 0xfe20e0c7690cdd) (w 0x14c4548595039e 0x1b2c38d86e50f22 0x35405e86a10ed2 0x1cba1b1c6f901a2)) (q (w 0x10c434e834f11a2 0xfe401781e71606 0x187c0cb85f70eea 0x9d4127816f027a) (w 0x152c1b1826d04e6 0x1c405e89370982 0x1c6c372807900ee 0x34435086cb01aa)))) (q (q (q (w 0x59456c83f8849f 0x14c2ca8213034a 0x22642f788a90382 0x1b943ab86f30f22) (w 0x1a843b486cb0e36 0x2f412780538e46 0x26e2127c0d101aa 0x35438d80bd042a)) (q (w 0x93c38880d10d96 0x1e9c1b68a3a8863 0x21b427f84c1065e 0x1e403b807108de) (w 0x11be5da8738865f 0x1b9405e802f065e 0x2f24218824f0e22 0x34416b86e5017a))) (w 0x49f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,9150621008333282426977),(2,986406528108871734),(3,145657469730896578290034604044681839108122),(11,39881059109978179613914924384286548108),(12,6937391256114866212516770131591240),(14,123314123386405015691821122),(15,104576326557677773400432651),(18,2028404384167864260245419238465542),(19,1058472921126355058),(22,1013423727491358865),(28,79170139185167),(35,193138595101796550231355113478),(40,136351992635535),(41,1080966175620227098),(42,842269347316768798),(43,1080983769818849307),(45,102816619053134),(46,68007981018575742002372745),(47,1843230),(52,842273745968218226),(64,7933059316282608001174),(66,6936818032816577257612),(72,1080963976328306711),(76,14462634693044667080710),(81,12618523262569463603279),(82,7248511035),(83,117269494288329120636485649),(84,1058448728715903022),(85,1835104),(86,1058466322848104590),(87,1292565532004048925),(89,542281209391555010140188172302),(95,963137299869344482792659181591),(98,1085494515534741673),(107,4243016880121228558358),(109,517946946456313882),(110,72541305038460888046321678),(111,391843406298734606),(117,66498484090639526938230929),(118,409860003831472142),(122,1288047087694594070),(123,1288047087694594062),(124,1288047087694561294),(125,32342123373969347006685210),(127,1008892088638775327),(129,1115127104275570395223909618900013957127421958),(130,1117006519592149162),(135,10470228001),(136,126458870415393),(137,10470162465),(138,15033663521),(139,10201727009),(140,810745801005662322),(144,8301958157414907936913),(145,10552618591732660142232),(151,14905419600110310195234),(154,10551947481160811274251),(156,9187523502030688821363),(157,17044108132366),(158,12081004712),(161,255045873673483133110347685898),(165,39881424240391857670305807771061452817),(166,10847144907794660253702),(167,10847144912192706764806),(168,136355885293757),(172,15089589791725851959306),(173,69520134538887693346340978),(177,108816532097999145540321350),(179,2028436574840827119644608366379039),(181,1612345298024603689),(182,71032435610619940699447411),(185,1085494515534733454),(187,1053962723153895598),(188,1040455770481967273),(189,8302003200008452776086),(190,9150666051479267647654),(191,72846340961464289745772680),(193,7870322672225898957079418149060642),(196,481918149437284378),(199,19949416053143706691256326),(200,52174349017582079009859655311515041832),(201,10994736881380184383498),(206,562081301574764766021884788850),(207,18943588250979731433760804757630607382),(208,74962034730104752700743831),(209,1117021912754938010),(211,8782530966338077492384473463119886),(214,2028481140682278259793357674094618),(217,128452353101016640017219596),(218,65289410557456870878118033),(220,842273747243212914),(221,2066251526631850197006),(224,1080966175619743776),(225,1630361895557537869),(226,4243165518150721036314),(227,16108069005),(228,8892389092256384262289),(235,8377647825138995449960361045000223),(241,792729753094307879),(252,247603725700719154157431570448),(253,517963990832963606),(256,72846414752957380297089193),(258,103916131229846),(259,8892371075658583056529),(260,131953677688890),(263,355810211233259542),(267,481935193209561117),(268,34458075451054643992690728),(269,34456821090472030252384262),(272,824258247879999602),(274,6936818041063652671602),(275,12148170866),(277,102816619585650),(278,12282388594),(279,12550824050),(280,837769598330101875),(283,282280554353321082217820389410),(284,247725469376651278),(285,1040451924875927702),(286,12214255649),(287,102815746965618),(288,1080990362124509283),(289,4243233067197262110767),(292,616564265231618840321659682931),(294,16644833313),(295,131956832166043),(298,75264635128894884081279129),(305,66800678634040638034854036),(308,1058448728581586990),(309,131953946189999),(312,8597025012095827361942),(320,74955503988154381854113816),(328,1116996623853338792),(329,136351858475160),(330,8523287577596651708530),(331,12282405017),(334,2176968032515577339926),(335,117659959230487),(339,3948067152569081397327),(340,4243233054552609906714),(342,1053960524197716082),(344,69823546729544850863652978),(351,12322780866295170981919),(353,842273747780182166),(355,1711431637256331309),(363,1277985),(364,53330005327897),(366,4237277715955412646778460564567175162835099682),(368,132503232192687),(372,4243233072146943696927),(373,262473514573408822846990909450),(374,2332724718724998253256490438705158),(375,3652689537967054733318),(376,247614909629780805311978291224),(380,14228750536),(382,32342566095827116572925966),(385,12415631392),(386,355810211233259546),(387,708172733763010338040922243103),(388,12027664488512367419398),(389,12027736546106405347334),(390,65894058065251029718655002),(397,136354609979506),(404,851282596369686643),(405,75264487744112170787610739),(409,15906595021),(410,1040455773166624969),(411,72844680538322124993282214),(413,113259898847265),(415,127007620407462),(417,12765628834200420605963),(418,4243215057748501389391),(419,12175328519691929477130),(424,8302021240248908120221),(425,75264229494199290384801945),(426,481939042305957930),(427,1035907085977788447),(432,13283268078368901627942),(433,131956093599899),(434,62569475050789542951002254),(436,247616118444883924500302872582),(437,15033630753),(439,1067469673812541582),(442,12550840477),(443,66194370657973198062354454),(448,1504317188130594886),(449,1504246261309063182),(450,6774572423133787505701355407032334),(451,1504245711217672206),(454,8855491117547875131471),(459,2176940998273362272278),(465,131956427989023),(466,103371201177185291808202822),(468,75264155662188648540119154),(469,8302025738900263403673),(475,9150620991290315456666),(476,698121170335785047),(478,132505379938449),(482,481935193746874447),(484,16107307041),(486,1522266157846528083),(487,34458075595187426402336840),(488,123624471422193758974001184),(490,118211795902578),(491,465522895184273126349768142905643779571718),(492,120410819158130),(494,14295916658),(495,120410953375858),(497,14430134386),(498,14698569842),(500,32947139636544433706827810),(503,7707597932361278720592461202784322),(504,1013428126947156118),(505,4868320587296821529465585026727958),(506,16442425404),(507,8080642291466648273050),(508,10551803340134145040398),(515,103367400792108542871592982),(517,247723820377620494),(518,12618036865563303231567),(519,1540279456911474710),(520,1540279456911376406),(521,1540278906820018198),(522,2213820975621899239441),(523,8006855315719552426126),(526,27808651527870649867673614),(533,1080987070233772121),(537,123709622509772),(540,1013431426891849943),(541,1121523315909517519),(546,123709622419609),(547,136903761952921),(548,1058472920589369458),(549,1441283832623267872),(550,1040453024387555530),(553,12483526717),(554,1558296054712647754),(555,1414180314733232159),(556,1558296054712582170),(557,104576326557677776622018591),(559,68457594804910706101388946545788059673),(566,117269494288334069109948482),(567,8855400955939559563290),(570,1008909132612509726),(571,199018785882147),(573,15052993577442286829634),(575,2176940998273362272270),(581,123709890822301),(583,1080907344432594966),(585,63778184716348),(586,3579060206902842753046),(587,29319845686869884500394006),(588,981897974974750798),(589,120410819068061),(590,413),(591,86441406191725022686732313),(592,1414189110826254383),(593,50583642456090),(594,16644964449),(596,130872971697813208642543630),(597,1585320401323032608),(598,1585320401054597152),(599,1080987069696835665),(600,136903627563122),(604,194620672491619),(605,194621209362531),(606,194621209395299),(607,129208120270962),(608,15705358563),(609,15436898419),(610,15705333875),(612,224307419086888),(615,130307833036989),(616,16644243489),(617,8302025743848803926161),(618,136355885326525),(620,1058448728514576526),(630,1121523314097250473),(632,6491148534273734228532374280716320),(633,35365286459720864111280180),(636,1121523315976560841),(639,1035946125620854898),(640,130872344544542949781004310),(642,129205167038621),(643,14905446625006609326090),(647,58830449360938),(648,71946777681972486200700469567958466566),(649,4543794601768025598484034134114448),(652,8670987641972487217325),(654,72846451511323793389117610),(659,1085496717511073962),(661,14430150809),(662,3579078225698459222047),(663,6936818029514686521418),(664,131957301805228),(665,1085494518957351078),(667,554663031952743786333545431062),(670,1666451723256750181),(672,123159127375905),(674,29319845682366284872990737),(676,32439284269081),(677,134154512908402),(678,136905640812658),(682,10551947470165694996502),(683,1121520566325100658),(684,134704402956403),(685,1017933926604423282),(686,8523328116583991533599),(688,7748465774756885626994),(691,75264229494205337832972438),(694,136354476015709),(698,432),(703,1751936541212622854),(704,1053944579131490446),(705,1769950939722104838),(706,1787965338231586822),(707,14315123789751604543522),(708,282280554242613596177798856738),(709,1823994135250550790),(710,1842008533760032774),(711,15089887040847405711394),(712,3449143),(713,3481903),(714,3514655),(715,3547451),(717,842274846687944858),(718,166029410197518),(719,1013430326775996573),(720,222849156487367541195838406662),(721,3318043),(722,282277532887434866873424109578),(724,842273746773524594),(725,103366957998188231465033759),(727,710640149700285549333606301718),(729,4543799548086983461980589080707103),(730,3547423),(731,14499591230488700059682),(732,1035948325248549047),(733,3187043),(734,14315123807345938333762),(735,3187015),(736,12617998506),(737,3186983),(740,3186987),(743,3318099),(744,2213825487468602064910),(745,1058472920454709362),(746,6937156039043260865830071952465945),(747,15975272211790069760031),(748,3547439),(749,1080993118353580239),(750,136355885252793),(751,43435675926542),(753,3383607),(754,1040432130981970062),(755,8892389116448727556210),(756,3547447),(757,1121496924475826326),(758,481918149437308975),(759,32989308665882),(760,14942159963120948469775),(761,13208332681418425950255),(762,10551929453568162258970),(765,2213825487468333629454),(767,3547457),(768,1058473471284658290),(769,30225580672271335360290833),(770,396364600662482975),(771,130872677081337733121826838),(772,15052993570294320398402),(773,315),(776,986399382491603098),(778,3383631),(779,1080943078560489486),(780,3514703),(782,118761685827735),(784,1490998),(785,53332421574688),(786,8375664083211111284851),(787,3449175),(788,3514711),(790,113812741693455),(791,72544220164525770350887084),(792,532359555005559852862892752910),(793,3514715),(795,1040451924875927735),(797,1288112508703596558),(798,3514721),(799,32988570312721),(801,126457998663854),(804,3449191),(805,3481959),(809,1058448728514576498),(810,3416427),(811,3481963),(812,1085494518957662409),(813,11843201539279130247199),(814,842272098311438490),(815,1053945129088696474),(816,1589833896957722674),(817,3416435),(818,3449203),(820,121510599155912),(821,128657021952174),(822,1035930730914758806),(823,4026990624),(824,136354072371293),(826,12322906976431257542670),(827,1414162721943052317),(831,4026925088),(832,16711598134),(833,416),(834,420),(835,424),(836,75263159357832243644145800),(837,8486488679886492393677),(838,124259109585010),(839,128657893703713),(842,113259361976353),(843,981863890114289680),(844,106393737249296278226206736),(845,8117553743979696939050),(848,16107405345),(853,1121520563573293170),(855,8043600154838469697559),(863,8043465012764586795031),(865,16174923854),(866,16711385121),(867,27808651527870649867649046),(868,116004315774998),(873,123157785034785),(875,824251650273296430),(879,8043618185727237677083),(881,15975961310911032188942),(883,1040432130981847154),(891,8302025743848468324497),(892,1425454),(893,120960977658043),(895,119311441690777),(897,8486186851289478258711),(901,123709286916303),(906,136903762043084),(907,66497783078335928956305556),(908,16644972640),(910,842268247806033966),(912,65889777844154731103076358),(913,67),(914,118761685434482),(921,8043744286519219970071),(922,6714970653592272502815),(923,16711286817),(933,70730425516595134570651674),(935,16107372577),(938,69823399137573463825432678),(940,121510733349021),(941,131951059394575),(943,120410080764018),(948,131953878859837),(950,1010189298781438891347935494169),(951,972895730905194610),(952,14765744330),(953,981897980947316763),(954,3383583),(955,3357573164581626568726),(956,517972787932577842),(957,3221487645),(958,124259243876466),(959,1558298803491651610),(960,12617998487),(961,932357836364963985),(962,8855418993431571333149),(963,8264979067335235330075),(964,120960977182834),(965,1040449725315334286),(966,3383599),(967,1292586425543950368),(968,428),(969,96768432914478),(970,409860003831472150),(971,17594266599438),(972,7890052946971171092316472484290583),(973,53332488618016),(974,53332220182560),(975,103366643802285),(976,29319808829440772280672285),(977,517972787932479526),(978,986402131404865678),(979,1058466873409683663),(980,9150666051479267893455),(981,990912328974811250),(982,1044962121573064870),(983,8523382168583801094294),(984,116562259992721),(985,16107962401),(986,1035945575932575886),(987,1058448728514674830),(988,11142297321521979711530),(989,846779546565165170),(990,30790016974870),(991,131951864815675),(992,8265132240304329556001),(993,136355885293748),(994,8302021240799134081227),(995,123159932780577),(996,11142315338119512449038),(997,15033565217),(998,8634058129426230091926),(999,571983612963129055019895357466),(1000,1044962122311065775),(1001,2213825479221526577166),(1002,3481935),(1003,255041945181199821217651351566),(1004,3959816224),(1005,7932928700348474990728),(1006,3416379),(1007,8523229028602338467990),(1008,1013431426891784399),(1009,1040449725382910154),(1010,71032915275520298536501362),(1011,238048294338592),(1012,7933018773990558343304),(1013,2029358041783033077782),(1014,10588822941716789379103),(1015,195611453197918226425913270294),(1016,1292580927314640918),(1017,129208119681138),(1018,10588822942266880737311),(1019,463901001410535438),(1020,1040432131183337622),(1021,3416445),(1022,7600878297069910605872),(1023,120411020517559),(1024,1062978718233223343),(1025,1040449725315268631),(1026,2028481147634192094949027329687558),(1027,3416411),(1028,1058472920119394418),(1029,1085494517078286505),(1030,2066251526631850164238),(1031,102816686727318),(1032,102816686727321),(1033,123159933321309),(1034,1121520564580032626),(1035,986406528176308338),(1036,1053962173465280654),(1037,1053962723422486682),(1038,131955220144143),(1039,8855256894083367919638),(1040,102816753819802),(1041,134704403030131),(1042,2028404385679575018158957764100102),(1043,264949393987766175309473579014),(1044,11142315338119445266446),(1045,55616786528941771532173456),(1046,136349642858551),(1047,1117021362932006955),(1048,132505379938511),(1049,120410953302203),(1050,120960977617083),(1051,103915594293390),(1052,96218677321870),(1053,11585073225236054728730),(1054,788222854663643278),(1055,481935193209544730),(1056,1058466323049865370),(1057,7416487435123968778406),(1058,131951059410991),(1059,131953073455153),(1060,1035946125889749142),(1061,1013428127551529110),(1062,96768433111086),(1063,134705007009907),(1064,129207717552333),(1065,7933045805483725889684),(1066,118211594494102),(1067,120410617782426),(1068,15100739608),(1069,2957639),(1070,123709890977992),(1071,119857237147681),(1072,1040445322906222615),(1073,1914056233065988110),(1074,53332488683552),(1075,1035928531555958934),(1076,123709286916241),(1077,842273747041992818),(1078,986407080079573106),(1079,103366643630194),(1080,1058466322915647686),(1081,6715263390866586460175),(1082,1080990368231252039),(1083,1288077324264357913),(1084,124257364795506),(1085,12987588775371487281240),(1086,1008903635055517729),(1087,2028466291749516060052333485178886),(1088,463901001343385614),(1089,10551803340134145040406),(1090,481935743771099215),(1091,53332421525578),(1092,8671010163818981802098),(1093,1010265461218782103974638534688),(1094,175925618802717),(1095,8670992143371883397274),(1096,8892389116448727556303),(1097,134153036587122),(1098,104576031436796394391986205),(1099,134702725243050),(1100,17594266632214),(1101,1040449725517127830),(1102,960756330244685100811729256480),(1103,1017916332539568242),(1104,1504253408134668358),(1105,1085494518957400233),(1106,8296213655892576140887563882840074),(1107,1117016964818419826),(1108,32989308600346),(1109,1842027227269890082),(1110,53332219789341),(1111,391858252256043039),(1112,14497276083),(1113,282276625233717865230715060255),(1114,6899906535768945041562),(1115,8486466158589753508040),(1116,247614305093061503704348508170),(1117,14161477815),(1118,9150602976892477169778),(1119,8634112154473641828406),(1120,208923651702844),(1121,16711352353),(1122,1058466873409683661),(1123,1117016964482875506),(1124,11437373169657520209951),(1125,1002817873374779577945752330262),(1126,48384350666774),(1127,995413729243398294),(1129,71032952232058840738758770),(1130,175933739204640),(1131,247724370401951767),(1132,126037084249176273226006554),(1133,19109721485375612037220243545558081558),(1134,1085463728604979342),(1135,7969961801733878521992),(1136,71032915266509249380204658),(1137,842274297670320242),(1138,1080993118353596618),(1139,1098993770350174322),(1140,6775032974612055878588697816588305),(1141,1121511768487010418),(1142,127005875363897),(1143,1666430276203339874),(1145,15101280346),(1146,131953610391609),(1147,986406526230118514),(1148,14497276102),(1149,1058466321506164850),(1150,14905419605058649391138),(1151,124259512311922),(1152,8707921672962383143112),(1153,1378133375638200343),(1154,1085496717980950733),(1155,120960977617053),(1156,1117005966949474319),(1157,86446867058562757462065183),(1158,8670987641972487307438),(1159,127008761258150),(1160,136355885252797),(1161,3758489632),(1162,129207382008015),(1163,8855473083355740102698),(1164,10552618593931683364951),(1165,118761684885527),(1166,16375799922),(1167,96722773211589328304013344),(1168,1950152650922614834),(1169,136901614207129),(1170,1085496717980852429),(1171,4482848325663525781442146834940040),(1172,175925820325920),(1173,120409074098346),(1174,175925820260384),(1175,63779392733266),(1176,102816619479190),(1177,1058472919582457970),(1178,118209782366374),(1179,124259512279154),(1180,8080516178031825715357),(1181,846779546565034098),(1182,120960977428594),(1183,1666395090622799925),(1185,8486479672687237652682),(1186,1058466321506164911),(1187,103916399558813),(1188,98967926169768),(1189,100954161410918086504693774),(1190,127008090284239),(1191,136903627759817),(1192,1277980),(1193,118761685926041),(1194,10551929453568162258958),(1195,34458075464566542386429992),(1196,113808983597131),(1197,9187537021625127215218),(1198,70730683825120790760251596),(1199,129207314800791),(1200,15167873138),(1201,1630397080533745738),(1202,1085496716369961130),(1203,544759813907237043329574289551),(1204,69823841746828046554751146),(1205,103366643654770),(1206,118210050850999),(1207,127008023109787),(1208,60149335686491133622616095),(1209,12618090910408166268998),(1210,1121511768352768114),(1211,1121499123700424818),(1212,1117015867252736089),(1213,1950089428668301334),(1214,1080993118353334442),(1216,70427603770432002836521102),(1217,1058448728716075162),(1218,856725237389638826925274415130),(1219,123615100291544634567647238),(1220,1711543786435682336),(1221,14315123789751940145186),(1222,122407096840658888262115334),(1223,14905419600110645796898),(1224,7890565457472423925014783756255249),(1225,102816485294234),(1226,25841274978329),(1227,1058449279075868826),(1228,1085494517682487497),(1229,1035927981598785678),(1230,124807925784691),(1232,8670987648019868508330),(1233,8670987648019868377263),(1234,990895282853224588),(1235,8597218666330316988586),(1236,8634062633025789968498),(1237,1116992773346951200),(1238,1040428282691272873),(1239,8523382166934332252302),(1240,1974302),(1241,124259512541298),(1242,1040432681274695731),(1243,30),(1246,16175071328),(1247,16644972577),(1248,1612413468081176614),(1249,8670811983992618975386),(1250,103915862761628),(1251,1013393482733314071),(1252,517973337956999210),(1253,124258908258418),(1254,571994192503022884788084400151),(1255,1040432681274695830),(1256,1040455772025569454),(1257,8892339564757392293904),(1258,1040455773166624934),(1259,100954161428869262558674958),(1260,8523413693780991590574),(1261,11031603344631304355874),(1262,63779392602162),(1263,26391433527334),(1264,11437499272096421175334),(1265,1445686270402904102),(1266,8855495625550381531290),(1267,8486511180284925698087),(1269,1360178899908419626),(1270,1080990366620311591),(1271,1117015867454496920),(1272,1085491219280551951),(1273,12322888959833724805134),(1274,3959832618),(1275,15100985398),(1276,123155772080189),(1277,131953878859803),(1278,1085496717980688557),(1279,517972787932512298),(1280,436899196801646618),(1281,1121523315238363340),(1283,120410080772283),(1284,1040455773099507878),(1285,596757828733772546724802691217),(1286,644071375254192175),(1287,9150580471538992431218),(1288,101716571013289),(1289,837765749569536142),(1290,842269349196808334),(1291,1080977166776803345),(1292,59485042147181789892837731798043901986),(1293,8486344547104082747565),(1294,1058470170803527855),(1295,121510666248348),(1296,1085496717980590253),(1297,1053944579802652841),(1298,8080574727575089422484),(1299,8892389116448593272946),(1302,1035946675981107400),(1303,13355929156955920621615),(1305,1121523315976298665),(1307,119861063303371),(1308,120406858768467),(1309,1058466322915647630),(1312,127005942538415),(1313,12349530278),(1318,1080965627676819609),(1319,109412682432649),(1321,927841582420713487),(1323,409860004838113311),(1324,13208386729564038815782),(1328,70730646931632093518160014),(1330,30789479956497),(1331,136351522848936),(1332,13355924648408021327914),(1337,124806650757288),(1342,990912328102273181),(1343,130872972157180921396854798),(1348,118209849516210),(1349,1040432681274720431),(1350,111833718681875605451677746),(1352,8375664084311025746090),(1353,10551893420373096783894),(1356,828762948495548566),(1358,1117019163639275559),(1360,11437373169657520111647),(1362,8892393620597304860721),(1363,1441184869798633497),(1367,2028481148842970340620963707944994),(1368,1080993118353318063),(1370,747805852612901954708832616486),(1371,1085494518957334697),(1374,1753174),(1375,117570471193471488694116358),(1378,117570471175457090184601610),(1383,52174511276858908223245567086349860904),(1384,10552217703737335218207),(1385,72845455256526777952116878),(1387,13283268113553609736232),(1389,15054155509445018583078),(1390,7261357683982152086525294183497762),(1391,103916131229862),(1392,247607957051781782249547227151),(1393,101167352111273),(1396,91276150149420264703877134),(1397,96768164479022),(1399,1441182120080048145),(1400,1711431636585504828),(1403,11142045110595588571147),(1404,10552181672741024563231),(1406,10551893412126692392977),(1408,8523382168583667310797),(1409,1058442131310518414),(1411,136351656902713),(1412,123314123386405014953541657),(1413,127005942538286),(1414,118209849516213),(1415,1035946124346056878),(1416,824254950418817166),(1418,1080983759416959003),(1419,1080983767805583387),(1420,127005942538409),(1421,12986944727088460570656),(1423,1441283832623333408),(1426,66498483964537087903039633),(1428,65288783476248604570755222),(1434,1080992565912002603),(1435,10551974491763392094230),(1438,131953476337832),(1440,136349911621725),(1441,131951865110621),(1442,8670987648569691291822),(1446,11585672299652530274351),(1447,9150422815859045449759),(1448,16106922017),(1449,116010759012502),(1450,103366643867802),(1451,6789108968389319205000),(1452,118210050842790),(1453,56825306493165181198278796),(1457,126450683093025),(1460,203417369329699),(1461,287),(1462,1085468127255675049),(1465,104580717400684026562592794),(1466,109412029908202684592807978),(1467,1085481322938507406),(1468,17044175241230),(1477,1121496924475957398),(1478,1040455772025577647),(1479,517964540790104090),(1480,12765664862997775466522),(1481,1117021358166696035),(1482,132503030800430),(1483,27506087995559712257204238),(1486,11621840609843316252698),(1487,93469629595694),(1488,10551929466763308425241),(1489,12765664863547799822362),(1491,85214298890262),(1495,517946396499173398),(1497,47834259308566),(1498,391843406298734618),(1499,1585320401255989280),(1500,8117288054694580789388),(1501,119303521927200),(1502,121510598287392),(1505,8486322025807343861928),(1506,359),(1507,114905475383328),(1509,8670960626971792859293),(1510,53332421509152),(1513,7018293144695921571928420030791706),(1514,16644964576),(1515,53331682918429),(1516,463919145969901590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563224,get4 s2563224 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563224 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22640e0825b0bdd 0x1fe438887690e36 0x1dc03880bd06c6 0x1a8412786e501aa) (w 0x59456741c181a2 0x17fc2cb82e505c6 0xcbe135865e849f 0x1d321b1c43f0ed5)) (q (w 0x1a840848431890a 0x117c218443f8dca 0x10fc44c849d13f6 0xd8c3b7881b0a06) (w 0x153c1ff82f9063a 0x1cc37286b70a96 0x1d5c47b8087013a 0x704232846b10ae))) (q (q (w 0xfca18ec72307ca 0xc7439c81c10122 0x1c8c4c880a68123 0x5d40df8b3c814f) (w 0x19403086890176 0x29c34e811d0026 0xbc4fd875900fe 0x22642ca8399084e)) (q (w 0x1e443cd88650f2e 0x1c6c23587570de6 0x1b9404b86e5088e 0x119442b874d0122) (w 0xc7439c83e50382 0x23042a540618e22 0xe5c2d6820d0ff6 0x1b9416480971106)))) (q (q (q (w 0x11ac03084850d96 0x1c6c1f281c108ca 0x186388831d0e72 0x1b9435084850745) (w 0xf940e0846500c2 0x152c16283f480c3 0x1daa048c3e5045a 0x24438d406180c2)) (q (w 0x1840e0846508d6 0x223c4e5406187ca 0xf942348061045e 0x65408c40918382) (w 0x23ac32f823f09da 0x152c1ff82f90622 0x130440d885708ca 0x8bc1f289cb0122))) (q (q (w 0x25aa048c1c100c2 0x152c232809109aa 0xf94030822f0382 0x152c1ff88570922) (w 0x7042328061045e 0x15e43b5406187ca 0x1eca030c0610123 0xac5ad40a78af2)) (q (w 0x23341be879c8177 0x2343cb842b0233 0x1d3408687390d6e 0x1da44fd85ee837f) (w 0xa2c5ea431d8e36 0x1c5c2448263090a 0x1cc0368363823a 0x12ba1f9c1c1043e))))) (q (q (q (q (w 0x9d44f9882b023e 0x1d843c8866f0c32 0x55c50943f58e5e 0x1cc036813107ea) (w 0x2cf45268a9887eb 0xf24026803707ea 0xc7416283f30d3a 0x1cbc38d8073041a)) (q (w 0xc76372821f0e72 0x1b8c33b83630d95 0x207434185750fba 0x704372831d0df2) (w 0x1c6c039806d041a 0xdc23f421f843e 0x1cbc38d86cb0dca 0x2aba18ec0fd0d3a))) (q (q (w 0x12542a281f503ee 0x25c01b82c50fa6 0xc7408f86e50e9a 0x1bcc34e882b01fa) (w 0x1c44397871b0eae 0xe5c36540378e46 0xe5a08fc0fd023a 0x28940fbc6cb0d42)) (q (w 0x83408f80b10026 0x25c372807300da 0x1b410680370dca 0xca4388871b00e6) (w 0x8c412282330266 0x2554372403780c2 0x1ce410f8036823f 0x1d34215887a806f)))) (q (q (q (w 0x87c2428122843f 0x18e42ca846508d6 0x1ec0e0849d0f22 0x1ebc2dc4037806e) (w 0x7043d788488247 0xde03d8073006e 0x1cc42b88cf08c9 0x7e210fc07b0382)) (q (w 0x24a4496814b02d6 0x1d3408685530ad6 0x17dc3ab86f30af2 0x1424325871b093a) (w 0x18425b86870cae 0x14fc372876b0297 0x1a0c59a81870cc6 0x8343b089ff096e))) (q (q (w 0x210426287650e36 0x1ec234833900c2 0x158c0be42318382 0x5f64e787d102ae) (w 0x5f437c8b3513e9 0x1b92122c8410e36 0x13e43b541f783ee 0x1c6c0fb8759063b)) (q (w 0x1c44372809708ca 0x8341188739048a 0xdc42084c500e6 0x87c030807b0382) (w 0x14e4fd8052806f 0xb6a0fbc52f0ec1 0x8e435b826301c2 0x170441c8a11005e)))))) (q (q (q (q (q (w 0x8c659e86e50e22 0x1a84086859f0e99 0x28cc0fb42458dca 0x2cf411882ab0ed6) (w 0xce441a806d041a 0x13143b2822308d2 0x18442b82291082 0x1ec01b80730382)) (q (w 0x542b180b683ef 0x13e435b84e70cd2 0xe3c5e1876b0472 0x28540de802f0092) (w 0x7dc098879f032a 0x1cc036820d0dca 0x8a43888469106a 0x70442084c5006e))) (q (q (w 0x1b2a05bc06100f6 0x38407b8797017e 0x1adc4c782630be2 0x2a9c33f889d04ea) (w 0x1d5c37982bd0cde 0x12742fb86731312 0x19fa05fc72308d6 0x143413b88250362)) (q (w 0x10401d81d303a2 0x25c464895504ce 0x1a142c886870cae 0x1d5c37986e50e46) (w 0x1ce20d8c7910b2a 0x1be412281b1119e 0x8344208765016e 0x1c4442b883500e6)))) (q (q (q (w 0xdc23483390452 0xb8a05bc1c100f6 0xfec2b4827513c6 0x4fc27085790922) (w 0x8344e281e50ed6 0x6c626182bd0e22 0x2a4413181bf0dc9 0x6c42cf850501c2)) (q (w 0x91442b89971562 0x170405f86e48363 0x37a05fc6f90e22 0x2fa0dec6e5103a) (w 0x1840d887910b2a 0x8a442b883500da 0x87c122881b0e5e 0x1cc03d8037016e))) (q (q (w 0x6f437c406d8382 0x1c44122806d0336 0x1ec05b881b0452 0x87c39c80370382) (w 0x1d345a8895480db 0xe443d2870b005e 0xf2408f40bf8dca 0xce43d2802f0092)) (q (w 0x1e444ff87110b2a 0x176c3b2832f0cbe 0x60403087610986 0x47e39c81c10576) (w 0xf6c20982fb017d 0x16540e084690786 0x2fe37280970c52 0x6c61ed831d05f1))))) (q (q (q (q (w 0x2be41ca41d38692 0x1b942cf87e10d42 0x12ac316895483ef 0x16540fb874d16a2) (w 0x7de23586e50c7a 0x242b8853b04cd 0x17e402385e30ff6 0x82c172804f0bee)) (q (w 0x15a400d898103da 0x28cc49185f512aa 0x19a43b5842b0d42 0x104c208875910ba) (w 0xbec188838f0712 0x74c41a846b03ee 0xaf43728097017e 0xaec15a84c5032a))) (q (q (w 0x70437981cb1306 0x1c441bc873900c2 0x1c8c03686290b2a 0x112c16e888c8417) (w 0x1be424e85f70ce6 0xffc25584290416 0xbe436586a10e9a 0x1d5c379875910ba)) (q (w 0x20d423583490c7a 0x18a420983c70822 0x1ce438886e5012e 0x131418e872300c2) (w 0x7da105c061069e 0x1ce441a820b05f6 0xd3c26281b10e22 0x1ce405f80610692)))) (q (q (q (w 0x12ac3a640bf8e22 0x1a720d8c3990e16 0xebc0d8874d0236 0x46e18888710e16) (w 0x199c28d82c91241 0xbe42a186cb0666 0x2d1408d84b50c22 0xf0c23580610e36)) (q (w 0x46e0e0845d07b6 0x8c0d8c56b0a19 0x6ac0a0814505de 0x198c3e488290a86) (w 0x277412185930cae 0xaa42f686870d06 0xbc08d8765166a 0x7041e1845d0f4a))) (q (q (w 0x1be4030871b042a 0x210426289d08357 0x704234838f00c2 0x82e114832e83ef) (w 0x13bc09f88290e36 0x1be4017838f03ee 0x164c262876508d2 0x1840e088410d0e)) (q (w 0x128429c857083ef 0x1c6c235848708a6 0x243c42389ea843f 0x1f7410f82f9135e) (w 0x1a0c28786730b26 0x7dc59a849d0d0e 0xce423288570df2 0x184262876508d2))))))) (q (q (q (q (q (q (w 0x7de0e088410416 0xb14252814b0ae1 0x1b9402984850e9a 0x19cc2878b35030e) (w 0x11ac3b0849d096e 0x70442084c50eca 0x16020a5c71b00c2 0x7dc5c68157071e)) (q (w 0xce4232820b0296 0x70442084c508d2 0x1d643df414b80c2 0x1c6c0e08465063a) (w 0x119c19c81b083ef 0x7dc1e181ab13ba 0x127434386390cae 0x1d942628b350bda))) (q (q (w 0x18438d82150382 0x12d433041ab8df2 0x21045a283c30236 0x8540e081ab122a) (w 0x1d8208dc0610e36 0x11743d241ab89d6 0x4fc19881aa8363 0x150c1338395096e)) (q (w 0x2ecc331859105f6 0xf0c04b86830d0a 0x1d9437283e10e72 0x1840e080ad098a) (w 0x5f43bc87608357 0x1d41e181ab0e22 0x70405684c50eca 0xf6c1a482f900c2)))) (q (q (q (w 0x7b431f80468357 0xa6c3d181e70016 0x27fc09f8181031a 0x5f410487610b02) (w 0x72c1bc86f30416 0x13143b280750dca 0xce403081c1015a 0x5f6391802f0356)) (q (w 0x6044ff81d30ec1 0x85438d82bb031b 0xce40d5817d0e22 0x2b4262876500f6) (w 0x119c03081c1005e 0x5f60e0802f0362 0x7040d881ab08cd 0xaec19c818c8357))) (q (q (w 0x1ec10a871b08ce 0x2b426287650362 0x6360d580610382 0xbec1e487b10729) (w 0xa842ca87a301ee 0x160434d8791027e 0x1fe413582090ec2 0x1d940d5818d0e22)) (q (w 0xf6c03080ad0362 0x1d40e086e500f6 0x17ac3b5418d82fa 0x1b943cb808d0d6e) (w 0xf8439c807b0792 0x634024817d00ea 0x5f41e487968357 0x1c4404b818d0092))))) (q (q (q (q (w 0xf8439c86e50356 0x1b943ad861682fb 0x21c20c6c17d0df2 0x19ac0d5c0ad12e2) (w 0x189447241b18786 0x24ac48a81b7167a 0xcbc5aa8205069e 0x1ec03a80610382)) (q (w 0x48422286f683a7 0x1a843a7874d090a 0x1ec437281b116a2 0x1ce403783db0382) (w 0x74c388817d07c2 0xbc414406f831a 0x9cc321813f135e 0x1be403d83db00ea))) (q (q (w 0x20a457089de8243 0x6c639186870b26 0x1c6c3b281210319 0x1bc0be86870b26) (w 0x46c12085428243 0x198c0908711042a 0x5f41e187650d06 0x46e030806f0e36)) (q (w 0x184435089fb01b9 0xbc261846b0622 0x2b45a2891510e2 0x1ec408d8503069e) (w 0xf6c0be806f031a 0x1d32037c0610382 0x1e5c08680dd8af2 0x1a142c882670012)))) (q (q (q (w 0x9e413b8587157e 0x1b943ab86f30ed6 0x8545d787230e36 0x1c6c4208765030e) (w 0x21c30582a50546 0x1bc1628061042a 0x35a08dc71b0382 0x1adc13d808b020e)) (q (w 0x18408d807d00fe 0x1bc01b86e50e36 0x35e03080530382 0x1bc06b814b0e21) (w 0x35c037824481af 0x233a090c66f0237 0x13c289414b813a 0x112c2b981af03f2))) (q (q (w 0xbe42fe867b0802 0x13e451980bf0eb2 0x15e4223814b023e 0x9e413b827b0d6e) (w 0xaf409082750ed6 0x13143ab86f3056a 0x20d4235885700c2 0x1bc420820b0e22)) (q (w 0x46c06b81cb0382 0x25c13340b7816e 0xae4372820d0237 0x213c036865e823f) (w 0x27fc0c0811f0243 0x1ce405f876113da 0x82c38888350eca 0x1be406b84690672)))))) (q (q (q (q (q (w 0x2dc34285910f22 0x1840e0806f1082 0x2dc0908834817f 0x70406b884100c2) (w 0x143c0c082b700de 0x2fc4ec8761096e 0x82c2348339016e 0x21043b284c501ae)) (q (w 0x1be03081c100de 0x18441a83ff0ab1 0xad4111806d00f6 0x60448b40b78382) (w 0x7043d783f70576 0x2fe0e5806f0e5e 0x127c35b807f0cb9 0x1f412880bf0e72))) (q (q (w 0x2dc372820f010e 0x1bc39787910b2a 0x206a03ec2450382 0x1bc03e86f91306) (w 0x1a844aa407d8382 0xa3c3b540bf8e22 0x4c409982db16ae 0x1b8c03a80d78022)) (q (w 0x20745d086b70aea 0x260c37c86e5016e 0x165403e83e10e72 0x704037872f0f22) (w 0x81416880be823f 0xf8439c8075016e 0x1b943c8859500fa 0x2fe03786f9103a)))) (q (q (q (w 0x2fc59e81990575 0x47e0e08983023e 0x48609b82d30cb9 0xdfc29181a50a19) (w 0x1e5c57e816503f2 0x1a8422581cb111a 0x8cc16880bf0d96 0x1d5c3798121167a)) (q (w 0x165424e85f7016e 0x104c3b286870cae 0x47c1058711012e 0xf8439c83c30dca) (w 0x1cbc3c8862900fa 0x20f205fc1c100de 0x1be4017869d02a6 0x1cbc0de879715fa))) (q (q (w 0x1b9404b87910b2a 0x35c55386b68243 0x21d405f81210792 0x82c38880970826) (w 0x2dc15e86e5023e 0xf8439c80750786 0x18a424e85f700fa 0x1f60e0806f0f22)) (q (w 0x1ec036884f08c9 0x1840e080b700fa 0x1d9201bc03700db 0x6fc397407d896e) (w 0x22843cd40b78dca 0x740a6839b0602 0x4642c5858d0b8e 0x22643cb80c70086))))) (q (q (q (q (w 0x1c8c3c88619041e 0x16441338161021a 0x1d5c37986850f7a 0x1bc048874d0e5e) (w 0x184036871b042a 0x2fe3728739012e 0x1292057c0af166d 0x1c4404d80d78bd6)) (q (w 0x2443a680b7017e 0x48a05bc03700de 0xf8403781c10142 0x22c40f406f816e) (w 0x2fe38886e50d6e 0x2fc429807f00a5 0x1b438d81c100de 0x2dc1f0803700c2))) (q (q (w 0x1e4430c8384806f 0x175c2ba40538732 0x19402e806280c3 0x2462016c3b3005a) (w 0xcb41f8405d8b6a 0x5646f817b002a 0x18e04d822d0bd5 0x2443a6822d01ad)) (q (w 0x12c43b540658136 0x1dd431c8bb680db 0x1ce4215887700df 0x43403286b700da) (w 0x1d3437280370e86 0x43423740658122 0x19438880910e9a 0x1bc07a406d8dca)))) (q (q (q (w 0x244238874c80df 0x1d3205bc0370e86 0x43405b809110ca 0x2de048874d0dca) (w 0xf3c403835908b1 0x3d436384970b5a 0x424216842f08e2 0x107c043809d0d6e)) (q (w 0x1b943a18757084a 0xf8c20180910e9a 0x1ba05fc03700da 0x254a037c1090116) (w 0x2fc03786b70886 0x1c4403683e30ed6 0x1b9401b874300ca 0x209a032c0910e9a))) (q (q (w 0x1c8c2c2406d8e46 0x2fe391858a80df 0x229206bc7230b19 0x1c8c2de41098e46) (w 0x4863918608823f 0x160a091c7230afd 0x1c8c1f741378e46 0x53639184f28297)) (q (w 0x261a0b0c7231319 0x1c8c0c7417b8e46 0x50e391814282fb 0x11ea012c7230049) (w 0x1c8c2f8418d8e46 0x6be3918ac4831f 0xb720dec723157d 0x1c8c2d041bf8e46)))))))) (q (q (q (q (q (q (q (w 0x74e391821a8383 0x2c220d3c723034d 0x1c8c0eb41e78e46 0x1e391800683af) (w 0x59a081c7230205 0x1c8c17841678e46 0x76391801c83ef 0x222a023c723008d)) (q (w 0x1c8c30142058e46 0x82e391876c8413 0x26420d6c7230359 0x1c8c236421b8e46) (w 0x8c63918804843f 0x15d20cfc723033d 0x1c4437c89ed12f6 0x906067886a8473))) (q (q (w 0x90e37c81ed03d1 0x2da122c48b05ad 0x226a05bc725084a 0x194c260426387c6) (w 0xa3e05b80710efa 0x106c4e582fb1381 0x1adc1338443041a 0x9ec3b585910c92)) (q (w 0x1be411c89ed0d0a 0x1d40438761051e 0xde402d8711016e 0xa3e2af891c8473) (w 0xa3c14dc0910af9 0x8e605b8239129a 0x181c147c0910f65 0x4fc37280b7010e)))) (q (q (q (w 0x15d405b808704ca 0x2da150c6850b22 0x9ec35b42a5813a 0xa8638882a1054a) (w 0x21c04887b3091d 0x1cbc15086f9016e 0x207409d42a18472 0x27c37c86b70dca)) (q (w 0x21c11c82a104d6 0x3fc2d940b7816e 0x3dc57482e481ff 0x15d42ca85ff0bb2) (w 0x15ec3e5413b8f22 0x25c3f885f48473 0x25541cc878e8543 0x25c38841ab8356))) (q (q (w 0xaa61ef8464854b 0x5f208fc123023d 0xcf453485090352 0x6a65e28a5882fb) (w 0x9b2164c1a70ae9 0xda2115c22b0f02 0x1e5a16ec31f06ba 0x6944ab41198232)) (q (w 0x17bc12d889885e3 0xca62358b8e863b 0x6b616781ad0cfd 0x177a197c13f0f45) (w 0x5fc37c43338602 0xd8e3ef89ce82ff 0x5643cb804301ad 0x4d437587090416))))) (q (q (q (q (w 0x1e6a105c7910b2a 0x18641cd838306b6 0x275c3a1435b8f22 0x26609b809886d3) (w 0xdfe113854d0a95 0x25321c1c1370c19 0xbe21c2c78b082e 0x5d44a443138626)) (q (w 0x15f20f4c1e903d6 0x1f2c21b83bd0886 0x1d6400987e883d7 0x91c38b43898912) (w 0xf84429838901d2 0x4541b580fd00fe 0x34608a80d10f96 0xf84087843d12a5))) (q (q (w 0x3a4242890681d3 0x242068c0d107c2 0x15ec1e440e9877e 0x2ee2074c0e9048f) (w 0x9321b8c36d06e2 0xe5e1b583898886 0xebe074809d06d5 0x15dc1e0807906e1)) (q (w 0x3f412683af083e 0xe5c193811506d6 0x7ac1b5437181d2 0x27421041eb81d2) (w 0x3a41b5837103d6 0x1f2c1da87b281d3 0xec41e441eb81d2 0x3a60f580e90766)))) (q (q (q (w 0x7ae425830f0c39 0x10f4187c4b30916 0x3f408b87cb0226 0x12cc0f5824486e3) (w 0x1be20f5c0e901fa 0x7ac12642458092 0xe5e458886683d7 0x9d40a389e10e49)) (q (w 0x1fc1cb80b5047a 0xe5e37c80fd013a 0x7ae0f5843d0499 0x5c099813105a9) (w 0xac1b289a50092 0xc3a00bc2f3091a 0x43c2bd80170866 0x3f41b881eb06d6))) (q (q (w 0x244448e401781d2 0x23e419687e8821f 0x12cc51682f3143e 0x3a406880fd087a) (w 0x5e12684d1002e 0x2c92074c09d09fd 0x14ac20f82f900f2 0xe5a0f5c09d00fe)) (q (w 0xd9c3c185750bd2 0x6d417c831903d6 0x27403f852b0842 0x1f2c36981110886) (w 0x5c2bc836b022a 0x146c347401781fa 0x92c09e81b7110a 0x441e1807901ca)))))) (q (q (q (q (q (w 0x3f446f841f016a 0x3443e3807f013a 0xd9c22683890a82 0x122c17c802b06e6) (w 0x5e23580170a56 0xe22068c4410369 0x34400b81eb087a 0x5e03f809d01fa)) (q (w 0x5c3e5843d0029 0x5616b809d01fa 0x5e14583530491 0x1342068c2030df1) (w 0x7ae1b581b78af2 0xb440724015802a 0xb4c04240e58106 0xdac00a80fd0052))) (q (q (w 0x249a014c7cb022a 0x4f400887db02ea 0x27403f80e501ce 0xdac00a80fd019e) (w 0x21601487cb022a 0xbe409e82230101 0x27403f81b50022 0xac37f87e9019e)) (q (w 0x4543e58029010a 0x4600a80fd06d6 0x4400ac57b0121 0xa61d983c88023) (w 0xae34f810b0dd1 0x1fe44c891b0945 0x2060378613068d 0x74208831f0959)))) (q (q (q (w 0x5ea042c47d031a 0x2c3d140e58086 0x8c28740e78012 0x854133410b8042) (w 0x6360fe86f882eb 0x1be20cac1950df1 0x13b437c41b5942a 0x1bbc0cf87408493)) (q (w 0xc1e18386f885ab 0x892187c4d90df1 0x1cc20cec19d05a6 0x1d1c3b386e905d2) (w 0x6c1ae83d6844b 0x2194314831f0016 0x1e4446688990f2e 0x1bbc39f85370e7a))) (q (q (w 0x1bb416e41fb83f6 0x464432879d0e56 0x22643cb801b0016 0x10443c88629081e) (w 0x1e445ec86290e52 0x1cb408c874885bb 0x2c02342dd85ba 0x642df821e8017)) (q (w 0x1e743148973063e 0xcca00cc79110ca 0xbb401e80f70046 0x1f54450839d081a) (w 0x1e7404a85b50c4e 0x15d4342868710ca 0x1be201ec30117b2 0x1e1c39e4047943a))))) (q (q (q (q (w 0xa361468b28843f 0x35a0bac09702e9 0x280418cc01d012a 0x286a00cc01911b6) (w 0x17dc27841fd83fa 0xc7e34187dd093a 0xcb638782e90e09 0x109407783290965)) (q (w 0x18a407e89731766 0x3b2194c3cb0f22 0x1bf436f8019003e 0x2da43c886330e0e) (w 0x7e1e586830cc6 0x25c2fa88db043d 0x198c29e8b69003e 0xf2c3c886830b2a))) (q (q (w 0x17d45e9401f957a 0xd4e0f489ce868f 0x1fe21aec1251055 0x25520d0c1a1045a) (w 0x1e442ca87131212 0x18821b2c6e9157a 0x67c3984367812e 0x25521b8c6f50ec6)) (q (w 0x7bc12743738fea 0x35c323424f8aea 0xb7c5504389897a 0x55c1b18352872f) (w 0x1e6c1bd845886a7 0xbc46e890886c7 0x21c0178352875f 0x1e442ca889901ee)))) (q (q (q (w 0xefe065871e8763 0x23b449443c18762 0x3dc2388362878f 0x1d441b1c7910b2a) (w 0xf3e3418807077e 0x1d1a1ebc42511d1 0x229a1e7c24d079e 0xc5c25f85d300e6)) (q (w 0x55c5208b8d121e 0x268449943db897e 0xfc6454818107df 0x20ea1f9c0a10f9d) (w 0x1f3a1fac713058a 0x15ec1e743f7810e 0x115c13a89b4879f 0x15542d687dd0eee))) (q (q (w 0xfde06582c507ee 0x21c04b85d31579 0x7941ed81a087f7 0x68610181571482) (w 0x200a0f2c57b0f8d 0x274c1c943db805e 0x2e445b483390032 0x1e2c55e853d0796)) (q (w 0x21c017803b006a 0x1e5407688070cc6 0x100606584d70d06 0x1dcc1d8830d0df1) (w 0x100438f430d879e 0xc341e783c10df2 0xf6c076430d8af6 0x7a1e0c71f0f2a))))))) (q (q (q (q (q (q (w 0xc3439883c10af6 0x1be200fc3cf09ae 0x1cc2186ca5707ee 0xc3438f43c1879e) (w 0xf0c04e889a861b 0x27bc19c802f172e 0x25344ae87e3072a 0x21c3bb43cf862a)) (q (w 0x1bfc1ea8b071136 0x289c1e783a71062 0x7c38f857b129a 0x1d4200fc30d0782) (w 0x14b43a8430d8efe 0x7c38f8abd0af6 0x15ec2a0401f8e8e 0xf062bd86d2874f))) (q (q (w 0x282a00fc9bf003d 0xed4024820315a6 0xc141d886f88407 0x1e4431983628763) (w 0xf3e39883638196 0xbc3ba8ad106a5 0x32c17381bb0bee 0x7e00f876a8377)) (q (w 0x16021a9c58f0039 0x26c3fc43db82ae 0x12602483da87ef 0xe6e1cd847d0955) (w 0x163c1edc1e70409 0x17ea200c39b04fa 0x9fc13e814f131e 0xe6c118820484fb)))) (q (q (q (w 0x9f449485fd0c7a 0x56409b80bf0b8a 0x262209bc2c50112 0xa042a98213151a) (w 0x7c40f78929026e 0x1be410780450276 0xec405e80c7078e 0x1d7437a87310ea2)) (q (w 0x15d42ff825709ae 0x1a0c331849d0ce6 0x9f62ff83c68463 0x8c600f82310e3d) (w 0x17321e3c1af0435 0x18641eb440d817e 0x15d43c8879d0b6a 0xc7a1b2c39f06ca))) (q (q (w 0xf5e389875d0a06 0x9742ec87990305 0x83c2ba866f13ea 0x1c4c10a82c507ae) (w 0x1c7c3ae86f50e62 0x53c57b41838462 0x7c25f89368463 0xe6c00e43d78306)) (q (w 0x2264021863902f6 0x4663cb8119093a 0xf5c1b3875d0dea 0x60c00f85e7157a) (w 0x1cc43a8857d0e3e 0x9bc1068b4e82f7 0xc444ce895f0eb2 0xd3c1da8391122a))))) (q (q (q (q (w 0x2b20c1ca41168a 0x1a7c20a80bd0096 0x29040c1804b8df2 0x60e38f82c50ea2) (w 0x1fe45a980771081 0x1d64366426f82ae 0x2454017831107f2 0x12c1da8a3b0722)) (q (w 0x17dc3ba890b04de 0xb140c182751252 0x5ec00f834f0e3e 0xfd2025c01f006e) (w 0x1b3430880bd173a 0x85455e8097015e 0x1c7c38987511122 0x7c1a789990096))) (q (q (w 0x2102025c76b02f6 0x5ec02583e50fe6 0x7c01b857b003e 0x12fc3f9855a8097) (w 0x5ee126804a815f 0x60e0bd82470095 0x5ec2bd81070d6d 0x126c43442478096)) (q (w 0x121422284b30776 0x254407e8183048e 0x7c02588510202 0x12143c4404b82f6) (w 0x29045a686f882f7 0x15d4337859704ea 0xfd20c1c04b08a6 0x15d42cb86cd0182)))) (q (q (q (w 0x20a20c1c1830e3e 0x1c7c3988767008a 0x4fc37c85750bb2 0x131427a890f0fa2) (w 0x1d4404b8118848f 0xd9e3ae86f50e26 0x91c55e871f0e62 0x1dac02584c50cb2)) (q (w 0x93400f81830eb2 0x26600680988307 0x186a123c41916a5 0x118c19c838704fa) (w 0x2f417d83af048e 0x91e1f98b8d02ae 0x83c41481370131 0x31c12386f9008a))) (q (q (w 0x1d443b383b1058a 0x135c3ae86f50e62 0x15d42ec8257098a 0x12c00f81830806) (w 0x42400e82048133 0x4641cd80c701e6 0x1bd439887510762 0x165424e86390eba)) (q (w 0x26455e81378f22 0x13c1b240998e3e 0x59413b818703f2 0xb1449485ed13ea) (w 0x1c4c3a8821502ce 0x1cc43ae86f50e3e 0x12c24e85f70ece 0x13e126876b0132)))))) (q (q (q (q (q (w 0x7bc10985d50501 0x59452086f90bda 0xb143ec892904ea 0x12743c885f70c52) (w 0x7c12b8637157a 0x26602587670e3e 0x4fc13380870475 0xa8a0b3c71313aa)) (q (w 0x9e408182c1030e 0x255446480c70012 0x59c55e81750bea 0x8542ca85910b2e) (w 0x1c4c3c886850aea 0x1bd438f87670132 0x12c262801f0eba 0xdc00f4009809e))) (q (q (w 0xd7c2918352809f 0x19f432084ab0ae6 0x2612680088133 0x1a7c484839f0165) (w 0x93c2e840b38e62 0x68437c882f008a 0x2af41ef82c50166 0x95c3a8871f0eba)) (q (w 0x4dc38f40b38e62 0x12c004824d0166 0x1582059c57d003e 0x288c1f2822d07ee) (w 0x2a9409d41039482 0xe44017851f09be 0x19541da8393145e 0x143c341869f0672)))) (q (q (q (w 0x40c37c882f0412 0x1bd43ae801f096a 0x15f402587670e3e 0x2400f80b3126e) (w 0x2f44d440b3849a 0x17dc1628929063a 0xd9c55e4103893a 0x934004801f0206)) (q (w 0x1cc405987130e3e 0x2f415441038096 0x21c432889908d6 0x25341ef84251136) (w 0x53209dc01f026f 0x1e6c052857106be 0x59e24e8673058a 0x2140a682c70b1d))) (q (q (w 0x10a4213816708fa 0x2f413c827706ee 0xa7431c86730c52 0x25c24e87911132) (w 0x1d7409d8abd029b 0x12c3b3871f0dea 0x2cc081801f0e26 0x26004824d0ea2)) (q (w 0x2af200fc09301f1 0x39444c40b391ee 0x15ec00440e58f2e 0x120c21c82b08013) (w 0x2402741038902 0x40c3e287aa8013 0x1d2c39e404f929a 0x4ee05e88a88207))))) (q (q (q (q (w 0x1d1a0b3c1e30df1 0x5d63a8871f079e 0x21c08c85b91579 0x46639886f50eba) (w 0x83429f85530321 0x165c342866504da 0xfa42b741838aea 0x2db20d0c1910a72)) (q (w 0x84c53389f50302 0x4640c181a10466 0x140c26181cb1442 0x1d742ba85970ce6) (w 0x18e4398839b0dea 0x24a40b28275058a 0x4663ec849d0bee 0x84c4c48a3913b9))) (q (q (w 0x2f420082810aa6 0x46437c830503de 0x1cc449487d902ca 0x18e42fb875d0dea) (w 0x46612b849d0ce6 0x27d410787991315 0x1f6410a831f04ee 0x1d7437a87131252)) (q (w 0x464398849d0bee 0x2428181750e3e 0x32c0e241198ea2 0x1dc20bac7470ce2) (w 0x145428f80a508d6 0x1c7c1628175069e 0x4643a880090986 0x4643a684a50233)))) (q (q (q (w 0x61c291850a8233 0x2af4046808482eb 0x84c54482810b1e 0x1d7429f8571041a) (w 0x21612b82750dea 0x1c0de80890435 0x154c140858703f2 0x1bd43ae81cb010a)) (q (w 0x95c0b286850cca 0x84c0a181b0800f 0x20bc0c485ed018e 0x1d9c37a875d0df2) (w 0xb14003866e810b 0xf1c0fc40078fb2 0xfd413b80c70b0e 0x2140e580070e26))) (q (q (w 0x165c32a816502ea 0x1654314863d0ce6 0x15d434187d90cde 0x1d9c3c8849d096e) (w 0xb143ae86f50ec6 0x1d4400481190e3e 0x1d22003c76b0af6 0x25c05940858af6)) (q (w 0xc743374089810e 0x59417840b38e26 0x1f6445485ef0cde 0xb1406580b304ae) (w 0x1c3ae871f0e8e 0x5d6166867e8233 0x11c4311842500fd 0xd6401180808307))))))))) (q (q (q (q (q (q (q (q (w 0x205a040c9f3070e 0x2540404187817a 0xdc418080f30103 0x1bd43c886190e62) (w 0xd7c00e41898ec6 0x42405288650f36 0x2b4233802f08d6 0x11442818189069e)) (q (w 0x1e442ca80c7017a 0x6263a886f50eba 0x2af40c484c1126d 0x304366817b030e) (w 0x1334265856e8183 0x1c00480c082f7 0x862060c71f0232 0x19cc11a81a502f6))) (q (q (w 0x19bc2f788a902ca 0xb1406087d9093a 0x30600382570e3e 0xc7405e809d11ed) (w 0x61e162866f000a 0x1d9c3b5814d0e31 0x67c0178731015a 0x1d8c389809712aa)) (q (w 0x1e442ca84510dea 0x2af424e867302f6 0xb143378b07030e 0x46400480c10e3e) (w 0xb1405980bd000e 0x2b2003c0c10e3e 0x1a059c0bd005e 0x101c3a340c1849a)))) (q (q (q (w 0x2af407787730ec6 0x46600887910c52 0xca41f680f100a5 0xc045c78407068a) (w 0x1bd43b187470e62 0x14f43c88629157a 0x46400886850cca 0x14e00480070182)) (q (w 0x23ca08cc3c10e35 0x1c06081190196 0xecc4a184b28197 0x46600880fd022e) (w 0xeac2bd8029116d 0xce400880fd0232 0x2af45c78b9108d6 0x23cc3c886330022))) (q (q (w 0x1c00480530196 0x15ec3b040298182 0x15ec03240538012 0x23cc0608029077e) (w 0x14c06040298182 0x21a4212835080a7 0x11941e183d9081e 0x2af407e80bd01de)) (q (w 0x1182032c4850022 0x10941e183510702 0x32e24284110826 0xd4423084250145) (w 0x27cc19983990672 0x3f418080cb01e2 0x18a430c8011157a 0x14c39784850f22))))) (q (q (q (q (w 0x30408089510af6 0x1ada029c029000e 0xecc1a8868b088a 0x25442bd80530792) (w 0x2400880fd0182 0xa400381070202 0x69a004c577000f 0x36a014c5d90b3a)) (q (w 0x15c38d8711058a 0x1c6c1b1872e80a7 0x10c00f40a38e86 0x1d3400480a2803f) (w 0xa1458640438012 0x2c0c588813c8147 0x32e47284668183 0x260218009006d))) (q (q (w 0xf2021c577006d 0xa24571401d803a 0x3be5db8742807b 0x107c21083d30625) (w 0x1e5c316879c81e3 0x10d43aa41198aba 0x3c20c3c4d7129a 0x10f44e340f18dfe)) (q (w 0x272c03a80b88313 0x99c132820d04ea 0xbe44878013027e 0x4e25f834d0fca) (w 0x150c29f83eb0799 0x2e60c1874080eb 0x1cba0cfc33913fd 0x1e5c107802f015a)))) (q (q (q (w 0x1aa20d0c0bd0112 0x11ac3d388c50dfe 0x21b41ef842510ca 0x17d4043808b157a) (w 0x16540d083051132 0x4b41c441a18f22 0xf0c23581aa825b 0x76084801c8357)) (q (w 0x25c04983830611 0x99411a81d28213 0x6c0a3804104ce 0x69405f85068363) (w 0x3cc44087f70042 0x6c407c41bd8126 0x6c62da85e901ea 0x1eaa0e2c3ff0a95))) (q (q (w 0x74e580834906da 0x1d8a0f1c3e112a5 0x2af20fcc425129a 0x7e44bc42139366) (w 0x65e0cb86f883f3 0x1be20cdc19b0df1 0x78437c415782ae 0x77e0ef86f883c3)) (q (w 0x1be20a9c1530df1 0x77437c41ff83fe 0x86628c86f883bb 0x1be210dc8370df1) (w 0x72c0ad42359072 0x8ee40586f882b7 0x1be2123c8010df1 0x72c433424f9336)))))) (q (q (q (q (q (w 0xa060e589d084fb 0x1be214ec1cb13b1 0x268c37c42a3935a 0xb063db86f88563) (w 0x1be2163c5e50df1 0x2adc37c42f19522 0xca64ad86f88627 0x2d12199c1cb161d)) (q (w 0x72c33643458396 0xd4e51986f8869b 0x1be21acc1cb0cbd 0x265c37c435f934e) (w 0xd963fc86f886c7 0x5da135c26b0df1 0x31437c41778396 0xd9e54586f8818b))) (q (q (w 0x1be219bc3370df1 0xb8437c405580aa 0x5e60bc86f885c3 0x1be21b6c8dd0df1) (w 0x1b9c37c43718ca6 0xe2655886f88703 0x1be21c8c1cb1219 0x68c37c439f9386)) (q (w 0xeae4b486f88347 0x1be21d7c3b70df1 0x41437c405180a2 0xec64e686f8820b) (w 0x1be20fec1fd0df1 0x11d437c43b39416 0x72e0e588e0876f 0x1be21ddc51d0df1)))) (q (q (q (w 0x5cc37c43bf928a 0x6760ce86f882e7 0x1be2100c2010df1 0x7a437c416d82da) (w 0xf0643e86f883d3 0x1be2060c0c10df1 0x9bc37c403d807a 0x80e10186f884df)) (q (w 0x1be2024c0490df1 0x4455e41bb8376 0xf265d18abc878f 0x14fa1e6c0070dd1) (w 0xc7c1e7c4cd098e 0x85428186850cca 0x14c372431f8e36 0x130c12b834507a7))) (q (q (w 0xf5e00486e4868b 0x1f0218fc31f068a 0x147c0e380a508d6 0x60405e851712fa) (w 0x85416289f501b6 0x15e418f84c30da6 0x2cc3cb40a5879a 0x64412d86e5063a)) (q (w 0x24a40bd816504ee 0x17dc28182c50fb2 0x15d42cb849d0ce6 0xb1402b831c8167) (w 0x1b9424e85f71252 0x2b6a059c71b0166 0x1cbc00f80e5025a 0x16d418e80c70ec2))))) (q (q (q (q (w 0x96409586850c92 0x165c13b819104b6 0x24a43ec81650aea 0x1274339817b0bee) (w 0x2cc28186e5058a 0x6aa059c71b014a 0x2b44208467005e 0x295c3a140c7869e)) (q (w 0x1c6c37281a101b7 0x15e405280b30e9a 0xf342bc87b3079a 0x9ec0458500814b) (w 0x221c06482ea8167 0x4b62bb83cc81cb 0x12c37440a5814a 0x6fc255404b814a))) (q (q (w 0x17dc31c867305ca 0x5be0b7813c82cb 0xf4a0c8c0430095 0xbec5d941a184ae) (w 0x15dc0c881a08357 0xf742ab41918096 0x1aac10c82f88343 0x12fc27c83290342)) (q (w 0x176c38d80db037f 0x6444db804b097e 0x15e44db8009014a 0xe4417c40098096) (w 0x12fc27c81bf0342 0x32c0c0813a8343 0x12fc05780131266 0x64400881a101fa)))) (q (q (q (w 0x242ba85e9014a 0x87c1f840138096 0xfec08682c50026 0x12fc4db87cb06d6) (w 0x29402581910342 0x12c2bc80090da6 0x1b92004c04b0aee 0x110c0f14007800e)) (q (w 0xdc12b80528027 0x1f43b0404b8dca 0x1f6221894c80a7 0x1d9402b814d0425) (w 0x24a40bd831d0de6 0x130438d804b058a 0x2424e86730bee 0x53402b40a58dca))) (q (q (w 0x5ec337804b063a 0x1c6c162849d0ce6 0x1b9400487650de6 0x29435b807d157a) (w 0xf5c38d85490afa 0x1a004c7b30e9a 0xbe2004c0090af2 0x7bc3dc404b8622)) (q (w 0xb2c50c40a5830a 0x12742fb82e31226 0x2b72057c6850c92 0x7c42c440cb84f2) (w 0xb8c48982610596 0x15d42f4849d0bee 0x2609680088277 0x3b43a1414d8e22))))))) (q (q (q (q (q (q (w 0x2f1c3a6417b805e 0x109438a83490726 0x6460a6857d0ffe 0x1d343a180570305) (w 0x2ef44b340578322 0x2f40bd83e10ffe 0x1e5c07b874d010e 0x15d42da8057005e)) (q (w 0x1d0a02bc14d0e36 0xce422d8191806e 0x1c6c3c886330f6a 0x64202bc057157a) (w 0x1c6c02b802f01da 0x1742ba40578dca 0x2af43da834f00c6 0x5342be80570962))) (q (q (w 0x53402b82ad00bb 0x2af4296874280c7 0x18c372871b0e9a 0x53402e84c1126e) (w 0x5ec38d405780ae 0x15e02b80370dca 0x2bac4a482851615 0x1760ab803d058e)) (q (w 0x27543d680a10acd 0x9ba031c157129a 0x6ec35f40ed92be 0x65c42681ed101a) (w 0x1b940178157027a 0x1c6c0318abd01da 0x2c2c13a828b050a 0x15c0a6803d00ba)))) (q (q (q (w 0x158c585405d8afa 0x174031c4c509d2 0x15f402b814d02ae 0x280c179818680bb) (w 0x21c280857481db 0x8b41b3836504ea 0x5340ab805d0dca 0xa5c060405780ae)) (q (w 0x8f43e5836b048a 0x4f202ec00900ae 0x6043c982970782 0x9143da833913fe) (w 0x443e5836b0222 0x5ee5308818829b 0x91436b814d126e 0x17434784c10f96))) (q (q (w 0x2402b823d0022 0x3041418b0a80bb 0x3063e5836b048a 0x8f406080490f95) (w 0x15e402b805d0012 0x261e68577000e 0xdc00480db0dc9 0x15e437283a30e36)) (q (w 0x3cc46d4009879a 0x4b400440498032 0x15e1f1837e8013 0x1c2bc800907ad) (w 0x2405380068013 0x261cd83da800f 0x1b02003c12d000d 0x1a02ec729115a))))) (q (q (q (q (w 0xd3c3af40c18532 0x11c26180db800e 0x1a023c007069e 0x27fc3b3412d86e2) (w 0x5360038a070672 0x1c15d807b1035 0x65e10e8006830f 0x1a0d0c223000d)) (q (w 0x66400341bb85a2 0x66e0cd80068333 0x1a0dfc22f000d 0x34c00340d581aa) (w 0x33e067800681a7 0x1a0e3c2b3000d 0xae400341e3856e 0x85615a80068427))) (q (q (w 0x64a10cc2bb000d 0x30406641938182 0x6560ca8006819b 0x1a10ec229000d) (w 0xb4c003421f8556 0x8a615780068447 0x1a117c811000d 0x225c00342598b52)) (q (w 0x56e0ad800684b7 0x1a123c247000d 0x8fc003426f906a 0xa5e2e08006847f) (w 0x1a14cc9e5000d 0x24c400342ab902a 0xabe1588006855b 0x240a158c893000d)))) (q (q (q (w 0xb0400342b38182 0x6d60da8006856b 0x1a15bc821000d 0x22d400342b9917a) (w 0xb063c080068577 0x1a162c7bb000d 0x30455a42c791c6 0xb4e473800685a3)) (q (w 0x1a175c89f000d 0xdd400342f185e2 0xc7647d80068623 0x1a18fc8ff000d) (w 0x3043904329927a 0x70606081c0868b 0x1a1a4c0c10b49 0x72400343658e3a))) (q (q (w 0xcce19980068393 0x1a1b8c96d000d 0x2d54003434d869a 0xe464b5800686eb) (w 0x1a1d1c65d000d 0x29f4003435986b2 0xf365ac80068783 0x1a1e9c86b000d)) (q (w 0xd8c00343d7901e 0x2a6054800686c7 0x1a1eec939000d 0x251c00343df92ee) (w 0x9ae135800687d3 0x1a1f5c93b000d 0x1bec003417782ee 0x16e02d800687db)))))) (q (q (q (q (q (w 0x1a134c269000d 0x166c0034337866e 0x1a6034800687e3 0x1a1f9c9fd000d) (w 0x15400342c38586 0xa5614a800680ab 0x1a1fac77d000d 0x9c400341b98372)) (q (w 0xfde495800684e3 0x1a1c4c389000d 0x21e4003439f873e 0x68e0d1800687f3) (w 0x1a18dc31b000d 0xebc00343ab8756 0xfee4c98006875f 0x1a028c051000d))) (q (q (w 0x7f40034105820a 0xffe437800683fb 0x1a203cbcb000d 0xefc00343b7876e) (w 0x6760ce8006877f 0x1a120c241000d 0xc3c003440f9066 0x10560608510861f)) (q (w 0x1a20bc0c11165 0x14140034307860e 0x5b60b680068833 0x5f205bc0b7000d) (w 0x8ac003417d8182 0x6f606081bc800f 0x6c2115c0c1046d 0x30409d41b18182)))) (q (q (q (w 0x4ee11a813c8183 0x59a0dac3fb036a 0x25c4aa8267005e 0x59e38885e90b6a) (w 0x1bac38481ad0d79 0x8de06a8218846b 0x16d401780f70dc9 0x13f4100441b8aea)) (q (w 0xfb442b8759075a 0x67c3da43ad87c2 0xeb402887630ece 0x6040fe81bb027a) (w 0x144575419f8336 0x57433f81ed075b 0xaf40cf83a30266 0x1cc20aec037042a))) (q (q (w 0x1c4c37487630b56 0x1e4431483e1157a 0x66c0ae881b0786 0x1b3c36e81ac82bb) (w 0x5720cfc5f512a2 0xf944e5415d81aa 0x5760cd84c102ba 0x87c0c0814d0ec5)) (q (w 0x1d8a0a6c19b02ba 0x5340df421f9726 0x384033414d82ba 0xe7a033c2db01c6) (w 0x5c403383bd090e 0xb8409e826f109a 0xd8c1fd804d00f6 0x8dc06a8067861e))))) (q (q (q (q (w 0x11c0a6803703fa 0xd7c1c5820081c3 0x4f409d846910ae 0xfec10c807b05c2) (w 0xdc06a81fd030e 0x2a2070c0e1029a 0x11c08a80d300ce 0x11e01b81fd0336)) (q (w 0x1b22033c0d10765 0x19c2a0881b0602 0x4440698055012e 0x8f402381150f96) (w 0xdc0fe80e1078e 0x67c11a40438086 0xdc2023c5750b6a 0xeb2070c3cd07e2))) (q (q (w 0xddc05540e38aee 0x8bc1eb8979010e 0x38407183f1157a 0xdc2bb83f7032a) (w 0x91436b40ab8086 0x2ac08a87cb07d2 0x19fa055c04306ea 0x2ac0f680d10f96)) (q (w 0xdc0218375057a 0xaf418188ba8157 0x9341df881b06ea 0x10c01b85770156) (w 0x6fc0e3404381aa 0x1d0c5ba872e8157 0xf2c3a140e18ec2 0x536152879681c7)))) (q (q (q (w 0x206417d80e31765 0x16d404b8955005e 0x17d438840e38aea 0x5762ba85b5157a) (w 0x4240b1c64d02c5 0xbec0b14171835e 0xbc07388190246 0x188c19281710f2e)) (q (w 0x1c440298765179a 0x32437987570ec2 0xe24343864b06f2 0x1d0c0c187430986) (w 0x2af4071871081cf 0x1b94261838901ce 0xbc12740e38086 0x66c2ba85b501ee))) (q (q (w 0x66c11f80bd0dca 0xbc0bd40e781c6 0x1c442ba85b512aa 0x1b9426083f5157a) (w 0x38e02180e301ce 0x5f2070c0e10ec9 0x14c3978765003e 0x130c1c481830192)) (q (w 0x1a1c32b85750b6a 0x104c1bd800a81cf 0x25c4aa80c908aa 0x39c55e83470796) (w 0x11c450b80e10252 0x18cc32b8743179a 0x1a1c38885b50c52 0x1b941c485750f22)))))))) (q (q (q (q (q (q (w 0x38c05b800b8986 0x2dac18340e18086 0x1c4407080e7957a 0x58e16a872681c3) (w 0x2c6c238887f1109 0x1d5c3978765003e 0x6c21481630de6 0x17d404b895505ba)) (q (w 0x16d431c80b7157a 0x3843888575093a 0x10c071800b0dca 0x2c08683b68017) (w 0x66c082400b8e9a 0xaba070c00b0aee 0x2f40c140e38986 0x1c4c07387470346))) (q (q (w 0x15dc3a880430dd2 0x33c09640e78016 0x38407180e7022a 0x256428740e18086) (w 0x87c3b38181179a 0x3843a38051020a 0xf9c09040e38086 0x148c19c858f110e)) (q (w 0xc941cc814b0726 0x2f344c483a115de 0x19c434f87670c46 0x1d7437a80510e8e) (w 0x15d424e85ff0ce6 0x38400581fd00ce 0x15dc38980e30086 0x1f2c00589bd0016)))) (q (q (q (w 0x38400581fd00ce 0xf9c1ce811e81c7 0x7c09a8b1b110a 0x1cc43b38623179a) (w 0x1d1c3ae86f50ce2 0x127431c85750b6a 0x38c02186e90e26 0x2c2bb875101c2)) (q (w 0x181425389bc81cf 0x150415380550602 0x1a3c08887c70f96 0x38c07383c7047a) (w 0x2e021800b01c2 0x130c0cd8105055d 0x28dc1dd40e18086 0x9b4169824b0bba))) (q (q (w 0xde42be807100f2 0x16c11683d3058a 0x2c021819b01c2 0x24d417d832e81c3) (w 0x1d9c03b881902f6 0x1d4400180510ec6 0x38e005804301c2 0x60436680cf075d)) (q (w 0x1cc43b38b75112a 0x18cc37487630e8e 0x10c34386570f22 0xfe43a880e301c2) (w 0x10e00580e10982 0xd92070c8ab0cfd 0xa1452140e3848a 0xf40ca81e1027a))))) (q (q (q (q (w 0x10c2bb826a81cf 0x11cc5c7400b8016 0x12041ec84648087 0x4460a686e4821b) (w 0x2c2bd80910015 0x44601781108017 0x25c20a801f0e61 0x47e2fa89f6803f)) (q (w 0x2af444c809713ed 0x4b606782d68243 0x22ba0a5c8d515d5 0x2af43a387130796) (w 0x4442ff814a82c7 0x139440c414b8aea 0x90a0a5c1110296 0x206a0b8c67f005e))) (q (q (w 0x7fc151417b87ca 0x914111811282fb 0x78c1fd81b5027a 0x103c33483ec8227) (w 0x16ba0cfc94d066a 0x255413c85b50132 0xb8a04cc09706e6 0x6cc33c41c78cb6)) (q (w 0x4bc29181f50ae6 0x2fc0e38279004a 0x1a7c04c80330062 0x1bd43a887671682) (w 0x4fc0f086e90eba 0x19c0c08951075a 0xc4c09e83110466 0xaf40ca819b098a)))) (q (q (q (w 0x2c0ee8532804b 0x2af401287128063 0x67c018857b004b 0x2c14d819b098a) (w 0x27540f088188063 0xa82019c19b062a 0x1d1c36683cb0186 0x1ba40ef881905f6)) (q (w 0x4f41888713004a 0xcc55e81950626 0xc42bd819b098a 0x68414d800b042a) (w 0xa6c0058313027a 0x960cd84c5032a 0x2f5c3cb837d1765 0x1ba43a88731012e))) (q (q (w 0x4f40dd871312a2 0x6540cd84c50626 0xf0c1f0857b157a 0x9414d800b1036) (w 0x30c0d640258336 0x1d7437a87510e8e 0x2662bd803192a2 0x2620cfc32d0e01)) (q (w 0x85437480250376 0x66c2628313027a 0x960ca800b0536 0x1c0438282170d79) (w 0x4f20d6c6d10e1e 0xa6c26283130342 0x66c01281950016 0x6ce17481e4804b)))))) (q (q (q (q (q (w 0x45418983110279 0x65426280250af6 0x9614d800b0336 0x1ba20e3c105030d) (w 0xfec09e82230132 0xa6c0e380c503c6 0x2660d180250016 0x80c1d381870365)) (q (w 0x1a3c08a87cb00aa 0x26407e83c70af6 0x9614d80250346 0xf8c4a681510a95) (w 0xf94507832880ab 0x2c40fc87a08133 0x293c4a88125123a 0xa440ce825304a2))) (q (q (w 0x1d440b9813d1032 0x135c02887130e8e 0x6540cd80670af6 0x26402a8abd0636) (w 0x941ff81bf0dd2 0x5ec02ac29b0016 0x152a033c0250336 0x5fa04cc25307c6)) (q (w 0x133c149853500b2 0x152c48882f70a56 0x13dc5ca804d07c6 0x2c04c813d02e6) (w 0x9410a81950536 0xc437440598336 0xcfc26785348063 0x2e5411d831705e6)))) (q (q (q (w 0x6ec09e815309ee 0x85403380590062 0x66c14d800b0af6 0x792018c055032a) (w 0xe9c0bd84b506aa 0x1f2c0dd8203118e 0xc407e82d70d1e 0x6040cd81bf042a)) (q (w 0x8fc14d80250af6 0x11e45c74025804a 0x1c4202ac6d90063 0x3544a88055176a) (w 0x2c3d48abd019e 0x9405e819b098a 0x19e06a802480b3 0x1b943a681891131))) (q (q (w 0x107c21286210f0a 0x1c4067807912a2 0x2660338025017a 0x26455e83471309) (w 0x1e442ca863300ce 0x66c01280bd00b2 0x2544018885e80b3 0xf1c05e80d5019e)) (q (w 0x16601280590063 0xec435e80430e0d 0x10e55e8899012e 0x16b44038ba30e8d) (w 0x2af440987130bea 0xcc067857b0dd2 0x131401280bd0016 0xce03380590336))))) (q (q (w 0x204c20f8bbb0205 0x15ec03880cf00f2 0x1640cd8025017a 0x2af204cc03300ce) (w 0x19c0198099044a 0x33c08a40338336 0x9402c80330af6 0x66c167814a8067)) (w 0x25bc4b08951157a 0x94114839101aa 0x2cc00b0066 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,9150621008333282426977),(2,986406528108871734),(3,103366442541170),(4,123323420558933361697226777),(5,1884206),(8,1761313),(9,136903896260761),(10,225),(11,616563963000163936112596926579),(12,1282431700738532139905783645206867781380947978),(14,26125624200351757662704620084062555026105867288586),(15,71950266655085739370168068016483598367),(18,136351656919086),(19,1058472921126355058),(20,130869909538296972857040910),(21,16644177953),(22,68009715026031669142495374),(24,10402816033),(25,1116992774622568494),(27,1966299),(28,79170139185167),(30,136901479964718),(33,2576040999656851905168754892991973029671329818),(35,6715317457704299266074),(36,1282431700738532139905783645206867781380857866),(37,1040448076048335047),(39,8523409192380924551282),(40,16644169774),(41,1080992568865349731),(42,8043298377925281423386),(43,136903627546738),(44,74962256185607579316371488),(45,12281856078),(46,8265069172312930631712),(47,1843230),(48,391843957598060575),(49,75264266387669292573155374),(50,6937141223661031260738377006440475),(51,136354140176430),(52,100615649935474),(54,32342455257719094366240774),(55,218255339896838),(58,111838108831314865575084082),(62,1121523315238363289),(63,65289926773522866186215450),(64,3724368744993824620565539639631365104503808014),(66,132506587021408),(68,8080367521303252688919),(72,1966305),(81,136903627563189),(82,11142315362309238022189),(83,16712073249),(84,129204562903086),(85,12617859186),(86,1058466322848104590),(87,2089335806804727957309591250026528),(89,130872344540039350153633817),(91,16107888754),(92,569518312461003295929179299866),(93,61964384938171274156474513),(95,222653386407942),(96,2312442299751138332531257260654624),(98,1085494515199189038),(99,4766908537162942745316768503562271),(101,59485042147181790077332196881682710562),(102,1270064574820999178),(103,1286299),(104,132503030603822),(105,14698127515),(106,1794203),(107,224852409663494),(109,129207314800754),(110,16712073312),(111,391843406298734606),(112,15089887038648113971232),(113,113811064496174),(114,144296340892044281988711944241994879197211),(115,1121496924005982254),(116,1035946125620879474),(117,66498484090639526938230929),(118,1121523315238363278),(119,12987588811655370965024),(120,8523382168583398432918),(122,1288047087694594070),(123,1288047087694594062),(124,1288047087694561294),(125,32342123373969347006685210),(127,554663030772336848386302378015),(129,70730425570698803507068954),(130,136353334771758),(132,193140409412957761349448032266),(133,58830448975883),(134,1013430326977052786),(135,1117009268505239666),(136,1080963975724326944),(137,7637717750821719228449),(138,15033663521),(139,10201727009),(140,571990863640075441368765554710),(141,11437373169107428753439),(143,86446497956982118374694938),(144,8301998703547261378586),(145,213857293385734),(150,1269793),(151,14905419600110310195234),(154,10551947481160811274251),(155,571994494771501847447356047391),(156,9187523502030688821363),(157,810742502336348206),(158,12081004712),(161,31133529438104465258635274),(166,8855256858343669751822),(167,10847144912192706764806),(169,127004935774254),(171,127005875298350),(172,15089589791725851959306),(173,8486331036854419079215),(174,8855401025758547927066),(176,14942272545964605792262),(177,74961444560393529729794079),(178,4594089639962832381113073705209172702362091552),(179,71949333500826821330046593944657330207),(181,1612345298024603689),(182,8670951612623296028718),(183,101716906573991),(184,747630526579605519),(186,3221594144),(187,128657558978607),(188,1040455770146414638),(190,1040424983753531438),(193,7932536850888888934426),(195,1053962723153756314),(198,132503030833198),(199,1823983689890258959),(200,1966170),(201,1342130966025822218),(202,11611234350),(203,12282405043),(204,15772000427),(205,15771983918),(206,8375578500523533156398),(207,579421832443605242671085830175),(208,1482931),(211,1072086298937728802744458010638),(212,517972787999858726),(213,109407246106646),(214,8634058124476749676598),(215,14351814606019314769930),(216,1072090532207275337998464704534),(218,93468824289326),(219,15100739617),(220,100616924930162),(221,12685058205),(222,262474420197709230964178378775),(223,1466482),(224,3320567071050024697862),(225,1630361895557537869),(226,995412629731557490),(228,1085496714423672977),(229,71032915266509249379713071),(233,8523382168583600185458),(235,1022662088029581465168818470943),(241,12617859226),(243,15052993577442018426905),(244,833264898251276334),(245,1245217),(251,30226429398166602210934808),(253,4543799557756877097648252462030870),(255,97318121644078),(258,123323420558933362301591584),(259,8892371075658583056529),(260,3689560502618242146321),(261,450639494108667310295430193177),(263,355810211233259542),(265,103366039781530),(268,11946770586),(269,103915459821614),(270,1499315),(271,1117021365884313699),(272,824258247879999602),(273,12684992669),(274,9150639022733335093335),(275,12148170866),(276,12684976283),(277,34458075482579291158675490),(278,12282388594),(280,50184320121860138040179832348880232454),(284,16174415905),(286,12214255649),(287,11409768562),(288,100616723734642),(290,113809185431598),(291,129758144315438),(292,1121523314097201198),(294,16644833313),(298,75264635128894884081279129),(300,100616455241842),(301,16443154602),(305,1040449725315334258),(308,129204428587054),(309,16107626542),(312,1049439330035351702),(318,1035928531555762223),(320,1040455772025569327),(326,75263602079690012673384598),(327,1966113),(330,1040440377856041074),(331,1540266),(332,1080993118353178778),(333,2031856),(334,8523413693780991590447),(335,117659959230487),(337,1040428282355720238),(340,990912328974418034),(341,136904365744242),(342,12282282134),(343,1058470171877425198),(344,16376103026),(345,168229104672791),(346,129203757498414),(347,12416622746),(348,1117016964818460786),(349,824252201572737178),(351,12322780866295170981919),(352,1540247),(353,100617461899414),(355,101167352037490),(356,30224916589484681816432654),(360,91284894117780385517895718),(363,1277985),(364,53330005327897),(373,124257230577778),(374,2332724718724998253256490438705158),(375,3652689537967054733318),(376,1022418831782789166),(380,14228750536),(382,32342566095827116572925966),(386,355810211233259546),(387,86446866464004036719018015),(388,12027664488512367419398),(389,12027736546106405347334),(390,12766263914866007425050),(391,129202952192046),(392,1482909),(396,2028481147634597968354645616287754),(398,129207314604146),(399,15168397426),(404,14765744242),(405,75264487744112170787610739),(409,126458267099183),(411,8892154900677513232430),(413,113259898847265),(417,12765628834200420605963),(418,8043185755498802659334),(420,34457706651298199509360650),(422,126456119345199),(424,8302021240248908120221),(425,1121523315976249390),(427,1035907085977788447),(428,128654807089199),(429,436892599731879950),(430,554652754386361290527830343824),(432,13283268078368901627942),(433,129205233991726),(435,1040432681274720302),(436,100954161428939081547038734),(437,15033630753),(438,1085458779393343534),(439,1067469673812541582),(440,14429913271),(443,66194370657973198062354454),(447,136903292002418),(448,1040432129639333934),(449,179772432924678),(450,1040449725315358862),(451,1504245711217672206),(452,131957167767598),(454,8855491117547875131471),(456,12617752690),(459,93694961001327506592374815),(461,1585320400450592800),(466,103371201177185291808202822),(467,132504976212001),(468,75264155662188648540119154),(469,8523418179786486661166),(476,698121170335785047),(480,120960977551517),(482,481935193746874447),(483,704545),(484,12766110732555360362522),(487,203417369485362),(488,123624471422193758974001184),(489,100616723710066),(490,118211795902578),(493,1010265461218782099026634604569),(494,986388935117963421),(495,136901345632370),(498,14698569842),(500,12684951709),(501,103366375194738),(503,71032915316054894205812850),(504,101716369662106),(505,132506923581613),(506,15168364658),(507,14698340522),(509,12148097178),(511,12617728114),(512,58488060295680909584238072413102014489),(515,1058466873409642653),(517,247723820377620494),(518,164379270135814),(519,14698602698),(520,1540279456911376406),(521,1540278906820018198),(522,8782565635006296249892509514383366),(523,34457595844717575797997599),(524,15772000413),(525,131950992162842),(526,27808651527870649867673614),(533,1080987070233772121),(541,1121523315909517519),(546,123709622419609),(547,136903761952921),(548,1058472920589369458),(549,1441283832623267872),(571,199018785882147),(585,63778184716348),(588,981897974974750798),(590,413),(596,130872971697813208642543630),(599,1080987069696835665),(604,194620672491619),(605,194621209362531),(607,129208120270962),(608,15705358563),(609,15436898419),(610,15705333875),(612,224307419086888),(617,8302025743848803926161),(659,1085496717511073962),(664,131957301805228),(665,1085494518957351078),(670,1666451723256750181),(677,134154512908402),(678,136905640812658),(685,1017933926604423282),(694,136354476015709),(698,432),(711,15089887040847405711394),(712,3449143),(713,3481903),(714,3514655),(718,166029410197518),(721,3318043),(730,3547423),(731,14499591230488700059682),(733,3187043),(737,3186983),(740,3186987),(743,3318099),(748,3547439),(749,1080993118353580239),(750,136355885252793),(753,3383607),(756,3547447),(757,1121496924475826326),(761,13208332681418425950255),(762,10551929453568162258970),(767,3547457),(768,1058473471284658290),(778,3383631),(780,3514703),(784,1490998),(785,53332421574688),(788,3514711),(791,72544220164525770350887084),(792,532359555005559852862892752910),(793,3514715),(795,1040451924875927735),(797,1288112508703596558),(798,3514721),(804,3449191),(805,3481959),(810,3416427),(811,3481963),(812,1085494518957662409),(818,3449203),(823,4026990624),(824,136354072371293),(826,12322906976431257542670),(831,4026925088),(832,16711598134),(833,416),(834,420),(835,424),(838,124259109585010),(842,113259361976353),(843,981863890114289680),(844,106393737249296278226206736),(855,8043600154838469697559),(865,16174923854),(866,16711385121),(895,119311441690777),(897,8486186851289478258711),(906,136903762043084),(921,8043744286519219970071),(922,6714970653592272502815),(923,16711286817),(935,16107372577),(940,121510733349021),(954,3383583),(957,3221487645),(959,1558298803491651610),(962,8855418993431571333149),(965,1040449725315334286),(966,3383599),(968,428),(969,96768432914478),(971,17594266599438),(973,53332488618016),(977,517972787932479526),(978,986402131404865678),(983,8523382168583801094294),(985,16107962401),(990,30790016974870),(993,136355885293748),(997,15033565217),(998,8634058129426230091926),(1003,255041945181199821217651351566),(1011,238048294338592),(1013,2029358041783033077782),(1014,10588822941716789379103),(1015,195611453197918226425913270294),(1019,463901001410535438),(1021,3416445),(1022,7600878297069910605872),(1027,3416411),(1028,1058472920119394418),(1030,2066251526631850164238),(1033,123159933321309),(1038,131955220144143),(1041,134704403030131),(1046,136349642858551),(1055,481935193209544730),(1057,7416487435123968778406),(1058,131951059410991),(1062,96768433111086),(1066,118211594494102),(1067,120410617782426),(1068,15100739608),(1069,2957639),(1072,1040445322906222615),(1073,1914056233065988110),(1074,53332488683552),(1076,123709286916241),(1078,986407080079573106),(1081,6715263390866586460175),(1088,463901001343385614),(1092,8671010163818981802098),(1094,175925618802717),(1096,8892389116448727556303),(1100,17594266632214),(1101,1040449725517127830),(1105,1085494518957400233),(1109,1842027227269890082),(1116,247614305093061503704348508170),(1117,14161477815),(1119,8634112154473641828406),(1121,16711352353),(1125,1002817873374779577945752330262),(1129,71032952232058840738758770),(1131,247724370401951767),(1132,126037084249176273226006554),(1133,19109721485375612037220243545558081558),(1143,1666430276203339874),(1146,131953610391609),(1150,14905419605058649391138),(1152,8707921672962383143112),(1154,1085496717980950733),(1157,86446867058562757462065183),(1161,3758489632),(1167,96722773211589328304013344),(1170,1085496717980852429),(1175,63779392733266),(1178,118209782366374),(1183,1666395090622799925),(1189,100954161410918086504693774),(1190,127008090284239),(1191,136903627759817),(1192,1277980),(1194,10551929453568162258958),(1200,15167873138),(1201,1630397080533745738),(1202,1085496716369961130),(1207,127008023109787),(1210,1121511768352768114),(1212,1117015867252736089),(1220,1711543786435682336),(1221,14315123789751940145186),(1223,14905419600110645796898),(1226,25841274978329),(1230,124807925784691),(1237,1116992773346951200),(1239,8523382166934332252302),(1240,1974302),(1241,124259512541298),(1243,30),(1250,103915862761628),(1251,1013393482733314071),(1252,517973337956999210),(1261,11031603344631304355874),(1263,26391433527334),(1267,8486511180284925698087),(1270,1080990366620311591),(1272,1085491219280551951),(1275,15100985398),(1276,123155772080189),(1284,1040455773099507878),(1286,644071375254192175),(1309,1058466322915647630),(1313,12349530278),(1321,927841582420713487),(1324,13208386729564038815782),(1330,30789479956497),(1331,136351522848936),(1337,124806650757288),(1343,130872972157180921396854798),(1353,10551893420373096783894),(1358,1117019163639275559),(1360,11437373169657520111647),(1374,1753174),(1387,13283268113553609736232),(1389,15054155509445018583078),(1391,103916131229862),(1397,96768164479022),(1400,1711431636585504828),(1406,10551893412126692392977),(1411,136351656902713),(1413,127005942538286),(1418,1080983759416959003),(1419,1080983767805583387),(1420,127005942538409),(1423,1441283832623333408),(1438,131953476337832),(1440,136349911621725),(1441,131951865110621),(1457,126450683093025),(1460,203417369329699),(1461,287),(1465,104580717400684026562592794),(1467,1085481322938507406),(1468,17044175241230),(1477,1121496924475957398),(1479,517964540790104090),(1487,93469629595694),(1489,12765664863547799822362),(1491,85214298890262),(1497,47834259308566),(1499,1585320401255989280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563224 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x16b43a382cf11b1 0x2af438986e90bea 0x3544b789511026 0x2f402c857b0722) (w 0xcc01280770452 0x2cc0d640598016 0x10f442c86e50aea 0x107c21184e50afa)) (q (w 0xe444b0807100f2 0x66c012822901aa 0x26601980590016 0x26437281210af9) (w 0xe4204cc025017a 0x2c601980250452 0x4cc1ae805106d9 0x1f0c27285dd089e))) (q (q (w 0x215420f842307fa 0x258403c806b0562 0x9411480b100e2 0x2c01980990af6) (w 0x204c02381028167 0x19c0598abd0162 0x2f402c80990af6 0xb5a02cc19b004a)) (q (w 0x8a401980590722 0x1e42114033804a 0x2664ce805980e2 0x132058c0330209) (w 0x26745cf884d01a2 0x9a2026c2af00b2 0x204c5d140b380a2 0xaf43f340d18e8e)))) (q (q (q (w 0x15ec06882970c6a 0x13455e80b303da 0x2c403380bd019e 0x136019876b004a) (w 0x14601980510f25 0x1d1c398883f0d99 0x2c403380cf0ece 0x13601280bd009a)) (q (w 0xc602680310049 0x139437480590241 0xcc42689610afa 0x9405e800b0062) (w 0x1340f6877a809b 0x4b401280cf12a2 0x1e42a5404d804a 0x63409e822704b6))) (q (q (w 0x2c02680c500a2 0x9601280330062 0xa5418b82f5021d 0x9641f582b7027a) (w 0x65402d8379058e 0xc60ab822d126a 0xb02019c26b0049 0x13a409e827115be)) (q (w 0x66c0ca84c51146 0x2c012803302ae 0xd9c1788532809b 0x1344268337031a) (w 0x2c012803302ae 0xeac1c080308067 0xcc1168b0b0572 0x1fa012c00b004a))))) (q (q (q (q (w 0x1e143a184250186 0x10a018c6e50e9a 0x204c3728031162a 0x15e41888951006e) (w 0x13141a9813d0342 0x65400580250336 0x15e418881148063 0x66c2628353027a)) (q (w 0xc401281950016 0x1ebc0888abc8063 0x8640da807300f6 0x78a019c0310016) (w 0xc54124813d0446 0xe943f3862a8087 0xbdc4118569084a 0xe3c0f682470a62))) (q (q (w 0x92427d82a305f6 0x106415e83e905e2 0x1361c4830f06c6 0x78a028c1670ae9) (w 0x166262817907d2 0x940218abd009a 0x10e01980310016 0x1072026c7ed060d)) (q (w 0x1b9402687050796 0x21944fc80fe809b 0x1f440984250dca 0x2c012843b129a) (w 0x8344e2805080cf 0x2af410c81e30dca 0xcc021803100ce 0x4f2021c03107f6)))) (q (q (q (w 0x67a028c41902da 0x14402c40678236 0x10c01980310016 0x108c0268abc8087) (w 0x204c426813f133a 0x15e44a8802f138a 0xd8c106807b00e6 0x941c480a9061e)) (q (w 0x13602180330062 0x86c0178b1701ed 0x1b943c88595027a 0x5e402181e300a3) (w 0x134018800b098a 0xce01883fb0066 0x10e08f80550d75 0x204c5c7815d0db1))) (q (q (w 0x1e442ca8043157a 0x33c06a896f157a 0x10e01980bd0016 0x1b6435d847916e5) (w 0xbc04c82b4809b 0x2f43c8859501ee 0x201c1e4873280ab 0x1b94341889900aa)) (q (w 0x15e44098389017a 0x40c0c1874280ab 0x2af405e85791026 0x1654319804d0bea) (w 0x15405e81ad0f22 0xcc02180d5019e 0x5f409e4033804a 0x15e408a87cb0832)))))) (q (q (q (q (q (w 0x5e408981868087 0x4ea026c00b098a 0x9439b80e3048a 0x83403386e480ab) (w 0x17a409f83e90426 0x282436283c70aea 0x13140bc804d00aa 0xc401980110086)) (q (w 0x1b12021c00b004a 0x94019804d819e 0x13401883fb0086 0x2baa018c0250066) (w 0x532019c24503fe 0x2af437282bd02e2 0x54c01883ff016e 0x10e0058195027a))) (q (q (w 0x25c24c8afd0d2d 0x1e44388879b0b2a 0x13625786e50e9a 0x10e0188043047d) (w 0x1b9405a829f1131 0xac409289750abe 0xe44038807900d6 0x2f42bc83150066)) (q (w 0xc403b81530452 0xce00580250492 0xc5c02681ff1085 0x25d42af841f157a) (w 0x1c403c82b101aa 0x92403b82290af2 0xcc0058153004a 0x10c0ca813d0062)))) (q (q (q (w 0x13616d80aa8067 0x4c406a8051052d 0xcc02180cf009a 0xce01280a70062) (w 0x1b943a68b15008d 0x15e402b83e5157a 0x4cc0ce895106fe 0xc401280330556)) (q (w 0xc4012803307be 0xdac0dd82548087 0x89c2a6804305ae 0x9401885790066) (w 0x2712018c0250aee 0x18c05483630576 0x39c1e9803d109a 0x55c521828503d2))) (q (q (w 0xce018800b004a 0x2f414588c30835 0x290c14281e90066 0x2c0188157004a) (w 0xcc0c6813c8067 0xa140f480e7109a 0xc40ab803d1486 0x1ef2005c00b004a)) (q (w 0x1a142c882610e06 0x1e5c0de80f6804b 0xce4ed82d08063 0xf63a08161025d) (w 0x10e108827704c1 0x263c33f82cd05a1 0xec037818f0b96 0x1bcc28180310082))))) (q (q (q (q (w 0x1a1c2c987570dca 0x29406580ae808f 0x11c026c0530eca 0x164c32585910086) (w 0x1e4434386850b2a 0x1d5c388876113da 0x1dac053800b0de6 0x16542ce803080a3)) (q (w 0xc634385930f22 0x63c177898f02e9 0xed41ca82fb09ba 0x1cc434f804302be) (w 0xd43ae86f514ce 0xbc02080450076 0x140c00581470062 0x192c02884c307e6))) (q (q (w 0x1d8c34285910d0e 0x2b6a02ac7130dd2 0x24c0b4818b01ae 0x136c3cb87f71102) (w 0x15e343864b028e 0xbc0228b770e61 0x17cc02b869f05f6 0x1bd410f87670412)) (q (w 0x15e343864b0eba 0x166374800b0ec6 0x15602880550e26 0xe644f883b50d31) (w 0x2c0568063872a 0x35c2644067805e 0x764007832302d2 0x152035c7a30352)))) (q (q (q (w 0x1fda02ac0510aee 0xbec0b1406f85be 0xe9c1da80ad072a 0x8e4037802f008a) (w 0x1a142c882650022 0x2c0a383c7012e 0x14402a8577047a 0x1ce5b1808480e3)) (q (w 0x1c602a805100e2 0x1d9c25b816b06c1 0x1bc0c786510aee 0x51c13282670256) (w 0x192c1e3823d012e 0x2c34285910d0e 0x154028807100e6 0xfea028c0511362))) (q (q (w 0x51c02340558302 0x8cc3b087910b2a 0x11e388800b00a2 0x132037c3230211) (w 0x8cc0a386f30eae 0x1d84343864b0b26 0x14400580470e22 0x1360a389de808f)) (q (w 0xf2038c8630d0d 0xb3439680f5015a 0x5140a088d7005e 0x1c433f87350b2a) (w 0x8cc005879113be 0x1b843a986f100a2 0x97c0b08074807b 0x7443cb895501ee))))))) (q (q (q (q (q (q (w 0x1e442ca85cf028a 0x76a03ac6850cca 0x1a1c2c98075031e 0x263c4c585bb0972) (w 0x144119800b007a 0x1b843a986f10a06 0x64a01ec05100aa 0x11a010c021081a)) (q (w 0x1d7401940758aee 0x244c33f8279059a 0x164c0a3804d0252 0xce00585030d0e) (w 0x137417d80670e61 0xcc0f881ef05de 0x11401d803500ea 0x14411980310082))) (q (q (w 0x18f40a38503008e 0xf4343864b0f22 0x15402640338016 0xcc03a86e8807b) (w 0xcc03a87128067 0x11c2bb80588067 0x6140a1404d8066 0x164c03881d90316)) (q (w 0x258c1fd40558d0e 0x21cc1da83930672 0x1a1c32b802f14a6 0x50a02cc70f0da2) (w 0x1bac119806b03de 0x3dc02a810b0e12 0x165411980590f2e 0x1c2434385930f22)))) (q (q (q (w 0x1c3c45f86d10e1a 0x2c0238033009a 0xf4039403380a2 0x144019823d0016) (w 0x11e2c88396807b 0x2c03981470d0a 0x136019823d078e 0x1ba405d84470519)) (q (w 0x15ec08a81bb0106 0x16441328087053e 0x7cc16f86850d22 0x2c02686e1028e) (w 0x8f400880fd00a2 0xca01ec03d0066 0x1d8a019c03d051e 0xd434f403d8aee))) (q (q (w 0x1d1c2bd830c809b 0xed451d83930672 0xc40178577009a 0x2c3c886330a06) (w 0x2c182803d0d86 0xf64d88033017a 0xce43bf857b0e0d 0xbc51d83930e0a)) (q (w 0x165431983b501ee 0x8243c887010d26 0x1bac38486d1060a 0xcc05e800b007a) (w 0xd2c1b78900807b 0x1e420f8715086a 0x2264043876b129e 0x17d455e80f7005e))))) (q (q (q (q (w 0x207405e87910b2a 0xcc05e84c301ee 0x2c01e87910b2a 0xf4388803d0dca) (w 0x17cc03784da807b 0x1a1c32586f300a6 0x2e43a4404d828e 0x2f43b0857b01aa)) (q (w 0x1442bb805680a3 0x1e442ca85f5157a 0xcc005803d017a 0xec55e8051009a) (w 0xc1444c80f70bea 0x1e442ca8033017a 0x18844db800b007a 0x2af43c5872e8067))) (q (q (w 0xbc44c85f5010e 0xf62ba85b5008a 0x1d74036898f03a9 0x10e132804304f2) (w 0x16d444c85f510c1 0x114398404d8aea 0x1560e8826480a3 0x76202bc29d0015)) (q (w 0x37c55e405991ae 0x1562f4805480df 0x1c641685751356 0x24fa039c20f0015) (w 0x584322898f0972 0x3dc3ab874300eb 0x199404986f300b2 0x1a143cb85d90b6a)))) (q (q (q (w 0x140c26b80370aea 0x1de37280330016 0x7640ed81a50041 0x76c12f85428043) (w 0x215c25a81810786 0x15d42ec89050a4e 0x1ae203dc6850cca 0x21c005807b01e2)) (q (w 0x1d7403a874680f7 0x1642ce80bd00f6 0x16542ec866501ee 0x15d4342808b0126) (w 0x135c00587970f22 0xcc2bb806f0a06 0x15dc03b407580ee 0x207203bc0750dd2))) (q (q (w 0x1ee00580770aee 0x1de03b800b00a2 0x1de03b807b0dd1 0x1ee4c582771119) (w 0xd0419e81af0382 0x110c21082fb057e 0x1643ab87650d6e 0x24c04580870b3a)) (q (w 0x2af407b85ff0c32 0x1e5c3c8859512aa 0x2c03b85750bb2 0x1dac005881d0e5e) (w 0x4743ac80ea80fb 0x19bc44682bd0d9a 0x76a03fc5750bfe 0x9dc12e806d80da)))))) (q (q (q (q (q (w 0x1d1c03f80f08107 0x19bc165898f02c2 0x1d7435c869f0106 0x22c043859d0ece) (w 0x165407b80bd0126 0x1640f881f30f22 0x2c2ba85d90f2e 0xcf4318886480b3)) (q (w 0x1fe3a3856d0ea2 0x2af432c857700b1 0x13143c8859512aa 0xcc03e857700a2) (w 0x1b94028c0770016 0x82028c0511362 0x12d41e1854304be 0x1bcc55e80571136))) (q (q (w 0x21c04b809301ee 0x1e5c2ca85d90cca 0x2c3c885750d0a 0x15c03740218a06) (w 0x1c2010c021098a 0x14400580ed070a 0x37202cc02f0066 0x2af43a1876b11b6)) (q (w 0x3cc37980ad00b2 0x135c005803d017a 0x144010802f06f2 0xf2c0d5406f8066) (w 0x3cc01b87430502 0x131402b803d157a 0x144005802100de 0x24c0b040218066)))) (q (q (q (w 0x2da41c1403d825e 0x58c19084050616 0x2af4342866503f6 0x48c03d877a80af) (w 0x104c1e586ef068a 0x16417d853d157a 0x2f40798067015a 0x18a431e85ff0cca)) (q (w 0x1e442ba8685009a 0xbc01980510042 0x1d401a80410076 0x7443bd40598016) (w 0x114405f81c10086 0x1e9419c876708ee 0x17642f48655017a 0xbc2ba8683009a))) (q (q (w 0x25c3cb80410076 0x2c262829d157a 0xde402b40438aee 0x10401d8abd012e) (w 0x135c3cb80430af6 0x2af404b80210aee 0x14402c84c5053a 0x1b94010c00b0066)) (q (w 0x8631080211362 0x66427280790531 0x159409e8421083e 0xab41b880a31716) (w 0x2c62019c21d0142 0xcc2be40438512 0x4d418c40338042 0x1d0c3cb835b01de))))) (q (q (q (q (w 0x14f440e872f0e9a 0x165431e86650de6 0xcc55e87910d0a 0x83a019c00b006e) (w 0x13602285750952 0xadc0aa81990279 0x14613682730432 0xce37280910065)) (q (w 0xcca02bc8ab07b5 0x166010800b0066 0xd6c07b80230039 0x1d3439c87611296) (w 0x1bcc3ab881d0e5e 0x2c3c885950c32 0x1dac2bc80590066 0x5c35b401d8dca))) (q (q (w 0x1d5c10281e7084a 0x27c35b40178e9a 0x1d5c10281e7002e 0x1d0a00bc74d0736) (w 0x163c01b855315e2 0x190433e80171156 0x7bc3a686f30eae 0x76a011c00b03e2)) (q (w 0x3340c08001029e 0xce12b845107ba 0x1d0c1b4800f02c1 0x170c31c86150066) (w 0x263c4c580170b46 0x3e407b82cb1156 0x16d444682e3163e 0x1d5c01185ff0bb2)))) (q (q (q (w 0x10c26b872f0de6 0x1082007c00b03e2 0x110c09c809f09c6 0x3c13a83708047) (w 0x290c01186b6801f 0xb9c455827504fe 0x5c0eb85f705ca 0x2c00780290c82)) (q (w 0x3e39786f30eae 0x1cbc39c81770719 0x42c0ac83da802f 0x1e5c18286b70c7a) (w 0x14c195879106b6 0x1bcc3ab800b001e 0x1dac3b2874d0e5e 0x2c010881d002e))) (q (q (w 0x18ec53f400f803a 0x24400740178b6a 0x762bb800f8dca 0xe6c20080570cdd) (w 0xf42011c7910c7a 0x240f781f10802 0xce2fb86390053 0x262c2e1814f00d9)) (q (w 0x216c184405783e2 0x1e8c52c83610646 0x16625b804103a2 0x50c139855311dd) (w 0x21c085806b027e 0x7c402c879701ee 0x1e442ca84b703de 0x199432485750bb2)))))))) (q (q (q (q (q (q (q (w 0x193c56b40598d0a 0x9d40b585b71486 0x19fc48982cd0596 0x7da033c6850c92) (w 0x1e6c4328551073a 0x72425a8b410a7e 0x1ae41038a6707e6 0x1d4434f835b0066)) (q (w 0x19941e781f3093a 0x15d42ec859d0d0a 0x2f4028820d032e 0x83c182804d010e) (w 0xafa028c0450806 0x2d0419c88650812 0x299c0cc81c912ca 0x1a7c35c82070586))) (q (q (w 0x21c3c886190ea2 0x14455e820f011a 0x8c2026c04d03e6 0x263c4c580bf0b86) (w 0x2a028c59d03e2 0x5dc03f404d809a 0x83c043800b0ece 0x1b6005804d008a)) (q (w 0x1b439d81770449 0x84007801d009a 0x64c0ed404d8016 0x1442e48001001a) (w 0x132000c1ef1316 0x1cc2006c00f0af6 0x2a006c00d003a 0xc04040404d8666)))) (q (q (q (w 0x144026873a80a3 0x2c022850308a2 0x15ec001875080a3 0x16743c8861900a2) (w 0xc143b180bd0bb2 0x2c2ba8045041e 0xacc33740518e62 0x154c16585e10a7e)) (q (w 0x1ac0a48143017e 0x87c0d3810b03de 0x19943ae87670ec6 0x1764022859d0d0a) (w 0x1cc410783050aea 0x2c00e800d00a2 0x19ba006c00f0042 0x290c4e482750ad6))) (q (q (w 0x193c1b0813f039a 0x1a1432485530b6e 0x3e03381f103de 0x36006801d0dd1) (w 0x1d0a00ec0d50159 0x124c5a1819907ba 0x154c1658989167a 0x1d5c3a680010466)) (q (w 0x95c3cb80f7002e 0x17fc3c885950a06 0x1764379849d0ce6 0x1243a140018aea) (w 0x7455e80498e9a 0x4017803b01da 0x15e41bc84d70086 0x15dc3ab800b0de6))))) (q (q (q (q (w 0xd3404d842a8003 0x176c3a186230666 0x2c3a680010986 0x8400685790aee) (w 0x253404a87388003 0x188c4c4842500ae 0x15d42ec85ff08e2 0x12743ab84d70ce6)) (q (w 0x15e43a681910f2e 0x1bcc12b80170eca 0x12200bc00b0aea 0x3b401b87390af2) (w 0x1d5c00b802f0076 0x135c1bc800b0de6 0x8400680010aee 0x9f400788ee802f))) (q (q (w 0x21c3b2876100a6 0x1bcc34286650f2e 0x1484176401d8eae 0x24bc3d189c905fe) (w 0x3c0e881cf00b2 0x1d943b0805300ce 0x1d5c00e803b0082 0x15dc1bc800b0de6)) (q (w 0x4010800d002e 0x2c10e83588003 0x5e000829a801f 0x763a88bb70e8d) (w 0x18f44a68891084a 0xfc201bc57b0f22 0x664136827301aa 0xee48583f7043a)))) (q (q (q (w 0x2e3c213832501c9 0x19c400e879b0796 0x1e4431e87510e8e 0x2af401d853d0087) (w 0x1a142ca8665006e 0x15ec28183790f22 0x10942bd801c806f 0x1e4431e894d0c6e)) (q (w 0xee06a800e803b 0x25407980570591 0x15b446d80191312 0x15d42ec85ff0ea2) (w 0xd0c37a849d0ce6 0x1d1c3c886330796 0x2c3b3873b0af6 0x1a14332853d09ae))) (q (q (w 0xde412b801d0076 0x5c0008021006e 0x242c13e4019801a 0x1cea00ec21d0016) (w 0x1a14332853d0086 0x1e442ca801d0af6 0x400c8503009a 0x5c010800d06f2)) (q (w 0x8400c804c801b 0x1d1c1dc8002803b 0x15ec39d87510ada 0x64006801d0076) (w 0x60008021002e 0x600089b10dca 0x42bd85770499 0x3606989508007)))))) (q (q (q (q (q (w 0xc04887b30001 0xe1a7840e8003 0x3e200bc4bf07e9 0x18ac2da801f14a6) (w 0xa0409f82fb0822 0x2c25f89b71112 0x1a200ccabd0002 0x2a4c07b8087017a)) (q (w 0x114000805b0016 0x76000805b0016 0x1dd4019401f96d6 0x1bcc3888955101a) (w 0x1d3439786b70eae 0x8614f8abd103a 0xde354827b0e01 0x26dc00588f50041))) (q (q (w 0x15dc1b58001002e 0x844bc80188043 0x400b829f06d6 0x26dc039872e8033) (w 0x156c22484d28043 0x45c0698485080e 0x9c25f80fd05ae 0x15ec010403b8002)) (q (w 0x5c14f80190076 0x405b40198002 0x1a8c13d86d08043 0x1acc3a980288077) (w 0x20343f789e7028e 0x1dd431c85f7008a 0xa435340439526 0x10c014c7090e0e)))) (q (q (q (w 0x164c2fb86390b3a 0x203454985b10eea 0xc43594043808a 0x1aba018c00b0116) (w 0x1c1c35380050416 0x10c02280010062 0x15d2002c5030016 0x1cb404580318362)) (q (w 0x400286a90e02 0x178c01940058016 0x8a024c7eb04ca 0x1b7436781ef03e2) (w 0xfc06b404d8016 0x1e3431e81d90012 0x13417385f70bfa 0x1b840a38049011e))) (q (q (w 0x1a8c36a86db0da2 0x2c00286cf0dba 0x142bb8b06800b 0x1600c836b0042) (w 0x402184170e01 0x51c02440098016 0x1b5436d86d10dc2 0x2436786dd0d46)) (q (w 0x1cc01d40098016 0x2af414f8009006e 0x1600c836b000a 0x27dc3f7857b13d9) (w 0xfe4e389f68013 0xc2004c00b0012 0x24380872d138e 0x64002800b0002))))) (q (q (q (q (w 0x244c0f780c08013 0x1b4437081470087 0x400486cf0dba 0x1ca004c0190016) (w 0x140048037007e 0x140db80090076 0x202417588ba800b 0x26000822d097e)) (q (w 0xb6c0ed81810481 0x1c0998131027e 0x2c000815b058e 0xdac00f89b6800f) (w 0x7c02f4019800a 0x15ec3a780050032 0xdc20b40058032 0x2a00cc0730e02))) (q (q (w 0x1ff439440378e6a 0x22c35c4037806e 0x17fc2ec859d0052 0x1e442ba820f0c7a) (w 0x2c05b8577008a 0x7443cb40298002 0x1aa4380808b0182 0x2c1c014872b0dda)) (q (w 0xdc0f780b70aee 0xa61b5800b0002 0xa7c00580010031 0xdac0148019957a) (w 0x127401982d88053 0x1b6c36886dd0d9e 0xdac01486a30daa 0x15ec05b40298016)))) (q (q (q (w 0x6600c80290002 0x191445c84bb0385 0x58433a80c9070e 0x1ab40a283c5067a) (w 0x17a432a80651542 0xbf45bc86190c52 0x1ad43c885750d06 0x2c1c20581070d62)) (q (w 0xcec14f8579008a 0xf1c16b823d022e 0x1400080190022 0xa402f80290016) (w 0xcc0ba80228023 0x1b7435186db132a 0x12742ca801d0d9e 0x402d800b0f22))) (q (q (w 0x2a00cc36b0022 0x8e000805b060a 0x3435a80fb0d59 0x8c1e381070202) (w 0x2f4000805b0016 0x160028011001e 0x1437485790031 0x425f831e800b)) (q (w 0xbcc27d88d2801b 0xaac0cc862f027a 0x3e25f83ef097e 0x42bb81370ea1) (w 0x6625f85da8023 0x2c000827b082d 0x2af437287110d6e 0x141bc805b0042))))))) (q (q (q (q (q (q (w 0x60a011c5770002 0x440104029837a 0x460008005009e 0x4455e80610e25) (w 0xde402d8023160e 0x18a008c001000a 0x15ec2274033805e 0x21c44d87cd07aa)) (q (w 0x18e405b80330f2e 0x253418a849d14ca 0xde402d800b0396 0x1a3402540338002) (w 0x16c00581bf0502 0x1c4a01bc00106f2 0x440198abd082e 0x16c0118b070016))) (q (q (w 0x26dc000800506f2 0x244c02a87968023 0x16c389800b0aea 0x8aa019c00106f2) (w 0x22c01286b10d4a 0xcc38980010016 0x244c33781ef03e2 0x8c0088b070016)) (q (w 0x4002837900b6 0x160f580230dd2 0x1d7437a8a9d0085 0x1cb2008c0010016) (w 0x42ba820f0362 0xc400540238016 0x122420340258002 0x4e00980048063)))) (q (q (q (w 0x8e55e80970045 0x1b9400680130e22 0x2e9c06340138afa 0x943a44033812e) (w 0x2af438880970066 0x4c00080030032 0x407440038dca 0x8c3894013800a)) (q (w 0xc2bb800d0026 0x36c00185770dd2 0xe000831d0002 0x3604b80250ec1) (w 0x592009c001002d 0x10a4213818f11fa 0x4643cb827904ee 0x4005849d082e))) (q (q (w 0x1d5c00bc471012e 0x2af44db87430de6 0x1c440008013001e 0x1c42007c0030e9a) (w 0x3c0108abd001a 0xa4012400f8dca 0x1d8c37a87510e8e 0x3c3b540198016)) (q (w 0x1404d85ea801f 0x3c2be8001045a 0x1cc2011c577001f 0x2af404b8029841e) (w 0x1c4c011800b0026 0x249401b40138046 0x3c00084bf0026 0x1c4c28180188027))))) (q (q (q (q (w 0xe01180130006 0x6604b80250ec5 0xc019cabd0e26 0x8c37480230026) (w 0x664294891e8007 0xa0c1758a730372 0x17dc0038275050e 0x1142d887750b26)) (q (w 0x16c002800b003a 0xc00780010012 0xe00785770dd2 0xe001857b0122) (w 0xa003c5770f65 0xa004c577014e 0x3e001824d000e 0x5ba009c09b0009))) (q (q (w 0x4c12c826d0442 0x411682410332 0x1f5c1ab4013800a 0x180434a8039108a) (w 0xcc4193839910d2 0x11141a782f906a2 0x34c01883c1021a 0xf1c07e800b090a)) (q (w 0x4c007857b047a 0x400182d7000a 0x8e0138760803b 0x4007857b003a) (w 0x1a1402387f6804f 0x1cbc0a383c7008a 0x3c2bd800b004e 0xc16b8013047a)))) (q (q (q (w 0x42bd8022804f 0xb7c506802c8047 0x1a142c88aa10056 0x740138023028e) (w 0x3c1e3823d0016 0xc16b80fd0026 0x15ec3728009000a 0xea41544003801e)) (q (w 0x112a004c0d30002 0x17dc020841503a2 0x25c24e85750f2e 0x2c0008021157a) (w 0x384307400f8aee 0x1bcc20a830b03a2 0xd240208bb30eae 0x10a421382790036))) (q (q (w 0x105c44c85750f2e 0x1144000820f06ee 0x2c06980d909ae 0x406980890e9a) (w 0x15dc0078009157a 0x3e00089b28013 0x1304007800d1579 0x1a0400185770012)) (q (w 0x4bc46587428013 0x10540e8867f059a 0x165402087570de6 0x15d43cb827904ee) (w 0x2af404b84170f22 0x2400580010042 0x15dc37286810aee 0x3604e82628013)))))) (q (q (q (q (w 0x34c212830500b9 0x21c044886d017a 0x2c00480010052 0x25340e986fe801f) (w 0x3e0028001001e 0xca2009c0290015 0x26bc0df83e5038a 0xd400980010d3e)) (q (w 0x2af404b8797005e 0x1c4c004800b001e 0x11403f400f8012 0xa404387670e62) (w 0xc00780090016 0x160008005001a 0x1d1c093875d002d 0x25c0008575082a))) (q (q (w 0x2c04b87970082 0x2af404b80290ea2 0x3c004800b000a 0xca002c0090e26) (w 0xc26080011366 0xf2000c009000a 0x2940c1898904f2 0x1d1c2b68011004a)) (q (w 0x1d8c37a87510ece 0x164c24e85f70eba 0x6455e800b0d0e 0xc00086830ff6) (w 0x243898009000a 0x26dc00f80090dd2 0x412680070003 0x2a)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h32 h55 h56 h59 h60 h61 h62 h67 h69 h73 h79 h95 h96 h97 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563224 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1215,(R u98 Z2161 98),Z3620⟩,⟨(R u73 Z489 73),(R Z1418 u60 60),Z2356,Z3881⟩,⟨(R u32 Z780 32),Z1763,Z2699,Z4038⟩,⟨Z1023,(R Z1979 u55 55),Z3318,Z1023⟩⟩,⟨⟨(R u1 Z211 1),Z1265,(R (R Z2221 u111 111) u123 123),Z3706⟩,⟨(R u73 Z554 73),Z1464,(R u63 Z2401 63),Z3918⟩,⟨Z818,(R u34 Z1801 34),(R u62 Z2761 62),Z4083⟩,⟨(R (R Z1074 u69 69) u81 81),Z2026,Z3445,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z317,(R u18 Z1305 18),Z2258,Z3764⟩,⟨Z621,(R u32 Z1502 32),(R (R Z2537 u81 81) u97 97),Z3949⟩,⟨Z922,Z1868,(R (R Z2935 u59 59) u61 61),Z4127⟩,⟨(R u82 Z1115 82),Z2058,Z3496,(R u82 Z1115 82)⟩⟩,⟨⟨Z401,(R (R Z1363 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3833⟩,⟨Z713,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2624,(R Z3975 u79 79)⟩,⟨(R u18 Z972 18),(R u34 Z1918 34),(R u128 Z3110 128),(R Z4154 u56 56)⟩,⟨Z1167,(R u73 Z2103 73),Z3560,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1230 u96 96),Z2179,Z3641⟩,⟨Z517,Z1429,Z2364,Z3885⟩,⟨Z784,Z1768,(R (R Z2721 u55 55) u61 61),Z4042⟩,⟨Z1038,Z1985,Z3324,Z1038⟩⟩,⟨⟨Z287,(R u73 Z1273 73),Z2228,Z3722⟩,⟨Z599,(R (R Z1473 u31 31) u61 61),(R Z2458 u64 64),Z3928⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1827 98),Z2783,Z4105⟩,⟨(R u18 Z1083 18),Z2041,Z3456,(R u18 Z1083 18)⟩⟩,⟨⟨Z336,(R u82 Z1323 82),Z2267,Z3787⟩,⟨Z633,(R u62 Z1510 62),(R u34 (R u18 Z2557 18) 34),Z3956⟩,⟨Z936,Z1880,(R (R Z2960 u123 123) u125 125),Z4135⟩,⟨Z1126,Z2070,Z3517,Z1126⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R Z1388 u95 95),(R (R Z2328 u111 111) u125 125),Z3848⟩,⟨Z720,(R u34 (R u1 Z1663 1) 34),(R (R Z2642 u119 119) u123 123),(R (R Z3979 u60 60) u79 79)⟩,⟨(R u18 Z983 18),(R u98 Z1937 98),(R Z3121 u123 123),(R Z4162 u56 56)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 Z2122 34),Z3579,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z184,Z1239,(R Z2195 u59 59),Z3661⟩,⟨Z522,(R Z1442 u96 96),(R Z2381 u126 126),(R Z3897 u79 79)⟩,⟨Z790,Z1778,Z2736,(R Z4046 u56 56)⟩,⟨Z1046,(R (R Z2005 u111 111) u119 119),Z3333,Z1046⟩⟩,⟨⟨Z302,(R Z1283 u81 81),(R Z2247 u60 60),Z3738⟩,⟨Z612,(R Z1494 u95 95),(R u128 Z2475 128),Z3932⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),(R Z2805 u126 126),(R Z4112 u60 60)⟩,⟨(R u18 Z1094 18),Z2045,Z3464,(R u18 Z1094 18)⟩⟩,⟨⟨Z380,(R u82 Z1331 82),Z2276,Z3799⟩,⟨(R u73 Z651 73),Z1532,(R u98 (R u82 Z2583 82) 98),(R Z3964 u79 79)⟩,⟨Z948,(R (R Z1900 u69 69) u97 97),(R u62 Z2971 62),(R Z4139 u60 60)⟩,⟨Z1135,(R Z2089 u9 9),Z3536,Z1135⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R (R Z1392 u95 95) u123 123),(R u62 Z2332 62),Z3868⟩,⟨Z729,(R u34 (R Z1729 u2 2) 34),Z2647,Z4005⟩,⟨(R u82 Z999 82),(R u98 Z1944 98),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u82 Z999 82)⟩,⟨(R u32 Z1187 32),(R u34 Z2132 34),Z3595,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z1259 u9 9),Z2211,Z3686⟩,⟨(R Z536 u9 9),Z1447,(R u63 Z2394 63),Z3909⟩,⟨(R u32 Z796 32),(R (R Z1795 u67 67) u97 97),(R Z2749 u119 119),Z4056⟩,⟨Z1058,Z2011,Z3341,Z1058⟩⟩,⟨⟨Z310,(R u18 Z1297 18),Z2254,Z3758⟩,⟨Z616,(R Z1498 u125 125),Z2511,(R Z3938 u60 60)⟩,⟨(R u82 Z912 82),Z1852,Z2921,(R Z4120 u56 56)⟩,⟨(R u82 Z1108 82),Z2053,Z3489,(R u82 Z1108 82)⟩⟩,⟨⟨Z386,Z1343,(R Z2300 u61 61),Z3813⟩,⟨Z671,(R (R Z1550 u96 96) u126 126),(R (R Z2615 u55 55) u59 59),(R Z3971 u79 79)⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z1906 34),Z2995,(R Z4146 u56 56)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2096,Z3543,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u32 Z1399 32),(R u62 Z2339 62),Z3877⟩,⟨(R Z749 u31 31),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2681,(R Z4030 u56 56)⟩,⟨(R u82 Z1009 82),Z1958,(R u128 (R u127 Z3296 127) 128),(R u82 Z1009 82)⟩,⟨(R Z1205 u56 56),(R u98 Z2151 98),Z3615,(R Z1205 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z1218,Z2170,Z3632⟩,⟨Z497,Z1423,Z2357,Z3882⟩,⟨Z781,Z1764,Z2700,Z4039⟩,⟨Z1025,(R Z1982 u55 55),Z3319,Z1025⟩⟩,⟨⟨(R u1 Z212 1),(R u73 Z1267 73),(R (R Z2222 u111 111) u123 123),Z3716⟩,⟨Z565,(R (R Z1469 u31 31) u61 61),(R u63 Z2402 63),(R Z3919 u79 79)⟩,⟨Z821,(R u34 Z1802 34),(R u62 Z2762 62),(R Z4095 u56 56)⟩,⟨Z1076,Z2029,Z3447,Z1076⟩⟩,⟨⟨Z318,(R u18 Z1306 18),Z2259,Z3765⟩,⟨Z622,(R u32 Z1503 32),(R (R Z2538 u81 81) u97 97),Z3951⟩,⟨Z924,Z1872,(R (R Z2938 u59 59) u61 61),(R Z4129 u56 56)⟩,⟨(R u82 Z1119 82),Z2064,Z3498,(R u82 Z1119 82)⟩⟩,⟨⟨Z403,(R (R Z1364 u31 31) u59 59),(R Z2324 u111 111),Z3835⟩,⟨Z717,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2630,(R Z3976 u79 79)⟩,⟨(R u18 Z974 18),(R u34 Z1924 34),(R u128 Z3115 128),(R Z4156 u60 60)⟩,⟨(R Z1176 u95 95),(R u73 Z2106 73),Z3572,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1234 u96 96),Z2185,Z3642⟩,⟨Z518,Z1430,Z2368,Z3886⟩,⟨(R u32 Z785 32),Z1769,(R (R Z2722 u55 55) u61 61),Z4043⟩,⟨Z1039,Z1988,Z3325,Z1039⟩⟩,⟨⟨Z288,Z1274,Z2230,Z3724⟩,⟨Z606,Z1478,(R Z2459 u64 64),Z3929⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),Z2789,Z4106⟩,⟨(R u18 Z1087 18),Z2042,Z3460,(R u18 Z1087 18)⟩⟩,⟨⟨(R (R (R Z347 u67 67) u69 69) u79 79),(R u82 Z1325 82),Z2268,Z3789⟩,⟨Z634,(R u62 (R u32 Z1513 32) 62),(R u34 (R u18 Z2560 18) 34),(R Z3957 u56 56)⟩,⟨Z937,Z1881,(R (R Z2961 u123 123) u125 125),Z4136⟩,⟨Z1129,Z2076,Z3521,Z1129⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R (R Z1389 u95 95) u123 123),Z2329,Z3854⟩,⟨Z721,(R u34 (R u1 Z1666 1) 34),(R Z2643 u119 119),Z3983⟩,⟨(R u18 Z985 18),(R u98 Z1938 98),(R u62 Z3195 62),(R (R Z4163 u56 56) u60 60)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 Z2125 34),Z3582,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z185,Z1242,(R Z2196 u59 59),Z3665⟩,⟨Z529,(R Z1443 u96 96),(R u63 Z2385 63),Z3901⟩,⟨(R u32 Z791 32),Z1780,Z2745,(R Z4048 u60 60)⟩,⟨Z1048,(R (R Z2008 u111 111) u119 119),Z3335,Z1048⟩⟩,⟨⟨Z305,Z1288,Z2250,Z3739⟩,⟨Z613,(R (R Z1495 u95 95) u125 125),(R Z2483 u111 111),Z3934⟩,⟨(R u82 Z907 82),(R u98 Z1838 98),(R u128 Z2903 128),Z4114⟩,⟨Z1100,Z2046,Z3465,Z1100⟩⟩,⟨⟨Z382,(R u82 Z1332 82),Z2283,Z3800⟩,⟨Z654,Z1534,(R u98 (R u82 Z2586 82) 98),(R Z3965 u79 79)⟩,⟨Z950,(R (R Z1901 u69 69) u97 97),(R u62 Z2972 62),Z4141⟩,⟨Z1141,Z2091,Z3539,Z1141⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R (R Z1393 u95 95) u123 123),Z2333,Z3873⟩,⟨Z735,(R u98 Z1735 98),(R (R Z2673 u56 56) u60 60),(R Z4009 u56 56)⟩,⟨(R u82 Z1000 82),(R u98 Z1948 98),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u82 Z1000 82)⟩,⟨(R u32 Z1190 32),(R u34 Z2137 34),Z3596,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z1260 u9 9),(R (R Z2217 u111 111) u123 123),Z3688⟩,⟨(R u73 Z541 73),Z1452,(R u63 Z2396 63),Z3912⟩,⟨(R u32 Z797 32),(R (R Z1796 u67 67) u97 97),(R (R Z2750 u119 119) u125 125),(R Z4061 u56 56)⟩,⟨Z1064,Z2013,Z3385,Z1064⟩⟩,⟨⟨Z314,(R u18 Z1299 18),Z2255,Z3759⟩,⟨Z617,(R (R Z1499 u95 95) u125 125),Z2512,(R Z3940 u79 79)⟩,⟨(R u82 Z914 82),Z1854,Z2922,(R Z4122 u60 60)⟩,⟨(R u82 Z1109 82),Z2055,Z3491,(R u82 Z1109 82)⟩⟩,⟨⟨Z388,Z1344,(R Z2302 u61 61),Z3816⟩,⟨Z694,(R (R Z1552 u96 96) u126 126),(R (R Z2616 u55 55) u59 59),(R Z3972 u79 79)⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z1910 34),(R Z3016 u126 126),Z4147⟩,⟨(R (R Z1155 u31 31) u55 55),(R u73 Z2097 73),Z3546,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u32 Z1400 32),(R u62 Z2341 62),Z3878⟩,⟨(R Z750 u31 31),Z1746,Z2682,(R Z4032 u60 60)⟩,⟨(R u82 Z1010 82),Z1962,(R u128 (R u127 Z3298 127) 128),(R u82 Z1010 82)⟩,⟨Z1211,(R u98 Z2154 98),Z3617,Z1211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z1224,Z2172,Z3633⟩,⟨Z498,Z1424,Z2359,Z3883⟩,⟨Z782,Z1765,Z2707,Z4040⟩,⟨Z1027,(R Z1983 u55 55),Z3321,Z1027⟩⟩,⟨⟨Z249,Z1268,Z2223,Z3718⟩,⟨Z588,(R (R Z1470 u31 31) u61 61),Z2435,Z3920⟩,⟨(R (R Z827 u79 79) u96 96),(R u34 Z1810 34),(R Z2776 u56 56),(R Z4099 u60 60)⟩,⟨(R u18 Z1077 18),Z2039,Z3449,(R u18 Z1077 18)⟩⟩,⟨⟨Z320,(R u82 Z1316 82),Z2262,Z3773⟩,⟨Z628,(R u62 (R u32 Z1504 32) 62),(R (R Z2539 u81 81) u97 97),Z3952⟩,⟨Z934,Z1875,Z2946,Z4130⟩,⟨(R u82 Z1120 82),Z2065,Z3500,(R u82 Z1120 82)⟩⟩,⟨⟨Z404,(R (R Z1366 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3837⟩,⟨Z718,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2636,(R (R Z3977 u56 56) u79 79)⟩,⟨(R u18 Z981 18),(R u98 Z1932 98),(R u128 Z3116 128),(R Z4158 u56 56)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u73 Z2109 73),Z3575,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1235,(R Z2191 u59 59),Z3644⟩,⟨Z519,Z1436,Z2370,Z3895⟩,⟨(R u32 Z787 32),Z1770,(R (R Z2724 u55 55) u61 61),Z4044⟩,⟨Z1043,Z1991,Z3327,Z1043⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u73 Z1277 73),Z2236,Z3726⟩,⟨Z607,Z1479,(R Z2460 u64 64),Z3930⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1829 98),(R Z2801 u126 126),Z4108⟩,⟨(R u18 Z1088 18),Z2043,Z3462,(R u18 Z1088 18)⟩⟩,⟨⟨(R (R (R Z348 u67 67) u69 69) u79 79),(R u82 Z1328 82),Z2269,Z3793⟩,⟨(R Z643 u9 9),(R u62 (R u32 Z1515 32) 62),(R u34 (R u18 Z2561 18) 34),(R Z3959 u60 60)⟩,⟨Z940,Z1886,(R (R Z2964 u123 123) u125 125),(R Z4137 u56 56)⟩,⟨Z1130,(R Z2086 u9 9),Z3524,Z1130⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R (R Z1390 u95 95) u123 123),Z2330,Z3861⟩,⟨Z723,(R u34 (R u1 Z1668 1) 34),(R (R Z2645 u119 119) u123 123),Z3993⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R Z4165 u60 60)⟩,⟨Z1182,(R u34 Z2128 34),Z3589,Z1182⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1248,Z2198,Z3680⟩,⟨Z530,(R Z1445 u96 96),(R u63 Z2388 63),Z3906⟩,⟨(R u32 Z793 32),Z1789,(R (R Z2747 u119 119) u125 125),Z4053⟩,⟨Z1051,(R (R Z2009 u111 111) u119 119),Z3337,Z1051⟩⟩,⟨⟨Z308,(R u18 Z1290 18),Z2252,Z3741⟩,⟨Z614,(R (R Z1496 u95 95) u125 125),Z2488,Z3935⟩,⟨(R u82 Z909 82),(R u98 Z1839 98),(R Z2908 u119 119),Z4115⟩,⟨(R u82 Z1103 82),Z2047,Z3467,(R u82 Z1103 82)⟩⟩,⟨⟨Z383,Z1337,(R Z2297 u61 61),Z3803⟩,⟨(R u73 Z663 73),(R (R Z1548 u96 96) u126 126),(R u98 (R u82 Z2587 82) 98),(R Z3969 u79 79)⟩,⟨Z952,(R (R Z1903 u69 69) u97 97),(R Z2989 u60 60),Z4142⟩,⟨(R (R Z1151 u31 31) u55 55),Z2093,Z3540,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1394,(R u62 Z2335 62),Z3874⟩,⟨(R Z747 u31 31),(R u98 Z1736 98),Z2679,(R Z4013 u60 60)⟩,⟨(R u82 Z1007 82),(R u98 Z1950 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R u82 Z1007 82)⟩,⟨(R u32 Z1196 32),(R u98 Z2145 98),Z3613,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1262,(R Z2218 u111 111),Z3697⟩,⟨(R u73 Z542 73),Z1453,(R u63 Z2398 63),(R Z3914 u56 56)⟩,⟨Z814,Z1799,(R (R Z2752 u119 119) u125 125),Z4062⟩,⟨(R (R Z1070 u69 69) u81 81),Z2016,Z3424,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z315,(R u18 Z1302 18),Z2256,Z3762⟩,⟨Z618,Z1500,Z2513,Z3944⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1866,(R (R Z2933 u59 59) u61 61),Z4124⟩,⟨(R u82 Z1113 82),Z2056,Z3493,(R u82 Z1113 82)⟩⟩,⟨⟨Z392,Z1349,Z2307,Z3823⟩,⟨Z695,(R u32 Z1617 32),(R (R Z2620 u55 55) u59 59),(R Z3973 u79 79)⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z1916 34),(R Z3017 u126 126),(R Z4149 u60 60)⟩,⟨Z1156,(R u73 Z2100 73),Z3553,Z1156⟩⟩,⟨⟨(R u73 Z455 73),(R u32 Z1406 32),(R u62 Z2343 62),Z3879⟩,⟨Z777,Z1751,Z2692,Z4034⟩,⟨(R u82 Z1011 82),Z1965,(R u128 (R (R Z3316 u96 96) u126 126) 128),(R u82 Z1011 82)⟩,⟨Z1212,(R u98 Z2157 98),Z3618,Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1227,Z2174,Z3639⟩,⟨Z512,Z1428,Z2362,Z3884⟩,⟨(R u32 Z783 32),Z1766,Z2719,Z4041⟩,⟨Z1032,(R Z1984 u55 55),Z3323,Z1032⟩⟩,⟨⟨Z261,(R u73 Z1271 73),Z2224,Z3719⟩,⟨Z590,(R (R Z1471 u31 31) u61 61),Z2453,Z3923⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1826 98),Z2782,Z4104⟩,⟨(R u18 Z1081 18),Z2040,Z3452,(R u18 Z1081 18)⟩⟩,⟨⟨Z323,(R u82 Z1319 82),Z2265,Z3774⟩,⟨Z632,(R u62 Z1509 62),(R u34 (R u18 Z2551 18) 34),Z3954⟩,⟨Z935,Z1877,(R (R Z2959 u123 123) u125 125),(R Z4131 u60 60)⟩,⟨(R u82 Z1121 82),Z2067,Z3505,(R u82 Z1121 82)⟩⟩,⟨⟨Z405,(R (R Z1367 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3841⟩,⟨Z719,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2641 u119 119) u123 123),(R Z3978 u79 79)⟩,⟨(R u18 Z982 18),(R u98 Z1936 98),Z3117,(R Z4160 u60 60)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2119 34),Z3578,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1236,(R Z2193 u59 59),Z3651⟩,⟨Z520,Z1440,(R Z2380 u126 126),Z3896⟩,⟨(R u32 Z789 32),Z1777,(R (R Z2726 u55 55) u61 61),Z4045⟩,⟨Z1044,Z1997,Z3328,Z1044⟩⟩,⟨⟨Z300,(R u73 Z1280 73),Z2241,Z3735⟩,⟨Z611,Z1481,(R u128 Z2473 128),Z3931⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1836 98),(R Z2804 u126 126),(R Z4110 u56 56)⟩,⟨(R u18 Z1089 18),Z2044,Z3463,(R u18 Z1089 18)⟩⟩,⟨⟨Z353,(R u82 Z1329 82),Z2275,Z3794⟩,⟨(R u73 Z650 73),(R u62 (R u32 Z1516 32) 62),(R u98 (R u82 Z2577 82) 98),(R Z3961 u79 79)⟩,⟨Z941,Z1892,Z2965,Z4138⟩,⟨Z1132,(R Z2088 u9 9),Z3531,Z1132⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R Z1391 u123 123),Z2331,Z3866⟩,⟨Z725,(R u34 (R u1 Z1669 1) 34),(R (R Z2646 u119 119) u123 123),Z3997⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u82 Z998 82)⟩,⟨(R u32 Z1184 32),(R u34 Z2131 34),Z3591,(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z1256 u9 9),Z2205,Z3684⟩,⟨Z531,(R Z1446 u96 96),(R u63 Z2392 63),Z3908⟩,⟨(R u32 Z794 32),(R (R Z1794 u67 67) u97 97),(R (R Z2748 u119 119) u125 125),Z4055⟩,⟨Z1053,(R (R Z2010 u111 111) u119 119),Z3339,Z1053⟩⟩,⟨⟨Z309,(R u18 Z1293 18),Z2253,Z3756⟩,⟨Z615,(R (R Z1497 u95 95) u125 125),Z2499,(R Z3936 u56 56)⟩,⟨(R u82 Z910 82),(R u98 Z1840 98),Z2912,Z4116⟩,⟨(R u82 Z1107 82),Z2052,Z3488,(R u82 Z1107 82)⟩⟩,⟨⟨Z385,Z1341,(R Z2299 u61 61),Z3806⟩,⟨(R (R Z668 u69 69) u79 79),(R (R Z1549 u96 96) u126 126),Z2594,(R Z3970 u79 79)⟩,⟨Z961,Z1905,Z2994,(R Z4145 u56 56)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u73 Z2094 73),Z3542,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u32 Z1395 32),(R u62 Z2337 62),Z3875⟩,⟨(R Z748 u31 31),(R u98 Z1739 98),Z2680,Z4017⟩,⟨(R u82 Z1008 82),Z1955,(R u128 (R u127 Z3295 127) 128),(R u82 Z1008 82)⟩,⟨(R u32 Z1199 32),(R u98 Z2148 98),Z3614,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u73 Z1264 73),(R (R Z2219 u111 111) u123 123),Z3704⟩,⟨Z548,Z1455,(R u63 Z2399 63),(R Z3916 u60 60)⟩,⟨Z816,(R u34 Z1800 34),Z2753,(R Z4063 u60 60)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2020,Z3439,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z316,(R u18 Z1303 18),Z2257,Z3763⟩,⟨Z620,(R u32 Z1501 32),Z2525,Z3945⟩,⟨Z917,Z1867,(R (R Z2934 u59 59) u61 61),Z4125⟩,⟨(R u82 Z1114 82),Z2057,Z3495,(R u82 Z1114 82)⟩⟩,⟨⟨Z400,Z1355,Z2311,Z3830⟩,⟨Z706,(R u32 Z1623 32),Z2623,(R Z3974 u79 79)⟩,⟨Z970,(R u34 Z1917 34),(R u128 Z3109 128),(R Z4150 u60 60)⟩,⟨Z1158,Z2102,Z3559,Z1158⟩⟩,⟨⟨(R u73 Z486 73),(R u32 Z1411 32),(R u62 Z2345 62),Z3880⟩,⟨Z778,Z1754,Z2696,Z4036⟩,⟨Z1021,Z1971,Z3317,Z1021⟩,⟨Z1214,(R u98 Z2160 98),Z3619,Z1214⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
