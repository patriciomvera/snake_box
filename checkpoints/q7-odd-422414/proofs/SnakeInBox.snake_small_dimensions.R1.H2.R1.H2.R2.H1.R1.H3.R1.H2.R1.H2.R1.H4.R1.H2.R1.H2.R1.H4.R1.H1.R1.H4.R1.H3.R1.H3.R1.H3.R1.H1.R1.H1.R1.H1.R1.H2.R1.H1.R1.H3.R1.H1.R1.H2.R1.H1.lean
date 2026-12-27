import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2521674 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 123155772080156) (lf 90119) (lf 90119)) (lf 4094009387) (lf 123709085524113) (lf 8389599349)) (node (node (lf 25839664226311) (lf 126456320278586) (lf 25839664226311) (lf 25839664226311)) (lf 31339772698647) (lf 66526963769429) (lf 3490059)) (node (lf 1237015) (lf 811075) (lf 53332555800657) (lf 3342667)) (node (lf 10403111055) (lf 1679437) (lf 1117024664621465828) (lf 3252619))) (node (node (node (lf 4764917767) (lf 14362001443) (lf 4764917767) (lf 4764917767)) (lf 11142112669538808283150) (lf 14228807826) (lf 66528306077753)) (node (node (lf 13892706439) (lf 15369617486) (lf 13892706439) (lf 13892706439)) (lf 12416622745) (lf 123709622509721) (lf 3326241)) (node (lf 963853893275631750) (lf 56630151012359) (lf 7181492323) (lf 3359067)) (node (lf 811043) (lf 1695823) (lf 138004616011979) (lf 3539325))) (node (node (node (lf 110511187435657) (lf 1335420) (lf 110511187435657) (lf 110511187435657)) (lf 16174686353) (lf 16443482325) (lf 70926889558077)) (node (node (lf 97316511015049) (lf 126458870415456) (lf 97316511015049) (lf 97316511015049)) (lf 138001260044443) (lf 6241804315) (lf 3506479)) (node (lf 972878684850667656) (lf 1035945575462789254) (lf 57731273482279) (lf 3342691)) (node (lf 56628540137479) (lf 114363102445710) (lf 68727060930605) (lf 123154966773776))) (node (node (node (lf 11476787339) (lf 13825065014) (lf 11476787339) (lf 11476787339)) (lf 4094074931) (lf 135804116066455) (lf 8658067553)) (node (node (lf 10134659219) (lf 131956831289446) (lf 10134659219) (lf 10134659219)) (lf 103916399665309) (lf 68725987057749) (lf 3309887)) (node (lf 1286173) (lf 14564270217) (lf 1108012517094375590) (lf 3342701)) (node (lf 58827026571307) (lf 53331750363153) (lf 132507057856721) (lf 123155503644696)))) (node (node (node (node (lf 1138823) (lf 128653330300956) (lf 1138823) (lf 1138823)) (lf 4094009357) (lf 1728595) (lf 8389566517)) (node (node (lf 9731956875) (lf 12483264570) (lf 9731956875) (lf 9731956875)) (lf 11437260579666835849238) (lf 53332287234073) (lf 3490065)) (node (lf 47832447000599) (lf 1745097) (lf 106390194929471084095537232) (lf 3457359)) (node (lf 1261710) (lf 6241787981) (lf 1925227) (lf 3449251))) (node (node (node (lf 10134560903) (lf 1876003) (lf 10134560903) (lf 10134560903)) (lf 792729753094504590) (lf 6241820755) (lf 13872528070709319761976)) (node (node (lf 1187857) (lf 136353267253326) (lf 1187857) (lf 1187857)) (lf 136351858458776) (lf 136904298930389) (lf 3260709)) (node (lf 48930482233367) (lf 98531217821732469624815622) (lf 128658163130530) (lf 3490139)) (node (lf 1859747) (lf 12322848423588720623686) (lf 138004481532075) (lf 3441023))) (node (node (node (lf 1138699) (lf 113261375242286) (lf 1138699) (lf 1138699)) (lf 3691421747) (lf 48934106587159) (lf 14020102025498824900700)) (node (node (lf 792713258540826760) (lf 15033401440) (lf 792713258540826760) (lf 792713258540826760)) (lf 1126003273486385306) (lf 1558297154291384346) (lf 3424567)) (node (lf 1946378251) (lf 7047028807) (lf 1612345298024710182) (lf 3506535)) (node (lf 95668720124038) (lf 62127843434573) (lf 132507057873101) (lf 131951059927056))) (node (node (node (lf 13624500363) (lf 1876022) (lf 13624500363) (lf 13624500363)) (lf 7852236853) (lf 1108004270018969750) (lf 3162371)) (node (node (lf 14161207443) (lf 136355146301546) (lf 14161207443) (lf 14161207443)) (lf 4228341807) (lf 123709890928797) (lf 3195205)) (node (lf 85837127663781805736280084) (lf 58829174317131) (lf 62129454243881) (lf 3441009)) (node (lf 58827026554891) (lf 132505178595533) (lf 132506990739664) (lf 128653061865496)))) (node (node (node (node (lf 1335435) (lf 11677319203) (lf 1335435) (lf 1335435)) (lf 26941189349415) (lf 696403) (lf 136905641074869)) (node (node (lf 113809185431687) (lf 15435874371) (lf 113809185431687) (lf 113809185431687)) (lf 66524279136309) (lf 103971162662587912732344344) (lf 3277079)) (node (lf 10256777027746147745798) (lf 1876181) (lf 106390194929469984315408416) (lf 3408215)) (node (lf 53328528777241) (lf 14832738507) (lf 58830516477995) (lf 3187075))) (node (node (node (lf 13355835527) (lf 15436374118) (lf 13355835527) (lf 13355835527)) (lf 96218677297294) (lf 7852499029) (lf 1121531563521933528)) (node (node (lf 44533509398543) (lf 15369683030) (lf 44533509398543) (lf 44533509398543)) (lf 11584834534455804051498) (lf 123709622395033) (lf 3309863)) (node (lf 84628054252200188107210772) (lf 127008023060679) (lf 893029) (lf 3408225)) (node (lf 15302295714) (lf 114912858300615) (lf 1126029664986939562) (lf 83572547584016))) (node (node (node (lf 5033287691) (lf 15369355310) (lf 5033287691) (lf 5033287691)) (lf 3959873587) (lf 12617996333166656897046) (lf 1056863)) (node (node (lf 936845489248239752) (lf 15705350250) (lf 936845489248239752) (lf 936845489248239752)) (lf 33539064438813) (lf 6510321749) (lf 3211577)) (node (lf 10537361555) (lf 14027399367) (lf 135805190037703) (lf 3309929)) (node (lf 3825541159) (lf 44535523123217) (lf 62129722695761) (lf 10200834072))) (node (node (node (lf 9887797121271134814221) (lf 16643981366) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 12685090997) (lf 66526426882133) (lf 3350935)) (node (node (lf 29139004497941) (lf 16644014200) (lf 29139004497941) (lf 29139004497941)) (lf 12617973936) (lf 121510263619740) (lf 3342661)) (node (lf 103914386186381) (lf 58829174300683) (lf 66528037642281) (lf 3539313)) (node (lf 102816082649227) (lf 114912858284177) (lf 1085497268139327664) (lf 10469269532)))) (node (node (node (node (lf 1543626759) (lf 12482723875) (lf 1543626759) (lf 1543626759)) (lf 11142112670088899674150) (lf 5839151123) (lf 16577781975)) (node (node (lf 11745222795) (lf 1015875) (lf 11745222795) (lf 11745222795)) (lf 66524279119897) (lf 136903762043093) (lf 3522841)) (node (lf 14429659287) (lf 56630151028807) (lf 15101296848) (lf 3539287)) (node (lf 1335331) (lf 14027432077) (lf 1630361895557480490) (lf 3416479))) (node (node (node (lf 7305658333200028598407) (lf 16107462768) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62125695688721) (lf 14295916693) (lf 1121530463204868280)) (node (node (lf 82209907429036952849072136) (lf 136353804124246) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 103916399648923) (lf 6376104019) (lf 3359023)) (node (lf 119309428007049) (lf 127007486173319) (lf 1941733) (lf 3514795)) (node (lf 56628540153895) (lf 114363102478534) (lf 62129722712141) (lf 9664118800))) (node (node (node (lf 9597722763) (lf 136351119769646) (lf 9597722763) (lf 9597722763)) (lf 102266662445218) (lf 119311441748119) (lf 2056439)) (node (node (lf 3422740499) (lf 16644874360) (lf 3422740499) (lf 3422740499)) (lf 68723570745373) (lf 8389369941) (lf 3473723)) (node (lf 102814874558603) (lf 14564335817) (lf 1108013067185963206) (lf 3457387)) (node (lf 7046897705) (lf 62128917192781) (lf 13577380161132188991568) (lf 102264782405656))) (node (node (node (lf 112159850864778) (lf 117660227125306) (lf 112159850864778) (lf 112159850864778)) (lf 16443220149) (lf 53332287348761) (lf 3514795)) (node (lf 117108525703317) (lf 1507504) (lf 778327) (lf 3342663)) (node (lf 990895282651873428) (lf 113813212455051) (lf 136905372803303) (lf 3473779)) (node (lf 837765199679471754) (lf 132506252353741) (lf 203417436569650) (lf 102265050841116))))) (node (node (node (node (node (lf 286727) (lf 10469810204) (lf 286727) (lf 286727)) (lf 7315234859) (lf 132506252353681) (lf 8121131093)) (node (node (lf 43431850270727) (lf 128655343566906) (lf 43431850270727) (lf 43431850270727)) (lf 30239992635415) (lf 53332287332377) (lf 3326221)) (node (lf 30238247673875) (lf 630857) (lf 53332555800609) (lf 3359055)) (node (lf 10335993998) (lf 5436448843) (lf 1080992019110461640) (lf 3375481))) (node (node (node (lf 4765048839) (lf 14362632278) (lf 4765048839) (lf 4765048839)) (lf 97318524510375) (lf 14363025554) (lf 13872528070710125199448)) (node (node (lf 113811198697607) (lf 126457662455886) (lf 113811198697607) (lf 113811198697607)) (lf 16711622837) (lf 136903762043081) (lf 3178789)) (node (lf 1253401) (lf 56630687883271) (lf 106993846205060452603936802) (lf 3391835)) (node (lf 1368227) (lf 44535523139655) (lf 138004481728715) (lf 3359103))) (node (node (node (lf 109960827576454) (lf 11677384750) (lf 109960827576454) (lf 109960827576454)) (lf 131953275027600) (lf 14832803989) (lf 68727329366109)) (node (node (lf 114908697059465) (lf 128657893703776) (lf 114908697059465) (lf 114908697059465)) (lf 846779546229620890) (lf 6376022043) (lf 3522863)) (node (lf 972878684850651272) (lf 1646665) (lf 1612345848116297798) (lf 3359079)) (node (lf 88858040197222780681601030) (lf 113813011087502) (lf 110016382146554406048989228) (lf 15369109520))) (node (node (node (lf 13624270987) (lf 14362001462) (lf 13624270987) (lf 13624270987)) (lf 7852171315) (lf 1108004270019068102) (lf 8658034801)) (node (node (lf 10403094675) (lf 136354877866086) (lf 10403094675) (lf 10403094675)) (lf 12685058205) (lf 68725987057741) (lf 3350935)) (node (lf 33537319477275) (lf 15638012041) (lf 1908841) (lf 3285391)) (node (lf 58827831877675) (lf 62127843385361) (lf 132507057856689) (lf 10201374744)))) (node (node (node (node (lf 1204359) (lf 131951865233436) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 5839167571) (lf 68727597867093)) (node (node (lf 96216999387275) (lf 14362001475) (lf 96216999387275) (lf 96216999387275)) (lf 11437260579116744491030) (lf 66526963769369) (lf 3522833)) (node (lf 47832446984211) (lf 1876169) (lf 106390194929471084095537184) (lf 3490127)) (node (lf 1228942) (lf 7315529805) (lf 59930565173323) (lf 3473785))) (node (node (node (lf 13355786375) (lf 1335397) (lf 13355786375) (lf 13355786375)) (lf 96768768688294) (lf 7852433491) (lf 136905775456473)) (node (node (lf 9346855575561) (lf 13825441870) (lf 9346855575561) (lf 9346855575561)) (lf 1531963) (lf 123709622493337) (lf 3309861)) (node (lf 48932092911641) (lf 118211393167559) (lf 1876069) (lf 3539291)) (node (lf 10773348927599370633250) (lf 12322848423588720623630) (lf 1126029664987136202) (lf 3473791))) (node (node (node (lf 5033271307) (lf 117659421818926) (lf 5033271307) (lf 5033271307)) (lf 3959857203) (lf 48934106488855) (lf 14020102025498824900668)) (node (node (lf 936828446616682632) (lf 15435874405) (lf 936828446616682632) (lf 936828446616682632)) (lf 1126002723126591642) (lf 1558297154291318810) (lf 3473719)) (node (lf 3959660571) (lf 5973352521) (lf 135805324288227) (lf 3539303)) (node (lf 126455515504802) (lf 44535523155985) (lf 130307833233612) (lf 136349106503696))) (node (node (node (lf 15944059559947) (lf 15435874358) (lf 15944059559947) (lf 15944059559947)) (lf 12416622771) (lf 1108003719927611542) (lf 3187075)) (node (node (lf 12013756563) (lf 15704490090) (lf 12013756563) (lf 12013756563)) (lf 4228309039) (lf 123709890863261) (lf 3227973)) (node (lf 85837127663781805736280076) (lf 7181279307) (lf 66527500755017) (lf 3457393)) (node (lf 58827831861259) (lf 114912858316945) (lf 132506990739632) (lf 131951596797976)))) (node (node (node (node (lf 1335443) (lf 11678277678) (lf 1335443) (lf 1335443)) (lf 26941189349391) (lf 5704933395) (lf 134705476960436)) (node (node (lf 11745239183) (lf 15704342595) (lf 11745239183) (lf 11745239183)) (lf 31339772715033) (lf 103972048106303450790821912) (lf 3408153)) (node (lf 10268893331) (lf 125358554317000) (lf 123709890961617) (lf 3424599)) (node (lf 53328528777233) (lf 15906480331) (lf 1630362445917470794) (lf 3219847))) (node (node (node (lf 11208417415) (lf 15704342563) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 14564368595) (lf 1121531563521933496)) (node (node (lf 44533509529617) (lf 126458199326806) (lf 44533509529617) (lf 44533509529617)) (lf 11584834534455804051482) (lf 136904298930329) (lf 3244331)) (node (lf 84628054252200188107210760) (lf 118210990497927) (lf 958565) (lf 3440993)) (node (lf 1368103) (lf 114912858300559) (lf 1126029114627145898) (lf 85771570872336))) (node (node (node (lf 2885902347) (lf 126455514972206) (lf 2885902347) (lf 2885902347)) (lf 3691405331) (lf 12617996333166656798742) (lf 1056831)) (node (node (lf 1204243) (lf 16107044965) (lf 1204243) (lf 1204243)) (lf 68723570860077) (lf 6510321741) (lf 3359035)) (node (lf 10537361547) (lf 14564270279) (lf 135805190037671) (lf 3359083)) (node (lf 7046766631) (lf 62128917192783) (lf 62129722695729) (lf 10939990040))) (node (node (node (lf 86321394720907) (lf 1015862) (lf 86321394720907) (lf 86321394720907)) (lf 12416622741) (lf 48934106603545) (lf 3416479)) (node (lf 46731190542357) (lf 12617973936) (lf 794719) (lf 3162439)) (node (lf 121508719730837) (lf 7181262859) (lf 62129453998121) (lf 3359091)) (node (lf 129205167055019) (lf 132506252353743) (lf 7852548179) (lf 10940022812)))) (node (node (node (node (lf 2617368583) (lf 12483584058) (lf 2617368583) (lf 2617368583)) (lf 11142049619144025096206) (lf 679955) (lf 136356019618006)) (node (node (lf 13892706443) (lf 117661569302606) (lf 13892706443) (lf 13892706443)) (lf 66524279021593) (lf 119311441764505) (lf 3391773)) (node (lf 118207768879239) (lf 43435608825863) (lf 15101264080) (lf 3178841)) (node (lf 319523) (lf 15906611405) (lf 138004616012003) (lf 3441021))) (node (node (node (lf 13745036271623) (lf 16643981347) (lf 13745036271623) (lf 13745036271623)) (lf 11879702673) (lf 14832836821) (lf 16846250171)) (node (node (lf 82209907429036952849055752) (lf 14362312790) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 103916399583387) (lf 6376104011) (lf 3408175)) (node (lf 828746454143238280) (lf 127008023044231) (lf 2007269) (lf 3539297)) (node (lf 30239724199943) (lf 936862535504150670) (lf 68726792478797) (lf 102264245534736))) (node (node (node (lf 10403029131) (lf 11677958190) (lf 10403029131) (lf 10403029131)) (lf 98968060313746) (lf 135804250415303) (lf 2048246)) (node (node (lf 3422773267) (lf 1015909) (lf 3422773267) (lf 3422773267)) (lf 11658617006051033448476) (lf 6241820701) (lf 3506491)) (node (lf 12550627475) (lf 15638077641) (lf 1108013067185963174) (lf 3178861)) (node (lf 7046766601) (lf 53331750395921) (lf 13577380161132188991536) (lf 10201096216))) (node (node (node (lf 112160656171146) (lf 123157785346106) (lf 112160656171146) (lf 112160656171146)) (lf 34638441930803) (lf 66526426882121) (lf 3547567)) (node (lf 117110136348821) (lf 581699) (lf 778319) (lf 3375433)) (node (lf 990895282651873420) (lf 129206509461643) (lf 132506789404873) (lf 3506547)) (node (lf 1053937981793255562) (lf 123709085556881) (lf 203417436438578) (lf 10469531676))))) (node (node (node (node (node (lf 548871) (lf 15369207836) (lf 548871) (lf 548871)) (lf 4094042157) (lf 8855378520966094717072) (lf 8121131061)) (node (node (lf 43433863553039) (lf 131953878499386) (lf 43433863553039) (lf 43433863553039)) (lf 11437260579666835947558) (lf 66526426865689) (lf 3375377)) (node (lf 47830433718291) (lf 11953940565911115726914) (lf 53332555735073) (lf 3408207)) (node (lf 10335993998) (lf 6241755211) (lf 1117020816129425608) (lf 3408249))) (node (node (node (lf 79187223900077411688054791) (lf 15033172003) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 97318524510351) (lf 1744981) (lf 13872528070710125199416)) (node (node (lf 13892968591) (lf 128656685744206) (lf 13892968591) (lf 13892968591)) (lf 136901614280857) (lf 119311441666201) (lf 3195173)) (node (lf 48929945346069) (lf 98530627489893313900199942) (lf 1053968771944571042) (lf 3440987)) (node (lf 1400995) (lf 44535523139599) (lf 138004481728683) (lf 3383707))) (node (node (node (lf 109961364447366) (lf 102266258800686) (lf 109961364447366) (lf 109961364447366)) (lf 1466419) (lf 9003002018649834406036) (lf 68727329366077)) (node (node (lf 114910844559503) (lf 131956428636256) (lf 114910844559503) (lf 114910844559503)) (lf 1126003273486450858) (lf 5570650139) (lf 3359031)) (node (lf 1269787) (lf 5436416071) (lf 1612345848116297766) (lf 3424615)) (node (lf 88859811120682653817520134) (lf 1712209) (lf 110016824868412175078228012) (lf 126453501706256))) (node (node (node (lf 11476885643) (lf 15033172022) (lf 11476885643) (lf 11476885643)) (lf 4094107701) (lf 972895731106496662) (lf 8658034785)) (node (node (lf 10403111059) (lf 15436054630) (lf 10403111059) (lf 10403111059)) (lf 103916332548252) (lf 68725987057693) (lf 3547567)) (node (lf 33537051025421) (lf 1663051) (lf 66528037642343) (lf 3375473)) (node (lf 32438747488267) (lf 62128917192721) (lf 132507057660081) (lf 15369175064)))) (node (node (node (node (lf 1335431) (lf 136349911810076) (lf 1335431) (lf 1335431)) (lf 7315234829) (lf 5839167571) (lf 68727597867061)) (node (node (lf 113809185431691) (lf 15033172035) (lf 113809185431691) (lf 113809185431691)) (lf 1515577) (lf 66526426767385) (lf 3277077)) (node (lf 47832446984199) (lf 1745101) (lf 106390194929471084095471648) (lf 3539279)) (node (lf 10335993998) (lf 7315628109) (lf 59930565173291) (lf 3506553))) (node (node (node (lf 10134610055) (lf 1876131) (lf 10134610055) (lf 10134610055)) (lf 96768768688270) (lf 6241853525) (lf 136905775325369)) (node (node (lf 26940249612303) (lf 123159664394326) (lf 26940249612303) (lf 26940249612303)) (lf 33539064487963) (lf 136903762026649) (lf 3326245)) (node (lf 48932092846089) (lf 127007486189767) (lf 827491) (lf 3318163)) (node (lf 1482915) (lf 12322848423588720590862) (lf 1126029664987136170) (lf 3506559))) (node (node (node (lf 1812062219) (lf 123156980039726) (lf 1812062219) (lf 1812062219)) (lf 3557187603) (lf 47834326425623) (lf 14020102025498824769596)) (node (node (lf 936845489248256140) (lf 15436914790) (lf 936845489248256140) (lf 936845489248256140)) (lf 1548349) (lf 1558297153620230170) (lf 3506487)) (node (lf 3959644179) (lf 7047094345) (lf 128108608643271) (lf 3178857)) (node (lf 126455045701766) (lf 53331750412361) (lf 131957302001868) (lf 9664692240))) (node (node (node (lf 24740957921293) (lf 15704342582) (lf 24740957921293) (lf 24740957921293)) (lf 12685058227) (lf 1777753) (lf 3293443)) (node (node (lf 14161240211) (lf 136355548954736) (lf 14161240211) (lf 14161240211)) (lf 1432179320012849198) (lf 123160135106716) (lf 3260741)) (node (lf 103914386186389) (lf 7181295691) (lf 66527500754985) (lf 3482023)) (node (lf 90067113590792198824411146) (lf 123709085573321) (lf 132506990543024) (lf 136349643374616)))) (node (node (node (node (lf 89070240874630) (lf 442403) (lf 89070240874630) (lf 89070240874630)) (lf 25841409253391) (lf 712787) (lf 16712130791)) (node (node (lf 13892722831) (lf 16107044931) (lf 13892722831) (lf 13892722831)) (lf 66524279136297) (lf 103972048137830297449857048) (lf 3473689)) (node (lf 118207768879251) (lf 1630279) (lf 123709823844560) (lf 3473751)) (node (lf 53328528744465) (lf 14832771277) (lf 1630362445917470762) (lf 3375485))) (node (node (node (lf 13355901063) (lf 15704809578) (lf 13355901063) (lf 13355901063)) (lf 26941189333009) (lf 14832804051) (lf 1121531563521802424)) (node (node (lf 82209907356971112272592904) (lf 128657222615126) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11584834534455803985946) (lf 136903761928345) (lf 3309867)) (node (lf 119307280507029) (lf 127008023109831) (lf 1876195) (lf 3473761)) (node (lf 30239724216359) (lf 114912858267791) (lf 1941613) (lf 10939924496))) (node (node (node (lf 5033385995) (lf 128654538260526) (lf 5033385995) (lf 5033385995)) (lf 3959840787) (lf 12617996332616565440534) (lf 778303)) (node (node (lf 5570207763) (lf 16108003440) (lf 5570207763) (lf 5570207763)) (lf 68723570860061) (lf 8389402717) (lf 3391803)) (node (lf 12550643867) (lf 15638012103) (lf 127008828350631) (lf 3391851)) (node (lf 3825606697) (lf 53331750412305) (lf 70926084186193) (lf 95667712540696))) (node (node (node (lf 112710479093899) (lf 12482797626) (lf 112710479093899) (lf 112710479093899)) (lf 16443187381) (lf 53332287348809) (lf 3449251)) (node (lf 10182981059645284720658) (lf 1540280) (lf 6510338135) (lf 3211591)) (node (lf 846763051944411276) (lf 99740291179273090748661770) (lf 108807456308923179341512744) (lf 3391859)) (node (lf 129204361715851) (lf 123709085573265) (lf 7852417075) (lf 95667980976156)))) (node (node (node (node (lf 4764852231) (lf 13825064995) (lf 4764852231) (lf 4764852231)) (lf 11142112670088899674126) (lf 118211795902611) (lf 2039929)) (node (node (lf 113811198697611) (lf 123159127523406) (lf 113811198697611) (lf 113811198697611)) (lf 11511025036863824265240) (lf 123709622509769) (lf 3490077)) (node (lf 14429642899) (lf 56630687948871) (lf 123709823844560) (lf 3211609)) (node (lf 352291) (lf 14832738445) (lf 130307900334283) (lf 3473789))) (node (node (node (lf 22541666230281) (lf 16644333688) (lf 22541666230281) (lf 22541666230281)) (lf 16174686383) (lf 16443449557) (lf 16846241978)) (node (node (lf 97316511015053) (lf 15033213024) (lf 97316511015053) (lf 97316511015053)) (lf 138001394393259) (lf 6376103963) (lf 3440943)) (node (lf 972861642219094152) (lf 963883583378350214) (lf 1892455) (lf 3162467)) (node (lf 56628540203047) (lf 936862535504150670) (lf 68726792478765) (lf 113259361976336))) (node (node (node (lf 11476770955) (lf 12482723894) (lf 11476770955) (lf 11476770955)) (lf 1482805) (lf 119311441649815) (lf 8658067577)) (node (node (lf 5570256915) (lf 1876092) (lf 5570256915) (lf 5570256915)) (lf 12685107381) (lf 8389369933) (lf 3522875)) (node (lf 12550627467) (lf 14027399305) (lf 1044962122311188646) (lf 3244397)) (node (lf 1400875) (lf 62127843418129) (lf 13577380161132188794928) (lf 113259898847256))) (node (node (node (lf 1171471) (lf 12483076154) (lf 1171471) (lf 1171471)) (lf 31339772796951) (lf 48934106505241) (lf 3383707)) (node (lf 954862087250813074) (lf 614467) (lf 6376054863) (lf 3490121)) (node (lf 8117414155484147122316) (lf 113263389532298) (lf 136904835915977) (lf 3539315)) (node (lf 1053944578863022218) (lf 132505178579089) (lf 203416228479026) (lf 113260167282716))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126454307012636) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315267629) (lf 8855446076609772716176) (lf 8389566549)) (node (node (lf 43433863536647) (lf 136351925076026) (lf 43433863536647) (lf 43433863536647)) (lf 11437260579666835947542) (lf 66526963769417) (lf 3457297)) (node (lf 30238247673863) (lf 1679561) (lf 53332287299617) (lf 3440975)) (node (lf 1261718) (lf 7315497035) (lf 1117024664621449416) (lf 3424633))) (node (node (node (lf 9597689991) (lf 15033720928) (lf 9597689991) (lf 9597689991)) (lf 97318524477583) (lf 5973385299) (lf 13872528070710125068344)) (node (node (lf 7600842263877932630150) (lf 131955220676686) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 16711622809) (lf 136903762043033) (lf 3227941)) (node (lf 31338296188951) (lf 98531217785703672605851654) (lf 126459139874978) (lf 3473755)) (node (lf 1466531) (lf 44535523106831) (lf 129207851638955) (lf 3408255))) (node (node (node (lf 109961364504713) (lf 11677491246) (lf 109961364504713) (lf 109961364504713)) (lf 32439284441139) (lf 1761367) (lf 68727329235005)) (node (node (lf 114910844559497) (lf 136354475212896) (lf 114910844559497) (lf 114910844559497)) (lf 1126003273486450842) (lf 1558297154291384394) (lf 3408183)) (node (lf 1946378259) (lf 5973286983) (lf 1612345848116068390) (lf 3457383)) (node (lf 127005338427527) (lf 53331750412365) (lf 110016824881924623227781164) (lf 128652524994576))) (node (node (node (lf 13624369291) (lf 827446) (lf 13624369291) (lf 13624369291)) (lf 7852204085) (lf 1108004270019068054) (lf 8657969249)) (node (node (lf 12013723795) (lf 131957099724906) (lf 12013723795) (lf 12013723795)) (lf 4228341815) (lf 68725718556701) (lf 3178821)) (node (lf 85835946946058649289785356) (lf 5302231115) (lf 62129454243913) (lf 3408241)) (node (lf 58827831894059) (lf 123709085573325) (lf 132506789224625) (lf 126454038577176)))) (node (node (node (node (lf 1204363) (lf 10469998620) (lf 1204363) (lf 1204363)) (lf 1433647) (lf 47834460741651) (lf 112434676557187076642734132)) (node (node (lf 9731956871) (lf 1876035) (lf 9731956871) (lf 9731956871)) (lf 31339772813337) (lf 103972048137830297584173128) (lf 3162391)) (node (lf 10256632912558071889926) (lf 1876173) (lf 106390194929471083827036192) (lf 3359063)) (node (lf 18143888220177) (lf 14027432139) (lf 59930564976683) (lf 3539321))) (node (node (node (lf 11208351879) (lf 15435874339) (lf 11208351879) (lf 11208351879)) (lf 96768768655502) (lf 7852466261) (lf 136904835801273)) (node (node (lf 44532435656719) (lf 14362124374) (lf 44532435656719) (lf 44532435656719)) (lf 33539064422427) (lf 136904298930377) (lf 3162407)) (node (lf 84628054144109948558278664) (lf 113812943986823) (lf 860261) (lf 3375457)) (node (lf 1876149) (lf 12322848423038629232654) (lf 1062978719843958954) (lf 3539327))) (node (node (node (lf 2885804043) (lf 11677769774) (lf 2885804043) (lf 2885804043)) (lf 32439284424723) (lf 12617996333166656897094) (lf 14020102025498287898684)) (node (node (lf 936845489248256136) (lf 15704342629) (lf 936845489248256136) (lf 936845489248256136)) (lf 68723570860085) (lf 1810525) (lf 3522871)) (node (lf 3959644171) (lf 99135754527527676485877768) (lf 128108608413863) (lf 3211625)) (node (lf 3288670247) (lf 62127843434569) (lf 1974385) (lf 85772107743256))) (node (node (node (lf 42333143965709) (lf 16107044918) (lf 42333143965709) (lf 42333143965709)) (lf 12148170901) (lf 53332287348821) (lf 3326211)) (node (node (lf 15944596496403) (lf 16107143280) (lf 15944596496403) (lf 15944596496403)) (lf 12685090993) (lf 123160135041180) (lf 3293509)) (node (lf 121506572230805) (lf 5302214667) (lf 66528037642313) (lf 3506545)) (node (lf 90068884478223274941366282) (lf 132505178595529) (lf 132506722107568) (lf 10201563160)))) (node (node (node (node (lf 1105927) (lf 1335350) (lf 1105927) (lf 1105927)) (lf 91276186993368266130636814) (lf 5839151123) (lf 16712130775)) (node (node (lf 113811198713999) (lf 16643981379) (lf 113811198713999) (lf 113811198713999)) (lf 66524279136281) (lf 123709622509781) (lf 3490073)) (node (lf 10268893319) (lf 47834058006599) (lf 15101296856) (lf 3490135)) (node (lf 1297089471455625232) (lf 15906513101) (lf 1630362445917274154) (lf 3391869))) (node (node (node (lf 13356032135) (lf 16107044899) (lf 13356032135) (lf 13356032135)) (lf 62125695688745) (lf 16443416787) (lf 1121531562716496056)) (node (node (lf 82209907429036952849072140) (lf 131955757547606) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11584834533905444192282) (lf 9150562459341049888920) (lf 3326251)) (node (lf 101715094462601) (lf 118211393151111) (lf 1908965) (lf 3490145)) (node (lf 56628003282983) (lf 113813078204559) (lf 68727060930667) (lf 95667175669776))) (node (node (node (lf 80396297311661228071944203) (lf 131953073193006) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 102816485367955) (lf 135804250415315) (lf 210015311609918)) (node (node (lf 1812127763) (lf 16643981413) (lf 1812127763) (lf 1812127763)) (lf 68723570810909) (lf 6510321693) (lf 3440955)) (node (lf 102814874558611) (lf 13490512009) (lf 135805189808295) (lf 3441003)) (node (lf 7046832169) (lf 62127843434513) (lf 62129454063665) (lf 10200989720))) (node (node (node (lf 85771571798154) (lf 113262180548666) (lf 85771571798154) (lf 85771571798154)) (lf 12685058197) (lf 66526963769431) (lf 3482023)) (node (lf 99516339626131) (lf 1540272) (lf 6510338127) (lf 3293511)) (node (lf 990878240020267148) (lf 129206509478091) (lf 108807751456828358694338600) (lf 3424627)) (node (lf 129205167022219) (lf 132505178595473) (lf 203417436569682) (lf 10469425180)))) (node (node (node (node (lf 2617434119) (lf 13825761358) (lf 2617434119) (lf 2617434119)) (lf 11142112670088899641358) (lf 117661972979858) (lf 66528306077785)) (node (node (lf 11745222791) (lf 13825253454) (lf 11745222791) (lf 11745222791)) (lf 11511308765289750364200) (lf 136904298930391) (lf 3522845)) (node (lf 14429642887) (lf 47834057990151) (lf 1859683) (lf 3277145)) (node (lf 417827) (lf 8707854109071898132620) (lf 130307900334251) (lf 3506557))) (node (node (node (lf 40133852274697) (lf 1015843) (lf 40133852274697) (lf 40133852274697)) (lf 132503030849681) (lf 14564368533) (lf 70926889558125)) (node (node (lf 114908697059469) (lf 15369764960) (lf 114908697059469) (lf 114908697059469)) (lf 138001394393243) (lf 6241804363) (lf 3457327)) (node (lf 972878684850667668) (lf 1035941177416278150) (lf 57731273482311) (lf 3309923)) (node (lf 56628003266567) (lf 114363102478478) (lf 68727060930637) (lf 117657408552976))) (node (node (node (lf 10403045515) (lf 548918) (lf 10403045515) (lf 10403045515)) (lf 3825639475) (lf 118211661586583) (lf 8658067569)) (node (node (lf 5570453523) (lf 128658296356966) (lf 5570453523) (lf 5570453523)) (lf 12685107357) (lf 8389369885) (lf 3326269)) (node (lf 837755303000948874) (lf 15638143177) (lf 1108013067185733798) (lf 3309933)) (node (lf 32438747504683) (lf 62128917192777) (lf 13577380161131920359472) (lf 117657945423896))) (node (node (node (lf 43431850270731) (lf 15369453626) (lf 43431850270731) (lf 43431850270731)) (lf 34638441930775) (lf 66526426882073) (lf 3522823)) (node (lf 954862087519248530) (lf 680003) (lf 1843297) (lf 3162443)) (node (lf 990895282651824268) (lf 128656552321162) (lf 136905372803273) (lf 3277173)) (node (lf 3288703019) (lf 132506252353737) (lf 2007157) (lf 117658213859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ce3e082391099 0x23d61e984f70751 0x23de0cd81a10a89 0xefa47cc3590625) (w 0x1d0a47dc3c306a2 0x1e2435e48fd8f4a 0x231a480c74511ff 0x1f9a481c8c10aca)) (q (w 0x122c3f549058916 0x2302483c8ed118a 0xb1a482c8e3120a 0x1e243c34909828a) (w 0x1e1c3c487689217 0x243e31285df121b 0x1ae2488c4a50625 0x1e2439949138f4a))) (q (q (w 0x143c48bc787122b 0x159431149198c4e 0x19f43d186569237 0x247e3d2872e923b) (w 0x1cbc490c7a50f45 0x249628789238cae 0x1f12369c7a50da5 0x1d1a493c8e107ca)) (q (w 0x24ae2a489298cee 0x195c490c9210f05 0x24be01683c0925b 0xf04498c38f11f1) (w 0x24d63d287649267 0xfc418949378f46 0x1e043ae43eb87d6 0xfc618285c50dd6)))) (q (q (q (w 0x8c22e2c7390d11 0x6f410c468983e6 0x86448987649273 0x24f626b880a9277) (w 0x62a49fc7ad0cad 0x6542874941822e 0x13e4456494387ca 0x24cc1e1494589e6)) (q (w 0x251e0f3821c9267 0x8de11b85710bb5 0x25261a8835908d1 0x176a3a1c9350e85) (w 0x16dc2b28629121a 0xb34484494b8cba 0x253621989309213 0x50a4a7c2a10361))) (q (q (w 0x12c428d49518966 0x255611e82f892a7 0x255e3cb87990e61 0x196a4acc3f30a35) (w 0x4640c3495b8c32 0x257e08c818a92bb 0x218a4b0c95d1095 0x226a4b1c1870232)) (q (w 0x61c0c48119014a 0x259e052818892cb 0x4f24b4c8230029 0x21824b5c4a10232) (w 0x524b6c843014a 0x210c40b896f8132 0x21044b7885a92e3 0x25ce33e879492df))))) (q (q (q (q (w 0x1c224bac7390e6d 0x12cc31c47098eda 0x14dc29d88d9054e 0x25e61ff851a92ef) (w 0x1b04385c7390e15 0x25f633a86c892f7 0x1cbc390c7a50e41 0x260633c86da92ff)) (q (w 0x1ca24c1c7990da9 0x1c843ca49819302 0x261e27c88ba930b 0x524c4c8410029) (w 0x206c00a498b904e 0x263e0a88153131b 0x1bc24c8c2e505e9 0x264e35683050ce2))) (q (q (w 0x195a4cac3350771 0x126c48847a98f52 0x244633b86be8937 0x265e4c5809b1139) (w 0x208c44d809b0029 0x22b24ccc99709ea 0x4644cc84f709fa 0x26660c481870226)) (q (w 0x21324cdc9130f29 0xc4a4cec89d014a 0x13e4458499f87ce 0x20b641680149343) (w 0x13cc46449a38626 0x269e3d286c4934b 0x1c4a33cc6790d99 0x1e9438749a98f12)))) (q (q (q (w 0x524d5c7830e1f 0x1db43d549ad902e 0x1afe32b86bf135f 0x19ec36149b1843e) (w 0x26ce38c821f0d87 0xa2a4dac9a90e0d 0x11dc43849b784a2 0x1cba4dcc86510c6)) (q (w 0x1e643cb49bb8e1e 0x26fe2538634937b 0x22c441182dd0361 0x6224e1c8791383) (w 0x271e0ae89c58136 0x272646e8841129d 0x210646e88410361 0x272e4348817129d))) (q (q (w 0x253a4e6c0a50459 0x524e7c81b10fe 0x205e40b8861138e 0x208e45888230361) (w 0x6c24e8c6e70609 0x1ab240dc81b10fe 0x17ea338c1ab0ce2 0x622356c6730eea)) (q (w 0x44c0c349d38132 0x21224ebc15b13ab 0x8aa4ecc09b0132 0x2640c649db83e6) (w 0x56c00a49dd82ba 0x7cc2d849df82ba 0x2940c649e18c76 0x279611e82f293c7)))))) (q (q (q (q (q (w 0xacc4f3c9830d8d 0x94415949e98516 0x27b64b9870293d7 0x1cbc4f7c7a50e05) (w 0x1c8a4f9c3ad13e3 0x27de38889f58f32 0xa9c4a849f98992 0x22ac1f988ee92a3)) (q (w 0x22dc2bc88b293f7 0x198432e88c693fb 0x209c45f81b093ff 0x280e49487149403) (w 0x18d247fc8ff0d91 0xe4428c4a05851a 0x281e05283e7077e 0x28263f7865f0fd5))) (q (q (w 0x9dc221817301fd 0xee41c8831282e7 0x28361f38a0b8a32 0x151a507c0e102e5) (w 0x1d0c2ef4a118aca 0x284e40980148e87 0x38c221816f01fd 0x207e40f801482df)) (q (w 0x1eb250ac5211185 0x14ec31947ad8e72 0xd7c2f74a178a6e 0x19dc3b54a1986b2) (w 0x212c23b88588ed7 0x200426f88c89437 0x14e41cb85cc943b 0xc241868406943f)))) (q (q (q (w 0x288e30086269443 0x28963c187a50ea5 0x289e2ec890d0c51 0xad2514c3390781) (w 0x288a515c2d503ce 0x111c4a24a238f06 0x28be3c48776945b 0xe5c2e54a318dae)) (q (w 0x240c46285ef0bd6 0x19f43c186250ac6 0x22fc32885f90ee6 0x180446188c10a42) (w 0xdfa519c8c71192 0xf041e18a35871e 0x17403080c8946f 0x231411e884c80bb))) (q (q (w 0x18941428903037a 0x19f433987830d8e 0x17e451987730eea 0x230429086550ca2) (w 0x231c46486011186 0x1d4e49a87529467 0x16dc48185950bb6 0x1940fd823d118a)) (q (w 0xbbc16382c503ba 0x209c32886590466 0x9c41544a399186 0x28e451ec2f71477) (w 0x232446188c10a42 0x28cc128887b048a 0x22b4432828d0c32 0x22fc413894f145a))))) (q (q (q (q (w 0x1e963d28772929f 0x57a516c6010c99 0xcdc01c4a338016 0x28fe3cc86c69473) (w 0x25cc3b94a418eea 0xb542fc89738c9a 0x1442521c65104a2 0x5440c34511922e)) (q (w 0x291e13882e4948b 0x165a524c7830c51 0x1e6a3a9c5dd0ea6 0x1e1e3c3864d0cea) (w 0x292e08f811d0029 0x289a526c5390b95 0x289e32885b70aca 0x293e1358271058d))) (q (q (w 0x1924528c9bd0f09 0x13cc4a74a538c4a 0x295647f8284929f 0x253e4a786171289) (w 0x19a252bc4fb1139 0x1c3518a598f22 0x7840f48a5b8356 0x2976301862683c3)) (q (w 0x189a52fc23305f1 0x1e643ba4a618916 0x267627d899c94c7 0x19542fc8a41050d) (w 0x299e0f3822094cb 0x231c4cc82970fc1 0x193425c85f69333 0x19f433987950eea)))) (q (q (q (w 0x8cc10f86b90d76 0x6f417a82f9059a 0x1f432a8651133a 0x185c463860110ca) (w 0x230c30c88c10a42 0x19ce4a788c9128a 0x3fa35cc0c10275 0x4ec0a082dd087e)) (q (w 0xd84021499d85ea 0x61a534c13b027e 0x186445c4a6b805a 0x185c4594a6d91c6) (w 0x19ca536ca6d0c2a 0x19a4003467389e6 0xd441a046698cd6 0x29be4de87668cd7))) (q (q (w 0x17ea538c0350781 0x19ac1df4a738c02 0x1e6435d466b8786 0x8c236ac6d514eb) (w 0x9441434a7783fa 0x68c0d2823094f3 0x72a53bca7714f7 0xd7402341cb8346)) (q (w 0x21620e5c1cb1472 0x295a51cc88703ce 0xb3417a4a5789e6 0x193425e82b294fb) (w 0x19d43ca86d714fa 0x17e43b987770cfa 0x12f632a865104a2 0xb2c08e826d04b5))))))) (q (q (q (q (q (q (w 0x5540ee818d0592 0x196425d8a1d0b32 0x180425e887b104e 0x230c2908617118e) (w 0x253c43286191182 0x19cc4a289a509e6 0x47c4cc8a648977 0x219430b818d0202)) (q (w 0xf041f4837e9333 0x277c0ae83370786 0x19242db88c51332 0x19d43ca87570976) (w 0x17e43b987770cfa 0x12f443d88270ca2 0x148430b88c70c02 0x219430c88c11186))) (q (q (w 0x269452b84f3129e 0x28da25dc673128a 0x277c0ae8757866e 0xf0c034898a8ee7) (w 0xb2c230811f023a 0x12ec1228773031a 0x148430084bd10f6 0x230c43288c71182)) (q (w 0x269452b84f3104e 0x185c339894f0cb2 0xc4a25dc9450c32 0x94415b44bd87de) (w 0x6f411046738caa 0x19ee33d86dc8ee7 0x298236ec11f0315 0x122c2888777852e)))) (q (q (q (w 0x253e080818c8a23 0x149a4ccc1bd0a91 0x1e524d2c1a90a6a 0x29fe1598a618da6) (w 0x1b2a540c0a10315 0xdec1e14a838cee 0x47c08e8a4b132e 0x2a161d0882708c2)) (q (w 0x2a1e03280670b65 0x29fc3264a898cb2 0x54450e880105aa 0x277c43d82511316) (w 0x232441386550ca2 0x2a140c54827828a 0x251452b84f30976 0x61c54488270142))) (q (q (w 0x231c4d28601150a 0x295c30b861910ca 0x13cc46484bb128a 0x209e2da864a8977) (w 0x29fe30b8601118d 0x2a1603080630b65 0x2a2e1f282390bbd 0x8b2381c9350e05)) (q (w 0x279c142493583e6 0x2a3e14b87de951b 0x218a548c3630c71 0x9442fe4a938c2e) (w 0x2a5e0308188952b 0x18542934a9980ca 0x2944ef81f89537 0x61c0c580650142))))) (q (q (q (q (w 0x19543b949df834a 0x1dd653a87748ee7 0x7323acc76d0eb1 0x8c253ac2310066) (w 0x1d1a54eca7700ca 0x1e643aa4a839506 0x2a7e33d82b08eab 0x1572550c57b0bd1)) (q (w 0x13cc4604aa38366 0x2a9e08e8186954b 0xe8405084f3132d 0x13cc43d4aa994ae) (w 0x16d42f44aab82b6 0x2abe0de8a54955b 0x22aa37fc7910dfd 0xfcc28a4ab18c02))) (q (q (w 0x2840528a129567 0x2ade0508940956b 0x193a55cc2330bb9 0x125c1894abb8b6e) (w 0x2af623584670656 0x119c55fc353067d 0xcac2344ac188d6 0x16dc2ee4ac3893a)) (q (w 0x1d163c48744958b 0x11aa3c4c3350785 0xc4a563c033006e 0x25242338ac98876) (w 0x2941df4acb872a 0x2b3e21a8516959b 0x176a4a6c94d08d1 0x163610c85450b1a)))) (q (q (q (w 0xdfa568c5850bd1 0x12741894ad380ce 0xcdc2354ad5892e 0x23fe47f821895af) (w 0xc4a56cc4af0625 0x28fc3914adb86a6 0x28fe56a851a8e47 0xc4a56ecad508c9)) (q (w 0x9d43094adf886a 0x61a13ac6310c6e 0x189a570c46701da 0x279c1434ae388fe) (w 0x2a0e541828893cf 0x1d9435e87470b19 0x1b2c33e86750cee 0x159414486c50d92))) (q (q (w 0x6f432a8651052e 0x19d621a84208b1b 0x163233bc5830c61 0x7d4118458d8472) (w 0x165e3ac85968cfb 0x193a362c3ed133d 0x79c2db821d1336 0xeea364c6550ca2)) (q (w 0xf0a1ddc3f5012a 0xfcc1dc499b814a 0x2b9631d85aa933f 0x52573c4f912d1) (w 0x13ec45047d38fa6 0x19cc12889e695d3 0x9c417b49e78caa 0x1140654aeb85f2)))))) (q (q (q (q (q (w 0x1b9a577c08915db 0x1b9e182800714b2 0x3cc077803f0076 0x29660c781310266) (w 0x93e123824f14b5 0x15940de87430a89 0x2bc627d88a88e87 0x1d0a579c2df09e1)) (q (w 0x13ec40f47438ca2 0x2bde15482f495eb 0x9d257cc3ff0625 0x62257dc6310a76) (w 0x13ec4304afd8112 0x2c0627d87dc95ff 0x11a4581c4330841 0x2c1e0188b0588d6))) (q (q (w 0x2c26005811f0316 0x2c2e28d83950a2d 0x2c36183830d096e 0x2c3e27d84f91135) (w 0x624588c0e50315 0x264e4c981aa9627 0x2c5628c83590a2d 0x212a58bc433083d)) (q (w 0x146a58cc84909fa 0x52c3ff4b1b86b6 0x23fe47f828a963b 0x1f7a58fc4f91095) (w 0x13e445b4b2189f2 0x149629a85249647 0x2c9642484f71099 0x13ba593c3530679)))) (q (q (q (w 0x143a276c4ed061a 0x1ce43b744ef87ca 0x15562aa89a49653 0x189a595c3fb0a31) (w 0x1804490c6571242 0x2cbe491850a965b 0x131c598c9f50f4d 0x198426a8b338cae)) (q (w 0xa6c0994b3589e6 0x18642934b37807a 0x132439182868a4f 0x1c8e173841504a2) (w 0x2ce61b3836f0dcd 0x2cee1ad83510abd 0x172a59ec49f08cd 0x117422245cb8736))) (q (q (w 0x16dc2c9444588be 0xac1ab8044967f 0xd5e2bc85ee808b 0x2d0620b840b0dcd) (w 0xc4a5a1c6150c65 0x17ba5a2c4b10956 0x12a456c4b478ac6 0x2be61fc8af895b3)) (q (w 0x16ba5a4c5cb0bd1 0xd644988313072e 0x2d3619a846a9697 0xefa5a7c4d50995) (w 0x189a5a8c06700be 0x142a5a9c601051a 0x1dea5aac4c912fe 0x2d5e39485f70e72))))) (q (q (q (q (w 0xdd433786e30e01 0x2540c54701800e 0x1cde594873696b3 0x2ca62b383df0bb1) (w 0x1c5a5adca85014d 0x2d7614386798cf2 0x1c4e38989150a15 0x1fd248ac3d30bb1)) (q (w 0x143a5afc19102a6 0x1eb438b4b61879a 0x1e9c32b47ad8cae 0x2d962728b2e96c7) (w 0xbd25b3c4d5165d 0x1e643d34b6985be 0x19243cbc6570f2e 0x1bc637883048f4f))) (q (q (w 0x1d1a5b5c7950c95 0x15942a18657135e 0x4dc064474790ae 0x39c4ec8014935f) (w 0x247c28449d99026 0x1ce438b47a38f46 0x247e33d87ae8e2f 0x193a5b6c657056e)) (q (w 0x24342ec4b6f94c2 0x215c2b2890d9236 0x1b943674b7190a6 0x195c14387af0d9f) (w 0x2dd6084829716e7 0x2dde231803508cd 0x2de61df80310771 0xaca5bdc28d0c49)))) (q (q (q (w 0xa3417c4b7d85aa 0x2e061e2851896ff 0x118a5c1c6cf0515 0x118a5c2cb77067e) (w 0x2de41a04b8788da 0x127c33b4b898772 0x2e36496891a9717 0x195a4bfc97f0a19)) (q (w 0x15942a14937926e 0x1ccc4d48450971f 0x2e4e2f282f89723 0x1922375c6eb0609) (w 0xcf25cac5d914de 0x2e5e2ac855b006e 0x15625ccc3390ac1 0x15e43184b9b8b0e))) (q (q (w 0x204e4098a4a973b 0x1b14525c3771711 0xf1428e4b9f8626 0x114c4dd85089743) (w 0x1bbe37783049747 0x2e125d2c20707e1 0x1e8c32b4ba7893e 0xeac4f8850c8f47)) (q (w 0x27ce4f9850e93e3 0x195a394c7390e51 0x2e3442b491f923e 0x1d1e3a388529753) (w 0x21125d4cba910a5 0x125c5c24bab85ce 0x276258ccb251632 0x1a41be49d9805a)))))))) (q (q (q (q (q (q (q (w 0xaca592c5ad0b56 0x514264491f923e 0x195c59884c8975b 0x2ebe21d851a9663) (w 0xb7c1634bb18a32 0x2ed618e83a89767 0x188a47ac31d11e9 0xcd42314bb78ac6)) (q (w 0x2eee2bc85e89773 0x2ef60c3805f0315 0x722292c1a90a49 0x14ec30941c98346) (w 0x14a60d485288c27 0x7e212dc1a704b5 0x6940fe41f9834a 0x7ee0d281fa83fb))) (q (q (w 0x9620e6c1a30399 0x14dc2c04259834e 0x160e29b85828b03 0x17322c3c5370b0d) (w 0x14dc2c245cd8a72 0x2ad604d8ab48b0b 0x149a54dc1a91535 0x18545ce45278352)) (q (w 0x2d3630c8b4c973b 0x246a0f7c19d03dd 0x14bc2ba491b8cc6 0xca617d83288aeb) (w 0x15da1bac2fd06e9 0x14cc30745778a5e 0x70e0cd81c28c1f 0x170a2e3c5310b8d)))) (q (q (q (w 0x6740f645c38a62 0x7160cd81c483db 0xc92193c2fb064d 0x684291432585f6) (w 0x1dde33287768a47 0x2d3a33ec0990cf9 0x199c4a14b4f89e6 0x8de33182369287)) (q (w 0x13ba53aca7b14e9 0x13a428b44ef8cce 0x1c0617e870094f7 0x14424f4c2e713d1) (w 0x6740f045118cca 0x2ce617e8b3883c3 0x2d025b3c4f316cd 0x13d45d14b4185fe))) (q (q (w 0x2d562798b549747 0x1a506c3071419 0x19bc003466d8cda 0x9633f8024800f) (w 0x6aa02bc68100ad 0x1a940d5466f8d46 0x1a0635381aa8cff 0x6aa351c6a90355)) (q (w 0x1b8417641ab8d56 0x1a96374830485db 0xd3a182c6ed0609 0x1bec1a746a78dfa) (w 0x1aa63d78656869f 0x1a6a32bc7ab0cad 0x1db4343469b8f32 0x1a5e39c86968d0f))))) (q (q (q (q (w 0x15a34ec7390d39 0x1ce435340578e72 0x1a2e372868a8d4f 0x1a7a34cc6e50d31) (w 0x1b94012469f8dca 0x1aae3c8873c804b 0x1a3a370c7910de5 0x1e44357468f8f22)) (q (w 0x19fe3c9867e8d5f 0x1a02352c7930d49 0x1e0437546818f02 0x1a8e3b186a28dcb) (w 0x1bda182c7630609 0x1cb433646e98e5a 0x1bae39686ee8cdb 0x1a82341c6e30d05))) (q (q (w 0x1b8c35b46a18dc6 0x1b7e37186de8d6f 0x52003c6e3000d 0x6b400a41a38346) (w 0x6a60d48014835b 0x520ccc1990029 0x69c00a41a5834a 0x1b8e4158014834f)) (q (w 0x52376c8310029 0x1fcc00a46ef9072 0x1bde41e80148de7 0x5237dc8350029) (w 0x340d840158f6a 0x4600881b0801b 0x148a009c0130361 0x14a20d8c52d0602)))) (q (q (q (w 0xba451545238a6a 0x1bf63308b668a53 0x1c8a396c30f1419 0x11c4375472389f2) (w 0xc541dc473988f6 0x1d8e1b68bb48e7b 0x21223b6c9f50e09 0x1e061e283f30ec6)) (q (w 0x2df23c8c2e71085 0x340d347938296 0x52c3fa47998022 0x1eae26784eb0992) (w 0x264a3d7c4fb1091 0x4823dac56b0ada 0x1940fd47f3805a 0x20c60fd82ca9057))) (q (q (w 0x27d432689090991 0x20d648e8b630f2a 0x114241cc9370bb9 0x5e241ec6271356) (w 0x622484c2df02aa 0x28ae03e8a0d828a 0x1c2439483ab0996 0x2d9e1b68657127e)) (q (w 0xee45bec06306fd 0x2ee44244bb58782 0x2f0652685e8977f 0x215c59f87590cad) (w 0xd40c54bc390aa 0x2f1e18a8b9a978b 0x2f2618f83170dcd 0x5ec070827701f9)))))) (q (q (q (q (q (w 0x1d025e5c18702ee 0x13ac5954bcd800e 0x2f4603081fa979f 0x192a5e9c1890596) (w 0x284a5eac5dd14de 0x2f5e0088013001a 0x2f6642882f50542 0x2d225edc2971241)) (q (w 0x16dc42b4bdd8af2 0x2f863aa859297bf 0x146241cc5b71071 0xb3417b4be387e6) (w 0x19345f3c23317cb 0x1c843b587950bbe 0x28342654be98e4e 0x16ac59283650766))) (q (q (w 0x2fb608e81a497d7 0x2fac58f8add023e 0x2c942d6837b0762 0x10d450f8be90b56) (w 0x2e542db8855134a 0x216c42b84cf078a 0x215c2b288510626 0x2fa6429885b0c02)) (q (w 0xeb25f7ca2f0e0d 0x2ce25f8c0830642 0x13242658bf38836 0x47c5ad4bf589f6) (w 0x2fd40a281870312 0x18942b5861b17e2 0xa344f787211216 0x192417c87950f36)))) (q (q (q (w 0x213c59285b50bca 0x269442c86011022 0x214c20187b7078a 0x2fd61f9884909f6) (w 0x1e045fbc76d098d 0x21241b684fb082a 0x2fbc1d5478187e6 0x624122807d0bf2)) (q (w 0xc541d44bef97a6 0x1c9c08f870915ba 0x56c0ae84cb1426 0xb9c4228bef028a) (w 0xdb43c0884b1086 0x2fd442a852116ce 0x10d426784250cb6 0x214c1e2885b0c02))) (q (q (w 0x2fa41f9884909f6 0x2b76428831310b2 0x2ebe4288baf0625 0x11424c2c9850991) (w 0x2eba5f4c4c913ee 0x27b41d44add95ba 0x27b62db836d0c92 0x5143bd87290991)) (q (w 0x31428f81890bee 0x90a5d7c405164a 0x215417b8baf07ea 0x192432685b7059a) (w 0x18644258415099e 0x2b7442b865b143e 0x2ebe42c885b0c02 0x9144228beb17a5))))) (q (q (q (q (w 0x17ec0a2814b0a3e 0x1c843d284c90bee 0x133c50f8baf0f2a 0x186442584150fea) (w 0x216442d86010cb6 0x21441898add09d2 0x2fbe3cb864c975f 0x61c18a810108a9)) (q (w 0x51428f8b9b17eb 0x214420a84c90bee 0x10ec5d7851a97f3 0x2efa5d7c8510626) (w 0x2efe58f84fb0c32 0x11fc41ec1091079 0xbd45ec828d0faa 0x6240168b5a97f7))) (q (q (w 0xdb428f8855030e 0x132426385f7028a 0x19343ca87210f4a 0x21243008bfb059a) (w 0x18644258843082a 0x133c1f984030cb6 0xbd25adcbbf10b6 0x2d6c5d84bfb851a)) (q (w 0x216456e8bbf175e 0x214418984350876 0xdb45f0870495bb 0x215429085b70ec6) (w 0xbda5adc849164a 0x62415d8baf8486 0x2f862d585ad0766 0xb24162815b04b5)))) (q (q (q (w 0x193c1668bae97fb 0x21145f088550b6e 0x2f86421885705ce 0x61c0c489d917a5) (w 0x2fac0a2814b108a 0x2f845b189f50992 0x287c5ad83a107ea 0x212c20a885710b6)) (q (w 0x27663fa83c50c2e 0x2d6c55a80e717a5 0x287c0c3818917d6 0x13241738145108a) (w 0x27643ca8721123a 0x215c42d84cf078a 0x185c42584151086 0x214c4d286771762))) (q (q (w 0xc4c27484410876 0x1dba4eccadd10a2 0x185432d4b5b8e52 0x276656e89d917a7) (w 0x2efc5c5c6171715 0x10d421d89d9163e 0x2b7442883130882 0x131c394874893b3)) (q (w 0x1d261b6831d0a86 0x2f8642882a317ad 0x2c942f08beb8c72 0x214c1f9878110aa) (w 0x16d42f64bff973a 0x212c5ff8bb09803 0x2694267865b0c2e 0x110421d89d9173a))))))) (q (q (q (q (q (q (w 0x276656e88510626 0x2dfa56ec6170cb5 0x177c3128b7f8466 0x1e743cd876b1216) (w 0x18ec42282d50c9a 0x15945ca85b710aa 0x2ffe42b860110a6 0x21542918bc713d9)) (q (w 0x215c42c860110a2 0x52c4c2864c93db 0x1e945fc4bc785aa 0x19243ca870f0e42) (w 0x211431d88550b6e 0x180432c8415178e 0x24725fcc85710b2 0xb5432687950f22))) (q (q (w 0x27b431d8c03908a 0x2fe44258bb91092 0x196426783c517fe 0x21125fcc8590c02) (w 0xb542db88550c76 0x146a602c64d0c92 0xa5c3124bf997f2 0x4642b287d51086)) (q (w 0x2efc58c8abd10a6 0x1e6c4858bf9163e 0x10ec2678857180a 0x196427487f5086a) (w 0x216c42c860113b2 0x19225fcc8510626 0x2b4451785b50f36 0x215429087810bee)))) (q (q (q (w 0x10545e388450c76 0x214c42c860110a2 0x30262c28bc0980f 0x301c42589591709) (w 0x1fd421a843b099e 0x216c4ec865909d2 0x301e5fc88510626 0x9ec2dd86eb05d9)) (q (w 0x17ec3128649062e 0x28bc48587950752 0x1c9c39287210e12 0xdb45b38563098e) (w 0xf141f98849172e 0x10545e38847109e 0xbb626786011096 0x131c2fb858b0c91))) (q (q (w 0x1c843d2858b937a 0x2d9e30087830f0a 0x215429182ed0a35 0x10545e388450c76) (w 0x10ec26784251096 0x276432c84e90fea 0xc4c42d88590c02 0xbb66038bf910a2)) (q (w 0x300a3c8c7911089 0x8cc05b4c038c02 0x62417b8c0b80fa 0x5140b18165059a) (w 0x27d44de84cb0c9a 0xea438687050d16 0x133c1e284030f6e 0x1c241d74c0d86da))))) (q (q (q (q (w 0x2154606851a981f 0x212418a8c030c76 0x301c1768bb908c6 0x1fd421a843b099e) (w 0x18044ec865909d2 0x2144189885b10b2 0x16841df42ed97f2 0x4745688c09156a)) (q (w 0x2efc58c8abd07e6 0x10ec5fc82ed163e 0x19644288313086a 0x1e445b142ed93b2) (w 0x21140a584c913ea 0x1eda5fcc4150b43 0xfd40c482f71816 0x58c0b282cd1092))) (q (q (w 0x1324327836d028a 0x1a2c39089bd098e 0x17643b887650ece 0x146c2db84cf078a) (w 0x215c5fc863b10aa 0x10543fa885b099e 0x241a083c082cb 0x2e245fcc37f00c6)) (q (w 0x14843c087491092 0x214c2d0863b10aa 0x212c20a8165173a 0x158c27487f5099e) (w 0x196422082ed0c62 0x2144189843b13b2 0x1e4c2fa84c882cb 0x260c4fa85a18c9a)))) (q (q (q (w 0xb5448e8b630f2a 0x21143c887498296 0x176438183a88f03 0x302e1e2851a980f) (w 0x21542db836d180e 0x2ee442487810c76 0x1fd442888570cee 0x118c18a86310ac6)) (q (w 0x25645d347818cb2 0x133c0b28781173a 0xbb4274885b086a 0x10ec4ec86590882) (w 0x19da0b2c8510626 0x5945df8b1912b2 0x11044ec865905da 0x2144189843b086a))) (q (q (w 0x2c942da8b9482cb 0x180442989a50aca 0x298c12285fa85db 0x2ae23c0cb63106a) (w 0x59428b48358b6a 0x2ae65cb885293b3 0x2dc258cc10908a1 0x2ae25b8c6010b6e)) (q (w 0xbc0d14bbf8ac6 0x2f6e5ed8842980f 0x62a41ec2971079 0x20f44214c0d8202) (w 0x1054608c85b0c02 0x3056300885a9827 0x1f542368c1110b1 0x125c42584150956)))))) (q (q (q (q (q (w 0x3046428831313b2 0x2ce23c3c7870c4d 0x306618f8c17862e 0x1d7a60dc5ff0bed) (w 0x82c2e1c5c30dd6 0x19fc3a785748ebf 0x2f365e681b08e9f 0x113c2c987590e29)) (q (w 0x10541b6831d0a42 0x307e0318a12983b 0x62a5b8cb7110ad 0x289459f4c21811e) (w 0x246e30085211236 0x119c5bb80e51425 0x308e2d58854944b 0x304428b8497163d))) (q (q (w 0x5960b288510626 0x18ec42d84df1805 0x2f1e26f8bc69807 0x3032608c2cd0c99) (w 0xeac2288c2580fa 0x1c9c39287091352 0x17042df8992984f 0xbe411985de9853)) (q (w 0x30b614686211857 0x18a2617c24305f1 0x188c3b28783185a 0x4040c34c2d8f06) (w 0x192a619c1451863 0x24dc2ec4c35937a 0x30de2db85d8926f 0xc4c0b284a913b1)))) (q (q (q (w 0x1024233416590a2 0x30e62ff863493b3 0x52c2d04c3b851a 0x2c2c0b245a189be) (w 0x51412282c6987b 0x31065178724987f 0x5da5abcb57098d 0x3f209ac187026a)) (q (w 0x310e0bf817b01c6 0x2d5c3118521177d 0x2154291836d16ce 0x10545e388450c76) (w 0x2efe30088491096 0x215a622c63b0f21 0x188c60285631692 0x1c94390890b0f2a))) (q (q (w 0x2962602c4cf10a2 0x1edc3c78c478d32 0x284c14b8aef0c4e 0x40408f811d1086) (w 0x132c0a28149030e 0x311442a836d180a 0x1fd45df84a10faa 0x133c2758395073a)) (q (w 0xe044088847109e 0x30f4236884902ca 0x2efe42c86010cb6 0x137c5ff8c0313d9) (w 0x4d24f6c8591092 0x1e4209ac79102aa 0x1fd409a8bcb02aa 0xf141cc83f913da))))) (q (q (q (q (w 0x5941868bbf0a32 0x27b642d865b187a 0x1dec0c387291759 0x7dc0d285f7022e) (w 0x19642d585b10a3e 0x2d245ef8648977f 0x188c39485630f3e 0x21541b68b67098e)) (q (w 0x2f1c42289d7177e 0x21444258b0d082a 0xe6c26788590c02 0x13ac3fa83950722) (w 0xdb448d479f82ca 0x2b442d5885710aa 0x1e7c30c852710a6 0x21441cd8391072a))) (q (q (w 0x1e7e32c885902ca 0x21541b68c27098d 0x2f1c42289d7177e 0x105409a87f509be) (w 0x1804236884b161a 0xe5c1c783c510b2 0x308a09ac5190732 0x4d430c852716e2)) (q (w 0xf141c7839707f2 0x594428879f0a32 0x216c32c846d10b2 0x4d661e884913da) (w 0x188a3cfc5630bd1 0x17242f48563125a 0x9f42fd491b8c02 0x210c4d48a2f08a2)))) (q (q (q (w 0x24b630087a9165a 0x24b24f6c36d1665 0x1f52496c859082a 0x24b442584a117b6) (w 0x216c42c860108da 0xca209acc3d026a 0x2f5a194c6a50dea 0xe8c284492d90a2)) (q (w 0x27d44ba844f098e 0x1ea45b1893f1352 0x2d9e1e987a29667 0x17b25b8c1d90ae9) (w 0x10545994bbf8482 0x2f1e08c84669667 0x1d825ebc5f70812 0x11b43d147618ce2))) (q (q (w 0x177c0ea86248f47 0x15940d841d58ae2 0x98413285f90c4a 0x1bac39f81d50356) (w 0x192432685c10b7e 0x26f43b584870902 0x195c5b38a2f1216 0xf4c30087a916c6)) (q (w 0x2f6e2db864883ab 0x26f426a860103aa 0x204442c885b16c6 0x118a0eac84f108e) (w 0x10825efc3150812 0x11a42318bff81d2 0x2f62602c3311807 0x216c300864d059a))))))))) (q (q (q (q (q (q (q (q (w 0x1f54611cb63137a 0x2b42613c8590916 0x158c5564c458c32 0x216c30086230c92) (w 0x2d8c4de87a91216 0x24fc4ba8509078a 0x75442b8859184e 0x51420484c883ab)) (q (w 0x196a613c961178e 0x90417b4c498c76 0x31360d885f89897 0x754627c4d510b5) (w 0x314612085ee83ab 0xe261c483850751 0xea40288019000d 0x2dc43134019875a))) (q (q (w 0xb8c4964b718c46 0x315639f81b098a7 0xbe262bc2e30021 0xe345d24c598482) (w 0x2e962b285d90bbe 0x316e1c683850b25 0x317632689570a15 0x156a62fc60117b5)) (q (w 0x142a630c56106aa 0x1e7c2a14b919722 0x318e2b18c508f3f 0x319630c833b08d1) (w 0xb24633c26d04b5 0x246a635c2cb18d3 0x21641fc8c3d08da 0x246e0ea884d02ca)))) (q (q (q (w 0x75442683a10269 0x31be57c851898db 0x7544268b1518d9 0x1324156864c98e3) (w 0x28bc4fa89bd0bf6 0x133c639c7a916c6 0x1804425841518e2 0x31d6422885910b6)) (q (w 0xc3463bc85118dd 0x10544f64c7982ca 0x246c42a8c79099e 0x246e42581d5109a) (w 0x754426830918ed 0x31dc267878098ef 0x1804425863b082a 0x216c63a891b10b2))) (q (q (w 0x27b42678c6e8f03 0xc243c08855082a 0x75442688511236 0x113a3c0c84b10b6) (w 0x18ec163491b863a 0x132442a82cd028a 0x2c542678c5f0c9a 0x31b420a85fb048a)) (q (w 0x31d442581d5109a 0x26f44fa87a9145e 0x18043c0885716c6 0x2b923c0c85910b6) (w 0x283c0a14c758b9a 0x1762507c2f50282 0x31e61e48c778b7e 0x31ee63784970a2d))))) (q (q (q (q (w 0x14541ff83f902c9 0xc241a88c0298fb 0x4d424e897898ff 0xc2430c8c04826b) (w 0x1e041d08134980b 0x2f0209ac1d5109a 0xbb2640c3070af6 0x146c1e28c7f0cb2)) (q (w 0x133c62f8855180a 0x31b4183849d18e2 0x4d442b8b63137a 0x1e0442d88590742) (w 0x214a09ac1d5109a 0xa9c62c41d597a6 0x64c0c887b70faa 0x16ac1cd85cc85db))) (q (q (w 0x1a0435981ee8f03 0x1a0608f8c6483df 0x1432636c11f08d1 0x6543db49239246) (w 0x62440987d50112 0x2586425818712c2 0xb5428689570c9d 0x11e43ea495789ca)) (q (w 0x284c08e81131096 0x61c0c4802d0112 0x320e03e818898e3 0x156c2ac80370391) (w 0xa342368634990b 0x322608e8a12990f 0x16aa645cb7708ce 0x12641894c8d8b92)))) (q (q (q (w 0x11bc2844c8f8946 0x12b41894c9189c2 0xa9c17c44ad896a 0x324e2208274896b) (w 0x32562bc8615173a 0x23e621d839511f1 0x325e184857f04e9 0x9d264cc5c90bd1)) (q (w 0xa9c17a457d8afa 0x327615386369937 0x7b4304824b0bf1 0x204442786b70ce2) (w 0x138430386488d6f 0x7fc2b486b70de2 0x2ca42ca85d90bba 0xf4c2db837106d2))) (q (q (w 0x211c42788571786 0x24743ca87650a42 0x2d8c3aa87a9145e 0x19b435846b790aa) (w 0xd6c13a41c38386 0x18542be46b18612 0x1ea451785f68afb 0xc7461884549653)) (q (w 0x5145e98c9f90a6 0x24fc38b87290992 0x216c26a8415026a 0x2b7409a4ca1909a) (w 0x1152650cca11096 0x215c18f83d30032 0x17fc06d8b9d1672 0x14f40d885f70bfa)))))) (q (q (q (q (q (w 0x1cfc37884151022 0x211c42783670dd6 0x32962b185469947 0x1322653c2790c25) (w 0x1c5c3948a2f1946 0x24fc3d48b350e16 0x1054599847508de 0x216c26a8589026a)) (q (w 0x18444964ca3909a 0x15e45ce82751953 0x2892655c65910a2 0x5140a984c90812) (w 0x1ca43fa850d12c2 0x247449f87490e5e 0xf4c512c84b09aa 0x4d46518cab10ae))) (q (q (w 0x211432c884d10b6 0x1152651cca10c76 0x105418e84c91866 0x32ae49f87290e2e) (w 0x5144b08c710df9 0x325c5c284090992 0xf4c1ea88570f6e 0x4d41d08851144a)) (q (w 0x32ac425893f0e52 0x328c42d84d510a6 0x328432c863b108a 0x133c28e4a25909a) (w 0x21143d58c7c98e3 0x31c4263836515ca 0x15e44d2893f0e52 0xc342e483f904ea)))) (q (q (q (w 0x28944288c9702ca 0x592572c415026a 0x6263ec309061a 0x1bac18b845501b2) (w 0x70a650c73f0e82 0x73c00f828306de 0x11542a383a901b2 0x17ec65081b1063a)) (q (w 0x177c2ec86430bee 0x213c26784d91742 0x31e420a8811108e 0x21442be8c3c803f) (w 0x327c512813518fa 0x28bc00f84c9028a 0x1c2c38b87290e8a 0x247449f87a90eca))) (q (q (w 0x2b9413a88570ac6 0x31f409a858910a2 0x7e20a885b144a 0x145c0c384cf1759) (w 0x1c5c39484550202 0x1854429831d127e 0x4d45128415003e 0x9d41aa8c3c803f)) (q (w 0x185c63e8c0310a2 0x289409a801f1096 0x16dc2f98b94803f 0xdb442b8bc307a6) (w 0x70e42a84d513da 0xc6402985bb0dcd 0x150c2cc85930642 0x70c2bc88530a42))))) (q (q (q (q (w 0x1ca43a28755169e 0x1ea45b184110836 0x211c42789ed127e 0x21541b681351022) (w 0x18c20e1c56309aa 0x212c30b82751952 0x4d442889ed082a 0x216c0e184d510aa)) (q (w 0x2e820e7c01f109a 0x17cc324457d899e 0x1e542ec857d13da 0xdb448e8bc30eca) (w 0x215442b85b7039e 0x9d42b18579003e 0x31f409a88510c2a 0x300a2bec85b039e))) (q (q (w 0xc5418e884b0c2e 0x2be42c985b50f3e 0x2d8c5e187450eaa 0x15f442985210f52) (w 0x21541b6885110b6 0x73c63e8135003e 0x73e2088bf2803f 0x6543db83fd18a1)) (q (w 0x323c25387d50dfa 0x2ccc42b884b0af2 0x11b409a885116ce 0xff642d84d5003e) (w 0x32122bec145030d 0x42c59c479f8a46 0xff44264a25862e 0x1edc2e48bbe87fb)))) (q (q (q (w 0x212c1e283d5191e 0x2d9c599850910ae 0x11b409a885109aa 0x2474397884d003e) (w 0x105448d4ae590b6 0x2b940e1885a9237 0x9042f841c3909a 0x14240ca83c50f6e)) (q (w 0x213426a86b70dfa 0x129c3ea891d0e5e 0x24fc38b891b1096 0x70c00f813508da) (w 0x1d5429085930b6a 0xdb41fe885316c6 0x70e42d8ae510aa 0x1c5c22881091085))) (q (q (w 0x12cc3ea846d127e 0x70c24f884b082a 0x326200fc01f026a 0x1eb448d413595f2) (w 0xff651787a88387 0x2ab235bc4cf0c9d 0x1e542848649078a 0x1682556c4d50e5e)) (q (w 0x2540c445a185aa 0x1322599c14515cb 0x1c5c39484511866 0x2efe2e48312975b) (w 0x62a5e1c3350ab1 0x1edc5af80951026 0x2e224b0c19512c2 0x25825afc3b906a6))))))) (q (q (q (q (q (q (w 0x1f545978961888e 0x213400f8849094e 0x2eb449f4bf388da 0x30f64258bad882a) (w 0xc9a5f9c46d17e6 0x1c38086f90606 0x1324010805501ae 0x1c84228844f098e)) (q (w 0xc0e284872f0e1e 0x150a63cc4091915 0x322e18a88530a42 0x118a64cc3b9132a) (w 0x322e2048bb91916 0x327e64c8365166a 0x2ad4650c11d1489 0x328e00f8849077e))) (q (q (w 0xd941bd8c791669 0x1d263a487f51946 0x7c424863b108a 0x327c42a865b18f3) (w 0x1d142b1801f1092 0x184431a4c9f8f52 0xcdc49784688c23 0x327e64f885a925f)) (q (w 0x196c2db8c7910a9 0x19242da85e910ae 0x18c42ff891d0f2a 0x131a63cc85b193e) (w 0x322e64c83651916 0x24fc3948447184d 0x1cbc28689610faa 0x2fcc63c83c5123a)))) (q (q (q (w 0x309e00f8849109a 0x246048808d1425 0x31e64e886ff06e9 0x2fd60a28bf50771) (w 0x32662ff82a70c69 0x31e41c3885b0c92 0x154423884f0b12 0x7c5fa8848993f)) (q (w 0x15e461b88569947 0x150a61bcc850ac6 0x18c433485630646 0x17dc2fe85ff01b6) (w 0x98c3074ca98a42 0x216a131c5f70bfa 0xf146548853186e 0x148c1b589d11946))) (q (q (w 0x211c4278c9f10aa 0x11bc23a801f1022 0x1c5c48e87950eca 0x1f543d48a2f0e8a) (w 0x1541b28bad08f2 0x24fc39484c70992 0x2134613884b082a 0x11e458c460f97e6)) (q (w 0x12412980069633 0x204c37c85fd1086 0x118c23483250812 0x151418a83470046) (w 0x212c40888470a86 0x24bc60f83c08df3 0x132260fc335132a 0x27d4263836517ea))))) (q (q (q (q (w 0x21243d48b631352 0x18e25fac415003e 0x2fd44254c278bfe 0x20d417c4bf58c2e) (w 0x1f541b282a70b56 0x27d43b58479098e 0x215c5b18657175a 0x193c42d4835882a)) (q (w 0x16ac5ec85b5059a 0x2c6426387d506ca 0x1cc43878721137a 0x50a398c50d0e5e) (w 0x3e455b82a70086 0xbb40ca87f50faa 0x214454d86590e62 0x1edc30b884b1086))) (q (q (w 0xfdc1f483ef0626 0x21245fa83c5106a 0x214454d8659003e 0x3e630b884b082a) (w 0x19a4191810d08a9 0x94c1b5837313a2 0x11d423785fd098e 0x2eb44d48a2f13ea)) (q (w 0x215429087a916c6 0x211c427841501f2 0x210c30a88531022 0x177207cc6171096) (w 0x3e430742ed8e6e 0x322207cc84d17e6 0x131c204846b005a 0x2584285872f0e42)))) (q (q (q (w 0xddc1bd849b0faa 0xcd44ca83c106ca 0x11b400f884910a2 0x113c010832686d7) (w 0xdac61e432788a2 0x11a21b5c84d08da 0x2ee419a8c1f01d2 0x212c50d8bac8937)) (q (w 0x21341b5849b0c1f 0xdae00f884901f2 0x2d5a24dc3c50f45 0x2441e18365182a) (w 0x2e6c510841d0a3e 0xcd460284091806 0x24642c88511772 0x212c50d84150605))) (q (q (w 0xdac1e2849b0122 0x212440888470a7a 0x162407c884d003e 0xc0e60a8ba88123) (w 0x1d2442d436b88da 0x7c424863b108a 0x304417b449b8cb6 0x177c119885b0c02)) (q (w 0x2d8c4de849b078a 0xdac30786570ed6 0x215c04888530aca 0x24607c8859109a) (w 0x24744858bb71559 0x216c300836b8f52 0x1cc642c846d0937 0x122c2048bc70fa9)))))) (q (q (q (q (q (w 0x18ec422836b18e6 0x300a1b5c85b0c02 0xdaa3a4c3090656 0xefa1b5c8590e62) (w 0x1cc61bd85b300c2 0x244307836b0cb5 0x3232048c0f9109a 0xbc0e4436b86ee)) (q (w 0xcd42b083c10f47 0x7c42480910a46 0xdfc00481c89023 0xfa42b087a30786) (w 0xd6c07c83351736 0x2442918bc31022 0x183c428801f1092 0x142a408c0f9109a))) (q (q (w 0x1bd41924835922e 0x180c2a286a50046 0x2ea42b283df07b2 0x211c42788570e8e) (w 0x1ea43a28853003e 0x204c204846a8e8f 0xf041b28063098e 0x314c3fa48138772)) (q (w 0x2543db819317b2 0x16d42c98365077e 0x2144409832b15a2 0x14243a389610faa) (w 0x148400f8849165e 0x24fc394891d0e5e 0x21644298b630eaa 0x187c5eb4747888e)))) (q (q (q (w 0x122c3ea8c8b1027 0x7c424874708da 0x1d1449f87290a42 0x216442987a9145e) (w 0x1f5440986f88e8f 0xf14284846d0916 0x148400f84470e8e 0x28bc3a2891d0e5e)) (q (w 0x183c42c88530f52 0x1a9437a46f990aa 0x24440886f88deb 0xc0a048c0f9109a) (w 0x3e442c86190936 0x2162048c091109a 0x24424587d51846 0x24642680f910b2))) (q (q (w 0x6e62b681b90a89 0x213407c80910c1d 0x3e61b283be8123 0x2b22181c3150a85) (w 0x158c2af449b8722 0x24fc39484ca8adb 0x1be61bd83be8c1f 0x26543a3c3930bd1)) (q (w 0xee2408c3e90af2 0xfa425e481386ee 0x213e1838a4a897b 0xcd44ca8b7d0781) (w 0x25860338188922f 0x1d1c5e04a1b8786 0x288623b850e8e8f 0x10a1a6c34d0a85))))) (q (q (q (q (w 0x15e46424a4b8182 0x7ac2cc4aad8c2a 0x2134627809083d7 0x11a40748bb88123) (w 0x2d32564c3350c32 0x2e6a5a6c0ed01ca 0x188a5abc55906be 0x1c5c3bd4b7d8f06)) (q (w 0x2ede04a83be975b 0x13bc39bc7370bbd 0xcbc1e04bd787ca 0x2f6620a8450865f) (w 0x2ea25f9c415089d 0x1b1428c4ba98c02 0x7c424809118fa 0x105441e4bf590a2))) (q (q (w 0x11b46094c118c02 0x212c5a287d510b2 0x13ac28d8ad915aa 0x24463e86c517ea) (w 0x2fd6428801f1092 0x105426389f708a9 0x1eb63d68bf29827 0xcd442c8ad11751)) (q (w 0x24463e86c5093e 0x11b4428801f1092 0x2ea43d6884a9753 0xc1c396839b062a) (w 0x146c28c846d09e2 0x21240488c7d0d8a 0x2fd442d8851003e 0x2464c082b4803f)))) (q (q (q (w 0x2ed23d6c1090511 0x185c3a44ba986a6 0x2fd622083128e93 0x213460ac66110b5) (w 0x1eac16e8844983f 0x1c444fa851905ea 0x127c42584151236 0x214c428846d15b2)) (q (w 0x21644968be10af2 0x7c32f88570cba 0x307c3d5c8490a36 0x307455c4853803e) (w 0x4d442588550a46 0x12bc56c849f0952 0x16d45f0863708da 0x214432c88530bd2))) (q (q (w 0x197c42b8c1f1092 0x214e00f865d10b2 0x17244258c1d10a9 0x21442368ad9093e) (w 0x197442c865f10ae 0x197442c81d50b6a 0x214c3d585e90a36 0x197c42b8c1f1092)) (q (w 0x1c8a0eac01f10b6 0xbe23d5c1090296 0x197442c85e717c2 0x216c32f885703aa) (w 0x11045f54853803e 0x2be425488530a2e 0x197442b885903aa 0x307c428885b0cbe)))))))) (q (q (q (q (q (q (q (w 0x19ec15a41d5803e 0xc4c1cd85e890a7 0x1c8e084872290ab 0x2d7a55ccc15003d) (w 0x14641c8839b1776 0x21644288ad9093e 0x197c42b83f30cba 0x2ae442681d5003e)) (q (w 0x197c42b83f30a36 0x213400f885b03aa 0x9444f4401f9572 0x2ae61f38ad883ab) (w 0xbd45f5c441194d 0x8cc1794c158c6a 0x307e1af8586983b 0xbb61f282ed09dd))) (q (q (w 0x3172611c36511e9 0x2f5261bc4e50326 0x18043c34bd58ca6 0x182c61447878ca6) (w 0xa6c3144c3d8c1a 0x177a627c6530ae2 0x314e32983df0ade 0x68a62ec14b0991)) (q (w 0x16c2639c03301d2 0x5444d64c8983ea 0x11a2646c05f1917 0x4643eb4c9f8942) (w 0x329e0f982ca9947 0x692654c0650349 0x328a655c0650066 0x13fc43889b90916)))) (q (q (q (w 0x32b611d822e9947 0x24ca657c2d50c9d 0x2b5c19b84690866 0x15bc2b88c289963) (w 0x322e0a98c8a9967 0x21c265ac1f70595 0x13a41894cb78c02 0x9b41654cb989d6)) (q (w 0x444d64cbb8592 0x17da65ec8690026 0x89c0e44cbf8c02 0x8f41154cc1805e) (w 0x2d5626b8b549987 0x8b2662c00d1979 0x7cc164423f847e 0x4744d64cc78c76))) (q (q (w 0x332630c846b023e 0x27e2665c1cd0461 0x2b62666cbf3082a 0x622667c4a9026a) (w 0x2941e04cd182aa 0x335626f887299a7 0x335e0ae815b1359 0x16cc2d6839306f9)) (q (w 0x331266dc65919b3 0xfd428c4cc590d2 0x32f61718cbc99bb 0xb8c66fc2a105e9) (w 0xf041c88ada99c3 0xb8c17a4adb877e 0x11602280ca99c7 0x122c23c8a9310e1))))) (q (q (q (q (w 0x339e1718cc499cb 0x482674c5570399 0x132a675c03508c2 0x1c8467583c306ca) (w 0x51426a850b0e5e 0x19840c5818901ca 0x187c3244ceb89e6 0x33b616e8cc48c3f)) (q (w 0x3ae16480eb0589 0x2182677c39b15a1 0xf941e987b9012a 0x33ce03c817699e3) (w 0x1ee267ac14b0a51 0x26b267bc86f07ae 0x8c267cc0e516a2 0xb3415a4cfb8366))) (q (q (w 0x14a45308aba99fb 0x1d142a2452985aa 0x324e649863099ff 0x9d2680c2510bf1) (w 0x290414442758b06 0x18dc2ff828d0bee 0x31cc2344a418c62 0xb40d34c7388c6)) (q (w 0xa5c5324d0381ce 0x1b0c10e4d058c02 0x34260528a569a0f 0x262a339c1dd0ce5) (w 0x5744a28d0b823e 0x21ec0c581891556 0x343e07381a69a1b 0x29da688c11f1289)))) (q (q (q (w 0x344e6658065039a 0x28d64cd8a350781 0x2b5c4cd894d0781 0x34240c5494d866e) (w 0x34562de864a95af 0x1944cd83351995 0x262c0c48d1780ce 0x251456b8d11023a)) (q (w 0x31aa56bcd0914ae 0x68c1184d0983e2 0x47c4a64d11834a 0x13cc56b494d814a) (w 0x286e04d8a1a95af 0xa1268cc1c90ac1 0x291c17b4d1b84a2 0x84c67e82f69a3b))) (q (q (w 0x3472109c6550466 0x33f62d78a1f0bca 0x75268ec6d50569 0x13cc68682f5059a) (w 0x33f20eac189028a 0x19c0328b51134a 0x864109877299fb 0x260c67e88c303ce)) (q (w 0xa2436586c71222 0x5140ae81d5051a 0x262c0c48d0d02a6 0x195408f811d132e) (w 0x14f452b83a1128a 0x2b5c279884d037a 0x158c2f788c483ab 0x87c2a3823311e6)))))) (q (q (q (q (q (w 0x213432a89111252 0x1b2c4db421395ae 0x11ac18a83b50426 0x2aa404a8aab01da) (w 0x7540c5818700fa 0x251452b84bb0caa 0x2b5c279884d037a 0x1dce32a89ea83ab)) (q (w 0xb3417a828d1a35 0x84c36586d90ee6 0x3b42358315076a 0x2aa404a81451556) (w 0x4040c5818700fa 0x12ec32a81bd03aa 0x13cc426894514ae 0x2d340c341d595ae))) (q (q (w 0x1b744c54213823a 0xcd450d82131552 0x84e279894514ae 0x84c55281d510c9) (w 0x240c46241d589e6 0x12ee54682b28427 0x1dce10e86d50561 0x157a481c1f90b65)) (q (w 0x4743e9494586be 0xcd42b04a578fbe 0xcc61988312951b 0x1bb2552c3351a31) (w 0xb545b74aa9837a 0x2aae3288cf509be 0x2b5e0df81b714b5 0x1eea5a6c5210bed)))) (q (q (q (w 0x9442fd4b6f8472 0x34362da85b099fb 0x285c46c4d1f86ca 0x348e4d285ae9a43) (w 0xc9617d86f50649 0x86237ac2390e85 0x2f0c46647438d86 0x296a5e1c5350a6e)) (q (w 0x87a692c3010a5a 0xc455f4d27810a 0x158255fc46b08ce 0x1892694c02f0062) (w 0x19543b94d2b8c02 0x2400781208ee7 0x3e61e280f89a5b 0x156a697c1bd1181))) (q (q (w 0xf145a34d318af2 0x91c16782b0968f 0x13a4362424785ce 0x62a699c5170a36) (w 0x2845144d3580fa 0x34e624d85189a6f 0x62a196c32d1289 0x34ee05089458066)) (q (w 0x34f628d8bb115b5 0x14625dfca19177d 0x34fe0ea85171572 0xd026a0c3550681) (w 0x26c4b04d4386a6 0x351e0a981889a8b 0x296a6a4cd2d0315 0x17e2035c06b00da))))) (q (q (q (q (w 0x15fc2f44d4b8a42 0x16b41c985b28aff 0x353e18e83ac9a9b 0x21926a8c3d70bbd) (w 0x5540c34d2f9a5e 0x35561e983aa9aa7 0x16b248ac6671229 0x1aa26a6cd4d0b9a)) (q (w 0x25fc2654a9f953e 0x25fe32a865309ae 0x1ad60f6866d0d69 0x4400681a50455) (w 0x355e008800d0346 0x21fc008800d1319 0x356e0d1822a9ab3 0x25c46aec2e71319))) (q (q (w 0x61c0c481170132 0x27c0c54d5f841e 0x26b26b1c1171ac3 0xbac5d54d5d9aba) (w 0x35963b683aa9757 0xdb41eb86550996 0x7c404c822c9acf 0x60c15d822c9ad3)) (q (w 0x35ae04f811705ee 0x35ac6b4882d1aad 0x17c6034d6993ae 0x35a2603c22d0456) (w 0xbac4964d698542 0x35a417b8d6b99da 0xb9c4e74d698542 0x272a6b4cd691396)))) (q (q (q (w 0x69c1614d6d85ce 0x358c0c482250132 0x359c40f4d6f93ae 0x344437d807d014a) (w 0x1bcc26f82c50c76 0x6940d386ef002a 0x359e0aa815d028a 0x359a6b8c36d12fd)) (q (w 0x8f44eb8d6f1ac6 0x273c17789c90476 0xb0a4e4cd691ada 0xbac4e549cf84b6) (w 0x272615089c9125a 0x301a6b4c1f10349 0x4c6ab4d6d81d6 0x35b66b682c89aaf))) (q (q (w 0x2b14381c7030755 0x195432983d706da 0x17bc1cb8a4c9adf 0xf544bf4a4d8bd6) (w 0x27c0d64d7386da 0x27c0d24d758132 0x20d641a86269aef 0x194c1ea836d13e1)) (q (w 0x318419e49f18caa 0x9ac13882c49af3 0xf541f288a69af7 0x135426b880e9afb) (w 0x5740ad898a9aff 0x5746884d8190f6 0x56c43f80129b07 0x1fd40c887d49b0b))))))) (q (q (q (q (q (q (w 0x1f640c887f89b0f 0x2d563298b549b13 0x122c3e74d8b8916 0x362c3ea4d8d901a) (w 0x1aa6c5c8590fea 0xf544f94d8f807a 0x35724f9c6550ca6 0x57a6c8c09f0132)) (q (w 0xb9c6624d9380ca 0x36561518d599ab2 0x1ee26cbc5230ab5 0x21b4430886513e2) (w 0x21ec26b87f89b33 0x3314173887e9b37 0xa8c6ca8d9d8026 0x15bc61e88729b2b))) (q (q (w 0x17742ef8627189e 0x1a5434b876b0f1a 0x11b456a838114b2 0x219c42f88690ca6) (w 0x8cc0808871102a 0x30142024d9f90de 0x1fdc6cf8b0b0a36 0x1ee4437886107ae)) (q (w 0xd9c623873a9b3f 0x2194245897f1286 0x1e2443083d71b3e 0x219c42f8655039a) (w 0x21bc0808871102a 0x8c43fb87b9031e 0x19c116823d0476 0x322c6ae804900ca)))) (q (q (q (w 0x62408e811f028a 0x27243eb828d0316 0xb9c17488431b2a 0x177c1b6870292ff) (w 0x149c66d856510da 0x19543298abf10d6 0x1aa381c07d10d2 0x2dc05c8c4f0076)) (q (w 0x1c34383868b1216 0x119c18a846d075a 0xf5c38186191992 0x8cc11e822510de) (w 0x195412e827105ee 0x21c440a886710be 0x264052807d1b2a 0x63c07680d312da))) (q (q (w 0x4740c38c8d0fee 0x27243eb809f12e2 0x210c4bf80930f72 0x272415482e705d2) (w 0x27c0e647039b2a 0x28f24b8c22d0456 0x29624bfc9c91b2a 0x30f44444a3d820e)) (q (w 0x242c6298777189e 0xbb439a87330ed6 0x8cc11e88851286 0x21d432a865312fe) (w 0x21745d5881910fa 0x1f646ca88870916 0x221a55fc9c90e06 0x194c6ca870316a6))))) (q (q (q (q (w 0xea25a9c7031112 0x2a740c44c4786da 0x32361b683aa98a7 0x3574664c06514e9) (w 0x62c0c4811d023e 0x161c60f8b1a9b3f 0x9c417b823d1637 0x30141894c1f8552)) (q (w 0x15946598881084a 0xbdc11985df0bba 0x21d4329825d04e2 0xaa440c887d10fe) (w 0x2724585851b078a 0x1c0c4448d95110e 0x27246ca82a89b43 0x170401d8a5a9b47))) (q (q (w 0x177405c836f0ae2 0x34c1eb83ab0bbe 0x1f40528d9110ee 0x21f443a86550ca6) (w 0x369642e8bab1032 0x1240a98a590ff1 0x40408e811f131a 0xe046d2818b0312)) (q (w 0x21d41468da115aa 0x1f6440c887d10fe 0x1a2c6ca88871392 0x1dac4f7878f0d32) (w 0x8cc12e88890f16 0x1e0c6d1827105ee 0x1c0c55f887b16a6 0x2d4c11e888496a7)))) (q (q (q (w 0x2eac6d1827105ee 0x10125a9c70310ba 0xc2421a86191772 0x54c11884f1039a) (w 0x47408f898d00ca 0xeaa6d2c18b0312 0x34c01d8da79672 0x2946c880b910ee)) (q (w 0x1a2c4f78da500fa 0x22146d087710eca 0x9c417b8233047a 0x206443e86551b46) (w 0x1214054885d1756 0x1f646ca8887091a 0xf1458585171392 0x21ec5a9846d0a36))) (q (q (w 0x5fa55fc703157e 0x2d4e27585190732 0x364403c815102e9 0x145c28d8da50132) (w 0xbdc11e8b5315aa 0x1fe46d1827304e2 0x2afc0ca818f10f6 0x2eac4e487d910fe)) (q (w 0x2afe054870310ba 0x47c4c680650459 0x24c0c58189023a 0x2eac55f87bb0476) (w 0x8b2381c70310ba 0x57400a823b034a 0x62c0c4811d023e 0x56c5534abf8e06)))))) (q (q (q (q (w 0x24c04c8014954f 0x2a9c55f8bab813e 0xf4c6b84abf8e06 0x368604f818c9ae3) (w 0x36626d1c9ef1b4d 0x1fdc439886509ca 0x303e60787269b33 0x13941ea86010a21)) (q (w 0x20146b988be9b4b 0x36a6151800c9b4f 0x35de0f88aa71aed 0x35dc0c5811f0349) (w 0x35de38181f1154e 0x62c0c4811f1b05 0x33626c1c703154e 0x185c1544cd98c76))) (q (q (w 0x359a6d5cd7b0cb6 0xafc4c482f7047a 0x35dc55f80a91b56 0x360c04c809f1392) (w 0x1bba6b3c703154e 0x356c119823d1ade 0x2afc31d89890df6 0x29440f807d1aee)) (q (w 0x2a9c6c18099013e 0x343c1654abf8e06 0x2646b38187157e 0x1c0c6bb8d83013e) (w 0xb0c13589ce957f 0x107620e83129ab7 0xa8c66282eb17c1 0xeba6bbcabf1acf)))) (q (q (q (w 0x26b25fbc65517ee 0x21926c1ca1305d6 0x1f2a426c84d05d6 0x22a440688e91ae6) (w 0x36b630087cc9b57 0x36be32a86531069 0x1841644db18c02 0xaa26d9c15d0312)) (q (w 0x1c0c6bb89c91af6 0x362e6c38d8a9b6b 0x1fdc672818f16a9 0x362c17587b90fae) (w 0x115c33a8517109a 0x36c222bc1450812 0x1fdc4388873031e 0x272414687b90fae))) (q (q (w 0x21246c38da49b17 0x1edc3fa885b10b2 0x35fc6c582eb0faa 0x161409a47b79392) (w 0x213424b849d15aa 0x115c232846d0f6e 0x196c1548619035e 0xbdc12181fb1392)) (w 0x2a9c6bb8abf1b6a 0xc40478a810012 0x47c0c381550316 0x7b78e06))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725388294),(6,15302295687),(8,15302295691),(9,15302295699),(10,657604719695413264),(12,67963555842068352477073370509482319890),(15,95663820357678),(18,130868802688602808906743815),(34,7674741834561635860620),(43,129660024460957366941220875),(46,792727552393306248),(53,16616688715103144019930474951534026758),(72,12802319643320634392602),(117,1126003273486385299),(124,113808983597131),(154,72846451646456524242059469),(178,8301953677456122576942),(183,121508115734677),(185,121508719665298),(204,80273610948643),(209,91819019944070),(210,94018043199622),(211,98416089710726),(212,124804368777350),(213,14905419600110310195234),(214,99515601338502),(216,194620672491619),(220,13208413748962376736809),(225,38689426680334067081797694),(226,10847144912192706764806),(228,11678310534),(229,38219666114402621207731180877032571015),(230,15436406918),(231,30226208005707572233650182),(234,1835103),(240,2170465435547780508135207559380998),(245,13355924648406880313355),(246,10994520702001000833034),(247,2150183021712667094620374800023562),(252,102266259726474),(253,128654538793098),(254,128655344099466),(265,9150666050929376960608),(283,13577348635934796931113),(287,1085463728873414798),(291,11585118260682304167978),(295,16616688732438838669006218255830958086),(300,12483723443),(301,12081062034),(305,112443752373287389384835154),(314,616568497357498785247711101128),(374,2596428236360868531539409442701329),(385,1612398074985767010),(386,14794739153262386675778),(402,247614002861602096447494873094),(403,6937391252185562137352696987500616),(404,2069053393575331976329668780900358),(406,9076838535089926774950),(407,936862535436583047),(408,8523422700980582056135),(422,13208332681419164295238),(423,124523196739434889154707464),(427,1121528813870252208),(437,9224457533572756660429),(442,12175328513094859710474),(452,12322848430735546228806),(477,1013423729169449105),(501,1026937277300465809),(504,2515288693821595292415957181939756),(510,203967997657150),(526,8412683687543608770707),(546,73752592532275843088703636),(555,337601152261181343108960322768848083353663),(589,1026942225639629000),(598,1121521666105114777),(602,16711549081),(605,153522700935649406041897353242),(606,1085492868750647503),(630,15034196124),(631,106389641527148872540094481),(648,299616551934913576221182001177),(657,1917155),(658,15705358563),(659,135804988711127),(660,2596457948433337581042625440620570),(682,15235342503),(694,1108012515215065193),(698,13282160193960348811304),(699,13282196222757367775272),(702,1228827),(703,1121528814205796553),(704,136355549880550),(705,131957033582792),(706,136355080093896),(707,136355549880520),(709,69293514628535288417087116678217302098),(710,20106865613482366968483541180318138385),(715,1914089222441615402),(720,7708172398800220013483080171347997),(737,2271899778577775247328590166507564),(738,3514641),(739,13429788193594314162220),(741,130307833233629),(742,16108069068),(775,4722789871817119481882),(776,9187586552977241342133),(777,16443408564),(783,940873120095347690419899826265),(811,233105055793214),(820,14351864145614343323654),(821,8486466158039661658246),(822,14942159955973048975366),(823,14315123789751604543522),(824,15089887040847405711394),(825,11585325446056640962586),(826,14832787602),(827,616568497505117774933978185928),(828,2810167),(829,3547451),(830,129204361674891),(831,14499591230488700059682),(832,127008090284167),(833,3350797),(835,3481873),(836,1058448728514674830),(837,3547409),(839,3186967),(843,3514649),(844,3547417),(845,3416349),(846,3514653),(847,3547421),(848,3350817),(849,14794739135668052885538),(850,14499591248083033849922),(851,129661131472797063147208712),(852,237503102304318),(853,3187043),(854,229255959691314),(855,3186983),(856,9187586559574512640201),(858,1338782648789837784812605715595270),(859,14020520861914041778236),(860,55617118538808251510825103),(863,166584602312766),(865,3547439),(866,1026944424327389391),(868,20771479611372406942638275606601916430),(871,3547447),(873,3383611),(874,2580783),(878,14429569159),(879,3350845),(880,3187015),(881,80273610948709),(882,14647165200672710262850),(883,2028448957264014187361744988487686),(884,3318087),(885,14942313105852063088706),(886,1035908187906162790),(887,1080944184179867760),(888,15052993570294320398402),(889,702641815480746012),(890,2454451367624186462040841685164049),(891,1116972981198831736),(892,1058460275534053515),(893,1053922586415644778),(894,563003285641347104),(895,3187019),(896,262466865186225991416331452422),(897,118209983750207),(900,3481935),(901,3514703),(903,3383639),(905,103670111835338168452448288),(907,3514711),(912,3383643),(913,27808503850348464511860761),(916,3514715),(918,1013426478284120262),(920,9224430507025982152843),(923,13023977838920633810992),(924,122408203798455938494070850),(926,114363102478407),(929,15975159617400802197542),(930,3449191),(931,1085496168627699915),(932,1121515068901155017),(935,2271889873848535090615370251567138),(937,316946806196440112715184603178),(938,3416427),(939,8634044614224938877063),(940,3481963),(943,2271899778577775247328590166507581),(944,13466573562360965169186),(945,100949254004975754436804687),(949,3481969),(950,2842959),(953,235226743528457478738983337998),(954,3039535),(955,13872496542762679066649),(960,9224453029973129404618),(963,37783396389402547879116856),(964,1040449725315760270),(968,102266258841646),(969,11585118262331840020509),(971,209465555796030),(972,125356406628498),(975,1108014166764740782),(977,11678310543),(978,3383667),(979,38690238436163497690366014),(980,230906032537662),(981,27808503850348464511885337),(982,93694961032856553415557145),(983,113261375381550),(986,20106703344301110340738612848971055138),(987,9224340414141169721407),(1001,684627416971264024),(1017,963853893275631759),(1032,9187564043225576104141),(1033,1058460275534569670),(1035,842253403660337206),(1037,12483723322),(1039,927821796849270862),(1041,14362771542),(1043,14020592919508079771708),(1045,128654538793115),(1046,125903880405126),(1048,75566497644411818020651146),(1050,2596448045819348736855267885908000),(1052,316950433158366405036788400176),(1054,2596448045819238029366478682644505),(1056,1474684),(1063,8671005660219488985293),(1065,15975159623998677270554),(1066,72846340947973834312122568),(1145,8264925050529462878257),(1146,100949475365906288218857546),(1147,196819561537571),(1148,125359158403281),(1149,113813011112078),(1150,3383655),(1151,153521189446297461233054695446),(1152,2941231),(1153,75566534713553545852207242),(1154,9150621011629736509529),(1155,9150666047626010296409),(1156,120958829699220),(1157,3449209),(1158,2596448045819939095722619451408464),(1159,316949224343254281945193316400),(1160,3481903),(1161,3383599),(1162,13577312604388730871887),(1163,8634116676221453066444),(1164,2596448045819348736853068325781536),(1165,12618036868861905264719),(1166,227057741840446),(1167,38689094494810157191938074),(1168,38690090862203211029659704),(1169,38689205319407381120532512),(1170,38689205319405182097276960),(1171,8855473062466563088465),(1172,3481959),(1173,1914086473058533414),(1174,12081020974),(1175,9076770979996071747719),(1176,1026940026280878283),(1177,8412692695292820635790),(1178,1058448728581857422),(1179,38689795678274732618809406),(1180,91277699689437103546294314),(1181,13613976375965979590694),(1182,1080949679992873053),(1183,235304079048766),(1184,10268819591),(1185,106389641527148872540037137),(1186,11208343687),(1187,91277847263391892245962766),(1188,1108003719860527254),(1189,309521583996834513706558095408),(1190,9076825023191532822663),(1191,10335928343),(1192,1121520012542247048),(1193,123709018415257),(1194,16174743727),(1195,2596457946921811380661609713369117),(1196,132506252411087),(1197,16779108567),(1198,14429667481),(1199,14429659278),(1200,13624262795),(1201,84672663699510),(1202,788214607453536334),(1203,13892968602),(1204,963850593868234838),(1205,1013428123927216264),(1206,78620316319790),(1207,657604169671082030),(1208,126455649788074),(1209,13688060632172052840508),(1210,3514721),(1211,125909182128248),(1212,132506252411081),(1213,2744623),(1214,3449143),(1215,102266997964863),(1216,2842939),(1217,3416379),(1218,1715923141249351706),(1219,14362312799),(1220,80273610948732),(1221,1008886590141939808),(1222,837749804301860922),(1223,837755852756664378),(1224,102266930888860),(1225,2028448957264014187371642338213922),(1226,1040449725382910154),(1227,8264798949191549976654),(1228,13208332681418425950255),(1229,113813011087535),(1230,56524071171448703609356424),(1231,1085491219147604166),(1232,15369683039),(1233,7822338331537795268742),(1234,1884387),(1235,3383607),(1236,3449175),(1237,3088727),(1238,80273610948662),(1239,55919313100224310939861132),(1240,38689094494803559316766734),(1241,12654745684133082873870),(1242,2810191),(1243,11437260581316103290902),(1244,1117015867252219958),(1245,2892119),(1246,3416445),(1247,9187586568370538348697),(1248,117660429279318),(1249,117660428451898),(1250,13892796555),(1251,13893066891),(1252,12416393279),(1253,12416393270),(1254,113811266068650),(1255,6936818043812565958802),(1256,14315123807345938333762),(1257,11745312907),(1258,10336018579),(1259,12550611091),(1260,1108004270018576467),(1261,1058448728581857446),(1262,102816082477195),(1263,13892935830),(1264,1062978718233223343),(1265,113811198787734),(1266,132503769120943),(1267,28714165183879959147659286),(1268,18136064257745605194104854),(1269,11584834534455804092442),(1270,38689574254288855445921854),(1271,3383631),(1272,264948488252753762155782873102),(1273,240186966904296145429062623246),(1274,3416411),(1275,2842967),(1276,1544786355409272858),(1277,1013424823445880910),(1278,9187528005075795230806),(1279,136354475286653),(1280,15033860192),(1281,2941271),(1282,1121531563521802297),(1283,123708951339183),(1284,131951596937240),(1285,68917073707744516361486534),(1286,1163291),(1287,995414277253963912),(1288,13208413754460270542886),(1289,783706608773414958),(1290,1053965465020031072),(1291,136905708314808),(1292,132505715417264),(1293,13893157003),(1294,123155772080221),(1295,16108069073),(1296,871548477747684348347026112544),(1297,15200693646216571584568),(1298,16617114724944771758837143642447208454),(1299,2535600816102068336287974356025400),(1300,1040445877024571527),(1301,221199),(1302,14020102025499160313916),(1303,3449203),(1304,3039547),(1305,837755303000883335),(1306,8634008580482332213386),(1307,1053956125546889354),(1308,9150422825756194070571),(1309,136352126935192),(1310,25577393810342749760629556947743772732714110763015),(1311,1026944424528707788),(1312,41377211416037468693662091008738115606),(1313,309520072286103623964014600221),(1314,10537320595),(1315,103916332589212),(1316,15200693644016407478328),(1317,900817241850847366),(1318,132506856521904),(1319,1126002723596443802),(1320,3121529),(1321,316950433453554850310979813432),(1322,11179006162634902224934),(1323,5608490317826732245016),(1324,3122240455364105195389349438561857214248787978),(1325,2028404384168011861222355525255174),(1326,13872528070708245995576),(1327,1507377),(1328,3121467),(1329,3416435),(1330,35062464758535447755767830),(1331,91277847263391892178780174),(1332,6789090952341408055430),(1333,10335936647),(1334,135797739929686),(1335,3121521),(1336,936862532081139847),(1337,1666400589724663858),(1338,1035924132972388494),(1339,8633913992245169733770),(1340,11437260581316170539030),(1341,123709555384477),(1342,1507389),(1343,9113700496934939041888),(1344,13892763783),(1345,13245041498890371907606),(1346,1126029114626662539),(1347,1126029114626760843),(1348,1112518315744649355),(1349,111225898279992692725637137),(1350,9076838540038266020006),(1351,7895891077217273716791),(1352,9187577545777181294729),(1353,136905774252086),(1354,1666385743700254775),(1355,11476877451),(1356,1400971),(1357,136905775415523),(1358,8633913992245169840270),(1359,38689094494810157191938090),(1360,1085497268072218825),(1361,1044962122311188519),(1362,74357461319993475235954822),(1363,14429937811),(1364,69518621698681120282239015),(1365,37782916841614473863487517),(1366,1121528813870399662),(1367,91579931144341311065571375),(1368,113257818792014),(1369,1085491220020134095),(1370,113809252540462),(1371,13892788359),(1372,9187505493132019638479),(1373,114852675792884724251983932),(1374,609135416402128351665124376726),(1375,118209916559423),(1376,74357424376962983069401222),(1377,9076811512392650924182),(1378,111225898334040836727767088),(1379,1108003719927357575),(1380,1040450275608486035),(1381,74357350617011035043405974),(1382,114363102478511),(1383,123709555384531),(1384,74962293209726508034818248),(1385,128656552321179),(1386,1026944424662982860),(1387,17115838850114959986196219847254360074),(1388,1121521666642092236),(1389,68916926156312123912347790),(1390,16779256023),(1391,1026942225236984008),(1392,1108004270018576531),(1393,113643749955257344492765209),(1394,13892796561),(1395,963850593868234847),(1396,15369617503),(1397,1482928),(1398,62871522002217068389302406),(1399,62871522002217068255076486),(1400,136353267253343),(1401,995412079573180603),(1402,927821796849270879),(1403,136352059785368),(1404,1085492869623087313),(1405,1121531562716496084),(1406,10335953035),(1407,13825204278),(1408,113259898986520),(1409,14564352146),(1410,1108003719121911954),(1411,9076766440658155200647),(1412,16510541959),(1413,15101264077),(1414,1117016417008984216),(1415,14362984543),(1416,10403078286),(1417,1204366),(1418,15101296841),(1419,119311374639250),(1420,103366736668787293322403865),(1421,136355549880545),(1422,963856087936098331),(1423,117659421892654),(1424,117657945497624),(1425,131955757547615),(1426,9224435015574619799756),(1427,977398780709625990),(1428,4722888954308798857278),(1429,123709823754385),(1430,38690238458673798842925112),(1431,38689205319407381657403424),(1432,4722789871817656352794),(1433,13892722715),(1434,563003285238792254),(1435,693282995252667918627511648273),(1436,247613398214211335395356065798),(1437,1108012515953549478),(1438,9187586557925178097814),(1439,13356005721448725102666),(1440,247614305056154502556540813318),(1441,1121530463204991160),(1442,1026944424662892697),(1443,132502963167313),(1444,8892384613399460028624),(1445,71032804635589902595661994),(1446,1666395640982986834),(1447,1558314197057093658),(1448,114363102093451),(1449,1013422628717961364),(1450,29319698121941536576086042),(1451,614092617278932528298211352774),(1452,13892763793),(1453,3023195),(1454,12654745688531666354198),(1455,8486479672687237652682),(1456,871548476862227118711013711904),(1457,228707009282110),(1458,316950432568012044583183843357),(1459,316946805790553202896428195902),(1460,12550865053),(1461,15200693646216236204092),(1462,38689094494809606832078874),(1463,6862837375892594237487),(1464,7627077366491404415415201427030088),(1465,38689094494807957900247062),(1466,316949223531480426020239458329),(1467,1108004270019068039),(1468,114363102478471),(1469,13872784779737511657576),(1470,15200693644017212915800),(1471,466993),(1472,15101296721),(1473,15975159621249294188566),(1474,74357424381469331744735432),(1475,1108003719927611481),(1476,8486466158589753508040),(1477,616567892894588977933727752392),(1478,316949224343254281396377288766),(1479,13208413754460270772294),(1480,2596388618048186536256528225402902),(1481,132507057660088),(1482,316950433269073898775002185808),(1483,74357498236005668575887560),(1484,9076838540037728813191),(1485,614092617278932528298211213510),(1486,1121530463808970968),(1487,581901340111485295569820836040),(1488,123709823844433),(1489,316941969902780279295553617942),(1490,33615965075103633936962293803352315611877976113218),(1491,616568496988541378628154933448),(1492,8634053621978312048841),(1493,96217066496016),(1494,3039575),(1495,131954013225104),(1496,15101239504),(1497,1126002723126485146),(1498,1053956675907190982),(1499,114363102478481),(1500,9076838534540707905743),(1501,1121528814205984976),(1502,1228939),(1503,72846525446943617425506480),(1504,1085496168627699916),(1505,1108011416844623974),(1506,13355827335),(1507,1108004270019068057),(1508,16617114724944771795730637837180223498),(1509,8117522241875204046988),(1510,262474119589653374185372729350),(1511,123708816728209),(1512,128654538793103),(1513,16779256039),(1514,309520072839564486373655674928),(1515,2596428235151942711924780267995153),(1516,1540282755513507862),(1517,114852675792886373922201692),(1518,75264524655623515829674192),(1519,1108004270018027591),(1520,136901614223406),(1521,132506252443855),(1522,1441853),(1523,499761),(1524,28413151358217949630644246),(1525,16443482301),(1526,968367938263400582),(1527,38690238436155800974508092),(1528,100949106390483070995275783),(1529,1540282755513507910),(1530,1103507267864068296),(1531,27808319472989616575340558),(1532,579425459516329135913662243016),(1533,1540153),(1534,1126003273486467242),(1535,14228807831),(1536,132505111232621),(1537,1108004270019084486),(1538,127008090284233),(1539,792729753094414482),(1540,74962293200719307437867208),(1541,15101263953),(1542,1163287),(1543,12802463768955077574670),(1544,316950433453455760122920230937),(1545,3468402264856836227094),(1546,1121531561978298552),(1547,2028456387322359833842423351623686),(1548,247614305093061503154592694290),(1549,203426093613138),(1550,12617973809),(1551,9150634522980589625496),(1552,10067517575),(1553,100952795824878851417890895),(1554,188431),(1555,1121523865061097589),(1556,20771479616325677961960456857401491490),(1557,13577632370957994491984),(1558,124524082331787358938792016),(1559,131953744789648),(1560,1261591),(1561,221207),(1562,15385161086953331720252),(1563,2596457949339663019895266176376849),(1564,1121531561642492021),(1565,1121531561641943097),(1566,20771641895413477735266988153133924386),(1567,1126003273485410331),(1568,3039579),(1569,66498742345067553988214924),(1570,614092919547303438100322713800),(1571,12322906978080524984390),(1572,16510705851),(1573,16174776465),(1574,13652184952591946137650),(1575,113643491664796120766554137),(1576,132506722107537),(1577,1053944579131490446),(1578,222108463186019),(1579,125357010428043),(1580,16174743697),(1581,1630361895557636173),(1582,12765570287955020832797),(1583,114852675792889122701271132),(1584,1108012517094400166),(1585,132505110978665),(1586,1040450275608019079),(1587,12685041810),(1588,9224214308402794545298),(1589,1126002722589589650),(1590,1108004270018969735),(1591,1085492869623152852),(1592,123709555343453),(1593,9076770979995400331402),(1594,8855495625551522644155),(1595,111225898334040836526440525),(1596,2150183031385254387290908018622474),(1597,1085492869623152855),(1598,1013427025824710702),(1599,1108004270019059913),(1600,1085496168560591049),(1601,1261583),(1602,1108013067185963182),(1603,1121531563520761913),(1604,9224435015573008933003),(1605,86322065752118),(1606,12322906978080524984334),(1607,1121521666105204940),(1608,871548477895258300936702566480),(1609,9187586561774341300440),(1610,9187564043226448634072),(1611,9187586566722143584457),(1612,1121531561642238069),(1613,16711647385),(1614,1121531562716496025),(1615,9076811512392046551190),(1616,14429692051),(1617,1116975727226069046),(1618,1612416766616059942),(1619,9224430485583491883162),(1620,94018647244934),(1621,770207355904385170),(1622,96218408689806),(1623,114852675792881974466011165),(1624,74357350589985035205591175),(1625,20771641885508748347590385332159676450),(1626,9224430485583491711115),(1627,136347831410742),(1628,1026944424931295389),(1629,1126002723327918234),(1630,103914386014262),(1631,1666400589724794962),(1632,11879637135),(1633,132502896591014),(1634,1474614),(1635,1058449279075868826),(1636,8486290489063469334667),(1637,1035924132972314758),(1638,3468402265407464456218),(1639,75264524660127665212891353),(1640,12550643854),(1641,114363102445743),(1642,6241566749),(1643,102814740168758),(1644,8670987641421523402890),(1645,9113750042583590322314),(1646,123709823770769),(1647,12617949337),(1648,12147990681),(1649,12349513885),(1650,1112442440247590937),(1651,12684861494),(1652,135803042062470),(1653,611604946926592691140735729696),(1654,12685107254),(1655,614091105752709613889171071176),(1656,644076875631173686),(1657,66498447057536491931697290),(1658,11585118287070851620893),(1659,1080943080842584118),(1660,7674777865008324853814),(1661,96218677100583),(1662,1666395639304904759),(1663,1896072624640639014),(1664,1666395640378646583),(1665,98416425296010),(1666,309521583443378121908913643542),(1667,15975159617400802197518),(1668,9224214306202697482379),(1669,8265109701964690702432),(1670,1126029113016270957),(1671,98416425255046),(1672,788210208669253766),(1673,70730646787495461475434630),(1674,114852675792886373519163437),(1675,64987400544547990366412934),(1676,9076838540037124898950),(1677,11437260581316170539046),(1678,11179006164834193850394),(1679,1126029110868287563),(1680,135255299653752),(1681,1062978720112394410),(1682,245127845437653925773738852358),(1683,91276814245717717129936913),(1684,1108012517093924999),(1685,13872528072909483999288),(1686,117657945956491),(1687,1035951066040360999),(1688,9187586566722344992934),(1689,1026944424595808413),(1690,1228815),(1691,127007553347719),(1692,8412728726838685819080),(1693,13892903047),(1694,8412728729037709107342),(1695,1121521666306465887),(1696,1049465171377447046),(1697,1035947225669755014),(1698,13893197963),(1699,10537255051),(1700,117657945882763),(1701,1666395640982986802),(1702,1126031864010391722),(1703,100949106390486919353589774),(1704,111225898279992691517685777),(1705,12550643862),(1706,100949475338883040650280974),(1707,125356406603951),(1708,102266662174783),(1709,6936818046561345028242),(1710,837749804301860927),(1711,6862977010027407228991),(1712,11745280135),(1713,11745304711),(1714,12802463769505168965646),(1715,136901614223423),(1716,842269349062525062),(1717,851283145991241791),(1718,9224218816400871252138),(1719,309519165923708232781210460174),(1720,279806791223194802764604743706),(1721,264948487773066341602665119761),(1722,99517547561103),(1723,136903627579455),(1724,609136323133382044985236701318),(1725,1126002723596443818),(1726,1080977166776803345),(1727,10469777501),(1728,1008891537675518010),(1729,783706608773414975),(1730,98966449578042),(1732,6862891440531216744481),(1734,9150287705671201398812),(1735,136123913954110099019494177768791812939782),(1736,837765747757408319),(1737,837763549405339794),(1738,136901681422399),(1739,1108014166764740774),(1740,4746638506657526472424196067819534),(1741,1008908581582118970),(1742,102266662182975),(1743,8486470650092604997695),(1744,96217603424391),(1745,562163087410092153941194414936854943088646),(1747,4645226443525887301468394335977489),(1748,136904499994759),(1749,41210814463258096156641644835921723418),(1750,79172958330896),(1751,299616551934913580619765579808),(1753,137451571470475)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521674,get4 s2521674 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521674 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e1a424c6591609 0x21c4439884d89be 0x213442c4d878fee 0xbac426c7f510b6) (w 0x11942368d879b0e 0x1edc1668b0508ae 0x23c01881551092 0xa3408f818b030e)) (q (w 0x2a9c6bb8abf1392 0x2c2c27844578e06 0x35dc51d47b78a2e 0x9ac1614a3b9392) (w 0x18451d8d5a9aef 0x115c6c1815d0312 0x115e3818abf154e 0x293c161863b03f5))) (q (q (w 0x194c6084a3b84d6 0x2fa2608c47f0caa 0xbac4254be98caa 0x137c42d4d5b90c6) (w 0x335420a8be89b07 0x1f5c3fb887108fe 0x2164608885a9b17 0x5546c582eb0faa)) (q (w 0x356c1518a3b028a 0x115c4e48d2d0202 0x62468182c29477 0x62468182c69b17) (w 0x24b651d892c9a07 0x28ec49682eb1989 0xb0c07389ce925b 0x1c4e3898bd89477)))) (q (q (q (w 0xd3a6d2c52110d5 0xfc2b583ad13de 0x132a1a7c65507a2 0x113a607c655181e) (w 0xdbc1b38b4113f2 0x335423f834f181e 0x195418e8da910e2 0x205443489c90fae)) (q (w 0x1d321a7c01710ce 0x74c2ba81c50d5e 0x1b0c485821b0c52 0x132418b872b0e4a) (w 0x33540ee8ccd0b9e 0x21c46bd847f0486 0xd3c20a8da90552 0x356c14686550ca6))) (q (q (w 0x210c4e487d708ae 0x335c00b814510d2 0x1ee411981550fee 0x21ac18e8bf6838b) (w 0x15841b6841509be 0x18ec291886d10e6 0x23c43081c50cb2 0x2a0403e802f0062)) (q (w 0x356c49682f70316 0x5543fb8cd708ae 0x33c1cc807a838b 0x11fc6c3407b8192) (w 0x7141668da910e2 0x356c1468cd702aa 0x21a44e487d708ae 0xb341468d868193))))) (q (q (q (q (w 0x359c438847f05be 0x1f5c0648187125a 0x32622b8d5b1392 0x2162067c41516a9) (w 0x10545f4847f1b52 0x27243ea810910a2 0x284c0a284571ab6 0x3240ad82eb02ba)) (q (w 0xbac0aa87f51b06 0x11fc42641c58192 0xb345f082df10b2 0x356c1468187125a) (w 0x32417587d508ae 0x2e42064c1c51392 0x340a0e2c6550ca6 0xb746b541d39b66))) (q (q (w 0xeb41a485de8437 0x1a142e289ef0ede 0x1954329803f0172 0x86c17a434f87ae) (w 0xaec11440c98192 0xb7417a421b85ee 0x235400689c90d0b 0x2d02357c23d0fd6)) (q (w 0xbda3a6c36f06ce 0xb0411847f58576 0x2d6c2ee484d8cb6 0xdb42db83d70996) (w 0x28d43f487dd10a3 0x1abc3d8823103e6 0x137c10d82330476 0x1f3c3f780350066)))) (q (q (q (w 0x6246b1818b028a 0x27c00486550ca6 0x5740c4421b8192 0x24b60648d110d5f) (w 0x27e60ad81130305 0x35bc37d492d925a 0x25bc0d382cb0c76 0x8f411286ef00fa)) (q (w 0x207c5d5820f0466 0xbe4509c099014a 0x25be6b7896e96b7 0x8943778cd90df6) (w 0x207c17c8233047a 0x27241078bab0352 0x324052809900fa 0xb0a496c92d13ae))) (q (q (w 0x89400982dd04ae 0xbdc13880129723 0x1f940ad8b9105f2 0x24b406480990fa6) (w 0x56c0c44be18436 0x24b435787d2981f 0x2f846078be10436 0x1f4c5c882f68437)) (q (w 0xb7c0c4809f0132 0x86c06487e502aa 0xbc25f0c9d7125b 0x27c5f08a1305be) (w 0x272410d80c902aa 0xe7403c4be1925a 0x3442681c17502f2 0x27e40c186af022e)))))) (q (q (q (q (q (w 0x86c4968be102aa 0x284c178421b8192 0x89416442f1813e 0x4840c3492d85ee) (w 0x62404f82f108ae 0x48c064815505be 0x7cc66c42f18436 0x48455f8b5a9427)) (q (w 0x48c064809f030e 0x1a2255fc1890436 0x2d6e04f818b0066 0x6a466c8ab51a21) (w 0x2d6e10781f316b6 0x23aa5f0c09f0461 0xbd46d488e91822 0x86c45a88d110da))) (q (q (w 0x47c0198be10576 0x2d6c37d809f0316 0x2d6e55f815d0192 0x1f044648a1d10a1) (w 0x1954329889d118a 0x33660c88d7290a3 0x194c1b683d70ea5 0x359e291855c8ea7)) (q (w 0x307c455894b1146 0xbb43a9889d1152 0x86c09186550ca6 0xa3406482330b12) (w 0x157430d475385ea 0x232460fcc1f0a46 0x16dc40788ab1ae6 0x86c09180c90ea6)))) (q (q (q (w 0x36aa3a9c2f50b12 0x48c60f4d6b8916 0x307e17a80c90436 0x202c4538cd91189) (w 0x6546b5875299b3 0x32411d85890436 0x8cc10d8cd910a2 0x1d4e064823d0476)) (q (w 0x1ef43e481911ae1 0x307c3a987b30f82 0x28d45f0884d03ba 0x86c0c580350066) (w 0x2afc0ae814505e2 0x8ec04f8b5b0b12 0xbd46d48457047a 0x1d4e064800d05ba))) (q (q (w 0x101c6d38acd1141 0x101e3e1830f0616 0x28d420284f10a31 0x63c203818b006a) (w 0xc4440287c306fe 0x8f43a9830b061e 0x514178821b0476 0x2d6c2c48abf02ba)) (q (w 0x301a178c0c9013e 0x32455f82f10fea 0x2944b7881e85e3 0x543778d1100fa) (w 0x83c119823b047a 0x5741788b5b0192 0xb746ab4407957e 0x57441682f70ea7))))) (q (q (q (q (w 0x32455f82f1080e 0xc2c29b8b9685e3 0x7343fac535080f 0x214600582dd0026) (w 0x13c24b7cc0f05e1 0xbda55fc3070612 0x56c4964b5b844a 0x28766bf8a1c925b)) (q (w 0x6544f888a10025 0xc5c18f8da293e3 0x142c4f9840b0e5e 0x42423c83d5038a) (w 0x22d44528833119e 0x194c0ca8d9913e2 0x27c627f80d30caa 0x27c64f887c30025))) (q (q (w 0x145a4f9cabf1629 0xaa4579865b0c5a 0x48c1878311117e 0xbc449682dd0436) (w 0x3244b7822505f2 0x86c4f8862d8026 0xb7c049807d154e 0x2940f9892d05ba)) (q (w 0x86e064896f05e2 0xb7c10d8d7f0c59 0xbc44b7892d05ba 0x2144115421b8192) (w 0x214607381868c5b 0xbc40ad821b0596 0x1f0c6b788d08437 0x21045c888d51142)))) (q (q (q (w 0x18b403e8233047a 0x2a9c0078d8b05ba 0x3244b780a50126 0x86c0c3863b0cb2) (w 0x2d6a178c2f102b6 0x25bc10d82f1057a 0x1c3c51140c98192 0x182c65987368437)) (q (w 0xf9461b82ed1286 0x11b428b42f1831e 0x8ba39bc4cf0c5b 0x18ec6cb492d838e) (w 0x1004189496f8cb2 0xcc11749f187f6 0xf4c2864a23805a 0x8bc03081fc9723))) (q (q (w 0x106020813c972f 0x2f861848af91901 0xdb449f870b0755 0x1d542ca4c1f89f6) (w 0x35ae361871899b3 0x1eda6b8c36d0995 0xcfa6b9c5170882 0x360e2108c030016)) (q (w 0x24de32f85b7126d 0x87a6c3c1e70b29 0x11fc41e4d8b92f6 0x17242bd8312907b) (w 0x232433288f09b2f 0x24ac32b49ff93fe 0x52c307492b8a42 0x272409f460f85d2))))))) (q (q (q (q (q (q (w 0x221c23f87d89b33 0x339c4f984049b47 0xbe40528093047a 0x2c2c28d8d9f05ea) (w 0x339430c870310ca 0x369e23687d710c6 0x36ae438847f0fad 0xb9c42182ab1b4e)) (q (w 0x339c0af4da785d2 0x3946888da905ea 0x185c0c581891a5a 0x105422a4db190d2) (w 0xeb438389a90202 0xb9c174896d00fa 0x31726d9c655078a 0x61c0a887f7082a))) (q (q (w 0xeb438289f51b66 0x1f46c8896d063a 0x145c1e284cf1b62 0x1f5c67288650a36) (w 0x369c30a8a9310d6 0x1954155846d1086 0x3312672c2e705d2 0xd6c31b8da78546)) (q (w 0x24c2024db18a36 0x369c31a4db3814a 0x145c6d883130882 0x33126d3c8691616) (w 0x1c0c31a82f504f2 0x369c432847910c6 0xdc6394db188da 0xaac6d84db58012)))) (q (q (q (w 0xd6c2c34db185ce 0x332c08e8ca89b6f 0x29455e8bb90312 0xc4c2028435129a) (w 0x8f411d8ce7157e 0x146c28b82f505f2 0x218c43287031616 0x36c44388dab0916)) (q (w 0x11b443488430fae 0x339417382e90556 0x11dc23f87e08e07 0x1fb423c88c6929b) (w 0x122c3ef4ca9929a 0xd6c5fa4ce5915a 0x36c628d8b0b0a2e 0x22e26dcc76b1aa1))) (q (q (w 0x23aa6ddcca919ca 0x11e444d4dbd86da 0x3b42334dbf8fba 0x118c1aa8b849b83) (w 0x230c23c87e886ab 0x2a4654880429b87 0x9e46cc81431946 0x11b44328cc504ee)) (q (w 0xbe411d8d631392 0xb9c174884305ea 0x10a6e2c7031392 0x283c11d8dc786ba) (w 0x358c28d851705f2 0x37144218dc99392 0x1c0c17382e908da 0xc1c5a289788e07))))) (q (q (q (q (w 0x18cc21e8bbe9b8b 0x17f221ec637149a 0x2efe20a8bd9175a 0x23ee183837f11f5) (w 0x36a400880130df5 0x6326e5c2a311a2 0x56c0d14dcd82ba 0x2da26e6cdcd0306)) (q (w 0xf4c4304b69854e 0x7742d84dcf90de 0x146424b86c49ba3 0x37466e8821c9ba7) (w 0x375657c89f10485 0x375e08981171359 0x3403c82e302fd 0x14d454d4dd990d2))) (q (q (w 0x149e29a85269537 0x172a6edc0ed0ce9 0xdc67445cb8a72 0x25364a68ce499d3) (w 0x1e62562c65f1589 0xfbc2bf47998026 0x15fe32e8a2c87df 0x2f62516c65f1575)) (q (w 0x45c6104abb89f2 0x33966ce8d5897b3 0x32423b1c4fb0ec5 0xd6463f4c9189ea) (w 0x246e27d891a98ff 0x349264bc30b192d 0x199c5c84d258342 0x356629c8d969723)))) (q (q (q (w 0x2e9a396c30d0e59 0x185c6224ba78c2e 0x31e617e8c78988b 0x14a20e1c4fb0385) (w 0x10ec56d45298cbe 0x1ad60ce86b495b7 0x2e326cbc5371b61 0x245774b8d8cc6)) (q (w 0x2cb632e8b2c95df 0x2d9a5cac65f1729 0x18546424b678cce 0x30a62988c289b3b) (w 0x32ca176c66705d9 0x198461b4cb38a5e 0x30f62988c3c986f 0x1ed256bc19b15ad))) (q (q (w 0x198c61647b58a5e 0x2ee630c8bb8985b 0x3242546c6191519 0x13d458c4c918cc2) (w 0x2fce27c8bf29633 0x3552251c4a30e91 0x13dc5c8474989ee 0x317e3318c5e9723)) (q (w 0x34226aac8f915b5 0x18645524d09801e 0x2d9e27b8b66954b 0x255a4f6c4fb13d9) (w 0x13e466649578cc2 0x36c60528a34999b 0x304a6cfc6191b3d 0x198c5d24c1389f2)))))) (q (q (q (q (q (w 0xf5404283ac974b 0x2fca6eec4f5063a 0x1594616421b8436 0x2a4c30c887110d6) (w 0x377e173870310c6 0xeb438389a917e5 0x9c46ab4de18caa 0x8f46f1c2f905ee)) (q (w 0xb9c43482e91086 0x189c30088729bcb 0x1e0c3298de7851a 0x30a26f4c2e70e06) (w 0x1fdc439857f09ce 0x4c673825d1bd7 0xbd411982cd0bba 0x378418b8de905f2))) (q (q (w 0x205442f88690ca6 0x25b403e87950eca 0x15c417488431b22 0xb9c6f2886f185a) (w 0x37944378ddf0e06 0xc746f04ddf85ce 0x21c430a8a9310d6 0x25b403e87031bbe)) (q (w 0x177a6efc2e705d2 0x194c11982270ada 0x37a61518d568adb 0x21a42b68ded85f2) (w 0xc7443583150eca 0x25b4381807d1bc2 0x37be17382e91086 0x17ac2ac859b0a45)))) (q (q (q (w 0x37bc437823d0af2 0xc5418e886b0cb6 0x25b403e87031bc2 0x37be17382e91086) (w 0x218c6d3c49f1b4d 0x15fa6f7c2e71bde 0x322c3fb887309be 0x47417a8187059a)) (q (w 0x15b46f14df188ae 0xc744358de510de 0x37c44318de1062a 0x21a43818def10e2) (w 0x25b403e87950eca 0x210c155809f1b22 0xbd26f0c2e705d2 0x1f5c3fb89c9197a))) (q (q (w 0x194c28781950326 0x1ee404f87030caa 0xb9c17488430126 0x21946ef8de0997b) (w 0xaac39782e7197a 0xb341718dea9bbf 0x378612e881510be 0x15c46f08de705e9)) (q (w 0xb9c38186530ade 0x29d46718d929bcb 0x379443886150546 0x8cc2ef85dd19ca) (w 0x1e543c187650ca6 0x377c0c5818901ca 0xaac17382e91086 0x272401981209b27))))) (q (q (q (q (w 0x21ba6f2c2f9045e 0x367c6f2823d1b26 0x39417382e91086 0x377c155818b0312) (w 0xbe422b8de49b27 0x624072823d1b3f 0x3946cf4de58316 0x37826cfc18b0312)) (q (w 0x18cc438856f0ae2 0x37862b182f504f2 0x4840e380350abd 0x21c42b2886b08ae) (w 0x158c6f089c90546 0x8cc2ef85dd19ca 0x364c6f2886f1b3e 0x194c0c5818901ca))) (q (q (w 0x1d9417382e91086 0x364e6ef82ab0f2a 0x1a3418285730d45 0x5a406a842b01ea) (w 0x217c381814b16aa 0x8f44378867102a 0x1ee40c98ce504ba 0xba442182ab0476)) (q (w 0x1a7c3b585df05ce 0x16fc287873b0e6a 0x64c4ab84e50b82 0x339c3fb8873186e) (w 0x48c4e482f5059a 0x8cc38186550ca6 0x8f4437823b0f72 0x35617382e91086)))) (q (q (q (w 0x21ac2d58c2310c1 0x196454d8a9319d6 0x21c443686331686 0x1fdc43982f10b6e) (w 0xb341778ce704f2 0x219c40a885f0ca6 0xbb42da8ce504ba 0x1c0c11987d7032a)) (q (w 0x21bc11d87b90caa 0xaac1748843047a 0x30f443940f585ce 0x21c42b785710c4e) (w 0x3d417a828d0546 0x1dac48585df0ac6 0x250c17687350e66 0x339406a87d7032a))) (q (q (w 0x8ec11e87b910de 0x1c0c32a86530466 0x205442f82e91086 0x364c4f782e70556) (w 0x3d44bf82f881eb 0x52c06740f58556 0x218c0ca8ce70fee 0xbdc4e484570fae)) (q (w 0x24c3dc870305f2 0x219407a82e91086 0x83452d42ed85ce 0x2dc01d81db0096) (w 0x177c12e81950172 0x21bc67287d70bba 0xbb4119823d01aa 0x1cec39a868b0ed6)))))))) (q (q (q (q (q (q (q (w 0x32f41d580d30f72 0x1f44b68d910126 0x1954329886501ea 0x217c17488430556) (w 0x27bc1738867102a 0xf452d404b9b26 0x170434580b90076 0x19642b688730ee2)) (q (w 0x8941b785b11a46 0x8cc433881510be 0x8f4437823b0f72 0xba44218ce504ba) (w 0xeb418a82ab05ce 0x27bc32a83ab06ca 0x340a06ac5b51b26 0x3c17180f702a2))) (q (q (w 0x2e46c780b681eb 0x2dc01d8d8e81ef 0x17743b8868b0172 0xeac1b6886d01aa) (w 0x205442f86550ca6 0x8cc6c989ef10ce 0x34c12e823d10de 0x3d43fb818f1626)) (q (w 0xaac11d87b919ca 0x1f417382e91086 0xe0420240d59626 0x3cc58a851913a2) (w 0x5ac0b3803f099e 0x63c345869f0176 0x17742e0887283b7 0x1ac16881db0ee2)))) (q (q (q (w 0x205442f86530cde 0x8ec3dc823310ce 0x339412e823d10de 0x36440c481450742) (w 0xb9c174884301aa 0x2d0a0edc2ab0096 0x21ac15182f504f2 0x313c2b1856910e2)) (q (w 0x194c3b8878f0bbe 0x8f443782330e06 0xb9c174884319ca 0x2a4c6d3420d8556) (w 0x1a9c18b82d190c6 0x3cc6a889d10ede 0x4bc03781d910e2 0x1a6405d8133166e))) (q (q (w 0x76c01e820d0d16 0x217c38186530cd2 0x21bc1198867102a 0x36440c58101047a) (w 0x1fc041804b01aa 0xaac11d87b9031e 0x3ce17382e91086 0xf41068699025d)) (q (w 0x210c11d87b90e06 0x59a01ec2e705d2 0x4c4055828d14fa 0x63c34c869f025e) (w 0x193461e829e8267 0x30a433f84e70da2 0xbd416688730b82 0x205442f8653051a))))) (q (q (q (q (w 0x97411e886f10ce 0xb9c174884319ca 0xb5443941db8556 0x4c4349869b02ce) (w 0x63c01f80ab03b6 0x8ec3dc81330f42 0x1c0c17382e91086 0x15bc20786ea807f)) (q (w 0xa8c431887108a2 0x217c381865508ae 0x339411e886f10ce 0xaac17382e91086) (w 0xb3466a81688157 0x1b40d580ab05ea 0x1a1c34d80bb00de 0xfc09786950d26))) (q (q (w 0x4cc3b885dd0bbe 0x63c07980ef007a 0x219c40a87030ca6 0x1ee41198d930e1e) (w 0x97411e886f0476 0x5140c5810119ca 0x210c06a8d910312 0xf615582e705d2)) (q (w 0x322c08f8abb10c5 0x4040c482e70e06 0x34b40af403f8316 0x62417a845700db) (w 0xaac6c8803f0316 0x2ae17382e91086 0x1e1c5ea829b1851 0x3ce223806c8177)))) (q (q (q (w 0x317430084110175 0x217c381887109be 0xd3c12e8721102a 0x8cc11d87b9031e) (w 0x21cc166823d10de 0xfc3fb803d0156 0x1f5c06a86551b22 0x210c6728d930e1e)) (q (w 0xf617382ab05d2 0xfc01e80f305a1 0x3546c8818b0312 0x364c38782e91086) (w 0xb9c3eb82ab0096 0x111c171806c807b 0x339415182d105ea 0x2c4c0c4818b05ce))) (q (q (w 0x13a46ec403f8556 0xf04362815f01f6 0x4846968b0d062a 0x1c0c32a844708a6) (w 0x210c672823b10d2 0x2c4c0c482e705d2 0xfc155818b0202 0x47c68b8d5c807f)) (q (w 0x624589803f10c6 0xf4430896d0316 0x1c3c17382e91086 0xf6155804b1b26) (w 0x137c4308c190995 0x51450d840b082e 0x11442298d5f062a 0x21cc0808dd70226)))))) (q (q (q (q (q (w 0x9dc43187f70276 0x1284258804305c6 0x27246e48d6305ea 0x195411d8ce5007a) (w 0x205417488430e06 0x1c8438782e710ce 0xf6155804b1b26 0x114401fc40b1671)) (q (w 0x219c40a87030202 0x34c18f83170e1e 0x1f41d683ab1b22 0x25b46c989ef0caa) (w 0xbe422b88631b3e 0xba442182ab007a 0x136c62e404b85ce 0x5443fb8b39007e))) (q (q (w 0xc7c069804b030e 0x218c1d683ab062e 0x115c03e896d1b22 0x195401e82f91b3e) (w 0x219c40a82e91086 0x1c844f782e70556 0x14842a2403d9b26 0x12e0048a32807f)) (q (w 0x1462036c5b91325 0x2194055c51b1aaa 0x8f43dc886f07ca 0xf14434822f0476) (w 0x8ec11e8cf68177 0x2ec430822f01ab 0xf417382e91086 0xf406a8d9e8177)))) (q (q (q (w 0x3ce17382e91086 0x3ee01b854f0399 0xdc0c58cf90311 0x2ec07988610782) (w 0x2ee01e83c505ce 0x2ec4b680d51bc5 0xba44218869007a 0xf543e6403d85ce)) (q (w 0xf543fe40bb9156 0x2b6428d40f38f66 0x4c618e8546825f 0x4ce397870f1235) (w 0x14d418785391649 0x14dc29c85ea82cf 0x2392106cde303b7 0x301a14dc8ab063a))) (q (q (w 0x1694291429f80ca 0x156c630858685a3 0x19fc368829c85cf 0xba62678b80853b) (w 0xbb6472856511e1 0x62a178c0991a8d 0x101428a43178126 0xd3e184830d086a)) (q (w 0x7e2207c4df1459 0x105e2d685ab00d2 0x29f226dc9bd0afd 0x20c05c454f851a) (w 0x1d9c4de8c5e8173 0x18f432d456d958a 0x169613c86328b0f 0x19fe3e083d71139))))) (q (q (q (q (w 0x15fa346c0a314e1 0x1594474469385aa 0x4c688469591be 0x1bb234dc00d0022) (w 0x1a8e00680110026 0x1bda353c27905e9 0x236400680110026 0x1c0e6bc85608da3)) (q (w 0x1cce004837b0cd5 0x22b239ac6a70c65 0x180445d473b9576 0x1dc61b685988edf) (w 0x17da3c3c9a51649 0x13946d74943882a 0x13ac56a49578916 0x236430088dc92db))) (q (q (w 0x1bdc300898892ff 0x25fc00680110026 0x4400981a89327 0x68a519c535001a) (w 0x10dc3094a5b8026 0x184e30088ee886f 0x218259bc4df1019 0x42455d40d581aa)) (q (w 0x308e6d5886296ab 0x9d2627c521171d 0x15943124c618882 0x3bc078806a997b) (w 0x19c2077c16b02d2 0x29bc56240f18c12 0x55c161416b945a 0x18ec2d64a6f85be)))) (q (q (q (w 0x33ae23f8aba99ab 0x15fa67bcd7b17f9 0x261632a84df130a 0x136c3b34d03882a) (w 0x345e1eb816a89b7 0x1e5e32e87970afd 0x35565a182a31465 0x357e49f870b075d)) (q (w 0x35e601e80c90fb1 0x348c0ee8d1d0439 0xb540a586c90fd2 0x1ec455382390fb2) (w 0x26c04a87eb0fa6 0x2de41df8ad100fa 0x1f544ca86550fca 0xe6c27587cf159a))) (q (q (w 0x2c8424e8ad50936 0x144c26787e51602 0x2ee459046c98c3a 0x1f9436288f9086a) (w 0x2b243e94d8f83aa 0xf041c8809b15aa 0x7543f28335132a 0x363e5908d8f1a6e)) (q (w 0x7546c9c49f0a35 0x146c0ea4d9f9642 0x1fb4364851a9b4f 0x1b263f78d9f03aa) (w 0xb3417a828d1a55 0x1da44de890b0afe 0x1d9e32885df0ece 0x62c0c48b131955))))))) (q (q (q (q (q (q (w 0x294655c22d045e 0x1d9c11982390faa 0x1fbc5c587ed0aca 0x1fac22087b11642) (w 0xfb41f986c507ea 0x363c3f386c9078a 0x2c040ea84cf0fca 0x111c08f8a568d93)) (q (w 0x4400987d28ecf 0x295e3f2800d0fca 0x4c008800d0df5 0x340d24b2191a2) (w 0x3440f4d2b8026 0x363e45080130022 0x367e45181bd10c1 0x8623c8c791003d))) (q (q (w 0x22723bac5f90eea 0xbac42e4dab86da 0x7741154daf807a 0x2b7c5bb4dc98366) (w 0x21740f3886c95bf 0x376608084669baf 0x377e37984d71315 0x378637981930029)) (q (w 0x37960088013001a 0x379e0c981910f61 0x5fc0bc805b00f1 0x37ae332892482f3) (w 0x36d268dc03d1a35 0x32344304db58cb2 0x4400a4c8d90da 0x37c64be87069bdf)))) (q (q (q (w 0xeaa351c8cd0d45 0x1aa24bdc21d12f6 0x6f447147438e86 0x3742fe4df390e2) (w 0x37de1fb85ee9beb 0x86248fc03d123d 0x99c0d54df983ba 0x26da133c53303a2)) (q (w 0x105467e49b792fa 0x18942a08d1a99fb 0x247435487830d9e 0x365c31b4dfb807a) (w 0x37f632c84b30c6a 0x30e1ae80c30085 0x37fe29d85370c61 0xeac18e836d11bd))) (q (q (w 0x6f446f4e01875a 0x87c4a3886d1c07 0x381e2db8d869c0b 0x21da704c23b05ed) (w 0xcba705c03d0192 0x20e2197c6c50142 0x132a706c65f07ae 0x1dbc31240918122)) (q (w 0x384627086ea9c1f 0x5540e9c1d3030d 0x31de1ec8c769c27 0x385627184e10de1) (w 0x38425b0c48716c1 0x71c5cc44e389c6 0x38460d98d1a9733 0x19c230fc61f0a11))))) (q (q (q (q (w 0x2b9270bc2950522 0x55c4b44e1982aa 0x176c310864a82af 0x189432285da8c43) (w 0x386e0a889d48c8b 0x62270ec76f1a01 0xe341f84e1f8126 0xfc63ac8594871b)) (q (w 0x8b2710c4d50a19 0x34a43814e23813a 0x389e5a889689c4b 0x384a714c15315f9) (w 0x27c4b44e1385be 0x38b62bc8b429c57 0x17b2717c4b30c69 0x214c3544e318806))) (q (q (w 0x38ce1fa851a90a7 0x38d628b84e913e1 0x1ac05b4e378a36 0x44c0a8818280d7) (w 0x4040d9828a9c73 0x193c2c784ca9c77 0x38fe67088229c7b 0x2c34720c27302f1)) (q (w 0x2bac4114e4399c6 0x391e52382f89c8b 0xbda724c2e31045 0x36ec6f54e479c8e) (w 0x37ae45681d51172 0x35265898d4902bd 0x2c3c0528e4b8312 0x25a40d9867c9c9b)))) (q (q (q (w 0x40408982d513d2 0x2adc0c587ff028a 0x226c0528ce112ca 0x197c1f28e209c9f) (w 0xf9427289229c43 0x394632f81d5115a 0x6cc729c10113d1 0x393c0528a9d0316)) (q (w 0x247c27d889b12ca 0x33843ff82d5163a 0x338a4b2c65f10f2 0x1ffc6f58e4f8546) (w 0x37ae4568e5107ca 0x2dcc189832f161d 0x5e4080812109d2 0x9cc6ba8b0d0316))) (q (q (w 0x338c07a828d0546 0x208c43188b11c92 0x395658e891e9ca3 0x1ffc16a82510cbe) (w 0x25946f58e511c9a 0x208c11d87bf007a 0x94411e88b70cbe 0x2596722887910c6)) (q (w 0x29444d84fb1ca9 0x27a40328cfa9bd7 0x2c4c0a2810112d2 0x358c6f581890316) (w 0x33ee67087ff05aa 0x6543ff8e511159 0x33ec3df87df031e 0x22dc411865f04a2)))))) (q (q (q (q (q (w 0x218c01e823d0476 0x2596722896510f2 0x2d1267dc9f10a35 0x9ac4f24deb87ce) (w 0xbc0e649e584da 0x394601e891c9c9b 0x145a72ac4d718b9 0x5fa254cc6f0952)) (q (w 0xf44f5417f887e 0x146425589f093d7 0x94448f4e578a2e 0x396e33d89ea9cb3) (w 0xbd272ec6631979 0x259445d4e5f8546 0x398672f882292cb 0x1a731c3c51775))) (q (q (w 0x6ec06b874103ca 0x29e44f581b10562 0x222c70e82511a36 0xc4a06bc03d1042) (w 0x28662f68a190736 0x18c428f85ff1a01 0x22c42bc8ccf1b3a 0x295410b4d0190c6)) (q (w 0x295612087be842f 0xa126cec2411bed 0x176a6fbc295036a 0x99c6264e658b6e) (w 0x2ec450c8518989b 0x6ec0da824e9ccf 0x442127c1df03ca 0x1a3c10c8b730376)))) (q (q (q (w 0xbd43378233051a 0xac416682d305ee 0x1b0c5b18983048e 0x1e5a088c03d0d52) (w 0x37408882af09aa 0x1b3c6fb8821115e 0x22b433081d50d52 0x6c2088c03d04a2)) (q (w 0x19bc14686ab1bf6 0x77c16682cf05ea 0x4445b689eb03ce 0x38742fd8df70eee) (w 0x260c53186cf0f06 0x9445b186a9123a 0x208445788b90ede 0x25944258863007a))) (q (q (w 0x22b433081d510f2 0x392473041119176 0x1a3e26a864c848f 0x17fc4fe8d551909) (w 0x3556459864d145a 0x2a7e01e81e7153d 0x75448f82471639 0x37de12888ad0cc2)) (q (w 0x37dc6fdc2cd1cc1 0x22ec43188790222 0x87c5bf82888223 0x6240c3807d0202) (w 0x392614682869bef 0x12ea734c07d043d 0x1f410b44bb807a 0x51415782ad0312))))) (q (q (q (q (w 0x2a044b44217807a 0x62c02f8151161e 0x1b1409742af830e 0x34fc735c4e909d6) (w 0x1efc11c8ac49cdb 0xf141fc83fb116e 0x133c28b851915b2 0x1b4c3b587951aaa)) (q (w 0x355642588b10db2 0x146428d84eb15b1 0x1b3c0a28df69cdf 0x39c601e86a9123e) (w 0x28347294e73837a 0x399c4ac4e538316 0x8cc11c88b707e6 0x1f404a821f0f7e))) (q (q (w 0x22c47398b0f1ca6 0xa2a733c1bd007a 0x260c4be89eb1866 0x399c739c6bb0d7a) (w 0x218c128803d037a 0x19741288e709ccf 0x130c2fd4e719176 0x5146fb86c714c6)) (q (w 0x62c1198e688987 0x27a4146810105f2 0x39c426184bb8976 0x130e3b78251007a) (w 0x77c14880dd1a49 0x35c70e85fb03ca 0x260c53186cf0562 0x2a7c5b186a9123e)))) (q (q (q (w 0x22ec32e8251007a 0x35e0da81bb0ede 0x8cc4be8e4905f1 0xf415887730dae) (w 0xa440d88a649bef 0x19a4336866f0e7e 0x37dc0f281df029a 0x6240c3807d0202)) (q (w 0x2084457888b028a 0x12e42bf4df784a2 0x1b4c51787950bf6 0x9446fb89eb0dae) (w 0x189c2558a8e8973 0x146445b846d15f2 0x192c26785b70a2e 0x1b4c48587950afe))) (q (q (w 0x22c40f382b10dae 0x17ee32e8251007a 0x94401e8e730985 0x6d425c80d68987) (w 0x399c2fd84c30376 0x1dbc45d865d10c6 0x256445b40d79172 0x1894587846d0aca)) (q (w 0x1b3c3c186a90c4e 0xf40de8d1b134e 0x15c457c88b68973 0x145c28d867109d2) (w 0x79c0d8846d0e82 0xadc70e86270c4a 0x269c4c18a630f06 0x22bc68d82170d8e))))))))) (q (q (q (q (q (q (q (q (w 0x94401e88211162 0x8cc25c82cf05a6 0x2fec16a87ff05ee 0x22ec32e876f059a) (w 0x2dcc6198b6c842f 0xff470e81b103ce 0x22ec32e8251007a 0x251c51589e687fb)) (q (w 0x1b2c0d8891103ce 0xabc080828714ca 0x6d4338874107fa 0x1ffc11984b9042e) (w 0xb4c1678bfb05ee 0x1dbc06b82cd05aa 0x208445788b90cba 0x218c12888bb007a))) (q (q (w 0x94401e8e7281af 0x91c58e8878842f 0xf40de82170976 0x212c06b886304a2) (w 0x91e4b2811110f2 0x1f410f82331c89 0x94401e82171ca6 0x77c6268b72842f)) (q (w 0x19b415881010e7e 0x53c33d8a2f030e 0x1aa43d48145029a 0xf4410888b123e) (w 0x1efa157c1bb04a2 0x1f404a87730472 0x624589815e87fb 0x1240f283fd0973)))) (q (q (q (w 0x6c42fe841b0cda 0x170433881ab0e82 0x193c32688b70c12 0x1b4c51787951a02) (w 0x39ac3ff87930dae 0xabc5878d3f099e 0x22c4457888b116a 0x29b4128803d1042)) (q (w 0x85c0da81bb0c3a 0x44406b82471166 0x212c43188791176 0x355415842af92ca) (w 0x22ec01e82af03ce 0x91c536886304a2 0x212c08880d70c3a 0x145a157c87912ca))) (q (q (w 0x156c2918ccf1926 0xabc32f88b713fa 0x22cc53682170366 0x218c45d88b1048e) (w 0x21e442580d70c3a 0x35c6fd89650222 0x259442588790222 0x44659d8aa081af)) (q (w 0x6ac0d886050bf1 0x8cc17b42178e7e 0xabe2018518848f 0x208a1fec43b1431) (w 0xa9c71744bb99be 0x1a9438e84928987 0x17ee0f382b08927 0x171a304c5210bf9))))) (q (q (q (q (w 0xd941de46a58ec2 0x39bc56c8e348da7 0x2b6428b471d979e 0x39ba3b0c51907f6) (w 0x251a3b9c4e915f2 0x254a4b2c1e71a3a 0x10f42f549a78802 0x279e20a8a72887b)) (q (w 0x31e24fec4d511e1 0xf544544a1980aa 0x2996285850d08ee 0x24b2547cc0111d9) (w 0xc744cc492d8146 0x2cee0518230963b 0x299428584770f95 0x20340798a2094cb))) (q (q (w 0x23c405d8a2081e7 0x3ce53280f309ca 0x1f221b1c3630085 0x28866be87bd07a6) (w 0x2312532cbeb0c69 0x13545f74c018cbe 0x31360088d2a97df 0x26c2680c9a91575)) (q (w 0xc7449549b1837a 0xf4c4924d1d837a 0x355626a87cc9a57 0x35f60de8d8b1a9d) (w 0x28c64f58a3119f9 0x18da6c5c14b0ff9 0xe2c3af4df78af2 0x1c623afc6490c9a)))) (q (q (q (w 0xe0c2654e1d9706 0x134c5b1892313ea 0x55e0ac81569c93 0x56600680131bdd) (w 0x286251cca3911d1 0x1541ba4a198706 0x1afe35f822086eb 0x13226f7ccb30bbd)) (q (w 0x4c20e7c4cb039e 0x105459a4131837a 0x399e18e85489ca7 0x39a645285b7114d) (w 0x1bca738c2790c69 0x39ce008800d0026 0x4400680130ddd 0x94420a85fc9ceb))) (q (q (w 0x1d3a73cc51f1cef 0x1354475474f836a 0x5340a7866c9cf7 0x2e562db8b949cfb) (w 0xfa36ac6d50441 0x37743dd4e7f837a 0x23c467a880c9d03 0x23ba741c88711d2)) (q (w 0x239a742c6670cc2 0x2212743c88503ce 0x36bc3c84b6f96de 0x14e46264daf8192) (w 0x3a2e16a89ea9d13 0x1efa746c539082d 0x235473a4e8f810a 0x1f7424588a89ceb)))))) (q (q (q (q (q (w 0x3a4e24588869d23 0xf543e5848b0f61 0x3a56285850d1d22 0x1eca0acc7c302b1) (w 0x379e6f387cf032a 0x3a5e52b81911ce5 0x3a663f7848b11e1 0x2ea749ce930fb1)) (q (w 0x2ee287850b09aa 0x3a6e74a84d51d31 0x3a763f784791175 0x2ea74fc2411ce9) (w 0xf4c48340bb9d36 0x13fc285850d1d22 0x3a6e23c87e69d23 0x3a863ee81910ff9))) (q (q (w 0x35540ca84d50fdd 0x1fac0c8880a9d47 0x3a9e7508b671d4b 0x3a5c52b81911009) (w 0x5ec22180fc9d2f 0x2cb447740fd82ea 0x22240f388ea82f7 0x2d5c6028b9a9d53)) (q (w 0x2d5e29e83351786 0x296a755c33508d1 0x292252dc011001a 0x3ab62b28a49923a) (w 0x2c9a499c3351265 0x1772757c03508ba 0x15945454def9bde 0x3ac62db87a69517)))) (q (q (q (w 0xbca739c8051ce5 0x11e445b4eb385ba 0x370c45a4eb58fd6 0x27160a989c49b87) (w 0x3ade3ec847910f1 0x30ba0fcca9903f1 0x2244b04a99841e 0x3a9e7538b2e92c3)) (q (w 0x255a75cc05f02bd 0x222444387f90c02 0xf46c4803d0fb2 0x1f2c04288a892af) (w 0x3aee04d818c9b13 0x30a569c39115a5 0x4643b340c3804e 0x99e0cd82668ecf))) (q (q (w 0xad2159c03d0565 0xf415b42b5807a 0xac601e82b0856f 0x2f823c9c03d0f25) (w 0xf44a34be18616 0x353e27e8d4e928f 0x3952623c4fb188d 0xc3c09a4e5589e6)) (q (w 0x31de32f8c76826b 0x388227bc4f716c1 0xf44b24b6189e6 0x2a2e3318a8a92cb) (w 0xd3a358c30b0d61 0x14c42e1434f8866 0x24601e80908b87 0x93a1c6c5310719))))) (q (q (q (q (w 0xbac4d8424f833e 0x1a9629886a49363 0x35325b6c03d16d9 0x199448c4e218c76) (w 0x381601e8e049233 0x38025ebc66717ad 0x19845f74e0189f2 0x214e01e885297df)) (q (w 0x3472389c4f30e25 0xf42d044fd89fa 0xcbe184832e8b43 0x2cba68ec4fb1abd) (w 0x13d40794d5f8cc2 0x10f60ed843c81e7 0x37ba27ac6650c3d 0x63c077461f8cba))) (q (q (w 0x36be32a8dae81df 0x29e26e2c30b1b89 0x199427b4a79807a 0x1a3e330868e89ef) (w 0x17ea6b8c4fb1ae1 0xd6435845fb807a 0x86e32e821a86b3 0x20e2358c4f9177d)) (q (w 0x76c1fe48398cbe 0x13ce2798bee87fb 0x35f227ec2eb09f9 0x13ec0e74bbf85d6) (w 0x2fbe30c8b56839f 0x384a6bec3d50755 0x2f417b4def8c76 0x135c3d94ebd81fa)))) (q (q (q (w 0x1eec0ca87d89d7f 0x51464189469d83 0x3b162db88c29d87 0x162e4fa8a630b15) (w 0x1f1a732c5631cc9 0x3a1e0f38e870472 0x12da763ce291315 0x62a764c51b1762)) (q (w 0x10147644ecb876a 0x368c43c4ecd961a 0x3b3e0a5880e9b47 0x1fe2768c659082d) (w 0x1dac30f4ed389be 0x3b5e02f80a69dab 0x3b665248b2d05d9 0x5fe274817f0a2d))) (q (q (w 0x146a76dc2dd0da1 0x12ac6374edd968a 0x3b5c0c34edf8a2e 0x2ea47644ed78316) (w 0xf5c6a74ba98a36 0x2ea65868ba89dc3 0x201a771c1a30e05 0x3b640bd4ee58296)) (q (w 0x21e423b887a82f7 0x22cc23f87e690f3 0x3b9e30087ee9db3 0x3ba631d81f31a99) (w 0x371e28d8dc70285 0x1baa106c23d0419 0x11dc45d43e387c6 0xba42ec4eeb9192))))))) (q (q (q (q (q (q (w 0x26f43b582cd145a 0x8cc3c2878b05ee 0x15942db894b0c52 0x18a647988c485d3) (w 0xc962a280230649 0x1f121a7c34f0841 0x1a8a4a5c8e10472 0x39d44c986250aca)) (q (w 0x3bbe1f28d549ddb 0x3bc630584e70c91 0x1a4a1eec3dd07c5 0x77415843e389be) (w 0x2e5c1154693859a 0x1b4423b8a00972f 0x11dc4624ef39046 0x221a77ac8ed116e))) (q (q (w 0x6946a6487990f2 0x3be61e98d4e9def 0xefa357c0990d5d 0xdec04e8d23143e) (w 0x9946144efb83ea 0x3bfe04687329dfb 0x1bca780c4d70e25 0x3c0e0ae815b02aa)) (q (w 0x3c160ae815b0ddd 0x3762046c08d0df1 0x57437b4dd988da 0x38a437b4f0782b6) (w 0x67c0d085fc9e13 0x3c36045823e9e17 0x2b42304c4150c11 0xee4183830f0726)))) (q (q (q (w 0x12f41dc4f0f976a 0x3c4e1d9837c9e23 0x2baa78ac5210ee1 0x13ec4514f178bca) (w 0x2c1e0058b069e33 0x2ac278dc4fb114d 0x14d47464f1d89f6 0x3c7e0528d109d1b)) (q (w 0x2af2790c0630781 0x2e1a20ecac3083a 0x2d3431183150812 0x23f43d2890b171e) (w 0x148432887950f36 0x37fa3cdcc5f0aca 0x18043cd48fd893e 0x25fc2db890c8f37))) (q (q (w 0x159432888d111ba 0x2b441cd8c08921b 0x752195cf0f0656 0x14e42f44abd8a32) (w 0x25cc6a54ac38a6e 0xb2c1648245059a 0x13ec43b49738ca2 0x2e1e27d88aa969b)) (q (w 0x2a3237cc09b0df1 0xcd45648c730352 0x302627d87bc9593 0x2bd26a5c1f90b5d) (w 0x1ff2791c0ed00be 0x24ec5624f2589f6 0xa3453c493b8caa 0x243446a4f278202))))) (q (q (q (q (w 0x774686490d919a 0x1b0c3b5821d0bba 0x1954328877d0ef2 0xe4c66085ec8ef3) (w 0x26545468933122e 0x34361bb8ad48efb 0x265456885c915a9 0x2ace559849d1a1a)) (q (w 0x1df6291877d17dd 0x127c24e88d90625 0x3bb45288c5e9e53 0x235446e88d911a2) (w 0x15945ca4f2b835e 0x23644bf88cd11a2 0x245a46ec8d511ba 0xcac796c9950722))) (q (q (w 0x294e3288a528657 0x28f2630cc610ced 0x47c6104a3d8002 0xcec56380389843) (w 0x3b5a01cc11f160e 0xe468c8f2f88ba 0x2b44625823d008e 0xb3417b8ad50736)) (q (w 0x189c3c289bd0c9a 0x1284364829708da 0x2ba478e8b87099e 0x2af43288aff15e2) (w 0x13ec7344f3183aa 0x26f43248f311cd3 0x189c55387850842 0x194478e85230c7a)))) (q (q (q (w 0xa5c267849708da 0x2e1c25086c915e2 0x196c55e8aff03aa 0x3cce08f81869e63) (w 0x26f432682d51699 0x18ec78e86270f0a 0x11b4328865b1e62 0x1b245788297099e)) (q (w 0x13ac7928b870942 0x2bfc0ea8ae915aa 0x13ec4524f31957a 0x3c6478d82e909f7) (w 0x149c30c8c450b56 0x2e1c1cd8f310cb2 0x2bc424d829715aa 0x2af43648aff15d2))) (q (q (w 0x754328846d0942 0x2af608c831685d3 0x146a798cddb030d 0x1f72174c1d505d2) (w 0xba45874f3588fe 0xeec04a804485d3 0x1e6c37d43bb83aa 0x2a9c37689890dde)) (q (w 0x116c04d865b0c7a 0x126c50583bf16f2 0x14643be84cf0656 0xba40ea851b1762) (w 0x2de404d86f68efb 0x2aac4438aa7077e 0x2b3440685b710b2 0xcac24d8cb911da)))))) (q (q (q (q (q (w 0x23c4474851b0a32 0xcae17481d50efa 0x1b2414b8ac31e55 0x146c28c84a1099e) (w 0xc3c46c8869122e 0xba40ea86510656 0x1df62b481e08657 0x11923cdcad3077d)) (q (w 0x245e19b8859823e 0x312428c839b1a95 0x2b341dc89a508b6 0xba46868ad5132a) (w 0x11745ac445b83aa 0x62a555c0950782 0x30bc0528cd308ba 0x6bc56182a91556))) (q (q (w 0x7546d384a108b6 0x1072195c2e90656 0x25a220ec1d5023a 0x126c1df8b790136) (w 0x754764851913ae 0x35c4d08da705d2 0xb9a174c32b09f2 0xccc42c432b8346)) (q (w 0x1274184842115ea 0x146a199c1d5161e 0xba4587845b893a 0x116c0ea485983aa) (w 0x2bcc0e9445b85d2 0x1be431d8ae702b6 0x35c58a832f1752 0xc1c0ea895308b6)))) (q (q (q (w 0x13e4174830b0612 0x6a477b42e990b2 0x21662368c7088b7 0x29da4a9c33718d9) (w 0x18546244aab99d2 0x268406b8b9f15e7 0x32125cfc1d509f2 0x148c5ee8c2f0c5e)) (q (w 0xe741dd8acd1712 0x12cc257849b15b2 0x127c28c89a1161e 0x185417481d50a36) (w 0x2c3c4d0849b1712 0x146c28c84af093e 0x2c3a1ddc2e903aa 0x12bc24f8bb1173e))) (q (q (w 0xeec0ea82e90a36 0x274c0ae863c85d3 0x47457a8b8512b6 0x2b7c18984351596) (w 0x2ba40ea8513161e 0xbe21ddc2e9072a 0x8cc5cfcaeb0552 0x32142f38aea97bb)) (q (w 0x2bd45c285230022 0xc4c21a8acb023a 0x7542898b0f15be 0xeec174839515d2) (w 0x5742948b4c98db 0x101478d8afd028a 0x2e1c26784fb18da 0x47457a8cb91e4a))))) (q (q (q (q (w 0x2b7c18984351596 0x2ba40ea8513161e 0xeec3d782e9072a 0xba458783bb98fe) (w 0x257c061896a8a53 0x1192636c2e903aa 0x47c638c18b0062 0x624030897299d3)) (q (w 0x2a9c6748af502ba 0x3c9421a8a43169a 0x32e41898b871e3a 0x144c2678aff15d2) (w 0x2bc4174839503aa 0x3c6427d85210cb2 0x25ce58785290c32 0x7542898f3108c9))) (q (q (w 0x33244e94d4b85d2 0x16345804cc98132 0xccc66481190f5e 0x30246a58101023a) (w 0xffc20083511e36 0x14a430c8f1912e6 0x2bfc27d8b0f15e2 0xeea199c2e903aa)) (q (w 0x2c3c17483330c2e 0x2c3c63d81d48667 0x145c0ea43bb95d2 0x192c5f38ac48a53) (w 0x1e143c589bd0ed6 0xa5c294846d0c4e 0x2bfc17483c50ca2 0x61c5838f228b1b)))) (q (q (q (w 0x128408c8bc712be 0x3c742c68b010f0b 0x2c3c0ea8b871cd2 0xccc1dd8f1b15e2) (w 0x128428b43bb89f6 0x3c6c2368a268b1b 0x75414b8c7b0a2e 0x2ba458782e9078a)) (q (w 0x25ce5c38af115fe 0x2bd22c6c58d03a9 0x289e587811d023e 0x3c642c689731601) (w 0x13ec58783bb0c32 0x127c28b43bb8666 0x2c3c0ea83bb09f7 0x6b415443338666))) (q (q (w 0x18f415f815d05ea 0x118c1da865b0312 0x2374362841d086a 0xf14091852317de) (w 0x254c26783f307ce 0xccc17481d50a26 0x4647658c9e8777 0xba40ea83bb0d92)) (q (w 0x243479443bb8666 0xf14236849715aa 0xfcc2918bef07ce 0x145c486c2e903aa) (w 0xeee1dd81d50666 0xbdc58f82bd1399 0xfcc59182330472 0x35c17483f50f7e)))))))) (q (q (q (q (q (q (q (w 0x242215ec1d509f2 0x137c28b87ff087e 0xaf44b9c56d099e 0x2c8c362865b130e) (w 0x22e44d080d7116a 0xfcc27c83c50776 0xaf617481d50666 0x2b541ddccb90a2d)) (q (w 0xba40ea83ed07ce 0x62404d86ee9993 0x290c4428f05154e 0x10d44778613122e) (w 0x1484294880b099e 0x23843628ad51992 0x235443788ed11ce 0x75417483f307ce))) (q (q (w 0x237c5ee856c9487 0x110c6368a4311ca 0xf1426788dd0d8a 0xba40ea861907e6) (w 0x622664c90d0a52 0x1bd26a5c0a51a26 0x69237ac2e9078a 0x6245898ccb02ba)) (q (w 0x2e526a5c0a51a96 0xba41e287cd1b5a 0x1bd42b68872972b 0xf142908b950472) (w 0x243a2b6c56505d2 0x23ac14b82390c02 0x15942b6886d0f8e 0x1b2452183f51992)))) (q (q (q (w 0x352c63e844318da 0x1b143288435122e 0x243429484cf11ba 0xaf430c83f3078a) (w 0x15b617481d50666 0xb3451c8f0703a5 0x23c411c816b1276 0x15b46f988e90f96)) (q (w 0x10d448b8d4b18fa 0x14a426788dd0d8a 0xfcc1e28651121a 0x75432c82e907ea) (w 0xccc15e86191486 0xbdc3a98b1e857b 0x35c4d082330472 0xfd43df83f31646))) (q (q (w 0x15b627c82e903aa 0x35c45c83c512e6 0x1b141f98b23116a 0x13e40ea83331342) (w 0xaf615e898705d2 0x10d42208bb91715 0x1bd630b849f1bfe 0x185c6ff86c50a2e)) (q (w 0xccc17483f307da 0x23760ea82bd093e 0x752486c1f11995 0x4840c5490f9cda) (w 0x37ec0b5493b9626 0x22d41e284df0ada 0xba40ea83f31646 0xaf44d0890f0ffe))))) (q (q (q (q (w 0x22ec46e84f90666 0x118a0b5c4f911ba 0x235418942bd86a2 0x29e461989ea8667) (w 0x15fc3d086cf0cf6 0x2e1c2678f2505aa 0x149c592456d95fe 0xffc50f8c7f0cb2)) (q (w 0x2d3414b856d1972 0x2c3c5748aff15e2 0xba41ca81d502d6 0x514159456d8d92) (w 0x22436381891306 0x4045138405050e 0xb545d38acb173a 0xc4c5028f25086a))) (q (q (w 0x31fc1288d971972 0x2bfc5a686171926 0x19545c38b0f15d2 0xba41ca81d50a26) (w 0x51433942878ada 0x40428f81871696 0x19ec3d28a790bf2 0x189c3c787830d9e)) (q (w 0x944294846d092e 0x194457882971e3a 0xa1c0b582e903aa 0x2bfc5748b0f1602) (w 0x75458784fb169a 0x2a140c44287850e 0x33a457a8a8909f7 0x159478d8af9086a)))) (q (q (q (w 0x3c6459285b514a6 0x2a9c32d86190a4e 0x7542678513072a 0x2c3c0b5863b05d2) (w 0x15b657f829715d2 0x8e410e8a271a69 0x1ebc0ee81f70d86 0x16c43c78f1b1812)) (q (w 0x2be44f8839713c2 0x125c56a89310c4e 0x75432a865108da 0x2c3c0b5863b05d2) (w 0x15b42948f1d15d2 0x2bfc57882971e3a 0x14a61438b871602 0x18ec2948add161d))) (q (q (w 0x348a143c16b050e 0x6240af8065143e 0x2ee423183b50762 0x1b1465c841d086a) (w 0xfb41f983e702d6 0xa1c27c80d70cb2 0xec617481d50a26 0x62c6a380e51345)) (q (w 0x1edc60183b50312 0x144c4a983b10622 0xba40ea83ed07ce 0xa1c27c80d70cb2) (w 0x1e2c3b58c2a8763 0x15945f782a91dda 0x21a45e187e5052e 0x3ca419981af0a6a)))))) (q (q (q (q (q (w 0xec428b849715aa 0xf9c1e286510cb2 0x75414383ed07e6 0xcce27c80d705d2) (w 0x47c1d8c0a10319 0x62c08e845a883b 0x1e0448b83b306f6 0x5ac28b86c5086a)) (q (w 0x2b5417481d507e6 0x14a60ea82e907ce 0xdec08e811f1345 0x14e46a685ab13be) (w 0x196c29385290622 0xfcc1f3816b0666 0xba40ea828707da 0x34fa199c4f901ae))) (q (q (w 0x185c6ff86c50dea 0x13e406b8333093e 0x75414383ed07e6 0x47c540433385d2) (w 0x18ec553845b0a53 0x5ac17481d507e6 0x15b61438333138e 0x244c12487650c3d)) (q (w 0x8e43bc821d0bf2 0x31d40b281dd0a3e 0x1f41d980a50596 0x56c0c381891a1e) (w 0xf1432a865112d2 0x271c31d83ed07ce 0x2084591898710c6 0x10941fa87bf1116)))) (q (q (q (w 0xfcc19988b10d8a 0xba40b5828703aa 0x195627c856d0ede 0xb1430f82cd09b5) (w 0x169c68282450492 0x18ec17483c50a3e 0x36dc2ae44db82d6 0x137c0b2823909b6)) (q (w 0x40401987ff0d12 0xce45408cd10786 0x186c45c86550142 0x1f7c1f683e70ca2) (w 0x2084591898710c6 0x31241fa87bf1116 0x15b445886c5084a 0x7541f9833309f2))) (q (q (w 0x596174816b050e 0xaec26dcda905e9 0x56c5738a1f0b5a 0x2a6c63a83b30312) (w 0x15b44588c4902ca 0x18ec1f384f9138e 0xba40ea83f30666 0x31b20b2c16b050e)) (q (w 0xba457c8c7b0886 0x1e14587428783aa 0xdf43c0433383aa 0x1964293858d1616) (w 0x62c0c3805f0666 0x4640ea84a102d6 0x5945878ae9050e 0x11946ed858c850f))))) (q (q (q (q (w 0x4644af8187076a 0x7540b282e90942 0x271c22d4333850e 0xccc06b863b13ae) (w 0xfcc0b58165156e 0x13e417481d5050e 0x5ae1808bcc82cb 0x23ba0eac1651239)) (q (w 0x22aa143c6630cba 0x23b2174c8eb1ae2 0x28b2199c65d0cbe 0xb5404843b397ce) (w 0xdb4048c1650296 0xece1d98ac489f3 0x32e22b6c11f1a1d 0x6f435f458d92f2))) (q (q (w 0x312c3dc465182ca 0x19ce1ca8cee8cab 0x1bea35fce4f1401 0x37fc33b46c79c52) (w 0x1b2614388f08cef 0x523bccec51189 0x393c3514785810a 0x1e3e6708a328f17)) (q (w 0x2cfa3d0c26b05e9 0x100428d47af86da 0x14d429b8c848803 0xcce19986c891bb) (w 0x1b263e281bd0f71 0x2572039c07303f5 0x1984455490f82aa 0x71c2b04913913a)))) (q (q (q (w 0x1de446449178676 0x10d421d8b848ef3 0x254e1198df8923b 0x25ce47081bd10dd) (w 0x261e7428c011191 0x2cc24d0c4410ced 0x359426349df82ca 0x360a4f0c16506da)) (q (w 0x22a2502cb85123a 0x29843c94a279562 0x25b46024a4387c6 0x59441a4a539972) (w 0x113e0b2844e906b 0x142a287c1650a1d 0x594265450b82ca 0x13260b284c88997))) (q (q (w 0x1432263c165098d 0x594284450d82ca 0x114e0b284528a13 0x114222ac16508a9) (w 0x594266445182ca 0xeae0b283aa899b 0xea21d6c1650759 0x5941d743a982ca)) (q (w 0x29860b28b2e875f 0x2cb2277c16509dd 0x5945b94a8582ca 0x2b9e0b28b749597) (w 0x1aa2490c1651241 0x5943d446a982ca 0x2ba60b28b628f53 0x195a49fc165127d))))))) (q (q (q (q (w 0x59441e465782ca 0x660b28018907b 0x1682578c16516d9 0x5945f845a182ca) (w 0xe260b2838895eb 0x7a57fc1651ca1 0x594193401f82ca 0x2c060b28c36864f)) (q (w 0x183a492c1651249 0x59462e460f82ca 0x24de0b28936961f 0x2ca2495c1651255) (w 0x59448c4b1f82ca 0x248e0b289229233 0x3232591c1651719 0x5944bd4b2982ca))) (q (q (w 0x1e9e0b287a692f7 0x1e5a3c8c1650f21 0x5945eb479782ca 0x247e0b2891e965b) (w 0x38f2597c1651c19 0x59454f4b3182ca 0x20e60b28838953f 0x357a27ac16509e9)) (q (w 0x5943a14b4d82ca 0x26c60b289b08e87 0x39225b1c165177d 0x5944294b6d82ca) (w 0x2dce0b28e9490a7 0x39625bac1651d21 0x5940bd4b8782ca 0x2e2e0b28eac82f7)))) (q (q (w 0x35f25c6c1651d61 0x59405d4b9582ca 0x29260b28a488177 0x3a9a5b2c16516c9) (w 0x5942c54bbf82ca 0x5960b28d2a8b17 0x2fe25e1c729127d 0xfcc2f68b890726)) (w 0x184615186108727 0x11425e6c71708a5 0x2425aec65316ba 0x9189be))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,15089733908562725388294),(6,15302295687),(8,15302295691),(9,15302295699),(10,657604719695413264),(12,8296332496021207130562548075782162),(15,11677450286),(18,130868802688602808906743815),(28,9076838533990615941255),(30,516155),(31,1612347497450889254),(32,7969898747490334834833),(34,7674741834561635860620),(37,102265051635847),(43,129660024460957366941220875),(46,792727552393306248),(53,203543699298603833271004418297796624095009789440016390),(54,153825742750172195952898288667683769876514),(57,8633859946850014077069),(61,6493956555211755569288),(70,1058460275534078091),(72,562990639311306781),(85,1026944424058937486),(92,673463562802440916150167601159),(93,871584748658467005222938746912),(97,14026924169),(100,1531967),(103,29319698144459534712938522),(106,927838841762095158),(107,14362820694),(117,1126003273486385299),(119,3166841946425577600608726120151796729356886022),(120,123617277268590395438465058),(121,7140022261010309280738903891566624),(122,99516339609744),(123,203543699298603833271004403441911579062160335296380934),(124,113808983597131),(125,15637995687),(126,56826155056903920744022156),(136,9076883581533171556518),(151,1121521666642018508),(152,108202698242195238399959087),(153,1589827299216908367),(154,8892389116998885998797),(171,7896048723000072126550),(172,12080775184),(178,38689795628726339617931296),(179,137454725931214),(181,32040297801453765893636102),(183,121508115734677),(185,121508719665298),(188,8117486230120816607376),(189,614090803520804295285504720952),(191,1013427026764472460),(204,80273610948643),(209,91819019944070),(210,94018043199622),(211,98416089710726),(212,124804368777350),(213,14905419600110310195234),(214,99515601338502),(216,194620672491619),(220,13208413748962376736809),(225,4722830402015615115326),(226,240188176162233725026115518486),(228,11678310534),(229,38219666114402621207731180877032571015),(230,15436406918),(231,856684733725530249477381898246),(233,137451571470490),(234,27717009470),(237,16175112368),(240,2170465435547780508135207559380998),(245,13355924648406880313355),(246,10994520702001000833034),(247,2150183021712667094620374800023562),(252,12483674283),(253,128654538793098),(254,128655344099466),(262,1974447),(265,9150666050929376960608),(267,67133518578305132504567109716080394274),(269,4612231002366650400824),(283,13577348635934796931113),(287,1085463728873414798),(291,1540145),(295,247607957310063223079140941863),(300,12483723443),(301,12081062034),(305,112443752373287389384835154),(307,1819518574713471015),(314,616568497357498785247711101128),(323,16107184249),(333,1035941172315086919),(334,247605237042488134778759692312),(335,792729752087707787),(343,132506252443793),(344,1414163272303001642),(345,1414163272303001626),(346,1414163272302936090),(347,1414162721943142426),(350,9076770979996205981897),(360,16846184619),(371,9150693078025170075814),(372,12766200854577834328090),(374,1117019159747502185),(376,11745337483),(385,1612398074985767010),(386,14794739153262386675778),(395,11745280145),(402,487301631484064890391735115939970007236679),(403,846849518089030855946956030024),(404,2069053393575331976329668780900358),(405,614092617278932527193330368646),(406,9076838535089926774950),(407,1026944423991779463),(408,8523422700980582056135),(409,16644964481),(422,13208332681419164295238),(423,8855450581309045489808),(426,74357535124984718876623054),(427,1121528813870252208),(428,136905708150985),(433,128102769434758),(437,9224457533572756660429),(442,12175328513094859710491),(452,1504253408134668358),(454,307042076882487431396084695084),(457,596757829582516449792287637680),(468,1504246261309063238),(469,1504246261309063182),(470,1504246261309030414),(471,1504245711217672206),(472,113809789468807),(473,114861530230040104836759632),(477,1026944424595751069),(494,122407908650548009959440401),(497,1711436585998180381),(501,1026937277300465809),(503,1121528814205788361),(504,1914089222441812010),(510,1085489020795486384),(512,123709555286161),(515,9076838541688271716558),(519,14020088508102268649501),(523,9224435015574619635886),(526,118211392782471),(539,16443400372),(542,9187586566722411757744),(546,73752592532275843088703636),(551,1540279456911474758),(552,1540279456911474710),(553,1540279456911376406),(554,1540278906820018198),(555,14429921343),(557,9224453029967760015494),(585,2434136767347830231678982132613144),(589,1026942225639629000),(593,136903627759817),(596,1121528813669064924),(598,1121521666105114777),(602,16711549081),(604,102265051529354),(605,117660361891926),(606,1085492868750647503),(609,1121531563521876121),(611,190221686292554),(612,190221686292506),(613,190221686226970),(614,190221015138330),(621,136904500019335),(625,122408351372412926619615298),(630,15034196124),(631,12987016787981636993041),(633,563013731605790780),(634,7708187196958688130282974519984208),(635,12987052816778052313120),(636,37782879880563535940763677),(637,1126029114626752651),(638,38689574294818503111663663),(644,12987084341976316444752),(645,12987084341976316444704),(646,12987084341976316379168),(647,12987084341976047943712),(648,299616551934913576221182001177),(657,1917155),(658,15705358563),(659,16577749207),(660,14430101639),(679,499769),(682,15235342503),(694,118209513709706),(698,13282160193960348811304),(699,13282196222757367775272),(702,1228827),(703,1711436585998450748),(704,136355549880550),(705,131957033582792),(706,136355080093896),(707,16510697658),(709,126035239624321693385457746),(710,8892357587952935305373),(715,1914089222441615402),(720,114860719424489438734409757),(722,9187586561771723751605),(737,277331515939597768003812868140),(738,3514641),(739,13429788193594314162220),(741,15906717917),(742,16108069068),(765,11585037196439035723823),(772,1666390692912095282),(775,4722780854721253335069),(776,1121531561642729653),(777,131949516464240),(783,61147023406922231373257586619848196130),(784,63145794043468081231188187460934246448),(788,8855446057364291846193),(790,15101296729),(802,62481180045575623294736281731837919280),(808,38689426536200734379425806),(810,132503768055824),(811,28455206974),(820,14351864145614343323654),(821,8486466158039661658246),(822,14942159955973048975366),(823,14315123789751604543522),(824,15089887040847405711394),(825,74962293182703810289180872),(826,14832787602),(827,75264709168105197135397064),(828,2810167),(829,3547451),(830,129204361674891),(831,8265069165717538734161),(832,127008090284167),(833,3350797),(834,12550865077),(835,3481873),(836,1058448728514674830),(837,3547409),(838,936862533691826311),(839,1711436585662947388),(841,1414234198319259698),(842,9150639029324163661929),(843,3514649),(844,3547417),(845,125356406595726),(846,3514653),(847,3547421),(848,3350817),(849,15436513382),(850,307042983687456028022492430370),(851,16443179189),(852,28992077886),(853,3187043),(854,229255959691314),(855,12550791307),(856,441401147832811542),(858,163425616307353245215308726278),(859,14020520861914041778236),(860,55617118538808251510825103),(863,136904231329888),(865,3547439),(866,1026944424327389391),(867,8633783371911648034922),(868,1035907082286850064),(871,3547447),(872,16644472952),(873,936862535235256395),(874,11621728015455256625166),(878,14429569159),(879,3350845),(880,3187015),(881,80273610948709),(882,14647165200672710262850),(883,2028448957264014187361744988487686),(884,3318087),(885,14942313105852063088706),(886,1035908187906162790),(887,1080944184179867760),(888,15052993570294320398402),(889,702641815480746012),(890,616566683415326501548989210824),(891,1116972981198831736),(892,129206576603275),(893,1053922586415644778),(894,563003285641347104),(895,3187019),(896,262466865186225991416331452422),(897,74357461319992925412966534),(900,3481935),(901,3514703),(903,3383639),(905,38689205310397983312052246),(907,3514711),(910,1121521666641600657),(912,3383643),(913,27808503850348464511860761),(916,3514715),(918,123708951339206),(920,9224430507025982152843),(921,8671005660219421343883),(922,1121531562716233909),(923,15100256345),(924,122408203798455938494070850),(925,12618581870388051640342),(926,114363102478407),(929,4722645732437975711782),(930,3449191),(931,1085496168627699915),(932,12322934001327489499150),(934,247614305056168015007240699910),(935,152463948567078497995445275019153089290274),(937,1026924631440097455),(938,3416427),(939,8634044614224938877063),(940,3481963),(943,4237315833064222388369022851401518292576829506),(944,1121521666642116753),(945,12322906983028797079631),(947,118207634554904),(949,3481969),(950,2842959),(951,117655865303126),(952,1630361895557521450),(953,9187564041576979865757),(954,287231710084410253704163573798),(955,13872496542762679066649),(956,1080992568462647392),(958,153825410402615862992344288626162146623494),(960,9224453029973129404618),(962,44131105699797614385815567),(963,9224435015574888235212),(964,1040449725315760270),(965,136904633983078),(967,15234998425),(968,12483674158),(969,1414199006430904349),(971,563016480049315900),(972,15302295731),(973,8634071636376821129358),(975,1108014166764740782),(976,12617949363),(977,11678310543),(978,3383667),(979,4722929496601989447742),(980,28186771518),(981,27808503850348464511885337),(982,93694961032856553415557145),(983,13356005721448725102671),(986,2454431560583041301546289728946210),(987,123709555376284),(1001,684627416971264024),(1017,963853893275631759),(1018,1108012517295833294),(1032,9187564043225576104141),(1033,1058460275534569670),(1035,842253403660337206),(1037,12483723322),(1039,927821796849270862),(1041,14362771542),(1043,14020592919508079771708),(1045,128654538793115),(1046,125903880405126),(1048,75566497644411818020651146),(1050,316949224343182217754622492704),(1052,4612194984014522073136),(1054,38690090862199362336251929),(1056,1474684),(1060,1130521717258764434),(1062,9076640353613826449550),(1063,8671005660219488985293),(1064,12013748371),(1065,576493741612023834),(1066,72846340947973834312122568),(1068,123709017530457),(1084,9150593984536695742522),(1134,135255434240174),(1145,8264925050529462878257),(1146,100949475365906288218857546),(1147,196819561537571),(1148,125359158403281),(1149,1053956125748215946),(1150,1121531562515243223),(1151,153521189446297461233054695446),(1152,2941231),(1153,75566534713553545852207242),(1154,9150621011629736509529),(1155,9150666047626010296409),(1156,120958829699220),(1157,3449209),(1158,8486344543253510054022),(1159,118210050629785),(1160,3481903),(1161,123159127793742),(1162,13577312604388730871887),(1163,9076838540038265757831),(1164,36574286124865180886564896),(1165,1540287703315832911),(1166,74357424403987330082914504),(1167,576493741612089370),(1168,4722911482202137542712),(1169,4722803382616404246560),(1170,4722803380417380991008),(1171,8855473062466563088465),(1172,3481959),(1173,4722848424659320815654),(1174,1040445325188653191),(1175,9076770979996071747719),(1176,1026940026280878283),(1177,69823878775441777262977166),(1178,1058448728581857422),(1179,4612194984016132833342),(1180,91277699689437103546294314),(1181,117657945882758),(1182,1080949679992873053),(1183,28723642430),(1184,10268819591),(1185,203417436569687),(1186,11208343687),(1187,11142315338119512449038),(1188,1108003719860527254),(1189,8855473062466562695215),(1190,1008923974476701785),(1191,10335928343),(1192,1121520012542247048),(1193,11142630651667019063334),(1194,16174743727),(1195,74960263707547540048568376),(1196,132506252411087),(1197,16779108567),(1198,14429667481),(1199,14429659278),(1200,13624287371),(1201,84672663699510),(1202,32340979549718945017839630),(1203,13892968602),(1204,963850593868234838),(1205,1013428123927216264),(1206,8412728729038313152669),(1207,1130531065322496166),(1208,126455649788074),(1209,1080990361922691111),(1210,3514721),(1211,125909182128248),(1212,132506252411081),(1213,198094285300995605387404460046),(1214,3449143),(1215,16644874357),(1216,2842939),(1217,3416379),(1218,37783396344352807508484122),(1219,16107962497),(1220,80273610948732),(1221,1008886590141939808),(1222,837749804301860922),(1223,837755852756664378),(1224,102266930888860),(1225,16644472949),(1226,1040449725382910154),(1227,8264798949191549976654),(1228,13208332681418425950255),(1229,113813011087535),(1230,56524071171448703609356424),(1231,1085491219147604166),(1232,616568497357498781399420412104),(1233,7822338331537795268742),(1234,1884387),(1235,123708548259985),(1236,3449175),(1237,3088727),(1238,80273610948662),(1239,55919313100224310939861132),(1240,4722830383871055749134),(1241,12654745684133082873870),(1242,2810191),(1243,15532437765679623749654),(1244,1117015867252219958),(1245,2892119),(1246,3416445),(1247,9187586568370538348697),(1248,117660429279318),(1249,117660428451898),(1250,13892821131),(1251,13893066891),(1252,12416393279),(1253,12416393270),(1254,113811266068650),(1255,6936818043812565958802),(1256,14315123807345938333762),(1257,11745312907),(1258,10336018579),(1259,12550611091),(1260,1108004270018576467),(1261,1058448728581857446),(1262,102816082477195),(1263,576511335341735962),(1264,3948017608024908226574),(1265,113811198787734),(1266,132503299317935),(1267,1666400589724704818),(1268,18136064257745605194104854),(1269,1414163272303042586),(1270,4722848418612812308542),(1271,3383631),(1272,1026944424327389329),(1273,15101141148),(1274,3416411),(1275,2842967),(1276,102814606057614),(1277,1013424823445880910),(1278,136347495702621),(1279,16644833409),(1280,15033860192),(1281,2941271),(1282,74357424403987879972946120),(1283,123708951339183),(1284,131951596937240),(1285,68917073707744516361486534),(1286,1163291),(1287,995414277253963912),(1288,13208413754460270542886),(1289,8670987641421523443850),(1290,1053965465020031072),(1291,136905708314808),(1292,262473514573408822846990909467),(1293,13893157003),(1294,15033663581),(1295,16108069073),(1296,1080977169931051089),(1297,96768768532615),(1298,16617114724944771758837143642447208454),(1299,136353267228750),(1300,1040445877024571527),(1301,221199),(1302,14020088508102268911676),(1303,3449203),(1304,4280036471257505914906),(1305,1859764),(1306,8634008580482332213386),(1307,1053956125546889354),(1308,9150639005139001606187),(1309,6936818043812565958807),(1310,3122240455364105195389350213347628507411390471),(1311,1026944424528707788),(1312,41377211416037468693662091008738115606),(1313,563016477834625053),(1314,10537320595),(1315,103916332589212),(1316,4722911475605067776056),(1317,900817241850847366),(1318,132506856521904),(1319,1126002723596443802),(1320,3121529),(1321,8523422706478744264861),(1322,1085485169819435024),(1323,12080840728),(1324,3122240455364105195389349438561857214248787978),(1325,15302295719),(1326,13872528070708245995576),(1327,1507377),(1328,4722803382616941117472),(1329,3416435),(1330,9187586555726221779128),(1331,91277847263391892178780174),(1332,6789090952341408055430),(1333,10335936647),(1334,135797739929686),(1335,842270998262947987),(1336,936862532081139847),(1337,1666400589724663858),(1338,1035924132972388494),(1339,8633913992245169733770),(1340,1396148323836420118),(1341,123709555384477),(1342,1507389),(1343,9113700496934939041888),(1344,13892763783),(1345,13245041498890371907606),(1346,563016479780880440),(1347,1126029114626760843),(1348,1112518315744649355),(1349,111225640025575111036100625),(1350,1040455773166624934),(1351,9150521906047507890285),(1352,75264635254997320633229446),(1353,136905774252086),(1354,1666385743700254775),(1355,11476877451),(1356,131953744543791),(1357,16712130787),(1358,8633913992245169840270),(1359,4722848401019082522671),(1360,1085497268072218825),(1361,1044962122311188519),(1362,8523413693780991524998),(1363,14429937811),(1364,69518621698681120282239015),(1365,74659803333748439781589130),(1366,1121528813870399662),(1367,91579931144341311065571375),(1368,113257818792014),(1369,5030634339837354449519372133859535),(1370,113809252540462),(1371,13892788359),(1372,9187505493132019638479),(1373,188022394642454),(1374,118209245290641),(1375,14832705692),(1376,74357424376962983069401222),(1377,16175112400),(1378,13577366650333239574576),(1379,1108003719927357575),(1380,74357461274957478961954950),(1381,4722645736836559159318),(1382,114363102478511),(1383,123709555384531),(1384,74962293209726508034818248),(1385,128657693171867),(1386,1026944424662982860),(1387,2089335797133173826439968242941962),(1388,1121521666642092236),(1389,8412710712440176369806),(1390,16779256023),(1391,609135416254558905423653044359),(1392,1108004270018576531),(1393,113643749955257344492765209),(1394,13892796561),(1395,38690090731581227435180057),(1396,27918336062),(1397,1482928),(1398,62871522002217068389302406),(1399,7674746338161263214731),(1400,576493191252230170),(1401,136904970133691),(1402,12322888955985366491143),(1403,136352059785368),(1404,1085492869623087313),(1405,1121531562716496084),(1406,10335953035),(1407,27717009467),(1408,37783211944479808718872593),(1409,14564352146),(1410,1108003719121911954),(1411,1108003715900629127),(1412,16510541959),(1413,15101264077),(1414,1117016417008984216),(1415,1558296054108479517),(1416,10403078286),(1417,1204366),(1418,15101296841),(1419,119311374639250),(1420,12618009843415447429145),(1421,136355549880545),(1422,108202661326189092844003375),(1423,576524530555174974),(1424,15704948842),(1425,4464634545523806371902),(1426,9224435015574619799756),(1427,977398780709625990),(1428,12323478996805851987982),(1429,123709823754385),(1430,34155991763778151360233489),(1431,37783101309046415067316241),(1432,7708172342585058639872488351555610),(1433,13892722715),(1434,563003285238792254),(1435,1116978477884440669),(1436,247613398214211335395356065798),(1437,932341341542989959),(1438,9187586557925178097814),(1439,13356005721448725102666),(1440,247614305056154502556540813318),(1441,1121530463204991160),(1442,1026944424662892697),(1443,132502963167313),(1444,8892384613399460028624),(1445,71032804635589902595661994),(1446,4612122918174683807776),(1447,1558314197057093658),(1448,114363102093451),(1449,1013422628717961364),(1450,1540279456911253529),(1451,74962477695182193261469903),(1452,13892763793),(1453,103365838463119),(1454,319415129713762427550740922390),(1455,8486479672687237652682),(1456,12987070839973862440977),(1457,255041945181199821217651351566),(1458,38690238350584107506073629),(1459,4169401060405654708286),(1460,136901748301977),(1461,15200693646216236204092),(1462,4722803374368858832922),(1463,8855274904080005603375),(1464,7627077366491404415415201427030088),(1465,7140022261010161706786314215194656),(1466,7140022271288023457899419850735648),(1467,1108004270019068039),(1468,114363102478471),(1469,13872784779737511657576),(1470,15200693644017212915800),(1471,466993),(1472,15101296721),(1473,15975159621249294188566),(1474,74357424381469331744735432),(1475,576493741612130330),(1476,8486466158589753508040),(1477,38690090848697359949873208),(1478,38690238436166247341850686),(1479,13208413754460270772294),(1480,12987016787981905813536),(1481,132507057660088),(1482,12322861933837510909966),(1483,1053944579198673062),(1484,9076838540037728886919),(1485,614092617278932528298211213510),(1486,1121530463808970968),(1487,16644440216),(1488,123709823844433),(1489,316941969902780279295553617942),(1490,4103505916690493054526937070523963172245274690),(1491,75264118786712700272099528),(1492,74962034905761082764812440),(1493,96217066496016),(1494,3039575),(1495,131954013225104),(1496,15101239504),(1497,1126002723126485146),(1498,1053956675907190982),(1499,114363102478481),(1500,1040450275608510671),(1501,1121528814205984976),(1502,1228939),(1503,4868288383326301830103629057163326),(1504,1085496168627699916),(1505,23287824446),(1506,13355827335),(1507,1108004270019068057),(1508,16617114724944771795730637837180223498),(1509,8117522241875204046988),(1510,1932092624492609558),(1511,123708816728209),(1512,128654538793103),(1513,16779256039),(1514,309520072839564486373655674928),(1516,10268844167),(1517,114852675792886373922201692),(1518,16644243505),(1519,1108004270018027591),(1520,1085496168560730313),(1521,132506252443855),(1522,1441853),(1523,499761),(1524,27808540869951695685369878),(1525,16443482301),(1526,968367938263400582),(1527,9150666051479267893455),(1529,188022394642502),(1530,1103507267864068296),(1531,27808319472989616575340558),(1533,1540153),(1534,1126003273486467242),(1535,14228807831),(1539,792729753094414482),(1541,15101263953),(1542,1163287),(1543,12550561934),(1544,4612231001815283851289),(1545,414378999440523286),(1546,1121531561978298552),(1547,2028456387322359833842423351623686),(1548,247614305093061503154592694290),(1549,203426093613138),(1550,12617973809),(1551,4722848412015541075982),(1552,14429593735),(1553,1117010365533331510),(1554,188431),(1555,1121523865061097589),(1556,2535581007851665260734022372622370),(1558,15200662114420969373776),(1559,131953744789648),(1560,1261591),(1561,221207),(1562,15385161086953331720252),(1564,1121531561642492021),(1565,1121531561641943097),(1566,2535600817311215543840439949131810),(1567,1126003273485410331),(1568,3039579),(1569,66498742345067553988214924),(1570,74660061754821750357098696),(1571,1504261104783188038),(1572,16510705851),(1573,16174776465),(1574,15302295723),(1575,13208413754460539248710),(1576,132506722107537),(1577,1053944579131490446),(1578,222108463186019),(1579,125357010428043),(1580,16174743697),(1581,1630361895557636173),(1583,14020088512500718198876),(1584,616568497357498785248046678216),(1585,132505110978665),(1586,1040450275608019079),(1587,12685041810),(1588,9224214308402794545298),(1589,1126002722589589650),(1591,1085492869623152852),(1592,972895731106103431),(1593,9076770979995400331402),(1595,13577366650333038387277),(1596,262473514573395310948597170186),(1597,1085492869623152855),(1599,135254360334537),(1600,1085496168560591049),(1601,1261583),(1602,1108013067185963182),(1603,1121531563520761913),(1604,9224435015573008933003),(1605,86322065752118),(1607,1121521666105204940),(1608,12987070831177098764368),(1610,9187564043226448634072),(1611,1121531563320475849),(1612,1121531561642238069),(1613,16711647385),(1614,1121531562716496025),(1615,9076811512392046551190),(1616,14429692051),(1617,1116975727226069046),(1618,1612416766616059942),(1619,9224430485583491883162),(1620,1117015863091470423),(1621,11812593806),(1622,96218408689806),(1623,114852675792881974466011165),(1624,74357350589985035205591175),(1625,2535600816102142132265419658395682),(1626,9224430485583491711115),(1627,136347831410742),(1628,1026944424931295389),(1629,1126002723327918234),(1630,113643749955257346237980728),(1631,1666400589724794962),(1632,11879637135),(1633,132502896591014),(1634,1474614),(1635,1058449279075868826),(1637,1035924132972314758),(1638,414379550068752410),(1639,75264524660127665212891353),(1640,12550643854),(1641,114363102445743),(1642,1062978719843836074),(1643,102814740168758),(1644,1878060425422848042),(1645,9113750042583590322314),(1646,123709823770769),(1647,12617949337),(1648,12147990681),(1649,12349513885),(1650,12483723327),(1651,12684861494),(1653,1540297598852866070),(1654,12685107254),(1656,644076875631173686),(1657,66498447057536491931697290),(1658,11585118287070851620893),(1659,1126003273486508202),(1660,7674777865008324853814),(1661,1026944424595849361),(1662,1666395639640449079),(1663,1896072624640639014),(1664,231453103939606),(1665,37783396366870805645336602),(1667,15975159617400802197518),(1668,1126002722925133963),(1669,8265109701964690702432),(1670,71032804631086303169601739),(1671,98416425255046),(1672,788210208669253766),(1673,70730646787495461475434630),(1674,114852675792886373519163437),(1675,309519165923766788373264859153),(1676,9076838540037124898950),(1677,1396148323836420134),(1678,4722722307926835838990),(1679,1126029110868287563),(1680,135255299653752),(1681,1062978720112394410),(1682,29922832695026112912244742),(1683,91276814245717717129936913),(1684,1108012517093924999),(1686,117657945956491),(1687,1035951066040360999),(1688,9187586566722344992934),(1689,1026944424595808413),(1690,1228815),(1691,127007553347719),(1692,8412728726838685819080),(1693,13892903047),(1694,8412728729037709107342),(1696,1049465171377447046),(1697,1035947225669755014),(1698,13893197963),(1699,10537255051),(1700,7896044218850689089678),(1702,1126031864010391722),(1703,12322888959833724805134),(1704,111225898279992691517685777),(1705,12550643862),(1706,79171347521552),(1707,125356406603951),(1708,8892398125847945208020),(1709,117659421818943),(1710,837749804301860927),(1712,11745280135),(1713,11745304711),(1715,1053969871657287846),(1716,842269349062525062),(1717,2810159),(1718,9224218816400871252138),(1719,309519165923708232781210460174),(1720,1558304301116940314),(1721,134705275666588),(1722,99517547561103),(1723,6936818046562083356826),(1724,10201063448),(1725,1126002723596443818),(1727,10469777501),(1728,1008891537675518010),(1730,98966449578042),(1731,13355929156955920621615),(1732,9150512881256066572303),(1733,927827290380263451),(1734,9150287705671201398812),(1735,13825900622),(1736,837765747757408319),(1737,136904298914000),(1738,136901681422399),(1740,972861642219094079),(1741,1008908581582118970),(1742,132506722099345),(1743,1035941169227751463),(1744,96217603424391),(1745,9150548933144977547322),(1746,126451018653750),(1748,136904499994759),(1749,1008919573410086987),(1750,79172958330896),(1751,1425471),(1752,1053956125547159690),(1753,8855378519866314449039),(1754,1130522268155568263),(1755,136355549880529),(1756,128453091209501157257248785),(1757,1117015867252736089),(1758,128651182596171),(1759,7896134288640320413774),(1760,9076770979992514510995),(1761,8634085150470546735193),(1762,132506252288153),(1763,68010047175509187612508294),(1764,96768767647783),(1765,136904902647914),(1766,842264949606695046),(1767,1080977166776803382),(1768,6125906741657741394908497058324494),(1769,8412728728488557338831),(1770,8412728724089973645486),(1771,1053944571010342955),(1772,1108003719926718487),(1773,14832787611),(1774,100949106403997718168330257),(1775,8264843986837359870045),(1776,47153494062834282639663137),(1777,15302262959),(1778,8412526031316053663777),(1779,702645114417979425),(1780,1121521663957401775),(1781,8412728726838752960665),(1782,136904499921071),(1783,15772115101),(1784,2744631),(1785,1117019159478525991),(1786,1666385741552508947),(1787,9187586566722344911032),(1790,1130540410768654489),(1791,136905708314840),(1792,100953940049923780578500622),(1793,8634112112688173015079),(1794,91282533492991351870316558),(1795,109412398870107956040917039),(1796,12617900177),(1797,13825065023),(1799,113646922826765969847402552),(1800,1396207697665654839),(1801,16778748061),(1802,123315045737123898500644930),(1803,123617129618052973334986786),(1804,113812004118673),(1805,10537345171),(1806,12654745687981574897686),(1807,11745312913),(1808,1080993118353318058),(1809,932341891634380939),(1810,74357461319992925412966543),(1811,64685206127247668836089942),(1812,10537279627),(1813,7895994673756424454230),(1814,1121530463808970936),(1815,9187586568371209437337),(1816,1085497267669303441),(1817,123709555335313),(1818,8412728726288996737169),(1819,1026944424595398801),(1820,86321931640974),(1821,11437733509854981972018),(1823,117658281517142),(1824,66498447197165125025112208),(1825,5030594721222108818307021507068048),(1826,14362738774),(1827,12483690652),(1829,963872585308897422),(1830,15436406927),(1831,16711590045),(1833,563003285574336574),(1834,1558298802887548957),(1835,1026944424863801489),(1837,1950091627960131610),(1838,13872496542763753201720),(1839,16711647413),(1840,136903560495190),(1841,1121528814205984849),(1842,111229772163813712088358960),(1843,13208332681419566997542),(1845,9187505493132288057501),(1847,1121521666642018461),(1848,9187586552975630729397),(1849,12080873500),(1850,16107602032),(1851,1666385744035799095),(1852,1666456662535790647),(1853,128649974784093),(1854,14942159969718018203654),(1855,13208350699117684908079),(1856,6774785364839402055363476773617711),(1857,94909827478753528008081455),(1858,16107184225),(1859,594281947880267333963476230187),(1860,15906275499),(1861,11585118260682303971354),(1862,1126029114828341422),(1863,7895855029178331422735),(1865,9150422813660022513722),(1867,810733705034997793),(1868,1116976278793887833),(1869,8486186877131357364311),(1870,963853891463290969),(1871,98967925956720),(1872,7600761203479598972961),(1873,684626314707836961),(1874,8855139800492855271457),(1876,1053944575707963435),(1877,9076838534540707881110),(1879,119310837670039),(1881,102816686710960),(1882,8855401009271242760281),(1883,7896044216647773003834),(1884,837755303000948879),(1885,113809789468811),(1886,465519862226156918735029543055),(1887,702640713217318928),(1888,6862873421734660751393),(1889,11142315338119512449051),(1891,8264848490437457002592),(1892,9150598488137800417432),(1894,614090803336724210853124178064),(1895,85770228949019),(1896,9113754551132362326190),(1897,837755300987248698),(1898,70617772876889756967697211924345651234),(1899,927837190817448070),(1900,8486466127797655748697),(1901,136352126951544),(1902,1026944424058912921),(1903,1085492869623152793),(1904,100949475365900790123339790),(1905,609136323133382044981679702150),(1906,1035913683047768091),(1907,83571004842008),(1908,1080993118353318063),(1909,1008923972597653593),(1911,648580475258642513),(1912,114852675792889122365546525),(1913,1117015867252965465),(1914,9150666047630171045977),(1916,100949475365906288218857486),(1917,8855495627750747005067),(1918,20771479616320841815933116225465679906),(1919,8671005660219421368459),(1920,38689205292383031355744278),(1921,102814740168732),(1922,1080966725309087856),(1923,1116995522328051832),(1924,9150292205975515480184),(1925,24830951459),(1926,1085463728873414795),(1927,74962293200719307437891782),(1928,8892357580805170086086),(1929,941364485930737802),(1930,1630361895893065770),(1931,132507057660085),(1935,932341339932147846),(1936,936862535571259531),(1939,1396217599444344887),(1940,8302012232500166361208),(1942,8634116679520457720015),(1943,65592158741896264158412934),(1944,14832787606),(1945,14429667463),(1946,7600743172038122463310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521674 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4240de89b308a5 0x1a7407749b38ca6 0x2fac2f386388d3b 0x2145b14bd78a36) (w 0xc7404289b297e3 0x2fe603e8d4e9367 0x30061fc85e11649 0x300e1b68e011169)) (q (w 0x1e4a532ca650a29 0x2102602c72b0cf6 0xa8c604ce750cbe 0x2c1e0168b069857) (w 0x50461780c10969 0xa9c253811912be 0x120c24486f08183 0x317618a83ac986f))) (q (q (w 0x79c4bd4c6d8abe 0x1bd43624c7586da 0xff428d46f587da 0xf1c269850c98fb) (w 0x10a406e86e6991b 0x33264ba85089927 0x33a63328477127e 0x26be12089af18b1)) (q (w 0x2f605e82ef02e9 0x5be28b816f0279 0xbbe0ae863b1969 0xf143ca86b70a31) (w 0x1ade41c85b703aa 0x2bc214fc00f053d 0x31742324cb583ce 0x119430c833e98bb)))) (q (q (q (w 0xe3c7894cef978e 0x1db63b683aa9a0b 0x26ac5714d2b899a 0x329a4d5cceb0c02) (w 0x26d448d4ae38c76 0x71c6e649b59a9e 0x34fe20a89de994f 0x131a680cd010e49)) (q (w 0x34066808d4b882a 0x2e726afc4150999 0x145a5cec579199e 0x42422a4d65899e) (w 0xc4c5dd884e9afb 0x7a1f7c3ef097a 0x9444424d838456 0xa9615286389b2f))) (q (q (w 0x4242a28a0308a1 0x1ca46b84a03837a 0x6f412887749b4f 0x80c15a47758ca6) (w 0x133c2634dcd8416 0x2d761288b5c9bf3 0x14624f0c41513c1 0x9443584dfb93e2)) (q (w 0x105422a4e018a3e 0xd561aa86309c1b 0x217271ec04d0cd1 0x392670288811362) (w 0x3aea728c4150991 0x52c5c34e5996a2 0x39b60048a349cd3 0x3a462d5838f1649))))) (q (q (q (q (w 0x177c74ac1d50ec9 0xc9e20a83269d4f 0x1152756c65f1155 0x300c1d54eb18e2e) (w 0x1ab63568ae89807 0x12340e74ec5882a 0x3bb616f8e089d97 0x195a77bc9a51425)) (q (w 0x1d4c6b64f138e12 0x38aa3a9c1f3047a 0x337c3ef4e2b82b6 0x391278dc18f1e33) (w 0x109476a4f1d8482 0x3b241898657078a 0x22c4445882113e6 0x22ec58688b90cc6))) (q (q (w 0x9740648f1d116e 0xa8c1508aeb0466 0x3b5606b82dd05ea 0x3b5466881550179) (w 0xb7417a827315d6 0x18ec03940bd81ae 0x9ac52781750586 0x6443ff815504e6)) (q (w 0xa843ef80bd115a 0x2bac16e823b05ea 0x195a039c82301ae 0xb7c4e740bd8b2e) (w 0x35c4e084ba8b2f 0x5545358cd08977 0x63c3ff80d714d7 0x1cc3df84bb0fbe)))) (q (q (q (w 0x55451d81869dab 0x1f7c626818f0ffe 0x1efc45882a70546 0x3c7617a80d700e6) (w 0x275c4b4815d139d 0x2bdc62680d71daa 0x48278ecf1d1162 0x1ffc0ab818701ea)) (q (w 0xbd478e82a11e36 0x35c76a80730f7e 0x3b7a039c0d71382 0x22ea0abcdc51972) (w 0x33844e74ed589aa 0x3c7626a850a9e37 0x3fa791c36d1729 0x9c42d24f258886))) (q (q (w 0x3cae15182f28b4b 0x2daa79bc7590cad 0x2dae2db865f03aa 0x1cba79cc9c105e9) (w 0x3ce406b4f3b83aa 0x3cf626a8b909e73 0x1e7a79fc3e50a19 0x1d0a3cfc6590c76)) (q (w 0x197c4258d5b048e 0x302c30f4f419176 0xbdc57b823304ba 0x2a14236894d090a) (w 0xa3444588210c3a 0x1dac25d87df1e72 0x22ec32f8d5b0cae 0x1e7c73288b49043)))))) (q (q (q (q (q (w 0x195c3b580d70c76 0x253645d865f1ab6 0x25344108a6d0cb5 0x218c0de88b3048e) (w 0x302e7a088219096 0x77406b8cf71e71 0x41c3be4e659816 0xa242ed824904a6)) (q (w 0x1dac2db88b3050a 0x195c45a894d0d9e 0x302c732863b0d52 0x218c44588af01ae) (w 0x3ce4146884b1ab6 0x12ec3ef88bb0cbe 0x35c4e082471042 0x1df618a892a8977))) (q (q (w 0x2cea410c4d70995 0x38ac0c3494d838e 0xa2408089dd0316 0x25f425d886301ae) (w 0xa3479c4c0b8f52 0x197c45d4c0b9816 0x399606480d69c57 0x35c71580c91815)) (q (w 0x208c0758d749817 0x18ec0f986891386 0x6cc06b84bb0556 0x390c57b49c39816) (w 0x22b43ff8e3f1dda 0x317c26784d509be 0x22ec45a84bb1172 0x270c73281d50f2a)))) (q (q (q (w 0x270473080d71c56 0x56c16344bb81ae 0x39124b4c96904ae 0x270e25d88b7047a) (w 0x2482715c23d12e1 0x152c32d4e3f852e 0x269425d88b70bd2 0x390e06b85230c76)) (q (w 0x167c722ccf705e9 0x398606b85230c76 0x1f7c6dd82971231 0x22b427287ff19c2) (w 0x37423ffc61d00e6 0x158c1b285eb0466 0x1b0c38586250756 0x754354893f0f06))) (q (q (w 0x1f7c3df8085052e 0xfcc66f84031136 0x144478c47df878a 0x19743ef88ad0ffe) (w 0x22ec31d80730ede 0x397c45c4511878a 0x218c7308e430a22 0x22dc4e1884b1ab6)) (q (w 0x208c06b85230976 0x248a288c0d71382 0x1cc20188ad1daa 0xf146ad84bb116e) (w 0x135449147df9386 0x1ffe1e28073115a 0x87431282350ae9 0x7743b782970ca2))))) (q (q (q (q (w 0x18ec2d9848f0922 0xc1445a87510e3e 0x10941b3836d0dd6 0x22ec3ff84ff15f2) (w 0x22dc458888b115e 0x1aa436181d50f06 0xeb41a383ab06ca 0x24fc38587bf010a)) (q (w 0x22ca1a3c89b078a 0x1944110848f9546 0x18ec2d98c0103ba 0x1efc042836d116a) (w 0x2492248c3651136 0xc5424888ad068e 0x1efc04283ab075a 0x24fc361870b0fbe))) (q (q (w 0x1cc06b889b0d52 0x356c25d88b710c6 0xf1428889c31096 0xfcc76a88ac868f) (w 0x270c6ad80731246 0xd1c1f988ad078a 0x29521a3c4bb116e 0x1246119821d010a)) (q (w 0xa341518e0f1171 0x158c41189c105e6 0x124438fc5ef0aeb 0x1aa436181d50f06) (w 0x12ec45b80d703ba 0x226c4e1884b1ab6 0x178c2ba47df868e 0x87c4d8848e8aeb)))) (q (q (q (w 0x3a3a247c3af062a 0x17bc119848f18a2 0x16cc2d683650aea 0x1e0c361870b0fbe) (w 0x18ec0ea86a9127e 0x12ec45b886301ae 0x226c1a385111ab6 0x29ca247c9c31096)) (q (w 0x2ab412988b90836 0x6d40dd88b303c2 0x21412e821f1362 0x90424887bf1046) (w 0x218c44588af0466 0x1b0c28884bb116e 0x356c3d48a2f0d52 0x22ec38f89c31096))) (q (q (w 0x22d41a384bb116e 0x356c24781d50f06 0x123e06b89c31136 0x25bc16480eb1c4d) (w 0x2de45c48bd11982 0x1d1c18389c1077e 0x123c4e180d71782 0xd1c25d88b70bde)) (q (w 0x33041e040eb8b12 0x270472f44918aba 0x1efe06b871f9046 0x186c248833912d1) (w 0xb34411865b0e62 0x1efc45c876f0c96 0x18ec0ea88bb0f2a 0x356c06b80eb116a))))))) (q (q (q (q (q (q (w 0x16d424785111386 0x12ec45b85ef0bd2 0x7543c140eb868e 0x22e45bd82f4891f) (w 0x27043b781d50f06 0x158c4e18d5b01ae 0x22dc07585791172 0x1d143d444918976)) (q (w 0x16b2398c8b51cfe 0x1b0c2ba85ed12a6 0x18ec0ea86a90f06 0x124445981bd0e62) (w 0x35c1a380eb0ac6 0x356c25d88b710c6 0x3ae28889c31096 0x22ec32e871f1171))) (q (q (w 0x2f206bc0eb01ae 0x20ac16240bd86da 0xdb426640eb858e 0xd1e430886d082a) (w 0x1246438865d10e5 0x12ee01e80c910b9 0x2dba288c3910771 0x15d610f82211d0e)) (q (w 0x1494568859d1711 0x14962938a9b0a6a 0x167623784750de1 0x1bc238fcf130ec5) (w 0x21c21e4c3cf0792 0x34221e7c86b0c2a 0x335c0c447318cb2 0x179c6db4763814a)))) (q (q (q (w 0x19645e9855d0f7f 0x12446118b8a8fbf 0x393c435828d10e2 0x57c3ef886f19c6) (w 0x7cc2d3823d001a 0x12ec59d83c31b62 0xcc01a8a230d1a 0x294434811f022e)) (q (w 0x62c4b3800b0012 0x139449147ff814a 0x155c118482b8cc2 0x2aaa2abc0a51996) (w 0xf041df855700d2 0x1944e9484b814a 0x1d8c05285571556 0x286c1bf48638ffe))) (q (q (w 0x212c43183c3071e 0x1d8e3ff8763014a 0x26b4425cb1112cd 0x2942ab83c306f6) (w 0x2c42431c7630ffe 0x218c0fa89ad014a 0x2940c487ff0ec6 0x1ffe0a588208ec7)) (q (w 0x124406b8bc3068d 0x154c30a86191512 0x514032823114ea 0x217401e81890316) (w 0xd1e58989ad0ec6 0x26b41a38cd70e61 0x20e443943479626 0x21bc25d868910da))))) (q (q (q (q (w 0x8cc11e80d502be 0x243b180331446 0x62c0c483470016 0x154e32f8872868f) (w 0x2ca41d58d1f0bb9 0x24fc0ea870b0eca 0x8f406a886f0aa6 0x218432c8233044a)) (q (w 0xd1c25d807d0ec6 0x3544348de281ab 0xd1e1fe851881ab 0x154e18e8bcd127d) (w 0x3312398c2d50f2d 0x274c4d68e1f01ea 0x208606a8189013e 0x1154675831d079d))) (q (q (w 0x136c24843cf882a 0x19ec15a82cd0f52 0x7741e787191352 0x47c01980d70462) (w 0x358c0c587d70202 0x20840a28c8b013e 0x1d8c430886910ba 0x35470980d50976)) (q (w 0x27c36e40d58cb2 0x136e30087a6879f 0xf861ed83e113a1 0x22dc39289a908a5) (w 0x133c199849f0996 0x229c1d383a508da 0x146c080814515b6 0x23540c581890a32)))) (q (q (q (w 0xcca1d2c07d078a 0xcca3b1c8d51cde 0x114a410c51b093e 0x1a7c4d480ef063e) (w 0xa4c728872b0e4a 0x8ec45387c90f56 0x234c41b8895159a 0x2b641c8846d099e)) (q (w 0x1fac084814b11aa 0x38042d740ef8966 0x215c0fc896511ce 0x208445b810901de) (w 0xe4425987eb08da 0x8cc46a8ad90736 0x22140a582cd15d6 0x39d415182f505ba))) (q (q (w 0x1d8c405851b0a32 0xe941e2833310de 0xb6433740ef918a 0x12bc28d43a585ae) (w 0x19644ec84c88ec7 0x20863948d5e8f57 0x2eda42bcf370b31 0xb343cb486387ea)) (q (w 0x246630a8df69177 0xbbe17781f718d1 0x2bc24a9cb830d51 0xa5c3e5496984a2) (w 0x17241f7496f8f62 0x270e30c8eaa9383 0x34124ecca9b0b59 0x23e41fe4a5580c6)))))) (q (q (q (q (q (w 0x29d667f87a887fb 0x229445186091135 0x285650a88c09547 0x3832555c4790f61) (w 0x3ad44624af1863a 0x2de638b8aba9623 0x18d25bdcb111575 0x19fc4624b83893e)) (q (w 0x7cc66a4bb79442 0x2f3611e81da9783 0x36fa5e8c23b05f1 0x33ea600cb1107a6) (w 0xf5c1d64c699bfe 0x21843628e6e99ab 0x221c681888899f7 0xf417a82cd0b4a))) (q (q (w 0x1e2460581210542 0x155c44281b301f6 0x8f434d82311996 0x351c14f80650ff2) (w 0x51407280351a22 0x266c05289670316 0x3ee064803d10fe 0xf41bd8d3b1319)) (q (w 0x19c019898c8aaf 0x29401e89670316 0x338c1718e409817 0x7f41bb896702be) (w 0x1a6c605823100d2 0xf411d80a510fe 0x212e052884a9817 0x393c4434c0b9816)))) (q (q (q (w 0x158c2ae88810aca 0xd434683c50bbe 0x1c9c0c585a70ed6 0x26342ab84cb0462) (w 0x5140338ad302be 0x302c267884b12ce 0x8cc11e869b110a 0x21fc1b280a50ca6)) (q (w 0xdc6d8468d807a 0x8bc01e8557131a 0x294346822d00d2 0x382c07d80c91096) (w 0x3c442a8852481f7 0xc341b5837707d2 0x324422436b860e 0x12ec01e82eb01f6))) (q (q (w 0x8ec14f896681f7 0x117622e8d428a4b 0x21022abcead114d 0x1c9e368868d8cba) (w 0x3b6a3b5c65d1151 0x2b0a346c2dd0d1a 0x1824470484587e6 0x11dc2854ad391ce)) (q (w 0x26fe30b89be9817 0x4d267fc47711d1 0x125c7944135861a 0x245e30c89169a0b) (w 0x24e23b1c3ed0ec5 0x199c79f493985d6 0x350e3308f1c9a3f 0x3bc25fbcbf701f5))))) (q (q (q (q (w 0x137c27c4d5b8cba 0xff60ed83fc89f3 0x2b425a4cac31691 0x35bc07d4ad19586) (w 0x2ace1f98ab29adf 0x2472332c6651069 0xc1c33948358612 0x247601e8c748ce7)) (q (w 0x7ba4d5c65d1355 0xc3c1b541ef833a 0x2e3632f8b8c86d7 0x324a63ac11919dd) (w 0x18ec3a94c9385fe 0xbbe00782ee8ea7 0x9d2677c86919f5 0x37fc63042759bfe))) (q (q (w 0x1916331864498c3 0x5ea001c0031479 0xd422e417b850e 0x11766158332850f) (w 0x2e2a197c30b065d 0x18645644a3d8cc6 0x194617586509593 0x136a339c30f0ce5)) (q (w 0x199c0b244db8cba 0xbbe31d82ee82cb 0x5ea001c0050005 0xa8400640058c3a) (w 0x10f62bc843c82f7 0x3132333c1171b41 0x24cc6394b8b99c2 0x2a3469483350012)))) (q (q (q (w 0xb4c68a4933954a 0x31ce0a588009857 0x1f2a67dc0851a9d 0x222268ac7cd0cba) (w 0x132a6d0c8870cba 0x1974406476d8eda 0x23c26dfc14b1d9e 0x16407e4dd1966e)) (q (w 0x203c32f880a81fb 0x1f044798d269bef 0x349e7898ee091e7 0x29d64608a1514e9) (w 0x3a7252aca551a45 0x111c287850d09aa 0x230c3bc80bc9c03 0x2dd2705c987113a))) (q (q (w 0x1d2433f4e0f9e76 0x1354455467f8756 0x389e18e844e8e93 0xe0c02a83a30e01) (w 0x132453980d90042 0x1c843d28451098e 0x11dc26a84150e1e 0x16ac74485b28e03)) (q (w 0x218c69c8e328e1f 0x1a3a3d2c9f307ea 0x34e624084871dfa 0x175c1de83150a8d) (w 0x194449c81bd00fa 0x127428a43bd878a 0x19e422a45d795a2 0x2fd428a46798516)))))))) (q (q (q (q (q (q (q (w 0x4d45ce8ccf0ec6 0x32723b1c57907e6 0x23e442a4b9d895a 0x10ec4d048558876) (w 0x2fd61e988849343 0x38ce08b80270315 0xac402981ff03dd 0x18045b541ef8566)) (q (w 0xb0c137817496d7 0x28fc56a8e3482eb 0x3c844ca4bcf979e 0xcd45dc84350d8a) (w 0x15e442a8c949c6b 0x2c3c4c089ea9c83 0x290e1288a429303 0x281241ec4151079))) (q (q (w 0x390e24f861712b2 0x3986042823916c5 0x39961ad85e70b05 0x20ec44b806d11d1) (w 0x14bc2b285690ace 0x146a036c5df0bba 0x27dc22a45699cca 0x35c2732c415161e)) (q (w 0xdb41d54bc39786 0x313e18e8c4e9d0f 0x2c7a747c1e710a5 0x3a42114eab8362) (w 0x226e762889a9d5b 0x1ab2569cad3116d 0x30fe20a8d3f187e 0x26541e080631591)))) (q (q (q (w 0x150a497c619125e 0x7042a44325864a 0x27dc5874eb58646 0x1a124fbc4151576) (w 0xe2c2c94ec58546 0x7442a2438b8706 0xc344e041d183b2 0x3b3e33087a69383)) (q (w 0x220276ac2711401 0x21b276dc8830a42 0x11dc4924da59b4a 0x332c01b8e6c9ddb) (w 0x24e2736c0a50462 0xddc7884ef183ce 0x196429385b29dfb 0x3c4665c85188b67))) (q (q (w 0x1ea42c887451639 0xc7478983af0ca2 0x3c6618c8b388b23 0x1dc402983210dcd) (w 0xe2c1a2841b0822 0x27b42908d71075e 0x1d64384836d1d0e 0xe2e49f87290cae)) (q (w 0x214a78ec07d12bd 0x325a790c91f049e 0x180467e4f29895e 0x3ce626a8ce89e6f) (w 0x3cee1ea81951249 0x4f2181c5630605 0xd7c4ac413d8866 0x22ba2c0c5810b0a))))) (q (q (q (q (w 0x14b6299852d1286 0x22be3e589e70f99 0x250e0ee82330e85 0x29c24f3c71708a1) (w 0x10e409e4a71805a 0x32261bd8c88827b 0x243279fc66111d5 0x136a486c009013a)) (q (w 0x75439785090ba2 0x97e12f82168ba3 0x1fe41698e170fed 0x20027a0c7f11006) (w 0x98410b4f439afe 0x189465e85711966 0x85e2e086010cc6 0x9947a082ab05b5))) (q (q (w 0x1bc437586df042e 0x136c51785c10b7e 0x1fc440187a90f2e 0x18045c686630ff6) (w 0x121c0ea8783042f 0x200440686630902 0x17445be42619e86 0x20047a1826103aa)) (q (w 0x98640686010cc6 0x1d040d88411163d 0x9942e08cb30ce2 0x1fc4401879709b6) (w 0x18045c686630ff6 0x198c313862303b2 0x198c24786011646 0xa3460e42db901a)))) (q (q (q (w 0x15bc1a586250bbe 0x1eda247c2cd0cc6 0x1e0c2478217084a 0x11b40ea87970eca) (w 0x2034300866305b6 0x1364659421784c2 0x307216dc7fb0fe2 0xb6c32585dd059a)) (q (w 0x2a14311828d0522 0x145c28c846d078a 0x1e543c18765099e 0x1fdc300866303aa) (w 0x85e406821704c2 0x145a16dc3350abd 0x2d72247c5191bd6 0x47437b4671882a))) (q (q (w 0x21474346df823e 0x1d9c0ca80148fe3 0x34c23fdc11d023e 0x32c2401ca5b1466) (w 0x2a3455287a30066 0xaf615e8b848f47 0x3aaa5aec2e30025 0x19b459c873f0c0e)) (q (w 0x2302303c36f06da 0x2fb43814b7d9d36 0x1584118803503e2 0x274c04f898c83e3) (w 0xc746094bed8312 0x5a409284549827 0x1cac392869f1352 0x49620a8ccd0992)))))) (q (q (q (q (q (w 0x27c08b804b0305 0x11e408481c482d3 0x12d444341838322 0x26f43dd857f0476) (w 0x2fa4388819302c6 0x36bc3298abb1e02 0x217420a81830fb2 0x33a0b1c03d09aa)) (q (w 0x2f443dd81930afa 0x27246d781630202 0x217420a81830fb2 0x2642067c03d09aa) (w 0x21e430a82f51ce2 0x1f644e480cf08da 0xf442e84150306 0x111c0b084d509fe))) (q (q (w 0x32444040cf8192 0x255a067c03d019e 0x221c42e8d79052e 0x11b46cc4163807a) (w 0xb3413b87bb1602 0xbd44c88119157a 0x180422b816102c6 0x2cb20b1c03d110e)) (q (w 0x18d42b1819308da 0x9e42d288850f76 0x2644119823d0476 0xf40b182f905ea) (w 0x186422b81611b5e 0x33c06b80c91102 0x2eb453940cf807a 0x105413f827b1576)))) (q (q (q (w 0x1e343808cc882c7 0x58c313821b0f06 0x194c44388790c02 0x206406b84d509fe) (w 0x206a0b1c03d10ba 0xf40b181839c9e 0x162401e80c90ff2 0x47c6ae4163819e)) (q (w 0x2fb46c881530316 0x58c06487f91942 0x33e6d7803d019e 0x1b7466581f51319) (w 0x62a0b1c03d1b22 0x15f40e741c5823a 0x1c8457a83ad0632 0x64c286872f13de))) (q (q (w 0x21f440c84d50ca6 0x86e07d83d5007a 0x1eec10d8ca10ff1 0x4740e2807d0126) (w 0x14f46d7803d02c6 0x43422a41c5819e 0x11bc23a89a91672 0x2fdc6a789b50e0e)) (q (w 0x86e20a80fb063a 0x1cbc2638c911671 0x135438289ef13ea 0x16740998c9084f7) (w 0x9ec1d483671672 0x4ce20a80fb063a 0x11d448d89bb0a11 0x20c03f80070266))))) (q (q (q (q (w 0x3ec32983d50436 0x8ec6f1407f89aa 0x33c6d7807f0f76 0x21fc43a887d1032) (w 0x71406b803d10ba 0x734117413381a6 0x86e005823b0126 0x1f6475b81091745)) (q (w 0x50a13dc653007a 0x9dc13c81691522 0x21e417a869b1c9e 0x1fa0b4c87f08da) (w 0x27240b48ba30216 0x194c05483d504f6 0x21f440c84d509fe 0xc7401e885d10ea))) (q (q (w 0x3ec06781c501ae 0x1fe6d781331b22 0x1eec11d8aeb1035 0x1fe6d7803d00fe) (w 0x24d411e89a51a99 0x3bda099c1f30c76 0x14f403f81330132 0x36bc07d83a1019e)) (q (w 0x337c22b8d2c80ff 0x254444340cf85ea 0x51406b81211a06 0x54c4f980430ff2) (w 0x33c13b82cd0476 0x263414f869b0316 0x21fc43d81891626 0x36bc01e807f0192)))) (q (q (q (w 0x10446598db88267 0x15fc4c28bd50f3a 0x21d440c86530c02 0x5a607d83d7007a) (w 0x18640b48b83110d 0xb3452382790266 0x22143dd825d019e 0x8cc11e823b0d36)) (q (w 0x54c14f87f91da6 0x2c4c0c5887f131a 0xf443d8189028a 0x33e6d7807f0192) (w 0x1f64443828d1355 0x35c0e2ce4f19c6 0x1b74006804b1ac6 0x4040c4887f019e))) (q (q (w 0xf46d780c90316 0x12c6b181c4819f 0x62443f8133001a 0x58c06b818b0202) (w 0xf40648b13019e 0x30443ec40cf9b5e 0x115c4e480d70267 0x58e064803d10ba)) (q (w 0x61c08e81131d99 0x3b4c4f98169028a 0x206c5ae825d0ff2 0x8cc11e82cd110a) (w 0x221c0b182f905ea 0x1eec43f80fb0742 0x21ec06780931b22 0x36bc03f80c9007a))))))) (q (q (q (q (q (q (w 0x160c66d863282c7 0x2d5406b4169934a 0x35443b489a9093e 0x2d0c31a856308da) (w 0x25443ec81690c2a 0xbd4021827704f2 0x206c72782a313e6 0x8cc11e8225110a)) (q (w 0x27c04c885d0742 0x58c6f680930f76 0x32443f887b019e 0x3ec329803d00fe) (w 0x345c3dd407f9b5e 0xbd4119823b059a 0x33947278ed305f2 0x3ec6ca8955110a))) (q (q (w 0xf403f88831b5e 0x3b4c50684ca819f 0x1f43b2872119c6 0x1eec1eb8d6f158a) (w 0xbe4119823b1036 0x1fc441836d1b5e 0x221203fc0fb007a 0xf46d7807f12aa)) (q (w 0x35c099885c80ff 0x272401e888708ae 0x2e203fc07f019e 0x32403f40b98076) (w 0x230c5e1889c819f 0x58e0a5880c8267 0x2ea20b4ce950c3d 0x337c67b863b1e5a)))) (q (q (q (w 0x71628c82dd05ea 0x21542a68d590b5d 0x18f41968a0b0936 0x2ec428c89590cb2) (w 0x102c4f6427b87e6 0x2da13fc0cf09b2 0x19745b240b78d0e 0xb7c5c582c2853f)) (q (w 0x115e72f8c4c865b 0x3c8430fc54f1595 0x1b0c10e821f049e 0x3c84144424f8d52) (w 0xbdc17c82cd051a 0x1aa4367824f0466 0x61c0258ed6849f 0xf3437846878202))) (q (q (w 0x30dc530892509a2 0x1a7e49f8975191a 0x14621a3c34712b1 0x169c3ef470198fa) (w 0x2534514865b0786 0x28c4968339038e 0xcc01686888b4f 0x1c1e14b82888d13)) (q (w 0x20aa390c63b17f9 0xfcc055472587a6 0x1da62bc8a4c8157 0x15542d785e5143d) (w 0x15622aac99b159a 0x18541ab8579076a 0x276c72689348f1b 0x1f7e1f388128f3b))))) (q (q (q (q (w 0x101471a8adf1591 0x204e56a8a3f0a2e 0x25c248dc61b0cb5 0x3f40c449358bc6) (w 0x93420985fc81fb 0x1d6c3ae86690dca 0x75c2e985c70d4a 0xd24028801d040e)) (q (w 0x1b0c01f82210e86 0x298c32b89290d52 0x148442b838715d2 0x1fb47738b2280a3) (w 0x11b41bb89950fce 0x3ec24f87e515aa 0x1cf45c741d78fba 0x3ec33186571252))) (q (q (w 0x125c3f287dd0d8a 0x1ed2126c49f0fda 0x192c2ca82650402 0x1e0c3ca87590c46) (w 0x2c7c0ea86570852 0x180432e8a8509b6 0x1f4456887ef0b6a 0x14843f683810fb6)) (q (w 0x8446c143498fce 0x6cc1a2806d0466 0x2e3c2c981dd0406 0x1d6419288570a8a) (w 0x180c1b287651252 0x9340ea86570c0a 0x1fac33185651646 0x1f8c3f385210692)))) (q (q (q (w 0x1fb424e846d088e 0x3ec56a8381093e 0x125c3f287dd0d8a 0x31ec5f7406d8fd2) (w 0x26541c8849f0a46 0x1f7424b86c500da 0x2aca036c7e515aa 0x75c3f542118ce6)) (q (w 0x1b41bb89950422 0x2b5424f87dd0d8a 0x2c8a036c4970fca 0x75e3f78601019e) (w 0x127c3f3846d0fda 0x19cc2e485d68423 0x127c10887eb15f2 0x84624b87e515aa))) (q (q (w 0x1f62126c63b12b5 0x188c3c1824d15fe 0x11b43f786010cba 0x4d42b1849f0fda) (w 0xd2610887e515aa 0x170465986eb04bd 0x153c326864b09b2 0x18043f187db0fa2)) (q (w 0x1ea451781d50f2a 0x188c2b781d90cc6 0x180454281d50f06 0x1f9456a838108da) (w 0x198c108853d0b12 0xd243f5849f0fda 0x9343ec425f8fde 0x846108825f007a)))))) (q (q (q (q (q (w 0xc547578d351a39 0x1e0c31185630ab2 0x180432e836d03aa 0x1fb423685230fde) (w 0x8443f483a1093e 0x9366bc861900da 0x1fb43f5846d03ad 0x75e12687e7093e)) (q (w 0x17e4128824b0539 0x1d145178c2b03a2 0x18040ea87a90f2a 0x14843f7865d150a) (w 0x1fb43f387e30fa2 0x1fa423687d9007a 0x74624f824d0422 0x8f43ea80851361))) (q (q (w 0x209a108c7d70466 0x84417985f1059a 0x188c62c85630f62 0x24843c18795051a) (w 0x1b423680c903aa 0x75c57c824d0fce 0x19740e887e5092e 0x180424f87ed0fde)) (q (w 0x1b624f87ed0fde 0xbe20e8c6010fd9 0x75e62c87b10422 0x1b40eb89590fb9) (w 0x1fb43f387ef0cba 0x8f452641d7851a 0x19643be84688423 0x193426f87ce849b)))) (q (q (q (w 0x93407582cd05be 0xa1414482450202 0x158c10887d5037a 0x1e0c3ca81d70c4a) (w 0x35e435481d50d9e 0x1fb432e806d0fae 0x1fbc0e887e70fd2 0x75e2c687ce83a3)) (q (w 0xb3428a85e51ad9 0x1e543d3864b099e 0x2f0430081d50b6a 0x1b40f9865b0a4e) (w 0x35e431d87ef0cba 0x7741b285b28423 0x1ec404286510756 0x14543ee83c50806))) (q (q (w 0x1c2403687e51566 0x3a42126cd790cae 0x24e411985ed07e6 0x19242da85ad03ba) (w 0x1b0c3ca824d099e 0x197429386a903aa 0x196c6bc87ed0fde 0x8443ea87d70c76)) (q (w 0x1fb43f786010fda 0x75a0e8c7e703a2 0x1f94267864d05aa 0x7543ca851700da) (w 0x1fb43f7865d00da 0x18040e887d9007a 0x145a0e8c7ed0fde 0x325c50241d780da))))) (q (q (q (q (w 0x74430b806d03ae 0x24ba0e8c06d12b2 0x146a108c3f3066a 0x3c4c623424d80da) (w 0xb5462487d884bf 0xc5412f87e90f2e 0x13a421a87cf08c6 0x1fb432e8c7b099e)) (q (w 0x74410887dd0c32 0x1f9457c83c500da 0xa763f780cf049a 0xa741a4cc950a2d) (w 0x74603681d10fca 0x1f9a14ec5210f5d 0x1fa42b2863b12b6 0x2f9c33188390bbe))) (q (q (w 0x1fbc0ea87650f2e 0x145c28d84cf078a 0x1fac3318d7900da 0x295a209c7ed03a2) (w 0x185c0368c150546 0x104e03685170826 0xe5430b8c7f0809 0x197c16a8e688853)) (q (w 0x10a45e787cf0fde 0x1f643eb87e503ae 0x146c0e887eb0826 0xb5448f41d780da) (w 0x1bd428b44698cbe 0x1b43f281d7049a 0xfd440941d783a2 0x7443f283ed07ce)))) (q (q (q (w 0x290c3f7424d8c32 0x1f5c0368a7b0f9e 0x75c3f684130fb2 0x252471d855e87cf) (w 0xd6e30c835106b6 0x27c41ad8b0b0809 0x94435486cf07ce 0x1f646bc806d0fca)) (q (w 0x75c3f686630826 0x7443f5824d0fae 0x1d945ee85de849b 0x159420987d915fe) (w 0x198c12687e7078a 0x7443f581d70fda 0x1ab20e8c06d0a36 0x9443cb8b870982))) (q (q (w 0x372415841d78c02 0x134c4e8424d9a36 0x32843e9435b89a2 0x13d21f3cc211c52) (w 0x141c28184811966 0x1cbc3008a850c4a 0x19840ea87950f06 0x130633087ee8827)) (q (w 0x1f5c128861f170d 0x57408087d91af2 0x2240c4818b028a 0x30843f084c10fa6) (w 0x312c1668b8689eb 0x31722a2c14b0fae 0x24fc5df870b08da 0x1f742a287eb07a6))))))))) (q (q (q (q (q (q (q (q (w 0x61c03e809501da 0x2a9c08e87d90316 0x35e43e784d709ea 0x1f8227ac7e10982) (w 0x18542ad44c18982 0x6f414b87e68a8b 0x424437458d9be6 0x3afc28545c78fd6)) (q (w 0x42439d44ef89de 0x24f438945d38fc2 0xbd2301c8c50b8e 0x12cc15382f917ae) (w 0x12cc28b8f3f1186 0x35a302cf3f1186 0xb5472189e90212 0x1dcc40489f30296))) (q (q (w 0x1fa446f81bd0952 0x9442918605155a 0x2344436820f11d6 0x18164738f3f1186) (w 0x3aa230fc1090ce1 0x220c3028a390cba 0x372c3424649841e 0x197447486639642)) (q (w 0x23aa324c64911d6 0x3aa2324c6490cbe 0x19240f3887b0cc2 0x34b401680a68d4b) (w 0x482389c1870312 0x1c4c0258ed701ca 0x1cf60d787268e77 0xc0da810303c1)))) (q (q (q (w 0x1b0c34c821f14b2 0x22ac407872b010a 0x236c44c887305d2 0x19240f4819d0ca6) (w 0x197401c8f068007 0x5146ed81c50006 0xa3413582c315a2 0x3454023825d05ea)) (q (w 0x8cc12087270d1a 0xe6c26785ed188a 0x2be463d838109d6 0x125c199873d15aa) (w 0x127c250806d093a 0x2d22001c46d03ba 0xb7466f84b706be 0xccc39385130876))) (q (q (w 0x158c20a8a028073 0x295c35185211692 0x172c6048cc51776 0x144c06b846d0c92) (w 0x3b1400180390966 0x238a01cc0030072 0x21c44548d8916c6 0x27ec5f888e4808f)) (q (w 0x1e7c023865d10e6 0x100c2f385cf1a2a 0x35ec22e83c507e6 0xbd411985190546) (w 0x11e10782dd15d6 0x6f41448b790d99 0x331455681090d46 0x83c3298a3314ae))))) (q (q (q (q (w 0x1c9c60484b308da 0x35c01c8047051a 0x363a036c1dd0006 0x2ab435189b317c6) (w 0x33145198a5702b2 0x83c2598c0918b2 0x35c01c804708da 0xbe411981dd0006)) (q (w 0xe4023872700da 0xe0ee800301ae 0x278201cc76b1155 0x133c68a83c5010a) (w 0xe40238c4b0a36 0x1b64ac87270d1a 0x6f40848a831639 0x33143518a570a42))) (q (q (w 0x194c14682a3054e 0x2fac2b48638838b 0x2d8a0f4c2f505f2 0x1a8c04281e91742) (w 0x8cc16e8ced02b2 0x71417c82f518b2 0xd7c7628d8e86bf 0x83c0368523155a)) (q (w 0xc4ac864903ba 0x37fc7208a0480db 0x1e7c15e435f8c2e 0xbd467b85e70cb2) (w 0x10d4393868d15d6 0x25e41af873d15f2 0x1b406b851b0a2e 0xc0ee820f12b2)))) (q (q (q (w 0xaf622e8c1480db 0xaf419945698a2e 0x185422e81e8857b 0x1f2215ec2bd0666) (w 0x21ba34cc7cd0cbe 0x145a395c8730cbe 0xe001806d057a 0x2aec43b846d12b1)) (q (w 0x1b344948717163a 0x943a5406d8d96 0x20401d8eb50646 0x94c62c81e10f76) (w 0xa2c146828f0526 0x194c084806d0512 0x6f40f3887510fa 0x2141e28b62804b))) (q (q (w 0x7a43dd88770a3a 0x12cc62c823312b2 0x943ec84b5054e 0x960f388811b42) (w 0x3b6c0128add01ad 0x2214291863d155a 0x375c7548da10cbe 0x19240f3820f0006)) (q (w 0x280433088408007 0x1a944ff8ec5004b 0x197c46d40038006 0x1984472403b91a6) (w 0x198445e406d9182 0x19743f6408191b6 0x148c556428f8fde 0x1f3433087c08527)))))) (q (q (q (q (q (w 0xc8e16e8024857b 0x147649c89011cfd 0x1926432866110e5 0x24e2352c65311fd) (w 0x1c9c55686a3155e 0xa341358cc51466 0x914001820f0ca6 0x1fba3a5c2f50466)) (q (w 0x117417a475b8cbe 0x2cf23a5c74b0ebb 0x1d2c17b476b8c2e 0x96c15c88508e97) (w 0x238212cc26d04b2 0x1d2a136c8e50cbe 0x1984444425984b2 0x2dfc68d474b90f6))) (q (q (w 0x1b5c488897d1272 0x6f412882b10db2 0xb3432480030daf 0x9236cc3230e96) (w 0x1b430a85790b4a 0x27fa36cc9ff0db2 0x1b6601286d91cbe 0x198640786611001)) (q (w 0xb3400186d71989 0xbe4138881b04e2 0x76c1fe84a884e3 0x35c204876a87fb) (w 0x18fc08081090bee 0x298c4be85950512 0x194c35d86bd0eaa 0x23ec56e83928bef)))) (q (q (q (w 0x6246c782bf02ba 0x17dc110807d010a 0x56452b8521037a 0xa9c6e58ced1082) (w 0xa3416e853d0ca6 0xc36c827105f2 0x238a138c2710d1a 0x2ab215fc8e50cba)) (q (w 0xb7434686a31466 0xff61fe89588727 0x148c5568aeb0d45 0xd1a138c20f04e2) (w 0x2bac393434787e6 0x35a138c2710bef 0xbe46c781c51b26 0x1c9c59083fd06ae))) (q (q (w 0x9c457586d90806 0x9446d041c585ee 0xd5e1f983be84e3 0x24403e88a306ca) (w 0x3b94403896509f2 0x220417a82cd05c6 0x1a8c15188e511be 0x2ab400181c50466)) (q (w 0xff610786d90a46 0x2ab435182a30d0a 0xd5a36bc20f0a46 0x2594430836500fa) (w 0x1fdc0a584f90122 0xb3416e82e310ba 0x331443982a305ea 0x8cc36b81bd10da))))) (q (q (q (q (w 0x24636c8003038a 0xdb418a899f10c1 0x36942cc854906ca 0x220a1abc86d10d6) (w 0x2c846e586050d0a 0x3b143b88d8e89f3 0x12bc42a84a88c0b 0x6bc17a82790c72)) (q (w 0x18fc3ba46858546 0x181434288411036 0x158c1b28315133e 0x14742cc85950a92) (w 0x1d1435d87550a42 0x147632982190d7a 0xa8c1fe839305e9 0xd5c27c851d0d46))) (q (q (w 0x1aec35e87550e8a 0x148c55680910432 0x8cc2e7820f0ca6 0x24600181c50db2) (w 0xc540fd80091a31 0xdb40a283af0586 0x197447443579ae2 0x1c2c1ab439391d6)) (q (w 0x87435d86c113ea 0x133c3d18039010a 0x1e7c2f385191d92 0x345439e865317c2) (w 0xc12082330726 0x196439386d919be 0x71434680eb0a46 0x9660488259041e)))) (q (q (q (w 0xe418a83f31e1d 0x1d543a287710a92 0x24e429086bb0d7a 0x9641abc2bf037a) (w 0x71411986d90006 0x96604883930922 0xc36c823306ad 0x2441c981c50922)) (q (w 0x32e46df8d7086af 0x2e0448e43fd899e 0x87435d89f507fa 0xc1198653010a) (w 0x7141208d150e7a 0x24412c8da10726 0xff636c835717c2 0x1f41508a7d12c9))) (q (q (w 0x2b6c7968b0d1b7e 0x2ec428c83131972 0xff401c83f312b2 0x9646d0835717c2) (w 0x24439e87270726 0x24636c81c50466 0x716475865f11cd 0x302212cc5d501dd)) (q (w 0xdb40e2435785ba 0x171c084875a8727 0x127c6a443fd8e56 0x9e416e8e2f0c6a) (w 0x117460482f51c9e 0xd5c3ae44f98312 0x11746718c0886af 0x2440548a988a3b))))))) (q (q (q (q (q (q (w 0x8722ccc09108ba 0x6bc60445d59ad6 0x2d0c609826c8c0b 0x18fe04883930666) (w 0x1aec12c851f19b1 0x23c10e897b0e06 0x160c27c807d1982 0x155c1c9863f0c56)) (q (w 0x126c06b886307fa 0x194c259849f095e 0x133c0e28e850006 0x261c19986050ec2) (w 0x166434c82f90466 0x302422e82f504f2 0x18540f440038122 0x9e40018635038b))) (q (q (w 0x1d8422e8c0905ea 0xccc2cc86990c0a 0x2222001c091130e 0x19e2048c8850cbe) (w 0x194c084831d082a 0x132212cc0d7037a 0x133c4038ee5180a 0x105479484a91972)) (q (w 0x1ff21c9c8e5119a 0x1ca42678773161e 0x228436684150952 0xe4c0de82590516) (w 0x1964329810904a2 0x4a4092425981ae 0x52c73282d5199a 0xc7426787730fee)))) (q (q (q (w 0x21cc430886b0952 0x49606b825910d2 0x1cec2b1840318a1 0x115438a89290262) (w 0x42420a831d0ee6 0x217443b88810952 0x18ec107812510fe 0xd22092c0d70006)) (q (w 0x83c2bc88dd199e 0x2b6212cc0030cb2 0xfcc4ac884f1586 0x49612c8003024a) (w 0x25644bc8a050a2d 0x196412c8125093e 0x96624f8568824b 0xb34159814b1bed))) (q (q (w 0x30bc17a867b0e3a 0x19c455d828d0e32 0x11b439582510c0a 0x96406b83fd0ad2) (w 0x196431d81250122 0x99a092c003041e 0x53c0a681df0cda 0xacc1588cfd0376)) (q (w 0x19ec53182cd0516 0x68418082f50d9e 0x1ac414687190e22 0x94432986711576) (w 0x52c28e8df6829b 0x9b430a8634829f 0x27a451881bd0bfe 0x94417a82cd029e))))) (q (q (q (q (w 0x1174395814d08da 0xf5c077414d87fa 0x5341ab809081df 0x5360928add01ae) (w 0xa8c744801119b5 0x256458581e9164a 0x53e5e989a50cb6 0x196c0a7862b199d)) (q (w 0xfcc0b3414f8952 0x4940a6814f1586 0xb544c041258006 0x1dcc3ec87cf0296) (w 0x53c254863b099e 0x1f9420a87ef0fae 0x49400181d101ae 0x2d1a092c1251412))) (q (q (w 0x87c6a781310466 0x1c5436187091252 0x5360de86530e32 0xa3417a82dd04e1) (w 0x1244329828b0512 0x1e1a0a7c97d024a 0x2b541f985e50f56 0x31ec2678673147e)) (q (w 0x9ec76b41e98666 0x256c6248b0703f2 0x51466081e90c32 0x4240c3818b01ae) (w 0x1af44fa814f0202 0x6bc001820f0d76 0xa3c57583330482 0xe20a7c1250922)))) (q (q (q (w 0x87c03e80850156 0x8cc1208d15029e 0xccc0d7865315d6 0x256c25b40ab824a) (w 0x49428d8bb11542 0x94c345806a829f 0x11fc55d86b10e32 0x63c4ad80d70212)) (q (w 0x32e4042851f101e 0xfcc1ff89fb164a 0x173c0a783c507f2 0x197446d88990006) (w 0x8cc092828f0922 0xeb46f88a7880d7 0x157c23383150202 0x2be42f38513086a))) (q (q (w 0x79452c414f878a 0x1b344888697043a 0x7a63298a790d96 0x28fc23683810d0e) (w 0x1cec042814f0a36 0x203c0fc827b0072 0x18ec0888da11972 0x83c119806b0cb2)) (q (w 0x197446d88990006 0x34541478491052e 0x9740d78aeb024a 0x6d40cd81b300d7) (w 0x12440de82bf0376 0x2aea088cc4b024a 0x194c02381dd0baa 0x1b2c03780b6808f)))))) (q (q (q (q (q (w 0x11c6d08a7903d2 0x4240bc880f031e 0x145c06b846d087e 0xf141fc8af918f6) (w 0x197446d8899035e 0x34541478491052e 0xbdc28c8233024a 0x27ec28c40479896)) (q (w 0x11a05bc5cf010a 0x187a023c19b0222 0x31ec28b80d708da 0x38c2088c491052e) (w 0x1ac088414f8482 0x6bc02382dd1b42 0x6ec0da819b0366 0x12440de82bf051e))) (q (q (w 0x34f2023c14f024a 0x21405b803913f6 0x53c68a804700fa 0x19742e781af024a) (w 0x9042018700808f 0x17842f1870080d7 0x146c1a98ec8816f 0x321430c8aeb0bca)) (q (w 0xb7416241118aba 0x124412282511b42 0x11b406b81090d62 0x12440d7851b147e) (w 0x166c092828f02f3 0x44428f859f1e2e 0x83c02385c9016e 0x6f415f80030366)))) (q (q (q (w 0x11e09280ab0922 0x44428f8f1702f1 0xafc14781b3041e 0x4940558491037a) (w 0x5e605b80030b92 0x5e42cf80b70221 0xafc00181b3041e 0x4940558491037a)) (q (w 0x166c05b8c848223 0xc10781110cb2 0x2ac24881bd057e 0x179c76440b7824a) (w 0xafc2bd895b15d6 0x4460928491037a 0x146c546833b1e5d 0x158457585e71d92))) (q (q (w 0x83c0d981110cb2 0x6f415f857b029e 0x1b6a088c1250922 0x36fc3c982d50d3a) (w 0x146478884cf101a 0x6bc1288aeb0bce 0x225c478828f0922 0x31246d0812511ae)) (q (w 0x66c2bd81110a96 0x6f415f81bb036a 0xc0a78d150922 0x3741594111824a) (w 0x79432081ab0cda 0x8742fe85f903be 0x1c14361867b14c6 0x16c206ec6530e1a))))) (q (q (q (q (w 0xd942af865903f2 0x3741d683ab062a 0x944001820f0a3e 0x321206ec4911b42) (w 0x6cc12e80dd1da2 0x23c40dd81b50336 0x6f415f88d7112e 0x17ac119820f0922)) (q (w 0xfcc6c48039078a 0x53c05581110bd2 0x11c0928003016e 0x2cdc0a28e508073) (w 0x1aec0bf8a4f13ea 0x7dc10e807905ea 0x8cc478865303ba 0x3124536863b05ba))) (q (q (w 0x49424881bd0006 0xe431d82dd1c8a 0x17a41f98af91b12 0x53c08881350bd6) (w 0xc0928047016e 0x146a01cc0ab035e 0xe4199404788da 0xe60928727024a)) (q (w 0x1c9a055c3331dbe 0x371a05bc68d19be 0x35c250861916ee 0x1ca42648409082a) (w 0x9dc6df89eb0db6 0x124466f8ce1059a 0xccc05b8da1029e 0xe415080ab099e)))) (q (q (q (w 0x17942fb40ab8e4e 0x172405bc73d1dba 0xe4001873d0156 0xa46e340ab8666) (w 0x1c9c150813f0286 0x2d14189814f0886 0x371439e80b71dbe 0xc6e28585026a)) (q (w 0x2ae01c83330156 0x2c0148173027d 0x283c063835d0086 0x326c25a85170a36) (w 0xe405582a70966 0x184464b83128053 0x2ae15186a68073 0x9205bc2a30049))) (q (q (w 0x17a2055c0290156 0x19642e4836b1d22 0x105c19182f481bb 0x18cc54d8659041e) (w 0xc01480ab016e 0xa405b8b930223 0x28741b28d00824b 0x26cc4898b5f1c9e)) (q (w 0x314411982bd004a 0x130408481250bde 0x3740888539095a 0x11b430b8a9b01ae) (w 0x1b400186390c66 0x192405580b71c5a 0x31243a540dd8052 0x1c64367828b04a2)))))))) (q (q (q (q (q (q (w 0x6f400186531576 0x2ac05b8e2d00da 0x18ac23680290c92 0x52c0e7411181ba) (w 0xc647278661143a 0x1b3439480810642 0x6f432982510516 0x244a092c0290c92)) (q (w 0x23dc18a81251dfa 0xa2c36589290a8e 0x194c624874b04a2 0x1924716806d037a) (w 0x37401285370ac6 0xc0558029016e 0x44406b8c8f0932 0x44606e862b0a6e))) (q (q (w 0x389c15e80850299 0xfbc20a8c591226 0x14dc036864901ae 0x37418685c908da) (w 0xc05580b71c5a 0x1b5415941258052 0xbcc5a582cd03ba 0x4d600186530bda)) (q (w 0x151c47b84111e31 0x27d43a28b0f0996 0x8cc10f86bb0d7a 0x2043298d35026a) (w 0xa43248251037a 0x1dc1cf40818296 0x244c1bb83e91cb2 0x31243a58c590102)))) (q (q (q (w 0x393c33084ed143a 0x26fc26081070206 0xc342e489a5024a 0x38b403686490006) (w 0x14dc2b180ab016e 0x3743158029004a 0x130203bc1110202 0x323c25680d70212)) (q (w 0xa4324811100ee 0x130203bc0dd0a6e 0xbd40848277027e 0x27a2040c6490202) (w 0x178c17982cd0296 0x83c3a5841704a2 0xa432481bd0006 0x51450e84ca8223))) (q (q (w 0x91435d82c713ea 0x7741b286a50432 0x8cc2f189d90b56 0x198408883231d66) (w 0x2a6c06b80811c9e 0x1dc31a86590c2e 0x1b40de80dd004a 0xc32980b71c5a)) (q (w 0x261c05580290c92 0xe01489ff0052 0x11b424f8abb01ad 0xccc11e85f6804b) (w 0xa63298003003e 0x358c6e3406d896a 0x30242598c9b04ee 0x1b411e823b130e))))) (q (q (q (q (w 0x194c001801f054e 0x71428b406d8052 0xbd413c80290c6a 0x1a6474280ee80ef) (w 0xc00f823d0476 0x2e407b40818ca6 0x1c3417f883f0d16 0x1db41d58d2b09be)) (q (w 0x396c38c40ab831e 0x11b439584bf08a2 0xa44c3849f01ae 0xec0a580ab13ee) (w 0x127c06b810908da 0x2043958029130e 0x2946ba855701a6 0x8ec34c823300fa))) (q (q (w 0xb346718df704ba 0x1dc17a82dd0122 0x8f44c38c0908ba 0x392c3298003003e) (w 0xbd416e8077093e 0x2824604845d19c6 0xc00f823d130e 0xee03680290ca6)) (q (w 0x1b601d845d05f1 0xec0ed8ded0051 0x194c001801f00da 0xa630b8a648007) (w 0x39d477486b71641 0xb3416e88411466 0xee00182330192 0x1464052879b12cd)))) (q (q (q (w 0x20e459783c51b1e 0x39d40ac8ee91642 0x1b606488411466 0x57434480351469) (w 0x2944b3893b0316 0x1b415189f31d9a 0x8cc11d803b05ea 0x1b61eb8e608077)) (q (w 0x3374187831109e1 0xdc51a40778f4a 0x259a040c0a31676 0x32ec368409182b6) (w 0x3c1c69d82308147 0x1bda055c0a3014a 0x1efc1e040818102 0x8f447640b78ab2))) (q (q (w 0xe8407d83c51072 0x2440408e230466 0x2ac478863b11d2 0x131c42c88c68173) (w 0x1c5c3948b35089e 0x2e41df8365127e 0xc5419a88b9082a 0x274711890d016e)) (q (w 0x18ec47885230102 0x3ec04880ab0cb2 0x23a2040c0030742 0x319a048c003183e) (w 0x2b1c118409d8016 0x17f445c8409160e 0x33c3d48a2f0c12 0x196447488f10a42)))))) (q (q (w 0x238c04e82c9198e 0x1e6204ec003048a 0x1bdc12b80ab91b2 0x33c478409d813a) (w 0xe2c04187ca816f 0x80c3218f0d0d6a 0x1dc42c9841b11da 0x14842fe85f9053a)) (q (w 0x23a4517875906da 0x18ec3d4865711e2 0xaac41d88d7112e 0x12404088a9041e) (w 0x838006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,129),(2,8855473049821239558200),(3,15089733908562725388294),(6,15302295687),(8,15302295691),(9,15302295699),(10,657604719695413264),(12,8296332496021207130562548075782162),(15,11677450286),(18,1540367976859639830),(20,75263934278739566395891896),(28,75264709154587800243896501),(29,594279228830384588839187611800),(30,516155),(31,1612347497450889254),(32,7969898747490334834833),(34,7674741834561635860620),(35,15101198425),(37,102265051635847),(40,11693395893230424735572845840942262963305479192610),(43,129660024460957366941220875),(46,792727552393306248),(53,16175079569),(54,34155954825249060334985233),(57,14362001441),(59,123708950937745),(61,6493956555211755569288),(63,12483272767),(64,9150517408498885935224),(65,41709558868375912596481499660343033906),(70,1058460275534078091),(72,74962034432809445953617934),(78,5030607090647572329651077467160696),(81,9224489032378110656632),(85,136351522906232),(91,16643981375),(93,871584748658467005222938746912),(94,4722852930458575421482),(96,1121528263040417945),(97,14026924169),(100,1531967),(103,1024063),(106,16577323062),(107,1753174),(117,9224425982534224330926),(120,123617277268590395438465058),(121,7140022261010309280738903891566624),(122,99516339609744),(124,113808983597131),(125,639039),(126,56826155056903920744022155),(151,1121521666642018508),(152,108202698242195238399959087),(153,579423645832091459789945028634),(158,959382729375531144),(171,1085492869622636697),(172,12080775184),(177,1116978477548396571),(178,4169401058206027333664),(179,137454725931214),(180,174245343505405994484886526460796766388258),(181,32040297801453765893636102),(183,68010047157495888950247560),(186,56826413419416140163268748),(189,125356741959815),(191,1013427026764472460),(193,136901681193018),(204,80273610948643),(209,91819019944070),(210,94018043199622),(211,98416089710726),(212,124804368777350),(213,14905419600110310195234),(214,99515601338502),(216,194620672491619),(220,13208413748962376736809),(225,4722830402015615115326),(228,11678310534),(229,38219666114402621207731180877032571015),(230,15436406918),(232,123709487775768),(233,137451571470490),(234,27717009470),(235,38690238458656204777807927),(237,16175112368),(240,2170465435547780508135207559380998),(245,13355924648406880313355),(246,10994520702001000833034),(247,52174349017582079009859655311515041832),(248,4990044759108370479032292644937870),(252,12483674283),(253,128654538793098),(254,128655344099466),(262,1974447),(264,8892371098751481864399),(265,9150666050929376960608),(267,9150287690828867944476),(269,126455582449809),(283,13577348635934796931113),(287,1085463728873414798),(291,1540145),(294,6369444191570174142607773384761394),(295,21269676336945844846341055246007189518),(301,12081062034),(303,4722848412015541141566),(304,74961665660082299641249820),(305,112443752373287389384835154),(314,75264709150085300128219336),(319,4722929491652777779279),(323,126458401448087),(329,1121528814071767214),(333,1035941172315086919),(334,13356005721448725143631),(335,37783396411920545948631069),(338,9187577554574280925337),(343,132506252443793),(344,1414163272303001642),(346,1414163272302936090),(347,1414162721943142426),(360,16846184619),(365,9076843046386672459942),(371,9150693078025170075814),(372,12766200854577834328090),(374,1117019159747502185),(375,129205166882955),(376,11745337483),(385,1612416773058781282),(386,14794739153262386675778),(395,11745280145),(402,59485062437019639940397353020015870024),(403,103375185313602399407554632),(404,2069053393575331976329668780900358),(405,614092617278932527193330368646),(406,8412557568608946045081),(407,123708951306375),(408,8523422700980582056135),(419,132506252337328),(422,13208332681419164295238),(423,8855450581309045489808),(426,616568497505072731240250622158),(428,136905708150985),(429,14315123814493904764994),(431,75264524597068473464111304),(433,128102769434758),(442,12175328513094859710491),(452,1504253408134668358),(453,21269818405432119328031707900124872718),(454,307042076882487431396084695084),(466,117270416639030957860732957),(468,1504246261309063238),(469,1504246261309063182),(470,1504246261309030414),(471,1504245711217672206),(472,113809789468807),(473,114861530230040104836759632),(477,1026944424595751069),(478,487334531986583714675317283691045404925994),(484,123314603015258981840576578),(487,14429839495),(494,122407908650548009959440401),(496,117269494288329120636485649),(497,1711436585998180381),(499,968360241749172248),(501,1026937277300465809),(504,1914089222441812010),(512,123709555286161),(515,9076838541688271716558),(519,14020088508102268649501),(521,20771641885505120131114351515347992609),(526,118211392782471),(532,75264487703579775886540944),(539,16443400372),(542,9187586566722344648880),(546,73752592532275843088703636),(551,1540279456911474758),(552,1540279456911474710),(553,1540279456911376406),(554,1540278906820018198),(555,136904500019371),(557,9224453029967760015494),(564,4612194957624229470234),(583,1026944424864243865),(585,2434136767347830231678982132613144),(589,1026942225639629000),(593,136903627759817),(596,1121528813669064924),(602,16711549081),(604,102265051529354),(605,516150),(606,1085492868750647503),(609,1121531563521876121),(611,190221686292554),(612,190221686292506),(613,190221686226970),(614,190221015138330),(621,563016481123303486),(625,122408351372412926619615298),(630,15034196124),(631,871556941077111500176368533536),(633,563013731605790780),(634,8265109704713872482328),(635,12987052816778052313120),(637,1126029114626752651),(638,38689574294818503111663663),(644,12987084341976316444752),(645,12987084341976316444704),(646,12987084341976316379168),(647,12987084341976047943712),(648,995409880751382726),(657,1917155),(658,113811198713995),(659,16577749207),(660,14430101639),(662,24832032869),(674,1121523866068074662),(679,499769),(681,38689426653311919024750614),(682,71032029764230423021699239),(694,118209513709706),(698,6125881982250684735367682497757198),(699,13282196222757367775272),(702,1228827),(703,1711436585998450748),(704,1117020816129401039),(705,131957033582792),(707,16510697658),(709,126035239624321693385457746),(710,74961887002959398358605863),(712,2596413379568870830008062401961998),(715,6899893024969324707986),(718,123314123386405015691821122),(720,114860719424489438734409757),(722,1121531562716274869),(723,9224430509774693851271),(729,1112518315006836906),(737,277331515939597768003812868140),(738,3514641),(739,1080947480969535511),(741,15906717917),(742,16108069068),(744,2596457950851410639768457201778750),(745,846818694612989590738297348151),(747,614091105974079552172769075408),(765,11585037196439035723823),(769,4868332949167716103801771494400032),(771,11693407034073954226619233881250253139938935717894),(772,1666390692912095282),(775,4722780854721253335069),(776,1121531561642729653),(777,131949516464240),(784,63145794043468081231188187460934246448),(788,8855446057364291846193),(790,15101296729),(802,7627097172625338603273428251639856),(808,4722830383870988599310),(810,132503768055824),(811,28455206974),(817,136904902664298),(818,36574286124867380446691360),(819,96217603448967),(820,14351864145614343323654),(821,8486466158039661658246),(822,14942159955973048975366),(823,14315123789751604543522),(825,1117025214175879373),(826,14832787602),(827,75264709168105197135397064),(829,3547451),(830,129204361674891),(831,827011653689239581708784320526),(832,127008090284167),(833,3350797),(836,1058448728514551943),(839,1711436585662947388),(841,1414234198319259698),(842,9150639029324163661929),(845,125356406595726),(847,8275540061166663104857540328161305),(848,3350817),(849,15436513382),(852,28992077886),(853,3187043),(854,576524529481269298),(855,12550791307),(858,163425616307353245215308726278),(860,55617118538808251510825103),(863,136904231329888),(865,3547439),(866,1026944424327389391),(867,8633783371911648034922),(868,1035907082286850064),(871,3547447),(872,16644472952),(873,936862535235256395),(878,14429569159),(879,1117010915222438008),(880,3187015),(881,80273610948709),(882,14647165200672710262850),(883,2028448957264014187361744988487686),(884,3318087),(885,14942313105852063088706),(886,1035908187906162790),(887,1080944184179867760),(888,15052993570294320398402),(889,702641815480746012),(890,616566683526024983688425119951),(891,1116972981198831736),(892,129206576603275),(893,1053922586415644778),(894,563003285641347104),(895,3187019),(896,132506252345520),(897,74357461319992925412966534),(899,93696215411453014768295958),(900,3481935),(901,3514703),(903,1126029114627145908),(905,7896134300738774040720),(907,3514711),(910,1121521666641600657),(911,38689574294818503178969150),(912,1058449279075909802),(913,27808503850348464511860761),(914,37783101264010418793480221),(916,3514715),(918,123708951339206),(920,4612231004563995844637),(921,8671005660219421343883),(922,1121531562716233909),(923,15100256345),(924,122408203798455938494070850),(929,4722645732437975711782),(930,3449191),(931,1085496168627699915),(932,113256207982670),(934,247614305056168015007240699910),(935,152463948567078497995445275019153089290274),(937,1085496718114906287),(938,3416427),(939,8634044614224938877063),(940,3481963),(943,4237315833064222388369022851401518292576829506),(944,1121521666642116753),(945,75264524660127115457077455),(947,118207634554904),(948,1121528814071767216),(949,1121520016703504534),(951,117655865303126),(952,1630361895557521450),(953,9187564041576979865757),(955,13872496542762679066649),(956,1080992568462647392),(960,9224453029973129404618),(962,44131105699797614385815567),(964,1040449725315760270),(965,136904633983078),(966,75264524642109966758838415),(967,15234998425),(968,12483674158),(969,1414199006430904349),(971,563016480049315900),(972,15302295731),(974,1058472368820060335),(976,12617949363),(977,74357461329006722341789870),(979,4722929496601989447742),(980,28186771518),(981,104581344635086152886091802),(982,93694961032856553415557145),(983,13356005721448725102671),(987,123709555376284),(1001,684627416971264024),(1007,1058469621383405766),(1016,12322906970383876218897),(1017,963853893275631759),(1018,1108012517295833294),(1021,7932780074412939157537),(1023,1558298802350678045),(1025,9187586566722345009332),(1032,9187564043225576104141),(1035,842253403660337206),(1037,12483723322),(1039,927821796849270862),(1040,235851083235354),(1041,14362771542),(1045,4612122911575868964893),(1046,125903880405126),(1048,75566497644411818020651146),(1050,9076834033689859629262),(1052,4612194984014522073136),(1054,4722911482202070376473),(1056,1474684),(1058,132506520920271),(1060,1130521717258764434),(1061,13892968595),(1062,9076640353613826449550),(1063,8671005660219488985293),(1065,576493741612023834),(1066,8892375604000712237256),(1067,4722848421910810181674),(1073,123708951314577),(1084,9150593984536695742522),(1101,64685131984465558394880050),(1111,13651707586423332159504),(1117,851249057170686014),(1134,135255434240174),(1145,50182900531478451346508692682512392230),(1146,100949475365906288218857546),(1148,125359158403281),(1149,1053956125748215946),(1150,1121531562515243223),(1153,75566534713553545852207242),(1154,9150621011629736509529),(1155,9150666047626010296409),(1156,120958829699220),(1157,3449209),(1158,1035941726299480203),(1159,118210050629785),(1160,3481903),(1162,13577312604388730871887),(1163,1040455773166362759),(1164,1121528813870317752),(1165,137455598354646),(1167,576493741612089370),(1168,4722911482202137542712),(1169,4722803382616404246560),(1170,4722803380417380991008),(1171,8855473062466563088465),(1172,3481959),(1173,4722848424659320815654),(1174,1040445325188653191),(1176,1026940026280878283),(1177,609136323207223069424278429870),(1178,8892398124748231794858),(1179,4612194984016132833342),(1182,1080949679992873053),(1183,28723642430),(1184,10268819591),(1185,6530917588002366939174),(1186,11208343687),(1187,11142315338119512449038),(1189,8855473062466562695215),(1190,1040445325121503367),(1191,10335928343),(1192,1121520012542247048),(1193,4722645736286467702806),(1194,16174743727),(1196,132506252411087),(1197,16779108567),(1198,14429667481),(1199,14429659278),(1200,13624287371),(1201,84672663699510),(1202,32340979549718945017839630),(1203,13892968602),(1204,576493191587774490),(1205,1013428123927216264),(1206,8412728729038313152669),(1207,9150269686871960772624),(1209,1080990361922691111),(1210,3514721),(1211,125909182128248),(1212,132506252411081),(1214,3449143),(1215,16644874357),(1217,3416379),(1220,80273610948732),(1221,1008886590141939808),(1222,837749804301860922),(1223,837755852756664378),(1224,102266930888860),(1225,16644472949),(1226,1040449725382910154),(1227,8264798949191549976654),(1228,13208332681418425950255),(1230,56524071171448703609356424),(1232,75264709150085300463771848),(1233,7822338331537795268742),(1234,1884387),(1235,123708548259985),(1236,3449175),(1238,80273610948662),(1239,8892019777293851410572),(1240,4722830383871055749134),(1243,15532437765679623749654),(1244,1117015867252219958),(1246,3416445),(1248,75264524660125465249964237),(1249,1040450275608486038),(1250,13892821131),(1251,13893066891),(1253,12416393270),(1254,113811266068650),(1255,6936818043812565958802),(1257,11745312907),(1258,10336018579),(1259,12550611091),(1262,102816082477195),(1263,576511335341735962),(1265,113811198787734),(1266,132503299317935),(1267,1932092624492707862),(1269,1414163272303042586),(1270,4722848418612812308542),(1271,3383631),(1272,1026944424327389329),(1273,15101141148),(1274,3416411),(1276,102814606057614),(1278,136347495702621),(1280,15033860192),(1282,74357424403987879972946120),(1283,123708951339183),(1286,1163291),(1287,995414277253963912),(1288,13208413754460270542886),(1289,8670987641421523443850),(1290,1053968771675086944),(1291,136905708314808),(1292,262473514573408822846990909467),(1293,13893157003),(1294,15033663581),(1295,16108069073),(1296,1080977169931051089),(1297,96768768532615),(1298,16617114724944771758837143642447208454),(1299,136353267228750),(1301,221199),(1302,14020088508102268911676),(1303,3449203),(1305,1859764),(1306,8634008580482332213386),(1307,1053956125546889354),(1309,6936818043812565958807),(1310,4464621029226359275576),(1311,1026944424528707788),(1312,41377211416037468693662091008738115606),(1313,563016477834666013),(1314,10537320595),(1315,103916332589212),(1316,4722911475605067776056),(1317,900817241850847366),(1318,132506856521904),(1320,3121529),(1321,8523422706478744264861),(1322,8707921675161204768911),(1323,12080840728),(1325,15302295719),(1326,13872528070708245995576),(1327,1507377),(1328,4722803382616941117472),(1329,3416435),(1331,91277847263391892178780174),(1332,6789090952341408055430),(1333,12550643847),(1335,842270998262947987),(1336,114363102060679),(1337,1666400589724663858),(1338,579425459884903672785565892646),(1339,8633913992245169733770),(1340,1396148323836420118),(1343,9113700496934939041888),(1344,13892763783),(1346,563016479780880440),(1347,1126029114626760843),(1348,1112518315744649355),(1349,111225640025575111036100625),(1351,9150521906047507890285),(1353,136905774252086),(1354,1666385743700254775),(1355,11476877451),(1356,131953744543791),(1357,16712130787),(1358,8633913992245169840270),(1359,4722848401019082522671),(1361,111834272426525270594928690),(1362,8523413693780991524998),(1363,14429937811),(1364,69518621698681120282239015),(1365,5608458770086332391440),(1366,1121528813870399662),(1368,113257818792014),(1370,113809252540462),(1371,13892788359),(1372,9187505493132019638479),(1373,188022394642454),(1374,118209245290641),(1375,14832705692),(1376,74357424376962983069401222),(1377,16175112400),(1378,13577366650333239574576),(1381,4722645736836559159318),(1382,114363102478511),(1383,123709555384531),(1384,9150670557827942711496),(1385,111834493805477350249201714),(1386,1026944424662982860),(1387,2089335797133173826439968242941962),(1388,1121521666642092236),(1389,8412710712440176369806),(1390,16779256023),(1392,1108004270018576531),(1393,1058448728716075162),(1394,13892796561),(1395,38690090731581227435180057),(1396,27918336062),(1397,1482928),(1398,62871522002217068389302406),(1399,7674746338161263214731),(1400,1540287703248658454),(1401,136904970133691),(1403,136352059785368),(1404,1085492869623087313),(1405,1121531562716496084),(1406,10335953035),(1407,27717009467),(1409,14564352146),(1410,1108003719121911954),(1411,135254359793799),(1412,16510541959),(1413,15101264077),(1414,1117016417008984216),(1415,1558296054108479517),(1416,8855446079355061403737),(1417,1204366),(1418,15101296841),(1419,119311374639250),(1420,12618009843415447429145),(1421,136355549880545),(1423,576524530555174974),(1424,15704948842),(1425,4464634545523806371902),(1426,9224435015574619799756),(1427,977398780709625990),(1428,12323478996805851987982),(1429,123709823754385),(1431,37783101309046415067316241),(1432,7708172342585058639872488351555610),(1433,13892722715),(1434,563003285238792254),(1435,1116978477884440669),(1436,247613398214211335395356065798),(1439,13356005721448725102666),(1440,247614305056154502556540813318),(1441,1121530463204991160),(1442,1026944424662892697),(1444,1085496168627806416),(1446,4612122918174683807776),(1447,1558314197057093658),(1448,114363102093451),(1449,1013422628717961364),(1451,74962477695182193261469903),(1452,13892763793),(1453,103365838463119),(1455,8486479672687237652682),(1456,12987070839973862440977),(1459,4169401060405654708286),(1460,136901748301977),(1461,4612231016111887859772),(1462,4722803374368858832922),(1463,8855274904080005603375),(1464,7627077366491404415415201427030088),(1465,7140022261010161706786314215194656),(1466,7140022271288023457899419850735648),(1469,846823530685482184694020366358),(1470,8486511163792654278743),(1471,466993),(1474,74357424381469331744735432),(1475,576493741612130330),(1476,8486466158589753508040),(1477,125355802468505),(1478,4612208498113751253054),(1480,12987016787981905813536),(1482,12322861933837510909966),(1483,1053944579198673062),(1484,9076838540037728886919),(1485,614092617278932528298211213510),(1486,9187586561774341161113),(1487,16644440216),(1490,4103505916690493054526937070523963172245274690),(1491,75264118786712700272099528),(1492,74962034905761082764812440),(1493,96217066496016),(1495,131954013225104),(1496,15101239504),(1497,1126002723126485146),(1498,1053956675907190982),(1499,1080987069696835665),(1500,1040450275608510671),(1501,1121528814205984976),(1502,1228939),(1504,1062978719843836079),(1506,13355827335),(1507,1108004270019068057),(1508,16617114724944771795730637837180223498),(1509,8117522241875204046988),(1510,16175112367),(1511,1026944424528289937),(1512,12349464721),(1513,16779256039),(1516,10268844167),(1517,114852675792886373922201692),(1519,1108004270018027591),(1520,1085496168560730313),(1522,1441853),(1529,188022394642502),(1530,8855274878243026100282),(1532,12323069112615382417487),(1533,1540153),(1535,14228807831),(1536,594278926599015239825683587153),(1537,100953940049993599566864398),(1539,792729753094414482),(1541,106390195037559124419862560),(1542,1163287),(1543,12550561934),(1546,1121531561978298552),(1547,2028456387322359833842423351623686),(1548,247614305093061503154592694290),(1549,203426093613138),(1551,4722848412015541075982),(1552,14429593735),(1553,1117010365533331510),(1554,188431),(1555,1121523865061097589),(1556,2535581007851665260734022372622370),(1558,15200662114420969373776),(1559,131953744789648),(1560,1261591),(1561,221207),(1562,15385161086953331720252),(1563,123314123386405014953541657),(1564,1121531561642492021),(1565,1121531561641943097),(1566,2535600817311215543840439949131810),(1567,619026846055870833118298169406),(1568,3039579),(1569,66498742345067553988214924),(1571,1504261104783188038),(1572,16510705851),(1573,16174776465),(1574,15302295723),(1575,108203325476540737525571663),(1577,1053944579131490446),(1578,222108463186019),(1579,125357010428043),(1580,16174743697),(1581,1630361895557636173),(1583,14020088512500718198876),(1584,75264709150085300463796424),(1585,132505110978665),(1586,1040450275608019079),(1588,9187586557925245223057),(1589,1126002722589589650),(1590,827018303740869996306848407566),(1591,1085492869623152852),(1592,972895731106103431),(1593,1008892084880891931),(1594,65289927305010855409819782),(1595,13577366650333038387277),(1596,262473514573395310948597170186),(1597,1085492869623152855),(1599,135254360334537),(1600,1085496168560591049),(1601,1261583),(1602,1108013067185963182),(1603,1121531563520761913),(1604,9224435015573344477323),(1605,86322065752118),(1607,1121521666105204940),(1609,2028471242300489109506482273075206),(1611,1121531563320475849),(1612,1121531561642238069),(1614,1121531562716496025),(1615,9076811512392046551190),(1616,14429692051),(1617,1116975727226069046),(1618,1612416766616059942),(1619,8523238031402606968974),(1620,1117015863091470423),(1621,11812593806),(1622,96218408689806),(1623,114852675792881974466011165),(1625,2535600816102142132265419658395682),(1626,4722848400468722704410),(1627,136347831410742),(1628,1026944424931295389),(1629,1126002723327918234),(1631,1666400589724794962),(1633,132502896591014),(1634,1474614),(1637,1035924132972314758),(1640,12550643854),(1641,114363102445743),(1642,12322933991431280402446),(1643,102814740168758),(1645,9113750042583590322314),(1646,123709823770769),(1647,12617949337),(1648,12147990681),(1649,12349513885),(1650,12483723327),(1651,12684861494),(1652,4464548965584940433470),(1653,1540297598852866070),(1654,12685107254),(1655,9187491975182284341302),(1656,644076875631173686),(1657,66498447057536491931697290),(1658,11585118287070851620893),(1660,7674777865008324853814),(1661,100949106358957873603928081),(1662,1666395639640449079),(1663,9150638961153368858711),(1666,1013429227600052344),(1667,15975159617400802197518),(1668,1126002722925133963),(1669,8265109701964690702432),(1670,71032804631086303169601739),(1671,98416425255046),(1672,788210208669253766),(1673,70730646787495461475434630),(1676,9076838540037124898950),(1677,1396148323836420134),(1678,4722722307926835838990),(1679,12987016787981905428497),(1680,135255299653752),(1681,1062978720112394410),(1682,29922832695026112912244742),(1683,316946806011882599434980302862),(1684,1108012517093924999),(1686,117657945956491),(1687,1035951066040360999),(1688,9187586566722344992934),(1689,1026944424595808413),(1691,127007553347719),(1692,4237311749011205341691790016695811964542451746),(1694,8412728729037709107342),(1695,576511335677280282),(1696,1049465171377447046),(1697,1585335794821431328),(1698,13893197963),(1699,10537255051),(1701,190221686333514),(1702,1126031864010391722),(1703,12322888959833724805134),(1705,12550643862),(1706,79171347521552),(1707,125356406603951),(1709,14020088512500382474269),(1711,190221350682650),(1712,11745280135),(1713,11745304711),(1714,15101263965),(1715,1053969871657287846),(1716,842269349062525062),(1720,1558304301116940314),(1721,134705275666588),(1723,6936818046562083356826),(1726,12617964804669589348377),(1727,10469777501),(1728,1008891537675518010),(1730,98966449578042),(1731,13355929156955920621615),(1733,927827290380263451),(1734,9150287705671201398812),(1735,13825900622),(1737,136904298914000),(1739,1080966172666945587),(1741,1008908581582118970),(1742,132506722099345),(1743,1035941169227751463),(1745,9150548933144977547322),(1746,128658296299574),(1747,1932103070188691482),(1748,136904499994759),(1749,1008919573410086987),(1750,79172958330896),(1752,1053956125547159690),(1753,8855378519866314449039),(1754,1130522268155568263),(1755,136355549880529),(1757,1117015867252736089),(1758,128651182596171),(1760,9076770979992514510995),(1761,8634085150470546735193),(1762,132506252288153),(1763,68010047175509187612508294),(1766,1414190210337841178),(1767,1080977166776803382),(1768,136349911810141),(1769,8412728728488557338831),(1770,8412728724089973645486),(1771,1053944571010342955),(1772,1108003719926718487),(1773,14832787611),(1774,100949106403997718168330257),(1775,8264843986837359870045),(1776,47153494062834282639663137),(1778,8412526031316053663777),(1779,702645114417979425),(1780,1121521663957401775),(1783,15772115101),(1785,1117019159478525991),(1786,1666385741552508947),(1788,190230343336010),(1789,1026944424864284817),(1790,1130540410768654489),(1791,136905708314840),(1792,106391080512799859534331936),(1793,8634112112688173015079),(1794,91282533492991351870316558),(1795,109412398870107956040917039),(1796,12617900177),(1797,72544183262023819224137770),(1798,188022327394326),(1799,5030631855189759344536764891512864),(1800,1396207697665654839),(1801,16778748061),(1802,123315045737123898500644930),(1803,123617129618052973334986786),(1804,113812004118673),(1805,10537345171),(1806,12654745687981574897686),(1807,11745312913),(1808,1080993118353318058),(1810,74357461319992925412966543),(1811,12618036865563303231567),(1812,10537279627),(1813,132506587619498),(1817,10268778631),(1819,1026944424595398801),(1820,86321931640974),(1822,117570471080877648846643206),(1823,38690090862199910749888537),(1824,9187564043226448634056),(1825,75264524637605818315497672),(1826,137451571470506),(1827,12483690652),(1828,747786514375157155654841786382),(1829,963872585308897422),(1831,16711590045),(1832,190221686333466),(1833,563003285574336574),(1834,1558298802887548957),(1835,1026944424863801489),(1838,13872496542763753201720),(1841,1121528814205984849),(1843,13208332681419566997542),(1845,9187505493132288057501),(1846,1053968770534858922),(1847,1121521666642018461),(1849,12080873500),(1850,16107602032),(1851,1666385744035799095),(1852,1666456662535790647),(1853,128649974784093),(1854,14942159969718018203654),(1855,13208350699117684908079),(1856,6774785364839402055363476773617711),(1857,94909827478753528008081455),(1859,1504261104783187982),(1861,11585118260682303971354),(1862,1126029114828341422),(1863,4722848401019082498074),(1864,9224435015574619824334),(1865,9150422813660022513722),(1867,810733705034997793),(1868,1116976278793887833),(1870,963853891463290969),(1871,98967925956720),(1872,7600761203479598972961),(1873,684626314707836961),(1874,8855139800492855271457),(1875,4722875446807511941168),(1878,14363025559),(1880,1932092074401251350),(1883,7896044216647773003834),(1884,837755303000948879),(1885,113809789468811),(1886,465519862226156918735029543055),(1888,6862873421734660751393),(1889,11142315338119512449051),(1890,16711639221),(1891,8264848490437457002592),(1892,9150598488137800417432),(1893,57491565236875469790014392609678761990),(1894,614090803336724210853124178064),(1895,4612208495364301094974),(1897,837755300987248698),(1898,123157987401824),(1899,927837190817448070),(1900,8486466127797655748697),(1901,1053968769124950074),(1902,1026944424058912921),(1903,1085492869623152793),(1904,100949475365900790123339790),(1905,609136323133382044981679702150),(1906,1035913683047768091),(1908,1080993118353318063),(1909,1008923972597653593),(1910,38690090776630969282052128),(1911,648580475258642513),(1912,91277847448039477437923375),(1913,1117015867252965465),(1914,9150666047630171045977),(1916,100949475365906288218857486),(1917,8855495627750747005067),(1919,8671005660219421368459),(1921,102814740168732),(1922,1080966725309087856),(1923,1116995522328051832),(1924,9150292205975515480184),(1925,24830951459),(1927,74962293200719307437891782),(1928,1026944424058880157),(1930,1630361895893065770),(1933,56826413369869397235277970),(1934,14429659151),(1935,932341339932147846),(1936,2596396037224760788993072257359898),(1937,12322906979729724809230),(1938,995394484165582994),(1939,1396217599444344887),(1941,136901815607472),(1944,14832787606),(1945,14429667463),(1946,7600743172038122463310),(1947,13651153631024781942839),(1948,4612231007314452807742),(1949,38689205292378635322466321),(1950,12987070839973862826016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521674 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dc0418cbb0155 0x20e04e88e3048a 0x164c4f68643163d 0xdb406786570eb2) (w 0xd3412f409d8006 0x1ad435983210dca 0x1d141b6885703da 0x175a055c0030f52)) (q (w 0x24426788c7078a 0x14c0278d71169e 0x105420888b90156 0x16ec2de809d0836) (w 0xa742c988ed0b6a 0x195c42b87290eb2 0x23c4067836d127e 0x20c57188e90a42))) (q (q (w 0xaac46b889711c6 0xc04088a9041e 0xebc1a283288107 0x225c000804f0122) (w 0x61b6858911ae 0xf4403e823f0f95 0x1b9418d825f075e 0x40f686b50d66)) (q (w 0x225c3d785bb11da 0x24fc385820f11ae 0x1dc41b685930406 0x600186570eb2) (w 0x193459b82e10da1 0x23b2027c003059a 0x2ae47885b713ca 0x2cdc0be805919a1)))) (q (q (q (w 0x1bdc05587a7099e 0xb0c368825704de 0x23c400085f3009e 0xaac2c48523122e) (w 0x7543ca80811152 0x105445c84110836 0x600180830a7a 0x13e31d81f30145)) (q (w 0x13c040c09f1e0d 0xf141eb8a8e809f 0xc4748091017a 0x1f411281dd1152) (w 0x1f2c02780a50192 0x3c4459b40a38126 0x23b446388f11902 0x27b41e283d707aa))) (q (q (w 0x28c04180010122 0x32447488d900fa 0x13c05288a90102 0x600180930f96) (w 0x1f4a027c2951851 0x1fc4444081832a 0x8ec25a407f807a 0x24623684508107)) (q (w 0x3a1c2db8c350e09 0xc49f40a38006 0x2de0018ea68157 0x2c7a05cc69511cd) (w 0x2f600184150c02 0xc26e85bf0f4d 0x3be60c83aa81bb 0x207a07bc0850f75))))) (q (q (q (q (w 0x8544a941118f0a 0xc175896904a2 0x1b240428d9e824b 0x5140808124826b) (w 0x49603e81890316 0x185c24f861118d1 0x53e6528636829b 0x142a0b9c0030a1d)) (q (w 0xc31341798006 0x716001862282fb 0x17720e7c0030c49 0xc2ec41e98006) (w 0x7de001864e83db 0x192a101c0030bb5 0xc28642158006 0x89600185088433))) (q (q (w 0x177a11fc0030c99 0xc52e42578006 0x99e0018a6084b3 0x2b9a136c0031595) (w 0xc0ea426f8006 0x9c6001892083ab 0x1aa213dc00316e1 0xc3d4428f8006)) (q (w 0xaf60018ae88567 0x27b215fc0030cad 0xc2d042c78006 0x70e00181c285c3) (w 0x2492179c00315fd 0xc30743198006 0xc8e0018c1e8637 0x2c7a194c0031255)))) (q (q (q (w 0xc49143338006 0xd3600187a68693 0x34721a9c003123d 0xc59843578006) (w 0xdde0018a9e86d7 0x26c21c9c0030e85 0xc3af439f8006 0xfa60018b6c87a3)) (q (w 0x3ca1f7c00310a5 0xc27e40f38006 0xff60018b7287f3 0x2e1a20bc00316e9) (w 0xc05d445d8006 0x12460018a488177 0x162a256c003195d 0xc32844af8006))) (q (q (w 0x130600189de897f 0x392226ec0031a7d 0xc4b444f98006 0x1426001855289fb) (w 0x1c7a285c00310ad 0xc605450d8006 0x144e0018e008a1f 0x1ab228ec00314e9)) (q (w 0xc69345478006 0x154e0018e0e8a97 0x32d21dec0030779 0xc5ed45578006) (w 0x15ee0018e3e8ad3 0x20f22c2c0031135 0xc61f458b8006 0x167e0018e8e8b33)))))) (q (q (q (q (q (w 0x4ca2d0c0031e41 0xc2e841338006 0xe2e001838a8b63 0x5a22c8c0030b21) (w 0xc34f41698006 0x16fe00189428b77 0x93a2e4c0030c0d 0xc79d424f8006)) (q (w 0x9fe001827e8ba3 0x1422eac0031dd9 0xc12f40518006 0x175e001862084bf) (w 0x13ba0ebc00303ad 0xc30144ef8006 0x10f611e843c8007 0x27d44c182e110f5))) (q (q (w 0x232406782bd137a 0x6a411e8ee88bb3 0x7cc0ad815d180e 0x176c65d8a328bb7) (w 0x284a2eec1f30c76 0x14e411e8011139a 0x32ec2ee8bc11dd2 0xf3c31d81f30bb6)) (q (w 0xf5c3858e868bbf 0x1bec40f86ef0156 0x2940648aa7002a 0x62470f807d0132) (w 0x178610685df079e 0x2aa2f1c4d50691 0x179e06784df1b4e 0x1bec78181451312)))) (q (q (q (w 0x57478f881f0bbe 0x177e2f0815b079e 0x36f43e68b951191 0xdac15a45e19156) (w 0xad60a584df05aa 0x11721b5c9b70565 0x7d466545eb85aa 0x11722f6c0090132)) (q (w 0xf4c05b45f3828a 0x180e128826c8bef 0xfc615f852107e1 0x1da2302c6c3051d) (w 0x88e32c8d310446 0x181e42d80cf003d 0x183e44183291101 0x92c2fd82690a8d))) (q (q (w 0xfa134c28f0cf6 0x11ac06b403f8aca 0x102432c8315089a 0x39fc42e444d8202) (w 0x3b1a30fc8831102 0x59443b46219842 0x155a311c88510f6 0x376c232462584a2)) (q (w 0x18ae0c882668c4f 0x21cc542854f0f2d 0x1cc4439463390e2 0x133c43887f710ba) (w 0x52c26e463f8976 0x1f5c31588648c83 0x18fc315c4a7093e 0x1fdc25d846d099e))))) (q (q (q (q (w 0x11b4267862a8c7f 0x11b426786330fee 0xb342da82148c57 0x11b426b82668c93) (w 0x193625d87f70c97 0x21940c884bb0c95 0x129c3eb849f0c97 0x335c4ae44a78fee)) (q (w 0x64c3eb87b91842 0x19363fb864d0322 0x205c177832310d9 0x2a9c03e83c5135a) (w 0x2c2466b81890a32 0x18ac32688650c32 0x31bc43743238976 0x125c4398cb71646))) (q (q (w 0x12ec315846d10d2 0xc8c43584a710e2 0x21bc16686548c57 0xa7c59187970326) (w 0x1fdc2368cb709ca 0x219443988710976 0x129c191886b0c56 0x32ca191c63f053f)) (q (w 0x8540e284e70532 0xb5465b8731150a 0x1fdc236885f102a 0x1e543c188710976) (w 0x21bc439885d05e6 0x12840e8849718de 0x21a4191829f093e 0xc8e3fb864b0533)))) (q (q (q (w 0x272c6788c5910dd 0x8940c987b912be 0xbcc39784d702f2 0xa6443283230fae) (w 0x1fdc236829f10ba 0x1c5c2368aba8533 0x12ec14c80d70156 0x137c2be84dc853f)) (q (w 0x21cc3fb829f0202 0xa6625d829901ae 0x1a4426384d90609 0x8406c810f0b92) (w 0x105455d8bf314e6 0x48c42f881510ce 0x2d141c084a101ae 0x28bc05587290e2e))) (q (q (w 0x32e424788610566 0x7142b78b230962 0x7543c18873196e 0x55c437846d0976) (w 0x12cc43888690532 0xc4c1cc8bca81b3 0x16405f8078821f 0x218205fc177030a)) (q (w 0x322c6af8c171502 0x40408280bf028a 0x1ca422784510042 0x35c05584150e2e) (w 0xc342128497087e 0x12ec236881510ce 0xa6428c80d90fae 0x2aec4d482b28043))))))) (q (q (q (q (q (q (w 0x40408f80d7017f 0x196429385aa82ef 0x18542af4185960e 0x70c05b886b0ac6) (w 0x21b40c280d7096e 0xc400f823912ca 0x62c03e809f005e 0xc4c1cb8931078a)) (q (w 0x21bc6fd87b9162a 0x84362886118de 0x55442e81450a32 0x21a406c8c8b02ee) (w 0xbe23682990976 0x2d4c621827319c5 0xe6406c802f059a 0x2c5443480210626))) (q (q (w 0x8408782990a32 0xa644348b150a32 0x39bc319402181b2 0x21a401084cf11f2) (w 0x8614c84bb08da 0xbda017c5b10389 0x189c4b140d999ce 0x21a447c844706a2)) (q (w 0x84585410f8232 0x33b4170885c82ef 0x6443eb89cb05ea 0x1ca40ea879510ca) (w 0x21cc147867b0156 0x1fdc0bb81858976 0x6160c287f682ef 0x7da139c8691cae)))) (q (q (q (w 0x124430687951966 0xb3426f827103aa 0x205417c82f7051a 0x109443984bb10be) (w 0x21c423682af10de 0x21a43b085171bf6 0x9cc3eb819110ca 0x9740b442998fee)) (q (w 0x21c414c8233198a 0x1d84212886f078a 0x21946fd82af0a32 0x205413987d70322) (w 0x21cc25d886910be 0x2d1428b42738fee 0x63c0c987d710ca 0x1fdc43482730f72))) (q (q (w 0x31c4a8427382ee 0x272c0a14299896a 0x22ec17b40c7818e 0x110c14c8871018e) (w 0x12ec76e8b450626 0x21cc43489a7099e 0xbe409c80d0818f 0x182c1e4816881a3)) (q (w 0x97466f82cd047e 0x8cc1208cc510de 0x754438879501a2 0xe541ce8b0b0966) (w 0x1dc3508861018e 0x20544338123032e 0x133c43984bb10be 0x2a40c284ff04e6))))) (q (q (q (q (w 0x3465758cc4818f 0x10945d883c502d1 0x12ec42f881509e2 0x5dc0c2827310e6) (w 0x974120886f0466 0x4e643880d1198a 0x53476280c51c95 0x3446628139025e)) (q (w 0x61443480c702ee 0x10c0618940818f 0xa9c28d8a0f06ba 0x12ec26e40d18966) (w 0x257c267814501ae 0x31c3dc818f0fae 0x4e63fb82730312 0x5360c280210a35))) (q (q (w 0x4e406189cb141d 0x1f5c434814d11f2 0x9cc06387b9031e 0x23c4d640c38fee) (w 0x339c17a40c78112 0x5364e580c30273 0x2fa0b4c3590775 0x30a0bbc0d71846)) (q (w 0x8471b40d981b2 0x31fc6118a84830b 0x32e42748dd501aa 0x12ec43485170a36) (w 0xa3406c814d10e6 0xb8c17a82a310e2 0x3660108cc50186 0x364432848b1509)))) (q (q (q (w 0xbd414682a310e2 0x30c43984bb05c6 0x30e662814d0fae 0x145a06cc8690309) (w 0xfb451f414d9ba6 0x5360a68cb909d6 0x404645811f02ed 0x12ec03e818b0312)) (q (w 0x114408285c882ef 0x308c18f854b0e9a 0x217c40a886701ae 0xeb41d587170fae) (w 0x41625d80ab0e16 0x31fc4d286590f01 0xeac1b2810514a6 0x12ec055870b1652))) (q (q (w 0xd0c1e280d90f72 0x13a457c886f10e6 0x145c65c83ed10c2 0x4160bb851b10d2) (w 0x358c1788e391359 0x5de03e80851086 0x137453980db0b91 0xeb42a5831f082a)) (q (w 0x43c06b81770756 0xacc082870b145e 0xfb443788610156 0x13a41e28af90686) (w 0x146c43984cf1972 0x217c40a88670a2e 0x3643dc84bb10d2 0x152a06dc02110e2)))))) (q (q (q (q (q (w 0x21bc4358843010a 0x2a4c30a80d519de 0x145c0b484e90ee6 0x1ee406d8e6f0042) (w 0x35643480d90976 0x3667378ab91a65 0xd2206dc6430691 0xe7a082c87b1b36)) (q (w 0x1f41cf410f810a 0x5de77888c082d3 0x7820c2c4150a8d 0x1dc40dc83290642) (w 0x65e1758521037a 0x2342139c3d90449 0x346214cc01f0c4a 0xa7e30c80090662))) (q (q (w 0x2fa157cec110f5 0xd84231412b8256 0x262a022c0cb008a 0x32e36e818b0ff6) (w 0x22fc3f281950f85 0xcc608e8d0a8647 0x4ae084812b04d9 0x1f043f0818f1001)) (q (w 0x64c739435d9bce 0x64c3dd436182b2 0x120c1e843958ff2 0x1e5410c81791722) (w 0x1d4413d43998e5e 0xe7606186fc84f7 0xeee20684310665 0x219425d86fd10e5)))) (q (q (q (w 0x86061846d0042 0xe76439839d10c9 0x1bea1e4c5d91001 0x27e40d143d98bce) (w 0x10c6064807e87db 0x17da21fc2eb0975 0x9042d28ea50ac6 0xa8c57582f50466)) (q (w 0x22141ca87248887 0x129e44487f910ee 0x9842a3846d1931 0x202c407825116ce) (w 0x105432087f70ffa 0x12de08480be84c3 0x1804542827d0a8d 0x1fbc3f68415017e))) (q (q (w 0x12dc1ce44bb8fae 0x28bc159439d8976 0x936128824c8977 0x387226cc1f30a45) (w 0x11b40108abb04a2 0x27c0e3823089cf 0x157e4fa82bc89d7 0x169643d8eb70c45)) (q (w 0x174a2d5caab0f81 0x16c638b897502f2 0x231a2e4c4151631 0xdb440f45d993fa) (w 0x5140ad8d5f0df6 0x3ac4055455f8abe 0x253426c8b988bef 0x359c30a8db689b3))))) (q (q (q (q (w 0x71c26c823d03e6 0x24b469b894d0672 0xce44258f1e8673 0x36ec11243398d5e) (w 0x18547058bb7143a 0x1cbc0f881dd0076 0x7540e384eb1ac6 0x35c35785230abe)) (q (w 0x62c064823d0476 0x176a01dc18902aa 0x6240c5803b0d12 0x303c090403b8672) (w 0xfb411781c7194e 0xec357822f038e 0x2c844c980a28077 0x101c77483d70c2a))) (q (q (w 0x28cc42081591cea 0x1f419c8d571b1e 0xb74166820d0126 0xf5c41c8b208147) (w 0x56473a80c91dd2 0x8cc4208d8f1466 0x24c19c82dd0146 0x3912051c03b041a)) (q (w 0x177429141c78cb2 0x1c0c11382f683e3 0x71a0f8c09f03e2 0xec05181f116b6) (w 0x1fc01dc6070672 0x263c76984c080ff 0x358c0a28889082a 0xb344f580208147)))) (q (q (q (w 0x196415382f50c6a 0x23c4745880c838f 0x37420e3c1c710e2 0x1ca47288a1d0986) (w 0x71e32c81c70db6 0x7c617a82791321 0x7c415082a70da1 0x290c73941c7838e)) (q (w 0x89e15089cb1082 0x371c50e82610791 0x1554534810109ce 0x19f40fa80670366) (w 0x9dc53480e502be 0x2f4417a89551322 0x19640e3822705f2 0x19e3c88d63028a))) (q (q (w 0x54c70d8f1f1dc5 0x358c32c80670f1e 0x35c3c8807f0146 0x137c72840678076) (w 0x1374323854680ff 0x28e128841508ba 0x71e51689bd0579 0x9440a28bb310fd)) (q (w 0x10c413684dd048a 0xc3c2788869099e 0x1f9408485170622 0x185c06b8659054e) (w 0x14dc31c828d10d2 0x32467242278a76 0x12dc3f24261835e 0x984113846d0966)))))))) (q (q (q (q (q (q (q (w 0x89e30b80d710d2 0x166453982ad10fd 0xb34517841509ba 0x19644c987970566) (w 0x6bc420822711b2 0x2fec13842ad899e 0x39721f6c22711b2 0x101e11388d917f6)) (q (w 0x228411e810f003d 0x100c42282330f86 0x101c46a8ad103b6 0x1e5c15982cd1216) (w 0x186443486a31326 0x14e418582ad1162 0x6bc420822711b2 0xec43f42ad899e))) (q (q (w 0x89c223861b19fa 0x28bc4c9820f080f 0x130e11381af0566 0x20121f6c62d07d9) (w 0x234426f8e8d05be 0xfb4166857f16d6 0x210446c86590986 0x26f41138993055a)) (q (w 0x2c8a1f6c1af057a 0x22c430c86a30c5a 0x23640d7899307da 0xab643482ad044e) (w 0x2c9420387f111a1 0xafc51787091326 0x196418785350566 0x1f0c1e281af044e)))) (q (q (q (w 0x14e429b85e90806 0xab446a88451142 0x177c00f43ed90d2 0x59e32c8166880f) (w 0x94443f8197080d 0xccc2fc80df0492 0x1d540b388d10a42 0xacc15e8745145e)) (q (w 0x186443486a31326 0x211445083ed1162 0x14ac0d782ad11aa 0x33c11388d9111e) (w 0x394a06fc1af1082 0x196429a870f06ca 0x6bc42080df117e 0x37c2f188be82cf))) (q (q (w 0x89e0d781979082 0xd941e98b891141 0x59c4688521167e 0x37c45f830b11aa) (w 0x1d5441186a31082 0x59e1e281af057a 0x185c11383c51586 0x99402742278c2a)) (q (w 0x120472e857f1d9e 0x2c8c48589bd0a02 0x20a44c982b3057a 0x23640d78841111e) (w 0xf1456188d507be 0x6bc35180df117e 0x3bcc37e404f844e 0x37c45f804f0c32))))) (q (q (q (q (w 0x21a411381af1082 0x1a3a027c1af032e 0x9c44de8bfb059a 0x18644c98ef3057a) (w 0x6bc42080df117e 0xa620cbc61b11b2 0x358c43f8145164a 0x14d4487895d156e)) (q (w 0x1f9432c8539061e 0x21a4159890b0eee 0x264c06f88bf11b2 0x268a113c1af032e) (w 0x257c4ae822700be 0xc44187830b1942 0xacc48587770fca 0x37c45f88d910d2))) (q (q (w 0x89e0cb81af1326 0x2f640448d851059 0x1cc44af8119030e 0x89c402836109ca) (w 0xacc48587770fca 0x23640cb88691326 0x6bc42080df117e 0x59c1124197809e)) (q (w 0x20141b084e518b2 0x13c42080df117e 0x75439786170c2a 0xa9c31c846d035e) (w 0x13e29d8537032e 0x7742d6860911a1 0x2da443f82510562 0xa9c17a82cd009e)))) (q (q (q (w 0x1a8c32c85390a6a 0x21a430b88230c2a 0xacc517828f0cf6 0x2fa027c1af032e) (w 0x13c3f2810908f2 0x65c30b882310d2 0x98406f88bf035e 0x23646828afa809f)) (q (w 0x13c29b8311061e 0x59e02788fc81bf 0x2f1a0cbc97f1cb9 0x13c69042278942) (w 0x9c626a884084cb 0xf942708cb304ad 0x1e5c5b5821503de 0xbd45e882cd0f86))) (q (q (w 0x348430082950522 0x223c414852b051a 0x21a41288841009e 0x21fc17987950eca) (w 0x6bc672828f0cf6 0x6bc13841ef841e 0xc8c5ac88a0842b 0xa9c23686fd16ce)) (q (w 0x40427f8dff142e 0x21a40f78a79042a 0x21fc672828f0d9e 0x85602781af1082) (w 0x1a8c10a819711b1 0x7bc68d81b30ab6 0x21a402785370a6a 0x1b3c43f82f30f06)))))) (q (q (q (q (q (w 0x65e0d78ce5051e 0x3484508844d14e5 0x6f468d828b051a 0x65c00f8c850d46) (w 0x210402785370a6a 0x1b3c43f886904a2 0xacc5178745051e 0xa2a0cbc1af19ca)) (q (w 0x1a8c0de839f184a 0x2f34119801f190a 0x1b3c0cb88d503b6 0x21fc6728251051e) (w 0x21a402785370a6a 0x16fc4e74197835e 0x6f416f815513ae 0x178c35183610646))) (q (q (w 0xf14120801f190a 0x14d42f481db179a 0x21a402785390a6e 0x21040cb80cf09fe) (w 0x386445041ef835e 0x1bf45b383231d2e 0x37fc50b82a708da 0x7bc46a8b8d1326)) (q (w 0x18ec46880cf09aa 0x210427f804f032e 0x57457e40cf835e 0x33c027865a832f) (w 0x7be119839e819f 0x85614682cd0499 0x29e2126c04f11b9 0xe7a138c45d0a9e)))) (q (q (q (w 0x1b3c0928d1b16fe 0x1a8c0de8261051e 0x21a40d7820f049a 0xa343d687e4824b) (w 0x37c13289771046 0x21fc62488d1007e 0x1b3c3a281bd024a 0x93414782b30d46)) (q (w 0x21a402781af041e 0x22fc42288d504c2 0xce473640df819e 0x14e429a8bc10582) (w 0x7c4b3804f0cb6 0x9c2092c26101be 0x514434828f0d9e 0x2940c5810112ce))) (q (q (w 0x21fc13080df003e 0x42441140df824a 0xa34154828902ce 0x22fc1308869035e) (w 0xe7a092c7e5019e 0x159450880b7074e 0x1d140de826514be 0x228400f88690566)) (q (w 0x22c2126c26101be 0x28440988315193e 0xa244bb81010aca 0x1d14126828d024a) (w 0x13c14782b30d9e 0x21a40de80df1142 0x33c45f8261003e 0x8cc08787c2824b))))) (q (q (q (q (w 0x14dc2f481db0806 0x33c45f88690a72 0x49446a80df1142 0x2332087c261003e) (w 0x14d429b810f190a 0x1284154410f809e 0xf140ac851b17a2 0xc5438483ad19aa)) (q (w 0x2f342ac82bf11aa 0x13c29b8535035e 0x43c06f88a104c2 0x49606788bf02ce) (w 0x8a403d82df03f9 0x1ee087823b1c12 0x146c4f7846d1859 0x1f0c20283d719aa))) (q (q (w 0xdc018802b00f6 0xc2c18a833f0012 0x15942e78589061e 0x33c45f816711b2) (w 0x37c45081250d46 0x754616402b835e 0x10141eb851b08da 0x984187830b0f86)) (q (w 0x33c45f816711b2 0x1ee2e780df1142 0x268c045805d0459 0x327c08a811b026e) (w 0x1ec5e8823b0552 0xc3c18585650056 0x2364087804f0622 0x1a8c06788bf02ce)))) (q (q (q (w 0x43a015c1af024a 0xac46a405d979a 0x12845c2402b80ba 0xb342048af7024a) (w 0x9444c981d70a8e 0x23445e0884110fe 0xc2c29a81af0056 0x984434804f0a72)) (q (w 0x22fc0b388d9021e 0x3c74015c0df019e 0x6242f9887e80f7 0x1ec57b82cd0bbe) (w 0x59c0878869035e 0xac03e80cf117e 0x37c02787f48057 0x40418b404f8056))) (q (q (w 0x56428d846d08a6 0x43c02e88d51dc2 0xf1418e82b31352 0x208c02786a31a9e) (w 0xafc38488a1035e 0xac06788bf04c2 0x11b4284407b81be 0x10140c5851b0202)) (q (w 0x22fc130830f0616 0x208c06f88a1019e 0x6bc02786a30056 0x17603d807d00ba) (w 0x228418b810115e1 0xac15989a91046 0x13c351826101be 0xae087805d035e))))))) (q (q (q (q (q (q (w 0x3ab2027c56304ad 0x3bac478405d88be 0xc3421a8cf280f7 0x33e33a85148117) (w 0x286a06fc11f1d59 0x10cc567410f88be 0x146a08ac02b0d8a 0x33a08dc0e9162e)) (q (w 0x46c08a80e908b2 0x135c68f40cf822a 0x219443787b90fee 0xc346a2837e822b) (w 0x2cd44c4411b97fe 0x47c08d837b0662 0x10241d080fb1d5a 0x46e1b280cf01d2))) (q (q (w 0xd22092c1191d59 0x265c1e28cf31bbe 0xee404a81810136 0xc3421c84350786) (w 0x1742118421023e 0x3a41d080fb0236 0x10e4045405d819e 0x6043fd8de5083e)) (q (w 0x33c4c5805d012a 0x22e01580e9035a 0xe8407d836b1319 0x55408c8e968237) (w 0x22c08d81890846 0x6b4067898b0202 0x7c02e80c3037a 0xe8407d80e91e3e)))) (q (q (q (w 0x1bb4552842280bb 0x3a40d48f1f00ba 0x43c696405d81be 0xca202ec12500ba) (w 0x1bb437d808b837a 0x2e2c78d40cf935a 0x315a06fc02b05be 0x181427c40e98056)) (q (w 0xac00f8523053e 0x43e0158bce81f7 0xe4c14781351a0d 0x49621f839c8237) (w 0x1b1209ac02b0625 0xac56a41378056 0x6be0158b9a82cf 0x2b620edc02b15f1))) (q (q (w 0xac5a241fd8056 0x4e01580128453 0x32008c02b0021 0xac647400d8056) (w 0x9860158c7a849b 0x23e2132c02b18dd 0xac55c42718056 0xa7e01587988533)) (q (w 0x12f2156c02b13e1 0xac24d430b8056 0xc460158da8861f 0x39aa189c02b0d35) (w 0xac72b43238056 0xcfe0158e6e8673 0x34321b0c02b1899 0xac4b6436b8056))))) (q (q (q (q (w 0xfb60158cb8873b 0x55a203c02b1bd1 0xac56d41578056 0x108e0158a3e883f) (w 0xfaa219c02b0ea5 0xac52d43eb8056 0x10e60158932886b 0x2e720bdc02b02f5)) (q (w 0xac42a443f8056 0x11660158762889b 0x270222fc02b0e39 0xac69e449b8056) (w 0x130e0158e40897b 0xcb226cc02b0f45 0xac401432d8056 0x139e0158f1089c3))) (q (q (w 0x115a247c02b091d 0xac25444578056 0x14060158ede8953 0x294a01cc02b0071) (w 0xac09745158056 0x14ae01586f4825f 0x3b7229ac02b0ee5 0xac0a645378056)) (q (w 0xae01580d8829b 0xc3418383ed04c9 0x1f4506862481b3 0x79c14786c3043a) (w 0x230c119823d003e 0x99643d8865007a 0x167a183c1090e0d 0x2802186c2cd028a)))) (q (q (q (w 0x19fa132c26515d6 0x1f404985399b56 0xf446180ab0e16 0x29e229dc89d10f6) (w 0x2a722acc18b0202 0xf4159897d1c22 0x36c22adc86510f6 0x28740998a81006a)) (q (w 0x3240aa815d1b02 0x14ea2afc1450556 0x9942ad88c5014a 0x14ec462455b8abe) (w 0x14ee2ad896704ca 0x2ac462870b0a71 0x24c29d80c9041a 0x259c44e88c300fa))) (q (q (w 0xf430145398ab6 0x156c29c81888a77 0x156e1b28acc8a73 0xbd411982cd0bad) (w 0x1e542afc28d05f2 0x23143bc81d50eca 0x166629c88c71192 0x167e01e80c910f5)) (q (w 0x16662cf820d0b31 0x2d0c31c82870315 0x158c052827919a6 0x80c5db8a01078a) (w 0xbd4119823b1072 0x7543b2859905f2 0x83446287790b3e 0x230c29c828d1192)))))) (q (q (q (q (q (w 0xe8c0868452850f 0xf3426084cb0e9a 0x2ac39487170a0a 0x3be07783ac8747) (w 0x14e617f8301197d 0xbac2ccc2b3145e 0x167c10688468b3f 0x834556459f9132)) (q (w 0x225c2c485230b7f 0x1744e1459f8b3e 0x204412685d79772 0x8f4203843c8bb7) (w 0xbfc1808a94887b 0x17ce01e85dd8976 0x1c4453185391131 0xbfc17d846d089e))) (q (q (w 0x145a301c88b112e 0x113c23b888d1bf2 0x14e43bd87170e52 0x225c44586031132) (w 0x21d431d8af312b6 0xbfc17e82fb0be6 0x17ba227c59f1126 0x7cc5e08935047a)) (q (w 0x113c4d285dd10ea 0x167e2ee88748a73 0x26945e085e50f39 0x14e622785390b3e) (w 0x6f42a48929057d 0xc0417d8539108e 0x211a29cc44f1122 0xf417588750866)))) (q (q (q (w 0xbac04544338a72 0x10cc449820d108e 0x22e17d844f1122 0xbee18082fb1331) (w 0x2cfc4488af31125 0x225c3a2875905f6 0xbf42cc82b3057e 0x22c44a82eb0602)) (q (w 0x177217dc8471132 0xbec43a884705d6 0xbee2f9887485d7 0xf601e80c910e9) (w 0x51426640c98156 0x10ce17f82fd15c6 0xafc3ac8b3f1131 0xc0417e84331126))) (q (q (w 0x1ca401e808b112a 0x17f2045c2eb0192 0xc0404582450976 0xf617d803d05fe) (w 0x217a045c7df02cd 0xdac4ca403d807a 0x2fc2ff8c868193 0x2622175c54704da)) (q (w 0xc4a17dc11f023a 0x68a0f9c1f31976 0x2ac416d89c51842 0x2d9c2b186191942) (w 0x184c6d68491000a 0x15ec25b82970ede 0xb6e0ca80c30916 0x104c14a8d39005d))))) (q (q (q (q (w 0x1e5c26d82cf0186 0x1fbc3e887eb0c02 0x1e0c3ca82db0fb2 0x3c22017c03d03aa) (w 0x35c16dcca11842 0x1f2c06182510256 0xbc44387ed032a 0x99c77788ee805f)) (q (w 0x75439781730dfa 0x2c441f285aa8257 0x754397812b0a26 0xbf6595816682e7) (w 0x1b9a17fc3c50da5 0x131c266804d0712 0x11ec2388b3906ae 0x136218803d082a))) (q (q (w 0xebc2668e3d0e35 0xc0601e8b39092a 0x66c0d08e67105d 0x104e5be88b286d7) (w 0x10ce21885d51151 0xa3a227c4310155 0x10c40ea44718862 0xc66218831888f7)) (q (w 0x23224ac03d1791 0x10c4136408d87d6 0xfae218882a84db 0x10c4194828308a9) (w 0xaf621882bc8507 0x1fac4628b110ba1 0x12ee1508e7488ab 0x3ba258c4b107d9)))) (q (q (q (w 0x133621880ab0e16 0x1372133c43104cd 0x12ec17a44dd8862 0x22140a2845d059a) (w 0x21bc4ea800b1e0a 0x24f475281788a73 0x22dc58880028a93 0x14e43f587c9031e)) (q (w 0x24428b40039016 0x1c8c36684cf0e2e 0x1322048c41514f2 0x1c5c39480251aca) (w 0x23b416689eb0db6 0x244146829705ea 0x24620a886f0296 0x3284405879311dd))) (q (q (w 0x21bc147867b04a2 0x24400145998862 0x22dc40585c716b2 0x291429c87eb0b32) (w 0x1b3c53c886e8007 0x5ca048c431051e 0x23b401588c5032a 0x2b943e48091052e)) (q (w 0x21bc08e88b70fd6 0x14e4001810101ca 0x93c00f40918862 0x52c25c884b00fa) (w 0x234c00780911016 0xc43781010556 0x2dea001c431007a 0x22dc2e380ab0e2e))))))))) (q (q (q (q (q (q (q (q (w 0x23b22ccc4310123 0x1fac2cc845f19d6 0x22dc2e380ab0e2e 0x166621885391942) (w 0x2fa22ac43108a9 0xf1419f459f8862 0x11fc23988ed099a 0x11540c4807d0b3e)) (q (w 0x22dc2e385990f92 0x234c41b80d31942 0xc45385390fd6 0xb84477400382a2) (w 0x2ac3ca867b0e52 0xc40581d5051e 0x2a9c44240038862 0x10c429c80910006))) (q (q (w 0x10c40de83068123 0x163c011822082a3 0xe1c3788c79000e 0x28ea011c03d0862) (w 0x8c0fb82cd08ae 0xf146d980ef003e 0x131c28d8b0b1d8a 0x11f40a488ed0bee)) (q (w 0x33ac20a846d08e6 0x1c5c3948abb00fe 0x2ac3ca86c30e16 0x22dc26f81d5051e) (w 0x1f4553810111de 0x34c0c4818713e6 0x14e43f588d3106e 0x244001888502b6)))) (q (q (q (w 0x229a00fc4311016 0x145c1e2832301de 0x11b423988ed0a36 0x20dc06980bf19d6) (w 0x40429c87eb11a6 0x47445b8cd100fa 0x2ac38b870b1aa6 0xc4428091003e)) (q (w 0x12c424740038862 0x145c2748136803f 0x87a00fc01f0a36 0x10c410e40238862) (w 0x2ae21882208123 0xa1205fc4310511 0x10c414540ef8862 0x78601e81e083ab))) (q (q (w 0x2a1210ec4311669 0x10c437e421f8862 0x9be218826e8443 0xaca142c43116cd) (w 0x10c415f42898862 0xa3e21882c68517 0x19b2159c03d0e71 0xf400342bf807a)) (q (w 0xb1e01e8ba4800f 0x1baa182c03d0609 0xf43784323807a 0x115601e8668870f) (w 0x30a200cc03d0031 0x10c40e144b1807a 0x133601e8c3c8387 0x2b5a29cc4311481))))) (q (q (q (q (w 0x10c449b458f807a 0xca621883288b33 0xd22199c4310665 0xf42e143498862) (w 0x138e01e84e28b87 0x1e5a1a6c4310699 0xf470a45c78862 0x17762188b2e8ba3)) (q (w 0xe321abc43106ad 0x10c45a6438d807a 0xe4e21883928bdf 0xf42279c43109e5) (w 0x10c41f443d1807a 0x17ce01e8e7c87d3 0x28f2002c4310009 0x10c45c646038862))) (q (q (w 0x124621884908c0b 0x5921eec03d07b9 0x10c426041658862 0x184e2188ce88983) (w 0x15d2315c03d186d 0x10c426d45758862 0x1426218850889b7 0x1672249c03d0925)) (q (w 0xf41f0459d807a 0x142e218850a87c3 0x23ca286c4310a19 0x10c428e462d8862) (w 0x151e21885468a3b 0x154a2a5c4310a95 0x10c42bd45538862 0x161621885848af7)))) (q (q (q (w 0x4ca2d0c03d0b41 0xf41c541338862 0x10c4767438b8862 0x164621885908c67) (w 0x16ee01e84310b75 0x2da31fc4311e71 0x10c410b40b78862 0xf4218824e842f)) (q (w 0x191e2188724849f 0x3720ebc43103ad 0x10c402840dd8862 0xf41ad4051807a) (w 0x97e218825e86b7 0x175205ec4310179 0x10c45b545d58862 0x33e21880ce8c97))) (q (q (w 0x110a08dc4310235 0x10c42d244438862 0x3ee21880fa8b4b 0x1cc2253c431094d) (w 0xf41cc464d8862 0xe6621885f6807b 0x178a2fbc4310c45 0x10c432045e38862)) (q (w 0x71e21881c68c47 0x299a1f8c43107e1 0x10c430746418862 0x9a621882688c1f) (w 0x41225bc431096d 0x10c406d41058862 0x28e21880a281b7 0xc1a1ddc4310775)))))) (q (q (q (q (q (w 0x10c41d143078862 0xbae21882ea8747 0x4aa017c431005d 0x10c40b9412b8862) (w 0x616218818482e7 0x7ca218c6151a61 0x185427041f38c76 0x10f630a843c89c3)) (q (w 0x12a2295c3f30a55 0x29c467c45358a6a 0x174e2e988ac8c9f 0x16c2007c00f01f9) (w 0x9542ab40fd888e 0x219468f87b88b63 0x1b0c238465190de 0x641c4859c8ca7))) (q (q (w 0x1d42225c10b0896 0x7642dc85770646 0x279a0ecc25703d2 0x15ec136844f0bea) (w 0x113a2bbc2970212 0x1564444459d8e2e 0x26443989d302ba 0x11722acc28912fa)) (q (w 0xa3417a85b9859a 0x21cc44481450ab2 0x1794748455982ba 0xdc40f545e587e6) (w 0xb4c6e681f683d7 0x1f140ca87e68beb 0x20604080148cab 0x2e7a32bc3a30c7d)))) (q (q (q (w 0xf543d8865d8482 0x1fac2278975044a 0x197e3f784d5050a 0x3c7a330c23d173d) (w 0xb8c0ac4669928a 0x19b62378b3882b3 0xac40c482cd16b5 0x77427e8251028a)) (q (w 0x19d66cb886e8ce3 0xf1c1d583850691 0x7a21c2c44f0e16 0x135426d41e9871a) (w 0xeae26a85c6871b 0x308440f82850ddd 0x32841128a211c52 0x308426a8988878f))) (q (q (w 0x19e66508d551c52 0x1f2c6d6848b0af5 0x15ee300857a8cff 0x38a416d89890916) (w 0x30c650867f1842 0x87c40742db832a 0xb6c6c6880d052e 0x14ea16dc0c30322)) (q (w 0x1fec540467f852e 0x49c0ea4685802a 0x181a093c2511a36 0x1b3c093468797a2) (w 0x153c136468b88e2 0x5142a7c25108ba 0x624348c1010d1b 0x1a1234ac09516b2))))) (q (q (q (q (w 0x1a166f38ca1138a 0x624781898f0ff1 0x1a1404a8c210d2a 0x1a160c881950186) (w 0x1a5e3fc8ec51d2d 0xd8440d81550b2d 0x64434b8e4f1942 0x158c05b459785b6)) (q (w 0xe7c1e9878b190a 0x393c51982331d3e 0xa3429d46978c0e 0x40403e869705f2) (w 0x185c0c381891c3e 0x4a462583c68d2f 0x30c22e854f059a 0x51433c847b0e5e))) (q (q (w 0x30c7278d8f0d2e 0xb6c2cb8685032a 0x185c2218e728253 0x6443428ea105b6) (w 0x351c3fd41298252 0x56400743c78316 0x185c583808100be 0x379c1e38ca11c9e)) (q (w 0x4a60ca82db0252 0x56627f84f51bcd 0x317c0178def0fd1 0x1fb423d87950b9e) (w 0xe7c3a7402f8fde 0x73c30384870046 0x8cc11e825d043e 0xbd417b8af7051a)))) (q (q (q (w 0xb34105802f0fd6 0x3a8c30085c7071a 0x1f443f187ed0fde 0x11c4361847b0f06) (w 0x3a4007402f8186 0x393c583808100be 0x1f4650802f0c2e 0x4a40ac83e7078e)) (q (w 0x2060e887e0805f 0x262a094cca10c41 0x32844e283311502 0x82e30c8b0682b3) (w 0x181c1058d2f0d15 0x21ec4c580cb013e 0x204061815502a6 0x32e01781291942))) (q (q (w 0xa5c105c6bf118d 0x204061887b0a76 0xbc06581870202 0xb7c0ba89ce85b7) (w 0xcc4030805905b6 0x328406581870312 0x2bf44c540cb805e 0x30841558aa71b02)) (q (w 0x31cc2f5880082eb 0xbc06188c910f6 0x20040c787c102ea 0x32e01780810196) (w 0x17e422a85330cdd 0x67412881df03ca 0x221c2bd888885b7 0x79469282da871b))))))) (q (q (q (q (q (q (w 0x6ec0da838d03be 0x1b0c51780910046 0x11c4144825d08da 0x8cc06280130a36) (w 0x34c076876b1c8e 0x12e40af807d0302 0xbc04080c3021e 0x127c01441b58196)) (q (w 0xbd417c86f7018a 0x944136828d052e 0x624080811d131a 0x20406181b5030e) (w 0xa661080cb005e 0x1bda062c56d030d 0x15fc37686ef155a 0x137c3ca838b038e))) (q (q (w 0x18ec379847b0df6 0xb0c16582cd05be 0x2544c4881f018a 0x664371818900fa) (w 0x2a9c10781a50352 0x18ec1ec40c59842 0x10245798ba6836b 0x179c26086f70df6)) (q (w 0xb3440f84df0b8e 0x27cc40f81b5058a 0x2a9c0d2898900ee 0x3147818155028a) (w 0x9ac14f41df9842 0x3140ef82b905ea 0x3b2a014c0cb0052 0xeb41c68887010e)))) (q (q (q (w 0x20d42a683150c62 0x220c2d985af08c6 0x1e5438587290766 0x21dc43e88190eca) (w 0x11ec22788851112 0x133c6ed84410a9e 0x287c15681670a2e 0x2bbc1e2840307f6)) (q (w 0x19402d89f30202 0x218c0c5814502ba 0x25840448e2915fa 0xbc04080c30052) (w 0x63c3fc40298196 0x4042a780878f76 0x5140a9805f0316 0xa401780810186))) (q (q (w 0x21c0a5854e818b 0xbc04080c302c2 0x3140c381010052 0x201c48c8c2e83bf) (w 0x49c40681bd093e 0x9b4367828d052e 0x83c043825108e2 0xe745e541278186)) (q (w 0x6f44a5425d892e 0x31fc2d980fb0aea 0x145427483ed03b6 0x97428b8b0b0a36) (w 0x77c09384710d86 0x83c01780810186 0x32c0c381010052 0x18c02c806100fa))))) (q (q (q (q (w 0x160202cc0c50312 0x127c226830f132a 0xfcc4ac8261093a 0x1f240c7880a80c7) (w 0x25bc30187c4818b 0x11b424f89950f96 0x108c28c851b0722 0x391c03e81ee81f7)) (q (w 0x125c2eb84b90f8a 0x201a07dc0fb026e 0x125c2eb84b902d2 0xa5c3014127826e) (w 0x26544068807026f 0x146c1c8846d093e 0x8e409384230a32 0x18c06280fb031e))) (q (q (w 0x32c01780810186 0x3cca07dc0590052 0x3ec25c80a70096 0x3ee02c8029041e) (w 0xb8c093c2a91531 0x127c0b380d9175e 0x171c36f4169841e 0x2ebc23282cd05f6)) (q (w 0x76c21083510852 0x146c26784e907da 0x32840a681690a2e 0x83c065805901f6) (w 0x63c40740598052 0x137c10b40fb8f9a 0xb340b4c61d0b8e 0xb7c07d80c503bf)))) (q (q (q (w 0xa402c820f175e 0x3ea0f7c02f0102 0xb0c16682df0b8e 0x133c030826d048a) (w 0x3b5c13081890202 0x83c00489c702ba 0x622135c0c3052e 0x87a156cf33014e)) (q (w 0xc423282b988da 0x60610780a70302 0x47c00a818f1e05 0x376c07d81810316) (w 0x2a9c10782ad02aa 0x18c13080c3052e 0xbc04081ef04d6 0x60606580590052))) (q (q (w 0x7be406818f0f95 0x14ac55f835f0809 0x127c28b8b0b0a36 0xa4017808103de) (w 0x3a0c0c1810196 0xbd405380611aee 0x55416f8a6b029a 0x83c065818119a2)) (q (w 0x1772014c0590052 0x210459082f90466 0x6b400a85af0552 0x1bbc0d481a5103e) (w 0x3641cb838f079e 0x127424f816709ce 0x166178814d1942 0x26243ca8c5f0df5)))))) (q (q (q (q (q (w 0x11ec32c87810dee 0x26941e784290dde 0x14541be81db18fe 0x146c26783ed09d2) (w 0xbc402c85171616 0x10a202ccca1029a 0x36630b835906be 0x8f4062864d042d)) (q (w 0x3ec06c81ef1c8e 0x181c2ef8059010e 0x146c01780810052 0x3660658517099e) (w 0x259c6898efb1e3d 0x175c294884b014a 0x177c06580d900c6 0x85a06cc0290c0e))) (q (q (w 0x198407d80c51486 0x127c0f785df010e 0xbc04080c300b2 0x32c014860701b2) (w 0x1f1c0c78808805f 0x38240878a4681b3 0x177c01780fb97a2 0xa606580290c0e)) (q (w 0xbe28b84011409 0x145a065c49d0801 0x85c405418185fa 0x376453c418f901e) (w 0x25d411241db843e 0x85e697862c83df 0x9ae17a816d14d1 0x4ec2528e331495)))) (q (q (q (w 0x2bac17a8277027e 0xa4150811912be 0x3c1c27080c08553 0x137c1cf85c70dda) (w 0x1bcc17285df0c0e 0xab64c482cd12ba 0xab4135816d0d71 0x8cc4af805f00fa)) (q (w 0x46417a82f90026 0x145c4c5416d92ba 0x87c267850308da 0x1bdc14682cd0b8e) (w 0x1774590426b854e 0x2eac6a6881f0976 0xe7c3038ab5047a 0x1bb413582f70466))) (q (q (w 0x30c03e81a51312 0x196430c85270026 0x5b44ae895f00be 0x9ae01480c30552) (w 0x1bb2156c2a90025 0x6d41cf881f066a 0x1c8407586071092 0x6940a2815f0bbe)) (q (w 0x3ae08c86f304b6 0x89c0a68157069d 0x3104539410f821e 0xae423341b58992) (w 0x262c26a81b50812 0x243c4c68251021e 0x1f417b823301d6 0x1bdc4c4828d028a))))) (q (q (q (q (w 0x30c154816d054e 0x25744af805f055a 0x3ae014811904d6 0x11b43478a5102f9) (w 0x46411384671316 0x145c279898a821f 0x17c0878b031bb6 0x1bdc07582cd0c02)) (q (w 0xa9c13582ad1312 0x257c02f816d051a 0xaa4061802912ba 0x8cc0bd82f881d7) (w 0x243c1b08cdb09f2 0x2a044ae805f00fa 0x257c04f86070232 0x2672087c5270c32))) (q (q (w 0x2c1c087804b02f6 0x9c005811912ba 0xaa4075865312be 0x4f421040298052) (w 0x43e11984f881d7 0x4f60048cdb160d 0x175a0b6ca770c0d 0x5142dc417d88da)) (q (w 0x145c63f83ec836b 0x1d412e422782ce 0x119a03ac4a102a6 0xc377425b9e62) (w 0x1f41cf860684bb 0x89e113842284d7 0xb7c75e8d7705e9 0x47c7148189034a)))) (q (q (q (w 0x354c553890f02aa 0xab634a89ac8553 0x26344d6867f0ded 0xae434686968573) (w 0x207c4d687670202 0x3084650898d055a 0x82403842ad9c52 0x7941b7805707de)) (q (w 0x41c0818683000e 0x1e22783850b76 0x15e25a82410181 0x80424085e303d1) (w 0x5941e98b910b42 0x3a7c01189470122 0x1b0c23d87650466 0x113c4ba84f708e2))) (q (q (w 0x1c42dc82f680e3 0xf9c02b8ce10dee 0x584014824f000e 0x66437189ad0152) (w 0x181c6108ca11c52 0x51403e8093103e 0xab40c3818b16b2 0x30846508e29131a)) (q (w 0x15e1548129000f 0x2c12038c3151609 0x11457640a98676 0x141410281f6808b) (w 0xc8c0f682030356 0x3063058c77099a 0xf7c309864303d9 0xa5414881c50182)))))))) (q (q (q (q (q (q (w 0x12444de87650f06 0x30623b82bd08f6 0x21b2094cce11641 0xa46e18073096e) (w 0x4a609487e909fe 0x89413983df18f1 0xc6c27989750856 0x1494303844f0982)) (q (w 0x233c4738285114a 0x23ac16a804909ae 0x4a440481930f8e 0x16c0ae8883135e) (w 0x2240c4818b028a 0x6443f481930f8e 0x7ba0b0c1291012 0x22940a2844f0746))) (q (q (w 0x1bec0898b59030e 0x233c4198bd902c2 0x135c014886d00e6 0x64c3e381910fd2) (w 0xa920b0c1291012 0x2dc590856304f2 0x316411982f511ce 0x11dc47482a7096a)) (q (w 0x1fa40b0846d0a0e 0x20240c981910f8e 0x4a601480730252 0x1bea0b0c4d70692) (w 0x6465ec89d7032e 0xf4c2fa85c30959 0x233c0248c7911d6 0x644441814b09ae)))) (q (q (q (w 0x31d408688b48093 0x181c59c8041049e 0xc5c45280e300fa 0x44c5ac81870316) (w 0x109c02486fb01a6 0x1ffc72a83e90812 0xaf43ca87291306 0x5841a5847b089e)) (q (w 0x21b409488cf1066 0x220c0a5846d17b2 0x1b1a020c8090322 0x104024cbd91c36) (w 0x12440484d704ce 0x39ec13340418252 0xd8c2f440498252 0x50c1e285b5022e))) (q (q (w 0xfac27284ad027e 0x338417a880904ee 0x1040948b210542 0x38e23d879511d6) (w 0x75209fc04908da 0x94446f85f90a82 0x18dc31c86150bfe 0x12d411982570ac6)) (q (w 0x175422488e9054e 0x124236886d0252 0x1f1c09f88e707ca 0x298c23d87650082) (w 0x50e23886cf057a 0x2294545884b0c0d 0xeb446f88e90df6 0x185c02f83150062))))) (q (q (q (q (w 0x2574232807d0c32 0x22d44af8119178e 0x113c3b2870b0286 0xf94024846d08f6) (w 0x1f1c204813f11ce 0x9e4590413f8082 0x22d20a1c2f50c6a 0x64630c861519fe)) (q (w 0x319402f80ed0df5 0x257c08c8bc712ba 0x23a4153814280bf 0x64402f88b508ee) (w 0x385c0e7405f88da 0x7b406d85d10b82 0x23a405c8487058e 0x237c09488cf1066))) (q (q (w 0x309a05cc42d11ce 0x94412b85470ac6 0x2e415384b50466 0x38c47383e51a3e) (w 0x1d943c1846d00be 0x4fc23d80490e5e 0x1043e3886d0252 0x9c075846480bf)) (q (w 0x25740ae86fb0062 0x11dc45a895f0232 0x11b44eb866311d2 0x5540b088088173) (w 0x45c02f8883030e 0x1f1c55b88a507aa 0xf5418c40db8082 0x275c37d89c7114a)))) (q (q (q (w 0x17c44180b901b6 0x10602087c70252 0x181a02fc3d30691 0x1e3411640838106) (w 0x23aa05cc23d0446 0x4a445283d30bc6 0x73206dc20d11ce 0x2d8447540e39b6a)) (q (w 0x38c117823b0f8e 0x2b7423d872f014a 0x83447380db0bae 0x11b46e1848b11d2) (w 0x1fa409484ff0092 0x148c21c40db8082 0x185c06d85d70932 0xa3418a814e81d7))) (q (q (w 0x40402e80bf08c6 0x286410e405d8c2e 0x17423384090982 0x178c23684830912) (w 0x1d144758e7b0442 0x233c23882890d9e 0xe8402087e90252 0x3ac46f81bd0c2e)) (q (w 0x3ae43680db0c0e 0x1040758dc30091 0xa4c473404989fe 0x424284816511be) (w 0x4a427f88b51b86 0x229402087e910da 0x3a06dc0db0092 0xf42007c0e902a6)))))) (q (q (q (q (q (w 0x11b424188eb1872 0x5841338b910696 0xa8c727880909ae 0x1cbc06d8617119e) (w 0x1043f4847b0f2a 0x2c840948049114a 0x39ec30086648093 0x21b414b812911d6)) (q (w 0x1fa402488e90916 0x7419440418082 0x154285401b8036 0x11e452b401d80a6) (w 0x21840e1886a8093 0x36e0f9860680a7 0xd1419386e106b5 0x99c18c871717e6))) (q (q (w 0x12dc02940e9889e 0xc8c2f983e880a7 0x298c73b81b10e7e 0x10d471240eb857a) (w 0x884444413f9466 0x23820a7c8790287 0x2a8a0a9c8a302ca 0x19d4569416184a2)) (q (w 0xc620c8c2bd14c6 0x159c1c3419787be 0x106420683690032 0x2aec47a83d30a86) (w 0x1c2c1b5831d1c4e 0xa243a2844f0e2e 0x66c05540198a42 0x21e42fb4199833a)))) (q (q (q (w 0x7a65a08398833b 0x1432060c5650181 0x23b447188e907a6 0xa3c45441ed9152) (w 0x2e4428788a883df 0x7de116860683e7 0x3261f980c90421 0x2ed20bec17d01ad)) (q (w 0x175c43c42018a22 0xcd4045420388da 0x2f7c623408b8bae 0x826271827a840b) (w 0x846443850f10f5 0x7ce28781f311d9 0x88e29785311229 0x88427b848107a1))) (q (q (w 0x21dc30084d50bc6 0x1cbc43e88871112 0xf42116c47b0f2a 0x178c1108481090e) (w 0x8be23d879509aa 0x9ce0f185bd0b29 0x78e0f182070b29 0x81e40381570fcd)) (q (w 0x8640bc834b07a1 0x9ee18583c08433 0x238a142c2071181 0x97c6c7429395e2) (w 0x178c44442959642 0xa965fa88768543 0x2e1433b84091835 0xad43fe42a98c2e))))) (q (q (q (w 0xa1c30342ad914a 0x4e615381388573 0x2ea2162cf351151 0xab2163c3f302ae) (w 0xab64de89f51306 0x148c55680b90cb5 0x15dc3ec40b98c2a 0x4a609488c28597)) (q (w 0x230a16aca2d1111 0x338435142db8082 0x119c21b867685fb 0xc2618486170c22) (w 0x1ca0cbc487032d 0xdda060c0290182 0x2b72167c24b059e 0x30444440e381c6))) (q (q (w 0xc2602e8308861f 0x12f2191c297017d 0x1464330823304d6 0x9ae1f9802b0e02) (w 0xcee4408af110ed 0xc1c44343458b3a 0x1eea183c1bd0fb2 0x1b6440887700da)) (w 0x391a1a7c2411c8d 0x4dc443435b847a 0x4de44088850fb2 0x156c2ad1155)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1116995523670302840),(1,16107331696),(2,1080990362527006776),(3,968376185003319393),(6,1474695),(7,98966583836811),(8,1474699),(9,1474707),(10,657604719695413264),(12,4665234015631328847833804546170959),(13,58830784421895),(14,58830448975883),(15,123708950945945),(16,1777718),(17,1360113478899384334),(18,1540367976859639830),(20,1761313),(21,136904298848413),(23,74357424422002278482428049),(28,9187586566721338179765),(29,127007955836974),(30,560806112226162714636802317919660936527897),(31,13208413754460539248678),(32,15704342625),(34,4990005140191483697738792769257606),(35,15101198425),(36,810731502320689239),(37,102265051635847),(38,471006293541822030622522963700111489777670),(39,1657452763560935472),(40,20605244982263295998680271371192549410),(41,1035941169899167769),(43,123159732002961),(44,8302003203306987651216),(46,59489240974911546821687636308655530022),(47,508960090381475872),(49,132506252402895),(51,75868766190981796271956014),(53,16175079569),(54,4665464296356433557509201751105583),(56,1108003715900653639),(57,14362001441),(58,8302012232499696214155),(59,123708950937745),(61,1117015867252506713),(63,1558314196385636378),(64,118207701319704),(65,136899466502190),(67,6862891436130552782873),(69,1058472921126330575),(70,1058462474557333643),(72,1360113478899417102),(78,563008783870738511),(81,562997786136993818),(84,9076838533986589491335),(85,1360112928808026126),(91,62129386946608),(92,1121528814071767247),(93,106394622638973023098249248),(94,68727597711447),(95,1396146674501730326),(96,2535600816101920748825683094159393),(97,442401),(98,8855139796094808236057),(99,80274080784438),(100,8892389116449130209487),(101,123709488177297),(103,70730646607331134005624879),(104,1121520017105690768),(106,15100780598),(107,1753174),(108,8633778867209890963481),(109,1058448727105191982),(110,68727262289997),(111,842259452317081746),(113,1121522765549723815),(116,30831298185885334071001120),(117,1182078347345144325864445683083870734284750854),(119,1396146674501828646),(120,123617277268590395438465058),(121,871584748658485019619367772192),(122,99516339609744),(123,6862837357200896548879),(124,113808983597131),(125,1013428126142029969),(126,1062220259160979273055004450848),(130,8264979100319846187040),(135,91282533493061179515723790),(136,62265066808017147323080719),(138,106394327572134836060995616),(141,8486430094597690875946),(146,9150593950445258596399),(147,9150666023436754747439),(148,128657893703713),(149,1080943081916399648),(151,136904298856652),(152,108202698242195238399959087),(153,8634085146068742012954),(154,14228750536),(155,614090803521065521106322407479),(156,136899735003190),(158,71032730799067961723314311),(159,9076838533440592052367),(161,837722862910914592),(166,123709488226461),(167,74961665921324612059611168),(168,93696215596118192817561625),(169,72544035606949261717733408),(171,132506251927705),(172,1008924527923798112),(176,916146359718095016713655902263),(177,1116978477548396571),(178,508960090113040416),(179,123709622509772),(180,702630269467631676),(181,32040297801453765893636102),(182,8633913987295756763182),(183,68010047157495888950247560),(185,594278926598772041047759052832),(186,1008924526581522528),(187,6125857220424669676987534625079343),(188,1585320401323098144),(189,12416393351),(190,127007485272150),(191,1013427026764472460),(192,123709823836305),(193,136901681193018),(194,7785340978),(199,136355549249564),(200,8855491124151589486704),(203,544997683828957216),(204,166029410197518),(206,614090803299830722704764780576),(209,91819019944070),(210,94018043199622),(211,98416089710726),(212,124804368777350),(213,14905419600110310195234),(214,99515601338502),(215,74962477695182193261347014),(216,194620672491619),(218,103914251182135),(220,13208413748962376736809),(225,56630755123279),(226,1693419988130267224),(227,563012083009683516),(228,11678310534),(229,38219666114402621207731180877032571015),(230,15436406918),(231,1693419988130267192),(232,123709487775768),(233,137451571470490),(234,1396146124410372118),(235,563016477901807671),(236,500915584819735427168524935864474682204208),(237,6288156108618857238332652254593079),(239,851266099869589617),(240,264949393471234821048244518918),(241,13355924648405873598509),(244,2028456384904249917657793161150470),(245,13355924648407215857675),(246,614090803668837661768564875351),(247,9150512868061054992466),(248,134702658158748),(249,871584749913088770774127009824),(251,96768432914478),(252,12483674283),(253,128654538793098),(254,136904298930380),(256,1053963822799904966),(257,74961924220789191112073274),(258,827018303150502095918713143375),(259,8892366595144202551320),(260,511805451490984386344082396498039205986376),(261,123155839385696),(262,1974447),(264,871584749322702885673759096864),(265,9150666050929376960608),(266,777520043395941468959731572791),(267,6125857220427141756895883384447023),(268,517287686287229437162144291390661566562336),(269,126455582449809),(270,68725986967626),(271,68727597629496),(272,68725987016736),(273,1657386792058101839),(274,1585320401323098192),(275,1108009217821343901),(276,123709622419609),(278,614080526027952026611307986976),(279,309521584107537497797025341472),(283,13577348635934796931113),(287,1711436585662906428),(291,1540145),(294,136903762043084),(295,30225322453890246868385806),(299,1657386792259289136),(300,1693419986251063352),(301,1108007018865287318),(302,131950657454192),(303,58829241442374),(304,132506252443863),(305,112443752373287389384835154),(306,1085496168090648672),(307,53332488683552),(308,481930244065239087),(309,72846082598946021804138551),(310,30790016974870),(311,544983387359035417),(312,14832836817),(313,13356005718149585920045),(314,75264709150085300128219336),(317,1085484072321990798),(319,563008783132565583),(321,846783329437295936797848035379),(322,8892366527523834789912),(323,128657894269024),(324,420),(325,424),(327,58830046773327),(329,103372308198005245206978582),(330,1053955574582607942),(332,1121520016837714127),(333,1035941172315086919),(334,13356005721448725143631),(335,1474739),(336,837722862374043680),(338,8855364999164914704442),(340,7505108120034717828284770453880930),(342,15385638513046738026555),(343,8264979098125117898785),(344,1414163272303001642),(345,14942407690241203429452),(346,114860719424487788259008541),(347,1414162721943142426),(348,128657893621806),(350,416),(351,1823976541990764550),(354,9150512885652033036366),(355,74962293200716559061475485),(357,56220658967262603589926967),(359,563008781253255215),(360,16846184619),(362,114854815561150779489747002),(365,15705309290),(368,14021083914122044071965),(371,9150693078025170075814),(372,12766200854577834328090),(373,75264708460953182474223638),(374,1117019159747502185),(375,129205166882955),(376,11745337483),(377,3383355),(381,118207634555004),(382,126454374539366),(383,932353984046964811),(384,2121223767992764310939105142015543998687321222513984421894),(385,1612416773058781282),(386,1805998431794724936),(387,6288161051612162266237256459542575),(388,3992255382049053222657679098943462844821594150),(389,132505379938511),(390,851265548905308207),(391,30907005353366918305271526392668110881),(392,16711622791),(393,12081029262),(395,11745280145),(396,53332220182560),(397,414371851608121373),(401,11437526291493953937430),(402,59485062437019639940397353020015870024),(403,103375185313602399407554632),(404,58830784872486),(405,614092617278932527193330368646),(406,842270997390508185),(407,123708951306375),(408,1008924524165546080),(409,7785431122),(412,123709823328401),(413,103371644007168484489773078),(415,136904298856605),(418,8486430117690052395030),(419,132506252337328),(420,53332488618016),(422,68727262249052),(423,132503634673809),(425,32989308665882),(426,616568497505072731240250622158),(427,43435675926542),(428,136905708150985),(429,132503634829468),(430,1008892088639684641),(432,1474731),(437,1612415116274950179),(442,12175328513094859710491),(452,1504253408134668358),(454,9150422778473032900633),(457,26391433527334),(458,6862891436133170233377),(460,47834259308566),(462,1013431426757615773),(463,463901001410535438),(466,117270416639030957860732957),(468,1504246261309063238),(469,68727597703228),(470,1504246261309030414),(471,1504245711217672206),(472,113809789468807),(473,114861530230040104836759632),(477,53882311598165),(478,59489078611643519304379446552884011050),(484,123157785837664),(487,14429839495),(488,63140865388219903370051416335550390344),(494,14942371661443848871953),(496,14315123814493300858897),(497,1711436585998180381),(502,123709890822301),(504,59380809392170),(508,3948067150369521066031),(510,871584748658467005220858331168),(515,136901614239919),(519,14020088508102268649501),(521,8486511197880870289497),(523,871584749913088801011032358944),(526,118211392782471),(527,995414828620832910),(529,123709488234700),(532,75264487703579775886540944),(536,1121528813870399654),(537,74961001311562375147143200),(542,136905372786863),(543,1121531562716397721),(546,73752592532275843088703636),(549,454633859523945113938808465196839636058135),(551,428),(552,1540279456911474710),(553,1540279456911376406),(555,16711647403),(556,9187564045425673248975),(557,9224453029967760015494),(558,32989308706842),(559,136904298438801),(564,4612194957624229470234),(568,432),(573,413),(583,123709823770777),(584,66527433523256),(585,297135835857889432578000748568),(586,2028456387322359838346022978994186),(589,9187564045424532250829),(593,136903627759817),(595,72543150073191421079986234),(596,136905372737756),(598,14020088505352482938909),(599,15385147571206043172946),(600,309519165997517732022256468002),(602,16711549081),(603,48384350543897),(604,102265051529354),(606,1013431426153570446),(607,463901001343385614),(608,6174687258),(609,1121528813870358728),(611,190221686292554),(613,190221686226970),(620,9076838540038266020014),(621,68727597793372),(622,6174728218),(624,136905372786868),(629,127005338452103),(630,15034196124),(631,106391228158818840012849184),(635,12987052816778052313120),(636,91282533493061170858680334),(637,1126029114626752651),(638,32439284351002),(640,132506252443801),(644,463919145969901590),(645,58830449360938),(647,12987052816778924843040),(649,12987192428367037726752),(650,1040455223813529757),(654,8634112177562647789606),(657,1917155),(659,16577749207),(660,14430101639),(662,24832032869),(666,136905372737693),(667,123709018439833),(668,5050929127934261315144297748938774),(674,1121523866068074662),(676,106394327265887860229415000),(677,4169428079254035374094),(679,32439284219926),(681,74962256181087482048905248),(682,71032029764230423021699239),(683,481917599077490714),(684,96217670443132),(685,114363102257227),(687,114861530230044503286054969),(692,14020088509751939129436),(698,747788327911460538984306098190),(701,563016479780823065),(702,1228827),(705,131957033582792),(706,963883577740214322),(707,16510697658),(709,544999332425162777),(710,74961887002959398358605863),(711,255045873156951779398740230154),(712,32342566095827116572925966),(716,563012083009781840),(719,5906292758),(722,594278926599015258521071992864),(723,9224430509774693851271),(725,8264825971336050040848),(728,481917598875992083),(735,136905372786914),(737,33853944816845430664527916),(738,3514641),(739,68727597662268),(740,1540284404713578521),(741,15906717917),(742,16108069068),(745,103371422682249705900671031),(746,544988887064903712),(747,127008090284239),(748,136354475212893),(749,1121528813870309583),(751,14429937839),(752,100953940022967608051466254),(753,68725986951200),(754,75566756115028023770226865),(755,563008782595235866),(758,129208052736139),(759,563003285909995552),(761,1823990286959992838),(762,114859537981668596111482906),(763,72543814246066556087255072),(765,11585037196439035723823),(770,563013732679901276),(771,1425454),(772,1666390692912095282),(775,8634112156669644849190),(776,1121531561642729653),(783,108207494967665983062753327),(785,50583373832221),(786,481917599413035034),(787,8154433776309922652310),(788,8855446057364291846193),(789,15052993577442018426905),(793,563013732344275036),(799,563016480385065040),(800,11142315338119445266446),(802,7627097172625338603273428251639856),(803,4612194978516896579613),(804,1711498163213279348),(805,563016481458970684),(807,936862532349648950),(808,106394327572128235501568032),(810,8486186900221437157409),(811,170161290062386625916631500771003124162586),(814,136355616325777),(815,9150269661035518091288),(819,96217603448967),(820,7637740268269564182666),(821,8486466158039661658246),(822,16617317561422626667626391456335413254),(824,1414226501737865271),(825,1117025214175879373),(827,75264709168105197135397064),(828,968360238057758736),(829,3547451),(830,129204361674891),(832,127008090284167),(835,12349218862),(836,1058448728514551943),(840,85222285074487),(841,1414234198319259698),(849,15436513382),(853,3187043),(855,12550791307),(863,136904231329888),(865,3547439),(868,1035907082286850064),(871,3547447),(878,14429569159),(881,80273610948709),(884,3318087),(886,1035908187906162790),(887,1080944184179867760),(889,702641815480746012),(891,1116972981198831736),(892,129206576603275),(893,1053922586415644778),(895,3187019),(897,74357461319992925412966534),(901,3514703),(905,7896134300738774040720),(907,3514711),(912,1058449279075909802),(916,3514715),(918,123708951339206),(921,8671005660219421343883),(922,1121531562716233909),(923,15100256345),(930,3449191),(931,1085496168627699915),(932,113256207982670),(938,3416427),(939,8634044614224938877063),(940,3481963),(956,1080992568462647392),(964,1040449725315760270),(965,136904633983078),(969,1414199006430904349),(976,12617949363),(981,104581344635086152886091802),(983,13356005721448725102671),(987,123709555376284),(1001,684627416971264024),(1017,963853893275631759),(1037,12483723322),(1039,927821796849270862),(1040,235851083235354),(1048,75566497644411818020651146),(1056,1474684),(1061,13892968595),(1062,9076640353613826449550),(1063,8671005660219488985293),(1084,9150593984536695742522),(1111,13651707586423332159504),(1146,100949475365906288218857546),(1149,1053956125748215946),(1153,75566534713553545852207242),(1154,9150621011629736509529),(1155,9150666047626010296409),(1156,120958829699220),(1158,1035941726299480203),(1160,3481903),(1165,137455598354646),(1171,8855473062466563088465),(1172,3481959),(1187,11142315338119512449038),(1189,8855473062466562695215),(1191,10335928343),(1196,132506252411087),(1197,16779108567),(1198,14429667481),(1199,14429659278),(1200,13624287371),(1203,13892968602),(1205,1013428123927216264),(1209,1080990361922691111),(1210,3514721),(1212,132506252411081),(1220,80273610948732),(1221,1008886590141939808),(1222,837749804301860922),(1223,837755852756664378),(1225,16644472949),(1227,8264798949191549976654),(1228,13208332681418425950255),(1232,75264709150085300463771848),(1234,1884387),(1236,3449175),(1238,80273610948662),(1244,1117015867252219958),(1250,13892821131),(1251,13893066891),(1255,6936818043812565958802),(1257,11745312907),(1258,10336018579),(1259,12550611091),(1262,102816082477195),(1265,113811198787734),(1269,1414163272303042586),(1273,15101141148),(1274,3416411),(1282,74357424403987879972946120),(1283,123708951339183),(1289,8670987641421523443850),(1290,1053968771675086944),(1293,13893157003),(1294,15033663581),(1295,16108069073),(1296,1080977169931051089),(1297,96768768532615),(1298,16617114724944771758837143642447208454),(1299,136353267228750),(1301,221199),(1302,14020088508102268911676),(1303,3449203),(1306,8634008580482332213386),(1307,1053956125546889354),(1318,132506856521904),(1322,8707921675161204768911),(1335,842270998262947987),(1336,114363102060679),(1337,1666400589724663858),(1339,8633913992245169733770),(1340,1396148323836420118),(1343,9113700496934939041888),(1344,13892763783),(1347,1126029114626760843),(1348,1112518315744649355),(1349,111225640025575111036100625),(1355,11476877451),(1356,131953744543791),(1357,16712130787),(1358,8633913992245169840270),(1361,111834272426525270594928690),(1362,8523413693780991524998),(1363,14429937811),(1364,69518621698681120282239015),(1366,1121528813870399662),(1371,13892788359),(1373,188022394642454),(1374,118209245290641),(1375,14832705692),(1376,74357424376962983069401222),(1378,13577366650333239574576),(1384,9150670557827942711496),(1390,16779256023),(1392,1108004270018576531),(1394,13892796561),(1397,1482928),(1400,1540287703248658454),(1401,136904970133691),(1406,10335953035),(1410,1108003719121911954),(1412,16510541959),(1413,15101264077),(1414,1117016417008984216),(1415,1558296054108479517),(1417,1204366),(1420,12618009843415447429145),(1421,136355549880545),(1424,15704948842),(1427,977398780709625990),(1433,13892722715),(1436,247613398214211335395356065798),(1439,13356005721448725102666),(1444,1085496168627806416),(1447,1558314197057093658),(1448,114363102093451),(1451,74962477695182193261469903),(1452,13892763793),(1455,8486479672687237652682),(1456,12987070839973862440977),(1460,136901748301977),(1463,8855274904080005603375),(1476,8486466158589753508040),(1480,12987016787981905813536),(1483,1053944579198673062),(1484,9076838540037728886919),(1492,74962034905761082764812440),(1495,131954013225104),(1496,15101239504),(1499,1080987069696835665),(1501,1121528814205984976),(1502,1228939),(1506,13355827335),(1513,16779256039),(1516,10268844167),(1520,1085496168560730313),(1522,1441853),(1529,188022394642502),(1532,12323069112615382417487),(1533,1540153),(1536,594278926599015239825683587153),(1537,100953940049993599566864398),(1542,1163287),(1546,1121531561978298552),(1547,2028456387322359833842423351623686),(1552,14429593735),(1559,131953744789648),(1560,1261591),(1561,221207),(1565,1121531561641943097),(1572,16510705851),(1573,16174776465),(1575,108203325476540737525571663),(1577,1053944579131490446),(1578,222108463186019),(1580,16174743697),(1581,1630361895557636173),(1584,75264709150085300463796424),(1585,132505110978665),(1588,9187586557925245223057),(1589,1126002722589589650),(1590,827018303740869996306848407566),(1592,972895731106103431),(1593,1008892084880891931),(1594,65289927305010855409819782),(1596,262473514573395310948597170186),(1601,1261583),(1602,1108013067185963182),(1604,9224435015573344477323),(1609,2028471242300489109506482273075206),(1611,1121531563320475849),(1614,1121531562716496025),(1616,14429692051),(1617,1116975727226069046),(1618,1612416766616059942),(1620,1117015863091470423),(1621,11812593806),(1622,96218408689806),(1633,132502896591014),(1634,1474614),(1637,1035924132972314758),(1645,9113750042583590322314),(1646,123709823770769),(1647,12617949337),(1648,12147990681),(1649,12349513885),(1653,1540297598852866070),(1658,11585118287070851620893),(1661,100949106358957873603928081),(1662,1666395639640449079),(1668,1126002722925133963),(1671,98416425255046),(1672,788210208669253766),(1676,9076838540037124898950),(1677,1396148323836420134),(1679,12987016787981905428497),(1681,1062978720112394410),(1684,1108012517093924999),(1686,117657945956491),(1687,1035951066040360999),(1696,1049465171377447046),(1697,1585335794821431328),(1699,10537255051),(1701,190221686333514),(1702,1126031864010391722),(1703,12322888959833724805134),(1709,14020088512500382474269),(1711,190221350682650),(1712,11745280135),(1713,11745304711),(1716,842269349062525062),(1720,1558304301116940314),(1721,134705275666588),(1726,12617964804669589348377),(1727,10469777501),(1728,1008891537675518010),(1731,13355929156955920621615),(1733,927827290380263451),(1734,9150287705671201398812),(1735,13825900622),(1737,136904298914000),(1741,1008908581582118970),(1742,132506722099345),(1743,1035941169227751463),(1745,9150548933144977547322),(1746,128658296299574),(1749,1008919573410086987),(1752,1053956125547159690),(1757,1117015867252736089),(1760,9076770979992514510995),(1762,132506252288153),(1766,1414190210337841178),(1767,1080977166776803382),(1771,1053944571010342955),(1773,14832787611),(1774,100949106403997718168330257),(1775,8264843986837359870045),(1776,47153494062834282639663137),(1779,702645114417979425),(1785,1117019159478525991),(1786,1666385741552508947),(1788,190230343336010),(1790,1130540410768654489),(1793,8634112112688173015079),(1794,91282533492991351870316558),(1795,109412398870107956040917039),(1796,12617900177),(1798,188022327394326),(1801,16778748061),(1803,123617129618052973334986786),(1805,10537345171),(1807,11745312913),(1808,1080993118353318058),(1810,74357461319992925412966543),(1813,132506587619498),(1825,75264524637605818315497672),(1827,12483690652),(1829,963872585308897422),(1831,16711590045),(1832,190221686333466),(1834,1558298802887548957),(1841,1121528814205984849),(1846,1053968770534858922),(1849,12080873500),(1850,16107602032),(1851,1666385744035799095),(1852,1666456662535790647),(1855,13208350699117684908079),(1856,6774785364839402055363476773617711),(1857,94909827478753528008081455),(1859,1504261104783187982),(1865,9150422813660022513722),(1868,1116976278793887833),(1870,963853891463290969),(1873,684626314707836961),(1884,837755303000948879),(1885,113809789468811),(1889,11142315338119512449051),(1890,16711639221),(1892,9150598488137800417432),(1894,614090803336724210853124178064),(1897,837755300987248698),(1898,123157987401824),(1899,927837190817448070),(1900,8486466127797655748697),(1901,1053968769124950074),(1904,100949475365900790123339790),(1906,1035913683047768091),(1913,1117015867252965465),(1914,9150666047630171045977),(1916,100949475365906288218857486),(1919,8671005660219421368459),(1921,102814740168732),(1922,1080966725309087856),(1923,1116995522328051832),(1925,24830951459),(1927,74962293200719307437891782),(1930,1630361895893065770),(1934,14429659151),(1935,932341339932147846),(1937,12322906979729724809230),(1938,995394484165582994),(1939,1396217599444344887),(1941,136901815607472),(1947,13651153631024781942839),(1950,12987070839973862826016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521674 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd7e29a81570cb9 0x80425e83b716bd 0xfcc03189590a32 0x4340b58e7686c7) (w 0x25c11d8caa82d7 0xda60f284fc812f 0x286c77f84450119 0x9dc13c815f09da)) (q (w 0xa3417a881b19c6 0x40444081bd017e 0x181c5728b5901ca 0x3e45a7408d812e) (w 0x1ca443d88890542 0x153c04a8b33089e 0x3e65ac81011666 0x50e43d82030285))) (q (q (w 0x206c6718d9b05a9 0xbd412082cd110a 0x143c0be420385f2 0x5f6227897504ce) (w 0x29442586691539 0x18a40bb427792ce 0xbd20bbc87b04ca 0x51416681871e4e)) (q (w 0x9e612886250bf6 0x2d3a028c0511331 0xa8444483c50ab6 0x62c080854f10f6) (w 0x1ca44b380a5028a 0x180411742d5889e 0x35c20a821c845f 0xdbe4818add06ca)))) (q (q (q (w 0x14a402e8ae11319 0xa243a284710d9e 0x10541b2821c86ef 0x325c1bb80d71712) (w 0x8bc443836f0cb2 0x6f437c888508da 0x22041e283e51a86 0x21f43dd82a11112)) (q (w 0x1624303844f12ea 0x2d84472436f934a 0xdde0de86c912e6 0x40417a81b5030d) (w 0x94468d81d5051a 0xddc2e7822e836b 0x239422789751be6 0x1b3c0da81bd1196))) (q (q (w 0x1e2c40341d588e2 0x23940ea82e1070b 0x1ca41b781b5037a 0x11c433d86cf089e) (w 0x1624303847b0f2a 0x2ab42cd8bba83ab 0xf141f28bd3110a 0xdbe3dd82a10286)) (q (w 0x236c06b807b01d1 0x328417d8b0480f7 0x271403d8619066a 0x14f41d08d7f09aa) (w 0x35c23780ea80f7 0x11b41a588d70bae 0x1ec133834902fa 0x398c289407b8a7a))))) (q (q (q (q (w 0x35c24d843f0b36 0x18542ed85790862 0x175c0b980d681d7 0x30bc153812b08da) (w 0x6ec03d8bd301d6 0xdbc0da81b30336 0x1b3c227897503aa 0x162416a860708e2)) (q (w 0x17cc62a407b81f2 0x35c075c0a31cee 0x6f40dd880102b2 0x209446481b505c2) (w 0x1ca42c4807b10f6 0x11c433d86cf089e 0xa24517847b0f2a 0xee203dc2d50c0e))) (q (q (w 0x26642b183150e8e 0x4ae76d861f1102 0x22140958aad0285 0x1eec15083c507ca) (w 0xb6c291827910f6 0x1b3c16a860700f6 0xa243a284710cf6 0x19413b407b81f2)) (q (w 0xb6a032c9671cda 0xbda07cc60702ee 0x1f41198189061a 0x11c436186410726) (w 0x17b478f412b83ce 0x168c3c441439096 0x56630c895b16ae 0x3c7c37c8a1f1911)))) (q (q (q (w 0x2e620bbc84b0b4e 0x19c09084eb05a2 0x83c0ac81770cb2 0x2940c5884b12ce) (w 0xdec0fa855482b3 0x2bac727815f0cfa 0x29442581590626 0x288c0c5415992ce)) (q (w 0x5de0528143047a 0x5f6052823d1955 0xf145ac864f15c9 0x21cc26a85e30ca2) (w 0x756227897510ca 0x92c13484c5056d 0x16c20fac4710cf6 0x92e0d5858f0be6))) (q (q (w 0x39543eb81390fed 0x3a439489b908f2 0x14f44328867089e 0x842eb80d7082a) (w 0x3312074c85d0742 0x8bc3fb88711c9e 0x1ca433d887305c2 0x11ec22784710f2a)) (q (w 0x16242e7885d10ce 0x7560ea813990ca 0x92c0f18ec31b99 0x19ec3aa837303ea) (w 0x142c0db81bf0d86 0xfc40958471057a 0x21ac40a88671b4a 0xb6c03286071bae)))))) (q (q (q (q (q (w 0x6de03d885d03aa 0x1ee0db807b01d1 0x154c1a48abd176d 0x6de0de81b481d3) (w 0xbe20dfc6ed131a 0x1b720eac23d080e 0x3b456041e3827a 0x78c0df811d030e)) (q (w 0x11c436789a519b6 0x7d654384fa83c7 0x29e2125ce930bed 0x1b3c12581b50b1a) (w 0x178c4c4426988e2 0x35fc33c8ca107aa 0x24c65642b78e92 0x11b45db80e305a3))) (q (q (w 0xadc133834901d2 0x7e40f140e3879e 0x1ec07181e38c0e 0x40408c826881c7) (w 0xb5615282a084d3 0x153c0de878b1dc9 0x11c43678269036a 0x181c5de82d50202)) (q (w 0x38e03d80e30bda 0xbf46708bf90625 0xd2428987491afe 0x6d40d982d1176e) (w 0x1b3c22789750e16 0x38c16a80d708e2 0x3cf447240e380f6 0x6d40de8d9f12e6)))) (q (q (q (w 0x11c4367844f12ea 0x38c303426985aa 0x262a071c07b04d2 0x181a134c5ed079e) (w 0x15c6508269042e 0x1ca446482e11002 0x11c433d86c3089e 0x85e44e847b0f2a)) (q (w 0x1f4180834b1a9d 0x424085818b009a 0x70c2178101021a 0x105467e8af1063a) (w 0x230444e821701ae 0x22f443d8825118a 0x1c5c3948a2f01c6 0x1ec22782890e16))) (q (q (w 0xbdc10a822c81c7 0x162411e81d505f2 0x11c433d86cf0b9e 0x1c0de8ee4842b) (w 0x8b405d81b50a9e 0x11c4367844f12ea 0x30ec05f40078c0e 0x8840de803d08da)) (q (w 0x22043ec83cd09aa 0x21f443b82a11112 0xf623886cf08f6 0x6f47728e4f001d) (w 0x1c01e81b50a9e 0x7d408081190cb2 0x85430381e3177a 0x173c2c484710d9e))))) (q (q (q (q (w 0x9a43034007934a 0x6d44008d2f1942 0x1ca4367867b05c2 0xbcc22784710f2a) (w 0x1e003887b1192 0x6f46f9822f11c9 0x11c4367814f036a 0x3e1448a2f0a5a)) (q (w 0x874086810b0cd9 0x222419d83cd0442 0x113c38b88770542 0xa2451784151e16) (w 0x39540de8384807b 0x1054007803d036a 0x1b3c51786070a5a 0x11c414482150e52))) (q (q (w 0x35c2e78589089e 0x30cc1cc400f800e 0x232420a831d0146 0x3c43d88c1113a) (w 0x1ec071800701ae 0x13dc3008208800f 0x2224443821110f2 0x25d406b887d10ee)) (q (w 0x3e23d8783089e 0x8f4661869305ed 0x336a071c607007b 0x2572104c1f503f2) (w 0x105c08e846d1b82 0x25d415b845b04ce 0x15c6bf4211889e 0x85608c80bb082e)))) (q (q (q (w 0xadc133846d0f55 0x61c5de81450422 0x113c3948975042a 0x1ec00386191612) (w 0x350c0b288ee8423 0x7cc3a485d908ee 0x7cc179872e83e7 0x1ec10880d7029e)) (q (w 0x207c32386f2829f 0x1eaa108c9890dde 0xc08e8b911b16 0x11b45db80570422) (w 0x1ca415b82670692 0x30ba108c44f12ea 0x153c146814515fa 0x2ef433e810104da))) (q (q (w 0x1b3c0da81b30422 0x2c2416a847104a2 0x404712818a8423 0x105473b82eb0a3e) (w 0x1b3c51781b50366 0xb54238828904a2 0x2f4c10880d70c2a 0x1ec003814f0c2a)) (q (w 0x1d0470b81da829f 0x102406b81b10c32 0x29cc0c285f905a6 0x94429e860103ae) (w 0xa2451784710d9e 0x1e4c400820b03b7 0x232412884710cf6 0x53c45e887b104a))))))) (q (q (q (q (q (q (w 0x26220a7c0070b12 0x82e37b86e3045e 0x4740c381450f55 0xadc133846d0416) (w 0x3162105c44f0e52 0x46413680bb051a 0x256c1058bbd0202 0x113c4ba86191612)) (q (w 0x16242e7822d04a2 0x196401e82088417 0x1c0c5e28560807b 0x147c01e82099c4a) (w 0x6cc10580d71cee 0x19ec5178251036a 0x11c4144822d0d9e 0x53c03d85cf0b12))) (q (q (w 0xa8c39a420b800e 0x84630a857909c2 0x209446481db118d 0x84410588bd10f6) (w 0x1e0038589029e 0xa941258f1d1d0d 0x65c192414f90ee 0x14842b284d309a2)) (q (w 0x228c44f88a71152 0x3a1a0cbc2890e8a 0xf4c0d98a7700fa 0xf3c12e844f0e16) (w 0x2ef434889d28417 0x3a40cb820b042b 0x53c13c81b50c0e 0x1b3c227870b088e)))) (q (q (q (w 0x3a616d84710cf6 0x11dc551801902a5 0x67429681ed04a2 0xb6c07480d70322) (w 0x1c03d8289145e 0x3a613c86068033 0x324a0a9c61706a9 0xe042a783df003a)) (q (w 0x934080831904ce 0x10240a98ac108da 0x17e42fe83cf0bfe 0x6d429086070382) (w 0x2074453825104f2 0x1b3c43b88a3113e 0xa2451784710cf6 0x1664131401d8c2e))) (q (q (w 0x54c31884090ac6 0xcca0a9c6170c3a 0x1dfc0a985ff040a 0x316c1548343060a) (w 0xa945c8846d085a 0x21f44428edb0bee 0x28bc22789750e16 0x185c15e87550512)) (q (w 0x35fc17882b682a7 0xf3c22789751722 0xc10a86ee832f 0x9e430383cf032e) (w 0x19ec367801d02a6 0x1c16d801908e2 0x58443b401d80f6 0x7a20a9c289145e))))) (q (q (q (q (w 0x112c1c483710036 0x23d477c8b9108ea 0x22142fb82a5063a 0x25d4385887d1102) (w 0xa243a2836b089e 0x1f46a781d88037 0x51417c81890466 0x112c53c854f051a)) (q (w 0x88c5c8842d08ea 0x25d4385816507a6 0x1d9423886cf089e 0x6c0c8816188f6) (w 0x7406b815306d6 0x1d1416d80190c3a 0x66003807b0512 0x79c70380511b0d))) (q (q (w 0x230450a86071a5e 0x21ec41288c5050e 0xa243a282db117a 0x1c00c82bd0eaa) (w 0x6e0a7819c8033 0x148c0da81b305cd 0x6c30c84710d9e 0xb6c227870b0032)) (q (w 0x3bd200ec07b000e 0x10cc18c85d502c2 0x6cc0cd82d1176e 0x1b3c13c81b50c0e) (w 0x1c2c00d84710cf6 0x7406b82db089e 0x320a00dc00700f6 0x1a040828e87131e)))) (q (q (q (w 0x7643b844f0e16 0x12d464e8233009d 0xa94236801d0b4a 0x1d9416d88850bee) (w 0x22aa00ec61508f6 0x314a027c8a70b32 0x2edc02783ad00fa 0x15841688563062a)) (q (w 0x6d430381b30a8a 0x1c2c29182db04f2 0x11c433d86cf089e 0x1ec00d801d0c2a) (w 0x3a200cc019000e 0x19ec00c887b050e 0x1c16d84710d9e 0x6e10686068033))) (q (q (w 0x17c200ec2a104c9 0x741e283a7021e 0x181c30f89990ac6 0x164c0ee85b51c56) (w 0x1b0c16d836d1e2a 0x1d54144874508e2 0x3b6c4408877057a 0x6cc11e8b96803b)) (q (w 0x7413c81b50c0e 0x11c433d86cf05b6 0x38ac5758360803b 0x18642c3404f847a) (w 0x99429e85cf001e 0x6a007c01d0422 0x1b3c33d800f04f2 0x1c03d82db08e2)))))) (q (q (q (q (q (w 0x8cc08d40078032 0x660de812a801f 0x7643b8d9f0255 0x257a028c2ad10ed) (w 0xe12074c95d1d72 0x178c439410599ea 0x1c432810f9b9e 0x1c09c814f80f6)) (q (w 0x9546fa85568273 0x7ac09582cf0b1e 0x21ac6d2860704e6 0x28bc4338211009e) (w 0x58615e87550512 0x8845a78ca30af9 0x113c394816106da 0x219442e8873029e))) (q (q (w 0x1c09c82db10c2 0x13bc2a4400780f6 0x11b42eb890480f7 0x25d450e81788273) (w 0xb843e7414f889e 0x5962e487ee82c3 0x5e63e682b50f65 0x36ea0cbce2b0c0d)) (q (w 0x12c4b3419d8272 0x380c0da41c18286 0x11c433d86cf04f2 0x221c2b2861e83b3) (w 0x1d140ec88851102 0x368c09b41e98512 0x7ae2148516826f 0x81625980d10a2d)))) (q (q (q (w 0x1c4c105c14509b9 0x1f64084833a842b 0x21dc2b28130842f 0x8864428881110e) (w 0x15941668bfb0c89 0x22244438b6f02d2 0x88e0de81b5110a 0x238c116c3e311c9)) (q (w 0x1e0c3ca82231102 0x11c423d86cf0eca 0x50c03b818f0c0e 0x5fa0a6c529029a) (w 0x3403c813505c6 0x17b450381c1065e 0x88a03cc0970286 0x6d409b801f00ee))) (q (q (w 0x1d9423886cf037a 0x239204bc47b0f06 0x5fe44088e31e6e 0x181c0a680d7012e) (w 0x1e603c8289145e 0xfd466e80950979 0x53603c8006812f 0x146c31383510809)) (q (w 0x12844ae85171616 0xf1402342238232 0x159414b82570922 0x23c2023c47b0eca) (w 0x2202125c88705c2 0x8cc1258047045a 0x20402c818f1c8e 0xf3c12e80fb0446))))) (q (q (q (q (w 0x113c39484ff0bda 0x11ec3ca84710cf6 0x11450f85ae808f 0x25846ed8a8900b6) (w 0x240c08afd0112 0x221a022cbbd0232 0x16e0da80bf052e 0x37cc44081d711c9)) (q (w 0x2ebc166805b037a 0x40408c8081008a 0x181c0f181f9177a 0x11c436784ff008e) (w 0x4340264045934a 0xcec0e1831d0216 0x1ca438b870b10ee 0x289c2c24047889e))) (q (q (w 0x22bc118807d0a96 0x13616882510ce2 0x13440c8047110d 0x14b406b84710cf6) (w 0x73412e8289145e 0x28bc06b817f1ac6 0xdf469140478512 0x4dc58686710b9a)) (q (w 0x11c433d85ed008e 0x181c0db8220808f 0x11406b817f008e 0x28bc3a284710d9e) (w 0x1c0a680458512 0x1940f48606808f 0x16e1eb8598809b 0x31d208cc23b0c0d)))) (q (q (q (w 0x6040658c211bb6 0x32e11184a112ba 0x220c4748f3711d5 0x313c73b8886826f) (w 0x64409b81530a42 0x16c3dd414d81ae 0x97a02dc88910ee 0x1f34455829b07ae)) (q (w 0xad4178880a8303 0xc44288ef0dde 0x28bc3a2814c8323 0x6de02680cb0512) (w 0x239415a82fd100d 0x1ca40db888111be 0x1e54238867b089e 0x101428d41b788f6))) (q (q (w 0xa5c002846d1616 0x1644f9818f0496 0x1ca427f808101f6 0x1e54238867b089e) (w 0x5340bf400588f6 0x7a4303800501ae 0x1341448a2f0e8a 0x1c0238005836e)) (q (w 0x48414c805c808f 0x62c25c804b16a2 0xe7c03e81891626 0xac0de81b516de) (w 0x11c43678097040a 0x201a025c2890e8a 0x12c44088e505c2 0x11ec394867b0f2a)))))))) (q (q (q (q (q (q (q (w 0x704303844f08e2 0x214127404b8056 0x1c4c3038109028a 0x24c25c404d81ae) (w 0x7ac6c9405988be 0x287c52a414d893e 0xe6c1c885ae836f 0x8c40db812f0a32)) (q (w 0x85c0da86710366 0x164102814d01ae 0x1b3c22787170bda 0x269402584710cf6) (w 0xa9c0f88638836f 0x127c01741cd8966 0x73410b80d70c2e 0x1c5c22f89f30b06))) (q (q (w 0x1b406b402f889e 0x6d4442802f029a 0x1b3c0db8607037a 0x28a036c04b08e2) (w 0x35c38981d7828a 0x201c22f8205029a 0x113c39481b705c2 0x11ec3ca84710cf6)) (q (w 0x1b447288810096 0x2cfc17f83b28097 0x3b6c769831500fa 0x15d444288891106) (w 0x1b3c36181b50c1e 0x11ec3ca876508e2 0x19430382bd0eaa 0x239415a880680db)))) (q (q (q (w 0x1b40de888111be 0xac03280770c0e 0x11c433d844f0e52 0x1b6025847b0f2a) (w 0x3ec696402f805e 0x181a02cc059062e 0x734017805903b2 0x12c22f89f30b06)) (q (w 0x14fc1eb83a8805f 0x16c3dd836d0f5e 0x221444488771106 0xcfc1e2829480b3) (w 0x1e4c404405b9c9e 0xc7402d860911d6 0x53412880d702a6 0xa2451784710cf6))) (q (q (w 0x1d54036802f00b2 0x12c227870b057a 0x1660c088ee805f 0x237c47282b50709) (w 0x113c394802f1102 0x11ec3ca84710cf6 0x1c023802f8096 0x23a40a887e8808f)) (q (w 0x8a413584f080b7 0x25645d88519109e 0x1bb2036c3f300c6 0x13c405086a301ea) (w 0x1464427841f00da 0x18c4ac86f91762 0x391a036c06b07e6 0x28141f686590bca))))) (q (q (q (q (w 0x108c0b389a507fe 0xc1a07dc2610ce6 0x181c0a9c1bd036a 0x21dc67d87ba82cf) (w 0x19cc29b83c5036a 0x1b3c06b81670a02 0x113c23880fb0e16 0x181c0de806d00d6)) (q (w 0x5fc06b4167809e 0x59c1448a2f01f6 0x3ee023800700da 0x128400580ed18e9) (w 0x1642074c0e912ba 0x6064418d711456 0x17d41b3840b0b85 0x52c18d8b0f095a))) (q (q (w 0x60409588eb1012 0x3a406b81310ad6 0x1443038e83037a 0x55c6e284cf009e) (w 0x1ca415e85cf0a02 0x1e54238867b089e 0xd8c144874508f6 0xe744bc83ec8263)) (q (w 0x3dc27c414b84c2 0xd3c303823303b2 0x52c028835b1c8e 0xd8c23886c3057a) (w 0xc1c095805a81ef 0x16e23886cf037a 0x16c0dbc04f0c0d 0x16e09880f701ae)))) (q (q (q (w 0x52c3e2820d0099 0x81c403812306be 0x228c46f88e5056a 0x1e5402d88811196) (w 0x11c423d87290cf6 0x1c07d8363089e 0x126c097404d808e 0x35c10a80f787e6)) (q (w 0x133c0688abf1c86 0x13c29a84a900d6 0x7640c0888081a3 0x1ca430380d700a2) (w 0x113c0278e43057a 0x12a41b184cf157e 0x134027c0d10a6a 0x221a023c007008e))) (q (q (w 0x15cc1d2404d8596 0x63c0b48327038a 0x1aac00f86e90566 0x3740d887d90e7e) (w 0x221c30080bd0b16 0xe8440c88851112 0x11ec3c1844f0e2e 0x133c311818e80a3)) (q (w 0x1172068c48f003e 0x1cfc5d782cd0be6 0x39dc0cd81bb0362 0x28bc2968051036a) (w 0x35c23882890d9e 0x25c04581590c0e 0x132028c5890a7a 0x12c2026c0d71b46)))))) (q (q (q (q (q (w 0xd3411f818f05ae 0x145c2b884cf0a2a 0x11b4242848d039e 0x221c1c68601052e) (w 0x1e0c40c88851112 0x32c040847b0f2a 0xcaa07dc4ff00a2 0x145c03a81238352)) (q (w 0x186428a8ca1044e 0xd5c2b78b3880eb 0x11b418a82590922 0x119c23588db1156) (w 0x48c12e80ed08d2 0x61c5de807d028a 0x40408381030316 0x63c125829714f2))) (q (q (w 0x9440da819b00ea 0x32c584808101f6 0x1ca402884ff0c32 0x11c433d86cf089e) (w 0x1d623d87950f06 0xacc10f827d1575 0x3740c281b10e7e 0x22244438601017a)) (q (w 0x2062278717110a 0x7e40c58cdb1c49 0x2f64c48d63022e 0x240fa86590e05) (w 0x1bdc00b85f28197 0x14b405e81db0146 0x16240d8873f0342 0x6d40d980cb0a7a)))) (q (q (q (w 0x39dc28f84710d9e 0x2f61448a2f01ae 0x82206ec67103f1 0x6cc06580dd19b6) (w 0x20473b81b50a3e 0x28bc03a80d70a5a 0x11c414486cf0cf6 0x1d602885890a7a)) (q (w 0x181a040c20f0391 0x83c053409f813e 0x32e1158606814f 0x7ea076c23d0c0d) (w 0x8c430340fb841e 0x26604c86068207 0x181a049c0930c0d 0x83c12140a5814a))) (q (q (w 0x48e54e8606820f 0x181a097c20f0395 0x83c64241318cfa 0x7161078aac8343) (w 0x181a0e4cccb0c0d 0x344430341cb9b62 0x7666848606839b 0x2a920f1c20f1a31)) (q (w 0x358c30341eb841e 0x7d6426860683e3 0x181a0fcca130c0d 0x83c76b41fb93c6) (w 0x8264e98606840f 0x181a106c9dd0c0d 0x83c41842159c12 0x88670f8606842f))))) (q (q (q (q (w 0x181a111c3130c0d 0x259c3034227946a 0x8ae18b86068453 0x1362116c6670c0d) (w 0x86c3034231841e 0x8ee48686068437 0x181a11ec2f10c0d 0x83c5d7423f8d12)) (q (w 0x600086068487 0x181a125c20f0e25 0x17b4303424d9ad2 0x9562758606849f) (w 0x181a12bc5df0c0d 0x2e5c30342598d5e 0x9a621e860684c7 0x18a2135c5590c0d))) (q (q (w 0x3584303426d841e 0xa1e503860684e7 0x181a14ac35b0c0d 0x83c07c417d82fa) (w 0x83e13b860681f3 0x181a0a1c1430c0d 0x19430341d583aa 0x5de0bb860680cb)) (q (w 0x181a0acc1590c0d 0x64430341c18382 0x1ce01480728323 0x9de05980af0045) (w 0xf0c2d480291235 0x62c01980350206 0xce00380a50286 0x1b3c545808d0f75)))) (q (q (q (w 0x21ec23d84710eca 0x27144c6408d9102 0x23444241039c36 0x1cca046c033110e) (w 0x6f40bf42998136 0x1b3c517817f836a 0x1cc150c4710512 0xce04680070066)) (q (w 0x21ec443830f1109 0x32a2046c87d1032 0x3940e68509022e 0x1f40c4818b0202) (w 0x88a0e6c0731a9e 0x24c10a815f05c6 0x85612782210436 0x22a440e80c11155))) (q (q (w 0x30644e889f114e 0x93c10a8bb70399 0x1c2c04680c10542 0xcc0038073089e) (w 0x7361e9863e8183 0x238c47088e51146 0x1c03980c11182 0x5c417240338066)) (q (w 0x9046258aeb019a 0x25604a8ae507ee 0x9dc3e581510f61 0xa46dd8ea3044a) (w 0xe52060c1bd00e6 0x2adc0da81bf1c36 0x25401482990182 0x1b0c23d872f037a))))))) (q (q (q (q (q (q (w 0xcc0bb84710d9e 0x5fc43d40c1800e 0xa243678a2f0182 0xcc0bb807308e2) (w 0x386c37640c1800e 0x19540c98ab7100e 0x25406088c10f8a 0xcc00380290532)) (q (w 0x363c7798656812b 0x4c37b86e31312 0x61c5de8ed5028a 0x2fc5ec819f0202) (w 0x11c4367815301de 0xbe457581bd051a 0xa41208c4b042a 0x254019800700e6))) (q (q (w 0x33613b863e8183 0x1cc45487bd1156 0x5441508e8082a3 0x1c2c23886c3037a) (w 0x21ea0a8c073089e 0x3040db81510542 0x254019800700e6 0x12441e28c628183)) (q (w 0x90417c828d0c7e 0xf5431f415188ee 0x239445181510f8a 0x25406088c111c6) (w 0xce00380730066 0x2940e08e4f0445 0x3060c184a6812b 0x4040a8c41505d5)))) (q (q (q (w 0x7740c38cdb02a7 0xb344f582b1028a 0x11c433d82a705ea 0x393c024417184a2) (w 0x1267518de7044a 0x11ec39780c102e2 0x150405b40c180e6 0x23040398ee1015a)) (q (w 0x1f0444e81b51cee 0x1c2c060887b118a 0xa2422786cf145e 0x2545db89a508e2) (w 0x1cc12781d5042a 0x60a04ac033000e 0x394080815f0a9e 0xa645728b59028a))) (q (q (w 0xce01980070052 0xe5455b8e1b037d 0xa414c8095055e 0x1c23886cf0066) (w 0x1cfc2f980a28067 0x6f40dd81b111ca 0x21ea051c1b51cee 0x105478580a30066)) (q (w 0x11c414486cf145e 0x2542c4800700e6 0x135410581868067 0x28c1a288890202) (w 0x11c436784151e16 0x6d2056c289145e 0x11c4367887b1a5e 0x25401980ad012a))))) (q (q (q (q (w 0xce00380730b12 0xd8408c809303ed 0x18fa04ac11915d6 0x7b404a8059176e) (w 0x1cc03282b905b6 0x2b60038033036e 0x62c07283110241 0x20c11080930d0e)) (q (w 0x2b140c840838052 0x12d40f882330127 0xecc7278e74816f 0x2edc05b8ea31bce) (w 0x6dc056808300b2 0x1e543b282b905b6 0x27d4238867b08f6 0x1cc0198065057a))) (q (q (w 0xcc0f44059800e 0x64046406580b2 0xcc16d8059000e 0x377400c87ba8107) (w 0x3502046c44f0e16 0xfdc6ce8f0f14e2 0x1c0148b5900ca 0x73447240658066)) (q (w 0x20c47088c111c6 0x602041c00700e6 0x27d400c888909aa 0xeac47240ad857a) (w 0x312c16680ad11c6 0x19400e808304ca 0x1cc01982db00b2 0x3343dd4065800e)))) (q (q (q (w 0x6f400c88871112 0x20e03984710d86 0x18fc05980af1c09 0x220447188e50f8a) (w 0x1b0c03280f90106 0x164003807308e2 0x80a032c03305b6 0x6f400c80bf051a)) (q (w 0x11c4367847b0f2a 0x20e01982db00b2 0x2be440810511c9 0x4040568b5910ed) (w 0x2bc00c808310f6 0x16403284710cf6 0x1c039803305b6 0x79c00784b48107))) (q (q (w 0x7404688810caa 0x2adc081400f80e6 0x1bb200ec2af072a 0x2adc4038e1b138a) (w 0x6436486550326 0x3e4007801d0256 0x19423886c30106 0xcc16d8059000e)) (q (w 0x386c11e898c801f 0x21ec157839503e2 0x760be81588033 0x38c0c78e1b08b5) (w 0x4c40f887030cb2 0x16632f87dc8067 0x64c28f80331b76 0xa44578e77032a)))))) (q (q (q (q (q (w 0xa24517867b04a2 0x1b3c0da81b3003a 0x25400c807308e2 0x232200ec007001e) (w 0x386c639880100fe 0x9bc3f081f11316 0x6cc098801d118e 0xaf436789f5036a)) (q (w 0x64128807308e2 0x275200ec007012a 0x7c40b881a900ce 0x6d40d981310092) (w 0x11ec238872f0d9e 0x2f4c04a80730052 0xcc35f83c88067 0x741348159176e))) (q (q (w 0x3c00380950032 0x8cc04985e0803b 0x98c510807d013e 0x63c11e820f02da) (w 0x22bc0d9819301c6 0x1e543b28251036a 0x11c433d86cf08f6 0xaf44fa8289145e)) (q (w 0x64039844f0e16 0x7416d82b9012a 0xf1405b4033800e 0x62c1358b511a5a) (w 0xa40528229041e 0x393c09f82228093 0x64c40740658c2a 0x1946f38179016e)))) (q (q (q (w 0xcc10880491442 0x1d943ca867b13ea 0x6423d8471057a 0x7416d82b9012a) (w 0x6600780070052 0x87c55d827d0309 0x21e444388890c02 0x12da00ec2891352)) (q (w 0x5141b4403388f2 0x4040858187057e 0x1242f9854e8093 0x66c0dd81b10e7e) (w 0x28bc00e81b51cee 0xa423882890d9e 0x1c00c853d00e6 0x263200ec00f0b12))) (q (q (w 0x45c0898a990112 0x1f640c38189054e 0x105426e8b19028a 0x6443d888909aa) (w 0xa244d4800f0422 0x19600e800700e6 0x59408081d7030d 0x19e14682a714f2)) (q (w 0xd4c0a28153030d 0x26a403382f5059a 0x11c436782510512 0x19c07588c880cf) (w 0x1940da819b0376 0x11c414486cf145e 0x162400c853d00e6 0x3c00e80070c2a))))) (q (q (q (q (w 0x263c5408876803b 0x13746af8d9b06da 0x167c0808187028a 0x27d413c887900e6) (w 0x11c415e86cf0cf6 0x6400e82db0052 0x1fcc0c44019800e 0x161a032c029030e)) (q (w 0x6400780678c2a 0x30c003400f803a 0xa8c40d4007801e 0x56404b80751532) (w 0x1fba007c007008e 0xa3453c810902c2 0x35c01582051532 0x11ec3ca808b00ea))) (q (q (w 0x19ec367844f0e52 0x11c0ac809708e2 0x87a007c00f000e 0x22244438abb0502) (w 0x114200cc44f0e2e 0x1cfc02482bf0832 0x6473b81e50362 0x66401180910376)) (q (w 0x8cc20f801980fa 0x5f428c80d708da 0x3241088959068e 0x1b0c517800f07e6) (w 0x113c23882890e2e 0x11c29e80070b12 0x180476984ae801f 0x1344438415003e)))) (q (q (q (w 0x196c30c861501ae 0x1c023863d057a 0x7600788831112 0x14dc0d58237050d) (w 0xf141ee860d05b2 0x356c1d98569038e 0x1c00f87f91da6 0x7e2db887d1032)) (q (w 0x9e405281230451 0x6d406b81b3026e 0x19ec51786190c2a 0x11c4144865b0d9e) (w 0x3e023800f0c7a 0x2941078d471c95 0x114c14080228107 0x158c18a807d0922))) (q (q (w 0x12f4741846d0466 0x8e28c8b490402 0x1e2007c00f0039 0x12a00ec00700da) (w 0x1c00e804b809e 0x11b41198018803b 0x25641a38519097a 0x162402883f302fa)) (q (w 0x11c4361844f0e2e 0x3c0398289145e 0x66003801d0a7a 0x1cfa028c0870fb1) (w 0x29e40dd81b10092 0x3c2c02881b51cee 0x56454c8415051a 0x640158459040a))))))))) (q (q (q (q (q (q (q (q (w 0x25c2c4801d0a7a 0xa2451784710d9e 0x660078073000e 0x1c1b1802f0009) (w 0x221400f804c803b 0x22243dd8883110e 0x11ec3ca87650052 0x1c0078019012e)) (q (w 0x9e40688082803f 0x19ec3678029026e 0x641448a2f08e2 0x7c0078073000e) (w 0xd1c1638022803f 0x7c1f9817d12b2 0x1b0c22787170052 0x1cc00384710cf6))) (q (q (w 0x1fa200fc00f0032 0x3143f5402381b2 0x8c0bc89470472 0x392c041805100fa) (w 0x7c0158211040a 0x1e54014801d012e 0x1b0c227872908f6 0x1c00c84710cf6)) (q (w 0x1c022800f801e 0x1b3c51780a28033 0x220441784710512 0x1cc00c81b702ce) (w 0x660038589008e 0x171c1668cdf1035 0x389200ec889110e 0x2f40d98b13007a)))) (q (q (q (w 0x7412881b51cf2 0x371426780e901ae 0x1b3c00781570a02 0xa2451784710cf6) (w 0x7600c800700ea 0xf442b1808118d9 0x121424681cf010a 0xe3414b84cf052a)) (q (w 0x9840a586191612 0x1f6443b87bb0c02 0x21f44448887009a 0x1ac2e78589001e) (w 0x1c2c23d87950f06 0x640038075089e 0x3b4065401f803a 0x29e414b81628047))) (q (q (w 0x2c2410381010a9e 0x3c0a5861903a2 0x30342a7402b800e 0x39e40a2803d1c4a) (w 0x8c01580d70496 0x37412881b50366 0x19ec517801d003e 0x1ac23882890d9e)) (q (w 0x1c007801900ea 0x7602580068033 0x206a00fc2a71bf9 0x127c0a68c690c22) (w 0x305c6fc402b800e 0xc7c23982530a2e 0xe642288151004a 0xac06b84150212))))) (q (q (q (q (w 0x206443e88770fb2 0x1ca438b8007001e 0x3c9c60a4025889e 0xae24f851704b6) (w 0x185412a8e790e05 0x39e4712403d81ae 0x7c30a845f1c96 0x35c003801d17a6)) (q (w 0x42c0f2816a808b 0xa340a28a7909fa 0xf40228a990496 0x6cc0cd802b01ae) (w 0x7c01280dd036a 0xa24367867b145e 0x18545e9821108e2 0x1c00c801d0a7a))) (q (q (w 0x15ea00cc589001e 0x239415a828508fe 0x16c44088e311be 0x11ec3ca84ff000a) (w 0x11c433d844f0e52 0x11c03980070032 0x136c39b821e800b 0x221c44285b70abe)) (q (w 0x1e543b288891106 0x76003801908f6 0xcf459383510a35 0x2c6c173855d0c32) (w 0x76c475402584aa 0x9e4467802b91d2 0x6d40d9819b004a 0x1b3c007852301ba)))) (q (q (q (w 0x6400284710cf6 0x125200ec01d000e 0x1f474383af0796 0x5140a481470312) (w 0x35c1b6827f0bce 0x1c2c0ab80e90ff2 0x21dc43e8819089e 0x256c0264025800e)) (q (w 0x1ac3dd80250c7a 0x2f8400788891106 0x1400c8007003a 0x9e40d98022801f) (w 0x19ec36780dd036a 0x20cc015402388e2 0x64002800f119e 0x1600e800f0046))) (q (q (w 0x1c0028067005d 0x130c254400f8032 0x64007804f17c2 0xb82002c005000e) (w 0x11c43ca87290cf6 0x1fdc42e82f3089e 0x14439800701aa 0x1e26f81c6800b)) (q (w 0x364c28b835918c1 0x82a007c49f0c2e 0x32943a34019899e 0xc2c13d83bf062a) (w 0x89c47d8340803b 0x963a383be8047 0x2aea015c2c51575 0xac18e82931db2)))))) (q (q (q (q (q (w 0x2bc440f402f9c1a 0x2aec18e8ed8807b 0x1f9a015c02b1c1a 0x12022c7dd15e2) (w 0x1de41f840478556 0x12e46180499182 0x12026c2dd0009 0x574002404f8c76)) (q (w 0x16e0aa800480a3 0x12033c2c10009 0xb7c002406d82b6 0x1e6164800480eb) (w 0x12041c2c30009 0x275c00240878576 0x23648480048117 0x12049cc490009))) (q (q (w 0x76400240959c42 0x28e0e98004812f 0x12023c0471b01 0x273c00240ad83ea) (w 0x2ce0fc8004815f 0x1205bcaa70009 0x29bc00240bd96d2 0x31610680048183)) (q (w 0x12064cf070009 0x3c1400240cb9e06 0x3467098004819b 0x1206ac2170009) (w 0x2bcc00240d985de 0x38e635800481bb 0x12072c7210009 0x8ec00240e9865a)))) (q (q (q (w 0x3b611f800481d7 0x1207ccec50009 0x93400240018002 0x37e06f80048207) (w 0x12082c2570009 0x271c002411984b2 0xee01d80048247 0x1206dc0db0009)) (q (w 0x2a1c059400582ea 0x25c059412b809e 0x25e02789a50256 0x2ce29985310c65) (w 0xe0420a84110925 0x4ae1b2837f043a 0x148401283030781 0xd405681fa804b))) (q (q (w 0x3ac0e58023006e 0x186c0498037814a 0x6c0f940ad820a 0x41423d872f01ae) (w 0x182420a82828037 0x230c098c89d063a 0x28bc00d88651182 0x35c05682891352)) (q (w 0x6e082861b0126 0x3ac0e58bc50045 0x3782056c105014a 0x22c062818700b6) (w 0x164080822b03e2 0x35c06180330b3e 0x41430d8093015a 0x140c20a81ee8067))))) (q (q (q (q (w 0x4a406b803308ee 0x186c049801b015a 0x4c44604033820a 0xa244d48a2f0066) (w 0x6c09480c3015a 0x41406b861b0126 0x2b407681428037 0x32c2f3881e8067)) (q (w 0x1660368051028a 0xce05280330315 0x36c0e580350045 0x41405280eb03f6) (w 0x14e23c80528047 0x26401ec03d0dd9 0x11408981030392 0x35c02981870202))) (q (q (w 0x8c082844f0e2e 0x11602980448133 0x27c116818d0202 0x8c22780990e2e) (w 0x25a011c10501ae 0x377c72840998066 0x1b4028805b028a 0x40408b8044814b)) (q (w 0x1ca4052871704e6 0x35c0118033089e 0xeec1804023820a 0x434084810b0696) (w 0x97c147870b0e52 0x230c2278a150732 0x219404b84150386 0x227418e8825117a)))) (q (q (q (w 0x187401180331182 0x6e08280d70036 0x21ba011c04d19bd 0x21c443688730c96) (w 0x3a4670829e812f 0x40400089f30056 0x8840c38189080a 0x6428d8b0b020a)) (q (w 0x1b437d40198a2e 0xa6c0c3827300b2 0x11b42288bf30202 0x46401984150032) (w 0x24c227871701ae 0xda00cc1050c36 0x22c40f4037820a 0x404f8c030056))) (q (q (w 0x6241e2810100fa 0x414104851b030e 0x1c5c385803701ae 0x41430d8093089e) (w 0x6600c801a8003 0x186c32d8067032d 0x30c42cf402b820a 0x64015800108da)) (q (w 0x608280d70036 0x39d46c7829d1081 0xa2c3ac86a31642 0x26407c81b70066) (w 0x6082803b0002 0xd2418c84d71b19 0x6e1bb8d2e8033 0x239447582ed1cfd))))))) (q (q (q (q (q (q (w 0x103c739402b82d2 0x1e2019cb211082 0xde02785ad0c92 0xee124829101dd) (w 0x19e14589110121 0x20a03cc04d1e55 0x2932048c04d0f42 0x39fc2b1839f0466)) (q (w 0x1fba04cc28b1252 0x8c204fc8f119d6 0x34a447d40a58c32 0x2b60f181af0012) (w 0x29a061c1a501c5 0x3160c48187005a 0x185406dc0810e05 0x3b607d80e281d7))) (q (q (w 0x63419885e305f5 0x622077c001014e 0x3cf44c54103811e 0x4164c4881f0dde) (w 0x5942898c011a85 0x35c4ba8717021e 0x43e1fc88c28217 0x4660d281a70105)) (q (w 0x144a094c04f146d 0x4c63ee87b107aa 0x105426a866d098d 0x1fbc08683cd0386) (w 0x1f443eb87dd0fce 0x1c5c02980450a26 0x11622789750e52 0x2274432810f1181)))) (q (q (q (w 0x13c06c80c2821b 0x38c54b80c281b3 0x36e32c80da821f 0x49606b8dbb0249) (w 0xf0a09bc04f12b5 0x33a09fc06908c2 0x1c6076865900e2 0xec407680350251)) (q (w 0x2a2005c00b0142 0x2a608f806d0c32 0x4a094c06101c5 0x13c06c80a3009a) (w 0x23241368ac48147 0x17c40f4143918a 0x62450e80890dde 0x42002c057000a))) (q (q (w 0x1e4008405781f2 0x2ec0a1405f820e 0x113c23d89750eca 0x145db80ef00be) (w 0x257405182db0002 0x36ac04283ae800b 0x197405d889d0f82 0xc54227870b12ea)) (q (w 0x186400281e30b7e 0x28c16d80010a46 0x2aa405f405f92ba 0xa3408080c70112) (w 0x90417c81870312 0x444791801480f3 0xb6c02b881f1316 0x1403c844f0e16))))) (q (q (q (q (w 0x17c05184710d9e 0x106c0f040858002 0x3c540dc809d0642 0x231c46483290076) (w 0x219469788c1142a 0x21405d88bd113a 0x1d143aa800500f2 0xa2415e89750d9e)) (q (w 0x402f844f08e2 0x2dc4ae80a305b6 0x1cbc57e8104800b 0x2f46bf403b88f6) (w 0x50c08581f30692 0x1cbc227803b176e 0xb6c06b847b0eca 0x1e406d80c28077))) (q (q (w 0x11c4367852315fa 0x36c087405f8002 0x1bb203cc5230002 0x207c4d681110b22) (w 0x37c02b80f2810b 0x21408680530262 0x1cbc01d805f00f2 0x400280d708f6)) (q (w 0x43201dc0a305b6 0x49406b852301d6 0x112029c0010116 0x14b4029810b0b7e) (w 0xec069808b024a 0x35c2278289145e 0x40518523000a 0x2408180c4800b)))) (q (q (q (w 0x24a002c001000a 0x164020800999b6 0x6940d681a91082 0x140368051008e) (w 0x21c123811a8077 0x1440498cdb03ba 0x140548001134a 0x1302020c03b1842)) (q (w 0x502022c4670812 0xff44af802702f6 0x17bc23680450c2e 0x10450e82e90266) (w 0x113c39489751842 0x1402d8145023e 0x287426e403b8076 0x16c01d80d70083))) (q (q (w 0x252a002c005028a 0x25d40338115097e 0xee04a844f03ba 0x8d431580f10431) (w 0xe7c1ed848303fe 0x21c43e587ed097e 0x4e474c80b3045e 0x28742c4814f0032)) (q (w 0x11ec3ca844f12ea 0x6623886c30332 0x29fc25f81dd006d 0x6443288c91182) (w 0x13c56e847b0f2a 0xec2e78093134a 0x2d6403e8137134a 0x364068811d031a)))))) (q (q (q (q (q (w 0x10744ae8001009e 0xef43e44019800a 0xe4c1a480b11296 0x77400d80490156) (w 0x38c50e811500d2 0x113c4ba80d10186 0xa243a284710d86 0x14572800105b6)) (q (w 0x249c1848274806f 0x25d403d834908da 0x1d1423886cf089e 0x2ba01dc4a30512) (w 0x28b40ee80f9059a 0xec464804b118a 0x6c50e847b0f2a 0xb6c2278975022a))) (q (q (w 0x347c01f87ca8077 0xfe03d8139120e 0xec01f82130a39 0x25d450e81150036) (w 0xb6c1448745089e 0x271403a81188037 0xdc32c801a8077 0x2574000852303d6)) (q (w 0x107401d8ae50032 0x26c09f401b800a 0x30c071865b1d76 0xde401c4037883a) (w 0xe604d8011077e 0x1c437681bd00b9 0xa243a284710d9e 0x26b420e852303d6)))) (q (q (q (w 0xd2423683c50072 0x196420e800104ce 0x126402e4037806e 0x34bc460818d003a) (w 0xe8401b8865132e 0xa243a284710d9e 0x148c0f5803b143a 0x1420e80190002)) (q (w 0x26c067401d8036 0xf147878025062a 0x1d1413383490272 0x9629181eb0512) (w 0x231c3f0894f0645 0x9443289971a5e 0xec50e801b003a 0xb6c23886cf0742))) (q (q (w 0x1074000852303d6 0x2dc002801912ba 0x21042da86328033 0x377c0d485ad1326) (w 0x14402381a5035a 0x13c56e806d00b6 0x257c09783c08037 0x2a408f83371842)) (q (w 0x14000801b0142 0xf141dc401b8032 0x132c1a4831506ca 0x5140238ddf019e) (w 0x1ca4036805b00a2 0x7629180a5089e 0x6c00e80a10ead 0x14000801900a2))))) (q (q (q (q (w 0x53c07e88648033 0x67400dca1d089e 0x1406b853d01ba 0x275400c804f01a2) (w 0x1bfc1ba821c803b 0xf6c1f084151ca2 0x1ca41a48e9d08de 0xa24517852d089e)) (q (w 0xe0c03e80b4804b 0x31e4096866b00de 0x131c02a80bf06ca 0x3944084847d08e6) (w 0x200469787e1082a 0x16ac296802510ca 0x171439486cf145e 0x113c23882890036))) (q (q (w 0x28742c480d70742 0x406c89d5003a 0x3440028ae50032 0x1ca46a5401b809e) (w 0x28741e18365089e 0x6c05083b1006a 0x35c002804f01a2 0x350464e401b8032)) (q (w 0x1f4c09583b90862 0xf142368ef30dde 0x347c23c84750a1e 0x5432c834904ce) (w 0x6b40d1898b1312 0xec50e852d01da 0x11ec397852315ca 0x6c0008289145e)))) (q (q (q (w 0x1400c812301ae 0x347c04c8002802b 0x11e42d584130fae 0xb6c23d872f04ce) (w 0x7140b9400381ae 0x54200ec2671b76 0x1f846dd81090c2a 0x91400e88650ba6)) (q (w 0x2b9406880d5143a 0x422787170a46 0x6409180d70036 0x9600a89d5000a) (w 0x35f200ec01d01ad 0xde43287e1082a 0x35fc04680e1030d 0xdc00e8039899e))) (q (q (w 0x9432c81e3062a 0x1c5c291800515ca 0x35c00d8001089e 0x7600a89d50032) (w 0x1f400186091181 0x28741228d0f031a 0x48c57280d101aa 0x28bc00a89d5000a)) (q (w 0x6c00082db0512 0x9600e801901ae 0x11e423a812b077d 0x143c1e2807d1d3a) (w 0x1cbc289800304ce 0xa24517852d08f6 0x42429c400381ae 0x158c20a846d1b76)))))))) (q (q (q (q (q (w 0x285428e85d30fc2 0x113c38b88651a5e 0xe4001403781ae 0x740128659006e) (w 0x6c572801513aa 0x1400c81230002 0x400d81230016 0x137406b4003800a)) (q (w 0x16c50e8145000b 0x28a001c0190006 0x2e0c38189005a 0x19409280f90025) (w 0x4a407640138052 0x6240168080802b 0xa4c4544019830e 0xf42cf805708ee))) (q (q (w 0x196400c8e25021a 0x1c5c0098113002a 0x40058523089e 0xb408080730052) (w 0x4e00181870312 0x6607a83610181 0x265a00dc06506ba 0x6c08980e91bc2)) (q (w 0xe840918ae51a1e 0x61c0c4802d0026 0x16c02040138006 0xc0398013028a) (w 0x145c20189a08007 0x167c236851b0f6e 0x27cc19e81e3005e 0x4e06b844f0e2e)))) (q (q (q (w 0xbec37d80070de5 0x1ac009825d023a 0x20c32c82cd00ea 0x2bf468780fb01aa) (w 0xb4080800115ca 0x148c00181870312 0x24400840078016 0x61c01680a700c2)) (q (w 0x3c09340138312 0x48c0f58063035a 0xb4000811d0026 0x148c00181870312) (w 0x146a007c0070016 0x68454c83b50c5e 0x35cc33b401383c6 0x4c1a0872d03fa))) (q (q (w 0x196400189f30002 0x4c05c83628027 0x23a2009c5230006 0x27c01584df0766) (w 0x1d943ca8745012e 0x11ec14482cd0e2e 0x90c0c780ad089e 0xf141f983b504ba)) (q (w 0x35432c80131752 0x34b412580e70032 0x1c00780d70242 0x404000800b0a46) (w 0xc0c38189005a 0x264c302825c800f 0x17c26786fb1312 0x8c572833915fa))))) (q (q (w 0x22c06c8015003e 0x40c48187005a 0x2e003895d0006 0x3e0118011014d) (w 0x1bdc26782cd0b8d 0x48c24781191312 0x5400f800b001e 0xb4003808b01b2)) (w 0xc00081870312 0xf 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,46),(1,224),(2,14362050586),(3,154),(4,1058470171071824010),(6,1474695),(16,1777718),(17,1482905),(25,14020579437298580332604),(38,1548469),(39,2056427),(40,1269899),(44,927826744383086699),(45,1286299),(49,132506252402895),(54,1269907),(59,123708950937745),(63,1558314196385636378),(67,12684976283),(73,2015467),(74,131957167767722),(79,12618689922696127111190),(84,127008022683783),(100,136349844815992),(101,10402971676),(102,131951798304880),(107,1753174),(110,16712032487),(114,129205234204842),(123,9187564045425270505679),(124,2039989),(131,131953274781743),(154,14228750536),(158,71032730799067961723314311),(183,68010047157495888950247560),(189,12416393351),(199,136355549249564),(210,94018043199622),(212,124804368777350),(214,99515601338502),(239,851266099869589617),(264,16712081639),(289,131954012979247),(304,132506252443863),(312,14832836817),(324,420),(432,1474731),(433,1085496168493621455),(551,428),(555,16711647403),(557,9224453029967760015494),(573,413),(583,123709823770777),(603,48384350543897),(622,6174728218),(659,16577749207),(662,24832032869),(719,5906292758),(741,15906717917),(787,8154433776309922652310),(814,136355616325777),(825,1117025214175879373),(893,1053922586415644778),(907,3514711),(916,3514715),(1040,235851083235354),(1197,16779108567),(1205,1013428123927216264),(1220,80273610948732),(1234,1884387),(1273,15101141148),(1298,16617114724944771758837143642447208454),(1303,3449203),(1307,1053956125546889354),(1344,13892763783),(1357,16712130787),(1371,13892788359),(1384,9150670557827942711496),(1414,1117016417008984216),(1522,1441853),(1529,188022394642502),(1552,14429593735),(1592,972895731106103431),(1702,1126031864010391722),(1711,190221350682650),(1773,14832787611),(1850,16107602032),(1892,9150598488137800417432),(1894,614090803336724210853124178064),(1925,24830951459),(1938,995394484165582994)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2521674 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x14437d80591311 0xd84004400b80da 0x269407c800700a2 0x694004400f81ba) (w 0x2c07c800c8013 0x39d2007c007001e 0x324072865d03be 0x1440d281ad1312)) (q (w 0x3c003806d00b6 0x4e03f809e8023 0x63c22787170e52 0x35c76481010806) (w 0x440478c210316 0x16c00189f3028a 0x22008c00f000e 0x1c03680510352))) (q (q (w 0x269409e818a8013 0x3b34043895b023e 0x31c200ac04f0486 0x376c33984f10876) (w 0x16c4ad8261023e 0x660278003000e 0x167c5f98a250fb9 0x145c2368021096e)) (q (w 0x357c26e8f0b099e 0x1ca4517852d082a 0x35c22782890e2e 0x6e5868135084a) (w 0x2400b80150032 0x27cc0a280010022 0x3c003805b0006 0x27cc0a2801a8023)))) (q (q (q (w 0x5c007805b0006 0x5600380110016 0x36121804d0019 0x172c313827115a1) (w 0x62c018800d04c2 0x54610811f0152 0x27cc00780110016 0x1c001805b0002)) (q (w 0x3fc0bd813a801b 0x62c013816f0956 0x16c004800f822e 0x34011800700da) (w 0x3c00540098006 0xc00680230012 0x26003806d00b6 0x252005c08708ad))) (q (q (w 0x2f92006c0931536 0x16c0668033020e 0x1c000847b0f2a 0x2a0401a8a36801f) (w 0x144006800f0142 0x3e402d800900ee 0x2e00380030016 0x18c10880f706c5)) (q (w 0x2e00480030016 0xf0c1b28821089d 0x2694293855101ae 0x116c0438d4d0142) (w 0x1440a280010486 0x1c02d807700da 0xc0048093009e 0x18c1f98ec8801b))))) (q (q (w 0xc4f9800b0012 0x35a008c00700b6 0x1ca4080811f0026 0x3c2278a810e2e) (w 0x63c121800d009a 0x400580770022 0x1c02d81450006 0x25ac00240018012)) (q (w 0x123c4f980431e4a 0x6b44c484df00ee 0x240008ab70196 0x514028805b00da) (w 0x3000e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  intro h45 h55 h57 h59 h61 h79 h80 h84 h86 h91 h95 h96 h97 h109 h111 h119 h126 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2521674 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3952,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1081 18),Z2055,(R u57 Z2966 57)⟩,⟨⟨Z306,Z4059,Z306,Z306⟩,Z1349,Z2235,Z3368⟩,⟨Z512,(R u34 (R u1 Z1669 1) 34),Z2446,Z3670⟩,⟨(R u79 Z761 79),Z1905,(R Z2695 u84 84),Z3854⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3995,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1155 u55 55),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3086⟩,⟨⟨(R u79 Z344 79),Z4107,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u96 Z1432 96),Z2256,Z3475⟩,⟨(R Z562 u91 91),Z1765,(R u57 Z2499 57),Z3733⟩,⟨(R u18 (R u1 Z840 1) 18),Z1958,Z2734,Z3879⟩⟩,⟨⟨⟨Z185,(R Z4016 u126 126),Z185,Z185⟩,(R u96 Z1228 96),(R u98 Z2160 98),Z3190⟩,⟨⟨Z385,Z4135,Z385,Z385⟩,Z1493,(R u45 Z2283 45),Z3542⟩,⟨(R Z616 u80 80),(R Z1796 u97 97),Z2598,Z3774⟩,⟨Z937,(R (R Z2009 u111 111) u119 119),Z2768,Z3909⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4038 u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1293 18),Z2216,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z434 65),Z4154,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1532,Z2341,Z3611⟩,⟨Z671,(R u98 Z1840 98),(R Z2646 u119 119),Z3817⟩,⟨Z1027,Z2029,Z2897,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3956,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1093 18),Z2064,(R u57 Z2972 57)⟩,⟨⟨(R u79 Z328 79),(R Z4064 u126 126),(R u79 Z328 79),(R u79 Z328 79)⟩,(R Z1366 u59 59),Z2241,Z3397⟩,⟨Z522,(R u98 Z1736 98),Z2456,Z3684⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u34 Z1916 34),Z2700,Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4002,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1176 u95 95),(R u34 Z2122 34),(R Z3096 u59 59)⟩,⟨⟨Z353,Z4112,Z353,Z353⟩,(R (R Z1444 u84 84) u91 91),Z2261,Z3493⟩,⟨Z572,Z1770,(R (R Z2539 u97 97) u121 121),Z3739⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1979 u55 55),Z2746,Z3883⟩⟩,⟨⟨⟨Z194,Z4022,Z194,Z194⟩,(R u57 Z1239 57),Z2174,(R Z3198 u61 61)⟩,⟨⟨(R Z400 u80 80),(R Z4140 u126 126),(R Z400 u80 80),(R Z400 u80 80)⟩,(R Z1497 u95 95),(R (R u45 Z2299 45) u61 61),Z3575⟩,⟨(R u45 Z627 45),(R u34 Z1802 34),(R (R Z2620 u55 55) u59 59),Z3791⟩,⟨(R (R Z964 u84 84) u91 91),Z2014,Z2782,Z3914⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4043 u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1306 18),(R Z2221 u111 111),Z3317⟩,⟨⟨(R u65 Z447 65),Z4160,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u63 Z1568 63),Z2368,Z3633⟩,⟨Z694,Z1855,Z2654,Z3828⟩,⟨Z1039,Z2040,(R (R Z2906 u119 119) u128 128),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3981,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1130,(R u57 (R u45 Z2070 45) 57),Z3007⟩,⟨⟨Z333,Z4091,Z333,Z333⟩,Z1398,Z2245,Z3427⟩,⟨(R Z534 u15 15),(R u98 Z1742 98),Z2461,Z3718⟩,⟨Z790,(R u98 Z1936 98),Z2719,Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4006,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2134 34),(R Z3118 u128 128)⟩,⟨⟨Z363,Z4117,Z363,Z363⟩,(R Z1469 u61 61),Z2267,Z3505⟩,⟨Z588,Z1780,(R u34 (R u18 Z2560 18) 34),Z3759⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86),Z1985,(R Z2750 u119 119),Z3895⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4027,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u57 Z1248 57),(R Z2193 u59 59),(R u63 Z3235 63)⟩,⟨⟨(R Z405 u80 80),Z4144,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1508,(R u45 Z2330 45),Z3582⟩,⟨(R u79 Z645 79),(R u98 Z1826 98),Z2634,Z3799⟩,⟨(R u18 Z972 18),Z2018,Z2871,Z3920⟩⟩,⟨⟨⟨(R Z273 u2 2),(R Z4048 u91 91),(R Z273 u2 2),(R Z273 u2 2)⟩,(R u82 Z1325 82),Z2226,Z3328⟩,⟨⟨Z471,(R Z4167 u126 126),Z471,Z471⟩,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R (R Z2380 u109 109) u126 126),Z3641⟩,⟨Z705,Z1868,Z2665,Z3832⟩,⟨Z1063,Z2044,(R Z2911 u128 128),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3985,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1151 u55 55),(R u57 Z2080 57),(R u127 Z3061 127)⟩,⟨⟨(R u79 Z340 79),(R Z4101 u126 126),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1410,Z2252,Z3439⟩,⟨(R u79 Z545 79),Z1752,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3724⟩,⟨Z830,(R u98 Z1944 98),(R (R Z2726 u55 55) u61 61),Z3875⟩⟩,⟨⟨⟨Z139,Z4010,Z139,Z139⟩,Z1192,(R u98 Z2152 98),(R Z3123 u128 128)⟩,⟨⟨Z378,Z4122,Z378,Z378⟩,Z1479,(R u45 Z2277 45),Z3536⟩,⟨Z611,Z1791,(R u98 (R u82 Z2586 82) 98),Z3763⟩,⟨Z926,(R (R Z2005 u111 111) u119 119),Z2756,(R Z3901 u91 91)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4032,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1283 u91 91) u121 121),Z2200,(R u127 Z3253 127)⟩,⟨⟨(R u1 Z420 1),Z4150,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1520,(R u45 Z2335 45),Z3594⟩,⟨Z652,(R u98 Z1836 98),(R Z2641 u119 119),Z3806⟩,⟨(R u18 Z985 18),Z2025,(R Z2880 u55 55),Z3924⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4054,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,(R u82 Z1332 82),Z2230,Z3337⟩,⟨Z498,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R u63 (R u45 Z2394 45) 63),Z3651⟩,⟨(R Z720 u80 80),Z1882,Z2678,Z3839⟩,⟨(R Z1070 u86 86),Z2051,(R (R (R u57 Z2934 57) u59 59) u61 61),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3953,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u18 Z1083 18),Z2057,(R u57 Z2968 57)⟩,⟨⟨Z307,Z4060,Z307,Z307⟩,Z1355,Z2236,Z3380⟩,⟨Z515,(R u34 Z1719 34),Z2448,Z3680⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u34 Z1906 34),(R Z2696 u84 84),Z3858⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3996,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1156,(R (R (R Z2116 u97 97) u109 109) u121 121),(R Z3092 u59 59)⟩,⟨⟨Z345,Z4108,Z345,Z345⟩,(R u96 Z1433 96),Z2257,Z3488⟩,⟨Z565,Z1766,Z2511,Z3735⟩,⟨(R u82 (R u65 Z859 65) 82),Z1959,Z2743,Z3880⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z4017 u91 91),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R (R Z1231 u84 84) u86 86),(R u98 Z2161 98),Z3194⟩,⟨⟨Z386,Z4136,Z386,Z386⟩,(R Z1494 u95 95),(R u45 Z2289 45),Z3543⟩,⟨(R Z617 u80 80),Z1799,(R (R Z2615 u55 55) u59 59),Z3784⟩,⟨Z938,(R (R Z2010 u111 111) u119 119),Z2776,Z3911⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4039 u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1297 18),(R Z2217 u111 111),(R u63 Z3269 63)⟩,⟨⟨(R u65 Z437 65),Z4156,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 Z1538 96),Z2343,Z3613⟩,⟨Z674,(R u98 Z1841 98),Z2647,Z3823⟩,⟨Z1032,Z2030,Z2898,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3957,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1094 18),(R u45 Z2065 45),Z2977⟩,⟨⟨Z329,Z4081,Z329,Z329⟩,(R Z1367 u59 59),Z2242,Z3399⟩,⟨Z528,(R u98 Z1737 98),Z2458,Z3686⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u34 Z1917 34),Z2706,Z3862⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4003,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2125 34),Z3105⟩,⟨⟨Z354,(R Z4113 u126 126),Z354,Z354⟩,Z1447,Z2262,Z3495⟩,⟨Z584,Z1777,Z2541,Z3741⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1982 u55 55),(R Z2747 u119 119),Z3884⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4023,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u57 Z1242 57),Z2179,(R Z3199 u61 61)⟩,⟨⟨(R Z401 u80 80),Z4141,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1499 u95 95),(R (R u45 Z2300 45) u61 61),Z3577⟩,⟨(R u45 Z628 45),(R u34 Z1810 34),Z2622,Z3792⟩,⟨(R (R Z965 u84 84) u91 91),Z2015,(R (R Z2804 u86 86) u126 126),Z3916⟩⟩,⟨⟨⟨Z249,(R Z4044 u91 91),Z249,Z249⟩,(R u82 Z1316 82),(R Z2222 u111 111),Z3318⟩,⟨⟨(R u65 Z449 65),(R Z4161 u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u63 Z1571 63),Z2370,Z3635⟩,⟨Z695,(R u45 Z1860 45),Z2655,Z3829⟩,⟨Z1043,Z2041,(R (R Z2907 u119 119) u128 128),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3982,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1132,(R u57 Z2074 57),(R (R Z3016 u121 121) u126 126)⟩,⟨⟨(R u79 Z334 79),Z4093,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1402,Z2247,Z3433⟩,⟨(R u79 Z539 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2472,Z3719⟩,⟨Z792,(R u98 Z1937 98),(R (R Z2721 u55 55) u61 61),Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4007,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,(R u98 Z2145 98),(R Z3119 u128 128)⟩,⟨⟨Z373,Z4118,Z373,Z373⟩,(R Z1470 u61 61),Z2268,Z3521⟩,⟨Z590,Z1781,(R u34 (R u18 Z2561 18) 34),Z3760⟩,⟨Z917,Z1988,(R Z2752 u119 119),Z3896⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4028,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u57 Z1251 57),(R Z2195 u59 59),(R u63 Z3236 63)⟩,⟨⟨Z406,Z4145,Z406,Z406⟩,Z1509,(R u45 Z2331 45),Z3589⟩,⟨(R u79 Z646 79),(R u98 Z1827 98),Z2635,Z3801⟩,⟨(R u18 Z974 18),Z2019,Z2872,Z3921⟩⟩,⟨⟨⟨Z275,(R (R Z4049 u91 91) u126 126),Z275,Z275⟩,(R u82 Z1328 82),Z2227,Z3331⟩,⟨Z472,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R u63 (R u45 Z2385 45) 63),Z3642⟩,⟨Z716,(R u45 Z1872 45),Z2666,Z3833⟩,⟨Z1064,Z2045,(R u57 Z2920 57),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3986,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1152 u55 55),(R u57 (R u45 Z2083 45) 57),(R (R Z3068 u91 91) u121 121)⟩,⟨⟨(R u79 Z341 79),Z4103,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1414,Z2253,Z3452⟩,⟨Z547,Z1753,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3725⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1948 98),Z2731,Z3876⟩⟩,⟨⟨⟨Z146,Z4013,Z146,Z146⟩,(R u96 Z1216 96),(R u98 Z2154 98),(R u127 Z3165 127)⟩,⟨⟨Z379,(R Z4123 u126 126),Z379,Z379⟩,Z1481,(R u45 Z2278 45),Z3538⟩,⟨(R Z612 u80 80),Z1792,(R u98 (R u82 Z2587 82) 98),Z3764⟩,⟨Z934,(R Z2006 u111 111),Z2761,Z3902⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4033 u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1285 u91 91) u121 121),Z2204,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128)⟩,⟨⟨(R u1 Z423 1),(R Z4151 u126 126),(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1521 u32 32),(R u45 Z2336 45),Z3595⟩,⟨(R u79 Z656 79),(R u98 Z1837 98),(R Z2642 u119 119),Z3810⟩,⟨(R u18 Z986 18),Z2026,(R Z2881 u55 55),Z3926⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4056,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,Z1342,Z2231,Z3339⟩,⟨Z504,(R u34 (R u1 Z1663 1) 34),(R u63 (R u45 Z2396 45) 63),Z3652⟩,⟨(R Z721 u80 80),Z1894,Z2679,Z3840⟩,⟨(R Z1072 u86 86),Z2052,(R (R (R u57 Z2935 57) u59 59) u61 61),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3954,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z1087 18),Z2060,(R u57 Z2969 57)⟩,⟨⟨Z310,Z4061,Z310,Z310⟩,(R Z1363 u59 59),Z2239,Z3392⟩,⟨Z516,(R u34 (R Z1729 u2 2) 34),Z2450,Z3682⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u34 Z1910 34),(R Z2697 u84 84),Z3859⟩⟩,⟨⟨⟨Z113,Z3999,Z113,Z113⟩,Z1158,Z2117,(R Z3093 u59 59)⟩,⟨⟨(R u79 Z346 79),Z4109,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1436,Z2258,Z3489⟩,⟨Z569,Z1768,(R Z2537 u97 97),Z3737⟩,⟨(R u82 (R u65 Z862 65) 82),Z1962,Z2744,Z3881⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4018,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1235,Z2166,Z3195⟩,⟨⟨Z389,Z4137,Z389,Z389⟩,(R Z1495 u95 95),(R u45 Z2294 45),Z3572⟩,⟨Z618,(R u34 Z1800 34),(R (R Z2616 u55 55) u59 59),Z3787⟩,⟨Z941,Z2011,Z2778,Z3912⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4041 u91 91),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1299 18),(R Z2218 u111 111),(R u63 Z3270 63)⟩,⟨⟨(R u65 Z443 65),(R Z4157 u126 126),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1551 u86 86) u126 126),Z2345,Z3620⟩,⟨Z679,Z1852,Z2652,Z3826⟩,⟨Z1037,Z2031,Z2901,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3959,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1095 18),(R u57 Z2067 57),Z2978⟩,⟨⟨Z330,Z4085,Z330,Z330⟩,Z1394,Z2243,Z3417⟩,⟨Z532,(R u98 Z1739 98),Z2459,Z3688⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z1922 34),Z2707,Z3863⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4004,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2128 34),Z3107⟩,⟨⟨Z361,Z4115,Z361,Z361⟩,Z1453,Z2265,Z3496⟩,⟨Z585,Z1778,(R u34 (R u18 Z2551 18) 34),Z3756⟩,⟨(R u82 Z903 82),(R Z1983 u55 55),(R Z2748 u119 119),Z3885⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4025,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u57 Z1245 57),Z2185,(R Z3200 u61 61)⟩,⟨⟨(R Z403 u80 80),Z4142,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1500,(R (R u45 Z2302 45) u61 61),Z3578⟩,⟨(R u45 Z637 45),(R u34 Z1811 34),Z2623,Z3793⟩,⟨(R (R Z967 u84 84) u91 91),Z2016,(R (R Z2805 u86 86) u126 126),(R Z3917 u126 126)⟩⟩,⟨⟨⟨Z261,(R Z4045 u91 91),Z261,Z261⟩,(R u82 Z1319 82),Z2223,Z3325⟩,⟨⟨(R u65 Z450 65),Z4163,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1574 u15 15) u32 32),(R (R Z2378 u109 109) u126 126),Z3637⟩,⟨Z703,(R u45 Z1866 45),Z2656,Z3830⟩,⟨Z1044,Z2042,(R (R Z2909 u119 119) u128 128),Z3938⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3983 u91 91),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1141,(R u57 (R u45 Z2076 45) 57),(R u127 Z3049 127)⟩,⟨⟨(R u79 Z335 79),Z4095,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1403,Z2249,Z3436⟩,⟨Z542,Z1746,(R (R Z2482 u111 111) u128 128),Z3721⟩,⟨Z795,(R u98 Z1942 98),(R (R Z2722 u55 55) u61 61),Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4008,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1188,(R u98 Z2148 98),(R Z3120 u128 128)⟩,⟨⟨Z375,Z4119,Z375,Z375⟩,(R Z1471 u61 61),Z2269,Z3524⟩,⟨Z595,Z1789,(R u98 (R u82 Z2577 82) 98),Z3761⟩,⟨Z922,Z1991,Z2753,Z3899⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4029,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u57 Z1254 57),(R Z2196 u59 59),(R u63 Z3246 63)⟩,⟨⟨(R u1 Z415 1),Z4146,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1510,(R u45 Z2332 45),Z3591⟩,⟨(R u79 Z647 79),(R u98 Z1828 98),Z2636,Z3803⟩,⟨(R u18 Z981 18),Z2020,Z2873,Z3922⟩⟩,⟨⟨⟨Z282,Z4051,Z282,Z282⟩,(R u82 Z1329 82),Z2228,Z3333⟩,⟨(R Z483 u2 2),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R u63 Z2388 63),Z3644⟩,⟨(R Z718 u80 80),Z1875,Z2670,Z3835⟩,⟨Z1065,Z2046,(R u57 Z2922 57),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3993,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1153 u55 55),Z2094,Z3071⟩,⟨⟨Z342,Z4105,Z342,Z342⟩,(R Z1415 u32 32),Z2254,Z3456⟩,⟨(R u79 Z551 79),Z1763,(R (R Z2487 u80 80) u128 128),Z3726⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1949 98),Z2732,Z3877⟩⟩,⟨⟨⟨Z158,Z4014,Z158,Z158⟩,(R u96 Z1217 96),(R u98 Z2157 98),(R (R (R Z3175 u109 109) u121 121) u126 126)⟩,⟨⟨Z382,Z4133,Z382,Z382⟩,Z1482,(R u45 Z2280 45),Z3539⟩,⟨(R Z613 u80 80),(R Z1794 u97 97),Z2594,Z3765⟩,⟨Z935,(R Z2007 u119 119),Z2762,Z3906⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4034 u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1288,Z2205,(R u63 Z3265 63)⟩,⟨⟨(R u1 Z424 1),(R Z4152 u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u96 Z1527 96),(R u45 Z2337 45),Z3596⟩,⟨(R u79 Z658 79),(R u98 Z1838 98),(R Z2643 u119 119),Z3813⟩,⟨Z1023,Z2027,(R Z2883 u55 55),Z3928⟩⟩,⟨⟨⟨Z300,Z4057,Z300,Z300⟩,Z1344,Z2232,Z3341⟩,⟨(R Z509 u66 66),(R u34 (R u1 Z1666 1) 34),(R u63 Z2399 63),Z3658⟩,⟨Z722,(R (R Z1900 u97 97) u109 109),Z2681,Z3841⟩,⟨(R Z1074 u86 86),Z2053,(R (R (R u57 Z2938 57) u59 59) u61 61),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3955,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1089 18),Z2063,(R u57 Z2971 57)⟩,⟨⟨Z319,Z4063,Z319,Z319⟩,(R Z1364 u59 59),Z2240,Z3395⟩,⟨Z520,(R u98 Z1735 98),Z2453,Z3683⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u34 Z1911 34),(R Z2699 u84 84),Z3860⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4000,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1161,(R u34 Z2119 34),(R Z3094 u59 59)⟩,⟨⟨Z349,Z4110,Z349,Z349⟩,(R u96 Z1439 96),Z2259,Z3491⟩,⟨Z571,Z1769,(R (R Z2538 u97 97) u121 121),Z3738⟩,⟨(R u82 (R u65 Z864 65) 82),Z1965,Z2745,Z3882⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u84 84),Z4020,(R (R Z193 u66 66) u84 84),(R (R Z193 u66 66) u84 84)⟩,Z1236,Z2170,Z3196⟩,⟨⟨Z398,Z4139,Z398,Z398⟩,(R Z1496 u95 95),(R (R u45 Z2297 45) u61 61),Z3574⟩,⟨(R u45 Z625 45),(R u34 Z1801 34),(R (R Z2619 u55 55) u59 59),Z3789⟩,⟨Z962,Z2013,Z2779,Z3913⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4042 u91 91),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1303 18),(R Z2219 u111 111),(R u63 Z3272 63)⟩,⟨⟨(R u65 Z446 65),Z4158,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u63 Z1566 63),Z2348,Z3632⟩,⟨Z692,(R u45 Z1854 45),Z2653,Z3827⟩,⟨Z1038,Z2039,Z2904,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3960 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1129,Z2068,Z2991⟩,⟨⟨(R u79 Z331 79),Z4088,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1397,Z2244,Z3422⟩,⟨(R Z533 u15 15),(R u98 Z1740 98),Z2460,Z3716⟩,⟨Z788,(R u98 Z1932 98),Z2710,Z3864⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4005,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2131 34),Z3117⟩,⟨⟨Z362,Z4116,Z362,Z362⟩,Z1455,Z2266,Z3498⟩,⟨Z587,Z1779,(R u34 (R u18 Z2557 18) 34),Z3758⟩,⟨(R u82 Z914 82),(R Z1984 u55 55),(R Z2749 u119 119),Z3886⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4026,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1247,(R Z2191 u59 59),(R Z3201 u61 61)⟩,⟨⟨(R Z404 u80 80),Z4143,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1507,Z2329,Z3579⟩,⟨(R u45 Z638 45),Z1824,Z2630,Z3794⟩,⟨(R u18 Z971 18),Z2017,Z2859,Z3918⟩⟩,⟨⟨⟨Z262,(R Z4046 u91 91),Z262,Z262⟩,(R u82 Z1322 82),Z2224,Z3327⟩,⟨⟨Z460,(R Z4164 u126 126),Z460,Z460⟩,(R u96 Z1643 96),(R (R Z2379 u109 109) u126 126),Z3639⟩,⟨Z704,(R u45 Z1867 45),Z2664,Z3831⟩,⟨Z1046,Z2043,(R (R Z2910 u119 119) u128 128),(R Z3939 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3984 u91 91),Z88,Z88⟩,Z1150,(R u45 Z2077 45),(R u127 Z3050 127)⟩,⟨⟨Z336,Z4099,Z336,Z336⟩,Z1404,Z2250,Z3437⟩,⟨(R u79 Z543 79),Z1751,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3722⟩,⟨(R (R Z802 u15 15) u32 32),(R u98 Z1943 98),(R (R Z2724 u55 55) u61 61),Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4009,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1189,(R u98 Z2151 98),(R Z3122 u128 128)⟩,⟨⟨Z377,Z4120,Z377,Z377⟩,(R Z1473 u61 61),Z2273,Z3525⟩,⟨Z599,Z1790,(R u98 (R u82 Z2583 82) 98),Z3762⟩,⟨Z924,Z1997,Z2755,Z3900⟩⟩,⟨⟨⟨Z218,Z4030,Z218,Z218⟩,Z1267,Z2199,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u1 Z417 1),Z4149,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1519,(R u45 Z2333 45),Z3593⟩,⟨Z650,(R u98 Z1829 98),Z2640,Z3805⟩,⟨(R u18 Z983 18),Z2021,Z2878,(R Z3923 u91 91)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u86 86),Z4053,(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,(R u82 Z1331 82),Z2229,Z3335⟩,⟨Z491,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R u63 Z2390 63),Z3649⟩,⟨(R Z719 u80 80),Z1881,Z2671,Z3837⟩,⟨Z1069,Z2047,(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z3944 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3994,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1154 u55 55),(R (R Z2114 u97 97) u121 121),Z3085⟩,⟨⟨(R u79 Z343 79),Z4106,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1416 u32 32),Z2255,Z3458⟩,⟨(R u79 Z556 79),Z1764,Z2488,Z3729⟩,⟨(R u18 (R u1 Z838 1) 18),Z1955,Z2733,Z3878⟩⟩,⟨⟨⟨Z159,(R Z4015 u126 126),Z159,Z159⟩,Z1218,(R u98 Z2158 98),Z3188⟩,⟨⟨Z383,Z4134,Z383,Z383⟩,Z1483,(R u45 Z2281 45),Z3540⟩,⟨(R Z614 u80 80),(R Z1795 u97 97),Z2597,Z3773⟩,⟨Z936,(R (R Z2008 u111 111) u119 119),Z2767,Z3907⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4036 u91 91),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1290 18),Z2211,(R u63 Z3266 63)⟩,⟨⟨(R u1 Z426 1),Z4153,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u96 Z1529 96),(R u45 Z2339 45),Z3604⟩,⟨(R Z669 u109 109),(R u98 Z1839 98),(R Z2645 u119 119),Z3816⟩,⟨Z1025,Z2028,(R Z2884 u55 55),Z3929⟩⟩,⟨⟨⟨Z304,Z4058,Z304,Z304⟩,Z1347,Z2233,Z3349⟩,⟨(R Z510 u66 66),(R u34 (R u1 Z1668 1) 34),Z2435,Z3661⟩,⟨(R Z723 u80 80),(R (R Z1903 u97 97) u109 109),Z2690,Z3847⟩,⟨(R u18 Z1077 18),Z2054,Z2965,Z3950⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
