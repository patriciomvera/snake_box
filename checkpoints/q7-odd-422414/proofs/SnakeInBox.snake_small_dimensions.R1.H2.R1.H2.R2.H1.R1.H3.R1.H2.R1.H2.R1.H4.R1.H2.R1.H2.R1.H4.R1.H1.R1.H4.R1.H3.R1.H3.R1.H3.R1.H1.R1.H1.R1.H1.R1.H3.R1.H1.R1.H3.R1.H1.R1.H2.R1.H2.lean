import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2500204 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 128652524994576) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 819747502366670982) (lf 1679437) (lf 132507057856689)) (node (node (lf 3154255887) (lf 11677769774) (lf 3154255887) (lf 3154255887)) (lf 96768768655502) (lf 8855378520966094717072) (lf 1056863)) (node (node (lf 5838675991) (lf 131957099724906) (lf 5838675991) (lf 5838675991)) (lf 3825639449) (lf 123709622493337) (lf 3408183)) (node (lf 1288047087359016974) (lf 175930450870304) (lf 196819561267238) (lf 3457383))) (node (node (node (lf 9597689991) (lf 131951596797976) (lf 9597689991) (lf 9597689991)) (lf 32438747504683) (lf 44535523139599) (lf 8389599349)) (node (node (lf 113811198697611) (lf 138550679928886) (lf 113811198697611) (lf 113811198697611)) (lf 3959873587) (lf 7852499029) (lf 3260675)) (node (lf 963853893275631750) (lf 1531963) (lf 1654938) (lf 3440961)) (node (lf 2214830105) (lf 1630279) (lf 1925227) (lf 3285391))) (node (node (node (lf 110511187435657) (lf 136349911810076) (lf 110511187435657) (lf 110511187435657)) (lf 129205167022219) (lf 53331750412365) (lf 2039991)) (node (node (lf 7674566190327676371080) (lf 16107044931) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12416622771) (lf 12617996332616565440534) (lf 3211543)) (node (lf 1269787) (lf 103366643761306) (lf 53332555800657) (lf 3342667)) (node (lf 417827) (lf 1646665) (lf 62129722712141) (lf 3252619))) (node (node (node (lf 11476787339) (lf 1335397) (lf 11476787339) (lf 11476787339)) (lf 12684992653) (lf 114912858316945) (lf 1121530463204868280)) (node (node (lf 12013756563) (lf 136353804124246) (lf 12013756563) (lf 12013756563)) (lf 1396146674501828630) (lf 66526426882073) (lf 3326245)) (node (lf 85835946946058649289785356) (lf 139100906021045) (lf 876643) (lf 3473751)) (node (lf 1026919682631073954) (lf 8560262142083443769480) (lf 130307900154029) (lf 3473791)))) (node (node (node (node (lf 1204363) (lf 85772107743256) (lf 1204363) (lf 1204363)) (lf 7046897705) (lf 5167996941) (lf 132506990739632)) (node (node (lf 5301723147) (lf 136351119769646) (lf 5301723147) (lf 5301723147)) (lf 97318524493969) (lf 5839151123) (lf 8658067553)) (node (node (lf 47832446984211) (lf 138554572243056) (lf 47832446984211) (lf 47832446984211)) (lf 8120639513) (lf 136904298930329) (lf 3522871)) (node (lf 1288081172219478030) (lf 614467) (lf 7584161865) (lf 3260777))) (node (node (node (lf 11208351879) (lf 10940022812) (lf 11208351879) (lf 11208351879)) (lf 58827831894059) (lf 12322848423588720623630) (lf 8389566517)) (node (node (lf 1187857) (lf 123157785346106) (lf 1187857) (lf 1187857)) (lf 102816619602099) (lf 14295916693) (lf 3416479)) (node (lf 1253401) (lf 32439015923739) (lf 68725987057741) (lf 3547567)) (node (lf 6509830169) (lf 5839118407) (lf 1630362445917470794) (lf 3457393))) (node (node (node (lf 900812294115631238) (lf 12214255651) (lf 900812294115631238) (lf 900812294115631238)) (lf 8633913990596238000266) (lf 62128917192783) (lf 66528306077785)) (node (node (lf 1204243) (lf 123159127523406) (lf 1204243) (lf 1204243)) (lf 12685090997) (lf 14430134471) (lf 3375389)) (node (lf 3959644179) (lf 4094124077) (lf 106390194929471084095537232) (lf 3457359)) (node (lf 1466531) (lf 5973352521) (lf 59930564993069) (lf 3473785))) (node (node (node (lf 13624500363) (lf 16107044899) (lf 13624500363) (lf 13624500363)) (lf 25841409253391) (lf 132506252353743) (lf 68726792364093)) (node (node (lf 10182981059645284720658) (lf 128657893703776) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 12416639143) (lf 66526963769369) (lf 3260715)) (node (lf 720662262378037388) (lf 139100905971869) (lf 860261) (lf 3244381)) (node (lf 3691323431) (lf 12175202411205714526218) (lf 139104127393965) (lf 85771570872336)))) (node (node (node (node (lf 1105927) (lf 100065759117336) (lf 1105927) (lf 1105927)) (lf 15637749927) (lf 14027432139) (lf 7852548179)) (node (node (lf 43433863536647) (lf 113261912113206) (lf 43433863536647) (lf 43433863536647)) (lf 132503030800529) (lf 14295916691) (lf 1056889)) (node (lf 47832446984199) (lf 101717107875993) (lf 9150593986187843240088) (lf 3440955)) (node (lf 270365) (lf 11953940565911115726914) (lf 66528037642313) (lf 3391851))) (node (node (node (lf 13356032135) (lf 10469531676) (lf 13356032135) (lf 13356032135)) (lf 90068884532266470469812234) (lf 114912858300559) (lf 139104933028053)) (node (node (lf 79724190736521) (lf 131953878499386) (lf 79724190736521) (lf 79724190736521)) (lf 837768498751226002) (lf 1761367) (lf 3547567)) (node (lf 101715631349911) (lf 1414162721943142426) (lf 12839492372788570325020) (lf 3260741)) (node (lf 123705863938193) (lf 98530627489893313900199942) (lf 130307900137643) (lf 3391859))) (node (node (node (lf 1812062219) (lf 1335363) (lf 1812062219) (lf 1812062219)) (lf 7315365933) (lf 62128917192777) (lf 13872528070710125199448)) (node (node (lf 3422773267) (lf 131955220676686) (lf 3422773267) (lf 3422773267)) (lf 16443220149) (lf 1777753) (lf 3473695)) (node (lf 10537361555) (lf 68723570860061) (lf 123709622460577) (lf 3211601)) (node (lf 1417379) (lf 14027399367) (lf 110016382146554406048989228) (lf 3375485))) (node (node (node (lf 112710479126669) (lf 16912449571) (lf 112710479126669) (lf 112710479126669)) (lf 1360112928808026126) (lf 123709085556881) (lf 14020102025498287898684)) (node (node (lf 99516339658901) (lf 15704342629) (lf 99516339658901) (lf 99516339658901)) (lf 828762948696850582) (lf 119311441764505) (lf 3440943)) (node (lf 846764701413179532) (lf 1135011022027194524) (lf 1908965) (lf 3375457)) (node (lf 3691307015) (lf 15772262603) (lf 9298240007367613317292) (lf 100065222246416)))) (node (node (node (node (lf 4764852231) (lf 123155503644696) (lf 4764852231) (lf 4764852231)) (lf 15637881001) (lf 15906480269) (lf 203417436569650)) (node (node (lf 113809185431691) (lf 15369420854) (lf 113809185431691) (lf 113809185431691)) (lf 32439284441139) (lf 5973385299) (lf 3162371)) (node (lf 100615582834823) (lf 136901614182553) (lf 14161633435) (lf 3277117)) (node (lf 6509830169) (lf 1745101) (lf 136905372803241) (lf 3178861))) (node (node (node (lf 92918464454791) (lf 10469810204) (lf 92918464454791) (lf 92918464454791)) (lf 129205167038635) (lf 114363102478478) (lf 1135043461982748852)) (node (node (lf 114910844559503) (lf 14362001475) (lf 114910844559503) (lf 114910844559503)) (lf 7852171315) (lf 47834326425623) (lf 3244303)) (node (lf 7969822190145161576596) (lf 102816351084699) (lf 6376054863) (lf 3211591)) (node (lf 123156108083344) (lf 118211393151111) (lf 1062978719843958954) (lf 3178869))) (node (node (node (lf 5033385995) (lf 14362632278) (lf 5033385995) (lf 5033385995)) (lf 15906218155) (lf 101553901283135817486237712) (lf 16712114393)) (node (node (lf 14161191059) (lf 14362124374) (lf 14161191059) (lf 14161191059)) (lf 31339772796951) (lf 66526963769431) (lf 3195173)) (node (lf 12550627475) (lf 8389107757) (lf 15101198496) (lf 3293523)) (node (lf 1876137) (lf 15638077641) (lf 132507057873101) (lf 3359103))) (node (node (node (lf 1140973579) (lf 11677491246) (lf 1140973579) (lf 1140973579)) (lf 792729753094504590) (lf 132505178546321) (lf 16980541628)) (node (node (lf 954862087519248530) (lf 16643981413) (lf 954862087519248530) (lf 954862087519248530)) (lf 3825655833) (lf 136903762043081) (lf 3162419)) (node (lf 6375612439) (lf 8657510433) (lf 7047241767) (lf 3539297)) (node (lf 100616656707719) (lf 13893197963) (lf 1657395039200706664) (lf 117657408552976))))) (node (node (node (node (node (lf 1138823) (lf 131951059927056) (lf 1138823) (lf 1138823)) (lf 1384489) (lf 5436448843) (lf 132507057660081)) (node (node (lf 5301739535) (lf 15369355310) (lf 5301739535) (lf 5301739535)) (lf 96218677297294) (lf 8855446076609772716176) (lf 25636634718)) (node (node (lf 47832447000599) (lf 136355146301546) (lf 47832447000599) (lf 47832447000599)) (lf 8120639541) (lf 136903762026649) (lf 3424567)) (node (lf 1288081172622163990) (lf 175930450837536) (lf 196819158614054) (lf 3506535))) (node (node (node (lf 11208302727) (lf 136349643374616) (lf 11208302727) (lf 11208302727)) (lf 58827026571307) (lf 44535523106831) (lf 8121131093)) (node (node (lf 113811198697607) (lf 12482797626) (lf 113811198697607) (lf 113811198697607)) (lf 3691405331) (lf 6241820693) (lf 3293443)) (node (lf 963870386017198226) (lf 33539064487979) (lf 14094516378) (lf 3473729)) (node (lf 2214830097) (lf 47834058006599) (lf 59930565173291) (lf 3375473))) (node (node (node (lf 110512261177481) (lf 138548935098396) (lf 110512261177481) (lf 110512261177481)) (lf 6862972516324592599178) (lf 62127843434573) (lf 1761463)) (node (node (lf 7674638247921714299016) (lf 16643981379) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685058227) (lf 119311441748167) (lf 3277079)) (node (lf 1946378259) (lf 102816283967642) (lf 53332555800609) (lf 3359055)) (node (lf 811043) (lf 5436416071) (lf 62129722712109) (lf 3375481))) (node (node (node (lf 13624270987) (lf 1876131) (lf 13624270987) (lf 13624270987)) (lf 15906349229) (lf 123709085573321) (lf 2072701)) (node (node (lf 14161240211) (lf 138552827412566) (lf 14161240211) (lf 14161240211)) (lf 1396146674501730326) (lf 66526963769429) (lf 3211559)) (node (lf 85837127663781805736280076) (lf 103916399599773) (lf 15302680738) (lf 3490135)) (node (lf 1368103) (lf 1663051) (lf 139104396091597) (lf 3506559)))) (node (node (node (node (lf 1335435) (lf 10200834072) (lf 1335435) (lf 1335435)) (lf 11879653543) (lf 6241787981) (lf 132506990543024)) (node (node (lf 43433863536651) (lf 138550143057966) (lf 43433863536651) (lf 43433863536651)) (lf 132503030849705) (lf 12470386349580669698066) (lf 1056893)) (node (node (lf 3691175943) (lf 138555109113976) (lf 3691175943) (lf 3691175943)) (lf 94300641405253634983526424) (lf 136903761928345) (lf 3309881)) (node (lf 1318945) (lf 680003) (lf 7584161833) (lf 3309929))) (node (node (node (lf 13355835527) (lf 95667980976156) (lf 13355835527) (lf 13355835527)) (lf 58827026554891) (lf 12322848423588720590862) (lf 68727597867093)) (node (node (lf 10035389073414974177288) (lf 12483076154) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 102816485367955) (lf 16443449557) (lf 3449251)) (node (lf 88520954929301) (lf 1414163272303001642) (lf 53332555702301) (lf 3178821)) (node (lf 6509830161) (lf 47834057990151) (lf 1630362445917470762) (lf 3482023))) (node (node (node (lf 900812294652502150) (lf 12215148598) (lf 900812294652502150) (lf 900812294652502150)) (lf 4094009387) (lf 53331750412305) (lf 66528306077753)) (node (node (lf 1812127763) (lf 13825253454) (lf 1812127763) (lf 1812127763)) (lf 12416622741) (lf 118211661586583) (lf 3359007)) (node (lf 3959644171) (lf 4094124061) (lf 106390194929471084095537184) (lf 3490127)) (node (lf 1859747) (lf 7047094345) (lf 68727060930637) (lf 3539321))) (node (node (node (lf 7453250302387237781643) (lf 16107462768) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 166029410254886) (lf 123709085573265) (lf 14020102025498824900700)) (node (node (lf 86321931657363) (lf 131956428636256) (lf 86321931657363) (lf 86321931657363)) (lf 100617327796375) (lf 103972048106303450790821912) (lf 3309867)) (node (lf 846764701413228692) (lf 139100905906333) (lf 893029) (lf 3277149)) (node (lf 30239724199943) (lf 12175328511995280900106) (lf 9298240007368016167116) (lf 9663963152)))) (node (node (node (node (lf 2617319431) (lf 102264782405656) (lf 2617319431) (lf 2617319431)) (lf 12416589993) (lf 15906480331) (lf 7852548147)) (node (node (lf 5301985295) (lf 117659958689846) (lf 5301985295) (lf 5301985295)) (lf 797232803100295312) (lf 14430134419) (lf 8657969249)) (node (lf 84023517546404981246148614) (lf 136901614297257) (lf 9150562459341049888920) (lf 3473723)) (node (lf 6509830173) (lf 1679561) (lf 66528037642281) (lf 3441003))) (node (node (node (lf 7305658333200028598407) (lf 113260167282716) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 102816082665643) (lf 113813078204559) (lf 139104933028021)) (node (node (lf 97316511015053) (lf 136351925076026) (lf 97316511015053) (lf 97316511015053)) (lf 1482805) (lf 48934106587207) (lf 3383707)) (node (lf 119307280490633) (lf 103916399648939) (lf 6510338135) (lf 3293509)) (node (lf 123705863905425) (lf 118211393167559) (lf 129758144512202) (lf 3424627))) (node (node (node (lf 2885804043) (lf 13825064995) (lf 2885804043) (lf 2885804043)) (lf 11879686315) (lf 53331750363153) (lf 13872528070710125199416)) (node (node (lf 5570256915) (lf 136353267253326) (lf 5570256915) (lf 5570256915)) (lf 16443154581) (lf 53332287348821) (lf 3490079)) (node (lf 102814874558603) (lf 4094074909) (lf 15101264080) (lf 3342673)) (node (lf 1482915) (lf 14564270279) (lf 110016824868412175078228012) (lf 3391869))) (node (node (node (lf 918828891648401546) (lf 16912769148) (lf 918828891648401546) (lf 918828891648401546)) (lf 97318524510375) (lf 132505178579089) (lf 139104664527037)) (node (node (lf 117108525703317) (lf 15705350250) (lf 117108525703317) (lf 117108525703317)) (lf 1515577) (lf 123709622509769) (lf 3457327)) (node (lf 2214813719) (lf 4094107681) (lf 1941733) (lf 3408225)) (node (lf 88858040197222780681601030) (lf 13758980235) (lf 1974385) (lf 102264245534736)))) (node (node (node (node (lf 2617434119) (lf 10201374744) (lf 2617434119) (lf 2617434119)) (lf 15637749897) (lf 1062963875027697804) (lf 203417436438578)) (node (node (lf 96216999387271) (lf 128655075131446) (lf 96216999387271) (lf 96216999387271)) (lf 3691421747) (lf 6241820755) (lf 3187075)) (node (lf 118207768879239) (lf 833265998702641304) (lf 1720522) (lf 3350935)) (node (lf 270353) (lf 1876173) (lf 132506789159081) (lf 3244397))) (node (node (node (lf 92919001325703) (lf 15369207836) (lf 92919001325703) (lf 92919001325703)) (lf 102816082649227) (lf 114363102445710) (lf 1117027413064843444)) (node (node (lf 114910844559501) (lf 15033172035) (lf 114910844559501) (lf 114910844559501)) (lf 4094107701) (lf 12617996333166656897094) (lf 3375377)) (node (lf 7969822186296669536392) (lf 846779546229620890) (lf 778327) (lf 3342663)) (node (lf 1335331) (lf 117661570236615) (lf 129207784521898) (lf 3277173))) (node (node (node (lf 5033517067) (lf 15033172003) (lf 5033517067) (lf 5033517067)) (lf 12685025453) (lf 101553901350691461164236816) (lf 16712114361)) (node (node (lf 10403111059) (lf 15369683030) (lf 10403111059) (lf 10403111059)) (lf 31339772698647) (lf 53332287348761) (lf 3227941)) (node (lf 12550627467) (lf 8389107741) (lf 123709555343520) (lf 3359063)) (node (lf 1482925) (lf 14027399305) (lf 132507057873069) (lf 3383707))) (node (node (node (lf 43431850270731) (lf 113261375242286) (lf 43431850270731) (lf 43431850270731)) (lf 96768768688294) (lf 132506252353681) (lf 16980476092)) (node (node (lf 1237015) (lf 16644874360) (lf 1237015) (lf 1237015)) (lf 8120639543) (lf 119311441666201) (lf 3277107)) (node (lf 1812127759) (lf 175925887434784) (lf 6644359207) (lf 3359079)) (node (lf 100617059360903) (lf 129206509461643) (lf 1657395039200706640) (lf 123154966773776))))) (node (node (node (node (node (lf 1204359) (lf 136349106503696) (lf 1204359) (lf 1204359)) (lf 3825541159) (lf 6241755211) (lf 132506789224625)) (node (node (lf 43433863553039) (lf 128654538260526) (lf 43433863553039) (lf 43433863553039)) (lf 97318524526737) (lf 1728595) (lf 8658067577)) (node (node (lf 3691175955) (lf 138554169589866) (lf 3691175955) (lf 3691175955)) (lf 3825541145) (lf 136904298930377) (lf 3473719)) (node (lf 1288081172622163982) (lf 1441222253529727008) (lf 1908841) (lf 3178857))) (node (node (node (lf 13355786375) (lf 138548666662936) (lf 13355786375) (lf 13355786375)) (lf 58827831877675) (lf 43435743043599) (lf 8121131061)) (node (node (lf 783705509597364358) (lf 113262180548666) (lf 783705509597364358) (lf 783705509597364358)) (lf 3959840787) (lf 14564368595) (lf 3326211)) (node (lf 963870386017198214) (lf 33539064487963) (lf 68725987057749) (lf 3506497)) (node (lf 6509830173) (lf 5302198343) (lf 59930564976683) (lf 3408241))) (node (node (node (lf 110512261243017) (lf 11677319203) (lf 110512261243017) (lf 110512261243017)) (lf 8633913991695816810658) (lf 53331750412361) (lf 16644751542)) (node (node (lf 7674638256168252850312) (lf 16912449603) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12148170901) (lf 14564384979) (lf 3293463)) (node (lf 1946378251) (lf 1548349) (lf 53332555735073) (lf 3408207)) (node (lf 1368227) (lf 5973286983) (lf 68726792478797) (lf 3424633))) (node (node (node (lf 11476885643) (lf 15704342563) (lf 11476885643) (lf 11476885643)) (lf 15906218125) (lf 132505178595529) (lf 68727329366109)) (node (node (lf 14161436819) (lf 15033213024) (lf 14161436819) (lf 14161436819)) (lf 1396146124410372118) (lf 66526426865689) (lf 3162411)) (node (lf 103914654638235) (lf 139100906021037) (lf 1876069) (lf 3539287)) (node (lf 30239724216359) (lf 58829174317131) (lf 139104396091565) (lf 3539327)))) (node (node (node (node (lf 1335443) (lf 10939990040) (lf 1335443) (lf 1335443)) (lf 12416524455) (lf 7315529805) (lf 132506722107568)) (node (node (lf 3154239495) (lf 102266795671606) (lf 3154239495) (lf 3154239495)) (lf 132503030849681) (lf 14430150867) (lf 8658034801)) (node (lf 5838659591) (lf 101717107974297) (lf 9150593986187843240136) (lf 3359035)) (node (lf 2214830105) (lf 811075) (lf 8121032777) (lf 3342697))) (node (node (node (lf 11208417415) (lf 100066027552796) (lf 11208417415) (lf 11208417415)) (lf 58827831861259) (lf 12322848423038629232654) (lf 68727597867061)) (node (node (lf 10035389081661512728588) (lf 15369453626) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 102816619585683) (lf 16443416725) (lf 3482023)) (node (lf 84122774184073) (lf 1414163272303001626) (lf 68725987057693) (lf 3195205)) (node (lf 88521223381137) (lf 5302181895) (lf 1630362445917274154) (lf 3539313))) (node (node (node (lf 900812294652559497) (lf 12482723875) (lf 900812294652559497) (lf 900812294652559497)) (lf 3020251149) (lf 62127843434513) (lf 66528305946681)) (node (node (lf 3422740499) (lf 15369617486) (lf 3422740499) (lf 3422740499)) (lf 16443187381) (lf 14430134423) (lf 3408159)) (node (lf 10404224881745549475850) (lf 8389107771) (lf 106390194929471084095471648) (lf 3539279)) (node (lf 10773348927599370633250) (lf 7047159881) (lf 68727060930605) (lf 3187075))) (node (node (node (lf 86321394720907) (lf 16643981347) (lf 86321394720907) (lf 86321394720907)) (lf 166029410254862) (lf 132505178595473) (lf 14020102025498824900668)) (node (node (lf 99516071190675) (lf 136354475212896) (lf 99516071190675) (lf 99516071190675)) (lf 12282388647) (lf 123709622509781) (lf 3359023)) (node (lf 846764701413228684) (lf 851282596235411612) (lf 958565) (lf 3342685)) (node (lf 3691372583) (lf 13893214411) (lf 8855504637150434525356) (lf 10939924496)))) (node (node (node (node (lf 1543626759) (lf 113259898847256) (lf 1543626759) (lf 1543626759)) (lf 11879653513) (lf 13758980237) (lf 6644457523)) (node (node (lf 81605370723237347941498886) (lf 123157516910646) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1080961228892078224) (lf 117661972979858) (lf 1056881)) (node (lf 100615582834835) (lf 136901614297241) (lf 9150593986187843141784) (lf 3506491)) (node (lf 2214797329) (lf 1745097) (lf 108807751488355205353373736) (lf 3457387))) (node (node (node (lf 9740205152083657170950) (lf 117658213859356) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 129204361732267) (lf 114363102478534) (lf 136905641074869)) (node (node (lf 97317584773263) (lf 138550948364346) (lf 97317584773263) (lf 97317584773263)) (lf 3825639475) (lf 48934106587159) (lf 3293449)) (node (lf 6789122479188201341064) (lf 103916399648923) (lf 6510338127) (lf 3342661)) (node (lf 88521156264080) (lf 113812943986823) (lf 129758144512170) (lf 3473779))) (node (node (node (lf 5033287691) (lf 13825761358) (lf 5033287691) (lf 5033287691)) (lf 12684992683) (lf 62128917192721) (lf 13872528070710125068344)) (node (node (lf 5570453523) (lf 138552290541646) (lf 5570453523) (lf 5570453523)) (lf 1499191) (lf 66526426882133) (lf 3522847)) (node (lf 10537361547) (lf 8389107765) (lf 123709555343520) (lf 3162451)) (node (lf 1417385) (lf 15638012103) (lf 110016824881924623227781164) (lf 3416479))) (node (node (node (lf 918828892453707914) (lf 100067235512366) (lf 918828892453707914) (lf 918828892453707914)) (lf 97318524510351) (lf 132506252353737) (lf 16980541676)) (node (node (lf 810733705035423890) (lf 16107044965) (lf 810733705035423890) (lf 810733705035423890)) (lf 3825655861) (lf 136904298930391) (lf 3506479)) (node (lf 2214813711) (lf 8657543225) (lf 2007269) (lf 3490145)) (node (lf 100617059377319) (lf 129206375243915) (lf 62129722695761) (lf 9664225296)))) (node (node (node (node (lf 4764917767) (lf 15369175064) (lf 4764917767) (lf 4764917767)) (lf 8560118009301034123400) (lf 1695823) (lf 203416228479026)) (node (node (lf 113809185431687) (lf 131953610063926) (lf 113809185431687) (lf 113809185431687)) (lf 3959857203) (lf 7852433491) (lf 3195139)) (node (lf 118209782161559) (lf 1116994424628740264) (lf 14094516378) (lf 3375425)) (node (lf 6509830161) (lf 1876181) (lf 1080992018976014504) (lf 3309933))) (node (node (node (lf 110511187370119) (lf 128653330300956) (lf 110511187370119) (lf 110511187370119)) (lf 129205167055019) (lf 113813011087502) (lf 1135041811574325428)) (node (node (lf 114910844690577) (lf 1876035) (lf 114910844690577) (lf 114910844690577)) (lf 7852204085) (lf 12617996333166656897046) (lf 3522833)) (node (lf 7969822190145161576584) (lf 103366643826858) (lf 778319) (lf 3162443)) (node (lf 319523) (lf 113263121064070) (lf 1941613) (lf 3309941))) (node (node (node (lf 13624254603) (lf 15033720928) (lf 13624254603) (lf 13624254603)) (lf 11879686285) (lf 123709085573325) (lf 16712016057)) (node (node (lf 12013723795) (lf 128657222615126) (lf 12013723795) (lf 12013723795)) (lf 30239992635415) (lf 66526426882121) (lf 3260709)) (node (lf 837755303000948874) (lf 95509714816837451367415836) (lf 123709555343520) (lf 3408215)) (node (lf 1876141) (lf 15638143177) (lf 139104127639757) (lf 3408255))) (node (node (node (lf 1140973575) (lf 117659421818926) (lf 1140973575) (lf 1140973575)) (lf 792729753094504590) (lf 8855446076609906966728) (lf 139104597409980)) (node (node (lf 1677910035) (lf 16912449637) (lf 1677910035) (lf 1677910035)) (lf 66524279136297) (lf 136903762043033) (lf 3309875)) (node (lf 6375563287) (lf 175930450870328) (lf 196819561496646) (lf 3408231)) (node (lf 819750800968704162) (lf 15772246155) (lf 1657395039200673872) (lf 9664503824))))) (node (node (node (node (node (lf 1335431) (lf 138548129792016) (lf 1335431) (lf 1335431)) (lf 7046766631) (lf 7315497035) (lf 132506990739664)) (node (node (lf 3154239499) (lf 131953073193006) (lf 3154239499) (lf 3154239499)) (lf 132503030849709) (lf 5839167571) (lf 8658067569)) (node (node (lf 5838659603) (lf 136355548954736) (lf 5838659603) (lf 5838659603)) (lf 8120639529) (lf 123709622395033) (lf 3506487)) (node (lf 1288081172622131214) (lf 581699) (lf 8121098345) (lf 3211625))) (node (node (node (lf 10134610055) (lf 10469269532) (lf 10134610055) (lf 10134610055)) (lf 32438747488267) (lf 12322848423588720623686) (lf 8389566549)) (node (node (lf 927820697673220230) (lf 117660227125306) (lf 927820697673220230) (lf 927820697673220230)) (lf 92484965266054652776169490) (lf 16443416787) (lf 3350935)) (node (lf 963870385950048390) (lf 33539064422427) (lf 53332555767837) (lf 3522881)) (node (lf 53328528744465) (lf 5839069255) (lf 58830516477995) (lf 3441009))) (node (node (node (lf 756688309946753158) (lf 11678277678) (lf 756688309946753158) (lf 756688309946753158)) (lf 8633859947400709554314) (lf 62127843434569) (lf 2039929)) (node (node (lf 7674638256168252833928) (lf 117661569302606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16443154611) (lf 14564384967) (lf 3244315)) (node (lf 3959660571) (lf 4094124085) (lf 53332287299617) (lf 3440975)) (node (lf 1400995) (lf 7047028807) (lf 68726792478765) (lf 3449251))) (node (node (node (lf 13624369291) (lf 15704809578) (lf 13624369291) (lf 13624369291)) (lf 1433647) (lf 114912858284177) (lf 68727329366077)) (node (node (lf 7748434236364146507923) (lf 15369764960) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416639155) (lf 66526963769417) (lf 3244331)) (node (lf 6936696433977169445004) (lf 139100906021021) (lf 827491) (lf 3211609)) (node (lf 3154452519) (lf 58829174300683) (lf 132507057627309) (lf 83572547584016)))) (node (node (node (node (lf 89070240874630) (lf 95667712540696) (lf 89070240874630) (lf 89070240874630)) (lf 11342766217) (lf 7315628109) (lf 1085497268139327664)) (node (node (lf 5301723143) (lf 12214362166) (lf 5301723143) (lf 5301723143)) (lf 132503030833297) (lf 118211795902611) (lf 8658034785)) (node (lf 5838921751) (lf 136901614297269) (lf 8265118743802991411352) (lf 3391803)) (node (lf 2214830097) (lf 630857) (lf 8121032745) (lf 3359083))) (node (node (node (lf 13355901063) (lf 102265050841116) (lf 13355901063) (lf 13355901063)) (lf 90067113590792198824411146) (lf 114912858300615) (lf 112434676557187076642734132)) (node (node (lf 10035389081661512728584) (lf 128655343566906) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 819754100241744018) (lf 1098997070630109332) (lf 3514795)) (node (lf 101715094462613) (lf 1414163272302936090) (lf 12839366271999003951132) (lf 3227973)) (node (lf 123705863938201) (lf 5839052807) (lf 1630361895557480490) (lf 3359091))) (node (node (node (lf 1138699) (lf 12483584058) (lf 1138699) (lf 1138699)) (lf 7315234859) (lf 62128917192781) (lf 66527500640313)) (node (node (lf 5570224147) (lf 128656685744206) (lf 5570224147) (lf 5570224147)) (lf 12685058197) (lf 972895731106496662) (lf 3440927)) (node (lf 102814874558611) (lf 68723570860077) (lf 106390194929471083827036192) (lf 3178833)) (node (lf 1384611) (lf 5973286921) (lf 62129722466349) (lf 3219847))) (node (node (node (lf 95118293082253) (lf 16644333688) (lf 95118293082253) (lf 95118293082253)) (lf 166029410222094) (lf 132506252353741) (lf 14020102025498824769596)) (node (node (lf 117108257235091) (lf 138553498501216) (lf 117108257235091) (lf 117108257235091)) (lf 12282388631) (lf 136903762043093) (lf 3408175)) (node (lf 846763051944411276) (lf 1135011022429913260) (lf 1876195) (lf 3318163)) (node (lf 3154436103) (lf 129206509478091) (lf 9298226494919463764140) (lf 95667175669776)))) (node (node (node (node (lf 2617368583) (lf 117657945423896) (lf 2617368583) (lf 2617368583)) (lf 15637815465) (lf 15906513101) (lf 203417436569682)) (node (node (lf 96216999387275) (lf 12214640694) (lf 96216999387275) (lf 96216999387275)) (lf 1466419) (lf 1744981) (lf 1056865)) (node (lf 118207768879251) (lf 136901614280857) (lf 9150593986187708924056) (lf 3522875)) (node (lf 270361) (lf 1876169) (lf 136905372803273) (lf 3539307))) (node (node (node (lf 84122371432583) (lf 123155772080156) (lf 84122371432583) (lf 84122371432583)) (lf 102815948431499) (lf 936862535504150670) (lf 139104664330421)) (node (node (lf 114909770817679) (lf 13825065027) (lf 114909770817679) (lf 114909770817679)) (lf 4094074931) (lf 48934106488855) (lf 3326217)) (node (lf 7969714099905612644488) (lf 103916399583387) (lf 794719) (lf 3162439)) (node (lf 123156108116112) (lf 118210990497927) (lf 129758144315562) (lf 3539315))) (node (node (node (lf 2885902347) (lf 14362001443) (lf 2885902347) (lf 2885902347)) (lf 11611234445) (lf 101553310987325458780586000) (lf 13872528070709319761976)) (node (node (lf 10134659219) (lf 123159664394326) (lf 10134659219) (lf 10134659219)) (lf 31339772796967) (lf 53332287348809) (lf 3178789)) (node (lf 12550643867) (lf 4094009373) (lf 15101264032) (lf 3277139)) (node (lf 1482921) (lf 14564335817) (lf 139104396091627) (lf 3473789))) (node (node (node (lf 1171471) (lf 102266258800686) (lf 1171471) (lf 1171471)) (lf 96218744414351) (lf 123709085524113) (lf 139104597409980)) (node (node (lf 954862087250813074) (lf 16108003440) (lf 954862087250813074) (lf 954862087250813074)) (lf 3825655849) (lf 123709622509721) (lf 3522863)) (node (lf 2214780943) (lf 8657543201) (lf 7047241799) (lf 3514795)) (node (lf 96218610196615) (lf 15772278987) (lf 13577380161132188991568) (lf 113259361976336)))) (node (node (node (node (lf 4765048839) (lf 128653061865496) (lf 4765048839) (lf 4765048839)) (lf 1400875) (lf 44535523139655) (lf 2007157)) (node (node (lf 113811198713999) (lf 136351656640566) (lf 113811198713999) (lf 113811198713999)) (lf 32439284424723) (lf 6241853525) (lf 3227907)) (node (lf 819738705199775878) (lf 1116994424494424216) (lf 1720474) (lf 3408193)) (node (lf 794657) (lf 125358554317000) (lf 1117020815994978472) (lf 3342701))) (node (node (node (lf 92919001391241) (lf 131951865233436) (lf 92919001391241) (lf 92919001391241)) (lf 129204361715851) (lf 1712209) (lf 2040023)) (node (node (lf 6493974569610265067656) (lf 15704342595) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7852236853) (lf 12617996333166656798742) (lf 3178773)) (node (lf 7969822190145161560200) (lf 103366643826842) (lf 1843297) (lf 3244363)) (node (lf 352291) (lf 117661167575174) (lf 68727060930667) (lf 3342709))) (node (node (node (lf 10403045515) (lf 1876003) (lf 10403045515) (lf 10403045515)) (lf 15906250925) (lf 132505178595533) (lf 136905641238745)) (node (node (lf 14161207443) (lf 131955757547606) (lf 14161207443) (lf 14161207443)) (lf 1396146674501828646) (lf 48934106505241) (lf 3309861)) (node (lf 1286173) (lf 103916399665309) (lf 1859683) (lf 3424599)) (node (lf 1876149) (lf 14564270217) (lf 139104127639725) (lf 3441023))) (node (node (node (lf 43431850270727) (lf 123156980039726) (lf 43431850270727) (lf 43431850270727)) (lf 96768768688270) (lf 8265082710607389065360) (lf 139104597409980)) (node (node (lf 3691192343) (lf 16913309820) (lf 3691192343) (lf 3691192343)) (lf 66524279136281) (lf 136904298930389) (lf 3359031)) (node (lf 6375563279) (lf 1441222253529727008) (lf 196819561496614) (lf 3424615)) (node (lf 783718705347707014) (lf 1053955576194228362) (lf 132507057856721) (lf 15369109520))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109a486c56b0ba5 0x15f2487c4490a6a 0x15fa488c387071a 0xe7a489c1bd0386) (w 0xf4421c491587ae 0x2041364917887a 0x1dee3ed877a9233 0x1c7448dc7db0d95)) (q (w 0x247e3e386f0923b 0x1c72490c58711d9 0x24741c049238fb6 0x23ac2748820924b) (w 0x118421c4927920e 0x1c9a495c09f1253 0x1abc39247278d62 0x1f12496c6d30706))) (q (q (w 0x24c6390892f8f8e 0x1f163e287c70f4d 0x1bb2499c4fb073d 0x14dc2a749358fb6) (w 0x194249cc19f126f 0x1f64341493b8b0e 0x1f6c3e1493d8d66 0x25063ed87d8927f)) (q (w 0x153c4a1c6830ee2 0x15f43bd87c2928b 0x1c324a3c5871276 0x1ab43c0470d8fb6) (w 0x1f0a4a5c5831293 0x253634189419282 0x1bfa376c9230dd9 0xfdc28d493f927e)))) (q (q (q (w 0x24562088914929f 0x1f6c3d149518876 0xe7a4aac7d912a7 0xca4abc46108ce) (w 0x1b521edc43107b6 0x1f043cd49598d62 0xa0a2e9c5d30db6 0x7b4135479b847a)) (q (w 0x257649a87a292b7 0x1f924afc7e30d05 0x1b5636a86830d62 0x258637987ab0da1) (w 0x10ea4b1c34b107d 0x254421e49658742 0x259e2c385fc92a3 0x1fea4b4c22904d9))) (q (q (w 0x17f24b5c19f0336 0xe0c2a7896d8c9e 0x25be38e87710f46 0xb7a37cc7cd0df1) (w 0xd341be497185f6 0x25d6011804a92e7 0x25de12a82590ced 0x181a4bcc70d0e39)) (q (w 0x129448a497b8bae 0x148428f85570ab2 0x1da43e0872e92fb 0x16ca297c52f0722) (w 0x24740c3497f8bae 0xd9c19f49818702 0x261642c800e9307 0x1dd24c3c3110269))))) (q (q (q (q (w 0x262639287758eee 0x20623a4c7ab0e91 0x1ddc3a5498b8d2e 0x1c0a4c6c6f50e97) (w 0x554007498f8d56 0x1f54387499182a2 0x264e34b88a88e1f 0x26424cac68b11dd)) (q (w 0x3a4cbc157109e 0x2174007499990e6 0x213e427800e9337 0x1b841c886a70e69) (w 0x1f7e3ef8682933b 0x14041cf845d0ab1 0x14824cfc5570a0e 0x13c449949a187da))) (q (q (w 0x268e35686f29267 0xe7a4d2c72304de 0x14ec47149a788ba 0x14f429d88c69353) (w 0xe7c431800e9357 0x26b63ed86fe90c7 0x225432a893f05c5 0x24c432a493f91da)) (q (w 0x26c64d6871c935f 0x15ac2d449b385c6 0x1abc38349b58ace 0x26de0c086d305c6) (w 0x26e62b985750ce9 0x1b3c3afc7c70ebd 0x1d6a4dec4bf1377 0x254c36549bf8fb6)))) (q (q (q (w 0x270e4c786ce9383 0x1f82425c84b001d 0x1a0c37989c58f56 0x1bda4e3c26f0de7) (w 0xbec47046f78d62 0xa8417249c99126 0x27364df87709397 0x1b4a4e7c7d50fa5)) (q (w 0x248c3ad49d18d5e 0x225417d88ec8eb7 0x9bc35786f493a7 0x21640f046af8da6) (w 0x1cac1c846d391b6 0x23fc43981e08deb 0x73435386e090b3 0x1aa43d8861a8d4f))) (q (q (w 0x21ce1fc85208dc3 0x16da4eac23d04f5 0x26cc1c249d7847a 0x174c0e64385912a) (w 0x276638787008ba7 0x1d0a4edc2a10659 0x270c0c047438fb6 0x277e34888e093bb)) (q (w 0x10ac4f0c7490da1 0x1a3434988ec93c7 0x1a5c34888ec93cb 0x27a64a4876093cf) (w 0x6024f5c9b306f5 0x247c38146af8d5e 0x27b64f18186923f 0x27b443d49ef91a2)))))) (q (q (q (q (q (w 0x27c629d887c93db 0x10ec21a80630149 0x27d629d88da93e7 0x21f44dec9bd030d) (w 0x27e63e3874693ef 0x146a4fdc53d10f5 0xd2c42149fd87f2 0x248c3ec49ff869a)) (q (w 0xd6c491c6830702 0x20ac1ad888a9403 0x20f41ad89049407 0x281e2c38580940b) (w 0x2382504c53d11a5 0x24b40c34a0b8a76 0x211e423800e925b 0x235a42ac855001d))) (q (q (w 0x23a2506c53b0a6e 0x284629b8a0f8ac2 0x2172509c53711cd 0x25840c34a158a6e) (w 0x7140ff496184de 0x18241ec859e83ff 0xb1c1584a178c16 0x1f8e3bb87e29433)) (q (w 0x241a50dc6d5030d 0x27964f288eb0d1e 0x28761eb83dd0c19 0x222250fc6ad0f51) (w 0x16da510c87d09b2 0x17c2511c25504c6 0x1e3a512c573082e 0x28a63e18a278fb6)))) (q (q (q (w 0x269634089a50705 0xcf41a080e1055d 0x25764ae85f89457 0x1c44516c7c70f65) (w 0xa841968619145f 0x254c3c74a3186a2 0x16ac519c5f912a7 0x16ac5148652946b)) (q (w 0x23b434085bf1242 0x28e63ed87ae946f 0x183430484170bdd 0x19ba51dc1d90432) (w 0x1aa43e98a3d8c42 0x26960f689a4947f 0xfb42198933099d 0x290624981170a46))) (q (q (w 0x1c02521ca390f45 0xb7c522c7b10faa 0x10f2523c2a10c32 0x8641f04a498772) (w 0x29363e186569497 0xcfa527c5730bdd 0xdfa528c2c10592 0x25e41964a538e3a)) (q (w 0x25e61a682a106fe 0x8a4138891f05bd 0x954123491f8542 0x295e19f834314ab) (w 0xcfc1a1806114a9 0x29663e6869894ab 0x296e0e680010dae 0x269252ec2230456))))) (q (q (q (q (w 0x266c04e87fb031e 0x55c0ac88c9106e 0x22a452a805f0a7a 0x99c03b885d123e) (w 0x188c32a485d852e 0x217629b885c923f 0x217452fc53711d1 0x1aac378826e90bb)) (q (w 0x1dc42e82df0e06 0x2986218860c90bb 0x124c531c1590a3d 0x299e3ea87b094cb) (w 0x266c5328a471151 0x188446480a30142 0x23bc43f88ed0a7a 0x283431f8a110a6e))) (q (q (w 0x2914170485d90ba 0x182c4754a458c32 0x9d412a8a370bde 0x22a419f8343043e) (w 0x3fc52282970542 0x148c40c83ed0862 0x18844748a131482 0x124c477863f11da)) (q (w 0x232405080a31336 0x284429b887f0a7a 0x17be42e81ed141a 0x56441b8a311151) (w 0x266c2f781411322 0x188446480a30142 0x23bc43f88ed0a7a 0x285431f8a110a6e)))) (q (q (q (w 0x17be42e81ed141a 0x283242ec71d0705 0x17bc29b88950c86 0x28c617f88188bdf) (w 0x2834321863f13a5 0xf7c02445ef8bde 0x28de17d89028093 0x290613686ed0701)) (q (w 0x17ba523c29705e1 0x1a6400045ef8a6e 0xf441df46998d36 0x1e964e787a48d37) (w 0x186a534c02f0875 0x1a6c21c4a6b8c42 0x94c124469b887a 0x29be3ea86ee94db))) (q (q (w 0xa02538c28310fd 0xb82539c28314da 0xd141bf4a758542 0x7140e3828294ef) (w 0xbec4114a7394e6 0x7140fe4a7985f2 0x22cc114888883fb 0x29f617d887494f7)) (q (w 0x11942d485bf11d5 0xfb4355839f0f26 0x10f421d87b307c6 0x1214264848d0c2e) (w 0x29fe31f88ed0c42 0x13444998a310ca9 0xa0c040887e9463 0x2a0607d802d0302))))))) (q (q (q (q (q (q (w 0x24fc04081e314e1 0x206407f82ff0302 0x2a0426784d11266 0x23b432188950d02) (w 0x14f446483b90c7e 0x21fc0f682e2927f 0xb440c828305fe 0x28c426780fb0236)) (q (w 0x1acc35587c30e06 0x63c49f86cb0d9e 0x16fc475846d0ff6 0x1a042d785a9043e) (w 0x23b43108643112a 0x10f41f1843b0c7e 0x1b2e29e88c90772 0x206417f818d0705))) (q (q (w 0x1f0c51884cf0236 0x1b2c3c786b30e3a 0x266c1dc843d07da 0x5640ab815b106e) (w 0x2254340851f0282 0x18fc47686210c86 0x1b2e29e88c914fe 0x29cc1dc802d099d)) (q (w 0x20dc43f899102aa 0xcb419883510452 0x22a415088e90282 0x10f21a8c643112a) (w 0x131c518878f87da 0x1f0c388851f06a2 0x1ebc3d986b30d56 0x1b2c45482a10c32)))) (q (q (q (w 0x188429e88c914fe 0x23bc474889511da 0x18fc32185ef0d02 0x28345088a151426) (w 0x11941cf43518a6e 0x17be1508330898f 0x1c5a365c1ed04e1 0x18fc46946b18d62)) (q (w 0x234a3d7c8c70e2f 0x7b42c1493f85f6 0x72c2b785629463 0x19403385ba94e3) (w 0x2a06264851a94ff 0x14dc29e88c907ee 0x146a541c351141a 0x11941cf8a85891a))) (q (q (w 0x2a0c21a8417144a 0xfdc2dd85b304b2 0x283429e8a711192 0xd4629b88e706a2) (w 0x2322512c3f70a41 0x18c2dd4a838a7a 0xbec1c14a8780c2 0x2a2e2eb85b49513)) (q (w 0x1c8a546c61f0c31 0x14dc5414a8f8d5a 0x19d2548c3f71507 0xc41404a938c3e) (w 0x2a5e11e827e952b 0xe0c3d4ca8f0f51 0x187c1a28678951f 0x27664ec82de9533))))) (q (q (q (q (w 0x206254dc5d70ce9 0x14dc4e94a9d8a6e 0x2a7e16a8a0d0c7e 0x2a86320863f1125) (w 0x1872551c5371129 0x72c2b14aa58542 0x10e41d984828ac7 0x25741364aa7887a)) (q (w 0x148a4aec68110fe 0x10f2554c1590926 0x28345418a819502 0x24844ae4aab9522) (w 0x1dc051853711d6 0x16ec10f863f1506 0x16cc2eb85bd1556 0x2a445068a130ac6))) (q (q (w 0x2854007495d86a2 0x2ab4249851a955b 0x158c2dd806112ba 0x2a445558a0d1426) (w 0x76c31d897692bb 0x2aae255863a9523 0x92426781db12ee 0x124c31f815901b6)) (q (w 0x6340f6838492ef 0x274c41b887f01fe 0x2ab21c2c681112a 0xb82557ca0d14ca) (w 0x264428f4ab19362 0x3fc4ee82e09323 0x45c26749dd85fe 0x51c4ee4ab39266)))) (q (q (q (w 0x1d543e686d6956b 0xa8455a4ab7839a 0x23b44548837031a 0x2acc54e8537112a) (w 0x284c1f68433155e 0x1dc31f86431506 0x2ab450684931322 0x2ab4249851b142a)) (q (w 0xb1c33c4991941a 0xe12515c33d1456 0x2a0c05183450a6e 0x28ac12c8246870b) (w 0x55c1c28aaf8cf6 0x18fc3218a1512ba 0xfb44998a9d0a3e 0x28c1a88a130a36))) (q (q (w 0x283426289911506 0x22a415089dc870b 0x277629b889511da 0x14dc4ee81950ff5) (w 0x2a7428f8141070a 0x131428d83ed1266 0x1dc31f86431426 0x2a0c4c8809d141a)) (q (w 0x1b2c53787b0870b 0x21fc15082290c3a 0x14dc47488951152 0x1bbc13749dd9422) (w 0x7b430e87b10d52 0xd841b281e0956b 0x87c52e833d0406 0x185c2de8a929573)))))) (q (q (q (q (q (w 0x1e443d885ab1527 0x2ae436586ef0d52 0x2ad414b829b0546 0x2394474889510fe) (w 0xd4429b885b1176 0x445088a151426 0xe14267848513ba 0x264405180270772)) (q (w 0x283432180771506 0x2a44123438592ba 0x1bbe1b082ae8d53 0x12144ee8a550682) (w 0x18405080630a46 0x1dc1c2800900be 0x2a0c50a895d06a2 0x28aa1c2ca0d0c86))) (q (q (w 0x146452b86a90dde 0x124c246843d07f2 0x1aa631f86430992 0xe7c33a84650bd9) (w 0x46c07a46ef8c76 0x26923d8c4cf095e 0x264629b87fb032a 0x26424eec53710fd)) (q (w 0x2043fd4991953e 0x24cc54e89910a6e 0x19d42f6846d0f62 0x10ec21e83ed0dde) (w 0x2a0c31f83850772 0x2a8c1a8895d1426 0xdf23d8ca0d0c86 0xb8c37f86b30e3a)))) (q (q (q (w 0x1ec425584cf01f6 0x10ec1f686ef153e 0x56455683b9087a 0xd9c1b083650a3e) (w 0x7b431f8681068a 0x1aa44ee86431546 0x284c50a8a83070a 0x1ec61a8895d141a)) (q (w 0x2ab24c8c61f0cf1 0x283421d83b914c6 0x2aba515c3851506 0x283450a86430f62) (w 0x148a3d8c35112ba 0x1aa43d8815b07f2 0x284c506895d06a2 0x1aa61c28a83142a))) (q (q (w 0xfe421e84c913f9 0x1e563d587948f63 0x17bc2d787ab8e26 0x50429b88a90452) (w 0x284428d83e30a3e 0x297c50686431546 0x1aa635489dd12ba 0x7f40ea81d70ddd)) (q (w 0x2ab41f6839f07b6 0x124c246843d0876 0x257435484cd0992 0xe143d8863f0c86) (w 0xd445068a131506 0x19ec168867483fb 0x119437785ed07b7 0x97c33a46a9873e))))) (q (q (q (q (w 0x76c548863b04fe 0x1234354c43b0d52 0x1bbe1f6863f0992 0x18fc1cf83b30d51) (w 0x96412f827e8d53 0x95412d827e93bb 0x27764ee867b1423 0xb453983370505)) (q (w 0x12ac26780db155a 0x1ec44ae867b0cea 0xd445068a83070a 0x133a52ac51f03fa) (w 0xcdc01686790956 0xa044bb8249155a 0x29542f6860304fe 0x147c3d88a15085e))) (q (q (w 0x2a0c1f686a90dde 0x27744ae8a0d1426 0x1aa61a8838503fa 0x8044bbc20b04fd) (w 0x28ac1dc8a730492 0x28544ee86a90876 0x7f437787b10c86 0x28345098a83070a)) (q (w 0x18ea0fec35112ba 0x7f45404351858e 0x7f65068a83070a 0xe162d687ab065d) (w 0x1252354c7d50f21 0x119421d46ef894e 0x25762de867a8f57 0x16bc3d987c70f25)))) (q (q (q (w 0x1ac419547b38c2e 0x1e465378790941b 0x181a509c5bd0b51 0x1f343aa4a158b7a) (w 0x122c515c72b0eab 0x1f3439e4a558722 0xe441f4872b0e7b 0x29be31088d494bf)) (q (w 0x148a541c4690aa5 0x71c52b4a9187ee 0x1a041c14a578686 0x2a7e3188678953b) (w 0xe7a551c5bf0ce1 0x2ab627684f307da 0x1dfa557c5bf0bf5 0xecc21a47c78f8e))) (q (q (w 0x2ae60ed8294956b 0x9ac2bf85a30bf1 0x182c10b859e8b47 0x13cc1cf4abb8c0e) (w 0x14141cf4abd89da 0x2b0655e84ce957f 0x16a2561c4e10ca9 0x26b43d14a939526)) (q (w 0x1bc43c085a2958b 0x1acc35586ad0f46 0xb8c37f87030e0a 0x7b434082ff0b0e) (w 0x1aae1fb84348b47 0x9b2356c463134d 0x11a421a46b39346 0x1bfe406800e8de3)))))))) (q (q (q (q (q (q (q (w 0xe440008a590e55 0xa6414f8a5a8e07 0x73e0e7800e8533 0xe7a395c475073d) (w 0x144c2ab480d87b2 0x7324d3c3930732 0xf5c2ab499d933a 0xd1433d4a598ab2)) (q (w 0x2b262558674958f 0xe7a565c4a50929 0x1482021c1d90086 0x26c41c14acd87e2) (w 0x2043f849b185c2 0x14ec0808182959f 0x1a0c4a0865495a3 0x152a569c6211283))) (q (q (w 0x98c33a4ad59286 0x146c03383fe95af 0x270c0c34ad98a3e 0xd6c1bf4adb85c2) (w 0x26bc1bf4add8d16 0x6c424049af8d22 0xe641ca85530aae 0x16bc194861c95bf)) (q (w 0x161430f865095c3 0x2b962df85a895c7 0x273625f89cd0a9d 0x2b9e2838501073d) (w 0x2afa574c3090705 0x11bc3954abf89fe 0xb1c168833c8e57 0x2bb60a3818295d7)))) (q (q (q (w 0x10e24bbc9770505 0x16ca577c06700be 0x11442fb4af18bba 0xd141a04af38b12) (w 0x270e4e182e095eb 0x11242fb4af78306 0x2bee222854e95f3 0x1d8a57ec20b03fd)) (q (w 0x1f8e25f86830fc6 0x2b5257fc7dd0d05 0x1f543ee4b018a5a 0x19ac3e9c6830fa6) (w 0x1cd639a83908fab 0x1e023eec7d10cd9 0x161c2be8683138a 0x1ddc3b14781910e))) (q (q (w 0x1dde08787e28ec7 0x1fbc041810f13d9 0x154c0c581b3087e 0x1f923f1c87b0aae) (w 0x1a0c19889c58d62 0x24ec3e285f693db 0x1c2639487089607 0x2c1634182e10fca)) (q (w 0x2c1e21c802b0869 0x62c2ac4b0988d2 0x2c3638482e49617 0x2c3e21a8b07077d) (w 0x24ea588c4f50aa5 0x43c0c1494d929a 0x2c5620b85529627 0x203a4aac9550d05))))) (q (q (q (q (w 0x161c2be4b178366 0x1cbe39783909633 0x146a58dca0306fd 0x1ccc1c84b1d87e2) (w 0xc240d0837e8e67 0x160c1038594963f 0x28ac1c84b218afa 0x27164e286829457)) (q (w 0x221a591c10f05c1 0x1e8c4b34b25929a 0x1f6634187d90fb6 0x271419647db910e) (w 0x1dfe4fc877e938b 0x243a4fcc6751115 0x20c0c24b278752 0x20c4f181849653))) (q (q (w 0x2cae04187ee93c7 0x25d2596c43f12cd 0x724158420f841e 0x18ee2ba863a8563) (w 0xaba31ec5750c79 0x71c12142af8392 0x9160e382448487 0x91a124c1c70491)) (q (w 0x7141004247838e 0x18e62ba86388403 0x16722f6c5730bd9 0x15cc2f8459d8ae2) (w 0x17ae2b985ea8be3 0x28622cfc5710b3d 0x15d455549758392 0x29b60e38a6c9433)))) (q (q (q (w 0x24ea1a8c57506a1 0x1a5c49c493b8d1a 0xfae1c483ea9273 0x8c21f4c38907d1) (w 0x15a42ca4231837e 0x18be2b6862e8b2b 0x7ca153c1c1054d 0x15ac2ea41f3837a)) (q (w 0x17462b585d08bab 0x8ba245c38b0915 0xe1c1d8422f837e 0x251e34689468763) (w 0x273252ec1bf14b9 0x14f44f149cd8a66 0x2aae3458a0093c7 0x27da4b7c69112dd))) (q (q (w 0x1a8c00049f793e2 0x1a9635280008d47 0x234ec69d0001 0x1a84000469f8d3e) (w 0x1a8636b81cc8003 0x73236bc6d90399 0x1b740e646d98db6 0x73636f81cc8db7)) (q (w 0xe4236ec72d0721 0x1f9434143918e62 0x1a0e3f086828dbf 0x1cda35ec7290d79) (w 0x1f3437247298f9a 0x1a763e7869c8dcb 0x1b7236bc7cf0dad 0x1f0434f46dd8f9e)))))) (q (q (q (q (q (w 0x1b663e086d88d3f 0x1ba2396c7c10e5d 0x1e843c446e98f42 0x63d080008e5f) (w 0xe4236dc7a10db5 0x1dbc35a43918f42 0x1b163b786c48d6b 0x1a8a398c76f0eb1)) (q (w 0x1dbc39946a38ede 0x1ade38d86b68e67 0x3a352c71b0d49 0x74c00741c5838a) (w 0x72e0e5800e83a7 0x3a0ddc1bb001d 0x72400741c7838e 0x7460e8800e8393))) (q (q (w 0x3a38dc851001d 0x21ac007473790c2 0x1dbe414800e8eb3 0x3a3c4c86f001d) (w 0x1fb400747a190ce 0x1e00381e0801f 0x782005c00b03c1 0x129c1a8400d801a)) (q (w 0xd46345897283c3 0x259a3e0c53b1625 0x14ec3bb47cd8d1a 0x1f3e4f4857c8eef) (w 0x1f8626e84d50e65 0x18323f2c3a10869 0x293c12f81d50b3e 0x17e2414cabb0fdb)))) (q (q (q (w 0x21863418851943e 0x219e00580070391 0x2672435c34b06fd 0x1bf2437c58d0b1e) (w 0x19412347318e62 0x240718a5692e7 0x2c4e49e871c93d3 0x17ea597c3a1086d)) (q (w 0xfb4587495592aa 0x2cce2f18aba9663 0x2cd621689e10309 0x181c306825f149d) (w 0x2b943ca8682966f 0x17b259cc885110e 0x2cf633c8b3b84c6 0x1a9a59fc43f0bf5))) (q (q (w 0x280c1c04b4186b2 0xeac1d187029687 0x11ec5958428968b 0x2c4c1c14b2b887e) (w 0x2d260d88558968f 0x1841234b4b88e2 0x2d3e38e8380969b 0x24c61c189310cad)) (q (w 0x2c0068007108d 0xd5c1838a5a96a3 0x5403c810706a6 0x6140c183810706) (w 0x257c49e89d10e3a 0x2d5603b818496a7 0xfa25abc5bf12a9 0x55c43b4b5980b6))))) (q (q (q (q (w 0x2b741bf882b069a 0x147a43bc309032e 0x2d760a08b5b890a 0x4045688b5f897a) (w 0x257c4e8876316c3 0x104428d4b638316 0x2d9e36a8ad096cb 0x2da64af89d10305)) (q (w 0x2dae03f83ad0855 0x2da258dc7271635 0x2c4c1bf4b6d81fe 0xc1df843a96df) (w 0x1d6c1c14b7180c6 0x13841848101097a 0x1d6e0c581af101e 0x2bda5b9c4a70cf1))) (q (q (w 0x9642f84af78542 0x21d25bac5b30b76 0xa40e24b6d96da 0x2de61848ad296ef) (w 0x19525bdc61f0c2d 0x1c9c3e1837f1532 0x2b925bec765137e 0x18842b0893b1452)) (q (w 0x147c0a08b529453 0x1fbc42288791102 0x28060c58a0096ff 0xe043918a1f0f99) (w 0x28044458679068a 0x6bc4158b7f094e 0xe7c270880f0366 0x10fc0c588871106)))) (q (q (q (w 0x21de589887696ff 0x6cc407864316d9 0x155c0c585530902 0x2b0407d8b6896db) (w 0x147c0a08b6d085e 0x220c1cf848d0a36 0x2db62ab818b0aa6 0x12f43b28b7d1635)) (q (w 0x2d9c0a0851f090a 0x6cc40781010612 0x220c1cf848115be 0x2db443e8b7f0316) (w 0x20aa58dc5570aa6 0x21e444081af16a6 0x2d4e3f7818b108a 0x5045a98b63101d))) (q (q (w 0x10f25a9c46b0a3e 0x5041d0818500ee 0x26fc2908b638976 0x17b438e83f71236) (w 0x19d41a282630702 0x62c500888b0cf2 0x2d4c242875b1056 0x28061fb843c8eb7)) (q (w 0x2c6c5a984a70eb5 0x154c5b6887d16fe 0x1d6e441839f0aae 0x14645778b07108d) (w 0x1d6e3ad88889637 0x5040c586d51651 0x257c3a58b2a96a7 0x2d4c29083e310f6))))))) (q (q (q (q (q (q (w 0x1fbc2ab8a8310f6 0x1d6e3ad855308f6 0x19e41a2819716dd 0x147c18488771116) (w 0x2cae0ca8ad090ef 0x14042558877101d 0x220c1cf875b094a 0x46c423475b9112)) (q (w 0x220c4f88ac11566 0x1c8c50f8b2c90ef 0x21dc4078309153a 0x27ec541842f110e) (w 0x62c28d851f00ce 0x27c2391c5530aae 0x27c2391c723091a 0xe7c3ad872309da))) (q (q (w 0xe02391c8891106 0x24f438e875b869a 0x17342e5899c90ef 0x2b0659e86749567) (w 0x50428f4b2d8c62 0x2d4e0a08520967b 0x146a5b3c6310ce9 0x2df62428b6d87c6)) (q (w 0x1d7c3a584c1084e 0x40c5bfc7df12be 0x21ec1d487e3101e 0x21d427f8553087e) (w 0x1f8e31f887d0c82 0x2cfa5bac3f716e9 0x1e8c5ba88850b7e 0x2e064438663127a)))) (q (q (q (w 0x29fc5c1c3370485 0x17b41fb85210b76 0x18c433c867504c6 0x1f8c5418b811116) (w 0x1c8c27f85530ac6 0x17f23f1c883073e 0x27c25c0c3830f52 0x1c8e39187e30c7e)) (q (w 0x1f8e30f862113f1 0x62c0d78ae9101d 0x2e16168867a93f3 0x19d433d82d10c75) (w 0x2d464418b50970f 0x15325c4c5610b51 0x2e362248b8b833e 0x2d425c7c6a70f3d))) (q (q (w 0x2e1a5c8c291051e 0x16fc3354b939592 0x19bc12885d0972b 0x161450a45d18cd6) (w 0x182c1ec8608942b 0x12fc00a842c87b3 0x178c56c43ab8756 0x2e6620e8b978bae)) (q (w 0xaec39983590399 0x194433682090b1a 0x222c294862115a6 0x21e444085bd1732) (w 0x2bfc4e7892f108a 0x1d7c25d849b090a 0x109a5ccc3a90fbe 0x11fa5cdc40b080a))))) (q (q (q (q (w 0xe6430386091722 0x19442c28b87072a 0x19ec33a861f05a2 0x1fc3524b919112) (w 0x10ac21387ef00aa 0x21e4303843f08f2 0x10fc55d407f908a 0x543524b9d9106)) (q (w 0x2e7e215842700aa 0x33c5cf807f1739 0xea451084bf0976 0x1cd443c884510fa) (w 0x188432885850b1a 0x2e645cd8b911116 0x24bc3a584bb0936 0xea43ef895f0ebe))) (q (q (w 0x222420e88791102 0x1fe510887d0a7e 0xa9a5ccc41307fd 0x175c5c34b9d85b2) (w 0x2e8e20785fa9743 0x1da639687690a61 0x24ec3c086110975 0x288443e88890752)) (q (w 0x221c3ef892f0ebe 0x354245407f80fe 0x16ca5d2c6190c2e 0xe025d3c5d907e2) (w 0x151418181cd06b2 0xfaa2a2c8451102 0x2ea6215842700aa 0x15145d285770ac2)))) (q (q (q (w 0x1ccc37a873f0eaa 0x19442c7858d0e5a 0x21e44408ad30c42 0x24bc51686df0e4e) (w 0x14a44af874b0fbe 0x1fc25888890a4a 0x153c21081848a8b 0x14843b48141034a)) (q (w 0x16a431183e307ca 0xe7c1e085610c2e 0x221456c8485091a 0x2e442de85d70bc6) (w 0x107443c88811106 0x256403f853f1112 0x1f7c4978a2d0dbe 0x257c3ba8aff0d52))) (q (q (w 0x1da25c8c5451116 0x19442c881a51746 0x1f7c49788791102 0x1dd42a78683143e) (w 0x161c2fb4bab92be 0x287c5d587e30b7a 0x17ea3f1c4490d06 0x1f8c24b8b870b7a)) (q (w 0x22245c888870892 0x15144458683143e 0x194c3218a7c8a8b 0x15042b08ba90aee) (w 0x21e4440872d0e7e 0x188429484e709c6 0x28b4497874b174a 0x1bd43aa87df12be)))))) (q (q (q (q (q (w 0x21e444085290c42 0x1cb627184e70962 0x9541fe8b830a3d 0x19ec2d985b5094e) (w 0x221c2eb8a9b170e 0x29c4445888912ce 0x193453b86788fc7 0x1bd43aa8ba50c3e)) (q (w 0x259e2b088791102 0x29f620784050b51 0x1c9c25889671111 0x22143ef8a2d0dbe) (w 0x1f8c442856114fa 0x2bfc34186a9143e 0x139c03f872d1116 0x15142a0854309c6))) (q (q (w 0x67c56a407f9112 0x17422a2c07f0a87 0x2e2a2e8c7330f3a 0x22042d085d10882) (w 0x17cc27184e710f2 0x28ac5d245d18c42 0x22142b085c50e5b 0x273c3ba866b0ba2)) (q (w 0x1f7c57f895f145a 0x139c43c88810c42 0x151403f84e309b2 0x95412145d19112) (w 0x19ae28f867b066e 0xff4335848d170d 0x175c53885b30b6a 0xf942e485a88cd7)))) (q (q (q (w 0x14c11749678d42 0x10a42d485af0b92 0x1ba41c8844107ca 0x18645d282a10eae) (w 0x1bd2374c8791102 0x13c34c496792ce 0x46c58288470546 0x211443c80fb022e)) (q (w 0x2e462de8b869707 0xa8c34c83e70b52 0x133c242848d0c3a 0xeb40f489671706) (w 0x18942be857f0742 0x21d437486490c9a 0x1aa43a585610c86 0x2bfc4af87c7145a))) (q (q (w 0x220433588850fbe 0x139c268884510f2 0x203c51084e309b2 0x222c444854509d2) (w 0x1dd45c643ad8ba2 0xeb4443807f12be 0xeb63108b9480ff 0x15161a18365048d)) (q (w 0xaba2e8c157067d 0xd0c1a0864d8586 0xf5c1ee897a8cd7 0x259e0a983408dd3) (w 0x38c24a4b838482 0xfc458e8b8d8a42 0x2de44074b958732 0x154c268850716f3))))) (q (q (q (q (w 0x21fc44488830e56 0x15625d5c39500fe 0xf7459b4bad8e56 0x2ec61838350975f) (w 0x144c0d78aab1055 0x220c5d685530316 0x21fc391846f0732 0x2eae4458bab00fe)) (q (w 0x18842a984d11649 0x27a25d9c88b164b 0x10fc3ed49e981ca 0x2eac03f887f1766) (w 0x280c58f47db9112 0x68c5a14a039056 0x2c5a58fc7ef1056 0xdf2501cb1f1406))) (q (q (w 0x18b43158ab3060e 0x280a315c6710cde 0x172c2fb462d93f2 0x13dc5bc466f8886) (w 0x11bc39149f989a2 0x155a501c55308ea 0x1b7c39389f90c5a 0x222c03f887f0fb6)) (q (w 0x121430d462d9112 0xf8c29047db8a3e 0x105c1cc8b8693f3 0x18b452c85590e46) (w 0x2ba258bc07f10fe 0x203c36f87270316 0x154c071849509ee 0x104c20b851b0a42)))) (q (q (q (w 0x1fc43f862d170e 0x1c8c1cc8b171112 0x255258fc07f10fe 0x280c2a98887087e) (w 0x21fc3168b870b7a 0x280e58f839500fe 0x38c5a1c3ff0a41 0x2de656c84950012)) (q (w 0x25045d5ca9906fd 0x1b7c39383091767 0x62c3168889176b 0x280c2688507101e) (w 0x2c7c58b807f10fe 0x4fc06b80f880ff 0x1a9c3df40d7827a 0x18b6179837e81f3))) (q (q (w 0x186a4a1c9430a99 0x19942d44a03854a 0x2c7e261851c962f 0x2a4a5dbc5e30ce9) (w 0x147c290848507c6 0x122408384c09527 0x2eee2cb839e9773 0x13be27c84ef073d)) (q (w 0x16ec2f080650485 0x140c1cf45e18b66 0x2cf43e04bbd8a16 0x2dfc2608547090a) (w 0x190443a810f0eee 0x1f7c3af807f0752 0x21f22a3c95f13a2 0x21fc03f85470c7e))))))))) (q (q (q (q (q (q (q (q (w 0x1dde2ec86068a8f 0x19ea5bfcb8d0a35 0xdfa511c5df1446 0x54428f4b8d869a) (w 0x107c58b8ba4977f 0x2c8220fcb210752 0xfc45784b178f16 0x177c1b2867a95e3)) (q (w 0x18cc1b086789783 0xd0407082ae9787 0xf8c5bf4bc5867a 0x1c8c2138395178f) (w 0x18fc43e8b950752 0x154c21f895f0e96 0x1d025e4c54700fe 0x2ea4044808f0d4a))) (q (q (w 0x2ea61d48bb90856 0x2f2e35086e5045d 0x10445e6c63f16fd 0x151c03f85530732) (w 0x1f7c5168616979f 0xe5431f8b7897a3 0x10745e48bcf0e46 0x24b25e4c54700fe)) (q (w 0x62c5b0492d8106 0x13445bf89150ab2 0x2744284880f09fe 0x21f4441895f0ec6) (w 0x151c03f8bc909ea 0x151e01f813c80ff 0x2d861ca83990e45 0xc64407810310e9)))) (q (q (q (w 0x1cac4bd43138626 0x1dde39587769793 0x60a5e7c5bd0ced 0x104c28d4bd381fe) (w 0x2f5e03780be97ab 0x1f925ecc5e50ced 0xe645bf47e587c6 0x12945bf4bdb96ea)) (q (w 0x2f7e268854297bb 0x21fa52fc05b14bd 0xf4c5874bdf97be 0x12944a74be1886a) (w 0x2f961f68b7e97c7 0x121429181410309 0x10e41d080770976 0x9641214be7886a))) (q (q (w 0x27404c884697d3 0x187415c862e97d7 0x129c4a74bed8c2e 0x2fc6596839e97df) (w 0xe7a5f9c39917c9 0xbcc5a34b6796ce 0x12d625a818697eb 0x4ea5edc3f717b5)) (q (w 0x2fde1df802f004a 0x2dfa5fcc14116a9 0xfdc5fdcb0f072a 0x24f43b88b8a97fb) (w 0x21ec5fe8b8b887e 0x2ff643f863f00fe 0x2fd425a8b7b0cc1 0x1f7c516875f17ce))))) (q (q (q (q (w 0x10e403b86df12b2 0x2fb225ac07f10f6 0x15f41c884b30f76 0x15342a585f509a6) (w 0xf540cf84b496f7 0x1fc43d8b0f086a 0x67c5bd44b590fa 0x16f42e08b670782)) (q (w 0xfb459c85a91116 0x220c44384b507c6 0x1fc43d88791102 0x1f1c2b0887d0c8e) (w 0x2bfc35487df145a 0x12d6442893d0ee2 0x734314829b0c31 0x125c44585c50e66))) (q (q (w 0xe7c5b381e9074e 0x16142cb857f0afa 0x16bc2de824f0c0e 0x2fec1f183ed0b52) (w 0x21e44408883096a 0x21f403f887b108a 0x1f7c51687c70ac2 0x2e2c4428aff0d52)) (q (w 0x190431f887517fa 0x2e1a25ac87f17be 0x10e25bdc39f0bba 0x2e2e1fd85bb00c2) (w 0x175c3748ac90a19 0x2fd60f0867c97bf 0x2fee1fb8bf90a41 0x2c1c1218aa9108d)))) (q (q (q (w 0x16cc2dd82591716 0x38c58d4b8b87ee 0xfdc4a785211637 0x14842428b6297fb) (w 0x39a5b1c3f7129e 0x113c36e40ef81de 0x1b7439c4bff8e72 0x15345ff83b09803)) (q (w 0x153421f8b8a97ff 0x21ec49e8771033e 0x21fc441856300fe 0x7c0cf8bfe8ac7) (w 0x221c3c085870afe 0x12c403f88791102 0x1f1c49e87710ac2 0x150c27184e70fbe))) (q (q (w 0x163c0f4857e8f03 0x15fc16b86529717 0x193c0cf838297ff 0x1f0c38e861917fe) (w 0x1f7c51685430f8e 0x190c43a8561127a 0x1dc05587ee97ff 0x102421a843d08da)) (q (w 0xd42d483e30806 0x1b7436b86b70b92 0x7c1d887390e76 0x19242be857f0742) (w 0x1e045c58bff0c4a 0x150c27384e309d2 0x2bfc35d87c70d52 0x22142b0893d0fbe)))))) (q (q (q (q (q (w 0x12c432188750ac6 0x21ec42288791102 0x12d4444887f00fe 0x102608781868157) (w 0x12d40558a210a85 0xfec21c40ab90fe 0x10ec1da8beb108e 0x24a225acbeb08ce)) (q (w 0x2fac1cf854387de 0xec225ac883096a 0x181a2b1c57f003e 0x117c26345c98826) (w 0x11942cb8b36898f 0x119455a46b7873e 0x1e0606886988d77 0x175c3748ac9073d))) (q (q (w 0xe4c1cc850c8dd3 0x1fb620987ec908f 0x2aea2e4c5c9166d 0x1bec15347ed8fda) (w 0x24a614b861c8df7 0x287c2d58af314bd 0x2bfc3418b390d52 0x1fc43c88810ac2)) (q (w 0x297e44288870b7e 0x2cda55ac4d90a9d 0xfb42be8af38b0a 0x2ce621d84390742) (w 0x55c53885e116e9 0x149452f83f70a42 0x222c296882b0a52 0x1fc43d887f0156)))) (q (q (q (w 0x297e5388bda8bc3 0x1dc44ac89bf16c5 0x10fc43f854f0ef2 0x26fe03f887b17fa) (w 0x16cc2dd85db0485 0x14840ab815514e2 0x2ac296882b07ee 0x2d8e03f887b10fe)) (q (w 0x147c1f6848d0d6d 0x1dc0c281410a42 0xf2c5154beb9672 0x22243108651174a) (w 0x1f1c2a7843f17d6 0x1dc43e189d114ce 0x24f44af8aff0fbe 0x21e444088830ac2))) (q (q (w 0x21fc05585290a4a 0x21ec43e88851116 0x139c3964a2b80fe 0x299c31f88890c42) (w 0x21f4515856115fe 0x14a429288791102 0x2214445887f0156 0x1a641e586f49457)) (q (w 0x43425c80530afa 0x147c0a08b69030a 0x186430b80d5090a 0xf8c2d785a90cca) (w 0x1f1c2a7843f17ce 0x27443b186a914ce 0x257c57f87df0ee2 0x21e44408561127a))))) (q (q (q (q (w 0x2ac2948525108a 0x221403f887b10fe 0x17844458b631456 0x2da4028878097cf) (w 0x12dc1d7861d1436 0x299c3e38b210966 0x1e2c2b08aff0fbe 0x136426b86f50e66)) (q (w 0x2d8c4428a2b17ce 0x21e444085e10be6 0x2ac2948525108a 0x12ba259c88b10fe) (w 0x8b42d745e18c72 0x28ae3e186508f03 0x2d8e1cc85e3170d 0x221a5f3c10f0979))) (q (q (w 0x15f42c285f50c0e 0x10fc21d85bd0742 0x1f1c2a78bf90b52 0x1f7c3b889d10d52) (w 0x158449e895f15fe 0x147c4a783e3110a 0x1fc43d887f0a36 0x2a4c21f8b1a97d7)) (q (w 0x1dc43548a670a9e 0x22142b0893d15fe 0x10f44ac8bf897ff 0x21f42a784c90ef2) (w 0xfdc4df843f0a42 0x1fc43d887f17fa 0x21fc5f58bff17d6 0x132603f887b0966)))) (q (q (q (w 0x2a9c3f189c117f5 0x2fbc37784b50c7e 0x175c12183370cf2 0x16ec2d98a7f01c6) (w 0xfdc5788a230a42 0x1fc43d8663129e 0x21fc2a08a710966 0xe7a25ac0ab0992)) (q (w 0x158c2be47e3882e 0x1ca43aa8ba50c92 0x18fc44484e70dea 0x158e43c888110fa) (w 0x288432087c110e9 0x2a4c0a085630962 0x1aa453387c714fa 0x257c57f87df13a2))) (q (q (w 0x21fc25a88850ac2 0x132424f84b300fe 0x105c59d40ab8156 0x17b2259c6790cea) (w 0x2c6c28d44b58732 0x10ea264c3ed1342 0x67c0554563876a 0xe844fb40ab90fe)) (q (w 0xfb443e84350202 0x13444418abf09ea 0x1d5636a8bf88e53 0x10e40c584c30a3a) (w 0x2af41f68559086a 0x21ec0558b610d5a 0x1ca2440c88300fe 0xfb4407843900ee))))))) (q (q (q (q (q (q (w 0x2d843568abf0a12 0x220c03f887b0156 0x2c9444447298316 0x2d8435685590e52) (w 0x220c03f887b0156 0x1aac59b47299116 0x1ab439183dd07a6 0x1ca45f2888316c2)) (q (w 0x21ec0558b611102 0x2d84356855300fe 0x220c03f887b0156 0x220608089f68e53) (w 0x248a4dfc4f516fd 0x197c33f89c1868a 0x178c2ac86070316 0x220c5b086ad157e))) (q (q (w 0x1fc43d80ab0e52 0x98c31d867893ef 0x2afc5c385ed03b6 0x130c3aa84369443) (w 0xfb44d08b7f0a36 0x15640c585531442 0x2d84356872917fa 0x1fc43d80ab1106)) (q (w 0x2b9c5da880e8eab 0x1d544fb84c91112 0x15640c5855309a2 0x220c5b086ad0e52) (w 0x1fe03f887b0156 0x19d2055c6330cf1 0x1ac419744c98cb2 0xe7c2528ad88cb3)))) (q (q (q (w 0x1d562f185d70e53 0x22024fbc69700fd 0x1252440c87d0106 0x22043f74a2181ca) (w 0x96c1d48b510522 0x197c34a88870c1e 0x104c33d86750c66 0x13fc43e8b7f101e)) (q (w 0x220c55f84f50a12 0x222c2ac818b09a2 0x21fc03f887b0d16 0x1d545c9460f93ee) (w 0x1a4444447559106 0x183e03f860f101f 0x13d427f841116fd 0x1a344434881957e))) (q (q (w 0xf5c44088890eaa 0x21fc345888b0c1e 0x183e03f888313ee 0x2afc27a84ff17c9) (w 0x1fc441869710fe 0x117455f460f8c1e 0x220634b887e8eab 0x183e03f860f101d)) (q (w 0x222e03f868b1115 0x27de34b855310fd 0x1fa511c60f00fe 0x1a5444348819102) (w 0x1ef258dc07f154f 0x2fb4151807b0d46 0x299c170842b16d6 0x1d843ae87090e92))))) (q (q (q (q (w 0x2d4418984c10eca 0x121417982c910ea 0x198432083a90ac2 0x17942ff888515b2) (w 0x1fbc33c8a9b10fa 0x125c318863f16ce 0x1cac237847b08ea 0x222c33188811636)) (q (w 0x211443c88830c8e 0x288c21f887b0c1e 0x2a9a03dc07f101e 0x1a5c43f89f708d2) (w 0x1ee03f860f00f6 0x178c33a865f0c0d 0x152c51f877280ff 0x183e20a80728627))) (q (q (w 0x8c23aec9d30ca5 0xd023b9c6a10dca 0xc2444f47ef8476 0x211611e8342901f) (w 0x28d243dcb1306a1 0x164c559487f8b7e 0x1ea455745938b22 0x2206310889e8f53)) (q (w 0x220e0a4814b0d49 0x2216181835506fd 0x222e1a3830106fd 0x27de1a082c30685) (w 0x288e49e834b169d 0x2264006800b1095 0x28fe18386a6946b 0x28d2553c1570681)))) (q (q (q (w 0xa3413f4a35800e 0x2c6e11e83409627 0x8f44eb860304fd 0x2c96050843c93af) (w 0x2cee4bb82010505 0x146a5a8c2c30cf1 0x26f25b0c52101c6 0x1ddc55f49bd8202)) (q (w 0xa341404b6b89fe 0x2f96252851e976b 0x144628883950a29 0x156228ac8991469) (w 0x2d2c5734a3588d6 0xd9c0a7816a97d7 0x24c62c3893097f3 0xcf25fdc2110401))) (q (q (w 0x182a5fec34101c2 0x9840394bff84b6 0x18ea601c16902d6 0x27421b4c05894e) (w 0x27421d4c078772 0x1f1c2bf4c098772 0x2ebe5d787ec9817 0x1a9a521ca430bed)) (q (w 0xb1c1574c0d8446 0x16bc4a985fc981f 0x7541438a1692a7 0x214634088509823) (w 0x2a72609cae511dd 0x104423f4a9d8e4e 0x26c617c89b0982b 0x7224d9c9b30705)))))) (q (q (q (q (q (w 0x171c3364c1781ba 0x306e1258a5a9833 0x26c260ec23b0cd5 0x1ea43ad49b18d02) (w 0x71c0e282828f53 0x308617c89b2983f 0xcb2611c2a105bd 0x2fa42d949d993b2)) (q (w 0x1e442d64be98b76 0x30961fb85ba8f23 0x296a613c93b11d9 0x185a614c1ef03ce) (w 0x28bc30d4c2b8ac2 0x26ce34089b2985b 0xec2617c6e50d41 0x15fa600c3871802))) (q (q (w 0x1bdc1354c318b0a 0x1bb6376826a9867 0x30d61c6856714b5 0x30de38e89ad05bd) (w 0x4ea61cc2630be1 0x18843294c3b842a 0x1ae10f806a987b 0x205a2a2c545067d)) (q (w 0xed43d54c3f8612 0x2cdc1ea843a8f57 0x2dcc28f4c4188ca 0x310e0f1826a96e7) (w 0x16aa622c5e90cf5 0x1d542ac4c478ac2 0xefa3aac1fd0aae 0xb0c15843d587aa)))) (q (q (q (w 0x312e1e983be9893 0x181a626c5610c31 0x104c2dd4c4f8b2e 0x2043fb4c518b6a) (w 0xea42154c538126 0x315e0498a1a98ab 0x20da62cc1ed1129 0x20ca62dc8ef06b6)) (q (w 0x20fa62ec8a5028e 0x152a62fc8b1028e 0x176c2da4c618a5a 0x318e34a89088bb7) (w 0x10b2632c4490851 0x2be2633c8d10752 0x30e41a04af98d26 0x1b7a61ccc510b6a))) (q (q (w 0x31a61a68a0d941a 0x8be11786a30dd5 0x22b40058007109d 0x71c0e2827a98d7) (w 0x2dda636c00b000e 0x2dde13f827b00be 0xcfa635c00d18d5 0xabc19d4c6f855e)) (q (w 0x31ce11d81c698e3 0x31b263acbfd16ed 0x31d41a04c6d801a 0x183420b8a4e98eb) (w 0x3942914c778c12 0x31ee164833c98f3 0x31f6109820d04f5 0x29ca63fc3651789))))) (q (q (q (q (w 0x3042640c283046a 0x177c2da4c838bca 0xd02643c235190b 0x31ea644c2331422) (w 0x19ec31c4c7b8582 0x112c22a88d08c73 0x210427488089917 0x323e395860c991b)) (q (w 0x19e2648c5d70c11 0xa144334c938592 0x147a64ac8f31002 0x305c1a14c9781ca) (w 0x32663108806982f 0x1fc264dc3a91121 0xd8419e4c9d810a 0x32860e48342993f))) (q (q (w 0x16ea651c20d0501 0x26c13c4ca5847a 0xdf213cc28903ee 0x14242ab4c37986e) (w 0x11c423b839e994f 0x9c016828088e3 0x32a611a85da88ef 0x1482655c6870bf1)) (q (w 0x32be1fe8cad82aa 0x4e1e780130069 0x93400986b50399 0x2c82009c0ad015e) (w 0x11242a640358752 0xa040308248815b 0x84c10681d518fa 0xf3e2c385f8815f)))) (q (q (q (w 0x2a9a35ac041026d 0x3345ce4aa786ce 0x2e1454d4b9d856a 0x19c0ae4b858bae) (w 0x18cc1b086769963 0x32d639585529967 0x19d265bc5d70ced 0x18cc33a4cb98bfe)) (q (w 0x32f623c839e9977 0x15f265fc1570a3d 0x8a42d5477f8efe 0x330e1fb84389983) (w 0x2d1a4cac6971329 0x6a60d4869705f2 0x252e2b0894b0d05 0x33164088643102d))) (q (q (w 0x331e26c84e11031 0x331c41184db11d9 0x235c2748816998f 0xe541cc84809993) (w 0x331c66488e09997 0x333632189849993 0x333e47484db103d 0x186140806104f5)) (q (w 0x3346234847b18a5 0x334e10b82110501 0x31da620c3931881 0x1a544aa4cd58b32) (w 0x2f4e0c68bd292ab 0x156a66bc95d0bf5 0x24c4484cd9957a 0x337631b839e99b7)))))))) (q (q (q (q (q (q (q (w 0x1d6a307c05d0c1d 0x1a1c557475b8d16 0x219e0068866955f 0x28f2232c465189d) (w 0x1a1c5514a3d8d0a 0x2f9e29d8be69547 0x2ca2641c1dd1905 0x14ec5dc4b298a7a)) (q (w 0x221634288849773 0x30d2204c53b0811 0x1a4c0564c358386 0x337e34683ce815b) (w 0x8ba3d4c6950f51 0x75466a422f837e 0x2536346894c99ab 0xeaa569c68515a5))) (q (q (w 0xe4c59843ab8a72 0x2ace2b58ab29663 0x30a22c9c5690b25 0x15a44374c29837a) (w 0x26f629d89bc90df 0x21824dfc4ff137d 0x1a4457448618d0a 0x2ea629e8ba895d3)) (q (w 0x48e09180050249 0x3192092c6870cdd 0x14d4056466f8a6a 0xeb634683ac815b) (w 0x3072608c1dd1821 0x1a2c43b4c1d8012 0x31963458c6890ef 0x17b2498c6951261)))) (q (q (q (w 0x1ae404a4c6984b2 0x22b46354ce18d3e 0xc002815c98d7 0x3396128899c99c7) (w 0x15fa673c5871139 0x17044ce4ce98ac2 0x33b60188bfa99d7 0x33be46a844b100d)) (q (w 0x33c63f4844b1065 0x1a4679c2590491 0x121428e4cf58b62 0x9ec0308cf299ef) (w 0x33e61c98a4e99e7 0x78c2c28cf30c11 0x15cc3044cfb8afa 0xea446a4cfd8ae2))) (q (q (w 0x34060eb81fe99ff 0xbc2681c1f5142d 0x312600280271892 0x1a6a67cccf90b3d) (w 0xf8c2914d0580d2 0x34262b089049a0f 0x154a685c5871215 0x34361ca83990902)) (q (w 0x90a687c09f0875 0x16d4688c5b300d2 0x345637181f29a27 0x345e3fd844d1191) (w 0x29a2158c2b105e1 0x31442f84d198146 0x161c4814d1b8b6a 0x347e0068c1e9a3b))))) (q (q (q (q (w 0x1c005800d0f11 0xfec34d4d2191f6 0x188447143fb8006 0x349620c80749a47) (w 0xbc2693c09f0185 0x1e545c44d2983ea 0x34b606d833e9a57 0x1406d81ff05e1)) (q (w 0x34c62f2867a9a5f 0x18e62f2863917b1 0x2f6647d862111fd 0x343c486211331) (w 0x34ce5ec80070016 0x1c005800d0395 0xaa44334d358ade 0x34e631089089a6f))) (q (q (w 0x16c69dc24b1795 0x1b6c38c4d3d837e 0x28c54a843c8e33 0x34fe2b08b18952b) (w 0x194a2a8c55117c1 0x31e419f4d418b0e 0x8f463a4d4382b2 0x5140a186a49a8b)) (q (w 0x35260ab85209a8f 0x352e69b83630681 0x1e9655187a5155d 0xa0a6a5cd4b0685) (w 0x36c1a14d4d8136 0x354663d8bc49a9f 0x19e433d84b50c75 0x354e33c82cd096b)))) (q (q (q (w 0xcf26aac1fb0505 0x97c33d4d57855a 0x97c2da4d59896a 0x1b5c68a4d5b9a36) (w 0x33e667c8c769a2b 0x28f26aec2a90969 0x2dda3e9c6850fa6 0x13743284d5f82b2)) (q (w 0x164e3428ab30b26 0x20526b0c361067d 0x3437f4d638a7a 0x2074003881d0016) (w 0x2b5e56b86789acb 0x5042428c2d0661 0x1e82616c5210a36 0x23cc006800b000e))) (q (q (w 0x3400381c69acf 0x2c00388549ad3 0x22426b5c8cd001a 0x1e444b44d6d83da) (w 0x2ef433047918452 0xe1611483849adf 0x1c144d1822904d5 0x35c60f682a105be)) (q (w 0x35ce08780ff102d 0x35d644682291135 0x266a6bbc68f1285 0x35e6005800d000e) (w 0x9fa6bdc68f1289 0x35f600180290492 0x35fe4098101114d 0x35cc40881011125)))))) (q (q (q (q (q (w 0x360e005800e9b03 0x308a6bcc8e71af1 0x7b44b04d8583da 0x204c3f980ff0102) (w 0x9b44c684289b0f 0x30ce61986de931b 0x18326c4c1ed113d 0x14f459a4d8b88da)) (q (w 0xea4049842c966b 0x363e08782e29b1b 0x9bc13580531835 0x2a3e5478cde9b23) (w 0x32126c9c1910f81 0xea459a4c858472 0xbe40cb837e966b 0x365e14f82e49b2b))) (q (q (w 0x10642f84d998196 0x81415e81cc8833 0x46c0e342bd8ada 0x18cc4f345f1822e) (w 0x24c4644d9b932a 0x367e33c88e29b3b 0x9bc4b481ed1135 0x21ee345887a9b43)) (q (w 0x368e34a8691120d 0x35aa6d2c2fb168d 0x144a6d3c3170632 0x360457b4da98956) (w 0x7dc1404af79126 0x19c6345867083ef 0x1bc41cf83d31969 0x14943994dab91b6)))) (q (q (q (w 0x2d061aa8b409b5b 0x25326d7c6211275 0x113c6724db18c42 0x26aa6d9c5fd0bf2) (w 0x98c63a4db597b6 0x36e602982309b6f 0x36ee29485250e69 0x9ba6dec3fd0b75)) (q (w 0x2bea6dcc26b1b72 0x14a46d64afb89ce 0x138c31186509b5b 0xd1c51f4db39b66) (w 0x28fe1c083830692 0x36fe32986670bf1 0x24ea6e0c0771985 0x1cd42718ad50942))) (q (q (w 0x121430b4a3f947e 0x371604f8cc29b87 0x2aca52ac49b14a9 0x27c4d54dc7860e) (w 0x372e3ca85aa9b93 0x2d826e6c0a104fd 0x2adc2454dcf87ee 0x374610f8c42956f)) (q (w 0x374e05181fb0501 0x10e26eac3f7160d 0x1a626ebc09907f2 0xfdc5844dd98296) (w 0x26ac5418db49bb7 0x29c432285090dbe 0x1a2c6ca88170cc6 0x31926eec893069a))))) (q (q (q (q (w 0x1ac438e8ddd03fa 0x2374150832b0e1a 0x377610f834d1126 0x25f232cc6590dbd) (w 0x1b4a6efc835035e 0x2dba6f0c28b050e 0x1b7a5b7c537033e 0x272453a837f02f2)) (q (w 0x5e6449834d0d16 0x2d840d7806502b9 0x26ac1f187550a42 0x16fc63285ad03fa) (w 0xcac389879511b6 0x378e453821f069a 0x16f42348465161d 0x16ac0fe89ab07c6))) (q (q (w 0x237c2b08c650b5e 0x365440b81791bc6 0x1ac43ca898f0e3a 0xcac38987110e1a) (w 0x224c10f8ddd0542 0x5e6453834d0d16 0x11a458783951b55 0x17641f785b68e23)) (q (w 0xfbc1fb871087df 0x1a2c1a68b6f11ae 0xfbc4d5887a87df 0x17641f885b687df) (w 0x29d40be832c90f7 0x26b4386893d02fb 0x36ae150834d0d16 0x156a6eec3f71355)))) (q (q (q (w 0x5cc5824de388d6 0x67c43b4de5938a 0xdfa6f3c1fd11ae 0xfbc38e8db51bca) (w 0xd3434586631b56 0xfbe53888930542 0x377e0a081471bbd 0x379c40b8ddd138a)) (q (w 0x29c42dd83ef05f2 0x23741a6868b11b6 0x378a1f7c8930542 0x2b9c2ab4beb97d6) (w 0x66c3d44de39696 0x379621f846b0ff2 0x37a63fc8de31069 0x205c0c5819b0322))) (q (q (w 0x1c7446b8d9506fe 0x1a2c46d8dab16de 0x1d5c2454dab869a 0x186430e86db0c4e) (w 0x271453382250292 0xd343458aff18ca 0x237c6f285529bd7 0x7f44d585091506)) (q (w 0xbd417c88171bd6 0x15846d589c905ee 0x224c150885711b2 0x1c740b9837e9b57) (w 0x379649e89c5160a 0xa844d6870d02f9 0x5e46d583ee82fb 0x62c6534179914e))))))) (q (q (q (q (q (q (w 0xfbe6ca837f102e 0x66c0c88de911ad 0x205c46d818b033e 0x11745984d95832e) (w 0x37a608586989b57 0x37ae1b4836b0da5 0x49a6f6cb29118d 0xa45fd4def81d6)) (q (w 0x1b4c1088cf29be3 0x236c69885d7191e 0x105c5734c8f8cf6 0x37d635685529be7) (w 0x248a6f6cded0ff1 0x37de0fe88d70d2e 0x1a44653cca711c1 0x267c4d589231bf3))) (q (q (w 0x37de46d8df7035e 0x2552317c49d0c5d 0xa2446f87f908aa 0x16f412f86d30516) (w 0x23846cf86330cf6 0x7f446b86971b4a 0x25561a2889311c6 0x26ac6fc8da5194d)) (q (w 0x236c4aa81af133e 0x6bc4cf49559126 0x329e46d81fd1356 0x18224aac9551bed) (w 0x37de6f586730b32 0x142418c85990cc1 0x1a5446b88e111be 0x37e649186970d22)))) (q (q (q (w 0x37ae6fc8deb0cf1 0x271453381410fb5 0x187c44982a115fe 0x18c46fb8c8e8fb7) (w 0x235c47088df0c66 0x1f6c34b86910d2a 0x238c4aa8ca71bd6 0x2dda3edc8a702f2)) (q (w 0x146c28f85b102a2 0x186c242856111ba 0x19ec57f8a670c32 0x224c15086790c3e) (w 0x18c46474deb868a 0x235c47088df0c66 0x37ac34b86910d2a 0x229c0bc88e30cf2))) (q (q (w 0x329c4aa87db068a 0x1c345a747db82f2 0x224c1508147065a 0x11ec2ae49558696) (w 0x231c59487f90366 0x238446f85091506 0x1a5c348869511ae 0xcb438a89d112aa)) (q (w 0x1f6c41a834b028e 0x1f6e45388930542 0x229a074c4a301d1 0xdea251c8930542) (w 0x205c17c8d811562 0x158446e437b9126 0x2ac64d5851b07ee 0x12145588b3d15ed))))) (q (q (q (q (w 0x19e430f86190c36 0xd1453a870114ce 0x205c6c082f906f6 0x238c44988a70fb6) (w 0x5e66ca84a302f2 0xdee5d684ff0aad 0x11c2251c4550bf5 0x1f6e2ab85590a02)) (q (w 0x3502558c2a11389 0x67c4914b3d8d1a 0x238c6ca8876969f 0x5fc4ed4c8f914e) (w 0x24d438681ed04de 0x36541a6875b0e3a 0x21f444988a7191e 0x1652647c8e302f2))) (q (q (w 0x16562bf8583078e 0x1c2414f8d991389 0x10a4463429f8dbe 0x36660a48dd8994f) (w 0x4146f44dd98d42 0x28361148a0c9bd3 0x734351801504dd 0xcac17282270442)) (q (w 0x361417b82f50542 0xa7c38786f70e12 0x236445c8aff0dbe 0x235c34b81fd10ae) (w 0x21f4453889303da 0x18c4263429f82f2 0x1864317861c9b0b 0x337c56289708c5f)))) (q (q (q (w 0x187c6cf4ac583da 0x5435180cf0c36 0x734135826f044e 0xa8461182e505ee) (w 0x1b7c53386f70e12 0x236445c81ed15fe 0x1a5c0fe866310ae 0xd1c1a4834511ae)) (q (w 0x21f444988a7053e 0x2ada14fcc8f02f2 0x21c351449d893a 0x8841354ab7811a) (w 0x37ae2eb860a9b3f 0x7b434882a1186d 0x175c56288de986f 0x1562562c67b0b7a))) (q (q (w 0x5fc3654df788f6 0x2b1446e82290662 0x1c244d1870f0dbe 0xa844b887050e02) (w 0x1a440f68c37068a 0x1c060c585568d97 0x1b2a562cde90d41 0x21f444988a71392)) (q (w 0x1b2e4708c8f02f2 0x1b564d586d50311 0x2a2c33b855f1519 0x87c11488dd0bae) (w 0xcc63878a670662 0x15642ab8df31725 0x89c1108ac4951b 0x236445c89ed0daa)))))) (q (q (q (q (q (w 0x231c04989ab10ae 0x5f438e83ee8dab 0x155a0bec2a11bca 0x2b1628483ef835e) (w 0x36040cb89b11609 0xd2c41a8ac5102e 0x5f644982a102fa 0x27624d8c8db1bbd)) (q (w 0x276615089b103da 0x1fe441a81b112f9 0x2bdc0408141028e 0x205c6c0819715b6) (w 0x2b1644982a111b6 0x6bc0c28cd10ab9 0xddc19888350d9a 0x26c44ec83450696))) (q (q (w 0x1a5446f8ac50a12 0x224c150817d0d02 0x6bc4aa883482fb 0x236c36a899f1b2a) (w 0xcc64d888930542 0x9ac55b82210399 0x60c0c282db020a 0x1c4c38a89a313a2)) (q (w 0x1a041bc837513b6 0xbe440b89b10662 0x22e40be82f705ea 0x224c453885711b2) (w 0xa7c647817910fa 0x24545bf41798d96 0xa7e34b8b6e82fb 0xcc62dd80650a41)))) (q (q (q (w 0xdd64718de7114d 0x13aa1bbc5990da5 0x2eea1bcc6dd0ece 0x13ae305860d0bce) (w 0x13ac2aec4731979 0x179e114832a89d7 0x1b2e148828f0da5 0x1c744708ae9102d)) (q (w 0x7f446b8697127a 0x33c03e81128dab 0xc9c30e8b69030a 0x3662389c5ab0646) (w 0x1a840c38185003a 0x15fc13f858f00ee 0x78c10f82251296 0x285c2de8cf30b56))) (q (q (w 0x1b7c4ac81d70566 0x1f7c3e38aff0d52 0x2e146f047158ac2 0x1dc2188ca68ecf) (w 0x324450b843f19a6 0x16cc1f187671bd6 0x257c3a588db0bae 0x2b1c2de87128ecf)) (q (w 0xd2418381cd0d8a 0x248c1c187f90566 0x215c46c828d1bc2 0x256446f817905aa) (w 0x2bfc53386a90dbe 0x9ea362c8a70d2e 0x1b4c0fa80610492 0x23742b086c50e2a))))) (q (q (q (q (w 0x1b5438e81290ece 0x22e45388c83127a 0x229c42b88db11b2 0x5e446b869703fa) (w 0x1b161ba88e111be 0x1b1436ac64102f1 0x1c4e08a89848d8b 0x174a38ac697168d)) (q (w 0xe0c1e7844f060e 0x1e8c4b78349068e 0x1a5c49e89230e3a 0x25bc2288db2879f) (w 0xc0c3d187c31246 0x1c542c3893d060e 0x7f442b88d91172 0x1b1447088d70d2e))) (q (q (w 0x2a2a362c6d510fa 0x99c0ed8a711a22 0x1c5636283750bae 0x1a412182550c71) (w 0x1c545388a8b0b66 0xdd42eb86c504ce 0x198c2d083ce8e2b 0x238445388d910ae)) (q (w 0x235c1ba871511be 0x2e3c2ea43cf83fa 0xd241a383070e2b 0x24f438e89230706) (w 0x158466085af080e 0x198c42b88d90be6 0x2bfc354822911c2 0x235c34b88a703fa)))) (q (q (q (w 0x113c2288a3e8ecf 0x1f0c3b388df12de 0x236445c893d0e3a 0x235c34b81fd10ae) (w 0x1d9e46e88a711c2 0x10da4aac4070ba9 0xf3c3b349b187c6 0x2d9a1bac6c506ea)) (q (w 0x19041ba43cf88e6 0x1aa42d7437582f2 0xdd2362c56115fe 0x16521bac8d7033e) (w 0x238a3b3c6a70f1a 0x16ca4ecc8a710ee 0x1c444d54a3f9bba 0x36d41ba8b951bba))) (w 0x388c9d914e2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,24846642993039092099223435417743442141459050012686),(26,7302553858654636794423069062586440),(33,954875282531164297),(36,977373487780929670),(48,96768768655499),(53,7453178238195995861035),(61,11677712430),(63,9335174030109963845837),(85,139104932561077),(86,12987016787981905813536),(87,1053944579802652841),(107,534854176828936409132123234440),(116,10183021592041931055122),(119,64383048328715367900954771),(124,13761721467540317995042),(145,117659959230615),(146,13577366650333038239821),(188,117660227911766),(190,1026940026415120593),(212,53332622630937),(221,80273610948643),(226,91819019944070),(227,94018043199622),(228,98416089710726),(229,124804368777350),(230,14905419600110310195234),(231,92918531571846),(232,95117554827398),(233,99515601338502),(240,136355885244595),(249,10846928735012546469894),(251,792729753027199111),(254,1835103),(255,95668787273862),(256,100066833784966),(263,109962371203209),(279,163425616307353245215308726278),(280,10994736881380184383498),(289,837765199746654346),(290,1053944579064430763),(291,1053937981860438154),(292,1053944578930204810),(316,788223404620783751),(332,16616688732438838669006218255830958086),(335,6510051384),(339,11289668611578937106450),(343,100067639189650),(344,56221839838157080735432850),(350,14905496164052754554914),(393,2596457950850820294415753547317280),(408,129207784521867),(424,175930249535544),(442,123159665131606),(443,75264524651110567131840598),(444,2434136767347830231678982132613144),(445,1121528813669064864),(450,32644945066126123295170586),(456,14794739153262386675778),(469,103375480398456633684475911),(470,14020088512500718198876),(472,12027664488512367419398),(487,626472924403067048163498590353),(490,128107467563142),(492,132506990485680),(493,16980476085),(500,1486230763086635018),(501,1486246156249423882),(503,123709554925721),(509,1058463574068936843),(516,1288077325875019790),(524,1135039063398908045),(527,18582440459704435528984244091115613803768489633749681914372168),(562,1121528814205788361),(568,1026944424327389329),(571,96768768532615),(581,1522263958689046546),(590,2373289537630070031098943830769682),(593,13577380161132188934161),(601,1139544862251368657),(602,76473708756678421285077164),(611,1085492868750647503),(612,139104932954329),(629,75264524628591469214933137),(631,1121521666105204940),(648,1117015867454570648),(650,819754099772031030),(663,247617025508219547944967749660),(673,1058459725644046478),(674,76473192009122789901680778),(675,65288783422205408773849233),(680,8302012231950074986657),(686,1085492868750647441),(689,936862535436583047),(713,4192710258614144095408718211193115768867061794),(714,108816532174566936275124262),(718,131957033337000),(719,136355079848104),(721,299615645609497243777941839894),(740,9298244509318241714379),(744,103366643826845),(745,2515288693821595256373964144181282),(746,13429788193594314162220),(749,1085496717980573866),(752,76171477193676829538812052),(755,11585037196439035723823),(757,1135039063399416012),(758,1080994218401956012),(759,1414162722278686746),(760,968367938397724810),(775,111611974123661),(789,4237577170420660731499775367793933014593404962),(790,1441253594174554144),(791,112443752373287389384572978),(796,9335169526508390088877),(797,136355885252788),(798,138554908508340),(806,103916064104594),(812,4722789854223926640666),(821,842273197286178962),(823,12322934001327489499150),(824,1711436585126035516),(833,28455207006),(844,14351864145614343323654),(845,963884133267914886),(846,14499438098204019736582),(847,14647012050793696149510),(848,14315123789751604543522),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(852,3416427),(853,129206576603334),(854,1026944424327389391),(855,1734165097308468985870),(856,3547451),(857,233649375363086),(858,65289410570967669760229521),(859,623997044324487280414646984908),(861,1085485721589465289),(862,3547409),(866,576519582484348970),(869,8892294512816187121750),(873,963869287847886934),(874,136903560478806),(875,14499591230488700059682),(876,14647165183078376472610),(877,14794739135668052885538),(878,14499591248083033849922),(879,28992077918),(880,229255959691314),(882,3186987),(884,9335137998015148269772),(886,176474770718758),(887,134704537428114),(888,1085491219147604166),(889,20335034462),(890,14315123807345938333762),(891,3547439),(892,3186995),(893,14757656497436332810258),(895,684627416971264024),(896,15101263905),(897,2028448957264014187361744988487686),(900,3547447),(902,3383611),(903,3416379),(904,9298217476722273206304),(905,64684283546847403920375894),(906,2515296122368525333366585419956258),(907,118211325395022),(908,11695686131284848214050),(909,80273610948675),(913,8301953677456122576942),(915,3547457),(916,8634103166521948340424),(917,1085492869623087313),(918,7504778785666993704644188555509826),(919,3285353),(920,2777395),(921,14942313105852063088706),(922,15052993570294320398402),(923,80273610948709),(926,3187019),(929,3383631),(932,3481935),(933,3514703),(938,1121521665433665631),(940,1080944184179867760),(941,175930249535520),(942,7626800096939074717809861051875424),(943,3449175),(945,3514711),(947,59485386977856219074107836744107081762),(948,307039356319737415769300418588),(951,702641815480746012),(953,2150183023526277184971203076702218),(954,3514721),(955,72846451646456524242059469),(957,3383655),(959,184175177777222),(960,13355924648406880313355),(964,1116972981198831736),(967,113813212414094),(968,3984978645767281827854),(970,3481963),(973,1058448728514674830),(976,1053922586415644778),(978,4612194984015327526972),(980,4612194984014522048544),(981,1085481323139809415),(983,113257751429198),(984,118211392684171),(985,4280126564142317912106),(992,1288077325875019802),(994,3088753),(995,3449191),(998,202318260609104),(999,188573224288326),(1001,563016480183779388),(1002,4722929496601989464156),(1004,576527280340975696),(1005,1026944420837269649),(1006,15200693646216236204092),(1007,28186771550),(1008,122408203798455938494070850),(1009,1067478470241165512),(1010,114363101438023),(1014,623996742093032376757084840136),(1015,846779546028163211),(1030,1049464071731683532),(1031,1116992766971658265),(1044,623996742093032376757084848328),(1058,1058448728716075162),(1059,1117015867454570701),(1061,819735405792378934),(1063,837749804301860922),(1064,1914091971288039519),(1066,927821796849270862),(1068,1135006073687965820),(1070,226507985715232),(1072,4612231016111955312734),(1073,7822338331537795268742),(1075,1026919683100868776),(1077,11806492700365767835677),(1079,299613226909222224783682666530),(1081,13892796555),(1083,68725785452576),(1085,132506923409578),(1087,38690238422652149723578410),(1088,1116992771535577142),(1089,15089733922307694616582),(1090,1441220608355901472),(1093,11806492700365566509081),(1158,13429788191944845393964),(1159,12322934001327489499206),(1160,24025825347),(1161,24025825315),(1162,1026940026280878283),(1163,113813011112078),(1164,166029410254865),(1165,3383583),(1166,2629919),(1167,13872528070708245995576),(1168,1117015860474355808),(1169,70375052902432),(1170,157788509012000),(1171,9150666047626010296409),(1172,203421664428114),(1173,932357836364963985),(1174,38689094571369150021812241),(1175,3449209),(1176,544997683224838176),(1177,1026940026482163865),(1178,3383599),(1179,12987084341976047943712),(1180,193520556769360),(1181,1693419988130340952),(1182,27717009502),(1183,1117005962520502327),(1184,4722911482202540408888),(1185,4722803383716721328160),(1186,4722803383716452892704),(1187,4464634545523470827590),(1188,3481959),(1189,576519582484316198),(1190,544999334170312792),(1191,15772303567),(1192,8412692695292820635790),(1193,316946806159533123664890904618),(1194,13429788193594314154028),(1195,1026937277300465809),(1196,3547423),(1197,166029947166762),(1198,16980082797),(1199,28723642462),(1200,3468199575932750708750),(1201,1080949679992578107),(1202,114363101986887),(1203,846779545692643467),(1204,1360145915297783822),(1205,15033565217),(1206,111225898316026437010325561),(1207,124523824041332733221928992),(1208,1396182408629731366),(1209,1053937981860438171),(1210,134702658117778),(1211,96218677321870),(1212,38690238179429729010188314),(1213,1139543212648366288),(1214,125359426371738),(1215,1139543212648317130),(1216,4722789854222114537486),(1217,1139513522008596634),(1218,963850593868234838),(1219,55314591967526261657600136),(1220,2892097),(1221,123155503915032),(1222,28412708595820634780811278),(1223,3449143),(1224,16980082805),(1225,123157785616442),(1226,16913268865),(1227,86322065752122),(1228,1134987379708313724),(1229,1008886590141939808),(1230,2028448957264014187371642338213922),(1231,1026944423991443609),(1232,13893214362),(1233,3481903),(1234,3505133605823671697422),(1235,9150598488137598763160),(1236,138552827412575),(1237,14362984543),(1238,3383607),(1239,4464634531777025081376),(1240,936862535235256395),(1241,3505133605823067717654),(1242,199018786103370),(1243,16926990787607296267698190),(1244,2072805),(1245,2810143),(1246,3247018808625516978190),(1247,136904298930378),(1248,103912439529504),(1249,1292563883072307222),(1250,4722789854223926706202),(1251,576512432504356878),(1252,1117010367546572857),(1253,1396148323769171990),(1254,316941969755201819257287737366),(1255,3416445),(1256,3514655),(1257,1117015865104793657),(1258,1058448728581857446),(1259,72846451542859436610936974),(1261,1414163272303042586),(1262,139099966382222),(1263,136353804197974),(1264,2744607),(1265,2951834874649145196561),(1266,136355549806721),(1267,16644833409),(1268,1053958323832209555),(1269,2213861520663399104534),(1270,4722789853673566847002),(1271,4868288370025977775842528279576590),(1272,117659421892654),(1273,7674777888649368436870),(1274,15369683039),(1275,102816485294234),(1276,1261643),(1277,113261375381550),(1278,14094557323),(1279,138548934582331),(1280,129206509420686),(1281,1666395639304904723),(1282,1135035759427665981),(1283,1612355194635993126),(1284,136353267253343),(1285,136353804124255),(1286,38689574254271261716135983),(1287,128657893646432),(1288,103915594293390),(1289,1630433364417462346),(1290,132505110683753),(1291,9150670557827808231592),(1292,136355885293748),(1293,576512431497592846),(1294,132505715417264),(1295,3481969),(1296,117661972979891),(1297,576512433309614109),(1298,15772278938),(1299,3383659),(1300,4612231016111888072778),(1301,15200693644017212915800),(1302,3449203),(1303,3039547),(1304,1612342547366469679),(1305,1634877041063854184),(1306,123708950970513),(1307,1117021357562339383),(1308,3383667),(1309,76171219020309195453202601),(1310,1711436585998450748),(1311,1062978719844057183),(1312,4722636724688629530638),(1313,13688060625574446301264),(1314,4280086008654115258390),(1315,828762947891413043),(1316,968387732895285383),(1317,65289669010057027776749704),(1318,15200693644016407478328),(1319,1135037413930401964),(1320,102816753819802),(1321,1855553419247812640),(1322,247616118555595916341525626898),(1323,8633918497494601515146),(1324,15101141152),(1325,2028404384168011861222355525255174),(1326,2170465435547780508135207559380998),(1327,1135039063265034447),(1328,8892375592454631850127),(1329,14094393491),(1330,14429937811),(1331,3416435),(1332,936862532081139847),(1333,1666400589724663858),(1334,1053944579265749130),(1335,1135020363916157006),(1336,227),(1337,8633913992245169733770),(1338,1396148323836420118),(1339,1441255793197776928),(1340,136349642858551),(1341,9150422825756194070571),(1342,1630361895557636173),(1343,129207784136843),(1344,118211393175694),(1345,132506252411087),(1346,14430150858),(1347,129207784038539),(1348,1441222257623359520),(1349,1139543212648317098),(1350,9335169519364047372441),(1351,4722911480554212229152),(1352,129206710821018),(1353,13652221056708732870754),(1354,932356185352691847),(1355,1058448728581857422),(1356,16979501117),(1357,139104597450987),(1358,238050643214368),(1359,139104932765884),(1360,16710811702),(1361,14020088508102268911676),(1362,1666385743700254775),(1363,139100771664029),(1364,118211057508499),(1365,68725785231389),(1366,8412728726839155613899),(1367,1657393389933256784),(1368,4722789854223926747162),(1369,2535581007851665260734022372622370),(1370,871548477747684348347026112544),(1371,14942159963120948363279),(1372,1080963428250878096),(1373,9150670557827808493768),(1374,1026944424662982860),(1375,1121521666642092236),(1376,1139544862251368652),(1377,113643749955257344492765209),(1379,16980475965),(1380,139104060383445),(1381,119311374639250),(1382,15772262554),(1383,819734300642893839),(1384,1288077324331466777),(1385,563016480183746616),(1386,4722803383716721393696),(1387,16980541613),(1388,128656954998988),(1390,1441220603993653277),(1391,8855450584058294812829),(1392,916185040805901156987932467227),(1393,13873055053439984148568),(1394,13356005721448725102666),(1395,1026944424662892697),(1396,175929980878873),(1397,134702725243050),(1398,10551960980964577091606),(1399,114363102093451),(1400,139103993348301),(1401,9298244509316631068777),(1402,102815746965565),(1404,13577312604388730871887),(1405,871548477747684348346489184288),(1406,97318457368710),(1407,27918336094),(1408,38690238350587407785787421),(1409,316949224343254284145827446864),(1410,4722789852024635015190),(1411,114363102478471),(1412,1085491219147604103),(1413,15101198369),(1414,1950088878576943126),(1415,963884683359764680),(1416,136904298914000),(1417,1085463728873414798),(1418,130307229155533),(1419,1000363755031165807260345106502),(1420,1612355194636222534),(1421,1058449279075868826),(1422,15772303565),(1423,977399330197004442),(1424,891425031574052343069222174790),(1425,1396163716999209010),(1426,932356186829086859),(1427,12322934001328026411082),(1428,1288072926284955665),(1429,1288077323928805393),(1430,9335174029561348923596),(1431,936862535503691847),(1432,117661704511693),(1433,76473708761178723719946440),(1434,3210089293880102174734),(1435,9298244509318241714380),(1436,886441239347352598669689995362),(1437,819751350858530950),(1438,1693419988130340920),(1439,1657439570428305516),(1440,15089999657227509891106),(1441,1053955576193826954),(1442,16617114724944771795730637837180223498),(1443,70375052869664),(1444,123709018054801),(1445,123708816728209),(1446,1053937981860438159),(1447,70375254507580),(1448,139104596959411),(1449,1654811),(1450,1288108114817843226),(1451,4722929494952654913616),(1452,1486230763086635051),(1453,1261651),(1454,679963),(1455,12617996333166656446486),(1456,1654931),(1457,139104865886413),(1458,14094573773),(1459,9335174027361922941128),(1460,576512431497625622),(1461,75264524660127665212891353),(1462,1720395),(1464,7896143326083259367563),(1465,139102516641946),(1466,9298240006267967496396),(1467,792729753094414482),(1468,1053959974777635020),(1469,9335169523212539822280),(1470,680011),(1471,14363033802),(1472,4722875446807511892000),(1473,1058449279075721355),(1474,139104396075189),(1475,139104865845460),(1476,199018853261386),(1477,1612355193629237289),(1478,11806492736649853075488),(1480,139104865648749),(1481,139104865845465),(1482,15772336333),(1483,1139543212782403790),(1484,1067481768373346442),(1485,12322848430735546228806),(1486,1378133375638200343),(1487,67963555842068352477073370509482319890),(1488,1139547061341741268),(1489,13577380161131182161997),(1490,13652112894997371207764),(1491,132506923581645),(1492,6937411060434858232601497146245154),(1493,11807055688256434143264),(1494,1085492869623087264),(1495,5111781311226121230398987148296395),(1496,1441220608355950633),(1497,792358094423645471338249256992),(1498,1085463728604979342),(1499,139104597450957),(1500,188022327394323),(1502,1121521666105114777),(1503,14094147731),(1504,139103993028781),(1505,139104932552885),(1506,846779546498138282),(1507,14363033675),(1508,76473450479742294387597524),(1509,2028384577127457100133599765872650),(1510,16711844042),(1511,139104597016685),(1512,576524530555273298),(1513,10551960978765352484889),(1514,15906521293),(1515,53199119357155448965939336),(1516,138555109974133),(1517,9298240006267967553743),(1518,119311374639306),(1519,76473708761182573084483798),(1520,977398780843909322),(1521,129207180632271),(1522,14564368538),(1523,1540279456911474743),(1524,8670987639222433071242),(1525,68917073685200126589739153),(1526,112443752373287389384835154),(1527,134705946730703),(1528,76473745650166571388731592),(1529,14362992845),(1530,9335169523761154588851),(1531,65289890366482862352572564),(1532,9334894762398818926739),(1533,128105319817350),(1534,103366643761299),(1535,1085497266528559277),(1536,247614002861602096447494873094),(1537,61661120465599488792330378),(1538,136355885244596),(1539,7933036814230610911367),(1540,968388282986668167),(1541,231454177771558),(1542,1012667294590698783961849856034),(1543,134702389682322),(1544,1117025214578155693),(1545,896344759033901351275193958474),(1546,8265082710607321956496),(1547,6899847980176555196550),(1548,114852675792886373519163437),(1549,16616688737389691836617105506075492358),(1550,842273197621723275),(1551,788210208669253766),(1552,4722614201742019207190),(1553,1396148323836420134),(1554,129207784562858),(1555,113648177637705798149472344),(1556,247607957051772773401360482314),(1557,203417436643410),(1558,909790900363083818),(1559,11031603344631304355874),(1560,196828218540070),(1561,576512432504389670),(1562,29922832695026112912244742),(1564,76171182131347188388020378),(1565,65288783458239153595138196),(1566,13872528072909483999288),(1567,963853891261874233),(1568,9298244509316563935374),(1569,166037463359530),(1570,139101979771053),(1571,199018853261354),(1572,57128607994349596349423751),(1573,119311374540934),(1574,203417436643378),(1575,1121528814205796553),(1576,129207784546474),(1577,113259361722383),(1578,12322848427437078470670),(1579,4722789864668481716246),(1580,1008906378531954727),(1581,1135030261869445181),(1582,927843788289327131),(1583,1080966175620202523),(1584,871548477895258300936769241117),(1585,138554572284028),(1586,563001634427650090),(1587,827016489392373914592583696398),(1588,1080994218401956011),(1589,837768498281513018),(1590,8412526042313250930856),(1591,6936818044912748675218),(1592,56826413423925238221193362),(1593,842269349062525062),(1594,846779546095444138),(1595,9298244509318241452204),(1596,111062688153747),(1597,102816753819818),(1598,101716571013289),(1599,9334894774494990540970),(1600,6862977020473640075402),(1601,1139547061341249709),(1602,1139539913509134509),(1603,1139539913509036205),(1604,842269349196808334),(1605,1080977166776803345),(1606,9150287705671201398812),(1609,139104596992181),(1610,4746529559774594979481672800354320),(1611,12013748371),(1612,1134986279055695888),(1613,927841584635502646),(1614,6715263404610951700495),(1615,1139513522210095274),(1616,6899847980176219652230),(1617,833262699832221838),(1618,1058470170803527855),(1620,1085496717980590253),(1621,1657393389933265000),(1622,13557276811),(1623,15771869323),(1624,914332989407846546),(1625,1139547610761617589),(1626,1085492869623120084),(1627,1139544862318485692),(1628,1139544862318469329),(1629,139104932954293),(1631,14094393501),(1632,13355929156955920621615),(1633,129206576603278),(1634,83568655515672),(1635,1117015863091470423),(1636,1117015867252736089),(1637,1080981022584717456),(1638,824239005419749462),(1639,8634085116382599127127),(1640,1085491219280551951),(1641,128104850071694),(1642,9298280541963685331113),(1643,13577943152318638596176),(1644,8412728725739174199456),(1645,927841582420713487),(1646,9335156008563756302517),(1647,202318260609132),(1648,1582191371073917348503010435743750),(1649,102265051635847),(1650,18112759891526742782501747786997104674),(1651,1080963974248079414),(1652,196819762872358),(1653,153825742750172195952898288667683769876514),(1654,128106460790951),(1655,9298086833846011830353),(1656,7600761199081552486428),(1657,8744810635517526139046),(1658,130305752514731),(1659,13557252179),(1660,623996742093045890852354097320),(1661,7261699395935256994046592273661991),(1662,16175112368),(1663,1135020364117237831),(1664,99517480624262),(1665,614091105974070521880817033383),(1666,7896138802688328556678),(1667,14094123083),(1668,138554169589859),(1669,1135043453861634153),(1670,8855450584058294812816),(1671,936862535235526801),(1673,8707921672960638042284),(1674,2028374673607142817089751238328326),(1675,8265069165717538734161),(1676,936862533691826311),(1677,9298240006267967209642),(1678,1117021358032502889),(1679,564555066033151200969620537478),(1680,1116991675178483832),(1681,1135024761962668118),(1682,1067447680156934282),(1683,62871780364736984255660168),(1684,6789226075725204103318),(1685,233653469536330),(1686,846779546229465235),(1687,55617340012340322191499411),(1688,139104395690157),(1689,9298276004824792498293),(1690,124806650757288),(1691,8412557571359201657000),(1692,1135039055613829232),(1693,2028392006581302911773276692037642),(1694,247610677466957843638193053736),(1695,1612355194636296262),(1696,13872528070710125273144),(1697,111063292403859),(1698,1058449279075877039),(1699,15089733908563463725062),(1700,13557522589),(1701,68915671624569631903293594),(1702,788223404419457159),(1703,842270998262898835),(1704,846779546699481258),(1705,76473708756678421285118124),(1706,824254950485901447),(1707,846779546565165203),(1708,76473708756678421285077169),(1709,9298240006267967250602),(1710,5132063720527541265758797658742956),(1711,842269899086971035),(1712,1139513522210095258),(1713,113259898986520),(1714,810742502202212376),(1715,1053941280395296874),(1716,8412526040113959207050),(1717,927840490828922958),(1718,927841584031326247),(1719,75264635327079107953885337),(1720,481917599480209455),(1721,117657945169943),(1722,8633913996085943459883),(1723,4464548966684787605536),(1724,1008905284121591904),(1725,4464548966684519170080),(1726,70729023428980979902242951),(1727,963872585039691799),(1728,117659959230487),(1729,564555065922452710034360025104),(1730,76473745672688417816322255),(1731,460559639108392481653965316128),(1732,1116992771199459367),(1733,1085495067438088337),(1734,12322848427437011320879),(1735,1396163716999208998),(1736,411077715929231053555740716837871848407046),(1737,1288077325874995226),(1738,14362001441),(1739,11437247068317056942099),(1740,14351864159359312551942),(1741,134705208270977),(1742,1008919572671488015),(1743,1360119526213394470),(1744,11142887362892891807758),(1745,16644964481),(1746,576527279065587744),(1747,9187406391946964574286),(1748,9150688561780017922200),(1749,123709421117645),(1750,122408351372412926619615298),(1751,1693422187489140824),(1752,563016481458864216),(1755,8744598960837414461610),(1756,91284894117785883076034598),(1757,123315045737123898500644930),(1758,129207784259723),(1759,7627097173532180577970737516093496),(1760,129206576603151),(1761,203423812059234),(1762,1058460275534323857),(1763,20771641885508747572701023550583504930),(1764,963866537256673375),(1765,1914089222441812010),(1766,932341891634380939),(1767,15772278931),(1768,166037732778031),(1769,932345739992227975),(1770,129206576603271),(1771,114363102011531),(1772,2028404386283927211470834052063238),(1773,1085496717913743495),(1774,129206979223647),(1776,8892294512816187367510),(1777,8412728695499181465745),(1780,14351864157160289263626),(1781,1139543212648169648),(1782,86446092236730227526729754),(1783,64684246671374755394920582),(1784,128105319817359),(1786,1026944424595849423),(1787,132506251952273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500204,get4 s2500204 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500204 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29542be83c50ca1 0xa7453e85c710de 0x28f4336849b01aa 0x273c4978c2b189a) (w 0x1c843bd8a271472 0x1d6c2b0871d0e3e 0x22e438888dd1a46 0xd34345885711b2)) (q (w 0x1c4647088a711c6 0x1c4238fcae70aa5 0x1202388c1790c82 0x29646f185d70bba) (w 0x6bc33d899f0ab2 0xd2c1848835102e 0x236c1c08383068a 0x378c6f647218d22))) (q (q (w 0x20d440b81af133e 0x236c1c18a230612 0x1c74390477b8d22 0x23843488375127a) (w 0x1dea390c8a70e22 0x1aa45338a930282 0x1c744af8aff13a2 0x1c8446e893d0ac2)) (q (w 0x1a443888375114e 0xd2c41a472191c2 0x1b5636a87208ef7 0x2b62390ca71147d) (w 0x2e1c54189d9894e 0x1c845c9867516c6 0x10c4665472186ea 0x5941b689dd1b92)))) (q (q (q (w 0xb44253851f0a36 0x19d45c385530aae 0xdd43908b930cf6 0x2e1a168c6d50e22) (w 0x1c864d5867517de 0x8a44b4817f065d 0x19ec1a2872111ba 0xe0438e89350e1a)) (q (w 0xb4443e867b068a 0x1b543408711114e 0x1e5c3938ae882ff 0xf8c40b82d18b52) (w 0x11a45418be115ce 0x23742b089ab11b6 0x16f447085d70bc6 0x1c4436a837502fe))) (q (q (w 0x267c0d7877a8e1b 0xc2439388170702 0x236c66f8a8f0f5a 0x238436a8681114e) (w 0x237c1ba817f0b7a 0x190436a89ab0e1a 0x2afc2ab417f82f2 0x1b560d987da86eb)) (q (w 0x5fa386ca990ca5 0xbec416417f9b2a 0x1c861198c768e23 0x352a3bdc23b12cd) (w 0x112c46947db82ae 0x259e2a5854d09b2 0xcfc1a1825506e1 0x1a7c363814c947f))))) (q (q (q (q (w 0xa02363c0d1029b 0xe2c2604a558146 0xbdc1c14a8f870e 0x43c4e187c0958b) (w 0xd7638c835c9387 0x28c238cc0a112ed 0xbd43504adb8752 0x224047814c95ef)) (q (w 0x2e3e11e8d4c96df 0xe8c26b84451399 0x273605182828747 0x20125ddc0810fd1) (w 0x259e4b3854b09b2 0x30de4208cf11569 0x14b44858cef1569 0x200a4b3c967186e))) (q (q (w 0x2ad664587f70892 0x152c22a84d9120d 0xa443064c378a9a 0x9fa645c46d0b32) (w 0xe7a647c233050a 0x203c4084c9180e2 0x24c0c3480f94f2 0xa240fa8280994f)) (q (w 0x34460058d68997b 0x200a6a5c49b0ed1 0x7b44e34d698102 0xa3c1488866938f) (w 0x36d622489449b67 0x18326efc3651a61 0x16c45cc4de58b36 0x76c1574b9980d2)))) (q (q (q (w 0x20fc1ad89089bcf 0x37ce34c87989bdb 0x37e629585270e69 0x34c26fdc69711ad) (w 0x15a43284d3186d6 0x1c40604dfd8ada 0x5b26ffcbbd08c2 0x34dc6b04e0180de)) (q (w 0x2d046dd4e038016 0x1c0068d829c0b 0x381e03881689b07 0x5a2704c36b1c01) (w 0x3c409a4e0b81e6 0x3c41b4816a9c1b 0x29ee53d89029c1f 0x44a2a3c3110a8d))) (q (q (w 0x1bcc13846c18d82 0x36963488da48de7 0x3846148859b1b15 0x384e0a9814f1335) (w 0x248a70ac06d0181 0x11245ab4e178d2a 0x386e0d28aaa9c33 0x38760d281ab0fd1)) (q (w 0x234270fc3a90b05 0x1b4a710c8cf0b7e 0x1c444204e2386be 0x24fe49f88908e23) (w 0x389628a82fb1a41 0x389e1b5836918d5 0x38a628180f30271 0x2512715c1a51445)))))) (q (q (q (q (q (w 0x1d62716c4d7088a 0x38be0058007001a 0x2672715c6971c55 0x267643488f51182) (w 0x9861b7826102d1 0x7bc1b7c4870e05 0x12ec1f383e5088a 0x363462a8bb91296)) (q (w 0x1a0c3a483a909b2 0x2a1a1f2c7df0ebe 0x94c6884e3194e2 0x38d60f68ce89c67) (w 0x38de4588d411165 0x38e645882291201 0x1fe20c9c19315d9 0x63c41b4aed810a))) (q (q (w 0x1fcc0a387e89c77 0x38fe1fe81ce9c7b 0x234a717c8f71c5d 0x1f9a720c81509d2) (w 0x3904225880509d2 0x360a721c54b0a9a 0x2043f94d838ffe 0x2094274890a9c8b)) (q (w 0x392629688409c8f 0x392e419852d11a9 0x3936484852d107d 0x393e41284db11c5) (w 0x2352724ce491215 0x1d7c5af4e519c42 0x2fa25afc7df16d2 0x175c6894be987ee)))) (q (q (q (w 0xfee54383fa9a27 0x32fc19f8b731441 0xe6428b4a2182ae 0x2a1e56989088a2f) (w 0x152c2a784491c95 0x22d411489048a9f 0x394e1a2816a9c97 0x3956321864111c1)) (q (w 0x24ea72bca87120d 0xaa47178d211a66 0x200c64c893a9cb3 0x24f45264c99900a) (w 0x276272dc587149b 0x19e433d863b0bd2 0x240469c8c4c8bd3 0x397622a8aae93b3))) (q (q (w 0x20f472fc5611525 0x2b52730c141028e 0x24f43b8854f1c9a 0x39362df87d48a9f) (w 0x16ea731c52d0759 0x128c4834e65838e 0x14b46784e67900a 0x2b544a28cef99de)) (q (w 0x333e66788dc99e3 0x136e40484db1069 0x1062692c2651a49 0x6f415e426584ca) (w 0x10661b38e26857b 0x64a62ac53918a9 0xe6c3bb41938a6e 0x1dde0148c488a6f))))) (q (q (q (q (w 0x363206ec0dd1a59 0x1a541c145398a72 0x14d629a8afa9893 0x18e250bccfd142d) (w 0x1294686463983b6 0x2f2e0df8bca95f7 0x34ba67ec1bf1a75 0x6b45f54d0d81c2)) (q (w 0x34b60d68de297d7 0xa6238ac56b0e29 0x77427542998382 0x315e29e8c5689d7) (w 0x288261bc533186d 0x14cc4b34a2186ce 0x4e0df80128a67 0x14d2315c6950c55))) (q (q (w 0x1a1c5ab45358d1e 0xa3e14784ea92cf 0x24ea275c44b18a9 0x241a5abc8d114de) (w 0x115464c49d993b2 0x12541cc8b429933 0x34e45614d2f8a3e 0x2b0e410890711be)) (q (w 0x337269dc2591a21 0x36360ef867916c6 0x91a6f1c1e305e1 0x16fc474425384a6) (w 0x201427087e69c4f 0x154c5f78cca9cd3 0x18ee33c8a190c76 0xcf2735c74918a9)))) (q (q (q (w 0x12042ac42e785ce 0x340417849a7934e 0x2b4c6854d018586 0x6344214e6d949a) (w 0x39be2428cbe831b 0x2eb20bec17d0ab1 0x22e2738c5570a02 0x98c68d4a8f951e)) (q (w 0x337c3e2893a9ce7 0x39d615681c88f8b 0x22a2736ce6d150d 0x1bea73bc8a709b2) (w 0x33e450b46fb8002 0x33fc04189bc942f 0x238c403882511aa 0x387471d87fa99f3))) (q (q (w 0x22a4580882e9c3b 0x13644714e3b916a 0x1cec1d84e7991de 0x1b6439f83e89cf7) (w 0x39f602d8bca8db3 0x30ca646cc8d106d 0x2acc6554e7f8af2 0x3a0e0a3832c9d03)) (q (w 0x35e25e7cbcf19bd 0x3a163698d2109b2 0x241c46f84d911d5 0x19ec2de87c49d0f) (w 0x39dc45947c58c3e 0xe840f1894a9d13 0x3a360f18a729d17 0x399a747c2331a21))))))) (q (q (q (q (q (q (w 0x241c48589030b7e 0x24bc64c89449ccf 0x36c44584c998fbe 0x161c61e4e91916a) (w 0x24f472389270f86 0x71c68d49279cda 0x3a4e1848930987b 0x385a37fc3090dfd)) (q (w 0x2bbc2a74e95868a 0x36bc412454f82a6 0x2ff26d7c7c31042 0xc246d74e9784c6) (w 0x14fc6648927127a 0x36be21f8b2e924f 0x2662493c643124d 0x1a421c4db19b62))) (q (q (w 0x2d5c2a783410132 0x36d43e1843f068a 0x24f46bd8e171932 0xbc46e88d568a9f) (w 0x385c37b82f3068a 0xab403d86df1cda 0x249c2a78db1022a 0x2d04491454f833e)) (q (w 0x67c56a8d579b76 0xc1c3e186510b1a 0x242469c8a87127a 0x153c43488c111ea) (w 0x248c1a2833a8a9f 0x2bbc38c8c8f1cb2 0x1f0c21f809716ae 0x24f46bd8c991b6a)))) (q (q (q (w 0x29fc61c433b8476 0x10ec1d08a06950f 0x2d5c178809f03c6 0x1f0c3e382f3087e) (w 0x39b46bd8c991b6a 0x454156893d0fbe 0x249c2a7833b1b62 0x39bc5e8433b833e)) (q (w 0x24045808561107e 0x2a1e11d8a86924f 0x16d468d8e970eb1 0x249a543ca87047a) (w 0x242469c8a87033e 0xcee538854f0676 0x194a2a7c6431d0d 0x22142c388611b8e))) (q (q (w 0x39e442b88b91a46 0x24f438e87c30c86 0x139c27184d90a7e 0x249c3218d94924f) (w 0x14fc19d854f09b2 0x249e321817e8677 0xd244914a8789b2 0x25342508733039a)) (q (w 0x37f42c389111226 0xc1c181844f08a2 0x35ec56a87c30f8e 0x67c49e87df1cda) (w 0x2d3a5abc33b1d22 0x3a445ab8909069a 0xcee19d8a870676 0x2d3e1a083651c05))))) (q (q (q (q (w 0x2d3e5a782371c05 0x1e8c30f8345179d 0x24f44a6892316af 0x26841cf4bcf8676) (w 0x13a466243b38766 0x67c16a8bcf09b2 0x90411b8d5c9873 0x3a5419d8341067e)) (q (w 0x4540e38c169933 0xcfc15681c6982f 0x4743894d5d8682 0xbc449a8c428e27) (w 0x34441c083110e3a 0x236c1a28365043e 0x190c6ae83431ac2 0x32643898ccd055a))) (q (q (w 0x136461c807b0676 0x5646664c39979e 0x2f3c26c8c3902b6 0x24c1f24bcf833e) (w 0xff41fc890111a2 0x230443488df0a42 0x2f3c03d864311ea 0x14842d8867487cb)) (q (w 0x26be18489af0c3e 0xbc40f186ed0701 0x26bc4108311022a 0xd141b2821f1a22) (w 0x15141a18d611d0e 0x1d6415686431aba 0xcec03d853f07ca 0x1d621f2cbcf11ee)))) (q (q (q (w 0x26be0ad86ed82b2 0xf960cf8bcf07ca 0xc1c181856b19c9 0x337c22789111226) (w 0x1e8c4b787c71892 0x24f43ef8e170e3a 0x188c4a64bcf8b0e 0x1f642288bcf09c6)) (q (w 0x5ac1b4800c979f 0x30e6075803f1c12 0x5fa5e7c19f179d 0x15ec2164c43897a) (w 0x23442d7809304e2 0xff41fc89011c72 0x38ac41f4c9987c6 0x1aa464c852099cb))) (q (q (w 0x1b7c57f874b0dee 0x2f3c1f2807b12be 0x22c40aa8ce49933 0xf945e78c991b63) (w 0x240471c86c49933 0x14e41d088d10d56 0x1214249817f0976 0x10fc290851f07c6)) (q (w 0x257c3b1874b1af6 0x44a29cc759150e 0x15f418486110976 0x16341e18a4d0ca2) (w 0x43a786c308b2 0x24c04680870d32 0x102c5b481850102 0x1f0c4e887630f8e)))))) (q (q (q (q (q (w 0x257c3ef8d7b15aa 0x3244608869127a 0x1d6429c8a870282 0xf9403d82d51932) (w 0xd02089c19f179e 0x337a1f2c23b1382 0x1cd4353892304a2 0x253418383030942)) (q (w 0x161c48889131cb6 0x37f43ef87c70f46 0x113c228893d0f86 0x2a1c22ccd7b15aa) (w 0x36f2361c3e50a73 0x1b0c089423f847e 0x1b0c0ad85388d87 0x341798d288d87))) (q (q (w 0x35841a2836506fe 0x236c1568d5d0e26 0x13a43218985102e 0x24f438e845909b2) (w 0x1b0c089833b0a72 0x8f4156834289d3 0x2f3e06f8a628e9f 0x56422c84d91999)) (q (w 0x67c29c84e90d86 0x4e4024813488b3 0x38b422980948093 0x1a9434f87350d72) (w 0x1a6204ac015020e 0x271437a8015019a 0xd2c0c98527030a 0x2304434883f18be)))) (q (q (q (w 0x22c44af89d111ea 0x6b402080c08327 0xe7c4a083091042 0x57c3b484970942) (w 0x234455a85350326 0x18c1fc805d07e6 0x35ec21f840b0a42 0x23dc47a88c115aa)) (q (w 0x153c49e8771009e 0x64e331853f07ca 0x7d44108c1705e1 0xa7c71782f30612) (w 0xab41a2836106ca 0x1d64089833b1aba 0x2b840c244e988b2 0x10ec48080770ac2))) (q (q (w 0xe841d488d107ee 0x121424988df0976 0x10fc5b0851f07c6 0x257c3b189d11af6) (w 0x2a1c57f8a670d52 0x64c27488b10eb2 0x44e22c81130676 0x44c22c8db102b6)) (q (w 0xcee1a2862c8327 0x564458815119c9 0x44c22c81930eb2 0xf8c0354113833e) (w 0x234c57285ab0132 0x1b42df8e190ac2 0x21045c18e671206 0x386c3d186a9068a))))) (q (q (q (q (w 0x242c49e8aff1c2e 0x170c07c406b920e 0x240c2b085ab0c5e 0xaec14b821f0482) (w 0xd14624833f0682 0x385c38e86a914ce 0x23e4436893d15fe 0x1ac3318b4f0406)) (q (w 0x3572035c90711f6 0x241c0358e17068a 0x16bc2bd8c3280d7 0x234c4818a7b121e) (w 0x14841f183f907fa 0x257c57f874b0d52 0x44c03589071112 0x240c53d86c481f3))) (q (q (w 0x238459388d307ee 0x2d8428f83e30926 0x3e43c4895f0e96 0x1ae089890700d6) (w 0x27046ae40f987ca 0x2c9c72a40f981f2 0x1da20c9c52107c6 0x38b41d48b9b10ee)) (q (w 0x2b424f895f0e96 0x9066da893d0ee2 0x17f420785890ed1 0x234a1f2c8770bf6) (w 0x257c3a588730326 0x1a9a0c9c113120e 0x3a2c53944598692 0x27c661843b1206)))) (q (q (q (w 0x30dc21f84e9900a 0x14e649e87711286 0x13a621f845509d1 0x25142698e2b07c9) (w 0x23e4461853909d2 0x1e8c470819300d6 0x241c07c88b3127a 0x38ac120406b8226)) (q (w 0x230c470806b11a6 0x3e4459890711f2 0x56c035c6430226 0x64e715884081f3) (w 0x44c07c88b302aa 0x5643c440f980d6 0x1ac08980f90483 0x5440c988b287cb))) (q (q (w 0x44c07c878907ca 0x1872035c19f00d6 0x2c4a07cc1c10386 0x29446804113812e) (w 0x1d3c11e8ca08327 0x13a6183838287cb 0x6fc0e089ed1099 0x153e599839e8a73)) (q (w 0x10fc54d8ae312f5 0x15ee3ef8d7b125e 0x344c54582550c71 0xe6422f854e8c5b) (w 0xa2c0fa827a8d73 0x194473f8cc08d87 0x19e433d861f0b7a 0x24f43e184d9068a)))))))) (q (q (q (q (q (q (q (w 0x1d3e1148aff0d52 0x222649e871d1765 0x3572571c0690a41 0x33fc25d47ef8fde) (w 0x357457183409667 0xe543f64ae39382 0xe346ab4b4f873a 0xf2c2428bd10386)) (q (w 0xc1c3288dfd0a3e 0x2b544a28ad30f86 0x1c525c1c621127a 0xc8c112837f060e) (w 0x18742d785a90c4a 0x148424283e317a2 0x28b4354840b0a3e 0x2b544a285610e3a))) (q (q (w 0x241449e87df15fe 0x17cc5c18871116a 0x124c599817e8c4b 0x12141fe83f71332) (w 0x257c3b1851f0a42 0x1ac57186251706 0x207a312cae3150e 0x4746214b339cbe)) (q (w 0x57c1b64b8381f6 0x125c2f28d010ed2 0x1bbc24a86750cf2 0x2bf46f24bb38cc6) (w 0x1244178854f03fe 0xe1c1e18bb301ca 0x10fc321817f0976 0x7fe24289b90816)))) (q (q (q (w 0x7fa163c2c716a1 0xbcc1848b331706 0x37f428f8889090a 0x24f43e18ad5128a) (w 0x1f7c516895f0ec6 0x29c43168aff0d52 0x2a1c571806b0c4a 0xda40b741ff95c6)) (q (w 0x183c6b38e611667 0x27c36180d9030a 0x10ec12487a100ee 0x397c45788cf07f2) (w 0xe84290851f0752 0x10fc28f84850976 0x27443b18a2d0d52 0x1f7c57f857b128a))) (q (q (w 0x5fc26c8c8312be 0x1ac0ff86250c86 0x10c1f041ff95c6 0x131c21a40438b36) (w 0xd6c29687d28af7 0x5640ad876f1332 0x2c0441e459b82ae 0x27fc32c82291c96)) (q (w 0x2bba312c53f1c76 0x44c4a28cf1087e 0x1940aa862500f6 0x21dc4cc41138282) (w 0x27fc4914625909e 0x18940a8853f1c76 0x44e2cd81130c4b 0x44a571c2f3053d))))) (q (q (q (q (w 0x7fc035859b150e 0x14b426c83128227 0x190c4cc898506b6 0x29fc0ab81590ede) (w 0xc4e0898a7103fe 0x2a1c5388a7f0c49 0x44e0ff81130626 0x7240e282f305e1)) (q (w 0x13645b480fb1112 0x5040ac815b199a 0x1962189c11303fe 0x1e8442782290e9e) (w 0x18964e086788b37 0x166c033851b0dde 0x307a2cdc14102fe 0x1d3e0a08aef16aa))) (q (q (w 0x2de456c84a70c49 0x2d8c2cd807b0e9e 0x257c4a289d1087e 0xc4c089806b03fe) (w 0x84457e860c8b37 0x36c0708d0d05e2 0x1d3e44482f30c4b 0x2d7c0c280530129)) (q (w 0x22bc41786c50a4e 0x257c4e885391146 0x25656a89450816 0xf04511838b1a95) (w 0x10ec1d083bf0976 0x1d3c133809516aa 0x2d8c56c8dfd07c6 0x1d8c21f840b16c2)))) (q (q (q (w 0x257c4a287c313a2 0x38c0a88ad5127a 0x198c0ff81410b36 0xc4c0bf811300d6) (w 0x19c02f869a812b 0x2a1c321809481c7 0x5441b640958626 0x30440e38b850cf6)) (q (w 0x175c545862d14fe 0x29c40898313012a 0x2560cf81ff00d6 0x2c4a089c3ed0a39) (w 0x11b421d41ff813e 0x14e61798de28627 0x375a1b7c48906dd 0x14ec46e459b88da))) (q (q (w 0x1e861f68abe8e9f 0xbc24e0cafb0929 0x1f1433c4a238592 0x2a1e565851e8f8b) (w 0x19e2565c53b02fd 0x30fc4984afd82ca 0x1f125a8c4d115ce 0x9bc1c08013068a)) (q (w 0x1c9c37b86bd04da 0xc2418383030102 0x1f345c087f90f5a 0x2d442a9843f08d6) (w 0x36ac4fa86811b2a 0x23644f881fd1356 0x237c3208a0b0b0e 0x1cc415340138a76)))))) (q (q (q (q (q (w 0xad424d80d5174a 0x194c30b8c4d075a 0x21443e487b50fae 0x4c4d48d230b7e) (w 0x14ec46f85610b0e 0x190450582d50d02 0x4e3a78acb0642 0x62c40b85bd05a1)) (q (w 0x2a0c2ac8ae71726 0x11a43208a0b13ea 0x7f44d58b0907c6 0x2d3c1ee8cb485a3) (w 0x158416888290b92 0x4c58484690a76 0x36ac3a7864113ea 0x147a009c1fd1356))) (q (q (w 0x19d419b8361180a 0x161c43f42d18cf6 0x26a429d88df0ac2 0x282c3408c6905a2) (w 0x7f46d5874f0c82 0x2b2c0fd89cd043e 0x36321d6c9ab0026 0xa2c414800706c2)) (q (w 0x8cc1d684690f56 0x7ec05189cd0502 0x19040fe8dab0026 0x4e56589ab13ea) (w 0x16ec5ba83370cf1 0x1af653883ad87ee 0x1174356852117de 0x4c1fb8b09160e)))) (q (q (q (w 0x7f44fa89ab1596 0x7ec0518a728027 0x1ed629e88cc8e63 0x31323e2c1971029) (w 0x14f446847d794de 0xa0c1098e8e90a3 0x55c0b7487f8502 0x4e321801293e3)) (q (w 0x23525a7c53d10a9 0xc245c04b518a7a 0x26125aac6810b0e 0x14ec46f4b5f8a76) (w 0x151615685449707 0xab41a18c6905a1 0x19044d58bf302b2 0xb460098b5f1596))) (q (q (w 0x2b9451387a31955 0x2b2e2b085bf0b0e 0x2d841f18a3315c9 0xb444d485bf0ac2) (w 0x1d3c3208a0b0b0e 0x4c5af8b830d02 0x26ac0098b5f1b9e 0x28ce0ad852085a3)) (q (w 0xb441fc80e30a41 0xb4632189ab0026 0x17b40ed82630bd1 0x17a656c848d170e) (w 0x1e8c513856115c9 0x2ece34085bf0bee 0x30aa602c53d119d 0x1e8c28d8a39090a))))) (q (q (q (q (w 0x18845d985f707c6 0x30142df86810b0e 0x28a43f28946982f 0x1f964798bd90ac2) (w 0x23fc5ec85bf1605 0x251e2c3868111e6 0x1a042df8a431855 0x98c50c86789487)) (q (w 0x2dfa131cb9303b6 0x1482581c3990826 0x2d7c577c3f915de 0xb440fe84690026) (w 0x2f9410c8624986f 0x362c50e854f0b3e 0x167e21d89f3016a 0x1b0c06c8b330019))) (q (q (w 0x28840a882490a3e 0x167c6e48073036a 0x1ba41318c4b0876 0x2a0c2ac8abf15ce) (w 0x11a459889f50026 0x30dc00482d103fa 0x15446ee8bae8027 0x11a459889f5157e)) (q (w 0x11a42ac426383fa 0x2a0a312c1fd0b3f 0x7f4009862504c6 0x13cc2a7401385a2) (w 0x130c28d426389da 0x1722168c1fd0de2 0x20a2312c7ed0ae2 0x98a3f6cb370ae2)))) (q (q (q (w 0x4a131c46909ea 0x15cc30340138c86 0x4c4d548298ae2 0x14f445240138c86) (w 0x2b641fe851a93e7 0x2af420b8b929667 0x14ec4534baf89ea 0x4c29e8890914f)) (q (w 0x1214312851a8a7b 0x19543e18a391856 0x1a045b18b510c42 0x1ed455e84f309a2) (w 0x154c27b8d6305fe 0x26ac0fe8b111412 0x2b62615cc050a7a 0x2c542f44b6596ca))) (q (q (w 0x14f22f4c1fd170e 0x2db45144c3785f6 0x30ac26884c510a2 0x18fc50481fd0aa6) (w 0x2142602cc051356 0x2d9460b848d0e56 0x1ed40fe8c05087e 0x30164d5863f1412)) (q (w 0x2af45c984c517a9 0x17a260bc63f03fa 0x154c5b2848d0e56 0x7f46028b51182e) (w 0x17a64d5863f0f6a 0x2c7655e84c51639 0xef45a780db099d 0x1a044bc43bd9356))))))) (q (q (q (q (q (q (w 0x26924bcc1410316 0x357c4d2c9fb19a2 0x62c29e86030b62 0x26925a7c1fd186e) (w 0x27cc5a785b5047a 0x62c2a9853d12f2 0x146c28f8557186e 0x256c4fd497983fa)) (q (w 0x87c2f789f3047a 0x287c2fb85bd0b6a 0x1f2c3e486f70d62 0x25e442885870ca6) (w 0x14f4340851f0282 0x7f461b8553087e 0x287c2fe45ef8c42 0x161c3e4c6530f92))) (q (q (w 0x17bc246872b10a2 0x1ed44d586810c42 0x7f461b8553087e 0xcdc0b28ce28bdf) (w 0x175c54583bd0cf6 0x276a1dec1fd08ea 0x1e9c358892f0e1a 0xdb2386c6810f5a)) (q (w 0x19ec56f863704aa 0x16f45c385b50cea 0x1a04190870d0bee 0x1c360fe8553087e) (w 0x1c9c4978bab0ca5 0x1e9e34087ad0f4e 0x16f42da83370cf5 0x1c344f987a70bee)))) (q (q (q (w 0x5041de88510b0e 0x14f4340851f1666 0x30dc0c58553087e 0x17bc5a88af10aae) (w 0x28240fe87b5163a 0x17a44d58a710c7e 0x17dc54e87ac877b 0x2e1c42885bd0b0e)) (q (w 0x2d441de848d0e56 0x10fc0c58c370bde 0x17a458e85530aae 0x1ed4538863f1412) (w 0xef60fe86811356 0x26ca29ec94711ed 0x2ab22f4c2fb03da 0xb460fe82d11052))) (q (q (w 0x23dc47f87e511f5 0x17be0fe84d1155a 0x1c3628d84c30869 0xb440fe8b110bde) (w 0x2ab438642d1877a 0xef40fe82d11372 0x1aac261894e85a3 0x7f42a983bd05a2)) (q (w 0x4c29d889285a3 0x14ee00986448987 0x27d40fe8bf3157e 0x7f42a983bd05a2) (w 0x23ec5ba853c85a3 0x134427a8abd0ade 0x2d54408453d83fa 0x1c8c2f48013113a))))) (q (q (q (q (w 0x6bc08f802d14e6 0x4c0fe868102ba 0x17a606d80fb0316 0x227444d8acb1141) (w 0x2044db45ef8026 0x1e40c047a783da 0x1e5c3ab89590002 0x87c3d985af0916)) (q (w 0xa8c3d388870506 0x200c2b082ff148a 0x240443488c11042 0x207c17f87c88003) (w 0x188434085871766 0x424b86ac8303 0x10fc310818111ee 0x60fe846b08d2))) (q (q (w 0x1c8c141821f12a5 0x24242b085870b46 0x1a040008905104a 0x11742318469087e) (w 0x4401685ef03fa 0x7f42348013023e 0x1784431400181f6 0x47e08d812b03a6)) (q (w 0x2b9451387a3155d 0x242c481812b8ac2 0x36c08f8001120e 0xf8c218842f099e) (w 0x27f428f851b0282 0x117429e84b108c6 0xb44234818b087e 0x290a000c3bd03fa)))) (q (q (q (w 0x23ec5ec88f30b0e 0x123435688f711fe 0x11a421f8001090a 0x61de81fd05a2) (w 0x2dd4246856f0d59 0x47e22e8469129e 0x14f42ab863f0001 0x47c21f846908ba)) (q (w 0x60fe83bd05a2 0x212c2c382fb1701 0x32fc0da811b0eb2 0x10fc00986810bd2) (w 0x27f42ab818b08d6 0x11742348463129e 0x10bc26780db0862 0x123428f8baf0a36))) (q (q (w 0xb4400089b90d5a 0x1aba08fc3bd03fa 0x4e0098d890102 0x1c8c5398cbf0369) (w 0x1e2408d802d0026 0x3ec06d811f100a 0x504218842f099e 0x27f428f851b17e2)) (q (w 0x1ab40c5848d129e 0x44dc8baf0aae 0x118c23584690d02 0x7f41de82d108ba) (w 0x4e31089a88003 0x290a08fc3f91465 0x10fc2c38bb316fa 0x7f416884691706)))))) (q (q (q (q (q (w 0x282c00989a9077a 0x11a452f80010e9e 0x41de81fd05a2 0x62c3d488a68027) (w 0x146c1f1812a8303 0x26a42348b83087e 0x1d3c0fe83bd05a2 0x29f41f4412b8002)) (q (w 0x1a941a287410f4a 0x16c14b82a3067a 0x18741c481bf043e 0x289c51c8ae50b56) (w 0x442df8aaf0f46 0x15840c0811f16be 0x1d3c09584850922 0x2e0c261843f083a))) (q (q (w 0xb444d486ad08d2 0x44fa83bd0eaa 0x11a452f81fd0026 0xef40fe82d10002) (w 0x4ae000853a8027 0xa844ed8a2f0c39 0x229c0ae8a7f0abe 0x59435e81410986)) (q (w 0x2d842908485068a 0x18c46ee894f0cf2 0x4c095875517e2 0x117400089f50d5a) (w 0xef4168846908c6 0xd6c551400183fa 0x4ae0f689708027 0x60627689b916f5)))) (q (q (q (w 0x30f20fec29b12e1 0x11a168c1cb03a2 0x11e30683e1042a 0x304062825d00e9) (w 0x97641486b680eb 0x237446f801311c5 0x4c44e43bd906a 0x122e11d8b3a8027)) (q (w 0xe7a1ffc41107fd 0xc6c33044c391ee 0x77c0ec85750ae2 0x13b617986608637) (w 0x16ca29dc0d901ed 0x449e453d882e 0x1a3434289088b47 0x17a6679860a8bc3))) (q (q (w 0x17be3428687120d 0x1a060cd81910fd1 0x24b2357c083100d 0x204c3f980ff05f2) (w 0x40c581af0362 0x1c8e0cf88c88d7b 0x20623a7c19f11d1 0x6ac3fb4755832e)) (q (w 0x65c40447a59192 0x40f686f28f4f 0x1ea62f0890a8de7 0x23aa3d3c1910f4d) (w 0x1a4446947ad9c4e 0x67c0c888368f67 0x3ac08b81368f6b 0xf662eb83d88f93))))) (q (q (q (q (w 0xe0a3f2c1e30065 0x1a444854851901e 0x64442148638d16 0x17be2f787a8910f) (w 0x16aa3d4c1ed0fe1 0x229e46a88cf1c42 0x318a3d6c7ad11dd 0x66c594493d8d16)) (q (w 0x253e0f6889c928f 0x23b2496c0011259 0x67c44a4953833e 0x25e62eb867a92e3) (w 0x234a4d2c5990c0d 0x40c149a994de 0x61e00081868307 0x152a25dc0010975))) (q (q (w 0x40c2454b8002 0x6260008188830b 0x15222a6c0010a99 0x425f45498002) (w 0x130600084c0897f 0x25ba25ec0010979 0x4214496f8002 0x10ae000842a8853)) (q (w 0x10b2213c001084d 0x44c0442d8002 0x26ae0008a1a9303 0x25824d9c00113dd) (w 0x455549618002 0x276e0008ad4936f 0x2c124f7c00115a5 0x44a049f38002)))) (q (q (q (w 0x218600088609283 0x1f7a36fc0010dbd 0x457f47df8002 0x257e000895e93eb) (w 0x2e7a341c0010d05 0x44f649fb8002 0x28260008b6893db 0x1ea505c0011735)) (q (w 0x4633407b8002 0x21de00088769437 0x31924a2c0011289 0x44a54a278002) (w 0x28be0008bd09297 0x250a0d4c0010351 0x44a649438002 0x28e60008bd2929b))) (q (q (w 0x1f524c6c0011319 0x46c347d58002 0x1f4e00087d29487 0x36924e2c0011389) (w 0x46bd4a458002 0x29be0008d7694bf 0x259a506c0011419 0x449149678002)) (q (w 0x1b1600086c49247 0x271a53fc0011865 0x432c49c78002 0x2a760008e428cb3) (w 0x2ac2551c0011c2d 0x47364aab8002 0x2b2e0008e5a9563 0x3932569c0011cad))))))))) (q (q (q (q (q (q (q (q (w 0x46304ad58002 0x29360008a4c95e3 0x2a3a57fc0011601 0x404a4a8f8002) (w 0x2c060008b46812b 0x36d2035c00100d5 0x43ec4b058002 0x2c460008ca68fb3)) (q (w 0xa0a000c0011111 0xab417581c9004e 0x2c760138d549113 0x25825a3c07f157d) (w 0x1d8c25f496183da 0x2d4634588e2969f 0x1f3e67f87cf0975 0x11a45f088290f41))) (q (q (w 0x1a2c4504b5589ea 0x2d96345882496bf 0x23fa521ca431119 0x2144034b698d16) (w 0x10b25c0c68b11aa 0x23523bfc3a90efe 0x1a2c4034b838d16 0xac01083e09737)) (q (w 0x1d344ac81868043 0xa4100402b98aa 0x1840538280973f 0x2dac3304bab8402) (w 0x9ec6f8827e96d7 0x25864b088929767 0x61a5e8c0810ff1 0x2040c34bd38106)))) (q (q (q (w 0x3016036816897b3 0x26261c18989126d 0x1dc43d18ba30a99 0x27842154ba3889e) (w 0x30ae06c816e982f 0x1c0a619c1470309 0x9aa381c49b01a6 0x81460d4c37840a)) (q (w 0x9b406580570036 0x1bdc0c3818504de 0x1a9260dc2bb12b2 0x9b4065801b00ae) (w 0x24d4588818504de 0x2ffa49ac0931236 0x1d6c4864bff8bca 0x306c1c04c3d8452))) (q (q (w 0xdf260dc7270706 0x1a8c0e682f5068e 0x7940f58221044e 0x1c9c37b826f04da) (w 0x2ee05d817083cb 0x6240f5c9590dbd 0x1c9c3e8862a844f 0x1a2c1a686df0b46)) (q (w 0x26604c8e148c57 0x1c40b48133018d 0x12e1ef804a8267 0x1aaa61fc22913d9) (w 0x1e6a621c3d707a6 0x294418f4c4d83f6 0x273405081c898bf 0x318e1568d4e98c3))))) (q (q (q (q (w 0xf3a632c1590389 0xa844e143cf88f2 0x319e21f84269387 0x1b4a64cc5611205) (w 0x33e2650c17f1786 0x329e28484f509a2 0x10e41d080771379 0x329c378c7a10de2)) (q (w 0x13442ac8b4b0316 0x14245b284f516a2 0x2da44318abf08de 0x1bc24dec995127a) (w 0x11bc27a8b5109a2 0x68449e8b69157e 0x14245b289bd1086 0x218a378c99510c6))) (q (q (w 0x17524dec995137e 0x16bc12780531be6 0x1d8c35483ab0b52 0x12243c1877d0e96) (w 0x16143e7857d0efe 0x17cc48285610c0e 0x2314438840109a2 0x104c67f83e31706)) (q (w 0x2da455f846f137a 0x218c27a8b51127a 0x13d45ca86f1132a 0x26545b48863157e) (w 0x2a0c49e43ab8d16 0x22d2378c3ab132a 0x154c4ca477d8d16 0x19045af477f8756)))) (q (q (q (w 0x1d1c3af84c1021e 0x2d4443183a918aa 0x1dc21f86f11706 0x25640c247838efe) (w 0xf8c0a084290e9a 0x12143a6c51b0a3e 0x26542ab818b0f06 0x10fc3788b830756)) (q (w 0x13023c1c0770efe 0x1d243b1842716fa 0x2daa382c7050e0e 0xa2c3028d110c6a) (w 0x1ec1408ca90506 0xb9417981e303da 0x2e0c150870514ea 0x1dfc395843f0de2))) (q (q (w 0x24f4538878316d2 0x218c3208b5f021e 0x1f02383cb51132a 0xf8c0a0842713c2) (w 0x1ea3e7c51b0a3e 0x109c5c083e313ae 0x1bc45c18b5118aa 0x265449e847b087e)) (q (w 0x130424287ce937b 0x1df44de87470ebe 0x19045af810f0e0e 0x1bc45c18b5110c6) (w 0x62c3c1877f087e 0xea44ca83ab0aae 0x1c1e3788b8316a2 0x1d1e00580071a3d)))))) (q (q (q (q (q (w 0x13043b2895917a5 0x62c3208b5f021e 0x218c56c8557090a 0x1bc45c18b510756) (w 0x1dfc23d8b9b08de 0xea43838995127a 0xeae3788b8316a2 0x1bc60418c1717a5)) (q (w 0xeae431863f0755 0x10e4061805d1a49 0x1d961468d268e0f 0x23aa3bec6971af1) (w 0x22523bfc6970d2a 0x1ec34b88e91ae2 0x7640ee877c8f07 0xd943be47cf83be))) (q (q (w 0x218e1d58cb30cee 0x11a441482631505 0xeac31f89e71b46 0x265634888b2927b) (w 0x26f64f38a831b45 0x3412261c6950985 0x91412480030142 0x275e2cc8862937f)) (q (w 0x91c5a680031a09 0xc6418b8d10969b 0x75c14a8a9496a3 0x20a423487ce952b) (w 0x2d9634b88e896bf 0x270e34b89c31129 0x2da62cc82130c19 0xeac5ff82c90ef9)))) (q (q (q (w 0x2d941148c469703 0x1a5c44a4b839326 0x1bdc13581ed1737 0x1ec1148b830f2e) (w 0x264c3be8b650516 0x18cc3398bc50aa6 0x175c30086610c82 0x305e1d585bd0bca)) (q (w 0x19ec1ed8bff0ef9 0x2a541b64ca78756 0xeb40b281c70486 0x19e42908b610b76) (w 0x18c41fd83f70bbe 0x118c2618bf116ce 0x154c2ab8dab1372 0x24f453883ab0efe))) (q (q (w 0x7046064243937a 0x16ac2b682b90f7e 0x158430b8bed0c3a 0x60c36686a914ce) (w 0x357c4b58d8100f6 0x5041d58663066e 0x264c0578782875b 0x12141d643fb85e6)) (q (w 0x12ba1d6c51b0a42 0x3d60ac851901ea 0x147c52b84910c99 0xeb4218828101ea) (w 0x8341fd8a21023e 0xb243be82030632 0x191c2ff86030cc2 0x19e424b893d0c82))))) (q (q (q (q (w 0xe545b385bd15ae 0x2a6c5b28b5f0732 0x90c54189bd0c62 0x2da433040f58756) (w 0x360426043ad8b32 0x61a1fdc43b0742 0x1dc2efc96b1b02 0x37ec4de864107f6)) (q (w 0x1e0e49e82431506 0x10ec01381b70271 0x25643af878317ee 0x74c5c187970f26) (w 0x2ecc242849100f6 0xda430089bf095e 0x1df43308bc3059e 0x3d457783ad1702))) (q (q (w 0x19e456b8a9b0b7a 0xe541cc863116ce 0x2d7c4de893d0c82 0x3d61d582431506) (w 0x366c18bc3170cc1 0x1df45b48c3a8f07 0x1d823c1c60d0f06 0x11c21983fb1a56)) (q (w 0x36400280df0f06 0x190428f8485092a 0x2d941f184c71bf6 0x17942de859707ee) (w 0x2dfc1f6839f08ca 0x2a0c07a8b5f127a 0x11e12183ab137a 0x25ac60b82f31385)))) (q (q (q (w 0x504531899314da 0x8601087aa87f7 0x840e981cf0ef9 0x1834023851907f6) (w 0xe7c23285970bca 0x131c1f683f907ee 0x26f432080f516fe 0x90c5418dfb16be)) (q (w 0x1dfa023c93d0756 0x156207acda30a0a 0x11c28383d7036a 0xfee34889028487) (w 0x1e444ca836713e1 0x2940eb800501ee 0x1dc1d5807b0526 0x1e0e3488d208867))) (q (q (w 0x1e460a88c2b0a3d 0x28c3c1836903a6 0x90c1fd84330516 0x254450e85050a0e) (w 0x1aac2de8397072a 0x183c1fc83e307a6 0xf5c1ee86070bca 0x90e02380f50756)) (q (w 0x16a43cb89590bbd 0xf8c03b85bd0ac2 0xe544a886ab16ca 0x142c49e83d3072e) (w 0x181c12189e70c82 0x11c1ee80f507ae 0x279c5b48b808487 0x3d4121857a8867))))))) (q (q (q (q (q (q (w 0x11c1ca839707a6 0x25ac6c081828487 0x147c0a0893d0c82 0xe7c2528bbd09fe) (w 0x11c12183ed16be 0x177e4b581848af7 0x15ec36686a91711 0xfdc1f184ff16ca)) (q (w 0x2d7c1cf8ac90b7a 0xeac023824307da 0x2b9c0b281b48af7 0x15ec4f384690ab2) (w 0x129428f84ab0cf2 0x2d7c02383ed073e 0x2afa121c3ab0486 0x90c6d1877f1372))) (q (q (w 0x90e1d5804707da 0x24f42bdcbdd0a35 0x1e0a023c243008e 0x90e0e881cf03a6) (w 0x22c2366c9bb0979 0x1a54410493d8d2a 0x270e0a089a0937b 0x25424f8c69511bd)) (q (w 0x1d9403d40b5816a 0x146c69283e3070a 0x12a3b2c5bd0b36 0xdb4671876503ae) (w 0x11c0d981b1132a 0xd141fd8ac90bca 0x147c0a084ab0cf2 0x26e41cc86e90ab2)))) (q (q (q (w 0x368c1d58553094a 0xe4148870686db 0xd841218783013a 0x19e42f2836d14c6) (w 0x12ac2528ac916e2 0x154402381b1072a 0x368c1d589b904c6 0x287201cc5590aa6)) (q (w 0xe428983d3016a 0xeac4dc8da304c6 0x11c2ac81b30aa6 0x12143d0851a8073) (w 0x2b44367875f097a 0x26f44f889c30202 0x141427f8b470986 0x62c0d9803909ea))) (q (q (w 0x11c2a9855909a2 0x9f201cc3ab1372 0x12c011809f051a 0x5041c2876500f6) (w 0x3602025c5bd0a3e 0x134424284bd0c82 0x16a43c9875f0096 0x37ec5f089bf07c6)) (q (w 0x16f44dc8bbd09de 0xd145e189930bc6 0x175c5b2856106d2 0x17943be8d9b0cf2) (w 0x1dfc64583ab194e 0x12e01c89e7008e 0x1c1c05ac0250875 0x2dc424881d3013a))))) (q (q (q (q (w 0x18fc1cf8b0f095e 0x12c33085970c02 0x19e42198369059e 0x17942f1877d1b36) (w 0x279c3bf8c8b194e 0xeac4dc80470072 0x11b4235877e8073 0x232201cc039008e)) (q (w 0x2392023c0390d2e 0x1fc394404b8d2e 0x25a456d8c9c8487 0x1e5c3c986f70f8e) (w 0xa44145807b1706 0x158419080470efe 0x89436b426396ca 0x16ac0de82070f0e))) (q (q (w 0x1e542be85831642 0x360425f87611292 0x1904131877d0566 0x12c3bf85f30c8e) (w 0xea42858b650ac2 0x279c27c8dfb008e 0x16f42f284d10782 0xeac1218a1d189e)) (q (w 0x1f3c3bf89e70072 0x81e03f86e88097 0x1dfc4f383ab0096 0x197c431404b8f9e) (w 0xeac2eb897b134a 0x275a131c77f13ce 0x1dfc4f386070cbe 0x91c0348a3286db)))) (q (q (q (w 0xf4e01c8b78870b 0xeac3bf85e309de 0x90c1ca87cf13ce 0x12c4c9826306da) (w 0x1dfc4f380390756 0x1a5c3fd404b8f9e 0x98e02380850487 0x12941b6c6e915b1)) (q (w 0xeac2ae84730867 0x1f3c025877f0072 0x1edc4ac85de89f3 0x50430f85610c2e) (w 0x148433a8b65090a 0x105c60a8ba70a36 0xeac3bf803908fe 0x12c1eb84f914e2))) (q (q (w 0x141427c82628a0b 0xa2c65d877c84c7 0x1dfc4f383ab050e 0x182432f8bb68a0b) (w 0x13e423f84170a0a 0x12c1eb826300f6 0xe41d589e70efe 0xeac1ce836c8097)) (q (w 0x98e025846f0072 0xeaa1b6c72b0095 0x129413144179372 0x10ca131c41706da) (w 0xe41d5839d0732 0x944127832e86db 0x12c55e8b78882f 0x7743c1447f8072)))))) (q (q (q (q (q (w 0x11fa27cc1df03b2 0xeac27c8b630dd2 0xdb41e9447f86da 0x1fc025847f09ea) (w 0xdb623f82630756 0xdb44bd865f1535 0x98e23f82630756 0x50425e89bb0305)) (q (w 0x104c5ea8521090a 0x134408081970992 0x14244de84f513e2 0x3d46d184ff0986) (w 0x12e1d582630096 0x3d601c869511a1 0x324a131c1b10aad 0x1e6c49e436d8c66))) (q (q (w 0xb8c53a807b03c6 0x26f4382809305f2 0x6cc05b8d811366 0xe541cc8ccb17e2) (w 0x154c21f88f70072 0x1dfc02585570316 0x1a54320889d0756 0x368c31f89f10752)) (q (w 0x200c08786f0816f 0x27c41d480b708e2 0x62c320863f113a 0x12c2a98557087e) (w 0x1a5447b877f1b46 0xf4e23d8552816f 0x50421489e11651 0x123428d851f07c6)))) (q (q (q (w 0x62c2a98cb5087e 0x6cc34888050106 0x12c05b84f90aae 0x1a44402447f93ce) (w 0x2e5c0b2867a8987 0x11ec0da848d0a3e 0xe423f8553196a 0x2dc4f384f90aae)) (q (w 0x278a23fc3ab0096 0x11fc4ef81410752 0x62c21f847b0986 0x2dc02589e70aae) (w 0x1aa45338e5e88ff 0x14841f184290e8a 0x129c54d83fb08fe 0x155c21f818b0e9a))) (q (q (w 0x2dc39583ab0096 0x279c2a989e709f2 0xf4c26143fb8096 0x12c4f383fb0106) (w 0x328c63643d3816e 0x180c33c86610592 0x1ec31885e50bfe 0x11d4668872b16ce)) (q (w 0x1dc2a989b908de 0x18c42768d8e87f7 0xf3c2ae87050bfe 0x35f223fc10f087e) (w 0x16645fd8c6d1786 0xea423f860d1bd6 0xa045cd8dfb03c6 0x1dc320863f13ba))))) (q (q (q (q (w 0x20c121828d0f9e 0xf4c1fd809300f6 0x90e05b83ab0096 0x9121fdc5970c19) (w 0x19041e94245870a 0x13045be842c870b 0x1b3c368875f0e92 0x2e6a23fc409021e)) (q (w 0x90c1d4847f070a 0x11fe1f1842c870b 0xf4c1c2863f1bf5 0x130e0cb898a870b) (w 0x4fc09e802d1bdd 0xc6401f863f043a 0x13b62cc86410522 0x1df46cd83690cf1))) (q (q (w 0x1ed469884c309da 0x12c1c2818b12d6 0xe161d583d3016e 0x328428a810f0055) (w 0x155c0c5843f0486 0xe45cb848d15ae 0x17fc330836d0c82 0x154c237847516ce)) (q (w 0x2dc0258cb50c62 0xeac1e983851372 0xd9c015817e86db 0xdb418c8d81036a) (w 0x2e5c330848d0c82 0x18c45b386790bfe 0x11bc23a847b0316 0x154c2ab8cb5087e)))) (q (q (q (w 0xe41d589b9070a 0x90c1e980b70096 0x2de21f84288057 0xb24121ccb90cc1) (w 0xdb631985530cf2 0x154c237847516cd 0x11c02583ab119a 0xac07a80390f66)) (q (w 0x35c4057807a870b 0x27aa057c2f30642 0x2d0a1e9c8911ada 0x1ec63e8061066e) (w 0x40c05788a507a6 0x369c1068891102a 0x19843d7864105e6 0x17942ff86031ad6))) (q (q (w 0x19e44678345070a 0xdb423786311536 0x1ecc3488553196a 0xe446685570316) (w 0x12c01580f5008e 0x2040c2402b8756 0x36844e3888c8073 0x12e01589aa808f)) (q (w 0x248a030c46516cd 0xac00383690f6a 0x19e41a28a831052 0x2be2f28631075a) (w 0xb3c0e98491095d 0x43c0cf89aa81eb 0x1dc07a85151af2 0x328405783bf0876)))))))) (q (q (q (q (q (q (w 0xfe43188679075a 0x2a0c0158b0f073e 0x2cc403085e50c82 0x35e2057c8290c7e) (w 0x19cc1d6866115c6 0x282207ac5e5068a 0x43c0cf851f0282 0x2614425899b092a)) (q (w 0x3984504436d8056 0x36045218a2d0d52 0x6dc06b87df13ea 0x2d3403d8791178a) (w 0xa2c10a807312d6 0x196c1b6800d1916 0xac57780f50cf2 0x18fc5988a831052))) (q (q (w 0x18342f286410bae 0x3d603b804a81af 0x35c3198c930cc1 0x2bc1ca85970042) (w 0x20a431f8b3100c2 0x1862d18a528043 0x15d46c240af8056 0x11a44b580ae81af)) (q (w 0x90c179834508da 0x35e01080d70cf2 0x187c2428b970ce9 0x28b415086190c3a) (w 0x35c32088910fbe 0x5046c9436d8056 0x28b451088331526 0x27444fa86a90fbe)))) (q (q (q (w 0x1904448802b12be 0x191c3d7836d114a 0xdb62b0863f01ae 0x35c1b68a9b119d) (w 0x15743d28922870b 0x35ac2cc89a51792 0x18c433d834504aa 0x233454583850c66)) (q (w 0xdb446785d70056 0x30821b6ca7101ae 0x1e8a1c2c0ff032e 0x15f21d5c5fd0b46) (w 0x40425e43bf874e 0xd1449143d389c2 0x2c0450f896c88cb 0x65c56844af8d06))) (q (q (w 0x13b63b184c08987 0x257a27cc3651889 0x43c50444ff8056 0x142e0c888328a0b) (w 0x16ba2efc6e113e9 0x6222ffc1bf0386 0xac491465b8126 0x10a43a486828d9f)) (q (w 0x1bc65e881848dc3 0x1c1604d80370189 0xee01d8119130d 0x1a82394c15702fd) (w 0x388a395cde905ee 0x236c696474586c6 0x1d960ab81788ec3 0x1c743bece5306fd))))) (q (q (q (q (w 0xbcc07d81871236 0xac6ca813f026e 0x2914470477f80ee 0x1e1e09e83190f07) (w 0x3ac4498d95024e 0x6b401f87650efe 0x1e4e1f08c908eff 0x36543bf80270f0d)) (q (w 0x1dfe01f81ad1126 0x1c7425089350e69 0x23844e483830caa 0x237c3658133177a) (w 0x10fc22284490882 0x1de43e589370a96 0x22e442b88d91836 0x235c0d68d9511b6))) (q (q (w 0x1d9401581d70ec2 0x21f4463865589a2 0x1e1e03b809b013a 0x11ce0388473018d) (w 0x27243cbcd951601 0xac46d8071177a 0x1c9c1c047a18efe 0x24e40b68779068a)) (q (w 0x36543d080c7087e 0xfc3b088d7035a 0x1dfc26887650056 0x1e9607581688f43) (w 0x19544638099039e 0xa2405980b910fa 0x1dc3bf87870f42 0x2663b2803f035a)))) (q (q (q (w 0x2ef4059c9c91601 0x24dc21f80c100e2 0x235c0d68d9511b6 0x264015803f0ec2) (w 0x27246ff88c68173 0x1c9c60d8c490126 0x215c46c80b90ef2 0x6b46ca88db1172)) (q (w 0x21f404c802b007e 0xd1463740b98512 0xac0bc8d950702 0x10fc3c980c08cab) (w 0x19543928775126e 0x3cc0758127005e 0x85c05c813f027a 0x6b46ca88db0426))) (q (q (w 0xfc0eb876111ae 0x2e604c87650056 0xbcc09f80eb0ca9 0x1c9c0eb8d951892) (w 0x1c9621f89390ef2 0xe7c4e480f30ef9 0x1c9c39283d7177a 0x10fc03889390ef2)) (q (w 0x236c05c80c5017e 0x1d8446b81ad1b2a 0x2643b2802b007e 0x5ac4e48a768173) (w 0xac6ca88db177a 0x2c4443f807a87af 0x4fc09b820d01f6 0x1de4393895907ae)))))) (q (q (q (q (q (w 0x11b449c80f3118e 0x11cc062843f0aba 0x236c05c88df0d96 0x1d8446b81ad1b2a) (w 0x1d940bc803f03ae 0x14436340b98132 0x60c17082e3002e 0x1c7448d89ad030e)) (q (w 0x4dc17980fb0efa 0x365445c8857027e 0x6b40af83211126 0x1d940bc802b007e) (w 0xca170c0b909a2 0x1c40e7839f07a2 0x84c10680bf00da 0x3cc01f81ad025e))) (q (q (w 0x1c4406412f81d6 0x2c42106c0bf043a 0x1954463871d1236 0x834144887d12ae) (w 0x4f407d8127005a 0x6b46ca88db025e 0x2643b2803f03ae 0x3ac07980b909a2)) (q (w 0xbc1f0412f85c2 0x1c409e81cf073e 0x304109821700da 0x3cc075812f018a) (w 0x26405c84d105c2 0x26601f81ad11b6 0x5e404c874502d5 0x1b4a05cc1ad0e52)))) (q (q (q (w 0x1d1405c80f11c02 0x6b439481790132 0x1a0a05cc8170133 0x168c3ee412f8f2a) (w 0x16aa106c5bf0d0e 0x9ea10ecae51cfa 0x1dc2170c27f173e 0xd4c39543d78b46)) (q (w 0x2a8c5048b0106ae 0x1b1e34987968cab 0x255c28d84a917ed 0x330c5008bbd122e) (w 0x150e46d854307ee 0x29fc32a814314b9 0x215c46c854311ba 0xe1440b8d951172))) (q (q (w 0x272417b82f503da 0x205c04c88350d8e 0x1dc44981ed070a 0x2340438bd10d26) (w 0x50e43e8093118e 0x142447089c91261 0x11ac0d9855b09a2 0x24c1c288c7102e)) (q (w 0x50c46b802b17a2 0x21f444981ed1b2a 0xe1601589c68287 0x50e0a1887d1126) (w 0x235c2a1c1af0ab1 0x20d417c80b88ab7 0x224c6ca89b71602 0x195607282ae8173))))) (q (q (q (q (w 0x15320d4c1a9102d 0x1a5458046c788aa 0x50c1798d950e4b 0x1ca622489368287) (w 0x3654268850911ae 0x9fc1058ca08e57 0x1d160bc823d0f36 0x346a3b0c02b0b45)) (q (w 0x96c170476594e2 0x76c0ea8bc50ef3 0x50c2f9823d0eca 0x1584618476582f2) (w 0x36b42ad477d8cc2 0x20d40e6843f0796 0xd6c1ac85fb0bf2 0x1df430f8ad50cda))) (q (q (w 0x23742df87df0f8e 0x22e442b88d90eca 0xbdc4e482f30056 0x224c17c881705ea) (w 0x238c3b087d10f46 0x20d41f68d488ab7 0x1cac46b88c715e2 0x156c2688509177a)) (q (w 0x236c6ca817911c6 0xbe440b89c90056 0x156e3b087711126 0x231c49b843f1661) (w 0x14245de872b11ae 0x1cae46d8d9509a2 0x2fc456b80a30e89 0x2d841ca8631130a)))) (w 0x50c2f988db16fe 0x1d160bc8bf3023e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9334629028575696060448),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,940906972121243738287561424925),(16,9335174030109896736975),(21,129),(26,7302553858654636794423069062586440),(28,1288055334098911249),(29,6752269527285920596103),(33,4888595568657767060404891605606545),(35,91282533294900593599832078),(36,455612715245090992391564951686),(37,2147663886),(48,70372771168288),(53,9150666025084814098529),(58,515044717463179285298995609736),(61,1425454),(63,9335174030109963845837),(74,9150409292967616389217),(76,7896026205001801146454),(85,139104932561077),(86,12987016787981905813536),(87,4026990624),(89,9150548930944343654432),(90,936862531477119111),(91,1504317179809054734),(92,7896026198403053494358),(93,63173310847861194681909393),(107,1139547611097399503),(110,103366643605651),(113,963884130113773702),(116,10183021592041931055122),(119,64383048328715367900954771),(122,9596829718),(124,24830951459),(137,115462614130842),(143,13893066891),(145,117659959230615),(146,13577366650333038239821),(149,1396182408629731375),(151,2973824),(153,4401797929012697430016864908681361),(161,963870387493281878),(166,163425615864559321056148537350),(188,117660227911766),(190,8412728726839088545952),(191,14362820694),(192,76473708734155477292343496),(193,157232310468630),(194,157232310468622),(195,157232310435854),(196,157231907782670),(198,1134992876326101017),(201,467997858884264306003884032134),(212,963853889651261495),(221,80273610948643),(226,91819019944070),(227,94018043199622),(228,98416089710726),(229,124804368777350),(230,14905419600110310195234),(231,92918531571846),(232,95117554827398),(233,99515601338502),(240,136355885244595),(242,71947061667895796344796043265083326478),(245,2351232),(249,10846928735012546469894),(251,792729753027199111),(254,1396182408629755942),(255,1085481321395208337),(256,100066833784966),(259,76473745654670720772022480),(262,563013732679901244),(263,109962371203209),(270,4036605040895039463498222948209950719916474408),(275,70370489188366),(279,163425616307353245215308726278),(280,10994736881380184383498),(287,129207784300683),(288,9150427318911669158008),(289,76473745668184817383645368),(290,128654538801323),(291,1053937981860438154),(292,1053944578930204810),(297,1053939631262097546),(302,623997044324487271618285527244),(304,623978908407807981102010941588),(305,123709554925713),(306,138554573168781),(316,788223404620783751),(327,1121528812594897041),(332,2028404386284037923462673126735878),(335,6510051384),(339,11289668611578937106450),(343,100067639189650),(344,56221839838157080735432850),(350,1819518574713471015),(355,16980025523),(360,9298240006262598221958),(368,819751900950118568),(371,846779546699489450),(393,1085481322938507406),(395,9187577554574280925337),(397,1121522215793639576),(408,129207784521867),(413,1441255797023572000),(424,175930249535544),(430,2515266397298923014271456770277404),(438,1139547611097399374),(439,2028456387020017684960776139390982),(442,1121521666641985696),(443,75264524651110567131840598),(444,2434136767347830231678982132613144),(445,1121528813669064864),(450,3691372558),(456,14794739153262386675778),(465,38689205287875036433350678),(469,70376328331344),(470,9187577559522083471529),(472,12027664488512367419398),(473,8412683688093565903002),(478,940910601039015845912944279638),(479,1612345847780663369),(487,76473745654671270527770769),(489,1540297598853333017),(490,128107467563142),(491,2891904),(492,1139543212648112304),(493,16980476085),(498,71031291808897980798419078),(500,1486230763086635018),(501,1486246156249423882),(503,123709554925721),(509,1121528812326690992),(511,1053957225595887754),(516,1288077325875019790),(523,1414190210337841178),(524,1139514620849135674),(527,18582440459704435528984244091115613803768489633749681914372168),(531,1504246261309063238),(532,1504246261309063182),(533,1504246261309030414),(534,1504245711217672206),(537,76473450448208849652007116),(556,123616354679162591376637986),(562,12684623904),(568,1026944424327389329),(569,72845344589573134576918664),(571,96768768532615),(575,1504313881274138638),(581,6899902034916351762566),(590,2373289537630070031098943830769682),(593,13577380161132188934161),(599,4722911480552937357344),(601,1139544862251368657),(602,76473708756678421285077164),(605,1540279456911474758),(606,1540279456911474710),(607,1540279456911376406),(608,1540278906820018198),(609,157236001456153),(611,1085492868750647503),(612,139104932954329),(621,7895909108658951888924),(628,1441222257623244832),(629,12322861938235892965390),(630,1932092074401251350),(631,1121521666105204940),(636,139101979762861),(639,428),(642,576508584750481434),(645,113260167282721),(648,1117015867454570648),(650,819754099772031030),(651,9150593986187239162008),(663,247617025508219547944967749660),(665,58491143595836943550005854831098126368),(666,12987052816778052313120),(667,8892389116998885998797),(668,824256598410469415),(669,954879131560116373),(670,1058470171273437386),(673,123709018054809),(674,626468388938756412872705859722),(675,65288746528717261354746001),(676,12987084341976316444752),(677,12987084341976316444704),(678,12987084341976316379168),(679,76473708761178723988406472),(680,8302012231950074986657),(685,76170222661902446054809638),(686,1085492868750647441),(689,936862535436583047),(701,14564376778),(713,4192710258614144095408718211193115768867061794),(714,108816532174566936275124262),(717,132505043869835),(718,131957033337000),(719,132506252337312),(721,3383424),(740,9298244509318241714379),(744,103366643826845),(745,2515288693821595256373964144181282),(746,13429788193594314162220),(749,1085496717980573866),(751,70376529477682),(752,138554572284025),(755,11585037196439035723823),(756,72846414644858892733243558),(757,1135039063399416012),(758,1080994218401956012),(759,138555110064257),(760,968367938397724810),(767,199018785882147),(775,111611974123661),(786,76171477306278364961136840),(789,2535600816101810032318700660940834),(790,76473708761182573218447534),(791,112443752373287389384572978),(796,1139547061341356205),(797,626472622134714151108481548432),(798,138554908508340),(806,103916064104594),(810,116010692018355),(812,576493741612023834),(813,1288072927291588630),(821,842273197286178962),(823,12322934001327489499150),(824,1711436585126035516),(832,10470162465),(833,3473536),(844,14351864145614343323654),(845,963884133267914886),(846,14499438098204019736582),(847,14647012050793696149510),(848,14315123789751604543522),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(852,3416427),(853,129206576603334),(854,1026944424327389391),(855,1134986279256711183),(856,3547451),(857,233649375363086),(858,65289410570967669760229521),(859,623997044324487280414646984908),(860,76473708761178723652837576),(861,1085485721589465289),(862,557129238669591931211248779319),(864,118477903405421912725274630),(865,1085468127255675049),(866,70375925432362),(867,106390195001530327400448017),(869,8892294512816187121750),(870,1292581477406097430),(871,491552),(873,963869287847886934),(874,125359426314385),(875,14499591230488700059682),(876,2028434101983653380217992707850250),(877,14794739135668052885538),(878,14499591248083033849922),(879,3539072),(880,576504738070741006),(882,3186987),(884,9335137998015148269772),(886,8855279413732316332144),(887,134704537428114),(888,86446091957475162175307802),(889,576490992027648014),(890,14315123807345938333762),(891,3547439),(892,3186995),(893,1338782651207984607975840436797446),(895,5608467799828595679289),(896,15101263905),(897,16617236416925606785221221818539524102),(898,62870636662092568835793031),(899,586846450401634976841080094856),(900,3547447),(902,977399330599723210),(903,3416379),(904,1116992773615460380),(905,6752197464743073595478),(906,307042983687456028022492430370),(907,118211325395022),(908,932341341543014539),(909,80273610948675),(911,1026944424058912921),(912,623994626214584604382704558251),(913,123159127375905),(914,7583760416),(915,3547457),(916,106390195001530327132397600),(917,871585051296029506626541985878),(918,7504778785666993704644188555509826),(919,3285353),(920,70729798237272470224715911),(921,14942313105852063088706),(922,15052993570294320398402),(923,80273610948709),(926,3187019),(929,3383631),(930,626472923406812249498525245526),(931,8412526041763293757582),(932,3481935),(933,3514703),(934,945799907514777614),(935,128657893703713),(938,123155503644705),(940,1080944184179867760),(941,175930249535520),(942,7626800096939074717809861051875424),(943,3449175),(944,413),(945,3514711),(947,59485386977856219074107836744107081762),(948,307039356319737415769300418588),(951,702641815480746012),(953,2150183023526277184971203076702218),(954,3514721),(955,6973707030560253272199),(956,6973689011213270597800),(957,846779546028187787),(960,13355924648406880313355),(961,1117010361103867936),(964,1116972981198831736),(967,113813212414094),(968,103364630306956),(970,3481963),(973,1058448728514674830),(978,5903665253401217884300),(979,10470228001),(980,819734300173066256),(981,1085481323139809415),(982,9298240005718076661856),(984,118211392684171),(986,15033663521),(992,1288077325875019802),(994,113259898847265),(995,3449191),(996,65289927079803932852248712),(998,202318260609104),(1001,68727597662268),(1002,576529479565672540),(1003,111834936401174399147425842),(1004,70376865275984),(1005,8412557571358597644445),(1007,3440768),(1008,122408203798455938494070850),(1009,1067478470241165512),(1010,7305586271207541497895),(1014,76171477306278364961145032),(1015,6936818045462168944774),(1031,136351656902713),(1044,16175112400),(1058,1058448728716075162),(1059,1117015867454570701),(1061,819735405792378934),(1063,837749804301860922),(1064,11807033199947460640800),(1066,927821796849270862),(1068,1135006073687965820),(1070,226507985715232),(1072,563016481458978920),(1075,1026919683100868776),(1077,11806492700365767835677),(1079,299613226909222224783682666530),(1081,13892796555),(1083,8389091360),(1085,132506923409578),(1087,68915671633582329186009230),(1088,1116992771535577142),(1089,15089733922307694616582),(1090,1441220608355901472),(1091,138548935098401),(1092,56524034381555443589898378),(1093,11806492700365566509081),(1107,896344759624742151614636867626),(1158,13429788191944845393964),(1159,12322934001327489499206),(1160,24025825347),(1161,24025825315),(1162,1026940026280878283),(1163,113813011112078),(1164,166029410254865),(1165,3383583),(1166,2629919),(1167,13872528070708245995576),(1168,1117015860474355808),(1169,8590426144),(1170,157788509012000),(1171,12483747926),(1172,203421664428114),(1173,932357836364963985),(1174,4722722298028680724497),(1175,3449209),(1177,1026940026482163865),(1179,12987084341976047943712),(1180,193520556769360),(1181,1693419988130340952),(1183,1117005969499996217),(1184,576527280542253112),(1185,576514084792041504),(1186,576514084523606048),(1187,157235464585233),(1188,3481959),(1189,70375925399590),(1190,66528239034456),(1191,1080963973643624487),(1193,136354475212833),(1194,13429788193594314154028),(1195,1026937277300465809),(1196,3547423),(1197,166029947166762),(1198,16980082797),(1199,3506304),(1200,64684246351560899748347918),(1201,1080949679992578107),(1202,114363101986887),(1203,68727060914256),(1204,1360145915297783822),(1205,15033565217),(1207,15200662114420499546144),(1208,123157516566561),(1209,1053937981860438171),(1210,134702658117778),(1211,96218677321870),(1212,139104396075196),(1213,1139543212648366288),(1214,125359426371738),(1215,1139543212648317130),(1216,576493739799920654),(1217,1139513522008596634),(1218,963850593868234838),(1220,4722803380417380941856),(1222,2951834876849175216142),(1223,3449143),(1224,16980082805),(1227,86322065752122),(1228,1134987379708313724),(1229,1008886590141939808),(1230,594245071879327059109264850984),(1231,1026944423991443609),(1232,13893214362),(1233,3481903),(1235,5030631860934444735308793803636880),(1236,1135043459364593742),(1237,70370891841550),(1239,1080966725309087856),(1240,936862535235256395),(1242,199018786103370),(1243,8388870173),(1244,2072805),(1247,8634040110628264575147),(1248,72543851175597252340236432),(1250,576493741612089370),(1251,70372435550222),(1252,1117010367546572857),(1253,1396148323769171990),(1254,932341341542989959),(1255,3416445),(1256,3514655),(1257,1117015865104793657),(1258,1058448728581857446),(1260,111834936590391012961943602),(1261,576514084792107040),(1266,136355549806721),(1268,1053958323832209555),(1270,576493191252230170),(1271,68727597629496),(1273,576491542320398358),(1274,3408000),(1275,102816485294234),(1276,1261643),(1277,8296332496021207130562548075782162),(1278,14094557323),(1279,138548934582331),(1280,129206509420686),(1281,1666395639304904723),(1282,1135035759427665981),(1283,1612355194635993126),(1284,70370891874326),(1285,1504253408134668358),(1286,4722848401019082522671),(1287,128657893646432),(1288,103915594293390),(1289,1630433364417462346),(1290,132505110683753),(1291,76171477306278362813399208),(1292,136355885293748),(1293,100954161302780018401296398),(1294,132505715417264),(1295,3481969),(1296,139102583742621),(1297,6973693518111768363158),(1298,15772278938),(1299,68723436568618),(1300,4612231016111888072778),(1301,15200693644017212915800),(1302,3449203),(1303,70376529608786),(1304,1612342547366469679),(1306,123708950970513),(1307,1117021357562339383),(1308,1288059731944095769),(1309,76171219020309195453202601),(1310,1711436585998450748),(1311,9298001285247925452954),(1312,4722636724688629530638),(1314,8120623136),(1315,828762947891413043),(1316,968387732895285383),(1317,65289669010057027776749704),(1318,576527279736946744),(1319,1135037413930401964),(1320,102816753819802),(1322,932341891634348167),(1323,8633918497494601515146),(1324,15101141152),(1325,2028404384168011861222355525255174),(1326,2170465435547780508135207559380998),(1327,544988887132012576),(1328,8892375592454631850127),(1329,14094393491),(1330,14429937811),(1331,3416435),(1332,936862532081139847),(1333,1666400589724663858),(1335,544988887400448032),(1336,227),(1337,8633913992245169733770),(1340,136349642858551),(1341,9150639005139001606187),(1342,1630361895557636173),(1343,70371898638374),(1344,118211393175694),(1345,132506252411087),(1346,14430150858),(1347,119311374172306),(1348,1441222257623359520),(1349,1139543212648317098),(1350,9335169519364047372441),(1351,188030850195478),(1352,129206710821018),(1355,1058448728581857422),(1356,16979501117),(1357,139104597450987),(1358,7140022261010161706786314215194656),(1359,139104932765884),(1360,16710811702),(1361,7583793184),(1362,1666385743700254775),(1363,139100771664029),(1364,118211057508499),(1365,576493741612130330),(1366,8412728726839155613899),(1367,1657393389933256784),(1368,76171477301716485378080824),(1369,2535581007851665260734022372622370),(1370,1080977169931051089),(1371,14942159963120948363279),(1372,1080963428250878096),(1373,9150670557827808493768),(1374,1026944424662982860),(1375,1121521666642092236),(1376,1139544862251368652),(1377,7626810007715084128178996790558776),(1378,1441222253194059808),(1379,16980475965),(1380,139104060383445),(1381,576527280340926520),(1382,15772262554),(1383,819734300642893839),(1384,1288077324331466777),(1385,9298276037806114144312),(1386,4722929496602325114972),(1387,16980541613),(1388,128656954998988),(1390,1441220603993653277),(1391,8855450584058294812829),(1392,916185040805901156987932467227),(1394,13356005721448725102666),(1395,1026944424662892697),(1396,175929980878873),(1397,134702725243050),(1398,7895855029178331422735),(1401,9298244509316631068777),(1402,102815746965565),(1403,117269494108169190139822114),(1404,13577312604388730871887),(1405,8855450582408893153424),(1406,1139544856949137563),(1407,4722929486155286315037),(1408,8590393376),(1409,15906554061),(1410,4722875442959758254112),(1411,114363102478471),(1412,1085491219147604103),(1413,15101198369),(1414,1950088878576943126),(1415,963884683359764680),(1417,1085463728873414798),(1418,130307229155533),(1419,1000363755031165807260345106502),(1420,1612355194636222534),(1421,1058449279075868826),(1422,824254950485975175),(1423,977399330197004442),(1424,891425031574052343069222174790),(1425,1396163716999209010),(1426,932356186829086859),(1427,12322934001328026411082),(1428,1288072926284955665),(1429,1288077323928805393),(1430,9335174029561348923596),(1431,936862535503691847),(1432,117661704511693),(1433,115462547013771),(1434,3210089293880102174734),(1435,9298244509318241714380),(1436,886441239347352598669689995362),(1437,819751350858530950),(1438,1693419988130340920),(1439,1657439570428305516),(1440,15089999657227509891106),(1441,1053955576193826954),(1442,16617114724944771795730637837180223498),(1444,123709018054801),(1445,123708816728209),(1447,1932092624492609558),(1448,9187505471138766872729),(1449,1654811),(1450,1121528813467672783),(1451,15201256593970701410365),(1452,1486230763086635051),(1453,1261651),(1454,679963),(1456,1654931),(1457,139104865886413),(1459,9335174027361922941128),(1461,616567892931504986278508372152),(1462,1720395),(1463,195614475623089175148057739279),(1465,139102516641946),(1466,9298240006267967496396),(1467,792729753094414482),(1468,1053959974777635020),(1469,9335169523212539822280),(1471,14363033802),(1474,139104396075189),(1475,139104865845460),(1477,1612355193629237289),(1478,11806492736649853075488),(1479,8670811983992216232071),(1480,139104865648749),(1481,139104865845465),(1482,15772336333),(1483,1139543212782403790),(1484,130305953980587),(1486,1378133375638200343),(1488,1139547061341741268),(1489,15200693639617891115040),(1490,13652112894997371207764),(1491,132506923581645),(1492,6937411060434858232601497146245154),(1493,62266395117725985734262918),(1494,1085492869623087264),(1495,9335079445721696100561),(1496,1441220608355950633),(1497,1049438780548047018),(1498,1085463728604979342),(1500,188022327394323),(1501,702640709861343247),(1502,1121521666105114777),(1503,14094147731),(1504,139103993028781),(1505,139104932552885),(1506,846779546498138282),(1507,14363033675),(1509,247605539200129040543652315146),(1510,16711844042),(1511,12550594707),(1512,963849490866233359),(1513,1288072926284922897),(1514,15906521293),(1515,53199119357155448965939336),(1516,1288055334098878481),(1517,9298240006267967553743),(1519,76473708761182573084483798),(1520,977398780843909322),(1521,129207180632271),(1522,14564368538),(1523,1540279456911474743),(1524,8670987641971212140682),(1525,8412728721337704718481),(1526,112443752373287389384835154),(1527,134705946730703),(1528,76473745650166571388731592),(1529,14362992845),(1530,9335169523761154588851),(1532,9334894762398818926739),(1533,128105319817350),(1534,103366643761299),(1535,1139543210836074669),(1536,247614002861602096447494873094),(1537,61661120465599488792330378),(1538,5903665253400882323595),(1539,7933036814230610911367),(1540,968388282986668167),(1541,231454177771558),(1543,134702389682322),(1544,1117025214578155693),(1545,896344759033901351275193958474),(1548,114852675792886373519163437),(1549,1072094763337013064354354167822),(1550,842273197621723275),(1551,788210208669253766),(1553,1396148323836420134),(1554,129207784562858),(1555,113648177637705798149472344),(1556,247607957051772773401360482314),(1558,909790900363083818),(1559,11031603344631304355874),(1561,1288061931168702478),(1562,29922832695026112912244742),(1563,1360118426701742121),(1564,5132014178744612506526785484234889),(1566,7383589410300383433028803261456416),(1567,4722848400468722704410),(1568,9298244509316563935374),(1569,129207180583113),(1571,199018853261354),(1572,175929444204576),(1573,119311374540934),(1574,8670811988390866698375),(1575,1121528814205796553),(1576,129207784546474),(1577,113259361722383),(1578,1504250109666910222),(1579,576504186167099414),(1580,1008906378531954727),(1581,1135030261869445181),(1582,927843788289327131),(1583,9150427335406357004440),(1584,62568515887658852229988495),(1585,842273747041968275),(1586,842264949942206598),(1587,1504317179809054790),(1588,1080994218401956011),(1589,837768498281513018),(1590,8412526042313250930856),(1592,56826413423925238221193362),(1593,842269349062525062),(1594,846779546095444138),(1595,9298244509318241452204),(1596,111062688153747),(1597,102816753819818),(1598,101716571013289),(1599,9334894774494990540970),(1600,6862977020473640075402),(1601,1139547061341249709),(1602,1139539913509134509),(1603,1139539913509036205),(1604,842269349196808334),(1605,1121528812259319953),(1606,9150593952648576835612),(1607,842269349196734606),(1609,139104596992181),(1610,4746529559774594979481672800354320),(1611,12013748371),(1612,136355146301539),(1613,927841584635502646),(1615,1139513522210095274),(1618,1058470170803527855),(1622,13557276811),(1623,15771869323),(1624,914332989407846546),(1625,1139547610761617589),(1626,1085492869623120084),(1627,1139544862318485692),(1629,139104932954293),(1630,824254950418817166),(1631,14094393501),(1632,13355929156955920621615),(1633,129206576603278),(1634,83568655515672),(1635,1117015863091470423),(1636,1117015867252736089),(1639,8634085150470546735193),(1640,1085491219280551951),(1641,128104850071694),(1642,9298280541963685331113),(1643,13577943152318638596176),(1644,8412728725739174199456),(1645,927841582420713487),(1646,9335156008563756302517),(1647,202318260609132),(1648,1582191371073917348503010435743750),(1649,102265051635847),(1651,1080963974248079414),(1652,196819762872358),(1653,153825742750172195952898288667683769876514),(1654,128106460790951),(1655,76169927396920719559073873),(1658,130305752514731),(1659,13557252179),(1661,7261699395935256994046592273661991),(1662,247606446115881703097323814922),(1665,614091105974070521880817033383),(1667,14094123083),(1668,138554169589859),(1669,1135043453861634153),(1671,936862535235526801),(1672,1026919682631098536),(1674,2028374673607142817089751238328326),(1675,8265069165717538734161),(1676,936862533691826311),(1677,9298240006267967209642),(1678,1117021358032502889),(1680,1116991675178483832),(1686,1026944420635943057),(1687,8634040110076361064586),(1688,139104395567261),(1689,9298276004824792498293),(1690,124806650757288),(1691,8412557571359201657000),(1692,1135039055613829232),(1693,1067478468093370536),(1694,247610677466957843638193053736),(1695,1612355194636296262),(1696,13872528070710125273144),(1697,111063292403859),(1698,1058449279075877039),(1699,15089733908563463725062),(1700,13557522589),(1702,788223404419457159),(1704,846779546699481258),(1705,76473708756678421285118124),(1706,824254950485901447),(1708,76473708756678421285077169),(1709,9298240006267967250602),(1711,842269899086971035),(1712,1139513522210095258),(1714,810742502202212376),(1715,1053941280395296874),(1716,1080943082922696719),(1717,927840490828922958),(1718,927841584031326247),(1719,75264635327079107953885337),(1721,117657945169943),(1722,8633913996085943459883),(1724,1008905284121591904),(1727,963872585039691799),(1728,117659959230487),(1729,810742502202146832),(1734,9335169526509195460789),(1735,1396163716999208998),(1736,411077715929231053555740716837871848407046),(1738,14362001441),(1739,11437247068317056942099),(1740,14351864159359312551942),(1742,1008919572671488015),(1743,1360119526213394470),(1748,9150688561780017922200),(1749,123709421117645),(1750,122408351372412926619615298),(1751,932356183070220359),(1753,8892357563211104788625),(1755,8744598960837414461610),(1756,91284894117785883076034598),(1757,123315045737123898500644930),(1759,7627097173532180577970737516093496),(1760,129206576603151),(1761,203423812059234),(1762,1058460275534323857),(1765,1914089222441812010),(1766,932341891634380939),(1767,15772278931),(1769,932345739992227975),(1770,129206576603271),(1772,2028404386283927211470834052063238),(1773,1085496717913743495),(1775,139104395681965),(1776,8892294512816187367510),(1779,100067572031634),(1780,14351864157160289263626),(1781,1139543212648169648),(1782,1135039057962598461),(1783,64684246671374755394920582),(1786,1026944424595849423),(1787,132506251952273),(1788,123314123386407213708361757),(1790,1693423836756484184),(1794,2535548817784198423396314847182882),(1795,7563885732483294199953),(1796,9334831712004035788945),(1797,7859033637662647066764),(1798,55617266144289887205113992),(1799,9334867740801054752921),(1800,1085481323140030609),(1801,8264983604474263158880),(1806,123155772473377),(1807,1612342548507516966),(1810,9150404814659709632569),(1812,75263491412736369298186390),(1815,1080962878159519856),(1816,15771754635),(1817,1026919682966642856),(1818,1612347497450496047),(1819,931005871798696969020778168376),(1820,8855491099955487432747),(1822,837755302261776400),(1823,1058457524204880006),(1824,9150512885652569923662),(1826,837748699420811279),(1827,9298275989428407902297),(1828,9298275991627162722397),(1829,9298212957725321977899),(1831,9298122867041077305433),(1832,9298240005716868702286),(1838,13577366650333239713809),(1841,114852565094405883485233181),(1842,8670987639219748421766),(1844,9150269686874108518416),(1845,1914077675757625358),(1848,1085492869622661273),(1849,76171182140359338062487722),(1850,842273747645841542),(1851,8265105217604838694970),(1852,9298167937122211668057),(1853,15052930516600733884422),(1856,61147023387112470661561340508800090146),(1857,1414163272303001629),(1858,74961665921321318558793817),(1859,9150666047630171045977),(1860,9150593984536695742522),(1862,8633913992243559088167),(1865,544997683224641561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2500204 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf0430f8a2d0e59 0x2fc456085610fbe 0x2fcc3a283f711ba 0x17cc46d88b911b2) (w 0xf342fe472d8056 0x231c224893706f2 0x2364293852b0e5a 0x1e8c17d8d951172)) (q (w 0xbe43b087710ab6 0xf3601589c91126 0x10ec46e83a11295 0x10fc3fc809f1986) (w 0x2b42a686c7118e 0x50c6ca88d7079a 0x20d43b087710056 0x11362268cd6879b))) (q (q (w 0x154c33c86310d59 0xd1422688c70e5b 0xf3436a87f90702 0x1e8c38e88db1b2a) (w 0x1d843b8855b0e56 0x272444982f9102e 0x128c46b43cd8056 0xe041ae825107de)) (q (w 0xf340af80990ff2 0x1e8c2ad86630e56 0x205c3b0871d0ee2 0x272417c82f705ea) (w 0x224c6ca885711b2 0xd7601581790642 0xac1ae8d9510b9 0xef21aec02b0b46)))) (q (q (q (w 0xef641a88e30a5a 0x1c746ca83450701 0x264430c43cd8056 0x87c4ae85aa889b) (w 0x5e43418795178a 0x128e05585610056 0x128c4498d950f05 0x2640d444a3879a)) (q (w 0x238c1de8e5d0ff2 0x16842f988930946 0x20d204cc7d10f46 0xd6c21f88170a86) (w 0xe0c1c08aaf05f2 0xac4498d9511c6 0x26446b87a30e3a 0xb5c2b0844c8133))) (q (q (w 0xd744498d950706 0xac3ef8a2d0e3a 0xac2d18099079a 0xf361a286ce8133) (w 0x2e3c14a444d9b2a 0x17c4c281d703b6 0x17cc58d8bfd178a 0x5e411e827b0f36)) (q (w 0x26446e835d03c6 0x5040c240998286 0x26622680988287 0xd761b08aeb0ced) (w 0x1912226c23d1515 0xac05944a38c8e 0x18222adcd950c8e 0x16ac2de8cb306ee))))) (q (q (q (q (w 0x205a1bbc21f0466 0x178c33986779ade 0xe0c63e860905f2 0xddc63a82e11766) (w 0x5e446d88931b2a 0x1a0c3ca85a30e3a 0xdde04c88df0056 0xbe42f186010ced)) (q (w 0xe0c3198cb305e6 0x168c38e83771bc2 0x224c6ca81790ac2 0x237c01588dd11b6) (w 0x11342ad88e10132 0xdde04c88df02f2 0x156e3048db718ed 0x6a2339c1af1ce1))) (q (q (w 0x2dac33088d7177a 0x16d463d8aeb0c02 0x6a66f088db18a2 0x1e3433bc2d70b29) (w 0x28b417b8b410c32 0x1f7c58089231292 0x236446e85610d06 0x6a2395cd9510ae)) (q (w 0x238446f872b047a 0xf8c37088c68e8b 0x1dc2dd843f0862 0x2ecc13f8cd50c1a) (w 0x1b8604c88df05c2 0x1d14370823d0e55 0x2640bc88930056 0x128c470837711c6)))) (q (q (q (w 0x231c23488d68947 0x1cd421f83a51286 0x19942e2860b0d4e 0x16ac0f485bd0b8e) (w 0x25243ca857d0afe 0x31dc2b086830b0a 0x87c11e823311ba 0x215c46c81790dc2)) (q (w 0x237c4498d951172 0xac31386290132 0x7a6471862111c2 0x248c3ca86670b55) (w 0x8f446e85610d06 0x16aa1d2cd95043e 0xbdc33385a91a7a 0x1a0c58089230f2a))) (q (q (w 0xe940d488dd0ac2 0x18a4470802b03d2 0xddc47184a30c42 0xc844498d9511b2) (w 0x99c04c88df02f2 0x25e446f41a994e2 0x2fbc54d41e98132 0xd840f44377898e)) (q (w 0x25020f4c1790da6 0x50437842ff85fe 0x128e17d8060874b 0x90a313cbc502f1) (w 0x238431886790676 0x224c05c8a4511c6 0x236c2ae85a30e3a 0x11ec46b894509a2)))))) (q (q (q (q (q (w 0x10fc6ca809911be 0x36541d285208487 0x21421483e30677 0x25643a582430ff2) (w 0x21f446386df12be 0xe92121c43f0352 0x35c05943a59b2a 0x2ce04c88df1b2a)) (q (w 0x189a314cd9508c9 0x5bc30781db04ae 0x12a429688350c52 0xe94059851f11c6) (w 0x25144ac84d10676 0x21f46ca86df1286 0x236c263843f0352 0x90c23488d708da))) (q (q (w 0x7a2059c09911be 0x37ac4bd8239042e 0x26446f81791516 0x2bb44e3416f94e2) (w 0x1fe40428c1a83d3 0x215c46c80858172 0x5bc4718d951172 0x231c0d4887d0dbe)) (q (w 0x1b2c0f4416f8166 0x365452288e11786 0x161471a41e991be 0x224c0bc81e90c1a) (w 0x2374059809911be 0x231c0b786831292 0x238a0b7c1a910fa 0x231c36f816f010a)))) (q (q (q (w 0x365445c885711b2 0xeb2042c1a910fa 0xa4c0eb863d17c2 0x365452280b911c2) (w 0x97c04281a91126 0x26446f860d0c0e 0x17241cc88e30166 0x2cc04c88df166e)) (q (w 0x2ef440b416f8b42 0x2c0447082f90042 0x36540b785e3148a 0x181c04288db1126) (w 0x86059809911be 0x36e45e882db12c1 0xd5417b86a10dca 0x248c58080b906b2))) (q (q (w 0x224c6ca885711b2 0x238c0bc887d0642 0x1bdc04c88df12f6 0x2cc01088dd0dbe) (w 0x1f1c3ef40218352 0x1aaa04cc8dd1c6a 0x1a0c4a485810742 0x842c28099010a)) (q (w 0x21f4059889303da 0x351a010c02b0352 0x2160c281870216 0x26619f89730679) (w 0x31b2059c7210ab5 0x248a05cc36306be 0x89452d416f8316 0x6141978053002a))))) (q (q (q (q (w 0x1c3c4af89d11412 0x135c39a417993ea 0x1c7457441a989a6 0x7ae0f5818483d3) (w 0x90e344852d1285 0x1b3a149c28b03ed 0x2d3c4af432f8696 0x13fa1d2c3a90677)) (q (w 0xac4a243ad8ec6 0x160631087d48ab7 0x147a0c0c4f30301 0x21aa279c51b1962) (w 0x56c3ac45c98322 0x189e0fd87ef17fa 0x1fbc313823b0dd9 0xd94717462783f6))) (q (q (w 0x189e0fa862706c2 0x15840738485145d 0x211411d89010eb2 0x12e451746298686) (w 0x24042b0894b1412 0x18a40a083371a36 0x237c4838d390322 0x20fc015864114e2)) (q (w 0x38bc1af82cf0c86 0x7d40f188f71a6e 0x357a313c62703f6 0x18a6313825504b6) (w 0xd0a31ec191107d 0x95431482ed85da 0x7ec3f746278c4e 0x54c3ac46278c4e)))) (q (q (q (w 0x26bc3134629829e 0x66c232462783f6 0x200c3f7802b08cb 0x189c141809700be) (w 0x38ba355c23b0006 0xb2413d8c7d04b6 0xb9e17382f08d97 0x12d4370ca2d13b1)) (q (w 0x275413d83330fbe 0x1b843ef46ed852e 0x66c59a46e19ab2 0x28c0a083e311a2) (w 0x8f458d85bb00ee 0x1c3e53886e10f36 0x1c3a390c19b1245 0x1bb4144880308ca))) (q (q (w 0x1b82232c29703aa 0x9ec12d825f0b6a 0x237c2328e2f0466 0x189c53886410c86) (w 0xab43ac82a9052e 0xb9a232c02b0d56 0x189c23282f10d96 0x2b0c1b3863c85cf)) (q (w 0x1c743e1831106fe 0xac16485a31c5e 0x190417882f3068a 0xb9c11986270c86) (w 0xc4471746ab88ca 0x354c56946cb861a 0x1aac365882109c2 0x237c173823d0466))))))) (q (q (q (q (q (q (w 0xbcc3208643120e 0xb9e313846505e2 0x119601581971601 0xa0c58e805f0eb1) (w 0x644504462785ce 0x7ec314883f0056 0x3ec1a181410c4e 0x2602313c2e718c6)) (q (w 0x25c401802b0336 0xbac141888900ee 0xb9c07d83450c4e 0xa0c02f88888c4f) (w 0x189c19e834105d6 0x34b441f42eb85ce 0x64441088eb1006 0x248c0cb819f0336))) (q (q (w 0x189e015834511ee 0x464410830908c9 0xbbc19f80db0eb2 0x189c173823b120e) (w 0x27d206dc64105d6 0xbae53382e78056 0x26da177c19b1355 0x4bc2d744658322)) (q (w 0x189e0c8883c825f 0x2c02314c2fb1165 0x64442046ab8056 0x1b8658686de8d97) (w 0x832376c6210c31 0xa844f6470f869a 0x1d16343895e8e57 0x6123b2c6e906d9)))) (q (q (q (w 0xbd417b83491bb2 0x2c0449189590216 0x1df601586df1356 0x37a419683470d41) (w 0x366457b477f82f6 0xa643bf8a0913e6 0x23c01586df0d62 0x1df41a482f70112)) (q (w 0x168c38e83810706 0xfdc19842998056 0x1ad60d686b48663 0x25ea23ecadf08f9) (w 0x4ea10bcdeb042e 0x18fc24a80df01b2 0xe4c0228bbd0632 0x82c3cd4045872a))) (q (q (w 0x1c4a105c23d04fe 0x29c42da427f8232 0x1c4e26886608633 0x2dea3bec14f02cd) (w 0x2ea280c5010a0e 0x66c5ec40bb817a 0x1dfe60587de8a0f 0x1b0c13d828710cd)) (q (w 0x67c3aa47838552 0x1e1e581867a8eab 0x1f7c3af8b5b0979 0x2d2c0d883748f27) (w 0x30c12b824686eb 0x1e5e6f6838084af 0x30121fac3f50b6d 0x62c3da896b02a6))))) (q (q (q (q (w 0x1e860cf88e68b6f 0x1ebe55a8d1711d5 0x12523d9c23d0b69 0xac2fe47b78952) (w 0x1f3e0d88a348f97 0x2f42071c00301c5 0x19e23eec0811cd2 0x20a23fcc6431b52)) (q (w 0x121425d480d88d2 0x2afc3968b78902f 0x20d616382ae8e5b 0x32d242bc1db18fd) (w 0x136449d485d957a 0x31a442b85ec90c7 0x91e6f3824690fb 0x222605183b90f1d))) (q (q (w 0x147a449c4d90a95 0x16643064931891a 0x12ac5d7817c926b 0x1eaa0bec5570ab2) (w 0x15cc69d493d813a 0x25862428ad892a3 0x14da2e8c3670ba1 0x8e42ed45378732)) (q (w 0x176e3458b8c8473 0x1b1a345c6950701 0x6c470346c78d26 0x1ca6349872892db) (w 0x2cca04ac68f0129 0x1a4c5d1468f93fa 0x1516004854492e7 0x2aea274c69109d1)))) (q (q (q (w 0x1a5449649819052 0x1bc66ca86f08d2b 0x1402022c1d90089 0x21f42f545018a12) (w 0x17be2f78ac28bd7 0x2bfa343c68715a9 0x1a343ec487d8d12 0x10e1ca80428fb3)) (q (w 0x4ca381c38b0e05 0xe2c1b74133835a 0x11f61ca847c86df 0x2c023cbc02b0f2d) (w 0x93c61e46978d2e 0x261e3468dbe925b 0x22f0c5e11561 0xac1c040018d22))) (q (q (w 0x25632380948d23 0x1a524c5c68d1595 0x1a142c046958336 0x1a4e3498b048b03) (w 0x602021c4790085 0xe6423e418189ea 0x11f632385e088f3 0x10222f0c9250309)) (q (w 0x1ea492c14d00a2 0x28c0fb49938126 0xd941b08d3483ef 0x245c3f18438932b) (w 0xd3e1a78c188fc7 0x10ca42ec48d10b9 0x15644dc8bad08de 0x11be0418d828867)))))) (q (q (q (q (q (w 0x2514727824309b5 0x14844cb882e934b 0xea423f49978a5a 0x1dfe507877e88ff) (w 0x26b64a28cef13b5 0x5aa163c2c710cd 0xc24459426184c2 0x2405348679026)) (q (w 0x5b43da49af800a 0x24843ae49b38316 0x1d764f288eb11da 0x241a314c6291119) (w 0x241a4ddc89d05f6 0xbec2ed49bd8d26 0x1f2649987c89387 0x20544698e411d25))) (q (q (w 0x24c46849c791a2 0xf5e01583d69393 0x22d2073c11701cd 0x275e4ff882f06b6) (w 0xa0a4eec3a90975 0x25442dd49df98c2 0xfe465649518b66 0x278e1d488d093c3)) (q (w 0x326a49ac28b1269 0x36ea4f2c4bb17ce 0x152e2a58937088a 0x25f24f3c3670f4d) (w 0x188410649eb82ae 0x27f6207852e93e3 0x11e23bec0eb0ef9 0x2af4235847108f6)))) (q (q (q (w 0x154a238cb4b19b2 0x2a24481447996aa 0x33ac48149ff9136 0x162c2c4886d1186) (w 0x17f42fd85690b0e 0x290e1d48d3e9467 0xb2e09e82cb026d 0x27444488b290fe1)) (q (w 0x294e504895f021e 0x1fc252dc2290cb1 0x25344204a6d8336 0x18c4321872c94eb) (w 0x2f0456b84f903ba 0x17ec6b4472d86ca 0x1a0c4e88a1f030a 0x11ac6af807b12be))) (q (q (w 0x2f0427c802b15b2 0x5042f2825f0b7a 0x96419e81e10682 0x154c21f83650cf6) (w 0x1cb450c85570316 0x2af227cc1db15ae 0xb3464945378a6e 0x234c4de88ec8e5b)) (q (w 0x24e426b8df8937b 0xc244044a198a9a 0xbdc6cf86a094ef 0x4246cb4a8985ea) (w 0x100c20685a89527 0x824102857e952b 0xe7c26383fa9563 0x1a2634487d487f7))))) (q (q (q (q (w 0x226a3eac561115d 0x13644a24ab58ac2 0x20c73586d09577 0x256a368cbd30896) (w 0x310c1cf4ac38452 0xac36f4acb97c6 0x2b6e3a5842c95ab 0x200a56fc3e31425)) (q (w 0x1ffc3394ae38336 0x2ba60cb819b0fce 0xa02576c2f313dd 0x69c4a24aef9a06) (w 0x28c62641a78896 0x55c3408b0095e3 0xac179887f14a2 0x23a4184898895ef))) (q (q (w 0x331c3628903103e 0x10fc23483e312d6 0x4640178d19087a 0x75c154829505e2) (w 0x2734119821f0056 0x190457880a30502 0xbc178498983f6 0x28c290843d0672)) (q (w 0x164a57fc1fb139a 0x337c0cd8621110a 0x21944818801120a 0xe7c24b86c5117e) (w 0xcc19983b51ab2 0x190410f802b05e2 0x17f43628d1c8b27 0x1f0c2c98d19087e)))) (q (q (q (w 0x1b7c2d187270f46 0x80c145821501b6 0x87c01589890e8e 0x28c14089cd0466) (w 0xfb40fd864115e2 0x7ec57b8aff07c6 0xbcc57f42158146 0x66c2c9c3e31602)) (q (w 0xac3ff88f30d8a 0x2bc40fd89cd043e 0x36542c986c48fff 0x87c3ff821511ba) (w 0xac0fd89cd15e2 0x101c12886d8842b 0x81462385938ad6 0x9b453f8055037a))) (q (q (w 0x1a0c3ca86df0dee 0x2ac452e46d98576 0x186430e856d0912 0x87c2d3833d052e) (w 0x299c34189490db2 0xd1458082bb13ea 0x306a2d3c3891246 0x1a042d346d98102)) (q (w 0xcf424489288b4f 0x1b14558821f14ba 0x299c34189490ac2 0xe43fa87ff93ea) (w 0xd1458082bb0de2 0x1a042d389b51246 0x1e540a081570de2 0xe343ff45a78d06)))))))) (q (q (q (q (q (q (q (w 0x16b40978bd10ad6 0xd141a0821f04da 0x1ec58089230576 0x1a0c3ca86df0dee) (w 0x1edc60149298056 0x24a40c586810a3e 0x169c29083e307da 0x13fc4e880110056)) (q (w 0x169e20e821500f6 0x2194400819b0db1 0x1b7c2d388bf11e2 0x169e10a807b0056) (w 0x1bac1a98c291b71 0x1fa4351892306ae 0x21c3fe87f50fd6 0x1bc40c281070102))) (q (q (w 0x1b7c50489d10dee 0x44190802b09fe 0x1a040a085a100f6 0x169c1fb852102ae) (w 0x2fbc33c4215842a 0x2f6c2b987e3066e 0x29c423685b30b76 0x2741fb8cc30a42)) (q (w 0x23ac7438a5e8b4f 0x118456046f1920e 0x251461347b788da 0x3122494c5a30f86) (w 0x46401b813b05e6 0x1ed437889291992 0x1bbc25584ad197e 0x11ac21f87b70c3e)))) (q (q (q (w 0x255c01586df0e4e 0x169c236846117e2 0x2b92230c9b908ce 0x23dc47f8561178e) (w 0x1a0c3ca839d11e6 0x4ec18a8e48873b 0xef408c803709b2 0x146c6a484a9134a)) (q (w 0x13444a185a30fa2 0xac4af8775126e 0xaec1278a32862b 0x31241358aa30bf6) (w 0xcc0f181fb00f6 0x1bc46648119006e 0x1b7c37b87270c82 0x24dc24b85a30f46))) (q (q (w 0x10bc015895f0eea 0xe744ab809d062a 0xac21f846d08d6 0x1eb42fd88ea849f) (w 0x129409b43158056 0xdc65f80f3085f 0x62c3aa87b50232 0xc541ce8957049e)) (q (w 0x11ac01585a30f46 0x169c230843f08da 0x23a45078c12849f 0x2a1c2aa431591d6) (w 0x1f6c1488314873b 0x314341821f0f2a 0x239c47480370d8a 0x14841f1839d0eaa))))) (q (q (q (q (w 0x169c04e802b02ae 0xdc03a44618316 0x67c23087a717e6 0x854127809d0316) (w 0x2d604e80b488c3 0x28cc2d485f50af9 0x1e8c36282230ac2 0x1a0c3ca89490b46)) (q (w 0x2374261881e88cf 0x144c24b8467095b 0x27441a081410aa6 0x119e1f1802b12be) (w 0x119a12bc25304ad 0x2afa233cb0712ca 0x1584572846711fe 0xd040a084ad0aa6))) (q (q (w 0x274455183450576 0xac341879512be 0x2743cb8b0707c6 0xac36f87270706) (w 0x6cc03d82570ac6 0x119e04e80b500ea 0xaa46b283091a41 0x2c04179864105e2)) (q (w 0xa046478d190512 0x6cc015846703f6 0x2d604e80b500ea 0x24f432086251611) (w 0x55c0d8839c88cf 0x169c5f98467016a 0x2d62308215049e 0x34846b38a2910b1)))) (q (q (q (w 0x94c4ec82891d0a 0xbc41a082970552 0x2c0449182f3068a 0xbc06280c100de) (w 0x27d45338031004a 0x190404e843b0056 0x95c57a8aa2818b 0x87c3628c9484a7)) (q (w 0x94c4e682810512 0x2a414b82a913b2 0xac4fa8a67013a 0xa041448c5e84af) (w 0xbc12b8a5705e2 0x190421d8031004a 0x31604e80c5035a 0x31449e86410c49))) (q (q (w 0x169c0ab852107c6 0x2d42308215049e 0x24143108862818b 0x23f43ff439d9206) (w 0xe742b08ae5118a 0x1f443e18315077a 0xaec34187950b46 0x299c03d89d91546)) (q (w 0xce419a89f5139a 0x2d406287ed04ae 0x169c008802b08c2 0x2c1c01283b507da) (w 0xc0028215049e 0xc417882970c82 0x1c1a05ac02f05e6 0x94c19a867b1ab2)))))) (q (q (q (q (q (w 0xc0c52e40c58be6 0x241c5dc86c5060e 0x230447a88df1202 0x26046d9870684a7) (w 0x31412942579052 0x3164af876304ce 0x273414083331ab1 0x62c12b80c500f6)) (q (w 0xaa405a8a2100ea 0x94017864105e2 0xac1d083b50062 0x2c1c1f685a70022) (w 0x85404e824f05e6 0xb1a018c003000a 0xc421d40759372 0x2741278b0707c6))) (q (q (w 0xc60018005042a 0xc401584611601 0x2c0205ac0050006 0xc40158a210f6a) (w 0xd1403040c5816a 0x2e4c2f6893d0ff2 0x154c4dc818b157e 0x3142ac84f90366)) (q (w 0x169c12780310056 0x85405a8bf3000a 0x208a018c0050006 0x67c49040b5832e) (w 0x23aa062c02b0756 0x3160628215833e 0x38cc69b830d05e1 0x94e36c86de849f)))) (q (q (q (w 0x95e454887711dd 0x29a2154cd9915a1 0xc347064315804e 0x255c07980ba873b) (w 0x2f5c037825b0182 0x3cc1da850c877b 0x7e401d85470066 0x1e841ce83bd000e)) (q (w 0x27401b86430f6a 0x464320818b12d6 0xe76254842e83f3 0xf821dec0030e61) (w 0x1d521f0c3b5007a 0x28424541f983f2 0xa1c13d442f8006 0x20ea230c1fb0466))) (q (q (w 0x6443b744678322 0x1e9c36a87b48917 0x2ae2233c4670d02 0x12bc52f44ad83ae) (w 0xc1c3278e80895f 0x17d42c045138606 0x15262d187710a92 0x144a2aac6211299)) (q (w 0x168c3d1855509ce 0x14943468831104e 0x168c3e18d408aab 0x2104310868d0aaa) (w 0x188459e4555906e 0x168c3d185a78a26 0x17b63468831104e 0x138c27385a30f86))))) (q (q (q (q (w 0x17d641b88410d1a 0x17d42d185491455 0x188434688370aaa 0x188453a45499082) (w 0xf242fe45559082 0x20aa1e4c68d0b22 0x1fa436c89d70f66 0x157c2ab818b0366)) (q (w 0x139424c8809145e 0x1f0c2de83c90bda 0x1b7c3e985810f46 0x20f42aa84d10b46) (w 0x20c441388390d0e 0x210431086630d1a 0x19a466f41b38a92 0x168c3d1818b1246))) (q (q (w 0x2cfc2ac43c98d1a 0x1a342d187a30cd2 0x13dc5ca44998792 0x83441e855715ce) (w 0x6cc1e4883b0932 0x6ce42086210a92 0x1f0c0d98a771a81 0x2104310868d0b46)) (q (w 0x83673985b48367 0x36621e4c43f1429 0x1f60c3818300fa 0x3762238c1b108e1) (w 0x356c6a244999116 0x1f92272c23d041a 0xcc45f445498742 0x4dc05881688aab)))) (q (q (q (w 0x174a058c1ad01d6 0x2e6433d440d881a 0xb4013879a8ba7 0x17d622482428bdb) (w 0x1a1e11984f910ad 0x1a4c22484b70855 0x128e5a084a28857 0xbc40eb81db058d)) (q (w 0x1408c81fb0562 0x1bc60fd8094858f 0x1c1e1408ced0875 0xfdc1dc80a30879) (w 0x1c1e383860c8e63 0x32940148bfb14c1 0x27ca014c9d5152e 0xac5048061064a))) (q (q (w 0x18063008bb28edf 0x1ede18484e10001 0x1f961c985e31301 0x2f4a3f6c02b1499) (w 0xf8c57047ff832a 0x50428f84850a42 0x20c64fc8ae49057 0x1562431c9250305)) (q (w 0x19e45d7834502de 0x253430f8621104a 0x2084346881d09a2 0x2af20b7c4f51046) (w 0x20740b784f516c6 0x190c407894082df 0x134441188250d0a 0x209431084f502de))))))) (q (q (q (q (q (q (w 0x5be27a882302de 0x1a160b7881d1969 0x62c041848d0e99 0x2a0c40a843f0aae) (w 0x1a142a9847b0fce 0xa84662416f82de 0x26446a046858962 0xd141a687c3104a)) (q (w 0x1a360158aab0b46 0x19e41a289e70701 0x209430f86df0e4e 0x1f7c4978d410c42) (w 0xac2588cc514f2 0x18fc411816f1042 0x18454c88248dbf 0x1f0c0b985db1a82))) (q (q (w 0x168c34689f30e3a 0x29e436f88130d0a 0x12c431f8cc51046 0x186015816f1042) (w 0x177a0b7c19b10ed 0x1a16150872b16ba 0x1a363f880831121 0x1b7e402808311a5)) (q (w 0x676402819d11d9 0x28244d581471c89 0x155a3a6c9ab1776 0x182219c59f0866) (w 0xe844d8488b81fe 0x23fe2348438918b 0x35ca492c10f0041 0x1b14481488b9116)))) (q (q (q (w 0x10f41f1821f047a 0x24a601583b90146 0x133c38e893310a1 0x55c28c85a30d96) (w 0x23ec1dc843d0f1e 0x2734016802b0146 0x19f448549299252 0x18642de86670c3e)) (q (w 0x1a0c51687950b52 0x2aac01583450fbe 0xef444f82a10ac2 0x10f41f181411206) (w 0xac45983b90146 0x19f61dc80a31402 0x19f633e86431251 0x227a217c42f0481))) (q (q (w 0x38c3c480310a0a 0x141601581410962 0x29c44a58ca51205 0xa0c59281e30742) (w 0x24a601580a100ce 0x1e2433e850511c1 0x325c1a145059252 0x25dc051878902b2)) (q (w 0x1de4690467d8e32 0x2ff41a189f7055a 0x74238cc67d02b2 0x96c5088dcd0146) (w 0x19f44fb83411a42 0x1b2c28247798e32 0x19f412d8d2106be 0x1412494c71916ee))))) (q (q (q (q (w 0x4d405a49458e32 0x1dec3c4802d0046 0xb144a2818b0d96 0x277c33e8d210582) (w 0x1c643bc8929067a 0x20140cd85048583 0x1de45bb82c1050a 0x1c8440242c18e32)) (q (w 0xd143268d550136 0x14161a0802b000a 0x14162828c970f11 0x1f7c5168b5b0c39) (w 0x141411f89030ac2 0xd0c0158a71052e 0x7aa326c23d0a0b 0x19340a0802b0336))) (q (q (w 0x3843c4809b100a 0x386326805f00ee 0x50403b819b0bc1 0x38419e83450c9a) (w 0x3860158805047a 0x17c070809b0481 0xbc444f40e18c9a 0xac1bf840905e6)) (q (w 0x25b457380b08483 0x90436580b512a6 0xd1413b871d13a2 0xcfc1a185a312be) (w 0x124c07280d911c2 0x5644d7851f179e 0x2c601588fb00ee 0x25e04d80970f11)))) (q (q (q (w 0x6740c789eb1081 0x63e40288fb0316 0x158410f89f9025d 0x274459481410a0a) (w 0x384469890312be 0x2c404b818f100a 0xc3468840978056 0x208c15682f10622)) (q (w 0x23ec0878101113e 0x66c1c040b181f6 0x2014015833f068a 0x1c74321842f013e) (w 0x1e2405888e10b46 0x9dc11980a10146 0x31e401580970582 0x10bc2b0812f07c6))) (q (q (w 0x240c05888e10c86 0xb0413b8233043e 0x25c05080a30f12 0x2014177802b01c2) (w 0xac03b8097013e 0x258c31e8922812f 0x17f2058c02b1162 0x168c3d18591088e)) (q (w 0xbf455940e18056 0xac04981ea831f 0x7ae015837c833b 0xeaa120c1010d29) (w 0x65c3f342778056 0x347448042ef8336 0xdf658c88b085fb 0x1cac15082690dc1)))))) (q (q (q (q (q (w 0xac1c143818056 0xeae01589368707 0x1942217c02b0cad 0xac32944478056) (w 0x168e01585fa8b23 0x17e22f0c02b0bed 0xac33645f78056 0x1536015854c8bf3)) (q (w 0x247a1bfc02b06fd 0xac4ed45fb8056 0x193601589f28bfb 0x1f7a328c02b1281) (w 0xac34146538056 0x19b601589ec8caf 0x290233ec02b1411 0xac4a546838056))) (q (q (w 0x1c660158a2e8dc3 0x2712390c02b1285 0xac50647798056 0x1b1601586c48ef7) (w 0x37f23efc02b14fd 0xac62b48e18056 0x19660158658923f 0xe8a491c02b1589)) (q (w 0xac29943a38056 0x24a60158a9c8a67 0x2aaa49bc02b1c6d 0xac03549418056) (w 0x1bce01586f280d7 0x1af2428c02b10a1 0xac60d46bd8056 0x79601581e49287)))) (q (q (q (w 0x1722023c02b008d 0xac39545c98056 0x5e601581788e57 0xe92435c02b10d5) (w 0xac09743a58056 0x224e0158892825f 0x89a3c9c02b0f25 0xac19d42278056)) (q (w 0x251601589a48677 0x26b23bfc02b0efd 0xac2ef494b8056 0xd3e015834e8bbf) (w 0x30fa4afc02b14a5 0xac17f496d8056 0x152e015854a85ff 0x27fa4c4c02b1431))) (q (q (w 0xac12949a58056 0x26ae0158a5a84a7 0x1b62257c02b095d 0xac24c46d98056) (w 0x69e01581a68933 0x2aea251c02b0945 0xac34249ad8056 0xae015874c8d0b)) (q (w 0x5a23a6c9631161 0x75451d4963835a 0x26d63108590935f 0x2a4e2c2f9015d) (w 0x1aaa142c289050a 0xa8432649cd901e 0x19e42f18cdc93ab 0x372a4ecc1df0cf6))))) (q (q (q (q (w 0x233c4edc6570ac2 0x27b637b8ad493cf 0x177a4f9c6e1115d 0x1ac414e85e7057e) (w 0x161c67442bf95aa 0x22bc71a888c8bcf 0x27fe3dd862e93eb 0x2752504c6931121)) (q (w 0x2836410889d05f2 0x6224b6c2a112d9 0x13dc44a4a11811e 0x13444f7887d101e) (w 0x250ac89f105a 0x2d8c4504a19901e 0x13447498a15113a 0x1840d0863f113e))) (q (q (w 0x20b444c8abd09ee 0x22644998a189453 0x2a8a515c89f09a2 0x22743b0894d16ae) (w 0x28544508a2b16c6 0x227c5148895034a 0x285641684d10c7e 0x1a4228bc3930a2d)) (q (w 0x12ae2558679068a 0x28a61f18ab50b51 0x1c9c3ca84ab16fe 0x16f444d8ad50cae) (w 0x14fc50a8b9317be 0x313c55a8a128957 0x22645bf839f07c6 0x28a2509c89b17e6)))) (q (q (q (w 0x1294564851b0b7a 0x226c32b87951426 0x285444c8bf31596 0x1f1c55a80349427) (w 0x285401088970ca6 0x1ccc3c588910c8e 0x225c5098891088a 0x81c293852b111e)) (q (w 0xeac21f889d0956 0xd644c882d09a2 0x81e2de83cd0cf5 0x2dfc55a83e30b52) (w 0x17cc44c8bf1072a 0x195c3ca889b17e6 0x1a9c1ab86ce8957 0x227c34b83070606))) (q (q (w 0x37e45f98acb0956 0xd439484511122 0x223c42488970756 0x20b450a84d11132) (w 0xd641681a507ae 0x20b426881a50bf9 0x2b9c4084035806a 0x227c5c987b71606)) (q (w 0x225450a80211132 0x204441681a1006a 0x28545c98b0315ce 0xf5e44c8035112a) (w 0xf5c55f8b030991 0x285444c8035112a 0x227c40789ee806b 0xd423288a087af))))))))) (q (q (q (q (q (q (q (q (w 0x15dc38c4035905a 0x1d843e184470972 0x2232255c4d10c42 0x32fc44d889d0e1e) (w 0x12ec5ca84850ce6 0x1f4a264c0211132 0x121c39a852f1682 0x13241e384ab097a)) (q (w 0x13dc57380210802 0x22644478849112e 0x1d8c29f803502be 0x1f0c223820909fe) (w 0x13444f786210ec2 0x28f44fe85f88957 0x12ac40744c98c42 0x12ae268864713de))) (q (q (w 0x1ffc0a081131121 0x12141ba87f11656 0x13fc4e88763097a 0x14240108d811022) (w 0x12ac44f84f5157e 0x44e01a84d11132 0x2afc0258bf30d19 0x13d401a889906ea)) (q (w 0xdd46c087f1032a 0x204401a889909ea 0x147c0a084c28957 0x27443b183d3090a) (w 0x227c408802109fe 0x134450c43d38956 0x1fc40ca84ab113e 0x228444c83d308e2)))) (q (q (q (w 0xf4e40880350226 0xf4c28481af1519 0xd444c81131142 0x3dc162833e8227) (w 0xd40ab816b01b2 0x13441eb40d9894a 0x846c0879281ef 0x3dc20a84ee87a7)) (q (w 0xd7c450853b02d2 0x32fc25280d906ce 0xd40ab88991a92 0xd40ab84d107a6) (w 0xd140cf86ce81b3 0x24cc290841502da 0x55c08988951132 0x22821e9c0d9006a))) (q (q (w 0xf7c5fc813515da 0x129424a850d01d6 0x13443c980fb197e 0x8401a81570226) (w 0xf5e1e980d9113e 0x148424a84150f49 0xf5c5de85030a3e 0x22640ab80d907a6)) (q (w 0x253444e40d9806a 0xf4e44f864b09a2 0x114439a84590d21 0xcac309882a87af) (w 0xf7e11283490cb2 0xf7c36d876b0a61 0xf5c44e8a9b1136 0x187c31186211142))))) (q (q (q (q (w 0x10bc2238303060e 0x57c4478849112e 0x1c7444f888d006a 0x1ac43298a2d0f86) (w 0x102c32b879515aa 0x1dc426889390bfa 0x44c44a819f0ec2 0xf7e32586aa87af)) (q (w 0x228438c897b1569 0x1a9c39a8dbb0936 0x22544478849112e 0xd2434844158226) (w 0xc0c18383d3082a 0x16141e583df0ca2 0x17f421f840b07ae 0x1c743b8819f1272))) (q (q (w 0x2254268889f0ec2 0xf4e06c888d0226 0x10fc349860b1139 0x134408988950ab6) (w 0xeae3b883aa87af 0x7ac1efc7610e39 0x68436a8810882b 0x69444a81a30fe2)) (q (w 0x25c20d1c899105a 0x29b40d188991a5a 0x11663a486568347 0x68e0d181971021) (w 0x2ba255c11304c5 0x22340d188a1069a 0x140e08985568987 0x226c55a85bf0439)))) (q (q (q (w 0x1a44446835909ca 0xe0c182830110ea 0x20443f8825302de 0x1e5428181af0362) (w 0x22843b086570e3a 0x68c4478849112e 0x168a0b7c89d14e2 0x1b3c3d1834512ba)) (q (w 0x5bc2a9843f0ec2 0x5be08981a3113a 0x274459481411261 0x1a3402584ff1b02) (w 0x22645418cb51122 0x6bc25587f10346 0x44c2ab816f0226 0x8761f88d4882df))) (q (q (w 0x33a405782d70c31 0x28b43e388af0faa 0x50467b43018ca6 0x12ae15089410c36) (w 0x10442558e1d0601 0x187c6988bff051e 0x2d9c2c28653145a 0x29c45458cb50b2e)) (q (w 0x179433d834504aa 0x197c0ee86311bbe 0x19ec12d860915ae 0x10cc45442558bca) (w 0x18a4057818b034a 0x4ac53d41a5905e 0x1ac40d282a10656 0x18b403d8ad50e12)))))) (q (q (q (q (q (w 0xd1416a8a711906 0x95431c836b06ca 0x1e3433b862e8257 0xbdc36d86a70f76) (w 0x8cc17041a585ea 0xe04113425583aa 0xc06366818685c3 0xd964f08b611095)) (q (w 0xfb401a8381960e 0xfb422f83808823 0x2bcc2234381806a 0x2264277889f1102) (w 0x194c497866309a2 0x19946e18cbe88bf 0xf8c36285a91aea 0x28b4354845f17c2))) (q (q (w 0x2ad42fe865305ce 0x225401a84d10346 0xe04565889b0226 0x10fc2ad43819132) (w 0x68c44e838108bf 0xe06089889509a2 0x225426881a308bd 0x8b41f4445f8226)) (q (w 0x223455a89db0b52 0xd41cf84a5197e 0x2264565889b0b7e 0x1bd439e82e70d52) (w 0x17f4205852508a2 0x107426881a30ab6 0x223c44b8113112a 0x276c5ac85a88957)))) (q (q (q (w 0x1cf42df889b156a 0xf0412e86f5113a 0x198c4478897072a 0x1bd212ec89b1122) (w 0x15f41d383af0552 0x223459b8585156a 0x12ac252889d197e 0x2244565825d073e)) (q (w 0xd44478849112e 0x1f1c2ad840b08be 0x274417386a90ca6 0x2044277802109fe) (w 0x14943318899177a 0x134408988950bfa 0x36041d2425d8346 0x2ef427784d10042))) (q (q (w 0x1da212ec25d1132 0x223c44b89dd090e 0xd40af84d1088a 0x842058113112a) (w 0x2b2a154c89909de 0x97415488911132 0x17f42ad86530ebe 0x68c2688113112a)) (q (w 0x121c25087188553 0xaa455a8769074f 0x57c447889708a2 0x156c2fe840b006a) (w 0x44c44a84d10346 0x97444c84ef0042 0xefe1e583be8553 0x1ba455a83a70ed2))))) (q (q (q (q (w 0x97445082a9113a 0x223c44b84ef0042 0x102c01a815f1132 0x13440d1855b0bfa) (w 0x194c3e38113112a 0x21bc1a782a684bb 0x186422382b50912 0x22044f786fd0e32)) (q (w 0xe9c1df87690e66 0x223c4248897156a 0x17f4205803502be 0x225426881a30ab6) (w 0x28b43e3892f0226 0x227c17389cf0ca6 0xf2c3b442a99136 0x3dc40785fb0fda))) (q (q (w 0xd40af888f112e 0x156c2058653125e 0x134408988950bfa 0x2264499889f0346) (w 0x9741e940f784ba 0x224456582a8869f 0xd3c0d687f10896 0x226407b80210a22)) (q (w 0x13440d1855b006a 0x3de12e8113112a 0x3dc01a83670f0d 0xaa61f186c484bb) (w 0x2e545bf889b1aea 0x228443a839904ba 0xd3e31f825d81ee 0x1fc41f68c0706c9)))) (q (q (q (w 0x1a4c22a843f1122 0xd3c5b1889d0ab6 0x44c44a81a309a2 0x97407b80351142) (w 0x145414883d684bb 0x34c42f1867b06d2 0x22540d18449113a 0xd3e07b80350226)) (q (w 0xe443ab85611749 0x227c49784470796 0x223c20088970ab6 0x17f42928653145a) (w 0x68c26888951102 0x44c07b88470962 0x226c5d38ce686cb 0x1d5c5d2855f06ca))) (q (q (w 0x28b422383cb0722 0x194c2ad8525125e 0x211c44084b10bfa 0x223c44b84d1113e) (w 0x100408988950346 0x28221b2c25d01ee 0x156c21f80f70822 0x44c44a84d10346)) (q (w 0x157c5d38ab4877f 0xf2e1df889d01ee 0xd94323841f1135 0x1aa43298a2d0f8e) (w 0x36b43c583cb05ce 0x224422283910eae 0x156c43a83bf0702 0x13442fe8525112e))))))) (q (q (q (q (q (q (w 0x97408988950346 0xd9644780f70802 0xd941f885d90835 0x224422587f100e2) (w 0x10fc1df889d0702 0xd40d184d10ab6 0x21d407b8113112a 0xfb4495425d84ba)) (q (w 0x145c31f850e86cb 0x3dc1cc83930226 0x10fc59880f68703 0x225426881a30ab6) (w 0x381434843918226 0x227c35c84e91142 0x224444e839109fa 0x1c74225845508a6))) (q (q (w 0x13442fe87610ab6 0x68c4478849112e 0xe4c08988951132 0xe040d687f101ee) (w 0x212a06cc0d9006a 0x1c141c0c15102aa 0x1fc414681ad0266 0x10fc349844b113a)) (q (w 0x4ce26881a30ab6 0xd40998bf31121 0xe641c9850f04ba 0xe46089889501ee) (w 0xd3c352854b1141 0x3f4448868d0112 0x6140c180111112 0x212444b81410702)))) (q (q (q (w 0x97407b8035111e 0x156c1c884fd1022 0x44c44a84d10346 0x13fc4e887610ee2) (w 0x9f410780c281fb 0x2e9c146828f0492 0x1fc444e80710136 0x222444881a70d26)) (q (w 0x20441cc83930006 0x30e0d1855b087e 0x2e9c14682010bd1 0xd94448420f926a) (w 0x68c107889d0d26 0xfb458f8434841f 0x83c3f8844b1122 0x10fc53880fd0186))) (q (q (w 0x13441c884fd0ab6 0x44c44a80350346 0x30e06c825d01ee 0x4cc44883ed0e19) (w 0x145c423825d006a 0x30c2ad843f01ee 0x44c44a84d10346 0x30e17d837e806b)) (q (w 0x147a06cc4ed09fd 0x273c17340f78caa 0x6bc56e883a81fb 0x190418d85570316) (w 0x15d42b8866105e6 0x77c56a872710b2 0x44e4dc81dd03b2 0x16fc2b08b6d0b51))))) (q (q (q (q (w 0x2dd424288f711e6 0x1aa446684bd101a 0x194c17383a50ebe 0x207408189b910b2) (w 0x226408984d10a12 0x77c31f86410042 0xe6c0ee81d90ade 0x24bc17d8b3c8207)) (q (w 0x7640ef8d330ca6 0x44e08188fb03ba 0x287c26a84dd0b4d 0x194c32b894d125e) (w 0x22643218d330da6 0x23ec45e885f0226 0x7740ec88590206 0x11bc214411383be))) (q (q (w 0x23342b7895107c6 0x1d240ef81d903ba 0x258438c41338cae 0x34cc09988f30ac2) (w 0x181c23d880d087e 0x7640ef811311ee 0x15cc2b8839b03ba 0x1c4a081c9b90206)) (q (w 0x10fc2ad86ab05e6 0x15cc2b885750c0e 0x276a089c10311ce 0x256c03d41338b7e) (w 0x23dc09988f30f66 0x22b45e2821f0226 0x1b3c37b8345069a 0x21642b9856f15aa)))) (q (q (q (w 0x77c0ec81dd1372 0x2332089c6411132 0x25441f18b2716ea 0x40c473839b0ade) (w 0x77c4dc86570e92 0x2332107c8f703b2 0x2b941f18449161e 0x23dc10788f30ac2)) (q (w 0x216408188e7072e 0x26e417386a90da6 0x10fc0ee81d903be 0x1a2415d818e841f) (w 0x15042718b3d147a 0xb9c4a6892f139e 0x22f442f8d330ca6 0x7740ec89b910b2))) (q (q (w 0x23dc22888fb03be 0x40c473843f1052 0x163c2c8418f8226 0x2264712825d8946) (w 0x236c27387350c86 0x156c2928529125e 0x34cc5378653135a 0x239c45e885f0aca)) (q (w 0x23ec4dc88590206 0x7740ef81d90226 0x190c0c788988227 0x20a4107418f8226) (w 0x44e089818f087e 0x40e08981030f41 0x1a5a089c3bd0129 0x11542d1418f85f6)))))) (q (q (q (q (q (w 0x77608186d483b3 0x12f20efc19f1335 0x1c94458420f875a 0x1f742358cc884fb) (w 0x12c329875f097a 0x5fc50083bd00f6 0x19040188027062a 0x37c24280fb0242)) (q (w 0x19047424121899a 0x3c21d84bd08d6 0x194c12980770ebe 0x1cdc0e784850096) (w 0x74c0e8871b0376 0x3d607a8c1e8377 0x9fc07a81bb00f5 0x37c07d81210232))) (q (q (w 0x1f3c17740f5899a 0x3a090c7550f4e 0x464245899b17d6 0x3d40cf819b0242) (w 0x267a07ac10301be 0x32b423341218206 0x19c0b441bb87f2 0x2d4c33e405d80ba)) (q (w 0x3d41fc81bb01f6 0x47c06c817e80cf 0x132c1d0848501f6 0x3644c240f580ce) (w 0xbc07a83a1090a 0x3ec06f80670996 0x1c7a07ac64500cf 0x5a6081843707da)))) (q (q (q (w 0x2c2015ca3f0055 0x1e8c15787cb147e 0x167428c876103ae 0x19842c28bf1087a) (w 0x155c25381af0262 0x118c356846908ba 0x3d42848169087e 0x9c0178a010246)) (q (w 0x40c03380df024e 0x1fc471a880082d3 0x300c01541bb8a0e 0x198418b8131055e) (w 0x48c07d81bb0b0a 0x13fc4e881270006 0x29ca015c6530f8e 0x40c330831710fe))) (q (q (w 0x6ec3028a548377 0x48c4b5802b00f6 0x49c013802d0006 0x10f428c841d06da) (w 0x28043778123177a 0x12541ca84830952 0x9c3c78169062a 0x19c06f8127005e)) (q (w 0x334c2ce402b8206 0x295a0ddc0030376 0xe0a123c66b048e 0xbcc09882610f6a) (w 0x33a2098c661062e 0x16143e58901129e 0x6ec03d82470262 0x194c39387a30f8e))))) (q (q (q (q (w 0x11b45f88ad50ec2 0x1bbc1ca84a90056 0x28040168003092a 0x146418a843f02d2) (w 0x1e3c0918bbd087a 0x37c093802f004e 0x242a015c10300ce 0xac07a40679cf2)) (q (w 0x1743da402b899a 0x392c48c405d8316 0x40c2468df481bf 0x48e081847081eb) (w 0x2452093c103073d 0x40c49941318206 0x6ee081897c82d3 0x2af2123c1030d59))) (q (q (w 0x40c55f428f8206 0xc5e0818ae6862b 0x2a006c1030019 0x40c003400b8206) (w 0xc6e08186b6800f 0x13ba1a7c10316cd 0x40c5f843658206 0xe4e08186e88723)) (q (w 0x32d21cbc1031779 0x40c263439b8206 0xefe0818d36873f 0x2faa1e5c1031519) (w 0x40c69643d38206 0xfc60818d1087af 0xeca208c1030a9d 0x40c55643b38206)))) (q (q (q (w 0xf3e08183ce8837 0x157220fc10316a1 0x40c3a344358206 0x117e08187da88bb) (w 0x19ca05cc1030171 0x40c71944638206 0x11c6081895688df 0x1d921bbc10306ed)) (q (w 0x40c3c1447b8206 0x5f6081817c8907 0x2172250c1030a01 0x40c3f144a38206) (w 0xfee08183fa8957 0x14da263c10313d5 0x40c1ba44cb8206 0x13a60818df486eb))) (q (q (w 0x93a276c10315dd 0x40c1bd424f8206 0x13be0818aca86f7 0xa12163c103058d) (w 0x40c61c42858206 0x40e08187c88a03 0x1aaa281c9af142d 0xd144bc450785b6)) (q (w 0xe34552450d8186 0x1aaa175c2eb0716 0xa343fa850f8336 0x8f43d986010c1a) (w 0x29c416a82eb1146 0xbae17588a28a23 0xa445b8459084d 0xe241c387b30c06)))))))) (q (q (q (q (q (q (w 0x1444175843f14e2 0x252432b402985aa 0x21e40f6858305d7 0xa61c683870052) (w 0xb6c288c63f151d 0x230c32987c70b06 0xb6e1c6838705f6 0x16a2014c029075a)) (q (w 0x1e542be84270792 0x194c32b87c70e92 0x22fc1c68389070e 0x6ac1c143ad8052) (w 0x2b54393875f05b6 0x11a445d846d0fea 0x1f1c2be85850c0e 0x16a42de83870ca6))) (q (q (w 0x22fc1c686570f2a 0xeb445b83890052 0x6ae12587728053 0x187446182dd0a21) (w 0x1f1c5168b190b06 0xe341c386530ebe 0xa601488c10716 0x2a4216dc34b1d05)) (q (w 0x3ec01581830282 0xa4321888e8713 0x12ec3248910875b 0x1c6432987630f8e) (w 0x22e432088c309fe 0xe2c1c68387075a 0xf92014c029111e 0xe1e0fd823f18ca)))) (q (q (q (w 0x19d457d8cf51a99 0x148432186ef092a 0x182a1c5c0050a3e 0xbbc0c2438d886a) (w 0xe0a1d6c0770136 0x22c21e4c185123a 0x288c19e43e581b6 0xfdc29e8dd48a23)) (q (w 0x11042a6451796ea 0x10a43a183aa8a4b 0x14de1fb8a808757 0x5762908b6102b9) (w 0x1dc42a8c1f1325 0x14f60498d6c8a77 0x264a2a0ca85024d 0x1dc0e288550f36))) (q (q (w 0x32244fb845c8a9f 0xbba2aec23d0416 0x15963d3855f8246 0x3022077c48f01dd) (w 0xf8c5b0448f88da 0x201a2b7c561025e 0x6640ca88ef0246 0x684435418d831a)) (q (w 0x1a2c4dd80ae832b 0x1c920ccc7610e3a 0x250a0d0c8d1127e 0x9bc0de8507112e) (w 0x268c56a891f0126 0x684283c0290cae 0x24404586988343 0x2914483408b8052))))) (q (q (q (q (w 0x291444e4091913a 0x15ce0cb88208ae3 0x16342be83c5088d 0x111e5cc8b86878b) (w 0x70e0de81c31c3d 0x2d122bac9d109fd 0xda43c845778052 0x1dc0a0855c8b1b)) (q (w 0x327a2d3c4090f82 0x23aa2ecc007077e 0x178e571819f07ae 0x17a60a881590161) (w 0x156a2fdc0db14ad 0x147a306c33b0846 0x18c607286138bd2 0x1a8a324c9bb15a5))) (q (q (w 0x2c8c17282bd03e2 0x272215ec029021e 0xab42fd4651944a 0x190403545fb8012) (w 0x199c33f89088cbf 0x187c1f185ad0b7a 0x184c24285df0a42 0x1dec32b83450f2a)) (q (w 0xa842f489011c72 0x199e6e7807b1162 0xb9c53385610c39 0x17a45128901090a) (w 0x33840cd86ce8ce7 0x8b419186e10032 0xf9453986c503c6 0x21a406480090bf6)))) (q (q (q (w 0x28944808267083a 0x1dc33983e30bd2 0x87c36246778052 0xa8445883430d13) (w 0xf8c3398677113a 0x17a4512890101ca 0x1a2233bc5e90a42 0x22c4290834307c6)) (q (w 0x289448080e50542 0x10ea344c6730bd2 0x6141d08ae308e2 0x78c19489d10dc2) (w 0xf94539856f09fe 0x19cc344889d01b6 0x12440048a251202 0x6122b7c6770bd2))) (q (q (w 0x27443ca8a671056 0x158427f865705ce 0x19cc6e789008ce7 0x27c33b83e515c6) (w 0x2b8c02546738ade 0x43c2b7809f0cee 0x124c46f8673113a 0x17a451289e88adf)) (q (w 0x35a403d46738ade 0x27b44b446778ade 0x289403d89010d13 0x19cc458856f0bd2) (w 0x1ac47546778cee 0x1405886411692 0x19cc248867708e2 0x19dc333889c8cef)))))) (q (q (q (q (q (w 0x15be30986730ade 0x298a2b9c5e30ae5 0xf8c50d45e381ca 0x13fc3a588df0a42) (w 0x124c422807b1392 0x199e2f4856f0c26 0x227408789e30981 0x237c24286670bf6)) (q (w 0x13fc3b186130926 0x17ee31885e90ade 0x177a309c5611201 0x1a8c58b466796b6) (w 0x52c04786150ce7 0x36426f84e11292 0xe9432b867d0096 0x234447a886913c6))) (q (q (w 0x19ca33bc0290202 0x25240a5808f0c22 0x36433384df09c2 0xe9432b867d0096) (w 0x21a406489e30cee 0x15bc46885e911ea 0x237c08085fb1162 0x137e0148821032e)) (q (w 0x17a405881af0375 0x1c8226fc4df0bf6 0x6a422083a91416 0x52c047860d0d4a) (w 0x13fc3a5867d0096 0x3240cf84e18052 0x23ac46888f510d2 0x17ec458856f09be)))) (q (q (q (w 0x2272308c8df021e 0x137c47586110cbe 0x184632184df800a 0x227441080ff1419) (w 0x39c07580b081ff 0x22c42f4861101fe 0x137c24986310bf6 0x4860d7812081ff)) (q (w 0x1f8226fc02914b9 0xa434f45e98052 0x18c601486a28c23 0x1da232fc0290d49) (w 0xa439946678052 0x19de01486f48ce7 0x1b7234fc0290e69 0xa434c46a38052))) (q (q (w 0x1a76014869c8d33 0x2ea2352c02913f5 0xa429746ad8052 0x1ade0148ab28a5f) (w 0x8ba35cc0291105 0xa4614422f8052 0x1b4e014886e8d9b 0x364236ac0291a8d)) (q (w 0xa46dd46dd8052 0x1bd60148ab68dd3 0x3662382c0291bd1 0xa46fc470d8052) (w 0x536014814c8e27 0x250a38dc02916dd 0xa4315471f8052 0x79601481e48c57))))) (q (q (q (q (w 0x2120bcc02902f1 0xa414c40858052 0xde601483788533 0x33820d4c0290351) (w 0xa42a547298052 0x1cce01489888a97 0x144a129c02904a5 0xa436c45138052)) (q (w 0x126601484988db3 0x1f237dc0290df5 0xa4431407d8052 0x1cde0148e048e6b) (w 0x1d62014c0290991 0x19043fc44c98142 0x1a44193826c8e7b 0x1c9c37b8327830a))) (q (q (w 0x1d1e27f8ad513a2 0xfe425880e30a41 0x25ac57486808eaf 0x47c3ab89268ecb) (w 0x1d5e0a38658823f 0x1da634081dd0f4d 0xc08f80651675 0x1961fc85210142)) (q (w 0x227444a86c70fe1 0x22bc4e189028143 0xcc23b5c9051136 0x1ea4370477394e2) (w 0x13fc4e880391002 0x10f447f8e1d0742 0x50408f83f90b36 0x1dcc439805f02aa)))) (q (w 0xfa21fcc06500f6 0x330409787410b82 0x22746ba888d0cbe 0x41c4248ab51136) (w 0x166e17386a9021e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1139477232084254752),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,940906972121243738287561424925),(16,14362787926),(20,7707625170971151930717703263191068),(21,14161666199),(24,963884132261617799),(26,14564114486),(28,1288055334098911249),(29,6752269527285920596103),(33,72845750544066088493457553),(34,1121512319182250137),(35,11142887365100169453582),(36,455612715245090992391564951686),(37,2147663886),(46,1008917926894460961),(48,123709487775768),(50,13892968587),(51,9298276029016866521177),(53,1117024661265236065),(58,139100234809512),(61,1425454),(62,117578587760863920963895313),(63,9335174030109963845837),(66,123623216840922668328001550),(69,14351922699557398528015),(72,1117024661197946912),(74,100614307520609),(75,1116995523670302840),(76,8633923006042299809964),(80,871582331471045670604538036256),(85,139104932561077),(86,12987016787981905813536),(87,4026990624),(88,131953878859888),(89,76171219020335034714685615),(90,136349643374625),(91,1504317179809054734),(92,6973711529761297465501),(93,7711585796857854591121),(97,1441218405239021600),(98,1117024664016257057),(107,1139547611097399503),(108,47834259308566),(109,1080966727188471920),(110,103366643605651),(111,91283197593862228012294161),(112,66528037429321),(113,117661636976779),(115,64987511238522682488291475),(116,10183021592041931055122),(119,64987621918987124745617555),(122,1013428677844295887),(123,100067639189658),(124,24830951459),(126,381),(127,16107331696),(129,64987289796530653948436616),(137,70729798237272470224576609),(143,13893034123),(144,123708950945945),(145,123709487816849),(146,13577366650333038239821),(147,14228750536),(149,139104395567159),(151,58830449360938),(152,119311240405195),(153,68727060914218),(161,157240564908046),(166,17530678889124769464139782),(174,111063157932170),(180,119311441690777),(183,123707273224246),(188,17780452833154253255857309269333590034),(190,139104664428704),(191,14362820694),(192,1139539913442271447),(193,157232310468630),(194,157232310468622),(195,157232310435854),(196,157231907782670),(198,1135025311919120409),(199,66526963490848),(201,467997858884264306003884032134),(202,1441184320109912089),(204,1117024661197520928),(206,43433863675930),(208,9150666037732418379808),(209,12214255649),(210,503677388511116231226955227608861504798754),(211,436897547668365329),(212,15052993577442018517068),(213,2150183024433192946639856491315210),(217,1116978477884383260),(221,15100805274),(225,196818420490275),(226,91819019944070),(227,94018043199622),(228,98416089710726),(229,124804368777350),(230,14905419600110310195234),(231,92918531571846),(232,95117554827398),(233,99515601338502),(236,1657386792527863825),(238,15100747921),(239,1008886590141939745),(240,136355885244595),(242,1072086299343593208310046801934),(244,226507515756569),(245,21475328056),(249,10846928735012546469894),(251,932341891634372743),(252,1008920128266493985),(254,1396182408629755942),(255,1085481321395208337),(256,100066833784966),(259,16979435552),(261,1058448728514699406),(262,9298240006267967348906),(263,48384350765078),(266,131956428636193),(267,1139543212648169641),(270,129206375112861),(275,1745010702),(279,17531121683048928624328710),(280,10994736881380184383498),(284,1085496717980688557),(287,129207784300683),(288,4169356017260407496721),(289,563003285104230429),(290,128654538801323),(291,123709286916303),(292,1053944578930204810),(295,3793263735438554786575352534868118),(297,450385803542265873),(298,842273197689004205),(299,1135030263882711072),(302,67964407780036381137769967234001944608),(304,76169189635252962353954964),(305,123709554925713),(306,138554573168781),(315,7584153680),(316,788223404620783751),(318,1080966169043075104),(319,824242854582894678),(322,810745251450986635),(327,123709622509772),(329,1085463728806281351),(332,3689704631551756877856),(335,6510051384),(339,11289668611578937106450),(340,13623975978),(343,100067639189650),(344,56221839838157080735432850),(350,6287836681397376554078439800455178),(351,481930244065239087),(352,9150517408498885935224),(355,76471421108183663748784263),(357,7969808679346279465096),(360,9298240006262598221958),(365,172627285393437),(368,265742617738952726),(371,416),(373,359),(374,842273747042099354),(375,10201727009),(382,1117024664687558761),(383,544999332492271641),(384,3247018815222586720270),(393,1085481322938507406),(394,136904298930380),(395,123709622419609),(396,15839617194),(397,76171514199766512648708300),(403,96725208690652786721030158),(407,3959685149),(408,129207784562827),(413,48384350666774),(423,1139547610761756872),(424,175930249535544),(430,1139540460647653546),(434,136903762043084),(438,1139547611097399374),(439,247614305056154502556540813318),(442,136904298438801),(443,1139543212648177871),(444,297135835857889432578000748568),(445,136905372737696),(446,108207716130400749442613306),(447,175925887434784),(448,819741454247182390),(449,21475295264),(450,3691372558),(451,8670987630975894544551),(452,1288158699936997408),(453,42041703702138125102628973098948575367),(454,1085497266796888209),(456,9335174029561348849864),(457,1139543212648243404),(459,136903761952921),(461,132506252411092),(462,7859263322892843270280),(463,132505379938511),(465,3579060206902842753046),(466,48384350740502),(467,53882311598165),(469,29319698112943136232964110),(470,10552325823669134745626),(472,12027664488512367419398),(473,968390482010366106),(478,8634008573885799587975),(479,842273747646120104),(482,13873563898624420364361),(484,30788473274382),(485,1139547060267384985),(486,1548320),(487,9335174030111238922385),(489,1013423726149181585),(490,128107467563142),(491,123705595469969),(492,1139543212648112304),(493,16980476085),(495,321),(496,70125667467950870095929479),(498,1080964527627829306),(500,1486230763086635018),(501,1486246156249423882),(503,123709554925721),(504,98967590625448),(506,1062978718434410635),(508,16174932107),(509,9187564032779678744752),(511,1053957225595887754),(516,1288077325875019790),(518,2515288693821595278891962281033762),(520,9335169526510000931016),(522,491576),(523,1414190210337841178),(524,1139514620849135674),(525,1013429227600077003),(527,1121498023584948377),(531,1504246261309063238),(532,1504246261309063182),(533,826978101976098343806891646990),(534,1504245711217672206),(535,1693419987324829752),(537,139104395993248),(538,132505379938449),(547,9335169510566679634091),(550,9335137998015013806255),(556,335),(558,810744151738220686),(559,842273747042107549),(560,8892172917275381571719),(561,132506251927705),(562,1024029),(563,1277985),(567,98967926169768),(568,116562259992721),(569,72845344589573134576918664),(571,96768768532615),(572,1121528813467599055),(573,9335174030111171772494),(574,1135039055613591608),(575,1504313881811083278),(577,72844680538322124993282214),(581,702641815480746017),(583,1085485721588998279),(588,53171148218447224378777976373453725702),(590,2373289537630070031098943830769682),(592,1139539913442271385),(593,1085491219684548812),(597,1067469673812541582),(598,131953543487632),(599,544997683829014560),(601,1139544862251368657),(602,76473708756678421285077164),(605,1540279456911474758),(606,1540279456911474710),(607,1540279456911376406),(608,1540278906820018198),(609,1135009372893020214),(611,123707608793245),(612,72543186917134474973069424),(613,8892389116998886039767),(621,7895909108658951888924),(623,264949393471234821048244518918),(624,2028481147029839834080958077911058),(626,9298240006267967332527),(628,123709555376335),(629,12322861938235892965390),(630,74962293209700666021634190),(631,129207180583116),(633,115461204443282),(636,1139534413333717165),(639,428),(640,626446022704158281875865084041),(641,76171477306278363417411756),(642,9150427329908933083256),(643,100060860112928),(645,113260167282721),(646,96723400707168341942788128),(647,458769),(648,56524034390564292112203926),(649,7464236255727811469451055304482850),(650,819754099772031030),(651,9298240006267967496327),(658,12986944727638216384544),(663,30226687684108831536250908),(665,7140032177226189398194071995605024),(666,12987052816778052313120),(667,129207046365326),(668,824256598410469415),(669,927821796849270799),(670,927841581950885903),(672,118211191849160),(673,123709018054809),(674,76473192009125538680750227),(675,65288746528717261354746001),(676,5534662808035803062311),(677,1010265462141132823407404638240),(678,1585320401323032608),(679,71031992803171236278485007),(680,8302012231950074986657),(682,1058470171139063982),(685,53332220182560),(686,1058448728514576526),(687,1013428124195684385),(689,936862535436583047),(690,123709487775777),(695,131955288072304),(696,1080963974248136736),(697,131951932342305),(698,287),(699,2028456387322359838346022978994186),(701,14564376778),(704,68727597793372),(710,1139510222064345228),(712,1693419988130267192),(713,269894505384981744420605149194),(714,108816532174566936275124262),(717,39881586417963434627032118791598325766),(718,131957033337000),(719,132506252337312),(721,202317723697232),(723,86446866914429972905386016),(731,1008909130801438753),(740,175925820325917),(744,139100771729565),(745,1139523969047036075),(746,13429788193594314162220),(748,76471457997162163891142791),(749,1441220604195176480),(751,7785300018),(752,1657386792527921232),(753,12550824083),(755,1612355194636296230),(756,14942407690241203429452),(757,8855504637148823773366),(758,1058448728514551943),(759,931007081019907730490600063032),(760,968367938397724810),(762,4612194978516896579613),(763,202317723697256),(764,1711436585663037500),(765,131953945895024),(766,53332488683552),(767,199018785882147),(768,8892398124745010569386),(774,29319698144468330805903375),(775,111611974123661),(776,1787947744971800582),(777,131957099724899),(786,76171477306278364961136840),(787,128653330300961),(788,1116994974383554617),(789,309521583996802982460778831906),(790,76473708761182573218447534),(791,112443752373287389384572978),(792,1823976541990764550),(796,1139547061341356205),(797,626472622134714151108481548432),(798,131951865233441),(804,9298276037810811961432),(806,30790016974870),(808,8855495585962928758799),(809,420),(810,116010692018355),(811,424),(812,32989308600346),(813,1288072927291588630),(815,1841990940500246534),(819,37480390175749196260900892),(821,842273197286178962),(822,32438948806682),(823,12322934001327489499150),(824,1711436585126035516),(825,1824012830304206920),(827,1747451636638908488),(830,2147696662),(832,10470162465),(833,270241818984316942),(834,63775634284586),(835,1139534413333651629),(836,58827831894030),(837,175929444237344),(838,927841588460568591),(839,14094532747),(840,21475328032),(841,508960090113040416),(842,508950192360439825),(843,6510018592),(844,1751918947952836614),(845,963884133267914886),(846,1769933346462318598),(847,1837523629186318408),(848,14315123789751604543522),(849,1769969634775760968),(850,1012735900393213761052850970642),(851,15089887040847405711394),(852,3416427),(853,458784),(854,846851936088239530346862444578),(855,1134986279256711183),(856,3547451),(857,233649375363086),(858,65289410557456870878118033),(859,309519165997517732022256468002),(860,1842004685469474822),(861,1085485721589465289),(862,68008940267284168001929271),(864,118477903405421912725274630),(865,1085468127255675049),(866,7181254698),(867,12987016787981905428497),(869,136349911810081),(870,30225064163442769520640010),(871,491552),(872,3579060206900091207697),(873,36573880237942165171699746),(874,1841990941238583302),(875,14499591230488700059682),(876,15975330753636013965329),(877,14794739135668052885538),(878,50180385232885341931806602774471393286),(879,1117005966950203407),(880,7181221926),(882,3186987),(884,15053106169082507141192),(886,1666400589724794930),(887,134704537428114),(888,824254950284402785),(889,30239724224526),(890,1823983689890152463),(891,3547439),(892,3186995),(893,143617366974359995321851920390),(895,5608467799828595679289),(896,15101263905),(897,2028471242300489109506482273075206),(898,1751930493898776586),(899,72845455409661261185933454),(900,3547447),(902,1751932692922064902),(903,563013732679901243),(904,1116992773615460380),(905,15052993577442286829597),(906,307042983687456028022492430370),(907,118211325395022),(908,7785431122),(909,23878424912839258813906959),(911,15975330753636013965326),(912,53332488618016),(913,123159127375905),(914,7583760416),(915,3547457),(916,193132550029904561722414415878),(917,32439284351002),(918,16980058293),(919,3285353),(920,1058464123825021063),(921,1010265461218782103424949551133),(922,47521665562563928693284526450299518982),(923,309515236545922659105659748386),(926,9335029892379953258648),(929,3383631),(930,28723617905),(931,32438747398158),(932,3481935),(933,3514703),(934,1080966175620202557),(935,128657893703713),(938,15033630753),(939,32989308600349),(940,1080944184179867760),(941,175930249535520),(942,113648177709822770445975648),(943,3449175),(944,413),(945,3514711),(946,16174415905),(947,59485386977856219074107836744107081762),(948,15100772385),(949,792357796619918102712984354848),(951,265743168031686678),(953,15772278923),(954,3514721),(955,6973707030560253272199),(956,32989308665882),(958,56826413324833400894414988),(959,1053965465087115302),(960,13355924648406880313355),(964,1116972981198831736),(969,84668301631510),(970,3481963),(971,11807051246232075632672),(973,1058448728514674830),(978,5903665253401217884300),(979,10470228001),(980,819734300173066256),(981,1085481323139809415),(982,9298240005718076661856),(983,1080987069696835665),(984,118211392684171),(985,1062978719843836079),(986,15033663521),(992,1288077325875019802),(994,113259898847265),(995,3449191),(997,202317723664464),(998,202318260609104),(1001,68727597662268),(1002,128655343509562),(1003,111834936401174399147425842),(1004,8121098320),(1007,3154460710),(1010,1139547061341520077),(1015,6936818045462168944774),(1031,136351656902713),(1035,1540347076943732806),(1045,13652220976440625553435),(1048,13356136332435391340642),(1050,139100436193426),(1058,1058448728716075162),(1061,819735405792378934),(1063,837749804301860922),(1064,1441288232415461408),(1067,1139513522277163178),(1072,563016481458978920),(1075,1116994972370288697),(1081,13892796555),(1083,8389091360),(1085,132506923409578),(1086,563003285641101341),(1088,1116992771535577142),(1090,1441220608355901472),(1091,138548935098401),(1092,968387733096882311),(1093,123705259122711),(1097,12987052816778924843040),(1107,896344759624742151614636867626),(1122,936862531476611143),(1136,206716307021912),(1151,1085491219147604110),(1158,13429788191944845393964),(1159,12322934001327489499206),(1161,24025825315),(1163,113813011112078),(1164,166029410254865),(1165,3383583),(1166,2629919),(1167,43433863675926),(1168,1117015860474355808),(1169,175925551767584),(1170,117659958435863),(1171,12483747926),(1172,871584748658467005220858331168),(1174,901317066687058524539648827424),(1176,14430150810),(1178,1121528812326477993),(1179,113648177709801875295387704),(1180,193520556769360),(1181,1693419988130340952),(1182,1085481323139833991),(1183,1117005969499996217),(1184,32989308706842),(1186,76170222544830296958304288),(1187,157235464585233),(1188,3481959),(1189,76169927396920719559032864),(1190,66528239034456),(1191,1080963973643624487),(1193,136354475212833),(1194,13429788193594314154028),(1196,3547423),(1197,166029947166762),(1199,7600878292671192629274),(1201,5792971277609987088524),(1202,114363101986887),(1203,68727060914256),(1205,15033565217),(1206,481917599413035034),(1207,15200662114420499546144),(1209,1855545175393804320),(1210,134702658117778),(1211,96218677321870),(1212,139104396075196),(1215,1139543212648317130),(1216,1117025214578426056),(1217,1139513522008596634),(1219,931042135330241528719900909624),(1221,66528037503032),(1222,2951834876849175216142),(1223,3449143),(1224,16980082805),(1226,1139535512979595432),(1227,61057616682885269330567226),(1228,1134987379708313724),(1229,1008886590141939808),(1230,594245071879327059109264850984),(1232,13893214362),(1233,3481903),(1234,11807033228536776048672),(1235,5030631860934444735308793803636880),(1236,1135043459364593742),(1237,481918149437284378),(1238,544988887064903712),(1240,936862535235256395),(1241,1008909680959914017),(1242,1693422187489067064),(1243,8388870173),(1245,1117024661197946937),(1246,74962256262181963698995232),(1247,8634040110628264575147),(1248,72543851175597252340236432),(1250,32989040082969),(1251,74962256181087482048790560),(1252,1080977167783157775),(1253,1396148323769171990),(1254,136351656902688),(1256,3514655),(1257,1117015865104793657),(1258,32439351566358),(1259,138550948626493),(1260,1139543210299195573),(1261,7248633898),(1262,1540279456911474767),(1263,7637758287067730985106),(1265,1080977167783485511),(1266,12618500788002036047954),(1267,1053955569750753322),(1271,68727597629496),(1272,563016481458970684),(1273,1053944572084174886),(1274,108207494769505400435195951),(1275,102816485294234),(1276,1261643),(1279,120906233110589793607516210),(1280,129206509420686),(1281,1666395639304904723),(1282,1135035759427665981),(1283,1612355194635993126),(1285,1504253408134668358),(1287,128657893646432),(1288,1288072925882269703),(1291,76171477306278362813399208),(1294,132505715417264),(1296,139102583742621),(1298,15772278938),(1299,68723436568618),(1302,3449203),(1304,1612342547366469679),(1306,123708950970513),(1307,1117021357562339383),(1308,1288059731944095769),(1313,13208413754460539117647),(1314,8120623136),(1315,828762947891413043),(1316,968387732895285383),(1317,65289669010057027776749704),(1319,1135037413930401964),(1320,102816753819802),(1323,8633918497494601515146),(1324,15101141152),(1329,14094393491),(1330,14429937811),(1331,3416435),(1333,1666400589724663858),(1335,544988887400448032),(1336,227),(1337,8633913992245169733770),(1341,9150639005139001606187),(1342,1630361895557636173),(1345,132506252411087),(1348,7870322672225898957079418149060642),(1349,1139543212648317098),(1352,129206710821018),(1353,11437373171306787553299),(1354,1630361895557537869),(1356,16979501117),(1357,139104597450987),(1359,139104932765884),(1360,16710811702),(1361,7583793184),(1363,139100771664029),(1364,118211057508499),(1367,1657393389933256784),(1368,196819158507561),(1370,128655075074102),(1376,1139544862251368652),(1377,1360145915297849391),(1379,16980475965),(1382,15772262554),(1383,819734300642893839),(1384,1288077324331466777),(1386,432),(1388,128656954998988),(1389,1932087675817869326),(1391,1630433370859987042),(1392,916185040805901156987932467227),(1393,131951059927073),(1394,13356005721448725102666),(1397,134702725243050),(1404,13577312604388730871887),(1406,1139544856949137563),(1409,15906554061),(1411,114363102478471),(1413,15101198369),(1415,963884683359764680),(1417,1085463728873414798),(1418,130307229155533),(1420,1612355194636222534),(1424,891425031574052343069222174790),(1425,1396163716999209010),(1427,12322934001328026411082),(1428,1288072926284955665),(1430,9335174029561348923596),(1431,936862535503691847),(1432,117661704511693),(1436,886441239347352598669689995362),(1437,819751350858530950),(1438,1693419988130340920),(1440,15089999657227509891106),(1441,1053955576193826954),(1445,123708816728209),(1449,1654811),(1454,679963),(1456,1654931),(1457,139104865886413),(1465,139102516641946),(1467,792729753094414482),(1468,1053959974777635020),(1471,14363033802),(1474,139104396075189),(1475,139104865845460),(1477,1612355193629237289),(1480,139104865648749),(1482,15772336333),(1483,1139543212782403790),(1484,130305953980587),(1486,1378133375638200343),(1488,1139547061341741268),(1491,132506923581645),(1493,62266395117725985734262918),(1496,1441220608355950633),(1498,1085463728604979342),(1500,188022327394323),(1503,14094147731),(1505,139104932552885),(1506,846779546498138282),(1509,247605539200129040543652315146),(1510,16711844042),(1511,12550594707),(1513,1288072926284922897),(1514,15906521293),(1517,9298240006267967553743),(1522,14564368538),(1526,112443752373287389384835154),(1527,134705946730703),(1529,14362992845),(1530,9335169523761154588851),(1534,103366643761299),(1536,247614002861602096447494873094),(1543,134702389682322),(1544,1117025214578155693),(1550,842273197621723275),(1551,788210208669253766),(1553,1396148323836420134),(1554,129207784562858),(1558,909790900363083818),(1559,11031603344631304355874),(1561,1288061931168702478),(1562,29922832695026112912244742),(1563,1360118426701742121),(1568,9298244509316563935374),(1572,175929444204576),(1573,119311374540934),(1575,1121528814205796553),(1576,129207784546474),(1577,113259361722383),(1578,1504250109666910222),(1580,1008906378531954727),(1581,1135030261869445181),(1582,927843788289327131),(1587,1504317179809054790),(1589,837768498281513018),(1592,56826413423925238221193362),(1593,842269349062525062),(1595,9298244509318241452204),(1597,102816753819818),(1598,101716571013289),(1600,6862977020473640075402),(1601,1139547061341249709),(1602,1139539913509134509),(1603,1139539913509036205),(1604,842269349196808334),(1605,1121528812259319953),(1606,9150593952648576835612),(1612,136355146301539),(1615,1139513522210095274),(1618,1058470170803527855),(1622,13557276811),(1623,15771869323),(1625,1139547610761617589),(1627,1139544862318485692),(1629,139104932954293),(1630,824254950418817166),(1631,14094393501),(1632,13355929156955920621615),(1633,129206576603278),(1639,8634085150470546735193),(1640,1085491219280551951),(1642,9298280541963685331113),(1645,927841582420713487),(1647,202318260609132),(1649,102265051635847),(1652,196819762872358),(1658,130305752514731),(1659,13557252179),(1661,7261699395935256994046592273661991),(1662,247606446115881703097323814922),(1667,14094123083),(1668,138554169589859),(1669,1135043453861634153),(1671,936862535235526801),(1674,2028374673607142817089751238328326),(1680,1116991675178483832),(1687,8634040110076361064586),(1692,1135039055613829232),(1697,111063292403859),(1700,13557522589),(1704,846779546699481258),(1705,76473708756678421285118124),(1709,9298240006267967250602),(1711,842269899086971035),(1712,1139513522210095258),(1714,810742502202212376),(1715,1053941280395296874),(1717,927840490828922958),(1718,927841584031326247),(1722,8633913996085943459883),(1724,1008905284121591904),(1727,963872585039691799),(1728,117659959230487),(1734,9335169526509195460789),(1735,1396163716999208998),(1738,14362001441),(1742,1008919572671488015),(1749,123709421117645),(1751,932356183070220359),(1756,91284894117785883076034598),(1760,129206576603151),(1762,1058460275534323857),(1767,15772278931),(1769,932345739992227975),(1770,129206576603271),(1773,1085496717913743495),(1781,1139543212648169648),(1782,1135039057962598461),(1783,64684246671374755394920582),(1787,132506251952273),(1796,9334831712004035788945),(1797,7859033637662647066764),(1799,9334867740801054752921),(1800,1085481323140030609),(1801,8264983604474263158880),(1812,75263491412736369298186390),(1816,15771754635),(1818,1612347497450496047),(1820,8855491099955487432747),(1822,837755302261776400),(1823,1058457524204880006),(1827,9298275989428407902297),(1829,9298212957725321977899),(1831,9298122867041077305433),(1832,9298240005716868702286),(1841,114852565094405883485233181),(1842,8670987639219748421766),(1850,842273747645841542),(1851,8265105217604838694970),(1853,15052930516600733884422),(1859,9150666047630171045977),(1860,9150593984536695742522),(1862,8633913992243559088167)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2500204 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e439805f0f61 0x197c2c48e7b0dc1 0x22c442689f503da 0x17c010474192da) (w 0x27440c280150b36 0x13c20e84ff0cfa 0xfe4032807b0282 0x47c439815b0ee6)) (q (w 0x38e071887280bf 0x1d042cdc2a305c9 0x89c457808d03da 0x1f1c56a870905c2) (w 0x5dc02342278ca6 0x1bdc07184b1044e 0xfe402f81a315aa 0x47c027841d0ee6))) (q (q (w 0x56c0a0806500f6 0x43c33e404f90e6 0x13c6e78e6480bf 0x1965b0804f0396) (w 0x21c447e81791209 0x135c269866681c7 0x1d2439089391416 0x47e3b087710cae)) (q (w 0x155a0e5c19f11dd 0x634412822789ee 0x33a20c6c18b0396 0x116462a42e185d6) (w 0x238c22580a90d5e 0xbae50581a88153 0xfe61e1840b0e05 0x23c38686d50e35)))) (q (q (q (w 0x19dc2ba81870306 0x10040cf83a30d3e 0x23f4284839711de 0xe8e244848710e2) (w 0x12c19d80890aed 0x134443888fd0802 0x100646a8489090e 0x134422cc60d0095)) (q (w 0x83a243c19711aa 0x121c47783150802 0x83e2688825032e 0x23bc0cf860d0601) (w 0x235410785090746 0x78c370420f89a2 0x161c4c388248603 0xe0c20a80b5032e))) (q (q (w 0x1d843e187a30e3a 0xd6418386a08747 0x1c7444286cf0d56 0x26c5da44018ec2) (w 0xf946bf8694882b 0x20921f2c8a50fe6 0x235440389090482 0x31f410f83e5144e)) (q (w 0x906179817f063e 0x2ba243cd5b04f5 0x9041d683e5064a 0x28c003831105de) (w 0x26c1798ad512b2 0xf942ed88068483 0x904186850f05de 0x26c0fd8487046a))))) (q (q (q (q (w 0xbcc05187610e3a 0xc4452c89a6846b 0x1cb431d800702ca 0x8d41c58c8719c6) (w 0x29c432080a30136 0xeb20b2c1fb0c86 0x13cc0a08171035e 0xb1403980050a3e)) (q (w 0x1ddc17882b103b6 0x25645ca800302ca 0x7ec32189c115aa 0x1404d80a3004e) (w 0x205423f852082cb 0x12c0c281010282 0x13fc3a58ad512b2 0x10b211ac46305de))) (q (q (w 0x30cc41942418752 0x14841f18241114a 0x1d2c11a868119c6 0x5fc56a84ff12b2) (w 0xcb41798a46846b 0x8d40b2424186fe 0x1dc04d80a30c86 0x120c288800682cb)) (q (w 0x8d60fd84610d86 0x1c27c8a7109c9 0x9c11a84ad18fa 0x59411e827b0136) (w 0xcd428f438b83f6 0x190c27289c10c76 0xe2c178864114e2 0x8f413d8235095a)))) (q (q (q (w 0x9c04d80a302ca 0x11720b2c1fb000a 0x8d614082b10426 0x1d843e183a30bdd) (w 0xb3433c86430563 0xbcc186830f0592 0x140018c81046a 0x289c41242c983f6)) (q (w 0x21da166c8670612 0xb3448588b3016a 0xb0c0ee86790562 0x1904321829712ea) (w 0xa0c10f82c905e2 0xc6408235095a 0x59414080050f36 0xf7430342b183f6))) (q (q (w 0x154c2bd85b11302 0xb364eb86ce8593 0xcc02684630d02 0xa0c16484750776) (w 0x190c320841503ae 0x320411a8b851bb6 0x5943cd80050006 0x1262026c2b103f6)) (q (w 0x23f44388183060a 0x60e43b8349104a 0x8d61d48bb90e35 0x1aac0c1864110cd) (w 0x2b5438e89590d9e 0x46407d80110ec2 0x7ec0b2879b009a 0xac60a081ba8307)))))) (q (q (q (q (q (w 0x204c412834d0cb2 0x87c0c1818b032e 0x1e6c02681190506 0x1cf20c1c1fb02ca) (w 0x32f452c845d06d2 0x62c17787a70e02 0x33d41928c2c8593 0x19e433d867d0c3e)) (q (w 0x1b3c355834510ce 0xc64082c9043e 0x3ec08c81830c82 0x5943cd804d0506) (w 0xf9c3c0404d83f6 0x60e38286a082cb 0x21a447a88b1068e 0xcac02b832c8593))) (q (q (w 0xc362b9863c860b 0xc3e3bc82d90cf9 0x192196c6990d41 0x5c219acdd507ee) (w 0x133a0b8c06f06d6 0x1d4422d436b81f6 0x2b6c27f438b8d46 0xda44ec43a38752)) (q (w 0x10a4202872086d3 0xeb627f874b0882 0x2b521ddc69d0d81 0xdc16543dd8e3e) (w 0x54454843e58236 0x1a7439c44058926 0x210c0d9883e8853 0x3ac0b8800c8367)))) (q (q (q (w 0x116e1f9852082e3 0x118647486891151 0x11a23aca7300f5 0x87c3218a7118a2) (w 0x55c56a86f704da 0x30404d807b00ee 0x62c3da816900e2 0x2c2c4b58755006e)) (q (w 0x1d3c4f8818c808f 0x1ed410e8367042a 0x67c230418d868a 0x1c148818d159a) (w 0x258c0b680f104b6 0x1dc04d807b008e 0x254c03880c1018e 0x1ed40c584fd02d2))) (q (q (w 0x2c2c3aa896b006e 0x1c1db8a4a808f 0x26e038806f024e 0x18fc10986430639) (w 0x4f4079809b018e 0xdc02383e5026e 0x1d543da896b0236 0x22a2023c18b1616)) (q (w 0x89c4b5409b833e 0x1e9a0c6c18b05de 0x63401b87550246 0x62c11385648247) (w 0x10fc31f80c4831b 0x46c09b80f3086a 0x1ed43aa81230316 0x316023818d12d6))))) (q (q (q (q (w 0x31427881310a35 0x1314023818d0eaa 0xd144f84047818a 0x5543a7816d018b) (w 0x1ed40c5806d195e 0x54428e411b92d6 0x32b40ef41238926 0x48e3da80470246)) (q (w 0x4c63da8493177d 0x2fc10984cd0279 0x5a4093800b0082 0x1a3c07880f31c12) (w 0x1740aa806307e6 0x4c40e581df00da 0x1ed43aa80470316 0xc3202ec12312d6))) (q (q (w 0x30421f843512ce 0x382c3a781270082 0x1b41fe806307e6 0x25ac3da87550316) (w 0x5ac1618260817f 0x77c075849301ce 0x1d54023818b017e 0x77a05fc6630f6a)) (q (w 0x17405f815502a2 0x17602387b50246 0x157c02e818b044d 0x17602e876900ba) (w 0x20ba05fc4710871 0x3fc3ac40e78322 0x25041b989d48263 0x63604f807a82db)))) (q (q (q (w 0xa1403b838500f5 0x3c409680c70182 0xa3403d40c180da 0x31c109813c825b) (w 0xd7c0b340c7807e 0x117c63840f181e2 0x1df40ef8153046e 0x76c0ea806f06c6)) (q (w 0x1d5402e80470316 0x31c2037c96b0f6a 0x62c02e80f10c86 0x76e148847283ab) (w 0x1d540a9845b02d1 0x17e2109c7b500ba 0x1d3c1fa85bd01fa 0x254a07ec62113e2))) (q (q (w 0x85407e821d8c7e 0x2c3aa803f03b6 0x62c3da896b00de 0x47608e854681fb) (w 0x31a07ec0fd0395 0x49c0d183d10182 0x3f408e85b701e6 0x7541a283670426)) (q (w 0x25ac004806f0016 0x1d543da815301e2 0x852060c18b00ba 0x304021821d0236) (w 0x3f42db80f3024e 0xd141b381cb0426 0x2c004896b03aa 0x1d543da815301e2))))))) (q (q (q (q (q (q (w 0x26037818b00ba 0x2600480690245 0x240ef814f0f49 0x1d5402e80470316) (w 0xaac07740098f6a 0x1ad401f8127001a 0x40c0a7811701d6 0x1b403881df02d2)) (q (w 0x1ed44b5806f0012 0x174023818b0eaa 0x2409485648013 0x2c0ee80608017) (w 0x131c340400b8012 0x62c02e80090016 0x88416b832a8013 0x79404586a11512))) (q (q (w 0x1bdc17b82f506e6 0x184439f83ea8017 0x11e04786b88087 0x1c2403b8e8d05c9) (w 0x1b8202ecad50096 0xfa2036c0170032 0x164097406f871e 0x12dc352405780ae)) (q (w 0xa1c03d4071820e 0x306119807a8117 0x1ea063cc8900f5 0x169c03d40ef8416) (w 0x3f62ae807a81e3 0x612081c22d0d31 0x214c1fc411780ae 0x11642fe855b1196)))) (q (q (q (w 0x19f402580510032 0x12fc27f8763097a 0x13fc1d287631192 0x46e49a807a8033) (w 0x2240c280590745 0x282c22289dd06de 0x4344ac875f0e92 0x194c32b85fd0ab6)) (q (w 0x4761d483a515aa 0x472091cca500f5 0x229473b88ab109a 0x43c4e5414f9166) (w 0xea450586ac82a7 0x3a1c0b4c0ad0892 0x1d2c0e1869303ab 0x194c3e384ff0ec6))) (q (q (w 0x75447a811c83b7 0x1d8c3a581c303b6 0x75632987c709fe 0x76e3f8868d09d5) (w 0x43c36887fd09c1 0x1d2c3e381c303b6 0x257c27f86530292 0x22a414c889483b7)) (q (w 0x79642d88e51192 0x14120a7c14f02fd 0x82e3c4823b02b6 0x43c424811d1121) (w 0x952109c10f112e 0x282c1b74215850e 0x2b41d4808f01b2 0x3a1c469886d11f2))))) (q (q (q (q (w 0x13fc3a587610ee2 0x19f402884d709b2 0x70c08e421d8096 0x2b2113c6530f8e) (w 0x112425b807105d6 0x874469886d11f2 0x1d2c3b087711d0e 0x1c62038c4d909fe)) (q (w 0x84c00c421d8c3e 0x1a642b486768427 0x31542b0808f0afa 0x5a45058bb907ce) (w 0x2b41d48b270892 0x11442ad42338386 0x95634c8784846f 0x96e0df81bd04e1))) (q (q (w 0x122130c28d0719 0x224c4694049836e 0xd344d54271815a 0xa1e47088f8850b) (w 0x1aaa0cac3090329 0x27bc45a42ab860e 0x142a161c8b30c52 0xbae3e2872308c6)) (q (w 0x1ec0e582850e9d 0xc7622a896e850b 0xd8e31486971151 0x17da1c6c6310df9) (w 0x13221c7c5690ad6 0x14a42a643b78146 0x129c28f43e58882 0x2d8c1ec81271536)))) (q (q (q (w 0xfa643b88d487cf 0xfae43b8a451141 0x280a1f9c6310dd5 0x1a7c33e80cf0c46) (w 0x1a84353870d0d32 0x234043834914ce 0xc0c183844f08a2 0x12bc1ee8aa305ce)) (q (w 0xf940d443f58e4a 0x19f404787710d72 0xfe602584590ec2 0x1fa21bbc3770669) (w 0x2fbc57e43fd83ba 0x155c274852102ba 0x27520aec04f07ee 0x10d60d189d3021e))) (q (q (w 0x1d92222c0370739 0x241a227c18b1bee 0xf72138c89304e2 0x15ac57c44559b3a) (w 0x10d46ca44598ad2 0x152a21ac0090136 0xf9429a869f09c6 0x1186112832a88b7)) (q (w 0x51c1a5830f0b91 0x61a187c7610e3a 0x5043c944738216 0x6f4135447f8cfa) (w 0x12c023867c890f 0x42c082865e808f 0x24c1ee4493808e 0x5f425985588933)))))) (q (q (q (q (q (w 0x27c4450417d8866 0x28d417744ad8186 0xeaa259c18b0242 0x1fcc74480830896) (w 0x25437884150c86 0x229445988a9111a 0xeae1a587568107 0xd1428f81410cb1)) (q (w 0x2e8454d867b094e 0x16cc10f83e30106 0x29c42eb862d1516 0x2234321814e8107) (w 0x24c3a3444b9152 0x129c1e68678896f 0x20c56c864316f2 0xca40bc44a796c6))) (q (q (w 0x16f414f89db060e 0x187c33c8675068a 0x187430b82a5053a 0x226c55a8ad9090a) (w 0x225444b889f1092 0x194c516844b094e 0x1432041cb630106 0xa7e04188b307be)) (q (w 0xa7c54d861f0d09 0x20c5388a8b043e 0x19cc3898524853f 0xd4e1a981cd0d4e) (w 0x28da1efca451165 0x19e41a280af0ac2 0x121430e861b0c3e 0xa843298a2d15b2)))) (q (q (q (w 0x20c14f8b6307be 0x260214fc3770107 0x123c49e8b0f15be 0x1ec12987f308da) (w 0x21344558095077a 0x15021efc8af1166 0x16a41f1844b8d76 0xd14744867b0b7a)) (q (w 0x223431480c30002 0x1c9c3548b6307be 0x22bc3ea8ad505ce 0xa7c04188b31152) (w 0x320c1ed8d2087bf 0x87c53d85bd0d86 0x129e481812f0b52 0x1cfc1d0806f1641))) (q (q (w 0x1a64308843d0f0a 0x434083807700aa 0x5fc5a9867d030a 0x10742f983e30896) (w 0x13fc4e8886d11f2 0x2ba037c6530f8e 0x16f444f81a5158e 0x4bc2d484a7044a)) (q (w 0x1f1c51686a900de 0x240c2b0865305ce 0x17cc33188f910da 0xec6b3406f96c6) (w 0x13cc1b481ad01e6 0x179425d881f090a 0x26041d084d903d2 0x24f421d841102fe))))) (q (q (q (q (w 0x2004236848f013a 0x141de807b04a6 0x226c4788865012a 0xee27f87630ec2) (w 0x2ad4267848515c1 0x61c07d8643006a 0xe7c1d9843b00ee 0x13fc4e881411262)) (q (w 0xeea079c653145a 0x65616d8195054a 0x24c428a82930701 0x6544168b8707b6) (w 0x8b42de807b1822 0x2ad409785a90452 0x61400a80770c86 0x1c7425880f30cfa))) (q (q (w 0x1ac427f89d10ec2 0x1b12079c5ff15aa 0x65638686a1044a 0x1c5435081030b59) (w 0x41c0ca81790692 0x11fc1818307021a 0x224c20582870002 0x3cc0bf89ad09b2)) (q (w 0x1dc42f986630bfe 0xee01d87610f86 0x2c1c5b080951095 0x112c0bf89ad087e) (w 0x13c5b1803b07c6 0x1bc17386a9148a 0xee041829f07be 0x1cc076858d0091)))) (q (q (q (w 0x25dc589800d05d2 0xef4124899b14e6 0x1752024c04f1906 0x4bc1a484070f3a) (w 0x8a44d58cc10dea 0x41c40c804900f6 0x198c321817f15a2 0x1aa442d88e90be6)) (q (w 0x1dc33e80fb05ce 0x12627f89d1030a 0x124076ca451129 0xb9c51686a91056) (w 0xec50788e90ca6 0xa7c1ef8b6300de 0x2240c2403b8106 0x190c14c889e8093))) (q (q (w 0x23e4469816902fe 0x1dc448388b310da 0x13fc3b1874b0ec2 0x12a405d8dd280df) (w 0x330c255806b0a36 0x2014420889f068a 0xeac395865900ee 0x16f410f818503b2)) (q (w 0xfdc2d985bb16a6 0x1e8c4e8806f0aaa 0x23b4483876109fe 0x1be2d08a711166) (w 0x22c445284490fb1 0x3712041c03b00de 0xc742f087f3087e 0x16cc2de87610f46)))))))) (q (q (q (q (q (q (q (w 0x161c041855507ee 0xec0378a711162 0x2ee0ea817e8107 0x234405d86430ae1) (w 0x2052079c7610ee2 0x262c08082f3058e 0x5fc05d84d90032 0xfd205dc0950c86)) (q (w 0x12bc22488cb10a6 0x65622487cc8207 0x2ec0ca8a451121 0x1684079810300f6) (w 0x1e8c3b8803b00de 0x205a041c0830ec2 0x146c1d0817f1d0e 0xedc3ac8a011492))) (q (q (w 0x2ee1fb804f0ade 0x37540bf843f1359 0x2892079c0950c86 0x10fc19a41038282) (w 0x2ec2c381d58bc2 0x15541fb85b30b7a 0x13fc3d187630106 0xec0378a710ec2)) (q (w 0x3640bd83a28107 0x147c290848507c6 0x243205dc3a90282 0x337c1a487990886) (w 0x224120869904ee 0x19f40c280fb021a 0x2ee450381e30176 0x198c321817f0752)))) (q (q (q (w 0x1c742c3885b0b42 0x274445487610f46 0x194c3e384ff0ec6 0x7a64648ad50d62) (w 0x8b6472885b08a9 0x23ac03781e901d9 0x752076c0830076 0x3b41fb85b30b7a)) (q (w 0x23ac3b085870f46 0xec538806f0106 0x190c038817e80df 0x89c0bf4083937a) (w 0x234447a86431d0e 0x57c311866681db 0x102c22882871276 0x9c44d684d919c6))) (q (q (w 0x3b4321817f1a5e 0x1ac00180050106 0x1d843e187710cc6 0x2232041c03b00de) (w 0x1db2076c8b3148a 0x59453e85310926 0x1584056849f061e 0x241c46989bd113e)) (q (w 0x1d843b8886d1206 0x5941a482c883ab 0x15843b780af1716 0x234448089bb113a) (w 0xb9c35486530f8e 0x2244224827682cb 0x7540b2818f0b0e 0x1aa4331808301da))))) (q (q (q (q (w 0x20e01d806f05ce 0x21c1348593025d 0x179c5518303060e 0x1f5413e83dd19be) (w 0x213445988af1162 0x1f1c3b087a31156 0x2ac42c940ed8ca6 0x4bc2d58087068e)) (q (w 0xf742b08aa30e4a 0x21b4481890714f6 0x1ec32987c711f2 0x105c155871482cb) (w 0x14842428141057e 0x16ac1f184070a36 0x240471c8561025e 0x2b54358866310d2))) (q (q (w 0x19b20eac2e70d52 0x1c3434c892d054a 0x15ac35386a10f3e 0x21c2c38cdf1226) (w 0xd243a38973060e 0x7545518725068e 0xef403d80ed02ca 0x1e8c38e806b0022)) (q (w 0x1aa432987c70ec2 0x2b02008c41d05ce 0x187c242851b07da 0x158415086190c3a) (w 0x194c5168903113e 0x139c53e8c0081db 0x156c4d68a6f092e 0x59620e843f08e2)))) (q (q (q (w 0x4bc1a380870b25 0xf7466f81d583ce 0x343c03d8d750332 0x2c641d0801f02ca) (w 0x225c3f88ab50bce 0xb9c35487a31136 0x244c3b0831d083a 0x63c32987c70b0e)) (q (w 0x441b180ed0122 0x4601d806f0106 0x1e8c46484230f95 0x75455140838ec2) (w 0x1d843d18cdf0452 0x20c20e804f08ea 0x24840c281e300ee 0x23ac4158b190bce))) (q (q (w 0x23a4454885b11da 0x28b43548011141e 0x194c17389d10f8e 0x4601d806f09fe) (w 0x190c446862904b9 0x22940a7862108b6 0x22ac42688b3116a 0x443b087c30ee2)) (q (w 0x1be43b890a8077 0x1054041c0a9100d 0x2a604a86f10c86 0x2a403d8093064d) (w 0x2b5437b84ff13a2 0xfa443b87610e3a 0xfac03740ed80de 0x95c008803b01da)))))) (q (q (q (q (q (w 0x1bc459403b8022 0x16042c7873680df 0x16f427380c30b22 0x16cc161888d0c52) (w 0x22d431083f701e6 0x1c7453888ab109a 0x1a82076c7610f86 0x3cc1f5414f8e1a)) (q (w 0x4412b806f01da 0x1cc4427403b8076 0x1642037c04f080a 0x1f0c27184e70a26) (w 0x18843b0894d0f46 0x22cc45888b50b0e 0x1cc416840ed909a 0x373c5ed8555009e))) (q (q (w 0x1d843d1819511aa 0x21dc538890b1212 0x95c008803b01da 0x1be4200403b8022) (w 0x1b4c54a872081db 0x16441ac873709c6 0xbec0618b8b0586 0x35407682a705aa)) (q (w 0x1aa444283c50c32 0x1c9c3e187c7145a 0x1c643b0865305ce 0x22d43ea8ad50c42) (w 0x22ac42688b3115e 0x44c05488d481db 0x23542368b068153 0x4bc40383e3096e)))) (q (q (q (w 0x2a403d8e4b04a6 0x158443888fd012a 0x41424e40a9920a 0x187430c83470692) (w 0x30c5c5864d1646 0x2a445082a105f6 0x1c9c38487c7145a 0x241456a85610ca6)) (q (w 0x3b448588fd10e2 0x16aa054c0110076 0x2a2079c2250b8e 0x4401d80ed10ee) (w 0x44e32180668153 0x27401b81190065 0x1a4c18488d5104a 0x242c04a8113085e))) (q (q (w 0x63c45040339a16 0x201c0f183a10066 0x158418e85e71632 0x1f0c48589051212) (w 0x21dc32987c70ec2 0xec00880ed0152 0x234a008c01104ae 0x2a0c2a986df016e)) (q (w 0xeac3a5884104c6 0x87c1c983e309fe 0x175c5458b630b66 0x2554097403394e2) (w 0x1efc31783230b56 0xd1c1a486a70f3e 0x1b3c01dc653145a 0x17cc43688f91562))))) (q (q (q (q (w 0x194c3e389030ac2 0x1aac459890b0066 0xce00882e70d52 0x20140bf810100f9) (w 0x1a840d8828f1046 0x162c2ac85530a86 0x17742d185f7087e 0xd24420867b0b7a)) (q (w 0x23e41a2834b068e 0x1e8c36788b310da 0x1f627f89d10ec2 0x4bc00a80550c61) (w 0xc94191867d030a 0x7343df862f054a 0x27441a383490d4e 0x2763298a2d09fe))) (q (q (w 0x23e455880a98d9e 0x158432987c710da 0x241c03e89030d56 0x44459890b0066) (w 0x1f61e689788067 0x98a076c0790309 0x1aaa089c80709a2 0x275c23188250612)) (q (w 0xcc03e86cf02cb 0xc5c1cd418f8022 0x2ca40a08b6316e6 0x1f9418b8a8283ab) (w 0x75445281e788d2 0x13fc4e881dd0fe6 0x2d8c2518ad883d3 0x89e43386aa844b)))) (q (q (q (w 0x44367834503d2 0x193c00d83a483d3 0xea4370857d03e6 0x13c0e9401b8ac2) (w 0x1b0c3078d650b1a 0x26fc54181b10aa2 0x6c40a859f077a 0x204436b817f0dc6)) (q (w 0x206c405880900c2 0x99c32987c7103e 0x79c419401b9906 0x118c0ee87e903aa) (w 0x6e27f89d10036 0x20543f381b10b3d 0x150c1fe41d59012 0x24c668808103aa))) (q (q (w 0xc1c00d807b0e8e 0xd1400882fb0612 0x1aac1a483470696 0x1b3c0f4818f0066) (w 0xb6c15280e28037 0x20942318843028e 0x2bc1818309060e 0x22d456a86b102ca)) (q (w 0xcc008818f0036 0x1f2c128840c8037 0x161c181830719be 0x5964c8893681c7) (w 0x1f0c3d1834501c6 0x22c442688ab0ec2 0x63e2d080330036 0x1fcc2e182531a29))))))) (q (q (q (q (q (q (w 0xc0c18381dd19be 0x1d843d1886705f6 0x7c0b2884d1156 0x22bc3ea85e706fa) (w 0x22c43678345031e 0x1f0c00d80330022 0x59632987c70ec2 0x208440d880b01c5)) (q (w 0x12841f7418f8612 0x209c41c80e283ab 0x16840c781d50e9a 0x1d843d1834b0d56) (w 0x4400d80330d9e 0x187c4a6418f82ca 0x16f42e0867f0bd2 0x202c66f817f039a))) (q (q (w 0x207c41080611036 0x1b8c12981f283ab 0x1b5c58c801f0fd2 0x20e42b085e703ba) (w 0x1f1c3a6883d104e 0xc1c0ea82fb0ca6 0x1d843d183450612 0x79c0d7817c83cf)) (q (w 0x1e8c184830703aa 0xd1c1a583450ec2 0x179a0d7c6ab0692 0x6bc36741d583c6) (w 0xcc0088165031e 0x143c08941658036 0x1e8c4eb80e308fa 0x242443888fd0ec2)))) (q (q (q (w 0xcc00886cf0b42 0x115a089c01b02ca 0xf0c0f9819d01be 0x1d4c371870d0b82) (w 0x1b5c3508cdf0f96 0x1e8c17d83070d4e 0x23f456a86f70ec2 0x7c482890910e2)) (q (w 0x1aac45a8349068e 0x24142b08b190bce 0x1b3c48486530f8e 0x5944848d0b0226) (w 0x6c01980110a7e 0x7e277815c8037 0xb32019c8771165 0x44331822708c6))) (q (q (w 0x4600d88770036 0x17340e685e9124d 0x221431483070b96 0x1c743e1859110c2) (w 0x22c44a687610b0e 0x21dc31088ab109a 0x4600d80110066 0x1de4066829d02f1)) (q (w 0x126c014401b8cfa 0xa60a383250fa6 0x1ea019c10f0edd 0x36ac00f40df84c2) (w 0x310431288fe803f 0x1a64200411388d2 0x1640214147810e 0x10e62a842d0806))))) (q (q (q (q (w 0x15ac2fc415d821a 0x34438d41658ada 0x1f020bcc64d0096 0x135428941038206) (w 0x24ec3328cde831f 0x156421f87ca835f 0x6ba0f3c5870316 0x494315852f093e)) (q (w 0x1d843e187a301c2 0xf840ef41258b0e 0x3ac10c8471024e 0x134409b813d073a) (w 0x12f401f804f0056 0x12146bc872307da 0x383c70480bb0a42 0x246ca818b0a3e))) (q (q (w 0x1ed43aa84ff0ec6 0xfe0b9814112d6 0x137426a84030715 0x4941d28c550746) (w 0x13fc3a580091b2a 0x18641e280288177 0x188419a8a0f0e32 0x1f1c3b087d10f86)) (q (w 0x25ac2368653145a 0xfc0e580bb0e46 0x216c472817302ea 0x254c0cd8191033e) (w 0x27c45ed874e8053 0x23ac0e5800914e2 0xd3405d87230052 0x5cc0ba803f0396)))) (q (q (q (w 0x216c4a981910336 0x13b2014c19f11ca 0x1ec242828d172e 0x62432d84c100ee) (w 0x77a05dc76313a2 0x146c1ce8155006e 0xf8c5bf852116c2 0x2ec07d81770746)) (q (w 0x1d5427f818b086a 0x22a4014896b0f6a 0x36540cf88c90752 0x1f2a05dc0110012) (w 0x1304044836f0886 0x246ca81891422 0x1d8c4e887610f46 0x77a09bc0e109fe))) (q (q (w 0x2dfc5b0851b088a 0x3ec0bb83a307c6 0x62c5078caf026e 0x216c4b587b50eaa) (w 0x2c642c3819f11ca 0x36541d486530f8e 0x232405d88eb0012 0x67c454802912a6)) (q (w 0xc440b840bb8022 0x140408a8e0f026a 0x7e40ef815101d6 0x25ac3da87550316) (w 0x72c05d8435009e 0xdba05dc011033e 0x2844260808909ba 0x4561d48189074a)))))) (q (q (q (q (q (w 0xf8c2d285b90e9d 0x16f408a81770746 0x18843e985f9081e 0x1f440048d9514e2) (w 0x13fc3b189d10ec2 0x67c472885b043e 0x1eb208ac34d0cb2 0x77c6e7828503fe)) (q (w 0x10d431081f90bf2 0x198c4b587610fa2 0x13c1a68659043e 0xa405d81150e46) (w 0x440cf88a912a6 0x2d41e5890a8053 0x79c18640bb8316 0x221a08ac18b0866))) (q (q (w 0x454403882507ae 0x1e8c0cb819b0176 0x4d601480110ec2 0x2d605a83d71009) (w 0xa4008819b0d96 0x3840c7894c826f 0x1f0c3d188b1126e 0x194c3e381c30ec2)) (q (w 0xc32070c0091b2a 0x3841a68165024a 0x1f440cf8d950386 0x2432987c70ec2) (w 0x440148191089e 0x38609b81350c42 0xc0c26e84d50d6d 0x161c59e894d10c2)))) (q (q (q (w 0x234445288531762 0x1c746ca862101c2 0x113c00487610f86 0x4dc09a80110052) (w 0x201c1e9882481c3 0x1d843d180bb022a 0x1c3c40040bb8ed2 0x188451a8ae30fe6)) (q (w 0x2ec3318bdb016a 0x1da4004818b14e2 0x66c014844f01c2 0x1c7a008c011032e) (w 0x11ca014c6f704b6 0x1d2c02140b5811e 0x2ee32080108087 0x12a070c1a90239))) (q (q (w 0x45627f874b0856 0x43435c88f501c1 0xeb40258185022a 0x47a08ac4ff13a2) (w 0x2c4070815f0882 0x47a058c3a911ea 0x2c422484590e66 0xea43b087a30ee2)) (q (w 0xf940b280e08163 0x22432f80b1069a 0xea45dc8115011e 0x1d8c3b087d10ee2) (w 0x134c5f6408f89fe 0x147c00c87b9090a 0x22940a0817b0e1a 0x198c3298a2d10a6))))) (q (q (q (q (w 0x3860bc867c8163 0x4562eb83cf1bd5 0x197c1b784410e65 0x2ee406c8089046a) (w 0x10243e080b509ae 0x223410983a9021e 0x1dc4455884d114a 0x13fc3b189d10ec2)) (q (w 0x13842b3862e823b 0x11c0a482f50f7e 0xa8408787c11646 0x28b44c784ff13a2) (w 0x33ec37040478ca6 0x11c44d8ab50752 0x70c0ed828d022a 0x198c32987c70c8e))) (q (q (w 0xdb42688212823f 0x47c25b807a824b 0x18fc0bf811d024a 0x241208fc0110176) (w 0x5941fc412590ee 0x1f440878047069a 0x12432f40478ec2 0x6a45dc810d0d72)) (q (w 0x84c1d483e507f2 0x70c02388971142 0x1d8c4e887610ee2 0xfa432987c709fe) (w 0x12631f817f023a 0x2ec0088647023e 0x4d631f8010823f 0x12145608bd50ce9)))) (q (q (q (w 0x4de30c861d0c3e 0x23e4488849011d 0x30d40d485cf0bed 0x2c446588d10af2) (w 0x5c17a865f008e 0x1440a481bd040a 0x10243e081530ede 0x84c08e808f021e)) (q (w 0x27444c7813502fe 0x1d8427f86530f46 0x47c05d80110c8e 0x44323804900a3) (w 0x33dc30e40498176 0x4cc572832907c6 0xb92047c141156a 0x8da058c91f1ada))) (q (q (w 0x27c383411d89ce 0x1554058409f88da 0xd1432c40b180f6 0x1b1c1e387128293) (w 0x197c0a689f319d2 0x29cc15181e30e52 0x2134455804f00ba 0x194c3e387610ee2)) (q (w 0x1dc3ea805704ce 0x1074457804b00da 0x179c31f88b2829b 0x10a41d84151915e) (w 0x42e087810b020a 0x234151829b09bd 0x194c4c7804b05ca 0x1f7c1d784de82ab))))))))) (q (q (q (q (q (q (q (q (w 0x27cc2c582a30536 0x22ac0f689f505ca 0x1f1c4c788af111a 0x5ec1c2415f8ca6) (w 0x61402c866e82cb 0x51407640598112 0x31745e98e3c8113 0x3b627f89d10cfa)) (q (w 0x4ba0a2c7d711a5 0x28b430e84851a0e 0x69c41941718ca6 0x5ce40487e9191a) (w 0x5cc723852d1251 0x11a423c41739296 0x5e60fa807a82ef 0x1ea0bdc23d00f5))) (q (q (w 0x28c03d417f83f6 0x29613380a48147 0x1ea0c4c27b00f5 0xa2c03d418f8502) (w 0x65e141807a8323 0x1ea0d3c23b00f5 0xa2403d41a984ea 0x70e139807a835f)) (q (w 0x1ea0edc97700f5 0x307c03d41df9676 0x7a660e807a83cf 0x1ea0f9c27900f5) (w 0x11dc03d41f596ee 0x7fe6af807a83f7 0x1552102ccbd00f5 0x1b0c03d421984ce)))) (q (q (q (w 0x8a63f7807a844f 0x1ea0c9c2670325 0x99c52b4235847e 0x8ee5d5807a846f) (w 0x1ea11ec2670489 0x211403d423f88ba 0x91613385448483 0x26205cc0b900f5)) (q (w 0x36c03d409984ce 0x9263d9807a81b7 0x1ea128cc8700f5 0x2cc03d4257889a) (w 0x976149807a8167 0x1ea130c48300f5 0x7dc03d42719112 0x9ce4ef807a83ef))) (q (q (w 0x1ea13acbb500f5 0x17b403d427789ca 0x9ee343807a84f3 0x1ea140c60100f5) (w 0x25c03d42838a0a 0xa16160807a812f 0x1ea143c73100f5 0x31cc03d42898de2)) (q (w 0x85610a807a8517 0x1ea146c38700f5 0x105403d405d80ba 0x136026807a851f) (w 0x1ea105c20b00f5 0x27c03d414d829a 0x2c613380b0813f 0x3652037c06f00f5))))) (q (q (q (q (w 0x2a4c005407b8012 0x99e53882188017 0x65a149c46d1985 0x24322429d83c6) (w 0x22d43108936853f 0x2b544ac8102854b 0x82153c2d50042 0xafe16a82ab8206)) (q (w 0x44153c63f054d 0xb0e02888a88583 0xb0416a805103c9 0x43c01f816c83cb) (w 0xfe04d807b033e 0x44436e41e583ca 0x256c1728a93037e 0xb1e19182c183da))) (q (q (w 0xe144ad80530355 0xa8416041ab909a 0x248c39282bb0356 0x1bdc3b0871d1546) (w 0x18620d5cad50e12 0xfca160c56d0ace 0x6fc1258231019a 0xb7c1718053002a)) (q (w 0x7b41c2895b1846 0x2c61141eb83d6 0x4431f801e8017 0x2d7406c401f83ca) (w 0x2b544ac810f0f82 0x7c164c8a50752 0x7e16a81350042 0x1f0400b81bd029d)))) (q (q (q (w 0xd2400bc40902a6 0x256401982f50d9e 0xa841608ad50e12 0x53e17b8653145a) (w 0x8400f80338066 0x1e9a00fc2d5026a 0x142418a82ef1696 0x4400f81358e02)) (q (w 0x18fc010401f83ca 0xb540d5c1ab03cb 0xb9400a869885a3 0x1a840f683851526) (w 0xc1419581bf0442 0x7ac1b982f705ea 0x7ae15082c100f6 0x4445482a70091))) (q (q (w 0x12431f82be8443 0x2b544ac887711de 0x886110801f0022 0x1961fb851700c9) (w 0x194c51682c105a1 0x9944d942a78542 0x87c0a085b5041a 0x72c1a68a271282)) (q (w 0x29c400f809b0542 0x29c4032420d8442 0x1af41664265803e 0x8415887c0857f) (w 0x99445282bf0c7e 0x22d4458874513a2 0x44106801f05aa 0x98e13188068563)))))) (q (q (q (q (q (w 0x21dc438829911a9 0x9943298a2d0582 0x7e00f82b10542 0x39c0cd83750fe5) (w 0x99618a855681cf 0x834004818b172a 0x1a6200fc01f0022 0xb945498111060a)) (q (w 0xa1c4cc420d9512 0x210c155804f080a 0x2b544ac82d5061e 0x9966d582648557) (w 0xa1c4eb89970ce1 0x16f4081802100de 0xddc1fb88b50b66 0x1d843e8801f05aa))) (q (q (w 0x29c44548ad512b2 0x2e9c23d82aa80df 0x8640374103883a 0x21dc081406f94e2) (w 0x864008801f14e2 0xb1a037ca7100de 0x1aac4ad82bb05ee 0x2b5438486f70d9e)) (q (w 0x8660c682748207 0x25ac04fc12d013d 0xb5400f806f04ce 0x9d60bb801080df) (w 0x22a2037c01f00de 0x18cc65b411f823e 0xcac0c8846f068a 0x2a2c1a7821f07b2)))) (q (q (q (w 0x23ba143cba70bae 0x21dc46a8871008e 0x1ac4143863f0042 0x29c432382d515aa) (w 0x1bc008811f0542 0x5d41d14047803e 0x250410f85bb07c6 0x4540e5834d144e)) (q (w 0x25ac39182a1025a 0x44023807b0136 0x11e538806f003e 0xd3c1f18c67189d) (w 0x4565d385d712fe 0x18fc010810f0161 0xb540088ad50e12 0x67c11040b18542))) (q (q (w 0x232462c800a82eb 0x5d4454885b11ca 0x1c2416a822100f6 0x1bc0238ad50d62) (w 0x7744e288128017 0x2f4c39a87f306b6 0x256408780b51772 0x213427f876315aa)) (q (w 0x841d48115116a 0x7c16a88a50c7e 0x1d2c538800b00de 0xa62023c01109fe) (w 0x194c51682a10582 0xa1c43b83e910e2 0x2b5435880470542 0x7c538806f0022))))) (q (q (q (q (w 0x11c53880b080df 0x62c1bd404780de 0x4400f800b008e 0x7e39383508017) (w 0x26c023c0491151 0x2c6259846680df 0x1f0202ec10f00b9 0x22c4454810f029a)) (q (w 0x840058ad512b2 0x2d616a80110c7e 0xa8402ec00b00b9 0x18fc010804f016a) (w 0x65a05ac2d50022 0x5040f1852100d2 0x1f040a9805d00ee 0x1bc150810f0096))) (q (q (w 0xb5431f8021016a 0x4456a870912b2 0xaf40a5816c80bb 0x1c240878153037a) (w 0x1a6150807b15aa 0x186417386a901e6 0x28b42b0861d0912 0x1be03d82a10ca6)) (q (w 0xa8403781370395 0x1743a7809b0ac2 0x1760058653145a 0x24044818195119d) (w 0x2d63b087a311d2 0x2684242821d1581 0xb740a841158a3e 0xb543e0867d0042)))) (q (q (q (w 0x194c3e38ad512b2 0x22c408a81410016 0x194c51687d5026e 0xb240f241158016) (w 0x45608a82d50022 0x16c367835519f9 0x45445a813315ca 0x1f5445788b11246)) (q (w 0x1aa43b0871d1156 0x79202dc00b05ce 0x16c16a80110066 0x5e00b80208067) (w 0x5f202dc63f1249 0xcc0c5805d0016 0x22cc31482a4822b 0x1d843e182d501ce))) (q (q (w 0x39e08a803300ba 0x189c0cd83751001 0x1bc1078262826f 0x1ec0cd810f0ed2) (w 0x1740588011026e 0x2c019811501ce 0x1b6c15189fe8067 0x9ac125806d09be)) (q (w 0x162c34582f504de 0x22c413e81ed0b0e 0x22ac3ea89f5115e 0x1d8438e82d5109a) (w 0x28b43e38ad50dee 0x176019800b0ca6 0xb0416a81ab1201 0xcc02e8a2d0542))))))) (q (q (q (q (q (q (w 0x2914481800b0ca6 0x1bdc02e8ac30016 0x176331803315aa 0x137c30e82b90e31) (w 0x444084826b0972 0x57c0f68a310b16 0x1f544fa88af1162 0x2b5437b82d51156)) (q (w 0x2c3298a2d0f8e 0x1c740f5406f8066 0x1ac438486f70ec2 0xcc3298a2d15aa) (w 0x2b0c02e807b00de 0x1bdc02e807b00de 0x229202ec03315aa 0x109421f8077086e))) (q (q (w 0x2abc13783a107c6 0x22d40f68a3115ca 0x1e8c3ea88af1162 0x1f1c56a86f70ec2) (w 0x2c17386a90ca6 0x1daa037c05d0066 0x1c7416a8901054e 0x174019800b0ec2)) (q (w 0x83403d40e780de 0x39c00f834d03da 0xb045618865120a 0xcc02e806f0542) (w 0x1bdc38486b1145a 0x7e0058ad50ca6 0x121a019cbf30721 0x3ac24a405d837e)))) (q (q (q (w 0x1be28f816b0952 0x46c63584190155 0x35c268855b087e 0x11c00f80110256) (w 0x11fc01040479152 0x1fc33b83650e0a 0x10fc54a84530a4e 0x1fcc2ad85fd0112)) (q (w 0xb0c06b809f09a2 0x22ac42682d50faa 0x7c454800b115e 0x2b544ac8047105e) (w 0x11e00882e70d52 0x1aaa03fc22312b5 0x17cc3ea8089834a 0x21343238663003e))) (q (q (w 0x194c51687c71156 0x4456a86f700fe 0x11e023800b115e 0x35c1a484fd002d) (w 0x23a440f80510d9e 0x2b54384895905aa 0x194c51682a10582 0x1aac17b82f905ea)) (q (w 0x2c00f8011008e 0x14623081a4802f 0x2b543588561013a 0x28b415082c10f8e) (w 0x1652073c2f70ca6 0x18bc0de87bb0e5e 0xbdc00b856101ce 0x198c2f986ab05ea))))) (q (q (q (q (w 0x194c51687c70c8e 0x11c1508011003e 0x158401d8050802f 0x1aa43e38ad50d62) (w 0x28b415082c105ce 0x8201dc2f70ca6 0xb0416a863f0206 0x11e3298a2d0542)) (q (w 0x118c3678357105d 0x1aac17c81a51026 0x2c42688ab0faa 0x191c331801f0be6) (w 0x194c51687c7002e 0x53c01040178022 0x5c35582d50c7e 0x10cc01f80178022))) (q (q (w 0x5e00b818b003e 0x2b544ac8079022d 0x1c14151864c807f 0x1e342ca81f10c62) (w 0xd645a081cd0d42 0x1d8438e837f06aa 0x1cd2028c6530f8e 0x1024244806d136e)) (q (w 0x187431f8021021e 0x28b456a895905aa 0x1b412a40798ca6 0xb6416b81870b2a) (w 0xfc02880790546 0x47c04f87f31246 0x1d8438e85f305aa 0x194c3e38ad512b2)))) (q (q (q (w 0x213400f80110c8e 0x2c3ea88af1156 0xea073c017116a 0xee355887710e2) (w 0x7c2f980e7024a 0x44323800b002e 0x3ae17b876681cf 0x7b403f86ab05ea)) (q (w 0x213445588af0faa 0x2b5437b801f0be6 0x11c00586530f8e 0x11e008864701ce) (w 0x1224034409b8136 0x158407986190c3a 0x11c3a7807b0396 0xb9c3548653145a))) (q (q (w 0x26c150800b002e 0x248c01f8050808f 0x275c1bd81b10fe6 0x1c7400f85f306fe) (w 0x22bc455884d0ec2 0x191c00b88b50016 0x9d402340518022 0xb6403c4069803e)) (q (w 0x118c03481dd01da 0x4402882f91026 0x22bc426801f008e 0x5c45a800b0faa) (w 0x44323803a80a3 0x144092801f0be6 0x42005c00b002e 0x62c023801f06f6)))))) (q (q (q (q (q (w 0x2cc418d400b8016 0x5040a44017873e 0x63405f8a25153e 0x16f410f81d90fe2) (w 0x1941fb85b30b76 0x22543b087a3113a 0x29c4008800b111a 0x2a200fc0110c82)) (q (w 0x11d40f182e10b16 0x29f41d386768077 0x614050810d0e1a 0xec03b818d0096) (w 0x2fcc59681270782 0x2234323863f1542 0x226c44e88971092 0x13fc3ba89d10016))) (q (q (w 0x4433182e70d52 0x7c0058ab5009e 0x23c558801a8077 0xec45084c3069a) (w 0x226c44e88971092 0x1f1c005888d156a 0xb9c3548653145a 0x2cb200dc0bb003e)) (q (w 0x2ec0d1401f8732 0x6e005801b0077 0x20b4005832f1119 0x2c00d804782de) (w 0x2c02340518176 0x6c0588050808f 0x1c743ad88a08037 0x14601a876106da)))) (q (q (q (w 0x1074008800b111a 0x2c01d80bb0036 0x2312034c2670037 0x14e41354079887e) (w 0x1bdc61b408f8e4a 0x2b545518725013a 0x68c44b8849156a 0x223400886471136)) (q (w 0x2c00d8d75113a 0x68c446806910ee 0x1074028401b8016 0x2c008888d0346) (w 0x6e00886410036 0x1bd437d87bd0c5d 0x4c2028c08d010e 0xd143414069809e))) (q (q (w 0x2c02488948137 0x11a00dc0bb0036 0xec00d80110c82 0x2544cd400b8016) (w 0x20cc43e88d48023 0xc84005401b9192 0x193c1d483788077 0x11642958527078e)) (q (w 0x243c34980ad0252 0x203c4e9871115f2 0x1d241c189bb127e 0x195c38e87710f46) (w 0xf8c1fb87b50ec2 0x9dc2dd85bd154e 0x2c0bd8a710492 0x55c3da86ce808f))))) (q (q (q (q (w 0x5ec19e8343068a 0x6bc3d740498016 0x1243d183bf0b46 0xfdc00580db0ec2) (w 0x16ec12885bd0312 0x29c4124828d04ee 0x11e005804702f6 0x2c1fb8a710245)) (q (w 0x2c07888908093 0x2c2f18834813b 0x153c0f9823e8143 0x109c21687af00ee) (w 0x2741d4800b02f6 0x1a4438e891b0e86 0xd0c1a2836102b2 0x18fc01080a1067a))) (q (q (w 0x94455383e30f6a 0x29c413b82350b76 0x2c024804702f6 0x2e1a023c0470c82) (w 0x2684498809d8bd6 0x272054c00b0c8a 0x12d40e3863704e2 0x30419b81590cf2)) (q (w 0x2a404ec00b034e 0x19fa054c0470c8a 0x147c4d081e10bd6 0x2c0ab83670ba2) (w 0x109404287128163 0x2e444ed40bb815a 0x2fa073c931017f 0x19e425a8637043e)))) (q (q (q (w 0x2c10f80e7066e 0x1d7454c80c2817f 0x1f0c38e889511da 0x84038821281cf) (w 0x2d43b080e7017e 0x147c5cc8bf480e3 0x55c1b38d490ba2 0x2a403840bf8016)) (q (w 0x1c600580c1008e 0x1c43da80b1017d 0x63414e4071808e 0xc7444d87f10bce) (w 0xe0c07389bb05f6 0x195c4a487610e3a 0x2a600582850f6a 0x16f41ae83cd1789))) (q (q (w 0x1d843d18cdf0016 0x20d464f8d208163 0x251c105880503e6 0xa0c469814102b2) (w 0x2564058800b10ae 0x138c1a940b195aa 0x2e2c29a800106ae 0x20fc4dd86130186)) (q (w 0x21a447a88d1120e 0x1c7407380b1113a 0x195c4a487610ee2 0x2a40058aa70f6a) (w 0x2c0238071154e 0x2aa405181c68003 0x2c641f183a1087a 0x195c4a48561025e)))))))) (q (q (q (q (q (w 0x1c600581a7043e 0x26d2054c1331215 0x240c48282fd146e 0x2c63b087c31136) (w 0x1c610f80710151 0x2e2c1ac85c51339 0x138c27389db110a 0x241c48486130186)) (q (w 0x1c444e864911d6 0x1d8438e86450162 0xa7c10f86571292 0x228443880ba80e3) (w 0x229c0978b190ad6 0x1dc42b089db0266 0x252456a89590ec2 0x2ee08e86570f2a))) (q (q (w 0x90c09784210109 0x2344484861308b6 0x2ec44e886911ea 0x2b544ac87610ee2) (w 0x2fe0548906810b 0x179c07082dd02e1 0x228446a82fb0ac2 0x4cc01d86571292)) (q (w 0x184c69c871881c3 0x147c24280f901c2 0x28b404281b302ae 0x2c05880bf0ca6) (w 0x3863d689da810b 0x1ec3918a430619 0x2c405f80e1010a 0x195c4a4821f00e2)))) (q (q (q (w 0x2ff40ea827280e3 0x1c742568345067a 0x2c432b89490ec2 0x240238071050a) (w 0x21600580010c8a 0x2404289bb0705 0x2163b0871d0c8a 0x2ec49180591795)) (q (w 0xd5c1ad88a111de 0xacc0d982c1028a 0xcf45e28157052e 0x1c7425683450682) (w 0x1d2456a89590ec2 0x1c43298a2d0cae 0x2ee005803b0162 0x2ec03d8a430e45))) (q (q (w 0x2ee05886571292 0x242c0ab85f50365 0xa0c4a988d311da 0x2ee00580710176) (w 0x30c33581571bd9 0x22742fd8907061a 0x403880850176 0x2c02387610e3a)) (q (w 0x22845a987c08003 0x84362813307c6 0x2fb438287b880e3 0x146c0a084850cfa) (w 0x127c09783e30a42 0x1a4c05680590ac2 0x1dc4450887111aa 0x1d2456a89590ec2))))) (q (q (q (w 0x4cc3298a2d0cae 0x27dc07b834280b3 0x11428f40858016 0x43c0a0847f199e) (w 0x2b544ac889b0f82 0xfc43da863f0042 0x50a022c00b0182 0xf8c48b852100ee)) (q (w 0x1ed456a89590d8a 0x2884019821f008a 0x18fc5f985eb1966 0xce0058001008e) (w 0x4fc09e83b51bdd 0x11c402081ad0876 0x19a40ec4041872a 0x1dc440086cf0d8e))) (q (w 0x38a2022c7610f46 0x1040938cbf0056 0x148420f83ed035a 0x11fc03b84d1199e) (w 0x18fc010810f0812 0x30456a895902ae 0x20c00b1136 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1117024664017092654),(3,98967590600839),(4,1761313),(5,186),(6,98967590600851),(7,657604719695413264),(8,8264965584027298873465),(9,940906972121243738287561424925),(11,76171514199766512782966991),(12,8265069134929467801622),(13,76170591704893950937120800),(15,1139547611030438101),(16,14362787926),(20,1950113617387192334),(21,14161666199),(24,963884132261617799),(25,76473413536700804084621358),(26,14564114486),(28,1288055334098911249),(29,59),(31,481939038346027019),(32,338960121915903731805476153840246184067104),(33,71282001424809546464822456326100729862),(34,70727473672761118013792288),(35,131957167751214),(36,15772278830),(37,2147663886),(38,1058469619772219438),(39,1695883),(40,503638508511055398339141680401106774147087),(43,58830448975883),(44,5111677306426959043516871779631136),(45,136901411921943),(46,20267261987),(47,47832447057946),(48,123709487775768),(50,1135039063265132751),(51,9298276029016866521177),(52,131955287965808),(53,1117024661265236065),(54,7180771335),(55,7896053228249101320345),(56,708177872693899419689763029024),(58,139100234809512),(60,932323193627697223),(61,704545),(62,139104396075040),(63,1360145915029348397),(65,9298122862643030794319),(66,12215206042),(68,503677388511116231226955227607761254891552),(69,132503030833198),(71,747771098652333547634081218592),(72,1117024661197946912),(74,100614307520609),(75,1116995521522630702),(76,8633923006042299793455),(77,851206170915110926),(78,42041865998561619045310321842992668718),(79,1085481321864765486),(80,16980033715),(81,113809051148334),(82,648596970684858415),(84,9298275971835483742250),(85,139104932561077),(87,4026990624),(88,9298276037814302195818),(89,76171219020335034714685486),(90,9150666053128401043562),(91,1504317179809054734),(92,6973711529760827613230),(95,9298276037806651170858),(96,102815948431406),(97,1441218405239021600),(98,851249057170858091),(99,842268248410013742),(107,1139547611097399503),(108,47834259308566),(109,1080966727187955758),(110,103366643605651),(111,1085497266796634158),(112,76171182126842483879706666),(113,7464233779847732975260494526357538),(116,10183021592041931055122),(117,487304290122598146655275915594655682838562),(119,1058448728111824942),(120,86446866914381592246206496),(122,1013428677844295887),(126,1058448727105191982),(127,16107331696),(133,23576710133417695477161994),(137,76171477306278366102020238),(144,123708950945945),(147,14228750536),(149,139104395567159),(150,132503030603822),(151,58830449360938),(153,68727060914218),(154,16711950369),(163,2535600812170845502468570789044230),(170,2170465432223050018738192322396182),(174,55497418974863670474089747485607215118),(178,30239724101655),(180,58492969225598849587237278143412977696),(183,123707273224246),(184,693613173064220714),(185,58491143595842385560922584426161643552),(187,136905372737743),(188,100616656707630),(189,129205167022126),(190,139103926231200),(191,100616522227758),(192,1139539913442271447),(193,247604632505755320172889169930),(194,157232310468622),(195,157232310435854),(196,96768433111086),(198,113809185431598),(199,96768164479022),(200,132503030800430),(201,467997858884264295008499187759),(203,93469629595694),(204,1117024661197520928),(206,43433863675930),(208,9150666037732418379808),(209,12214255649),(210,503677388511116231226955227608861504798754),(211,102815813951534),(212,97318255845422),(217,1135043461646614556),(221,15100805274),(225,97318256042030),(226,91819019944070),(227,94018043199622),(228,98416089710726),(229,138553498501153),(230,14905419600110310195234),(231,92918531571846),(232,95117554827398),(233,99515601338502),(237,93469830922286),(238,15100747921),(239,819748600200347694),(242,16711598166),(243,657603620183785518),(244,842273196212314158),(250,792727003308638254),(251,932341891231440942),(252,1008920128266493985),(253,96767157788718),(254,1396182408629755942),(255,842269898751303726),(256,100066833784966),(258,824251650273296430),(259,16979435552),(265,67707446776686066520481824),(266,1085470326748717102),(267,1139543212648169641),(268,1085481320791023662),(274,76473708761182023395762382),(275,1085468126920122414),(276,6936818045460759494702),(278,1008919572671488032),(279,17531121683048928624328710),(280,10994736881380184383498),(281,487342842400009478528807588689463179018272),(283,8633918497493259206703),(284,1085496717980688557),(285,62266395117722135832870958),(286,128654404575279),(287,810742502202130478),(288,1058448728715903022),(290,76473192009125537338515503),(291,123709286916303),(292,1062978719843835950),(295,3793263735438554786575352534868118),(297,450385803542265873),(299,9335137998015013806126),(301,166029410197518),(302,1085460428459401262),(304,72844680538322124657705006),(306,1121520016636371104),(312,968387733096554542),(315,9298240006267967332398),(316,1058448726903808046),(317,1139534413333635118),(319,824242854582894678),(320,8892398124745010528302),(321,9150427327159079993390),(322,9150517408498549981230),(324,824250549150687278),(325,842267148361449518),(326,8670987630975894478894),(327,1085458779393286190),(329,1085496716705276046),(335,16644489249),(340,13623975978),(343,100067639189650),(352,24831107122),(357,7969808679346279465096),(371,416),(373,132504976212001),(374,842273747042099354),(383,544999332492271641),(384,11208056902),(390,16107044897),(393,1085481322938507406),(394,136904298930380),(395,123709622419609),(396,15839617194),(406,247603725516224686323537100806),(408,129207784562827),(413,48384350666774),(437,972895731106496535),(438,1139547611097399374),(449,21475295264),(450,3691372558),(452,1288158699936997408),(454,1382623778508455942),(455,24696987749),(459,136903761952921),(461,132506252411092),(463,132505379938511),(465,47834058014734),(472,12027664488512367419398),(479,842273747646120104),(482,13873563898624420364361),(484,30788473274382),(485,1139547060267384985),(486,1548320),(490,128107467563142),(494,450385803542265870),(499,9335169526511544172698),(504,98967590625448),(509,9187564032779678744752),(511,1053957225595887754),(516,1288077325875019790),(525,1013429227600077003),(527,1121498023584948377),(547,9335169510566679634091),(556,1657386792058101839),(559,842273747042107549),(562,1024029),(567,98967926169768),(573,9335174030111171772494),(581,702641815480746017),(588,450403396600741920),(598,792357794184438938088222720032),(602,76473708756678421285077164),(611,123707608793245),(613,8892389116998886039767),(621,7895909108658951888924),(623,264949393471234821048244518918),(628,123709555376335),(639,428),(641,76171477306278363417411756),(643,100060860112928),(650,819754099772031030),(665,7140032177226189398194071995605024),(667,129207046365326),(669,927821796849270799),(670,927841581950885903),(676,5534662808035803062311),(685,53332220182560),(689,936862535436583047),(712,1693419988130267192),(714,108816532174566936275124262),(717,1396146123604934675),(718,131957033337000),(721,202317723697232),(744,139100771729565),(745,1139523969047036075),(748,76471457997162163891142791),(751,7785300018),(755,1612355194636296230),(756,14942407690241203429452),(757,8855504637148823773366),(760,968367938397724810),(762,4612194978516896579613),(763,202317723697256),(764,1711436585663037500),(776,1787947744971800582),(777,131957099724899),(791,112443752373287389384572978),(792,1823976541990764550),(796,1139547061341356205),(808,8855495585962928758799),(809,420),(810,116010692018355),(811,424),(815,1841990940500246534),(821,842273197286178962),(830,2147696662),(833,270241818984316942),(837,175929444237344),(840,21475328032),(841,508960090113040416),(844,1751918947952836614),(845,963884133267914886),(848,14315123789751604543522),(852,3416427),(853,458784),(855,1134986279256711183),(857,233649375363086),(866,7181254698),(870,30225064163442769520640010),(871,491552),(876,15975330753636013965329),(878,50180385232885341931806602774471393286),(879,1117005966950203407),(880,7181221926),(882,3186987),(884,15053106169082507141192),(886,1666400589724794930),(887,134704537428114),(889,30239724224526),(890,1823983689890152463),(891,3547439),(893,143617366974359995321851920390),(895,5608467799828595679289),(897,2028471242300489109506482273075206),(898,1751930493898776586),(900,3547447),(907,118211325395022),(908,7785431122),(911,15975330753636013965326),(913,123159127375905),(914,7583760416),(915,3547457),(918,16980058293),(932,3481935),(933,3514703),(935,128657893703713),(938,15033630753),(944,413),(945,3514711),(946,16174415905),(948,15100772385),(959,1053965465087115302),(964,1116972981198831736),(970,3481963),(971,11807051246232075632672),(979,10470228001),(980,819734300173066256),(981,1085481323139809415),(986,15033663521),(992,1288077325875019802),(995,3449191),(1001,68727597662268),(1004,8121098320),(1007,3154460710),(1048,13356136332435391340642),(1050,139100436193426),(1061,819735405792378934),(1064,1441288232415461408),(1085,132506923409578),(1088,1116992771535577142),(1090,1441220608355901472),(1093,123705259122711),(1164,166029410254865),(1166,2629919),(1167,43433863675926),(1168,1117015860474355808),(1169,175925551767584),(1181,1693419988130340952),(1186,76170222544830296958304288),(1188,3481959),(1191,1080963973643624487),(1193,136354475212833),(1196,3547423),(1197,166029947166762),(1199,7600878292671192629274),(1202,114363101986887),(1205,15033565217),(1215,1139543212648317130),(1217,1139513522008596634),(1222,2951834876849175216142),(1223,3449143),(1226,1139535512979595432),(1232,13893214362),(1233,3481903),(1234,11807033228536776048672),(1236,1135043459364593742),(1240,936862535235256395),(1243,8388870173),(1251,74962256181087482048790560),(1252,1080977167783157775),(1254,136351656902688),(1256,3514655),(1257,1117015865104793657),(1261,7248633898),(1265,1080977167783485511),(1266,12618500788002036047954),(1267,1053955569750753322),(1272,563016481458970684),(1275,102816485294234),(1276,1261643),(1282,1135035759427665981),(1287,128657893646432),(1291,76171477306278362813399208),(1294,132505715417264),(1298,15772278938),(1302,3449203),(1304,1612342547366469679),(1308,1288059731944095769),(1313,13208413754460539117647),(1314,8120623136),(1319,1135037413930401964),(1320,102816753819802),(1329,14094393491),(1330,14429937811),(1331,3416435),(1333,1666400589724663858),(1336,227),(1349,1139543212648317098),(1352,129206710821018),(1361,7583793184),(1363,139100771664029),(1367,1657393389933256784),(1368,196819158507561),(1370,128655075074102),(1383,819734300642893839),(1386,432),(1394,13356005721448725102666),(1397,134702725243050),(1409,15906554061),(1415,963884683359764680),(1418,130307229155533),(1420,1612355194636222534),(1424,891425031574052343069222174790),(1428,1288072926284955665),(1431,936862535503691847),(1432,117661704511693),(1436,886441239347352598669689995362),(1441,1053955576193826954),(1456,1654931),(1457,139104865886413),(1468,1053959974777635020),(1477,1612355193629237289),(1486,1378133375638200343),(1491,132506923581645),(1505,139104932552885),(1506,846779546498138282),(1510,16711844042),(1511,12550594707),(1514,15906521293),(1522,14564368538),(1529,14362992845),(1543,134702389682322),(1554,129207784562858),(1559,11031603344631304355874),(1572,175929444204576),(1573,119311374540934),(1576,129207784546474),(1577,113259361722383),(1581,1135030261869445181),(1592,56826413423925238221193362),(1595,9298244509318241452204),(1597,102816753819818),(1602,1139539913509134509),(1605,1121528812259319953),(1612,136355146301539),(1629,139104932954293),(1631,14094393501),(1642,9298280541963685331113),(1645,927841582420713487),(1647,202318260609132),(1652,196819762872358),(1668,138554169589859),(1680,1116991675178483832),(1687,8634040110076361064586),(1697,111063292403859),(1700,13557522589),(1704,846779546699481258),(1705,76473708756678421285118124),(1712,1139513522210095258),(1715,1053941280395296874),(1717,927840490828922958),(1718,927841584031326247),(1728,117659959230487),(1734,9335169526509195460789),(1735,1396163716999208998),(1749,123709421117645),(1751,932356183070220359),(1756,91284894117785883076034598),(1760,129206576603151),(1796,9334831712004035788945),(1800,1085481323140030609),(1801,8264983604474263158880),(1816,15771754635),(1818,1612347497450496047),(1823,1058457524204880006),(1831,9298122867041077305433),(1832,9298240005716868702286),(1841,114852565094405883485233181),(1850,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2500204 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1140208a050d9d 0x1c2020c901120a 0x1482022cad512b2 0x87c0ab80718552) (w 0x18fc02240ad8016 0x26dc41f40bb843e 0x10405680bb1212 0x1060198001008e)) (q (w 0x72a05dc0e111d1 0x104186874f0266 0x87c02380330176 0x1061b0800a8067) (w 0x2a070c35f0015 0x56c00540e782f6 0x3ce0ac800a81db 0x2a07bc1570015))) (q (q (w 0xcf400540f98672 0x4261a0800a8207 0x2a088c33f0015 0xd0c005411586ce) (w 0x46e01d8230822f 0x2a060c0c10015 0xab4005411d834e 0x48e199800a823f)) (q (w 0x2a092c3370015 0x2f0c005412995d6 0x4de531800a8263 0x8ba09ec1e90015) (w 0x31c4005413f8076 0x51601d8b9c8287 0x2a063c0c70015 0x2a9c0054149997e)))) (q (q (q (w 0x536528800a8297 0x2a0a7cc7b0015 0x350c0054151877e 0x55e01d8db882a7) (w 0x2a0accd610015 0x384c005415b83fe 0x5ae114800a82bf 0x2a0b6c1930015)) (q (w 0x35240054175846e 0x64e6a8800a82f7 0x2a0cacbc50015 0x2f3c005419b8482) (w 0x69e22f800a833f 0x2a0d5c2450015 0x26400540b98172 0x36e06d800a8133))) (q (q (w 0x2a0d6c2490015 0x2cc00541af84ae 0x3be077800a8167 0x2a06ec0dd0015) (w 0x17ac00541b185da 0x756532800a837b 0x2a0ecc5d10015 0x321400541e1932a)) (q (w 0x7ae130800a83d3 0x2a0f8c66b0015 0x131c00541f38472 0x82e01d86fa83ff) (w 0x2a106c2770015 0xc4005420f849e 0x87613c800a8063 0x2a110c27b0015))))) (q (q (q (q (w 0x27dc00542298506 0x25e04b800a845f 0x2a118c2850015 0x85400542358516) (w 0x8de146800a842b 0x2a11cce750015 0x3c400540fd81fa 0x9062ec800a81e3)) (q (w 0x142005c9830015 0x18fc46e403b8076 0x240443288cf02d2 0x1d243b0877111d2) (w 0x11c27f87630cae 0x2f32028c0330002 0x87c2b0812f07c6 0x4023801f00a2))) (q (q (w 0x5ee1f1817a82d3 0x1643098797025e 0x5a405d87610e3a 0x4323804700a2) (w 0x1b12019c033043e 0xcc3a787b502f6 0x8fa019c047043e 0xf340ca405183b6)) (q (w 0x18fc5f981bd1976 0x134c119889080b3 0x1dc410987c109ae 0x1d2456a89590ec2) (w 0x13fc3b186571292 0x33c55a861c8177 0x7920b4c105019a 0x16404281410176)))) (q (q (q (w 0x79202cc14b0f6a 0x256444a80bb8f82 0x2ec44e417b95aa 0x2b544ac817b00b2) (w 0x52c3da80850282 0x45c32a814880b3 0x14205dc0f7045e 0x1dc063c22f018e)) (q (w 0x5263e084090282 0x226c416852d0025 0x840a488951142 0x1d843e880bb0c7e) (w 0xcc02c8ad512b2 0x233a009c0470002 0x2ee482883d0bea 0x72c07b85611061))) (q (q (w 0x4c186874f0f6a 0x1e54000803300b2 0x6a000c0470cae 0x26dc41640138d26) (w 0x190c018401b9142 0xbcc01582f08067 0xd141f180af0a46 0x1dfc088812f03c6)) (q (w 0x3cc4748921141e 0xcc11a806b0472 0x16608e821f01b6 0x4740a4c6431a5d) (w 0xbc20a5c06b000a 0x3ec33e417b9aa6 0x3e4092817b03b7 0x5fc060814b0282)))))) (q (q (q (q (q (w 0x398c054417b80d6 0x6cc00980bb00ce 0x5ec0a580f70c86 0x87c06d87610fa2) (w 0x290c32188d68027 0x195c4a4806791d2 0x16400988ed1192 0x4e00080db008e)) (q (w 0x8e400880f3022d 0x16602782310066 0x2564054c0770309 0x50405dc19715aa) (w 0xc002817f0292 0x19c464414b80d6 0x195c4a4814b11da 0x4009805901b6))) (q (q (w 0x4e0008641008e 0x76408880c50395 0x254c3da80f701b6 0x1c8c10f805880cf) (w 0xa5c2b08a4302e2 0x1d3c06d895300ce 0x195c4a487b501ee 0x11c000801300f6)) (q (w 0x1912000c0010c82 0x7da009c23503aa 0x274c05740478322 0x39c5b18b4280cf) (w 0x220430b40c5823a 0x44206dcab51142 0xdac33e414b879a 0x123421f855b09a2)))) (q (q (q (w 0x9c41dc81270876 0x28c3d586450146 0x316c033417b8002 0x1eac0038d8d02f6) (w 0x410a80a3008e 0xb4c09d8850800f 0x63c01186790e5a 0x1d8438e81fb143a)) (q (w 0x3cc0e381251b1a 0xb2a023c001023a 0x6dc2f8803d09f6 0xf608e812d139a) (w 0x363401e80a9008d 0x3cc0e38ad512b2 0x50409280f7023a 0x97201ec0010c8a))) (q (q (w 0xf41f880478152 0x2b544ac8001042a 0x50408e80f3038e 0x2b544ac8046807b) (w 0x291436f8184808f 0x6c50b8067825a 0x410a803d008e 0x71c0038ad512b2)) (q (w 0x49407b811d01e6 0xf60a580e70282 0xe7c3d58b31024d 0x39409b40478146) (w 0x5ee01e8235026f 0x7564748a0f02e1 0x1415781d700e9 0x32643108d0883af))))) (q (q (q (q (w 0x177c516861d03ae 0x5ec28f84850ca6 0xa5c0738001042a 0x7c201ec03d01f2) (w 0x7845454137826e 0x1dc17d83c882f7 0x75e0c880510a2a 0x6a03ac21500e9)) (q (w 0x13fc4e8807500ce 0xf3408181c9000e 0x3b4079815b0322 0x4042814101ee) (w 0x4dc0cd4007807a 0x39c3da80f7007b 0x1e14f800680eb 0x3c201ec0e70079))) (q (q (w 0x198401a8691123a 0xd141b88129029e 0x2352078c0e70042 0x62041c8ef0106) (w 0x198426883971b02 0x3c40c98103181e 0xa0401e80f701e6 0x21ec18c8075035e)) (q (w 0x8410a80e70092 0x1c0008a710c7e 0x6a4625843a8033 0x2f941fd8047073e) (w 0x11e31f89a101ae 0x6dc09c89450efd 0x251203ac0e1059e 0x75409d81b902ce)))) (q (q (q (w 0x1d40888297058a 0x78c100802d0046 0x161432e8431031e 0x18241f8843f0a42) (w 0x18fc10a8cd50c16 0x8e042821f013e 0xcec72789b709b5 0x4ec6c081b902ce)) (q (w 0x44414b82c503aa 0xf540178025079a 0x1984302843b0742 0x6a4237814d0c6a) (w 0x293c03980230322 0x11c00b839917ca 0x8410a8085043e 0x27c02780190c7e))) (q (q (w 0x6a00bc001000e 0x6e56a89590f82 0x6c06b805f0069 0x8400b814101ee) (w 0x25ac00380010c7e 0x2de200bc001013e 0x16643048b610826 0x18fc0ac800d0322)) (q (w 0x37c58181268037 0x3354059823b0b2e 0x394248801b000a 0x18fc09e8d2f0a3e) (w 0x3940a5401b842a 0x18fc09e851f1a5e 0x8e00c8017000e 0x212c1d48301051d))))))) (q (q (q (q (q (q (w 0x257c3e0889b1122 0x3cc012cad512b2 0x84011814101da 0x5c00380010c7e) (w 0x4b400d40238032 0x8c3da896b01ee 0x40038019002e 0x7ac5388236800f)) (q (w 0xbc200bc0e70336 0x53c0e9821d02fe 0x544081817b06e2 0x3b4079815b0116) (w 0x39c11381a7002e 0xf8c36288e8802f 0x63c04b8b61012a 0x56400681790322))) (q (q (w 0x30410f8239002e 0xcc3208059038e 0x4341c64019809e 0x12c0578145007e) (w 0x283c0ea87fb11ae 0x25c04a885b11d2 0xcc10c818f00ee 0x5e450b401b8c82)) (q (w 0x5ac1a2821f0036 0x71c32180190192 0xcc02c80c1009e 0x1c0008641002e) (w 0x2e40c682048033 0x5ac00c87b512d6 0x1b3a00cc0070066 0xd1400c812d12d6)))) (q (q (q (w 0x4003803302d6 0x3140d881888033 0x5e4178401b8c82 0x47c0cf8a170a06) (w 0x30408e86431a5e 0x8e00d8641002e 0xa5c50786ed11dd 0x8a408b81890512)) (q (w 0x194c516801b0046 0x52a011c0170c82 0x8c045819102a2 0x72c31087188047) (w 0x158428f801b090a 0x254c3a7896b025a 0x5c32080190046 0x16200bc0070002))) (q (q (w 0x63a00cc033038e 0x7d411a817f0152 0x256407b87b50282 0x1c00b80f315aa) (w 0xbcc0ed82f08037 0x1ed40a081c30d56 0x22c0a8801701ee 0x1c000801b0322)) (q (w 0x4600887888047 0x3cc00880230481 0x644045801701da 0x400386410036) (w 0x14cc13f820e8047 0xb63b0877102e6 0x40a017c465106d 0xbc367802d068a))))) (q (q (q (q (w 0x54432180230106 0x6c045812d0322 0x5fc00c80f70f6a 0x5c07680f30022) (w 0x600380010c82 0x1e25680c31139 0x232a00bc1331141 0x1e14590401988b2)) (q (w 0x279a00dc7050216 0x158459c40239ca2 0xbe0028d2e805b 0x147a009c0130109) (w 0x1914290841b01ea 0x111c290403f8002 0xa5c2b08170808f 0x2fc00383450222))) (q (q (w 0x1d8438e821f0162 0x34bc28f848d008e 0xfc09e81f101ce 0x13141cd8013000a) (w 0x39c697851f091a 0x4c00281f1027a 0x49a002c001007e 0x154a003c2470ac6)) (q (w 0x63a009c52107fe 0xfe63b8a170422 0x20b4450835b0d21 0x2c0c0de404782de) (w 0x494073867b013a 0x226c00b889c80b3 0xee407a84ce802f 0x1f04445802109ee)))) (q (q (q (w 0x13fc4e8867d01f6 0x8d402c801700bf 0x140a0800101e6 0x10ea02cc0e7043e) (w 0x8d2039c0a30772 0x11a4322807301e6 0x166002800100b2 0x185c03082ff1931)) (q (w 0x1214268803509ee 0x6f45818bd5162a 0x28b433c867b0c3e 0x4cc40040618ca6) (w 0x222c0ee86af1006 0x27440c2867d1652 0x18400b802309fe 0xfc03380468047))) (q (q (w 0x1d8438e818500ee 0x89401fc4ff13a2 0x50400080230c8a 0x1409280c1043e) (w 0x133a02cc0e700b2 0xf440778e3f004e 0x155c05e8481052a 0x6bc32281810aa6)) (q (w 0x31442dd80490002 0x9e53881ad04be 0x180c32284cb0aa5 0x1464013820d0502) (w 0x42dd81ad02b6 0x142013c0f314e2 0x50427f89d10152 0x20d40818041000a)))))) (q (q (q (q (q (w 0x16407980010442 0x179c44e4051800a 0x65c02f81e31136 0x27440c2807703be) (w 0x17e32b894909fe 0x44c0eb80a303a5 0x8c40ad805f042a 0x3cc07681410002)) (q (w 0x1440028059004e 0xd1406186de80bf 0x1860c2888b03ba 0x226c45089f11139) (w 0xd140308067913e 0x58451c80e880c3 0x92c126806702c6 0x14c34c813f0d7e))) (q (q (w 0x6541598023037e 0x19f40b4801500c2 0x1c740a08001030a 0x13fc4e887610d92) (w 0x9c02f8653145a 0x3dc02881b300b2 0x85401f4023800a 0x9c028805f0046)) (q (w 0x16400281410002 0x156418b81b4800b 0x3dc0d686030aa6 0x39c0ad812d10f6) (w 0x19f40ee8d808047 0x9e010814112be 0x19f4393810f008d 0xa7c002403f95aa)))) (q (q (q (w 0x11e07b8768800b 0x1460cd80a10419 0x167200fc01f09d1 0x12a4330813b0436) (w 0xe5428f802b0dde 0x36ac18a8235000e 0x30420f80010c7e 0x20f42328904800f)) (q (w 0x1dc00380ff008a 0x274410f80170812 0xc5400f802109fe 0x29c4028863f1b56) (w 0x422003c0010242 0x1e0028007079a 0x36ac18a846b0aa5 0xe0a015c0010c7e))) (q (q (w 0x6d4056881f05f2 0x31c10f80170056 0x13fc4e8818700ee 0x7c1328ad50e4e) (w 0x29c40288dab062a 0x431f80071b02 0x27940104007800a 0x4c015c4d109ea)) (q (w 0x13fc3b1851f090a 0x1c5388051027a 0x12003c001000a 0xe6a009c00102ee) (w 0x121424887630056 0xf428f8d2f09fe 0x4f4003863f0026 0xfa003c001000a))))) (q (q (q (q (w 0x846d58315003e 0x400280490c7e 0x9a009c0070282 0x1400380130c7e) (w 0x5dc01240138002 0x4c011863f0042 0x1c0a080f301da 0x4d45388001000a)) (q (w 0x8e2002c001000a 0x13407e819b1c62 0xf22003c0050002 0x190469081dd0dfe) (w 0x73c0f380a70916 0x3b429d81d103a6 0x402680f701e6 0x1c0a08049000a))) (q (q (w 0x4e1e6816a800f 0x6ea00fc0050066 0x7e000801f0316 0x12011c6430009) (w 0x7fc3b440138026 0xbc00080130316 0x1c00f8023023a 0x34bc03180c68027)) (q (w 0x4c08b811f0a42 0x14003801f0046 0x61400a867c800f 0xe0a009c4ff13a2) (w 0x19f407d82f105e6 0x3cc11a817f008e 0x1c07c81410002 0x560028ad50e4e)))) (q (q (q (w 0x11c00a83cd0205 0x2ea00fc0070002 0x3b411c402382fe 0x1c00a81410046) (w 0x40238005003e 0x2c3b44001800e 0x3cc07681d2800b 0x2e48c87a8800f)) (q (w 0x4540cc80050f69 0x174a002c3450246 0xabc32a81531522 0x662002c0050222) (w 0x96425a4015868a 0x1ed200ac0150cf6 0x62c0be823d1c12 0x160008005002a))) (q (q (w 0x195c3ef89a30015 0x1610f80050002 0x2e135853d04d9 0x5603286571346) (w 0x7e10f800114e2 0x2c405f8a45002d 0x7c03880b08047 0x612002c005043e)) (q (w 0x45a00fc04b02ca 0x16002851f0caa 0x2e0008a250015 0x9a40a180c90db9) (w 0x248c0058025843e 0x1c9415d83450e3a 0x2b5438f808d1546 0xe3c32b89a300ba)))))))) (q (q (q (q (q (q (q (w 0x2e00087610f46 0x141c0058a251121 0x30bc0ab400b8002 0x87c4ad40278496) (w 0xae00086571346 0x50c06481ed0db9 0xd1438e89230056 0x23455187250576)) (q (w 0x268c02e8ad50e3e 0x1d843d1838f0cae 0x5c2017c0010057 0x50c33e821f01a2) (w 0x226c01d80c902d2 0x191c38f802f156a 0x299c56a8663000a 0x195c4d1805d05ce))) (q (q (w 0x2a8c39282bb068a 0x43b087a3071e 0x1b74367400b8016 0x2744328801e805f) (w 0x2c000889d09fe 0x252403f80888077 0xb9c32b8a671346 0x227401d86131202)) (q (w 0x198c005886911ea 0x2e00286470002 0xf7404680250029 0x248c1c7834505ea) (w 0x29c4551872500ba 0x268c3b087a30e3a 0x19466d40158cae 0x96424889707ba)))) (q (q (q (w 0x46a00aca71002a 0x1e466d403b8dca 0x2b9413486e100ee 0x5c44d83dd155e) (w 0x212444b88a1156a 0x1e8c17386a90056 0xb7a00ac0150ec2 0x2722015c29b05ea)) (q (w 0x1aaa01ec01f00ca 0x184c480807f01d6 0x263c015803d007f 0x194c4e889a31292) (w 0x22744a784ff0cae 0x2c00a886911ea 0x14323800114e2 0x2e08a806e800b))) (q (q (w 0x62c3aa80090f6a 0x87c08b4015826a 0x1160f68000807b 0xb9413582970079) (w 0x68c03d810f008a 0x194c4c786571346 0x1f4002c0050002 0x195c4d1895a808b)) (q (w 0x23e464c81a4808f 0x1aac3678a450496 0x25242f98047037e 0x1263298a2d0cae) (w 0x276a026c0010cc6 0x9a40144051840e 0x224403b831280b3 0x160c1d085070e3e))))) (q (q (q (q (w 0x1b643f8805100b2 0x212444b8ab51136 0x195c4a48ad5009a 0x14022804d8002) (w 0x2e9c283847a808b 0x322c467405f8002 0x692030c8011ace 0x158471a807f0ad2)) (q (w 0x24c04080610d56 0x17cc4ad81bf070a 0x195c4a489a30c8e 0x198c0958653145a) (w 0xd4283836c80c3 0x11402f806180c2 0x1160028a710002 0x242a02fca2519b5))) (q (q (w 0x274400f4063948a 0x2894469401f89fe 0x400f8093148a 0x2b5444b802880cf) (w 0x19c02fc05f00df 0x60c0aa40678002 0x2e2c3ef822b0446 0x21c447e89050ac2)) (q (w 0x7b40fe86571292 0x1642038c653131e 0x5a417d81470ad2 0x194c51687610f86) (w 0x1ce00f808d0c42 0x1ca03ac46d12c9 0xbec17182df0382 0x7b4329898f00e2)))) (q (q (q (w 0x24c18988d280e3 0xe1440283a100ee 0x21b464c82531462 0x195c4a4807111f2) (w 0xcb2039c00100e3 0x4bc03685c700aa 0x1c0a02ac6f313b6 0xadc3e985f9081e)) (q (w 0x1b82036c0d50416 0x15c03681ef003a 0x13fc4e8804b030a 0x194c51686190fa2) (w 0x1f0c32b8949078a 0x1ba43e9401d8ec2 0x82c32f8895056e 0x2340438cdb0226))) (q (q (w 0xf1406a801d00ee 0x227c440889b0c32 0x225c06d88a1156a 0x252451680731092) (w 0x1d8432b86530f86 0x114002800100ce 0x7b402d82e4803b 0x19e0008653131e)) (q (w 0xf1c1d882091b1d 0x7b4518857f0b2a 0x1e606c81e480db 0x1b42b382f7005d) (w 0x1bd432f878b0e76 0x21c04686470be6 0xa8c00f80931346 0x16c17180670536)))))) (q (q (q (q (q (w 0x194c4c786571292 0x19c0e0800103da 0x1e2017c005003a 0x158430a880100ea) (w 0x197c3c5873b00da 0x19c0e082a30dea 0x252432385f300b6 0x1dc329898f0cae)) (q (w 0x2040438093011a 0x137c02a40678002 0xb9406882b51562 0xf1c00d867d05c6) (w 0x214c2b08e350dc2 0x19c46788d51196 0x7c0468093010e 0x252432385f303da))) (q (q (w 0x4329898f0cae 0x1560148ad48037 0x1fc46458cdb00dd 0x21240f9851504a6) (w 0x11b40164067912e 0x1bc03b8cdb159e 0x195c4a480671136 0x4022801d005e)) (q (w 0x1bca00ec00514e2 0xc4c175402d807a 0x185403c83a10eca 0x197c3c5873b00da) (w 0x23404980870dea 0xa7c323802d00ee 0xb940e082970546 0x195c3298949131e)))) (q (q (q (w 0x43c2f9800103da 0x1400e807b0346 0x7610f822e800b 0x40f680050fbe) (w 0xbe01d86a0805b 0x312417b802704d5 0x16142fb40279546 0x32ec31985bd0cc2)) (q (w 0x212433180e3113e 0x17a01dc2f3112e 0x42a016c001005a 0x1b84115803d878e) (w 0x10741c781551c6a 0x17417b89a504d6 0x2ac0d080911892 0x1d843d1871d0082))) (q (q (w 0x7b432b89491346 0x126408581548083 0x15a411581bf0b16 0x195c4a48e35078e) (w 0x244022c1ed0dc2 0xba011c0b10046 0xe3c1258045010e 0x17417b826b070a)) (q (w 0x1e8c38e8aa31892 0x7b432b89a30ec2 0x21a447a803e805f 0x1040118647005e) (w 0x25244d182b303da 0x26c409740238cae 0x1f6413483a1087e 0x195c4a485e71632))))) (q (q (q (q (w 0x2cbc370403f80ee 0x2b9402c843f07c6 0x2ac4508017155e 0x1dc66d803f113e) (w 0x226c55183dd068a 0x212444b889d156a 0x1e8c3ca802d0046 0x43b0865715aa)) (q (w 0x1acc32b4023800a 0x116082859a8083 0x1a4200ec01d008d 0x1b42b0811b0496) (w 0x197c373873b0f1a 0x11404680930c22 0x6fc32381ed0be6 0x1c74023838500a6))) (q (q (w 0x263c32b89490ec2 0xb403980010ca6 0x4c402440458046 0x8c00280450cc6) (w 0x1b32022c001005a 0x12c115822302d2 0x195c4d1804104de 0x1b82020c653145a)) (q (w 0xf8c1d085af00b2 0x2b3c23684390876 0xacc020807719b6 0x225c32b879515aa) (w 0xb4022889b156a 0x8e00280010046 0x8c0d1801d0001 0x51c4024005800a)))) (q (q (q (w 0xa4c04087eb0ffa 0x1dc009805b00c6 0x433e8105003e 0x214c0a38716803b) (w 0x8400e88d51196 0x19f4009810f020a 0x504000819d003e 0x37040c2401d800a)) (q (w 0x22443f889d108da 0x225c0ce825309fe 0x504000801d1092 0x248c36e401d800a) (w 0x232c429802b0d16 0x4140f680651392 0x67433e8013030a 0x2744002814114e2))) (q (q (w 0x268c3b0871d09fe 0x74329898f0cae 0x400e80250002 0x49433d401d94e2) (w 0x29c400fca8b0bae 0x43c29b80208047 0x27440c280770cfa 0x96002814109fe)) (q (w 0x9ac345824b0235 0x272442986f50dd6 0x61404380251ada 0x274438e89a3020a) (w 0x13fc3b086570cfa 0x504000819d0046 0x9600e85a1000a 0x404318870b0615))))))) (q (q (q (q (q (q (w 0x18fc1018021020e 0x38c01d889f0a2a 0x21c3928aa30576 0x27443d1818503d2) (w 0x13fc3b0867d0026 0x198c2d0814114e2 0x401a88971092 0x1400e8023113a)) (q (w 0x16240854013804a 0x15fa00ece350dc2 0x21a43098a31007a 0x860f686571292) (w 0x4009801b00e1 0x84015802e8037 0x61404381ed0036 0x140a0819d0cfa))) (q (q (w 0x194c4c784ff13a2 0x18200dc0010026 0x8e33180490262 0x9a00ec1ed0039) (w 0x17400e88f10056 0x21c0f680230042 0x50433e819d030a 0x256437b87610e3a)) (q (w 0x194c3e38ad50e12 0x4c002801b0002 0xaec01f862e8037 0x1c746248aa3028a) (w 0x763298a2d0ec2 0x7444e80d70099 0x224444d8035156a 0x1bd43de86fd033a)))) (q (q (q (w 0x194c516867d02d2 0x25640028141030a 0x2124009800115aa 0x160a00ec6630036) (w 0x9a42d183e31b5e 0x227400b85bf15ca 0x194c3e387610f46 0x226c55a82e70d52)) (q (w 0x2ce200bc8a100ee 0x1dc00e801708da 0x6740c287f11122 0x1f1c00d8ab50072) (w 0x50456a865312b2 0x4e00080050026 0x38c46940178c86 0x1c94551838f0932))) (q (q (w 0x4a00dc7610f46 0x41c0ae401d8c82 0x237c025818513c6 0x17400d89c911a2) (w 0x2b544e8874b0dee 0x1684000866309fe 0x126200dc01d002e 0x863b087a3071e)) (q (w 0x8446f89e302b9 0x24c48f819d0196 0x732011c4ff0e96 0x172c2e683070bd2) (w 0x337c44286ab1276 0x234446988c71352 0x17401188cb11aa 0x1c9c37b87a30f86))))) (q (q (q (q (w 0x7400d8ad50ec2 0x6e2d08001002e 0x46401b85490af9 0x314c2b085e70b0e) (w 0xf7446989c700ee 0x64035805d0932 0x8b437b87a30f8e 0x2d456a87610ca6)) (q (w 0x6c0008013003a 0x21a44e483dc8033 0x400c801b91ea 0x1fdc0ee88148033) (w 0xe3c46982530612 0x1e8c02e87250042 0x7456a87610dee 0x400d80190002))) (q (q (w 0x6e1d4815c8033 0x51c06980d114d5 0x28b433e804b011a 0x33c2ef40218ca6) (w 0x2340a34023819a 0x85c0a88110804b 0x2634341843f068a 0x2a2c00f83e3043e)) (q (w 0x9e0f9800112fe 0x13fc08681070085 0x238c1d4891f033a 0x24c01388710c86) (w 0x9e2d0800114e2 0xae6b5815102b1 0xa4433d8c530135 0x175c1f3821f0056)))) (q (q (q (w 0x9c46a8a8b003e 0x7400c801303e6 0x1c7a00fc00114e2 0x1bdc049825b11f2) (w 0xc0a4402795aa 0x6740a081ab012a 0xc472871e8007 0x2b5437b809304b6)) (q (w 0x2dc2a94003804e 0x2de429084a507c6 0xc5b182250a3e 0x50404984ff0e96) (w 0x1c7a001c001033a 0x24c12d800311fa 0xe0008ad50dee 0x144325805919d1))) (q (q (w 0x18e404c82970c32 0x158436786ab068a 0x232c46988d5119e 0x194c3e38a2d0006) (w 0x64009801f15aa 0x6a001c01d0002 0x190c46c40198196 0x13fc3a580190052)) (q (w 0x2b5437b809304b6 0x1684000891f033a 0x8c01283dc8033 0x214c46989a90042) (w 0x400c801b9196 0x7bc10540198cc6 0x23c41608ce900ae 0x221402a85690ace)))))) (q (q (q (q (w 0x67412d80cb004e 0x1bdc3938093123e 0x194c51687c715aa 0xc33180190036) (w 0x4c16a8001003a 0x13c11c81748007 0x37404740198002 0xd14081821f038e)) (q (w 0x1a411c80011546 0xc56a86f7009e 0x4c00180330026 0x2c3c708800c8037) (w 0x3cc0a9846d02da 0x309434d81c7014a 0x7cc00083f70712 0x6c32183310062))) (q (q (w 0xc27f89d114e2 0x77418f400d8026 0x4407d800f05e2 0x19f401c81c5039e) (w 0x8e40a080f3000e 0x2744000804f0032 0x3400b803109fe 0xe00e80030026)) (q (w 0x4d400a80f70f69 0x2e07b800a800f 0x62c1e581ff0f4d 0x2c3aa400d8006) (w 0x240c5800d0f6a 0x1e00180070006 0x3dc04989f90745 0x2603d87b50e46)))) (q (q (w 0x7fc00080030ed2 0x4001818b0012 0x1940fc80188003 0x1ed407b8a71000a) (w 0x1e00380010006 0x62c0ff80030ed2 0x12003c0070006 0x1600187b501ee)) (q (w 0x2540af8a250031 0x7e43da864112a6 0x15640018001000a 0xc0c5876508da) (w 0x1000e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h24 h31 h32 h51 h55 h57 h59 h61 h79 h95 h96 h97 h109 h110 h111 h119 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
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
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u115 := (R u51 Z2594 51)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2500204 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3913,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z967 u115 115),Z1905,Z2898⟩,⟨⟨(R u15 Z308 15),Z4026,(R u15 Z308 15),(R u15 Z308 15)⟩,(R (R Z1180 u95 95) u119 119),Z2060,(R u63 Z3235 63)⟩,⟨⟨(R u15 Z519 15),Z4158,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u32 Z1406 32),Z2262,Z3574⟩,⟨(R (R u15 Z745 15) u31 31),(R u32 (R (R Z1630 u24 24) u31 31) 32),(R (R (R u51 Z2619 51) u55 55) u59 59),Z3789⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3936,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1025,Z1962,(R u57 Z2966 57)⟩,⟨⟨Z342,Z4049,Z342,Z342⟩,(R u57 Z1248 57),(R u34 Z2134 34),Z3323⟩,⟨(R Z560 u79 79),Z1447,(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3616⟩,⟨(R u32 Z789 32),Z1746,Z2700,Z3823⟩⟩,⟨⟨⟨Z185,Z3959,Z185,Z185⟩,Z1069,Z2013,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z401,Z4095,Z401,Z401⟩,(R u82 Z1316 82),(R Z2196 u59 59),Z3424⟩,⟨Z618,(R (R Z1497 u95 95) u125 125),Z2446,Z3670⟩,⟨(R u18 (R u1 Z838 1) 18),Z1799,Z2756,Z3854⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4003,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1119 82),Z2041,(R Z3123 u128 128)⟩,⟨⟨(R u65 Z449 65),Z4122,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1364 u31 31) u59 59),Z2233,Z3496⟩,⟨Z692,Z1533,(R u57 (R u51 Z2499 51) 57),Z3721⟩,⟨(R u82 (R Z916 u66 66) 82),Z1850,Z2789,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3918,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z985 18),(R u34 Z1912 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u15 Z315 15),Z4032,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1214,(R u57 Z2080 57),(R u63 Z3267 63)⟩,⟨⟨Z528,Z4164,Z528,Z528⟩,(R u32 Z1413 32),Z2268,Z3579⟩,⟨(R (R u15 Z750 15) u31 31),(R u34 (R u1 Z1666 1) 34),(R u51 Z2653 51),Z3797⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3942,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1038,(R Z1982 u55 55),(R u57 Z2972 57)⟩,⟨⟨Z353,Z4056,Z353,Z353⟩,Z1262,(R u98 Z2152 98),Z3331⟩,⟨Z565,Z1464,Z2343,Z3620⟩,⟨(R u32 Z796 32),(R u51 Z1763 51),(R (R Z2721 u55 55) u61 61),Z3829⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3983,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1074,Z2019,Z3085⟩,⟨⟨Z406,Z4105,Z406,Z406⟩,(R u82 Z1325 82),(R u123 Z2210 123),Z3451⟩,⟨(R u15 Z630 15),(R u32 Z1502 32),Z2456,Z3684⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1810 34),Z2763,Z3862⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4009,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1141,Z2045,Z3197⟩,⟨⟨(R Z483 u2 2),Z4136,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u123 Z1376 123),Z2242,Z3522⟩,⟨(R Z719 u110 110),Z1545,(R u34 (R u18 Z2557 18) 34),Z3745⟩,⟨(R u51 Z926 51),(R Z1874 u45 45),Z2799,Z3896⟩⟩⟩,⟨⟨⟨⟨Z88,Z3923,Z88,Z88⟩,(R u82 Z1000 82),(R u98 Z1932 98),(R u57 Z2920 57)⟩,⟨⟨Z319,Z4038,Z319,Z319⟩,Z1227,(R u109 Z2097 109),(R u63 (R u32 Z3271 32) 63)⟩,⟨Z532,Z1428,Z2272,Z3593⟩,⟨(R u32 (R u15 Z780 15) 32),(R u34 (R Z1729 u2 2) 34),Z2664,Z3803⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3947,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1048,Z1988,Z3003⟩,⟨⟨Z380,Z4061,Z380,Z380⟩,(R Z1286 u121 121),Z2170,Z3339⟩,⟨Z597,(R (R Z1473 u31 31) u61 61),(R Z2354 u45 45),Z3637⟩,⟨Z818,Z1768,Z2736,Z3835⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3991,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1094 18),Z2028,(R Z3092 u59 59)⟩,⟨⟨(R u1 Z423 1),Z4110,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1332 82),Z2223,Z3464⟩,⟨(R u109 Z651 109),Z1510,Z2479,Z3690⟩,⟨(R u82 Z902 82),(R u98 Z1826 98),Z2776,Z3873⟩⟩,⟨⟨⟨Z288,Z4015,Z288,Z288⟩,(R (R Z1155 u31 31) u55 55),Z2052,(R Z3201 u61 61)⟩,⟨⟨Z497,Z4143,Z497,Z497⟩,(R Z1388 u95 95),Z2253,Z3539⟩,⟨(R Z723 u110 110),(R Z1552 u96 96),(R u98 (R u82 Z2583 82) 98),Z3758⟩,⟨(R u51 Z937 51),(R u109 Z1886 109),Z2805,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3931,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1011 82),(R u98 Z1950 98),(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨Z330,Z4043,Z330,Z330⟩,Z1236,(R u34 Z2119 34),Z3317⟩,⟨Z546,Z1440,(R u109 Z2320 109),Z3602⟩,⟨(R u15 Z784 15),(R u98 Z1739 98),Z2691,Z3810⟩⟩,⟨⟨⟨Z173,Z3953,Z173,Z173⟩,Z1058,(R (R Z2008 u111 111) u119 119),(R Z3013 u121 121)⟩,⟨⟨Z389,Z4081,Z389,Z389⟩,(R u18 Z1297 18),Z2185,Z3385⟩,⟨Z614,Z1490,(R u63 Z2399 63),Z3644⟩,⟨(R (R Z828 u79 79) u96 96),Z1790,(R Z2751 u125 125),Z3842⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3996,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1109 82),Z2034,(R u123 Z3100 123)⟩,⟨⟨(R u65 Z441 65),Z4116,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1344,Z2229,Z3489⟩,⟨(R u109 Z663 109),(R u32 Z1515 32),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3704⟩,⟨(R u82 Z909 82),(R u98 Z1837 98),Z2782,Z3880⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4020,(R u15 Z302 15),(R u15 Z302 15)⟩,(R Z1176 u95 95),Z2056,(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4149,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u32 Z1400 32),Z2257,Z3553⟩,⟨(R u15 Z731 15),(R u32 Z1625 32),(R u51 Z2598 51),Z3764⟩,⟨Z951,(R u109 Z1893 109),(R (R Z2881 u24 24) u55 55),Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3914,(R u65 Z24 65),(R u65 Z24 65)⟩,Z970,(R u34 Z1906 34),Z2901⟩,⟨⟨(R u15 Z309 15),Z4027,(R u15 Z309 15),(R u15 Z309 15)⟩,(R (R Z1181 u95 95) u119 119),Z2063,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z522,Z4160,Z522,Z522⟩,(R u32 Z1407 32),Z2265,Z3575⟩,⟨(R (R u15 Z747 15) u31 31),(R u32 (R (R Z1631 u24 24) u31 31) 32),(R (R (R u51 Z2620 51) u55 55) u59 59),Z3791⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3938,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1027,Z1965,(R u57 Z2968 57)⟩,⟨⟨Z345,Z4051,Z345,Z345⟩,(R u57 Z1251 57),(R u34 Z2135 34),Z3325⟩,⟨(R Z561 u79 79),Z1452,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3617⟩,⟨(R u32 Z791 32),Z1751,Z2707,Z3826⟩⟩,⟨⟨⟨Z186,Z3960,Z186,Z186⟩,Z1070,Z2014,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z402,Z4099,Z402,Z402⟩,(R u82 Z1319 82),Z2198,Z3427⟩,⟨(R u15 Z619 15),(R (R Z1499 u95 95) u125 125),Z2448,Z3680⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1800 34),Z2757,Z3858⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4004,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1120 82),Z2042,Z3177⟩,⟨⟨(R u65 Z450 65),Z4123,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1366 u31 31) u59 59),Z2235,Z3500⟩,⟨Z695,Z1534,(R (R (R Z2538 u97 97) u115 115) u121 121),Z3722⟩,⟨Z917,Z1852,Z2793,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3920,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z997 82),(R u34 Z1916 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z316,Z4033,Z316,Z316⟩,Z1215,(R Z2086 u45 45),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u15 Z529 15),Z4167,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1418,Z2269,Z3586⟩,⟨Z777,(R u34 (R u1 Z1668 1) 34),(R u51 Z2654 51),Z3799⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3943,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1039,(R Z1983 u55 55),Z2977⟩,⟨⟨(R Z376 u24 24),Z4057,(R Z376 u24 24),(R Z376 u24 24)⟩,Z1267,(R u98 Z2157 98),Z3333⟩,⟨Z592,(R (R Z1469 u31 31) u61 61),Z2344,Z3632⟩,⟨(R u32 Z797 32),Z1764,(R (R Z2722 u55 55) u61 61),Z3830⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3984,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1081 18),Z2020,Z3086⟩,⟨⟨(R u1 Z417 1),Z4106,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1328 82),Z2211,Z3460⟩,⟨(R u15 Z632 15),(R u32 Z1503 32),Z2458,Z3686⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1811 34),Z2767,Z3864⟩⟩,⟨⟨⟨Z244,Z4010,Z244,Z244⟩,(R (R (R Z1151 u24 24) u31 31) u55 55),Z2046,(R Z3198 u61 61)⟩,⟨⟨Z486,Z4137,Z486,Z486⟩,Z1381,Z2247,Z3524⟩,⟨(R Z720 u110 110),Z1546,(R u34 (R u18 Z2560 18) 34),Z3746⟩,⟨Z934,(R Z1877 u45 45),Z2800,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3924,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1007 82),(R u98 Z1937 98),(R u57 Z2921 57)⟩,⟨⟨(R u15 Z320 15),Z4039,(R u15 Z320 15),(R u15 Z320 15)⟩,(R Z1229 u96 96),(R u109 Z2103 109),(R u63 Z3272 63)⟩,⟨Z536,Z1429,Z2273,Z3594⟩,⟨(R u15 Z781 15),(R u98 Z1735 98),Z2665,Z3805⟩⟩,⟨⟨⟨Z139,Z3949,Z139,Z139⟩,Z1051,Z1997,Z3004⟩,⟨⟨Z382,Z4063,Z382,Z382⟩,Z1288,Z2172,Z3341⟩,⟨Z606,Z1478,(R u63 Z2388 63),Z3639⟩,⟨Z821,Z1777,(R (R Z2747 u119 119) u125 125),Z3837⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3993,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1103 82),Z2029,(R Z3093 u59 59)⟩,⟨⟨(R u1 Z424 1),Z4112,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1334 82),Z2224,Z3465⟩,⟨Z652,(R u32 Z1512 32),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3696⟩,⟨(R u82 Z903 82),(R u98 Z1827 98),Z2778,Z3874⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4016,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1156,Z2053,Z3221⟩,⟨⟨Z498,Z4144,Z498,Z498⟩,Z1394,Z2254,Z3540⟩,⟨(R u15 Z725 15),(R u32 Z1618 32),(R u98 (R u82 Z2586 82) 98),Z3759⟩,⟨Z938,(R u109 Z1887 109),Z2859,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3932,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1012 82),(R Z1955 u110 110),(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨Z332,Z4045,Z332,Z332⟩,(R u57 Z1239 57),(R u34 Z2122 34),Z3318⟩,⟨Z547,(R Z1441 u96 96),(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3613⟩,⟨(R u32 (R u15 Z785 15) 32),(R u98 Z1740 98),Z2692,Z3813⟩⟩,⟨⟨⟨Z175,Z3954,Z175,Z175⟩,Z1063,(R (R Z2009 u111 111) u119 119),(R Z3015 u121 121)⟩,⟨⟨Z395,Z4085,Z395,Z395⟩,(R u18 Z1299 18),(R Z2191 u59 59),Z3392⟩,⟨Z615,(R Z1494 u95 95),(R u63 (R u15 Z2401 15) 63),Z3651⟩,⟨Z830,(R (R Z1793 u97 97) u115 115),(R (R Z2752 u119 119) u125 125),Z3847⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3999,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1113 82),Z2037,(R u123 Z3101 123)⟩,⟨⟨(R u65 Z443 65),Z4117,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1349,Z2230,Z3491⟩,⟨(R u109 Z664 109),(R u32 Z1516 32),(R (R Z2486 u111 111) u128 128),Z3716⟩,⟨(R u82 Z910 82),(R u98 Z1838 98),Z2783,Z3881⟩⟩,⟨⟨⟨Z304,Z4022,Z304,Z304⟩,(R (R Z1177 u95 95) u119 119),Z2057,(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨Z512,Z4150,Z512,Z512⟩,(R u32 Z1401 32),Z2258,Z3559⟩,⟨(R u15 Z735 15),(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u51 Z2610 51),Z3784⟩,⟨Z960,Z1894,(R (R Z2883 u24 24) u55 55),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3916,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z972 18),(R u34 Z1910 34),Z2904⟩,⟨⟨Z310,Z4029,Z310,Z310⟩,Z1211,Z2064,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z524 15),Z4161,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u32 Z1411 32),Z2266,Z3577⟩,⟨(R (R u15 Z748 15) u31 31),(R u32 (R Z1632 u24 24) 32),Z2647,Z3793⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3939,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1032,Z1971,(R u57 Z2969 57)⟩,⟨⟨(R Z347 u79 79),Z4053,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u57 Z1254 57),(R u98 Z2145 98),Z3327⟩,⟨(R Z563 u79 79),Z1453,Z2341,Z3618⟩,⟨(R u32 Z793 32),(R u51 Z1752 51),Z2710,Z3827⟩⟩,⟨⟨⟨Z187,Z3981,Z187,Z187⟩,Z1071,Z2016,(R u123 (R (R Z3068 u115 115) u121 121) 123)⟩,⟨⟨Z404,Z4101,Z404,Z404⟩,(R u82 Z1322 82),(R u123 Z2199 123),Z3428⟩,⟨(R u15 Z620 15),Z1500,Z2450,Z3682⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1801 34),Z2761,Z3860⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4007,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1121 82),Z2043,Z3194⟩,⟨⟨(R u65 Z452 65),Z4133,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1367 u31 31) u59 59),Z2239,Z3517⟩,⟨Z700,Z1535,Z2541,Z3724⟩,⟨Z922,Z1855,Z2794,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3921,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z998 82),(R u34 Z1917 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u15 Z317 15),Z4034,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1218,(R u109 Z2091 109),(R u63 Z3269 63)⟩,⟨(R u15 Z530 15),Z1423,Z2270,Z3589⟩,⟨(R u15 Z778 15),(R u34 (R u1 Z1669 1) 34),(R u51 Z2655 51),Z3800⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3944,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1043,(R Z1984 u55 55),Z2978⟩,⟨⟨(R Z377 u24 24),Z4058,(R Z377 u24 24),(R Z377 u24 24)⟩,Z1273,(R u98 Z2163 98),Z3335⟩,⟨Z593,(R (R Z1470 u31 31) u61 61),Z2345,Z3633⟩,⟨Z814,(R u51 Z1765 51),(R (R Z2724 u55 55) u61 61),Z3832⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3985,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u18 Z1082 18),Z2021,Z3087⟩,⟨⟨(R u1 Z420 1),Z4107,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1329 82),(R u123 Z2212 123),Z3462⟩,⟨(R Z643 u45 45),(R u32 Z1504 32),Z2459,Z3688⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1813 34),Z2768,Z3866⟩⟩,⟨⟨⟨Z275,Z4013,Z275,Z275⟩,(R (R (R Z1153 u24 24) u31 31) u55 55),Z2047,(R Z3199 u61 61)⟩,⟨⟨Z488,Z4139,Z488,Z488⟩,(R u123 Z1382 123),Z2250,Z3536⟩,⟨(R Z721 u110 110),(R Z1547 u96 96),(R u34 (R u18 Z2561 18) 34),Z3749⟩,⟨(R u51 Z935 51),(R u109 Z1880 109),Z2802,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3928,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1008 82),(R u98 Z1938 98),(R u57 Z2932 57)⟩,⟨⟨Z323,Z4041,Z323,Z323⟩,(R Z1234 u96 96),(R (R Z2114 u97 97) u121 121),(R u63 (R u32 Z3273 32) 63)⟩,⟨Z541,Z1430,Z2274,Z3595⟩,⟨(R u15 Z782 15),(R u98 Z1736 98),Z2673,Z3806⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3950,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1053,(R (R Z2005 u111 111) u119 119),Z3007⟩,⟨⟨Z387,Z4064,Z387,Z387⟩,(R u18 Z1290 18),Z2174,Z3357⟩,⟨Z612,Z1479,(R u63 Z2390 63),Z3641⟩,⟨(R (R Z824 u79 79) u96 96),Z1779,(R (R Z2748 u119 119) u125 125),Z3839⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3994,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1107 82),Z2031,(R Z3094 u59 59)⟩,⟨⟨(R u1 Z426 1),Z4113,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1341,Z2226,Z3467⟩,⟨(R u109 Z653 109),(R u32 Z1513 32),(R (R Z2483 u110 110) u111 111),Z3697⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),Z2779,Z3875⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4017,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1158,Z2054,(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨(R Z506 u66 66),Z4145,(R Z506 u66 66),(R Z506 u66 66)⟩,(R u32 Z1395 32),Z2255,Z3542⟩,⟨(R u15 Z726 15),(R u32 Z1619 32),(R u98 (R u82 Z2587 82) 98),Z3762⟩,⟨Z948,Z1888,Z2871,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3933,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1021,Z1958,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z333,Z4046,Z333,Z333⟩,(R u57 Z1242 57),(R u34 Z2125 34),Z3319⟩,⟨Z548,(R Z1442 u96 96),(R (R (R u109 Z2324 109) u110 110) u111 111),Z3614⟩,⟨(R u15 Z786 15),(R u98 Z1742 98),(R Z2696 u115 115),Z3816⟩⟩,⟨⟨⟨Z176,Z3956,Z176,Z176⟩,Z1064,(R (R Z2010 u111 111) u119 119),(R Z3016 u121 121)⟩,⟨⟨Z399,Z4088,Z399,Z399⟩,(R u18 Z1303 18),(R Z2193 u59 59),Z3399⟩,⟨Z616,(R (R Z1495 u95 95) u125 125),(R u63 (R u15 Z2402 15) 63),Z3661⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1795 u97 97) u115 115),Z2753,Z3848⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4000,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1114 82),Z2039,(R u123 Z3106 123)⟩,⟨⟨(R u65 Z446 65),Z4119,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1355,Z2231,Z3493⟩,⟨(R Z665 u79 79),Z1525,(R (R Z2487 u110 110) u128 128),Z3718⟩,⟨(R u82 Z912 82),(R u98 Z1839 98),Z2787,Z3882⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4023,(R u15 Z305 15),(R u15 Z305 15)⟩,(R Z1178 u119 119),Z2058,(R (R Z3228 u110 110) u125 125)⟩,⟨⟨(R u15 Z513 15),Z4151,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1403,Z2259,Z3560⟩,⟨(R u15 Z737 15),(R u32 (R (R Z1628 u24 24) u31 31) 32),(R (R (R u51 Z2615 51) u55 55) u59 59),Z3786⟩,⟨(R Z965 u115 115),(R u109 Z1898 109),(R (R Z2884 u24 24) u55 55),Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3917,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z974 18),(R u34 Z1911 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u15 Z314 15),Z4030,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1212,(R u57 Z2067 57),(R u63 Z3266 63)⟩,⟨⟨(R u15 Z525 15),Z4163,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u32 Z1412 32),Z2267,Z3578⟩,⟨(R (R u15 Z749 15) u31 31),(R u34 (R u1 Z1663 1) 34),(R u51 Z2652 51),Z3794⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3941,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1037,(R Z1979 u55 55),(R u57 Z2971 57)⟩,⟨⟨(R Z348 u79 79),Z4054,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1256,(R u98 Z2151 98),Z3328⟩,⟨(R Z564 u79 79),Z1455,Z2342,Z3619⟩,⟨Z795,(R u51 Z1754 51),Z2719,Z3828⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3982,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1072,Z2017,Z3071⟩,⟨⟨Z405,Z4103,Z405,Z405⟩,(R u82 Z1323 82),(R u123 Z2204 123),Z3445⟩,⟨(R u15 Z621 15),(R u32 Z1501 32),Z2453,Z3683⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1802 34),Z2762,Z3861⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4008,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1129,Z2044,Z3195⟩,⟨⟨Z455,Z4134,Z455,Z455⟩,(R u123 Z1371 123),Z2240,Z3521⟩,⟨Z718,Z1536,(R u34 (R u18 Z2551 18) 34),Z3726⟩,⟨(R u51 Z924 51),Z1868,Z2795,Z3895⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3922,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z999 82),(R u34 Z1922 34),(R Z2911 u128 128)⟩,⟨⟨(R u15 Z318 15),Z4036,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1224,Z2094,(R u63 Z3270 63)⟩,⟨(R u15 Z531 15),Z1424,Z2271,Z3591⟩,⟨(R u15 Z779 15),(R u34 Z1719 34),(R u51 Z2656 51),Z3801⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3945,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1044,Z1985,Z2991⟩,⟨⟨(R Z378 u24 24),Z4060,(R Z378 u24 24),(R Z378 u24 24)⟩,(R Z1285 u121 121),(R Z2166 u110 110),Z3337⟩,⟨Z594,(R (R Z1471 u31 31) u61 61),(R Z2351 u45 45),Z3635⟩,⟨Z816,(R u51 Z1766 51),(R (R Z2726 u55 55) u61 61),Z3833⟩⟩,⟨⟨⟨Z194,Z3986,Z194,Z194⟩,(R u18 Z1083 18),Z2025,Z3091⟩,⟨⟨(R u1 Z421 1),Z4109,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1331 82),(R Z2218 u111 111),Z3463⟩,⟨Z650,Z1509,Z2460,Z3689⟩,⟨(R u82 Z901 82),(R u34 Z1814 34),Z2769,Z3868⟩⟩,⟨⟨⟨Z287,Z4014,Z287,Z287⟩,(R (R (R Z1154 u24 24) u31 31) u55 55),Z2051,(R Z3200 u61 61)⟩,⟨⟨Z489,Z4140,Z489,Z489⟩,(R u123 Z1383 123),Z2252,Z3538⟩,⟨(R Z722 u110 110),(R Z1548 u96 96),(R u98 (R u82 Z2577 82) 98),Z3756⟩,⟨(R u51 Z936 51),Z1881,Z2804,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3929,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1009 82),(R u98 Z1943 98),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨Z329,Z4042,Z329,Z329⟩,Z1235,Z2117,(R u63 (R u32 Z3274 32) 63)⟩,⟨Z542,Z1436,Z2275,Z3596⟩,⟨(R u32 (R u15 Z783 15) 32),(R u98 Z1737 98),Z2690,Z3809⟩⟩,⟨⟨⟨Z172,Z3952,Z172,Z172⟩,Z1057,(R Z2006 u111 111),Z3010⟩,⟨⟨Z388,Z4079,Z388,Z388⟩,(R u18 Z1293 18),Z2179,Z3359⟩,⟨Z613,Z1481,(R u63 (R u15 Z2392 15) 63),Z3642⟩,⟨(R (R Z827 u79 79) u96 96),Z1781,(R (R Z2750 u119 119) u125 125),Z3841⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3995,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1108 82),Z2033,(R Z3096 u59 59)⟩,⟨⟨(R u65 Z434 65),Z4115,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1343,Z2228,Z3488⟩,⟨(R u109 Z654 109),(R u32 Z1514 32),(R (R (R Z2484 u110 110) u111 111) u128 128),Z3703⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),Z2781,Z3877⟩⟩,⟨⟨⟨Z300,Z4018,Z300,Z300⟩,Z1167,Z2055,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4146,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u32 Z1399 32),Z2256,Z3543⟩,⟨(R u15 Z729 15),(R u32 Z1622 32),(R u51 Z2597 51),Z3763⟩,⟨Z949,(R u109 Z1892 109),(R Z2880 u55 55),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3935,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1023,Z1959,Z2965⟩,⟨⟨Z336,Z4048,Z336,Z336⟩,Z1247,(R u34 Z2128 34),Z3321⟩,⟨(R Z559 u79 79),(R Z1446 u96 96),(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3615⟩,⟨(R u32 (R u15 Z787 15) 32),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2697 u115 115),Z3817⟩⟩,⟨⟨⟨Z184,Z3957,Z184,Z184⟩,Z1065,Z2011,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z400,Z4093,Z400,Z400⟩,(R u18 Z1306 18),(R Z2195 u59 59),Z3412⟩,⟨Z617,(R (R Z1496 u95 95) u125 125),Z2435,Z3665⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1796 u97 97) u115 115),Z2755,Z3849⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4002,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1115 82),Z2040,Z3111⟩,⟨⟨(R u65 Z447 65),Z4120,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1363 u31 31) u59 59),Z2232,Z3495⟩,⟨Z671,Z1532,Z2488,Z3719⟩,⟨(R u82 Z914 82),(R u98 Z1840 98),Z2788,Z3883⟩⟩,⟨⟨⟨Z307,Z4025,Z307,Z307⟩,(R (R Z1179 u95 95) u119 119),Z2059,(R (R Z3229 u110 110) u128 128)⟩,⟨⟨(R u15 Z518 15),Z4152,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1404,Z2261,Z3572⟩,⟨(R u15 Z739 15),(R u32 (R Z1629 u31 31) 32),(R (R (R u51 Z2616 51) u55 55) u59 59),Z3787⟩,⟨(R Z966 u115 115),(R Z1901 u97 97),Z2897,Z3911⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
