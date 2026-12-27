import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s2084367 : Store4 := (node (node (node (node (node (lf 155655) (lf 132503030849709) (lf 893029) (lf 3391869)) (node (lf 385039) (lf 66524279136281) (lf 62129722695729) (lf 1597475)) (node (lf 50031738724379) (lf 56630687883271) (lf 14020102025498824900668) (lf 16241942642)) (node (lf 127005875364007) (lf 14832804051) (lf 3260741) (lf 127005875364007))) (node (node (lf 4764917767) (lf 32439284424723) (lf 108807751488355205353373736) (lf 102264245534736)) (node (lf 5570453523) (lf 16711622825) (lf 134706483716275) (lf 16644333688)) (node (lf 990879889489084556) (lf 15638012041) (lf 3326211) (lf 16241279066)) (node (lf 15637881001) (lf 48934106603545) (lf 3490135) (lf 15637881001))) (node (node (lf 92919001391241) (lf 8929061900174174208146) (lf 1630362445917470794) (lf 13087473688)) (node (lf 954862087250813074) (lf 33539064438813) (lf 139104664576213) (lf 12214362166)) (node (lf 10805780625) (lf 893005) (lf 3473695) (lf 138554169589866)) (node (lf 8633859947400709554314) (lf 1810525) (lf 3506535) (lf 8633859947400709554314))) (node (node (lf 11476885643) (lf 1396146674501828646) (lf 110016824881924623227781164) (lf 13087506460)) (node (lf 100065759912070) (lf 811075) (lf 13872528070710125199416) (lf 126456320278586)) (node (lf 1482925) (lf 1728595) (lf 3408183) (lf 1482925)) (node (lf 1360113478899384334) (lf 1810649) (lf 3375473) (lf 1360113478899384334)))) (node (node (node (lf 1335431) (lf 11879702673) (lf 1612345848116297798) (lf 3408255)) (node (lf 95667176464518) (lf 12416639157) (lf 16175169768) (lf 1335382)) (node (lf 6107127819) (lf 126457193447558) (lf 139104597410012) (lf 737366)) (node (lf 8486322021408760414342) (lf 14564368533) (lf 3244363) (lf 8486322021408760414342))) (node (node (lf 10134610055) (lf 92487031319405306755432466) (lf 136904835915977) (lf 126453501706256)) (node (lf 14161191059) (lf 33539064487979) (lf 134156727763122) (lf 11677491246)) (node (lf 157231907782670) (lf 7181279307) (lf 3514795) (lf 16107044965)) (node (lf 58827026571307) (lf 16711885013) (lf 3440987) (lf 58827026571307))) (node (node (lf 900812294115631238) (lf 7852204085) (lf 130307900334283) (lf 126454038577176)) (node (lf 5838675991) (lf 68723570745373) (lf 139104933028021) (lf 12214640694)) (node (lf 319523) (lf 15906480269) (lf 3195173) (lf 136355683172466)) (node (lf 7315234859) (lf 51133398229021) (lf 3228009) (lf 7315234859))) (node (node (lf 24740957921293) (lf 101717107957927) (lf 139104127639757) (lf 126454307012636)) (node (lf 10330573028832560988168) (lf 1859779) (lf 136905641238713) (lf 136351925076026)) (node (lf 56628540153895) (lf 63228026216531) (lf 3522871) (lf 56628540153895)) (node (lf 96768768688294) (lf 14765719712) (lf 3424627) (lf 96768768688294)))) (node (node (node (lf 1597579) (lf 16174686381) (lf 127558852821190) (lf 3539327)) (node (lf 792713258540826760) (lf 16711622839) (lf 1990771) (lf 15436374118)) (node (lf 85772310036618) (lf 729161) (lf 3129472) (lf 16107044950)) (node (lf 7046897705) (lf 48934106587207) (lf 3539279) (lf 7046897705))) (node (node (lf 13355901063) (lf 133603213615283) (lf 132506789159081) (lf 136349106503696)) (node (lf 12013756563) (lf 1414163272303001626) (lf 66528306159669) (lf 11677769774)) (node (lf 19193315342) (lf 58829979607051) (lf 3522823) (lf 128658296356966)) (node (lf 58827026554891) (lf 14564270233) (lf 3244381) (lf 58827026554891))) (node (node (lf 5033287691) (lf 12416622741) (lf 129758144315562) (lf 136349643374616)) (node (lf 5838659603) (lf 1507488) (lf 1135041812513849524) (lf 133053121708086)) (node (lf 1368227) (lf 5033746447) (lf 3309863) (lf 1368227)) (node (lf 15906218155) (lf 12839492372788570325020) (lf 3441003) (lf 15906218155))) (node (node (lf 25839664226311) (lf 828762948696850582) (lf 139104396091565) (lf 136349911810076)) (node (lf 7969822190145161576596) (lf 1679561) (lf 136905574121656) (lf 737347)) (node (lf 56628540137479) (lf 102158438020455122562727954) (lf 3473723) (lf 56628540137479)) (node (lf 1450033) (lf 106994141352965631956762658) (lf 3342709) (lf 1450033)))) (node (node (node (lf 1105927) (lf 8855234388183685070992) (lf 127008761233574) (lf 85771570872336)) (node (lf 5570207763) (lf 12416622745) (lf 1666395641519816754) (lf 16107462768)) (node (lf 1286173) (lf 15638012103) (lf 1729453183732744304) (lf 827482)) (node (lf 12416589993) (lf 1540279456911376406) (lf 3359063) (lf 12416589993))) (node (node (lf 22541666230281) (lf 133602945163411) (lf 1080992019110232232) (lf 10939990040)) (node (lf 15944596496403) (lf 12550815898) (lf 112434676557187076642734132) (lf 133052584837166)) (node (lf 10805813393) (lf 1679437) (lf 3391773) (lf 138553901154406)) (node (lf 102816082649227) (lf 1558296054712647754) (lf 3309923) (lf 102816082649227))) (node (node (lf 13624254603) (lf 1499191) (lf 68727060930667) (lf 95667980976156)) (node (lf 100615582834835) (lf 1597507) (lf 66528305946681) (lf 13087752250)) (node (lf 10773348927599370633250) (lf 925769) (lf 3457327) (lf 10773348927599370633250)) (node (lf 1433647) (lf 14832738461) (lf 3244397) (lf 1433647))) (node (node (lf 3154239499) (lf 31339772813337) (lf 1135037413930401964) (lf 12214255651)) (node (lf 1946378259) (lf 1630279) (lf 70926889492573) (lf 15705071722)) (node (lf 100616656707719) (lf 5973385299) (lf 3547567) (lf 100616656707719)) (node (lf 62125695688745) (lf 1089997568896155810) (lf 3449251) (lf 62125695688745))))) (node (node (node (node (lf 9518817198302440800262) (lf 11879702697) (lf 958565) (lf 3416479)) (node (lf 96216999387275) (lf 66524279119897) (lf 8657969257) (lf 1335363)) (node (lf 3959644179) (lf 98531217821732469624815622) (lf 14020102025498824769596) (lf 16643981379)) (node (lf 6715398561535624495238) (lf 16443416787) (lf 3293509) (lf 6715398561535624495238))) (node (node (lf 79187223900077411688054791) (lf 63225878470707) (lf 136905372803303) (lf 13087408144)) (node (lf 82814444134824463330082835) (lf 16711622809) (lf 133605898215603) (lf 16912769148)) (node (lf 990878240020267148) (lf 1044953874296258696) (lf 3350935) (lf 16643981402)) (node (lf 15637749897) (lf 66526426882121) (lf 3539287) (lf 15637749897))) (node (node (lf 110511187435657) (lf 1482805) (lf 1630362445917470762) (lf 10201251864)) (node (lf 954862087519248530) (lf 68723570860077) (lf 139104664576181) (lf 13087719478)) (node (lf 1319065) (lf 14832738507) (lf 3490079) (lf 133057014022256)) (node (lf 8633913990596238000266) (lf 68725718605909) (lf 3539303) (lf 8633913990596238000266))) (node (node (lf 13624369291) (lf 1396146674501828630) (lf 139104396091627) (lf 10469687324)) (node (lf 100065692762246) (lf 1630403) (lf 13872528070710125068344) (lf 128655343566906)) (node (lf 98967590600866) (lf 50033618231379) (lf 3424567) (lf 98967590600866)) (node (lf 1360112928808026126) (lf 1810593) (lf 3457393) (lf 1360112928808026126)))) (node (node (node (lf 1597575) (lf 16174686383) (lf 1612345848116297766) (lf 3441023)) (node (lf 1187857) (lf 136901614297269) (lf 132506990739632) (lf 737315)) (node (lf 6107389979) (lf 1646665) (lf 16980541676) (lf 827478)) (node (lf 1384489) (lf 16443482325) (lf 3293515) (lf 1384489))) (node (node (lf 11208351879) (lf 102816619602099) (lf 136904835915945) (lf 128652524994576)) (node (lf 10403111059) (lf 33539064487963) (lf 133605831098546) (lf 13087653934)) (node (lf 157231907782670) (lf 7181393995) (lf 3547567) (lf 16241279077)) (node (lf 58826892337163) (lf 14564368537) (lf 3473755) (lf 58826892337163))) (node (node (lf 900812294652559497) (lf 12416622771) (lf 130307900334251) (lf 128653061865496)) (node (lf 47830433718279) (lf 12416589985) (lf 136905641074869) (lf 126456051843126)) (node (lf 352291) (lf 1062970472097464460) (lf 3260709) (lf 138554706460786)) (node (lf 4094042157) (lf 68725718605853) (lf 3309929) (lf 4094042157))) (node (node (lf 918828891648401546) (lf 101717107957911) (lf 139104127639725) (lf 128653330300956)) (node (lf 119307817394325) (lf 11953940565911115726914) (lf 136905641107641) (lf 138550948364346)) (node (lf 30239724199943) (lf 50033618214931) (lf 3211577) (lf 30239724199943)) (node (lf 96768768688270) (lf 1859683) (lf 3506547) (lf 96768768688270)))) (node (node (node (lf 1335443) (lf 11879653521) (lf 127558852821158) (lf 3277185)) (node (lf 792721505079378056) (lf 101717107875993) (lf 64329148555347) (lf 15704342563)) (node (lf 102265051635858) (lf 860233) (lf 8658067577) (lf 16241279062)) (node (lf 11879653543) (lf 47834326425623) (lf 3244369) (lf 11879653543))) (node (node (lf 13356032135) (lf 133602810945683) (lf 136904835670185) (lf 138548129792016)) (node (lf 14161240211) (lf 1414163272302936090) (lf 68727329415253) (lf 126455514972206)) (node (lf 157231907782670) (lf 99740291233316286277107722) (lf 3457291) (lf 131956831289446)) (node (lf 102816082665643) (lf 16711884953) (lf 3318163) (lf 102816082665643))) (node (node (lf 80396297311661228071944203) (lf 16443187381) (lf 1062978719843958954) (lf 138548666662936)) (node (lf 3691175943) (lf 1441952) (lf 1135043461982617780) (lf 136351656640566)) (node (lf 1400995) (lf 183623408467982) (lf 3326247) (lf 1400995)) (node (lf 11879686285) (lf 16980353237) (lf 3457387) (lf 11879686285))) (node (node (lf 3154255887) (lf 101167352037526) (lf 132507057627309) (lf 138548935098396)) (node (lf 7969822190145161576584) (lf 1745097) (lf 136905573990584) (lf 1597530)) (node (lf 88858040197222780681601030) (lf 133055135768770) (lf 3506491) (lf 88858040197222780681601030)) (node (lf 26941189365777) (lf 106994141370980030466244642) (lf 3252619) (lf 26941189365777)))) (node (node (node (lf 1543626759) (lf 1466419) (lf 1908841) (lf 10939924496)) (node (lf 1812127763) (lf 16711622837) (lf 1666395641519685682) (lf 16241279011)) (node (lf 10478020865789331144716) (lf 13490512009) (lf 3162371) (lf 15435874394)) (node (lf 11879653513) (lf 1540278906820018198) (lf 3408215) (lf 11879653513))) (node (node (lf 40133852274697) (lf 133603213598867) (lf 1117020816129196200) (lf 95667712540696)) (node (lf 46731190542357) (lf 12550750362) (lf 139104933028083) (lf 136351119769646)) (node (lf 10805813393) (lf 630859) (lf 3359007) (lf 131957099724906)) (node (lf 129205167055019) (lf 1558296054712647706) (lf 3342691) (lf 129205167055019))) (node (node (lf 10403045515) (lf 31339772796967) (lf 62129722712141) (lf 100066027552796)) (node (lf 100615582834823) (lf 581699) (lf 70926621024345) (lf 12482953274)) (node (lf 1482915) (lf 598033) (lf 3506479) (lf 1482915)) (node (lf 26941189349415) (lf 16980353181) (lf 3309933) (lf 26941189349415))) (node (node (lf 122891) (lf 66524279136309) (lf 1135039063399170220) (lf 12215148598)) (node (lf 1946378251) (lf 5839069255) (lf 70926889361469) (lf 16107044931)) (node (lf 127005875314855) (lf 6241820755) (lf 3178821) (lf 127005875314855)) (node (lf 62125695688721) (lf 1089999767919411362) (lf 3187075) (lf 62125695688721))))) (node (node (node (node (lf 1138823) (lf 97318524493969) (lf 1892455) (lf 3359103)) (node (lf 79174434898054) (lf 66524279021593) (lf 13577380161132188991536) (lf 1597603)) (node (lf 6107127827) (lf 126457260597442) (lf 14020102025498287898684) (lf 16644595832)) (node (lf 8486322024707362447522) (lf 14832836821) (lf 3342661) (lf 8486322024707362447522))) (node (node (lf 9597689991) (lf 63225610002451) (lf 132506789404873) (lf 9664380944)) (node (lf 10134659219) (lf 136901614182553) (lf 134156727894226) (lf 100067235512366)) (node (lf 990879889489035404) (lf 1663051) (lf 3449251) (lf 16912449626)) (node (lf 1400875) (lf 48934106505241) (lf 3359067) (lf 1400875))) (node (node (lf 110512261243017) (lf 3825639475) (lf 1630362445917274154) (lf 10201284632)) (node (lf 1237015) (lf 68723570860061) (lf 134706483601589) (lf 12214517814)) (node (lf 1319057) (lf 15906480331) (lf 3522847) (lf 136355548954736)) (node (lf 1417261) (lf 51133398294557) (lf 3178857) (lf 1417261))) (node (node (lf 13624500363) (lf 1396146674501730326) (lf 132507057873101) (lf 10469720092)) (node (lf 10330573011789929414664) (lf 1663171) (lf 13872528070709319761976) (lf 131953878499386)) (node (lf 1368103) (lf 63227757764691) (lf 3473719) (lf 1368103)) (node (lf 97318524510375) (lf 1777825) (lf 3482023) (lf 97318524510375)))) (node (node (node (lf 1204363) (lf 132503030849681) (lf 1612345848116068390) (lf 3473791)) (node (lf 1140957193) (lf 12416639145) (lf 16175169712) (lf 1335386)) (node (lf 50031738707979) (lf 598087) (lf 16980541660) (lf 15435874390)) (node (lf 7046766631) (lf 14832803989) (lf 3457359) (lf 7046766631))) (node (node (lf 13355835527) (lf 133602945179827) (lf 136905372803273) (lf 131951059927056)) (node (lf 12013723795) (lf 33539064422427) (lf 2007157) (lf 11677646894)) (node (lf 19193348118) (lf 6107521035) (lf 3383707) (lf 16643981413)) (node (lf 32438747488267) (lf 136903762026649) (lf 3490139) (lf 32438747488267))) (node (node (lf 1138699) (lf 12148170901) (lf 129758144512202) (lf 131951596797976)) (node (lf 47832447000599) (lf 12349472928) (lf 1135043461982863540) (lf 128655075131446)) (node (lf 417827) (lf 614471) (lf 3309861) (lf 138555109113976)) (node (lf 7315365933) (lf 68725718556701) (lf 3342697) (lf 7315365933))) (node (node (lf 918828892453707914) (lf 101167352135846) (lf 130307900154029) (lf 131951865233436)) (node (lf 6789122479188201341064) (lf 1679555) (lf 136904835801273) (lf 704579)) (node (lf 56628540203047) (lf 63227757748243) (lf 3391803) (lf 56628540203047)) (node (lf 96768768655502) (lf 63229100089443) (lf 3539315) (lf 96768768655502)))) (node (node (node (lf 1597587) (lf 16174686377) (lf 1044962122311188646) (lf 3309953)) (node (lf 792721505079361672) (lf 136901614297257) (lf 64329148424243) (lf 15704809578)) (node (lf 102265051635850) (lf 7047159881) (lf 8658067569) (lf 16643981398)) (node (lf 12416524455) (lf 1540279456911474758) (lf 3162451) (lf 12416524455))) (node (node (lf 7305658333200028598407) (lf 102816619585683) (lf 1117024664621465800) (lf 85772107743256)) (node (lf 14161436819) (lf 1414162721943142426) (lf 68727597867093) (lf 128654538260526)) (node (lf 10805813401) (lf 129206375243915) (lf 3424531) (lf 133056342933606)) (node (lf 129205167038635) (lf 1117012018828214424) (lf 3514795) (lf 129205167038635))) (node (node (lf 10403029131) (lf 16443154581) (lf 129207784521898) (lf 10469269532)) (node (lf 5838659591) (lf 12349472928) (lf 2039929) (lf 138550679928886)) (node (lf 1466531) (lf 925773) (lf 3408175) (lf 1466531)) (node (lf 15906250925) (lf 14832803997) (lf 3506539) (lf 15906250925))) (node (node (lf 139279) (lf 100617260679318) (lf 139104127393965) (lf 11677319203)) (node (lf 7969822190145161560200) (lf 1745101) (lf 136904768684216) (lf 1597541)) (node (lf 100617059377319) (lf 116562394103954) (lf 3522875) (lf 100617059377319)) (node (lf 62125695688749) (lf 133606435250403) (lf 3375481) (lf 62125695688749)))) (node (node (node (lf 4764852231) (lf 32439284441139) (lf 66528037642343) (lf 95667175669776)) (node (lf 3422773267) (lf 136901614280857) (lf 1666395090623021106) (lf 16241680498)) (node (lf 10478164980977407000588) (lf 15638143177) (lf 3187075) (lf 15704342618)) (node (lf 15637815465) (lf 1777753) (lf 3424599) (lf 15637815465))) (node (node (lf 84122371432583) (lf 6863008549520194945170) (lf 1117024664621220008) (lf 100065759117336)) (node (lf 117108525703317) (lf 102816283967642) (lf 136905641320661) (lf 138550143057966)) (node (lf 1319069) (lf 7315497035) (lf 3408159) (lf 133056611369066)) (node (lf 129205167022219) (lf 1558296054712582170) (lf 3424615) (lf 129205167022219))) (node (node (lf 11476787339) (lf 31339772796951) (lf 62129722712109) (lf 102265050841116)) (node (lf 83573018345606) (lf 614467) (lf 66527500640313) (lf 12482986042)) (node (lf 1417385) (lf 925713) (lf 3522863) (lf 1417385)) (node (lf 1360113478899417126) (lf 139103053717661) (lf 3342701) (lf 1360113478899417126))) (node (node (lf 3154239495) (lf 31339772715033) (lf 1974385) (lf 12482723875)) (node (lf 3959660571) (lf 6912925767) (lf 68726792364093) (lf 16107724912)) (node (lf 127004935774343) (lf 7852433491) (lf 3195205) (lf 127004935774343)) (node (lf 11879702701) (lf 827491) (lf 3219847) (lf 11879702701))))) (node (node (node (node (lf 1204359) (lf 132503030849705) (lf 57731273482279) (lf 3383707)) (node (lf 95667176464522) (lf 11511025036863824265240) (lf 132507057856689) (lf 704547)) (node (lf 3959644171) (lf 109964519030918) (lf 139104664527069) (lf 16913031292)) (node (lf 8486285992611741450374) (lf 16443449557) (lf 3162439) (lf 8486285992611741450374))) (node (node (lf 11208302727) (lf 63225878437907) (lf 132506789404841) (lf 9664413712)) (node (lf 12013707411) (lf 9150418326558640242840) (lf 134156727894194) (lf 102266258800686)) (node (lf 1812127759) (lf 6107537483) (lf 3482023) (lf 15704342629)) (node (lf 32438747504683) (lf 66526426882073) (lf 3391835) (lf 32438747504683))) (node (node (lf 756688309946753158) (lf 4094107701) (lf 1630361895557480490) (lf 10201374744)) (node (lf 3691192343) (lf 68723570810909) (lf 139104933028053) (lf 12214550582)) (node (lf 1335331) (lf 15906611405) (lf 3178789) (lf 138554572243056)) (node (lf 4094009387) (lf 68725718605901) (lf 3211625) (lf 4094009387))) (node (node (lf 15944059559947) (lf 1396146124410372118) (lf 132507057873069) (lf 10469810204)) (node (lf 10330573028832560988180) (lf 1728707) (lf 136905641238745) (lf 133053390143546)) (node (lf 30239724216359) (lf 47834460741651) (lf 3506487) (lf 30239724216359)) (node (lf 792729753094504590) (lf 14832836769) (lf 3391859) (lf 792729753094504590)))) (node (node (node (lf 1335435) (lf 11879686289) (lf 1612345298024710182) (lf 3506559)) (node (lf 720655664502898824) (lf 12416639129) (lf 16175136944) (lf 1335397)) (node (lf 102814874558603) (lf 7047028807) (lf 16980476124) (lf 15704342614)) (node (lf 3825606697) (lf 16443416725) (lf 3490127) (lf 3825606697))) (node (node (lf 11208417415) (lf 102816485367955) (lf 136905372803241) (lf 133050571571216)) (node (lf 14161207443) (lf 1414163272303001642) (lf 68727597867123) (lf 11677679662)) (node (lf 19193348110) (lf 7181262859) (lf 3424519) (lf 16912449637)) (node (lf 58827831894059) (lf 16711885001) (lf 3539291) (lf 58827831894059))) (node (node (lf 1812062219) (lf 16443154611) (lf 129758144512170) (lf 133051108442136)) (node (lf 3691175955) (lf 1507504) (lf 1117027414004367540) (lf 131953610063926)) (node (lf 811043) (lf 581647) (lf 3326245) (lf 811043)) (node (lf 11879686315) (lf 12839492372788973043788) (lf 3391851) (lf 11879686315))) (node (node (lf 1171471) (lf 101167352135830) (lf 139104396091597) (lf 133051376877596)) (node (lf 7969714099905612644488) (lf 1745091) (lf 136905574121688) (lf 1597526)) (node (lf 56628003266567) (lf 102158438002440724053245970) (lf 3440955) (lf 56628003266567)) (node (lf 96218677297294) (lf 106993846205060452603936802) (lf 3178869) (lf 96218677297294)))) (node (node (node (lf 873787397950750854) (lf 16174686353) (lf 127558852591782) (lf 83572547584016)) (node (lf 1204243) (lf 136901614297241) (lf 1666395641519816786) (lf 16107044899)) (node (lf 102264984453258) (lf 14564270279) (lf 8658034801) (lf 16912449622)) (node (lf 15637749927) (lf 1540279456911474710) (lf 3342675) (lf 15637749927))) (node (node (lf 13745036271623) (lf 133603213631667) (lf 1117024664621465768) (lf 10200834072)) (node (lf 7748434236364146507923) (lf 12550815914) (lf 112434676543674628493180980) (lf 131953073193006)) (node (lf 10805813401) (lf 112163810721930) (lf 3424537) (lf 136354877866086)) (node (lf 129204227498123) (lf 51133398278171) (lf 3162467) (lf 129204227498123))) (node (node (lf 11476770955) (lf 1098979476296319124) (lf 1941613) (lf 10940022812)) (node (lf 5838921751) (lf 12349472928) (lf 66528306077785) (lf 12482797626)) (node (lf 1859747) (lf 630801) (lf 3440943) (lf 1859747)) (node (lf 15906218125) (lf 16980353229) (lf 3539307) (lf 15906218125))) (node (node (lf 3154255887) (lf 1515577) (lf 1080994218401956012) (lf 11678277678)) (node (lf 1269787) (lf 116561924391106) (lf 2072701) (lf 15436636262)) (node (lf 127005338443943) (lf 1744981) (lf 3350935) (lf 127005338443943)) (node (lf 26941189333009) (lf 1053968771877191842) (lf 3424633) (lf 26941189333009)))) (node (node (node (lf 2617434119) (lf 63225610018867) (lf 66527500754985) (lf 100065222246416)) (node (lf 5570256915) (lf 12416524441) (lf 134706483716307) (lf 16643981347)) (node (lf 990879889489084564) (lf 14564270217) (lf 3293443) (lf 16107044954)) (node (lf 12416524425) (lf 66526426882133) (lf 3473751) (lf 12416524425))) (node (node (lf 110511187370119) (lf 8929043885775664726162) (lf 1925227) (lf 102264782405656)) (node (lf 954848893111279762) (lf 68723570860085) (lf 136905641320629) (lf 102266795671606)) (node (lf 10805780625) (lf 761933) (lf 3440927) (lf 136355146301546)) (node (lf 6862972516324592599178) (lf 1558295504352788506) (lf 3457383) (lf 6862972516324592599178))) (node (node (lf 13624270987) (lf 30239992635415) (lf 68726792478797) (lf 10469531676)) (node (lf 100065759912082) (lf 680003) (lf 13872528070710125199448) (lf 12483076154)) (node (lf 1482921) (lf 1513271052548505616) (lf 3309875) (lf 1482921)) (node (lf 1360113478899417102) (lf 139103053652125) (lf 3285391) (lf 1360113478899417102))) (node (node (lf 122887) (lf 66524279136297) (lf 7584194665) (lf 12483584058)) (node (lf 6107144219) (lf 5839052807) (lf 14020102025498824900700) (lf 16241279043)) (node (lf 100617059360903) (lf 14564368595) (lf 3227973) (lf 100617059360903)) (node (lf 97318524526737) (lf 860261) (lf 3375485) (lf 97318524526737))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ea3a7c07303bd 0x17e42ab453b8c0e 0x1d4e085812c8ea3 0x17da3aac0f70571) (w 0xfd420845f78bf2 0x4c429d85f48eaf 0x1d6620e84de8a77 0x14b629686050a21)) (q (w 0x15323adc6070c09 0xbac0ac85830b66 0x1d7e29385be8ebb 0x14443adc75b0be9) (w 0x1d8e0cb843c8ec3 0x7ba3b2c52b0a89 0x8dc15b47678376 0x1dae30785108ed3))) (q (q (w 0x15023b6c5430a52 0x4ba3b7c5590bca 0x6bc0ef47718216 0x55411d80168ee7) (w 0x1dde12984d28eeb 0x8f23bcc76f025d 0x744285477b8496 0x1dfe23184888efb)) (q (w 0x16323c0c29902c5 0x85416a47838bca 0x1e1e2da858e8f0b 0x1692292c5250ac5) (w 0x180c2b645a58c0e 0x5a3c4c53d0adb 0x17fa346c6f30d1a 0x19fc00b478b8b4a)))) (q (q (q (w 0x182c288467f8db2 0xf5c1e982f68f1b 0x1e460ea82d28f1f 0xa7c3c047938a1e) (w 0x1e560c081e88f03 0x7843cbc5270ab1 0x45400681128f33 0xff420084408227)) (q (w 0x1e6e2948566822b 0x16723cec54304ca 0x1e8629f879f8bf2 0x149429f47a38732) (w 0x150c3cd82668f4b 0x14ac2d147a78446 0x1b0c33d80168f53 0x1eae2f2860c8cf7))) (q (q (w 0x1eb60f085110ab2 0x7842aec52b0ab9 0x7f416947af8b46 0x1ece30186008f63) (w 0x58a294c5290a85 0x1e8c09547b5832e 0x1a2634481628f6f 0xada3dcc57b05d5)) (q (w 0x1eee3c0815302aa 0x153a351c6a302c5 0x7ba291c1590a46 0x12ec279454f80b6) (w 0xb3c0e782b68f7b 0x13d425f87b48f7f 0xada3dac15109e6 0x1f0e15c87c180c2))))) (q (q (q (q (w 0x15823e2c20b059d 0xfd422747c78ada 0x1f2e30185a68f93 0x82c3a3459b8b36) (w 0x1e0c2a047cd8d7a 0x1c44211870c8f9f 0x15a43d483988fa3 0x1f4e3af859e8f53)) (q (w 0xb4a2b1c7510ac5 0x145432647518422 0x50c16847d58ca6 0x4c23ecc28f0faf) (w 0x15662ac85270a82 0x1c6a3edc7a30261 0x10623eec73506d2 0xaea3efc2e305d2))) (q (q (w 0x5a2a7c1b90a9e 0x7823f0c6770d56 0x11cc24447e38ab2 0x61e0a881868fcb) (w 0x1f9e0ba820303d9 0x150c307c5b50c1d 0x1fae3b681308fd3 0x178a3f6c22b056d)) (q (w 0x106c24745278a4e 0xb140d782b28bc7 0x5740b082a68fdf 0x1fce2fc85e88fe3) (w 0x1fd62fa85e309c1 0x15823fbc1a1091d 0xada3fcc5e70c06 0x92c15c47fb8436)))) (q (q (q (w 0x1ffe2fd851a8ffb 0x20060ac80030a8e 0x1382401c1a90362 0x180c2f348058836) (w 0x1fe63fc8262900f 0x146e28e851b0005 0x126a28ec4ad0a01 0x73c0e14809895e)) (q (w 0x203630185549017 0xb3a0c2c1510309 0x14ac2ba480f842a 0x15d625785028a57) (w 0xfe2408c16d081d 0x17c22a43f982ae 0x118c227405f80ba 0x205625684989027))) (q (q (w 0x142240bc4ad0a19 0x20342f3481988c6 0x174e2f285d28bcf 0x1112406c2230561) (w 0x180c2e7481b835e 0x207614682ce8b9f 0x11042f485f90ba1 0x109424445e9892e)) (q (w 0x10560b28414903f 0x1652410c38b0a1d 0x16f22cac57b0bf6 0x67421d48238bf2) (w 0x772412c489091a 0xebc17b45638ac6 0x13d412984d0904f 0xe9c271482989de)))))) (q (q (q (q (q (w 0x68421c482b895e 0x13d2416c4ef09e6 0x174c222482f833a 0x9bc0ca81869063) (w 0x18e400b483384ea 0x1ffc2bd46398c82 0xdc3ffc2eb0006 0x3a405d80b90076)) (q (w 0x884400403b81ce 0x66415340e7843a 0x1c7a41ac2d305a2 0xaf241bc62706ba) (w 0xa341684839846e 0x1c2408086629077 0x20fe18b8306907b 0x13ca420c38b0949))) (q (q (w 0x7aa421c4ef0342 0x32409648458412 0x212611b84aa908f 0x138a425c6030a79) (w 0x12bc3adc5110eb6 0x213e3e58608909b 0x3a2428c5110772 0x1ffa01cc039050a)) (q (w 0xaca074c327065a 0x214e07e88470f12 0x215613187a50261 0x137a42bc34708f1) (w 0x122a42cc41b095a 0x1164220485b842a 0x217e211848e90bb 0x169a430c13505a1)))) (q (q (q (w 0xef43a9884b9096 0xd8c3ff48638216 0xeac17b486586d6 0xea441348678762) (w 0xcac07f83bc904f 0x21ae16584f490d3 0x123c24481d510ad 0x21b612782b690af)) (q (w 0x4ba437c0fd0259 0x2043f4c5110fd2 0x21ce11b84a690e3 0x21d612782bb0479) (w 0x13d443bc46b09a5 0x21d40bd826902c6 0x104c25284ab049e 0x20fc179831906ea))) (q (q (w 0x21d61fa844f060e 0x58c43cc4670879 0x21e243dc4c5097a 0x8b4134816309e6) (w 0x21ec25284a706fe 0xdd243cc19705ee 0x21dc0b1487d8d56 0x21f425284ab049e)) (q (w 0x60c43c82f30852 0x19dc2088419032e 0x18c43a83f50d56 0x19dc22a844f066a) (w 0x21d600683f50d56 0x12ac0de84c50479 0x19dc1fa8875094a 0x86c2544877801a))))) (q (q (q (q (w 0x1e6e3cd85a090f3 0x504078838d07d1 0x1e443c0487d8756 0x98c25688788f03) (w 0x16d42fa856709c6 0xe642cc85a10c0e 0x31c35682fd074e 0x18ec14088770d66)) (q (w 0xae435347918d4a 0x21fe3b6812c90f3 0x1e060a0878110f9 0x21f61ae848f0d6d) (w 0x187402481a30336 0x98a0d1c6770f02 0x1e9609687818f4a 0x196425480ff0436))) (q (q (w 0x3bc13b80bd071e 0x118c35e488181e6 0x221603a87ea9107 0x68c44081410c3a) (w 0x3407180d70756 0x1ab435787910d4a 0x1e4623381628347 0x13cc421882d0496)) (q (w 0x13c413b82629103 0x159c2e084090836 0x1a941cc85a10b6a 0x33431d48878436) (w 0x1ab417e8887075a 0x12a41f58881073a 0x1a9433b84bd094a 0x220c35b48878d66)))) (q (q (q (w 0x68c441c5170a26 0x68e43b88870d76 0x21de1cb87a10261 0x35c3d1c7a30259) (w 0x3a419f83bc910f 0x6f441c488990ca 0x222e21384129073 0x13040b1847b02f6)) (q (w 0x21d425281b7098a 0x6de17a867707ea 0x12f425488271101 0x1aac17a8677111b) (w 0x22460d181b7111f 0x1024207841f02e5 0x16cc2dc855107e6 0x35406880030a3e))) (q (q (w 0x17e42a285bd025a 0x42c308860b0af2 0x19d435486af0a22 0x13421f84910d62) (w 0x1aec35682fd0d4e 0x22560c981869127 0x96441c88911125 0x20e60d181b70d66)) (q (w 0x5cc28f85b30aa1 0x103c2048003031a 0x1d4c2de80d501a2 0x16d430585430bf2) (w 0x1da4353876b0a22 0x13433a86a90d5e 0x18422a83eb04b2 0x6dc35986ad05fa))))))) (q (q (q (q (q (q (w 0x1aea2a8c1a31072 0x154441cc883111a 0x1aac33b81a3036e 0x182428841a385ea) (w 0x15460918658836f 0x17fc446c4ff0796 0x220c28886050c0e 0xe3c1c586bb0d7a)) (q (w 0x129425684bd0982 0x16403184490d5e 0x168202cc4570346 0xe640d1c5110c1e) (w 0x334307c2fd0893 0x1acc1ce83ad0c76 0x12a435683f51102 0xeb633b84bd094a))) (q (q (w 0x1dd4255844b0579 0x224e3b687529123 0x1ec03f83a31111 0x167409983990736) (w 0x180c2fc85450b4e 0x1844304860b0af2 0x1abc28880d70216 0x1aa444886a705fa)) (q (w 0x25c1bb86b10cea 0x1aec33b86ab002e 0x219204bc6ad0d66 0x1fc1d184ff078e) (w 0xe641cd85ff00f6 0x150c2d086070266 0x1dac28885b50c0a 0x1af417e86af01ae)))) (q (q (q (w 0x2c425484ad0982 0x1acc356809701ee 0x115c35886750d52 0x19dc3558059002e) (w 0x6fa04bc3ad0d76 0x12ac22a877503a2 0x1aac33b8838875b 0x16841cc454385ea)) (q (w 0x1dac31d85b5074e 0x8e405b80c501b2 0x36633b86ab002e 0xbf406c80ab1065) (w 0x12f41c786bb0d5a 0x25c35282390952 0xeb41fa86b30a86 0x19dc3558059002e))) (q (q (w 0x3663558336812f 0x16602c82f5012e 0x25e0bc829304e5 0x8e630086030c11) (w 0x212411b844b056d 0xeb62c282ea8527 0x9cc233817902c5 0xe6413b86b7018a)) (q (w 0x17d42ce84e30eb2 0x181430586070bf2 0x19dc25684c50a22 0x180606b84488b0b) (w 0x18ec35b80970f21 0x102406280c9083a 0x17e42ce85bd0732 0x12a430583eb045a))))) (q (q (q (q (w 0x19dc2c28511094a 0x140416285508b0b 0xe2c0b186bd03ae 0x12b426284c1071e) (w 0x1ada2a8c4570cee 0x10240b1841d08ce 0x129425483eb045a 0x17e42ff85bd0aa2)) (q (w 0x1444302860b0c0e 0x25c14986a7022e 0x16141d3863b01b6 0xa4e00380050cee) (w 0xfa40eb83d500d9 0x18740a0803d011e 0x3a41a9806f00ea 0xe8c1d3836b0c76))) (q (q (w 0x16841cc839b073a 0x35c3b585b50b1e 0xbf435782930d4a 0x1aa444786bb0d5a) (w 0xddc17a86b10cea 0x1acc02c8019000a 0x11ec0be888a807b 0xcc209406d82c6)) (q (w 0x57443d8411011f 0x129426284c100da 0xf20bec2f507ea 0x19dc02c817d0a86) (w 0x14443d585be807b 0x10740bec40900b3 0x20b2262c6b70527 0x16822a1c8430f22)))) (q (q (q (w 0x1fc09945518b6a 0x8e4282458581aa 0x6f43ba42398a22 0x14161e58658837b) (w 0x163e11e800d037d 0xad43bac52b0c21 0x15e42b447918a22 0x144413186110ad3)) (q (w 0x20e606682810f57 0xac243dc0ff0cb1 0x17942cf4889858a 0x1fdc167488f8732) (w 0x9dc16a47f7842a 0x225e10a82d29123 0x20b244cc78f0a19 0xe6244dc6ab104e))) (q (q (w 0x182c2fc859d0192 0x61a44ec63b0a22 0x9b4137889f805e 0x4b41db839a9143) (w 0x17fc2a2859d09fe 0x182c30385790bf2 0x35c28886050c22 0x1a9c0858790876f)) (q (w 0x6941db86a5046e 0x86c2528455095a 0xe741d9889c8a8b 0x1834288489d905a) (w 0x227414986ba9147 0x14542a283eb0942 0x16fa149c6b30d6e 0x314207839d111e)))))) (q (q (q (q (q (w 0x9b413781650f6a 0x151625f8163052a 0x9b4137815f113d 0x15142dfc77709a6) (w 0x12b41f583b70d4a 0xbf414984a90956 0xd1422b86770d5a 0x1af435b851508da)) (q (w 0xbdc23286b308d2 0xa4e35786ab007a 0xcc0bd81bd0b1d 0x134c21584110826) (w 0x12ac22a824f02c6 0x11b414983f5094a 0xf417b834508d2 0x4b201ec6ab0cee))) (q (q (w 0xe0c41641bd81ae 0x1872149c2f7104e 0x17ec2bd454586ba 0x12d41f982eb0b6e) (w 0x17043ac840906b2 0x168430385b50bea 0xbf420e83950b32 0x15ee20e8408896b)) (q (w 0x20b425386bb07d6 0x22341ca84ad073a 0x17e42ff859d0b7a 0x1444302860b0c0e) (w 0x1af405980b50152 0x11a41a3834906ea 0xd8422b86ab05ea 0xbf435786b7007a)))) (q (q (q (w 0x12d2054c6b30d5a 0x50430e44b586aa 0xe9c31d887d07d2 0x13dc23d81d5096a) (w 0x10fc35886750d52 0x1af225ac6b70d5a 0x10d425a858f8a1a 0xdfc1c183810d76)) (q (w 0x1aac05482f70526 0x1acc01e83610922 0x1af423482928153 0x2a444185150d76) (w 0x2a601e86ab0d6e 0x5f2149c79f072d 0x220420d84a707d6 0x68c1ca443589de))) (q (q (w 0xd4c09383be896b 0xe6c06a80d101d2 0x17942d3859d0b1a 0x182c30686030bf2) (w 0xe8c288858d8c12 0xbf421a86bb096a 0x1ac433b86750d52 0xe0c1bf837706c2)) (q (w 0x119417b86ad0d5e 0x1acc01e86ab0152 0x13cc14d8542886b 0xe0c21a88830d76) (w 0x2a423282f706fe 0x2a601e86ab0cee 0x13d221ac0af04dd 0x10ac20984b5832a))))) (q (q (q (q (w 0xbdc23681628a87 0x11522ccc383097e 0xe0428645a1837e 0x183623484bb05ee) (w 0x98a2bfc57f05d5 0x10ac2cc47b581ae 0x2d418384a70822 0x21d22ccc3f5000e)) (q (w 0x74422a8337000a 0x16641ba82f508f6 0xf430680a907ea 0xc1a2ccc6770d56) (w 0x183620884130066 0x1d8e20887630831 0xe0c1c0850d00d9 0x57c0ae837505ea))) (q (q (w 0x1834183843d000e 0x1d8c01e86ab0cee 0x1b605483f50b32 0x16822ccc42309dd) (w 0x60c20c45a1866e 0x8c42d08005060e 0x18342138163045a 0xbdc1c184a707ea)) (q (w 0x19dc036846708ca 0x2a41fa803d0d56 0x1b625d8508807b 0x9ca054c10b0569) (w 0x1e3c03645a1852e 0x21d635585150d7a 0x21f635e83d700d9 0x1872440c1970871)))) (q (q (q (w 0xfac204488d8276 0x102423f83b6911f 0x160c2d985b907e6 0xe6c1b1835905d6) (w 0x17e4256859d0b7a 0x14441ce860b105a 0xbf421f80d70c02 0x2276064863a876f)) (q (w 0xe741d9889f8732 0x1a9c08583bc914b 0x229e2268849064a 0x229c1f5847f0811) (w 0x17fc35282fd09fe 0x180c2d386050c0e 0x182c2fc85bd0c12 0xd7444683e8914f))) (q (q (w 0xf041e58659111b 0x20b425688a71153 0x182c2fc859d114a 0x1aa417e83b70a22) (w 0xce424886b10cea 0x21d435686ab05ee 0x1abc359803d0d6e 0x1aac17b803d10fa)) (q (w 0x20b62c182ea876f 0x102425683eb0949 0x17e42fa85bd0eb2 0x145c302860b0c0e) (w 0x93c2694605883a 0x1442303c4a50956 0x5f2302c5170c0a 0x160c2d985b907e6)))))))) (q (q (q (q (q (q (q (w 0x18141d1839f05d6 0x1ac433a86a905fa 0x145c19c843f0922 0x1acc35b86bb083a) (w 0x1aac17b83b70d5a 0x103c0c6842082fb 0xf94168418d8812 0xa6c2c1c4f3076f)) (q (w 0x18161088163097e 0x19dc244848d085e 0xf4412817d007a 0x73c246417d82fa) (w 0x16562ca82ea8eb3 0x14422d6c5b50b59 0x1d6422845b58eea 0x210c302848c8eb3))) (q (q (w 0xbd43558677104e 0x12f417a889b097a 0x1aca302c17d007a 0x19419b44c5898a) (w 0xac23bac44f089a 0x15ec35b487d8b6a 0xf4c284457b8d66 0x144c35e84c11137)) (q (w 0x1acc17e84c4914f 0x1dd41f58825098b 0xbd435686bb0d56 0x5f430286bb114e) (w 0x213c1dd417d807a 0x68416746058a22 0x229e3c78508909f 0x36617a806501b1)))) (q (q (q (w 0x13a40b181cf059d 0x143c303860d0856 0x1aac06c82f70686 0x12ac22684a5049e) (w 0xf40be87c907ea 0x108c24440d98cee 0x169c07f83ba82fb 0x182628886090c06)) (q (w 0x187233bc26f0d49 0x4bc03a88ab828a 0xeec2d386030a7a 0x4ba2d3c65901fe) (w 0x145c35d48ad80ea 0x1d430e487590ea 0x22c614884f2915f 0x1aac01e84a30ee9))) (q (q (w 0xc5420448b381b2 0x17e42ce85bd072a 0xbf4288858d0c16 0xe0c45984a707d6) (w 0x19d435482f706ee 0x3641b086ab0d62 0xdde35786b30d5a 0xfda1fcc2e907f1)) (q (w 0x55412043f782ae 0x60e0a881828483 0xfea1bac2e706e9 0xb8c18443fb82ae) (w 0xc1617183048613 0x8fa183c2e3060d 0x54c0df423f82aa 0x70e0a981c2837f))))) (q (q (q (q (w 0xcda0e0c1530381 0xb9c1b9433785ca 0x6260a8818886e7 0x1dea11ec1550479) (w 0x54c405458d82aa 0x16f6171883e8b3b 0xc0a25bc403096d 0xb74199430385b6)) (q (w 0xffe1ff84208667 0x8a2210c4030971 0x5240b94229829a 0x1006200846082e7) (w 0xdba1b8c2df06e1 0x53c1f8436f85be 0xfbe0a783ee87e3 0x25a1f9c14f07e5))) (q (q (w 0x52c401409781b6 0x3a616e80e888c3 0xa25cc2df10c9 0x1484001451f8a3e) (w 0x148629780228007 0x14a011c5310045 0x14d405140538a66 0x14be2a381588147)) (q (w 0x562298c54902b1 0x15340ac45338a96 0x14d62be82ea82b3 0x1442175c58105d5) (w 0x184c28c45118c22 0x146630a85188a8f 0x14da29cc6030a71 0x17e429045378bf2)))) (q (q (q (w 0x28e2fc80a28a43 0x8a029c5e500a5 0x17ec2db40238af2 0x152e2fd85868a93) (w 0x14d2298c5fd0a61 0x17cc2e445358bfa 0x15e62f9857e8a9b 0xbaa299c5df0a65)) (q (w 0x16cc2c542eb8bbe 0x147e2d9851e8afb 0x154a2bfc5b31059 0x15dc00145538aee) (w 0x5460a880168007 0x5a0adc15b002d 0x51c00b415782ae 0x54e0a98016828f))) (q (q (w 0x5a0aac155002d 0x1a3c00b45778d06 0x161e34880168b03 0x5a2c5c69d002d) (w 0x195c00b45b38d32 0x172635080168b6f 0x5a2efc695002d 0x240b140178c36)) (q (w 0x3e00781628013 0x58a009c01302c5 0xb841f841638d0a 0xfbe17083ee87e3) (w 0xfc21f9c2e107e5 0xff41f743f187fa 0xfce1fe83f287df 0x55a2f2c2e907ed)))))) (q (q (q (q (q (w 0x1a040a3415785d2 0xb6616c8576828f 0x161a2bbc6f50b01 0x1c042c545818dee) (w 0x162e37e85b28b0f 0x17222d9c6610b6d 0x1be42ef45b78e0a 0x5e31180168b93)) (q (w 0x3341cd87d30811 0x18ec35282fd07d6 0x106c15182910eea 0x144c35d84ef09e6) (w 0x1ab41bf836106ee 0xe0c45386bd0d66 0x1aac01e80d905ee 0x1aec412857a86ef))) (q (q (w 0x10241ce841b09de 0x1e343cf8823072a 0xd8401e84a707d6 0x15fa2bdc6b301b2) (w 0x1a922efc3a3073e 0x49c1a9427184e2 0x1e0c2f9c3bf0736 0x1e3445187cb0f3e)) (q (w 0x113419285f9836e 0xd8401e857b093e 0xbd41ba80b50d5e 0x1ab417e80d906ee) (w 0x12fc009449f8d66 0xfac22784a7039e 0xe6c2cf875f0812 0x61c13a86a501ae)))) (q (q (q (w 0x2094244841b033a 0x127c43a86b7091a 0x1c05780b505fa 0xd8401e86ad06ea) (w 0xddc17a86b301b2 0x13a4287877686ef 0x10640cb818304de 0x2bc05a8307094e)) (q (w 0xbd41a18375000e 0x1134032860d066e 0x3641bb83f50f92 0x22221bbc6ab007a) (w 0x240aa449f8202 0x42c423457b801e 0x17f619583be8bf7 0x1f2c0db46038216))) (q (q (w 0x184619588508c17 0x129a309c07510a9 0x143a30ac375016a 0x13a4167461b88de) (w 0x195e03081c08c47 0x1a0600380af1065 0xae2341c1110571 0x1d541dd46858166)) (q (w 0x1112347c1b70f96 0x212c09742ad855a 0x157e28f855e8d23 0x1dac34ac529108d) (w 0x1a7607e82b08d33 0xe5a350c2fd0729 0x1bde0d186f58192 0x3243aac0750261))))) (q (q (q (q (w 0x1f4e07f81bc8ef7 0x200e35b846f1049 0x12aa405c3811081 0xfa21c1c4a70706) (w 0xd4c1c380751156 0x228c1b08783094a 0xbf4195880b0bf2 0xf644348658905b)) (q (w 0x18ea419c6af0782 0x3240b286bb0b42 0x103426f86a5018a 0xc4418986010732) (w 0x12b403d807f0972 0x1d7c2a884a506a6 0x1dac1b085f50f06 0xce42fc852d1146))) (q (q (w 0x19d4358882d05ee 0xbf419586ab07ee 0x1ad435786b30d5a 0x144c35d45a186ee) (w 0x20b626084bd0d7a 0x184a2c7c5130b1d 0x514352861d01ae 0x13cc1f482770522)) (q (w 0x12941bf858f0d76 0x202c1c1821b105a 0x1ab435583f705ee 0x22ba2c7c5a106ee) (w 0x1234309c353042e 0x21d42d586b70f06 0x1abc19583471066 0x1ab417e83770d6a)))) (q (q (q (w 0x202e2d0858f0d66 0x135428b88030c0d 0x1f3c097480385ea 0x1d407f87cf86a6) (w 0x51409e861d0cb2 0x123c3c18612907f 0xfa445284e70b3e 0x1af428a86b7107e)) (q (w 0x129440186bb0976 0x1abc19586ab07ee 0x1ab417e83770d6a 0x202c2d0858f0d66) (w 0xe6c2cd83be8b43 0x1a9435380d70216 0xdd405a86810d0a 0x163c17a85a106c2))) (q (q (w 0x1ab4357832b05fa 0x163e1bb86b50d66 0x122424781d508f1 0x21742e988a28b43) (w 0xefa309c6b50d6e 0x34400146819096 0x1662342c13101aa 0xbec3ff4803897a)) (q (w 0x182c434480b85fe 0xf041ea86591083 0x21961e5886890a3 0xfa4432813d0cb1) (w 0xbdc42881b70f96 0xddc35a86af0d56 0x1e3c260850c90a3 0x1aac17b88510d7a))))))) (q (q (q (q (q (q (w 0x1af427e83bc90a3 0x1a9c44d810b0562 0x1a94220823708ae 0x20e42b687cb0b9e) (w 0x1aec1f5821b036e 0xe1c25284a90c76 0x21441bf83ab104e 0xbdc35686af0656)) (q (w 0x13f61bb86b50d56 0x20ca2a2c1450a89 0xf2c420460b8c16 0x210605783749067) (w 0x2212305c60b0d69 0x18ec30e88518192 0x20cc32c81370276 0x13f4356860b07d2))) (q (q (w 0x16ea305c3770d6a 0xb42419c3f10006 0xbe42fc488584ee 0xfac303876306c2) (w 0xcac35684f70c26 0x41428f48898d6a 0x1ec03f88470b72 0x184c3f5852907e2)) (q (w 0xcac33a86a90ed6 0xecc31d80c90d6a 0x101424886ad1112 0xddc27e82f50b1e) (w 0xc2cb48898c16 0x4c00487e08b2f 0xa6410887e1801e 0x226e16882d3053e)))) (q (q (q (w 0xed2452c3610951 0x1d9409848ab9136 0x110403a85d7115f 0x115c1f5861d0192) (w 0x122430682170c76 0x22ac211885f0766 0xcac35683e50d56 0x222427e82f50c16)) (q (w 0x182e1bb86b50b1e 0x1fc03d82fb0971 0x222609883970732 0x143a3adc2810eb5) (w 0x13f430586bd07ae 0x180404b86a49157 0x183417c85bd087a 0x115c22083eb0ec6))) (q (q (w 0x1aac1ce83b51156 0xcac35682f50b1e 0x1ad427e81b70b9e 0x3fc423409786ee) (w 0x4f431d8659076b 0x216424448ab8286 0xe7404b846f114e 0xf5c35588ab07d2)) (q (w 0x17d429486bb0d5a 0x182c35e876b0a5a 0x12ec286409789fa 0x1af41eb809710b3) (w 0x8e204bc4fd0c16 0x8e635a86b708b2 0x1ada27ec42310ad 0xe9c149460b88b2))))) (q (q (q (q (w 0x9dc16742938a7e 0x25e04b86ae90af 0x1aea453c2370571 0x145428986b71006) (w 0xe161c283d30d7a 0x1aec401c3a91005 0x22ce28a85130d6e 0x1af441683850a19)) (q (w 0x25c35582f71166 0x13f435d43858b1e 0x21d435e86b70a26 0xddc35583470f1e) (w 0x13f604b83850b1e 0x20b628a88590d79 0x145c35e861b0d6d 0x13f404b83850a26))) (q (q (w 0x13f4416809690eb 0x222204bc8750d76 0xe741d9863b0192 0x1d943cf88ab07d2) (w 0xfac22085d70ba2 0x108c244860d08ae 0x21d435d80970d6e 0x1aac35686af0656)) (q (w 0xddc35a86750d62 0x13f41c283390b1e 0xdde22b84fe812f 0xe5a1c2c78b0775) (w 0xe9c06483bb0b36 0x1dd435a44fd86d2 0x166e1f5845708b2 0xfac2e8c4570ee9)))) (q (q (q (w 0x1fcc2ff849709fe 0x1e2e1dd85a90b4a 0xf0435683690c11 0xbdc35783d50cb2) (w 0x182604b86b90d56 0x1f82416c0ff0d31 0xeea43ac29b0542 0x3fc42388899096)) (q (w 0x2242459c1430c76 0xe14281489183e2 0x12321c2c2c50202 0x86c24d48b588ce) (w 0x1a3e0db868f100e 0xd4407483a30729 0x21fc09780d101aa 0xefc3b585510a52))) (q (q (w 0x4aa1d1c1b70f96 0x88c3d248b78f42 0x22e63b186b28f4b 0xefa304c60907d1) (w 0x32414948bb8f96 0x18ec1b488ab0527 0xac0a848bd8286 0x23061ce86f6917f)) (q (w 0x12b424b48c38c76 0x15fc2e548c587d6 0xe9c06488768b97 0x1ab41b488c0918f) (w 0xeac31d80970d72 0xeae35582f70c12 0x1ab2460c0750fd1 0x232604b86b9117a)))))) (q (q (q (q (q (w 0xe5422085d30b3d 0xda419582fd07da 0x1aec46483aa9197 0xbf403a87b68757) (w 0xbe417e88b88f6f 0x18ec03a88c69173 0xeae1d586ae9193 0x187432c80fd1159)) (q (w 0xe12466c145027a 0xea430443858796 0xeae35582f70756 0x182628887651155) (w 0x1ab2467c0c90fd5 0xeae35783ab0c12 0x113435a889b0c15 0x17fc24b84ff07d6))) (q (q (w 0x18ec2d485a50fe6 0x3fc25784fd0776 0xf643c786590d7a 0x1aac1e083470686) (w 0x25c35c83690756 0x3fc1e583ba89fb 0x1ab427e83e88b4b 0x232430e44fd8d76)) (q (w 0x169a305c13b026e 0xeea2d3c6590796 0x6dc1d187cb078a 0xe8e305865901fe) (w 0x19d435886ad06d2 0x13f404b86b90d76 0x86c15c44fd8d5e 0x1fcc2d4489b81ee)))) (q (q (q (w 0xe74442884c9193 0x234635d80970d72 0x1e343cf88b90729 0x1aac234846f07f6) (w 0x1ab41b483ab012e 0xf5c28780970d72 0x1abc46886bd0756 0xdba45cc4fd073a)) (q (w 0x1fc3ff436f8b2a 0x23461f684408b2b 0xf761ee83df05ed 0xee21efc3610771) (w 0xd84469c44d064a 0x21e246ac0d907ea 0x13fa43cc0f70202 0x85c16948d788b2))) (q (q (w 0x2354178877491b3 0x123a46ac6ab07ea 0xfd430348db842e 0xe6400d835291bb) (w 0xfd422648df85fe 0x139412484b691c3 0x130c253424989be 0x17bc20d8248896f)) (q (w 0x1acc1f885490822 0x4e4169424987d6 0x86c12e86768bdf 0x97613b80c50936) (w 0xb5233bc5b907dd 0x15342ec48e3842e 0x97612e83968a9b 0x36646e82f301b1))))) (q (q (q (q (w 0x11ea2ecc4af11ad 0x115401e81d105e2 0x104a01ec3f511c2 0xe6218cc4190632) (w 0xd0c3ba434f869e 0x1dfa46bc3f511c2 0x43c15d48e5863a 0xec437b863a91cf)) (q (w 0x3541cd46f7873a 0xfbc11380e905fa 0x1f2c24b849b077e 0x1e340db879f0fe6) (w 0xf1c1e1857f0b72 0xbc4185810b0f16 0x1aa435886ab1172 0x1964305843f0cea))) (q (q (w 0xda435e84af070a 0x1ae435d86ad0d5e 0x1abc1b48602844f 0x89c35a81b70f96) (w 0x89e35386b90d5a 0x9ba1c2c48109c1 0x4c0c184a704a6 0xcc23380af016a)) (q (w 0x1dd41ba848f0326 0x36421283190eae 0xbcc17886ab07ea 0xe741d8889e8903) (w 0x227e46683e88f17 0xc9c19685850971 0xf042c2c3bd0776 0x1e7c3e5878b113e)))) (q (q (q (w 0x14443c681b70eca 0x42c24086b305fa 0x1a9c35686750d62 0x89c04b86af0616) (w 0x23361b08606913f 0x109408583f7077e 0xcac0db87cb0b42 0x1a9c355889f0d6a)) (q (w 0x89c04b82f305e2 0xc941ef43f78d5e 0x177a1efc03d01b2 0xd841ca83b9064e) (w 0xfac1f985b90c0e 0xf7c35984c505fa 0x1aec35486b1087e 0x25c17984910d5a))) (q (q (w 0x1e343cf86af044e 0x177e1fb81b70f96 0xcac22c82ad0779 0x1af42ef86b50472) (w 0x173c3e586af0d4e 0x8e61fb86b7036e 0x36419b800d06e9 0x10fc1f984c5007a)) (q (w 0xbc424886ad0d76 0x15fc2dc83f705e6 0xf1c35486b10786 0xc2c35786bd0472) (w 0x233201ec227012e 0x21741df80d987d6 0xf435a810b0656 0x1adc0db87cb0b9e))))))))) (q (q (q (q (q (q (q (q (w 0x25c17986af07ee 0xf635e86a7044e 0x13f2113c3c10d1d 0x169a11cc8b907ca) (w 0x1ab41b486bb0c16 0xfde06a80e8855b 0x1bdc156822707d1 0x12bc35783690472)) (q (w 0x1ab435e86bb0d72 0x16fc2544227807a 0xe543528361046e 0xfda156c6ad0c02) (w 0xeec1cd83b9020a 0x135c1bb848887ef 0x181c1f584090836 0xab41cf83f706c2))) (q (q (w 0x1e2c45583e90782 0x1e7c41187cb0f66 0x14443c681b70eca 0x19d435886b305fa) (w 0xf435686bd0d76 0x89c04b830b05e6 0x12042d042ad8d5e 0x25c17882ad084a)) (q (w 0x9744264227844e 0x1e343f9879f073a 0x15241f8425d895e 0xdde3ab86b2855b) (w 0xcac30880d910b9 0x11ea06cc1b70b9e 0xda43474481836a 0xfa227ec4af09af)))) (q (q (q (w 0x1abc35e836904ba 0xfac074885c84bb 0x10441b1836b0d6a 0x32435983970eae) (w 0x1e2c31d82fd05fe 0xe741d88317063a 0xfa418586750d62 0x1af435d825d0d72)) (q (w 0x173c3c6879f0d5a 0x8e411386b7036e 0x1744242425d8d5e 0x1acc262841d07d6) (w 0x7c406c86b507be 0xf0427e82d30d72 0x1af435d86ab04ba 0x6dc3e5803d0d5a))) (q (q (w 0x89c35b88a30a4e 0x8e417982f10d5e 0x14443b286af1156 0x1204226403d8d5a) (w 0x10942d040d988aa 0x22741cb422785e2 0xeea12ec39d0762 0xfa41e083db10f6)) (q (w 0x1dac2a885ad04ba 0x1ab41b4803d0472 0xda41d186b90d5e 0x1ac435c86ad0d5e) (w 0x5ca11cc6bb0cea 0xa1414080cb0aa6 0x139420683990b76 0x131420e82fd07e6))))) (q (q (q (q (w 0x1aec21f87570d66 0x208c3cf82390922 0x32e35b878d0bee 0x223a0b9c23704d9) (w 0x113420d86b305fe 0x118c3bf88d501d2 0x1ad41b1836b064a 0x3fc43483bb077a)) (q (w 0x1ac41e083db0cb2 0x1abc356830b0cea 0x9242204285812e 0xd8c17e84570656) (w 0x9743c584890d6a 0xe7418b831d11ca 0x1f2c2e7828507d2 0x6dc3cf88230bee))) (q (q (w 0x124427b86bb0f1a 0x8e404b86af0d5a 0x1ec0994285807a 0x110422d84b90212) (w 0x32c12480e90d6a 0xdac1c982fd05fe 0x9743c5863b06c6 0xe741d88317063a)) (q (w 0x13dc35d86750d62 0x25c1858491007a 0x1e7c35786ad0472 0x6dc2e7878d0bee) (w 0xa1435b876b0a52 0x196407f85848197 0x32c1f483c107b6 0x6dc3b587cb0a52)))) (q (q (q (w 0xc2c01e86750d62 0x1abc3568239012e 0x3d405280c2807b 0x182401e40a581e6) (w 0xb3a01ec6af0d5a 0xcc0c140cb8522 0x1222019c4130822 0x10b417b40f588ca)) (q (w 0x104418b860c8473 0x97603d85948493 0x20a2142c38b1051 0x20a218bc2f3085a) (w 0x11ac28743a38852 0x116e15184f487bf 0x1206264828b09e1 0x8fa262c4c90a19))) (q (q (w 0x139615b82bb0162 0x13f63c687f3092d 0x119c3f08199091d 0x8ac15c45538912) (w 0x16562a187e08b0b 0x125c3f083eb0a85 0x13d22d3c4ad0992 0x66427a45bf852a)) (q (w 0x1746231842f0916 0x20640e784c90fc1 0x1dd42278343091a 0x1aac23185d1089a) (w 0xf0445583e88ba3 0x1dac29485ad11a6 0x1194414842307f2 0xf418b83ab05ea)))))) (q (q (q (q (q (w 0x177e35786b906d2 0x182617982f50755 0x182e1a3854507d1 0x1ac41ac834d07ed) (w 0x12cc1b483b90cea 0xc9422683eb092e 0xeac30583690772 0x1fcc45485ad0746)) (q (w 0x18243b585510f1a 0xf435e85df0d6e 0x3a21d1c6b90d5e 0xfde27f84b306b2) (w 0x7c1fb84570899 0xbf41cd840d0136 0xc941d186b307f2 0x208c45483bb0772))) (q (q (w 0x1e342ff85510b5a 0x1adc20d852d0ed6 0x19d435885df1052 0xda435e8609007a) (w 0x7e35686af0d72 0xeac3c784690a1d 0xfac3ba43a38d56 0x169c24b846b07ef)) (q (w 0xbc421484ef095a 0x1aac3c687f30746 0x1ae41b4801f007a 0x33435243a38d5e) (w 0xa7414584b38c76 0x1f822d3c4c909e6 0x11a423583ab0866 0x86c12f82708bbf)))) (q (q (q (w 0x31425684e90936 0xc94229427182ca 0xf043f083b90efa 0x177c13885091086) (w 0x106c20683690b4e 0xa5415284b284e3 0xeec43c865888a7 0x1f841ef83c107b6)) (q (w 0x12b424d821b08a6 0xda42d384ef09ea 0x208c3f9839b04e2 0x1dac3c685510b5a) (w 0xe8c35983f905fa 0xf435c86af06d2 0x165200fc6ad003e 0x124c27f427188e2))) (q (q (w 0x184c2ff88a90c22 0x1abc19586b90a5a 0x7c35a86b708b2 0x182401e88290846) (w 0xbf435643a38d7a 0x102420d882888a7 0xfb43c6882308a6 0x1ad435c83a30d66)) (q (w 0xe8e304803d003e 0xefc249c88d10f5 0x1ad419586b906d2 0xe8c3c786af003e) (w 0x1dac2d686ad0d56 0xf421184290d6e 0x132413884888967 0xf04249427189de))))) (q (q (q (q (w 0x16b41b48611077e 0x1ae43b582710d6e 0x1abc19583a30966 0x1aac00f83fb0d6a) (w 0x1002138c6ad007a 0x11fc0e4818d0a9a 0x110422383130682 0x6dc41185cf0812)) (q (w 0x1acc1f684530f1a 0xcac1d184f704e2 0x1354358801f0d6a 0x7e35c86af007a) (w 0x230a138c3690d41 0xf435683690766 0x7e35786b9003e 0xada0d1c1a304e1))) (q (q (w 0x31c0964271836a 0xbe417e83768747 0x114e238850a86ef 0xfac249c6150949) (w 0x208c35682fd0812 0x1acc20d86090f1a 0x7c04b84b38852 0x166c204454d807a)) (q (w 0x1e342ff882309fe 0x1aac35682fd0a5a 0x1acc20d86bd05e2 0xf400f80970852) (w 0x22822a6c54d095a 0xfdc2044595846e 0x1ad41bb88d50d66 0x13fc22b845908fe)))) (q (q (q (w 0x1e342ff85ad1046 0x1abc356852d0ed6 0x12b435e82f10d56 0x25c1d7854d09de) (w 0x16821bbc03d003e 0x13bc27a84bf0aa6 0xddc35b83f7885a 0x7c04b83af05e2)) (q (w 0xebc4544377807a 0x1abc00f8097007a 0xfda1bbc3770d7a 0xfde04b83af05e2) (w 0x7c1fb83770d6d 0x12cc2774377807a 0x25c1d783770976 0x10e200fc03d003e))) (q (q (w 0x132c279403d833a 0xfde26382f686ef 0x102a23fc24f0571 0x4c20b4c41f02d2) (w 0xa44168441f81ae 0x132e27384928967 0x216a27fc0d70ea5 0x212c099454d884e)) (q (w 0x166e21484ee8aa7 0x169e208831d0ec5 0x1f822efc5510bd5 0xbd423b45eb88e2) (w 0x182e1b483968c13 0x184e064836910ed 0x13ca30ac5070925 0x11bc1fb46758992))))))) (q (q (q (q (q (q (w 0xda445943f78a1a 0x1ab446586b48d1f 0x1aac1ce882708ca 0x144c35d85150d6e) (w 0x11a428446a188ae 0x1aa606388548d4f 0x142a358c4c30a19 0x1a4443246f78986)) (q (w 0x3fc34888688ec7 0x1dd630e86b500ea 0x1a3e09e868f0cb1 0x11bc24484e70a11) (w 0x1ece15084f48f17 0x20663c9887505a1 0xb42414c5150d7a 0x92435944ed89da))) (q (q (w 0x122407a86a107f6 0x1adc355882709da 0xebc04b86b91052 0x13b600f83e107ca) (w 0x1adc276878b0d79 0xf8435588271052 0xb4a276c01f07ca 0xb42350c50f090e)) (q (w 0x8543f0850d04a6 0x1adc3c986a1091e 0x1aec28985170d7a 0x7c1f083e509da) (w 0x151440c44ed8d5e 0x151600f85150d7a 0x21d4350c1d50a15 0x1e2e16982d109d2)))) (q (q (q (w 0x1a941b488890379 0x13d425d82910d72 0x196407f878b09de 0x15141e083e307b6) (w 0x145435e86ad0d5e 0x1a3a2a2c4ed003e 0x1ae41f4813d0a0a 0x13b4211842d0b1e)) (q (w 0x1abc35685450d6e 0x21d4108848e8a0b 0x1d4443a468f89ea 0x1a3c28283e305a2) (w 0x151435b84ed0d7a 0x15442d685f28a0b 0xfb420485c10f0e 0x17441b486b50656))) (q (q (w 0x163c1fc82fd0d72 0x106c211842d0d66 0x1adc28286af0d5a 0x17aa2c7c4ed0a8a) (w 0x132424784890332 0x14142c784ef09ea 0x141627685450d6e 0x25c3db84250d65)) (q (w 0x1ae406483a701fe 0x22f431d861d0cb2 0x1adc0a18145027a 0x1aec35786ad0a2e) (w 0x142a2a2c01f0a0a 0x121c3f0858f84a6 0x10c416982d10422 0x1aac2a283e90f1e))))) (q (q (q (q (w 0x1adc28986bd09da 0x7c28286bb0a2e 0x170627683e88a8b 0x1acc0238027082d) (w 0xbf410a80970646 0x20fc24786b905f2 0x17040a18145117a 0x143c44186b50656)) (q (w 0x1adc28986bd09da 0x1aec35786ad0a2e 0x9e2a2801f0a0a 0x1dfc46d87750cb1) (w 0x151401383c107b6 0x145c35e86b70d5e 0x7c28286bb0a26 0x9e1c384d0803f))) (q (q (w 0xfcc20444ed89e2 0x151608083ba8a0b 0x1b3a2e0c1b90575 0xd7430f45d186ba) (w 0x17ce1fa84548bd7 0x18ee08181070005 0x196608281090a3d 0x1a3e1ec83d505ed)) (q (w 0x19ea1a0c3410801 0x1aae0048013001e 0xe1e1c3837f0949 0x7ba357c1bb0575) (w 0x1f6a2cec1ed0b3a 0x3d441346b38192 0xdfe1bf884081eb 0x11542278345066d)))) (q (q (q (w 0x1dd614c82d08d6b 0xae23bfc20f05a5 0x754287478b8476 0x20660cb81888fb7) (w 0x20a611884bf094d 0xada41fc17703d1 0x1b3a420c2bb0162 0x3fc097485b8bd6)) (q (w 0xa1614284ee90eb 0x8fa43bc2230931 0x8042464879849e 0x556056815490f7) (w 0x12ac252824f0479 0x220e0c08272847b 0x22360a9815103dd 0x126a447c1fb0c41))) (q (q (w 0x201c24d489d8446 0x227e2ae81dc8937 0x2002454c22304c1 0xb3a170c2e107fa) (w 0xb420c48ab8422 0x108c20948b38056 0x87415f82ae9173 0x230e23a850e917b)) (q (w 0x232e03380691001 0x1152466c42d0911 0x18821a2c44f068a 0x15640f148d386ba) (w 0x235604087ea8ab3 0x5b43d648e5818e 0x23ae06b839691d3 0x124a476c2a10011)))))) (q (q (q (q (q (w 0x3f43364387870e 0x119c22748ef8dca 0xaec031833691e3 0x15ec0da834508aa) (w 0x13cc2c688430496 0xe1c17384a7016a 0x35c42a4387894a 0x23d63b2812e91e7)) (q (w 0x161e00780090b0d 0x23de10181fd0011 0x23e610181fd0af5 0x23ee00780090cfd) (w 0x240a9815103d1 0x22fa47ec163001e 0x22fe0f581e900b6 0x22fa47dc01311f5))) (q (q (w 0x4c47e48bf9082 0x22fe45f82ba91fb 0xe2c26748ff8366 0x2406287838b8a16) (w 0xc1a481c1d10919 0xfd420949058632 0x6640ca81e8920f 0x11ac1c583de9213)) (q (w 0x242e17c84188717 0x133a1c0c38106e9 0x1df40e888219042 0x21ee238887a8efb) (w 0xaea486c46b089d 0x92c15b490f8366 0x133641084cc9223 0x23b2245c4630915)))) (q (q (q (w 0x8fc15c48218536 0x12ec28548ed8ffa 0xcb419384b89227 0xd1e1a38476922b) (w 0x2444286850b0376 0x6540f6491784a6 0x246e0dd86b49233 0x229248ec91105a1)) (q (w 0xd7433648a5895a 0xb52490c619123f 0x2cc25449238542 0xd1c286478b8f16) (w 0x245c16843478a16 0xa401781ec922f 0x9cc136892582aa 0x13cc18e8880924f))) (q (q (w 0x18415c488189e2 0x7a2494c24f10da 0x70a495c1d103aa 0x2424496c1ed00ba) (w 0x24260cc819502ba 0x3ba497c41d0909 0xb5a498c13f0086 0x143a16bc1950326)) (q (w 0x195c3fe493388c6 0xb3a49bc911126b 0x10bc24749398542 0x24f619583bc9277) (w 0x110a3cac1a50f29 0x109417b493f835e 0xa44136494188ca 0x1ba41d3863e9287))))) (q (q (q (q (w 0x1b4c1d3863c928b 0x252614884f4928f 0x80c4a5c28d05a9 0x253e1958740929b) (w 0x7a24a8c1fd059d 0x2b4120405d80ba 0x7b24a9c27304da 0xd24035405d80ba)) (q (w 0x47c092850f00aa 0x6740cb81ec8693 0x255615187d6832f 0x208400780130b91) (w 0x5524abc2a10536 0x55615c82bb0372 0x256610a82110d55 0x1dd21fdc2e907f5))) (q (q (w 0x4c2bd495b826a 0x15d628985748af7 0xe2a170c14f05c1 0xb7c1b7438b82c2) (w 0x245e0b0891686df 0x222426c5131099 0x382043c087000a 0xcda044c0df000e)) (q (w 0x37e226844f00ca 0x1e2a070c1630af5 0x145c2ec423b8476 0x17660e884768af7) (w 0x129a3c5c7f1059d 0xc1a269c38309a6 0x23e3ab83f5011e 0x70a3abc289059d)))) (q (q (q (w 0x70e0f4805d03a2 0x11e24aec75711f9 0xbf4206447985e2 0x25862dd83f292bf) (w 0x61e1208007030d 0x1232120c2fd0e71 0xa413949638386 0x10ee23c843a92cb)) (q (w 0x9cc23cc1811101 0x104c18c843c92cf 0x25a61ae8628887b 0xa1a4b5c35d0c61) (w 0x6fa143c5310ad6 0x14c6227844d00ca 0x238403281cf037d 0xab422140658f92))) (q (q (w 0x8b413641bf8a5e 0x113c1a2847a855b 0x15ae009888c88f7 0x80c0b188f7001e) (w 0x4c2db488d83fa 0x10622dbc009001e 0x12bc38b48f7920a 0xcac22349058e26)) (q (w 0x25be13482b692db 0xae24b8c2110195 0x195c15c49738156 0x207610a881c92eb) (w 0x125a4bbc4710a1d 0x10c4247497986d2 0x11c426684528863 0x13360e882b688a7)))))))) (q (q (q (q (q (q (q (w 0x5624bdc14505a1 0x64c0b9497d8592 0x25bc0f341738b2a 0x16561ae862e83cf) (w 0x4c0ab496f8e86 0x3824bfc009001e 0x4c0a849818456 0x26160b1800f1307)) (q (w 0x1c8a4c3c35d0c65 0xb3a4c4c6710796 0x1b4a4c5c7ed03ca 0x80c167498d895e) (w 0x4424c8c2a1131f 0x264e42082bb00c6 0x22fa4cac9470d89 0xbb406c49978376))) (q (q (w 0x12aa4ccc2e905ca 0x15441cd40b38166 0x5e44c0826e9337 0xd541d6402f805e) (w 0x26761d3860a82f3 0x133a4cfc3db0221 0x18261a389010c12 0x3724b2c02b12c9)) (q (w 0x8ac26849a18766 0x5fc0f749a3846e 0x18240ea890083df 0x10ee21d848e934b) (w 0x140a4d3c18104d9 0x16b42ff83bb114a 0x123a281c76b0a5a 0x13b44a448a5842a)))) (q (q (q (w 0x123a4d5c42f1353 0x26be10a89ad884e 0x26c6278802709e9 0x26ce14f814305a9) (w 0x98a4dac2a109e1 0xa6c4bf49b78446 0x18e24dac4f1136a 0x18e6004800f0026)) (q (w 0x4c00780090b91 0x21060d988409373 0x26ee009800902a5 0x26f6285848709e1) (w 0x1dc44dfc0fd0cc9 0x26f416749c1825e 0x270e1368958937b 0x7724e2c4230065))) (q (q (w 0xfb40b684990bce 0x96411189c50b02 0x5444bf81f11386 0x8443f081af02c6) (w 0x204c4dc82b70cfe 0x3c004858702a6 0x25fc07081630026 0x26f425684bb0992)) (q (w 0xb3c108880f0f8a 0x179e25d84f084b3 0x26fa2e5c5cb07fd 0x13a4285467f8216) (w 0xfa23f0c2590912 0x13bc283848f0596 0x11c40b1846f104e 0x96414d82a10fc2))))) (q (q (q (q (w 0x13a42168898901f 0x1f842388163101e 0x96612c82a10536 0x190a3f0c32b10c5) (w 0xad2407c0d7018e 0x1b323e3c2630f8e 0x1aa44cc6bf035e 0x1ae092811f00aa)) (q (w 0x1b6a4dec0ff0cb9 0x1b124dfc63f0192 0x270e407863d0192 0x271e0ef876f0ee1) (w 0x16024e4c00f002d 0x272e00780130012 0x1f8a2c3c0130b0d 0xe9c30949cd82da))) (q (q (w 0x271e03989c6939f 0x5b444fc89f0a21 0x1b4c0b6873693a3 0x271e0d789c693a7) (w 0xd4a4eac5151145 0x276617e89d78102 0xe8a4edc0d704c9 0x158c13049dd81fa)) (q (w 0x277e11884b68ac7 0x158a486c1b51219 0x884133456382da 0x10ac3d949e18136) (w 0xf7640f83dc93c7 0x7c44f2c0810fc5 0x27a6040813093cf 0x147a4f5c84b0b49)))) (q (q (q (w 0xda444e407980f2 0x138420388a8913b 0x14b428885f50ad2 0x27b610482d2880f) (w 0x9a40f449ef828a 0xbbc30349f1856e 0x1e924f9c2e905ce 0x24aa3d2c6c51386)) (q (w 0x1cc097492b8302 0x27de3b084e093eb 0x27e60ff82050d11 0x27ee13f827b0a45) (w 0xbda4fec90509c1 0x241443b49ff8632 0x16420548778e26 0x28062e9844280b3))) (q (q (w 0xca459c8b311ed 0xfd44454a038326 0x222e0b2816d0e1a 0x1c2408585b50565) (w 0x2816083851a8b6b 0x13ca503c42309e1 0x28044ea4a098766 0x81c100868893ab)) (q (w 0xac40c848e9403 0x21f240cc1e903d6 0xdd2505c7090216 0xb4a1bac4ab0706) (w 0x4f43888a0d8416 0x1bc44682d2941f 0x270c3b8895b026a 0x1bc42286249423)))))) (q (q (q (q (q (w 0x1d940d28771115a 0x16d608585110b6a 0x1c44422c35d0c49 0x22b44f786249427) (w 0x26cc4e14a158216 0x59401582650312 0x82c0f581e910be 0x144c28a87150e22)) (q (w 0x149415981a50b6a 0x285429e853f0ada 0x1d4a50ac10b0d8a 0x283a508c76d1422) (w 0xb143318a110a2a 0x1a22507c709142a 0x4d41694a15853e 0x1ae128806a942f))) (q (q (w 0x1c42507ca0f0db5 0x16d62da85150f8a 0x198c38885151421 0x1c242da82c50f8a) (w 0x16d650782770db6 0x1a22507c13d05a5 0x285c4ad820303fa 0x285e09e82d09423)) (q (w 0xacc50cc7890265 0x287608587089437 0x12fc50fc29b09e5 0x288e069851a9443) (w 0x1f122f7c2090bdd 0x12b44024a258496 0x10c621882f6900b 0x1a221bec37d0841)))) (q (q (q (w 0x5041f4442188e2 0x28a6216848e944f 0xa0416881430c85 0xa643eb4a2b84ee) (w 0x6842458908945b 0x20f43d244218842 0x1c4c5168a2b027a 0x143412984c305a2)) (q (w 0x1b1410181fd0d12 0x145c4604a2f8e2a 0x189412984210e22 0xb3c4f7850d0a1e) (w 0x1c5c36d8a2f143a 0x2302210c7150b6a 0x189428b83db107a 0x1c5410582090e22))) (q (q (w 0x28c61f182d2945f 0x1c5c36d8421145e 0x131434444218b6a 0x1c4a517c20303fa) (w 0x21644aa82770f4a 0x283c33180fd059e 0x16d438b8421145e 0x132450f47a58db6)) (q (w 0x283e377878f075e 0x283c34481fd1461 0x10842da87171322 0x1f4424744218f4a) (w 0x115c28e45b58e22 0xffa28ec7c9070e 0x1e96205840f061e 0x15a411089e110f9))))) (q (q (q (q (w 0xfd428e49e18a22 0x19424380328a3b 0x85c3124a0f87ea 0x9fc0b38260943f) (w 0x40c1108790945f 0x78c09382669463 0x5ac0b382e09467 0xabc08382c31466)) (q (w 0x157445e8a310f22 0x41e288852b0ad2 0x17fc2808457089d 0x34c17045018a5a) (w 0x101c133827f019e 0x88c288856902da 0x148c0b388a8880f 0x101c1f785bb13f6))) (q (q (w 0x1c2c21f8501057e 0xfac28885690d0e 0x41c0d381ad034a 0x97c09941078446) (w 0x40c50242bf83c6 0xb0c0b581670a5e 0x1e4415788bd1466 0x144429585690aba)) (q (w 0xb0e07a84f48207 0x287404085130fd1 0x14060678a22880f 0x1c5c35684070e29) (w 0x16d2203c6db0842 0x77c0f181f102da 0x6dc28a80810fd3 0x22a62b8856d0f2e)))) (q (q (q (w 0x1444294855d057d 0x84434442bf8ed6 0xb3425f819d117b 0xecc1518a0908b6) (w 0x156c29481331386 0xafc28a87110fd2 0x198c09e80810d8a 0x22a415a82b3058a)) (q (w 0x102a15fca1d0d8a 0x106c454c5b907e6 0x1c341d9845b0a3e 0x14744e180d304be) (w 0x14a42ff88230266 0x1bb43b5852d0f1a 0x1c3c24886c50d0e 0x17341f987a48a3b))) (q (q (w 0x7dc2da85230b76 0x1a1c38581e103e2 0x39a2e6c4d50922 0x69c0d6816b02ce) (w 0x1d9428081328f4b 0x17340fb85c30a5e 0x784343870b0dda 0x28160a282d28b9b)) (q (w 0x7840f885cd0c4a 0x88428e85150f4a 0x1a1c38586ed043a 0x6b40d28a1d0d8a) (w 0x22d22e6c1af034e 0x10bc3448a238422 0xa8c504845b097e 0x14a409989c30766))))))) (q (q (q (q (q (w 0xac428a85730e22 0x1f42518ca1d10fa 0x116c28f841b1152 0x4cc4e180d30766) (w 0x156c28a88230a52 0x1e942e6851d0aae 0x1c2c3768a310442 0x287424886c50d0e)) (q (w 0x6bc38781ad034a 0x14764aa89c288b7 0x1c342da888b141d 0x99c28a816d0e22) (w 0x14fc29485250ed6 0x116c154851d0266 0x6bc3878a1d0d8a 0x1b6c38b8407057e))) (q (q (w 0x1ab404084210d5a 0x144c08142bf8842 0x1c5c343870b0dda 0x1fa2203c7130446) (w 0x20436285710f2e 0x1b141118a1d056a 0x116c28a810288b7 0x1c2c37684070e2a)) (q (w 0x1c4c11187170d0e 0x1fcc43b41038d8a 0x144c389878d020e 0x26da083c9050e2e) (w 0x4f4362851d110a 0x149415882c50cc6 0x4bc29e853f0ada 0x1c4c1118717143a)))) (q (q (q (w 0x1b1408387150102 0x1ab408181af0e1e 0x40e21086db057e 0x1a24083c29b05a1) (w 0x78444882648563 0xc4b08168857f 0x12320b4c22101ce 0x122c388440788c6)) (q (w 0x12641be849c88b7 0x148c2a485f107de 0x2014209437d8a5e 0x1c2228ec3f5094e) (w 0x215c132410d821a 0x78c0f881270ae3 0x5b42dac2b303ba 0x106c20e845a8b9b))) (q (q (w 0x840f0840d03e2 0x7c4245401b8036 0x107400e871103c2 0xfcc205840f0836) (w 0x6c13289fb0b76 0x17340d681a702d2 0x1a1c38586ed0e1e 0x6bc2da402182da)) (q (w 0x9ec00d880082d3 0x98413381ad034e 0x1c2c37682af145e 0x8200dc16d0d0e) (w 0x5a4387801b0446 0x15b42ae85691046 0x6dc288878d13c2 0xf74388401b82da))))) (q (q (q (q (w 0x24fc22b845d0a1e 0x147c07385b907e2 0xacc387883d021a 0x88412d87a50a3a) (w 0x1a1c38586ed0436 0x59438684910dde 0x1c42010c16702d6 0x204c22b841b090a)) (q (w 0x4361fa87c90826 0x5641f784b10931 0x1f403c41698b72 0x72c0d381dc80f3) (w 0x24fc028883280fb 0x72c0e68773088a 0x1dcc25683848397 0xcf4028850b0802))) (q (q (w 0xfc449f844708ae 0x14bc29185490bba 0x147438781cb01ce 0x87411082a904b6) (w 0x1a1c38586ed0436 0x5ac0b2870d09ee 0x1e42028c49102ce 0x43438741cb943a)) (q (w 0x72c0d281af03b6 0x6dc2e7870d00a2 0x1e342fb85110aba 0x1460b2852d0bc2) (w 0x43634386ed00f1 0x27fa0e5c5690a21 0x14ba0e6c3f50982 0x287415941db8a02)))) (q (q (q (w 0x99219ec5550ada 0x15b42b482b3024e 0x562093c1b70a22 0x1c440fa81f9021a) (w 0x78c0ee81f1080e 0x874343870b067a 0x1d8428e410d8442 0x1c4c0b2816d0e1a)) (q (w 0xb5c0a189c283eb 0x1f2425b846b0d12 0x1c3413283f50a3a 0x1e3400d85690bee) (w 0x1b140fa87130a22 0x85437b86888037 0xb5e23184070422 0x7d408681a50035))) (q (w 0x1b14111821b0e1e 0xcf409381e28037 0x17dc010410d835e 0x6dc3c6856d0b9e) (w 0x4340b682230e26 0xdc6c50036 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725388294),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(13,42040527082195052320810978682847256623),(15,1425454),(17,130868802688602808906743815),(19,1135041812513890484),(23,6899911046515666509959),(25,8560329705972183711912),(28,84629271881429188815798289),(29,3122240455364105195389349438561857214248787978),(30,1080992019110232241),(40,344406133220809733432276947057917750009895),(41,128451098641342737766514699),(44,576517933821083686),(46,96768768655499),(47,129207784038539),(50,73450951463264431780536494),(53,544755279328478220417351524496),(54,1139547611231781084),(60,14942159963120948363279),(62,11142108172536586280998),(67,11678122127),(68,12215058583),(71,1094503917638443208),(75,133604085973038),(81,127242468005662085500534803),(82,534854176828936409132123234440),(84,1414180314733232170),(89,1094498966211616915),(101,16711606448),(108,76171182131347189529133243),(111,129758144512204),(112,98968060395688),(115,16616688732438838669006218255830958086),(116,247615514018863101733507317766),(122,9187564045425740292290),(129,138550948839510),(131,16711590048),(137,12483526811),(138,199018786103370),(163,80273610948643),(168,873790146729820294),(169,873792345753075846),(170,7158178969947227742342),(171,124804368777350),(172,14905419600110310195234),(173,873797843311214726),(177,107214464712872),(180,549957784193497929607120731413282958934050),(185,73450729886136926427553966),(188,15053052125886106107970),(190,136905372827879),(193,819750800968704134),(194,1035927981531660455),(195,599232499111751435999570624679),(196,1035927981128999046),(198,7302553858654636807934968194465862),(203,128104850071694),(209,4722884453457749278807),(219,3408000),(222,157236001693722),(223,492747810991224017340240771176099479879714),(224,1053937981860438154),(225,8744810635517526139046),(229,2547840),(230,626471715551029907878466568358),(237,2028404385075001391856204877324298),(243,56524108186546687029100686),(247,824254950485901447),(250,39049682962040578033230477076923277351),(275,1135039612953878729),(276,11289920815357093109778),(284,9187564044324886380738),(285,134156727574675),(286,8966135548799832473746),(287,1089971177462849682),(288,1135033558256771143),(292,1044962122311344322),(300,16980582641),(302,247613398103517356855681761295),(312,129205167079597),(322,9298280542513307295960),(323,247605237042488134778759692312),(329,1292599619347955737),(342,1094475876803190950),(344,1121490876490842198),(351,767614104159522502347782799374),(353,9187564045425740103864),(363,1139544312562671702),(364,80273610948675),(368,29922832695026112912244742),(373,14794739153262386675778),(385,12027736550504451858438),(386,15436677319),(387,13423403142),(388,15436669062),(395,9298280542513911234761),(396,127008761258150),(409,12175328519691929477130),(411,13691871370),(414,1364637970120269866),(416,1639378441600868396),(418,129207784546474),(419,1139544862251368620),(420,76472675432724834878128272),(423,1540279456910983183),(439,282280555275775397087943393298),(440,12470512453668838203410),(441,16242082003),(442,133605830836370),(443,1121515068766748853),(446,4125806661722910743014263376384913609589063714),(447,14564352151),(448,14832787602),(449,133605831123122),(451,9187577560622870315190),(453,1139547061408850093),(465,157233853972505),(469,918844286824349742),(470,15052993570294320398402),(474,1288079527045734425),(475,1777848),(495,139103993299117),(503,194620672491619),(504,194621209362531),(505,194621209395299),(507,76473745654671819746640066),(508,16242229475),(509,16242262243),(511,13282196226605859799080),(512,13429788193594314162220),(515,139104396075184),(522,1044962122311188519),(527,157236001693710),(528,102266796630102),(536,8892285518812213018793),(538,950360688727310483),(541,5111781311226231937892171847663784),(542,9150666051479267508390),(548,576509136654090262),(553,9335169527061702672557),(560,2170465435547780508135207559380998),(572,75264635363083714307678375),(573,9298240006267967209642),(575,134702725243034),(576,1139547610493149365),(585,134156727894228),(589,1878064824006098994),(591,11585118278274758623261),(601,16711606432),(602,1121523865060974759),(604,2028466291749516060052333485178886),(610,139104932823221),(613,9187573051525080752340),(614,130304678707373),(617,9298276039463032750258),(619,56522004955947568431063127),(626,1089973926376145066),(630,76171514204269013099806900),(638,576524531696156754),(639,1288079527045980215),(641,601692661014597148005957599258),(642,108211921663782136115421254),(648,3539072),(652,1819525176280154224),(653,14351864145614343323654),(655,14942159955973048975366),(656,127242025229758921382625287),(658,3449143),(659,3481969),(660,3514655),(661,3547451),(662,3383424),(664,8707921672960638042284),(665,14794739135668052885538),(666,14499591248083033849922),(667,3449113),(668,3416349),(669,25300221966),(673,1121523315976634537),(674,12765561280206010277917),(675,1801510777770672240),(676,3187043),(677,3187015),(678,132506990731433),(679,102816082608267),(680,3514711),(681,190767012429838),(684,211692274780913678),(686,3547439),(687,11326598117525976858630),(689,31131906138138427236147242),(692,3547447),(693,480375143361745342276480090246),(694,3416379),(696,1396212645199396886),(698,14020088512500852293692),(699,80273610948709),(700,14647165200672710262850),(701,114852565094406983399596124),(702,3318091),(703,14942313105852063088706),(704,1035908187906162790),(705,16712106168),(706,102816619602074),(707,1089970077414260850),(709,1080944184179867760),(710,837771247731761298),(711,139104060121269),(714,133050571571313),(715,12507189738243388162054),(716,1121530463808970968),(717,1121530463137759433),(718,8633913992245169733770),(720,1135039612953886924),(722,1558314196654506013),(723,9150666051479267909830),(726,3514715),(729,702641815480746012),(731,1116991675178483832),(734,14564253830),(735,1121523865061089449),(736,102816082509963),(740,1053922586415644778),(741,2434166482744992868098160277864488),(743,3416427),(744,131953609588753),(745,3481963),(748,1080994218401956011),(751,3039575),(753,16174678121),(754,15705358563),(755,1139547611231748280),(756,35063092006408789468790858),(757,100065222729782),(759,11745337489),(761,1094503917571096746),(763,3449209),(764,4722776358269995270214),(765,1288079527045980185),(766,1558304301049856026),(768,576509136654090295),(769,1558304301049856059),(770,576511335945879578),(771,9298276039463033012434),(772,76473708765688922161709228),(773,12618090910408166268950),(774,1044962122311205058),(775,576517383058546710),(776,576519582350270546),(777,4243161012903637884942),(778,9335147006313780453588),(781,139104395952333),(785,136905641238704),(796,810742502202212376),(797,15089733922307694616582),(811,1053937981860438171),(812,14942272563556993163270),(826,1139547609419415733),(827,222108463186019),(829,819735405792378934),(831,10469466139),(832,1292583126337929242),(833,842270997323333770),(834,123623216985055448723996682),(836,98967590600790),(838,80273610948698),(839,121509458231453),(840,23286988814),(842,235851082842137),(844,70374582861849),(846,1414163272303001629),(848,139104596926637),(849,1135006073687965820),(851,1139544861915709645),(852,252231819058159630),(853,819754099772031030),(855,129205167055002),(856,139104530170037),(857,396364600662237198),(858,129207784259722),(890,1540279456911474713),(935,1360113478899417105),(936,16174653600),(937,157236270161942),(938,19193315345),(939,12282405040),(940,1085497268340605101),(941,4722911482202137485337),(942,2028448957264014187371642338213922),(943,3481959),(945,4612167953617241980942),(946,3547423),(947,1058448728514674830),(948,133603213631658),(949,3506304),(950,2351232),(951,2482463),(952,157236270161934),(953,11142315338119512449038),(954,12148015257),(955,1135043461982617785),(956,20334198798),(957,157236001447953),(958,9335169527057608974507),(959,11611144337),(960,1292563883072307222),(961,3481935),(962,132503500562592),(963,3514703),(964,2580767),(965,1116992774958588056),(966,3440768),(967,139103053611202),(968,576493191252230170),(969,139102986281120),(970,1040432131049119787),(971,3481903),(972,1914056233065955342),(973,2810167),(974,1292563883072208918),(975,3449175),(976,2810143),(977,396364600662245398),(978,2028404386284037923464322595741730),(979,10588949044705714552854),(980,1400667868462891030),(981,576491542320398358),(982,576487143736918030),(983,1544761063621574670),(984,11745468576),(985,136904768684201),(986,1396163716999209010),(987,3800425643781877055505),(988,14315123807345938333762),(989,102816753746073),(990,1139547611231617208),(991,102816686686381),(992,102816283844747),(993,12550815883),(994,16174743727),(995,17833722122377505911554070),(996,1094504467595583658),(997,3416411),(998,1135004421198839854),(999,40686628061198),(1000,1121524407836917846),(1001,1288079527045947421),(1002,1135039057694302232),(1003,1507481),(1004,1499289),(1005,139102986313901),(1006,1089997560506671187),(1007,15503745190),(1008,481935743770910742),(1009,216198623187353614),(1010,132506722082989),(1011,100617059377294),(1013,8590114830),(1014,102816619602090),(1015,94905289007684416478355482),(1016,1116994424628682904),(1017,3449203),(1018,124528251543654244281122872),(1019,1974441),(1020,1670866251771428886),(1021,12550750259),(1022,102816753819802),(1023,2028448957264014187361744988487686),(1025,1121529914053157077),(1027,3416435),(1028,13651153631026661179442),(1029,2028456387322249135360833805762570),(1030,11585073225236054728730),(1031,10200997911),(1032,13208332681418425950255),(1033,1139543212648317098),(1034,1666466560019808306),(1035,16980344949),(1036,8892366571509669814442),(1037,13355929156954310008879),(1038,16174735529),(1039,132506990731465),(1040,136901614207111),(1041,3449191),(1042,1117025214578606280),(1043,136903761952962),(1044,1121529913046163637),(1045,930969599781064652067789275161),(1046,576510785921196057),(1047,1121515066820534441),(1048,1914089222441615402),(1050,1116992775226917016),(1051,16107307098),(1052,4722911466257004249113),(1053,12282306720),(1055,1040428282691272873),(1056,102816082665619),(1057,136905573990569),(1058,9664602198),(1059,157236001456153),(1060,1094498968359362743),(1061,2842911),(1062,563016481593032760),(1063,15637807273),(1064,70374582853649),(1065,3210003717241516040217),(1066,252231819058135054),(1067,1441849),(1068,139104933011676),(1069,131953610326070),(1070,13356005721448725102666),(1071,136905372786864),(1072,12349317273),(1073,414381198463688726),(1074,1558314197728321565),(1075,119310703411353),(1076,1558304301117038621),(1077,1121523865061040289),(1078,134702725243050),(1079,157234122432534),(1080,8590319642),(1081,1099011914909311159),(1082,157236269916174),(1084,1103514961828012178),(1085,139104395583661),(1086,576493741612089370),(1087,8590147606),(1088,9187577558973266985127),(1089,1040432681274695830),(1090,1310777),(1091,396364600662482970),(1092,1292583676697788442),(1094,98967926202510),(1095,6862837375892594237487),(1097,70374851567638),(1098,1035925232752582790),(1099,16174620832),(1100,8633913996085943459883),(1101,12549775387),(1102,111829918476942290041921591),(1103,576487143736950822),(1104,8486331036855090659496),(1105,3473536),(1106,16175136937),(1107,133603213631642),(1109,16174743725),(1110,19193348113),(1111,29058318350),(1112,136905573990583),(1113,127008760971407),(1114,132506923172013),(1115,188567989174286),(1116,1121528813870399654),(1117,1878051077896093722),(1118,1085466478122434646),(1119,873801143859667114),(1120,8590147601),(1121,139102986543277),(1122,1666466567536140370),(1123,544983389170769934),(1124,3039579),(1125,16616688715103144019930474951534026758),(1126,136905372827849),(1127,70374582853646),(1128,13355960682703672369226),(1129,102264245985338),(1130,8590319638),(1131,8966180598543021744322),(1132,16174547089),(1133,16175136913),(1134,76171477315286115515269330),(1135,12619077197077225750535),(1136,1094504467595583690),(1137,132503500488849),(1138,70372435550233),(1139,102815746990219),(1140,4722830383871055749134),(1141,1540279456911474743),(1142,8929066406522781909138),(1143,1080966175620202523),(1144,1085496717980573866),(1145,391843957598208014),(1146,29058351118),(1147,127008760971398),(1148,7158147446950403104914),(1149,837768498281513018),(1150,810744701695393960),(1151,873801143859667117),(1152,1139547061408858292),(1153,132502963724459),(1154,1135040155125456982),(1155,1094503917638443174),(1156,1053944579802652841),(1157,127008760971335),(1158,1139539913509134509),(1159,102816082665626),(1160,102816753819818),(1161,139104933011692),(1162,247615514129579596624601300998),(1163,9335133468024087371936),(1164,833262699832221838),(1165,1058470169796796554),(1166,102816485294240),(1167,131951864545297),(1168,131951865495580),(1169,136901010202784),(1170,7158142941701373878410),(1171,58639691477384140665700490),(1172,134702725243019),(1173,1067480117562171565),(1174,70729023428980979902275750),(1175,111225898316026438285582384),(1176,7969898747490334834833),(1177,139104396075228),(1178,70729060363004822636822699),(1179,8633918501343362138284),(1180,16711549097),(1181,136905372336297),(1182,1558304301117038618),(1184,72846525446946367144100034),(1185,136901480038566),(1186,9150422813659485626426),(1187,9150404799260976144438),(1188,136904768684215),(1189,100617126486176),(1190,100617059377312),(1191,1135035757280059467),(1192,12349464749),(1193,8929061902373466046630),(1194,2039961),(1195,1121524962492252266),(1196,1085467577835462710),(1197,12147990681),(1198,824255500577505448),(1199,1612345848116207654),(1201,8892384588107202551974),(1202,101167351849095),(1203,75264635363083714307678358),(1204,126453501796454),(1205,136349106503793),(1206,1630361895557619754),(1207,133057014268018),(1208,136905372393645),(1209,102816283811987),(1210,8633918497494601662635),(1211,139104395952301),(1212,13651113095330339184727),(1213,1507473),(1214,1000293334364073782189368819741),(1215,124806650757288),(1216,842273747646120104),(1217,58639543853887556504600710),(1218,810742502202335366),(1219,138548129792113),(1220,1116978477884440669),(1221,6899911046516270555303),(1222,9150404784419448447030),(1223,12349464745),(1224,16711540905),(1225,111612980969628),(1226,1116992773347287094),(1227,1058452577610760367),(1228,1135039063264878779),(1229,1932092074401251350),(1230,103367622207080622914215958),(1231,1139532212162674826),(1232,1121515614361501830),(1233,9298262511619103187123),(1234,76473708765688922161709233),(1235,1040432681274720431),(1236,76171514204269010885206196),(1237,623997044361412269568255492265),(1238,132506654736553),(1239,16175128745),(1240,9298280542513306992820),(1241,11812544665),(1242,1121530463204958380),(1243,11437499272096421175318),(1244,1053941280395296874),(1245,7158147443101709697162),(1246,837755298705260571),(1247,102264782405655),(1248,157240632238094),(1249,12215058455),(1250,75264524642109965081100456),(1251,3948013091778749390865),(1252,54408008319304680359378960),(1253,1035926881885814886),(1254,3800277003555106373646),(1255,4464630029828476837902),(1256,4722830383871055749162),(1257,9150620988537844391975),(1258,4612194984566090121258),(1259,183623408468015),(1260,1504258906229653551),(1261,1396163716999208998),(1262,1288061932712206361),(1263,1139544311555645621),(1265,136904701575337),(1266,26391433494550),(1267,97309933486102),(1268,19193520150),(1269,1292601818639646749),(1270,11745362065),(1271,1433745),(1272,6899915550115562381482),(1273,138555110088899),(1274,157233317101585),(1275,576527280542384184),(1276,810745251450986582),(1278,931007080798042347317307818040),(1280,1085466478122491990),(1281,70126220951324129169359015),(1282,1441937),(1283,1121530463808970936),(1284,136905573728409),(1285,576508035330433074),(1286,16174669984),(1288,96217804775510),(1289,16107307094),(1290,833264898654019670),(1291,1507485),(1292,173174826385422),(1293,2213875024314650247182),(1294,5771845659),(1295,132503030120464),(1296,136905506881717),(1297,16175161517),(1298,132503299317935),(1299,120960775823505),(1300,136905372541104),(1301,66526225309751),(1302,1482905),(1303,11437526291494759424041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084367,get4 s2084367 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084367 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcf4010c08103c5 0x20450d410d835e 0x6bc086825f143a 0x145c38882d70e1e) (w 0x1b1411187130036 0x7e403c81588037 0x157403e81e303ba 0x1444343870b0dda)) (q (w 0xb5c388851703ea 0x8203cc7130d8a 0x142010c5110aba 0x1c4c010805182da) (w 0x1b14111801b0552 0x159c29483a28043 0x1b1432189c304ca 0xb4c14f88bc80fb))) (q (q (w 0x4360a182d1145a 0xcc4431407d80fa 0x198c38482c101ce 0x1c2c37683c107b6) (w 0x109445241278d0e 0x130426182f70d12 0x143c286847108de 0x97c38681270dde)) (q (w 0x1f40b6816b02ce 0x1c3c01085170e22 0x6c15582a900f2 0x88410e821b0e2a) (w 0x6e36282230e26 0x6a010c76d0265 0x1ab436286db1456 0x6e38a81030842)))) (q (q (q (w 0x145c388810d1385 0x15b42928263036e 0x1e636282af0ade 0xb5c38885171415) (w 0x28ac03c81af0e1e 0x14413040798d8a 0x1460e580790d8a 0x1b1450e89c30f8d)) (q (w 0xb5c086870f035e 0x28ac02885170e22 0x108435686c50db6 0x14600d87150206) (w 0x98428f816d02d1 0x6bc0d681a7145e 0x201c2b480d3019e 0x6dc28887ab0f22))) (q (q (w 0x1f60a182d280f3 0x6b40d3824303b5 0x85410881df0d12 0x270c040807d03e2) (w 0xfac40a40cf84c6 0x1c3c23188130a16 0x201c15a81a5035e 0x28bc06740d38ada)) (q (w 0x1c4406985550ac2 0x1bb450e80790a2e 0x1c5436286870e16 0x76a03cc6ad0e26) (w 0x1e4401081ad034e 0x204343870b0dda 0x145c08687108043 0x9fc13d8a1d0042))))) (q (q (q (q (w 0x1e438a82810c86 0x1b1436d801b00a2 0x6e08184210d5a 0x2822010c9c30f55) (w 0x166c2f240518546 0x1e3c1e98493104e 0x244c42c846b08ea 0x1bbc14d82a10d12)) (q (w 0xf5c42c40798976 0x1bbc03c87bd104e 0x4a203cc01b0206 0x33e2b385290102) (w 0x14a44aa89c30259 0x2874362880d0ae6 0x1e5c3b9837c81a7 0x1cc0fd82c1100e))) (q (q (w 0x1894331853d0a82 0x1c2c0a2813d025a 0x9f40b682d10d0e 0x26dc1338277048e) (w 0x255432189c3019e 0x135427b8a1d01a6 0x1b1411182590e22 0x1b6c00d80790e26)) (q (w 0x6e08184210d5a 0x23da03cc76f03bd 0x75422840cf87ea 0x11cc11c40d3839e) (w 0x2492081c48d091e 0x604441826d00ba 0x49e02e8926821b 0xf2094c3ed0939)))) (q (q (q (w 0xf63de85e7063a 0x132421c831d09e5 0x11a40e641338902 0x5a6039862482b3) (w 0x21c20d3c38f099d 0x2043b841cd8216 0x78e195881a83b7 0xa24146877f0d11)) (q (w 0x22820fac2d10036 0x7e614884230416 0x49a114c55f0451 0x239a11cc00b02fe) (w 0x74415d425f8372 0xb6c16f839a84f7 0x53404e822884ff 0x35c3c081bc813b))) (q (q (w 0xaa61fa83448453 0x7a155c2fd1021 0x73c15d42af921e 0x24a400742c1859e) (w 0xcf61b485a485af 0x21d41b4849b0a79 0xe3e07b88c0870b 0x7a1eec42b082d)) (q (w 0x270c46a440b8102 0x7c404081de8843 0x11760da88f088b7 0x7b2238c0c913d1) (w 0x26ea240c20502ea 0x13ca242c163001e 0x442245c4c9053a 0x1cfa24dc013001e)))))) (q (q (q (q (q (w 0xada258c74508c6 0x121422744b792ea 0x544136450192fe 0x240228ec009001e) (w 0xae4070823704f6 0x3fc38f452382ba 0x126c15e452f8cda 0x1d9443a42bd890a)) (q (w 0x157e10d887c8937 0x13d22b7c17b12a5 0x35c36345738846 0x4143ff459b8e12) (w 0xba417184108b6b 0x173611884b685c7 0x4422eec9811141 0x113a2f0c005000e))) (q (q (w 0xaf22f8c27b036a 0x4c4e442bd81c2 0x93c07046878012 0x1d8621784f48def) (w 0x1fd228ec0e10a39 0xb743e7476f8a5a 0x164c1af477385b6 0x268c279435f8af2)) (q (w 0x6840ca84128b27 0x1e4629487708f03 0x23da020c04101d9 0x178c20647ab82ca) (w 0x1d822f1c16d05fa 0x12fc27942a5854a 0x257a14ec29d0ec3 0x7c42f147c782da)))) (q (q (q (w 0x4400a85808bc7 0x2400985b28fd3 0x4c2c547f5801e 0x12723ffc00f0012) (w 0x1d7224ec22306d2 0x1d7638c868b0de2 0x129425380b50b19 0x20061a282f68b1b)) (q (w 0x2a2402c1651215 0xcc41df40a9835e 0x73c24243318212 0x205607e812e9023) (w 0xdd240dc49b0b5d 0x104a419c0e10026 0xb5441ec19d0326 0x3841ba4863853e))) (q (q (w 0x19c407e87ee90ef 0x147243ec6e90e9a 0x86228ec1630026 0x1b92441c15f02c2) (w 0x261c3a3488b911e 0x25fc24286b4911f 0x3140b287e29123 0xae43e18110914b)) (q (w 0x4c4bf88769153 0x3c004868c90ef 0xa2c33a468d8026 0x239e24282b6917b) (w 0x744470490b9302 0x1cc09845f38be6 0xab60b282ac91c3 0x243e2d787650259))))) (q (q (q (q (w 0x1892470c0c911c1 0xa343c2492593ea 0x4bc425893c8f0b 0xb3610782cc924f) (w 0x14c2229c16108a5 0x4e40fa453188c6 0x1bac085872483eb 0x24fe09c877e9253)) (q (w 0x1eb243ec87d0e7d 0x6bc3a047ad8102 0x57c2b7495f8dd6 0xa444b885dc8adf) (w 0xa340af89aa8bbb 0x58c004898292c3 0x1a841a34975801e 0x1ef41bf84a48d43))) (q (q (w 0x64c167437f8976 0x26023dec26d1142 0xb3c13782730326 0xc601885bc9307) (w 0x1b722dec1d50431 0x26ee32e89ab81fe 0x254a4a4c4231291 0x19920c3c8a1030e)) (q (w 0x104a4e4c86f0ea6 0x1de40ef49e1833a 0x27fe03b862e93f7 0x25ca229c25908a5) (w 0x10bc0fc4973815a 0x24be28b892e83f3 0x2582291c1610a45 0x5343d2496184b2)))) (q (q (q (w 0x39e0a680e68f4b 0x262a4d4c2911351 0x744242498b8512 0x282e07088e69413) (w 0x252a441c8830ead 0xa24168494b8426 0x185c1ae864c941f 0x2876064886e9437)) (q (w 0x1b6a517c2e70949 0x211c3294a31928a 0x28d6423864e9467 0x1c9251bc07310e9) (w 0x17ee32986eb0bf6 0x26a60af819d1351 0x28e63b585291381 0x242a13fc27f0dd9))) (q (q (w 0x283c3b482d3039e 0x22de07f88b69217 0x26660dd8999117d 0x4360c087df0219) (w 0x1aca21dc43b0919 0x18cc329824100ea 0x7a51dc3a70e2e 0x6044b14a3d941a)) (q (w 0x1ccc0fd862892c7 0x25440ba8980947f 0x290e0a286329483 0x18ca522c13d0cd9) (w 0x5144c34a4780ea 0x15be146856e9493 0x271a34ec2c50d39 0x18824e3c2d303e2))))))) (q (q (q (q (q (q (w 0x28de36e865d146e 0x2572525c21b09a5 0x133c3504a4d90f6 0x24b649681e88d43) (w 0x23f245bc8b71339 0x80c16a4a4f851a 0x2694146890a94a3 0x242e50782d305a2)) (q (w 0x37400a80ab02a9 0x7960f282b682ab 0x6cc24249a584da 0x295613481e914a7) (w 0x54a4d2c9811349 0x54e15d82b9046a 0x4a2048c31b0121 0xbf439a412986d2))) (q (q (w 0x54a52bc60b0732 0x2d421a41538b82 0x10d6127850c816b 0xc8a058c0b10165) (w 0x8442424047808e 0x17064c984548167 0x108c20981931275 0x1bf417b4a59938a)) (q (w 0xb9c00a823c94b7 0x944061423d85d2 0x1d1a077c0ef01e6 0x1d12128c5170a26) (w 0xeea52ec5130a2a 0x1d4c4258a5f8216 0x298e063889294c3 0x2702281c55f0a05)))) (q (q (q (w 0x19fc04087ef0f12 0x299625f85988fdf 0x140a533c2151245 0x248a281c2c50202) (w 0x1d32417c2a1105e 0xa7c528425184a2 0x2176195885c94a3 0x4b2534c20d03d9)) (q (w 0x1e2415a4a6b8f3a 0x1cfc28b873a94db 0x1c8c28b871e94df 0x1a4634883ba94e3) (w 0x1cca539c0c70ab1 0x29de39b8a758a2e 0x16924b5c51712d5 0x2974128481b9036))) (q (q (w 0x1b4c07f83a284a3 0xeea53cc6510ce2 0x27ac51b490f921e 0x28de36e86eb0cba) (w 0x1d8a53dc2771155 0x1d43b1c73b0a5e 0x8c40d980e094fb 0xf7253fc2bb0572)) (q (w 0x31c4f443dd82ee 0x2a0e13b8a169503 0x31c3cec79d13d1 0x2a1e2f082b8950b) (w 0x1f1410588ff0f75 0x2ce10a80b29513 0x22fc118820301c1 0xf2545c1bb056e))))) (q (q (q (q (w 0xa40f74a8d8332 0x13240cc85868053 0x10b40ea84ef09ea 0x7be1d78a29119a) (w 0x1e3c287870107ed 0x3243d143f78e02 0x7be0f783f6951f 0x123c1fd82cb0585)) (q (w 0xbe439a84230822 0x1d438086b30f6e 0x193c06481450c5e 0x169439042c38286) (w 0x105a1fbc74b0722 0x5942118317060e 0xdc0c685210e6a 0x219448a83f30032))) (q (q (w 0x1a6c39584d508fa 0xe6c41180750e96 0x1524390879f0192 0xd5c29a87b90b8e) (w 0xe941d083f706a6 0x1d437f872b073a 0x50c32781450c5e 0x3fc39041ef83de)) (q (w 0x1f2c3c181ef0586 0x4c429e853f0a82 0x1d40a1864f0192 0x7be38981450c5e) (w 0xb4414d87510b0d 0x7be0f782c394ce 0x7bc337813d0585 0xb0e21787b283df)))) (q (q (q (w 0xb0a183c29b06ed 0x57c21782a109da 0xa8c168437784b2 0x13b61748a2e87ef) (w 0x1b425d846f05ee 0x179421189b480db 0x1142380c47308ca 0x55c19a834b00ae)) (q (w 0x6140438089006a 0x12c070822d0466 0xc1410b820b0422 0x5f424485e5085e) (w 0x12944138701091a 0x13b41d983af0952 0xbf42388648806b 0x694228832506a6))) (q (q (w 0x15743b2878303be 0x2041cb85a30b3e 0x1b144e687d08097 0x25c04089c30096) (w 0xe7423e820b03f2 0x12340f883b3075e 0x209c2f280f508ca 0x108c23989b48097)) (q (w 0x128c413804b02fa 0xd601a836109da 0x1cc2025c76508e1 0xd4249408785fa) (w 0x92410a897e806b 0xd4273848f097e 0x139c17188270fca 0x1ebc1cc4185806a)))))) (q (q (q (q (q (w 0x19ec0fcc0cd02da 0xbf404b894300ee 0x85c105801702a2 0x18e4009800f01c2) (w 0x85434480091396 0x123c244847303e2 0xecc1d7839d104e 0x25c17685a0812f)) (q (w 0x12fc1d7806d030a 0x123a036c03509ce 0xba417284550166 0x12fc273806d01ea) (w 0x119c0704035806a 0x13b406f84ab097e 0x1b617482e705da 0x25e514842d10d5))) (q (q (w 0x84416587610a01 0x25c17b8465091a 0x1b616183e900da 0x20ca04bc2110205) (w 0x25fa059c493097e 0x25c05985e514ca 0x96431185a0812f 0x13b425f81630422)) (q (w 0xb0c04b82ed0586 0x1d6201ac03500da 0x1f2c432406d88ce 0x196c36386d50d9a) (w 0x25e09682290a7a 0x25c32186a90d89 0x22fc07b801f0102 0x129c2c6821b0576)))) (q (q (q (w 0x282443b84670bca 0xb2c09e89c3091a 0x216418380511162 0x9dc421880307d2) (w 0xbbc1d484bd09e6 0xe6a01ac1ef006a 0xbf41cd40518f42 0x11e1848046812f)) (q (w 0x9601680250645 0x1d420c2c13d0ea1 0x2884161887707c6 0xd41f081ef006a) (w 0x7be0158188806b 0x5c17e807703f1 0x5432087e90cf6 0x61a0fcc00b0022))) (q (q (w 0x252445888a1049e 0x20843e242338522 0x62401581eb1206 0x1f12015c93b10be) (w 0x7a448188fd0536 0x13ca015c93b0056 0xa6c47e418987ca 0x14409842498542)) (q (w 0x1a3434482fd06d2 0x177445589c31396 0x2982161c49106ee 0xda4171c0c90796) (w 0x1a8c3fa863911f6 0xe7411942e78d1a 0xbb61cd83951386 0x42c17688f50b45))))) (q (q (q (q (w 0xddc12c8369146e 0x1142176c1d90922 0x1c740d2832508ce 0x1fbc07e88530f9e) (w 0x1c9432286dd058a 0xbb612c82ed0cca 0x1b8433487dd05c5 0x90417e86490e36)) (q (w 0x20412c849105da 0x12441bb825905ce 0xb8c0c3801a85c7 0xddc0ec80810586) (w 0x1f1400f42c38922 0x5140a1813d0586 0x12443e282328587 0xf9440e8291006a))) (q (q (w 0x15b440686c70467 0x191450e82c50a7a 0x19fc12c86650e4a 0xb8e09e8143006a) (w 0xb9e09687531379 0xbe42cc88c50821 0x1e7c305839b073a 0xb9c29e853f100e)) (q (w 0x50c21182331386 0xbb601a8369027a 0x90417e85a50cd1 0x1f2c3cf839b06d2) (w 0xbb4173853d0a7e 0x4f401a825906d2 0xb8e17186dc85db 0x86c2d7852b093d)))) (q (q (q (w 0x18d4329826f0b4a 0x270c4df80c90522 0xb8c1b482ed018a 0x96401a8143027a) (w 0xb8c119801a85c7 0xbc4b980dc8467 0x25844c0826f1286 0x27ea171c29112e2)) (q (w 0x7c04082b7034a 0x9541b980b701ee 0xb8c04484f3060e 0x4c16781f10286) (w 0x22ac01a849106ee 0xfea044c3e50466 0x27143ef84f501ea 0x1f0c0ad40b78846))) (q (q (w 0xe740fc86ee81eb 0x13c407a802682b7 0xb0a07ac0350922 0x56c07a84e704ae) (w 0x51409e83a9017e 0xb3c0f8801f04b2 0xddc0c180b70112 0x12440a1823305c6)) (q (w 0xb5c34140b7806a 0x4f404480b709e6 0xd424883771156 0x8cc09e8a870466) (w 0x1b144e6870c8113 0x3841278188816f 0x12441bb88ab0112 0xda44f54089806a)))))))) (q (q (q (q (q (q (q (w 0x282424640bf8fa6 0xa8414d82cb09ca 0x124411982e30112 0xaa044c143006a) (w 0x8cc17180890416 0xae0a180350922 0x2263ff85150d45 0x206a07ac2a10536)) (q (w 0x1c7c336871106d2 0xa6c272415b8a2a 0x58427241f9859e 0x1b3c05f87108467) (w 0x2fe28a871f0cda 0x9260d98249059d 0x24e40fc829b14a5 0x6cc3444255859e))) (q (q (w 0xb3c49c81f90536 0x18b453e871e83f3 0x223c12bc5150cda 0x9541f188591332) (w 0x9560158145027a 0x4f41f28a210579 0x1d0a161c20303fa 0x170205fc515017e)) (q (w 0x261c3e642d78376 0xf8c15e80bf098a 0x9540fe82030586 0x7640158145027a) (w 0x95634783e8817f 0x4c2161c9ff03c1 0xbb6039807980f2 0xbbe0be81d510bd)))) (q (q (q (w 0x161a182c2130b0d 0x161a19ac29f0532 0xc1416a40418082 0xd2e48a83bc860b) (w 0xe2412680eb0181 0xae402b81230242 0x15e087800d0576 0x2192060c1fb0e9d)) (q (w 0x3ae03a80ff0aa6 0x9bc0bf823502a1 0xa54137410f84e6 0x246c12f82d68247) (w 0x936028812a82a3 0x1e7c13388050735 0x3f4114425f8a4a 0xefa16bc223052b))) (q (q (w 0xd2c1dd437386d2 0x29ac29e81710f96 0x18321a5c9c3076a 0x17a41f687330856) (w 0x1cec1fd82f10656 0x1bf40ae845708ee 0xdde388874306d2 0xbe424b85df0735)) (q (w 0x6542a1841707d6 0x674246438989ea 0xd2c36744738912 0x1a5c245828b0c9a) (w 0xd2e13b87110e52 0x249c245c0750c59 0x7540eb873b012a 0x1ccc1a587ff08d6))))) (q (q (q (q (w 0x13cc18584290642 0x141c3c7884309de 0x1c7c1e083e107c6 0xddc3ff40958dfa) (w 0x25a1a5c46908ea 0xe2429f87330f3e 0x16fc36780d7037a 0x24431640978866)) (q (w 0x4bc456841100de 0x16bc39987650852 0xcac2f483bf07da 0x7540eb873b07f6) (w 0x209c04b87ff08d6 0x1d0c1b4834b14b6 0x12b426484c70976 0x1c7c22b80950a1a))) (q (q (w 0x3ca048c7110dfa 0x18b40a08043052e 0x22b4062864d0d9e 0x25609683b50fa6) (w 0x1934316878f144d 0x1bf41da88ad012a 0xfac226873a812b 0xefc24b83250656)) (q (w 0x193204bc7cb100e 0x14f41da80950766 0x12ec3a18369012e 0x242b54095895a) (w 0x234439b4097801e 0x1392079c73f0e92 0x1a043e941419222 0xda41cd41d781fe)))) (q (q (q (w 0xd2e0d28812852f 0xb9e4e482e70db9 0x1852100c20111fd 0xdde1fa88d707a6) (w 0x140a1c4c3a70de9 0xfd40a844118796 0x127e44681ec8927 0x132a1dbc3b709e9)) (q (w 0x1a9c41343a98752 0xeea251c4f307c2 0xae428780f70782 0x253c1df44c7899a) (w 0x131e15c80f7098e 0x244c1e08a6f0c09 0x174c4b687410a1e 0x6940e884c70b56))) (q (q (w 0x8dc15c80f7056e 0xe4c1a944c787d6 0x2043b287870256 0x25b435e85d70baa) (w 0x3dc15b81a50366 0x1c5c3a0832b0572 0xf8c485439387d6 0x132e266850f1226)) (q (w 0xe4e11b84c70726 0x131e11b84cb0e49 0xe4c058c0b106e9 0xe4e11b82b9098e) (w 0x9bc26682911201 0x1dfa055c2b90156 0xd7431984c7828a 0x1efa055c0ab0e8e)))))) (q (q (q (q (q (w 0x1f2c0db82510522 0x1d2c1958369077e 0xae407b87170e82 0x13344cf850e8997) (w 0xe4c05584cb0f86 0xf8c25940ab8572 0x1334265c50f1202 0x2ae1c980ab0e4a)) (q (w 0x32c3138a711181 0x3dc26581d5140a 0xaec0e780ca8997 0x132e1c984cb0a46) (w 0x13361ed813d0f25 0x145c537832b01e5 0x14f429485cf0ed6 0x3dc0978269087a))) (q (q (w 0x75413d82cf0196 0x3ce1fd850f08ae 0x3ca273c4b31215 0x145c1d540f38102) (w 0x11c23a80f30d76 0x32c21e83e5086e 0x754167826907f6 0x143c13d85e1028a)) (q (w 0x1f6426684e707c6 0x1d0c0408384808f 0x11c35b87110cda 0x143425684cd0436) (w 0xb3c52a84e707c6 0x139c1f1850f03aa 0x11e26580ab0726 0x4437c88690b65)))) (q (q (q (w 0x13dc02340ab8016 0x16d2079c15d02c2 0xf1c1e183bf0662 0x184417f82fb0f96) (w 0x9a619585f9036e 0x139213dc28d131d 0x6ec174886d1516 0x54628683df02a2)) (q (w 0x254413d89a5059d 0xb641b4826884f7 0x11ec2e481470aee 0x4c00780090b0e) (w 0x1a2427b8877090a 0x1a343ff851512fe 0x100c1fe84fc828f 0x52c0a7844685b3))) (q (q (w 0xb6416d8268829f 0x173c0a783690bf2 0x283a0a7c32b036e 0x1dec31a4269827a) (w 0xb660a281430c32 0xefc09583510735 0xe4e41888a28663 0x204427281d51225)) (q (w 0x1c5438b829b0d12 0x66400d85170a2a 0x10de40882ba8757 0x30a21ec29f10c1) (w 0x244c38b40c3871a 0x217a1c6c45708b2 0x7f445f44599402 0x275438b44758366))))) (q (q (q (q (w 0x11f415b8347034a 0xfac11884bf02c2 0x20a41fa870f071a 0x84c422438d8036) (w 0x189223dc2a1059e 0x1a24242c35d098e 0x1a221c6c38d08f6 0xb4c1688213126e)) (q (w 0x18940a2848513da 0x1e2a23dc01b06ba 0x86c15b84b7039e 0x1b1432182810d52) (w 0xb3a242c01b0e2a 0x277c3448781107a 0xcda263c3f5121a 0x6d42f880630552))) (q (q (w 0x50c43186890be6 0x134c10d86a90c86 0x1ab404084c707ea 0x8c405882b880c7) (w 0x1b141fa80630163 0x28ac00d847b071a 0x18e1c687150d8a 0xe3648681d51331)) (q (w 0x1a240bb89e1107d 0x18c0dd87c9071a 0x6c23d83f50162 0x1bbc545406388fa) (w 0x27e4422438d8036 0x9dc14f8020898f 0x86c28a86c5059e 0x134a010c717098e)))) (q (q (q (w 0x6c05880211322 0x13844e1853a8043 0x12b428b841d00de 0x6541a38715093e) (w 0xb3c49c8277053e 0x131c010815d08fa 0x18c386815d071a 0x7a2010c01b0162)) (q (w 0x6cc26381eb03de 0x6c05880210d12 0x8c415b402180c6 0x131c00d81bb03df) (w 0xd1e03180210bca 0xd1c2f286ef132d 0x86031801b0042 0x21121a3c0810d59))) (q (q (w 0x4fc3bf438d92f6 0x6940a0441d8f76 0xe3405b807900c6 0x18940fd81690036) (w 0x1df40a040b78d5a 0x107620e8844898f 0x5b420e89c30f39 0x1ab436280630e1a)) (q (w 0x107600d838d04ee 0x1c5428b83470fd5 0x204450243479386 0x2dc1a382a10536) (w 0xe3420e81411386 0x131c3dd40b78036 0x107405b82a30532 0x270a05bc01b071a))))))) (q (q (q (q (q (q (w 0x9941698625027e 0x227c2b481f103f6 0x9dc35686c50a22 0x2dc38b8515071a) (w 0x107614c8a14868f 0x1dfc0f8816911d1 0x131e356814305a6 0x131c38680630281)) (q (w 0x2dc38b85150d8a 0x10761c6841d0036 0xd1e20e81a5068d 0x18c0a0881100f9) (w 0xa7c1a3816d0e1a 0xe3435686c50532 0x116c16943478036 0x15740608625028a))) (q (q (w 0x1c5c28a86ad0a22 0x18c0a081a5016e 0x1ab4362816d0e1a 0x992031c01b071a) (w 0xd1c03189c30396 0x14541c682770d8a 0x270a031c0b70e2e 0x255438a40b79422)) (q (w 0x255430440c18af6 0x72e0a187b1122e 0x1c5c06083cb0e11 0x1244387847d0396) (w 0x99405b86631386 0x149403186c50036 0x2de29685ff0f1a 0x270c1d1889b04cd)))) (q (q (q (w 0x80c3448a2d0c86 0xb3c00d89510d8a 0x149429480b704ee 0x2de031878d0ed6) (w 0x7e405f83ab05a1 0x6c03185170e2a 0x2de24880b70183 0x2dc03180210e25)) (q (w 0x860108062816f 0x824312838f0d5d 0x30437781bb117e 0x6c03180b70042) (w 0x7a410488448043 0x59400d80630376 0x204a010c47b0042 0x163c48040638376))) (q (q (w 0x11141958708816f 0x1c3c3aa853d0b9e 0x1bbc45f81a500c6 0x82c16981450c4a) (w 0xb3c05b89c308ae 0x1c44377820b1512 0x18e26a801b0042 0x1c4403182590e29)) (q (w 0x116438a40638042 0x108c278829b016f 0x94c05b40c18e2a 0x93c0f2848e816f) (w 0x30405b8573004e 0x108c20980630036 0x9e01087110e2a 0x2de010820b0e21))))) (q (q (q (q (w 0x106c3e2827713ed 0x144c48280b7091e 0x1c5c0108711004e 0x144c3b7402780c6) (w 0x2062060c20b0e2e 0x26cc32141cb8416 0x6cc060843b0502 0x1b1410581cb0376)) (q (w 0x135401087110036 0x922060c02700c6 0x1c540e5c1cb0416 0x84388801b0182) (w 0x72c00d40c1804e 0x12bc38a80210e22 0x18c38b80270182 0x2dc45f40278e26))) (q (q (w 0x9c1fd81bb0dde 0x207c3c740278036 0xfec37784630a1e 0x18e1fc80210e22) (w 0x1c542898a2d0841 0x1c4401386ad02fa 0x18c38b83f90042 0x17b43b289248183)) (q (w 0x85c38a89050932 0xb3c50380f70436 0x50415d82b710da 0x1c4c01087110896) (w 0xfe41f580270d5a 0x30400d806307f6 0x112c2a6868880c7 0x1c4403184e5036a)))) (q (q (q (w 0x6c1fd83f90042 0xb44035883480c7 0x1c32035c13d030a 0x3dc49240c1882a) (w 0x77c03b8a1e830b 0x101c0d281cb83e2 0x18c01087111026 0x1c520f2c0270d5a)) (q (w 0xb3c13b829b13fa 0x7e620d884f0d12 0x14b42fa81cb091e 0x6940da85110aba) (w 0x79401087110036 0x9c35685110aba 0x7e624381f88493 0xbe40f088e90181))) (q (q (w 0x236c0b440c186a6 0x7e424781f10182 0x23c422a844f064a 0x15743c381e50492) (w 0x14b4288876b0bea 0x18c01087110d8a 0x2492060c0270d5a 0x89438a8809013e)) (q (w 0x5ac3868461138a 0x90c0f088e902ce 0x72c312868900ee 0x7c41088217042a) (w 0x1c4436286ed0e16 0x157403187130042 0x1e343f985110eca 0x13920f2c0270d5a)))))) (q (q (q (q (q (w 0x12340fc816103a2 0x1c4438b81e5091e 0x14b42fa870f0042 0xa9a0f2c01b0182) (w 0x1eec0a081a1126a 0x114c12c848f059e 0x6940c282ba83f3 0x7940fc82170396)) (q (w 0x157401087110036 0x1ab406085110eca 0x299c15840c1804e 0x144c38a802b0ea2) (w 0x1ff42318656830b 0xbb20e5c58f1222 0x5a44e184850696 0xb3c4bd81f10c4a))) (q (q (w 0x9c3568a2d0396 0x1c5c12c845300c6 0x84388801b030a 0x18447640638182) (w 0x8540e082cf001a 0x240434484e508c6 0x1c5c12c845300c6 0x6c01380c1030a)) (q (w 0x1a22013c0210e22 0x18e01087110fee 0x1d4445581430fe1 0x306010871104b2) (w 0x1434254823b0701 0x18c11884c302d3 0x18e00d80270182 0x442060c32b0725)))) (q (q (q (w 0x94c030823b027a 0x50c15389110ffa 0x6c01382d3059e 0x40c3444061909e) (w 0x40e37784bf097a 0x40c1c383eb00b1 0x18c38b8185004e 0x5b4388842f0836)) (q (w 0x8403087d10d8a 0x86c53d826080b3 0x20a434486c5094e 0x1c4421780270036) (w 0x13a445541038042 0x144434485690206 0x5b402c85e51052 0x1c5c0c280270d8a))) (q (q (w 0x108c217801b00c6 0x8403087d10e22 0x1a242f2882880b3 0x16400f8201132e) (w 0x1bbc030842f0846 0x6c01380210e22 0x1c341fa80b080b3 0xadc25b81a513a2)) (q (w 0x76410886890462 0x1c5c0c280270d8a 0x6c010871100c6 0x18602c819d03e2) (w 0x184081c20b003d 0x166010871100b2 0x85410885cd0d11 0x6c01380210e22))))) (q (q (q (q (w 0xfd40194061816e 0xadc0d289d10e1a 0x85410886890462 0x1c5c0c280270d8a) (w 0x6c010871100c6 0x2dc35681f100b2 0x123c388401b80c2 0x6e00d80590042)) (q (w 0x1b1c36683690bf9 0x136444e40218da2 0x15a406b88eb136e 0x16a43f9879f0b5e) (w 0xd640bc402786d2 0xb440cc881080b3 0x12e41ca406185a6 0x2de0a2848a80c7))) (q (q (w 0x20431689ed0d6d 0x25b205bc0b700ea 0x152428d83f10362 0xc4c2dc850482f3) (w 0xcac19689150a3e 0x14bc1de418586d6 0xd020d8c3c10e3e 0x176c4b684410356)) (q (w 0xfd425c857f0e76 0xd8c1de8743067e 0x1c7c29783eb116e 0x173c3cf83970b4e) (w 0x14f429f87330f96 0xbfc18682fd069a 0x19b4359813105f2 0x2dc39486970df6)))) (q (q (q (w 0x1d141d380c914ba 0x94c0cc87fe83cb 0x133428682d105a6 0x1f2c0d841f987b6) (w 0x4c41f4834d0a7a 0x3241d381e50d66 0x9440fc8745016e 0x136c204873283cb)) (q (w 0x15241cc837707e6 0xda43dc80d50e86 0xcec537891506c6 0x6c449e83bb069a) (w 0x14fc3e5879f1046 0x14bc185812f0a7a 0x1bec1e0878f0e3e 0x2dc37e87290d2e))) (q (q (w 0x80612881f90e8a 0x1e4c3ff829f05a1 0x79432682010eea 0x25428541e584a2) (w 0x19b438f852f0122 0x1ffc06982d28403 0x2a3c1ce882f1442 0x1f2c1de8325069a)) (q (w 0x56c3b1853d0e86 0xf2c297864d076a 0x1d1c4aa866d0e3e 0x34e05b81e50402) (w 0x1cec04783f50751 0xef41f884f90882 0x12e43dc81090a92 0x1e7c399839706c6))))))))) (q (q (q (q (q (q (q (q (w 0xd343a187cb0b9e 0x14fc17f830d05fa 0x4c435986130a7a 0x2dc39486970df6) (w 0xebc1ce80c90e3e 0x23e37e88270672 0x56e49f80f505a1 0xbb415b87a50dc9)) (q (w 0x215413286b70436 0x3d40f881fd1022 0xb4c36782770536 0x20bc29284b305a2) (w 0x3243aa808f0a7e 0x1d1c05b87290df6 0x34c0fc815b0c5a 0x2554326408f83ca))) (q (q (w 0x23e38881e5011e 0x1002069c3f50d69 0x34c39d84410356 0x1340338053034a) (w 0x152428d85db07e2 0x15fc17f834d0e66 0x1edc2e787430f72 0x22dc1b1836b0d66)) (q (w 0x231c1d3853d0a82 0xd6c45683570192 0x1bec38f852f0e22 0x13633687290d2e) (w 0x1ee2069c16f0819 0x2974026415b86b6 0x18b409e80b70e8a 0x23c0a1864d028a)))) (q (q (q (w 0x2ec1bd811c809b 0x6ae1de871e82df 0x3ec0d583cb0e3d 0x14220f2c13d0cda) (w 0x244388871f012a 0x1f2c0f287470362 0x2dc07d812f0a7a 0x134047813d0cda)) (q (w 0xc4418686b28123 0xe5c046816e812b 0x15fc05d83a101ca 0x1c44064809506ae) (w 0x18b439486fb0a32 0x193409e866d028a 0x14e402684d50286 0x14fc3cf85370a7a))) (q (q (w 0x3ee04780b7025e 0x6c606483a101c9 0x4f433683cd0355 0x2dc097853d0f96) (w 0xe442d2871e8357 0x46a0f2c0c901ca 0x794046811d09f6 0x1c4417f851b0172)) (q (w 0x1a5c37d87b90f9e 0x19b40a2862d0e52 0x2440a1864d027a 0x14dc29e87cb0a72) (w 0x6ac05b812f0a7e 0x1c42048c08f01f6 0xd5c0484095812a 0x51431680b7012a))))) (q (q (q (q (w 0x14bc04781430c9a 0x14ba048c08f027a 0x95a04ac08f027a 0x16e40c683f3087e) (w 0x14d42bf85470b8e 0x1bec54783a105d6 0x135424887110e52 0xfb40c640fb8e66)) (q (w 0xda429a83330b8e 0x324547824d0742 0xd3407d87430e22 0x4f439486fb06b6) (w 0x50c32681450c5a 0x24419d804d09aa 0x254097853f1046 0x3ee399808f016e))) (q (q (w 0x5bc1bc808d01c9 0xfd43d540e58176 0x6401b85210e86 0x1a5c25c83690ec6) (w 0x1c44064866d0e52 0xe8417585470e3e 0x1c440648a8f049a 0x4bc29f87290df6)) (q (w 0x18b407d835b069a 0x50c326813d028a 0x24419d804d09aa 0x6604780b7012a) (w 0x47404681b10e21 0xd6c2bc80bb079a 0x51431687290df6 0x50c326813d0cda)))) (q (q (q (w 0x14f429c80910676 0x254097853f0a6e 0x14642c4808f016e 0x23602684d50afa) (w 0x64048832d0e3d 0x1bf40a94019811a 0x7f40f3408d82fe 0x162c02d827b0366)) (q (w 0x23e0bf808d1082 0x1ffc3e08289021d 0x5d437e808f1302 0x16b41b9408d811a) (w 0x49c23a8a4e811f 0x8ac11a88f90123 0x23413a86fd011a 0xa2414687fe811b))) (q (q (w 0x2540d982b6812b 0x23613d808d04d6 0xaf204ac8870da1 0x107c36840b7945a) (w 0x185c14086308177 0x138c24a839681f7 0xe8c29f85f70f3e 0x43e1d380c70452)) (q (w 0x88c4ee87890d39 0x440dc88be8237 0x57c0ba80908023 0x5c00a847512ba) (w 0xa2413d40118022 0x7f40d989f0802f 0x2594008409192a2 0x1a1c101828d0fce)))))) (q (q (q (q (q (w 0x26da008c0170122 0xe9c06683990f36 0x1a7407e8a18802f 0x54e01a87488123) (w 0x63628a85130e86 0x1d9a0d5c1450c5d 0x6c60dd81eb0326 0x6e6286886d09c9)) (q (w 0x20c41f83f91235 0x20e0d881bb040a 0x796168824b00c1 0x79e14682890d19) (w 0x14606b8051083d 0x10e4179831d0b25 0x7e611582371362 0x80611a87d901b9))) (q (q (w 0x81c008835d0119 0x8e401488110902 0x9ac10089650456 0xfe448680468023) (w 0x10b421484f70012 0x13cc27a89a30866 0x8dc17882f3104e 0x9ac100800b0456)) (q (w 0xf7c4bb80f28053 0xb3c0ce83b6808f 0x1e3c02380e1011b 0x11e135800b0456) (w 0xcdc21583f901b1 0x268c16082f501c2 0x12cc09e81890222 0x26c406d823505c6)))) (q (q (q (w 0x8dc1008029008e 0x1862079c22b04d6 0x4463138625070a 0x19b4103c7630e3d) (w 0x12b4088835d0e8e 0x62400f808112de 0xb8c259813d028a 0x8dc10d804701e6)) (q (w 0x44135820101b6 0xbf414b40118052 0x11e1eb88c28053 0x8d4008800501b9) (w 0xa3409340118fb2 0x1daa06dc20302ea 0xa4428e40dd8f22 0x64c546895281e7))) (q (q (w 0x3142af826e8223 0x19b40408206818b 0x48c05941278e8e 0xe0c05780b50eee) (w 0x8dc439884906ea 0x9cc520826e815f 0x23f40ba892c8167 0x18d44708662816b)) (q (w 0x4f425941238c32 0x1dfc50780e08403 0x16da103c1451296 0x1dfc114c7ff0a2e) (w 0x8ae0a2894b141e 0x298211ac20f0195 0x22d42db423786d2 0x86c13682890596))))) (q (q (q (q (w 0x14f42b6887d0d3a 0x18c43388073102a 0x4f40a285130dd2 0x16dc28986a28473) (w 0x48e40a81228477 0x26fa0c6c18d0e95 0x21fa091c1310246 0x26a40fc40c5818a)) (q (w 0xa4406587bd02e6 0x5fc4c5898482e7 0x2cc008826d02ea 0x9ca059c29112a2) (w 0xa44008c9430022 0x1c5c03989ce82eb 0x1d3431986530e4a 0x1764119847682ff))) (q (q (w 0x926289882a83f3 0x72a04bc163012d 0x54055416382c2 0x5e14080168157) (w 0x6120e5c0c9116d 0x3d41284185869a 0x4ce145813281eb 0x93e14f82990011)) (q (w 0xb4c14482110475 0x1c5a12bc25105a2 0x51428986531476 0x25ac02642618286) (w 0x18c428b862c84d7 0x21ec3ab80b484eb 0xb6433140b58416 0x20b430c427b827a)))) (q (q (q (w 0x189a145c6170c4a 0xa5e384864510a2 0x1db413dc87504f5 0xa5c14580750533) (w 0xa2e0a2813d0286 0x1c5439180c901d5 0x194433886310e7e 0x24ac23382610e9a)) (q (w 0x12340a2813d0286 0x3ae14582510416 0x36c14bc7570475 0x94410582610e0a) (w 0x8ea06dc0eb0516 0x36c08689ad0512 0xa2c128820b01d6 0x9444d6829681b7))) (q (q (w 0x1fb411c40eb8516 0xbb44f281a502ca 0x194431887150192 0x9440a281430a26) (w 0x43614580db003e 0x3240c682ad13c9 0x434329871702fe 0x7c416582150a3a)) (q (w 0x7c12881450286 0x612086c28b01b6 0x1f3c411836901a6 0x3fc17e853f049a) (w 0x1c5439180c908e2 0x1cb432886710e6e 0x106c13087030d3e 0x50c086848f01d6))))))) (q (q (q (q (q (q (w 0x7c0408251027a 0x1cfa069c28b01b6 0x1d34338872310ca 0x78c3b486ea81d7) (w 0x1c940bf8741031a 0x1f2c2e780eb0a26 0x48c07b82ba81d7 0x119c075853d025e)) (q (w 0x844246845703a2 0x36c00f808101a6 0x9440a2813d0286 0x72c38b40d38516) (w 0x36e3a686530ce6 0x3ae39185130e49 0x4361e483c50afd 0x5fe31985130c61))) (q (q (w 0x111c22081c90681 0x15fc2dc85db07e2 0x472072c35701ca 0x146c03483cf0132) (w 0x15e43dc875d0b62 0x1a638c86f10d16 0x1a40b783671195 0xcbc194803b0506)) (q (w 0x1bc4345851701ca 0xe9c06480390e32 0x19fc45386dc8073 0x173c29b803901ee) (w 0xbfc29e853f0a72 0x1acc09882fb05fa 0x1c841d380c9118e 0x191433286270e3a)))) (q (q (q (w 0x51409e81430e12 0xd7a01cc0d309ee 0x21a41e4811501ca 0x173c3e585390656) (w 0x1dcc29f85370a7a 0x40c4b1403b81fe 0x1da437181ad003e 0x12e40338053034a)) (q (w 0x1cf4398891506ae 0xec34987270c56 0xd8c17d82fd05fe 0xe9c06483890d66) (w 0x1e7c2a0851709ee 0x1e5201dc0ff0a7e 0x5e4029801f0206 0x12e43dc864900ce))) (q (q (w 0xd6c17e82ff06d6 0x1f3c1df83c9078a 0x191c30b832b10d2 0x150401d86370c96) (w 0x1dcc29e85cf0f96 0x2a400f403b81fe 0x179442486db016a 0x40508303080a)) (q (w 0xd843dc836f0a96 0xefc1e483c506b6 0x1c3c19588690f9e 0xec312870b0e26) (w 0x1f2c2b680ff0ee6 0x34c01c827b0a7a 0x249a000c143028a 0x15e408485b107a2))))) (q (q (q (q (w 0x237c17d83570972 0xe9c19583630d66 0x186431a866b118e 0x197c32a86670cc6) (w 0x15043cf87830002 0x4f40a1827b0a7e 0xe406984f7028a 0x143a000c517009a)) (q (w 0x9ac231803987c6 0x600080d3028a 0x1a343fa81cb0c71 0x229400f403b8d12) (w 0x1f140f8826f04da 0x19e1448757086a 0x114c033881d0075 0x34c09e814307c6))) (q (q (w 0x145c02680010922 0xa2414685b68003 0x19e0a2826a809b 0x3fc493835b0219) (w 0x1a4258803880d3 0x1c8c033847d0a32 0x1c0c39686710c62 0x13dc0a2813d0002)) (q (w 0x324322400181a6 0x19e0a1813104f6 0x1c22034c0010eda 0x600080690532) (w 0x293201dc03b0b0d 0xa2c13a820b0fce 0x1bc04080750c3a 0x60a280d30002)))) (q (q (q (w 0x283c034c0750d0d 0x4040801f129a 0x4040801f0f62 0x266205800113da) (w 0x1baa050c00111b1 0x1d42054c6e90a26 0x104401d40b58002 0x79c3fa86a311f6)) (q (w 0x2641688289009a 0x34e00080b50f0a 0x1344bf80af0075 0x1e1404c82d10512) (w 0x1f6406980b50002 0x43c282568077 0x271c4dc403b8076 0x25fc0ec88fb0a62))) (q (q (w 0x283c343868d1416 0x28f405087850076 0x28f201dc001016a 0x1a340508687138e) (w 0x43c2803b04d2 0x3c448404d816a 0x2d401d82690143 0x26e2057c0010f0a)) (q (w 0x9a447d80af009a 0x2d400087850076 0x2d401d82691416 0x1cfa01dc0010f0a) (w 0x2024192832b08a2 0x1912026c369077e 0x28cc02687230492 0x17dc2948925146a)))))) (q (q (q (q (q (w 0x1e343b587cb100e 0x7c07b821b036e 0x240412882bb056e 0x7540fe8277051e) (w 0x18416982d10ed2 0x4507803b0efe 0x13441d8a0a809b 0xb42026c001141e)) (q (w 0x29743f540af8002 0x284c3ec8a1b0192 0x51a05ac03b0132 0xec05782890efe) (w 0x2d600080b51296 0x36a069c001141d 0x264392874b0fb2 0xa3405740e5816a))) (q (q (w 0x40e1c580a0815f 0xda41e087cb0a89 0x19ac3878793036e 0x29bc39e871d0dc6) (w 0x39450781031372 0x2bc026803b0002 0xf4c35082d28207 0xcac45d410d8f26)) (q (w 0x1a240db867f06d2 0x8a42c388fb0d1a 0xec00080e5021a 0x40c507843f009a) (w 0x19b2057c001015e 0x21da072c6710a2e 0x40e000894b0efe 0x1daa086c67f1355)))) (q (q (q (w 0x434097852904d6 0x247c026803b0132 0x24a4460410d8076 0x9d451c8620822b) (w 0x13401d8099021a 0x1dfc06988768133 0x2bc04c80011296 0x94408a86328133)) (q (w 0x66443b81a6815f 0xb4c168850d0692 0x405783db099a 0x9a405a804d0076) (w 0x23c2c340af8132 0x42c081876b0656 0x28447d868d1372 0x8ac4a5893f03ea))) (q (q (w 0x404c8269015e 0x1ba2000c04d0076 0x290a01dc6e50a2e 0x5d4139895306fe) (w 0x102420683eb02ca 0x126c2e1835d0906 0xb440b082fd0a2a 0x2922026c0010522)) (q (w 0x8d441b408f8a2a 0x24e2026c001009a 0x22f427a8687033a 0xd7430b86b3073a) (w 0x51400087d90522 0x64c0aa82188133 0x441678983005e 0x442057c0010522))))) (q (q (q (q (w 0x2d60af80010522 0x425982fd0131 0x26404784b28133 0x2026c001009a) (w 0x1454524808f8966 0x10ac2f3856e81a7 0x25a4081c0010522 0x3cc00040af815e)) (q (w 0x3cc3ec80ae81e7 0x128c1fd40af828a 0xc43ef822d0832 0x220c4b38479134e) (w 0x132433a8133028a 0x414880af02be 0x2be08180b48063 0x2d616a8a0f01e6))) (q (q (w 0x406980310965 0x1de40f04031809a 0x4415d816501ee 0x48a026c0010522) (w 0x7842ad85290fb2 0x244c026895302ca 0x7c2de81f1039e 0x46411a8951059e)) (q (w 0xa44018815d02c2 0xa441688a490002 0x2252018c5150002 0xc4422404d8bc2) (w 0x32c0004031828a 0xc6018808e81a7 0x414889510815 0x43605780d28207)))) (q (q (q (w 0x10d2088c145148d 0x19d409989a707ce 0x4340408069003e 0x40c0008291028a) (w 0xa4405a410d8222 0x43425940b58002 0x19d2086c5150002 0xbc50589731342)) (q (w 0xb3c08181931306 0x43400884b30222 0x414885150062 0x14bc097402f8032) (w 0xc60a2862d00ea 0x40e33985150cd9 0xa4426484791105 0x264331410d8002))) (q (q (w 0x1d4079817b0cd2 0x4f4339810d0c32 0x23c0a28515005e 0x279406486628133) (w 0x2544167801f03e2 0x1f6409e86350132 0x59401780010522 0xbc0478a45011e)) (q (w 0xb3c2de89128133 0x5744a8823512a6 0x40ba829102c2 0x8041038920821b) (w 0x404c8943005e 0x26628a8986805f 0x3f4062c2c50189 0xa441ae86190c66)))))))) (q (q (q (q (q (q (w 0xbc0478145027a 0x23c0a288d30002 0x1d1c47780c48223 0xa44088866d0dca) (w 0x23c09e802f0002 0xbc4678624818b 0x187404087d90c2e 0xa4406280110302)) (q (w 0x44604781450002 0x156c294835d0061 0x4440b2813d03c2 0x440c0801f0102) (w 0x23c0008291018a 0x5ca018c0d303e2 0xc406280010166 0x3cc4a881868063))) (q (q (w 0xa4401e80af0266 0x13415d403d8002 0x1324079881112a2 0xf400888810326) (w 0xc4100829101a6 0x16f401c403d8002 0x12cc0c98181028a 0xc400082910022)) (q (w 0xbc3d64011807a 0xbe0b2801f03e2 0x250c08682070431 0x440578001005e) (w 0x13240c4402f8062 0xbc4a880b501e6 0x41488011015e 0x4600080cb0062)))) (q (q (q (w 0x2017c14511c5 0x6008808f0056 0x6c2008c3691111 0x10d4070403180be) (w 0xc6018891a8073 0x45c08980550249 0x13609a87b0807b 0x1564e089bb025d)) (q (w 0x36003800d0109 0x196a02fc0610575 0x91404e408f81fe 0x1563b68054813b) (w 0x2be0ae87bb131d 0x12da059c061056d 0x6c205ac50d0942 0x316098801f00de))) (q (q (w 0x25f201ec03d023d 0x282422a40cb848e 0xd0c06f40d3889a 0x292070c3e9089a) (w 0x400d4045808a 0x1b2c49786d2814b 0x212c1da40f38d9e 0x219c022878e821b)) (q (w 0xf4c1ed815f053e 0xf8c3ed404587ae 0x142c27482d08223 0x1cf2088c1d50222) (w 0x44e192832b08a2 0x7c40b6820f0585 0x4540fe801e822b 0x44c1de85af0aba))))) (q (q (q (q (w 0x40608081cf03aa 0x404089c0010da1 0xf6c33787210782 0x75448987350fb6) (w 0x45600082328203 0x244c0e781010dce 0x83c2ca410183aa 0x244c080817d0e86)) (q (w 0x1fe444e410183aa 0x199432d80cd0446 0x227442d41178c6a 0xda42a285a90fe6) (w 0x13bc2568117106e 0xf6c1e082770546 0x96400081110fb6 0xb5c3634117841e))) (q (q (w 0x44408b84f48233 0x8cc32e41118202 0x244c0e78232822f 0x1cc348411d83aa) (w 0x7f4310801f01fe 0xda408e83c1041e 0xf6c0ea8913022e 0x45e00081cf0fb6)) (q (w 0x408b82330db9 0x244c0e781010222 0x1e4a080c0a503aa 0x1ff421b41118286) (w 0x3dc07f810b0cba 0x34c05541178332 0x93c07180ee8157 0x2ca069c0010026)))) (q (q (q (w 0x37447986210436 0x7c313861f0102 0x9dc06987b10efe 0x2ce000801b05a2) (w 0x105c3ce816d0c51 0x1f5c00f818304ee 0x187c34380d70f62 0xc84021803f0636)) (q (w 0xf4c1ed88c10166 0x400d8a2d07c2 0xfe3c783e3008a 0x10e3bf875104e9) (w 0x2407180c31261 0x402180130d0e 0x1a3449389b88087 0x9aa034c0a100d2))) (q (q (w 0x10c04580690ea2 0xf6c1e0803f12aa 0xf8c0228a2d07c2 0x19fc4dd403f8f1e) (w 0xfc07b805f0087 0xfe51683e307b6 0x14f414f87cb0155 0x30c07f81bd01e2)) (q (w 0x1bcc33086c301c6 0xba4005801505ca 0xf8c1ed83c1007e 0x400d8a2d07c2) (w 0xb4c08088348017 0x243a00ac00102c2 0x2c00089c30782 0xef417d8914807f)))))) (q (q (q (q (q (w 0x14f444387cb05fe 0x1b4432781bd074e 0xfc1b4872b0d36 0x2c000801b0782) (w 0x1d240088a78808b 0x400d83c1008a 0x2c16881170536 0x461ed83e305a6)) (q (w 0x442548361007d 0x92c16983db022e 0x461f182d104a6 0x5a41b0829305cd) (w 0xfe000801b0952 0x43c538820b02c5 0x46436e82b901ee 0x1c8c322803f0e42))) (q (q (w 0x94c00886650d8e 0xb4413b829b0496 0x44e1801b05a6 0x461ed83e30016) (w 0x1a3401fc82f1069 0xfc43b40458002 0x2c00a80110002 0xfa02fc3e307c2)) (q (w 0xf8400580110002 0x8dc47d403f87c6 0x17c01f8a0b0b0e 0x270c00a8011008a) (w 0xf8c1e080010036 0x152005c00b07c2 0x11c406240118102 0xfe34c80a4802b)))) (q (q (q (w 0x35c29488ad0c3d 0xb3a022c87f0ed6 0x1e2a02ac2031212 0x143c000811103aa) (w 0x78c537405f8016 0x21fc00f8a710076 0x9ac008405580aa 0xc2401281ed003e)) (q (w 0x11a40ac82f70646 0x123c29e85cf00aa 0x67c0ca81a105ce 0xb3c4e1814507ca) (w 0x8f402189b305a6 0x143c22b80010982 0x1ac425d805f10ee 0x5b453b40258016))) (q (q (w 0x1540ac80f30022 0x270c2e7852713ca 0x19c0a1853d0a82 0x66400f82d10102) (w 0x7c410182150326 0x115c02f8877004a 0x8f402180a50a1e 0x425d800b0d62)) (q (w 0x26da008c00b0a1a 0x9629f852510ae 0x94363899d0da5 0x15629f879f0002) (w 0xbe42138165082d 0xa0404a8a5713b6 0x1c843688749074e 0x14fc292879f00aa))))) (q (w 0x4aa034c00110de 0x9c00b83bf06a2 0x19c432d836900aa 0x403486650cde) (w 0xd3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,183),(1,15089733908562725388294),(4,98967590600839),(5,2072797),(6,9866182799),(7,98967590600843),(8,139104529891484),(9,98967590600851),(10,86446866914426674370256918),(11,36574249186331140179812377),(12,16107184240),(13,1491030),(15,1425454),(16,104581012674739473236803610),(17,130868802688602808906743815),(18,10589223795069578305558),(19,104878779481598909382877239),(20,12618090917005437362198),(21,16712081569),(23,16174743697),(24,1058470169796796585),(25,8560329705972183711912),(26,16712081522),(28,1139531664017686696),(29,1117024661466521658),(30,8117405149934361149586),(31,8590147609),(32,40212879281571180919325734689263722610),(33,12483526683),(34,819734305609277466),(35,16980222125),(37,238050106269721),(38,96218878550169),(40,391858252256043022),(41,128451098641342737766514699),(42,710652542444396260536554299414),(43,990911227583766667),(44,1837530777085706306),(46,96768768655499),(47,16980574381),(48,12080996512),(49,465522895143708307142464802077541291606022),(50,73450951463264431780536494),(51,157240968011790),(52,337600322020939969917575631478624528572438),(53,614091105383666624580023419024),(54,132506923385005),(60,216198623455789070),(62,1441945),(65,8929282580403937681553),(67,1053968763756142663),(68,9298239976027773534337),(70,16711614633),(71,819740900195745819),(72,4611951758295139794958),(75,810744151738220686),(76,138548129833073),(78,282270278373169389826809610246),(80,129204697268392),(81,127242468005662085500534803),(82,86),(84,1135043458022514746),(87,102816082632857),(88,133605830910133),(90,626471110756042672391633354924),(91,842267699593838745),(93,10552627581334896435214),(95,9187320821904978485377),(96,576520133112717354),(101,1000293334364073784938147889181),(103,1094503917570801798),(108,76171182131347189529133243),(109,623996738956716531876169998350),(111,129758144512204),(112,1062978719844073632),(114,1117024659453255708),(115,2028404386284037923462673126735878),(116,247615514018863101733507317766),(117,138555109154906),(122,1135039059909247105),(125,9150269686871960772624),(128,1139547609419358381),(129,1135039057962737692),(131,16711590048),(134,1562799104315334681),(136,139102986281113),(137,16241279030),(138,133053457735850),(141,4612203964823819755545),(147,9298240005713513283631),(148,111829881547431942942285874),(160,1089973926577488042),(167,4722929496052166516823),(168,9335110968168295088303),(169,133057081180274),(171,124804368777350),(173,14315123807345938284561),(191,1135043455203942416),(196,136905573728417),(198,138554706501746),(203,128104850071694),(209,4722884453457749278807),(213,133051712421904),(216,1058448728514699406),(219,3408000),(220,9335142493365686681770),(222,157236001693722),(223,492747810991224017340240771176099479879714),(224,1053937981860438154),(225,8744810635517526139046),(230,70374851567663),(235,3357699279667662872605),(237,157236270161967),(242,12013887648),(247,133603213615274),(252,73148867591322213893497014),(275,1135039612953878729),(285,9298276004824792498305),(287,1089971177462849682),(288,1135033558256771143),(296,138555110064257),(298,972887483695235229),(300,16980582641),(302,247613398103517356855681761295),(303,1042415336882693115867868577814),(304,1135033560740143225),(309,136355549151361),(312,129205167079597),(319,22951780374),(322,9298280542513307295960),(323,247605237042488134778759692312),(330,3209999211993493815325),(334,1121529912375025817),(338,1121528812863299737),(340,1094503917571121322),(341,13208332681419566800943),(343,102815948292142),(351,767614104159522502347782799374),(358,101166680899729),(368,29922832695026112912244742),(371,157242646298646),(374,216198623455789073),(375,136905372786861),(386,73146801299246691850002546),(387,136903694917813),(395,9298280542513911234761),(396,127008761258150),(408,856757880895007686586844528662),(410,1089972826193207410),(414,12765709912188457246749),(418,129207784546474),(423,1540279456910983183),(440,12470512453668838203410),(441,12765664862997775466522),(442,133605830836370),(446,4125806661722910743014263376384913609589063714),(449,133605831123122),(450,35063091929836597465554958),(465,157233853972505),(470,15052993570294320398402),(474,1288079527045734425),(475,16712007864),(494,1121523314097250473),(495,139103993299117),(503,194620672491619),(504,194621209362531),(505,194621209395299),(507,16711418009),(508,16242229475),(509,16242262243),(511,13282196226605859799080),(515,139104396075184),(520,8965694149300729634845),(527,157236001693710),(536,8892285518812213018793),(538,139102986346675),(541,623996742093032377854448730280),(542,11342684313),(548,576509136654090262),(553,139104463233197),(558,1085496717980688557),(560,2170465435547780508135207559380998),(568,157236001628185),(569,16175169705),(570,106665178685613),(575,134702725243034),(585,1094503917570973871),(590,111829881506892948957519927),(591,98967791911054),(593,9335174031760439132344),(602,1121523865060974759),(603,1053945129088696492),(604,2028466291749516060052333485178886),(610,139104932823221),(614,16979959965),(619,56522004955947568431063127),(638,576524531696156754),(639,1288079527045980215),(648,3539072),(653,14351864145614343323654),(658,3449143),(660,3514655),(662,3383424),(665,14794739135668052885538),(675,1801510777770672240),(676,3187043),(679,102816082608267),(680,3514711),(684,211692274780913678),(686,3547439),(689,31131906138138427236147242),(692,3547447),(694,3416379),(696,1396212645199396886),(698,14020088512500852293692),(703,14942313105852063088706),(704,1035908187906162790),(705,16712106168),(706,102816619602074),(707,1089970077414260850),(714,133050571571313),(715,12507189738243388162054),(717,12214550551),(718,8633913992245169733770),(722,1558314196654506013),(726,3514715),(731,1116991675178483832),(736,1058470169796755612),(741,2434166482744992868098160277864488),(743,3416427),(744,131953609588753),(745,3481963),(753,108207752650071433206439983),(754,15705358563),(757,100065222729782),(759,11745337489),(764,4722776358269995270214),(765,10552672619532743835735),(768,576509136654090295),(769,1558304301049856059),(771,9298276039463033012434),(772,76473708765688922161709228),(773,12618090910408166268950),(775,576517383058546710),(776,576519582350270546),(777,4243161012903637884942),(781,139104395952333),(796,810742502202212376),(797,15089733922307694616582),(812,14942272563556993163270),(827,222108463186019),(833,842270997323333770),(834,123623216985055448723996682),(838,98967590600794),(839,121509458231453),(842,235851082842137),(844,70374582861849),(849,1135006073687965820),(852,252231819058159630),(853,819754099772031030),(855,129205167055002),(856,139104530170037),(858,129207784259722),(891,134702188298408),(936,16174653600),(938,19193315345),(941,4722911482202137485337),(943,3481959),(946,3547423),(949,3506304),(950,2351232),(952,157236270161934),(953,4496506894),(954,12148015257),(959,11611144337),(960,127008761127081),(961,3481935),(963,3514703),(966,3440768),(971,3481903),(972,1914056233065955342),(975,3449175),(977,396364600662245398),(978,247607957310063223079140941863),(979,10588949044705714552854),(980,1400667868462891030),(986,1396163716999209010),(987,3800425643781877055505),(988,14315123807345938333762),(989,102816753746073),(991,102816686686381),(994,16174743727),(995,13208337187767973240879),(996,1094504467595583658),(997,3416411),(999,40686628061198),(1001,1288079527045947421),(1002,1135039057694302232),(1003,1507481),(1006,1089997560506671187),(1008,481935743770910742),(1009,216198623187353614),(1013,8590114830),(1016,1116994424628682904),(1019,1974441),(1021,12550750259),(1022,102816753819802),(1024,8670987644720930898090),(1027,3416435),(1029,2028456387322249135360833805762570),(1030,11585073225236054728730),(1031,10200997911),(1032,98967926169768),(1035,16980344949),(1036,8892366571509669814442),(1041,3449191),(1042,1117025214578606280),(1050,1116992775226917016),(1052,4722911466257004249113),(1055,1040428282691272873),(1059,157236001456153),(1061,2842911),(1062,563016481593032760),(1066,252231819058135054),(1068,139104933011676),(1069,131953610326070),(1070,13356005721448725102683),(1071,136905372786864),(1072,12349317273),(1075,119310703411353),(1079,157234122432534),(1080,8590319642),(1083,133602743779496),(1084,1103514961828012178),(1086,777502516148493539412450148399),(1087,8590147606),(1090,1310777),(1091,396364600662482970),(1093,8855274904080005603375),(1095,138554572406908),(1097,70374851567638),(1099,16174620832),(1100,8633913996085943459883),(1102,111829918476942290041921591),(1105,3473536),(1108,102816283852946),(1109,16174743725),(1110,19193348113),(1111,29058318350),(1113,127008760971407),(1116,1121528813870399654),(1123,544983389170769934),(1124,3039579),(1125,16616688715103144019930474951534026758),(1126,136905372827849),(1130,8590319638),(1134,76171477315286115515269330),(1138,70372435550233),(1139,842272098311569576),(1145,391843957598208014),(1147,127008760971398),(1149,837768498281513018),(1155,1094503917638443174),(1164,833262699832221838),(1166,102816485294240),(1169,136901010202784),(1177,139104396075228),(1182,1558304301117038618),(1183,11611119761),(1184,72846525446946367144100034),(1186,9150422813659485626426),(1187,9150404799260976144438),(1192,12349464749),(1194,2039961),(1195,1121524962492252266),(1196,1085467577835462710),(1197,12147990681),(1199,9298212957725321977899),(1206,1630361895557619754),(1207,133057014268018),(1210,98967590600871),(1211,139104395952301),(1212,13651113095330339184727),(1213,1507473),(1215,124806650757288),(1220,1116978477884440669),(1222,9150404784419448447030),(1224,16711540905),(1225,111612980969628),(1226,1116992773347287094),(1229,1932092074401251350),(1230,103367622207080622914215958),(1239,16175128745),(1241,11812544665),(1243,11437499272096421175318),(1244,1053941280395296874),(1249,12215058455),(1253,1035926881885814886),(1254,3800277003555106373646),(1257,9150620988537844391975),(1259,183623408468015),(1260,1504258906229653551),(1261,1396163716999208998),(1265,136904701575337),(1266,26391433494550),(1267,97309933486102),(1268,19193520150),(1271,1433745),(1273,138555110088899),(1274,157233317101585),(1281,70126220951324129169359015),(1282,1441937),(1283,1121530463808970936),(1286,16174669984),(1291,1507485),(1294,1288077326143430681),(1296,136905506881717),(1297,16175161517),(1298,132503299317935),(1300,136905372541104),(1302,1482905),(1304,1116994972370542650),(1310,16174546990),(1311,8855473062466562695215),(1317,9298276039463032750131),(1320,96218610139289),(1324,9187564043226314096814),(1327,1558296054712647739),(1329,576510784042360857),(1330,9187573055923462799541),(1331,136905372278944),(1332,1085463728604979342),(1333,252231818252861462),(1334,1292565532004139034),(1337,2029353540382831616014),(1338,1080990363064148070),(1340,86447346507247450219020379),(1343,1094477525533655194),(1344,157233854144537),(1345,1286201),(1346,252231818856939545)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2084367 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x9c30184070c95 0x18f4328864f06d2 0x10c05280690c8a 0x26cc00089c30022) (w 0xd440eb402784b2 0x1afc1b48613110e 0x1b74373865d128a 0x29412c80270c7e)) (q (w 0x26cc00880430002 0xbf44f186e0804f 0xec305839b073a 0xda429f803f0f3e) (w 0x1b74373865d076a 0x29400880430c7e 0x9c4d980011386 0xb9c012885a8077))) (q (q (w 0x26cc4e18923028a 0x88c41c403f8002 0x287407286710cb6 0x270c052803f00aa) (w 0x25ba01fc0011366 0x145c3a48923028a 0x26cc4e1874310fe 0x9417340558002)) (q (w 0xec02a803f0c7a 0x44d989c3004e 0x9aa013c0110086 0x44e188d5076e) (w 0x6640ce801f0fae 0x9c1018213042a 0x4a44648602804f 0x1604111803b86d2)))) (q (q (q (w 0x23ec34689b911ee 0x3c00980090d56 0x161c4ba897f0142 0x2940058a2d0222) (w 0x2601380110002 0xe7408084c50d19 0x5c3d180250e46 0xec332864510de)) (q (w 0x294021800b05fa 0x2400089c3004e 0x212c301400f8446 0x19243ee871b0746) (w 0x1ec03f84b8802f 0x1f3c0eb83c9074a 0x19bc19587e10f46 0x193c390872b0d36))) (q (q (w 0x4402182fd001e 0x2400089c3014a 0x88c1958720801f 0x15b43c182b513ae) (w 0x6bc095853d0a82 0xbe42ce801f0102 0x22cc47b8419000a 0x10c052800f002e)) (q (w 0xfec00480011386 0x21c1cd400f8022 0xda429f879f04be 0x1cf438e83a30446) (w 0x294021800f0c96 0xfec00480011386 0x434010400f8022 0x3c31e86c70cb6))))) (q (q (q (q (w 0x440218001014a 0x1314050400f8012 0x1e7c1cb894707be 0x196c1da83690a7e) (w 0x5e31e86d10d8e 0x9640388171139 0x13243b585170e91 0x118c23587430142)) (q (w 0x14a4012850f0a1a 0x1324050403b8a7a 0x143c286872308d6 0x191439089b70502) (w 0x2c00780170076 0x14940138011014a 0x44e182e70a7e 0xf7c371400f8012))) (q (q (w 0x75c262832b11f6 0x1afc4ce83690dd2 0x18fc36e86e70cba 0xb9c29f879f001e) (w 0x9c00880a50016 0x3e00480011386 0x128c1ef84c912e9 0xa0419586e90dc6)) (q (w 0xda453581d704ee 0x1b74373865d0d7e 0x10c00586d90c7e 0x270c01380a50022) (w 0x3c0b280090002 0x942b082668077 0x25ec31740258446 0x1d2412c874306ba)))) (q (q (q (w 0x193c53582770502 0x44021800b004a 0x2400089c3014a 0x9601d800f02ca) (w 0x199439087a710dd 0x244e18011004a 0xec00781650002 0x21bc4258020801f)) (q (w 0xec007865b002e 0x4401380091386 0x29400580010086 0x3e00088348013) (w 0x2c358813d10b2 0x143427583e88023 0x5e005813d05a2 0x5c2868253001d))) (q (q (w 0x24005813d05a2 0x133c05e803c8043 0xa7c28688770026 0x21842668017145a) (w 0x2401081370016 0x4e0cb801e8013 0x4a00bc03911cd 0x14a43f589e900de)) (q (w 0xa8404640138ed6 0x2c26280170043 0x16c15d40258012 0x67420b802d02ae) (w 0xfe40068177107e 0x6ec04180310362 0x2c00081b8804f 0x9ac28840318012)))))) (q (q (q (q (q (w 0x5144e18081115e 0x4030801f0286 0x2c00b80270062 0x862013c0250012) (w 0xb3c1688031828a 0x143415b82530376 0x2c013815f086a 0x9ac43f40278012)) (q (w 0x12dc4e180f713de 0x182421a8a2d0572 0x2400580270002 0x24641534027804a) (w 0x1f14105800d04a6 0x425b88a913de 0x2c3fb80388077 0xec2f7806a8073))) (q (q (w 0x1f143dd84b70002 0x186c0048039096e 0x2c2868025004e 0x9e00580271266) (w 0x35c2cd808f025d 0xe6040801b13d2 0x80c24f8195059d 0xee0378081003e)) (q (w 0x153c10d800d0d05 0x9dc0ca8855093e 0x2bc1018011059e 0x1434261801713de) (w 0x35c0058009004e 0x2812006c0010036 0x29d43b540118426 0x279429489d302da)))) (q (q (q (w 0x64c168841300ce 0x7c40cc819d042a 0xf6000801b01ae 0xf4167827710a9) (w 0x2d425b801f0436 0x5c012803b001a 0x24013850d0986 0x400d80d70016)) (q (w 0x11bc10a8430801b 0x10f409e800e8077 0x14342618017004a 0x3e0058009004e) (w 0x34361803b10b5 0x4400084c10a1e 0x9c28684c3002e 0x1702006c00b0012))) (q (q (w 0x28fa012c2b70942 0x7c40b682cf0f02 0x216c06b80790ab2 0x940d2844b0002) (w 0x24cc0a8801f0102 0x6c008800f001a 0x130c00b850f0002 0x2c00480270a1a)) (q (w 0x7e442c805e801b 0x143c1ef8977008e 0x4004800d0016 0x3601581028017) (w 0x3e1808171081d 0x182008c491062d 0x5e15c82bb0462 0x9637183ed0dc1))))) (q (q (q (q (w 0x1c2a013c06f0d51 0xff438c872b12f2 0xc64400403b8806 0x22e201ec165034a) (w 0x19c201fc97512fe 0xb441be813d0236 0x1944354827704fa 0x203415a81c7145a)) (q (w 0x1dc429e856d100e 0x90c396869f0216 0xf0c49e40478446 0xfc42dc857f0cb2) (w 0x1bfc34d82ff05fa 0xdac12e40558e56 0x1542fc835306c6 0xcac42e835506b2))) (q (q (w 0x1cac37f869b0e26 0x174c3b585ad0f0e 0x1d2c3a1818d1146 0xf0c1b1861080ab) (w 0x17e06382ec80b7 0x193c354828102a5 0x86c00086d10286 0x16543a1862f00e6)) (q (w 0x221435440698d72 0xb52035c0010da2 0x3c418f80490336 0x1d444b7404981da) (w 0x1ac3278049066a 0x1ae4317807300d2 0x29c05680070436 0x4fc3bf83348093)))) (q (q (q (w 0x1a4166804080d3 0xb341824041827e 0x193c013809280d3 0x9dc2c38213033e) (w 0x1a43bf80010da2 0x29c0248041028a 0x9e10d80ad045e 0x5b439a8a070061)) (q (w 0x1ae429f852504ce 0x6aa018c0010da2 0x1b44354804180e6 0x10409840498002) (w 0xa043a482cf0062 0x1ae406382d10092 0x57c43c821b0da2 0x9c11f824b02c2))) (q (q (w 0x28b432740318002 0x4013823f0062 0x1d2428b8510804f 0x1eec3eb40318eca) (w 0x9c15c404188a6 0x1d2c2898510804f 0x1d2401887430082 0xcd416840318eca)) (q (w 0x27d4317813f0efe 0x9a018c0310d72 0x50c1fb803101ee 0xc60838060804f) (w 0x193c00088e50da1 0x632013c6b9004e 0x632013c0270016 0x1b9a004c0270012))))))) (q (q (q (q (q (q (w 0x9c35c8721039a 0xc5c12a40098012 0x13742e540278766 0x452020c191062a) (w 0x34419840498366 0x1d405d406186d6 0x834408862f0b0a 0x30422b848d08e6)) (q (w 0x6940dd873d00aa 0x1dac29487130012 0x1b9c07b800b031a 0x1b9c15d87210216) (w 0x2639080f70216 0x14a400481bd0225 0x2c0c687130ed6 0x1b1c1ce875a8013))) (q (q (w 0x1d430f40558002 0x1ae03a863080d3 0x1ee32680cd0d9d 0xda432283a70e45) (w 0x782041c3990736 0x14940b389db031e 0x21e2a087970a7e 0xb42045c7a904c9)) (q (w 0xac3a8808d92ae 0x2c3a085130e7e 0x2c3a0408f8e76 0x1c12047c08f0a2a) (w 0x8ea049c7070a26 0x1d7c1554095923a 0x2ae13280a78aca 0x2aa04ac7510129)))) (q (q (q (w 0x18e41f6816d019a 0xa6c15186ab1396 0x1d44168800104ee 0x12441fd8a59006a) (w 0x444b8095006a 0x2c04781a503b2 0x18b204ac0010036 0x1b3a055c6330a2a)) (q (w 0x2b600086d50a2a 0x2be13186950acd 0x2b40528653019a 0x944168827712aa) (w 0x193403d80ae8167 0x3dc10d80b30a2a 0xaec4aa82b704ee 0x94405280ad05a2))) (q (q (w 0x2c0d28001012a 0xc0401185c2812b 0x18840388037001e 0x9f4112802f08c2) (w 0x994133827704f2 0x1b5c36f80cd014e 0x18fa007c16d035e 0x2a401a800f07ee)) (q (w 0x9400d81af0dc2 0xd424883fb14b2 0x257c05485150dca 0x400580951132) (w 0x3e04781af03b2 0x8e38385150df9 0x1cba012c5150031 0x2732017c7290a2a))))) (q (q (q (q (w 0x1cc3a3873903f6 0x26400c4025804a 0x3c0a2800b0033 0x1c60058250806f) (w 0x6bc015800b0151 0x25601b800f011e 0x69404cc7fb0d51 0x99a053c073012a)) (q (w 0x26bc2f289d31496 0x69400081ef0b6e 0x1cc098853f0a4a 0x2be01b80951156) (w 0x3e4051836d0035 0x5ac12d84610172 0x2416781f10fc6 0x409e8671015e))) (q (q (w 0x3c03981310a7e 0x23c13c82770502 0x151a051c0a704fa 0xa0423e80a309ee) (w 0x6a413c8533006e 0x29c13e814b011e 0x23e01b800f0056 0x1e0c16d82dd13ad)) (q (w 0xa0404c40a38a82 0x264015872c8133 0x28c01b81a5011e 0x25400780730262) (w 0xdc015800e811f 0x194c28986508133 0x2c053c1430147 0x23e007808f0132)))) (q (q (q (w 0xb3c10b814301f5 0x14fc292826304ee 0x96410d80f7025a 0x5fa04cc2b70576) (w 0x23c04c81450056 0xdc00781a5012a 0x25600586d4811f 0x401586d30a26)) (q (w 0x23c06b801a8133 0x400780370132 0x29642b189ca801f 0x92c4ac897f0476) (w 0x3c0ec800104ee 0x84410a81f10436 0x1b5428986d2806f 0x5fc17680c7011f))) (q (q (w 0x266000802b014e 0x85c005803705a2 0x194a01bc1f1001e 0x1ed400d40af8a2a) (w 0x1cc0ef85570a4a 0x83c05580b38002 0x86c168827701ea 0xdc00780ad03e2)) (q (w 0x2e64e182ec816b 0x255405a81450156 0x7c4007800104a2 0x193201bc00b006e) (w 0x2cc03981fb0d52 0x1cc354808e8167 0x514000817f014e 0x2b405980aa816b)))))) (q (q (q (q (q (w 0x50c0a280b50056 0xb4c16782770167 0x3c10d800b006e 0x222c0488746806f) (w 0x246055807903f6 0x2d639c85150e65 0x2e205dc0730155 0x404740b98002)) (q (w 0x5b40398a72811f 0xac053808f02fe 0x1ce42898736817b 0x51401580bd0187) (w 0x31600789af05a6 0x144c39781bf0e81 0x3c054887d0446 0x115c25b814d011e))) (q (q (w 0x7dc0f9803703b2 0x4c429e85cf0ada 0x1234039808f018e 0x2f415380b30486) (w 0x26413b87f102fe 0x4f40a2802b014e 0x416982cf0286 0x272a039c0c5001e)) (q (w 0x2641088215020e 0x3c039821703e2 0xd424883fb14b2 0x2562059c1d90002) (w 0x264059816d020e 0x3c039821703e2 0x25b434640bd8002 0x173c01a83ed020e)))) (q (q (q (w 0x23405981dd0aaa 0x2641088215017a 0x3c039821703e2 0x1d04289873e806b) (w 0xdc0ec84b6811b 0x4aa01bc0730422 0x3ac047810b01ae 0x77c2ad85290036)) (q (w 0x3c0f8800100ee 0x2a4039821702fe 0xa9a01ac035006e 0x416982cf0286) (w 0xd60058034806f 0x2ba039c5150e3d 0x2b4000807b019a 0x2be07e8a6c80f7))) (q (q (w 0x3c05c81fb024d 0x50c0a2813d0156 0xb4c059c0350016 0x83c07a82d08173) (w 0x1e406b80a4817b 0x2b400780bd0176 0x7c405980350016 0x1454375400f8172)) (q (w 0x1cc39240358dca 0x6649f801880e7 0x39c465832d00a5 0x5ac110821d0f4a) (w 0x1dcc2a080870292 0x1dc0978a85052a 0x1cc01780ad0156 0x643bf802f8206))))) (q (q (q (q (w 0x9dc07a81c50216 0x50200cc2d100e6 0x14e00082d10062 0x2d42b2816d0f31) (w 0x86c03b87c904c6 0x3d415b80ab03aa 0xc40f880bd04ee 0xd402982d305a2)) (q (w 0x2b400d807b0032 0x66005800f0002 0x3c51181070141 0x6600c805394ce) (w 0x14c03bc00b0fa9 0xac03b40198032 0xf413340538032 0xf6011800f0122))) (q (q (w 0x9605580c70049 0x87c11282ff05c1 0xe140288497065a 0x240e2836906e6) (w 0xbdc18384bd0142 0x62427a84ad0852 0xf944f180ad0046 0x4f4081807301fe)) (q (w 0x19c29e88070f96 0x400d802b0016 0xbc13880348047 0x3d447981c50436) (w 0x6c029800f04ee 0x51405d80ad0002 0x4f4081807301fe 0xbe00c802b0016)))) (q (q (q (w 0x1efc2688065059d 0x3c0ec816108da 0x864167405185ea 0x1f240da803c80cb) (w 0x144268821b0942 0xbd4032816108da 0x149401781890046 0x19c4f180870a7e)) (q (w 0x2b405d8103004a 0x2c1f2801b1386 0x51409e802b00a6 0x3c0ec80010032) (w 0x267424e86e88033 0x114400483eb1326 0x2640d282a9068a 0x3c232848d03e2))) (q (q (w 0x51405380eb011e 0x1e7c29e8807027a 0x400d80670a7e 0x8e00582510102) (w 0x2841c1824b059d 0x37c2338941090e 0x76400083f50066 0x16943384025801e)) (q (w 0xbe1b480db133a 0x9444d780230049 0x29aa011c00b0126 0xc9c4e987b70082) (w 0x3fc2d283bd06c6 0x1d3439686711312 0x11f4075808f0002 0x1f1c13080c304a2)))))))) (q (q (q (q (q (q (q (w 0xbc00480230186 0x1f2c3cf882304fe 0x19c0bf853d0a7e 0x6c0538145027a) (w 0x3ac04780011386 0x8e00c800b0102 0x194c14083a70115 0x178c0f0402f8a26)) (q (w 0x168c2cf855d0ebe 0x62c1ff403382da 0x12ac2a486f70b8a 0x12441f583f3094a) (w 0xaac3e3832500da 0x12c2c885c313b2 0xe6c1cc8361074a 0xbf401786510066))) (q (q (w 0x23c007843f02da 0xbe040825108fa 0x26bc012846501c1 0xce00783f5073a) (w 0x941b082f511b9 0x6c2d189af072e 0x2c04982510002 0x15a415f4025801e)) (q (w 0xcc012403d8aba 0x23c0498251007a 0xdd2012c00b0102 0x1400386b503ca) (w 0xfd40128165019e 0x270c00d802f0186 0x2c011800f0002 0x17c0bf40058032)))) (q (q (q (w 0x23c12881f1042e 0x942003c1a505a6 0x23c0b680c3135e 0xb42012c00b0032) (w 0x11a017c001054e 0xbc48e80a9118e 0x10fc0b68007004a 0x8c040808f001e)) (q (w 0x1400483690146 0x6c00c800b01d6 0x279c16940058002 0x44e18023000a) (w 0x14fc2928570800b 0x28b411d40078262 0x26ca007c1430ea2 0x2c0074019842a))) (q (q (w 0x255400280710032 0x1fdc1284005800a 0x2834128400f8016 0x660058005003e) (w 0x2c128820b006d 0x8e0078005003e 0x26dc22584a70011 0x94c51280a90386)) (q (w 0x9dc132816503d2 0x14fc29280230f8a 0x5140bf80750262 0x82c00c808f101e) (w 0x1400f800b04a2 0x110c1f58418804b 0x940dd843b011a 0x1740d28085005a))))) (q (q (q (q (w 0x9940b281e903da 0x8c0b087c504ee 0x7c128820b08ae 0x14f42e7800f000a) (w 0x1d4098853f0a4a 0x23c407814502fe 0x82c24680190016 0x2c002801f04a2)) (q (w 0x2c128820b00fa 0x2062007c005003e 0x1400f820b0002 0x7c105800f10be) (w 0x1bc0034019800a 0x50c407816503d6 0x1400f81e9015a 0x1e005801905a6))) (q (q (w 0x3d400080bf05a1 0x1c00c800b03fa 0x8e0078005003e 0x8c01a811b111d) (w 0x8243ea80ad0012 0x64002801f000e 0x3d450b40238016 0x1c00c800b03fa)) (q (w 0x8a012c005003e 0x64012810312aa 0x160a011c00f0016 0x22400784bf01ea) (w 0x7c003820303fa 0x2c00c8023000a 0x88c057886e800f 0xd200cc007034a)))) (q (q (q (w 0x28840048019017e 0x264400082cf1022 0xc4407813d001a 0x7c0078955000e) (w 0x6600580ad000a 0x15b415982c5111d 0x2b4407886f0a7a 0x6cc01a80fd034a)) (q (w 0x6407a813d001a 0x25540038031028a 0x1400f800f0016 0xac0028a3c801b) (w 0xc2002c00d001e 0x14003800f07ca 0x1faa003c76d000b 0x299401f400d800a))) (q (q (w 0x14438400f85de 0x117421388768033 0x25a011c3f50162 0x26e2012c20503fe) (w 0x284351868d029e 0x3a2015c0050016 0x12bc27e402d873e 0x182017c00506d2)) (q (w 0xfd40044031820a 0xd600284de8067 0x2201bc49107f1 0x14300403d8c0e) (w 0x10600285f8807f 0x1442023c0050a59 0x143c6404b800a 0x14e00281b680a3)))))) (q (q (q (q (q (w 0x184202ec0050ed5 0x1443f405f800a 0x196002869880c3 0xa12033c0050345) (w 0x27cc004406d8922 0x1ce00288d480e3 0x2203bc0051125 0x14208407994fe)) (q (w 0x21dc004407b8012 0x216249800880fb 0x22043c00514c5 0x143074089920e) (w 0x236002814e8117 0x1122047c0050181 0x140224091800a 0x5e00b8008808b))) (q (q (w 0x135a009c0050025 0x124401d4093800a 0x9e24880268077 0x12202dc00500b5) (w 0x1402a40498922 0x3e0078008800b 0x2202ac29d0011 0xecc4e140098046)) (q (w 0x154430586c68047 0x6c1ce809980ba 0xf2c36340238046 0xb2414340a18aea) (w 0x1b2406480a1058e 0x6442ff865b0cf2 0x263402385f5006a 0x8c369884d0036)))) (q (q (q (w 0x28e1ce800b0daa 0x1b4c4c680050c79 0x1544051860b0046 0xe7400586d500ba) (w 0x32c05040058036 0x1443383390afe 0x2441cb830f06ca 0x213401a81910146)) (q (w 0x154401186d3131a 0x11c02e85f50bfe 0x196c00d800b0daa 0x1b0c36086790d92) (w 0x2a0c4264005873a 0x262002c005073a 0x1b4c1d9801b1386 0x1604a839d000a))) (q (q (w 0x8e32d807b0d7d 0x6435f80f7002d 0x14a42f786a503b6 0x66363813b00ba) (w 0x44214803701b1 0x2634049403580da 0x297c19286bf006a 0x1a3c1ec85ad0772)) (q (w 0xfa4366805d0782 0x64002808d06d2 0x2c36a86c70036 0x3200cc13b0d86) (w 0xd630f80751386 0x6430f40378032 0xb41dc40478ba2 0xda403380d50da6))))) (q (q (q (q (w 0x16b400d80110062 0x1b1c02e85290aa2 0xf6c347800d0616 0x4f41f480690782) (w 0x1b2436580470032 0x1600286c30cf2 0x16ec36983ef005d 0x2343428137004e)) (q (w 0x2c36a801b1386 0x101436186c10cf2 0x22b40848755000a 0x17429480190c3e) (w 0x11c00c80690d8e 0x1dc400c8068800b 0x4600386c70d7e 0x1e415d81d30381))) (q (q (w 0x11cc00480570242 0x44412848d0912 0x56a004c3e9000a 0x2423286cd00b6) (w 0x42428d85eb0d9e 0x11404d80d501ee 0x1a400586d5001a 0xec4433801b0672)) (q (w 0x19e436483e90766 0x1b1c00c861f0d82 0xd8401e40098d86 0x1b34113805f0bca) (w 0x18c1cf83ac804f 0x3543cf81090006 0x14402283570136 0x222016c2fd001a)))) (q (q (q (w 0x214019848f1406 0x9c01686cb084a 0x1b0433c86c90da6 0x1b1c18583c10c3e) (w 0x1aaa013c01b00d2 0xa9451488cd03aa 0x4400c802700aa 0xec41ea83db000a)) (q (w 0x174436180090d1e 0x1601b80190c3e 0x6400281370069 0x2609c8016800b) (w 0xfa00bc99b00b9 0x165c1b84019873a 0x22c00b8379013e 0x184027807f05fa))) (q (q (w 0x1043784027801a 0xb7c16e82db0dda 0x276c027809c805b 0x15a40de841f04ce) (w 0x7b2019c02d0eca 0xd3c0064035896a 0x202a01bc0510f3e 0x3dc357403d805a)) (q (w 0xf400c403f837a 0xf041e183c707d2 0xe01680028033 0x146a020c02d0f71) (w 0xb432c4045805a 0x146016863a808f 0x9a02ac02d00b1 0x32400a4027805a))))))) (q (q (q (q (q (w 0xb603b8722802b 0xf601e83c70771 0x18202bc0c700e5 0x3dc1574059820a) (w 0xb202dc06100e6 0x270a016c3a70192 0x191402fc0770002 0xb651880a5005a)) (q (w 0xd4409d80190771 0x1a7c53c806b0062 0x154429487230e9a 0x19da00cc05d0b5a) (w 0x11c0178029011a 0xe9c31b86450ca6 0x13c1c8801d0032 0x270c00680610106))) (q (q (w 0xec00089950036 0x1740298551100e 0x16c01540198016 0x19f4074803c803b) (w 0xda40438031002e 0x211c02785ad0aa2 0x3403f805d0a52 0x26dc09d8884805f)) (q (w 0x4401786dd0c4e 0x14a400682e700ea 0xec025856900ba 0x17ec00d8053100e) (w 0x17429489c30016 0x400d83a1074a 0x1ff423f84f28023 0xc6032801a805f)))) (q (q (q (w 0x15c00e83dd003d 0x6c00586d50482 0xf74398403b85f2 0xa4046801f002a) (w 0x15442948471003a 0xda400b82f900ba 0x6c1b480170076 0x9401a4015805e)) (q (w 0x7400f86270026 0x543638a810eaa 0x174294800d00de 0xc407b802f0036) (w 0x270c00c839d0022 0x1abc32540118002 0x23431f80f7003e 0x18f427f806113d2))) (q (q (w 0x14a400886450ca6 0x400d89c300ba 0x117c04740118016 0x11439f81a50082) (w 0x7c03f803f0576 0x3429480f70212 0x174030805900e6 0x3240168001132a)) (q (w 0x1c8c3a6872d0d3e 0x2941d383a50742 0x9c38d40138016 0x15437240158d16) (w 0xcc001816514d2 0x1bc03a807f0c42 0x1b7c35f8109003e 0x164039800d0cfa))))) (q (q (q (q (w 0x294025807700c2 0x1c7c02880548007 0x184006800f00fe 0x1a2c38c86dd002a) (w 0xe7406480010006 0x4401080a50742 0x3dc01740038026 0x3602d806100fa)) (q (w 0xc01080a50192 0xe008839d0026 0x18d407b80090c2d 0x270c3e981bd0eaa) (w 0x1742948001132a 0x19143218011005a 0x17c31f40098006 0x32001c0030c8a))) (q (q (w 0x8400180011386 0xdc008839d0012 0xe00089c30036 0xe4040841f0009) (w 0x1b5427f86ea8013 0x2400d400d8e4a 0x1b1c19e865a8013 0x1c004400f800a)) (q (w 0x256c0268096800f 0x35c20f82e700de 0x14a42d6800d001e 0x400d8a5100ba) (w 0x3e00181430016 0x3c003c007003d 0x124015400f8002 0x1dd4000801b14a2)))) (q (q (q (w 0x3e0018143001e 0x14a40078009003d 0x1f2004c00100ba 0x24001895b009a) (w 0x11d41518070801f 0x2c004800312a2 0xc21e800e8023 0x6f4011859a8027)) (q (w 0x34004804305ce 0x4052805d0a52 0x294400740098016 0x1406b89e9003e) (w 0x29402e85290012 0x1600181430002 0x29440098011016d 0x400380030286))) (w 0xa 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h40 h55 h59 h61 h79 h94 h95 h96 h103 h111 h112 h114 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u47 := (R u111 Z2382 111)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u109 := (R u127 (R u112 (R u111 Z2411 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2414 111) 112) 127)
  have good : Claims4 f s2084367 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1212,(R u34 (R u18 Z2560 18) 34),Z3874⟩,⟨(R u39 (R u15 Z320 15) 39),Z1404,Z2872,Z3990⟩,⟨Z628,Z1766,(R Z3199 u61 61),Z4098⟩,⟨Z961,(R u98 Z2148 98),Z3637,Z961⟩⟩,⟨⟨(R u1 Z103 1),Z1247,Z2673,Z3902⟩,⟨(R u1 Z426 1),(R u96 Z1438 96),Z2947,Z4014⟩,⟨(R Z721 u94 94),(R u98 Z1841 98),Z3327,(R Z4130 u109 109)⟩,⟨(R u82 Z1011 82),Z2227,Z3722,(R u82 Z1011 82)⟩⟩,⟨⟨Z184,Z1286,(R (R Z2721 u55 55) u61 61),Z3927⟩,⟨(R Z509 u66 66),Z1508,Z2997,Z4036⟩,⟨(R u112 Z821 112),(R u40 (R u34 Z1917 34) 40),Z3464,Z4161⟩,⟨Z1072,Z2329,Z3791,Z1072⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1363 u31 31) u59 59),Z2779,Z3948⟩,⟨(R (R Z563 u79 79) u107 107),(R u34 (R u1 Z1669 1) 34),(R Z3093 u59 59),Z4059⟩,⟨(R u82 Z910 82),Z2064,Z3574,(R u82 Z910 82)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u112 (R u111 Z2462 111) 112),Z3826,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u96 Z1216 96),(R (R Z2615 u55 55) u59 59),Z3882⟩,⟨(R (R Z351 u79 79) u103 103),(R u96 Z1421 96),(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z3996 u107 107)⟩,⟨(R u15 Z633 15),(R (R Z1798 u103 103) u107 107),(R (R Z3224 u125 125) u128 128),(R (R Z4114 u107 107) u109 109)⟩,⟨Z967,(R u98 Z2158 98),Z3665,Z967⟩⟩,⟨⟨(R u65 Z125 65),Z1260,Z2681,Z3912⟩,⟨(R u65 Z441 65),Z1452,(R (R Z2961 u123 123) u125 125),Z4020⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R u39 Z1855 39),Z3337,Z4145⟩,⟨Z1027,(R u112 Z2261 112),Z3737,Z1027⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1303 18),Z2732,Z3934⟩,⟨(R u15 Z519 15),Z1520,Z3004,Z4042⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1950 98),Z3489,Z4165⟩,⟨(R u18 Z1083 18),Z2338,Z3795,(R u18 Z1083 18)⟩⟩,⟨⟨Z261,Z1369,Z2787,Z3955⟩,⟨(R Z590 u16 16),(R u98 (R u65 Z1695 65) 98),Z3112,Z4063⟩,⟨Z926,Z2076,Z3579,Z926⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R u112 (R Z2487 u104 104) 112) u128 128),Z3837,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u96 Z1223 96),(R (R Z2641 u119 119) u123 123),Z3886⟩,⟨(R Z402 u104 104),(R u96 Z1427 96),Z2912,Z4006⟩,⟨(R (R Z666 u79 79) u109 109),(R u40 (R u34 Z1810 34) 40),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R Z4120 u107 107)⟩,⟨(R u18 Z985 18),Z2172,Z3688,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1268,Z2692,Z3916⟩,⟨(R u65 Z449 65),(R (R Z1470 u31 31) u61 61),Z2969,Z4026⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z1872,Z3349,Z4153⟩,⟨Z1039,(R u112 Z2267 112),Z3745,Z1039⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1328 82),(R (R Z2750 u119 119) u125 125),Z3938⟩,⟨(R u15 Z525 15),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R Z3016 u114 114),Z4047⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z1971 39),Z3505,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1109 82),(R Z2355 u48 48),Z3805,(R u82 Z1109 82)⟩⟩,⟨⟨Z306,(R Z1391 u123 123),Z2794,Z3959⟩,⟨Z614,(R u98 Z1735 98),(R (R Z3119 u123 123) u128 128),(R Z4083 u109 109)⟩,⟨Z937,Z2089,Z3594,Z937⟩,⟨Z1182,Z2512,Z3849,Z1182⟩⟩⟩,⟨⟨⟨Z88,Z1231,(R (R Z2646 u119 119) u123 123),Z3896⟩,⟨(R u1 Z415 1),(R u96 Z1432 96),(R (R Z2934 u59 59) u61 61),Z4010⟩,⟨Z671,(R u98 Z1828 98),(R (R Z3290 u32 32) u48 48),(R Z4125 u109 109)⟩,⟨(R u82 Z1007 82),(R (R Z2195 u47 47) u59 59),Z3716,(R u82 Z1007 82)⟩⟩,⟨⟨Z158,Z1277,(R Z2696 u114 114),Z3921⟩,⟨Z460,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2991,Z4031⟩,⟨(R u96 Z817 96),Z1905,Z3452,Z4157⟩,⟨Z1063,(R (R Z2297 u47 47) u61 61),Z3773,Z1063⟩⟩,⟨⟨(R u65 Z227 65),Z1341,Z2755,Z3943⟩,⟨Z541,Z1659,Z3087,Z4052⟩,⟨(R u18 (R Z900 u2 2) 18),(R u40 (R u39 Z2017 39) 40),Z3540,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1129,(R u112 Z2370 112),Z3813,Z1129⟩⟩,⟨⟨(R u15 Z314 15),Z1397,(R Z2804 u114 114),Z3983⟩,⟨(R u15 Z619 15),Z1746,Z3191,Z4094⟩,⟨Z951,(R u34 Z2119 34),Z3620,Z951⟩,⟨Z1189,(R Z2538 u114 114),Z3861,Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u96 Z1213 96),(R u34 (R u18 Z2561 18) 34),Z3875⟩,⟨Z329,Z1410,(R u40 Z2876 40),Z3991⟩,⟨(R u15 Z630 15),Z1770,(R Z3200 u61 61),Z4099⟩,⟨Z964,(R u98 Z2151 98),Z3639,Z964⟩⟩,⟨⟨Z113,Z1248,Z2678,Z3905⟩,⟨Z429,(R u96 Z1439 96),Z2958,Z4016⟩,⟨(R Z722 u94 94),(R Z1850 u104 104),Z3328,(R Z4131 u109 109)⟩,⟨(R u82 Z1012 82),Z2231,Z3724,(R u82 Z1012 82)⟩⟩,⟨⟨Z185,Z1288,(R (R Z2722 u55 55) u61 61),(R Z3929 u107 107)⟩,⟨(R Z510 u66 66),Z1509,Z2998,Z4037⟩,⟨(R u112 (R u96 Z822 96) 112),(R u98 Z1936 98),Z3465,Z4162⟩,⟨Z1074,Z2335,Z3792,Z1074⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1364 u31 31) u59 59),Z2781,(R Z3950 u107 107)⟩,⟨(R (R Z564 u79 79) u107 107),(R u98 (R u65 Z1689 65) 98),(R Z3094 u59 59),Z4060⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2065,Z3575,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u112 (R u111 Z2465 111) 112),Z3829,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1217 96),(R (R Z2616 u55 55) u59 59),Z3883⟩,⟨Z353,Z1424,(R (R Z2907 u119 119) u128 128),(R Z3997 u109 109)⟩,⟨(R u15 Z634 15),Z1799,(R (R (R Z3225 u94 94) u125 125) u128 128),(R Z4116 u107 107)⟩,⟨Z970,(R u98 Z2160 98),Z3668,Z970⟩⟩,⟨⟨(R u65 Z126 65),Z1262,Z2682,Z3913⟩,⟨(R u65 Z443 65),Z1453,(R (R Z2964 u123 123) u125 125),Z4021⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u39 Z1866 39),Z3339,Z4147⟩,⟨Z1033,(R u112 Z2262 112),Z3738,Z1033⟩⟩,⟨⟨(R Z193 u66 66),(R u82 Z1316 82),Z2733,Z3935⟩,⟨Z521,(R u96 Z1649 96),Z3007,Z4044⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1955 u104 104),Z3493,Z4166⟩,⟨(R u18 Z1087 18),Z2339,Z3799,(R u18 Z1087 18)⟩⟩,⟨⟨(R Z296 u66 66),Z1370,Z2788,Z3956⟩,⟨Z604,(R u34 (R Z1729 u2 2) 34),Z3113,Z4064⟩,⟨Z934,Z2077,Z3582,Z934⟩,⟨(R (R Z1179 u95 95) u119 119),Z2488,Z3840,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1225 96),(R (R Z2642 u119 119) u123 123),Z3890⟩,⟨(R Z404 u104 104),Z1428,Z2920,Z4007⟩,⟨(R (R Z667 u79 79) u109 109),(R u40 (R u34 Z1811 34) 40),(R u63 Z3265 63),(R Z4121 u107 107)⟩,⟨(R u82 Z997 82),Z2185,Z3691,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1271,Z2693,Z3917⟩,⟨(R u65 Z450 65),(R (R Z1471 u31 31) u61 61),Z2971,Z4028⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1877,Z3366,Z4154⟩,⟨Z1051,(R u112 Z2268 112),Z3756,Z1051⟩⟩,⟨⟨Z218,(R u82 Z1329 82),(R Z2751 u125 125),Z3939⟩,⟨(R u15 Z529 15),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R Z3017 u114 114),Z4048⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3506,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1114 82),(R u112 Z2367 112),Z3806,(R u82 Z1114 82)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1392 u95 95) u123 123),Z2795,Z3960⟩,⟨Z616,(R u98 Z1736 98),(R (R Z3120 u123 123) u128 128),(R Z4084 u109 109)⟩,⟨Z938,(R (R Z2111 u107 107) u109 109),Z3595,Z938⟩,⟨Z1185,Z2513,Z3854,Z1185⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1235,Z2647,Z3899⟩,⟨(R u1 Z417 1),(R u96 Z1433 96),(R (R Z2935 u59 59) u61 61),Z4011⟩,⟨(R Z692 u16 16),(R u98 Z1829 98),Z3317,(R Z4127 u109 109)⟩,⟨(R u82 Z1008 82),(R (R Z2196 u47 47) u59 59),Z3718,(R u82 Z1008 82)⟩⟩,⟨⟨Z159,Z1280,(R Z2697 u114 114),Z3922⟩,⟨Z472,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2992,Z4032⟩,⟨(R u112 Z818 112),(R u40 (R u34 Z1906 34) 40),Z3460,Z4158⟩,⟨Z1064,(R (R Z2299 u47 47) u61 61),Z3774,Z1064⟩⟩,⟨⟨(R u65 Z231 65),Z1343,Z2756,Z3944⟩,⟨Z546,(R u34 (R u1 Z1663 1) 34),Z3088,(R Z4054 u107 107)⟩,⟨(R u82 Z903 82),(R u40 (R u39 Z2018 39) 40),Z3542,(R u82 Z903 82)⟩,⟨Z1130,(R u112 Z2371 112),Z3816,Z1130⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1398,(R Z2805 u114 114),Z3984⟩,⟨(R u15 Z620 15),(R u39 Z1751 39),Z3193,Z4095⟩,⟨Z952,(R u34 Z2122 34),Z3632,Z952⟩,⟨Z1192,(R Z2539 u114 114),Z3866,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1214,Z2594,Z3880⟩,⟨(R (R Z348 u79 79) u103 103),Z1414,(R Z2881 u55 55),Z3992⟩,⟨(R u15 Z631 15),(R (R Z1793 u103 103) u107 107),(R Z3201 u61 61),Z4100⟩,⟨Z965,(R u98 Z2154 98),Z3641,Z965⟩⟩,⟨⟨(R u65 Z115 65),Z1251,Z2679,(R Z3907 u107 107)⟩,⟨(R u65 Z434 65),Z1440,(R (R Z2959 u123 123) u125 125),Z4017⟩,⟨(R Z723 u94 94),Z1852,Z3333,(R Z4132 u109 109)⟩,⟨Z1023,Z2232,Z3733,Z1023⟩⟩,⟨⟨Z187,(R u18 Z1290 18),(R (R Z2724 u55 55) u61 61),(R Z3930 u109 109)⟩,⟨Z512,Z1510,Z3001,(R Z4039 u107 107)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u98 Z1937 98),Z3467,Z4163⟩,⟨Z1076,Z2336,Z3793,Z1076⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1366 u31 31) u59 59),Z2782,(R Z3951 u109 109)⟩,⟨(R Z587 u16 16),(R u98 (R u65 Z1692 65) 98),(R Z3096 u59 59),Z4061⟩,⟨Z917,Z2067,Z3577,Z917⟩,⟨Z1156,(R u112 (R u111 Z2468 111) 112),Z3830,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1218,(R (R Z2619 u55 55) u59 59),Z3884⟩,⟨(R u40 Z366 40),(R u96 Z1425 96),(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z3998 u109 109)⟩,⟨Z638,(R u40 (R u34 Z1800 34) 40),(R (R (R Z3226 u94 94) u125 125) u128 128),(R Z4118 u107 107)⟩,⟨(R u18 Z974 18),(R u98 Z2161 98),Z3684,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1265,Z2690,Z3914⟩,⟨(R u65 Z446 65),Z1455,Z2965,(R Z4023 u107 107)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u39 Z1867 39),Z3341,Z4149⟩,⟨Z1037,Z2265,Z3739,Z1037⟩⟩,⟨⟨Z194,(R u82 Z1322 82),(R (R Z2747 u119 119) u125 125),Z3936⟩,⟨Z522,(R u96 (R (R Z1653 u94 94) u95 95) 96),(R Z3013 u114 114),Z4045⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 (R u39 Z1959 39) 40),Z3495,Z4167⟩,⟨(R u18 Z1094 18),Z2348,Z3800,(R u18 Z1094 18)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1389 u95 95) u123 123),Z2789,Z3957⟩,⟨Z612,(R u98 Z1731 98),Z3117,(R Z4081 u107 107)⟩,⟨Z935,Z2080,Z3591,Z935⟩,⟨(R (R Z1180 u95 95) u119 119),Z2499,Z3841,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1226 96),(R Z2643 u119 119),Z3891⟩,⟨(R Z405 u104 104),Z1429,Z2922,Z4008⟩,⟨(R (R Z668 u79 79) u109 109),(R u34 Z1813 34),(R u63 Z3266 63),(R Z4122 u107 107)⟩,⟨(R u82 Z998 82),(R (R Z2191 u47 47) u59 59),Z3697,(R u82 Z998 82)⟩⟩,⟨⟨Z139,Z1273,(R Z2694 u114 114),Z3918⟩,⟨(R u65 Z452 65),(R (R Z1473 u31 31) u61 61),Z2977,Z4029⟩,⟨(R u96 Z815 96),Z1888,Z3405,Z4155⟩,⟨Z1058,(R Z2273 u107 107),Z3763,Z1058⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1334 82),(R (R Z2752 u119 119) u125 125),Z3941⟩,⟨(R u15 Z530 15),(R (R u96 (R Z1657 u95 95) 96) u128 128),Z3071,Z4049⟩,⟨(R u82 (R u65 Z864 65) 82),(R u40 (R u39 Z2014 39) 40),Z3538,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1115 82),(R u112 Z2368 112),Z3808,(R u82 Z1115 82)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R Z1393 u95 95) u123 123),Z2799,Z3981⟩,⟨Z617,(R u98 Z1739 98),(R (R Z3122 u123 123) u128 128),Z4089⟩,⟨Z948,(R (R Z2112 u107 107) u109 109),Z3596,Z948⟩,⟨Z1186,Z2525,Z3858,Z1186⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1236,Z2652,Z3900⟩,⟨(R u1 Z423 1),Z1436,(R (R Z2938 u59 59) u61 61),Z4012⟩,⟨(R Z693 u16 16),(R u98 Z1839 98),Z3318,(R Z4128 u109 109)⟩,⟨(R u82 Z1009 82),Z2223,Z3719,(R u82 Z1009 82)⟩⟩,⟨⟨Z172,Z1282,(R Z2699 u114 114),Z3923⟩,⟨Z498,(R (R Z1499 u95 95) u125 125),Z2994,Z4033⟩,⟨(R u112 (R u96 Z819 96) 112),(R u34 Z1911 34),Z3462,Z4159⟩,⟨Z1069,(R (R Z2300 u47 47) u61 61),Z3787,Z1069⟩⟩,⟨⟨(R u65 Z232 65),Z1344,Z2757,Z3945⟩,⟨(R (R Z560 u79 79) u107 107),(R u34 (R u1 Z1666 1) 34),Z3091,(R Z4055 u109 109)⟩,⟨(R u82 Z906 82),(R u40 (R u39 Z2021 39) 40),Z3543,(R u82 Z906 82)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2374,Z3817,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z317 15),Z1402,Z2859,Z3985⟩,⟨(R u15 Z621 15),(R u39 Z1763 39),Z3197,Z4096⟩,⟨Z953,(R u34 Z2125 34),Z3633,Z953⟩,⟨(R u96 Z1210 96),(R u34 (R u18 Z2551 18) 34),Z3868,(R u96 Z1210 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1215,Z2598,Z3881⟩,⟨(R (R Z350 u79 79) u103 103),(R Z1415 u32 32),Z2898,(R Z3995 u107 107)⟩,⟨(R u15 Z632 15),(R (R Z1794 u103 103) u107 107),Z3220,Z4102⟩,⟨Z966,(R u98 Z2157 98),Z3642,Z966⟩⟩,⟨⟨(R u65 Z117 65),Z1254,Z2680,(R Z3908 u109 109)⟩,⟨(R u65 Z440 65),Z1444,(R (R Z2960 u123 123) u125 125),Z4018⟩,⟨(R u15 Z735 15),(R u39 Z1854 39),Z3335,Z4143⟩,⟨Z1025,Z2233,Z3735,Z1025⟩⟩,⟨⟨(R Z188 u66 66),(R u18 Z1299 18),(R (R Z2726 u55 55) u61 61),Z3932⟩,⟨(R u15 Z518 15),Z1519,Z3003,(R Z4040 u109 109)⟩,⟨Z830,(R u98 Z1948 98),Z3488,Z4164⟩,⟨(R u18 Z1081 18),Z2337,Z3794,(R u18 Z1081 18)⟩⟩,⟨⟨Z249,(R (R Z1367 u31 31) u59 59),Z2783,Z3953⟩,⟨(R Z588 u16 16),(R u98 (R u65 Z1694 65) 98),Z3111,Z4062⟩,⟨Z922,Z2068,Z3578,Z922⟩,⟨(R Z1176 u95 95),(R u112 Z2474 112),Z3835,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 Z1222 96),(R (R Z2620 u55 55) u59 59),Z3885⟩,⟨(R Z401 u104 104),(R u96 Z1426 96),(R (R (R Z2910 u104 104) u119 119) u128 128),Z4003⟩,⟨Z652,(R u34 Z1802 34),(R (R (R Z3227 u94 94) u125 125) u128 128),(R Z4119 u107 107)⟩,⟨(R u18 Z981 18),(R u98 Z2163 98),Z3686,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1267,Z2691,Z3915⟩,⟨(R u65 Z447 65),(R (R Z1469 u31 31) u61 61),Z2966,(R Z4024 u109 109)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u39 Z1868 39),Z3343,Z4151⟩,⟨Z1038,(R u112 Z2266 112),Z3741,Z1038⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1323 82),(R (R Z2748 u119 119) u125 125),Z3937⟩,⟨(R u15 Z524 15),(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R Z3015 u114 114),Z4046⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 (R u39 Z1965 39) 40),Z3496,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1103 82),(R Z2350 u48 48),Z3803,(R u82 Z1103 82)⟩⟩,⟨⟨Z300,(R (R Z1390 u95 95) u123 123),Z2793,Z3958⟩,⟨Z613,(R u98 Z1732 98),(R (R Z3118 u123 123) u128 128),(R Z4082 u107 107)⟩,⟨Z936,Z2088,Z3593,Z936⟩,⟨(R (R Z1181 u95 95) u119 119),Z2511,Z3842,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u96 Z1228 96),(R (R Z2645 u119 119) u123 123),Z3895⟩,⟨Z406,Z1430,(R (R Z2933 u59 59) u61 61),Z4009⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1827 98),(R u63 Z3269 63),(R Z4123 u107 107)⟩,⟨(R u82 Z1000 82),(R (R Z2193 u47 47) u59 59),Z3706,(R u82 Z1000 82)⟩⟩,⟨⟨Z146,Z1274,(R Z2695 u114 114),Z3920⟩,⟨Z455,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2990,Z4030⟩,⟨(R u112 Z816 112),(R (R Z1900 u103 103) u109 109),Z3434,Z4156⟩,⟨Z1059,Z2283,Z3765,Z1059⟩⟩,⟨⟨(R u65 Z226 65),(R Z1337 u94 94),Z2753,Z3942⟩,⟨(R u15 Z531 15),(R (R u96 (R Z1658 u94 94) 96) u128 128),Z3085,Z4051⟩,⟨(R u82 (R u65 Z866 65) 82),(R u40 (R u39 Z2015 39) 40),Z3539,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1121 82),(R u112 Z2369 112),Z3809,(R u82 Z1121 82)⟩⟩,⟨⟨(R u39 Z310 39),Z1394,(R Z2802 u114 114),Z3982⟩,⟨Z618,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3177,Z4092⟩,⟨Z950,Z2117,Z3613,Z950⟩,⟨Z1188,(R Z2537 u114 114),Z3860,Z1188⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1239,Z2656,Z3901⟩,⟨(R u1 Z424 1),(R u96 Z1437 96),Z2946,Z4013⟩,⟨(R Z720 u94 94),(R u98 Z1840 98),Z3325,(R Z4129 u109 109)⟩,⟨(R u82 Z1010 82),Z2226,Z3721,(R u82 Z1010 82)⟩⟩,⟨⟨Z176,Z1285,Z2700,Z3924⟩,⟨(R Z507 u66 66),Z1507,Z2995,Z4034⟩,⟨(R u96 Z820 96),(R u40 (R u34 Z1916 34) 40),Z3463,Z4160⟩,⟨Z1070,(R (R Z2302 u47 47) u61 61),Z3789,Z1070⟩⟩,⟨⟨(R u65 Z233 65),Z1355,Z2761,Z3947⟩,⟨(R (R Z561 u79 79) u107 107),(R u34 (R u1 Z1668 1) 34),(R Z3092 u59 59),Z4057⟩,⟨(R u82 Z907 82),(R (R u40 Z2037 40) u48 48),Z3560,(R u82 Z907 82)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2375,Z3823,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1403,(R u40 Z2871 40),Z3986⟩,⟨(R u15 Z622 15),(R u39 Z1764 39),(R Z3198 u61 61),Z4097⟩,⟨Z960,(R u98 Z2145 98),Z3635,Z960⟩,⟨Z1211,(R u34 (R u18 Z2557 18) 34),Z3873,Z1211⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
